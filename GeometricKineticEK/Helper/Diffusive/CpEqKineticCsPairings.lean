/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Helper.Diffusive.Defs
public import GeometricKineticEK.Helper.Assembly.Defs
public import GeometricKineticEK.Helper.Wells.Defs

/-!
# The two weak flux pairings of the kinetic Cauchy–Schwarz estimate

Equation (cp:eq:kinetic-cs-pairings). For small positive temperature the trial field
`kineticCsField` has a locally Lipschitz, compactly supported coefficient, so both currents
`ρ_ε M_γ x_ε` and `ρ_ε M_γᵀ x_ε` have integrable weak divergences. The selected forward potential is
measurable with values in `[0,1]`, hence its products with the divergences are integrable. -/

@[expose] public section

namespace GKEK.Internal.Diffusive

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal ContDiff

/-! ### The selected forward potential -/

/-- The selected forward potential is measurable with values in `[0,1]`: in the source domain it is
a pointwise limit of continuous `[0,1]`-valued functions, and otherwise it is `0`. -/
private theorem selectedForward_measurable_bounded {d : ℕ} (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (A B : Set (GKEK.Phase d)) :
    Measurable (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) ∧
      ∀ x, GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold GKEK.Internal.Wells.selectedForwardPotential
  rcases hc : GKEK.Internal.Wells.chosenPotentialSelectionData U γ ε A B with _ | data
  · simp
  · simp only
    obtain ⟨-, -, -, -, hcont, -, hlim, hbd, -⟩ := data.fullSpecification
    refine ⟨?_, fun x => ⟨(hbd x).2.2.1, (hbd x).2.2.2⟩⟩
    let kseq : ℕ → {k : ℝ // 0 < k} := fun n => ⟨(n : ℝ) + 1, by positivity⟩
    have hk : Tendsto kseq atTop atTop := by
      refine tendsto_atTop_atTop.2 fun b => ⟨⌈(b : ℝ)⌉₊, fun n hn => ?_⟩
      change (b : ℝ) ≤ (n : ℝ) + 1
      have := Nat.le_ceil (b : ℝ)
      have h2 : ((⌈(b : ℝ)⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    refine measurable_of_tendsto_metrizable (f := fun n => data.h (kseq n))
      (fun n => (hcont (kseq n) 0).2.1.measurable) ?_
    rw [tendsto_pi_nhds]
    intro x
    exact (hlim x).2.comp hk

/-! ### The longitudinal profile -/

/-- The cutoff profile composed with the clamp to `[0,2]` is globally Lipschitz. -/
private theorem cutoffClamp_lipschitz (θ : KineticProfileCutoff) :
    ∃ K : ℝ≥0, LipschitzWith K
      (fun t : ℝ => θ.toFun (Set.projIcc (0 : ℝ) 2 (by norm_num) t)) := by
  obtain ⟨K, hK⟩ := ContDiffOn.exists_lipschitzOnWith
    (θ.smooth.mono Set.Icc_subset_Ici_self) (by simp) (convex_Icc (0 : ℝ) 2) isCompact_Icc
  refine ⟨K * 1, ?_⟩
  have h1 : LipschitzWith K ((Icc (0 : ℝ) 2).domRestrict θ.toFun) :=
    lipschitzOnWith_iff_restrict.1 hK
  exact h1.comp (LipschitzWith.projIcc (by norm_num))

/-- On `[0,∞)` the clamped cutoff agrees with the cutoff. -/
private theorem cutoffClamp_eq (θ : KineticProfileCutoff) {t : ℝ} (ht : 0 ≤ t) :
    θ.toFun (Set.projIcc (0 : ℝ) 2 (by norm_num) t) = θ.toFun t := by
  by_cases h2 : t ≤ 2
  · rw [Set.projIcc_of_mem _ ⟨ht, h2⟩]
  · rw [Set.projIcc_of_right_le _ (le_of_lt (not_le.1 h2))]
    rw [θ.zero _ le_rfl, θ.zero t (le_of_lt (not_le.1 h2))]

private theorem locallyLipschitz_mul_real {α : Type*} [PseudoEMetricSpace α] {f g : α → ℝ}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x => f x * g x) := by
  have hmul : LocallyLipschitz (fun p : ℝ × ℝ => p.1 * p.2) :=
    ContDiff.locallyLipschitz (𝕂 := ℝ) (contDiff_fst.mul contDiff_snd)
  exact hmul.comp (hf.prodMk hg)

/-- The integrand `ψ_ε e^{-g/ε}` of the longitudinal profile. -/
private noncomputable def csIntegrand (θ : KineticProfileCutoff) (g : ℝ → ℝ) (δ ε : ℝ) : ℝ → ℝ :=
  fun s => θ.toFun (g s / δ) * Real.exp (-g s / ε)

private theorem csIntegrand_locallyLipschitz (θ : KineticProfileCutoff) {g : ℝ → ℝ}
    (hg : LocallyLipschitz g) (hg0 : ∀ s, 0 ≤ g s) {δ : ℝ} (hδ : 0 < δ) (ε : ℝ) :
    LocallyLipschitz (csIntegrand θ g δ ε) := by
  obtain ⟨K, hK⟩ := cutoffClamp_lipschitz θ
  have hdiv : LocallyLipschitz (fun t : ℝ => t / δ) :=
    ContDiff.locallyLipschitz (𝕂 := ℝ) (contDiff_id.div_const δ)
  have hneg : LocallyLipschitz (fun t : ℝ => -t / ε) :=
    ContDiff.locallyLipschitz (𝕂 := ℝ) (contDiff_id.neg.div_const ε)
  have h1 : LocallyLipschitz
      (fun s => θ.toFun (Set.projIcc (0 : ℝ) 2 (by norm_num) (g s / δ))) :=
    hK.locallyLipschitz.comp (hdiv.comp hg)
  have h2 : LocallyLipschitz (fun s => Real.exp (-g s / ε)) :=
    (ContDiff.locallyLipschitz (𝕂 := ℝ) Real.contDiff_exp).comp (hneg.comp hg)
  have h3 := locallyLipschitz_mul_real h1 h2
  convert h3 using 2 with s
  simp only [csIntegrand]
  rw [cutoffClamp_eq θ (div_nonneg (hg0 s) hδ.le)]

private theorem csIntegrand_eq_zero (θ : KineticProfileCutoff) {g : ℝ → ℝ} {δ ε : ℝ}
    (hδ : 0 < δ) {s : ℝ} (hs : 2 * δ ≤ g s) : csIntegrand θ g δ ε s = 0 := by
  simp only [csIntegrand]
  rw [θ.zero _ ((le_div_iff₀ hδ).2 hs), zero_mul]

private theorem locallyLipschitz_of_eventuallyEq {α β : Type*} [PseudoEMetricSpace α]
    [PseudoEMetricSpace β] {f : α → β}
    (h : ∀ x, ∃ g : α → β, LocallyLipschitz g ∧ f =ᶠ[𝓝 x] g) : LocallyLipschitz f := by
  intro x
  obtain ⟨g, hg, hfg⟩ := h x
  obtain ⟨K, t, ht, hK⟩ := hg x
  refine ⟨K, t ∩ {y | f y = g y}, inter_mem ht hfg, ?_⟩
  intro a ha b hb
  rw [ha.2, hb.2]
  exact hK ha.1 hb.1

private theorem deriv_eq_zero_of_const_left {f : ℝ → ℝ} {s c : ℝ} (h : ∀ t ≤ s, f t = c) :
    deriv f s = 0 := by
  by_cases hd : DifferentiableAt ℝ f s
  · have h1 := hd.hasDerivAt.hasDerivWithinAt (s := Iic s)
    have h0 : HasDerivWithinAt f 0 (Iic s) s :=
      (hasDerivWithinAt_const s (Iic s) c).congr (fun t ht => h t ht) (h s le_rfl)
    exact (uniqueDiffWithinAt_Iic s).eq_deriv _ h1 h0
  · exact deriv_zero_of_not_differentiableAt hd

private theorem deriv_eq_zero_of_const_right {f : ℝ → ℝ} {s c : ℝ} (h : ∀ t, s ≤ t → f t = c) :
    deriv f s = 0 := by
  by_cases hd : DifferentiableAt ℝ f s
  · have h1 := hd.hasDerivAt.hasDerivWithinAt (s := Ici s)
    have h0 : HasDerivWithinAt f 0 (Ici s) s :=
      (hasDerivWithinAt_const s (Ici s) c).congr (fun t ht => h t ht) (h s le_rfl)
    exact (uniqueDiffWithinAt_Ici s).eq_deriv _ h1 h0
  · exact deriv_zero_of_not_differentiableAt hd

/-- The derivative of the normalized primitive profile. -/
private theorem csF_deriv {φ : ℝ → ℝ} (hφ : Continuous φ) {a b : ℝ} (hab : a < b) (L : ℝ) :
    let f : ℝ → ℝ := fun s =>
      if s ∈ Ioo a b then (∫ t in s..b, φ t) / L else if s ≤ a then 1 else 0
    ∀ s, deriv f s = if s ∈ Ioo a b then -(φ s) / L else 0 := by
  intro f s
  by_cases hs : s ∈ Ioo a b
  · simp only [hs, ↓reduceIte]
    have hev : f =ᶠ[𝓝 s] fun t => (∫ u in t..b, φ u) / L := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
      simp only [f, ht, ↓reduceIte]
    have hd : HasDerivAt (fun t => ∫ u in t..b, φ u) (-φ s) s :=
      intervalIntegral.integral_hasDerivAt_left (hφ.intervalIntegrable _ _)
        (hφ.stronglyMeasurableAtFilter _ _) hφ.continuousAt
    exact ((hd.div_const L).congr_of_eventuallyEq hev).deriv
  · simp only [hs, ↓reduceIte]
    have hs' : s ≤ a ∨ b ≤ s := by
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hs
      exact hs
    rcases hs' with h | h
    · refine deriv_eq_zero_of_const_left (c := 1) fun t ht => ?_
      have h1 : t ∉ Ioo a b := fun h' => (not_lt.2 (ht.trans h)) h'.1
      simp only [f, h1, ht.trans h, ↓reduceIte]
    · refine deriv_eq_zero_of_const_right (c := 0) fun t ht => ?_
      have h1 : t ∉ Ioo a b := fun h' => (not_lt.2 (h.trans ht)) h'.2
      have h2 : ¬ t ≤ a := not_le.2 (hab.trans_le (h.trans ht))
      simp only [f, h1, h2, ↓reduceIte]

/-- The derivative of the primitive profile is locally Lipschitz when its integrand vanishes near
the two ends of the interval. -/
private theorem csProfile_locallyLipschitz {φ : ℝ → ℝ} (hφ : LocallyLipschitz φ) {a b : ℝ}
    (hab : a < b) (L : ℝ) (hza : ∀ᶠ s in 𝓝 a, φ s = 0) (hzb : ∀ᶠ s in 𝓝 b, φ s = 0) :
    LocallyLipschitz (fun s => if s ∈ Ioo a b then -(φ s) / L else 0) := by
  have hneg' : LocallyLipschitz (fun t : ℝ => -t / L) :=
    ContDiff.locallyLipschitz (𝕂 := ℝ) (contDiff_id.neg.div_const L)
  have hneg : LocallyLipschitz (fun s => -(φ s) / L) := hneg'.comp hφ
  refine locallyLipschitz_of_eventuallyEq fun x => ?_
  by_cases hx : x ∈ Ioo a b
  · refine ⟨_, hneg, ?_⟩
    filter_upwards [isOpen_Ioo.mem_nhds hx] with s hs
    simp only [hs, ↓reduceIte]
  · refine ⟨fun _ => 0, (LipschitzWith.const 0).locallyLipschitz, ?_⟩
    have hx' : x ≤ a ∨ b ≤ x := by
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
      exact hx
    have hz : ∀ᶠ s in 𝓝 x, φ s = 0 ∨ s ∉ Ioo a b := by
      rcases hx' with h | h
      · rcases h.lt_or_eq with h | h
        · filter_upwards [Iio_mem_nhds h] with s hs
          exact Or.inr fun h' => (not_lt.2 hs.le) h'.1
        · subst h
          filter_upwards [hza] with s hs
          exact Or.inl hs
      · rcases h.lt_or_eq with h | h
        · filter_upwards [Ioi_mem_nhds h] with s hs
          exact Or.inr fun h' => (not_lt.2 hs.le) h'.2
        · subst h
          filter_upwards [hzb] with s hs
          exact Or.inl hs
    filter_upwards [hz] with s hs
    rcases hs with hs | hs
    · by_cases hsI : s ∈ Ioo a b
      · simp only [hsI, ↓reduceIte, hs, neg_zero, zero_div]
      · simp only [hsI, ↓reduceIte]
    · simp only [hs, ↓reduceIte]

/-! ### The trial field -/

/-- The zero extension in `kineticCsField` is invisible: the field is the globally defined
chart-coordinate expression, because the profile derivative vanishes off `I` and `χ` vanishes
off `Y`. -/
private theorem csField_eq_smul {d : ℕ} (z n : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (I : Set ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (chi : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (fLong : ℝ → ℝ)
    (hchi : ∀ y, chi y ≠ 0 → y ∈ Y) (hf : ∀ s, s ∉ I → deriv fLong s = 0) :
    GKEK.Internal.Diffusive.kineticCsField z P I Y chi fLong n = fun v =>
      (chi (WithLp.ofLp (P.symm (v - z))).2 * deriv fLong (WithLp.ofLp (P.symm (v - z))).1) •
        n := by
  funext v
  unfold kineticCsField
  by_cases hv : v ∈ (fun c => z + P c) '' (WithLp.toLp 2 '' (I ×ˢ Y))
  · simp only [hv, ↓reduceIte]
  · simp only [hv, ↓reduceIte]
    symm
    rw [smul_eq_zero]
    left
    by_contra hne
    have h1 : chi (WithLp.ofLp (P.symm (v - z))).2 ≠ 0 := left_ne_zero_of_mul hne
    have h2 : deriv fLong (WithLp.ofLp (P.symm (v - z))).1 ≠ 0 := right_ne_zero_of_mul hne
    have hsI : (WithLp.ofLp (P.symm (v - z))).1 ∈ I := by
      by_contra h
      exact h2 (hf _ h)
    apply hv
    refine ⟨P.symm (v - z), ⟨(WithLp.ofLp (P.symm (v - z))), ⟨hsI, hchi _ h1⟩, ?_⟩, ?_⟩
    · simp
    · simp

/-- The chart coordinates of a phase point are locally Lipschitz. -/
private theorem chartCoord_locallyLipschitz {d : ℕ} (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) :
    LocallyLipschitz (fun v : GKEK.Phase d => (WithLp.ofLp (P.symm (v - z))).1) ∧
      LocallyLipschitz (fun v : GKEK.Phase d => (WithLp.ofLp (P.symm (v - z))).2) := by
  have h0 : LipschitzWith 1 (fun v : GKEK.Phase d => v - z) := by
    refine LipschitzWith.of_dist_le_mul fun v w => ?_
    simp
  have h1 : LipschitzWith _ (fun v : GKEK.Phase d => P.symm (v - z)) :=
    (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)).lipschitzWith.comp h0
  have h2 : LipschitzWith 1 (fun c : GKEK.Chart (2 * d - 1) => WithLp.ofLp c) :=
    WithLp.prod_lipschitzWith_ofLp 2 ℝ (EuclideanSpace ℝ (Fin (2 * d - 1)))
  exact ⟨(LipschitzWith.prod_fst.comp (h2.comp h1)).locallyLipschitz,
    (LipschitzWith.prod_snd.comp (h2.comp h1)).locallyLipschitz⟩

/-- For small `δ_ε`, the trial field of equation (cp:eq:kinetic-cs-field) is a locally Lipschitz,
compactly supported scalar multiple of the fixed direction `n`. -/
private theorem csField_structure {d : ℕ} (z n : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (I : Set ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (chi : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (θ : KineticProfileCutoff)
    (g : ℝ → ℝ) (δε : ℝ → ℝ) (ε sMinus sPlus rt : ℝ)
    (hg : LocallyLipschitz g) (hg0 : ∀ s, 0 ≤ g s) (hI : I = Ioo sMinus sPlus)
    (hlt : sMinus < sPlus) (hgm : g sMinus = 4 * rt) (hgp : g sPlus = 4 * rt)
    (hδ : 0 < δε ε) (hδr : δε ε < rt)
    (hchi : ContDiff ℝ ∞ chi ∧ HasCompactSupport chi ∧ tsupport chi ⊆ Y) :
    ∃ c : GKEK.Phase d → ℝ, LocallyLipschitz c ∧ HasCompactSupport c ∧
      GKEK.Internal.Diffusive.kineticCsField z P I Y chi
        (kineticCsProfileTerms θ g δε I sMinus sPlus ε).2.2 n = fun v => c v • n := by
  subst hI
  set φ : ℝ → ℝ := csIntegrand θ g (δε ε) ε with hφdef
  set L : ℝ := ∫ s in Ioo sMinus sPlus, φ s with hL
  have hφl : LocallyLipschitz φ := csIntegrand_locallyLipschitz θ hg hg0 hδ ε
  have hder := csF_deriv hφl.continuous hlt L
  have hfdef : (kineticCsProfileTerms θ g δε (Ioo sMinus sPlus) sMinus sPlus ε).2.2 =
      fun s => if s ∈ Ioo sMinus sPlus then (∫ t in s..sPlus, φ t) / L
        else if s ≤ sMinus then 1 else 0 := by
    classical
    funext s
    simp only [kineticCsProfileTerms]
    split_ifs <;> rfl
  have hzero : ∀ {e : ℝ}, g e = 4 * rt → ∀ᶠ s in 𝓝 e, φ s = 0 := by
    intro e he
    have hc : ∀ᶠ s in 𝓝 e, 2 * δε ε < g s := by
      refine hg.continuous.continuousAt.eventually (lt_mem_nhds ?_)
      rw [he]
      linarith
    filter_upwards [hc] with s hs
    exact csIntegrand_eq_zero θ hδ hs.le
  have hw := csProfile_locallyLipschitz hφl hlt L (hzero hgm) (hzero hgp)
  obtain ⟨hchic, hchicomp, hchiY⟩ := hchi
  have hcoord := chartCoord_locallyLipschitz z P
  let c : GKEK.Phase d → ℝ := fun v =>
    chi (WithLp.ofLp (P.symm (v - z))).2 *
      (if (WithLp.ofLp (P.symm (v - z))).1 ∈ Ioo sMinus sPlus then
        -(φ (WithLp.ofLp (P.symm (v - z))).1) / L else 0)
  refine ⟨c, ?_, ?_, ?_⟩
  · exact locallyLipschitz_mul_real
      ((ContDiff.locallyLipschitz (𝕂 := ℝ) (hchic.of_le (by simp))).comp hcoord.2)
      (hw.comp hcoord.1)
  · have hcont : Continuous (WithLp.toLp 2 : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) →
        GKEK.Chart (2 * d - 1)) := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ _).symm.continuous
    have hK : IsCompact ((fun c => z + P c) ''
        (WithLp.toLp 2 '' (Icc sMinus sPlus ×ˢ tsupport chi))) :=
      ((isCompact_Icc.prod hchicomp).image hcont).image (continuous_const.add P.continuous)
    refine HasCompactSupport.of_support_subset_isCompact hK ?_
    intro v hv
    have h1 : chi (WithLp.ofLp (P.symm (v - z))).2 ≠ 0 := left_ne_zero_of_mul hv
    have h2 : (if (WithLp.ofLp (P.symm (v - z))).1 ∈ Ioo sMinus sPlus then
        -(φ (WithLp.ofLp (P.symm (v - z))).1) / L else 0) ≠ 0 := right_ne_zero_of_mul hv
    have hsI : (WithLp.ofLp (P.symm (v - z))).1 ∈ Ioo sMinus sPlus := by
      by_contra h
      exact h2 (by simp only [h, ↓reduceIte])
    refine ⟨P.symm (v - z), ⟨WithLp.ofLp (P.symm (v - z)),
      ⟨⟨hsI.1.le, hsI.2.le⟩, subset_tsupport _ h1⟩, by simp⟩, by simp⟩
  · have hder' : ∀ s, deriv (kineticCsProfileTerms θ g δε (Ioo sMinus sPlus) sMinus sPlus ε).2.2
        s = if s ∈ Ioo sMinus sPlus then -(φ s) / L else 0 := by
      rw [hfdef]
      exact hder
    rw [csField_eq_smul z n P (Ioo sMinus sPlus) Y chi _
      (fun y hy => hchiY (subset_tsupport _ hy))
      (fun s hs => by rw [hder' s]; simp only [hs, ↓reduceIte])]
    funext v
    simp only [c, hder']

/-! ### The two currents -/

private theorem gibbsDensity_locallyLipschitz {d : ℕ} {U : GKEK.Pos d → ℝ}
    (hU : LocallyLipschitz U) (ε : ℝ) : LocallyLipschitz (GKEK.gibbsDensity U ε) := by
  have hof : LipschitzWith 1 (WithLp.ofLp : GKEK.Phase d → GKEK.Pos d × GKEK.Pos d) :=
    WithLp.prod_lipschitzWith_ofLp 2 (GKEK.Pos d) (GKEK.Pos d)
  have hq : LocallyLipschitz (fun x : GKEK.Phase d => x.q) :=
    (LipschitzWith.prod_fst.comp hof).locallyLipschitz
  have hp : LocallyLipschitz (fun x : GKEK.Phase d => x.p) :=
    (LipschitzWith.prod_snd.comp hof).locallyLipschitz
  have hn : LocallyLipschitz (fun v : GKEK.Pos d => ‖v‖ ^ 2 / 2) :=
    ContDiff.locallyLipschitz (𝕂 := ℝ) ((contDiff_norm_sq ℝ).div_const 2)
  have hexp : LocallyLipschitz (fun t : ℝ => Real.exp (-t / ε)) :=
    ContDiff.locallyLipschitz (𝕂 := ℝ) (Real.contDiff_exp.comp (contDiff_id.neg.div_const ε))
  exact hexp.comp ((hU.comp hq).add (hn.comp hp))

private theorem Mγ_smul_phase {d : ℕ} (γ a : ℝ) (x : GKEK.Phase d) :
    GKEK.Mγ γ (a • x) = a • GKEK.Mγ γ x := by
  unfold GKEK.Mγ GKEK.Phase.mk GKEK.Phase.p GKEK.Phase.q
  apply WithLp.ofLp_injective 2
  ext <;> simp [smul_add]
  ring

private theorem adjCurrent_smul_phase {d : ℕ} (γ a : ℝ) (x : GKEK.Phase d) :
    GKEK.Phase.mk (-(a • x).p) ((a • x).q + γ • (a • x).p) =
      a • GKEK.Phase.mk (-x.p) (x.q + γ • x.p) := by
  unfold GKEK.Phase.mk GKEK.Phase.p GKEK.Phase.q
  apply WithLp.ofLp_injective 2
  ext <;> simp [smul_add]
  ring

/-- A fixed vector times a locally Lipschitz, compactly supported coefficient is a locally
Lipschitz, compactly supported field. -/
private theorem current_regular {d : ℕ} (e : GKEK.Phase d) {ρ c : GKEK.Phase d → ℝ}
    (hρ : LocallyLipschitz ρ) (hc : LocallyLipschitz c) (hcs : HasCompactSupport c) :
    LocallyLipschitz (fun v => (ρ v * c v) • e) ∧ HasCompactSupport (fun v => (ρ v * c v) • e) := by
  have hsm : LocallyLipschitz (fun t : ℝ => t • e) :=
    ContDiff.locallyLipschitz (𝕂 := ℝ) (contDiff_id.smul contDiff_const)
  refine ⟨hsm.comp (locallyLipschitz_mul_real hρ hc), ?_⟩
  exact (hcs.mul_left (f := ρ)).comp_left (g := fun t : ℝ => t • e) (zero_smul ℝ e)


/-! ### The main statement -/

-- The statement is kept verbatim; its source spacing and line length are kept.
set_option linter.unusedVariables false in
set_option linter.style.whitespace false in
set_option linter.style.longLine false in
/-- Equation (cp:eq:kinetic-cs-pairings). For all sufficiently small positive temperatures, the two
currents `ρ_ε M_γ x_ε` and `ρ_ε M_γᵀ x_ε` built from the exact trial field `kineticCsField` have
locally integrable weak divergences with the weak-divergence identity against phase tests, both
divergences are integrable, and so are their products with the selected forward potential `h_ε`. The
pairings `P_ε` and `Q_ε` are then the (genuine) integrals `-ε ∫ h_ε div F` and `-ε ∫ h_ε div Fadj`.
-/
theorem kineticCsPairingDefinitions {d : ℕ} (hd : Module.finrank ℝ (GKEK.Phase d)=(2*d-1)+1) (U : GKEK.Pos d → ℝ) (γ a : ℝ) (hγ : 0<γ) (qa qb : GKEK.Pos d) (hStanding : GKEK.Standing U qa qb) (lam : ℝ) (hLevel : GKEK.IsLevel U qa qb lam) (A B : Set (GKEK.Phase d)) (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B) (hAB : Disjoint A B) (z n : GKEK.Phase d) (E : EuclideanSpace ℝ (Fin (2*d-1)) →ₗᵢ[ℝ] GKEK.Phase d) (P : GKEK.Chart (2*d-1) ≃L[ℝ] GKEK.Phase d) (Hstar rstar : ℝ) (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2*d-1)))) (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY) (hTerminalPlacement : Disjoint (A∪B) (closure ((fun c => z+P c) '' ((WithLp.toLp 2) '' (IY.1×ˢIY.2)))) ∧ ∀ x∈A∪B, GKEK.ham U x≤Hstar-rstar) (etaA etaB : ℝ → Measure (GKEK.Phase d)) (hSource : ∀ ε, 0<ε → GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) (etaA ε) (etaB ε)) (rtilde : ℝ) (hScale : 0<rtilde ∧ 100*rtilde<rstar) (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2*d-1)))) (phi₀ : ℝ → ℝ) (scMinus scPlus : ℝ) (N : Set (GKEK.Phase d)) (hAccess : GKEK.Internal.Diffusive.AccessGeometry U z P (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle) (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) rtilde Hstar I Y N A B phi₀ scMinus scPlus) (hIY : I={s | (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle) s<4*rtilde} ∧ Y={y | (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) y<rtilde}) (theta : GKEK.Internal.Diffusive.KineticProfileCutoff) (sMinus sPlus : ℝ) (hEnds : I=Set.Ioo sMinus sPlus ∧ (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle) sMinus=4*rtilde ∧ (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle) sPlus=4*rtilde) (chi : EuclideanSpace ℝ (Fin (2*d-1)) → ℝ) (hchi : ContDiff ℝ ∞ chi ∧ HasCompactSupport chi ∧ tsupport chi⊆Y ∧ (∀ y, chi y∈Set.Icc (0:ℝ) 1) ∧ (∀ y, (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) y≤rtilde/2 → chi y=1) ∧ (∀ y, 3*rtilde/4≤(GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) y → chi y=0))  : ∃ ε₀ : ℝ, 0<ε₀ ∧ ∀ ε, 0<ε → ε<ε₀ → let fLong := (GKEK.Internal.Diffusive.kineticCsProfileTerms theta (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle) (GKEK.Internal.Diffusive.selectedSaddleDefectScale hSaddle) I sMinus sPlus ε).2.2; let x := GKEK.Internal.Diffusive.kineticCsField z P I Y chi fLong n; let h := GKEK.Internal.Wells.selectedForwardPotential U γ ε A B; let F := fun v => GKEK.gibbsDensity U ε v • GKEK.Mγ γ (x v); let Fadj := fun v => GKEK.gibbsDensity U ε v • GKEK.Phase.mk (-(x v).p) ((x v).q+γ • (x v).p); let divF := GKEK.Internal.Assembly.weakPhaseDivergence F; let divAdj := GKEK.Internal.Assembly.weakPhaseDivergence Fadj; ∃ P Q : ℝ, P=-ε*∫ v, h v*divF v ∂volume ∧ Q=-ε*∫ v, h v*divAdj v ∂volume ∧ GKEK.Internal.Assembly.HasWeakPhaseDivergence F divF ∧ Integrable divF volume ∧ Integrable (fun v => h v*divF v) volume ∧ GKEK.Internal.Assembly.HasWeakPhaseDivergence Fadj divAdj ∧ Integrable divAdj volume ∧ Integrable (fun v => h v*divAdj v) volume := by
  classical
  have hU : LocallyLipschitz U := hStanding.lip
  obtain ⟨-, hgconv, -, hg0⟩ := selectedSaddleProfileAssumptions hSaddle
  obtain ⟨-, hg00, -, -⟩ := selectedSaddleProfileTail4 hSaddle
  have hglip : LocallyLipschitz (selectedSaddleLongitudinalProfile hSaddle) :=
    locallyLipschitzOn_univ.1 (hgconv.locallyLipschitzOn isOpen_univ)
  obtain ⟨hdpos, -, hdlim, -⟩ := selectedSaddleDefectScale_spec hSaddle
  have hrt : 0 < rtilde := hScale.1
  have hlt : sMinus < sPlus := by
    have h0 : (0 : ℝ) ∈ I := by
      rw [hIY.1]
      change selectedSaddleLongitudinalProfile hSaddle 0 < 4 * rtilde
      rw [hg00]
      linarith
    rw [hEnds.1] at h0
    exact h0.1.trans h0.2
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), selectedSaddleDefectScale hSaddle ε < rtilde :=
    hdlim.eventually (gt_mem_nhds hrt)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  refine ⟨u, hu, fun ε hε hεu => ?_⟩
  intro fLong x h F Fadj divF divAdj
  obtain ⟨c, hcl, hcs, hxc⟩ := csField_structure z n P I Y chi theta
    (selectedSaddleLongitudinalProfile hSaddle) (selectedSaddleDefectScale hSaddle) ε sMinus sPlus
    rtilde hglip hg0 hEnds.1 hlt hEnds.2.1 hEnds.2.2 (hdpos ε hε) (hsub ⟨hε, hεu⟩)
    ⟨hchi.1, hchi.2.1, hchi.2.2.1⟩
  have hx : x = fun v => c v • n := hxc
  have hρ := gibbsDensity_locallyLipschitz hU ε
  have hF : F = fun v => (GKEK.gibbsDensity U ε v * c v) • GKEK.Mγ γ n := by
    funext v
    simp only [F, hx, Mγ_smul_phase, smul_smul]
  have hFadj : Fadj = fun v =>
      (GKEK.gibbsDensity U ε v * c v) • GKEK.Phase.mk (-n.p) (n.q + γ • n.p) := by
    funext v
    simp only [Fadj, hx, adjCurrent_smul_phase, smul_smul]
  obtain ⟨hFl, hFc⟩ := current_regular (GKEK.Mγ γ n) hρ hcl hcs
  obtain ⟨hAl, hAc⟩ := current_regular (GKEK.Phase.mk (-n.p) (n.q + γ • n.p)) hρ hcl hcs
  rw [← hF] at hFl hFc
  rw [← hFadj] at hAl hAc
  obtain ⟨hFw, hFi⟩ := GKEK.Internal.Assembly.hasWeakPhaseDivergence_of_locallyLipschitz F hFl hFc
  obtain ⟨hAw, hAi⟩ :=
    GKEK.Internal.Assembly.hasWeakPhaseDivergence_of_locallyLipschitz Fadj hAl hAc
  obtain ⟨hmeas, hbd⟩ := selectedForward_measurable_bounded U γ ε A B
  have hbd' : ∀ᵐ v ∂volume, ‖h v‖ ≤ 1 := Filter.Eventually.of_forall fun v => by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(hbd v).1], (hbd v).2⟩
  exact ⟨_, _, rfl, rfl, hFw, hFi, hFi.bdd_mul hmeas.aestronglyMeasurable hbd', hAw, hAi,
    hAi.bdd_mul hmeas.aestronglyMeasurable hbd'⟩

end GKEK.Internal.Diffusive
