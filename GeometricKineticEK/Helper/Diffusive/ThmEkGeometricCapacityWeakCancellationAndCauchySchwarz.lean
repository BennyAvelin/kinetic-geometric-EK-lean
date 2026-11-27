/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
public import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Helper.Diffusive.Defs
public import GeometricKineticEK.Helper.Assembly.Defs
public import GeometricKineticEK.Helper.Wells.Defs
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsPairings
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsP
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsQ
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsNorm
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsIdentitiesSmoothIdentities

/-!
# Weak cancellation and Cauchy--Schwarz for the kinetic trial field

The weak cancellation and cauchy schwarz step in the proof of Theorem (thm:ek-geometric-capacity).
The two weak pairings `P_ε`, `Q_ε` are added before they are estimated; the sum is the momentum
pairing `2γε ∫ ρ_ε (x_ε)_p · ∇ₚ h_ε`, which Cauchy--Schwarz bounds by the model norm and the
Dirichlet energy `c_ε`.

The private prelude below copies, with the same statements, the Lipschitz-regularity lemmas of the
trial field from `CpEqKineticCsPairings` (the originals are private to that module).
-/

@[expose] public section

namespace GKEK.Internal.Diffusive

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal ContDiff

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


local instance instWeakCancellationContinuousSMulPhase {d : ℕ} :
    ContinuousSMul ℝ (GKEK.Phase d) := IsBoundedSMul.continuousSMul

local instance instWeakCancellationContinuousSMulChart {m : ℕ} :
    ContinuousSMul ℝ (GKEK.Chart m) := IsBoundedSMul.continuousSMul

/-! ### Weak momentum derivatives

Adapted from `Wells.ThmPoissonFlatnessWeightedLogTest.WeakMomentumFDeriv`, where the originals are
private. -/

private theorem wcWeak_locallyMemLpOn_to_locallyIntegrableOn
    {d : ℕ} (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (f : GKEK.Phase d → ℝ)
    (hf : GKEK.LocallyMemLpOn volume D f) :
    LocallyIntegrableOn f D volume := by
  rw [locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  have hmem := hf K hK hKD
  have hKfinite : volume K < (⊤ : ℝ≥0∞) := hK.measure_lt_top
  let wcWeakFiniteRestrict :
      IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hKfinite⟩
  exact hmem.integrable (by norm_num)

private noncomputable def wcWeakEmbedding {d : ℕ} :
    GKEK.Pos d →L[ℝ] GKEK.Phase d := by
  let E := WithLp.prodContinuousLinearEquiv (2 : ℝ≥0∞) ℝ
    (GKEK.Pos d) (GKEK.Pos d)
  exact E.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))

private theorem wcWeakEmbedding_apply {d : ℕ}
    (p : GKEK.Pos d) :
    wcWeakEmbedding p = GKEK.Phase.mk 0 p := by
  simp [wcWeakEmbedding, GKEK.Phase.mk,
    WithLp.prodContinuousLinearEquiv_symm_apply]

private theorem wcWeakMomentumSlice_hasFDeriv {d : ℕ}
    (q p : GKEK.Pos d) :
    HasFDerivAt (fun y : GKEK.Pos d => GKEK.Phase.mk q y)
      wcWeakEmbedding p := by
  have h := (wcWeakEmbedding (d := d)).hasFDerivAt (x := p)
  convert h.add_const (GKEK.Phase.mk q 0) using 1
  funext y
  rw [wcWeakEmbedding_apply]
  simp only [GKEK.Phase.mk]
  change WithLp.toLp 2 (q, y) =
    WithLp.toLp 2 (0, y) + WithLp.toLp 2 (q, 0)
  rw [← WithLp.toLp_add]
  congr 1
  ext <;> simp

private theorem wcWeak_phaseMomentumPartial_eq_fderiv
    {d : ℕ} (φ : GKEK.Phase d → ℝ) (i : Fin d) (x : GKEK.Phase d)
    (hφ : DifferentiableAt ℝ φ x) :
    GKEK.phaseMomentumPartial φ i x =
      fderiv ℝ φ x (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
  have hE := wcWeakMomentumSlice_hasFDeriv x.q x.p
  have hpoint : GKEK.Phase.mk x.q x.p = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp (2 : ℝ≥0∞) x
  have hφx : DifferentiableAt ℝ φ (GKEK.Phase.mk x.q x.p) := by
    simpa only [hpoint] using hφ
  have hcomp := hφx.hasFDerivAt.comp x.p hE
  have hderiv := hcomp.fderiv
  have hderiv' :
      fderiv ℝ (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p =
        fderiv ℝ φ (GKEK.Phase.mk x.q x.p) ∘L
          wcWeakEmbedding := by
    simpa only [Function.comp_def] using hderiv
  calc
    GKEK.phaseMomentumPartial φ i x =
        fderiv ℝ (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p
          (EuclideanSpace.single i 1) := rfl
    _ = fderiv ℝ φ (GKEK.Phase.mk x.q x.p)
          (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
      rw [hderiv']
      simp [wcWeakEmbedding_apply]

/-- A weak momentum gradient component is a weak line derivative in the momentum direction. -/
private theorem wc_hasWeakLine {d : ℕ} {h : GKEK.Phase d → ℝ} {g : GKEK.Phase d → GKEK.Pos d}
    (hg : GKEK.HasWeakMomentumGradientOn Set.univ h g) (i : Fin d) :
    TauCeti.HasWeakLineDerivOn volume
      (⟨Set.univ, isOpen_univ⟩ : TopologicalSpace.Opens (GKEK.Phase d)) h (fun x => g x i)
      (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
  classical
  let v : GKEK.Phase d := GKEK.Phase.mk 0 (EuclideanSpace.single i 1)
  have hhint : LocallyIntegrableOn h Set.univ volume :=
    wcWeak_locallyMemLpOn_to_locallyIntegrableOn Set.univ isOpen_univ h hg.2.2.1
  have hHiLp : GKEK.LocallyMemLpOn volume Set.univ (fun x => g x i) := by
    intro K hK hKU
    exact (hg.2.2.2.1 K hK hKU).continuousLinearMap_comp
      (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hHiint : LocallyIntegrableOn (fun x => g x i) Set.univ volume :=
    wcWeak_locallyMemLpOn_to_locallyIntegrableOn Set.univ isOpen_univ _ hHiLp
  apply (TauCeti.hasWeakLineDerivOn_iff hhint hHiint).2
  intro φ hφ hφc hφsupp
  have htest : GKEK.IsPhaseTest φ := ⟨hφ, hφc⟩
  have hId := hg.2.2.2.2 φ htest (Set.subset_univ _) i
  have hpartial (x : GKEK.Phase d) :
      GKEK.phaseMomentumPartial φ i x = fderiv ℝ φ x v :=
    wcWeak_phaseMomentumPartial_eq_fderiv φ i x ((hφ.differentiable (by norm_num)).differentiableAt)
  have hline' (x : GKEK.Phase d) : lineDeriv ℝ φ x v = fderiv ℝ φ x v :=
    (hφ.differentiable (by norm_num) x).lineDeriv_eq_fderiv
  simp only [MeasureTheory.setIntegral_univ] at hId ⊢
  calc
    ∫ x, lineDeriv ℝ φ x v • h x ∂volume =
        ∫ x, h x * GKEK.phaseMomentumPartial φ i x ∂volume := by
          apply integral_congr_ae
          filter_upwards with x
          rw [hline' x, hpartial x]
          ring
    _ = -∫ x, φ x • g x i ∂volume := by
          rw [hId]
          congr 1
          apply integral_congr_ae
          filter_upwards with x
          simp only [smul_eq_mul]
          ring

/-- A locally Lipschitz function with compact support has a bounded Fréchet derivative. -/
private theorem wc_fderiv_bound {d : ℕ} {ψ : GKEK.Phase d → ℝ} (hψ : LocallyLipschitz ψ)
    (hc : HasCompactSupport ψ) : ∃ C : ℝ, ∀ x, ‖fderiv ℝ ψ x‖ ≤ C := by
  have hS : IsCompact (tsupport ψ) := hc
  have hT : IsCompact (Metric.cthickening 1 (tsupport ψ)) := hS.cthickening
  obtain ⟨C, hC⟩ := hψ.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hT
  refine ⟨C, fun x => ?_⟩
  by_cases hx : x ∈ tsupport ψ
  · refine norm_fderiv_le_of_lipschitzOn ℝ ?_ hC
    refine mem_of_superset (Metric.isOpen_thickening.mem_nhds
      (Metric.self_subset_thickening (δ := 1) (by norm_num) _ hx))
      (Metric.thickening_subset_cthickening 1 _)
  · rw [fderiv_of_notMem_tsupport ℝ hx]
    simp

/-- The integral of a weak line derivative that vanishes off a compact set is zero. -/
private theorem wc_integral_eq_zero {d : ℕ} {u u' : GKEK.Phase d → ℝ} {v : GKEK.Phase d}
    {S : Set (GKEK.Phase d)} (hS : IsCompact S)
    (hw : TauCeti.HasWeakLineDerivOn volume
      (⟨Set.univ, isOpen_univ⟩ : TopologicalSpace.Opens (GKEK.Phase d)) u u' v)
    (hu : ∀ x, x ∉ S → u x = 0) (hu' : ∀ x, x ∉ S → u' x = 0) :
    ∫ x, u' x ∂volume = 0 := by
  obtain ⟨r, hr⟩ := hS.isBounded.subset_closedBall (0 : GKEK.Phase d)
  let R : ℝ := max r 0 + 1
  have hRpos : 0 < R := by positivity
  let b : ContDiffBump (0 : GKEK.Phase d) := ⟨R, R + 1, hRpos, by linarith⟩
  have hSb : S ⊆ Metric.ball (0 : GKEK.Phase d) R := fun x hx => by
    have := hr hx
    rw [Metric.mem_closedBall] at this
    rw [Metric.mem_ball]
    have : r ≤ max r 0 := le_max_left _ _
    linarith [‹dist x 0 ≤ r›]
  have hb1 : ∀ x ∈ S, b x = 1 := fun x hx =>
    b.one_of_mem_closedBall (Metric.ball_subset_closedBall (hSb hx))
  have hb0 : ∀ x ∈ S, lineDeriv ℝ (b : GKEK.Phase d → ℝ) x v = 0 := by
    intro x hx
    have hev : (b : GKEK.Phase d → ℝ) =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds (hSb hx)) fun y hy =>
        b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    have hdiff : DifferentiableAt ℝ (b : GKEK.Phase d → ℝ) x :=
      (b.contDiff (n := 1)).differentiable (by simp) x
    rw [hdiff.lineDeriv_eq_fderiv, hev.fderiv_eq]
    simp
  have key := hw.integral_lineDeriv_smul_eq_neg_integral_smul
    ⟨b, b.contDiff, b.hasCompactSupport, Set.subset_univ _⟩
  simp only [TestFunction.coe_mk] at key
  have hL : ∫ x, lineDeriv ℝ (b : GKEK.Phase d → ℝ) x v • u x ∂volume = 0 := by
    have : ∀ x, lineDeriv ℝ (b : GKEK.Phase d → ℝ) x v • u x = 0 := fun x => by
      by_cases hx : x ∈ S
      · rw [hb0 x hx, smul_eq_mul, zero_mul]
      · rw [hu x hx, smul_zero]
    simp only [this, integral_zero]
  have hR : ∫ x, (b : GKEK.Phase d → ℝ) x • u' x ∂volume = ∫ x, u' x ∂volume := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change b x • u' x = u' x
    by_cases hx : x ∈ S
    · rw [hb1 x hx, one_smul]
    · rw [hu' x hx, smul_zero]
  rw [hL, hR] at key
  linarith

/-- A bounded measurable function supported in a compact set times a function that is `L²` on that
set is integrable. -/
private theorem wc_integrable_mul {d : ℕ} {S : Set (GKEK.Phase d)} (hS : IsCompact S)
    {f k : GKEK.Phase d → ℝ} (hf : AEStronglyMeasurable f volume) {C : ℝ}
    (hfC : ∀ x, ‖f x‖ ≤ C) (hfS : ∀ x, x ∉ S → f x = 0)
    (hk : MemLp k (2 : ℝ≥0∞) (volume.restrict S)) :
    Integrable (fun x => f x * k x) volume := by
  have hfin : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hS.measure_lt_top⟩
  have h1 : Integrable k (volume.restrict S) := hk.integrable (by norm_num)
  have h2 : Integrable (fun x => f x * k x) (volume.restrict S) :=
    h1.bdd_mul (c := C) hf.restrict (Filter.Eventually.of_forall hfC)
  have hsupp : Function.support (fun x => f x * k x) ⊆ S := by
    intro x hx
    by_contra hxS
    exact hx (by simp [hfS x hxS])
  exact (integrableOn_iff_integrable_of_support_subset hsupp).mp h2

/-- `h · ∂_v ψ` is integrable for a locally Lipschitz compactly supported `ψ`. -/
private theorem wc_integrable_h_fderiv {d : ℕ} {h : GKEK.Phase d → ℝ}
    (hh : GKEK.LocallyMemLpOn volume Set.univ h) {ψ : GKEK.Phase d → ℝ}
    (hψ : LocallyLipschitz ψ) (hc : HasCompactSupport ψ) (v : GKEK.Phase d) :
    Integrable (fun x => fderiv ℝ ψ x v * h x) volume := by
  obtain ⟨C, hC⟩ := wc_fderiv_bound hψ hc
  have hS : IsCompact (tsupport ψ) := hc
  exact wc_integrable_mul hS ((measurable_fderiv_apply_const ℝ ψ v).aestronglyMeasurable)
    (C := C * ‖v‖)
    (fun x => (fderiv ℝ ψ x).le_opNorm v |>.trans
      (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg v)))
    (fun x hx => by simp [fderiv_of_notMem_tsupport ℝ hx])
    (hh _ hS (Set.subset_univ _))

/-- `ψ · k` is integrable for a continuous compactly supported `ψ` and `k` locally `L²`. -/
private theorem wc_integrable_psi_mul {d : ℕ} {k : GKEK.Phase d → ℝ}
    (hk : GKEK.LocallyMemLpOn volume Set.univ k) {ψ : GKEK.Phase d → ℝ}
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun x => ψ x * k x) volume := by
  obtain ⟨Cψ, hCψ⟩ := hψ.bounded_above_of_compact_support hc
  have hS : IsCompact (tsupport ψ) := hc
  exact wc_integrable_mul hS hψ.aestronglyMeasurable (C := Cψ) hCψ
    (fun x hx => image_eq_zero_of_notMem_tsupport hx) (hk _ hS (Set.subset_univ _))

/-- The `i`th component of a locally `L²` momentum gradient is locally `L²`. -/
private theorem wc_component_memLp {d : ℕ} {h : GKEK.Phase d → ℝ} {g : GKEK.Phase d → GKEK.Pos d}
    (hg : GKEK.HasWeakMomentumGradientOn Set.univ h g) (i : Fin d) :
    GKEK.LocallyMemLpOn volume Set.univ (fun x => g x i) := fun K hK hKU =>
  (hg.2.2.2.1 K hK hKU).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)

/-- Integration by parts of a weak momentum gradient against a locally Lipschitz compactly
supported test function. -/
private theorem wc_ibp_lipschitz {d : ℕ} {h : GKEK.Phase d → ℝ} {g : GKEK.Phase d → GKEK.Pos d}
    (hg : GKEK.HasWeakMomentumGradientOn Set.univ h g) {ψ : GKEK.Phase d → ℝ}
    (hψ : LocallyLipschitz ψ) (hc : HasCompactSupport ψ) (i : Fin d) :
    ∫ x, h x * fderiv ℝ ψ x (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) ∂volume =
      -∫ x, g x i * ψ x ∂volume := by
  classical
  let Ω : TopologicalSpace.Opens (GKEK.Phase d) := ⟨Set.univ, isOpen_univ⟩
  let v : GKEK.Phase d := GKEK.Phase.mk 0 (EuclideanSpace.single i 1)
  obtain ⟨C, hC⟩ := wc_fderiv_bound hψ hc
  have hψw : TauCeti.HasWeakLineDerivOn volume Ω ψ (fun x => fderiv ℝ ψ x v) v :=
    TauCeti.hasWeakFDerivOn_iff.mp hψ.locallyLipschitzOn.hasWeakFDerivOn_fderiv v
  have hhw := wc_hasWeakLine hg i
  have hfp : ∀ K, IsCompact K → K ⊆ (Ω : Set (GKEK.Phase d)) →
      MemLp ψ (2 : ℝ≥0∞) (volume.restrict K) := fun K _ _ =>
    (hψ.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hc).mono_measure
      Measure.restrict_le_self
  have hf'p : ∀ K, IsCompact K → K ⊆ (Ω : Set (GKEK.Phase d)) →
      MemLp (fun x => fderiv ℝ ψ x v) (2 : ℝ≥0∞) (volume.restrict K) := by
    intro K hK _
    have hfin : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    refine MemLp.of_bound (C := C * ‖v‖) ?_ ?_
    · exact ((measurable_fderiv_apply_const ℝ ψ v)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x => ?_
      calc ‖fderiv ℝ ψ x v‖ ≤ ‖fderiv ℝ ψ x‖ * ‖v‖ := (fderiv ℝ ψ x).le_opNorm v
        _ ≤ C * ‖v‖ := mul_le_mul_of_nonneg_right (hC x) (norm_nonneg v)
  have hgq : ∀ K, IsCompact K → K ⊆ (Ω : Set (GKEK.Phase d)) →
      MemLp h (2 : ℝ≥0∞) (volume.restrict K) := fun K hK hKU => hg.2.2.1 K hK hKU
  have hg'q : ∀ K, IsCompact K → K ⊆ (Ω : Set (GKEK.Phase d)) →
      MemLp (fun x => g x i) (2 : ℝ≥0∞) (volume.restrict K) := fun K hK hKU =>
    (hg.2.2.2.1 K hK hKU).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hprod := hψw.bilin_of_memLp (ContinuousLinearMap.mul ℝ ℝ) (p := 2) (p' := 2) (q := 2)
    (q' := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [ENNReal.inv_two_add_inv_two]) (by rw [ENNReal.inv_two_add_inv_two])
    (by rw [ENNReal.inv_two_add_inv_two]) hhw hfp hf'p hgq hg'q
  have hS : IsCompact (tsupport ψ) := hc
  have hzero := wc_integral_eq_zero hS hprod
    (fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx])
    (fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx])
  have hI1 : Integrable (fun x => fderiv ℝ ψ x v * h x) volume :=
    wc_integrable_h_fderiv hg.2.2.1 hψ hc v
  have hI2 : Integrable (fun x => ψ x * g x i) volume :=
    wc_integrable_psi_mul (wc_component_memLp hg i) hψ.continuous hc
  have hsum : ∫ x, (fderiv ℝ ψ x v * h x + ψ x * g x i) ∂volume = 0 := hzero
  rw [integral_add hI1 hI2] at hsum
  have e1 : ∫ x, h x * fderiv ℝ ψ x v ∂volume = ∫ x, fderiv ℝ ψ x v * h x ∂volume := by
    simp_rw [mul_comm]
  have e2 : ∫ x, g x i * ψ x ∂volume = ∫ x, ψ x * g x i ∂volume := by
    simp_rw [mul_comm]
  rw [e1, e2]
  linarith

/-! ### The sum of the two weak pairings -/

/-- At a differentiability point, the divergence of a scalar multiple of a fixed vector is its
directional derivative in that vector (copied from `CpEqKineticCsPathIbp`, where it is private). -/
private theorem wc_wd_smul_const_at {d : ℕ} (q : GKEK.Phase d → ℝ)
    (e x : GKEK.Phase d) (hq : DifferentiableAt ℝ q x) :
    GKEK.Internal.Assembly.weakPhaseDivergence (fun v => q v • e) x =
      fderiv ℝ q x e := by
  let b := stdOrthonormalBasis ℝ (GKEK.Phase d)
  have hF : fderiv ℝ (fun v => q v • e) x = (fderiv ℝ q x).smulRight e := by
    exact fderiv_smul_const hq e
  rw [GKEK.Internal.Assembly.weakPhaseDivergence, hF]
  change ∑ i, inner ℝ (b i) ((fderiv ℝ q x (b i)) • e) = fderiv ℝ q x e
  calc
    _ = ∑ i, fderiv ℝ q x (b i) * inner ℝ (b i) e := by
      simp [inner_smul_right]
    _ = fderiv ℝ q x (∑ i, inner ℝ (b i) e • b i) := by
      rw [map_sum]
      simp [map_smul, mul_comm]
    _ = fderiv ℝ q x e := by rw [b.sum_repr']

/-- A pure momentum vector is the combination of the momentum basis directions. -/
private theorem wc_mk_zero_sum {d : ℕ} (w : GKEK.Pos d) :
    GKEK.Phase.mk 0 w = ∑ i, w i • GKEK.Phase.mk 0 (EuclideanSpace.single i (1 : ℝ)) := by
  have hw : w = ∑ i, w i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  rw [← wcWeakEmbedding_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, wcWeakEmbedding_apply]

/-- The sum of the forward and adjoint current vectors is the momentum vector `2γ n_p`. -/
private theorem wc_current_sum {d : ℕ} (γ : ℝ) (n : GKEK.Phase d) :
    GKEK.Mγ γ n + GKEK.Phase.mk (-n.p) (n.q + γ • n.p) = GKEK.Phase.mk 0 ((2 * γ) • n.p) := by
  unfold GKEK.Mγ GKEK.Phase.mk GKEK.Phase.p GKEK.Phase.q
  apply WithLp.ofLp_injective 2
  ext <;> simp
  ring

/-- The two weak pairings add to the momentum pairing of the weak momentum gradient. -/
private theorem wc_pairing_sum {d : ℕ} {U : GKEK.Pos d → ℝ} (hU : LocallyLipschitz U)
    (γ ε : ℝ) {h : GKEK.Phase d → ℝ} {g : GKEK.Phase d → GKEK.Pos d}
    (hg : GKEK.HasWeakMomentumGradientOn Set.univ h g)
    {c : GKEK.Phase d → ℝ} (hc : LocallyLipschitz c) (hcs : HasCompactSupport c)
    (n : GKEK.Phase d) {x : GKEK.Phase d → GKEK.Phase d} (hx : x = fun v => c v • n)
    (hIF : Integrable (fun v => h v * GKEK.Internal.Assembly.weakPhaseDivergence
      (fun v => GKEK.gibbsDensity U ε v • GKEK.Mγ γ (x v)) v) volume)
    (hIA : Integrable (fun v => h v * GKEK.Internal.Assembly.weakPhaseDivergence
      (fun v => GKEK.gibbsDensity U ε v •
        GKEK.Phase.mk (-(x v).p) ((x v).q + γ • (x v).p)) v) volume) :
    (-ε * ∫ v, h v * GKEK.Internal.Assembly.weakPhaseDivergence
        (fun v => GKEK.gibbsDensity U ε v • GKEK.Mγ γ (x v)) v ∂volume) +
      (-ε * ∫ v, h v * GKEK.Internal.Assembly.weakPhaseDivergence
        (fun v => GKEK.gibbsDensity U ε v •
          GKEK.Phase.mk (-(x v).p) ((x v).q + γ • (x v).p)) v ∂volume) =
      2 * γ * ε * ∫ v, GKEK.gibbsDensity U ε v * inner ℝ (x v).p (g v) ∂volume := by
  subst hx
  beta_reduce at hIF hIA ⊢
  classical
  have hρl : LocallyLipschitz (GKEK.gibbsDensity U ε) := gibbsDensity_locallyLipschitz hU ε
  let f : GKEK.Phase d → ℝ := fun v => GKEK.gibbsDensity U ε v * c v
  have hfl : LocallyLipschitz f := locallyLipschitz_mul_real hρl hc
  have hfs : HasCompactSupport f := hcs.mul_left (f := GKEK.gibbsDensity U ε)
  have hF : (fun v => GKEK.gibbsDensity U ε v • GKEK.Mγ γ (c v • n)) =
      fun v => f v • GKEK.Mγ γ n := by
    funext v
    simp only [Mγ_smul_phase, smul_smul, f]
  have hFadj : (fun v => GKEK.gibbsDensity U ε v •
      GKEK.Phase.mk (-(c v • n).p) ((c v • n).q + γ • (c v • n).p)) =
      fun v => f v • GKEK.Phase.mk (-n.p) (n.q + γ • n.p) := by
    funext v
    simp only [adjCurrent_smul_phase, smul_smul, f]
  have hdiff : ∀ᵐ v : GKEK.Phase d ∂volume, DifferentiableAt ℝ f v := by
    filter_upwards [hfl.locallyLipschitzOn.ae_differentiableAt_of_mem
      (μ := volume) isOpen_univ] with x hx
    exact hx (Set.mem_univ x)
  let w : GKEK.Pos d := (2 * γ) • n.p
  have key : ∀ᵐ v : GKEK.Phase d ∂volume,
      h v * GKEK.Internal.Assembly.weakPhaseDivergence
          (fun v => GKEK.gibbsDensity U ε v • GKEK.Mγ γ (c v • n)) v +
        h v * GKEK.Internal.Assembly.weakPhaseDivergence
          (fun v => GKEK.gibbsDensity U ε v •
            GKEK.Phase.mk (-(c v • n).p) ((c v • n).q + γ • (c v • n).p)) v =
        ∑ i, w i * (h v * fderiv ℝ f v (GKEK.Phase.mk 0 (EuclideanSpace.single i (1 : ℝ)))) := by
    filter_upwards [hdiff] with v hv
    rw [hF, hFadj, wc_wd_smul_const_at f _ v hv, wc_wd_smul_const_at f _ v hv, ← mul_add,
      ← map_add, wc_current_sum, wc_mk_zero_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    ring
  have hint : ∀ i : Fin d, Integrable (fun v =>
      h v * fderiv ℝ f v (GKEK.Phase.mk 0 (EuclideanSpace.single i (1 : ℝ)))) volume := fun i => by
    have := wc_integrable_h_fderiv hg.2.2.1 hfl hfs
      (GKEK.Phase.mk 0 (EuclideanSpace.single i (1 : ℝ)))
    simpa only [mul_comm] using this
  have hgi : ∀ i : Fin d, Integrable (fun v => g v i * f v) volume := fun i => by
    have := wc_integrable_psi_mul (wc_component_memLp hg i) hfl.continuous hfs
    simpa only [mul_comm] using this
  have hsum : ∫ v, (h v * GKEK.Internal.Assembly.weakPhaseDivergence
          (fun v => GKEK.gibbsDensity U ε v • GKEK.Mγ γ (c v • n)) v +
        h v * GKEK.Internal.Assembly.weakPhaseDivergence
          (fun v => GKEK.gibbsDensity U ε v •
            GKEK.Phase.mk (-(c v • n).p) ((c v • n).q + γ • (c v • n).p)) v) ∂volume =
      ∑ i, w i * (-∫ v, g v i * f v ∂volume) := by
    rw [integral_congr_ae key, integral_finsetSum _ (fun i _ => (hint i).const_mul (w i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, wc_ibp_lipschitz hg hfl hfs i]
  have hrhs : ∫ v, GKEK.gibbsDensity U ε v * inner ℝ (c v • n).p (g v) ∂volume =
      ∑ i, n.p i * ∫ v, g v i * f v ∂volume := by
    have hpt : ∀ v, GKEK.gibbsDensity U ε v * inner ℝ (c v • n).p (g v) =
        ∑ i, n.p i * (g v i * f v) := fun v => by
      simp only [f, PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hp : (c v • n).p = c v • n.p := rfl
      rw [hp]
      simp only [PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
      ring
    simp_rw [hpt]
    rw [integral_finsetSum _ (fun i _ => (hgi i).const_mul (n.p i))]
    simp_rw [integral_const_mul]
  rw [← mul_add, ← integral_add hIF hIA, hsum, hrhs, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hwi : w.ofLp i = 2 * γ * n.p.ofLp i := by simp [w]
  rw [hwi]
  ring

/-! ### Cauchy--Schwarz in the Gibbs density -/

/-- Integrals against the Gibbs measure are Lebesgue integrals against the Gibbs density. -/
private theorem wc_gibbs_integral {d : ℕ} {U : GKEK.Pos d → ℝ} (hU : LocallyLipschitz U)
    (ε : ℝ) (f : GKEK.Phase d → ℝ) :
    ∫ x, f x ∂GKEK.gibbs U ε = ∫ x, GKEK.gibbsDensity U ε x * f x ∂volume := by
  have hρ := (gibbsDensity_locallyLipschitz hU ε).continuous
  have hmeas : AEMeasurable (fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)) volume :=
    (ENNReal.continuous_ofReal.comp hρ).measurable.aemeasurable
  have htop : ∀ᵐ x ∂volume, ENNReal.ofReal (GKEK.gibbsDensity U ε x) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  calc
    ∫ x, f x ∂GKEK.gibbs U ε =
        ∫ x, (ENNReal.ofReal (GKEK.gibbsDensity U ε x)).toReal • f x ∂volume := by
      simpa [GKEK.gibbs, GKEK.gibbsDensity] using
        (integral_withDensity_eq_integral_toReal_smul₀ hmeas htop f)
    _ = ∫ x, GKEK.gibbsDensity U ε x * f x ∂volume := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      have hpos : 0 ≤ GKEK.gibbsDensity U ε x := (Real.exp_pos _).le
      simp only [ENNReal.toReal_ofReal hpos, smul_eq_mul]

/-- Gibbs integrability transfers to Lebesgue integrability with the density factor. -/
private theorem wc_gibbs_integrable {d : ℕ} {U : GKEK.Pos d → ℝ} (hU : LocallyLipschitz U)
    (ε : ℝ) {f : GKEK.Phase d → ℝ} (hf : Integrable f (GKEK.gibbs U ε)) :
    Integrable (fun x => GKEK.gibbsDensity U ε x * f x) volume := by
  have hρ := (gibbsDensity_locallyLipschitz hU ε).continuous
  have hmeas : Measurable (fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)) :=
    (ENNReal.continuous_ofReal.comp hρ).measurable
  have htop : ∀ᵐ x ∂volume, ENNReal.ofReal (GKEK.gibbsDensity U ε x) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hf' : Integrable f (volume.withDensity fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)) :=
    hf
  have := (integrable_withDensity_iff_integrable_smul' hmeas htop).1 hf'
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  have hpos : 0 ≤ GKEK.gibbsDensity U ε x := (Real.exp_pos _).le
  simp only [ENNReal.toReal_ofReal hpos, smul_eq_mul]

/-- Cauchy--Schwarz in `L²(ρ_ε dx)` for the momentum pairing of the trial field with a
Gibbs-`L²` weak gradient. -/
private theorem wc_cs {d : ℕ} {U : GKEK.Pos d → ℝ} (hU : LocallyLipschitz U) (ε : ℝ)
    {g : GKEK.Phase d → GKEK.Pos d} (hgloc : GKEK.LocallyMemLpOn volume Set.univ g)
    (hgL2 : MemLp g (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    {c : GKEK.Phase d → ℝ} (hc : Continuous c) (hcs : HasCompactSupport c) (n : GKEK.Phase d)
    {x : GKEK.Phase d → GKEK.Phase d} (hx : x = fun v => c v • n) :
    (∫ v, GKEK.gibbsDensity U ε v * inner ℝ (x v).p (g v) ∂volume) ^ 2 ≤
      (∫ v, GKEK.gibbsDensity U ε v * ‖(x v).p‖ ^ 2 ∂volume) *
        ∫ v, GKEK.gibbsDensity U ε v * ‖g v‖ ^ 2 ∂volume := by
  subst hx
  beta_reduce
  classical
  set ρ := GKEK.gibbsDensity U ε with hρdef
  have hρc : Continuous ρ := (gibbsDensity_locallyLipschitz hU ε).continuous
  have hρ0 : ∀ v, 0 ≤ ρ v := fun v => (Real.exp_pos _).le
  have hS : IsCompact (tsupport c) := hcs
  have hxp : ∀ v, (c v • n).p = c v • n.p := fun v => rfl
  -- integrability of the three integrands
  have hI1 : Integrable (fun v => ρ v * ‖(c v • n).p‖ ^ 2) volume := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.intro hS ?_)
    · simp only [hxp]
      fun_prop
    · intro v hv
      rw [hxp, image_eq_zero_of_notMem_tsupport hv]
      simp
  have hI3 : Integrable (fun v => ρ v * ‖g v‖ ^ 2) volume :=
    wc_gibbs_integrable hU ε ((memLp_two_iff_integrable_sq_norm hgL2.aestronglyMeasurable).1 hgL2)
  have hI2 : Integrable (fun v => ρ v * inner ℝ (c v • n).p (g v)) volume := by
    have hk : GKEK.LocallyMemLpOn volume Set.univ (fun v => inner ℝ n.p (g v)) :=
      fun K hK hKU => (hgloc K hK hKU).continuousLinearMap_comp (innerSL ℝ n.p)
    have := wc_integrable_psi_mul hk (hρc.mul hc) (hcs.mul_left (f := ρ))
    refine this.congr (Filter.Eventually.of_forall fun v => ?_)
    simp only [hxp, inner_smul_left, conj_trivial, Pi.mul_apply]
    ring
  -- the quadratic form is nonnegative
  set X := ∫ v, ρ v * ‖(c v • n).p‖ ^ 2 ∂volume
  set Y := ∫ v, ρ v * ‖g v‖ ^ 2 ∂volume
  set Z := ∫ v, ρ v * inner ℝ (c v • n).p (g v) ∂volume
  have hquad : ∀ s : ℝ, 0 ≤ X * (s * s) + (-2 * Z) * s + Y := by
    intro s
    have hpt : ∀ v, ρ v * ‖s • (c v • n).p - g v‖ ^ 2 =
        s * s * (ρ v * ‖(c v • n).p‖ ^ 2) + (-2 * s) * (ρ v * inner ℝ (c v • n).p (g v)) +
          ρ v * ‖g v‖ ^ 2 := by
      intro v
      rw [norm_sub_sq_real, norm_smul, inner_smul_left, mul_pow, Real.norm_eq_abs, sq_abs]
      simp only [conj_trivial]
      ring
    have hnonneg : 0 ≤ ∫ v, ρ v * ‖s • (c v • n).p - g v‖ ^ 2 ∂volume :=
      integral_nonneg fun v => mul_nonneg (hρ0 v) (sq_nonneg _)
    have hval : ∫ v, ρ v * ‖s • (c v • n).p - g v‖ ^ 2 ∂volume =
        s * s * X + (-2 * s) * Z + Y := by
      simp_rw [hpt]
      have h12 : Integrable (fun v => s * s * (ρ v * ‖(c v • n).p‖ ^ 2) +
          (-2 * s) * (ρ v * inner ℝ (c v • n).p (g v))) volume :=
        (hI1.const_mul (s * s)).add (hI2.const_mul (-2 * s))
      rw [integral_add h12 hI3, integral_add (hI1.const_mul (s * s)) (hI2.const_mul (-2 * s)),
        integral_const_mul, integral_const_mul]
    rw [hval] at hnonneg
    nlinarith [hnonneg]
  have hdisc := discrim_le_zero hquad
  unfold discrim at hdisc
  nlinarith [hdisc]

/-- The friction form of a phase vector is `γ` times the squared momentum norm. -/
private theorem wc_inner_Sγ {d : ℕ} (γ : ℝ) (y : GKEK.Phase d) :
    inner ℝ y (GKEK.Sγ γ y) = γ * ‖y.p‖ ^ 2 := by
  simp [GKEK.Sγ, GKEK.Phase.mk, GKEK.Phase.p, real_inner_smul_right]

/-- Real-number form of the Cauchy--Schwarz bound for the sum of the two pairings. -/
private theorem wc_PQ_sq (γ ε Z X Y : ℝ) (h : Z ^ 2 ≤ X * Y) :
    (2 * γ * ε * Z) ^ 2 ≤ 4 * (ε * (γ * X)) * (γ * ε * Y) := by
  have h1 := mul_le_mul_of_nonneg_left h (sq_nonneg (γ * ε))
  calc (2 * γ * ε * Z) ^ 2 = 4 * ((γ * ε) ^ 2 * Z ^ 2) := by ring
    _ ≤ 4 * ((γ * ε) ^ 2 * (X * Y)) := by linarith
    _ = 4 * (ε * (γ * X)) * (γ * ε * Y) := by ring

/-! ### The scalar estimate -/

/-- Scalar bookkeeping: the pairing asymptotics and the Cauchy--Schwarz bound give the absorbed
two-pairing inequality with one explicit remainder. -/
private theorem wc_scalar {K c Pε Qε e₁ e₂ N q : ℝ} (hK : 0 < K) (hc : 0 ≤ c) (hN : 0 ≤ N)
    (hP : Pε = K + e₁ * K + e₂ * Real.sqrt (K * c)) (hQ : |Qε - c| = q * K)
    (hPQ : (Pε + Qε) ^ 2 ≤ 4 * (N * K) * c) :
    c + K ≤ (2 + (|2 * Real.sqrt N - 2| + |e₂| + |e₁| + q)) * Real.sqrt (c * K) +
      (|2 * Real.sqrt N - 2| + |e₂| + |e₁| + q) * K := by
  set s := Real.sqrt (K * c) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = K * c := Real.sq_sqrt (mul_nonneg hK.le hc)
  have hsq : Real.sqrt (c * K) = s := by rw [mul_comm]
  have hN2 : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN
  have hb : 0 ≤ 2 * Real.sqrt N * s := by positivity
  have hsq2 : (Pε + Qε) ^ 2 ≤ (2 * Real.sqrt N * s) ^ 2 := by
    calc (Pε + Qε) ^ 2 ≤ 4 * (N * K) * c := hPQ
      _ = (2 * Real.sqrt N * s) ^ 2 := by
        rw [mul_pow, mul_pow, hs2, hN2]
        ring
  have hle := (abs_le_of_sq_le_sq' hsq2 hb).2
  have hq0 : 0 ≤ q := by
    by_contra hneg
    have : q * K < 0 := mul_neg_of_neg_of_pos (not_le.1 hneg) hK
    linarith [abs_nonneg (Qε - c)]
  have h1 : -(e₁ * K) ≤ |e₁| * K := by
    nlinarith [neg_abs_le e₁, hK]
  have h2 : -(e₂ * s) ≤ |e₂| * s := by
    nlinarith [neg_abs_le e₂, hs0]
  have h3 : -(Qε - c) ≤ q * K := by
    rw [← hQ]
    exact neg_le_abs _
  have h4 : 2 * Real.sqrt N * s ≤ (2 + |2 * Real.sqrt N - 2|) * s := by
    have : 2 * Real.sqrt N ≤ 2 + |2 * Real.sqrt N - 2| := by
      linarith [le_abs_self (2 * Real.sqrt N - 2)]
    exact mul_le_mul_of_nonneg_right this hs0
  have h5 : 0 ≤ |2 * Real.sqrt N - 2| * K := mul_nonneg (abs_nonneg _) hK.le
  have h6 : 0 ≤ |e₂| * K := mul_nonneg (abs_nonneg _) hK.le
  have h7 : 0 ≤ |e₂| * s := mul_nonneg (abs_nonneg _) hs0
  have h8 : 0 ≤ |e₁| * s := mul_nonneg (abs_nonneg _) hs0
  have h9 : 0 ≤ q * s := mul_nonneg hq0 hs0
  rw [hsq]
  nlinarith [hle, h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-! ### The main statement -/

-- The statement is kept verbatim; its source spacing and line length are kept.
set_option linter.unusedVariables false in
set_option linter.style.whitespace false in
set_option linter.style.longLine false in
/-- The weak cancellation and cauchy schwarz step in the proof of Theorem
(thm:ek-geometric-capacity). For every positive temperature the selected forward potential has a
weak momentum gradient `grad ε` in Gibbs `L²` whose energy is the source capacity mass `c_ε`. For
all small `ε`, the two weak pairings `P_ε`, `Q_ε` of the trial field `x_ε` add to the momentum
pairing `2γε ∫ ρ_ε (x_ε)_p · ∇ₚ h_ε`, the source mass is positive and finite, the model capacity
`K_ε` is positive, and `c_ε + K_ε ≤ (2 + ρ(ε)) √(c_ε K_ε) + ρ(ε) K_ε` with one fixed remainder
`ρ(ε) → 0`. -/
theorem weakCancellationAndCauchySchwarz {d : ℕ} (hd : Module.finrank ℝ (GKEK.Phase d)=(2*d-1)+1) (U : GKEK.Pos d → ℝ) (γ a : ℝ) (hγ : 0<γ) (qa qb : GKEK.Pos d) (hStanding : GKEK.Standing U qa qb) (lam : ℝ) (hLevel : GKEK.IsLevel U qa qb lam) (A B : Set (GKEK.Phase d)) (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B) (hAB : Disjoint A B) (z n : GKEK.Phase d) (E : EuclideanSpace ℝ (Fin (2*d-1)) →ₗᵢ[ℝ] GKEK.Phase d) (P : GKEK.Chart (2*d-1) ≃L[ℝ] GKEK.Phase d) (Hstar rstar : ℝ) (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2*d-1)))) (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY) (hTerminalPlacement : Disjoint (A∪B) (closure ((fun c => z+P c) '' ((WithLp.toLp 2) '' (IY.1×ˢIY.2)))) ∧ ∀ x∈A∪B, GKEK.ham U x≤Hstar-rstar) (etaA etaB : ℝ → Measure (GKEK.Phase d)) (hSource : ∀ ε, 0<ε → GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) (etaA ε) (etaB ε)) (rtilde : ℝ) (hScale : 0<rtilde ∧ 100*rtilde<rstar) (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2*d-1)))) (hIY : I={s | (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle) s<4*rtilde} ∧ Y={y | (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) y<rtilde}) (phi₀ : ℝ → ℝ) (scMinus scPlus : ℝ) (N : Set (GKEK.Phase d)) (hAccess : GKEK.Internal.Diffusive.AccessGeometry U z P (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle) (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) rtilde Hstar I Y N A B phi₀ scMinus scPlus) (theta : GKEK.Internal.Diffusive.KineticProfileCutoff) (sMinus sPlus : ℝ) (hEnds : I=Set.Ioo sMinus sPlus ∧ (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle) sMinus=4*rtilde ∧ (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle) sPlus=4*rtilde) (chi : EuclideanSpace ℝ (Fin (2*d-1)) → ℝ) (hchi : ContDiff ℝ ∞ chi ∧ HasCompactSupport chi ∧ tsupport chi⊆Y ∧ (∀ y, chi y∈Set.Icc (0:ℝ) 1) ∧ (∀ y, (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) y≤rtilde/2 → chi y=1) ∧ (∀ y, 3*rtilde/4≤(GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) y → chi y=0))   : ∃ grad : ℝ → GKEK.Phase d → GKEK.Pos d, (∀ ε, 0<ε → GKEK.HasWeakMomentumGradientOn Set.univ (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) (grad ε) ∧ MemLp (grad ε) (2:ℝ≥0∞) (GKEK.gibbs U ε) ∧ GKEK.kineticEnergy U γ ε (grad ε)=ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A (etaA ε)) ∧ ContinuousOn (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) ((A∪B)ᶜ) ∧ (∀ᵐ x ∂volume, GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x∈Set.Icc (0:ℝ) 1)) ∧ ∃ rho : ℝ → ℝ, Tendsto rho (𝓝[>] (0:ℝ)) (𝓝 0) ∧ (∀ᶠ ε in 𝓝[>] (0:ℝ), 0≤rho ε) ∧ ∃ ε₀ : ℝ, 0<ε₀ ∧ ∀ ε, 0<ε → ε<ε₀ → let xε := GKEK.Internal.Diffusive.kineticCsField z P I Y chi ((GKEK.Internal.Diffusive.kineticCsProfileTerms theta (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle) (GKEK.Internal.Diffusive.selectedSaddleDefectScale hSaddle) I sMinus sPlus ε).2.2) n; let hε := GKEK.Internal.Wells.selectedForwardPotential U γ ε A B; let fwdε := fun v => GKEK.gibbsDensity U ε v • GKEK.Mγ γ (xε v); let adjε := fun v => GKEK.gibbsDensity U ε v • GKEK.Phase.mk (-(xε v).p) ((xε v).q+γ • (xε v).p); let divF := GKEK.Internal.Assembly.weakPhaseDivergence fwdε; let divAdj := GKEK.Internal.Assembly.weakPhaseDivergence adjε; let cε := ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A (etaA ε)); let Kε := GKEK.Internal.Diffusive.modelCapacity ε a Hstar (GKEK.Internal.Diffusive.transverseProfileIntegral (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) Y ε) (GKEK.Internal.Diffusive.profileIntegral (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle) I ε); let Pε := -ε*∫ v, hε v*divF v ∂volume; let Qε := -ε*∫ v, hε v*divAdj v ∂volume; GKEK.Internal.Assembly.HasWeakPhaseDivergence fwdε divF ∧ Integrable divF volume ∧ GKEK.Internal.Assembly.HasWeakPhaseDivergence adjε divAdj ∧ Integrable divAdj volume ∧ 0<GKEK.Internal.Assembly.sourceCapacityMass A (etaA ε) ∧ GKEK.Internal.Assembly.sourceCapacityMass A (etaA ε)<⊤ ∧ 0<Kε ∧ Pε+Qε=2*γ*ε*∫ v, GKEK.gibbsDensity U ε v*inner ℝ (xε v).p (grad ε v) ∂volume ∧ cε+Kε≤(2+rho ε)*Real.sqrt (cε*Kε)+rho ε*Kε := by
  classical
  have hUlip : LocallyLipschitz U := hStanding.lip
  have hgrad_ex : ∀ ε : ℝ, 0 < ε → ∃ G : GKEK.Phase d → GKEK.Pos d,
      GKEK.HasWeakMomentumGradientOn Set.univ
        (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) G ∧
      MemLp G (2 : ℝ≥0∞) (GKEK.gibbs U ε) ∧
      GKEK.kineticEnergy U γ ε G =
        ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A (etaA ε)) ∧
      ContinuousOn (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) ((A ∪ B)ᶜ) ∧
      (∀ᵐ x ∂volume,
        GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x ∈ Set.Icc (0 : ℝ) 1) := by
    intro ε hε
    obtain ⟨G, h1, h2, h3, h4, h5, -⟩ := kineticCsSmoothIdentities U γ ε hγ hε qa qb hStanding
      lam hLevel A B hA hB hAB (etaA ε) (etaB ε) (hSource ε hε)
    exact ⟨G, h1, h2, h3, h4, h5⟩
  choose! grad hgrad using hgrad_ex
  have hPair := kineticCsPairingDefinitions hd U γ a hγ qa qb hStanding lam hLevel A B hA hB hAB z
    n E P Hstar rstar IY hSaddle hTerminalPlacement etaA etaB hSource rtilde hScale I Y phi₀
    scMinus scPlus N hAccess hIY theta sMinus sPlus hEnds chi hchi
  have hPas := kineticCsPAsymptotic hd U γ a hγ qa qb hStanding lam hLevel A B hA hB hAB z
    n E P Hstar rstar IY hSaddle hTerminalPlacement etaA etaB hSource rtilde hScale I Y phi₀
    scMinus scPlus N hAccess hIY theta sMinus sPlus hEnds chi hchi
  have hQas := kineticCsQAsymptotic hd U γ a hγ qa qb hStanding lam hLevel A B hA hB hAB z
    n E P Hstar rstar IY hSaddle hTerminalPlacement etaA etaB hSource rtilde hScale I Y phi₀
    scMinus scPlus N hAccess hIY theta sMinus sPlus hEnds chi hchi
  have hNorm := kineticCsNorm hd U γ a hγ qa qb z n E P I Y Hstar rstar IY hStanding hSaddle
    rtilde hScale hIY theta sMinus sPlus ⟨hEnds.1, hIY.1, hEnds.2.1, hEnds.2.2⟩ chi hchi
  -- profile facts needed to apply `csField_structure`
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
  have hevδ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), selectedSaddleDefectScale hSaddle ε < rtilde :=
    hdlim.eventually (gt_mem_nhds hrt)
  -- the asymptotic data of the dependencies
  obtain ⟨ε₁, hε₁, hPair'⟩ := hPair
  obtain ⟨e₁, e₂, he₁, he₂, hPev⟩ := hPas
  obtain ⟨CQ, N₂, -, -, -, hQtend⟩ := hQas
  obtain ⟨hKpos, -, hNtend⟩ := hNorm
  set xs : ℝ → GKEK.Phase d → GKEK.Phase d := fun ε => kineticCsField z P I Y chi
    ((kineticCsProfileTerms theta (selectedSaddleLongitudinalProfile hSaddle)
      (selectedSaddleDefectScale hSaddle) I sMinus sPlus ε).2.2) n with hxs
  set Kf : ℝ → ℝ := fun ε => modelCapacity ε a Hstar
    (transverseProfileIntegral (selectedSaddleTransverseProfile hSaddle) Y ε)
    (profileIntegral (selectedSaddleLongitudinalProfile hSaddle) I ε) with hKf
  set cf : ℝ → ℝ := fun ε => ENNReal.toReal
    (GKEK.Internal.Assembly.sourceCapacityMass A (etaA ε)) with hcf
  set hh : ℝ → GKEK.Phase d → ℝ := fun ε =>
    GKEK.Internal.Wells.selectedForwardPotential U γ ε A B with hhh
  set Pv : ℝ → ℝ := fun ε => -ε * ∫ v, hh ε v * GKEK.Internal.Assembly.weakPhaseDivergence
    (fun v => GKEK.gibbsDensity U ε v • GKEK.Mγ γ (xs ε v)) v ∂volume with hPv
  set Qv : ℝ → ℝ := fun ε => -ε * ∫ v, hh ε v * GKEK.Internal.Assembly.weakPhaseDivergence
    (fun v => GKEK.gibbsDensity U ε v • GKEK.Phase.mk (-(xs ε v).p)
      ((xs ε v).q + γ • (xs ε v).p)) v ∂volume with hQv
  set Xn : ℝ → ℝ := fun ε => ε * (∫ v, inner ℝ (xs ε v) (GKEK.Sγ γ (xs ε v))
    ∂GKEK.gibbs U ε) / Kf ε with hXn
  have hPev' : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Pv ε = Kf ε + e₁ ε * Kf ε + e₂ ε * Real.sqrt (Kf ε * cf ε) := hPev
  have hQtend' : Tendsto (fun ε => |Qv ε - cf ε| / Kf ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := hQtend
  have hKpos' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < Kf ε := hKpos.mono fun ε h => h.2.2.2
  have hNtend' : Tendsto Xn (𝓝[>] (0 : ℝ)) (𝓝 1) := hNtend
  -- the single remainder function
  set rho : ℝ → ℝ := fun ε => |2 * Real.sqrt (Xn ε) - 2| + |e₂ ε| + |e₁ ε| +
    |Qv ε - cf ε| / Kf ε with hrho
  have hrhoT : Tendsto rho (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hs : Tendsto (fun ε => Real.sqrt (Xn ε)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have := (Real.continuous_sqrt.tendsto 1).comp hNtend'
      rw [Real.sqrt_one] at this
      exact this
    have h1 : Tendsto (fun ε => 2 * Real.sqrt (Xn ε) - 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (hs.const_mul 2).sub_const 2
    have := (((h1.abs.add he₂.abs).add he₁.abs).add hQtend')
    simpa using this
  have hlt1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), rho ε < 1 := hrhoT.eventually (gt_mem_nhds one_pos)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), selectedSaddleDefectScale hSaddle ε < rtilde ∧
      Pv ε = Kf ε + e₁ ε * Kf ε + e₂ ε * Real.sqrt (Kf ε * cf ε) ∧ 0 < Kf ε ∧ rho ε < 1 :=
    hevδ.and (hPev'.and (hKpos'.and hlt1))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  refine ⟨grad, fun ε hε => hgrad ε hε, rho, hrhoT, ?_, min u ε₁, lt_min hu hε₁, ?_⟩
  · filter_upwards [hKpos'] with ε hK
    exact add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
      (div_nonneg (abs_nonneg _) hK.le)
  · intro ε hε0 hεlt
    dsimp only
    have hε1 : ε < ε₁ := lt_of_lt_of_le hεlt (min_le_right _ _)
    have hεu : ε < u := lt_of_lt_of_le hεlt (min_le_left _ _)
    obtain ⟨hδε, hPeq, hKε, hrε⟩ := hsub ⟨hε0, hεu⟩
    obtain ⟨P', Q', hP', hQ', hF, hIF, hhIF, hA', hIA, hhIA⟩ := hPair' ε hε0 hε1
    obtain ⟨cfun, hcl, hcs, hxc⟩ := csField_structure z n P I Y chi theta
      (selectedSaddleLongitudinalProfile hSaddle) (selectedSaddleDefectScale hSaddle) ε sMinus
      sPlus rtilde hglip hg0 hEnds.1 hlt hEnds.2.1 hEnds.2.2 (hdpos ε hε0) hδε
      ⟨hchi.1, hchi.2.1, hchi.2.2.1⟩
    obtain ⟨hgw, hgL2, hgE, -, -⟩ := hgrad ε hε0
    have hxsε : xs ε = fun v => cfun v • n := hxc
    -- the sum of the two weak pairings
    have hhIF' : Integrable (fun v => hh ε v * GKEK.Internal.Assembly.weakPhaseDivergence
        (fun v => GKEK.gibbsDensity U ε v • GKEK.Mγ γ (xs ε v)) v) volume := hhIF
    have hhIA' : Integrable (fun v => hh ε v * GKEK.Internal.Assembly.weakPhaseDivergence
        (fun v => GKEK.gibbsDensity U ε v • GKEK.Phase.mk (-(xs ε v).p)
          ((xs ε v).q + γ • (xs ε v).p)) v) volume := hhIA
    have hid : Pv ε + Qv ε = 2 * γ * ε * ∫ v, GKEK.gibbsDensity U ε v *
        inner ℝ (xs ε v).p (grad ε v) ∂volume :=
      wc_pairing_sum hUlip γ ε hgw hcl hcs n hxsε hhIF' hhIA'
    -- Cauchy--Schwarz
    have hcsq := wc_cs hUlip ε hgw.2.2.2.1 hgL2 hcl.continuous hcs n hxsε
    have hX : ∫ v, inner ℝ (xs ε v) (GKEK.Sγ γ (xs ε v)) ∂GKEK.gibbs U ε =
        γ * ∫ v, GKEK.gibbsDensity U ε v * ‖(xs ε v).p‖ ^ 2 ∂volume := by
      rw [wc_gibbs_integral hUlip ε, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      change GKEK.gibbsDensity U ε v * inner ℝ (xs ε v) (GKEK.Sγ γ (xs ε v)) =
        γ * (GKEK.gibbsDensity U ε v * ‖(xs ε v).p‖ ^ 2)
      rw [wc_inner_Sγ]
      ring
    have hY : cf ε = γ * ε * ∫ v, GKEK.gibbsDensity U ε v * ‖grad ε v‖ ^ 2 ∂volume := by
      have : cf ε = GKEK.kineticEnergy U γ ε (grad ε) := hgE.symm
      rw [this, GKEK.kineticEnergy, wc_gibbs_integral hUlip ε]
    have hXn0 : 0 ≤ ∫ v, inner ℝ (xs ε v) (GKEK.Sγ γ (xs ε v)) ∂GKEK.gibbs U ε := by
      rw [hX]
      exact mul_nonneg hγ.le (integral_nonneg fun v =>
        mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    have hXnK : Xn ε * Kf ε = ε * ∫ v, inner ℝ (xs ε v) (GKEK.Sγ γ (xs ε v)) ∂GKEK.gibbs U ε := by
      change (ε * ∫ v, inner ℝ (xs ε v) (GKEK.Sγ γ (xs ε v)) ∂GKEK.gibbs U ε) / Kf ε * Kf ε = _
      exact div_mul_cancel₀ _ hKε.ne'
    have hNn : 0 ≤ Xn ε := div_nonneg (mul_nonneg hε0.le hXn0) hKε.le
    have hPQsq : (Pv ε + Qv ε) ^ 2 ≤ 4 * (Xn ε * Kf ε) * cf ε := by
      rw [hid, hXnK, hX, hY]
      exact wc_PQ_sq γ ε _ _ _ hcsq
    have hc0 : 0 ≤ cf ε := ENNReal.toReal_nonneg
    have hQ : |Qv ε - cf ε| = (|Qv ε - cf ε| / Kf ε) * Kf ε := (div_mul_cancel₀ _ hKε.ne').symm
    have hineq := wc_scalar hKε hc0 hNn hPeq hQ hPQsq
    have hcpos : 0 < cf ε := by
      rcases hc0.eq_or_lt with h0 | h0
      · exfalso
        have h1 : Real.sqrt (cf ε * Kf ε) = 0 := by rw [← h0]; simp
        have hr : rho ε < 1 := hrε
        have : cf ε + Kf ε ≤ rho ε * Kf ε := by
          have := hineq
          rw [h1, mul_zero, zero_add] at this
          exact this
        rw [← h0, zero_add] at this
        have h2 : rho ε * Kf ε < 1 * Kf ε := mul_lt_mul_of_pos_right hr hKε
        linarith
      · exact h0
    obtain ⟨hm0, hmT⟩ := ENNReal.toReal_pos_iff.1 hcpos
    exact ⟨hF, hIF, hA', hIA, hm0, hmT, hKε, hid, hineq⟩

end GKEK.Internal.Diffusive

end
