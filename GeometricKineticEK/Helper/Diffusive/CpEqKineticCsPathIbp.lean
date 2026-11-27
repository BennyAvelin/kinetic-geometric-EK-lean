/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Helper.Diffusive.Defs
public import GeometricKineticEK.Helper.Assembly.Defs
public import GeometricKineticEK.Helper.Assembly.EqEkChartIdentities
public import GeometricKineticEK.Helper.Std.StdLipschitzLineSections

/-!
# Longitudinal current integration by parts
-/

@[expose] public section

namespace GKEK.Internal.Diffusive

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal ContDiff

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

private theorem csCutoff_locallyLipschitz (θ : KineticProfileCutoff) {g : ℝ → ℝ}
    (hg : LocallyLipschitz g) (hg0 : ∀ s, 0 ≤ g s) {δ : ℝ} (hδ : 0 < δ) :
    LocallyLipschitz (fun s => θ.toFun (g s / δ)) := by
  obtain ⟨K, hK⟩ := cutoffClamp_lipschitz θ
  have hdiv : LocallyLipschitz (fun t : ℝ => t / δ) :=
    ContDiff.locallyLipschitz (𝕂 := ℝ) (contDiff_id.div_const δ)
  have hclamp : LocallyLipschitz
      (fun s => θ.toFun (Set.projIcc (0 : ℝ) 2 (by norm_num) (g s / δ))) :=
    hK.locallyLipschitz.comp (hdiv.comp hg)
  convert hclamp using 2 with s
  rw [cutoffClamp_eq θ (div_nonneg (hg0 s) hδ.le)]

private theorem deriv_fstLine_eq_fderiv {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (f : ℝ × V → ℝ) (p : ℝ × V)
    (hf : DifferentiableAt ℝ f p) :
    deriv (fun t => f (t, p.2)) p.1 = fderiv ℝ f p (1, 0) := by
  have hfirst : HasDerivAt (fun t : ℝ => t) 1 p.1 := hasDerivAt_id p.1
  have hsecond : HasDerivAt (fun _ : ℝ => p.2) 0 p.1 := hasDerivAt_const _ _
  have hline : HasDerivAt (fun t : ℝ => (t, p.2)) (1, 0) p.1 :=
    hfirst.prodMk hsecond
  have hcomp := (HasFDerivAt.comp p.1 hf.hasFDerivAt hline.hasFDerivAt).hasDerivAt
  rw [show (fun t => f (t, p.2)) = f ∘ (fun t => (t, p.2)) by rfl, hcomp.deriv]
  simp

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
      (GKEK.Internal.Diffusive.kineticCsField z P I Y chi
        (kineticCsProfileTerms θ g δε I sMinus sPlus ε).2.2 n = (fun v => c v • n)) ∧
      (∀ v, c v = chi (WithLp.ofLp (P.symm (v-z))).2 *
        deriv (kineticCsProfileTerms θ g δε I sMinus sPlus ε).2.2
          (WithLp.ofLp (P.symm (v-z))).1) ∧
      (∀ s, deriv (kineticCsProfileTerms θ g δε I sMinus sPlus ε).2.2 s =
        if s ∈ Ioo sMinus sPlus then
          -(csIntegrand θ g (δε ε) ε s) /
            (∫ t in Ioo sMinus sPlus, csIntegrand θ g (δε ε) ε t)
        else 0) ∧
      (∀ s ∈ Ioo sMinus sPlus,
        deriv (kineticCsProfileTerms θ g δε I sMinus sPlus ε).2.2 s =
          -(csIntegrand θ g (δε ε) ε s) /
            (∫ t in Ioo sMinus sPlus, csIntegrand θ g (δε ε) ε t)) := by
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
  have hder' : ∀ s, deriv (kineticCsProfileTerms θ g δε (Ioo sMinus sPlus) sMinus sPlus ε).2.2
      s = if s ∈ Ioo sMinus sPlus then -(φ s) / L else 0 := by
    rw [hfdef]
    exact hder
  refine ⟨c, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · rw [csField_eq_smul z n P (Ioo sMinus sPlus) Y chi _
      (fun y hy => hchiY (subset_tsupport _ hy))
      (fun s hs => by rw [hder' s]; simp only [hs, ↓reduceIte])]
    funext v
    simp only [c, hder']
  · intro v
    simp only [c]
    rw [hder']
  · exact hder'
  · intro s hs
    rw [hder' s]
    simp [hs, φ, L]

/-! ### The two currents -/

local instance instDiffusiveKineticCsPathIbpContinuousSMulPhase {d : ℕ} :
    ContinuousSMul ℝ (GKEK.Phase d) := IsBoundedSMul.continuousSMul

local instance instDiffusiveKineticCsPathIbpContinuousSMulChart {m : ℕ} :
    ContinuousSMul ℝ (GKEK.Chart m) := IsBoundedSMul.continuousSMul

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

private theorem kineticCsPath_hamLocallyLipschitz {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU : LocallyLipschitz U) : LocallyLipschitz (GKEK.ham U) := by
  have hof : LipschitzWith 1 (WithLp.ofLp : GKEK.Phase d → GKEK.Pos d × GKEK.Pos d) :=
    WithLp.prod_lipschitzWith_ofLp 2 (GKEK.Pos d) (GKEK.Pos d)
  have hq : LocallyLipschitz (fun x : GKEK.Phase d => x.q) :=
    (LipschitzWith.prod_fst.comp hof).locallyLipschitz
  have hp : LocallyLipschitz (fun x : GKEK.Phase d => x.p) :=
    (LipschitzWith.prod_snd.comp hof).locallyLipschitz
  have hnorm : LipschitzWith 1 (fun p : GKEK.Pos d => ‖p‖) :=
    LipschitzWith.of_dist_le_mul fun p q => by
      rw [Real.dist_eq]
      simpa [dist_eq_norm] using abs_norm_sub_norm_le p q
  have hk : LocallyLipschitz (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) := by
    have hsquare : ContDiff ℝ 1 (fun t : ℝ => t ^ 2) := by fun_prop
    have hdivide : ContDiff ℝ 1 (fun t : ℝ => t / 2) := by fun_prop
    simpa [Function.comp_def] using
      hdivide.locallyLipschitz.comp (hsquare.locallyLipschitz.comp (hnorm.locallyLipschitz.comp hp))
  change LocallyLipschitz (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
  exact (hU.comp hq).add hk

private theorem kineticCsPath_remainderLocallyLipschitz {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU : LocallyLipschitz U) (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (Hstar : ℝ)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (hg : ConvexOn ℝ Set.univ g) (hG : ConvexOn ℝ Set.univ G) :
    LocallyLipschitz (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
      GKEK.ham U (z + P (WithLp.toLp 2 c)) - (Hstar - g c.1 + G c.2)) := by
  let V := EuclideanSpace ℝ (Fin (2 * d - 1))
  have hham := kineticCsPath_hamLocallyLipschitz U hU
  have hchart : LocallyLipschitz (fun c : ℝ × V => z + P (WithLp.toLp 2 c)) := by
    let L : (ℝ × V) →L[ℝ] GKEK.Phase d :=
      P.toContinuousLinearMap.comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ V).symm.toContinuousLinearMap
    have hL : LocallyLipschitz (fun c : ℝ × V => z + L c) :=
      (LocallyLipschitz.const z).add L.lipschitzWith.locallyLipschitz
    simpa [L, WithLp.prodContinuousLinearEquiv_symm_apply] using hL
  have hfst : LocallyLipschitz (fun c : ℝ × V => c.1) :=
    (show ContDiff ℝ 1 (fun c : ℝ × V => c.1) by fun_prop).locallyLipschitz
  have hsnd : LocallyLipschitz (fun c : ℝ × V => c.2) :=
    (show ContDiff ℝ 1 (fun c : ℝ × V => c.2) by fun_prop).locallyLipschitz
  change LocallyLipschitz (fun c : ℝ × V =>
    GKEK.ham U (z + P (WithLp.toLp 2 c)) - (Hstar - g c.1 + G c.2))
  exact (hham.comp hchart).sub
    ((LocallyLipschitz.const Hstar).sub (hg.locallyLipschitz.comp hfst) |>.add
      (hG.locallyLipschitz.comp hsnd))

private theorem selectedSaddleRemainder_locallyLipschitz {d : ℕ}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hstar a rstar : ℝ} {IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY)
    (hUlip : LocallyLipschitz U) :
    LocallyLipschitz (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
      selectedSaddleRemainder hSaddle c.1 c.2) := by
  obtain ⟨-, hg, hG, -⟩ := selectedSaddleProfileAssumptions hSaddle
  have hR := kineticCsPath_remainderLocallyLipschitz U hUlip z P Hstar
    (selectedSaddleLongitudinalProfile hSaddle) (selectedSaddleTransverseProfile hSaddle)
    hg hG
  simpa [selectedSaddleRemainder] using hR

/-- At a differentiability point, the divergence of a scalar multiple of a fixed vector is its
directional derivative in that vector. -/
private theorem weakPhaseDivergence_smul_const_at {d : ℕ} (q : GKEK.Phase d → ℝ)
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

private theorem weakPhaseDivergence_affinePath_ae {d : ℕ}
    (q : GKEK.Phase d → ℝ) (hq : LocallyLipschitz q) (a : ℝ)
    (e w z : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) → GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (hMP : MeasurePreserving
      (fun p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
        z + P (WithLp.toLp 2 p)) volume volume)
    (hP : ∀ s y, P (WithLp.toLp 2 (s, y)) = s • w + E y)
    (he : e = a • w) :
    ∀ᵐ p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) ∂volume,
      GKEK.Internal.Assembly.weakPhaseDivergence (fun v => q v • e)
        (z + P (WithLp.toLp 2 p)) =
      a * deriv (fun t => q (z + P (WithLp.toLp 2 (t, p.2)))) p.1 := by
  have hqae : ∀ᵐ x ∂volume, DifferentiableAt ℝ q x := by
    filter_upwards [hq.locallyLipschitzOn.ae_differentiableAt_of_mem
      (μ := volume) isOpen_univ] with x hx
    exact hx (Set.mem_univ x)
  have hqchart := hMP.quasiMeasurePreserving.ae hqae
  filter_upwards [hqchart] with p hp
  let x := z + P (WithLp.toLp 2 p)
  have hqx : DifferentiableAt ℝ q x := by
    simpa [x] using hp
  have hline : HasDerivAt
      (fun t : ℝ => z + P (WithLp.toLp 2 (t, p.2))) w p.1 := by
    have hid : HasDerivAt (fun t : ℝ => t • w) w p.1 := by
      simpa using (hasDerivAt_id p.1).smul_const w
    have hsum := hid.add_const (z + E p.2)
    have heq : (fun t : ℝ => z + P (WithLp.toLp 2 (t, p.2))) =
        fun t => t • w + (z + E p.2) := by
      funext t
      rw [hP]
      abel
    rw [heq]
    exact hsum
  have hcomp := (HasFDerivAt.comp p.1 hqx.hasFDerivAt hline.hasFDerivAt).hasDerivAt.deriv
  have hderiv : deriv (fun t => q (z + P (WithLp.toLp 2 (t, p.2)))) p.1 =
      fderiv ℝ q x w := by
    simpa [x, Function.comp_def] using hcomp
  calc
    _ = fderiv ℝ q x e := weakPhaseDivergence_smul_const_at q e x hqx
    _ = a * fderiv ℝ q x w := by rw [he, map_smul]; simp [smul_eq_mul]
    _ = a * deriv (fun t => q (z + P (WithLp.toLp 2 (t, p.2)))) p.1 := by
      rw [hderiv]

private theorem Mγ_smul_phase {d : ℕ} (γ t : ℝ) (x : GKEK.Phase d) :
    GKEK.Mγ γ (t • x) = t • GKEK.Mγ γ x := by
  unfold GKEK.Mγ GKEK.Phase.mk GKEK.Phase.p GKEK.Phase.q
  apply WithLp.ofLp_injective 2
  ext <;> simp [smul_add]
  ring

/-- The product rule that produces the two differentiated terms in the path expansion. -/
private theorem kineticCsPath_scalarDerivative {ψ R : ℝ → ℝ} (χ C G ε s : ℝ)
    (hψ : DifferentiableAt ℝ ψ s) (hR : DifferentiableAt ℝ R s) :
    deriv (fun t => (-C * χ) * ψ t * Real.exp (-(G + R t) / ε)) s =
      (-C * χ) * Real.exp (-(G + R s) / ε) *
        (deriv ψ s - ε⁻¹ * ψ s * deriv R s) := by
  let w : ℝ → ℝ := fun t => -(G + R t) / ε
  let e : ℝ → ℝ := fun t => Real.exp (w t)
  let A : ℝ → ℝ := fun t => ψ t * e t
  have hw : HasDerivAt w (-(deriv R s) / ε) s := by
    dsimp [w]
    convert ((hasDerivAt_const s G).add hR.hasDerivAt).neg.div_const ε using 1
    ring
  have he : HasDerivAt e (Real.exp (w s) * (-(deriv R s) / ε)) s := by
    exact (Real.hasDerivAt_exp (w s)).comp s hw
  have hA := hψ.hasDerivAt.mul he
  have hfinal := hA.const_mul (-C * χ)
  have hfun : (fun t => (-C * χ) * ψ t * Real.exp (-(G + R t) / ε)) =
      fun t => (-C * χ) * A t := by
    funext t
    simp [A, e, w, mul_assoc]
  rw [hfun]
  have hlast : deriv (fun t => (-C * χ) * (ψ * e) t) s =
      (-C * χ) * (deriv ψ s * e s + ψ s * (Real.exp (w s) * (-deriv R s / ε))) := by
    exact hfinal.deriv
  change deriv (fun t => (-C * χ) * (ψ * e) t) s = _
  rw [hlast]
  dsimp [e, w]
  ring



/-- Positivity of the longitudinal normalization on a bounded open bridge containing the origin. -/
private theorem kineticCsPath_normalizer_pos (θ : KineticProfileCutoff)
    (g : ℝ → ℝ) (δ ε : ℝ) (I : Set ℝ)
    (hg : ConvexOn ℝ Set.univ g) (hg0 : ∀ s, 0 ≤ g s) (hg00 : g 0 = 0)
    (hδ : 0 < δ) (hε : 0 < ε) (hIopen : IsOpen I)
    (hIbounded : Bornology.IsBounded I) (hI0 : (0 : ℝ) ∈ I) :
    0 < ∫ s in I, θ.toFun (g s / δ) * Real.exp (-g s / ε) := by
  let φ : ℝ → ℝ := csIntegrand θ g δ ε
  have hglip : LocallyLipschitz g :=
    locallyLipschitzOn_univ.1 (hg.locallyLipschitzOn isOpen_univ)
  have hφlip : LocallyLipschitz φ := csIntegrand_locallyLipschitz θ hglip hg0 hδ ε
  have hφcont : Continuous φ := hφlip.continuous
  have hφ0 : φ 0 = 1 := by
    simp [φ, csIntegrand, hg00, θ.one]
  have hImeas : MeasurableSet I := hIopen.measurableSet
  have hIfinite : volume I < ⊤ := Bornology.IsBounded.measure_lt_top hIbounded
  have hconst : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict I) :=
    integrableOn_const (μ := volume) (s := I) hIfinite.ne_top (by simp)
  have hφaesm : AEStronglyMeasurable φ (volume.restrict I) :=
    hφcont.measurable.aestronglyMeasurable
  have hφbound : ∀ᵐ s ∂(volume.restrict I), ‖φ s‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem hImeas] with s hs
    rw [Real.norm_eq_abs]
    have hθ : θ.toFun (g s / δ) ∈ Set.Icc (0 : ℝ) 1 :=
      θ.range _ (div_nonneg (hg0 s) hδ.le)
    have hexp0 : 0 ≤ Real.exp (-g s / ε) := (Real.exp_pos _).le
    have hexp1 : Real.exp (-g s / ε) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [hg0 s]) hε.le
    change |θ.toFun (g s / δ) * Real.exp (-g s / ε)| ≤ 1
    rw [abs_of_nonneg (mul_nonneg hθ.1 hexp0)]
    calc
      θ.toFun (g s / δ) * Real.exp (-g s / ε) ≤ 1 * 1 :=
        mul_le_mul hθ.2 hexp1 hexp0 (by norm_num)
      _ = 1 := by norm_num
  have hφint : Integrable φ (volume.restrict I) := hconst.mono' hφaesm hφbound
  have hφnonneg : 0 ≤ᵐ[volume.restrict I] φ := by
    filter_upwards [ae_restrict_mem hImeas] with s hs
    exact mul_nonneg (θ.range _ (div_nonneg (hg0 s) hδ.le)).1 (Real.exp_pos _).le
  have hnonzero : IsOpen {s : ℝ | φ s ≠ 0} := by
    have h := (isOpen_ne (x := (0 : ℝ))).preimage hφcont
    simpa using h
  have hOopen : IsOpen ({s : ℝ | φ s ≠ 0} ∩ I) := hnonzero.inter hIopen
  have hOnonempty : ({s : ℝ | φ s ≠ 0} ∩ I).Nonempty := by
    have hz : φ 0 ≠ 0 := by rw [hφ0]; norm_num
    exact ⟨0, hz, hI0⟩
  have hOpos : 0 < volume ({s : ℝ | φ s ≠ 0} ∩ I) :=
    hOopen.measure_pos volume hOnonempty
  have hsupport : 0 < volume (Function.support φ ∩ I) := by
    apply lt_of_lt_of_le hOpos
    exact measure_mono (by intro s hs; exact hs)
  have hpos := (setIntegral_pos_iff_support_of_nonneg_ae hφnonneg hφint).2 hsupport
  simpa [φ, csIntegrand] using hpos

/-- The affine saddle chart preserves Lebesgue measure, even if its orientation is reversed. -/
private theorem kineticCsPath_chartMeasurePreserving {d : ℕ}
    (n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (w z : GKEK.Phase d) (hn : ‖n‖ = 1)
    (hE : ∀ y, inner ℝ n (E y) = 0) (hnw : inner ℝ n w = 1)
    (hP : ∀ s y, P (WithLp.toLp 2 (s, y)) = s • w + E y) :
    MeasurePreserving (fun c : GKEK.Chart (2 * d - 1) => z + P c) volume volume := by
  let V := EuclideanSpace ℝ (Fin (2 * d - 1))
  let q : GKEK.Chart (2 * d - 1) →L[ℝ] GKEK.Phase d :=
    ContinuousLinearMap.smulRight (WithLp.fstL 2 ℝ ℝ V) n +
      E.toContinuousLinearMap.comp (WithLp.sndL 2 ℝ ℝ V)
  have hqn (c : GKEK.Chart (2 * d - 1)) : ‖q c‖ = ‖c‖ := by
    have h1 : inner ℝ n n = 1 := by
      simp [hn]
    have h2 : inner ℝ (E c.snd) n = 0 := by rw [real_inner_comm, hE]
    have h3 : inner ℝ n (E c.snd) = 0 := hE _
    have h4 : inner ℝ (E c.snd) (E c.snd) = ‖c.snd‖ ^ 2 := by
      rw [real_inner_self_eq_norm_sq, E.norm_map]
    have hs : inner ℝ (c.fst • n + E c.snd) (c.fst • n + E c.snd) =
        ‖c.fst‖ ^ 2 + ‖c.snd‖ ^ 2 := by
      simp only [inner_add_add_self, inner_smul_left, inner_smul_right, h1, h2, h3, h4]
      simp
      ring_nf
    have hsq : ‖q c‖ ^ 2 = ‖c‖ ^ 2 := by
      calc
        ‖q c‖ ^ 2 = inner ℝ (q c) (q c) := (real_inner_self_eq_norm_sq _).symm
        _ = ‖c.fst‖ ^ 2 + ‖c.snd‖ ^ 2 := by simpa [q] using hs
        _ = ‖c‖ ^ 2 := by rw [WithLp.prod_norm_sq_eq_of_L2]
    nlinarith [norm_nonneg (q c), norm_nonneg c]
  have hqIso : Isometry q := Isometry.of_dist_eq fun c c' => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact hqn (c - c')
  let qli : GKEK.Chart (2 * d - 1) →ₗᵢ[ℝ] GKEK.Phase d :=
    q.toLinearMap.toLinearIsometry hqIso
  let v : GKEK.Phase d := P (WithLp.toLp 2 (1, (0 : V))) - n
  let sy : ℝ × V := WithLp.ofLp (P.symm v)
  let c₀ : V := sy.2
  have hvcoord : P (WithLp.toLp 2 (sy.1, sy.2)) = v := by
    change P (P.symm v) = v
    exact P.apply_symm_apply v
  have hPinner (s : ℝ) (y : V) :
      inner ℝ n (P (WithLp.toLp 2 (s, y))) = s := by
    calc
      inner ℝ n (P (WithLp.toLp 2 (s, y))) = inner ℝ n (s • w + E y) := by rw [hP]
      _ = inner ℝ n (s • w) + inner ℝ n (E y) := inner_add_right _ _ _
      _ = s * inner ℝ n w + 0 := by rw [inner_smul_right, hE]
      _ = s := by rw [hnw]; ring
  have hnn : inner ℝ n n = 1 := by
    simp [hn]
  have houter : inner ℝ n v = 0 := by
    dsimp [v]
    calc
      inner ℝ n (P (WithLp.toLp 2 (1, (0 : V))) - n) =
          inner ℝ n (P (WithLp.toLp 2 (1, (0 : V)))) - inner ℝ n n :=
        inner_sub_right _ _ _
      _ = 1 - 1 := by rw [hPinner 1 0, hnn]
      _ = 0 := by norm_num
  have hfirst : sy.1 = 0 := by
    have heq := hPinner sy.1 sy.2
    rw [hvcoord, houter] at heq
    exact heq.symm
  have hEc : E c₀ = w - n := by
    have hcoord : P (WithLp.toLp 2 (0, c₀)) =
        P (WithLp.toLp 2 (1, (0 : V))) - n := by
      simpa [c₀, hfirst] using hvcoord
    calc
      E c₀ = P (WithLp.toLp 2 (0, c₀)) := by rw [hP 0 c₀]; simp
      _ = P (WithLp.toLp 2 (1, (0 : V))) - n := hcoord
      _ = w - n := by rw [hP 1 0]; simp
  have hwEq : w = n + E c₀ := by rw [hEc]; abel
  have hqSurj : Function.Surjective qli := by
    intro x
    let xy := WithLp.ofLp (P.symm x)
    refine ⟨WithLp.toLp 2 (xy.1, xy.2 + xy.1 • c₀), ?_⟩
    change q (WithLp.toLp 2 (xy.1, xy.2 + xy.1 • c₀)) = x
    have hpx : P (WithLp.toLp 2 (xy.1, xy.2)) = x := by
      change P (P.symm x) = x
      exact P.apply_symm_apply x
    calc
      _ = xy.1 • n + E (xy.2 + xy.1 • c₀) := by simp [q]
      _ = xy.1 • w + E xy.2 := by rw [map_add, map_smul, hwEq]; module
      _ = x := by rw [← hpx, hP]
  let Q : GKEK.Chart (2 * d - 1) ≃ₗᵢ[ℝ] GKEK.Phase d :=
    LinearIsometryEquiv.ofSurjective qli hqSurj
  let T₀ : (ℝ × V) → (ℝ × V) := fun p => (p.1, p.2 + p.1 • c₀)
  have hT₀ : MeasurePreserving T₀ (volume : Measure (ℝ × V)) volume := by
    have hgm : Measurable (Function.uncurry fun (s : ℝ) (y : V) => y + s • c₀) := by
      fun_prop
    have h := MeasurePreserving.skew_product
      (MeasurePreserving.id (volume : Measure ℝ)) hgm
      (Filter.Eventually.of_forall fun s => map_add_right_eq_self volume (s • c₀))
    simpa [T₀, Measure.volume_eq_prod] using h
  let T : GKEK.Chart (2 * d - 1) → GKEK.Chart (2 * d - 1) :=
    fun c => WithLp.toLp 2 (T₀ (WithLp.ofLp c))
  have hT : MeasurePreserving T volume volume := by
    have hto := WithLp.volume_preserving_toLp ℝ V
    have hof := WithLp.volume_preserving_ofLp ℝ V
    simpa [T, Function.comp_def] using hto.comp (hT₀.comp hof)
  have hfactor (c : GKEK.Chart (2 * d - 1)) : Q (T c) = P c := by
    let xy := WithLp.ofLp c
    have hPxy : P c = xy.1 • w + E xy.2 := by
      change P (WithLp.toLp 2 (xy.1, xy.2)) = _
      exact hP xy.1 xy.2
    change q (WithLp.toLp 2 (xy.1, xy.2 + xy.1 • c₀)) = P c
    calc
      _ = xy.1 • n + E (xy.2 + xy.1 • c₀) := by simp [q]
      _ = xy.1 • w + E xy.2 := by rw [map_add, map_smul, hwEq]; module
      _ = P c := hPxy.symm
  have hPhi : (fun c : GKEK.Chart (2 * d - 1) => z + P c) =
      (fun x => z + Q x) ∘ T := by
    funext c
    simp [hfactor c]
  have htrans : MeasurePreserving (fun x : GKEK.Phase d => z + x) volume volume :=
    measurePreserving_add_left volume z
  rw [hPhi]
  exact htrans.comp (Q.measurePreserving.comp hT)

private theorem selectedSaddle_chartMeasurePreserving {d : ℕ}
    {U : GKEK.Pos d → ℝ} {γ a Hstar rstar : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    {IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY)
    (hγ : 0 < γ) :
    MeasurePreserving (fun c : GKEK.Chart (2 * d - 1) => z + P c) volume volume := by
  obtain ⟨hn, hnP, hE, ha, hP⟩ := hSaddle.chart
  have hnormp : 0 < ‖n.p‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hnP)
  have ha0 : 0 < a := by rw [ha]; positivity
  have hMn : inner ℝ n (GKEK.Mγ γ n) = γ * ‖n.p‖ ^ 2 := by
    simp [GKEK.Mγ, GKEK.Phase.mk, GKEK.Phase.p, GKEK.Phase.q,
      inner_add_right, inner_smul_right, real_inner_comm]
  have hw : inner ℝ n (a⁻¹ • GKEK.Mγ γ n) = 1 := by
    calc
      inner ℝ n (a⁻¹ • GKEK.Mγ γ n) = a⁻¹ * inner ℝ n (GKEK.Mγ γ n) := by
        rw [inner_smul_right]
      _ = a⁻¹ * (γ * ‖n.p‖ ^ 2) := by rw [hMn]
      _ = a⁻¹ * a := by rw [← ha]
      _ = 1 := by field_simp
  exact kineticCsPath_chartMeasurePreserving n E P (a⁻¹ • GKEK.Mγ γ n) z
    hn hE hw hP

private theorem kineticCsPath_current_regular {d : ℕ} {U : GKEK.Pos d → ℝ}
    {γ a Hstar rstar : ℝ} {qa qb : GKEK.Pos d} {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY)
    (hUlip : LocallyLipschitz U)
    {rtilde : ℝ} (hScale : 0 < rtilde ∧ 100 * rtilde < rstar)
    {I : Set ℝ} {Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hIY : I = {s | selectedSaddleLongitudinalProfile hSaddle s < 4 * rtilde} ∧
      Y = {y | selectedSaddleTransverseProfile hSaddle y < rtilde})
    (θ : KineticProfileCutoff) (sMinus sPlus : ℝ)
    (hEnds : I = Ioo sMinus sPlus ∧
      selectedSaddleLongitudinalProfile hSaddle sMinus = 4 * rtilde ∧
      selectedSaddleLongitudinalProfile hSaddle sPlus = 4 * rtilde)
    (χ : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (hχ : ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Y) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ h : GKEK.Phase d → ℝ, Measurable h →
        (∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ v ∂volume, |h v| ≤ M) →
      let g := selectedSaddleLongitudinalProfile hSaddle
      let δ := selectedSaddleDefectScale hSaddle
      let L := ∫ s in I, θ.toFun (g s / δ ε) * Real.exp (-g s / ε)
      let fLong := (kineticCsProfileTerms θ g δ I sMinus sPlus ε).2.2
      let F := fun v => GKEK.gibbsDensity U ε v • GKEK.Mγ γ
        (kineticCsField z P I Y χ fLong n v)
      0 < L ∧
        GKEK.Internal.Assembly.HasWeakPhaseDivergence F
          (GKEK.Internal.Assembly.weakPhaseDivergence F) ∧
        Integrable (GKEK.Internal.Assembly.weakPhaseDivergence F) volume ∧
        Integrable (fun v => h v * GKEK.Internal.Assembly.weakPhaseDivergence F v) volume := by
  classical
  let g := selectedSaddleLongitudinalProfile hSaddle
  let δ := selectedSaddleDefectScale hSaddle
  obtain ⟨-, hgconv, -, hg0⟩ := selectedSaddleProfileAssumptions hSaddle
  obtain ⟨-, hg00, -, hgbounded⟩ := selectedSaddleProfileTail4 hSaddle
  obtain ⟨h4rs, -, -, -⟩ := selectedSaddleProfileTail16 hSaddle
  obtain ⟨hδpos, -, hδlim, -⟩ := selectedSaddleDefectScale_spec hSaddle
  have hglip : LocallyLipschitz g :=
    locallyLipschitzOn_univ.1 (hgconv.locallyLipschitzOn isOpen_univ)
  have hrt : 0 < rtilde := hScale.1
  have hIopen : IsOpen I := by
    rw [hIY.1]
    exact isOpen_Iio.preimage hglip.continuous
  have h4rs' : 4 * rstar < selectedSaddleProfileRadius hSaddle := by
    simpa only [selectedSaddleProfileRadius] using h4rs
  have h4rt : 4 * rtilde < selectedSaddleProfileRadius hSaddle := by
    have hrstar : 0 < rstar := by nlinarith [hScale.2]
    have hrtstar : 4 * rtilde < rstar := by nlinarith [hScale.2]
    have hrstarR₀ : rstar < selectedSaddleProfileRadius hSaddle := by linarith
    exact hrtstar.trans hrstarR₀
  have hIbounded : Bornology.IsBounded I := by
    rw [hIY.1]
    apply hgbounded.subset
    intro s hs
    exact hs.trans h4rt
  have hI0 : (0 : ℝ) ∈ I := by
    rw [hIY.1]
    change selectedSaddleLongitudinalProfile hSaddle 0 < 4 * rtilde
    rw [hg00]
    linarith
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), δ ε < rtilde :=
    hδlim.eventually (gt_mem_nhds hrt)
  obtain ⟨ε₀, hε₀, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  refine ⟨ε₀, hε₀, fun ε hε hεε₀ h hmeas ⟨M, hM, hh⟩ => ?_⟩
  have hδε : 0 < δ ε := hδpos ε hε
  have hδsmall : δ ε < rtilde := hsmall ⟨hε, hεε₀⟩
  have hLpos := kineticCsPath_normalizer_pos θ g (δ ε) ε I hgconv hg0 hg00
    hδε hε hIopen hIbounded hI0
  obtain ⟨c, hcl, hcs, hfield, hcoeff, hderall, hprof⟩ := csField_structure z n P I Y χ θ g δ ε
    sMinus sPlus rtilde hglip hg0 hEnds.1
    (by
      have h0 := hI0
      rw [hEnds.1] at h0
      exact h0.1.trans h0.2)
    hEnds.2.1 hEnds.2.2 hδε hδsmall hχ
  have hρ : LocallyLipschitz (GKEK.gibbsDensity U ε) :=
    gibbsDensity_locallyLipschitz hUlip ε
  have hcurrent :
      (fun v => GKEK.gibbsDensity U ε v • GKEK.Mγ γ
        (kineticCsField z P I Y χ
          (kineticCsProfileTerms θ g δ I sMinus sPlus ε).2.2 n v)) =
      fun v => (GKEK.gibbsDensity U ε v * c v) • GKEK.Mγ γ n := by
    funext v
    rw [hfield]
    simp only [Mγ_smul_phase, smul_smul]
  have hcρ : LocallyLipschitz (fun v : GKEK.Phase d => GKEK.gibbsDensity U ε v * c v) :=
    locallyLipschitz_mul_real hρ hcl
  have hsm : LocallyLipschitz (fun t : ℝ => t • GKEK.Mγ γ n) :=
    ContDiff.locallyLipschitz (𝕂 := ℝ) (contDiff_id.smul contDiff_const)
  have hFl : LocallyLipschitz
      (fun v => GKEK.gibbsDensity U ε v • GKEK.Mγ γ
        (kineticCsField z P I Y χ
          (kineticCsProfileTerms θ g δ I sMinus sPlus ε).2.2 n v)) := by
    rw [hcurrent]
    exact hsm.comp hcρ
  have hFc : HasCompactSupport
      (fun v => GKEK.gibbsDensity U ε v • GKEK.Mγ γ
        (kineticCsField z P I Y χ
          (kineticCsProfileTerms θ g δ I sMinus sPlus ε).2.2 n v)) := by
    rw [hcurrent]
    exact (hcs.mul_left (f := GKEK.gibbsDensity U ε)).comp_left
      (g := fun t : ℝ => t • GKEK.Mγ γ n) (zero_smul ℝ _)
  let F := fun v => GKEK.gibbsDensity U ε v • GKEK.Mγ γ
    (kineticCsField z P I Y χ (kineticCsProfileTerms θ g δ I sMinus sPlus ε).2.2 n v)
  obtain ⟨hweak, hdivint⟩ :=
    GKEK.Internal.Assembly.hasWeakPhaseDivergence_of_locallyLipschitz F hFl hFc
  have hbound : ∀ᵐ v ∂volume, ‖h v‖ ≤ M := by
    filter_upwards [hh] with v hv
    simpa [Real.norm_eq_abs] using hv
  have hhint : Integrable (fun v => h v * GKEK.Internal.Assembly.weakPhaseDivergence F v) volume :=
    hdivint.bdd_mul hmeas.aestronglyMeasurable hbound
  exact ⟨hLpos, hweak, hdivint, hhint⟩

private theorem kineticCsPath_densityChart {d : ℕ} (U : GKEK.Pos d → ℝ)
    (ε Hstar C : ℝ) (hε : 0 < ε) (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (g ψ fLong : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (χ : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (c : GKEK.Phase d → ℝ) (q : GKEK.Phase d → ℝ)
    (L : ℝ) (sMinus sPlus : ℝ)
    (hρ : ∀ v, q v = Real.exp (-GKEK.ham U v / ε) * c v)
    (hC : C = Real.exp (-Hstar / ε) / L)
    (hcoeff : ∀ v, c v = χ (P.symm (v - z)).ofLp.2 *
      deriv fLong (P.symm (v - z)).ofLp.1)
    (hprof : ∀ t ∈ Ioo sMinus sPlus,
      deriv fLong t = -(ψ t * Real.exp (-g t / ε)) / L)
    (hham : ∀ t y, GKEK.ham U (z + P (WithLp.toLp 2 (t, y))) =
      Hstar - g t + G y + R t y) :
    ∀ t y, t ∈ Ioo sMinus sPlus →
      q (z + P (WithLp.toLp 2 (t, y))) =
        (-C * χ y) * ψ t * Real.exp (-(G y + R t y) / ε) := by
  intro t y ht
  have hcoeff' : c (z + P (WithLp.toLp 2 (t, y))) = χ y * deriv fLong t := by
    rw [hcoeff]
    simp only [add_sub_cancel_left, P.symm_apply_apply]
  have hprof' := hprof t ht
  rw [hρ, hham t y, hcoeff', hprof']
  have hexp :
      Real.exp (-(Hstar - g t + G y + R t y) / ε) * Real.exp (-g t / ε) =
        Real.exp (-Hstar / ε) * Real.exp (-(G y + R t y) / ε) := by
    rw [← Real.exp_add, show
      -(Hstar - g t + G y + R t y) / ε + -g t / ε =
        -Hstar / ε + -(G y + R t y) / ε by
          field_simp [ne_of_gt hε]
          ring, Real.exp_add]
  rw [hC]
  calc
    _ = -L⁻¹ * χ y * ψ t *
        (Real.exp (-(Hstar - g t + G y + R t y) / ε) * Real.exp (-g t / ε)) := by ring
    _ = -L⁻¹ * χ y * ψ t *
        (Real.exp (-Hstar / ε) * Real.exp (-(G y + R t y) / ε)) := by rw [hexp]
    _ = _ := by ring

set_option linter.style.haveILetI false in
private theorem kineticCsPath_cutoff_zero_off {θ : KineticProfileCutoff}
    {g : ℝ → ℝ} {I : Set ℝ} {r δ : ℝ} (hδ : 0 < δ)
    (hδr : δ < r) (hI : I = {s | g s < 4 * r})
    (hgcont : Continuous g) :
    ∀ s ∉ I, θ.toFun (g s / δ) = 0 ∧ deriv (fun t => θ.toFun (g t / δ)) s = 0 := by
  intro s hs
  have hgs : 4 * r ≤ g s := by
    rw [hI] at hs
    exact le_of_not_gt hs
  have hthreshold : 2 * δ < g s := by nlinarith
  have hratio : 2 < g s / δ := (lt_div_iff₀ hδ).2 hthreshold
  have hval : θ.toFun (g s / δ) = 0 := θ.zero _ hratio.le
  have hdivcont : Continuous (fun t => g t / δ) := hgcont.div_const δ
  have hnear : ∀ᶠ t in 𝓝 s, 2 < g t / δ :=
    hdivcont.continuousAt.eventually (lt_mem_nhds hratio)
  have hevent : (fun t => θ.toFun (g t / δ)) =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [hnear] with t ht
    exact θ.zero _ ht.le
  exact ⟨hval, by rw [hevent.deriv_eq]; simp⟩

set_option linter.style.haveILetI false in
private theorem kineticCsPath_divergence_chart_ae {d : ℕ}
    {U : GKEK.Pos d → ℝ} (hUlip : LocallyLipschitz U)
    {γ a Hstar rstar : ℝ} (hγ : 0 < γ) {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY)
    (rtilde : ℝ) (_hScale : 0 < rtilde ∧ 100 * rtilde < rstar)
    (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hIY : I = {s | selectedSaddleLongitudinalProfile hSaddle s < 4 * rtilde} ∧
      Y = {y | selectedSaddleTransverseProfile hSaddle y < rtilde})
    (θ : KineticProfileCutoff) (sMinus sPlus : ℝ)
    (hEnds : I = Ioo sMinus sPlus ∧
      selectedSaddleLongitudinalProfile hSaddle sMinus = 4 * rtilde ∧
      selectedSaddleLongitudinalProfile hSaddle sPlus = 4 * rtilde)
    (χ : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (hχ : ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Y)
    (ε : ℝ) (hε : 0 < ε) (hδε : 0 < selectedSaddleDefectScale hSaddle ε)
    (hδsmall : selectedSaddleDefectScale hSaddle ε < rtilde) :
    let g := selectedSaddleLongitudinalProfile hSaddle
    let G := selectedSaddleTransverseProfile hSaddle
    let δ := selectedSaddleDefectScale hSaddle
    let ψ : ℝ → ℝ := fun s => θ.toFun (g s / δ ε)
    let L := ∫ s in I, ψ s * Real.exp (-g s / ε)
    let fLong := (kineticCsProfileTerms θ g δ I sMinus sPlus ε).2.2
    let F := fun v => GKEK.gibbsDensity U ε v • GKEK.Mγ γ
      (kineticCsField z P I Y χ fLong n v)
    let R := selectedSaddleRemainder hSaddle
    ∀ᵐ p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) ∂volume,
        GKEK.Internal.Assembly.weakPhaseDivergence F (z + P (WithLp.toLp 2 p)) =
          -a * Real.exp (-Hstar / ε) / L * χ p.2 *
            Real.exp (-(G p.2 + R p.1 p.2) / ε) *
              (deriv ψ p.1 - ε⁻¹ * ψ p.1 * deriv (fun t => R t p.2) p.1) := by
  classical
  let g := selectedSaddleLongitudinalProfile hSaddle
  let G := selectedSaddleTransverseProfile hSaddle
  let δ := selectedSaddleDefectScale hSaddle
  let ψ : ℝ → ℝ := fun s => θ.toFun (g s / δ ε)
  let L := ∫ s in I, ψ s * Real.exp (-g s / ε)
  let fLong := (kineticCsProfileTerms θ g δ I sMinus sPlus ε).2.2
  let F := fun v => GKEK.gibbsDensity U ε v • GKEK.Mγ γ (kineticCsField z P I Y χ fLong n v)
  let R := selectedSaddleRemainder hSaddle
  let Φ : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) → GKEK.Phase d :=
    fun p => z + P (WithLp.toLp 2 p)
  obtain ⟨-, hgconv, hGconv, hg0⟩ := selectedSaddleProfileAssumptions hSaddle
  have hg00 := (selectedSaddleProfileTail4 hSaddle).2.1
  have hglip : LocallyLipschitz g :=
    locallyLipschitzOn_univ.1 (hgconv.locallyLipschitzOn isOpen_univ)
  have hlt : sMinus < sPlus := by
    have h0 : (0 : ℝ) ∈ I := by
      rw [hIY.1]
      change g 0 < 4 * rtilde
      change selectedSaddleLongitudinalProfile hSaddle 0 < 4 * rtilde
      rw [hg00]
      linarith [_hScale.1]
    rw [hEnds.1] at h0
    exact h0.1.trans h0.2
  obtain ⟨c, hcLip, -, hfield, hcoeff, hderall, hprof⟩ := csField_structure z n P I Y χ θ g δ ε
    sMinus sPlus rtilde hglip hg0 hEnds.1 hlt hEnds.2.1 hEnds.2.2 hδε hδsmall hχ
  let q : GKEK.Phase d → ℝ := fun v => GKEK.gibbsDensity U ε v * c v
  have hρlip : LocallyLipschitz (GKEK.gibbsDensity U ε) := gibbsDensity_locallyLipschitz hUlip ε
  have hqlip : LocallyLipschitz q := locallyLipschitz_mul_real hρlip hcLip
  let e : GKEK.Phase d := GKEK.Mγ γ n
  let w : GKEK.Phase d := a⁻¹ • e
  obtain ⟨hn, hnP, -, ha, hP⟩ := hSaddle.chart
  have ha0 : 0 < a := by
    have hnpsq : 0 < ‖n.p‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hnP)
    rw [ha]
    exact mul_pos hγ hnpsq
  have hchartMP := selectedSaddle_chartMeasurePreserving E P hSaddle hγ
  have hprodMP : MeasurePreserving Φ volume volume := by
    exact hchartMP.comp (WithLp.volume_preserving_toLp ℝ
      (EuclideanSpace ℝ (Fin (2 * d - 1))))
  have he : e = a • w := by
    dsimp [e, w]
    rw [smul_smul]
    simp [ha0.ne']
  have hdivPath := weakPhaseDivergence_affinePath_ae q hqlip a e w z E P hprodMP hP he
  have hpsilip : LocallyLipschitz ψ := csCutoff_locallyLipschitz θ hglip hg0 hδε
  have hψjoint : LocallyLipschitz
      (fun p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => ψ p.1) := by
    exact hpsilip.comp ((show ContDiff ℝ 1
      (fun p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => p.1) by fun_prop).locallyLipschitz)
  haveI instDiffusiveKineticCsPathIbpProductVolumeHaar :
      MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure
        (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)))) :=
    MeasureTheory.Measure.prod.instIsAddHaarMeasure volume volume
  have hRjoint : LocallyLipschitz
      (fun p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => R p.1 p.2) := by
    simpa [R, selectedSaddleRemainder] using
      kineticCsPath_remainderLocallyLipschitz U hUlip z P Hstar g G hgconv hGconv
  have hψae : ∀ᵐ p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) ∂volume,
      DifferentiableAt ℝ (fun p => ψ p.1) p := by
    filter_upwards [hψjoint.locallyLipschitzOn.ae_differentiableAt_of_mem
      (μ := volume) isOpen_univ] with p hp
    exact hp (Set.mem_univ p)
  have hRae : ∀ᵐ p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) ∂volume,
      DifferentiableAt ℝ (fun p => R p.1 p.2) p := by
    filter_upwards [hRjoint.locallyLipschitzOn.ae_differentiableAt_of_mem
      (μ := volume) isOpen_univ] with p hp
    exact hp (Set.mem_univ p)
  let C : ℝ := Real.exp (-Hstar / ε) / L
  have hL : L = ∫ t in Ioo sMinus sPlus, csIntegrand θ g (δ ε) ε t := by
    simp [L, hEnds.1, csIntegrand, ψ]
  have hρ (v : GKEK.Phase d) : q v =
      Real.exp (-GKEK.ham U v / ε) * c v := by
    change Real.exp (-GKEK.ham U v / ε) * c v = _
    rfl
  have hprof' (t : ℝ) (ht : t ∈ Ioo sMinus sPlus) :
      deriv fLong t = -(ψ t * Real.exp (-g t / ε)) / L := by
    have hp := hprof t ht
    change deriv fLong t =
      -csIntegrand θ g (δ ε) ε t /
        (∫ u in Ioo sMinus sPlus, csIntegrand θ g (δ ε) ε u) at hp
    rw [hL]
    simpa [csIntegrand, ψ] using hp
  have hham (t : ℝ) (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
      GKEK.ham U (Φ (t, y)) = Hstar - g t + G y + R t y := by
    simp [Φ, R, selectedSaddleRemainder]
    ring
  have hqChart := kineticCsPath_densityChart U ε Hstar C hε z P g ψ fLong G R χ c q L
    sMinus sPlus hρ (by rfl) hcoeff hprof' (by simpa [Φ] using hham)
  have hF : F = fun v => q v • e := by
    funext v
    simp only [F, q, e]
    rw [hfield, Mγ_smul_phase]
    simp [smul_smul]
  have hgcont : Continuous g := continuousOn_univ.mp (hgconv.continuousOn isOpen_univ)
  filter_upwards [hdivPath, hψae, hRae] with p hdiv hψ hR
  let fpath : ℝ → ℝ := fun t => q (z + P (WithLp.toLp 2 (t, p.2)))
  by_cases hpI : p.1 ∈ I
  · have hpI' : p.1 ∈ Ioo sMinus sPlus := by simpa [hEnds.1] using hpI
    have hline : HasDerivAt (fun t : ℝ => (t, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have hψline : DifferentiableAt ℝ ψ p.1 := by
      have hc := HasFDerivAt.comp p.1 hψ.hasFDerivAt hline.hasFDerivAt
      simpa [Function.comp_def, ψ] using hc.differentiableAt
    have hRline : DifferentiableAt ℝ (fun t => R t p.2) p.1 := by
      have hc := HasFDerivAt.comp p.1 hR.hasFDerivAt hline.hasFDerivAt
      simpa [Function.comp_def, R] using hc.differentiableAt
    let fexplicit : ℝ → ℝ := fun t => (-C * χ p.2) * ψ t *
      Real.exp (-(G p.2 + R t p.2) / ε)
    have hlocal : fpath =ᶠ[𝓝 p.1] fexplicit := by
      filter_upwards [isOpen_Ioo.mem_nhds hpI'] with t ht
      exact hqChart t p.2 ht
    have hpathderiv : deriv fpath p.1 =
        (-C * χ p.2) * Real.exp (-(G p.2 + R p.1 p.2) / ε) *
          (deriv ψ p.1 - ε⁻¹ * ψ p.1 * deriv (fun t => R t p.2) p.1) := by
      calc
        deriv fpath p.1 = deriv fexplicit p.1 := hlocal.deriv_eq
        _ = _ := kineticCsPath_scalarDerivative (χ p.2) C (G p.2) ε p.1 hψline hRline
    have hdivAt := hdiv
    calc
      GKEK.Internal.Assembly.weakPhaseDivergence F (z + P (WithLp.toLp 2 p)) =
          a * deriv fpath p.1 := by
        rw [hF]
        simpa [fpath] using hdivAt
      _ = -a * Real.exp (-Hstar / ε) / L * χ p.2 *
          Real.exp (-(G p.2 + R p.1 p.2) / ε) *
            (deriv ψ p.1 - ε⁻¹ * ψ p.1 * deriv (fun t => R t p.2) p.1) := by
        rw [hpathderiv]
        dsimp [C]
        ring
  · have hnot : p.1 ≤ sMinus ∨ sPlus ≤ p.1 := by
      rw [hEnds.1] at hpI
      simp only [mem_Ioo, not_and_or, not_lt] at hpI
      exact hpI
    have hqzero : ∀ t, t ∉ Ioo sMinus sPlus →
        q (z + P (WithLp.toLp 2 (t, p.2))) = 0 := by
      intro t ht
      have hd : deriv fLong t = 0 := by
        rw [hderall t]
        simp [ht]
      have hc := hcoeff (z + P (WithLp.toLp 2 (t, p.2)))
      have hc' : c (z + P (WithLp.toLp 2 (t, p.2))) = χ p.2 * deriv fLong t := by
        simpa [P.symm_apply_apply] using hc
      change GKEK.gibbsDensity U ε
        (z + P (WithLp.toLp 2 (t, p.2))) *
          c (z + P (WithLp.toLp 2 (t, p.2))) = 0
      rw [hc', hd]
      simp
    have hpathderivzero : deriv fpath p.1 = 0 := by
      rcases hnot with hleft | hright
      · apply deriv_eq_zero_of_const_left (c := 0)
        intro t ht
        apply hqzero t
        intro htI
        exact (not_lt_of_ge (ht.trans hleft)) htI.1
      · apply deriv_eq_zero_of_const_right (c := 0)
        intro t ht
        apply hqzero t
        intro htI
        exact (not_lt_of_ge (hright.trans ht)) htI.2
    have hdivzero : GKEK.Internal.Assembly.weakPhaseDivergence F
        (z + P (WithLp.toLp 2 p)) = 0 := by
      rw [hF]
      calc
        _ = a * deriv fpath p.1 := by simpa [fpath] using hdiv
        _ = 0 := by rw [hpathderivzero]; simp
    have hcut := kineticCsPath_cutoff_zero_off (θ := θ) (g := g) (I := I)
      (r := rtilde) (δ := δ ε) hδε hδsmall hIY.1 hgcont p.1 hpI
    rw [hdivzero, hcut.1, hcut.2]
    ring

set_option linter.style.haveILetI false in
private theorem kineticCsPath_term_integrableOn {d m : ℕ}
    {I : Set ℝ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hIbounded : Bornology.IsBounded I) (hYbounded : Bornology.IsBounded Y)
    (ψ : ℝ → ℝ) (hψlip : LocallyLipschitz ψ)
    (G : EuclideanSpace ℝ (Fin m) → ℝ) (hGcont : Continuous G)
    (R : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (hRlip : LocallyLipschitz (fun p : ℝ × EuclideanSpace ℝ (Fin m) => R p.1 p.2))
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχcont : Continuous χ)
    (hχcompact : HasCompactSupport χ)
    (Φ : ℝ × EuclideanSpace ℝ (Fin m) → GKEK.Phase d)
    (hΦcont : Continuous Φ) (hMP : MeasurePreserving Φ volume volume)
    (h : GKEK.Phase d → ℝ) (hhmeas : Measurable h)
    (M : ℝ) (hh : ∀ᵐ v ∂volume, |h v| ≤ M) (ε : ℝ)
    (first : Bool) :
    IntegrableOn (fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
      χ p.2 * (if first then deriv ψ p.1 else ψ p.1) *
        Real.exp (-(G p.2 + R p.1 p.2) / ε) *
        (if first then 1 else deriv (fun t => R t p.2) p.1) * h (Φ p)) (I ×ˢ Y) volume := by
  classical
  let V := EuclideanSpace ℝ (Fin m)
  haveI instDiffusiveKineticCsPathIbpTermProductVolumeHaar :
      MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure (ℝ × V)) :=
    MeasureTheory.Measure.prod.instIsAddHaarMeasure volume volume
  obtain ⟨r, hr, hball⟩ := (hIbounded.prod hYbounded).subset_ball_lt 0 (0 : ℝ × V)
  let K : Set (ℝ × V) := Metric.closedBall 0 r
  let K' : Set (ℝ × V) := Metric.closedBall 0 (r + 1)
  have hrpos : 0 < r := hr
  have hprodK : I ×ˢ Y ⊆ K := hball.trans Metric.ball_subset_closedBall
  have hKcompact : IsCompact K := isCompact_closedBall _ _
  have hK'compact : IsCompact K' := isCompact_closedBall _ _
  have hKinterior : K ⊆ interior K' := by
    intro p hp
    apply Metric.ball_subset_interior_closedBall
    apply Metric.mem_ball.mpr
    have hp' : dist p 0 ≤ r := by simpa [K] using hp
    calc
      dist p 0 ≤ r := hp'
      _ < r + 1 := by linarith
  have hRloc : LocallyLipschitzOn K' (fun p : ℝ × V => R p.1 p.2) :=
    hRlip.locallyLipschitzOn.mono (Set.subset_univ _)
  obtain ⟨CR, hCR⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK'compact hRloc
  have hRinterior : LipschitzOnWith CR (fun p : ℝ × V => R p.1 p.2) (interior K') :=
    hCR.mono interior_subset
  have hRderivBound : ∀ p ∈ K, |deriv (fun t => R t p.2) p.1| ≤ CR := by
    intro p hp
    let S : Set ℝ := {t | (t, p.2) ∈ interior K'}
    have hpS : p.1 ∈ S := hKinterior hp
    have hSopen : IsOpen S := by
      apply isOpen_interior.preimage
      exact continuous_id.prodMk continuous_const
    have hSnhds : S ∈ 𝓝 p.1 := hSopen.mem_nhds hpS
    have hline : LipschitzOnWith CR (fun t : ℝ => R t p.2) S := by
      intro t ht u hu
      have htu := hRinterior ht hu
      simpa [Prod.edist_eq] using htu
    have hbound := norm_deriv_le_of_lipschitzOn hSnhds hline
    simpa [Real.norm_eq_abs] using hbound
  have hψloc : LocallyLipschitzOn (Set.Icc (-(r + 1)) (r + 1)) ψ :=
    hψlip.locallyLipschitzOn.mono (Set.subset_univ _)
  have hψcont : Continuous ψ := hψlip.continuous
  obtain ⟨Cψval0, hCψval0⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn hψcont.continuousOn
  let Cψval : ℝ := max Cψval0 0
  have hψvalueBound : ∀ p ∈ K, |ψ p.1| ≤ Cψval := by
    intro p hp
    have hp' : dist p 0 ≤ r := by simpa [K] using hp
    have hfst : |p.1| ≤ r := by
      calc
        |p.1| = ‖p.1‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖p‖ := norm_fst_le p
        _ = dist p 0 := by rw [dist_eq_norm]; simp
        _ ≤ r := hp'
    have hpIcc : p.1 ∈ Set.Icc (-(r + 1)) (r + 1) := by
      rw [Set.mem_Icc]
      constructor <;> nlinarith [abs_le.mp hfst]
    have hbound := hCψval0 p.1 hpIcc
    have hbound' : |ψ p.1| ≤ Cψval0 := by
      simpa [Real.norm_eq_abs] using hbound
    exact hbound'.trans (le_max_left _ _)
  obtain ⟨Cψ, hCψ⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    isCompact_Icc hψloc
  have hψderivBound : ∀ p ∈ K, |deriv ψ p.1| ≤ Cψ := by
    intro p hp
    have hp' : dist p 0 ≤ r := by simpa [K] using hp
    have hfst : |p.1| ≤ r := by
      calc
        |p.1| = ‖p.1‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖p‖ := norm_fst_le p
        _ = dist p 0 := by rw [dist_eq_norm]; simp
        _ ≤ r := hp'
    have hpIcc : p.1 ∈ Set.Icc (-(r + 1)) (r + 1) := by
      rw [Set.mem_Icc]
      constructor <;> nlinarith [abs_le.mp hfst]
    have hopen : Set.Ioo (-(r + 1)) (r + 1) ∈ 𝓝 p.1 :=
      isOpen_Ioo.mem_nhds ⟨by have := abs_le.mp hfst; linarith [hr], by
        have := abs_le.mp hfst
        linarith [hr]⟩
    have hline : LipschitzOnWith Cψ ψ (Set.Ioo (-(r + 1)) (r + 1)) :=
      hCψ.mono (Set.Ioo_subset_Icc_self)
    have hbound := norm_deriv_le_of_lipschitzOn hopen hline
    simpa [Real.norm_eq_abs] using hbound
  let w : ℝ × V → ℝ := fun p => Real.exp (-(G p.2 + R p.1 p.2) / ε)
  have hGjoint : Continuous (fun p : ℝ × V => G p.2) := hGcont.comp continuous_snd
  have hRjoint : Continuous (fun p : ℝ × V => R p.1 p.2) := hRlip.continuous
  have hwcont : Continuous w := by
    exact Real.continuous_exp.comp ((hGjoint.add hRjoint).neg.div_const ε)
  obtain ⟨Cw0, hCw0⟩ := hK'compact.exists_bound_of_continuousOn hwcont.continuousOn
  let Cw : ℝ := max Cw0 0
  have hCw : ∀ p ∈ K', ‖w p‖ ≤ Cw := by
    intro p hp
    exact (hCw0 p hp).trans (le_max_left _ _)
  have hχbound : ∃ Cχ : ℝ, 0 ≤ Cχ ∧ ∀ y, |χ y| ≤ Cχ := by
    obtain ⟨C, hC⟩ := hχcont.bounded_above_of_compact_support hχcompact
    refine ⟨max C 0, le_max_right _ _, ?_⟩
    intro y
    have hCy : |χ y| ≤ C := by simpa [Real.norm_eq_abs] using hC y
    exact hCy.trans (le_max_left _ _)
  obtain ⟨Cχ, hCχ0, hCχ⟩ := hχbound
  have hhhmeas : Measurable (fun p : ℝ × V => h (Φ p)) := hhmeas.comp hΦcont.measurable
  have hhchart : ∀ᵐ p : ℝ × V ∂volume, |h (Φ p)| ≤ M := by
    exact hMP.quasiMeasurePreserving.ae hh
  have hderivψmeas : Measurable (fun p : ℝ × V => deriv ψ p.1) :=
    (measurable_deriv ψ).comp measurable_fst
  have hψmeas : Measurable (fun p : ℝ × V => ψ p.1) :=
    hψcont.measurable.comp measurable_fst
  let S : V → ℝ → ℝ := fun y t => R t y
  have hScont : Continuous S.uncurry := by
    change Continuous (fun p : V × ℝ => R p.2 p.1)
    exact hRlip.continuous.comp continuous_swap
  have hderivRmeas : Measurable (fun p : ℝ × V => deriv (fun t => R t p.2) p.1) := by
    have h := (measurable_deriv_with_param (𝕜 := ℝ) hScont).comp continuous_swap.measurable
    simpa [S, Function.comp_def] using h
  let D1 : ℝ × V → ℝ := fun p => if first then deriv ψ p.1 else ψ p.1
  let D2 : ℝ × V → ℝ := fun p =>
    if first then 1 else deriv (fun t => R t p.2) p.1
  have hD1meas : Measurable D1 := by
    by_cases hfirst : first
    · simpa [D1, hfirst] using hderivψmeas
    · simpa [D1, hfirst] using hψmeas
  have hD2meas : Measurable D2 := by
    by_cases hfirst : first
    · simp [D2, hfirst]
    · simpa [D2, hfirst] using hderivRmeas
  have htermmeas : Measurable (fun p : ℝ × V =>
      χ p.2 * D1 p * w p * D2 p * h (Φ p)) :=
    (((((hχcont.measurable.comp measurable_snd).mul hD1meas).mul
      hwcont.measurable).mul hD2meas).mul hhhmeas)
  have hKfinite : volume K < ⊤ := hKcompact.measure_lt_top
  let C1 : ℝ := if first then Cψ else Cψval
  let C2 : ℝ := if first then 1 else CR
  have hD1bound : ∀ p ∈ K, |D1 p| ≤ C1 := by
    intro p hp
    by_cases hfirst : first
    · simpa [D1, C1, hfirst] using hψderivBound p hp
    · simpa [D1, C1, hfirst] using hψvalueBound p hp
  have hD2bound : ∀ p ∈ K, |D2 p| ≤ C2 := by
    intro p hp
    by_cases hfirst : first
    · simp [D2, C2, hfirst]
    · simpa [D2, C2, hfirst] using hRderivBound p hp
  have hboundOnK : ∀ p ∈ K, |χ p.2 * D1 p * w p * D2 p| ≤
      Cχ * C1 * Cw * C2 := by
    intro p hp
    have hp' : p ∈ K' := interior_subset (hKinterior hp)
    have hW : |w p| ≤ Cw := by
      simpa [Real.norm_eq_abs] using hCw p hp'
    have hχp := hCχ p.2
    have hD1p := hD1bound p hp
    have hD2p := hD2bound p hp
    calc
      _ = |χ p.2| * |D1 p| * |w p| * |D2 p| := by
        simp only [abs_mul]
      _ ≤ Cχ * C1 * Cw * C2 := by
        gcongr
  have hfboundAE : ∀ᵐ p ∂(volume.restrict K),
      ‖χ p.2 * D1 p * w p * D2 p * h (Φ p)‖ ≤ Cχ * C1 * Cw * C2 * M := by
    rw [ae_restrict_iff' hKcompact.isClosed.measurableSet]
    filter_upwards [hhchart] with p hpbound hpk
    rw [Real.norm_eq_abs]
    calc
      _ = |χ p.2 * D1 p * w p * D2 p| * |h (Φ p)| := by rw [abs_mul]
      _ ≤ (Cχ * C1 * Cw * C2) * M :=
        mul_le_mul (hboundOnK p hpk) hpbound (abs_nonneg _) (by positivity)
      _ = Cχ * C1 * Cw * C2 * M := by ring
  have hfintK : IntegrableOn (fun p : ℝ × V =>
      χ p.2 * D1 p * w p * D2 p * h (Φ p)) K volume := by
    apply Measure.integrableOn_of_bounded hKfinite.ne
      htermmeas.aestronglyMeasurable
    exact hfboundAE
  exact hfintK.mono_set hprodK

set_option linter.style.haveILetI false in
/-- Equation (cp:eq:kinetic-cs-path-ibp). The generic forward current admits the stated longitudinal
integration-by-parts expansion for every measurable almost everywhere bounded multiplier. -/
theorem kineticCsPathIBP {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (γ a Hstar rstar : ℝ) (hγ : 0 < γ)
    (qa qb : GKEK.Pos d) (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY)
    (rtilde : ℝ) (hScale : 0 < rtilde ∧ 100 * rtilde < rstar)
    (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hIY : I = {s | selectedSaddleLongitudinalProfile hSaddle s < 4 * rtilde} ∧
      Y = {y | selectedSaddleTransverseProfile hSaddle y < rtilde})
    (theta : KineticProfileCutoff) (sMinus sPlus : ℝ)
    (hEnds : I = Ioo sMinus sPlus ∧
      selectedSaddleLongitudinalProfile hSaddle sMinus = 4 * rtilde ∧
      selectedSaddleLongitudinalProfile hSaddle sPlus = 4 * rtilde)
    (chi : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (hchi : ContDiff ℝ ∞ chi ∧ HasCompactSupport chi ∧
      tsupport chi ⊆ Y) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ →
      ∀ h : GKEK.Phase d → ℝ, Measurable h →
        (∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ v ∂volume, |h v| ≤ M) →
      let g := selectedSaddleLongitudinalProfile hSaddle
      let G := selectedSaddleTransverseProfile hSaddle
      let delta := selectedSaddleDefectScale hSaddle
      let psi : ℝ → ℝ := fun s => theta.toFun (g s / delta ε)
      let L : ℝ := ∫ s in I, psi s * Real.exp (-g s / ε)
      let fLong : ℝ → ℝ :=
        (kineticCsProfileTerms theta g delta I sMinus sPlus ε).2.2
      let F : GKEK.Phase d → GKEK.Phase d :=
        kineticCsField z P I Y chi fLong n
      let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
        selectedSaddleRemainder hSaddle
      0 < L ∧
        GKEK.Internal.Assembly.HasWeakPhaseDivergence
          (fun v => GKEK.gibbsDensity U ε v • GKEK.Mγ γ (F v))
          (GKEK.Internal.Assembly.weakPhaseDivergence
            (fun v => GKEK.gibbsDensity U ε v • GKEK.Mγ γ (F v))) ∧
        Integrable
          (GKEK.Internal.Assembly.weakPhaseDivergence
            (fun v => GKEK.gibbsDensity U ε v • GKEK.Mγ γ (F v))) volume ∧
        Integrable (fun v => h v *
          GKEK.Internal.Assembly.weakPhaseDivergence
            (fun v => GKEK.gibbsDensity U ε v • GKEK.Mγ γ (F v)) v) volume ∧
        -ε * ∫ v, h v *
          GKEK.Internal.Assembly.weakPhaseDivergence
            (fun v => GKEK.gibbsDensity U ε v • GKEK.Mγ γ (F v)) v ∂volume =
          ε * a * Real.exp (-Hstar / ε) / L *
            (∫ s in I, ∫ y in Y,
              chi y * deriv psi s * Real.exp (-(G y + R s y) / ε) *
                h (z + P (WithLp.toLp 2 (s, y))) ∂volume ∂volume) -
          a * Real.exp (-Hstar / ε) / L *
            (∫ s in I, ∫ y in Y,
              chi y * psi s * Real.exp (-(G y + R s y) / ε) *
                deriv (fun t => R t y) s *
                  h (z + P (WithLp.toLp 2 (s, y))) ∂volume ∂volume) := by
  classical
  obtain ⟨εreg, hεreg, hregular⟩ :=
    kineticCsPath_current_regular hSaddle hUlip hScale (I := I) (Y := Y) hIY theta sMinus sPlus
      hEnds chi ⟨hchi.1, hchi.2.1, hchi.2.2⟩
  obtain ⟨-, -, hδlim, -⟩ := selectedSaddleDefectScale_spec hSaddle
  have hδeventually : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      selectedSaddleDefectScale hSaddle ε < rtilde :=
    hδlim.eventually (gt_mem_nhds hScale.1)
  obtain ⟨εδ, hεδ, hδsmall⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.1 hδeventually
  have hε₀ : 0 < min εreg εδ := lt_min hεreg hεδ
  refine ⟨min εreg εδ, hε₀, fun ε hε hεε₀ h hmeas ⟨M, hM, hh⟩ => ?_⟩
  have hεreg' : ε < εreg := lt_of_lt_of_le hεε₀ (min_le_left _ _)
  have hεdelta' : ε < εδ := lt_of_lt_of_le hεε₀ (min_le_right _ _)
  have hdeltaSmall : selectedSaddleDefectScale hSaddle ε < rtilde :=
    hδsmall ⟨hε, hεdelta'⟩
  let g := selectedSaddleLongitudinalProfile hSaddle
  let G := selectedSaddleTransverseProfile hSaddle
  let delta := selectedSaddleDefectScale hSaddle
  let psi : ℝ → ℝ := fun s => theta.toFun (g s / delta ε)
  let L : ℝ := ∫ s in I, psi s * Real.exp (-g s / ε)
  let fLong : ℝ → ℝ :=
    (kineticCsProfileTerms theta g delta I sMinus sPlus ε).2.2
  let F : GKEK.Phase d → GKEK.Phase d := kineticCsField z P I Y chi fLong n
  let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
    selectedSaddleRemainder hSaddle
  obtain ⟨hLpos, hweak, hdivInt, hhInt⟩ :=
    hregular ε hε hεreg' h hmeas ⟨M, hM, hh⟩
  refine ⟨hLpos, hweak, hdivInt, hhInt, ?_⟩
  have hdeltaPos := (selectedSaddleDefectScale_spec hSaddle).1 ε hε
  have hdeltaSmall' : delta ε < rtilde := hdeltaSmall
  have hdivChart := kineticCsPath_divergence_chart_ae hUlip hγ hSaddle rtilde
    hScale I Y hIY theta sMinus sPlus hEnds chi
    ⟨hchi.1, hchi.2.1, hchi.2.2⟩ ε hε hdeltaPos hdeltaSmall'
  haveI instDiffusiveKineticCsPathIBPProductVolumeHaar :
      MeasureTheory.Measure.IsAddHaarMeasure
        (volume : Measure (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)))) :=
    MeasureTheory.Measure.prod.instIsAddHaarMeasure volume volume
  have hPhiMP : MeasurePreserving
      (fun p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
        z + P (WithLp.toLp 2 p)) volume volume := by
    exact (selectedSaddle_chartMeasurePreserving E P hSaddle hγ).comp
      (WithLp.volume_preserving_toLp ℝ (EuclideanSpace ℝ (Fin (2 * d - 1))))
  let Phi : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) → GKEK.Phase d :=
    fun p => z + P (WithLp.toLp 2 p)
  let Cchart : GKEK.Chart (2 * d - 1) ≃L[ℝ]
      ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) :=
    WithLp.prodContinuousLinearEquiv 2 ℝ ℝ _
  let PhiHome : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) ≃ₜ GKEK.Phase d :=
    Cchart.toHomeomorph.symm.trans P.toHomeomorph |>.trans (Homeomorph.addLeft z)
  have hPhiHome : (PhiHome : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) → GKEK.Phase d) =
      Phi := by
    funext p
    simp [PhiHome, Phi, Cchart, WithLp.prodContinuousLinearEquiv_symm_apply]
  have hPhiCont : Continuous Phi := by
    rw [← hPhiHome]
    exact PhiHome.continuous
  have hPhiEmb : MeasurableEmbedding Phi := by
    rw [← hPhiHome]
    exact PhiHome.measurableEmbedding
  have hPhaseChartIntegral :
      (∫ v, h v * GKEK.Internal.Assembly.weakPhaseDivergence
          (fun v => GKEK.gibbsDensity U ε v • GKEK.Mγ γ (F v)) v ∂volume) =
        ∫ p, h (Phi p) *
          GKEK.Internal.Assembly.weakPhaseDivergence
            (fun v => GKEK.gibbsDensity U ε v • GKEK.Mγ γ (F v)) (Phi p) ∂volume := by
    exact (hPhiMP.integral_comp hPhiEmb
      (fun v : GKEK.Phase d => h v *
        GKEK.Internal.Assembly.weakPhaseDivergence
          (fun v => GKEK.gibbsDensity U ε v • GKEK.Mγ γ (F v)) v)).symm
  obtain ⟨_, hgconv, hGconv, _⟩ := selectedSaddleProfileAssumptions hSaddle
  have hgcont : Continuous g := continuousOn_univ.mp (hgconv.continuousOn isOpen_univ)
  have hGcont : Continuous G := continuousOn_univ.mp (hGconv.continuousOn isOpen_univ)
  have hpsilip : LocallyLipschitz psi :=
    csCutoff_locallyLipschitz theta
      (locallyLipschitzOn_univ.1 (hgconv.locallyLipschitzOn isOpen_univ))
      ((selectedSaddleProfileAssumptions hSaddle).2.2.2) hdeltaPos
  have hRlip : LocallyLipschitz
      (fun p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => R p.1 p.2) := by
    simpa [R, selectedSaddleRemainder] using
      kineticCsPath_remainderLocallyLipschitz U hUlip z P Hstar g G hgconv hGconv
  obtain ⟨_, hg00, _, hgbounded⟩ := selectedSaddleProfileTail4 hSaddle
  obtain ⟨hYprofileBounded, _, _, _⟩ := selectedSaddleProfileTail8 hSaddle
  have hYprofileBounded' : Bornology.IsBounded
      {y | G y < selectedSaddleProfileRadius hSaddle} := by
    simpa only [G, selectedSaddleProfileRadius, selectedSaddleTransverseProfile] using
      hYprofileBounded
  have h4rstar : 4 * rstar < selectedSaddleProfileRadius hSaddle := by
    simpa only [selectedSaddleProfileRadius] using (selectedSaddleProfileTail16 hSaddle).1
  have hrstar : rtilde < rstar := by nlinarith [hScale.1, hScale.2]
  have h4rt : 4 * rtilde < selectedSaddleProfileRadius hSaddle := by
    have hrstarRadius : rstar < selectedSaddleProfileRadius hSaddle := by linarith
    nlinarith [hScale.2, hrstarRadius]
  have hrtRadius : rtilde < selectedSaddleProfileRadius hSaddle := by
    linarith [h4rt]
  have hIbounded : Bornology.IsBounded I := by
    rw [hIY.1]
    exact hgbounded.subset (fun s hs => lt_trans hs h4rt)
  have hYbounded : Bornology.IsBounded Y := by
    rw [hIY.2]
    exact hYprofileBounded'.subset (fun y hy => lt_trans hy hrtRadius)
  have hIopen : IsOpen I := by
    rw [hIY.1]
    exact isOpen_Iio.preimage hgcont
  have hYopen : IsOpen Y := by
    rw [hIY.2]
    exact isOpen_Iio.preimage hGcont
  have hchiZero : ∀ y, y ∉ Y → chi y = 0 := by
    intro y hy
    by_contra hne
    exact hy (hchi.2.2 (subset_tsupport _ hne))
  let A : (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) → ℝ := fun p =>
    chi p.2 * deriv psi p.1 * Real.exp (-(G p.2 + R p.1 p.2) / ε) * h (Phi p)
  let B : (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) → ℝ := fun p =>
    chi p.2 * psi p.1 * Real.exp (-(G p.2 + R p.1 p.2) / ε) *
      deriv (fun t => R t p.2) p.1 * h (Phi p)
  let k : ℝ := -a * Real.exp (-Hstar / ε) / L
  let b : (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) → ℝ :=
    fun p => k * (A p - ε⁻¹ * B p)
  have hAint : IntegrableOn A (I ×ˢ Y) volume := by
    simpa [A] using kineticCsPath_term_integrableOn hIbounded hYbounded
      psi hpsilip G hGcont R hRlip chi hchi.1.continuous hchi.2.1
      Phi hPhiCont hPhiMP h hmeas M hh ε true
  have hBint : IntegrableOn B (I ×ˢ Y) volume := by
    simpa [B] using kineticCsPath_term_integrableOn hIbounded hYbounded
      psi hpsilip G hGcont R hRlip chi hchi.1.continuous hchi.2.1
      Phi hPhiCont hPhiMP h hmeas M hh ε false
  have hchartAE : ∀ᵐ p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) ∂volume,
      h (Phi p) *
        GKEK.Internal.Assembly.weakPhaseDivergence
          (fun v => GKEK.gibbsDensity U ε v • GKEK.Mγ γ (F v)) (Phi p) =
        (I ×ˢ Y).indicator b p := by
    filter_upwards [hdivChart] with p hp
    by_cases hpIY : p ∈ I ×ˢ Y
    · rw [Set.indicator_of_mem hpIY]
      dsimp [b, k, A, B]
      rw [hp]
      ring
    · rw [Set.indicator_of_notMem hpIY]
      have hpout : p.1 ∉ I ∨ p.2 ∉ Y := by
        by_cases hp₁ : p.1 ∈ I
        · right
          intro hp₂
          exact hpIY ⟨hp₁, hp₂⟩
        · exact Or.inl hp₁
      rcases hpout with hpI | hpY
      · have hcut := kineticCsPath_cutoff_zero_off (θ := theta)
          (g := g) (I := I) (r := rtilde) (δ := delta ε)
          hdeltaPos hdeltaSmall hIY.1 hgcont p.1 hpI
        rw [hp, hcut.1, hcut.2]
        simp
      · rw [hp, hchiZero p.2 hpY]
        simp
  have hSmeas : MeasurableSet (I ×ˢ Y) :=
    hIopen.measurableSet.prod hYopen.measurableSet
  have hchartIntegral :
      (∫ p, h (Phi p) *
        GKEK.Internal.Assembly.weakPhaseDivergence
          (fun v => GKEK.gibbsDensity U ε v • GKEK.Mγ γ (F v)) (Phi p) ∂volume) =
        ∫ p in I ×ˢ Y, b p ∂volume := by
    calc
      _ = ∫ p, (I ×ˢ Y).indicator b p ∂volume :=
        integral_congr_ae hchartAE
      _ = ∫ p in I ×ˢ Y, b p ∂volume := integral_indicator hSmeas
  have hAprodInt : Integrable A
      ((volume.restrict I).prod (volume.restrict Y)) := by
    simpa [IntegrableOn, Measure.prod_restrict, Measure.volume_eq_prod] using hAint
  have hBprodInt : Integrable B
      ((volume.restrict I).prod (volume.restrict Y)) := by
    simpa [IntegrableOn, Measure.prod_restrict, Measure.volume_eq_prod] using hBint
  have hAiter : (∫ p in I ×ˢ Y, A p ∂volume) =
      (∫ s in I, ∫ y in Y,
        chi y * deriv psi s * Real.exp (-(G y + R s y) / ε) *
          h (Phi (s, y)) ∂volume ∂volume) := by
    calc
      _ = ∫ p, A p ∂((volume.restrict I).prod (volume.restrict Y)) := by
        simp [Measure.prod_restrict, Measure.volume_eq_prod]
      _ = _ := by
        simpa [A] using (MeasureTheory.integral_prod A hAprodInt)
  have hBiter : (∫ p in I ×ˢ Y, B p ∂volume) =
      (∫ s in I, ∫ y in Y,
        chi y * psi s * Real.exp (-(G y + R s y) / ε) *
          deriv (fun t => R t y) s * h (Phi (s, y)) ∂volume ∂volume) := by
    calc
      _ = ∫ p, B p ∂((volume.restrict I).prod (volume.restrict Y)) := by
        simp [Measure.prod_restrict, Measure.volume_eq_prod]
      _ = _ := by
        simpa [B] using (MeasureTheory.integral_prod B hBprodInt)
  have hBscaled : IntegrableOn (fun p => ε⁻¹ * B p) (I ×ˢ Y) volume := by
    exact hBint.const_mul ε⁻¹
  have hsetFormula : (∫ p in I ×ˢ Y, b p ∂volume) =
      k * ((∫ p in I ×ˢ Y, A p ∂volume) -
        ε⁻¹ * (∫ p in I ×ˢ Y, B p ∂volume)) := by
    calc
      _ = k * (∫ p in I ×ˢ Y, (A p - ε⁻¹ * B p) ∂volume) := by
        simpa [b] using
          (integral_const_mul k
            (fun p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => A p - ε⁻¹ * B p)
            (μ := volume.restrict (I ×ˢ Y)))
      _ = k * ((∫ p in I ×ˢ Y, A p ∂volume) -
          (∫ p in I ×ˢ Y, ε⁻¹ * B p ∂volume)) := by
        rw [integral_sub hAint hBscaled]
      _ = _ := by rw [integral_const_mul]
  calc
    _ = -ε * (∫ p, h (Phi p) *
        GKEK.Internal.Assembly.weakPhaseDivergence
          (fun v => GKEK.gibbsDensity U ε v • GKEK.Mγ γ (F v)) (Phi p) ∂volume) := by
      rw [hPhaseChartIntegral]
    _ = -ε * (∫ p in I ×ˢ Y, b p ∂volume) := by rw [hchartIntegral]
    _ = _ := by
      rw [hsetFormula, hAiter, hBiter]
      dsimp [k, Phi, L, psi, g, G, R, delta]
      field_simp [ne_of_gt hε, ne_of_gt hLpos]

end GKEK.Internal.Diffusive

end
