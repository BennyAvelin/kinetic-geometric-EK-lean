/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.ShPropBranchesLongitudinalBarrier.CuspLongitudinalCorrectionIntegrable
public import GeometricKineticEK.Frozen.Defs.gradP

/-!
# Regularity of the longitudinal barrier

The weak comparison step in the proof of Proposition (sh:prop:branches). -/

@[expose] public noncomputable section

open MeasureTheory Set Topology
open scoped ContDiff NNReal

namespace GKEK.Internal.Cusp

private theorem cuspLongitudinalLocallyLipschitzOn_comp
    {α β γ : Type*} [PseudoEMetricSpace α] [PseudoEMetricSpace β] [PseudoEMetricSpace γ]
    {s : Set α} {t : Set β} {f : α → β} {g : β → γ}
    (hf : LocallyLipschitzOn s f) (hg : LocallyLipschitzOn t g)
    (hmap : ∀ x ∈ s, f x ∈ t) : LocallyLipschitzOn s (g ∘ f) := by
  intro x hx
  obtain ⟨Kf, uf, huf, hKf⟩ := hf hx
  obtain ⟨Kg, ug, hug, hKg⟩ := hg (hmap x hx)
  obtain ⟨vg, hvg, hsubg⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hug
  have hpre : f ⁻¹' vg ∈ 𝓝[s] x :=
    (hf.continuousOn.continuousWithinAt hx).preimage_mem_nhdsWithin hvg
  let w : Set α := s ∩ uf ∩ f ⁻¹' vg
  have hw : w ∈ 𝓝[s] x := by
    dsimp [w]
    exact Filter.inter_mem (Filter.inter_mem self_mem_nhdsWithin huf) hpre
  have hwf : w ⊆ uf := by
    intro y hy
    exact hy.1.2
  have hwg : MapsTo f w ug := by
    intro y hy
    exact hsubg ⟨hy.2, hmap y hy.1.1⟩
  refine ⟨Kg * Kf, w, hw, ?_⟩
  exact hKg.comp (hKf.mono hwf) hwg

private theorem cuspLongitudinalLocallyLipschitzOn_const
    {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (s : Set α) (c : β) : LocallyLipschitzOn s (fun _ => c) := by
  intro x hx
  refine ⟨0, Set.univ, ?_, ?_⟩
  · simp
  · intro y hy z hz
    simp

private theorem cuspLongitudinalLocallyLipschitzOn_prodMk
    {d : ℕ} {s : Set (Phase d)} {f g : Phase d → ℝ}
    (hf : LocallyLipschitzOn s f) (hg : LocallyLipschitzOn s g) :
    LocallyLipschitzOn s (fun x => (f x, g x)) := by
  intro x hx
  obtain ⟨Kf, u, hu, hKf⟩ := hf hx
  obtain ⟨Kg, v, hv, hKg⟩ := hg hx
  refine ⟨max Kf Kg, u ∩ v, Filter.inter_mem hu hv, ?_⟩
  exact @LipschitzOnWith.prodMk (Phase d) ℝ ℝ
    (MetricSpace.toEMetricSpace.toPseudoEMetricSpace)
    inferInstance inferInstance (u ∩ v) f g Kf Kg
    (hKf.mono Set.inter_subset_left) (hKg.mono Set.inter_subset_right)

private theorem cuspLongitudinalLocallyLipschitzOn_mul
    {d : ℕ} {s : Set (Phase d)} {f g : Phase d → ℝ}
    (hf : LocallyLipschitzOn s f) (hg : LocallyLipschitzOn s g) :
    LocallyLipschitzOn s (fun x => f x * g x) := by
  let pair : Phase d → ℝ × ℝ := fun x => (f x, g x)
  have hpair : LocallyLipschitzOn s pair := cuspLongitudinalLocallyLipschitzOn_prodMk hf hg
  have hmulSmooth : ContDiff ℝ 1 (fun z : ℝ × ℝ => z.1 * z.2) := by
    fun_prop
  have hmulLoc : LocallyLipschitzOn Set.univ (fun z : ℝ × ℝ => z.1 * z.2) :=
    locallyLipschitzOn_univ.mpr (ContDiff.locallyLipschitz hmulSmooth)
  exact cuspLongitudinalLocallyLipschitzOn_comp hpair hmulLoc
    (fun _ _ => Set.mem_univ _)

private theorem cuspLongitudinalCenterlineLocallyLipschitz
    {f E : ℝ → ℝ} {γ ε R c₀ : ℝ}
    (hε : 0 < ε) (hc₀ : 0 < c₀)
    (hf : ConvexOn ℝ Set.univ f) (hf₀ : ∀ t, 0 ≤ f t)
    (hE : ∀ t ∈ Ioo 0 R,
      HasDerivAt E (γ * (ε / Real.sqrt (2 * (E t + f t)) -
        Real.sqrt (2 * (E t + f t)))) t)
    (hspeed : ∀ t ∈ Ioo 0 R, c₀ * (ε + f t) ≤ 2 * (E t + f t)) :
    LocallyLipschitzOn (Ioo 0 R) E := by
  let D : Set ℝ := Ioo 0 R
  have hEdiff : DifferentiableOn ℝ E D := by
    intro t ht
    exact (hE t ht).differentiableAt.differentiableWithinAt
  have hEcont : ContinuousOn E D := hEdiff.continuousOn
  have hfcont : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  have hEFcont : ContinuousOn (fun t => E t + f t) D := by
    exact hEcont.add (hfcont.continuousOn.mono (subset_univ D))
  have hradpos : ∀ t ∈ D, 0 < 2 * (E t + f t) := by
    intro t ht
    have hΩ : 0 < ε + f t := add_pos_of_pos_of_nonneg hε (hf₀ t)
    exact lt_of_lt_of_le (mul_pos hc₀ hΩ) (hspeed t ht)
  have hradcont : ContinuousOn (fun t => 2 * (E t + f t)) D :=
    continuousOn_const.mul hEFcont
  have hrootcont : ContinuousOn (fun t => Real.sqrt (2 * (E t + f t))) D :=
    Real.continuous_sqrt.continuousOn.comp hradcont (by intro t ht; exact mem_univ _)
  have hquotcont : ContinuousOn
      (fun t => ε / Real.sqrt (2 * (E t + f t))) D := by
    apply continuousOn_const.div hrootcont
    intro t ht
    exact ne_of_gt (Real.sqrt_pos.2 (hradpos t ht))
  have hderivRhscont : ContinuousOn
      (fun t => γ * (ε / Real.sqrt (2 * (E t + f t)) -
        Real.sqrt (2 * (E t + f t)))) D :=
    continuousOn_const.mul (hquotcont.sub hrootcont)
  have hderivcont : ContinuousOn (deriv E) D := by
    apply hderivRhscont.congr
    intro t ht
    exact (hE t ht).deriv
  have hEcontDiff : ContDiffOn ℝ 1 E D := by
    rw [show (1 : ℕ∞ω) = 0 + 1 by rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨hEdiff, by simp, (contDiffOn_zero.mpr hderivcont)⟩
  exact hEcontDiff.locallyLipschitzOn (convex_Ioo 0 R)

private theorem cuspLongitudinalDensity_locally_bounded
    {a₀ : ℝ} {f fctrl Dctrl : ℝ → ℝ}
    (control : CuspForceControls a₀ fctrl Dctrl) {C ε θ K R : ℝ}
    (hε : 0 < ε) (hθ : 0 < θ)
    (hR : R ≤ control.a₁) (hf : ConvexOn ℝ Set.univ f) (hf₀ : ∀ t, 0 ≤ f t) :
    let j := fun t : ℝ =>
      C * ε / (θ ^ 2 * (ε + f t) ^ (3 / 2 : ℝ)) +
        C * (control.F t + control.C_R * K ^ control.b *
          (ε ^ control.b + control.k t ^ control.b)) / (θ * (ε + f t))
    ∀ s ∈ Ioo 0 R, ∃ a b M, a < s ∧ s < b ∧ 0 ≤ M ∧
      (∀ t ∈ Icc a b, t ∈ Ioo 0 R) ∧ ∀ t ∈ Icc a b, ‖j t‖ ≤ M := by
  intro j s hs
  let a : ℝ := s / 2
  let b : ℝ := (s + R) / 2
  have has : 0 < a := by dsimp [a]; linarith [hs.1]
  have has' : a < s := by dsimp [a]; linarith [hs.1]
  have hsb : s < b := by dsimp [b]; linarith [hs.2]
  have hbR : b < R := by dsimp [b]; linarith [hs.2]
  have hJsub : Icc a b ⊆ Ico 0 control.a₁ := by
    intro t ht
    refine ⟨le_trans has.le ht.1, ?_⟩
    exact lt_of_le_of_lt ht.2 (lt_of_lt_of_le hbR hR)
  have hFboundExists := control.F_locally_bounded (Icc a b) isCompact_Icc hJsub
  obtain ⟨MFraw, hFbound⟩ := hFboundExists
  let MF : ℝ := max MFraw 0
  have hMFnonneg : 0 ≤ MF := le_max_right _ _
  have hFnonneg : ∀ t ∈ Icc a b, 0 ≤ control.F t := by
    intro t ht
    exact control.F_nonneg t (hJsub ht)
  have hFnorm : ∀ t ∈ Icc a b, ‖control.F t‖ ≤ MF := by
    intro t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hFnonneg t ht)]
    exact (hFbound t ht).trans (le_max_left _ _)
  have hfcont : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  have hΩcont : ContinuousOn (fun t => ε + f t) (Icc a b) :=
    continuousOn_const.add (hfcont.continuousOn.mono (subset_univ _))
  have hΩpos : ∀ t ∈ Icc a b, 0 < ε + f t := by
    intro t ht
    exact add_pos_of_pos_of_nonneg hε (hf₀ t)
  have hΩpowcont : ContinuousOn
      (fun t => (ε + f t) ^ (3 / 2 : ℝ)) (Icc a b) :=
    hΩcont.rpow_const (by
      intro t ht
      exact Or.inl (ne_of_gt (hΩpos t ht)))
  have hkcont : ContinuousOn control.k (Icc a b) :=
    control.k_locally_lipschitz.continuousOn.mono hJsub
  have hkpowcont : ContinuousOn (fun t => control.k t ^ control.b) (Icc a b) :=
    hkcont.rpow_const (by
      intro t ht
      exact Or.inr control.b_pos.le)
  let c₁ : ℝ → ℝ := fun t => C * ε / (θ ^ 2 * (ε + f t) ^ (3 / 2 : ℝ))
  let c₂ : ℝ → ℝ := fun t => C / (θ * (ε + f t))
  let c₃ : ℝ → ℝ := fun t =>
    C * control.C_R * K ^ control.b * (ε ^ control.b + control.k t ^ control.b) /
      (θ * (ε + f t))
  have hc₁cont : ContinuousOn c₁ (Icc a b) := by
    dsimp [c₁]
    apply continuousOn_const.div (continuousOn_const.mul hΩpowcont)
    intro t ht
    exact mul_ne_zero (pow_ne_zero _ hθ.ne')
      (ne_of_gt (Real.rpow_pos_of_pos (hΩpos t ht) _))
  have hc₂cont : ContinuousOn c₂ (Icc a b) := by
    dsimp [c₂]
    apply continuousOn_const.div (continuousOn_const.mul hΩcont)
    intro t ht
    exact mul_ne_zero hθ.ne' (ne_of_gt (hΩpos t ht))
  have hnum₃cont : ContinuousOn
      (fun t => C * control.C_R * K ^ control.b *
        (ε ^ control.b + control.k t ^ control.b)) (Icc a b) := by
    exact (continuousOn_const : ContinuousOn
      (fun _ : ℝ => C * control.C_R * K ^ control.b) (Icc a b)).mul
        (continuousOn_const.add hkpowcont)
  have hc₃cont : ContinuousOn c₃ (Icc a b) := by
    dsimp [c₃]
    apply hnum₃cont.div (continuousOn_const.mul hΩcont)
    intro t ht
    exact mul_ne_zero hθ.ne' (ne_of_gt (hΩpos t ht))
  obtain ⟨M₁raw, hM₁raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_norm.continuousOn.comp hc₁cont (by intro t ht; exact mem_univ _))
  obtain ⟨M₂raw, hM₂raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_norm.continuousOn.comp hc₂cont (by intro t ht; exact mem_univ _))
  obtain ⟨M₃raw, hM₃raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_norm.continuousOn.comp hc₃cont (by intro t ht; exact mem_univ _))
  let M₁ : ℝ := max M₁raw 0
  let M₂ : ℝ := max M₂raw 0
  let M₃ : ℝ := max M₃raw 0
  have hM₁nonneg : 0 ≤ M₁ := le_max_right _ _
  have hM₂nonneg : 0 ≤ M₂ := le_max_right _ _
  have hM₃nonneg : 0 ≤ M₃ := le_max_right _ _
  have hM₁ : ∀ t ∈ Icc a b, ‖c₁ t‖ ≤ M₁ := by
    intro t ht
    have hraw : ‖c₁ t‖ ≤ M₁raw := by
      simpa only [Function.comp_apply, norm_norm] using hM₁raw t ht
    exact hraw.trans (le_max_left _ _)
  have hM₂ : ∀ t ∈ Icc a b, ‖c₂ t‖ ≤ M₂ := by
    intro t ht
    have hraw : ‖c₂ t‖ ≤ M₂raw := by
      simpa only [Function.comp_apply, norm_norm] using hM₂raw t ht
    exact hraw.trans (le_max_left _ _)
  have hM₃ : ∀ t ∈ Icc a b, ‖c₃ t‖ ≤ M₃ := by
    intro t ht
    have hraw : ‖c₃ t‖ ≤ M₃raw := by
      simpa only [Function.comp_apply, norm_norm] using hM₃raw t ht
    exact hraw.trans (le_max_left _ _)
  have hsplit : ∀ t, j t = c₁ t + c₂ t * control.F t + c₃ t := by
    intro t
    dsimp [j, c₁, c₂, c₃]
    ring
  have hjbound : ∀ t ∈ Icc a b, ‖j t‖ ≤ M₁ + M₂ * MF + M₃ := by
    intro t ht
    rw [hsplit]
    calc
      ‖c₁ t + c₂ t * control.F t + c₃ t‖ ≤
          ‖c₁ t + c₂ t * control.F t‖ + ‖c₃ t‖ := norm_add_le _ _
      _ ≤ ‖c₁ t‖ + ‖c₂ t * control.F t‖ + ‖c₃ t‖ := by
        have hsum := norm_add_le (c₁ t) (c₂ t * control.F t)
        have htri := norm_add_le (c₁ t + c₂ t * control.F t) (c₃ t)
        nlinarith
      _ = ‖c₁ t‖ + ‖c₂ t‖ * ‖control.F t‖ + ‖c₃ t‖ := by rw [norm_mul]
      _ ≤ M₁ + M₂ * MF + M₃ := by
        have hprod : ‖c₂ t‖ * ‖control.F t‖ ≤ M₂ * MF :=
          mul_le_mul (hM₂ t ht) (hFnorm t ht) (norm_nonneg _) hM₂nonneg
        exact add_le_add (add_le_add (hM₁ t ht) hprod) (hM₃ t ht)
  refine ⟨a, b, M₁ + M₂ * MF + M₃, has', hsb, ?_, ?_, hjbound⟩
  · exact add_nonneg (add_nonneg hM₁nonneg (mul_nonneg hM₂nonneg hMFnonneg)) hM₃nonneg
  · intro t ht
    refine ⟨?_, ?_⟩
    · exact lt_of_lt_of_le has ht.1
    · exact lt_of_le_of_lt ht.2 hbR

private theorem cuspLongitudinalCorrectionLocallyLipschitz
    {a₀ : ℝ} {f fctrl Dctrl : ℝ → ℝ}
    (control : CuspForceControls a₀ fctrl Dctrl) {C ε θ K δ R : ℝ}
    (hC : 0 < C) (hε : 0 < ε) (hθ : 0 < θ) (hK : 0 < K)
    (hδ : 0 < δ) (hδR : δ < R) (hRa : R ≤ control.a₁)
    (hf : ConvexOn ℝ Set.univ f) (hf₀ : ∀ t, 0 ≤ f t) :
    let j := fun t : ℝ =>
      C * ε / (θ ^ 2 * (ε + f t) ^ (3 / 2 : ℝ)) +
        C * (control.F t + control.C_R * K ^ control.b *
          (ε ^ control.b + control.k t ^ control.b)) / (θ * (ε + f t))
    LocallyLipschitzOn (Ioo 0 R) (fun s => ∫ t in s..δ, j t ∂volume) := by
  intro j s hs
  obtain ⟨a, b, M, has, hsb, hM, hJrange, hbound⟩ :=
    cuspLongitudinalDensity_locally_bounded control hε hθ hRa hf hf₀ s hs
  have hjInterval : ∀ x ∈ Ioo 0 R, IntervalIntegrable j volume 0 x := by
    intro x hx
    have hxa₁ : x < control.a₁ := lt_of_lt_of_le hx.2 hRa
    have hfcont : ContinuousOn f (Icc 0 x) :=
      (hf.continuousOn isOpen_univ).mono (subset_univ _)
    have hfnn : ∀ t ∈ Icc 0 x, 0 ≤ f t := fun t ht => hf₀ t
    have hres := cuspLongitudinalCorrectionIntegrable control hC hε hθ hK
      hx.1 hxa₁ hfcont hfnn
    simpa [j] using hres.1
  have hδmem : δ ∈ Ioo 0 R := ⟨hδ, hδR⟩
  have hjδ := hjInterval δ hδmem
  let corr : ℝ → ℝ := fun x => ∫ t in x..δ, j t ∂volume
  let L : ℝ≥0 := ⟨M, hM⟩
  have hL : (L : ℝ) = M := by
    dsimp [L]
    exact NNReal.coe_mk M hM
  have hLip : LipschitzOnWith L corr (Icc a b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hxmem := hJrange x hx
    have hymem := hJrange y hy
    have hxint := hjInterval x hxmem
    have hyint := hjInterval y hymem
    have hprim : (∫ t in (0 : ℝ)..x, j t ∂volume) -
        ∫ t in (0 : ℝ)..y, j t ∂volume = ∫ t in y..x, j t ∂volume :=
      intervalIntegral.integral_interval_sub_left hxint hyint
    have hδx : (∫ t in (0 : ℝ)..δ, j t ∂volume) -
        ∫ t in (0 : ℝ)..x, j t ∂volume = corr x := by
      simpa [corr] using
        (intervalIntegral.integral_interval_sub_left hjδ hxint)
    have hδy : (∫ t in (0 : ℝ)..δ, j t ∂volume) -
        ∫ t in (0 : ℝ)..y, j t ∂volume = corr y := by
      simpa [corr] using
        (intervalIntegral.integral_interval_sub_left hjδ hyint)
    have hcorr : corr x - corr y = -∫ t in y..x, j t ∂volume := by
      linarith
    have hboundInt : ‖∫ t in y..x, j t ∂volume‖ ≤ M * |x - y| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      have htcc : t ∈ uIcc y x := uIoc_subset_uIcc ht
      have htminmax : t ∈ Icc (min y x) (max y x) := by
        simpa [uIcc] using htcc
      have htJ : t ∈ Icc a b := by
        refine ⟨le_trans (le_min hy.1 hx.1) htminmax.1, ?_⟩
        exact le_trans htminmax.2 (max_le hy.2 hx.2)
      exact hbound t htJ
    calc
      dist (corr x) (corr y) = ‖corr x - corr y‖ := by
        simpa using (dist_eq_norm (corr x) (corr y))
      _ = ‖∫ t in y..x, j t ∂volume‖ := by rw [hcorr]; simp
      _ ≤ M * |x - y| := hboundInt
      _ = M * dist x y := by rw [dist_eq_norm, Real.norm_eq_abs]
      _ = (L : ℝ) * dist x y := by rw [hL]
  have hN : Ioo a b ∈ 𝓝 s := isOpen_Ioo.mem_nhds ⟨has, hsb⟩
  have hwithin : Ioo 0 R ∩ Ioo a b ∈ 𝓝[Ioo 0 R] s := by
    apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    exact ⟨Ioo a b, hN, fun x hx => ⟨hx.2, hx.1⟩⟩
  refine ⟨L, Ioo 0 R ∩ Ioo a b, hwithin, ?_⟩
  apply hLip.mono
  intro x hx
  exact Ioo_subset_Icc_self hx.2

private theorem cuspLongitudinalGradient_add_const_at
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] (f : E → ℝ) (c : ℝ) (x : E)
    (hf : DifferentiableAt ℝ f x) :
    gradient (fun y => f y + c) x = gradient f x := by
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_gradient, toDual_gradient]
  rw [fderiv_fun_add hf (differentiableAt_const c)]
  simp

private theorem cuspLongitudinalGradient_polynomial
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] (ell : E →L[ℝ] ℝ) (x : E) (c D : ℝ) :
    gradient (fun y => (ell y ^ 2 / 2 - c) ^ 2 / D) x =
      (2 * (ell x ^ 2 / 2 - c) * ell x / D) •
        (InnerProductSpace.toDual ℝ E).symm ell := by
  let H : ℝ → ℝ := fun r => (r ^ 2 / 2 - c) ^ 2 / D
  let m : ℝ := 2 * (ell x ^ 2 / 2 - c) * ell x / D
  have hsq : HasDerivAt (fun r : ℝ => r ^ 2) (2 * ell x) (ell x) := by
    simpa using (hasDerivAt_pow 2 (ell x))
  have hhalf : HasDerivAt (fun r : ℝ => r ^ 2 / 2) (ell x) (ell x) := by
    have h := hsq.div_const (2 : ℝ)
    convert h using 1
    norm_num
  have hbase : HasDerivAt (fun r : ℝ => r ^ 2 / 2 - c) (ell x) (ell x) := by
    simpa using hhalf.sub_const c
  have hpow : HasDerivAt (fun r : ℝ => (r ^ 2 / 2 - c) ^ 2)
      (2 * (ell x ^ 2 / 2 - c) * ell x) (ell x) := by
    convert hbase.pow 2 using 1
    ring
  have hH : HasDerivAt H m (ell x) := by
    simpa [H, m] using hpow.div_const D
  have hcomp := hH.hasFDerivAt.comp x ell.hasFDerivAt
  have hfd : fderiv ℝ (fun y : E => H (ell y)) x =
      m • ell := by
    calc
      fderiv ℝ (fun y : E => H (ell y)) x =
          (ContinuousLinearMap.toSpanSingleton ℝ
            m).comp ell := hcomp.fderiv
      _ = m • ell := by
        ext y
        simp [ContinuousLinearMap.comp_apply, m]
        ring
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_gradient, hfd, map_smul]
  simp [m]

private theorem cuspLongitudinalLocallyLipschitzOn_congr
    {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {s : Set α} {f g : α → β} (hf : LocallyLipschitzOn s f)
    (hfg : ∀ x ∈ s, f x = g x) : LocallyLipschitzOn s g := by
  intro x hx
  obtain ⟨K, u, hu, hK⟩ := hf hx
  let u' : Set α := u ∩ s
  have hu' : u' ∈ 𝓝[s] x := by
    dsimp [u']
    exact Filter.inter_mem hu self_mem_nhdsWithin
  refine ⟨K, u', hu', ?_⟩
  intro y hy z hz
  rw [← hfg y hy.2, ← hfg z hz.2]
  exact hK hy.1 hz.1

/-- Proves the weak comparison step in the proof of Proposition (sh:prop:branches): the longitudinal
barrier has the position and momentum regularity required by the truncated-slab comparison. -/
theorem cuspLongitudinalBarrierRegularity
    {d : ℕ} (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    {a₀ : ℝ} {f fctrl Dctrl : ℝ → ℝ}
    (control : CuspForceControls a₀ fctrl Dctrl)
    (hf : ConvexOn ℝ Set.univ f) (hf₀ : ∀ s, 0 ≤ f s)
    {γ ε θ K C δ R c₀ : ℝ} (_hγ : 0 < γ) (hε : 0 < ε) (hθ : 0 < θ)
    (hK : 0 < K) (hC : 0 < C) (hδ : 0 < δ) (hδR : δ < R)
    (hRa : R ≤ control.a₁) (hc₀ : 0 < c₀) {E : ℝ → ℝ}
    (hE : ∀ t ∈ Ioo 0 R,
      HasDerivAt E (γ * (ε / Real.sqrt (2 * (E t + f t)) -
        Real.sqrt (2 * (E t + f t)))) t)
    (hspeed : ∀ t ∈ Ioo 0 R, c₀ * (ε + f t) ≤ 2 * (E t + f t)) :
    let V : Set (Phase d) := {x | (WithLp.ofLp (Ψ x.q)).1 ∈ Ioo 0 R}
    let B : Phase d → ℝ := fun x =>
      cuspLongitudinalBarrier f control.F control.k C control.C_R control.b ε θ K δ E
        (WithLp.ofLp (Ψ x.q)).1 (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1
    LocallyLipschitzOn V B ∧
      (∀ x ∈ V, ContDiff ℝ 2 (fun p : Pos d => B (Phase.mk x.q p))) ∧
      LocallyLipschitzOn V (fun x => GKEK.gradP (fun w => B w.2) (0, x)) := by
  classical
  let qcoord : Phase d → ℝ := fun x => (WithLp.ofLp (Ψ x.q)).1
  let pcoord : Phase d → ℝ := fun x => (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1
  let V : Set (Phase d) := {x | qcoord x ∈ Ioo 0 R}
  let j : ℝ → ℝ := fun t =>
    C * ε / (θ ^ 2 * (ε + f t) ^ (3 / 2 : ℝ)) +
      C * (control.F t + control.C_R * K ^ control.b *
        (ε ^ control.b + control.k t ^ control.b)) / (θ * (ε + f t))
  let correction : ℝ → ℝ := fun s => ∫ t in s..δ, j t ∂volume
  let B : Phase d → ℝ := fun x =>
    cuspLongitudinalBarrier f control.F control.k C control.C_R control.b ε θ K δ E
      (qcoord x) (pcoord x)
  let first : Chart (d - 1) →L[ℝ] ℝ :=
    WithLp.fstL (p := 2) (𝕜 := ℝ) (α := ℝ)
      (β := EuclideanSpace ℝ (Fin (d - 1)))
  let qproj : Phase d →L[ℝ] Pos d := WithLp.fstL 2 ℝ (Pos d) (Pos d)
  let pproj : Phase d →L[ℝ] Pos d := WithLp.sndL 2 ℝ (Pos d) (Pos d)
  let ell : Pos d →L[ℝ] ℝ :=
    first.comp Ψ.linearIsometryEquiv.toContinuousLinearMap
  change LocallyLipschitzOn V B ∧
    (∀ x ∈ V, ContDiff ℝ 2 (fun p : Pos d => B (Phase.mk x.q p))) ∧
    LocallyLipschitzOn V (fun x => GKEK.gradP (fun w => B w.2) (0, x))
  have hfirst : ContDiff ℝ 1 first := first.contDiff
  have hqproj : ContDiff ℝ 1 qproj := qproj.contDiff
  have hpproj : ContDiff ℝ 1 pproj := pproj.contDiff
  have hΨ : ContDiff ℝ 1 Ψ.toContinuousAffineEquiv.toContinuousAffineMap :=
    ContinuousAffineMap.contDiff (n := 1)
      Ψ.toContinuousAffineEquiv.toContinuousAffineMap
  have hqEq : qcoord = fun x => first
      (Ψ.toContinuousAffineEquiv.toContinuousAffineMap (qproj x)) := by
    funext x
    simp [qcoord, qproj, first, Phase.q, WithLp.fstL_apply]
  have hpEq : pcoord = fun x => ell (pproj x) := by
    funext x
    simp [pcoord, pproj, ell, first, Phase.p, WithLp.sndL_apply]
  have hqSmooth : ContDiff ℝ 1 qcoord := by
    rw [hqEq]
    exact hfirst.comp (hΨ.comp hqproj)
  have hpSmooth : ContDiff ℝ 1 pcoord := by
    rw [hpEq]
    exact ell.contDiff.comp hpproj
  have hqAll : LocallyLipschitzOn Set.univ qcoord :=
    (contDiffOn_univ.mpr hqSmooth).locallyLipschitzOn convex_univ
  have hpAll : LocallyLipschitzOn Set.univ pcoord :=
    (contDiffOn_univ.mpr hpSmooth).locallyLipschitzOn convex_univ
  have hqV : LocallyLipschitzOn V qcoord := hqAll.mono (subset_univ V)
  have hpV : LocallyLipschitzOn V pcoord := hpAll.mono (subset_univ V)
  have hmap : ∀ x ∈ V, qcoord x ∈ Ioo 0 R := fun x hx => hx
  have hfAll : LocallyLipschitzOn Set.univ f := hf.locallyLipschitzOn isOpen_univ
  have hfIoo : LocallyLipschitzOn (Ioo 0 R) f := hfAll.mono (subset_univ _)
  have hfComp : LocallyLipschitzOn V (fun x => f (qcoord x)) :=
    cuspLongitudinalLocallyLipschitzOn_comp hqV hfIoo hmap
  have hELoc : LocallyLipschitzOn (Ioo 0 R) E :=
    cuspLongitudinalCenterlineLocallyLipschitz hε hc₀ hf hf₀ hE hspeed
  have hEComp : LocallyLipschitzOn V (fun x => E (qcoord x)) :=
    cuspLongitudinalLocallyLipschitzOn_comp hqV hELoc hmap
  have hcorrectionLoc : LocallyLipschitzOn (Ioo 0 R) correction := by
    simpa [correction, j] using
      (cuspLongitudinalCorrectionLocallyLipschitz control hC hε hθ hK
        hδ hδR hRa hf hf₀)
  have hcorrectionComp : LocallyLipschitzOn V (fun x => correction (qcoord x)) :=
    cuspLongitudinalLocallyLipschitzOn_comp hqV hcorrectionLoc hmap
  let Θ : Phase d → ℝ := fun x =>
    pcoord x ^ 2 / 2 - f (qcoord x) - E (qcoord x)
  let Ω : Phase d → ℝ := fun x => ε + f (qcoord x)
  let den : Phase d → ℝ := fun x => θ ^ 2 * Ω x ^ 2
  have hhalf : LocallyLipschitzOn V (fun x => pcoord x ^ 2 / 2) := by
    have hpow : LocallyLipschitzOn V (fun x : Phase d => pcoord x * pcoord x) :=
      cuspLongitudinalLocallyLipschitzOn_mul hpV hpV
    have hhalfMap : LocallyLipschitzOn Set.univ (fun r : ℝ => r / 2) :=
      locallyLipschitzOn_univ.mpr
        (ContDiff.locallyLipschitz (by fun_prop : ContDiff ℝ 1 (fun r : ℝ => r / 2)))
    have hcomp := cuspLongitudinalLocallyLipschitzOn_comp hpow hhalfMap
      (fun _ _ => Set.mem_univ _)
    change LocallyLipschitzOn V (fun x : Phase d => (pcoord x * pcoord x) / 2) at hcomp
    simpa only [pow_two] using hcomp
  have hTheta : LocallyLipschitzOn V Θ := by
    have h := (hhalf.sub hfComp).sub hEComp
    simpa only [Θ] using h
  have hEpsConst : LocallyLipschitzOn V (fun _ : Phase d => ε) :=
    cuspLongitudinalLocallyLipschitzOn_const V _
  have hOmega : LocallyLipschitzOn V Ω := by
    simpa only [Ω] using hEpsConst.add hfComp
  have hden : LocallyLipschitzOn V den := by
    have hthetaConst : LocallyLipschitzOn V (fun _ : Phase d => θ ^ 2) :=
      cuspLongitudinalLocallyLipschitzOn_const V _
    have hΩsq : LocallyLipschitzOn V (fun x : Phase d => Ω x * Ω x) :=
      cuspLongitudinalLocallyLipschitzOn_mul hOmega hOmega
    have h : LocallyLipschitzOn V (fun x : Phase d => θ ^ 2 * (Ω x * Ω x)) :=
      cuspLongitudinalLocallyLipschitzOn_mul hthetaConst hΩsq
    simpa only [den, pow_two] using h
  have hΩpos : ∀ x ∈ V, 0 < Ω x := by
    intro x hx
    exact add_pos_of_pos_of_nonneg hε (hf₀ (qcoord x))
  have hdenPos : ∀ x ∈ V, 0 < den x := by
    intro x hx
    exact mul_pos (pow_pos hθ _) (pow_pos (hΩpos x hx) _)
  have hlogLoc : LocallyLipschitzOn (Ioi (0 : ℝ)) Real.log := by
    have hlog : ContDiffOn ℝ 1 Real.log (Ioi (0 : ℝ)) :=
      (Real.contDiffOn_log (n := 1)).mono (by
        intro x hx
        exact Set.mem_compl_singleton_iff.mpr (ne_of_gt hx))
    exact hlog.locallyLipschitzOn (convex_Ioi 0)
  have hlogDen : LocallyLipschitzOn V (fun x => Real.log (den x)) :=
    cuspLongitudinalLocallyLipschitzOn_comp hden hlogLoc
      (fun x hx => hdenPos x hx)
  have hnegLoc : LocallyLipschitzOn Set.univ (fun r : ℝ => -r) :=
    locallyLipschitzOn_univ.mpr
      (ContDiff.locallyLipschitz (by fun_prop : ContDiff ℝ 1 (fun r : ℝ => -r)))
  have hnegLog : LocallyLipschitzOn V (fun x => -Real.log (den x)) :=
    cuspLongitudinalLocallyLipschitzOn_comp hlogDen hnegLoc
      (fun _ _ => Set.mem_univ _)
  have hexpLoc : LocallyLipschitzOn Set.univ Real.exp :=
    locallyLipschitzOn_univ.mpr
      (ContDiff.locallyLipschitz (by fun_prop : ContDiff ℝ 1 Real.exp))
  have hinvDen : LocallyLipschitzOn V (fun x => Real.exp (-Real.log (den x))) :=
    cuspLongitudinalLocallyLipschitzOn_comp
      (f := fun x : Phase d => -Real.log (den x))
      (g := fun r : ℝ => Real.exp r) hnegLog hexpLoc
      (fun _ _ => Set.mem_univ _)
  have hinvDen_eq : ∀ x ∈ V, Real.exp (-Real.log (den x)) = (den x)⁻¹ := by
    intro x hx
    rw [Real.exp_neg, Real.exp_log (hdenPos x hx)]
  have hfrac : LocallyLipschitzOn V (fun x => Θ x ^ 2 / den x) := by
    have hsq : LocallyLipschitzOn V (fun x : Phase d => Θ x * Θ x) :=
      cuspLongitudinalLocallyLipschitzOn_mul hTheta hTheta
    have hsq' : LocallyLipschitzOn V (fun x : Phase d => Θ x ^ 2) := by
      simpa only [pow_two] using hsq
    have hprod : LocallyLipschitzOn V
        (fun x : Phase d => Θ x ^ 2 * Real.exp (-Real.log (den x))) :=
      cuspLongitudinalLocallyLipschitzOn_mul hsq' hinvDen
    apply cuspLongitudinalLocallyLipschitzOn_congr hprod
    intro x hx
    rw [hinvDen_eq x hx, div_eq_mul_inv]
  have hBdecomp : B = fun x => Θ x ^ 2 / den x + correction (qcoord x) := by
    funext x
    simp [B, Θ, den, Ω, correction, j, cuspLongitudinalBarrier]
  have hBLoc : LocallyLipschitzOn V B := by
    apply cuspLongitudinalLocallyLipschitzOn_congr (hfrac.add hcorrectionComp)
    intro x hx
    exact (congrFun hBdecomp x).symm
  let v : Pos d := (InnerProductSpace.toDual ℝ (Pos d)).symm ell
  have hqSlice (x : Phase d) (p : Pos d) : qcoord (Phase.mk x.q p) = qcoord x := by
    simp [qcoord, Phase.q, Phase.mk]
  have hpSlice (x : Phase d) (p : Pos d) : pcoord (Phase.mk x.q p) = ell p := by
    simp [pcoord, ell, first, Phase.p, Phase.mk]
  have hBslice (x : Phase d) :
      (fun p : Pos d => B (Phase.mk x.q p)) = fun p =>
        (ell p ^ 2 / 2 - (f (qcoord x) + E (qcoord x))) ^ 2 /
          (θ ^ 2 * (ε + f (qcoord x)) ^ 2) + correction (qcoord x) := by
    funext p
    simp [B, cuspLongitudinalBarrier, correction, qcoord, pcoord,
      ell, first, Phase.q, Phase.p, Phase.mk]
    ring
  have hC2 : ∀ x ∈ V, ContDiff ℝ 2 (fun p : Pos d => B (Phase.mk x.q p)) := by
    intro x hx
    rw [hBslice x]
    fun_prop
  have hcoef : LocallyLipschitzOn V (fun x => 2 * Θ x * pcoord x / den x) := by
    have htwo : LocallyLipschitzOn V (fun _ : Phase d => (2 : ℝ)) :=
      cuspLongitudinalLocallyLipschitzOn_const V _
    have hnum : LocallyLipschitzOn V
        (fun x : Phase d => 2 * Θ x * pcoord x) := by
      have h2Θ := cuspLongitudinalLocallyLipschitzOn_mul htwo hTheta
      exact cuspLongitudinalLocallyLipschitzOn_mul h2Θ hpV
    have hnumInv : LocallyLipschitzOn V
        (fun x : Phase d => (2 * Θ x * pcoord x) * Real.exp (-Real.log (den x))) :=
      cuspLongitudinalLocallyLipschitzOn_mul hnum hinvDen
    apply cuspLongitudinalLocallyLipschitzOn_congr hnumInv
    intro x hx
    rw [hinvDen_eq x hx, div_eq_mul_inv]
  have hsmulContDiff : ContDiff ℝ 1 (fun r : ℝ => r • v) := by
    fun_prop
  have hsmulLoc : LocallyLipschitz (fun r : ℝ => r • v) :=
    locallyLipschitzOn_univ.mp
      ((contDiffOn_univ.mpr hsmulContDiff).locallyLipschitzOn convex_univ)
  have hgradFormula : ∀ x ∈ V,
      GKEK.gradP (fun w : ℝ × Phase d => B w.2) (0, x) =
        (2 * Θ x * pcoord x / den x) • v := by
    intro x hx
    let s : ℝ := qcoord x
    let c : ℝ := f s + E s
    let D : ℝ := θ ^ 2 * (ε + f s) ^ 2
    have hD : D ≠ 0 := by
      dsimp [D]
      have hΩ : 0 < ε + f s := add_pos_of_pos_of_nonneg hε (hf₀ s)
      exact mul_ne_zero (pow_ne_zero _ hθ.ne') (pow_ne_zero _ (ne_of_gt hΩ))
    have hdiff : DifferentiableAt ℝ
        (fun p : Pos d => (ell p ^ 2 / 2 - c) ^ 2 / D) x.p := by
      fun_prop
    have hgradAdd := cuspLongitudinalGradient_add_const_at
      (fun p : Pos d => (ell p ^ 2 / 2 - c) ^ 2 / D)
      (correction s) x.p hdiff
    change gradient (fun p : Pos d => B (Phase.mk x.q p)) x.p =
      (2 * Θ x * pcoord x / den x) • v
    rw [hBslice x]
    change gradient (fun p : Pos d =>
      (ell p ^ 2 / 2 - c) ^ 2 / D + correction s) x.p = _
    rw [hgradAdd]
    rw [cuspLongitudinalGradient_polynomial ell x.p c D]
    have hscalar :
        2 * (ell x.p ^ 2 / 2 - c) * ell x.p / D =
          2 * Θ x * pcoord x / den x := by
      dsimp [c, D, s, Θ, den, Ω]
      simp [pcoord, ell, first, Phase.p]
      ring
    rw [hscalar]
  have hvec : LocallyLipschitzOn V (fun x => (2 * Θ x * pcoord x / den x) • v) :=
    cuspLongitudinalLocallyLipschitzOn_comp
      (f := fun x => 2 * Θ x * pcoord x / den x)
      (g := fun r : ℝ => r • v)
      hcoef hsmulLoc.locallyLipschitzOn (fun _ _ => Set.mem_univ _)
  refine ⟨hBLoc, hC2, ?_⟩
  apply cuspLongitudinalLocallyLipschitzOn_congr hvec
  intro x hx
  exact (hgradFormula x hx).symm

end GKEK.Internal.Cusp

end
