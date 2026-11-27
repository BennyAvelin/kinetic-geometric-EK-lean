/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticDivergenceFiniteWeight
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Spatial mollification in the Lions slice estimate
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Convolution ENNReal Laplacian


namespace GKEK.Internal.Cauchy

private theorem phaseMollifierTsupportSubset {d : ℕ} (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    tsupport (phaseMollifier φ δ) ⊆ Metric.closedBall 0 δ.1 := by
  let a : ℝ := δ.1⁻¹
  let c : ℝ := (δ.1⁻¹) ^ (2 * d)
  change tsupport (fun y : Phase d => c • φ (a • y)) ⊆ _
  have hcomp : Continuous (fun y : Phase d => a • y) := by fun_prop
  have hsupport : tsupport (fun y : Phase d => φ (a • y)) ⊆
      (fun y : Phase d => a • y) ⁻¹' tsupport φ :=
    tsupport_comp_subset_preimage φ hcomp
  intro x hx
  have hx' : a • x ∈ tsupport φ := hsupport
    (tsupport_smul_subset_right (fun _ : Phase d => c) (fun y => φ (a • y)) hx)
  have hnorm : ‖a • x‖ ≤ 1 := by
    have h := Metric.mem_closedBall.mp (hφ.2.2.2.1 hx')
    simpa only [dist_zero_right] using h
  have ha : 0 < a := by simp [a, δ.2]
  have hnorm' : a * ‖x‖ ≤ 1 := by
    simpa [norm_smul, abs_of_pos ha] using hnorm
  have hmul : δ.1 * (a * ‖x‖) ≤ δ.1 := by
    simpa using mul_le_mul_of_nonneg_left hnorm' δ.2.le
  have hδa : δ.1 * a = 1 := by simp [a, δ.2.ne']
  have hxnorm : ‖x‖ ≤ δ.1 := by nlinarith [hmul]
  exact Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hxnorm)

private theorem phaseMollifierContDiff {d : ℕ} (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    ContDiff ℝ ∞ (phaseMollifier φ δ) := by
  have hcomp : ContDiff ℝ ∞ (fun y : Phase d => φ ((δ.1⁻¹) • y)) :=
    hφ.1.1.comp (by fun_prop)
  change ContDiff ℝ ∞
    (((δ.1⁻¹) ^ (2 * d)) • (fun y : Phase d => φ ((δ.1⁻¹) • y)))
  exact ContDiff.const_smul ((δ.1⁻¹) ^ (2 * d)) hcomp

private theorem phaseMollifyEqConvolution {d : ℕ} (φ : Phase d → ℝ)
    (δ : {δ : ℝ // 0 < δ}) (f : Phase d → ℝ) :
    phaseMollify φ δ f =
      f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] phaseMollifier φ δ := by
  funext x
  rfl

private theorem lionsSlicePhaseQOneLipschitz {d : ℕ} :
    LipschitzWith 1 (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change ‖(WithLp.ofLp x).1 - (WithLp.ofLp y).1‖ ≤ 1 * ‖x - y‖
  rw [one_mul, ← WithLp.ofLp_sub (p := (2 : ℝ≥0∞))]
  exact WithLp.norm_fst_le (p := (2 : ℝ≥0∞))
    (α := GKEK.Pos d) (β := GKEK.Pos d) (x - y)

private theorem lionsSliceGradientNormBoundOnCompact {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hLip : LocallyLipschitz U)
    {K : Set (GKEK.Phase d)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖gradient U x.q‖ ≤ C := by
  let Q : Set (GKEK.Pos d) := GKEK.Phase.q '' K
  have hQcompact : IsCompact Q := hK.image
    (lionsSlicePhaseQOneLipschitz (d := d)).continuous
  obtain ⟨δ, hδ, hQextUniv⟩ :=
    hQcompact.exists_cthickening_subset_open isOpen_univ (by intro q hq; trivial)
  let Qext : Set (GKEK.Pos d) := Metric.cthickening δ Q
  have hQextCompact : IsCompact Qext := hQcompact.cthickening
  obtain ⟨C, hUlip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    hQextCompact (hLip.locallyLipschitzOn (s := Qext))
  refine ⟨C, C.2, ?_⟩
  intro x hx
  have hqx : x.q ∈ Q := ⟨x, hx, rfl⟩
  have hqInterior : x.q ∈ interior Qext := by
    apply Metric.thickening_subset_interior_cthickening
    apply Metric.mem_thickening_iff.mpr
    refine ⟨x.q, hqx, ?_⟩
    simp [hδ]
  have hUlipInterior : LipschitzOnWith C U (interior Qext) :=
    hUlip.mono interior_subset
  have hderiv := norm_fderiv_le_of_lipschitzOn ℝ
    (isOpen_interior.mem_nhds hqInterior) hUlipInterior
  calc
    ‖gradient U x.q‖ = ‖fderiv ℝ U x.q‖ := by
      rw [gradient]
      exact (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.norm_map _
    _ ≤ C := hderiv

private theorem lionsSliceMomentumNormBoundOnCompact {d : ℕ}
    {K : Set (GKEK.Phase d)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖x.p‖ ≤ C := by
  have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp x).2)
    fun_prop
  have hnorm : Continuous (fun x : GKEK.Phase d => ‖x.p‖) :=
    continuous_norm.comp hp
  have hbdd : BddAbove ((fun x : GKEK.Phase d => ‖x.p‖) '' K) :=
    (hK.image hnorm).bddAbove
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x hx
  have hx' : ‖x.p‖ ∈ (fun x : GKEK.Phase d => ‖x.p‖) '' K := ⟨x, hx, rfl⟩
  exact (hC hx').trans (le_max_left _ _)

private theorem lionsSliceDriftNormBoundOnCompact {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (hLip : LocallyLipschitz U)
    {K : Set (GKEK.Phase d)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K,
      ‖gradient U x.q + γ • x.p‖ ≤ C := by
  obtain ⟨Cg, hCg, hgrad⟩ := lionsSliceGradientNormBoundOnCompact U hLip hK
  obtain ⟨Cp, hCp, hmom⟩ := lionsSliceMomentumNormBoundOnCompact hK
  refine ⟨Cg + |γ| * Cp, add_nonneg hCg (mul_nonneg (abs_nonneg γ) hCp), ?_⟩
  intro x hx
  calc
    ‖gradient U x.q + γ • x.p‖ ≤ ‖gradient U x.q‖ + ‖γ • x.p‖ := norm_add_le _ _
    _ = ‖gradient U x.q‖ + |γ| * ‖x.p‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ Cg + |γ| * Cp := add_le_add (hgrad x hx)
      (mul_le_mul_of_nonneg_left (hmom x hx) (abs_nonneg γ))

private theorem lionsSliceMeasurableGradient {d : ℕ} (U : GKEK.Pos d → ℝ) :
    Measurable (fun x : GKEK.Phase d => gradient U x.q) := by
  change Measurable (fun x : GKEK.Phase d =>
    (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm (fderiv ℝ U x.q))
  exact (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.continuous.measurable.comp
    ((measurable_fderiv ℝ U).comp
      (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).measurable)

private theorem lionsSliceCompactGibbsVolumeBound {d : ℕ}
    (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (K : Set (GKEK.Phase d))
    (hK : IsCompact K) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ volume.restrict K ≤ c • GKEK.gibbs U ε := by
  let ρ : GKEK.Phase d → ℝ := GKEK.gibbsDensity U ε
  let ρₑ : GKEK.Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (ρ x)
  obtain ⟨a, b, ha, hab, hbounds⟩ :=
    (kineticDivergenceFiniteWeight hd U ε hε hLip hU0 hConf).2 K hK
  have hρcont : Continuous ρ := by
    have hU : Continuous U := hLip.continuous
    have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
        (WithLp.ofLp x).1)
      fun_prop
    have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
        (WithLp.ofLp x).2)
      fun_prop
    dsimp [ρ]
    unfold GKEK.gibbsDensity
    unfold GKEK.ham
    fun_prop
  have hρmeas : Measurable ρₑ :=
    ENNReal.measurable_ofReal.comp hρcont.measurable
  have hleft : volume.withDensity (K.indicator fun _ => (1 : ℝ≥0∞)) =
      volume.restrict K := by
    change volume.withDensity (K.indicator (fun _ => (1 : ℝ≥0∞))) = volume.restrict K
    exact MeasureTheory.withDensity_indicator_one hK.measurableSet
  have hpoint : ∀ x : GKEK.Phase d,
      K.indicator (fun _ => (1 : ℝ≥0∞)) x ≤ ENNReal.ofReal a⁻¹ * ρₑ x := by
    intro x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      have hreal : 1 ≤ a⁻¹ * ρ x := by
        calc
          1 = a⁻¹ * a := by field_simp [ne_of_gt ha]
          _ ≤ a⁻¹ * ρ x := mul_le_mul_of_nonneg_left (hbounds x hx).1
            (inv_nonneg.mpr ha.le)
      have hnonneg : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.le
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul hnonneg]
      exact ENNReal.ofReal_le_ofReal hreal
    · simp [Set.indicator, hx]
  have hmeasure : volume.restrict K ≤ ENNReal.ofReal a⁻¹ • GKEK.gibbs U ε := by
    calc
      volume.restrict K = volume.withDensity (K.indicator fun _ => (1 : ℝ≥0∞)) := hleft.symm
      _ ≤ volume.withDensity (fun x => ENNReal.ofReal a⁻¹ * ρₑ x) :=
        MeasureTheory.withDensity_mono (ae_of_all _ hpoint)
      _ = ENNReal.ofReal a⁻¹ • volume.withDensity ρₑ := by
        change volume.withDensity (ENNReal.ofReal a⁻¹ • ρₑ) = _
        exact MeasureTheory.withDensity_smul (ENNReal.ofReal a⁻¹) hρmeas
      _ = ENNReal.ofReal a⁻¹ • GKEK.gibbs U ε := by
        simp [ρₑ, ρ, GKEK.gibbs, GKEK.gibbsDensity]
  exact ⟨ENNReal.ofReal a⁻¹, by simp, hmeasure⟩

set_option linter.style.haveILetI false in
private theorem lionsSliceLocalMemLp {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hd : 1 ≤ d) (ε T : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q) (hConf : QuadraticallyConfined U)
    (K : Set (GKEK.Phase d)) (hK : IsCompact K)
    (f : ℝ × GKEK.Phase d → ℝ)
    (hf : MemLp f 2 ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε))) :
    MemLp f 2 ((volume.restrict (Ioo (0 : ℝ) T)).prod (volume.restrict K)) := by
  obtain ⟨c, hc, hKmeasure⟩ :=
    lionsSliceCompactGibbsVolumeBound hd U ε hε hLip hU0 hConf K hK
  have hgibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    unfold GKEK.gibbs
    infer_instance
  haveI instCauchyLcSliceBoundGibbsSFinite : SFinite (GKEK.gibbs U ε) := hgibbsSFinite
  have hprod :
      (volume.restrict (Ioo (0 : ℝ) T)).prod (volume.restrict K) ≤
        c • ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)) := by
    calc
      (volume.restrict (Ioo (0 : ℝ) T)).prod (volume.restrict K) ≤
          (volume.restrict (Ioo (0 : ℝ) T)).prod (c • GKEK.gibbs U ε) :=
        Measure.prod_mono le_rfl hKmeasure
      _ = c • ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)) :=
        Measure.prod_smul_right c
  exact hf.of_measure_le_smul hc hprod

private theorem lionsSliceMemLpSlices {d : ℕ} (T : ℝ)
    (K : Set (GKEK.Phase d)) (f : ℝ × GKEK.Phase d → ℝ)
    (hf : MemLp f 2 ((volume.restrict (Ioo (0 : ℝ) T)).prod
      (volume.restrict K))) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      MemLp (fun x => f (t, x)) 2 (volume.restrict K) := by
  have hsections := hf.aestronglyMeasurable.prodMk_left
  have hsq := hf.integrable_sq.prod_right_ae
  filter_upwards [hsections, hsq] with t hmeas hint
  exact (memLp_two_iff_integrable_sq hmeas).2 hint

private theorem lionsSliceGibbsSpacetimeWithDensity {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U) :
  (volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε) =
      (volume.restrict (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (GKEK.Phase d)))).withDensity
        (fun z : ℝ × GKEK.Phase d =>
          ENNReal.ofReal (GKEK.gibbsDensity U ε z.2)) := by
  have hham : Continuous (GKEK.ham U) := by
    have hU : Continuous U := hLip.continuous
    have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
        (WithLp.ofLp x).1)
      fun_prop
    have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
        (WithLp.ofLp x).2)
      fun_prop
    unfold GKEK.ham
    fun_prop
  have hρ : Continuous (GKEK.gibbsDensity U ε) := by
    unfold GKEK.gibbsDensity
    exact Real.continuous_exp.comp (hham.neg.div_const ε)
  have hρm : Measurable (fun x : GKEK.Phase d =>
      ENNReal.ofReal (GKEK.gibbsDensity U ε x)) :=
    ENNReal.measurable_ofReal.comp hρ.measurable
  have hρm' : Measurable (fun x : GKEK.Phase d =>
      ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) := by
    simpa [GKEK.gibbsDensity] using hρm
  have hbase : (volume.restrict (Ioo (0 : ℝ) T)).prod
      (volume : Measure (GKEK.Phase d)) =
        volume.restrict (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    rw [MeasureTheory.Measure.restrict_prod_eq_prod_univ]
    rw [← MeasureTheory.Measure.volume_eq_prod ℝ (GKEK.Phase d)]
  rw [GKEK.gibbs, MeasureTheory.prod_withDensity_right hρm', hbase]
  rfl

private theorem lionsSliceCompactSpacetimeVolumeBound {d : ℕ}
    (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (_γ ε T : ℝ)
    (hε : 0 < ε) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (K : Set (ℝ × GKEK.Phase d))
    (hK : IsCompact K) (hKD : K ⊆ Ioo (0 : ℝ) T ×ˢ Set.univ) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ volume.restrict K ≤
      c • ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)) := by
  let D : Set (ℝ × GKEK.Phase d) := Ioo (0 : ℝ) T ×ˢ Set.univ
  let ρ : GKEK.Phase d → ℝ := GKEK.gibbsDensity U ε
  let ρₑ : GKEK.Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (ρ x)
  have hρcont : Continuous ρ := by
    unfold ρ GKEK.gibbsDensity
    have hU : Continuous U := hLip.continuous
    have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
        (WithLp.ofLp x).1)
      fun_prop
    have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
        (WithLp.ofLp x).2)
      fun_prop
    unfold GKEK.ham
    fun_prop
  have hρmeas : Measurable ρₑ := ENNReal.measurable_ofReal.comp hρcont.measurable
  have hKp : IsCompact (K.image Prod.snd) := hK.image continuous_snd
  obtain ⟨a, b, ha, hab, hρlower⟩ :=
    (kineticDivergenceFiniteWeight hd U ε hε hLip hU0 hConf).2 (K.image Prod.snd) hKp
  have hρlowerK (z : ℝ × GKEK.Phase d) (hz : z ∈ K) : a ≤ ρ z.2 :=
    (hρlower z.2 ⟨z, hz, rfl⟩).1
  have hνdensity :
      (volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε) =
        (volume.restrict D).withDensity (fun z => ρₑ z.2) := by
    simpa [D, ρ, ρₑ] using lionsSliceGibbsSpacetimeWithDensity U ε T hLip
  have hKmeas : MeasurableSet K := hK.measurableSet
  have hleft : (volume.restrict D).withDensity (K.indicator fun _ => (1 : ℝ≥0∞)) =
      volume.restrict K := by
    calc
      (volume.restrict D).withDensity (K.indicator fun _ => (1 : ℝ≥0∞)) =
          (volume.restrict D).restrict K := MeasureTheory.withDensity_indicator_one hKmeas
      _ = volume.restrict K := by
        rw [MeasureTheory.Measure.restrict_restrict hKmeas]
        rw [Set.inter_eq_left.mpr hKD]
  have hpoint (z : ℝ × GKEK.Phase d) :
      K.indicator (fun _ => (1 : ℝ≥0∞)) z ≤ ENNReal.ofReal a⁻¹ * ρₑ z.2 := by
    by_cases hz : z ∈ K
    · rw [Set.indicator_of_mem hz]
      have hreal : 1 ≤ a⁻¹ * ρ z.2 := by
        calc
          1 = a⁻¹ * a := by field_simp [ne_of_gt ha]
          _ ≤ a⁻¹ * ρ z.2 := mul_le_mul_of_nonneg_left (hρlowerK z hz)
            (inv_nonneg.mpr ha.le)
      have hnonneg : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.le
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul hnonneg]
      exact ENNReal.ofReal_le_ofReal hreal
    · simp [Set.indicator, hz]
  have hmeasure : volume.restrict K ≤ ENNReal.ofReal a⁻¹ •
      ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)) := by
    calc
      volume.restrict K = (volume.restrict D).withDensity
          (K.indicator fun _ => (1 : ℝ≥0∞)) := hleft.symm
      _ ≤ (volume.restrict D).withDensity
          (fun z => ENNReal.ofReal a⁻¹ * ρₑ z.2) :=
        MeasureTheory.withDensity_mono (ae_of_all _ hpoint)
      _ = ENNReal.ofReal a⁻¹ • (volume.restrict D).withDensity (fun z => ρₑ z.2) := by
        change (volume.restrict D).withDensity
            (ENNReal.ofReal a⁻¹ • fun z => ρₑ z.2) = _
        exact MeasureTheory.withDensity_smul (ENNReal.ofReal a⁻¹) (by fun_prop)
      _ = ENNReal.ofReal a⁻¹ •
          ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)) := by
        rw [← hνdensity]
  exact ⟨ENNReal.ofReal a⁻¹, by simp, hmeasure⟩

set_option linter.style.haveILetI false in
private theorem lionsSliceLocallyIntegrableOn {d : ℕ}
    (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (γ ε T : ℝ)
    (hε : 0 < ε) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (f : ℝ × GKEK.Phase d → ℝ)
    (hf : MemLp f 2 ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε))) :
    LocallyIntegrableOn f (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (GKEK.Phase d)))
      (volume : Measure (ℝ × GKEK.Phase d)) := by
  let D : Set (ℝ × GKEK.Phase d) := Ioo (0 : ℝ) T ×ˢ Set.univ
  have hDopen : IsOpen D := isOpen_Ioo.prod isOpen_univ
  rw [locallyIntegrableOn_iff hDopen.isLocallyClosed]
  intro K hKD hK
  obtain ⟨c, hc, hKmeasure⟩ :=
    lionsSliceCompactSpacetimeVolumeBound hd U γ ε T hε hLip hU0 hConf K hK hKD
  have hmem : MemLp f 2 (volume.restrict K) := hf.of_measure_le_smul hc hKmeasure
  haveI instCauchyLcSliceBoundFiniteVolumeRestrict : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  rw [IntegrableOn]
  exact hmem.integrable (by norm_num)

private theorem lionsSliceAELocallyIntegrableOnTimeSlice {d : ℕ}
    (I : Set ℝ) (D : Set (GKEK.Phase d)) (hI : IsOpen I) (hD : IsOpen D)
    (w : ℝ × GKEK.Phase d → ℝ)
    (hw : LocallyIntegrableOn w (I ×ˢ D) (volume.prod volume)) :
    ∀ᵐ t ∂volume.restrict I,
      LocallyIntegrableOn (fun x => w (t, x)) D volume := by
  classical
  obtain ⟨V, hVopen, hcover, hVint⟩ := hw.exists_nat_integrableOn
  have hSopen (n : ℕ) : IsOpen (V n ∩ (I ×ˢ D)) :=
    (hVopen n).inter (hI.prod hD)
  have hSint (n : ℕ) : Integrable (Set.indicator (V n ∩ (I ×ˢ D)) w)
      (volume.prod volume) :=
    (hVint n).integrable_indicator (hSopen n).measurableSet
  have hsections (n : ℕ) : ∀ᵐ t ∂volume,
      Integrable (fun x => Set.indicator
        ((fun x : GKEK.Phase d => (t, x)) ⁻¹' (V n ∩ (I ×ˢ D)))
        (fun x => w (t, x)) x) volume := by
    simpa only [Set.indicator_apply, Set.mem_preimage, Prod.mk.injEq] using
      (hSint n).prod_right_ae
  have hae : ∀ᵐ t ∂volume, ∀ n : ℕ,
      Integrable (fun x => Set.indicator
        ((fun x : GKEK.Phase d => (t, x)) ⁻¹' (V n ∩ (I ×ˢ D)))
        (fun x => w (t, x)) x) volume := ae_all_iff.2 hsections
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hI.measurableSet] with t ht htI
  have hlocal : ∀ n : ℕ, IntegrableOn (fun x => w (t, x))
      ((fun x : GKEK.Phase d => (t, x)) ⁻¹' (V n ∩ (I ×ˢ D))) volume := by
    intro n
    have hm : MeasurableSet ((fun x : GKEK.Phase d => (t, x)) ⁻¹'
        (V n ∩ (I ×ˢ D))) := by
      exact (hSopen n).measurableSet.preimage
        (continuous_const.prodMk continuous_id).measurable
    exact (integrable_indicator_iff hm).1 (ht n)
  intro x hx
  have htx : (t, x) ∈ I ×ˢ D := ⟨htI, hx⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (t, x) ∈ V n := by
    have h := hcover htx
    simpa only [Set.mem_iUnion] using h
  let S : Set (GKEK.Phase d) :=
    (fun y : GKEK.Phase d => (t, y)) ⁻¹' (V n ∩ (I ×ˢ D))
  have hxS : x ∈ S := by
    change (t, x) ∈ V n ∩ (I ×ˢ D)
    exact ⟨hn, htx⟩
  have hSsub : S ⊆ D := by
    intro y hy
    exact hy.2.2
  have hSnhds : S ∈ 𝓝[D] x := by
    have hopen : IsOpen S := by
      change IsOpen ((fun y : GKEK.Phase d => (t, y)) ⁻¹' (V n ∩ (I ×ˢ D)))
      exact (hSopen n).preimage (continuous_const.prodMk continuous_id)
    rw [nhdsWithin]
    exact Filter.mem_inf_iff.mpr ⟨S, hopen.mem_nhds hxS, D,
      Filter.mem_principal_self D, (inter_eq_left.2 hSsub).symm⟩
  exact ⟨S, hSnhds, hlocal n⟩

private theorem lionsSliceGoodTimes {d : ℕ} (hd : 1 ≤ d)
    (U : GKEK.Pos d → ℝ) (γ ε T : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (_K K₁ : Set (GKEK.Phase d))
    (hK₁ : IsCompact K₁) (u r : ℝ × GKEK.Phase d → ℝ)
    (hu : MemLp u 2 ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)))
    (hr : MemLp r 2 ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε))) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      LocallyIntegrable (fun x => u (t, x)) volume ∧
      LocallyIntegrable (fun x => r (t, x)) volume ∧
      MemLp (fun x => u (t, x)) 2 (volume.restrict K₁) ∧
      MemLp (fun x => r (t, x)) 2 (volume.restrict K₁) := by
  have huLoc := lionsSliceLocallyIntegrableOn hd U γ ε T hε hLip hU0 hConf u hu
  have hrLoc := lionsSliceLocallyIntegrableOn hd U γ ε T hε hLip hU0 hConf r hr
  have huSlices := lionsSliceAELocallyIntegrableOnTimeSlice
    (Ioo (0 : ℝ) T) Set.univ isOpen_Ioo isOpen_univ u huLoc
  have hrSlices := lionsSliceAELocallyIntegrableOnTimeSlice
    (Ioo (0 : ℝ) T) Set.univ isOpen_Ioo isOpen_univ r hrLoc
  have huLocalMem := lionsSliceLocalMemLp U hd ε T hε hLip hU0 hConf K₁ hK₁ u hu
  have hrLocalMem := lionsSliceLocalMemLp U hd ε T hε hLip hU0 hConf K₁ hK₁ r hr
  have huMemSlices := lionsSliceMemLpSlices T K₁ u huLocalMem
  have hrMemSlices := lionsSliceMemLpSlices T K₁ r hrLocalMem
  filter_upwards [huSlices, hrSlices, huMemSlices, hrMemSlices] with t htu htr hmu hmr
  exact ⟨(locallyIntegrableOn_univ).1 htu, (locallyIntegrableOn_univ).1 htr, hmu, hmr⟩

/-- The bounds on the mollified slices and their time derivative: convolution with the fixed phase
mollifier is smooth whenever the input is locally integrable. -/
theorem lionsSliceMollifySmooth {d : ℕ} (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (f : Phase d → ℝ) (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (phaseMollify φ δ f) := by
  have hcompact : HasCompactSupport (phaseMollifier φ δ) := by
    change IsCompact (tsupport (phaseMollifier φ δ))
    exact (isCompact_closedBall (0 : Phase d) δ.1).of_isClosed_subset
      (isClosed_tsupport _) (phaseMollifierTsupportSubset φ hφ δ)
  rw [phaseMollifyEqConvolution]
  exact hcompact.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf
    (phaseMollifierContDiff φ hφ δ)

private theorem lionsSliceContDiffLaplacianParam {d : ℕ}
    (F : GKEK.Phase d → GKEK.Pos d → ℝ)
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) (p₀ : GKEK.Pos d) :
    ContDiff ℝ ∞ (fun x => Δ (F x) p₀) := by
  let B : (GKEK.Phase d × GKEK.Pos d) → GKEK.Pos d → ℝ :=
    fun z p => F z.1 p
  have hB : ContDiff ℝ ∞ (Function.uncurry B) := by
    change ContDiff ℝ ∞ ((Function.uncurry F) ∘
      (fun z : (GKEK.Phase d × GKEK.Pos d) × GKEK.Pos d => (z.1.1, z.2)))
    exact hF.comp (by fun_prop)
  have hBder : ContDiff ℝ ∞ (fun z : GKEK.Phase d × GKEK.Pos d =>
      fderiv ℝ (B z) z.2) := hB.fderiv contDiff_snd (by simp)
  let e : Fin d → GKEK.Pos d := fun i => EuclideanSpace.single i 1
  have hsecond (i : Fin d) : ContDiff ℝ ∞
      (fun x => fderiv ℝ (fun p => fderiv ℝ (F x) p (e i)) p₀ (e i)) := by
    have hBderEval : ContDiff ℝ ∞
        (fun z : GKEK.Phase d × GKEK.Pos d => fderiv ℝ (B z) z.2 (e i)) := by
      exact (ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp hBder
    let C : GKEK.Phase d → GKEK.Pos d → ℝ :=
      fun x p => fderiv ℝ (F x) p (e i)
    have hC : ContDiff ℝ ∞ (Function.uncurry C) := by
      change ContDiff ℝ ∞ (fun z : GKEK.Phase d × GKEK.Pos d =>
        fderiv ℝ (B z) z.2 (e i))
      exact hBderEval
    have hCder : ContDiff ℝ ∞ (fun x => fderiv ℝ (C x) p₀) :=
      hC.fderiv contDiff_const (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp hCder
  have hsum : ContDiff ℝ ∞ (fun x =>
      ∑ i : Fin d, fderiv ℝ (fun p => fderiv ℝ (F x) p (e i)) p₀ (e i)) := by
    simpa using (ContDiff.sum (s := Finset.univ) (fun i hi => hsecond i))
  have hformula (x : GKEK.Phase d) : Δ (F x) p₀ =
      ∑ i : Fin d, fderiv ℝ (fun p => fderiv ℝ (F x) p (e i)) p₀ (e i) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (F x) (EuclideanSpace.basisFun (Fin d) ℝ)]
    simp only [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]
    apply Finset.sum_congr rfl
    intro i hi
    have hFx : ContDiff ℝ ∞ (F x) := by
      have h := hF.comp (contDiff_const.prodMk contDiff_id :
        ContDiff ℝ ∞ (fun p : GKEK.Pos d => (x, p)))
      simpa [Function.comp_def] using h
    have hfd : DifferentiableAt ℝ (fderiv ℝ (F x)) p₀ :=
      (contDiff_infty_iff_fderiv.mp hFx).2.differentiable (by simp) p₀
    let eᵢ := EuclideanSpace.single i (1 : ℝ)
    have happ := fderiv_clm_apply (c := fun p : GKEK.Pos d => fderiv ℝ (F x) p)
      (u := fun _ : GKEK.Pos d => eᵢ) hfd (differentiableAt_const eᵢ)
    have heval := congrArg (fun L : GKEK.Pos d →L[ℝ] ℝ => L eᵢ) happ
    have hsecond' : fderiv ℝ (fun p => fderiv ℝ (F x) p eᵢ) p₀ eᵢ =
        fderiv ℝ (fderiv ℝ (F x)) p₀ eᵢ eᵢ := by simpa using heval
    change fderiv ℝ (fderiv ℝ (F x)) p₀ eᵢ eᵢ = _
    rw [hsecond']
  have hEq : (fun x => Δ (F x) p₀) =
      fun x => ∑ i : Fin d,
        fderiv ℝ (fun p => fderiv ℝ (F x) p (e i)) p₀ (e i) := by
    funext x
    exact hformula x
  rw [hEq]
  exact hsum

private theorem lionsSliceContDiffLaplacianParamMoving {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] {d : ℕ}
    (F : A → GKEK.Pos d → ℝ) (hF : ContDiff ℝ ∞ (Function.uncurry F))
    (p₀ : A → GKEK.Pos d) (hp₀ : ContDiff ℝ ∞ p₀) :
    ContDiff ℝ ∞ (fun a => Δ (F a) (p₀ a)) := by
  let B : A × GKEK.Pos d → GKEK.Pos d → ℝ := fun z p => F z.1 p
  have hB : ContDiff ℝ ∞ (Function.uncurry B) := by
    change ContDiff ℝ ∞ ((Function.uncurry F) ∘
      (fun z : (A × GKEK.Pos d) × GKEK.Pos d => (z.1.1, z.2)))
    exact hF.comp (by fun_prop)
  have hBder : ContDiff ℝ ∞ (fun z : A × GKEK.Pos d =>
      fderiv ℝ (B z) z.2) := hB.fderiv contDiff_snd (by simp)
  let e : Fin d → GKEK.Pos d := fun i => EuclideanSpace.single i 1
  have hsecond (i : Fin d) : ContDiff ℝ ∞
      (fun a => fderiv ℝ (fun p => fderiv ℝ (F a) p (e i)) (p₀ a) (e i)) := by
    have hBderEval : ContDiff ℝ ∞
        (fun z : A × GKEK.Pos d => fderiv ℝ (B z) z.2 (e i)) := by
      exact (ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp hBder
    let C : A × GKEK.Pos d → GKEK.Pos d → ℝ :=
      fun z p => fderiv ℝ (F z.1) p (e i)
    have hC : ContDiff ℝ ∞ (Function.uncurry C) := by
      change ContDiff ℝ ∞
        ((fun z : A × GKEK.Pos d => fderiv ℝ (B z) z.2 (e i)) ∘
          fun z : (A × GKEK.Pos d) × GKEK.Pos d => (z.1.1, z.2))
      exact hBderEval.comp (by fun_prop)
    have hCder : ContDiff ℝ ∞ (fun z : A × GKEK.Pos d =>
        fderiv ℝ (C z) z.2) := hC.fderiv contDiff_snd (by simp)
    have hj : ContDiff ℝ ∞ (fun a : A => (a, p₀ a)) :=
      contDiff_id.prodMk hp₀
    have hEval : ContDiff ℝ ∞ (fun a : A => fderiv ℝ (C (a, p₀ a)) (p₀ a)) := by
      simpa [Function.comp_def] using hCder.comp hj
    exact (ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp hEval
  have hsum : ContDiff ℝ ∞ (fun a =>
      ∑ i : Fin d, fderiv ℝ (fun p => fderiv ℝ (F a) p (e i)) (p₀ a) (e i)) := by
    simpa using (ContDiff.sum (s := Finset.univ) (fun i hi => hsecond i))
  have hformula (a : A) : Δ (F a) (p₀ a) =
      ∑ i : Fin d, fderiv ℝ (fun p => fderiv ℝ (F a) p (e i)) (p₀ a) (e i) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (F a) (EuclideanSpace.basisFun (Fin d) ℝ)]
    simp only [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]
    apply Finset.sum_congr rfl
    intro i hi
    have hFa : ContDiff ℝ ∞ (F a) := by
      have h := hF.comp (contDiff_const.prodMk contDiff_id :
        ContDiff ℝ ∞ (fun p : GKEK.Pos d => (a, p)))
      simpa [Function.comp_def] using h
    have hfd : DifferentiableAt ℝ (fderiv ℝ (F a)) (p₀ a) :=
      (contDiff_infty_iff_fderiv.mp hFa).2.differentiable (by simp) (p₀ a)
    let eᵢ := EuclideanSpace.single i (1 : ℝ)
    have happ := fderiv_clm_apply (c := fun p : GKEK.Pos d => fderiv ℝ (F a) p)
      (u := fun _ : GKEK.Pos d => eᵢ) hfd (differentiableAt_const eᵢ)
    have heval := congrArg (fun L : GKEK.Pos d →L[ℝ] ℝ => L eᵢ) happ
    have hsecond' : fderiv ℝ (fun p => fderiv ℝ (F a) p eᵢ) (p₀ a) eᵢ =
        fderiv ℝ (fderiv ℝ (F a)) (p₀ a) eᵢ eᵢ := by simpa using heval
    change fderiv ℝ (fderiv ℝ (F a)) (p₀ a) eᵢ eᵢ = _
    rw [hsecond']
  have hEq : (fun a => Δ (F a) (p₀ a)) =
      fun a => ∑ i : Fin d,
        fderiv ℝ (fun p => fderiv ℝ (F a) p (e i)) (p₀ a) (e i) := by
    funext a
    exact hformula a
  rw [hEq]
  exact hsum

private theorem lionsSliceAdjointKernelFamilyContDiff {d : ℕ}
    (γ ε : ℝ) (k : GKEK.Phase d → ℝ) (hk : ContDiff ℝ ∞ k) :
    ContDiff ℝ ∞ (fun a : (GKEK.Phase d × GKEK.Pos d) × GKEK.Phase d =>
      -inner ℝ a.1.1.p
        (GKEK.gradQ (fun z => k (a.2 - z.2)) (0, a.1.1)) +
      inner ℝ (a.1.2 + γ • a.1.1.p)
        (GKEK.gradP (fun z => k (a.2 - z.2)) (0, a.1.1)) +
      γ * (d : ℝ) * k (a.2 - a.1.1) +
      γ * ε * GKEK.lapP (fun z => k (a.2 - z.2)) (0, a.1.1)) := by
  let Fq : (GKEK.Phase d × GKEK.Pos d) × GKEK.Phase d → GKEK.Pos d → ℝ := fun a q =>
    k (a.2 - GKEK.Phase.mk q a.1.1.p)
  let Fp : (GKEK.Phase d × GKEK.Pos d) × GKEK.Phase d → GKEK.Pos d → ℝ := fun a p =>
    k (a.2 - GKEK.Phase.mk a.1.1.q p)
  let phaseEquiv := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  let qMap : GKEK.Phase d →L[ℝ] GKEK.Pos d :=
    (ContinuousLinearMap.fst ℝ (GKEK.Pos d) (GKEK.Pos d)).comp
      phaseEquiv.toContinuousLinearMap
  let pMap : GKEK.Phase d →L[ℝ] GKEK.Pos d :=
    (ContinuousLinearMap.snd ℝ (GKEK.Pos d) (GKEK.Pos d)).comp
      phaseEquiv.toContinuousLinearMap
  have hmkq : ContDiff ℝ ∞ (fun a : ((GKEK.Phase d × GKEK.Pos d) ×
      GKEK.Phase d) × GKEK.Pos d => GKEK.Phase.mk a.2 (pMap a.1.1.1)) := by
    let phasePair : GKEK.Pos d × GKEK.Pos d →L[ℝ] GKEK.Phase d :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm :
        GKEK.Pos d × GKEK.Pos d →L[ℝ] GKEK.Phase d)
    change ContDiff ℝ ∞ (fun a : ((GKEK.Phase d × GKEK.Pos d) ×
      GKEK.Phase d) × GKEK.Pos d => phasePair (a.2, pMap a.1.1.1))
    exact phasePair.contDiff.comp (by fun_prop)
  have hmkp : ContDiff ℝ ∞ (fun a : ((GKEK.Phase d × GKEK.Pos d) ×
      GKEK.Phase d) × GKEK.Pos d => GKEK.Phase.mk (qMap a.1.1.1) a.2) := by
    let phasePair : GKEK.Pos d × GKEK.Pos d →L[ℝ] GKEK.Phase d :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm :
        GKEK.Pos d × GKEK.Pos d →L[ℝ] GKEK.Phase d)
    change ContDiff ℝ ∞ (fun a : ((GKEK.Phase d × GKEK.Pos d) ×
      GKEK.Phase d) × GKEK.Pos d => phasePair (qMap a.1.1.1, a.2))
    exact phasePair.contDiff.comp (by fun_prop)
  have hFq : ContDiff ℝ ∞ (Function.uncurry Fq) := by
    change ContDiff ℝ ∞ (fun a : ((GKEK.Phase d × GKEK.Pos d) ×
      GKEK.Phase d) × GKEK.Pos d =>
      k (a.1.2 - GKEK.Phase.mk a.2 (pMap a.1.1.1)))
    have hx : ContDiff ℝ ∞ (fun a : ((GKEK.Phase d × GKEK.Pos d) ×
        GKEK.Phase d) × GKEK.Pos d => a.1.2) := by fun_prop
    exact hk.comp (hx.sub hmkq)
  have hFp : ContDiff ℝ ∞ (Function.uncurry Fp) := by
    change ContDiff ℝ ∞ (fun a : ((GKEK.Phase d × GKEK.Pos d) ×
      GKEK.Phase d) × GKEK.Pos d =>
      k (a.1.2 - GKEK.Phase.mk (qMap a.1.1.1) a.2))
    have hx : ContDiff ℝ ∞ (fun a : ((GKEK.Phase d × GKEK.Pos d) ×
        GKEK.Phase d) × GKEK.Pos d => a.1.2) := by fun_prop
    exact hk.comp (hx.sub hmkp)
  have hqParam : ContDiff ℝ ∞ (fun a : (GKEK.Phase d × GKEK.Pos d) × GKEK.Phase d =>
      qMap a.1.1) := by
    exact qMap.contDiff.comp (by fun_prop)
  have hpParam : ContDiff ℝ ∞ (fun a : (GKEK.Phase d × GKEK.Pos d) × GKEK.Phase d =>
      pMap a.1.1) := by
    exact pMap.contDiff.comp (by fun_prop)
  have hFqder : ContDiff ℝ ∞ (fun a : (GKEK.Phase d × GKEK.Pos d) × GKEK.Phase d =>
      fderiv ℝ (Fq a) a.1.1.q) := by
    have h := hFq.fderiv hqParam (by simp)
    simpa [qMap, phaseEquiv, GKEK.Phase.q] using h
  have hFpder : ContDiff ℝ ∞ (fun a : (GKEK.Phase d × GKEK.Pos d) × GKEK.Phase d =>
      fderiv ℝ (Fp a) a.1.1.p) := by
    have h := hFp.fderiv hpParam (by simp)
    simpa [pMap, phaseEquiv, GKEK.Phase.p] using h
  have hgradQ : ContDiff ℝ ∞ (fun a : (GKEK.Phase d × GKEK.Pos d) × GKEK.Phase d =>
      GKEK.gradQ (fun z => k (a.2 - z.2)) (0, a.1.1)) := by
    unfold GKEK.gradQ
    change ContDiff ℝ ∞ (fun a =>
      (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm
        (fderiv ℝ (Fq a) a.1.1.q))
    exact (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.contDiff.comp hFqder
  have hgradP : ContDiff ℝ ∞ (fun a : (GKEK.Phase d × GKEK.Pos d) × GKEK.Phase d =>
      GKEK.gradP (fun z => k (a.2 - z.2)) (0, a.1.1)) := by
    unfold GKEK.gradP
    change ContDiff ℝ ∞ (fun a =>
      (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm
        (fderiv ℝ (Fp a) a.1.1.p))
    exact (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.contDiff.comp hFpder
  have hp₀ : ContDiff ℝ ∞ (fun a : (GKEK.Phase d × GKEK.Pos d) × GKEK.Phase d =>
      pMap a.1.1) := hpParam
  have hlap : ContDiff ℝ ∞ (fun a : (GKEK.Phase d × GKEK.Pos d) × GKEK.Phase d =>
      GKEK.lapP (fun z => k (a.2 - z.2)) (0, a.1.1)) := by
    change ContDiff ℝ ∞ (fun a => Δ (Fp a) a.1.1.p)
    exact lionsSliceContDiffLaplacianParamMoving Fp hFp _ hp₀
  have hkx : ContDiff ℝ ∞ (fun a : (GKEK.Phase d × GKEK.Pos d) × GKEK.Phase d =>
      k (a.2 - a.1.1)) := by fun_prop
  have hkernel : ContDiff ℝ ∞ (fun a : (GKEK.Phase d × GKEK.Pos d) × GKEK.Phase d =>
      -inner ℝ a.1.1.p
          (GKEK.gradQ (fun z => k (a.2 - z.2)) (0, a.1.1)) +
        inner ℝ (a.1.2 + γ • a.1.1.p)
          (GKEK.gradP (fun z => k (a.2 - z.2)) (0, a.1.1)) +
        γ * (d : ℝ) * k (a.2 - a.1.1) +
        γ * ε * GKEK.lapP (fun z => k (a.2 - z.2)) (0, a.1.1)) := by
    have h1 : ContDiff ℝ ∞ (fun a : (GKEK.Phase d × GKEK.Pos d) × GKEK.Phase d => inner ℝ a.1.1.p
        (GKEK.gradQ (fun z => k (a.2 - z.2)) (0, a.1.1))) := by
      exact (contDiff_inner.comp (hpParam.prodMk hgradQ))
    have h2 : ContDiff ℝ ∞ (fun a : (GKEK.Phase d × GKEK.Pos d) × GKEK.Phase d => inner ℝ (a.1.2 + γ • a.1.1.p)
        (GKEK.gradP (fun z => k (a.2 - z.2)) (0, a.1.1))) := by
      have hc : ContDiff ℝ ∞ (fun a : (GKEK.Phase d × GKEK.Pos d) × GKEK.Phase d =>
          a.1.2 + γ • pMap a.1.1) := by fun_prop
      exact contDiff_inner.comp (hc.prodMk hgradP)
    have h3 : ContDiff ℝ ∞ (fun a : (GKEK.Phase d × GKEK.Pos d) × GKEK.Phase d =>
        γ * (d : ℝ) * k (a.2 - a.1.1)) := by
      exact (ContDiff.const_smul (γ * (d : ℝ)) hkx)
    have h4 : ContDiff ℝ ∞ (fun a : (GKEK.Phase d × GKEK.Pos d) × GKEK.Phase d => γ * ε *
        GKEK.lapP (fun z => k (a.2 - z.2)) (0, a.1.1)) := by
      exact (ContDiff.const_smul (γ * ε) hlap)
    simpa only [smul_eq_mul, add_assoc] using h1.neg.add (h2.add (h3.add h4))
  exact hkernel

private theorem lionsSliceContinuousIteratedFDerivJoint {P X : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : P × X → ℝ) (hF : ContDiff ℝ ∞ F) (n : ℕ) :
    Continuous (fun a : P × X =>
      iteratedFDeriv ℝ n (fun z => F (a.1, z)) a.2) := by
  have hEq (a : P × X) :
      iteratedFDeriv ℝ n (fun z => F (a.1, z)) a.2 =
        (iteratedFDeriv ℝ n F (a.1, a.2)).compContinuousLinearMap
          (fun _ : Fin n => ContinuousLinearMap.inr ℝ P X) := by
    let L : X →L[ℝ] P × X := ContinuousLinearMap.inr ℝ P X
    let H : P × X → ℝ := fun z => F ((a.1, 0) + z)
    have hH : ContDiff ℝ ∞ H := hF.comp (by fun_prop)
    have h := L.iteratedFDeriv_comp_right hH a.2 (i := n) (by simp)
    rw [iteratedFDeriv_comp_add_left] at h
    simpa [L, H, Function.comp_def] using h
  have hcont := hF.continuous_iteratedFDeriv
    (show (n : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  have hmap : Continuous (fun a : P × X => (a.1, a.2)) := continuous_id
  have hcomp : Continuous (fun L : (P × X)[×n]→L[ℝ]ℝ =>
      L.compContinuousLinearMap (fun _ : Fin n => ContinuousLinearMap.inr ℝ P X)) := by
    fun_prop
  have h := hcomp.comp (hcont.comp hmap)
  exact Continuous.congr h (fun a => (hEq a).symm)

private theorem lionsSliceAdjointKernelDerivativeBoundsOnCompact {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hLip : LocallyLipschitz U)
    (K K₁ : Set (GKEK.Phase d)) (hK : IsCompact K) (hK₁ : IsCompact K₁)
    (k : GKEK.Phase d → ℝ) (hk : ContDiff ℝ ∞ k) :
    ∃ M : ℕ → ℝ, (∀ i, 0 ≤ M i) ∧
      ∀ i y, y ∈ K₁ → ∀ x ∈ K,
        ‖iteratedFDeriv ℝ i (fun z =>
          GKEK.phaseLebesgueAdjointFor .forward U γ ε (fun z0 => k (z - z0)) y) x‖ ≤ M i := by
  obtain ⟨Cg, hCg, hgrad⟩ := lionsSliceGradientNormBoundOnCompact U hLip hK₁
  let J : (GKEK.Phase d × GKEK.Pos d) × GKEK.Phase d → ℝ := fun a =>
    -inner ℝ a.1.1.p (GKEK.gradQ (fun z => k (a.2 - z.2)) (0, a.1.1)) +
      inner ℝ (a.1.2 + γ • a.1.1.p)
        (GKEK.gradP (fun z => k (a.2 - z.2)) (0, a.1.1)) +
      γ * (d : ℝ) * k (a.2 - a.1.1) +
      γ * ε * GKEK.lapP (fun z => k (a.2 - z.2)) (0, a.1.1)
  have hJ : ContDiff ℝ ∞ J :=
    lionsSliceAdjointKernelFamilyContDiff γ ε k hk
  have hderiv (i : ℕ) : Continuous (fun a :
      ((GKEK.Phase d × GKEK.Pos d) × GKEK.Phase d) =>
        iteratedFDeriv ℝ i (fun z => J (a.1, z)) a.2) :=
    lionsSliceContinuousIteratedFDerivJoint J hJ i
  let S : Set (((GKEK.Phase d × GKEK.Pos d) × GKEK.Phase d)) :=
    ((K₁ ×ˢ Metric.closedBall (0 : GKEK.Pos d) Cg) ×ˢ K)
  have hS : IsCompact S := hK₁.prod (isCompact_closedBall (0 : GKEK.Pos d) Cg) |>.prod hK
  let b : ℕ → ℝ := fun i =>
    sSup ((fun a : ((GKEK.Phase d × GKEK.Pos d) × GKEK.Phase d) =>
      ‖iteratedFDeriv ℝ i (fun z => J (a.1, z)) a.2‖) '' S)
  have hbounded (i : ℕ) : BddAbove
      ((fun a : ((GKEK.Phase d × GKEK.Pos d) × GKEK.Phase d) =>
        ‖iteratedFDeriv ℝ i (fun z => J (a.1, z)) a.2‖) '' S) := by
    apply (hS.image (continuous_norm.comp (hderiv i))).bddAbove
  have hb (i : ℕ) : ∀ a ∈ S,
      ‖iteratedFDeriv ℝ i (fun z => J (a.1, z)) a.2‖ ≤ b i := by
    intro a ha
    exact le_csSup (hbounded i) ⟨a, ha, rfl⟩
  let M : ℕ → ℝ := fun i => max (b i) 0
  have hM0 (i : ℕ) : 0 ≤ M i := le_max_right _ _
  refine ⟨M, hM0, ?_⟩
  intro i y hy x hx
  have hforce : ‖gradient U y.q‖ ≤ Cg := hgrad y hy
  have hparam : ((y, gradient U y.q), x) ∈ S := by
    exact ⟨⟨hy, Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hforce)⟩,
      hx⟩
  have hbound := hb i ((y, gradient U y.q), x) hparam
  have hJident (z : GKEK.Phase d) : J ((y, gradient U y.q), z) =
      GKEK.phaseLebesgueAdjointFor .forward U γ ε
        (fun z0 => k (z - z0)) y := by
    simp [J, GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
      GKEK.spatialLebesgueAdjoint]
  have hfun : (fun z => J ((y, gradient U y.q), z)) =
      (fun z => GKEK.phaseLebesgueAdjointFor .forward U γ ε
        (fun z0 => k (z - z0)) y) := by
    funext z
    exact hJident z
  rw [hfun] at hbound
  exact hbound.trans (le_max_left _ _)

private theorem lionsSliceAdjointKernel_eq_zero_of_not_mem_tsupport {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (k : GKEK.Phase d → ℝ)
    (x y : GKEK.Phase d) (hxy : x - y ∉ tsupport k) :
    GKEK.phaseLebesgueAdjointFor .forward U γ ε (fun z => k (x - z)) y = 0 := by
  let fq : GKEK.Pos d → GKEK.Phase d := fun q => x - GKEK.Phase.mk q y.p
  let fp : GKEK.Pos d → GKEK.Phase d := fun p => x - GKEK.Phase.mk y.q p
  let phasePair : GKEK.Pos d × GKEK.Pos d →L[ℝ] GKEK.Phase d :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm :
      GKEK.Pos d × GKEK.Pos d →L[ℝ] GKEK.Phase d)
  have hfq : Continuous fq := by
    change Continuous (fun q => x - phasePair (q, y.p))
    fun_prop
  have hfp : Continuous fp := by
    change Continuous (fun p => x - phasePair (y.q, p))
    fun_prop
  have hxyq : fq y.q ∉ tsupport k := by
    change x - GKEK.Phase.mk y.q y.p ∉ tsupport k
    have hmk : GKEK.Phase.mk y.q y.p = y := by
      change WithLp.toLp 2 (WithLp.ofLp y) = y
      exact WithLp.toLp_ofLp 2 y
    simpa [hmk] using hxy
  have hxyp : fp y.p ∉ tsupport k := by
    change x - GKEK.Phase.mk y.q y.p ∉ tsupport k
    have hmk : GKEK.Phase.mk y.q y.p = y := by
      change WithLp.toLp 2 (WithLp.ofLp y) = y
      exact WithLp.toLp_ofLp 2 y
    simpa [hmk] using hxy
  have hqmem : fq ⁻¹' (tsupport k)ᶜ ∈ 𝓝 y.q :=
    ((isClosed_tsupport k).isOpen_compl.preimage hfq).mem_nhds hxyq
  have hpmem : fp ⁻¹' (tsupport k)ᶜ ∈ 𝓝 y.p :=
    ((isClosed_tsupport k).isOpen_compl.preimage hfp).mem_nhds hxyp
  have hqzero : (fun q => k (fq q)) =ᶠ[𝓝 y.q] 0 := by
    filter_upwards [hqmem] with q hq
    have hs : fq q ∉ Function.support k := fun hs => hq (subset_closure hs)
    have hz : k (fq q) = 0 := by
      by_contra hne
      exact hs (Function.mem_support.mpr hne)
    simp [hz]
  have hpzero : (fun p => k (fp p)) =ᶠ[𝓝 y.p] 0 := by
    filter_upwards [hpmem] with p hp
    have hs : fp p ∉ Function.support k := fun hs => hp (subset_closure hs)
    have hz : k (fp p) = 0 := by
      by_contra hne
      exact hs (Function.mem_support.mpr hne)
    simp [hz]
  have hgradq : GKEK.gradQ (fun z => k (x - z.2)) (0, y) = 0 := by
    unfold GKEK.gradQ
    change gradient (fun q => k (x - GKEK.Phase.mk q y.p)) y.q = 0
    have hqzero' : (fun q => k (x - GKEK.Phase.mk q y.p)) =ᶠ[𝓝 y.q] 0 := by
      simpa [fq] using hqzero
    have h := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hqzero'
    simp [gradient, h]
  have hgradp : GKEK.gradP (fun z => k (x - z.2)) (0, y) = 0 := by
    unfold GKEK.gradP
    change gradient (fun p => k (x - GKEK.Phase.mk y.q p)) y.p = 0
    have hpzero' : (fun p => k (x - GKEK.Phase.mk y.q p)) =ᶠ[𝓝 y.p] 0 := by
      simpa [fp] using hpzero
    have h := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hpzero'
    simp [gradient, h]
  have hlap : GKEK.lapP (fun z => k (x - z.2)) (0, y) = 0 := by
    change Δ (fun p => k (x - GKEK.Phase.mk y.q p)) y.p = 0
    have hpzero' : (fun p => k (x - GKEK.Phase.mk y.q p)) =ᶠ[𝓝 y.p] 0 := by
      simpa [fp] using hpzero
    have h := (InnerProductSpace.laplacian_congr_nhds hpzero').self_of_nhds
    rw [h]
    change Δ (fun _ : GKEK.Pos d => (0 : ℝ)) y.p = 0
    exact congrFun (InnerProductSpace.laplacian_const (c := (0 : ℝ))) y.p
  have hvalue : k (x - y) = 0 := by
    by_contra hne
    exact hxy (subset_closure (Function.mem_support.mpr hne))
  rw [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
    GKEK.spatialLebesgueAdjoint, hgradq, hgradp, hvalue, hlap]
  simp

private theorem lionsSliceAdjointKernelIteratedFDeriv_eq_zero_of_not_mem_tsupport
    {d : ℕ} (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (k : GKEK.Phase d → ℝ)
    (y x : GKEK.Phase d) (i : ℕ) (hxy : x - y ∉ tsupport k) :
    iteratedFDeriv ℝ i (fun z => GKEK.phaseLebesgueAdjointFor .forward U γ ε
      (fun z0 => k (z - z0)) y) x = 0 := by
  let G : GKEK.Phase d → ℝ := fun z => GKEK.phaseLebesgueAdjointFor .forward U γ ε
    (fun z0 => k (z - z0)) y
  have hsupport : Function.support G ⊆ {z | z - y ∈ tsupport k} := by
    intro z hz
    by_contra hnot
    have hzero := lionsSliceAdjointKernel_eq_zero_of_not_mem_tsupport U γ ε k z y hnot
    exact (Function.mem_support.mp hz) hzero
  have hclosed : IsClosed {z : GKEK.Phase d | z - y ∈ tsupport k} :=
    (isClosed_tsupport k).preimage (continuous_id.sub continuous_const)
  have htsupport : tsupport G ⊆ {z | z - y ∈ tsupport k} :=
    closure_minimal hsupport hclosed
  have hderivSupport : tsupport (iteratedFDeriv ℝ i G) ⊆
      {z | z - y ∈ tsupport k} := (tsupport_iteratedFDeriv_subset i).trans htsupport
  have hnot : x ∉ tsupport (iteratedFDeriv ℝ i G) := by
    intro hx
    exact hxy (htsupport (tsupport_iteratedFDeriv_subset i hx))
  have hnotSupport : x ∉ Function.support (iteratedFDeriv ℝ i G) :=
    fun hx => hnot (subset_closure hx)
  have hz : iteratedFDeriv ℝ i G x = 0 := by
    by_contra hne
    exact hnotSupport (Function.mem_support.mpr hne)
  simpa [G] using hz

local instance instCauchySliceBoundTaylorMeasurableSpace {d i : ℕ} :
    MeasurableSpace (GKEK.Phase d [×i]→L[ℝ] ℝ) := borel _

local instance instCauchySliceBoundTaylorBorelSpace {d i : ℕ} :
    BorelSpace (GKEK.Phase d [×i]→L[ℝ] ℝ) := ⟨rfl⟩

private theorem lionsSliceParametricIntegralContDiffOn {d : ℕ}
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [MeasurableSpace P] [BorelSpace P] [TopologicalSpace.SeparableSpace P]
    (F : P × GKEK.Phase d → ℝ) (hF : ContDiff ℝ ∞ F)
    (a : GKEK.Phase d → P) (ha : Measurable a)
    (B : ℕ → GKEK.Phase d → ℝ)
    (μ : Measure (GKEK.Phase d)) (f : GKEK.Phase d → ℝ)
    (hf : Integrable f μ)
    (hBint : ∀ i, Integrable (fun y => B i y * |f y|) μ)
    (O : Set (GKEK.Phase d)) (hO : IsOpen O)
    (hBound : ∀ᵐ y ∂μ, ∀ i x, x ∈ O →
      ‖iteratedFDeriv ℝ i (fun z => F (a y, z)) x‖ ≤ B i y) :
    HasFTaylorSeriesUpToOn (∞ : ℕ∞ω)
        (fun x => ∫ y, f y * F (a y, x) ∂μ)
        (fun x i => ∫ y,
          ftaylorSeries ℝ (fun z => f y • F (a y, z)) x i ∂μ) O ∧
      ContDiffOn ℝ ∞ (fun x => ∫ y, f y * F (a y, x) ∂μ) O ∧
      ∀ x, x ∈ O → ∀ i, Integrable
        (fun y => ftaylorSeries ℝ (fun z => f y • F (a y, z)) x i) μ := by
  let H : GKEK.Phase d → GKEK.Phase d → ℝ := fun x y => f y * F (a y, x)
  let p : GKEK.Phase d → GKEK.Phase d →
      FormalMultilinearSeries ℝ (GKEK.Phase d) ℝ := fun x y =>
    ftaylorSeries ℝ (fun z => f y • F (a y, z)) x
  have hTaylorY (y : GKEK.Phase d) :
      HasFTaylorSeriesUpTo (∞ : ℕ∞ω) (H · y) (p · y) := by
    have hfamily : ContDiff ℝ ∞ (fun z => F (a y, z)) := by
      exact hF.comp (contDiff_const.prodMk contDiff_id)
    have hfun : ContDiff ℝ ∞ (fun z => f y • F (a y, z)) :=
      hfamily.const_smul (f y)
    rcases hfun with ⟨series, hseries⟩
    have hseriesEq : series = ftaylorSeries ℝ (fun z => f y • F (a y, z)) := by
      funext z i
      rw [hseries.eq_iteratedFDeriv (by simp) z]
      rfl
    have hseries' : HasFTaylorSeriesUpTo (∞ : ℕ∞ω)
        (fun z => f y • F (a y, z))
        (ftaylorSeries ℝ (fun z => f y • F (a y, z))) := by
      rw [← hseriesEq]
      exact hseries
    simpa [H, p, smul_eq_mul] using hseries'
  have hMeas : ∀ x : GKEK.Phase d, ∀ i : ℕ,
      AEStronglyMeasurable (p x · i) μ := by
    intro x i
    let D : GKEK.Phase d → GKEK.Phase d [×i]→L[ℝ] ℝ := fun y =>
      iteratedFDeriv ℝ i (fun z => F (a y, z)) x
    have hDjoint : Continuous (fun z : P × GKEK.Phase d =>
        iteratedFDeriv ℝ i (fun w => F (z.1, w)) z.2) :=
      lionsSliceContinuousIteratedFDerivJoint F hF i
    have hDmeas : Measurable D := by
      change Measurable (fun y =>
        iteratedFDeriv ℝ i (fun w => F (a y, w)) x)
      exact (hDjoint.measurable.comp (ha.prodMk measurable_const))
    let G : P → GKEK.Phase d [×i]→L[ℝ] ℝ := fun p =>
      iteratedFDeriv ℝ i (fun w => F (p, w)) x
    have hGcont : Continuous G := by
      change Continuous (fun p : P =>
        iteratedFDeriv ℝ i (fun w => F (p, w)) x)
      have hpair : Continuous (fun p : P => (p, x)) :=
        continuous_id.prodMk continuous_const
      exact hDjoint.comp hpair
    have haSep : TopologicalSpace.IsSeparable (Set.range a) :=
      (TopologicalSpace.isSeparable_univ_iff.mpr inferInstance).mono (Set.subset_univ _)
    have hGsep : TopologicalSpace.IsSeparable (G '' Set.range a) := haSep.image hGcont
    have hRange : Set.range D = G '' Set.range a := by
      ext v
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨a y, ⟨y, rfl⟩, rfl⟩
      · rintro ⟨p, ⟨y, rfl⟩, rfl⟩
        exact ⟨y, rfl⟩
    have hDsep : TopologicalSpace.IsSeparable (Set.range D) := hRange ▸ hGsep
    have hDstrong : StronglyMeasurable D :=
      stronglyMeasurable_iff_measurable_separable.mpr ⟨hDmeas, hDsep⟩
    have hEq : (p x · i) =ᵐ[μ] (fun y => f y • D y) := by
      filter_upwards [] with y
      change iteratedFDeriv ℝ i (fun z => f y • F (a y, z)) x = _
      have htx : ContDiffAt ℝ i (fun z => F (a y, z)) x :=
        (hF.comp (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le (by simp)
      rw [iteratedFDeriv_const_smul_apply' htx]
    exact (hf.aestronglyMeasurable.smul hDstrong.aestronglyMeasurable).congr hEq.symm
  have hBoundTaylor (i : ℕ) (x : GKEK.Phase d) (hx : x ∈ O) (y : GKEK.Phase d)
      (hD : ‖iteratedFDeriv ℝ i (fun z => F (a y, z)) x‖ ≤ B i y) :
      ‖p x y i‖ ≤ B i y * |f y| := by
    have htx : ContDiffAt ℝ i (fun z => F (a y, z)) x :=
      (hF.comp (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le (by simp)
    have hEq : p x y i = f y • iteratedFDeriv ℝ i (fun z => F (a y, z)) x := by
      change iteratedFDeriv ℝ i (fun z => f y • F (a y, z)) x = _
      rw [iteratedFDeriv_const_smul_apply' htx]
    rw [hEq, norm_smul, Real.norm_eq_abs]
    calc
      |f y| * ‖iteratedFDeriv ℝ i (fun z => F (a y, z)) x‖ ≤
          |f y| * B i y := mul_le_mul_of_nonneg_left hD (abs_nonneg _)
      _ = B i y * |f y| := by ring
  have hBoundTaylorAE : ∀ᵐ y ∂μ, ∀ x ∈ O, ∀ i,
      ‖p x y i‖ ≤ B i y * |f y| := by
    filter_upwards [hBound] with y hy
    intro x hx i
    exact hBoundTaylor i x hx y (hy i x hx)
  have hTaylor := hasFTaylorSeriesUpToOn_integral_of_le_bound
    (s := O) (n := (∞ : ℕ∞ω)) hO
    (fun x hx i hi => hMeas x i)
    (hBoundTaylorAE.mono fun y hy x hx i hi => hy x hx i)
    (fun i hi => hBint i)
    (Eventually.of_forall fun y => (hTaylorY y).hasFTaylorSeriesUpToOn O)
  have hcont : ContDiffOn ℝ ∞ (fun x => ∫ y, H x y ∂μ) O := hTaylor.contDiffOn
  have hTaylorInt (x : GKEK.Phase d) (hx : x ∈ O) (i : ℕ) :
      Integrable (fun y => ftaylorSeries ℝ
        (fun z => f y • F (a y, z)) x i) μ := by
    apply Integrable.mono' (hBint i) (hMeas x i)
    filter_upwards [hBoundTaylorAE] with y hy
    exact hy x hx i
  refine ⟨?_, ?_, ?_⟩
  · simpa [H, p, smul_eq_mul] using hTaylor
  · simpa [H] using hcont
  · intro x hx i
    simpa using hTaylorInt x hx i

private theorem lionsSliceConvolutionIntegralContDiff {d : ℕ}
    (k : GKEK.Phase d → ℝ) (hk : ContDiff ℝ ∞ k)
    (M : ℕ → ℝ) (hM : ∀ i x, ‖iteratedFDeriv ℝ i k x‖ ≤ M i)
    (μ : Measure (GKEK.Phase d)) (f : GKEK.Phase d → ℝ)
    (hf : Integrable f μ) :
    ContDiff ℝ ∞ (fun x => ∫ y, f y * k (x - y) ∂μ) ∧
      (∀ i x, Integrable
        (fun y => ftaylorSeries ℝ (fun z => f y • k (z - y)) x i) μ) ∧
      (∀ i x, iteratedFDeriv ℝ i (fun z => ∫ y, f y * k (z - y) ∂μ) x =
        ∫ y, ftaylorSeries ℝ (fun z => f y • k (z - y)) x i ∂μ) ∧
      ∀ i x, ‖iteratedFDeriv ℝ i (fun z => ∫ y, f y * k (z - y) ∂μ) x‖ ≤
        M i * ∫ y, |f y| ∂μ := by
  let F : GKEK.Phase d → GKEK.Phase d → ℝ := fun x y => f y * k (x - y)
  let p : GKEK.Phase d → GKEK.Phase d →
      FormalMultilinearSeries ℝ (GKEK.Phase d) ℝ := fun x y =>
    ftaylorSeries ℝ (fun z => f y • k (z - y)) x
  have hTaylorY (y : GKEK.Phase d) :
      HasFTaylorSeriesUpTo (∞ : ℕ∞ω) (F · y) (p · y) := by
    have htrans : ContDiff ℝ ∞ (fun z : GKEK.Phase d => k (z - y)) := by fun_prop
    have hfun : ContDiff ℝ ∞ (fun z : GKEK.Phase d => f y • k (z - y)) :=
      htrans.const_smul (f y)
    rcases hfun with ⟨series, hseries⟩
    have hseriesEq : series = ftaylorSeries ℝ (fun z => f y • k (z - y)) := by
      funext z i
      rw [hseries.eq_iteratedFDeriv (by simp) z]
      rfl
    have hseries' : HasFTaylorSeriesUpTo (∞ : ℕ∞ω)
        (fun z => f y • k (z - y)) (ftaylorSeries ℝ (fun z => f y • k (z - y))) := by
      rw [← hseriesEq]
      exact hseries
    simpa [F, p, smul_eq_mul] using hseries'
  
  have hMeas : ∀ x : GKEK.Phase d, ∀ i : ℕ,
      AEStronglyMeasurable (p x · i) μ := by
    intro x i
    have hderiv : Continuous (fun y : GKEK.Phase d =>
        iteratedFDeriv ℝ i k (x - y)) := by
      exact (hk.continuous_iteratedFDeriv (by simp)).comp
        (continuous_const.sub continuous_id)
    have hderivMeas : Measurable (fun y : GKEK.Phase d =>
        iteratedFDeriv ℝ i k (x - y)) := hderiv.measurable
    have hderivSep : TopologicalSpace.IsSeparable (Set.range fun y : GKEK.Phase d =>
        iteratedFDeriv ℝ i k (x - y)) := TopologicalSpace.isSeparable_range hderiv
    have hderivStrong : StronglyMeasurable (fun y : GKEK.Phase d =>
        iteratedFDeriv ℝ i k (x - y)) :=
      stronglyMeasurable_iff_measurable_separable.mpr ⟨hderivMeas, hderivSep⟩
    have hderivAES : AEStronglyMeasurable
        (fun y : GKEK.Phase d => iteratedFDeriv ℝ i k (x - y)) μ :=
      hderivStrong.aestronglyMeasurable
    have hEq : (p x · i) =ᵐ[μ]
        (fun y => f y • iteratedFDeriv ℝ i k (x - y)) := by
      filter_upwards [] with y
      change iteratedFDeriv ℝ i (fun z => f y • k (z - y)) x = _
      have htrans : ContDiff ℝ ∞ (fun z : GKEK.Phase d => k (z - y)) := by fun_prop
      have htx : ContDiffAt ℝ i (fun z : GKEK.Phase d => k (z - y)) x :=
        htrans.contDiffAt.of_le (by simp)
      rw [iteratedFDeriv_const_smul_apply' htx, iteratedFDeriv_comp_sub]
    exact (hf.aestronglyMeasurable.smul hderivAES).congr hEq.symm
  have hBound (i : ℕ) (x y : GKEK.Phase d) :
      ‖p x y i‖ ≤ M i * |f y| := by
    have htrans : ContDiff ℝ ∞ (fun z : GKEK.Phase d => k (z - y)) := by fun_prop
    have hEq : p x y i = f y • iteratedFDeriv ℝ i k (x - y) := by
      change iteratedFDeriv ℝ i (fun z => f y • k (z - y)) x = _
      have htx : ContDiffAt ℝ i (fun z : GKEK.Phase d => k (z - y)) x :=
        htrans.contDiffAt.of_le (by simp)
      rw [iteratedFDeriv_const_smul_apply' htx, iteratedFDeriv_comp_sub]
    rw [hEq, norm_smul, Real.norm_eq_abs]
    calc
      |f y| * ‖iteratedFDeriv ℝ i k (x - y)‖ ≤ |f y| * M i :=
        mul_le_mul_of_nonneg_left (hM i (x - y)) (abs_nonneg _)
      _ = M i * |f y| := by ring
  have hBoundInt (i : ℕ) : Integrable (fun y => M i * |f y|) μ := by
    simpa [Real.norm_eq_abs] using hf.norm.const_mul (M i)
  have hTaylor := hasFTaylorSeriesUpToOn_integral_of_le_bound
    (s := Set.univ) (n := (∞ : ℕ∞ω)) isOpen_univ
    (fun x hx i hi => hMeas x i)
    (Eventually.of_forall fun y x hx i hi => hBound i x y)
    (fun i hi => hBoundInt i)
    (Eventually.of_forall fun y => (hTaylorY y).hasFTaylorSeriesUpToOn univ)
  have hcont : ContDiffOn ℝ ∞ (fun x => ∫ y, F x y ∂μ) univ := hTaylor.contDiffOn
  have hcont' : ContDiff ℝ ∞ (fun x => ∫ y, F x y ∂μ) := by
    exact contDiffOn_univ.mp hcont
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [F] using hcont'
  · intro i x
    apply Integrable.mono' (hBoundInt i) (hMeas x i)
    filter_upwards [] with y
    exact hBound i x y
  · intro i x
    have hTaylorGlobal : HasFTaylorSeriesUpTo (∞ : ℕ∞ω)
        (fun z => ∫ y, F z y ∂μ) (fun z j => ∫ y, p z y j ∂μ) :=
      hasFTaylorSeriesUpToOn_univ_iff.mp hTaylor
    have hderiv := hTaylorGlobal.eq_iteratedFDeriv (m := i) (by simp) x
    simpa only [F] using hderiv.symm
  · intro i x
    have hTaylorGlobal : HasFTaylorSeriesUpTo (∞ : ℕ∞ω)
        (fun z => ∫ y, F z y ∂μ) (fun z j => ∫ y, p z y j ∂μ) :=
      hasFTaylorSeriesUpToOn_univ_iff.mp hTaylor
    have hderiv := hTaylorGlobal.eq_iteratedFDeriv (m := i) (by simp) x
    calc
      ‖iteratedFDeriv ℝ i (fun z => ∫ y, F z y ∂μ) x‖ =
          ‖∫ y, p x y i ∂μ‖ := by
            rw [← hderiv]
      _ ≤ ∫ y, ‖p x y i‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, M i * |f y| ∂μ :=
        integral_mono_ae (by simpa using (Integrable.mono' (hBoundInt i) (hMeas x i)
            (Eventually.of_forall fun y => hBound i x y)).norm) (hBoundInt i)
          (Eventually.of_forall fun y => hBound i x y)
      _ = M i * ∫ y, |f y| ∂μ := by rw [integral_const_mul]

private theorem lionsSliceConvolutionDerivativeBoundOnCompact {d : ℕ}
    (K K₁ : Set (GKEK.Phase d)) (hK : IsCompact K) (hK₁ : IsCompact K₁)
    (R : ℝ) (hR : 0 < R)
    (hK₁def : K₁ = {x | ∃ y ∈ K, dist x y ≤ R})
    (k : GKEK.Phase d → ℝ) (hk : ContDiff ℝ ∞ k)
    (hkc : HasCompactSupport k)
    (hksupp : tsupport k ⊆ Metric.closedBall 0 R)
    (M : ℕ → ℝ) (hM : ∀ i x, ‖iteratedFDeriv ℝ i k x‖ ≤ M i)
    (f : GKEK.Phase d → ℝ) (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (fun x => ∫ y, f y * k (x - y) ∂volume) ∧
      ∀ i x, x ∈ K →
        ‖iteratedFDeriv ℝ i (fun z => ∫ y, f y * k (z - y) ∂volume) x‖ ≤
          M i * ∫ y in K₁, |f y| ∂volume := by
  let K₂ : Set (GKEK.Phase d) := Metric.cthickening (3 * R) K
  have hK₂ : IsCompact K₂ := by
    exact hK.cthickening
  have hK₁sub₂ : K₁ ⊆ K₂ := by
    intro y hy
    obtain ⟨z, hzK, hyz⟩ := (hK₁def ▸ hy)
    exact Metric.mem_cthickening_of_dist_le y z (3 * R) K hzK (by linarith)
  have hf₂ : Integrable f (volume.restrict K₂) :=
    hf.integrableOn_isCompact hK₂
  let g : GKEK.Phase d → ℝ := fun x => ∫ y, f y * k (x - y) ∂volume
  let g₂ : GKEK.Phase d → ℝ := fun x =>
    ∫ y, f y * k (x - y) ∂(volume.restrict K₂)
  have hg : ContDiff ℝ ∞ g := by
    change ContDiff ℝ ∞ (fun x => (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] k) x)
    exact hkc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf hk
  have hlocal := lionsSliceConvolutionIntegralContDiff k hk M hM
    (volume.restrict K₂) f hf₂
  have hg₂ : ContDiff ℝ ∞ g₂ := by
    simpa [g₂] using hlocal.1
  let O : Set (GKEK.Phase d) := Metric.thickening R K
  have hO : IsOpen O := Metric.isOpen_thickening
  have hKsubO : K ⊆ O := by
    exact Metric.self_subset_thickening hR K
  have hzero (x : GKEK.Phase d) (hx : x ∈ O) (y : GKEK.Phase d)
      (hy : y ∉ K₂) : k (x - y) = 0 := by
    by_contra hkxy
    have hxySupport : x - y ∈ Function.support k := by
      simpa [Function.mem_support] using hkxy
    have hxyTsupport : x - y ∈ tsupport k := subset_closure hxySupport
    have hxyBall : dist (x - y) 0 ≤ R :=
      Metric.mem_closedBall.mp (hksupp hxyTsupport)
    have hxyNorm : ‖x - y‖ ≤ R := by
      simpa only [dist_zero_right] using hxyBall
    have hyx : dist y x ≤ R := by
      rw [dist_eq_norm]
      calc
        ‖y - x‖ = ‖x - y‖ := norm_sub_rev _ _
        _ ≤ R := hxyNorm
    rcases (Metric.mem_thickening_iff_exists_edist_lt K x).1 hx with
      ⟨z, hzK, hxz⟩
    have hxz' : dist x z < R := by
      exact (ENNReal.ofReal_lt_ofReal_iff hR).mp
        (by simpa only [edist_dist] using hxz)
    have hyz : dist y z ≤ 3 * R := by
      calc
        dist y z ≤ dist y x + dist x z := dist_triangle y x z
        _ ≤ R + R := add_le_add hyx hxz'.le
        _ ≤ 3 * R := by linarith
    apply hy
    exact Metric.mem_cthickening_of_dist_le y z (3 * R) K hzK hyz
  have hEqOn : EqOn g g₂ O := by
    intro x hx
    change (∫ y, f y * k (x - y) ∂volume) =
      ∫ y, f y * k (x - y) ∂(volume.restrict K₂)
    calc
      ∫ y, f y * k (x - y) ∂volume =
          ∫ y, Set.indicator K₂ (fun y => f y * k (x - y)) y ∂volume := by
            apply integral_congr_ae
            filter_upwards [] with y
            by_cases hy : y ∈ K₂
            · simp [hy]
            · simp [hy, hzero x hx y hy]
      _ = ∫ y, f y * k (x - y) ∂(volume.restrict K₂) := by
        rw [integral_indicator hK₂.measurableSet]
  refine ⟨hg, ?_⟩
  intro i x hxK
  have hxO : x ∈ O := hKsubO hxK
  have hderiv : iteratedFDeriv ℝ i g x = iteratedFDeriv ℝ i g₂ x := by
    calc
      iteratedFDeriv ℝ i g x = iteratedFDerivWithin ℝ i g O x :=
        (iteratedFDerivWithin_of_isOpen i hO hxO).symm
      _ = iteratedFDerivWithin ℝ i g₂ O x := iteratedFDerivWithin_congr hEqOn hxO i
      _ = iteratedFDeriv ℝ i g₂ x := iteratedFDerivWithin_of_isOpen i hO hxO
  have hTaylor := hlocal.2.2.1 i x
  have hInt := hlocal.2.1 i x
  have hTaylorEq (y : GKEK.Phase d) :
      ftaylorSeries ℝ (fun z => f y • k (z - y)) x i =
        f y • iteratedFDeriv ℝ i k (x - y) := by
    change iteratedFDeriv ℝ i (fun z => f y • k (z - y)) x = _
    have htrans : ContDiff ℝ ∞ (fun z : GKEK.Phase d => k (z - y)) := by fun_prop
    have htx : ContDiffAt ℝ i (fun z => k (z - y)) x :=
      htrans.contDiffAt.of_le (by simp)
    rw [iteratedFDeriv_const_smul_apply' htx, iteratedFDeriv_comp_sub]
  have hBound (y : GKEK.Phase d) :
      ‖ftaylorSeries ℝ (fun z => f y • k (z - y)) x i‖ ≤
        K₁.indicator (fun z => M i * |f z|) y := by
    rw [hTaylorEq]
    by_cases hy : y ∈ K₁
    · rw [Set.indicator_of_mem hy, norm_smul, Real.norm_eq_abs]
      calc
        |f y| * ‖iteratedFDeriv ℝ i k (x - y)‖ ≤ |f y| * M i :=
          mul_le_mul_of_nonneg_left (hM i (x - y)) (abs_nonneg _)
        _ = M i * |f y| := by ring
    · have hzero' : iteratedFDeriv ℝ i k (x - y) = 0 := by
        by_contra hne
        have hsupp : x - y ∈ Function.support (iteratedFDeriv ℝ i k) :=
          Function.mem_support.mpr hne
        have htsupp : x - y ∈ tsupport k :=
          (tsupport_iteratedFDeriv_subset i) (subset_closure hsupp)
        have hball := Metric.mem_closedBall.mp (hksupp htsupp)
        have hnorm : ‖x - y‖ ≤ R := by simpa only [dist_zero_right] using hball
        have hyx : dist y x ≤ R := by
          rw [dist_eq_norm]
          calc
            ‖y - x‖ = ‖x - y‖ := norm_sub_rev _ _
            _ ≤ R := hnorm
        apply hy
        rw [hK₁def]
        exact ⟨x, hxK, by simpa [dist_comm] using hyx⟩
      simp [hy, hzero']
  have hBoundInt : Integrable
      (K₁.indicator (fun y => M i * |f y|)) (volume.restrict K₂) := by
    have hscaled : Integrable (fun y => M i * |f y|) (volume.restrict K₂) := by
      simpa [Real.norm_eq_abs, mul_comm] using hf₂.norm.const_mul (M i)
    exact hscaled.indicator hK₁.measurableSet
  have hnorm :
      ‖∫ y, ftaylorSeries ℝ (fun z => f y • k (z - y)) x i
        ∂(volume.restrict K₂)‖ ≤
        ∫ y, K₁.indicator (fun z => M i * |f z|) y ∂(volume.restrict K₂) := by
    calc
      _ ≤ ∫ y, ‖ftaylorSeries ℝ (fun z => f y • k (z - y)) x i‖
          ∂(volume.restrict K₂) := norm_integral_le_integral_norm _
      _ ≤ _ := integral_mono_ae hInt.norm hBoundInt (Eventually.of_forall hBound)
  have hnorm' :
      ‖∫ y, ftaylorSeries ℝ (fun z => f y • k (z - y)) x i
        ∂(volume.restrict K₂)‖ ≤ M i * ∫ y in K₁, |f y| ∂volume := by
    calc
      _ ≤ ∫ y, K₁.indicator (fun z => M i * |f z|) y
          ∂(volume.restrict K₂) := hnorm
      _ = ∫ y in K₁, M i * |f y| ∂volume := by
        rw [integral_indicator hK₁.measurableSet]
        rw [Measure.restrict_restrict hK₁.measurableSet]
        simp only [Set.inter_eq_left.mpr hK₁sub₂]
      _ = M i * ∫ y in K₁, |f y| ∂volume := by rw [integral_const_mul]
  simpa [g₂] using hderiv ▸ hTaylor ▸ hnorm'

set_option linter.style.haveILetI false in
private theorem lionsSliceL1Bound {d : ℕ} (K : Set (GKEK.Phase d))
    (hK : IsCompact K) (f : GKEK.Phase d → ℝ)
    (hf : MemLp f 2 (volume.restrict K)) :
    ∫ y in K, |f y| ∂volume ≤
      (eLpNorm f 2 (volume.restrict K)).toReal *
        (volume.restrict K).real Set.univ ^ (1 / 2 : ℝ) := by
  let μ : Measure (GKEK.Phase d) := volume.restrict K
  haveI instCauchySliceBoundFiniteRestrict : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hOne : MemLp (fun _ : GKEK.Phase d => (1 : ℝ)) 2 μ := memLp_const 1
  have hHolder := integral_mul_norm_le_Lp_mul_Lq
    (show (2 : ℝ).HolderConjugate 2 by
      rw [Real.holderConjugate_iff]
      norm_num) (by simpa using hf) (by simpa using hOne)
  have hHolder' :
      ∫ y, |f y| ∂μ ≤ lpNorm f 2 μ * lpNorm (fun _ : GKEK.Phase d => (1 : ℝ)) 2 μ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (p := (2 : ℝ≥0∞)) (by norm_num)
      (by simp) hf.aestronglyMeasurable,
      lpNorm_eq_integral_norm_rpow_toReal (p := (2 : ℝ≥0∞)) (by norm_num)
        (by simp) aestronglyMeasurable_const]
    simpa [μ, Real.norm_eq_abs] using hHolder
  have hOneNorm : lpNorm (fun _ : GKEK.Phase d => (1 : ℝ)) 2 μ =
      μ.real Set.univ ^ (1 / 2 : ℝ) := by
    change lpNorm (1 : GKEK.Phase d → ℝ) 2 μ = _
    rw [lpNorm_one' (by norm_num) (by simp)]
    norm_num
  change ∫ y, |f y| ∂μ ≤ _
  calc
    ∫ y, |f y| ∂μ ≤ lpNorm f 2 μ * lpNorm (fun _ : GKEK.Phase d => (1 : ℝ)) 2 μ :=
      hHolder'
    _ = (eLpNorm f 2 μ).toReal * μ.real Set.univ ^ (1 / 2 : ℝ) := by
      rw [← toReal_eLpNorm, hOneNorm]

private theorem lionsSliceLocallyIntegrableMul {d : ℕ}
    (f a : GKEK.Phase d → ℝ) (hf : LocallyIntegrable f volume)
    (ha : Measurable a)
    (hbound : ∀ K, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖a x‖ ≤ C) :
    LocallyIntegrable (fun x => f x * a x) volume := by
  rw [← locallyIntegrableOn_univ]
  rw [locallyIntegrableOn_iff isOpen_univ.isLocallyClosed]
  intro K hKsub hK
  obtain ⟨C, hC, hCa⟩ := hbound K hK
  have hfK : Integrable f (volume.restrict K) := hf.integrableOn_isCompact hK
  have hae : AEStronglyMeasurable (fun x => f x * a x) (volume.restrict K) :=
    (hf.aestronglyMeasurable.mul ha.aestronglyMeasurable).restrict
  have hdom : Integrable (fun x => C * |f x|) (volume.restrict K) := by
    simpa [Real.norm_eq_abs, mul_comm] using hfK.norm.const_mul C
  have hboundAE : ∀ᵐ x ∂(volume.restrict K),
      ‖f x * a x‖ ≤ C * |f x| := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    rw [norm_mul, Real.norm_eq_abs]
    calc
      |f x| * ‖a x‖ ≤ |f x| * C :=
        mul_le_mul_of_nonneg_left (hCa x hx) (abs_nonneg (f x))
      _ = C * |f x| := by ring
  exact Integrable.mono' hdom hae hboundAE

private theorem lionsSliceConvolutionDerivativeL2BoundOnCompact {d : ℕ}
    (K K₁ : Set (GKEK.Phase d)) (hK : IsCompact K) (hK₁ : IsCompact K₁)
    (R : ℝ) (hR : 0 < R)
    (hK₁def : K₁ = {x | ∃ y ∈ K, dist x y ≤ R})
    (k : GKEK.Phase d → ℝ) (hk : ContDiff ℝ ∞ k)
    (hkc : HasCompactSupport k)
    (hksupp : tsupport k ⊆ Metric.closedBall 0 R)
    (M : ℕ → ℝ) (hM0 : ∀ i, 0 ≤ M i)
    (hM : ∀ i x, ‖iteratedFDeriv ℝ i k x‖ ≤ M i)
    (f : GKEK.Phase d → ℝ) (hf : LocallyIntegrable f volume)
    (hf₂ : MemLp f 2 (volume.restrict K₁)) :
    ContDiff ℝ ∞ (fun x => ∫ y, f y * k (x - y) ∂volume) ∧
      ∀ i x, x ∈ K →
        ‖iteratedFDeriv ℝ i (fun z => ∫ y, f y * k (z - y) ∂volume) x‖ ≤
          M i * (volume.restrict K₁).real Set.univ ^ (1 / 2 : ℝ) *
            (eLpNorm f 2 (volume.restrict K₁)).toReal := by
  have hL1 := lionsSliceConvolutionDerivativeBoundOnCompact K K₁ hK hK₁ R hR hK₁def
    k hk hkc hksupp M hM f hf
  refine ⟨hL1.1, ?_⟩
  intro i x hx
  have hL1f := lionsSliceL1Bound K₁ hK₁ f hf₂
  calc
    ‖iteratedFDeriv ℝ i (fun z => ∫ y, f y * k (z - y) ∂volume) x‖ ≤
        M i * ∫ y in K₁, |f y| ∂volume := hL1.2 i x hx
    _ ≤ M i * ((eLpNorm f 2 (volume.restrict K₁)).toReal *
        (volume.restrict K₁).real Set.univ ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hL1f (hM0 i)
    _ = M i * (volume.restrict K₁).real Set.univ ^ (1 / 2 : ℝ) *
        (eLpNorm f 2 (volume.restrict K₁)).toReal := by ring

private theorem lionsSlicePhaseMollifierDerivativeBounds {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) :
    ∃ M : ℕ → ℝ, (∀ i, 0 ≤ M i) ∧
      (∀ i x, ‖iteratedFDeriv ℝ i (phaseMollifier φ δ) x‖ ≤ M i) ∧
      HasCompactSupport (phaseMollifier φ δ) ∧
      tsupport (phaseMollifier φ δ) ⊆ Metric.closedBall 0 δ.1 := by
  let k := phaseMollifier φ δ
  have hk : ContDiff ℝ ∞ k := by
    simpa [k] using phaseMollifierContDiff φ hφ δ
  have hkc : HasCompactSupport k := by
    change IsCompact (tsupport (phaseMollifier φ δ))
    exact (isCompact_closedBall (0 : GKEK.Phase d) δ.1).of_isClosed_subset
      (isClosed_tsupport _) (phaseMollifierTsupportSubset φ hφ δ)
  let M : ℕ → ℝ := fun i =>
    Classical.choose (hkc.exists_bound_iteratedFDeriv hk i)
  have hM0 (i : ℕ) : 0 ≤ M i :=
    (Classical.choose_spec (hkc.exists_bound_iteratedFDeriv hk i)).1
  have hM (i : ℕ) (x : GKEK.Phase d) :
      ‖iteratedFDeriv ℝ i k x‖ ≤ M i := by
    exact (Classical.choose_spec (hkc.exists_bound_iteratedFDeriv hk i)).2 i
      (le_rfl) x
  exact ⟨M, hM0, hM, hkc, by simpa [k] using phaseMollifierTsupportSubset φ hφ δ⟩

private theorem lionsSliceAdjointIntegralLocalRegularity {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (R : ℝ) (hR : 0 < R)
    (K K₁ : Set (GKEK.Phase d)) (hK : IsCompact K) (hK₁ : IsCompact K₁)
    (hK₁def : K₁ = {x | ∃ y ∈ K, dist x y ≤ R})
    (k : GKEK.Phase d → ℝ) (hk : ContDiff ℝ ∞ k)
    (hksupp : tsupport k ⊆ Metric.closedBall 0 R)
    (M : ℕ → ℝ) (hM0 : ∀ i, 0 ≤ M i)
    (hM : ∀ i y, y ∈ Metric.cthickening (3 * R) K →
      ∀ x, x ∈ Metric.cthickening R (Metric.cthickening (3 * R) K) →
        ‖iteratedFDeriv ℝ i (fun z =>
          GKEK.phaseLebesgueAdjointFor .forward U γ ε (fun z0 => k (z - z0)) y) x‖ ≤ M i)
    (f : GKEK.Phase d → ℝ) (hf : LocallyIntegrable f volume) :
    ContDiffOn ℝ ∞ (fun x => ∫ y, f y *
      GKEK.phaseLebesgueAdjointFor .forward U γ ε (fun z => k (x - z)) y ∂volume)
      (Metric.thickening R K) ∧
    ∀ _hf₂ : MemLp f 2 (volume.restrict K₁),
      ∀ i x, x ∈ K →
        ‖iteratedFDeriv ℝ i (fun z => ∫ y, f y *
          GKEK.phaseLebesgueAdjointFor .forward U γ ε (fun z0 => k (z - z0)) y
          ∂volume) x‖ ≤
          M i * (volume.restrict K₁).real Set.univ ^ (1 / 2 : ℝ) *
            (eLpNorm f 2 (volume.restrict K₁)).toReal := by
  let O : Set (GKEK.Phase d) := Metric.thickening R K
  let K₂ : Set (GKEK.Phase d) := Metric.cthickening (3 * R) K
  have hO : IsOpen O := Metric.isOpen_thickening
  have hK₂ : IsCompact K₂ := hK.cthickening
  have hKsubO : K ⊆ O := Metric.self_subset_thickening hR K
  let Kx : Set (GKEK.Phase d) := Metric.cthickening R K₂
  have hKx : IsCompact Kx := hK₂.cthickening
  have hM' : ∀ i y, y ∈ K₂ → ∀ x, x ∈ Kx →
      ‖iteratedFDeriv ℝ i (fun z =>
        GKEK.phaseLebesgueAdjointFor .forward U γ ε (fun z0 => k (z - z0)) y) x‖ ≤ M i := by
    simpa [K₂, Kx] using hM
  have hOsubKx : O ⊆ Kx := by
    intro x hx
    obtain ⟨y, hyK, hxy⟩ :=
      (Metric.mem_thickening_iff_exists_edist_lt K x).1 hx
    have hxy' : dist x y < R := by
      exact (ENNReal.ofReal_lt_ofReal_iff hR).mp
        (by simpa only [edist_dist] using hxy)
    have hyK₂ : y ∈ K₂ :=
      Metric.mem_cthickening_of_dist_le y y (3 * R) K hyK
        (by simpa [dist_self] using (show 0 ≤ 3 * R by positivity))
    exact Metric.mem_cthickening_of_dist_le x y R K₂ hyK₂ hxy'.le
  have hK₁sub₂ : K₁ ⊆ K₂ := by
    intro y hy
    rw [hK₁def] at hy
    obtain ⟨z, hzK, hyz⟩ := hy
    exact Metric.mem_cthickening_of_dist_le y z (3 * R) K hzK (by linarith)
  let μ : Measure (GKEK.Phase d) := volume.restrict K₂
  have hf₂' : Integrable f μ := hf.integrableOn_isCompact hK₂
  let B : ℕ → GKEK.Phase d → ℝ := fun i y =>
    K₂.indicator (fun _ => M i) y
  have hBint (i : ℕ) : Integrable (fun y => B i y * |f y|) μ := by
    have hscaled : Integrable (fun y => M i * |f y|) μ := by
      simpa [Real.norm_eq_abs, mul_comm] using hf₂'.norm.const_mul (M i)
    have hEq : (fun y => B i y * |f y|) =ᵐ[μ]
        (fun y => M i * |f y|) := by
      filter_upwards [ae_restrict_mem hK₂.measurableSet] with y hy
      simp [B, hy]
    exact hscaled.congr hEq.symm
  let P := GKEK.Phase d × GKEK.Pos d
  let F : P × GKEK.Phase d → ℝ := fun a =>
    -inner ℝ a.1.1.p (GKEK.gradQ (fun z => k (a.2 - z.2)) (0, a.1.1)) +
      inner ℝ (a.1.2 + γ • a.1.1.p)
        (GKEK.gradP (fun z => k (a.2 - z.2)) (0, a.1.1)) +
      γ * (d : ℝ) * k (a.2 - a.1.1) +
      γ * ε * GKEK.lapP (fun z => k (a.2 - z.2)) (0, a.1.1)
  have hF : ContDiff ℝ ∞ F := by
    simpa [F, P] using lionsSliceAdjointKernelFamilyContDiff γ ε k hk
  let a : GKEK.Phase d → P := fun y => (y, gradient U y.q)
  have ha : Measurable a := by
    exact Measurable.prodMk measurable_id (lionsSliceMeasurableGradient U)
  have hKernelFiberEq (y : GKEK.Phase d) : (fun z => F (a y, z)) =
      (fun z => GKEK.phaseLebesgueAdjointFor .forward U γ ε
        (fun z0 => k (z - z0)) y) := by
    funext z
    simp [F, a, GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
      GKEK.spatialLebesgueAdjoint]
  have hBound : ∀ᵐ y ∂μ, ∀ i x, x ∈ Set.univ →
      ‖iteratedFDeriv ℝ i (fun z => F (a y, z)) x‖ ≤ B i y := by
    filter_upwards [ae_restrict_mem hK₂.measurableSet] with y hy
    intro i x hxU
    dsimp [B]
    rw [Set.indicator_of_mem hy]
    by_cases hx : x ∈ Kx
    · have hderiv := hM' i y hy x hx
      rw [hKernelFiberEq y]
      exact hderiv
    · have hnot : x - y ∉ tsupport k := by
        intro hts
        have hball := Metric.mem_closedBall.mp (hksupp hts)
        have hnorm : ‖x - y‖ ≤ R := by simpa only [dist_zero_right] using hball
        have hdist : dist x y ≤ R := by simpa [dist_eq_norm] using hnorm
        exact hx (Metric.mem_cthickening_of_dist_le x y R K₂ hy hdist)
      have hzero := lionsSliceAdjointKernelIteratedFDeriv_eq_zero_of_not_mem_tsupport
        U γ ε k y x i hnot
      rw [hKernelFiberEq y]
      rw [hzero]
      simpa using hM0 i
  have hIntegral := lionsSliceParametricIntegralContDiffOn F hF a ha B μ f hf₂'
    hBint Set.univ isOpen_univ hBound
  let G : GKEK.Phase d → ℝ := fun x => ∫ y, f y *
    GKEK.phaseLebesgueAdjointFor .forward U γ ε (fun z => k (x - z)) y ∂volume
  let G₂ : GKEK.Phase d → ℝ := fun x => ∫ y, f y *
    GKEK.phaseLebesgueAdjointFor .forward U γ ε (fun z => k (x - z)) y ∂μ
  have hEqG₂F (x : GKEK.Phase d) : G₂ x = ∫ y, f y * F (a y, x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [] with y
    have hEq := congrFun (hKernelFiberEq y) x
    rw [← hEq]
  have hEqG₂Ffun : G₂ = fun x => ∫ y, f y * F (a y, x) ∂μ := by
    funext x
    exact hEqG₂F x
  have hzero (x : GKEK.Phase d) (hx : x ∈ O) (y : GKEK.Phase d)
      (hy : y ∉ K₂) :
      GKEK.phaseLebesgueAdjointFor .forward U γ ε (fun z => k (x - z)) y = 0 := by
    by_contra hne
    have hxy : x - y ∈ tsupport k := by
      by_contra hnot
      exact hne (lionsSliceAdjointKernel_eq_zero_of_not_mem_tsupport U γ ε k x y hnot)
    have hxyBall := Metric.mem_closedBall.mp (hksupp hxy)
    have hxyNorm : ‖x - y‖ ≤ R := by simpa only [dist_zero_right] using hxyBall
    have hyx : dist y x ≤ R := by
      rw [dist_eq_norm]
      calc
        ‖y - x‖ = ‖x - y‖ := norm_sub_rev _ _
        _ ≤ R := hxyNorm
    obtain ⟨z, hzK, hxz⟩ :=
      (Metric.mem_thickening_iff_exists_edist_lt K x).1 hx
    have hxz' : dist x z < R := by
      exact (ENNReal.ofReal_lt_ofReal_iff hR).mp
        (by simpa only [edist_dist] using hxz)
    have hyz : dist y z ≤ 3 * R := by
      calc
        dist y z ≤ dist y x + dist x z := dist_triangle y x z
        _ ≤ R + R := add_le_add hyx hxz'.le
        _ ≤ 3 * R := by linarith
    exact hy (Metric.mem_cthickening_of_dist_le y z (3 * R) K hzK hyz)
  have hEqOn : EqOn G G₂ O := by
    intro x hx
    change (∫ y, f y * GKEK.phaseLebesgueAdjointFor .forward U γ ε
        (fun z => k (x - z)) y ∂volume) =
      ∫ y, f y * GKEK.phaseLebesgueAdjointFor .forward U γ ε
        (fun z => k (x - z)) y ∂μ
    calc
      _ = ∫ y, Set.indicator K₂ (fun y => f y *
          GKEK.phaseLebesgueAdjointFor .forward U γ ε (fun z => k (x - z)) y) y
          ∂volume := by
            apply integral_congr_ae
            filter_upwards [] with y
            by_cases hy : y ∈ K₂
            · simp [hy]
            · simp [hy, hzero x hx y hy]
      _ = ∫ y, f y * GKEK.phaseLebesgueAdjointFor .forward U γ ε
            (fun z => k (x - z)) y ∂μ := by
          rw [integral_indicator hK₂.measurableSet]
  have hcont : ContDiffOn ℝ ∞ G O := by
    apply (hIntegral.2.1.mono (Set.subset_univ O)).congr
    intro x hx
    calc
      G x = G₂ x := hEqOn hx
      _ = ∫ y, f y * F (a y, x) ∂μ := hEqG₂F x
  refine ⟨?_, ?_⟩
  · simpa [G, O] using hcont
  · intro hf₂ i x hxK
    have hxO : x ∈ O := hKsubO hxK
    have hxKx : x ∈ Kx := hOsubKx hxO
    have hTaylorEq (y : GKEK.Phase d) :
        ftaylorSeries ℝ (fun z => f y • F (a y, z)) x i =
          f y • iteratedFDeriv ℝ i (fun z => F (a y, z)) x := by
      change iteratedFDeriv ℝ i (fun z => f y • F (a y, z)) x = _
      have htx : ContDiffAt ℝ i (fun z => F (a y, z)) x :=
        (hF.comp (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le (by simp)
      rw [iteratedFDeriv_const_smul_apply' htx]
    have hTaylorBound (y : GKEK.Phase d) :
        ‖ftaylorSeries ℝ (fun z => f y • F (a y, z)) x i‖ ≤
          K₁.indicator (fun z => M i * |f z|) y := by
      rw [hTaylorEq]
      by_cases hy : y ∈ K₁
      · rw [Set.indicator_of_mem hy, norm_smul, Real.norm_eq_abs]
        have hderiv :
            ‖iteratedFDeriv ℝ i (fun z => F (a y, z)) x‖ ≤ M i := by
          rw [hKernelFiberEq y]
          exact hM' i y (hK₁sub₂ hy) x hxKx
        calc
          |f y| * ‖iteratedFDeriv ℝ i (fun z => F (a y, z)) x‖ ≤ |f y| * M i :=
            mul_le_mul_of_nonneg_left hderiv (abs_nonneg _)
          _ = M i * |f y| := by ring
      · simp [hy]
        have hnot : x - y ∉ tsupport k := by
          intro hts
          have hball := Metric.mem_closedBall.mp (hksupp hts)
          have hnorm : ‖x - y‖ ≤ R := by simpa only [dist_zero_right] using hball
          have hyx : dist y x ≤ R := by
            rw [dist_eq_norm]
            calc
              ‖y - x‖ = ‖x - y‖ := norm_sub_rev _ _
              _ ≤ R := hnorm
          apply hy
          rw [hK₁def]
          exact ⟨x, hxK, by simpa [dist_comm] using hyx⟩
        have hzero' := lionsSliceAdjointKernelIteratedFDeriv_eq_zero_of_not_mem_tsupport
          U γ ε k y x i hnot
        have hzero'' : iteratedFDeriv ℝ i (fun z => F (a y, z)) x = 0 := by
          rw [hKernelFiberEq y]
          exact hzero'
        simp [hzero'']
    have hTaylorIntegrable := hIntegral.2.2 x (Set.mem_univ _) i
    have hdom : Integrable
        (K₁.indicator (fun y => M i * |f y|)) μ := by
      have hscaled : Integrable (fun y => M i * |f y|) μ := by
        simpa [Real.norm_eq_abs, mul_comm] using hf₂'.norm.const_mul (M i)
      exact hscaled.indicator hK₁.measurableSet
    have hnorm :
        ‖∫ y, ftaylorSeries ℝ (fun z => f y • F (a y, z)) x i ∂μ‖ ≤
          ∫ y, K₁.indicator (fun z => M i * |f z|) y ∂μ := by
      calc
        _ ≤ ∫ y, ‖ftaylorSeries ℝ (fun z => f y • F (a y, z)) x i‖ ∂μ :=
          norm_integral_le_integral_norm _
        _ ≤ _ := integral_mono_ae hTaylorIntegrable.norm hdom
          (Eventually.of_forall hTaylorBound)
    have hnorm' :
        ‖∫ y, ftaylorSeries ℝ (fun z => f y • F (a y, z)) x i ∂μ‖ ≤
          M i * ∫ y in K₁, |f y| ∂volume := by
      calc
        _ ≤ ∫ y, K₁.indicator (fun z => M i * |f z|) y ∂μ := hnorm
        _ = ∫ y in K₁, M i * |f y| ∂volume := by
          rw [integral_indicator hK₁.measurableSet]
          rw [Measure.restrict_restrict hK₁.measurableSet]
          simp only [Set.inter_eq_left.mpr hK₁sub₂]
        _ = M i * ∫ y in K₁, |f y| ∂volume := by rw [integral_const_mul]
    have hderivG₂ :
        iteratedFDeriv ℝ i G₂ x =
          ∫ y, ftaylorSeries ℝ (fun z => f y • F (a y, z)) x i ∂μ := by
      have hTaylorGlobal := hasFTaylorSeriesUpToOn_univ_iff.mp hIntegral.1
      have ht := hTaylorGlobal.eq_iteratedFDeriv (m := i) (by simp) x
      calc
        iteratedFDeriv ℝ i G₂ x =
            iteratedFDeriv ℝ i (fun z => ∫ y, f y * F (a y, z) ∂μ) x := by
              rw [hEqG₂Ffun]
        _ = _ := ht.symm
    have hderivG : iteratedFDeriv ℝ i G x = iteratedFDeriv ℝ i G₂ x := by
      calc
        iteratedFDeriv ℝ i G x = iteratedFDerivWithin ℝ i G O x :=
          (iteratedFDerivWithin_of_isOpen i hO hxO).symm
        _ = iteratedFDerivWithin ℝ i G₂ O x := iteratedFDerivWithin_congr hEqOn hxO i
        _ = iteratedFDeriv ℝ i G₂ x := iteratedFDerivWithin_of_isOpen i hO hxO
    have hL1 := lionsSliceL1Bound K₁ hK₁ f hf₂
    calc
      ‖iteratedFDeriv ℝ i G x‖ = ‖iteratedFDeriv ℝ i G₂ x‖ := by rw [hderivG]
      _ = ‖∫ y, ftaylorSeries ℝ (fun z => f y • F (a y, z)) x i ∂μ‖ := by
        rw [hderivG₂]
      _ ≤ M i * ∫ y in K₁, |f y| ∂volume := hnorm'
      _ ≤ M i * ((eLpNorm f 2 (volume.restrict K₁)).toReal *
          (volume.restrict K₁).real Set.univ ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hL1 (hM0 i)
      _ = M i * (volume.restrict K₁).real Set.univ ^ (1 / 2 : ℝ) *
          (eLpNorm f 2 (volume.restrict K₁)).toReal := by ring

private theorem lionsSliceAdjointIntegralContDiff {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hLip : LocallyLipschitz U)
    (R : ℝ) (hR : 0 < R)
    (k : GKEK.Phase d → ℝ) (hk : ContDiff ℝ ∞ k)
    (hksupp : tsupport k ⊆ Metric.closedBall 0 R)
    (f : GKEK.Phase d → ℝ) (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (fun x => ∫ y, f y *
      GKEK.phaseLebesgueAdjointFor .forward U γ ε (fun z => k (x - z)) y ∂volume) := by
  apply contDiffOn_univ.mp
  apply contDiffOn_of_locally_contDiffOn
  intro x hx
  let K : Set (GKEK.Phase d) := {x}
  let K₁ : Set (GKEK.Phase d) := Metric.closedBall x R
  let O : Set (GKEK.Phase d) := Metric.thickening R K
  let K₂ : Set (GKEK.Phase d) := Metric.cthickening (3 * R) K
  let Kx : Set (GKEK.Phase d) := Metric.cthickening R K₂
  have hK : IsCompact K := by simp [K]
  have hK₁ : IsCompact K₁ := isCompact_closedBall x R
  have hK₂ : IsCompact K₂ := hK.cthickening
  have hKx : IsCompact Kx := hK₂.cthickening
  obtain ⟨M, hM0, hM⟩ := lionsSliceAdjointKernelDerivativeBoundsOnCompact
    U γ ε hLip Kx K₂ hKx hK₂ k hk
  have hK₁def : K₁ = {z | ∃ y ∈ K, dist z y ≤ R} := by
    ext z
    simp [K, K₁]
  have hxO : x ∈ O := by
    exact Metric.self_subset_thickening hR K (by simp [K])
  have hlocal := (lionsSliceAdjointIntegralLocalRegularity U γ ε R hR
    K K₁ hK hK₁ hK₁def k hk hksupp M hM0 (by simpa [K₂, Kx] using hM) f hf).1
  refine ⟨O, Metric.isOpen_thickening, ?_, ?_⟩
  · exact hxO
  · simpa [O] using hlocal

private theorem lionsSliceTimeNormMemLp {d : ℕ} (hd : 1 ≤ d)
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (K : Set (GKEK.Phase d)) (hK : IsCompact K)
    (u r : ℝ × GKEK.Phase d → ℝ)
    (hu : MemLp u 2 ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)))
    (hr : MemLp r 2 ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε))) :
    MemLp (fun t => eLpNorm (fun x => u (t, x)) 2 (volume.restrict K) +
      eLpNorm (fun x => r (t, x)) 2 (volume.restrict K))
      2 (volume.restrict (Ioo (0 : ℝ) T)) := by
  let μt : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  let μx : Measure (GKEK.Phase d) := volume.restrict K
  have huLoc := lionsSliceLocalMemLp U hd ε T hε hLip hU0 hConf K hK u hu
  have hrLoc := lionsSliceLocalMemLp U hd ε T hε hLip hU0 hConf K hK r hr
  let Nu : ℝ → ℝ≥0∞ := fun t => eLpNorm (fun x => u (t, x)) 2 μx
  let Nr : ℝ → ℝ≥0∞ := fun t => eLpNorm (fun x => r (t, x)) 2 μx
  have hNuMeas : AEStronglyMeasurable Nu μt := by
    exact huLoc.aestronglyMeasurable.eLpNorm_prod_right
  have hNrMeas : AEStronglyMeasurable Nr μt := by
    exact hrLoc.aestronglyMeasurable.eLpNorm_prod_right
  have hNuMem : MemLp Nu 2 μt := by
    rw [memLp_iff]
    change eLpNorm (fun t => eLpNorm (fun x => u (t, x)) 2 μx) 2 μt < ⊤
    rw [← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm huLoc.aestronglyMeasurable]
    exact huLoc
  have hNrMem : MemLp Nr 2 μt := by
    rw [memLp_iff]
    change eLpNorm (fun t => eLpNorm (fun x => r (t, x)) 2 μx) 2 μt < ⊤
    rw [← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hrLoc.aestronglyMeasurable]
    exact hrLoc
  have hsum := hNuMem.add hNrMem
  have hsum' : MemLp (fun t => Nu t + Nr t) 2 μt := by
    convert hsum using 1
  simpa [Nu, Nr, μt, μx] using hsum'

/-- The bounds on the mollified slices and their time derivative, generalized to a compact closed
`R`-neighborhood with mollification scale at most `R`. -/
theorem lionsSliceBoundOfRadius {d : ℕ} (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q) (hConf : QuadraticallyConfined U)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (R : ℝ)
    (K K₁ : Set (Phase d)) (hK : IsCompact K) (hK₁ : IsCompact K₁)
    (hK₁def : K₁ = {x | ∃ y ∈ K, dist x y ≤ R}) (hδ : δ.1 ≤ R) :
    ∃ Ck : ℕ → ℝ, (∀ k, 0 ≤ Ck k) ∧
      ∀ (u r : ℝ × Phase d → ℝ),
        MemLp u 2 ((volume.restrict (Ioo 0 T)).prod (gibbs U ε)) →
        MemLp r 2 ((volume.restrict (Ioo 0 T)).prod (gibbs U ε)) →
        let uδ : ℝ → Phase d → ℝ := fun t x => phaseMollify φ δ (fun y => u (t, y)) x
        let Dδ : ℝ → Phase d → ℝ := fun t x =>
          ∫ y, u (t, y) * phaseLebesgueAdjointFor .forward U γ ε
            (fun y0 => phaseMollifier φ δ (x - y0)) y ∂volume +
          phaseMollify φ δ (fun y => r (t, y)) x
        ∃ S : Set ℝ, (volume.restrict (Ioo 0 T)) Sᶜ = 0 ∧
          (∀ t ∈ S, ContDiff ℝ ∞ (fun x : Phase d => uδ t x) ∧
            ContDiff ℝ ∞ (fun x : Phase d => Dδ t x) ∧
            MemLp (fun x => u (t, x)) 2 (volume.restrict K₁) ∧
            MemLp (fun x => r (t, x)) 2 (volume.restrict K₁)) ∧
          (∀ k : ℕ, ∀ t ∈ S, ∀ x ∈ K,
            ‖iteratedFDeriv ℝ k (fun y => uδ t y) x‖ +
              ‖iteratedFDeriv ℝ k (fun y => Dδ t y) x‖ ≤
            Ck k * (eLpNorm (fun y => u (t, y)) 2 (volume.restrict K₁)).toReal +
              Ck k * (eLpNorm (fun y => r (t, y)) 2 (volume.restrict K₁)).toReal) ∧
          MemLp (fun t => eLpNorm (fun x => u (t, x)) 2 (volume.restrict K₁) +
            eLpNorm (fun x => r (t, x)) 2 (volume.restrict K₁))
            2 (volume.restrict (Ioo 0 T)) := by
  have _hpositiveParameters : 0 < γ ∧ 0 < T := ⟨hγ, hT⟩
  have hR : 0 < R := δ.2.trans_le hδ
  obtain ⟨Mφ, hMφ0, hMφ, hkc, hksupp⟩ :=
    lionsSlicePhaseMollifierDerivativeBounds φ hφ δ
  have hksuppR : tsupport (phaseMollifier φ δ) ⊆ Metric.closedBall 0 R := by
    intro x hx
    apply Metric.mem_closedBall.mpr
    have hxδ := Metric.mem_closedBall.mp (hksupp hx)
    exact hxδ.trans hδ
  let K₂ : Set (Phase d) := Metric.cthickening (3 * R) K
  let Kx : Set (Phase d) := Metric.cthickening R K₂
  have hK₂ : IsCompact K₂ := hK.cthickening
  have hKx : IsCompact Kx := hK₂.cthickening
  obtain ⟨Ma, hMa0, hMa⟩ := lionsSliceAdjointKernelDerivativeBoundsOnCompact
    U γ ε hLip Kx K₂ hKx hK₂ (phaseMollifier φ δ) (phaseMollifierContDiff φ hφ δ)
  let V : ℝ := (volume.restrict K₁).real Set.univ ^ (1 / 2 : ℝ)
  let Ck : ℕ → ℝ := fun k => (Mφ k + Ma k) * V
  have hV : 0 ≤ V := by
    dsimp [V]
    exact Real.rpow_nonneg measureReal_nonneg _
  have hCk0 : ∀ k, 0 ≤ Ck k := by
    intro k
    dsimp [Ck]
    exact mul_nonneg (add_nonneg (hMφ0 k) (hMa0 k)) hV
  refine ⟨Ck, hCk0, ?_⟩
  intro u r hu hr
  dsimp only
  let μt : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  have hgood := lionsSliceGoodTimes hd U γ ε T hε hLip hU0 hConf K K₁ hK₁ u r hu hr
  let P (t : ℝ) := LocallyIntegrable (fun x => u (t, x)) volume ∧
    LocallyIntegrable (fun x => r (t, x)) volume ∧
    MemLp (fun x => u (t, x)) 2 (volume.restrict K₁) ∧
    MemLp (fun x => r (t, x)) 2 (volume.restrict K₁)
  let S : Set ℝ := {t | P t}
  have hSae : ∀ᵐ t ∂μt, t ∈ S := by
    filter_upwards [hgood] with t ht
    exact ht
  have hSnull : μt Sᶜ = 0 := ae_iff.mp hSae
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · simpa [μt] using hSnull
  · intro t ht
    have htP : P t := ht
    rcases htP with ⟨huLoc, hrLoc, hu₂, hr₂⟩
    refine ⟨lionsSliceMollifySmooth φ hφ δ (fun y => u (t, y)) huLoc, ?_, hu₂, hr₂⟩
    have hA := lionsSliceAdjointIntegralContDiff U γ ε hLip
      R hR (phaseMollifier φ δ) (phaseMollifierContDiff φ hφ δ) hksuppR
      (fun y => u (t, y)) huLoc
    have hR := lionsSliceMollifySmooth φ hφ δ (fun y => r (t, y)) hrLoc
    change ContDiff ℝ ∞ (fun x =>
      (∫ y, u (t, y) * phaseLebesgueAdjointFor .forward U γ ε
        (fun y0 => phaseMollifier φ δ (x - y0)) y ∂volume) +
      phaseMollify φ δ (fun y => r (t, y)) x)
    exact hA.add hR
  · intro k t ht x hx
    have htP : P t := ht
    rcases htP with ⟨huLoc, hrLoc, hu₂, hr₂⟩
    have hUconv := lionsSliceConvolutionDerivativeL2BoundOnCompact K K₁ hK hK₁
      R hR hK₁def (phaseMollifier φ δ) (phaseMollifierContDiff φ hφ δ) hkc hksuppR
      Mφ hMφ0 hMφ (fun y => u (t, y)) huLoc hu₂
    have hRconv := lionsSliceConvolutionDerivativeL2BoundOnCompact K K₁ hK hK₁
      R hR hK₁def (phaseMollifier φ δ) (phaseMollifierContDiff φ hφ δ) hkc hksuppR
      Mφ hMφ0 hMφ (fun y => r (t, y)) hrLoc hr₂
    have hAdata := lionsSliceAdjointIntegralLocalRegularity U γ ε R hR
      K K₁ hK hK₁ hK₁def (phaseMollifier φ δ) (phaseMollifierContDiff φ hφ δ)
      hksuppR Ma hMa0 (by simpa [K₂, Kx] using hMa)
      (fun y => u (t, y)) huLoc
    have hAbound := hAdata.2 hu₂ k x hx
    have hUbound := hUconv.2 k x hx
    have hRbound := hRconv.2 k x hx
    let Nu : ℝ := (eLpNorm (fun y => u (t, y)) 2
      (volume.restrict K₁)).toReal
    let Nr : ℝ := (eLpNorm (fun y => r (t, y)) 2
      (volume.restrict K₁)).toReal
    have hAbound' :
        ‖iteratedFDeriv ℝ k (fun z =>
          ∫ y, u (t, y) * phaseLebesgueAdjointFor .forward U γ ε
            (fun y0 => phaseMollifier φ δ (z - y0)) y ∂volume) x‖ ≤
          Ma k * V * Nu := by simpa [V, Nu] using hAbound
    have hUbound' :
        ‖iteratedFDeriv ℝ k (phaseMollify φ δ (fun y => u (t, y))) x‖ ≤
          Mφ k * V * Nu := by
      change ‖iteratedFDeriv ℝ k (fun z =>
        ∫ y, u (t, y) * phaseMollifier φ δ (z - y) ∂volume) x‖ ≤ _
      simpa [V, Nu] using hUbound
    have hRbound' :
        ‖iteratedFDeriv ℝ k (phaseMollify φ δ (fun y => r (t, y))) x‖ ≤
          Mφ k * V * Nr := by
      change ‖iteratedFDeriv ℝ k (fun z =>
        ∫ y, r (t, y) * phaseMollifier φ δ (z - y) ∂volume) x‖ ≤ _
      simpa [V, Nr] using hRbound
    have hAcont := lionsSliceAdjointIntegralContDiff U γ ε hLip
      R hR (phaseMollifier φ δ) (phaseMollifierContDiff φ hφ δ) hksuppR
      (fun y => u (t, y)) huLoc
    have hRcont := lionsSliceMollifySmooth φ hφ δ (fun y => r (t, y)) hrLoc
    have hDadd :
        iteratedFDeriv ℝ k (fun y =>
          (∫ z, u (t, z) * phaseLebesgueAdjointFor .forward U γ ε
            (fun y0 => phaseMollifier φ δ (y - y0)) z ∂volume) +
            phaseMollify φ δ (fun z => r (t, z)) y) x =
          iteratedFDeriv ℝ k (fun y =>
            ∫ z, u (t, z) * phaseLebesgueAdjointFor .forward U γ ε
              (fun y0 => phaseMollifier φ δ (y - y0)) z ∂volume) x +
          iteratedFDeriv ℝ k (phaseMollify φ δ (fun z => r (t, z))) x := by
      exact iteratedFDeriv_add_apply
        (hAcont.contDiffAt.of_le (by simp))
        (hRcont.contDiffAt.of_le (by simp))
    have hDtriangle := norm_add_le
      (iteratedFDeriv ℝ k (fun y =>
        ∫ z, u (t, z) * phaseLebesgueAdjointFor .forward U γ ε
          (fun y0 => phaseMollifier φ δ (y - y0)) z ∂volume) x)
      (iteratedFDeriv ℝ k (phaseMollify φ δ (fun z => r (t, z))) x)
    have hNu : 0 ≤ Nu := by dsimp [Nu]; exact ENNReal.toReal_nonneg
    have hNr : 0 ≤ Nr := by dsimp [Nr]; exact ENNReal.toReal_nonneg
    have hsumBound :
        ‖iteratedFDeriv ℝ k (phaseMollify φ δ (fun y => u (t, y))) x‖ +
          ‖iteratedFDeriv ℝ k (fun y =>
            (∫ z, u (t, z) * phaseLebesgueAdjointFor .forward U γ ε
              (fun y0 => phaseMollifier φ δ (y - y0)) z ∂volume) +
              phaseMollify φ δ (fun z => r (t, z)) y) x‖ ≤
          (Mφ k + Ma k) * V * Nu + (Mφ k + Ma k) * V * Nr := by
      have hfirst :
          ‖iteratedFDeriv ℝ k (phaseMollify φ δ (fun y => u (t, y))) x‖ +
            ‖iteratedFDeriv ℝ k (fun y =>
              (∫ z, u (t, z) * phaseLebesgueAdjointFor .forward U γ ε
                (fun y0 => phaseMollifier φ δ (y - y0)) z ∂volume) +
                phaseMollify φ δ (fun z => r (t, z)) y) x‖ ≤
          ‖iteratedFDeriv ℝ k (phaseMollify φ δ (fun y => u (t, y))) x‖ +
            ‖iteratedFDeriv ℝ k (fun y =>
              ∫ z, u (t, z) * phaseLebesgueAdjointFor .forward U γ ε
                (fun y0 => phaseMollifier φ δ (y - y0)) z ∂volume) x‖ +
            ‖iteratedFDeriv ℝ k (phaseMollify φ δ (fun y => r (t, y))) x‖ := by
        rw [hDadd]
        nlinarith [hDtriangle]
      have hbase :
          ‖iteratedFDeriv ℝ k (phaseMollify φ δ (fun y => u (t, y))) x‖ +
            ‖iteratedFDeriv ℝ k (fun y =>
              ∫ z, u (t, z) * phaseLebesgueAdjointFor .forward U γ ε
                (fun y0 => phaseMollifier φ δ (y - y0)) z ∂volume) x‖ +
            ‖iteratedFDeriv ℝ k (phaseMollify φ δ (fun y => r (t, y))) x‖ ≤
          Mφ k * V * Nu + Ma k * V * Nu + Mφ k * V * Nr := by
        nlinarith [hUbound', hRbound', hAbound']
      have hExtra : 0 ≤ Ma k * V * Nr :=
        mul_nonneg (mul_nonneg (hMa0 k) hV) hNr
      calc
        _ ≤ _ := hfirst
        _ ≤ _ := hbase.trans (le_add_of_nonneg_right hExtra)
        _ = _ := by ring_nf
    simpa [Ck, V, Nu, Nr] using hsumBound
  · simpa only [] using
      (lionsSliceTimeNormMemLp hd U ε T hε hLip hU0 hConf K₁ hK₁ u r hu hr)

/-- The bounds on the mollified slices and their time derivative: the unit-radius slice estimate,
obtained from `lionsSliceBoundOfRadius` at radius one. -/
theorem lionsSliceBound {d : ℕ} (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q) (hConf : QuadraticallyConfined U)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (K K₁ : Set (Phase d)) (hK : IsCompact K) (hK₁ : IsCompact K₁)
    (hK₁def : K₁ = {x | ∃ y ∈ K, dist x y ≤ 1}) (hδ : δ.1 ≤ 1) :
    ∃ Ck : ℕ → ℝ, (∀ k, 0 ≤ Ck k) ∧
      ∀ (u r : ℝ × Phase d → ℝ),
        MemLp u 2 ((volume.restrict (Ioo 0 T)).prod (gibbs U ε)) →
        MemLp r 2 ((volume.restrict (Ioo 0 T)).prod (gibbs U ε)) →
        let uδ : ℝ → Phase d → ℝ := fun t x => phaseMollify φ δ (fun y => u (t, y)) x
        let Dδ : ℝ → Phase d → ℝ := fun t x =>
          ∫ y, u (t, y) * phaseLebesgueAdjointFor .forward U γ ε
            (fun y0 => phaseMollifier φ δ (x - y0)) y ∂volume +
          phaseMollify φ δ (fun y => r (t, y)) x
        ∃ S : Set ℝ, (volume.restrict (Ioo 0 T)) Sᶜ = 0 ∧
          (∀ t ∈ S, ContDiff ℝ ∞ (fun x : Phase d => uδ t x) ∧
            ContDiff ℝ ∞ (fun x : Phase d => Dδ t x) ∧
            MemLp (fun x => u (t, x)) 2 (volume.restrict K₁) ∧
            MemLp (fun x => r (t, x)) 2 (volume.restrict K₁)) ∧
          (∀ k : ℕ, ∀ t ∈ S, ∀ x ∈ K,
            ‖iteratedFDeriv ℝ k (fun y => uδ t y) x‖ +
              ‖iteratedFDeriv ℝ k (fun y => Dδ t y) x‖ ≤
            Ck k * (eLpNorm (fun y => u (t, y)) 2 (volume.restrict K₁)).toReal +
              Ck k * (eLpNorm (fun y => r (t, y)) 2 (volume.restrict K₁)).toReal) ∧
          MemLp (fun t => eLpNorm (fun x => u (t, x)) 2 (volume.restrict K₁) +
            eLpNorm (fun x => r (t, x)) 2 (volume.restrict K₁))
            2 (volume.restrict (Ioo 0 T)) := by
  exact lionsSliceBoundOfRadius hd U γ ε T hγ hε hT hLip hU0 hConf φ hφ δ 1
    K K₁ hK hK₁ hK₁def hδ

end GKEK.Internal.Cauchy

end

