/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrSecSettingFluxOperations
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Normalized weak Harnack reduction -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal ContDiff

namespace GKEK.Internal.Regularity

private theorem cReductionCoefficientClassRetarget {d : ℕ} {lam Λ : ℝ}
    {A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d}
    {B : ℝ × GKEK.Phase d → GKEK.Pos d} {S T : ℝ × GKEK.Phase d → ℝ}
    (hcoef : CoefficientClass lam Λ A B S) (hTmeas : Measurable T)
    (hTmem : MemLp T ⊤ volume) : CoefficientClass lam Λ A B T := by
  rcases hcoef with ⟨hlam, hlamΛ, hA, hB, _hS, hAB, _hSBound⟩
  refine ⟨hlam, hlamΛ, hA, hB, hTmeas, hAB, ?_⟩
  change MemLp T ⊤ (volume.restrict Set.univ)
  simpa using hTmem

private def cReductionPInjection {d : ℕ} :
    GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm :
      GKEK.Pos d × GKEK.Pos d →L[ℝ] GKEK.Phase d).comp
    (ContinuousLinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))

private theorem cReductionPhaseMkAdd {d : ℕ}
    (q₁ q₂ p₁ p₂ : GKEK.Pos d) :
    GKEK.Phase.mk (q₁ + q₂) (p₁ + p₂) =
      GKEK.Phase.mk q₁ p₁ + GKEK.Phase.mk q₂ p₂ := by
  apply WithLp.ofLp_injective
  simp [GKEK.Phase.mk, WithLp.ofLp_add]

private theorem cReductionPInjectionApply {d : ℕ} (p : GKEK.Pos d) :
    cReductionPInjection p = GKEK.Phase.mk 0 p := by
  simp [cReductionPInjection, GKEK.Phase.mk]

private theorem cReductionPInjectionAdd {d : ℕ} (q p : GKEK.Pos d) :
    cReductionPInjection p + GKEK.Phase.mk q 0 = GKEK.Phase.mk q p := by
  rw [cReductionPInjectionApply, ← cReductionPhaseMkAdd]
  simp

private theorem cReductionAffineFDeriv {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : F → G) (L : E →L[ℝ] F) (a : F) (x v : E)
    (hf : DifferentiableAt ℝ f (L x + a)) :
    fderiv ℝ (fun y => f (L y + a)) x v = fderiv ℝ f (L x + a) (L v) := by
  have hA : HasFDerivAt (fun y : E => L y + a) L x :=
    (L.hasFDerivAt (x := x)).add_const a
  rw [show (fun y : E => f (L y + a)) = f ∘ (fun y => L y + a) by rfl,
    fderiv_comp x hf hA.differentiableAt, hA.fderiv]
  simp only [ContinuousLinearMap.comp_apply]

private def cReductionPDirection {d : ℕ} (i : Fin d) : ℝ × GKEK.Phase d :=
  (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))

private instance instCReductionTimePhaseBoundedSMul {d : ℕ} :
    IsBoundedSMul ℝ (ℝ × GKEK.Phase d) :=
  IsBoundedSMul.of_norm_smul_le (fun r z => norm_smul_le r z)

private instance instCReductionTimePhaseContinuousSMul {d : ℕ} :
    ContinuousSMul ℝ (ℝ × GKEK.Phase d) := IsBoundedSMul.continuousSMul

private instance instCReductionTimePhaseHaar {d : ℕ} :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × GKEK.Phase d)) := by
  rw [Measure.volume_eq_prod]
  exact Measure.prod.instIsAddHaarMeasure _ _

-- The coordinate reparameterization reduces a phase momentum derivative to an ambient
-- directional derivative; this finite-dimensional elaboration uses twice the default budget.
set_option maxHeartbeats 400000 in
-- The nested WithLp product-coordinate derivative needs this reduction budget.
private theorem cReductionSpacetimeMomentumPartialEq {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (i : Fin d) (z : ℝ × GKEK.Phase d) :
    GKEK.spacetimeMomentumPartial ψ i z =
      fderiv ℝ ψ z (cReductionPDirection i) := by
  let pL : GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) :=
    (0 : GKEK.Pos d →L[ℝ] ℝ).prod cReductionPInjection
  let a : ℝ × GKEK.Phase d := (z.1, GKEK.Phase.mk z.2.q 0)
  have hmap (p : GKEK.Pos d) : pL p + a = (z.1, GKEK.Phase.mk z.2.q p) := by
    ext
    · simp [pL, a]
    · change cReductionPInjection p + GKEK.Phase.mk z.2.q 0 = _
      exact cReductionPInjectionAdd z.2.q p
  have hphase : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
    change WithLp.toLp 2 (WithLp.ofLp z.2) = z.2
    exact WithLp.toLp_ofLp 2 z.2
  have hpoint : pL z.2.p + a = z := by rw [hmap, hphase]
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  let slice : GKEK.Pos d → ℝ := fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)
  have hslice : (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) =
      fun p => ψ (pL p + a) := by
    funext p
    rw [hmap]
  have hcomp := cReductionAffineFDeriv ψ pL a z.2.p
    (EuclideanSpace.single i 1) (by rw [hpoint]; exact hψd z)
  have hpartial : GKEK.spacetimeMomentumPartial ψ i z =
      fderiv ℝ slice z.2.p (EuclideanSpace.single i 1) := rfl
  calc
    GKEK.spacetimeMomentumPartial ψ i z =
        fderiv ℝ slice z.2.p (EuclideanSpace.single i 1) := hpartial
    _ = fderiv ℝ (fun p : GKEK.Pos d => ψ (pL p + a)) z.2.p
          (EuclideanSpace.single i 1) := by
      change fderiv ℝ (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p))
        z.2.p (EuclideanSpace.single i 1) = _
      rw [hslice]
    _ = fderiv ℝ ψ z (cReductionPDirection i) := by
      rw [hcomp, hpoint]
      simp [pL, cReductionPDirection, cReductionPInjection,
        GKEK.Phase.mk]

-- Expanding the product-space derivative uses the same finite-dimensional coordinate API.
set_option maxHeartbeats 400000 in
-- Product-space derivative reduction uses the larger budget for its nested linear maps.
private theorem cReductionTimeCompFDeriv {d : ℕ}
    (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) (z v : ℝ × GKEK.Phase d) :
    fderiv ℝ (fun y => c y.1) z v = deriv c z.1 * v.1 := by
  let fst : (ℝ × GKEK.Phase d) →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ (GKEK.Phase d)
  have hc' : HasDerivAt c (deriv c z.1) z.1 :=
    (hc.differentiable (by norm_num) z.1).hasDerivAt
  have hcomp := hc'.hasFDerivAt.comp z (fst.hasFDerivAt (x := z))
  have hderiv := congrArg (fun L : (ℝ × GKEK.Phase d) →L[ℝ] ℝ => L v) hcomp.fderiv
  simpa [fst, Function.comp_def, mul_comm] using hderiv

private theorem cReductionMomentumShiftPartialZero {d : ℕ}
    (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c)
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (i : Fin d) :
    ∫ z, c z.1 * GKEK.spacetimeMomentumPartial φ i z ∂volume = 0 := by
  have hcTime : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => c z.1) :=
    hc.comp (by fun_prop)
  have hcTime1 : ContDiff ℝ 1 (fun z : ℝ × GKEK.Phase d => c z.1) :=
    hcTime.of_le (by norm_num)
  have hparts := TauCeti.integral_bilinear_fderiv_right_eq_neg_left_of_hasCompactSupport
    (E := ℝ × GKEK.Phase d) (μ := (volume : Measure (ℝ × GKEK.Phase d)))
    (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := fun z : ℝ × GKEK.Phase d => c z.1) (g := φ)
    (fun z _ => hcTime1.contDiffAt)
    (hφ.1.of_le (by norm_num)) hφ.2 (cReductionPDirection i)
  have hzero (z : ℝ × GKEK.Phase d) :
      fderiv ℝ (fun y : ℝ × GKEK.Phase d => c y.1) z
        (cReductionPDirection i) = 0 := by
    rw [cReductionTimeCompFDeriv c hc]
    simp [cReductionPDirection]
  calc
    (∫ z, c z.1 * GKEK.spacetimeMomentumPartial φ i z ∂volume) =
        ∫ z, c z.1 * fderiv ℝ φ z (cReductionPDirection i) ∂volume := by
      apply integral_congr_ae
      filter_upwards with z
      rw [cReductionSpacetimeMomentumPartialEq φ hφ.1 i z]
    _ = -∫ z, fderiv ℝ (fun y : ℝ × GKEK.Phase d => c y.1) z
          (cReductionPDirection i) * φ z ∂volume := hparts
    _ = 0 := by simp [hzero]

private theorem cReductionMomentumShiftPartialZeroOn {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c)
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (hφU : tsupport φ ⊆ U) (i : Fin d) :
    ∫ z in U, c z.1 * GKEK.spacetimeMomentumPartial φ i z ∂volume = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact cReductionMomentumShiftPartialZero c hc φ hφ i
  · intro z hz
    have hzφ : z ∉ tsupport φ := fun h => hz (hφU h)
    have hpartial : GKEK.spacetimeMomentumPartial φ i z = 0 := by
      rw [cReductionSpacetimeMomentumPartialEq φ hφ.1 i z]
      rw [fderiv_of_notMem_tsupport ℝ hzφ]
      simp
    simp [hpartial]

private theorem cReductionMomentumPartialContinuousCompact {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (i : Fin d) :
    Continuous (fun z => GKEK.spacetimeMomentumPartial φ i z) ∧
      HasCompactSupport (fun z => GKEK.spacetimeMomentumPartial φ i z) := by
  have hcont : Continuous (fun z : ℝ × GKEK.Phase d =>
      fderiv ℝ φ z (cReductionPDirection i)) :=
    (hφ.1.continuous_fderiv_apply (by norm_num)).comp
      (continuous_id.prodMk continuous_const)
  have hpartialCont : Continuous (fun z => GKEK.spacetimeMomentumPartial φ i z) := by
    convert hcont using 1
    funext z
    exact cReductionSpacetimeMomentumPartialEq φ hφ.1 i z
  have hpartialCs : HasCompactSupport (fun z => GKEK.spacetimeMomentumPartial φ i z) := by
    apply HasCompactSupport.of_support_subset_isCompact hφ.2
    intro z hz
    by_contra hzK
    have hzero : GKEK.spacetimeMomentumPartial φ i z = 0 := by
      rw [cReductionSpacetimeMomentumPartialEq φ hφ.1 i z]
      rw [fderiv_of_notMem_tsupport ℝ hzK]
      simp
    have hne : GKEK.spacetimeMomentumPartial φ i z ≠ 0 := by
      simpa [Function.mem_support] using hz
    exact hne hzero
  exact ⟨hpartialCont, hpartialCs⟩

private theorem cReductionMomentumPartialTsupportSubset {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (i : Fin d) :
    tsupport (fun z => GKEK.spacetimeMomentumPartial φ i z) ⊆ tsupport φ := by
  have hfun : (fun z => GKEK.spacetimeMomentumPartial φ i z) =
      fun z => fderiv ℝ φ z (cReductionPDirection i) := by
    funext z
    exact cReductionSpacetimeMomentumPartialEq φ hφ.1 i z
  rw [hfun]
  exact tsupport_fderiv_apply_subset ℝ (cReductionPDirection i)

set_option linter.style.haveILetI false in
private theorem cReductionTimeShiftLocallyMemLp {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) :
    GKEK.LocallyMemLpOn volume U (fun z => c z.1) := by
  have hcont : Continuous (fun z : ℝ × GKEK.Phase d => c z.1) :=
    hc.continuous.comp continuous_fst
  intro K hK hKU
  have hKfinite : volume K < ⊤ := hK.measure_lt_top
  letI cReductionCompactFiniteMeasure : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hKfinite⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  apply MemLp.of_bound hcont.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  exact hC z hz

set_option linter.style.haveILetI false in
private theorem cReductionLocallyMemLpMulCompactContinuous {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (u g : ℝ × GKEK.Phase d → ℝ)
    (hu : GKEK.LocallyMemLpOn volume U u) (hg : Continuous g)
    (hgc : HasCompactSupport g) (hgU : tsupport g ⊆ U) :
    IntegrableOn (fun z => u z * g z) U volume := by
  let K := tsupport g
  have huK : MemLp u 2 (volume.restrict K) := hu K hgc hgU
  have hKfinite : volume K < ⊤ := hgc.measure_lt_top
  letI cReductionProductFiniteMeasure : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hKfinite⟩
  have hgLp : MemLp g ⊤ volume := hg.memLp_of_hasCompactSupport hgc
  have hgLpK : MemLp g 2 (volume.restrict K) :=
    (hgLp.restrict K).mono_exponent (by norm_num)
  have hproductK : IntegrableOn (fun z => u z * g z) K volume := by
    change Integrable (fun z => u z * g z) (volume.restrict K)
    exact huK.integrable_mul hgLpK
  have hsupport : Function.support (fun z => u z * g z) ⊆ K := by
    intro z hz
    by_contra hzK
    have hgzero : g z = 0 := image_eq_zero_of_notMem_tsupport hzK
    have hne : u z * g z ≠ 0 := by simpa [Function.mem_support] using hz
    exact hne (by simp [hgzero])
  have hproduct : Integrable (fun z => u z * g z) volume :=
    (integrableOn_iff_integrable_of_support_subset hsupport).mp hproductK
  exact hproduct.integrableOn

private theorem cReductionContinuousMulCompactIntegrable {d : ℕ}
    (f g : ℝ × GKEK.Phase d → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hgc : HasCompactSupport g) :
    Integrable (fun z => f z * g z) volume := by
  have hcont : Continuous (fun z => f z * g z) := hf.mul hg
  have hcs : HasCompactSupport (fun z => f z * g z) := by
    apply HasCompactSupport.of_support_subset_isCompact hgc
    intro z hz
    by_contra hzK
    have hzero : g z = 0 := image_eq_zero_of_notMem_tsupport hzK
    have hne : f z * g z ≠ 0 := by simpa [Function.mem_support] using hz
    exact hne (by simp [hzero])
  exact hcont.integrable_of_hasCompactSupport hcs

private theorem cReductionShiftWeakMomentumGradient {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (f : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn U f G)
    (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) :
    GKEK.HasWeakMomentumGradientSpacetimeOn U (fun z => f z + c z.1) G := by
  rcases hG with ⟨hU, hGmeas, hfLp, hGLp, htest⟩
  have hcLp := cReductionTimeShiftLocallyMemLp U c hc
  have hfShiftLp : GKEK.LocallyMemLpOn volume U (fun z => f z + c z.1) := by
    intro K hK hKU
    exact (hfLp K hK hKU).add (hcLp K hK hKU)
  refine ⟨hU, hGmeas, hfShiftLp, hGLp, ?_⟩
  intro φ hφ hφU i
  have hpartial := cReductionMomentumPartialContinuousCompact φ hφ i
  have hpartialU :
      tsupport (fun z => GKEK.spacetimeMomentumPartial φ i z) ⊆ U :=
    (cReductionMomentumPartialTsupportSubset φ hφ i).trans hφU
  have hfpartial : IntegrableOn
      (fun z => f z * GKEK.spacetimeMomentumPartial φ i z) U volume :=
    cReductionLocallyMemLpMulCompactContinuous U f _ hfLp
      hpartial.1 hpartial.2 hpartialU
  have hcpartial : IntegrableOn
      (fun z => c z.1 * GKEK.spacetimeMomentumPartial φ i z) U volume := by
    have hglobal := cReductionContinuousMulCompactIntegrable
      (fun z => c z.1) (fun z => GKEK.spacetimeMomentumPartial φ i z)
      (hc.continuous.comp continuous_fst) hpartial.1 hpartial.2
    exact hglobal.integrableOn
  have hzero := cReductionMomentumShiftPartialZeroOn U c hc φ hφ hφU i
  have hfun : (fun z => (f z + c z.1) * GKEK.spacetimeMomentumPartial φ i z) =
      fun z => f z * GKEK.spacetimeMomentumPartial φ i z +
        c z.1 * GKEK.spacetimeMomentumPartial φ i z := by
    funext z
    ring
  calc
    ∫ z in U, (f z + c z.1) * GKEK.spacetimeMomentumPartial φ i z ∂volume =
        (∫ z in U, f z * GKEK.spacetimeMomentumPartial φ i z ∂volume) +
          ∫ z in U, c z.1 * GKEK.spacetimeMomentumPartial φ i z ∂volume := by
      rw [hfun]
      exact integral_add hfpartial hcpartial
    _ = -∫ z in U, G z i * φ z ∂volume := by rw [htest φ hφ hφU i, hzero]; simp

private theorem cReductionOpenCylinderIsOpen {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) :
    IsOpen (GKEK.kineticOpenCylinder r hr z₀) := by
  have ht₁ : IsOpen {z : ℝ × GKEK.Phase d | z₀.1 - r ^ 2 < z.1} :=
    isOpen_lt continuous_const continuous_fst
  have ht₂ : IsOpen {z : ℝ × GKEK.Phase d | z.1 < z₀.1} :=
    isOpen_lt continuous_fst continuous_const
  have hq : Continuous fun z : ℝ × GKEK.Phase d => z.2.q := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.fst z.2)
    exact (WithLp.continuous_fst 2 _ _).comp continuous_snd
  have hp : Continuous fun z : ℝ × GKEK.Phase d => z.2.p := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.snd z.2)
    exact (WithLp.continuous_snd 2 _ _).comp continuous_snd
  have hqOpen : IsOpen {z : ℝ × GKEK.Phase d |
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < r ^ 3} := by
    exact isOpen_lt (by fun_prop) continuous_const
  have hpOpen : IsOpen {z : ℝ × GKEK.Phase d | ‖z.2.p - z₀.2.p‖ < r} := by
    exact isOpen_lt (by fun_prop) continuous_const
  simpa [GKEK.kineticOpenCylinder, Set.ofPred_and] using
    ht₁.inter (ht₂.inter (hqOpen.inter hpOpen))

private theorem cReductionUnitCylinderMeasurable {d : ℕ} :
    MeasurableSet (GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0)) := by
  simp only [GKEK.kineticCylinder, Set.ofPred_and]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt (by fun_prop [GKEK.Phase.q]) measurable_const).inter
        (measurableSet_lt (by fun_prop [GKEK.Phase.p]) measurable_const)))

private theorem cReductionUnitCylinderBounded {d : ℕ} :
    Bornology.IsBounded (GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0)) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × GKEK.Phase d)]
  refine ⟨3, ?_⟩
  intro z hz
  have hz' : z ∈ GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0) := hz
  simp only [GKEK.kineticCylinder, GKEK.Phase.q,
    GKEK.Phase.p, GKEK.Phase.mk, zero_sub, sub_zero, smul_zero] at hz'
  rcases hz' with ⟨ht, ht0, hq, hp⟩
  have hqnorm : ‖z.2.q‖ < 1 := by simpa [GKEK.Phase.q] using hq
  have hpnorm : ‖z.2.p‖ < 1 := by simpa [GKEK.Phase.p] using hp
  have htNorm : ‖z.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hphaseSq : ‖z.2‖ ^ 2 = ‖z.2.q‖ ^ 2 + ‖z.2.p‖ ^ 2 := by
    simpa [GKEK.Phase.q, GKEK.Phase.p] using WithLp.prod_norm_sq_eq_of_L2 z.2
  have hphaseNorm : ‖z.2‖ ≤ ‖z.2.q‖ + ‖z.2.p‖ := by
    nlinarith [mul_nonneg (norm_nonneg z.2.q) (norm_nonneg z.2.p),
      norm_nonneg z.2, norm_nonneg z.2.q, norm_nonneg z.2.p]
  have hzNorm : ‖z‖ ≤ ‖z.1‖ + ‖z.2‖ := by
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))
  have : ‖z‖ ≤ 3 := by nlinarith
  simpa [Metric.mem_closedBall, dist_zero_right] using this

private theorem cReductionLaterCylinderSubsetUnit {d : ℕ} :
    GKEK.kineticCylinder (d := d) (1 / 40) (by norm_num)
        (0, GKEK.Phase.mk 0 0) ⊆
      GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0) := by
  intro z hz
  simp only [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
    GKEK.Phase.mk, zero_sub, sub_zero, smul_zero] at hz ⊢
  rcases hz with ⟨ht, ht0, hq, hp⟩
  refine ⟨?_, ht0, ?_, ?_⟩ <;> norm_num at * <;> nlinarith

private theorem cReductionOpenCylinderSubsetClosed {d : ℕ}
    (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    GKEK.kineticOpenCylinder r hr z₀ ⊆ GKEK.kineticCylinder r hr z₀ := by
  intro z hz
  simp only [GKEK.kineticOpenCylinder, GKEK.kineticCylinder,
    Set.mem_ofPred_eq] at hz ⊢
  rcases hz with ⟨ht, ht0, hq, hp⟩
  exact ⟨ht, ht0.le, hq, hp⟩

private theorem cReductionCylinderMeasurable {d : ℕ}
    (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    MeasurableSet (GKEK.kineticCylinder r hr z₀) := by
  simp only [GKEK.kineticCylinder, Set.ofPred_and]
  have hqCoord : Continuous fun z : ℝ × GKEK.Phase d => z.2.q := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.fst z.2)
    exact (WithLp.continuous_fst 2 _ _).comp continuous_snd
  have hpCoord : Continuous fun z : ℝ × GKEK.Phase d => z.2.p := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.snd z.2)
    exact (WithLp.continuous_snd 2 _ _).comp continuous_snd
  have hq : Continuous fun z : ℝ × GKEK.Phase d =>
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ := by fun_prop
  have hp : Continuous fun z : ℝ × GKEK.Phase d => ‖z.2.p - z₀.2.p‖ := by fun_prop
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt hq.measurable measurable_const).inter
        (measurableSet_lt hp.measurable measurable_const)))

private theorem cReductionPastCylinderSubsetUnitOpen {d : ℕ} :
    GKEK.kineticCylinder (d := d) (1 / 40) (by norm_num)
        (-19 / 8 * (1 / 20 : ℝ) ^ 2, GKEK.Phase.mk 0 0) ⊆
      GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0) := by
  intro z hz
  simp only [GKEK.kineticCylinder, GKEK.kineticOpenCylinder,
    GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk, zero_sub, sub_zero,
    smul_zero, Set.ofPred_and] at hz ⊢
  rcases hz with ⟨ht, ht0, hq, hp⟩
  change -19 / 8 * (1 / 20 : ℝ) ^ 2 - (1 / 40 : ℝ) ^ 2 < z.1 at ht
  change z.1 ≤ -19 / 8 * (1 / 20 : ℝ) ^ 2 at ht0
  change ‖z.2.q‖ < (1 / 40 : ℝ) ^ 3 at hq
  change ‖z.2.p‖ < (1 / 40 : ℝ) at hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num at ht ⊢
    linarith
  · have htcenter : -19 / 8 * (1 / 20 : ℝ) ^ 2 < 0 := by norm_num
    exact lt_of_le_of_lt ht0 htcenter
  · exact lt_trans hq (by norm_num)
  · exact lt_trans hp (by norm_num)

private theorem cReductionLaterCylinderMemUnitOpen {d : ℕ}
    (z : ℝ × GKEK.Phase d)
    (hz : z ∈ GKEK.kineticCylinder (d := d) (1 / 40) (by norm_num)
      (0, GKEK.Phase.mk 0 0)) (htop : z.1 ≠ 0) :
    z ∈ GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0) := by
  simp only [GKEK.kineticCylinder, GKEK.kineticOpenCylinder,
    GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk, zero_sub, sub_zero,
    smul_zero, Set.ofPred_and] at hz ⊢
  rcases hz with ⟨ht, ht0, hq, hp⟩
  change -(1 / 40 : ℝ) ^ 2 < z.1 at ht
  change z.1 ≤ 0 at ht0
  change ‖z.2.q‖ < (1 / 40 : ℝ) ^ 3 at hq
  change ‖z.2.p‖ < (1 / 40 : ℝ) at hp
  have htlt : z.1 < 0 := by
    by_contra h
    exact htop (le_antisymm ht0 (le_of_not_gt h))
  refine ⟨?_, htlt, ?_, ?_⟩
  · norm_num at ht ⊢
    linarith
  · exact lt_trans hq (by norm_num)
  · exact lt_trans hp (by norm_num)

private theorem cReductionTimeZeroNull {d : ℕ} :
    volume {z : ℝ × GKEK.Phase d | z.1 = 0} = 0 := by
  rw [Measure.volume_eq_prod]
  have hs : {z : ℝ × GKEK.Phase d | z.1 = 0} =
      ({0} : Set ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d)) := by
    ext z
    simp
  rw [hs, Measure.prod_prod]
  simp

private theorem cReductionLowerSetBddAbove {d : ℕ}
    (E : Set (ℝ × GKEK.Phase d)) (hEpos : 0 < volume E)
    (f : ℝ × GKEK.Phase d → ℝ) :
    BddAbove {a : ℝ | ∀ᵐ z ∂volume.restrict E, a ≤ f z} := by
  classical
  by_contra hBdd
  have hnot : ¬ BddAbove {a : ℝ | ∀ᵐ z ∂volume.restrict E, a ≤ f z} := hBdd
  have hex := (not_bddAbove_iff.mp hnot)
  choose a ha using fun n : ℕ => hex (n : ℝ)
  have hall : ∀ᵐ z ∂volume.restrict E, ∀ n : ℕ, a n ≤ f z :=
    ae_all_iff.mpr fun n => (ha n).1
  obtain ⟨z, _hzE, hzall⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hEpos.ne' hall
  obtain ⟨n, hn⟩ := exists_nat_gt (f z)
  have hnlt : (n : ℝ) < a n := (ha n).2
  linarith [hzall n]

private theorem cReductionSubsolutionPairingsIntegrable {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d))
    (lam Λ : ℝ) (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ)
    (hcoef : CoefficientClass lam Λ A B S)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn U f G)
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (hφU : tsupport φ ⊆ U) :
    IntegrableOn (fun z => f z * GKEK.kineticTransport φ z) U volume ∧
      IntegrableOn (fun z => inner ℝ (A z (G z)) (GKEK.gradP φ z)) U volume ∧
      IntegrableOn (fun z => (inner ℝ (B z) (G z) + S z) * φ z) U volume := by
  have hK : IsCompact (tsupport φ) := by simpa [HasCompactSupport] using hφ.2
  have hfmem : MemLp f 2 (volume.restrict (tsupport φ)) :=
    hG.2.2.1 (tsupport φ) hK hφU
  have hGmem : MemLp G 2 (volume.restrict (tsupport φ)) :=
    hG.2.2.2.1 (tsupport φ) hK hφU
  have htransport := subsolutionTransportPairingIntegrable f φ hφ hfmem
  have hpairings := subsolutionPairingsIntegrableOn lam Λ A B S hcoef G φ hφ hGmem
  exact ⟨htransport.integrableOn, hpairings.1.integrableOn, hpairings.2.integrableOn⟩

private theorem cReductionScaleWeakMomentumGradient {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (f : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn U f G) (a : ℝ) :
    GKEK.HasWeakMomentumGradientSpacetimeOn U (fun z => a * f z)
      (fun z => a • G z) := by
  rcases hG with ⟨hU, hGmeas, hfLp, hGLp, htest⟩
  have hfScaleLp : GKEK.LocallyMemLpOn volume U (fun z => a * f z) := by
    intro K hK hKU
    simpa [smul_eq_mul] using (hfLp K hK hKU).const_mul a
  have hGScaleLp : GKEK.LocallyMemLpOn volume U (fun z => a • G z) := by
    intro K hK hKU
    exact (hGLp K hK hKU).const_smul a
  refine ⟨hU, hGmeas.const_smul a, hfScaleLp, hGScaleLp, ?_⟩
  intro φ hφ hφU i
  have hleftFun : (fun z => (a * f z) * GKEK.spacetimeMomentumPartial φ i z) =
      fun z => a • (f z * GKEK.spacetimeMomentumPartial φ i z) := by
    funext z
    simp [smul_eq_mul, mul_assoc]
  have hrightFun : (fun z => (a • G z) i * φ z) =
      fun z => a • (G z i * φ z) := by
    funext z
    simp [smul_eq_mul, mul_assoc]
  calc
    ∫ z in U, (a * f z) * GKEK.spacetimeMomentumPartial φ i z ∂volume =
        a • ∫ z in U, f z * GKEK.spacetimeMomentumPartial φ i z ∂volume := by
      rw [hleftFun, integral_smul]
    _ = -∫ z in U, (a • G z) i * φ z ∂volume := by
      rw [htest φ hφ hφU i, hrightFun, integral_smul]
      simp

private theorem cReductionScaleKineticCylinderH {d : ℕ}
    (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d)
    (f : ℝ × GKEK.Phase d → ℝ)
    (hH : GKEK.IsKineticCylinderH r hr z₀ f) (a : ℝ) :
    GKEK.IsKineticCylinderH r hr z₀ (fun z => a * f z) := by
  rcases hH with ⟨G, hf, hG, hweak⟩
  refine ⟨a • G, ?_, ?_, cReductionScaleWeakMomentumGradient _ _ G hweak a⟩
  · simpa using hf.const_mul a
  · exact hG.const_smul a

private theorem cReductionMemLpLocallyIntegrableOn {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (U : Set (ℝ × GKEK.Phase d))
    (hf : MemLp f ⊤ volume) : LocallyIntegrableOn f U volume := by
  exact (hf.locallyIntegrable (by simp)).locallyIntegrableOn U

set_option linter.style.haveILetI false in
private theorem cReductionShiftedSupersolution {d : ℕ}
    (U Q : Set (ℝ × GKEK.Phase d)) (hU : IsOpen U) (_hUQ : U ⊆ Q)
    (hQm : MeasurableSet Q) (hQb : Bornology.IsBounded Q) (lam Λ : ℝ)
    (hUeq : U = GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0))
    (hQeq : Q = GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0))
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ)
    (hcoef : CoefficientClass lam Λ A B S) (hS : MemLp S ⊤ volume)
    (N η : ℝ) (hN : 0 ≤ N) (hη : 0 ≤ η)
    (hSbound : ∀ᵐ z ∂volume.restrict U, ‖S z‖ ≤ N)
    (hf : IsWeakSupersolution U A B S f)
    (hH : GKEK.IsKineticCylinderH 1 (by norm_num) (0, GKEK.Phase.mk 0 0) f)
    (hfnonneg : ∀ᵐ z ∂volume.restrict U, 0 ≤ f z) :
    let g := fun z => f z + (1 + z.1) * N + η
    IsWeakSupersolution U A B (fun _ => 0) g ∧
      GKEK.IsKineticCylinderH 1 (by norm_num) (0, GKEK.Phase.mk 0 0) g ∧
      (∀ᵐ z ∂volume.restrict U, 0 ≤ g z) := by
  classical
  let g : ℝ × GKEK.Phase d → ℝ := fun z => f z + (1 + z.1) * N + η
  have hfg : (fun z => f z + ((1 + z.1) * N + η)) = g := by
    funext z
    dsimp [g]
    ring
  have hSmeas : Measurable S := hcoef.2.2.2.2.1
  have hcoefOriginal := hcoef
  have hSnegMem : MemLp (fun z => -S z) ⊤ volume := hS.neg
  have hcoefNeg : CoefficientClass lam Λ A B (fun z => -S z) := by
    apply cReductionCoefficientClassRetarget hcoefOriginal (hSmeas.neg) hSnegMem
  have hHParts := hH
  rcases hHParts with ⟨G, hfQ, hGQ, hGweak⟩
  have hGweakU : GKEK.HasWeakMomentumGradientSpacetimeOn U f G := by
    simpa [hUeq] using hGweak
  have hfSpace : f ∈ GKEK.HSpace U := ⟨G, hGweakU⟩
  have hnegSub : GKEK.IsWeakSubsolution U A B (fun z => -S z) (fun z => -f z) :=
    ((weakClasses U hU lam Λ A B S hcoef).2.1 f hfSpace).mp hf
  have hpairNeg := fun (G' : ℝ × GKEK.Phase d → GKEK.Pos d)
      (hG' : GKEK.WeakSubsolutionWithGradient U A B (fun z => -S z)
        (fun z => -f z) G') (φ : ℝ × GKEK.Phase d → ℝ)
      (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) (hφU : tsupport φ ⊆ U) =>
    cReductionSubsolutionPairingsIntegrable U lam Λ A B (fun z => -S z)
      (fun z => -f z) hcoefNeg G' hG'.1 φ hφ hφU
  let c : ℝ → ℝ := fun t => -((1 + t) * N + η)
  have hc : ContDiff ℝ ∞ c := by fun_prop
  have hcderiv : ∀ t, deriv c t = -N := by
    intro t
    simp [c]
  let T1 : ℝ × GKEK.Phase d → ℝ := fun z => -S z - N
  have hT1mem : MemLp T1 ⊤ volume := by
    dsimp [T1]
    exact hSnegMem.add (memLp_top_const (-N))
  have hT1meas : Measurable T1 := by
    dsimp [T1]
    exact hSmeas.neg.add_const _
  have hcoefT1 : CoefficientClass lam Λ A B T1 :=
    cReductionCoefficientClassRetarget hcoefNeg hT1meas hT1mem
  have hT1loc : LocallyIntegrableOn T1 U volume :=
    cReductionMemLpLocallyIntegrableOn T1 U hT1mem
  let Tdummy : ℝ × GKEK.Phase d → ℝ := fun z => -S z + N
  have hTdummyMem : MemLp Tdummy ⊤ volume := by
    dsimp [Tdummy]
    exact hSnegMem.add (memLp_top_const N)
  have hTdummyLoc : LocallyIntegrableOn Tdummy U volume :=
    cReductionMemLpLocallyIntegrableOn Tdummy U hTdummyMem
  have hsourceDummy : ∀ᵐ z ∂volume.restrict U, -S z ≤ Tdummy z := by
    filter_upwards with z
    dsimp [Tdummy]
    linarith
  have hshift := fluxOperations U A B (fun z => -S z) (fun z => -f z)
    hnegSub hpairNeg c hc 1 (by norm_num) Tdummy hTdummyLoc hsourceDummy
  have hsubT1 : GKEK.IsWeakSubsolution U A B T1 (fun z => -g z) := by
    have heqS : (fun z => -S z + deriv c z.1) = T1 := by
      funext z
      dsimp [T1]
      rw [hcderiv]
      ring
    have heqF : (fun z => -f z + c z.1) = fun z => -g z := by
      funext z
      simp [g, c]
      ring
    rw [heqS, heqF] at hshift
    exact hshift.1
  have hpairT1 := fun (G' : ℝ × GKEK.Phase d → GKEK.Pos d)
      (hG' : GKEK.WeakSubsolutionWithGradient U A B T1 (fun z => -g z) G')
      (φ : ℝ × GKEK.Phase d → ℝ)
      (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) (hφU : tsupport φ ⊆ U) =>
    cReductionSubsolutionPairingsIntegrable U lam Λ A B T1 (fun z => -g z)
      hcoefT1 G' hG'.1 φ hφ hφU
  have hT1nonpos : ∀ᵐ z ∂volume.restrict U, T1 z ≤ 0 := by
    filter_upwards [hSbound] with z hz
    have := (abs_le.mp (by simpa [Real.norm_eq_abs] using hz)).1
    dsimp [T1]
    linarith
  have hsubZero : GKEK.IsWeakSubsolution U A B (fun _ => 0) (fun z => -g z) := by
    have hzeroMeas : Measurable (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) := measurable_const
    have hzeroMem : MemLp (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) ⊤ volume :=
      memLp_top_const 0
    have hcoefZero : CoefficientClass lam Λ A B (fun _ => 0) :=
      cReductionCoefficientClassRetarget hcoefOriginal hzeroMeas hzeroMem
    have hsourceZero : ∀ᵐ z ∂volume.restrict U, T1 z ≤ 0 := hT1nonpos
    have hz := fluxOperations U A B T1 (fun z => -g z) hsubT1 hpairT1
      (fun _ => 0) (by fun_prop) 1 (by norm_num) (fun _ => 0)
      (cReductionMemLpLocallyIntegrableOn (fun _ => 0) U (memLp_top_const 0))
      hsourceZero
    have hloc := hz.2.2 hT1loc
    simpa using hloc
  have hgWeak : GKEK.IsWeakSupersolution U A B (fun _ => 0) g := by
    have hgSpace : g ∈ GKEK.HSpace U := by
      refine ⟨G, ?_⟩
      have hshiftG := cReductionShiftWeakMomentumGradient U f G hGweakU
        (fun t => (1 + t) * N + η) (by fun_prop)
      rw [← hfg]
      exact hshiftG
    have hzeroMeas : Measurable (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) := measurable_const
    have hzeroMem : MemLp (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) ⊤ volume :=
      memLp_top_const 0
    have hcoefZero : CoefficientClass lam Λ A B (fun _ => 0) :=
      cReductionCoefficientClassRetarget hcoefOriginal hzeroMeas hzeroMem
    have := ((weakClasses U hU lam Λ A B (fun _ => 0) hcoefZero).2.1 g hgSpace).mpr
      (by simpa using hsubZero)
    simpa using this
  have hQfinite : volume Q < ⊤ := hQb.measure_lt_top
  letI cReductionUnitCylinderFiniteMeasure : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by simpa using hQfinite⟩
  have hshiftLp : MemLp (fun z => (1 + z.1) * N + η) 2 (volume.restrict Q) := by
    have hcont : Continuous (fun z : ℝ × GKEK.Phase d => (1 + z.1) * N + η) := by fun_prop
    apply MemLp.of_bound hcont.aestronglyMeasurable (N + η)
    filter_upwards [ae_restrict_mem hQm] with z hz
    have hz' := hz
    rw [hQeq] at hz'
    have ht : -1 < z.1 ∧ z.1 ≤ 0 := by
      rcases hz' with ⟨ht, ht0, _, _⟩
      norm_num at ht
      exact ⟨ht, ht0⟩
    have ht0 : 0 ≤ 1 + z.1 := by linarith
    have ht1 : 1 + z.1 ≤ 1 := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (1 + z.1) * N + η)]
    nlinarith
  have hHshift : GKEK.IsKineticCylinderH 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0) g := by
    have hshiftLpQ : MemLp (fun z => (1 + z.1) * N + η) 2
        (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0))) := by simpa [hQeq] using hshiftLp
    have hshiftLpBase := hfQ.add hshiftLpQ
    have hshiftLp' : MemLp g 2
        (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0))) := by rw [← hfg]; exact hshiftLpBase
    have hshiftG := cReductionShiftWeakMomentumGradient U f G hGweakU
      (fun t => (1 + t) * N + η) (by fun_prop)
    have hshiftGU : GKEK.HasWeakMomentumGradientSpacetimeOn
        (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)) g G := by
      have hshiftG' : GKEK.HasWeakMomentumGradientSpacetimeOn U g G := by
        rw [← hfg]
        exact hshiftG
      simpa [hUeq] using hshiftG'
    exact ⟨G, hshiftLp', hGQ, by simpa [hUeq] using hshiftGU⟩
  have hgNonneg : ∀ᵐ z ∂volume.restrict U, 0 ≤ g z := by
    filter_upwards [hfnonneg, ae_restrict_mem hU.measurableSet] with z hfz hz
    have ht : -1 < z.1 ∧ z.1 < 0 := by
      have hz' := hz
      rw [hUeq] at hz'
      rcases hz' with ⟨ht, ht0, _, _⟩
      norm_num at ht ht0
      exact ⟨ht, ht0⟩
    dsimp [g]
    have := mul_nonneg (by linarith : 0 ≤ 1 + z.1) hN
    linarith
  exact ⟨hgWeak, hHshift, hgNonneg⟩

private def cReductionMoment {d : ℕ} (W : Set (ℝ × GKEK.Phase d))
    (ζ : ℝ) (u : ℝ × GKEK.Phase d → ℝ) : ℝ :=
  Real.rpow (∫ z in W, Real.rpow (u z) ζ ∂volume) (1 / ζ)

private theorem cReductionScaleWeakSupersolution {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (hU : IsOpen U)
    (hUeq : U = GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0)) (lam Λ : ℝ)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hcoef0 : CoefficientClass lam Λ A B (fun _ => 0))
    (f : ℝ × GKEK.Phase d → ℝ)
    (hf : IsWeakSupersolution U A B (fun _ => 0) f)
    (hH : GKEK.IsKineticCylinderH 1 (by norm_num) (0, GKEK.Phase.mk 0 0) f)
    (a : ℝ) (ha : 0 < a) :
    IsWeakSupersolution U A B (fun _ => 0) (fun z => a * f z) ∧
      GKEK.IsKineticCylinderH 1 (by norm_num) (0, GKEK.Phase.mk 0 0)
        (fun z => a * f z) := by
  have hHOriginal := hH
  rcases hH with ⟨G, hfQ, hGQ, hGweak⟩
  have hGweakU : GKEK.HasWeakMomentumGradientSpacetimeOn U f G := by
    simpa [hUeq] using hGweak
  have hfSpace : f ∈ GKEK.HSpace U := ⟨G, hGweakU⟩
  have hnegSub : GKEK.IsWeakSubsolution U A B (fun _ => 0) (fun z => -f z) := by
    simpa using ((weakClasses U hU lam Λ A B (fun _ => 0) hcoef0).2.1 f hfSpace).mp hf
  have hpair := fun (G' : ℝ × GKEK.Phase d → GKEK.Pos d)
      (hG' : GKEK.WeakSubsolutionWithGradient U A B (fun _ => 0)
        (fun z => -f z) G') (φ : ℝ × GKEK.Phase d → ℝ)
      (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) (hφU : tsupport φ ⊆ U) =>
    cReductionSubsolutionPairingsIntegrable U lam Λ A B (fun _ => 0)
      (fun z => -f z) hcoef0 G' hG'.1 φ hφ hφU
  have hscale := fluxOperations U A B (fun _ => 0) (fun z => -f z)
    hnegSub hpair (fun _ => 0) (by fun_prop) a ha (fun _ => 0)
    locallyIntegrableOn_zero (by filter_upwards with z; simp)
  have hnegScaled : GKEK.IsWeakSubsolution U A B (fun _ => 0)
      (fun z => -(a * f z)) := by
    simpa [mul_neg] using hscale.2.1
  have hHscaled := cReductionScaleKineticCylinderH 1 (by norm_num)
    (0, GKEK.Phase.mk 0 0) f hHOriginal a
  have hHscaledOriginal := hHscaled
  have hscaledSpace : (fun z => a * f z) ∈ GKEK.HSpace U := by
    rcases hHscaled with ⟨G', _, _, hG'⟩
    exact ⟨G', by simpa [hUeq] using hG'⟩
  have hsuper := ((weakClasses U hU lam Λ A B (fun _ => 0) hcoef0).2.1
    (fun z => a * f z) hscaledSpace).mpr (by simpa using hnegScaled)
  exact ⟨hsuper, hHscaledOriginal⟩

private theorem cReductionNormalizedMomentBound {d : ℕ}
    (U E W : Set (ℝ × GKEK.Phase d)) (hU : IsOpen U)
    (hUeq : U = GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0))
    (lam Λ ζ Cnorm m η : ℝ) (hζ : 0 < ζ) (hC : 0 < Cnorm)
    (hm : 0 ≤ m) (hη : 0 ≤ η)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hcoef0 : CoefficientClass lam Λ A B (fun _ => 0))
    (hred : ∀ h, IsWeakSupersolution U A B (fun _ => 0) h →
      GKEK.IsKineticCylinderH 1 (by norm_num) (0, GKEK.Phase.mk 0 0) h →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ h z) →
      sSup {a : ℝ | ∀ᵐ z ∂volume.restrict E, a ≤ h z} < 1 →
      cReductionMoment W ζ h ≤ Cnorm)
    (f g : ℝ × GKEK.Phase d → ℝ) (Nη : ℝ) (hNη : 0 ≤ Nη)
    (hmUpper : ∀ a ∈ {a : ℝ | ∀ᵐ z ∂volume.restrict E, a ≤ f z}, a ≤ m)
    (hEtime : ∀ᵐ z ∂volume.restrict E, z.1 ≤ 0)
    (hWsub : W ⊆ U) (hWmeas : MeasurableSet W)
    (hgsuper : IsWeakSupersolution U A B (fun _ => 0) g)
    (hgH : GKEK.IsKineticCylinderH 1 (by norm_num) (0, GKEK.Phase.mk 0 0) g)
    (hgNonneg : ∀ᵐ z ∂volume.restrict U, 0 ≤ g z)
    (hgNonnegE : ∀ᵐ z ∂volume.restrict E, 0 ≤ g z)
    (hgEq : ∀ z, g z = f z + (1 + z.1) * Nη + η) :
    cReductionMoment W ζ g ≤ Cnorm * (m + Nη + η) := by
  classical
  by_contra hbound
  have hgap : Cnorm * (m + Nη + η) < cReductionMoment W ζ g :=
    lt_of_not_ge hbound
  let δ : ℝ := (cReductionMoment W ζ g - Cnorm * (m + Nη + η)) /
    (2 * Cnorm)
  have hδ : 0 < δ := by
    dsimp [δ]
    exact div_pos (sub_pos.mpr hgap) (mul_pos (by norm_num) hC)
  have hD : 0 ≤ m + Nη + η := by linarith
  let a : ℝ := (m + Nη + η + δ)⁻¹
  have hden : 0 < m + Nη + η + δ := by linarith
  have ha : 0 < a := by dsimp [a]; exact inv_pos.mpr hden
  let q : ℝ × GKEK.Phase d → ℝ := fun z => a * g z
  have hqScaled := cReductionScaleWeakSupersolution U hU hUeq lam Λ A B hcoef0
    g hgsuper hgH a ha
  have hqSuper : IsWeakSupersolution U A B (fun _ => 0) q := by
    simpa [q] using hqScaled.1
  have hqH : GKEK.IsKineticCylinderH 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0) q := by
    simpa [q] using hqScaled.2
  have hqNonneg : ∀ᵐ z ∂volume.restrict U, 0 ≤ q z := by
    filter_upwards [hgNonneg] with z hz
    dsimp [q]
    positivity
  let Lq : Set ℝ := {b | ∀ᵐ z ∂volume.restrict E, b ≤ q z}
  have hqMemberBound : ∀ b ∈ Lq, b ≤ a * (m + Nη + η) := by
    intro b hb
    have hbOrig : b / a - Nη - η ∈
        {c : ℝ | ∀ᵐ z ∂volume.restrict E, c ≤ f z} := by
      filter_upwards [hb, hEtime] with z hbz htz
      have hbq : b ≤ a * g z := by simpa [Lq, q] using hbz
      have hba : b / a ≤ g z :=
        (div_le_iff₀ ha).2 (by simpa [mul_comm] using hbq)
      have hgUpper : g z ≤ f z + Nη + η := by
        rw [hgEq z]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hNη htz]
      linarith
    have hbSup := hmUpper (b / a - Nη - η) hbOrig
    have hba : b / a ≤ m + Nη + η := by linarith
    have hmul := (div_le_iff₀ ha).mp hba
    simpa [mul_comm] using hmul
  have hqInf : sSup Lq < 1 := by
    have hqNonnegE : ∀ᵐ z ∂volume.restrict E, 0 ≤ q z := by
      filter_upwards [hgNonnegE] with z hz
      dsimp [q]
      positivity
    have hqZeroMember : (0 : ℝ) ∈ Lq := by
      simpa [Lq] using hqNonnegE
    have hsup : sSup Lq ≤ a * (m + Nη + η) :=
      csSup_le ⟨0, hqZeroMember⟩ hqMemberBound
    have hratio : (m + Nη + η) / (m + Nη + η + δ) < 1 :=
      (div_lt_one hden).2 (by linarith)
    have haD : a * (m + Nη + η) < 1 := by
      simpa [a, div_eq_mul_inv, mul_comm] using hratio
    exact hsup.trans_lt haD
  have hqMoment := hred q hqSuper hqH hqNonneg (by simpa [Lq] using hqInf)
  have hgNonnegW : ∀ᵐ z ∂volume.restrict W, 0 ≤ g z := by
    rw [ae_restrict_iff' hWmeas]
    filter_upwards [ae_imp_of_ae_restrict hgNonneg] with z hz hzW
    exact hz (hWsub hzW)
  have hIeq : (∫ z in W, Real.rpow (q z) ζ ∂volume) =
      Real.rpow a ζ * (∫ z in W, Real.rpow (g z) ζ ∂volume) := by
    calc
      (∫ z in W, Real.rpow (q z) ζ ∂volume) =
          ∫ z in W, Real.rpow a ζ * Real.rpow (g z) ζ ∂volume := by
        apply integral_congr_ae
        filter_upwards [hgNonnegW] with z hgz
        rw [show q z = a * g z by rfl]
        exact Real.mul_rpow (le_of_lt ha) hgz
      _ = Real.rpow a ζ * (∫ z in W, Real.rpow (g z) ζ ∂volume) := by
        rw [integral_const_mul]
  have hIpos : 0 ≤ ∫ z in W, Real.rpow (g z) ζ ∂volume :=
    integral_nonneg_of_ae (hgNonnegW.mono fun _ hz => Real.rpow_nonneg hz ζ)
  have hMomentScale : cReductionMoment W ζ q =
      a * cReductionMoment W ζ g := by
    change Real.rpow (∫ z in W, Real.rpow (q z) ζ ∂volume) (1 / ζ) =
      a * Real.rpow (∫ z in W, Real.rpow (g z) ζ ∂volume) (1 / ζ)
    rw [hIeq]
    calc
      Real.rpow (Real.rpow a ζ * (∫ z in W, Real.rpow (g z) ζ ∂volume))
          (1 / ζ) = Real.rpow (Real.rpow a ζ) (1 / ζ) *
            Real.rpow (∫ z in W, Real.rpow (g z) ζ ∂volume) (1 / ζ) :=
          Real.mul_rpow (Real.rpow_nonneg (le_of_lt ha) ζ) hIpos
      _ = a * Real.rpow (∫ z in W, Real.rpow (g z) ζ ∂volume) (1 / ζ) := by
          have hpow : (Real.rpow a ζ) ^ (1 / ζ) = a := by
            simpa [one_div] using Real.rpow_rpow_inv (le_of_lt ha) (ne_of_gt hζ)
          exact congrArg (fun x : ℝ => x *
            Real.rpow (∫ z in W, Real.rpow (g z) ζ ∂volume) (1 / ζ)) hpow
  have hgBoundδ : cReductionMoment W ζ g ≤ Cnorm * (m + Nη + η + δ) := by
    have hqMoment' := hqMoment
    rw [hMomentScale] at hqMoment'
    have hqMoment'' : cReductionMoment W ζ g * a ≤ Cnorm := by
      simpa [mul_comm] using hqMoment'
    have hdiv : cReductionMoment W ζ g ≤ Cnorm / a :=
      (le_div_iff₀ ha).2 hqMoment''
    simpa [a, div_eq_mul_inv, mul_assoc] using hdiv
  have hδeq : Cnorm * δ =
      (cReductionMoment W ζ g - Cnorm * (m + Nη + η)) / 2 := by
    dsimp [δ]
    field_simp
  have hstrict : Cnorm * (m + Nη + η + δ) < cReductionMoment W ζ g := by
    nlinarith [hδeq, hgap]
  exact (not_lt_of_ge hgBoundδ) hstrict

set_option linter.style.haveILetI false in
private theorem cReductionRpowIntegrableOn {d : ℕ}
    (Q W : Set (ℝ × GKEK.Phase d)) (hWQ : W ⊆ Q)
    (hWfinite : volume W < ⊤) (u : ℝ × GKEK.Phase d → ℝ)
    (hmem : MemLp u 2 (volume.restrict Q)) (ζ : ℝ)
    (hζ : 0 < ζ) (hζle : ζ ≤ 1)
    (huNonneg : ∀ᵐ z ∂volume.restrict W, 0 ≤ u z) :
    Integrable (fun z => Real.rpow (u z) ζ) (volume.restrict W) := by
  letI cReductionPastFiniteMeasure : IsFiniteMeasure (volume.restrict W) :=
    ⟨by simpa using hWfinite⟩
  have hmemW₂ : MemLp u 2 (volume.restrict W) := by
    have h := hmem.restrict W
    rw [Measure.restrict_restrict_of_subset hWQ] at h
    exact h
  have hmemW₁ : MemLp u 1 (volume.restrict W) :=
    hmemW₂.mono_exponent (by norm_num)
  have huI : Integrable u (volume.restrict W) := memLp_one_iff_integrable.mp hmemW₁
  have hnormI : Integrable (fun z => |u z|) (volume.restrict W) := by
    simpa [Real.norm_eq_abs] using huI.norm
  have hbase : Integrable (fun z => 1 + |u z|) (volume.restrict W) :=
    (integrable_const (1 : ℝ)).add hnormI
  have hpowMeas : AEStronglyMeasurable (fun z => Real.rpow (u z) ζ)
      (volume.restrict W) :=
    (Real.continuous_rpow_const hζ.le).comp_aestronglyMeasurable
      hmemW₂.aestronglyMeasurable
  have hpowNonneg : ∀ᵐ z ∂volume.restrict W, 0 ≤ Real.rpow (u z) ζ :=
    huNonneg.mono fun _ hz => Real.rpow_nonneg hz ζ
  have hpowBound : ∀ᵐ z ∂volume.restrict W,
      Real.rpow (u z) ζ ≤ 1 + |u z| := by
    filter_upwards [huNonneg] with z hz
    by_cases hsmall : u z ≤ 1
    · have hle := Real.rpow_le_one hz hsmall hζ.le
      exact le_trans hle (by nlinarith [abs_nonneg (u z)])
    · have hone : 1 ≤ u z := le_of_not_ge hsmall
      have hle := Real.rpow_le_self_of_one_le hone hζle
      rw [abs_of_nonneg hz]
      have hle' : Real.rpow (u z) ζ ≤ u z := by simpa using hle
      exact hle'.trans (by linarith)
  exact hbase.mono_nonneg hpowMeas hpowNonneg hpowBound

/-- The reduction step in the proof of the weak and strong kinetic Harnack inequalities: compensate
the source, normalize by the later essential infimum, and pass to the zero-shift bound. -/
theorem normalizedWeakHarnackReduction {d : ℕ} (lam Λ : ℝ) : ∀ ζ : ℝ, 0 < ζ
  → ζ ≤ 1 → ∀ Cnorm : ℝ, 0 < Cnorm → ∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d
  →L[ℝ] GKEK.Pos d) (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S : ℝ × GKEK.Phase
  d → ℝ), GKEK.Internal.Regularity.CoefficientClass lam Λ A B S → (∀ h,
  GKEK.IsWeakSupersolution (GKEK.kineticOpenCylinder (d := d) 1 (by
  norm_num) (0, GKEK.Phase.mk 0 0)) A B (fun _ => 0) h →
  GKEK.IsKineticCylinderH 1 (by norm_num) (0, GKEK.Phase.mk 0 0) h → (∀ᵐ z
  ∂volume.restrict (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num) (0,
  GKEK.Phase.mk 0 0)), 0 ≤ h z) → sSup {a : ℝ | ∀ᵐ z ∂volume.restrict
  (GKEK.kineticCylinder (d := d) (1 / 40) (by norm_num) (0, GKEK.Phase.mk 0
  0)), a ≤ h z} < 1 → Real.rpow (∫ z in GKEK.kineticCylinder (d := d) (1 /
  40) (by norm_num) (-19 / 8 * (1 / 20 : ℝ) ^ 2, GKEK.Phase.mk 0 0),
  Real.rpow (h z) ζ ∂volume) (1 / ζ) ≤ Cnorm) → ∀ f,
  GKEK.IsWeakSupersolution (GKEK.kineticOpenCylinder (d := d) 1 (by
  norm_num) (0, GKEK.Phase.mk 0 0)) A B S f → GKEK.IsKineticCylinderH 1 (by
  norm_num) (0, GKEK.Phase.mk 0 0) f → (∀ᵐ z ∂volume.restrict
  (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0
  0)), 0 ≤ f z) → ∀ η : ℝ, 0 < η → Real.rpow (∫ z in GKEK.kineticCylinder
  (d := d) (1 / 40) (by norm_num) (-19 / 8 * (1 / 20 : ℝ) ^ 2,
  GKEK.Phase.mk 0 0), Real.rpow (f z + (1 + z.1) * (eLpNorm S ⊤
  (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num) (0,
  GKEK.Phase.mk 0 0)))).toReal + η) ζ ∂volume) (1 / ζ) ≤ Cnorm * (sSup {a :
  ℝ | ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (d := d) (1 / 40) (by
  norm_num) (0, GKEK.Phase.mk 0 0)), a ≤ f z} + (eLpNorm S ⊤
  (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num) (0,
  GKEK.Phase.mk 0 0)))).toReal + η) ∧ Filter.Tendsto (fun η : ℝ => Cnorm *
  (sSup {a : ℝ | ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (d := d) (1 /
  40) (by norm_num) (0, GKEK.Phase.mk 0 0)), a ≤ f z} + (eLpNorm S ⊤
  (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num) (0,
  GKEK.Phase.mk 0 0)))).toReal + η)) (nhdsWithin 0 (Set.Ioi 0)) (nhds
  (Cnorm * (sSup {a : ℝ | ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (d :=
  d) (1 / 40) (by norm_num) (0, GKEK.Phase.mk 0 0)), a ≤ f z} + (eLpNorm S
  ⊤ (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num) (0,
  GKEK.Phase.mk 0 0)))).toReal))) ∧ Real.rpow (∫ z in GKEK.kineticCylinder
  (d := d) (1 / 40) (by norm_num) (-19 / 8 * (1 / 20 : ℝ) ^ 2,
  GKEK.Phase.mk 0 0), Real.rpow (f z + (1 + z.1) * (eLpNorm S ⊤
  (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num) (0,
  GKEK.Phase.mk 0 0)))).toReal ) ζ ∂volume) (1 / ζ) ≤ Cnorm * (sSup {a : ℝ
  | ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (d := d) (1 / 40) (by
  norm_num) (0, GKEK.Phase.mk 0 0)), a ≤ f z} + (eLpNorm S ⊤
  (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num) (0,
  GKEK.Phase.mk 0 0)))).toReal) ∧ Real.rpow (∫ z in GKEK.kineticCylinder (d
  := d) (1 / 40) (by norm_num) (-19 / 8 * (1 / 20 : ℝ) ^ 2, GKEK.Phase.mk 0
  0), Real.rpow (f z) ζ ∂volume) (1 / ζ) ≤ Cnorm * (sSup {a : ℝ | ∀ᵐ z
  ∂volume.restrict (GKEK.kineticCylinder (d := d) (1 / 40) (by norm_num)
  (0, GKEK.Phase.mk 0 0)), a ≤ f z} + (eLpNorm S ⊤ (volume.restrict
  (GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0
  0)))).toReal) := by
  intro ζ hζ hζle Cnorm hCnorm A B S hcoef hred f hf hH hfpos η hη
  classical
  let U : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticOpenCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0)
  let Q : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0)
  let E : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) (1 / 40) (by norm_num) (0, GKEK.Phase.mk 0 0)
  let W : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) (1 / 40) (by norm_num)
      (-19 / 8 * (1 / 20 : ℝ) ^ 2, GKEK.Phase.mk 0 0)
  let N : ℝ := (eLpNorm S ⊤ (volume.restrict Q)).toReal
  let L : Set ℝ := {a : ℝ | ∀ᵐ z ∂volume.restrict E, a ≤ f z}
  let m : ℝ := sSup L
  have hcoefOriginal := hcoef
  rcases hcoef with ⟨_, _, _, _, _, _, hSbounded⟩
  have hSglobal : MemLp S ⊤ volume := by
    change MemLp S ⊤ (volume.restrict Set.univ) at hSbounded
    simpa using hSbounded
  have hQm : MeasurableSet Q := by simpa [Q] using cReductionUnitCylinderMeasurable (d := d)
  have hQb : Bornology.IsBounded Q := by simpa [Q] using cReductionUnitCylinderBounded (d := d)
  have hQeq : Q = GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0) := by rfl
  have hUeq : U = GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0) := by rfl
  have hUopen : IsOpen U := by
    simpa [U] using cReductionOpenCylinderIsOpen 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0)
  have hUQ : U ⊆ Q := by
    simpa [U, Q] using cReductionOpenCylinderSubsetClosed 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0)
  have hEm : MeasurableSet E := by
    simpa [E] using cReductionCylinderMeasurable (1 / 40) (by norm_num)
      (0, GKEK.Phase.mk 0 0)
  have hWm : MeasurableSet W := by
    convert cReductionCylinderMeasurable (1 / 40) (by norm_num)
      (-19 / 8 * (1 / 20 : ℝ) ^ 2, GKEK.Phase.mk 0 0) using 1
  have hWsubU : W ⊆ U := by
    simpa [W, U] using cReductionPastCylinderSubsetUnitOpen (d := d)
  have hWsubQ : W ⊆ Q := hWsubU.trans hUQ
  have hQfinite : volume Q < ⊤ := hQb.measure_lt_top
  have hWfinite : volume W < ⊤ := (measure_mono hWsubQ).trans_lt hQfinite
  have hS_Q : MemLp S ⊤ (volume.restrict Q) := hSglobal.restrict Q
  have hN : 0 ≤ N := by simp [N]
  have hSboundQ : ∀ᵐ z ∂volume.restrict Q, ‖S z‖ ≤ N := by
    have h := ae_le_lpNorm_exponent_top hS_Q
    simpa [N, lpNorm] using h
  have hSboundU : ∀ᵐ z ∂volume.restrict U, ‖S z‖ ≤ N := by
    rw [ae_restrict_iff' hUopen.measurableSet]
    filter_upwards [ae_imp_of_ae_restrict hSboundQ] with z hz hzu
    exact hz (hUQ hzu)
  let V : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticOpenCylinder (d := d) (1 / 40) (by norm_num)
      (0, GKEK.Phase.mk 0 0)
  have hVopen : IsOpen V := by
    simpa [V] using cReductionOpenCylinderIsOpen (1 / 40) (by norm_num)
      (0, GKEK.Phase.mk 0 0)
  have hVne : V.Nonempty := by
    refine ⟨(-(1 / 3200 : ℝ), GKEK.Phase.mk 0 0), ?_⟩
    norm_num [V, GKEK.kineticOpenCylinder, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p]
  have hVpos : 0 < volume V := hVopen.measure_pos volume hVne
  have hVsubE : V ⊆ E := by
    simpa [V, E] using cReductionOpenCylinderSubsetClosed (1 / 40) (by norm_num)
      (0, GKEK.Phase.mk 0 0)
  have hEpos : 0 < volume E := lt_of_lt_of_le hVpos (measure_mono hVsubE)
  have hEne : volume E ≠ 0 := hEpos.ne'
  have hnotTop : ∀ᵐ z : ℝ × GKEK.Phase d ∂volume, z.1 ≠ 0 := by
    rw [ae_iff]
    simpa using (cReductionTimeZeroNull (d := d))
  have hposBase := ae_imp_of_ae_restrict hfpos
  have hposE : ∀ᵐ z ∂volume.restrict E, 0 ≤ f z := by
    rw [ae_restrict_iff' hEm]
    filter_upwards [hposBase, hnotTop] with z hz hztop hzE
    have hzE' : z ∈ GKEK.kineticCylinder (d := d) (1 / 40) (by norm_num)
        (0, GKEK.Phase.mk 0 0) := by simpa [E] using hzE
    have hzU := cReductionLaterCylinderMemUnitOpen z hzE' hztop
    exact hz hzU
  have hLbdd : BddAbove L := cReductionLowerSetBddAbove E hEpos f
  have hL0 : (0 : ℝ) ∈ L := by
    change ∀ᵐ z ∂volume.restrict E, 0 ≤ f z
    exact hposE
  have hm : 0 ≤ m := by
    dsimp [m]
    exact le_csSup hLbdd hL0
  have hmUpper : ∀ a ∈ L, a ≤ m := by
    intro a ha
    dsimp [m]
    exact le_csSup hLbdd ha
  have hEtime : ∀ᵐ z ∂volume.restrict E, z.1 ≤ 0 := by
    filter_upwards [ae_restrict_mem hEm] with z hz
    have hz' : z ∈ GKEK.kineticCylinder (d := d) (1 / 40) (by norm_num)
        (0, GKEK.Phase.mk 0 0) := by simpa [E] using hz
    simp only [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
      GKEK.Phase.mk, zero_sub, sub_zero, smul_zero] at hz'
    exact hz'.2.1
  have hzeroMeas : Measurable (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) := measurable_const
  have hzeroMem : MemLp (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) ⊤ volume :=
    memLp_top_const 0
  have hcoefZero : CoefficientClass lam Λ A B (fun _ => 0) :=
    cReductionCoefficientClassRetarget hcoefOriginal hzeroMeas hzeroMem
  have hredCore : ∀ h, IsWeakSupersolution U A B (fun _ => 0) h →
      GKEK.IsKineticCylinderH 1 (by norm_num) (0, GKEK.Phase.mk 0 0) h →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ h z) →
      sSup {a : ℝ | ∀ᵐ z ∂volume.restrict E, a ≤ h z} < 1 →
      cReductionMoment W ζ h ≤ Cnorm := by
    intro h hsup hHh hnonneg hinf
    simpa [cReductionMoment, W] using hred h hsup hHh hnonneg hinf
  have hshiftEta := cReductionShiftedSupersolution U Q hUopen hUQ hQm hQb
    lam Λ hUeq hQeq A B S f hcoefOriginal hSglobal N η hN (le_of_lt hη)
    hSboundU hf hH hfpos
  let gEta : ℝ × GKEK.Phase d → ℝ := fun z => f z + (1 + z.1) * N + η
  have hgEtaSuper : IsWeakSupersolution U A B (fun _ => 0) gEta := by
    simpa [gEta] using hshiftEta.1
  have hgEtaH : GKEK.IsKineticCylinderH 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0) gEta := by
    simpa [gEta] using hshiftEta.2.1
  have hgEtaNonneg : ∀ᵐ z ∂volume.restrict U, 0 ≤ gEta z := by
    simpa [gEta] using hshiftEta.2.2
  have hgEtaNonnegE : ∀ᵐ z ∂volume.restrict E, 0 ≤ gEta z := by
    filter_upwards [hposE, ae_restrict_mem hEm] with z hfz hzE
    have hz' : z ∈ GKEK.kineticCylinder (d := d) (1 / 40) (by norm_num)
        (0, GKEK.Phase.mk 0 0) := by simpa [E] using hzE
    simp only [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
      GKEK.Phase.mk, zero_sub, sub_zero, smul_zero] at hz'
    have htlower : -(1 / 40 : ℝ) ^ 2 < z.1 := hz'.1
    have ht0 : 0 ≤ 1 + z.1 := by norm_num at htlower ⊢; linarith
    have hshift : 0 ≤ (1 + z.1) * N := mul_nonneg ht0 hN
    dsimp [gEta]
    linarith
  have hgEtaEq : ∀ z, gEta z = f z + (1 + z.1) * N + η := by intro z; rfl
  have hmomentEta := cReductionNormalizedMomentBound U E W hUopen hUeq
    lam Λ ζ Cnorm m η hζ hCnorm hm (le_of_lt hη) A B hcoefZero hredCore
    f gEta N hN hmUpper hEtime hWsubU hWm hgEtaSuper hgEtaH hgEtaNonneg
    hgEtaNonnegE hgEtaEq
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [cReductionMoment, gEta, W, N, Q, L, E, m] using hmomentEta
  · have hcont : ContinuousAt
        (fun x : ℝ => Cnorm * (m + N + x)) 0 := by fun_prop
    have htend : Filter.Tendsto (fun x : ℝ => Cnorm * (m + N + x))
        (nhdsWithin 0 (Set.Ioi (0 : ℝ))) (nhds (Cnorm * (m + N))) := by
      simpa using hcont.tendsto.mono_left
        (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi (0 : ℝ)))
    simpa [m, N, L, Q, E] using htend
  · let gZero : ℝ × GKEK.Phase d → ℝ := fun z => f z + (1 + z.1) * N
    have hshiftZero := cReductionShiftedSupersolution U Q hUopen hUQ hQm hQb
      lam Λ hUeq hQeq A B S f hcoefOriginal hSglobal N 0 hN (by norm_num)
      hSboundU hf hH hfpos
    have hgZeroSuper : IsWeakSupersolution U A B (fun _ => 0) gZero := by
      simpa [gZero] using hshiftZero.1
    have hgZeroH : GKEK.IsKineticCylinderH 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0) gZero := by
      simpa [gZero] using hshiftZero.2.1
    have hgZeroNonneg : ∀ᵐ z ∂volume.restrict U, 0 ≤ gZero z := by
      simpa [gZero] using hshiftZero.2.2
    have hgZeroNonnegE : ∀ᵐ z ∂volume.restrict E, 0 ≤ gZero z := by
      filter_upwards [hposE, ae_restrict_mem hEm] with z hfz hzE
      have hz' : z ∈ GKEK.kineticCylinder (d := d) (1 / 40) (by norm_num)
          (0, GKEK.Phase.mk 0 0) := by simpa [E] using hzE
      simp only [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
        GKEK.Phase.mk, zero_sub, sub_zero, smul_zero] at hz'
      have htlower : -(1 / 40 : ℝ) ^ 2 < z.1 := hz'.1
      have ht0 : 0 ≤ 1 + z.1 := by norm_num at htlower ⊢; linarith
      have hshift : 0 ≤ (1 + z.1) * N := mul_nonneg ht0 hN
      dsimp [gZero]
      linarith
    have hgZeroEq : ∀ z, gZero z = f z + (1 + z.1) * N + 0 := by
      intro z
      ring
    have hmomentZero := cReductionNormalizedMomentBound U E W hUopen hUeq
      lam Λ ζ Cnorm m 0 hζ hCnorm hm (by norm_num) A B hcoefZero hredCore
      f gZero N hN hmUpper hEtime hWsubU hWm hgZeroSuper hgZeroH
      hgZeroNonneg hgZeroNonnegE hgZeroEq
    simpa [cReductionMoment, gZero, W, N, Q, L, E, m] using hmomentZero
  · let gZero : ℝ × GKEK.Phase d → ℝ := fun z => f z + (1 + z.1) * N
    have hshiftZero := cReductionShiftedSupersolution U Q hUopen hUQ hQm hQb
      lam Λ hUeq hQeq A B S f hcoefOriginal hSglobal N 0 hN (by norm_num)
      hSboundU hf hH hfpos
    have hgZeroSuper : IsWeakSupersolution U A B (fun _ => 0) gZero := by
      simpa [gZero] using hshiftZero.1
    have hgZeroH : GKEK.IsKineticCylinderH 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0) gZero := by
      simpa [gZero] using hshiftZero.2.1
    have hgZeroNonneg : ∀ᵐ z ∂volume.restrict U, 0 ≤ gZero z := by
      simpa [gZero] using hshiftZero.2.2
    have hgZeroNonnegE : ∀ᵐ z ∂volume.restrict E, 0 ≤ gZero z := by
      filter_upwards [hposE, ae_restrict_mem hEm] with z hfz hzE
      have hz' : z ∈ GKEK.kineticCylinder (d := d) (1 / 40) (by norm_num)
          (0, GKEK.Phase.mk 0 0) := by simpa [E] using hzE
      simp only [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
        GKEK.Phase.mk, zero_sub, sub_zero, smul_zero] at hz'
      have htlower : -(1 / 40 : ℝ) ^ 2 < z.1 := hz'.1
      have ht0 : 0 ≤ 1 + z.1 := by norm_num at htlower ⊢; linarith
      have hshift : 0 ≤ (1 + z.1) * N := mul_nonneg ht0 hN
      dsimp [gZero]
      linarith
    have hgZeroEq : ∀ z, gZero z = f z + (1 + z.1) * N + 0 := by
      intro z
      ring
    have hmomentZero := cReductionNormalizedMomentBound U E W hUopen hUeq
      lam Λ ζ Cnorm m 0 hζ hCnorm hm (by norm_num) A B hcoefZero hredCore
      f gZero N hN hmUpper hEtime hWsubU hWm hgZeroSuper hgZeroH
      hgZeroNonneg hgZeroNonnegE hgZeroEq
    have hWfnonneg : ∀ᵐ z ∂volume.restrict W, 0 ≤ f z := by
      rw [ae_restrict_iff' hWm]
      filter_upwards [ae_imp_of_ae_restrict hfpos] with z hz hzW
      exact hz (hWsubU hzW)
    have hWtimeLower : ∀ z ∈ W, -1 < z.1 := by
      intro z hzW
      have hzU := hWsubU hzW
      have hzU' : z ∈ GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0) := by simpa [U] using hzU
      simp only [GKEK.kineticOpenCylinder, GKEK.Phase.q, GKEK.Phase.p,
        GKEK.Phase.mk, zero_sub, sub_zero, smul_zero] at hzU'
      have hztime := hzU'.1
      norm_num at hztime
      exact hztime
    have hWfLe : ∀ᵐ z ∂volume.restrict W, f z ≤ gZero z := by
      rw [ae_restrict_iff' hWm]
      filter_upwards [ae_imp_of_ae_restrict hfpos] with z hz hzW
      have ht := hWtimeLower z hzW
      have hshift : 0 ≤ (1 + z.1) * N :=
        mul_nonneg (by linarith) hN
      dsimp [gZero]
      linarith
    rcases hH with ⟨Gf, hfQ, hGfQ, _⟩
    rcases hgZeroH with ⟨G0, hgZeroQ, hG0Q, _⟩
    have hfPowInt := cReductionRpowIntegrableOn Q W hWsubQ hWfinite f hfQ ζ
      hζ hζle hWfnonneg
    have hgPowInt := cReductionRpowIntegrableOn Q W hWsubQ hWfinite gZero
      hgZeroQ ζ hζ hζle (by
        rw [ae_restrict_iff' hWm]
        filter_upwards [ae_imp_of_ae_restrict hgZeroNonneg] with z hz hzW
        exact hz (hWsubU hzW))
    have hpowMono : ∀ᵐ z ∂volume.restrict W,
        Real.rpow (f z) ζ ≤ Real.rpow (gZero z) ζ := by
      filter_upwards [hWfnonneg, hWfLe] with z hz hle
      exact Real.rpow_le_rpow hz hle hζ.le
    have hIne : (∫ z in W, Real.rpow (f z) ζ ∂volume) ≤
        ∫ z in W, Real.rpow (gZero z) ζ ∂volume :=
      integral_mono_ae hfPowInt hgPowInt hpowMono
    have hIfnonneg : 0 ≤ ∫ z in W, Real.rpow (f z) ζ ∂volume :=
      integral_nonneg_of_ae (hWfnonneg.mono fun _ hz => Real.rpow_nonneg hz ζ)
    have hMomentMono : cReductionMoment W ζ f ≤ cReductionMoment W ζ gZero := by
      exact Real.rpow_le_rpow hIfnonneg hIne (by positivity)
    have hzeroTarget : cReductionMoment W ζ gZero ≤ Cnorm * (m + N) := by
      simpa using hmomentZero
    have hfinal : cReductionMoment W ζ f ≤ Cnorm * (m + N) := hMomentMono.trans hzeroTarget
    simpa [cReductionMoment, gZero, W, N, Q, L, E, m] using hfinal

end GKEK.Internal.Regularity

end
