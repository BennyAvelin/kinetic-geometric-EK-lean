/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrThmD
public import GeometricKineticEK.Helper.Regularity.KrSecSettingFluxOperations
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # One-step oscillation decay -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option linter.style.haveILetI false

namespace GKEK.Internal.Regularity

private instance instOscTimePhaseHaar {d : ℕ} :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × GKEK.Phase d)) := by
  rw [Measure.volume_eq_prod]
  exact Measure.prod.instIsAddHaarMeasure _ _

private theorem osc_affineFDeriv {E F G : Type*}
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

private theorem osc_phaseMkAdd {d : ℕ}
    (q₁ q₂ p₁ p₂ : GKEK.Pos d) :
    GKEK.Phase.mk (q₁ + q₂) (p₁ + p₂) =
      GKEK.Phase.mk q₁ p₁ + GKEK.Phase.mk q₂ p₂ := by
  apply WithLp.ofLp_injective
  simp [GKEK.Phase.mk, WithLp.ofLp_add]

private def osc_pInjection {d : ℕ} :
    GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm :
      GKEK.Pos d × GKEK.Pos d →L[ℝ] GKEK.Phase d).comp
    (ContinuousLinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))

private theorem osc_pInjection_apply {d : ℕ} (p : GKEK.Pos d) :
    osc_pInjection p = GKEK.Phase.mk 0 p := by
  simp [osc_pInjection, GKEK.Phase.mk]

private theorem osc_pInjection_add {d : ℕ} (q p : GKEK.Pos d) :
    osc_pInjection p + GKEK.Phase.mk q 0 = GKEK.Phase.mk q p := by
  rw [osc_pInjection_apply, ← osc_phaseMkAdd]
  simp

private def osc_pDirection {d : ℕ} (i : Fin d) : ℝ × GKEK.Phase d :=
  (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))

private theorem osc_spacetimeMomentumPartial_eq_fderiv {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (i : Fin d) (z : ℝ × GKEK.Phase d) :
    GKEK.spacetimeMomentumPartial ψ i z = fderiv ℝ ψ z (osc_pDirection i) := by
  let pL : GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) :=
    (0 : GKEK.Pos d →L[ℝ] ℝ).prod osc_pInjection
  let a : ℝ × GKEK.Phase d := (z.1, GKEK.Phase.mk z.2.q 0)
  have hmap (p : GKEK.Pos d) : pL p + a = (z.1, GKEK.Phase.mk z.2.q p) := by
    ext
    · simp [pL, a]
    · change osc_pInjection p + GKEK.Phase.mk z.2.q 0 = _
      exact osc_pInjection_add z.2.q p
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
  have hcomp := osc_affineFDeriv ψ pL a z.2.p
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
    _ = fderiv ℝ ψ z (osc_pDirection i) := by
      rw [hcomp, hpoint]
      simp [pL, osc_pDirection, osc_pInjection, GKEK.Phase.mk]

private theorem osc_constantPartialZero {d : ℕ} (c : ℝ)
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (i : Fin d) :
    ∫ z, c * GKEK.spacetimeMomentumPartial φ i z ∂volume = 0 := by
  let cfun : ℝ × GKEK.Phase d → ℝ := fun _ => c
  have hc : ContDiff ℝ ∞ cfun := contDiff_const
  have hc1 : ContDiff ℝ 1 cfun := hc.of_le (by norm_num)
  have hparts := TauCeti.integral_bilinear_fderiv_right_eq_neg_left_of_hasCompactSupport
    (E := ℝ × GKEK.Phase d) (μ := (volume : Measure (ℝ × GKEK.Phase d)))
    (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := cfun) (g := φ)
    (fun z _ => hc1.contDiffAt) (hφ.1.of_le (by norm_num)) hφ.2 (osc_pDirection i)
  have hzero (z : ℝ × GKEK.Phase d) :
      fderiv ℝ cfun z (osc_pDirection i) = 0 := by simp [cfun]
  calc
    (∫ z, c * GKEK.spacetimeMomentumPartial φ i z ∂volume) =
        ∫ z, c * fderiv ℝ φ z (osc_pDirection i) ∂volume := by
      apply integral_congr_ae
      filter_upwards with z
      rw [osc_spacetimeMomentumPartial_eq_fderiv φ hφ.1 i z]
    _ = -∫ z, fderiv ℝ cfun z (osc_pDirection i) * φ z ∂volume := hparts
    _ = 0 := by simp [hzero]

private theorem osc_momentumPartialContinuousCompact {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (i : Fin d) :
    Continuous (fun z => GKEK.spacetimeMomentumPartial φ i z) ∧
      HasCompactSupport (fun z => GKEK.spacetimeMomentumPartial φ i z) := by
  have hcont : Continuous (fun z : ℝ × GKEK.Phase d =>
      fderiv ℝ φ z (osc_pDirection i)) :=
    (hφ.1.continuous_fderiv_apply (by norm_num)).comp
      (continuous_id.prodMk continuous_const)
  have hpartialCont : Continuous (fun z => GKEK.spacetimeMomentumPartial φ i z) := by
    convert hcont using 1
    funext z
    exact osc_spacetimeMomentumPartial_eq_fderiv φ hφ.1 i z
  have hpartialCs : HasCompactSupport (fun z => GKEK.spacetimeMomentumPartial φ i z) := by
    apply HasCompactSupport.of_support_subset_isCompact hφ.2
    intro z hz
    by_contra hzK
    have hzero : GKEK.spacetimeMomentumPartial φ i z = 0 := by
      rw [osc_spacetimeMomentumPartial_eq_fderiv φ hφ.1 i z]
      rw [fderiv_of_notMem_tsupport ℝ hzK]
      simp
    have hne : GKEK.spacetimeMomentumPartial φ i z ≠ 0 := by
      simpa [Function.mem_support] using hz
    exact hne hzero
  exact ⟨hpartialCont, hpartialCs⟩

private theorem osc_locallyMemLpMulCompactContinuous {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (u g : ℝ × GKEK.Phase d → ℝ)
    (hu : GKEK.LocallyMemLpOn volume U u) (hg : Continuous g)
    (hgc : HasCompactSupport g) (hgU : tsupport g ⊆ U) :
    IntegrableOn (fun z => u z * g z) U volume := by
  let K := tsupport g
  have huK : MemLp u 2 (volume.restrict K) := hu K hgc hgU
  have hKfinite : volume K < ⊤ := hgc.measure_lt_top
  letI oscProductFiniteMeasure : IsFiniteMeasure (volume.restrict K) :=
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

private theorem osc_constantLocallyMemLp {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (c : ℝ) :
    GKEK.LocallyMemLpOn volume U (fun _ => c) := by
  intro K hK hKU
  letI oscConstantCompactFiniteMeasure : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  exact memLp_const c

private theorem osc_shiftWeakMomentumGradient {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (f : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn U f G) (c : ℝ) :
    GKEK.HasWeakMomentumGradientSpacetimeOn U (fun z => f z + c) G := by
  rcases hG with ⟨hU, hGmeas, hfLp, hGLp, htest⟩
  have hcLp : GKEK.LocallyMemLpOn volume U (fun _ => c) :=
    osc_constantLocallyMemLp U c
  have hfShiftLp : GKEK.LocallyMemLpOn volume U (fun z => f z + c) := by
    intro K hK hKU
    exact (hfLp K hK hKU).add (hcLp K hK hKU)
  refine ⟨hU, hGmeas, hfShiftLp, hGLp, ?_⟩
  intro φ hφ hφU i
  have hpartial := osc_momentumPartialContinuousCompact φ hφ i
  have hpartialU : tsupport (fun z => GKEK.spacetimeMomentumPartial φ i z) ⊆ U := by
    have heq : (fun z => GKEK.spacetimeMomentumPartial φ i z) =
        fun z => fderiv ℝ φ z (osc_pDirection i) := by
      funext z
      exact osc_spacetimeMomentumPartial_eq_fderiv φ hφ.1 i z
    rw [heq]
    exact (tsupport_fderiv_apply_subset ℝ (osc_pDirection i)).trans hφU
  have hfpartial : IntegrableOn
      (fun z => f z * GKEK.spacetimeMomentumPartial φ i z) U volume :=
    osc_locallyMemLpMulCompactContinuous U f _ hfLp hpartial.1 hpartial.2 hpartialU
  have hcpartial : IntegrableOn
      (fun z => c * GKEK.spacetimeMomentumPartial φ i z) U volume :=
    osc_locallyMemLpMulCompactContinuous U (fun _ => c) _ hcLp
      hpartial.1 hpartial.2 hpartialU
  have hzero : ∫ z in U, c * GKEK.spacetimeMomentumPartial φ i z ∂volume = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact osc_constantPartialZero c φ hφ i
    · intro z hz
      have hzφ : z ∉ tsupport φ := fun h => hz (hφU h)
      have hpartialZero : GKEK.spacetimeMomentumPartial φ i z = 0 := by
        rw [osc_spacetimeMomentumPartial_eq_fderiv φ hφ.1 i z]
        rw [fderiv_of_notMem_tsupport ℝ hzφ]
        simp
      simp [hpartialZero]
  have hfun : (fun z => (f z + c) * GKEK.spacetimeMomentumPartial φ i z) =
      fun z => f z * GKEK.spacetimeMomentumPartial φ i z +
        c * GKEK.spacetimeMomentumPartial φ i z := by
    funext z
    ring
  calc
    ∫ z in U, (f z + c) * GKEK.spacetimeMomentumPartial φ i z ∂volume =
        (∫ z in U, f z * GKEK.spacetimeMomentumPartial φ i z ∂volume) +
          ∫ z in U, c * GKEK.spacetimeMomentumPartial φ i z ∂volume := by
      rw [hfun]
      exact integral_add hfpartial hcpartial
    _ = -∫ z in U, G z i * φ z ∂volume := by rw [htest φ hφ hφU i, hzero]; simp

private theorem osc_scaleWeakMomentumGradient {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (f : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn U f G) (a : ℝ) :
    GKEK.HasWeakMomentumGradientSpacetimeOn U (fun z => a * f z)
      (fun z => a • G z) := by
  rcases hG with ⟨hU, hGmeas, hfLp, hGLp, htest⟩
  have hfScaleLp : GKEK.LocallyMemLpOn volume U (fun z => a * f z) := by
    intro K hK hKU
    simpa using (hfLp K hK hKU).const_mul a
  have hGScaleLp : GKEK.LocallyMemLpOn volume U (fun z => a • G z) := by
    intro K hK hKU
    exact (hGLp K hK hKU).const_smul a
  refine ⟨hU, hGmeas.const_smul a, hfScaleLp, hGScaleLp, ?_⟩
  intro φ hφ hφU i
  have hleft : (fun z => (a * f z) * GKEK.spacetimeMomentumPartial φ i z) =
      fun z => a • (f z * GKEK.spacetimeMomentumPartial φ i z) := by
    funext z
    simp [smul_eq_mul, mul_assoc]
  have hright : (fun z => (a • G z) i * φ z) =
      fun z => a • (G z i * φ z) := by
    funext z
    simp [smul_eq_mul, mul_assoc]
  calc
    ∫ z in U, (a * f z) * GKEK.spacetimeMomentumPartial φ i z ∂volume =
        a • ∫ z in U, f z * GKEK.spacetimeMomentumPartial φ i z ∂volume := by
      rw [hleft, integral_smul]
    _ = -∫ z in U, (a • G z) i * φ z ∂volume := by
      rw [htest φ hφ hφU i, hright, integral_smul]
      simp

private theorem osc_unitCylinderBounded {d : ℕ} :
    Bornology.IsBounded
      (GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)) := by
  have hball : Bornology.IsBounded
      (Metric.closedBall (0 : ℝ × GKEK.Phase d) 3) := Metric.isBounded_closedBall
  apply hball.subset
  intro z hz
  simp only [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
    GKEK.Phase.mk, Set.mem_ofPred_eq] at hz
  rcases hz with ⟨ht, htop, hq, hp⟩
  have hq' : ‖z.2.q‖ ≤ 1 := by simpa [GKEK.Phase.q] using hq.le
  have hp' : ‖z.2.p‖ ≤ 1 := by simpa [GKEK.Phase.p] using hp.le
  change dist z (0 : ℝ × GKEK.Phase d) ≤ 3
  rw [dist_zero_right]
  change ‖z‖ ≤ 3
  rw [norm_prod_le_iff]
  constructor
  · change |z.1| ≤ 3
    rw [abs_le]
    constructor <;> norm_num at ht htop ⊢ <;> linarith
  · have hadd : GKEK.Phase.mk z.2.q 0 + GKEK.Phase.mk 0 z.2.p =
        GKEK.Phase.mk z.2.q z.2.p := by
      change WithLp.toLp 2 (z.2.q, 0) + WithLp.toLp 2 (0, z.2.p) =
        WithLp.toLp 2 (z.2.q, z.2.p)
      rw [← WithLp.toLp_add]
      congr 1
      ext <;> simp
    have hphase : z.2 = GKEK.Phase.mk z.2.q 0 + GKEK.Phase.mk 0 z.2.p := by
      rw [hadd]
      change z.2 = WithLp.toLp 2 (WithLp.ofLp z.2)
      exact (WithLp.toLp_ofLp 2 z.2).symm
    rw [hphase]
    calc
      ‖GKEK.Phase.mk z.2.q 0 + GKEK.Phase.mk 0 z.2.p‖ ≤
          ‖GKEK.Phase.mk z.2.q 0‖ + ‖GKEK.Phase.mk 0 z.2.p‖ := norm_add_le _ _
      _ = ‖z.2.q‖ + ‖z.2.p‖ := by simp [GKEK.Phase.mk]
      _ ≤ 3 := by linarith [hq', hp']

private theorem osc_affineCylinderH {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ)
    (hH : GKEK.IsKineticCylinderH 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0) f) (a b : ℝ) :
    GKEK.IsKineticCylinderH 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0) (fun z => a * (f z + b)) := by
  let Q : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0)
  let U : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticOpenCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0)
  have hQfinite : volume Q < ⊤ := by
    simpa [Q] using osc_unitCylinderBounded.measure_lt_top
  letI instOscAffineQFinite : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by simpa using hQfinite⟩
  rcases hH with ⟨G, hfL2, hGL2, hweak⟩
  have hshift := osc_shiftWeakMomentumGradient U f G hweak b
  have hscale := osc_scaleWeakMomentumGradient U (fun z => f z + b) G hshift a
  have hbL2 : MemLp (fun _ : ℝ × GKEK.Phase d => b) 2 (volume.restrict Q) :=
    memLp_const b
  have hfshiftL2 : MemLp (fun z => f z + b) 2 (volume.restrict Q) := by
    exact hfL2.add hbL2
  refine ⟨fun z => a • G z, ?_, ?_, ?_⟩
  · simpa [smul_eq_mul] using hfshiftL2.const_mul a
  · exact hGL2.const_smul a
  · simpa [smul_eq_mul] using hscale

private theorem osc_globalMemLpToLocallyIntegrableOn {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (U : Set (ℝ × GKEK.Phase d))
    (hf : MemLp f ⊤ volume) : LocallyIntegrableOn f U volume := by
  exact (hf.locallyIntegrable (by simp)).locallyIntegrableOn U

private theorem osc_coefficientClassScale {d : ℕ} {lam Λ a : ℝ}
    {A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d}
    {B : ℝ × GKEK.Phase d → GKEK.Pos d} {S : ℝ × GKEK.Phase d → ℝ}
    (hcoef : CoefficientClass lam Λ A B S) :
    CoefficientClass lam Λ A B (fun z => a * S z) := by
  rcases hcoef with ⟨hlam, hlamΛ, hA, hB, hS, hcoeff, hSBound⟩
  have hSMem : MemLp S ⊤ volume := by
    simpa [GKEK.EssentiallyBoundedOn] using hSBound
  have hSscaled : MemLp (fun z => a * S z) ⊤ volume := by
    simpa using hSMem.const_mul a
  refine ⟨hlam, hlamΛ, hA, hB, hS.const_mul a, hcoeff, ?_⟩
  change MemLp (fun z => a * S z) ⊤ (volume.restrict Set.univ)
  simpa using hSscaled

private theorem osc_subsolutionPairings {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (lam Λ : ℝ)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (S f : ℝ × GKEK.Phase d → ℝ)
    (hcoef : CoefficientClass lam Λ A B S)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn U f G)
    (φ : ℝ × GKEK.Phase d → ℝ)
    (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) (hφU : tsupport φ ⊆ U) :
    IntegrableOn (fun z => f z * GKEK.kineticTransport φ z) U volume ∧
      IntegrableOn (fun z => inner ℝ (A z (G z)) (GKEK.gradP φ z)) U volume ∧
      IntegrableOn (fun z => (inner ℝ (B z) (G z) + S z) * φ z) U volume := by
  have hK : IsCompact (tsupport φ) := by
    simpa [HasCompactSupport] using hφ.2
  have hfmem : MemLp f 2 (volume.restrict (tsupport φ)) :=
    hG.2.2.1 (tsupport φ) hK hφU
  have hGmem : MemLp G 2 (volume.restrict (tsupport φ)) :=
    hG.2.2.2.1 (tsupport φ) hK hφU
  have htransport :=
    GKEK.Internal.Regularity.subsolutionTransportPairingIntegrable f φ hφ hfmem
  have hpairings := GKEK.Internal.Regularity.subsolutionPairingsIntegrableOn
    lam Λ A B S hcoef G φ hφ hGmem
  exact ⟨htransport.integrableOn, hpairings.1.integrableOn, hpairings.2.integrableOn⟩

private theorem osc_affineWeakSubsolution {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (lam Λ : ℝ)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (S f : ℝ × GKEK.Phase d → ℝ)
    (hcoef : CoefficientClass lam Λ A B S)
    (hsub : GKEK.IsWeakSubsolution U A B S f)
    (hSglobal : MemLp S ⊤ volume) (a b : ℝ) (ha : 0 < a) :
    GKEK.IsWeakSubsolution U A B (fun z => a * S z)
      (fun z => a * (f z + b)) := by
  have hSint : LocallyIntegrableOn S U volume :=
    osc_globalMemLpToLocallyIntegrableOn S U hSglobal
  have hpair : ∀ G, GKEK.WeakSubsolutionWithGradient U A B S f G →
      ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ U →
        IntegrableOn (fun z => f z * GKEK.kineticTransport φ z) U volume ∧
        IntegrableOn (fun z => inner ℝ (A z (G z)) (GKEK.gradP φ z)) U volume ∧
        IntegrableOn (fun z => (inner ℝ (B z) (G z) + S z) * φ z) U volume := by
    intro G hG φ hφ hφU
    exact osc_subsolutionPairings U lam Λ A B S f hcoef G hG.1 φ hφ hφU
  have hshiftRaw := (fluxOperations U A B S f hsub hpair (fun _ => b)
    contDiff_const 1 (by norm_num) S hSint (Filter.Eventually.of_forall fun _ => le_rfl)).1
  have hshift : GKEK.IsWeakSubsolution U A B S (fun z => f z + b) := by
    simpa [deriv_const] using hshiftRaw
  have hpairShift : ∀ G, GKEK.WeakSubsolutionWithGradient U A B S
      (fun z => f z + b) G → ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ U →
        IntegrableOn (fun z => (f z + b) * GKEK.kineticTransport φ z) U volume ∧
        IntegrableOn (fun z => inner ℝ (A z (G z)) (GKEK.gradP φ z)) U volume ∧
        IntegrableOn (fun z => (inner ℝ (B z) (G z) + S z) * φ z) U volume := by
    intro G hG φ hφ hφU
    exact osc_subsolutionPairings U lam Λ A B S (fun z => f z + b)
      hcoef G hG.1 φ hφ hφU
  exact (fluxOperations U A B S (fun z => f z + b) hshift hpairShift
    (fun _ => 0) contDiff_const a ha S hSint
    (Filter.Eventually.of_forall fun _ => le_rfl)).2.1

private theorem osc_positivePartCylinderH {d : ℕ} (lam Λ r : ℝ) (hr : 0 < r)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ)
    (hcoef : CoefficientClass lam Λ A B S)
    (hH : GKEK.IsKineticCylinderH r hr (0, GKEK.Phase.mk 0 0) f)
    (hsub : GKEK.IsWeakSubsolution
      (GKEK.kineticOpenCylinder r hr (0, GKEK.Phase.mk 0 0)) A B S f) :
    ∃ Gplus : ℝ × GKEK.Phase d → GKEK.Pos d,
      GKEK.IsKineticCylinderH r hr (0, GKEK.Phase.mk 0 0) (fun z => max (f z) 0) ∧
      GKEK.WeakSubsolutionWithGradient
        (GKEK.kineticOpenCylinder r hr (0, GKEK.Phase.mk 0 0)) A B
        (fun z => max (S z) 0) (fun z => max (f z) 0) Gplus := by
  classical
  let Q : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder r hr (0, GKEK.Phase.mk 0 0)
  let U : Set (ℝ × GKEK.Phase d) := GKEK.kineticOpenCylinder r hr (0, GKEK.Phase.mk 0 0)
  rcases hH with ⟨GH, hfL2, hGHL2, hGHweak⟩
  rcases hsub with ⟨G, hGweak⟩
  have hGae := ivlSplitWeakGradientUnique hGweak.1.1 hGweak.1 hGHweak
  have hrenorm := (renormalization U hGweak.1.1 lam Λ A B S f hcoef ⟨G, hGweak⟩
    (fun _ => (0 : ℝ)) contDiff_const (convexOn_const _ convex_univ)
    (fun _ _ _ => le_rfl)
    ⟨0, le_rfl, fun x => by simp⟩ ⟨0, le_rfl, fun x => by simp⟩).2
  rcases hrenorm with ⟨Gbase, Gplus, hbase, hGplus, hGplusFormula, hplusWeak, _⟩
  have hGbaseAe := ivlSplitWeakGradientUnique hbase.1.1 hbase.1 hGweak.1
  let GplusCut : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => if z ∈ U then Gplus z else 0
  have hcutEq : GplusCut =ᵐ[volume.restrict U] Gplus := by
    filter_upwards [ae_restrict_mem hGweak.1.1.measurableSet] with z hz
    simp [GplusCut, hz]
  let T : Set (ℝ × GKEK.Phase d) := U ∩ {z | 0 < f z}
  have hT : NullMeasurableSet T (volume.restrict Q) := by
    have hfMeas : AEStronglyMeasurable f (volume.restrict Q) := hfL2.aestronglyMeasurable
    have hpos : NullMeasurableSet {z | 0 < f z} (volume.restrict Q) :=
      nullMeasurableSet_lt
        (aestronglyMeasurable_const : AEStronglyMeasurable
          (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) (volume.restrict Q)).aemeasurable
        hfMeas.aemeasurable
    exact hGweak.1.1.measurableSet.nullMeasurableSet.inter hpos
  have hGHind : MemLp (T.indicator GH) 2 (volume.restrict Q) := hGHL2.indicator hT
  have hGbaseVol : ∀ᵐ z ∂volume, z ∈ U → Gbase z = GH z := by
    have hBG := (ae_restrict_iff' hbase.1.1.measurableSet).1 hGbaseAe
    have hGH := (ae_restrict_iff' hGweak.1.1.measurableSet).1 hGae
    filter_upwards [hBG, hGH] with z hBGz hGHz
    intro hzU
    exact (hBGz hzU).trans (hGHz hzU)
  have hFormulaQ : ∀ᵐ z ∂volume.restrict Q, z ∈ U →
      Gplus z = if 0 < f z then GH z else 0 := by
    have hFormula' : ∀ᵐ z ∂volume,
        z ∈ U → Gplus z = if 0 < f z then GH z else 0 := by
      have hFormula'' : ∀ᵐ z ∂volume, z ∈ U →
          Gplus z = if 0 < f z then Gbase z else 0 :=
        (ae_restrict_iff' hGweak.1.1.measurableSet).1 hGplusFormula
      filter_upwards [hFormula'', hGbaseVol] with z hform hbaseGH
      intro hzU
      by_cases hpos : 0 < f z
      · calc
          Gplus z = Gbase z := by simpa [hpos] using hform hzU
          _ = GH z := hbaseGH hzU
          _ = if 0 < f z then GH z else 0 := by simp [hpos]
      · simpa [hpos] using hform hzU
    exact ae_restrict_of_ae hFormula'
  have hGplusEq : GplusCut =ᵐ[volume.restrict Q] T.indicator GH := by
    filter_upwards [hFormulaQ] with z hzFormula
    by_cases hzU : z ∈ U
    · by_cases hzf : 0 < f z
      · rw [show GplusCut z = Gplus z by simp [GplusCut, hzU], hzFormula hzU]
        simp [T, hzU, hzf]
      · rw [show GplusCut z = Gplus z by simp [GplusCut, hzU], hzFormula hzU]
        simp [T, hzU, hzf]
    · simp [GplusCut, T, hzU]
  have hGHindMeas : AEStronglyMeasurable (T.indicator GH) (volume.restrict Q) :=
    hGHind.aestronglyMeasurable
  have hGplusMeas : AEStronglyMeasurable GplusCut (volume.restrict Q) :=
    hGHindMeas.congr hGplusEq.symm
  have hGplusL2 : MemLp GplusCut 2 (volume.restrict Q) :=
    hGHind.congr_norm hGplusMeas (hGplusEq.mono fun z hz => by rw [hz])
  have hFplusL2 : MemLp (fun z => max (f z) 0) 2 (volume.restrict Q) := by
    simpa using hfL2.pos_part
  have hGplusCutWeak : GKEK.HasWeakMomentumGradientSpacetimeOn U
      (fun z => max (f z) 0) GplusCut := by
    rcases hGplus with ⟨hopen, hmeas, hfLoc, hGLoc, hidentity⟩
    refine ⟨hopen, hmeas.congr hcutEq.symm, hfLoc, ?_, ?_⟩
    · intro K hK hKU
      have hEqK : GplusCut =ᵐ[volume.restrict K] Gplus :=
        ae_restrict_of_ae_restrict_of_subset hKU hcutEq
      exact (hGLoc K hK hKU).congr_norm
        ((hGLoc K hK hKU).aestronglyMeasurable.congr hEqK.symm)
        (hEqK.mono fun z hz => by rw [hz])
    · intro φ hφ hφU i
      have hEqInt : ∫ z in U, GplusCut z i * φ z ∂volume =
          ∫ z in U, Gplus z i * φ z ∂volume := by
        apply integral_congr_ae
        filter_upwards [hcutEq] with z hz
        rw [hz]
      rw [hidentity φ hφ hφU i, ← hEqInt]
  have hplusWeakCut : GKEK.WeakSubsolutionWithGradient U A B
      (fun z => max (S z) 0) (fun z => max (f z) 0) GplusCut := by
    refine ⟨hGplusCutWeak, ?_⟩
    intro φ hφ hφU hφnonneg
    have hineq := hplusWeak.2 φ hφ hφU hφnonneg
    have hEqD : ∫ z in U, inner ℝ (A z (GplusCut z)) (GKEK.gradP φ z) ∂volume =
        ∫ z in U, inner ℝ (A z (Gplus z)) (GKEK.gradP φ z) ∂volume := by
      apply integral_congr_ae
      filter_upwards [hcutEq] with z hz
      rw [hz]
    have hEqR : ∫ z in U,
        (inner ℝ (B z) (GplusCut z) + max (S z) 0) * φ z ∂volume =
        ∫ z in U,
          (inner ℝ (B z) (Gplus z) + max (S z) 0) * φ z ∂volume := by
      apply integral_congr_ae
      filter_upwards [hcutEq] with z hz
      rw [hz]
    rw [hEqD, hEqR]
    exact hineq
  exact ⟨GplusCut, ⟨⟨GplusCut, ⟨hFplusL2, hGplusL2, hGplusCutWeak⟩⟩,
    hplusWeakCut⟩⟩

private theorem osc_coefficientClassPositivePart {d : ℕ} {lam Λ : ℝ}
    {A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d}
    {B : ℝ × GKEK.Phase d → GKEK.Pos d} {S : ℝ × GKEK.Phase d → ℝ}
    (hcoef : CoefficientClass lam Λ A B S) :
    CoefficientClass lam Λ A B (fun z => max (S z) 0) := by
  rcases hcoef with ⟨hlam, hlamΛ, hA, hB, hS, hcoeff, hSBound⟩
  have hSmeas : Measurable (fun z => max (S z) 0) := hS.max measurable_const
  have hSMem : MemLp S ⊤ volume := by
    simpa [GKEK.EssentiallyBoundedOn] using hSBound
  have hSplusMem : MemLp (fun z => max (S z) 0) ⊤ volume := by
    simpa using hSMem.pos_part
  refine ⟨hlam, hlamΛ, hA, hB, hSmeas, hcoeff, ?_⟩
  change MemLp (fun z => max (S z) 0) ⊤ (volume.restrict Set.univ)
  simpa using hSplusMem

private theorem osc_coefficientClassNeg {d : ℕ} {lam Λ : ℝ}
    {A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d}
    {B : ℝ × GKEK.Phase d → GKEK.Pos d} {S : ℝ × GKEK.Phase d → ℝ}
    (hcoef : CoefficientClass lam Λ A B S) :
    CoefficientClass lam Λ A B (fun z => -S z) := by
  rcases hcoef with ⟨hlam, hlamΛ, hA, hB, hS, hcoeff, hSBound⟩
  have hSmeas : Measurable (fun z => -S z) := hS.neg
  have hSMem : MemLp S ⊤ volume := by
    simpa [GKEK.EssentiallyBoundedOn] using hSBound
  have hSnegMem : MemLp (fun z => -S z) ⊤ volume := by
    change MemLp (-S) ⊤ volume
    exact hSMem.neg
  refine ⟨hlam, hlamΛ, hA, hB, hSmeas, hcoeff, ?_⟩
  change MemLp (fun z => -S z) ⊤ (volume.restrict Set.univ)
  simpa using hSnegMem

private theorem osc_openCylinderOpen {d : ℕ} (r : ℝ) (hr : 0 < r) :
    IsOpen (GKEK.kineticOpenCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0)) := by
  have htime₁ : IsOpen {z : ℝ × GKEK.Phase d | -r ^ 2 < z.1} :=
    isOpen_lt continuous_const continuous_fst
  have htime₂ : IsOpen {z : ℝ × GKEK.Phase d | z.1 < 0} :=
    isOpen_lt continuous_fst continuous_const
  have hq : Continuous fun z : ℝ × GKEK.Phase d => z.2.q := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.fst z.2)
    exact (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hp : Continuous fun z : ℝ × GKEK.Phase d => z.2.p := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.snd z.2)
    exact (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hqnorm : IsOpen {z : ℝ × GKEK.Phase d | ‖z.2.q‖ < r ^ 3} :=
    isOpen_lt (continuous_norm.comp hq) continuous_const
  have hpnorm : IsOpen {z : ℝ × GKEK.Phase d | ‖z.2.p‖ < r} :=
    isOpen_lt (continuous_norm.comp hp) continuous_const
  have hset : GKEK.kineticOpenCylinder (d := d) r hr
      (0, GKEK.Phase.mk 0 0) =
      {z : ℝ × GKEK.Phase d | -r ^ 2 < z.1} ∩
        ({z | z.1 < 0} ∩ ({z | ‖z.2.q‖ < r ^ 3} ∩ {z | ‖z.2.p‖ < r})) := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    change (0 - r ^ 2 < z.1 ∧ z.1 < 0 ∧
      ‖z.2.q - (GKEK.Phase.mk 0 0).q - (z.1 - 0) •
        (GKEK.Phase.mk 0 0).p‖ < r ^ 3 ∧
      ‖z.2.p - (GKEK.Phase.mk 0 0).p‖ < r) ↔
      (-r ^ 2 < z.1 ∧ (z.1 < 0 ∧ (‖z.2.q‖ < r ^ 3 ∧ ‖z.2.p‖ < r)))
    simp only [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
      WithLp.ofLp_toLp, sub_zero, smul_zero, zero_sub]
  rw [hset]
  exact htime₁.inter (htime₂.inter (hqnorm.inter hpnorm))

private theorem osc_halfCylinderVolumePos {d : ℕ} :
    0 < volume (GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num)
      (0, GKEK.Phase.mk 0 0)) := by
  let U := GKEK.kineticOpenCylinder (d := d) (1 / 2) (by norm_num)
    (0, GKEK.Phase.mk 0 0)
  let Q := GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num)
    (0, GKEK.Phase.mk 0 0)
  have hUopen : IsOpen U := by
    change IsOpen (GKEK.kineticOpenCylinder (d := d) (1 / 2) (by norm_num)
      (0, GKEK.Phase.mk 0 0))
    exact osc_openCylinderOpen (d := d) (1 / 2) (by norm_num)
  have hpoint : ((-(1 / 8 : ℝ)), GKEK.Phase.mk 0 0) ∈ U := by
    dsimp only [U]
    change (0 - (1 / 2 : ℝ) ^ 2 < -(1 / 8 : ℝ) ∧ -(1 / 8 : ℝ) < 0 ∧
      ‖(GKEK.Phase.mk 0 0).q - (GKEK.Phase.mk 0 0).q -
          ((-(1 / 8 : ℝ)) - 0) • (GKEK.Phase.mk 0 0).p‖ <
        (1 / 2 : ℝ) ^ 3 ∧
      ‖(GKEK.Phase.mk 0 0).p - (GKEK.Phase.mk 0 0).p‖ < (1 / 2 : ℝ))
    simp only [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
      WithLp.ofLp_toLp, sub_zero, smul_zero]
    norm_num
  have hsub : U ⊆ Q := by
    intro z hz
    dsimp only [U] at hz
    dsimp only [Q]
    change (0 - (1 / 2 : ℝ) ^ 2 < z.1 ∧ z.1 < 0 ∧
      ‖z.2.q - (GKEK.Phase.mk 0 0).q - (z.1 - 0) •
        (GKEK.Phase.mk 0 0).p‖ < (1 / 2 : ℝ) ^ 3 ∧
      ‖z.2.p - (GKEK.Phase.mk 0 0).p‖ < 1 / 2) at hz
    change (0 - (1 / 2 : ℝ) ^ 2 < z.1 ∧ z.1 ≤ 0 ∧
      ‖z.2.q - (GKEK.Phase.mk 0 0).q - (z.1 - 0) •
        (GKEK.Phase.mk 0 0).p‖ < (1 / 2 : ℝ) ^ 3 ∧
      ‖z.2.p - (GKEK.Phase.mk 0 0).p‖ < 1 / 2)
    rcases hz with ⟨ht₁, ht₂, hq, hp⟩
    exact ⟨ht₁, le_of_lt ht₂, hq, hp⟩
  exact lt_of_lt_of_le (hUopen.measure_pos volume ⟨_, hpoint⟩) (measure_mono hsub)

private theorem osc_cylinderMono {d : ℕ} {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hrr : r ≤ R) :
    GKEK.kineticCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0) ⊆
      GKEK.kineticCylinder R hR (0, GKEK.Phase.mk 0 0) := by
  intro z hz
  simp only [GKEK.kineticCylinder, Set.mem_ofPred_eq] at hz ⊢
  rcases hz with ⟨ht, htop, hq, hp⟩
  refine ⟨?_, htop, ?_, ?_⟩
  · have hr2 : r ^ 2 ≤ R ^ 2 := by gcongr
    nlinarith
  · have hr3 : r ^ 3 ≤ R ^ 3 := by gcongr
    exact hq.trans_le hr3
  · exact hp.trans_le hrr

private theorem osc_centeredCylinderRadiusEq {d : ℕ} {r s : ℝ} (hrs : r = s)
    (hr : 0 < r) (hs : 0 < s) :
    GKEK.kineticCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0) =
      GKEK.kineticCylinder s hs (0, GKEK.Phase.mk 0 0) := by
  subst s
  rfl

private theorem osc_pastCylinderRadiusEq {d : ℕ} {r s : ℝ} (hrs : r = s)
    (hr : 0 < r) (hs : 0 < s) :
    GKEK.kineticCylinder (d := d) r hr (-2 * r ^ 2, GKEK.Phase.mk 0 0) =
      GKEK.kineticCylinder s hs (-2 * s ^ 2, GKEK.Phase.mk 0 0) := by
  subst s
  rfl

private theorem osc_localAbsBound {d : ℕ} (hd : 0 < d) (lam Λ : ℝ)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (S f : ℝ × GKEK.Phase d → ℝ)
    (hcoef : CoefficientClass lam Λ A B S)
    (hsol : GKEK.IsWeakSolution
      (GKEK.kineticOpenCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0)) A B S f)
    (hH : GKEK.IsKineticCylinderH 1 (by norm_num) (0, GKEK.Phase.mk 0 0) f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num)
        (0, GKEK.Phase.mk 0 0)), |f z| ≤ M := by
  let U : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticOpenCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0)
  let Qhalf : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num)
      (0, GKEK.Phase.mk 0 0)
  let Qthree : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) ((1 / 2 + 1) / 2) (by norm_num)
      (0, GKEK.Phase.mk 0 0)
  rcases hsol with ⟨hsub, hsuper⟩
  rcases hH with ⟨G, hfL2, hGL2, hgrad⟩
  have hHrebuild : GKEK.IsKineticCylinderH 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0) f := ⟨G, hfL2, hGL2, hgrad⟩
  have hspace : f ∈ GKEK.HSpace U := ⟨G, hgrad⟩
  have hUopen : IsOpen U := by
    change IsOpen (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0))
    exact osc_openCylinderOpen (d := d) 1 (by norm_num)
  have hnegSub : GKEK.IsWeakSubsolution U A B (fun z => -S z) (fun z => -f z) :=
    ((weakClasses U hUopen lam Λ A B S hcoef).2.1 f hspace).mp hsuper
  have hcoefPlus := osc_coefficientClassPositivePart hcoef
  have hplusPair := osc_positivePartCylinderH lam Λ 1 (by norm_num) A B S f
    hcoef hHrebuild hsub
  rcases hplusPair with ⟨Gplus, hHplus, hWplus⟩
  have hsubPlus : GKEK.IsWeakSubsolution U A B (fun z => max (S z) 0)
      (fun z => max (f z) 0) := ⟨Gplus, hWplus⟩
  have hcoefNeg := osc_coefficientClassNeg hcoef
  have hHneg : GKEK.IsKineticCylinderH 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0) (fun z => -f z) := by
    have hHneg' := osc_affineCylinderH f hHrebuild (-1) 0
    have hnegFun : (fun z => (-1 : ℝ) * (f z + 0)) = fun z => -f z := by
      funext z
      ring
    rw [← hnegFun]
    exact hHneg'
  have hcoefNegPlus := osc_coefficientClassPositivePart hcoefNeg
  have hnegPlusPair := osc_positivePartCylinderH lam Λ 1 (by norm_num) A B
    (fun z => -S z) (fun z => -f z) hcoefNeg hHneg hnegSub
  rcases hnegPlusPair with ⟨Gneg, hHnegPlus, hWnegPlus⟩
  have hsubNegPlus : GKEK.IsWeakSubsolution U A B
      (fun z => max (-S z) 0) (fun z => max (-f z) 0) := ⟨Gneg, hWnegPlus⟩
  obtain ⟨_, _, hLocalBound⟩ :=
    GKEK.Internal.Regularity.smallExponentLocalBound (d := d) hd lam Λ
      1 (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hplusBound := hLocalBound A B (fun z => max (S z) 0)
    (fun z => max (f z) 0) hcoefPlus hHplus hsubPlus
    (Filter.Eventually.of_forall fun _ => le_max_right _ _)
  have hnegBound := hLocalBound A B (fun z => max (-S z) 0)
    (fun z => max (-f z) 0) hcoefNegPlus hHnegPlus hsubNegPlus
    (Filter.Eventually.of_forall fun _ => le_max_right _ _)
  rcases hplusBound with ⟨⟨Mplus, hMplus, hplusBig⟩, _⟩
  rcases hnegBound with ⟨⟨Mneg, hMneg, hnegBig⟩, _⟩
  have hthreeHalf : Qhalf ⊆ Qthree :=
    osc_cylinderMono (by norm_num) (by norm_num) (by norm_num)
  have hplusHalf : ∀ᵐ z ∂volume.restrict Qhalf, max (f z) 0 ≤ Mplus := by
    exact ae_restrict_of_ae_restrict_of_subset hthreeHalf hplusBig
  have hnegHalf : ∀ᵐ z ∂volume.restrict Qhalf, max (-f z) 0 ≤ Mneg := by
    exact ae_restrict_of_ae_restrict_of_subset hthreeHalf hnegBig
  refine ⟨max Mplus Mneg, le_max_iff.mpr (Or.inl hMplus), ?_⟩
  filter_upwards [hplusHalf, hnegHalf] with z hzplus hzneg
  have hup : f z ≤ max Mplus Mneg :=
    (le_trans (le_max_left (f z) 0) hzplus).trans (le_max_left _ _)
  have hlow : -(max Mplus Mneg) ≤ f z := by
    have hnegBound' : -f z ≤ Mneg := le_trans (le_max_left (-f z) 0) hzneg
    have : -f z ≤ max Mplus Mneg := hnegBound'.trans (le_max_right _ _)
    linarith
  exact abs_le.mpr ⟨hlow, hup⟩

private theorem osc_cylinderVolumePos {d : ℕ} (r : ℝ) (hr : 0 < r) :
    0 < volume (GKEK.kineticCylinder (d := d) r hr
      (0, GKEK.Phase.mk 0 0)) := by
  let U := GKEK.kineticOpenCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0)
  let Q := GKEK.kineticCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0)
  have hUopen : IsOpen U := by
    change IsOpen (GKEK.kineticOpenCylinder (d := d) r hr
      (0, GKEK.Phase.mk 0 0))
    exact osc_openCylinderOpen (d := d) r hr
  have hpoint : (-(r ^ 2 / 2), GKEK.Phase.mk 0 0) ∈ U := by
    dsimp only [U]
    change (0 - r ^ 2 < -(r ^ 2 / 2) ∧ -(r ^ 2 / 2) < 0 ∧
      ‖(GKEK.Phase.mk 0 0).q - (GKEK.Phase.mk 0 0).q -
          (-(r ^ 2 / 2) - 0) • (GKEK.Phase.mk 0 0).p‖ <
        r ^ 3 ∧ ‖(GKEK.Phase.mk 0 0).p - (GKEK.Phase.mk 0 0).p‖ < r)
    simp only [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
      WithLp.ofLp_toLp, sub_zero, smul_zero]
    constructor
    · nlinarith [sq_pos_of_pos hr]
    constructor
    · nlinarith [sq_pos_of_pos hr]
    · constructor
      · simpa using pow_pos hr 3
      · simpa using hr
  have hsub : U ⊆ Q := by
    intro z hz
    dsimp only [U] at hz
    dsimp only [Q]
    change (0 - r ^ 2 < z.1 ∧ z.1 < 0 ∧
      ‖z.2.q - (GKEK.Phase.mk 0 0).q - (z.1 - 0) •
        (GKEK.Phase.mk 0 0).p‖ < r ^ 3 ∧
      ‖z.2.p - (GKEK.Phase.mk 0 0).p‖ < r) at hz
    change (0 - r ^ 2 < z.1 ∧ z.1 ≤ 0 ∧
      ‖z.2.q - (GKEK.Phase.mk 0 0).q - (z.1 - 0) •
        (GKEK.Phase.mk 0 0).p‖ < r ^ 3 ∧
      ‖z.2.p - (GKEK.Phase.mk 0 0).p‖ < r)
    rcases hz with ⟨ht₁, ht₂, hq, hp⟩
    exact ⟨ht₁, le_of_lt ht₂, hq, hp⟩
  exact lt_of_lt_of_le (hUopen.measure_pos volume ⟨_, hpoint⟩) (measure_mono hsub)

private theorem osc_aeOscBound {d : ℕ}
    (Q : Set (ℝ × GKEK.Phase d)) (hQpos : 0 < volume Q)
    (f : ℝ × GKEK.Phase d → ℝ) (a b : ℝ)
    (hlower : ∀ᵐ z ∂volume.restrict Q, a ≤ f z)
    (hupper : ∀ᵐ z ∂volume.restrict Q, f z ≤ b) :
    sInf {c : ℝ | ∀ᵐ z ∂volume.restrict Q, f z ≤ c} -
      sSup {c : ℝ | ∀ᵐ z ∂volume.restrict Q, c ≤ f z} ≤ b - a := by
  let Upper : Set ℝ := {c | ∀ᵐ z ∂volume.restrict Q, f z ≤ c}
  let Lower : Set ℝ := {c | ∀ᵐ z ∂volume.restrict Q, c ≤ f z}
  have ha : a ∈ Lower := hlower
  have hb : b ∈ Upper := hupper
  have hsep : ∀ c ∈ Upper, ∀ e ∈ Lower, e ≤ c := by
    intro c hc e he
    by_contra hce
    have hstrict : c < e := lt_of_not_ge hce
    have hfalse : ∀ᵐ z ∂volume.restrict Q, False := by
      filter_upwards [hc, he] with z hcz hez
      exact (not_lt_of_ge (le_trans hez hcz)) hstrict
    have hzero : volume Q = 0 := by
      have hzero' : (volume.restrict Q) Set.univ = 0 := by
        simpa only [ae_iff, not_false_eq_true, ofPred_true] using hfalse
      simpa using hzero'
    exact (ne_of_gt hQpos) hzero
  have hUpperBdd : BddBelow Upper := ⟨a, fun c hc => hsep c hc a ha⟩
  have hLowerBdd : BddAbove Lower := ⟨b, fun e he => hsep b hb e he⟩
  have hUpperNe : Upper.Nonempty := ⟨b, hb⟩
  have hLowerNe : Lower.Nonempty := ⟨a, ha⟩
  have hu : sInf Upper ≤ b := csInf_le hUpperBdd hb
  have hl : a ≤ sSup Lower := le_csSup hLowerBdd ha
  linarith

private theorem osc_affineIntervalBound {d : ℕ}
    (Q : Set (ℝ × GKEK.Phase d)) (hQpos : 0 < volume Q)
    (f F : ℝ × GKEK.Phase d → ℝ)
    (center scale Aosc μ q lowerN upperN : ℝ)
    (hAosc : 0 < Aosc) (hscalePos : 0 < scale)
    (hscale : scale = 2 / Aosc) (hq : q = 1 - μ / 2)
    (hgap : upperN - lowerN = 2 - μ)
    (hF : ∀ z, F z = scale * (f z - center))
    (hFbounds : ∀ᵐ z ∂volume.restrict Q, lowerN ≤ F z ∧ F z ≤ upperN) :
    sInf {c : ℝ | ∀ᵐ z ∂volume.restrict Q, f z ≤ c} -
      sSup {c : ℝ | ∀ᵐ z ∂volume.restrict Q, c ≤ f z} ≤ q * Aosc := by
  have hlower : ∀ᵐ z ∂volume.restrict Q, center + lowerN / scale ≤ f z := by
    filter_upwards [hFbounds] with z hz
    have hmul : lowerN ≤ (f z - center) * scale := by
      calc
        lowerN ≤ F z := hz.1
        _ = (f z - center) * scale := by rw [hF z]; ring
    have hquot : lowerN / scale ≤ f z - center :=
      (div_le_iff₀ hscalePos).2 hmul
    linarith
  have hupper : ∀ᵐ z ∂volume.restrict Q, f z ≤ center + upperN / scale := by
    filter_upwards [hFbounds] with z hz
    have hmul : (f z - center) * scale ≤ upperN := by
      calc
        (f z - center) * scale = F z := by rw [hF z]; ring
        _ ≤ upperN := hz.2
    have hquot : f z - center ≤ upperN / scale :=
      (le_div_iff₀ hscalePos).2 hmul
    linarith
  have hwidth : (center + upperN / scale) - (center + lowerN / scale) = q * Aosc := by
    calc
      (center + upperN / scale) - (center + lowerN / scale) =
          (upperN - lowerN) / scale := by ring
      _ = (2 - μ) / (2 / Aosc) := by rw [hgap, hscale]
      _ = q * Aosc := by
        rw [hq]
        field_simp [ne_of_gt hAosc]
  calc
    sInf {c : ℝ | ∀ᵐ z ∂volume.restrict Q, f z ≤ c} -
        sSup {c : ℝ | ∀ᵐ z ∂volume.restrict Q, c ≤ f z} ≤
        (center + upperN / scale) - (center + lowerN / scale) :=
      osc_aeOscBound Q hQpos f _ _ hlower hupper
    _ = q * Aosc := hwidth

set_option maxHeartbeats 400000 in
-- The affine weak-equation transforms and nested measure estimates exceed the default budget.
set_option linter.style.longLine false in
/-- The oscillation decay for weak solutions. -/
theorem decreaseOfOscillation {d : ℕ} (hd : 0 < d) (lam Λ : ℝ) : let hD := GKEK.Internal.Regularity.measureToPointwiseTheorem (d := d) hd lam Λ; let hDspec := Classical.choose_spec hD; let hDδ := hDspec.2 (1 / 2) (by norm_num) (by norm_num); let μ : ℝ := Classical.choose hDδ; let K : ℝ := 4 / μ; let q : ℝ := 1 - μ / 2; 0 < μ ∧ μ < 1 ∧ K = 4 / μ ∧ q = 1 - μ / 2 ∧ (∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d) (B : ℝ × GKEK.Phase d → GKEK.Pos d) (h : ℝ × GKEK.Phase d → ℝ), GKEK.Internal.Regularity.CoefficientClass lam Λ A B (fun _ => 0) → GKEK.IsWeakSubsolution (GKEK.kineticOpenCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0)) A B (fun _ => 0) h → GKEK.IsKineticCylinderH 1 (by norm_num) (0, GKEK.Phase.mk 0 0) h → (∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num) (0, GKEK.Phase.mk 0 0)), h z ≤ 1) → ENNReal.ofReal (1 / 2 : ℝ) * volume (GKEK.kineticCylinder (d := d) (1 / 40) (by norm_num) (-2 * (1 / 40 : ℝ) ^ 2, GKEK.Phase.mk 0 0)) ≤ volume ({z | h z ≤ 0} ∩ GKEK.kineticCylinder (d := d) (1 / 40) (by norm_num) (-2 * (1 / 40 : ℝ) ^ 2, GKEK.Phase.mk 0 0)) → ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (d := d) (1 / 80) (by norm_num) (0, GKEK.Phase.mk 0 0)), h z ≤ 1 - μ) ∧ ∀ (Acoef : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d) (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ), GKEK.Internal.Regularity.CoefficientClass lam Λ Acoef B S → GKEK.IsWeakSolution (GKEK.kineticOpenCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0)) Acoef B S f → GKEK.IsKineticCylinderH 1 (by norm_num) (0, GKEK.Phase.mk 0 0) f → ∃ M₁ : ℝ, 0 ≤ M₁ ∧ (∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num) (0, GKEK.Phase.mk 0 0)), |f z| ≤ M₁) ∧ (∃ a₁ b₁ : ℝ, (∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num) (0, GKEK.Phase.mk 0 0)), a₁ ≤ f z ∧ f z ≤ b₁) ∧ ∃ a₂ b₂ : ℝ, ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (d := d) (1 / 80) (by norm_num) (0, GKEK.Phase.mk 0 0)), a₂ ≤ f z ∧ f z ≤ b₂) ∧ sInf {a : ℝ | ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num) (0, GKEK.Phase.mk 0 0)), f z ≤ a} - sSup {a : ℝ | ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num) (0, GKEK.Phase.mk 0 0)), a ≤ f z} ∈ Set.Icc 0 (2 * M₁) ∧ ∀ Aosc : ℝ, 0 < Aosc → max (sInf {a : ℝ | ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num) (0, GKEK.Phase.mk 0 0)), f z ≤ a} - sSup {a : ℝ | ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num) (0, GKEK.Phase.mk 0 0)), a ≤ f z}) (K * (eLpNorm S ⊤ (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0)))).toReal) ≤ Aosc → sInf {a : ℝ | ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (d := d) (1 / 80) (by norm_num) (0, GKEK.Phase.mk 0 0)), f z ≤ a} - sSup {a : ℝ | ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (d := d) (1 / 80) (by norm_num) (0, GKEK.Phase.mk 0 0)), a ≤ f z} ≤ q * Aosc := by
  classical
  let hD := GKEK.Internal.Regularity.measureToPointwiseTheorem (d := d) hd lam Λ
  let hDspec := Classical.choose_spec hD
  let hDδ := hDspec.2 (1 / 2) (by norm_num) (by norm_num)
  let μ : ℝ := Classical.choose hDδ
  let K : ℝ := 4 / μ
  let q : ℝ := 1 - μ / 2
  have hDδspec := Classical.choose_spec hDδ
  have hμpos : 0 < μ := hDδspec.1
  have hμlt : μ < 1 := hDδspec.2.1
  have hDgeneric := hDδspec.2.2.2.1
  refine ⟨hμpos, hμlt, rfl, rfl, ?_, ?_⟩
  · intro A B h hcoef hsub hH hupper hdensity
    have hsource' :
        (eLpNorm (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) ⊤
          (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
            (0, GKEK.Phase.mk 0 0)))).toReal ≤ Classical.choose hDδ := by
      calc
        _ = 0 := by simp
        _ ≤ μ := hμpos.le
    have hsource :
        (eLpNorm (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) ⊤
          (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
            (0, GKEK.Phase.mk 0 0)))).toReal ≤ μ := hsource'
    have hradius : Real.sqrt ((1 / 2 : ℝ) / 800) = 1 / 40 := by norm_num
    have hdensityRadius :
        ENNReal.ofReal (1 / 2 : ℝ) *
          volume (GKEK.kineticCylinder (d := d) (Real.sqrt ((1 / 2 : ℝ) / 800))
            (by positivity) (-2 * Real.sqrt ((1 / 2 : ℝ) / 800) ^ 2,
              GKEK.Phase.mk 0 0)) ≤
        volume ({z | h z ≤ 0} ∩
          GKEK.kineticCylinder (d := d) (Real.sqrt ((1 / 2 : ℝ) / 800))
            (by positivity) (-2 * Real.sqrt ((1 / 2 : ℝ) / 800) ^ 2,
              GKEK.Phase.mk 0 0)) := by
      rw [osc_pastCylinderRadiusEq (d := d) hradius (by positivity) (by norm_num)]
      exact hdensity
    have hdec := hDgeneric A B (fun _ => (0 : ℝ)) h hcoef hsub hH
      hupper hsource' hdensityRadius
    have hsmallRadius : Real.sqrt ((1 / 2 : ℝ) / 800) / 2 = 1 / 80 := by
      rw [hradius]
      norm_num
    have hsmallSet := osc_centeredCylinderRadiusEq (d := d) hsmallRadius
      (by positivity) (by norm_num)
    rw [← hsmallSet]
    exact hdec
  · intro Acoef B S f hcoef hsol hH
    rcases osc_localAbsBound hd lam Λ Acoef B S f hcoef hsol hH with
      ⟨M, hM, hbound⟩
    let Qhalf : Set (ℝ × GKEK.Phase d) :=
      GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num)
        (0, GKEK.Phase.mk 0 0)
    let Qsmall : Set (ℝ × GKEK.Phase d) :=
      GKEK.kineticCylinder (d := d) (1 / 80) (by norm_num)
        (0, GKEK.Phase.mk 0 0)
    have hsmallHalf : Qsmall ⊆ Qhalf :=
      osc_cylinderMono (by norm_num) (by norm_num) (by norm_num)
    have hsmallBound : ∀ᵐ z ∂volume.restrict Qsmall, |f z| ≤ M :=
      ae_restrict_of_ae_restrict_of_subset hsmallHalf hbound
    refine ⟨M, hM, hbound, ?_⟩
    constructor
    · refine ⟨-M, M, ?_⟩
      constructor
      · filter_upwards [hbound] with z hz
        have h := abs_le.mp hz
        exact ⟨h.1, h.2⟩
      · refine ⟨-M, M, ?_⟩
        filter_upwards [hsmallBound] with z hz
        have h := abs_le.mp hz
        exact ⟨h.1, h.2⟩
    · constructor
      · let Upper : Set ℝ := {a | ∀ᵐ z ∂volume.restrict Qhalf, f z ≤ a}
        let Lower : Set ℝ := {a | ∀ᵐ z ∂volume.restrict Qhalf, a ≤ f z}
        let u : ℝ := sInf Upper
        let l : ℝ := sSup Lower
        have hUpperM : M ∈ Upper := by
          filter_upwards [hbound] with z hz
          exact (abs_le.mp hz).2
        have hLowerNegM : -M ∈ Lower := by
          filter_upwards [hbound] with z hz
          exact (abs_le.mp hz).1
        have hsep : ∀ a ∈ Upper, ∀ b ∈ Lower, b ≤ a := by
          intro a ha b hb
          by_contra hba
          have hab : a < b := lt_of_not_ge hba
          have hfalse : ∀ᵐ z ∂volume.restrict Qhalf, False := by
            filter_upwards [ha, hb] with z hfa hfb
            exact (not_lt_of_ge (le_trans hfb hfa)) hab
          have hzero' : (volume.restrict Qhalf) Set.univ = 0 := by
            simpa only [ae_iff, not_false_eq_true, ofPred_true] using hfalse
          have hzero : volume Qhalf = 0 := by
            rw [Measure.restrict_apply_univ] at hzero'
            exact hzero'
          exact (ne_of_gt (osc_halfCylinderVolumePos (d := d))) hzero
        have hUpperNonempty : Upper.Nonempty := ⟨M, hUpperM⟩
        have hLowerNonempty : Lower.Nonempty := ⟨-M, hLowerNegM⟩
        have hUpperBdd : BddBelow Upper :=
          ⟨-M, fun a ha => hsep a ha (-M) hLowerNegM⟩
        have hLowerBdd : BddAbove Lower :=
          ⟨M, fun b hb => hsep M hUpperM b hb⟩
        have hlowerUpper : l ≤ u := by
          apply le_csInf hUpperNonempty
          intro a ha
          exact csSup_le hLowerNonempty (fun b hb => hsep a ha b hb)
        have hu : u ≤ M := csInf_le hUpperBdd hUpperM
        have hl : -M ≤ l := le_csSup hLowerBdd hLowerNegM
        have hoscNonneg : 0 ≤ u - l := sub_nonneg.mpr hlowerUpper
        have hoscUpper : u - l ≤ 2 * M := by linarith
        change u - l ∈ Set.Icc 0 (2 * M)
        exact ⟨hoscNonneg, hoscUpper⟩
      · intro Aosc hAosc hAoscMax
        let Upper : Set ℝ := {a | ∀ᵐ z ∂volume.restrict Qhalf, f z ≤ a}
        let Lower : Set ℝ := {a | ∀ᵐ z ∂volume.restrict Qhalf, a ≤ f z}
        let u : ℝ := sInf Upper
        let l : ℝ := sSup Lower
        let ν : Measure (ℝ × GKEK.Phase d) := volume.restrict Qhalf
        have hUpperM : ∀ᵐ z ∂ν, f z ≤ M := by
          filter_upwards [hbound] with z hz
          exact (abs_le.mp hz).2
        have hLowerNegM : ∀ᵐ z ∂ν, -M ≤ f z := by
          filter_upwards [hbound] with z hz
          exact (abs_le.mp hz).1
        have hUpperBdd : Filter.IsBoundedUnder (· ≤ ·) (ae ν) f := ⟨M, hUpperM⟩
        have hLowerBdd : Filter.IsBoundedUnder (· ≥ ·) (ae ν) f := ⟨-M, hLowerNegM⟩
        have huEq : u = essSup f ν := by
          dsimp [u, Upper, ν]
          simp [essSup_eq_sInf, ae_iff, not_le]
        have hlEq : l = essInf f ν := by
          dsimp [l, Lower, ν]
          simp [essInf_eq_sSup, ae_iff, not_le]
        have hupperEss : ∀ᵐ z ∂ν, f z ≤ u := by
          simpa only [← huEq] using ae_le_essSup hUpperBdd
        have hlowerEss : ∀ᵐ z ∂ν, l ≤ f z := by
          simpa only [← hlEq] using ae_essInf_le hLowerBdd
        have hoscA : u - l ≤ Aosc := by
          have h : u - l ≤ Aosc := le_trans (le_max_left (u - l) (K *
            (eLpNorm S ⊤ (volume.restrict
              (GKEK.kineticCylinder (d := d) 1 (by norm_num)
                (0, GKEK.Phase.mk 0 0)))).toReal)) hAoscMax
          exact h
        let scale : ℝ := 2 / Aosc
        let center : ℝ := (u + l) / 2
        let F : ℝ × GKEK.Phase d → ℝ := fun z => scale * (f z - center)
        have hscalePos : 0 < scale := by dsimp [scale]; positivity
        have hFbounds : ∀ᵐ z ∂ν, -1 ≤ F z ∧ F z ≤ 1 := by
          filter_upwards [hlowerEss, hupperEss] with z hlow hup
          constructor
          · have hnum : -Aosc ≤ 2 * (f z - center) := by
              dsimp [center]
              linarith
            have hquot : (-1 : ℝ) ≤ (2 * (f z - center)) / Aosc :=
              (le_div_iff₀ hAosc).2 (by nlinarith [hnum])
            simpa [F, scale, div_mul_eq_mul_div] using hquot
          · have hnum : 2 * (f z - center) ≤ Aosc := by
              dsimp [center]
              linarith
            have hquot : (2 * (f z - center)) / Aosc ≤ (1 : ℝ) :=
              (div_le_iff₀ hAosc).2 (by simpa using hnum)
            simpa [F, scale, div_mul_eq_mul_div] using hquot
        have hsourceA : K *
            (eLpNorm S ⊤ (volume.restrict
              (GKEK.kineticCylinder (d := d) 1 (by norm_num)
                (0, GKEK.Phase.mk 0 0)))).toReal ≤ Aosc :=
          (le_max_right _ _).trans hAoscMax
        let sourceNorm : ℝ := (eLpNorm S ⊤ (volume.restrict
          (GKEK.kineticCylinder (d := d) 1 (by norm_num)
            (0, GKEK.Phase.mk 0 0)))).toReal
        have hsourceK : (4 / μ) * sourceNorm ≤ Aosc := by
          simpa [K, sourceNorm] using hsourceA
        have hsourceK' : (4 * sourceNorm) / μ ≤ Aosc := by
          convert hsourceK using 1; ring
        have hsourceNumerator : 4 * sourceNorm ≤ Aosc * μ :=
          (div_le_iff₀ hμpos).mp hsourceK'
        have hsourceScaled : scale * sourceNorm ≤ μ := by
          have hnum : 2 * sourceNorm ≤ Aosc * μ := by nlinarith
          have hnum' : 2 * sourceNorm ≤ μ * Aosc := by nlinarith
          have hdiv : (2 * sourceNorm) / Aosc ≤ μ :=
            (div_le_iff₀ hAosc).2 hnum'
          calc
            scale * sourceNorm = (2 * sourceNorm) / Aosc := by
              dsimp [scale]
              ring
            _ ≤ μ := hdiv
        have hSglobal : MemLp S ⊤ volume := by
          rcases hcoef with ⟨_, _, _, _, _, _, hSbound⟩
          change MemLp S ⊤ (volume.restrict Set.univ) at hSbound
          simpa using hSbound
        have hSnegGlobal : MemLp (fun z => -S z) ⊤ volume := hSglobal.neg
        have hscaledNorm :
            (eLpNorm (fun z => scale * S z) ⊤ (volume.restrict
              (GKEK.kineticCylinder (d := d) 1 (by norm_num)
                (0, GKEK.Phase.mk 0 0)))).toReal ≤ μ := by
          have hfun : (fun z => scale * S z) = scale • S := by
            funext z
            simp [smul_eq_mul]
          rw [hfun, eLpNorm_const_smul, ENNReal.toReal_mul]
          have habs : |scale| = scale := abs_of_pos hscalePos
          simpa [habs, sourceNorm] using hsourceScaled
        have hscaledNegNorm :
            (eLpNorm (fun z => scale * (-S z)) ⊤ (volume.restrict
              (GKEK.kineticCylinder (d := d) 1 (by norm_num)
                (0, GKEK.Phase.mk 0 0)))).toReal ≤ μ := by
          have hfun : (fun z => scale * (-S z)) = fun z => -(scale * S z) := by
            funext z
            ring
          rw [hfun]
          have hneg : (fun z => -(scale * S z)) = (-1 : ℝ) • (fun z => scale * S z) := by
            funext z
            simp [smul_eq_mul]
          rw [hneg, eLpNorm_const_smul, ENNReal.toReal_mul]
          simpa using hscaledNorm
        let U : Set (ℝ × GKEK.Phase d) :=
          GKEK.kineticOpenCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0)
        rcases hsol with ⟨hsub, hsuper⟩
        rcases hH with ⟨G, hfL2, hGL2, hgrad⟩
        have hspace : f ∈ GKEK.HSpace U := ⟨G, hgrad⟩
        have hUopen : IsOpen U := by
          change IsOpen (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
            (0, GKEK.Phase.mk 0 0))
          exact osc_openCylinderOpen (d := d) 1 (by norm_num)
        have hsubNeg : GKEK.IsWeakSubsolution U Acoef B (fun z => -S z)
            (fun z => -f z) :=
          ((weakClasses U hUopen lam Λ Acoef B S hcoef).2.1 f hspace).mp hsuper
        have hcoefScaled : CoefficientClass lam Λ Acoef B (fun z => scale * S z) :=
          osc_coefficientClassScale hcoef
        have hcoefScaledNeg : CoefficientClass lam Λ Acoef B
            (fun z => scale * (-S z)) :=
          osc_coefficientClassScale (osc_coefficientClassNeg hcoef)
        have hsubF' := osc_affineWeakSubsolution U lam Λ Acoef B S f hcoef hsub
          hSglobal scale (-center) hscalePos
        have hsubF : GKEK.IsWeakSubsolution U Acoef B (fun z => scale * S z) F := by
          have hfun : (fun z => scale * (f z + -center)) = F := by
            funext z
            dsimp [F]
            ring
          rw [← hfun]
          exact hsubF'
        have hHrebuild : GKEK.IsKineticCylinderH 1 (by norm_num)
            (0, GKEK.Phase.mk 0 0) f := ⟨G, hfL2, hGL2, hgrad⟩
        have hHF' := osc_affineCylinderH f hHrebuild scale (-center)
        have hHF : GKEK.IsKineticCylinderH 1 (by norm_num)
            (0, GKEK.Phase.mk 0 0) F := by
          have hfun : (fun z => scale * (f z + -center)) = F := by
            funext z
            dsimp [F]
            ring
          rw [← hfun]
          exact hHF'
        let Fneg : ℝ × GKEK.Phase d → ℝ := fun z => -F z
        have hHneg := osc_affineCylinderH f hHrebuild (-1) 0
        have hHnegF : GKEK.IsKineticCylinderH 1 (by norm_num)
            (0, GKEK.Phase.mk 0 0) Fneg := by
          have hHofNeg : GKEK.IsKineticCylinderH 1 (by norm_num)
              (0, GKEK.Phase.mk 0 0) (fun z => -f z) := by
            have hnegFun : (fun z => (-1 : ℝ) * (f z + 0)) = fun z => -f z := by
              funext z
              ring
            rw [← hnegFun]
            exact hHneg
          have hHscaledNeg := osc_affineCylinderH (fun z => -f z) hHofNeg scale center
          have hfun : (fun z => scale * (-f z + center)) = Fneg := by
            funext z
            dsimp [Fneg, F]
            ring
          rw [← hfun]
          exact hHscaledNeg
        have hsubFneg' := osc_affineWeakSubsolution U lam Λ Acoef B
          (fun z => -S z) (fun z => -f z) (osc_coefficientClassNeg hcoef)
          hsubNeg hSnegGlobal scale center hscalePos
        have hsubFneg : GKEK.IsWeakSubsolution U Acoef B
            (fun z => scale * (-S z)) Fneg := by
          have hsourceFun : (fun z => scale * (-S z)) = fun z => -(scale * S z) := by
            funext z
            ring
          have hfun : (fun z => scale * (-f z + center)) = Fneg := by
            funext z
            dsimp [Fneg, F]
            ring
          rw [← hfun]
          exact hsubFneg'
        have hFupper : ∀ᵐ z ∂volume.restrict Qhalf, F z ≤ 1 := by
          filter_upwards [hFbounds] with z hz
          exact hz.2
        have hFnegUpper : ∀ᵐ z ∂volume.restrict Qhalf, Fneg z ≤ 1 := by
          filter_upwards [hFbounds] with z hz
          change -F z ≤ 1
          linarith [hz.1]
        let P : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder
          (d := d) (1 / 40) (by norm_num)
          (-2 * (1 / 40 : ℝ) ^ 2, GKEK.Phase.mk 0 0)
        let Eminus : Set (ℝ × GKEK.Phase d) := {z | F z ≤ 0} ∩ P
        let Eplus : Set (ℝ × GKEK.Phase d) := {z | 0 ≤ F z} ∩ P
        have hcover : P ⊆ Eminus ∪ Eplus := by
          intro z hz
          by_cases hFz : F z ≤ 0
          · exact Or.inl ⟨hFz, hz⟩
          · exact Or.inr ⟨le_of_not_ge hFz, hz⟩
        have hPsplit : volume P ≤ volume Eminus + volume Eplus := by
          calc
            volume P ≤ volume (Eminus ∪ Eplus) := measure_mono hcover
            _ ≤ volume Eminus + volume Eplus := measure_union_le _ _
        have hhalfOfLarge (E Fset : Set (ℝ × GKEK.Phase d))
            (hsmall : volume E ≤ volume Fset)
            (hcoverBound : volume P ≤ volume E + volume Fset) :
            ENNReal.ofReal (1 / 2 : ℝ) * volume P ≤ volume Fset := by
          have htwice : volume P ≤ 2 * volume Fset := by
            calc
              volume P ≤ volume E + volume Fset := hcoverBound
              _ ≤ volume Fset + volume Fset := add_le_add_left hsmall _
              _ = 2 * volume Fset := by ring
          calc
            ENNReal.ofReal (1 / 2 : ℝ) * volume P ≤
            ENNReal.ofReal (1 / 2 : ℝ) * (2 * volume Fset) := by gcongr
            _ = volume Fset := by
              rw [← mul_assoc]
              have hhalf : ENNReal.ofReal (1 / 2 : ℝ) * 2 = 1 := by
                rw [show (2 : ENNReal) = ENNReal.ofReal (2 : ℝ) by norm_num]
                rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
                norm_num
              rw [hhalf, one_mul]
        by_cases hminusLe : volume Eminus ≤ volume Eplus
        · have hDensityPlus : ENNReal.ofReal (1 / 2 : ℝ) * volume P ≤ volume Eplus :=
            hhalfOfLarge Eminus Eplus hminusLe hPsplit
          have hDensityForNeg : ENNReal.ofReal (1 / 2 : ℝ) * volume P ≤
              volume ({z | Fneg z ≤ 0} ∩ P) := by
            convert hDensityPlus using 1; simp [Eplus, Fneg]
          have hradius : Real.sqrt ((1 / 2 : ℝ) / 800) = 1 / 40 := by norm_num
          have hPastSet := osc_pastCylinderRadiusEq (d := d) hradius
            (by positivity) (by norm_num)
          have hDensityForNeg' : ENNReal.ofReal (1 / 2 : ℝ) *
              volume (GKEK.kineticCylinder (d := d)
                (Real.sqrt ((1 / 2 : ℝ) / 800)) (by positivity)
                (-2 * Real.sqrt ((1 / 2 : ℝ) / 800) ^ 2, GKEK.Phase.mk 0 0)) ≤
              volume ({z | Fneg z ≤ 0} ∩ GKEK.kineticCylinder (d := d)
                (Real.sqrt ((1 / 2 : ℝ) / 800)) (by positivity)
                (-2 * Real.sqrt ((1 / 2 : ℝ) / 800) ^ 2, GKEK.Phase.mk 0 0)) := by
            rw [hPastSet]
            exact hDensityForNeg
          have hdecNeg := hDgeneric Acoef B (fun z => scale * (-S z)) Fneg
            hcoefScaledNeg hsubFneg hHnegF hFnegUpper hscaledNegNorm hDensityForNeg'
          have hsmallRadius : Real.sqrt ((1 / 2 : ℝ) / 800) / 2 = 1 / 80 := by
            rw [hradius]
            norm_num
          have hsmallSet := osc_centeredCylinderRadiusEq (d := d) hsmallRadius
            (by positivity) (by norm_num)
          have hdecNegAtRadius : ∀ᵐ z ∂volume.restrict
              (GKEK.kineticCylinder (d := d)
                (Real.sqrt ((1 / 2 : ℝ) / 800) / 2) (by positivity)
                (0, GKEK.Phase.mk 0 0)), Fneg z ≤ 1 - μ := by
            exact hdecNeg
          have hdecNegSmall : ∀ᵐ z ∂volume.restrict Qsmall, Fneg z ≤ 1 - μ := by
            change ∀ᵐ z ∂volume.restrict
              (GKEK.kineticCylinder (d := d) (1 / 80) (by norm_num)
                (0, GKEK.Phase.mk 0 0)), Fneg z ≤ 1 - μ
            rw [← hsmallSet]
            exact hdecNegAtRadius
          have hFsmallBounds : ∀ᵐ z ∂volume.restrict Qsmall,
              -1 ≤ F z ∧ F z ≤ 1 :=
            ae_restrict_of_ae_restrict_of_subset hsmallHalf hFbounds
          have hFsmallInterval : ∀ᵐ z ∂volume.restrict Qsmall,
              -(1 - μ) ≤ F z ∧ F z ≤ 1 := by
            filter_upwards [hFsmallBounds, hdecNegSmall] with z hz hdec
            have hFneg : -(1 - μ) ≤ F z := by
              change -F z ≤ 1 - μ at hdec
              linarith
            exact ⟨hFneg, hz.2⟩
          have hoscSmall := osc_affineIntervalBound Qsmall
            (osc_cylinderVolumePos (d := d) (1 / 80) (by norm_num))
            f F center scale Aosc μ q (-(1 - μ)) 1 hAosc hscalePos
            (by rfl) (by rfl) (by ring) (by intro z; rfl) hFsmallInterval
          exact hoscSmall
        · have hplusLe : volume Eplus ≤ volume Eminus := le_of_not_ge hminusLe
          have hDensityMinus : ENNReal.ofReal (1 / 2 : ℝ) * volume P ≤ volume Eminus :=
            hhalfOfLarge Eplus Eminus hplusLe (by simpa [add_comm] using hPsplit)
          have hradius : Real.sqrt ((1 / 2 : ℝ) / 800) = 1 / 40 := by norm_num
          have hPastSet := osc_pastCylinderRadiusEq (d := d) hradius
            (by positivity) (by norm_num)
          have hDensityMinus' : ENNReal.ofReal (1 / 2 : ℝ) *
              volume (GKEK.kineticCylinder (d := d)
                (Real.sqrt ((1 / 2 : ℝ) / 800)) (by positivity)
                (-2 * Real.sqrt ((1 / 2 : ℝ) / 800) ^ 2, GKEK.Phase.mk 0 0)) ≤
              volume ({z | F z ≤ 0} ∩ GKEK.kineticCylinder (d := d)
                (Real.sqrt ((1 / 2 : ℝ) / 800)) (by positivity)
                (-2 * Real.sqrt ((1 / 2 : ℝ) / 800) ^ 2, GKEK.Phase.mk 0 0)) := by
            rw [hPastSet]
            exact hDensityMinus
          have hdecF := hDgeneric Acoef B (fun z => scale * S z) F
            hcoefScaled hsubF hHF hFupper hscaledNorm hDensityMinus'
          have hsmallRadius : Real.sqrt ((1 / 2 : ℝ) / 800) / 2 = 1 / 80 := by
            rw [hradius]
            norm_num
          have hsmallSet := osc_centeredCylinderRadiusEq (d := d) hsmallRadius
            (by positivity) (by norm_num)
          have hdecFAtRadius : ∀ᵐ z ∂volume.restrict
              (GKEK.kineticCylinder (d := d)
                (Real.sqrt ((1 / 2 : ℝ) / 800) / 2) (by positivity)
                (0, GKEK.Phase.mk 0 0)), F z ≤ 1 - μ := by
            exact hdecF
          have hdecFSmall : ∀ᵐ z ∂volume.restrict Qsmall, F z ≤ 1 - μ := by
            change ∀ᵐ z ∂volume.restrict
              (GKEK.kineticCylinder (d := d) (1 / 80) (by norm_num)
                (0, GKEK.Phase.mk 0 0)), F z ≤ 1 - μ
            rw [← hsmallSet]
            exact hdecFAtRadius
          have hFsmallBounds : ∀ᵐ z ∂volume.restrict Qsmall,
              -1 ≤ F z ∧ F z ≤ 1 :=
            ae_restrict_of_ae_restrict_of_subset hsmallHalf hFbounds
          have hFsmallInterval : ∀ᵐ z ∂volume.restrict Qsmall,
              -1 ≤ F z ∧ F z ≤ 1 - μ := by
            filter_upwards [hFsmallBounds, hdecFSmall] with z hz hdec
            exact ⟨hz.1, hdec⟩
          have hoscSmall := osc_affineIntervalBound Qsmall
            (osc_cylinderVolumePos (d := d) (1 / 80) (by norm_num))
            f F center scale Aosc μ q (-1) (1 - μ) hAosc hscalePos
            (by rfl) (by rfl) (by ring) (by intro z; rfl) hFsmallInterval
          exact hoscSmall

end GKEK.Internal.Regularity
