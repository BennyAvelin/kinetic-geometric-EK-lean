/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.WeakSolutions
public import GeometricKineticEK.Helper.Regularity.KrLemRenormSmoothConvexLimit.KineticTransportIntegralByPartsOn
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Affine changes of a local kinetic equation -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

set_option linter.style.haveILetI false

namespace GKEK.Internal.Wells

private instance instWellsPoissonCenteredAffineTimePhaseHaar {d : ℕ} :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × GKEK.Phase d)) := by
  rw [Measure.volume_eq_prod]
  exact Measure.prod.instIsAddHaarMeasure _ _

private def poissonCenteredAffineMomentumDirection {d : ℕ} (i : Fin d) :
    ℝ × GKEK.Phase d :=
  (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))

private theorem poissonCenteredAffineFDerivComp {E F G : Type*}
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

private def poissonCenteredAffinePInjection {d : ℕ} :
    GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm :
      GKEK.Pos d × GKEK.Pos d →L[ℝ] GKEK.Phase d).comp
    (ContinuousLinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))

private theorem poissonCenteredAffinePInjectionApply {d : ℕ} (p : GKEK.Pos d) :
    poissonCenteredAffinePInjection p = GKEK.Phase.mk 0 p := by
  simp [poissonCenteredAffinePInjection, GKEK.Phase.mk]

private theorem poissonCenteredAffinePInjectionAdd {d : ℕ}
    (q p : GKEK.Pos d) :
    poissonCenteredAffinePInjection p + GKEK.Phase.mk q 0 = GKEK.Phase.mk q p := by
  apply WithLp.ofLp_injective
  simp [poissonCenteredAffinePInjectionApply, GKEK.Phase.mk, WithLp.ofLp_add]

private theorem poissonCenteredAffinePartialEqFDeriv {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (i : Fin d) (z : ℝ × GKEK.Phase d) :
    GKEK.spacetimeMomentumPartial φ i z =
      fderiv ℝ φ z (poissonCenteredAffineMomentumDirection i) := by
  let pL : GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) :=
    (0 : GKEK.Pos d →L[ℝ] ℝ).prod poissonCenteredAffinePInjection
  let a : ℝ × GKEK.Phase d := (z.1, GKEK.Phase.mk z.2.q 0)
  have hmap (p : GKEK.Pos d) : pL p + a = (z.1, GKEK.Phase.mk z.2.q p) := by
    ext
    · simp [pL, a]
    · change poissonCenteredAffinePInjection p + GKEK.Phase.mk z.2.q 0 = _
      exact poissonCenteredAffinePInjectionAdd z.2.q p
  have hphase : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
    change WithLp.toLp 2 (WithLp.ofLp z.2) = z.2
    exact WithLp.toLp_ofLp 2 z.2
  have hpoint : pL z.2.p + a = z := by rw [hmap, hphase]
  have hφd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  let slice : GKEK.Pos d → ℝ := fun p => φ (z.1, GKEK.Phase.mk z.2.q p)
  have hslice : (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) =
      fun p => φ (pL p + a) := by
    funext p
    rw [hmap]
  have hcomp := poissonCenteredAffineFDerivComp φ pL a z.2.p
    (EuclideanSpace.single i 1) (by rw [hpoint]; exact hφd z)
  calc
    GKEK.spacetimeMomentumPartial φ i z =
        fderiv ℝ slice z.2.p (EuclideanSpace.single i 1) := rfl
    _ = fderiv ℝ (fun p : GKEK.Pos d => φ (pL p + a)) z.2.p
          (EuclideanSpace.single i 1) := by
      change fderiv ℝ (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p))
        z.2.p (EuclideanSpace.single i 1) = _
      rw [hslice]
    _ = fderiv ℝ φ z (poissonCenteredAffineMomentumDirection i) := by
      rw [hcomp, hpoint]
      simp [pL, poissonCenteredAffineMomentumDirection,
        poissonCenteredAffinePInjection, GKEK.Phase.mk]

private theorem poissonCenteredAffinePartialZero {d : ℕ}
    (b c : ℝ) (φ : ℝ × GKEK.Phase d → ℝ)
    (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) (i : Fin d) :
    ∫ z, (b + c * z.1) * GKEK.spacetimeMomentumPartial φ i z ∂volume = 0 := by
  have hparts := TauCeti.integral_bilinear_fderiv_right_eq_neg_left_of_hasCompactSupport
    (E := ℝ × GKEK.Phase d) (μ := (volume : Measure (ℝ × GKEK.Phase d)))
    (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := fun z : ℝ × GKEK.Phase d => b + c * z.1) (g := φ)
    (by
      intro z hz
      have hf : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => b + c * z.1) := by
        fun_prop
      exact hf.contDiffAt.of_le (by norm_num))
    (hφ.1.of_le (by norm_num)) hφ.2 (poissonCenteredAffineMomentumDirection i)
  have hzero (z : ℝ × GKEK.Phase d) :
      fderiv ℝ (fun z : ℝ × GKEK.Phase d => c * z.1) z
        (poissonCenteredAffineMomentumDirection i) = 0 := by
    have hf : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => c * z.1) := by
      fun_prop
    have hf1 : ContDiffAt ℝ (1 : ℕ∞ω)
        (fun z : ℝ × GKEK.Phase d => c * z.1) z :=
      hf.contDiffAt.of_le (show (1 : ℕ∞ω) ≤ ∞ by norm_num)
    have hdiff : DifferentiableAt ℝ (fun z : ℝ × GKEK.Phase d => c * z.1) z :=
      hf1.differentiableAt (by norm_num)
    rw [← hdiff.lineDeriv_eq_fderiv]
    change deriv (fun t : ℝ => c * (z + t • poissonCenteredAffineMomentumDirection i).1) 0 = 0
    have hpath :
        (fun t : ℝ => c * (z + t • poissonCenteredAffineMomentumDirection i).1) =
          fun _ => c * z.1 := by
      funext t
      simp [poissonCenteredAffineMomentumDirection]
    rw [hpath]
    simp
  calc
    (∫ z, (b + c * z.1) * GKEK.spacetimeMomentumPartial φ i z ∂volume) =
        ∫ z, (b + c * z.1) *
          fderiv ℝ φ z (poissonCenteredAffineMomentumDirection i) ∂volume := by
            apply integral_congr_ae
            filter_upwards with z
            rw [poissonCenteredAffinePartialEqFDeriv φ hφ.1 i z]
    _ = -∫ z, fderiv ℝ (fun z : ℝ × GKEK.Phase d => b + c * z.1) z
          (poissonCenteredAffineMomentumDirection i) * φ z ∂volume := hparts
    _ = 0 := by simp [hzero]

private theorem poissonCenteredAffinePartialZeroOn {d : ℕ}
    (O : Set (ℝ × GKEK.Phase d)) (b c : ℝ)
    (φ : ℝ × GKEK.Phase d → ℝ)
    (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (hφO : tsupport φ ⊆ O) (i : Fin d) :
    ∫ z in O, (b + c * z.1) * GKEK.spacetimeMomentumPartial φ i z ∂volume = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact poissonCenteredAffinePartialZero b c φ hφ i
  · intro z hz
    have hzφ : z ∉ tsupport φ := fun h => hz (hφO h)
    have hpartial : GKEK.spacetimeMomentumPartial φ i z = 0 := by
      rw [poissonCenteredAffinePartialEqFDeriv φ hφ.1 i z]
      rw [fderiv_of_notMem_tsupport ℝ hzφ]
      simp
    simp [hpartial]

private theorem poissonCenteredLocallyMemLpTimeAffine {d : ℕ}
    (O : Set (ℝ × GKEK.Phase d)) (b c : ℝ) :
    GKEK.LocallyMemLpOn volume O (fun z => b + c * z.1) := by
  have hcont : Continuous (fun z : ℝ × GKEK.Phase d => b + c * z.1) := by
    fun_prop
  intro K hK hKO
  have hKfinite : volume K < ⊤ := hK.measure_lt_top
  letI instWellsPoissonCenteredAffineCompactFinite : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hKfinite⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  apply MemLp.of_bound hcont.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  exact hC z hz

private theorem poissonCenteredLocallyMemLpMulCompactContinuous {d : ℕ}
    (O : Set (ℝ × GKEK.Phase d)) (u g : ℝ × GKEK.Phase d → ℝ)
    (hu : GKEK.LocallyMemLpOn volume O u) (hg : Continuous g)
    (hgc : HasCompactSupport g) (hgO : tsupport g ⊆ O) :
    IntegrableOn (fun z => u z * g z) O volume := by
  let K := tsupport g
  have huK : MemLp u 2 (volume.restrict K) := hu K hgc hgO
  letI instWellsPoissonCenteredAffineProductFinite : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hgc.measure_lt_top⟩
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
  exact ((integrableOn_iff_integrable_of_support_subset hsupport).mp hproductK).integrableOn

private theorem poissonCenteredLocallyIntegrableMulCompactContinuous {d : ℕ}
    (O : Set (ℝ × GKEK.Phase d)) (u g : ℝ × GKEK.Phase d → ℝ)
    (hu : LocallyIntegrableOn u O volume) (hg : Continuous g)
    (hgc : HasCompactSupport g) (hgO : tsupport g ⊆ O) :
    IntegrableOn (fun z => u z * g z) O volume := by
  let K := tsupport g
  have huK : IntegrableOn u K volume := hu.integrableOn_compact_subset hgO hgc
  have hproductK : IntegrableOn (fun z => u z * g z) K volume :=
    huK.mul_continuousOn hg.continuousOn hgc
  have hsupport : Function.support (fun z => u z * g z) ⊆ K := by
    intro z hz
    by_contra hzK
    have hgzero : g z = 0 := image_eq_zero_of_notMem_tsupport hzK
    have hne : u z * g z ≠ 0 := by simpa [Function.mem_support] using hz
    exact hne (by simp [hgzero])
  exact ((integrableOn_iff_integrable_of_support_subset hsupport).mp hproductK).integrableOn

private theorem poissonCenteredLocallyIntegrableConstMul {d : ℕ}
    {O : Set (ℝ × GKEK.Phase d)} (hO : IsOpen O)
    (f : ℝ × GKEK.Phase d → ℝ) (a : ℝ)
    (hf : LocallyIntegrableOn f O volume) :
    LocallyIntegrableOn (fun z => a * f z) O volume := by
  rw [locallyIntegrableOn_iff hO.isLocallyClosed] at hf ⊢
  intro K hKO hK
  exact (hf K hKO hK).const_mul a

private theorem poissonCenteredAffineWeakGradient {d : ℕ}
    (O : Set (ℝ × GKEK.Phase d)) (u : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn O u G) (a b c : ℝ) :
    GKEK.HasWeakMomentumGradientSpacetimeOn O
      (fun z => a * u z + b + c * z.1) (fun z => a • G z) := by
  rcases hG with ⟨hO, hGmeas, huLp, hGLp, htest⟩
  have hshiftLp := poissonCenteredLocallyMemLpTimeAffine O b c
  have huAffineLp : GKEK.LocallyMemLpOn volume O
      (fun z => a * u z + (b + c * z.1)) := by
    intro K hK hKO
    change MemLp (fun z => a * u z + (b + c * z.1)) 2 (volume.restrict K)
    exact ((huLp K hK hKO).const_mul a).add (hshiftLp K hK hKO)
  have hGAffineLp : GKEK.LocallyMemLpOn volume O (fun z => a • G z) := by
    intro K hK hKO
    exact (hGLp K hK hKO).const_smul a
  refine ⟨hO, hGmeas.const_smul a, ?_, hGAffineLp, ?_⟩
  · convert huAffineLp using 1
    ext z
    ring
  · intro φ hφ hφO i
    have hderiv := GKEK.Internal.Regularity.kinetic_test_derivative_supports hφ.1
    rcases hderiv with ⟨⟨hTcont, hTsub⟩, _⟩
    have hpartialEq : (fun z => GKEK.spacetimeMomentumPartial φ i z) =
        fun z => fderiv ℝ φ z (poissonCenteredAffineMomentumDirection i) := by
      funext z
      exact poissonCenteredAffinePartialEqFDeriv φ hφ.1 i z
    have hpartialCont : Continuous (fun z => GKEK.spacetimeMomentumPartial φ i z) := by
      rw [hpartialEq]
      exact (hφ.1.continuous_fderiv_apply (by norm_num)).comp
        (continuous_id.prodMk (continuous_const :
          Continuous fun _ : ℝ × GKEK.Phase d => poissonCenteredAffineMomentumDirection i))
    have hpartialSub : tsupport (fun z => GKEK.spacetimeMomentumPartial φ i z) ⊆ tsupport φ := by
      rw [hpartialEq]
      exact tsupport_fderiv_apply_subset ℝ (poissonCenteredAffineMomentumDirection i)
    have hpartialO : tsupport (fun z => GKEK.spacetimeMomentumPartial φ i z) ⊆ O :=
      hpartialSub.trans hφO
    have hpartialCompact : HasCompactSupport
        (fun z => GKEK.spacetimeMomentumPartial φ i z) :=
      hφ.2.of_isClosed_subset (isClosed_tsupport _) hpartialSub
    have huPart : IntegrableOn
        (fun z => u z * GKEK.spacetimeMomentumPartial φ i z) O volume :=
      poissonCenteredLocallyMemLpMulCompactContinuous O u _ huLp hpartialCont
        hpartialCompact hpartialO
    have hshiftPart : IntegrableOn
        (fun z => (b + c * z.1) * GKEK.spacetimeMomentumPartial φ i z) O volume :=
      poissonCenteredLocallyMemLpMulCompactContinuous O (fun z => b + c * z.1) _
        hshiftLp hpartialCont hpartialCompact hpartialO
    have hzero := poissonCenteredAffinePartialZeroOn O b c φ hφ hφO i
    have hscaledPart : IntegrableOn
        (fun z => a * (u z * GKEK.spacetimeMomentumPartial φ i z)) O volume :=
      huPart.const_mul a
    have hfun : (fun z => (a * u z + (b + c * z.1)) *
        GKEK.spacetimeMomentumPartial φ i z) =
        fun z => a * (u z * GKEK.spacetimeMomentumPartial φ i z) +
          (b + c * z.1) * GKEK.spacetimeMomentumPartial φ i z := by
      funext z
      ring
    calc
      ∫ z in O, (a * u z + b + c * z.1) *
          GKEK.spacetimeMomentumPartial φ i z ∂volume =
          ∫ z in O, (a * u z + (b + c * z.1)) *
            GKEK.spacetimeMomentumPartial φ i z ∂volume := by
        apply integral_congr_ae
        filter_upwards with z
        ring
      _ = (∫ z in O, a * (u z * GKEK.spacetimeMomentumPartial φ i z) ∂volume) +
          ∫ z in O, (b + c * z.1) * GKEK.spacetimeMomentumPartial φ i z ∂volume := by
        rw [hfun]
        exact integral_add hscaledPart hshiftPart
      _ = -∫ z in O, (a • G z) i * φ z ∂volume := by
        rw [hzero, integral_const_mul, htest φ hφ hφO i]
        simp only [add_zero]
        calc
          a * (-(∫ z in O, G z i * φ z ∂volume)) =
              -(∫ z in O, a * (G z i * φ z) ∂volume) := by
                rw [integral_const_mul]
                ring
          _ = -∫ z in O, (a • G z) i * φ z ∂volume := by
            congr 1
            apply setIntegral_congr_fun hO.measurableSet
            intro z hz
            change a * ((G z).ofLp i * φ z) = ((a • G z).ofLp i) * φ z
            rw [WithLp.ofLp_smul]
            simp only [Pi.smul_apply, smul_eq_mul]
            ring

private theorem poissonCenteredAffineTransport {d : ℕ} (b c : ℝ)
    (z : ℝ × GKEK.Phase d) :
    GKEK.kineticTransport (fun w => b + c * w.1) z = c := by
  simp [GKEK.kineticTransport, GKEK.dT, GKEK.gradQ]

private theorem poissonCenteredLocallyIntegrableAffineEquation {d : ℕ}
    (O : Set (ℝ × GKEK.Phase d)) (hO : IsOpen O)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d) (a : ℝ)
    (hBG : LocallyIntegrableOn (fun z => inner ℝ (B z) (G z)) O volume) :
    LocallyIntegrableOn (fun z => inner ℝ (B z) (a • G z)) O volume := by
  have hscale : LocallyIntegrableOn
      (fun z => a * inner ℝ (B z) (G z)) O volume :=
    poissonCenteredLocallyIntegrableConstMul hO _ a hBG
  convert hscale using 1
  ext z
  rw [real_inner_smul_right]

private theorem poissonCenteredLocallyIntegrableMulTest {d : ℕ}
    (O : Set (ℝ × GKEK.Phase d)) (u : ℝ × GKEK.Phase d → ℝ)
    (hu : LocallyIntegrableOn u O volume)
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (hφO : tsupport φ ⊆ O) : IntegrableOn (fun z => u z * φ z) O volume :=
  poissonCenteredLocallyIntegrableMulCompactContinuous O u φ hu hφ.1.continuous
    hφ.2 hφO

/-- **The centered subsolutions step in the proof of Theorem (thm:poisson-flatness)**. Scaling a
local kinetic solution by `a` scales its constant source by `a`; adding `b + c t` leaves its
momentum gradient unchanged and adds the transport source `c`. -/
theorem poisson_centered_affine_equation {d : ℕ}
    (O : Set (ℝ × GKEK.Phase d)) (γ : ℝ)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (u : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (s a b c : ℝ)
    (heq : GKEK.KineticLocalWeakEquation O γ 1 B (fun _ => s) u G) :
    GKEK.KineticLocalWeakEquation O γ 1 B (fun _ => a * s + c)
      (fun z => a * u z + b + c * z.1) (fun z => a • G z) := by
  rcases heq with ⟨hgrad, hBG, hsLoc, htest⟩
  rcases hgrad with ⟨hO, hGmeas, huLp, hGLp, hweakTest⟩
  have hnewGrad := poissonCenteredAffineWeakGradient O u G
    ⟨hO, hGmeas, huLp, hGLp, hweakTest⟩ a b c
  have hnewBG := poissonCenteredLocallyIntegrableAffineEquation O hO B G a hBG
  have hsNewLoc : LocallyIntegrableOn
      (fun _ : ℝ × GKEK.Phase d => a * s + c) O volume :=
    locallyIntegrableOn_const (a * s + c)
  refine ⟨hnewGrad, hnewBG, hsNewLoc, ?_⟩
  intro φ hφ hφO
  have hderiv := GKEK.Internal.Regularity.kinetic_test_derivative_supports hφ.1
  rcases hderiv with ⟨⟨hTcont, hTsub⟩, _⟩
  have hTφO : tsupport (GKEK.kineticTransport φ) ⊆ O := hTsub.trans hφO
  have hTcompact : HasCompactSupport (GKEK.kineticTransport φ) :=
    hφ.2.of_isClosed_subset (isClosed_tsupport _) hTsub
  let H : ℝ × GKEK.Phase d → ℝ := fun z => b + c * z.1
  have hH : ContDiffOn ℝ 1 H O := by
    have h : ContDiff ℝ 1 H := by
      dsimp [H]
      fun_prop
    exact h.contDiffOn
  have htransportIBP := GKEK.Internal.Regularity.kinetic_transport_integral_by_parts_on
    hO hH hφ hφO
  have huT : IntegrableOn
      (fun z => u z * GKEK.kineticTransport φ z) O volume :=
    poissonCenteredLocallyMemLpMulCompactContinuous O u (GKEK.kineticTransport φ)
      huLp hTcont hTcompact hTφO
  have hHT : IntegrableOn
      (fun z => H z * GKEK.kineticTransport φ z) O volume := by
    have hHlp := poissonCenteredLocallyMemLpTimeAffine O b c
    exact poissonCenteredLocallyMemLpMulCompactContinuous O H
      (GKEK.kineticTransport φ) (by simpa [H] using hHlp)
      hTcont hTcompact hTφO
  have hscaleUT : IntegrableOn
      (fun z => a * (u z * GKEK.kineticTransport φ z)) O volume := huT.const_mul a
  have hφLoc := poissonCenteredLocallyIntegrableMulTest O (fun _ => (1 : ℝ))
    (locallyIntegrableOn_const (1 : ℝ)) φ hφ hφO
  have hφint : IntegrableOn φ O volume := by
    convert hφLoc using 1
    ext z
    simp
  have hRloc : LocallyIntegrableOn
      (fun z => inner ℝ (B z) (G z) + s) O volume := hBG.add hsLoc
  have hRφ := poissonCenteredLocallyIntegrableMulTest O
    (fun z => inner ℝ (B z) (G z) + s) hRloc φ hφ hφO
  have hscaleRφ : IntegrableOn
      (fun z => a * ((inner ℝ (B z) (G z) + s) * φ z)) O volume := hRφ.const_mul a
  have hcφ : IntegrableOn (fun z => c * φ z) O volume := hφint.const_mul c
  have hsourceIntegral :
      (∫ z in O, (inner ℝ (B z) (a • G z) + (a * s + c)) * φ z ∂volume) =
        a * (∫ z in O, (inner ℝ (B z) (G z) + s) * φ z ∂volume) +
          c * (∫ z in O, φ z ∂volume) := by
    calc
      _ = ∫ z in O, (a * (inner ℝ (B z) (G z) + s) + c) * φ z ∂volume := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hO.measurableSet] with z hz
        rw [real_inner_smul_right]
        ring
      _ = ∫ z in O, a * ((inner ℝ (B z) (G z) + s) * φ z) + c * φ z ∂volume := by
        congr 1
        funext z
        ring
      _ = (∫ z in O, a * ((inner ℝ (B z) (G z) + s) * φ z) ∂volume) +
          ∫ z in O, c * φ z ∂volume := integral_add hscaleRφ hcφ
      _ = a * (∫ z in O, (inner ℝ (B z) (G z) + s) * φ z ∂volume) +
          c * (∫ z in O, φ z ∂volume) := by rw [integral_const_mul, integral_const_mul]
  have hgradIntegral :
      (∫ z in O, inner ℝ (a • G z) (GKEK.gradP φ z) ∂volume) =
        a * (∫ z in O, inner ℝ (G z) (GKEK.gradP φ z) ∂volume) := by
    calc
      _ = ∫ z in O, a * inner ℝ (G z) (GKEK.gradP φ z) ∂volume := by
        apply integral_congr_ae
        filter_upwards with z
        rw [real_inner_smul_left]
      _ = a * (∫ z in O, inner ℝ (G z) (GKEK.gradP φ z) ∂volume) := by
        rw [integral_const_mul]
  have hleft :
      -(∫ z in O, (a * u z + b + c * z.1) * GKEK.kineticTransport φ z ∂volume) =
        a * (-(∫ z in O, u z * GKEK.kineticTransport φ z ∂volume)) +
          c * (∫ z in O, φ z ∂volume) := by
    have hshift :
        -(∫ z in O, H z * GKEK.kineticTransport φ z ∂volume) =
          c * (∫ z in O, φ z ∂volume) := by
      calc
        _ = ∫ z in O, φ z * GKEK.kineticTransport H z ∂volume := htransportIBP.symm
        _ = c * (∫ z in O, φ z ∂volume) := by
          have hkin : (fun z => GKEK.kineticTransport H z) = fun _ => c := by
            funext z
            exact poissonCenteredAffineTransport b c z
          calc
            (∫ z in O, φ z * GKEK.kineticTransport H z ∂volume) =
                ∫ z in O, φ z * c ∂volume := by
              apply integral_congr_ae
              filter_upwards with z
              have hkz : GKEK.kineticTransport H z = c := by
                simpa [H] using poissonCenteredAffineTransport b c z
              exact congrArg (fun x : ℝ => φ z * x) hkz
            _ = c * (∫ z in O, φ z ∂volume) := by
              rw [integral_mul_const]
              ring
    have hsumInt :
        (∫ z in O, (a * u z + H z) * GKEK.kineticTransport φ z ∂volume) =
          (∫ z in O, a * (u z * GKEK.kineticTransport φ z) ∂volume) +
            ∫ z in O, H z * GKEK.kineticTransport φ z ∂volume := by
      calc
        _ = ∫ z in O,
            a * (u z * GKEK.kineticTransport φ z) +
              H z * GKEK.kineticTransport φ z ∂volume := by
          apply integral_congr_ae
          filter_upwards with z
          ring
        _ = _ := integral_add hscaleUT hHT
    calc
      _ = -∫ z in O, (a * u z + H z) * GKEK.kineticTransport φ z ∂volume := by
        apply congrArg Neg.neg
        apply integral_congr_ae
        filter_upwards with z
        dsimp [H]
        ring
      _ = -((∫ z in O, a * (u z * GKEK.kineticTransport φ z) ∂volume) +
          ∫ z in O, H z * GKEK.kineticTransport φ z ∂volume) := by
        rw [hsumInt]
      _ = a * (-(∫ z in O, u z * GKEK.kineticTransport φ z ∂volume)) +
          c * (∫ z in O, φ z ∂volume) := by
        have hsplit :
            -((a * (∫ z in O, u z * GKEK.kineticTransport φ z ∂volume)) +
              ∫ z in O, H z * GKEK.kineticTransport φ z ∂volume) =
              a * (-(∫ z in O, u z * GKEK.kineticTransport φ z ∂volume)) +
                (-(∫ z in O, H z * GKEK.kineticTransport φ z ∂volume)) := by ring
        rw [integral_const_mul, hsplit, hshift]
  calc
    -(∫ z in O, (a * u z + b + c * z.1) * GKEK.kineticTransport φ z ∂volume) =
        a * (-(∫ z in O, u z * GKEK.kineticTransport φ z ∂volume)) +
          c * (∫ z in O, φ z ∂volume) := hleft
    _ = a * ((-γ * 1) *
          (∫ z in O, inner ℝ (G z) (GKEK.gradP φ z) ∂volume) +
          (∫ z in O, (inner ℝ (B z) (G z) + s) * φ z ∂volume)) +
          c * (∫ z in O, φ z ∂volume) := by rw [htest φ hφ hφO]
    _ = (-γ * 1) * (∫ z in O,
          inner ℝ (a • G z) (GKEK.gradP φ z) ∂volume) +
          (∫ z in O, (inner ℝ (B z) (a • G z) + (a * s + c)) * φ z ∂volume) := by
        rw [hgradIntegral, hsourceIntegral]
        ring

end GKEK.Internal.Wells

end
