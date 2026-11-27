/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.MomentumSobolev
public import GeometricKineticEK.Helper.Wells.EqThermalRescaled.TestDerivatives
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Time derivative cancellation for stationary thermal tests
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal

set_option linter.style.haveILetI false

namespace GKEK.Internal.Wells

/-- **A step in the proof of equation (eq:thermal-rescaled).** For a stationary locally
square-integrable function, the time derivative of a smooth compactly supported time--phase test is
integrable on `univ ×ˢ D` and has zero integral. -/
theorem thermal_stationary_test_time {d : ℕ} (D : Set (GKEK.Phase d)) (_hD : IsOpen D)
    (w : GKEK.Phase d → ℝ) (hw : GKEK.LocallyMemLpOn volume D w)
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hψD : tsupport ψ ⊆ (Set.univ : Set ℝ) ×ˢ D) :
    IntegrableOn (fun z => w z.2 * GKEK.dT ψ z)
        ((Set.univ : Set ℝ) ×ˢ D) (volume.prod volume) ∧
      (∫ z in (Set.univ : Set ℝ) ×ˢ D,
        w z.2 * GKEK.dT ψ z ∂(volume.prod volume)) = 0 := by
  classical
  let T : Set ℝ := Prod.fst '' tsupport ψ
  let P : Set (GKEK.Phase d) := Prod.snd '' tsupport ψ
  let S : Set (ℝ × GKEK.Phase d) := T ×ˢ P
  let f : ℝ × GKEK.Phase d → ℝ := fun z => w z.2 * GKEK.dT ψ z
  have hψcompact : IsCompact (tsupport ψ) := hψ.2
  have hTcompact : IsCompact T := by
    exact hψcompact.image continuous_fst
  have hPcompact : IsCompact P := by
    exact hψcompact.image continuous_snd
  have hPD : P ⊆ D := by
    rintro x ⟨z, hz, rfl⟩
    exact (hψD hz).2
  have hSE : S ⊆ (Set.univ : Set ℝ) ×ˢ D := by
    rintro z ⟨_, hzP⟩
    exact ⟨Set.mem_univ _, hPD hzP⟩
  have hderivatives := GKEK.Internal.Wells.thermal_test_derivatives ψ hψ.1
  have hdtSmooth : ContDiff ℝ ∞ (GKEK.dT ψ) := hderivatives.1.1
  have hdtSupport : tsupport (GKEK.dT ψ) ⊆ tsupport ψ := hderivatives.1.2
  have hdtCompact : HasCompactSupport (GKEK.dT ψ) := by
    change IsCompact (tsupport (GKEK.dT ψ))
    exact IsCompact.of_isClosed_subset hψcompact (isClosed_tsupport _) hdtSupport
  have hdtBounded := hdtSmooth.continuous.bounded_above_of_compact_support hdtCompact
  obtain ⟨C, hC⟩ := hdtBounded
  have hsupport : Function.support f ⊆ S := by
    intro z hz
    have hderiv : GKEK.dT ψ z ≠ 0 := by
      intro hz0
      apply hz
      simp [f, hz0]
    have hzψ : z ∈ tsupport ψ := hdtSupport (subset_tsupport _ (Function.mem_support.mpr hderiv))
    exact ⟨⟨z, hzψ, rfl⟩, ⟨z, hzψ, rfl⟩⟩
  have hzeroOutsideS : ∀ z, z ∉ S → f z = 0 := by
    intro z hz
    by_contra hne
    exact hz (hsupport (Function.mem_support.mpr hne))
  have hzeroOutsideE : ∀ z, z ∉ (Set.univ : Set ℝ) ×ˢ D → f z = 0 := by
    intro z hz
    by_contra hne
    exact hz (hSE (hsupport (Function.mem_support.mpr hne)))
  let μT : Measure ℝ := volume.restrict T
  let μP : Measure (GKEK.Phase d) := volume.restrict P
  let μTP : Measure (ℝ × GKEK.Phase d) := μT.prod μP
  letI instThermalStationaryTimeFiniteT : IsFiniteMeasure μT := by
    refine ⟨?_⟩
    simpa [μT] using hTcompact.measure_lt_top
  letI instThermalStationaryTimeFiniteP : IsFiniteMeasure μP := by
    refine ⟨?_⟩
    simpa [μP] using hPcompact.measure_lt_top
  letI instThermalStationaryTimeFiniteProduct : IsFiniteMeasure μTP := by
    infer_instance
  have hwP : MemLp w (2 : ℝ≥0∞) μP := hw P hPcompact hPD
  have hwTP : MemLp (fun z : ℝ × GKEK.Phase d => w z.2) (2 : ℝ≥0∞) μTP := by
    exact hwP.comp_snd μT
  have hwTP₁ : MemLp (fun z : ℝ × GKEK.Phase d => w z.2)
      (1 : ℝ≥0∞) μTP := hwTP.mono_exponent (by norm_num)
  have hwTPint : Integrable (fun z : ℝ × GKEK.Phase d => w z.2) μTP :=
    memLp_one_iff_integrable.mp hwTP₁
  have hfTP : Integrable f μTP := by
    apply hwTPint.mul_bdd hdtSmooth.continuous.measurable.aestronglyMeasurable
    exact Filter.Eventually.of_forall hC
  have hfOnS : IntegrableOn f S (volume.prod volume) := by
    change Integrable f ((volume.prod volume).restrict S)
    rw [← Measure.prod_restrict]
    exact hfTP
  have hf : Integrable f (volume.prod volume) :=
    hfOnS.integrable_of_forall_notMem_eq_zero hzeroOutsideS
  have hsliceZero : ∀ x : GKEK.Phase d,
      (∫ t, GKEK.dT ψ (t, x) ∂volume) = 0 := by
    intro x
    let ψx : ℝ → ℝ := fun t => ψ (t, x)
    have hψxSmooth : ContDiff ℝ 1 ψx := by
      have hψxSmoothInf : ContDiff ℝ ∞ (fun t : ℝ => ψ (t, x)) :=
        hψ.1.comp (contDiff_id.prodMk contDiff_const)
      simpa [ψx] using hψxSmoothInf.of_le (by norm_num)
    have hψxSupport : tsupport ψx ⊆ T := by
      intro t ht
      have htx : (t, x) ∈ tsupport ψ :=
        tsupport_comp_subset_preimage (f := fun t : ℝ => (t, x)) ψ (by fun_prop) ht
      exact ⟨(t, x), htx, rfl⟩
    have hψxCompact : HasCompactSupport ψx := by
      change IsCompact (tsupport ψx)
      exact IsCompact.of_isClosed_subset hTcompact (isClosed_tsupport _) hψxSupport
    have hzero := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
      (E := ℝ) (μ := volume) hψxSmooth hψxCompact (1 : ℝ)
    calc
      (∫ t, GKEK.dT ψ (t, x) ∂volume) =
          ∫ t, fderiv ℝ ψx t (1 : ℝ) ∂volume := by
        apply integral_congr_ae
        filter_upwards with t
        change deriv ψx t = fderiv ℝ ψx t (1 : ℝ)
        exact (fderiv_apply_one_eq_deriv (f := ψx) (x := t)).symm
      _ = 0 := hzero
  have hinnerZero : ∀ x : GKEK.Phase d,
      (∫ t, f (t, x) ∂volume) = 0 := by
    intro x
    change (∫ t, w x * GKEK.dT ψ (t, x) ∂volume) = 0
    rw [integral_const_mul, hsliceZero x, mul_zero]
  refine ⟨?_, ?_⟩
  · change Integrable f ((volume.prod volume).restrict
      ((Set.univ : Set ℝ) ×ˢ D))
    exact hf.integrableOn
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzeroOutsideE]
    calc
      (∫ z, f z ∂(volume.prod volume)) =
          ∫ x, ∫ t, f (t, x) ∂volume ∂volume := integral_prod_symm f hf
      _ = 0 := by
        apply integral_eq_zero_of_ae
        exact Filter.Eventually.of_forall hinnerZero

end GKEK.Internal.Wells
