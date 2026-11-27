/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs
public import GeometricKineticEK.Helper.Capacity.CaEqKineticSoftEquation
public import GeometricKineticEK.Helper.Capacity.CaEqKineticSoftAdjointEquation
public import GeometricKineticEK.Helper.Capacity.CaEqPdeSoftEnergy
public import GeometricKineticEK.Helper.Capacity.CaLemKineticSoftStationaryHolder
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticAdjointTransfer
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticDivergenceFiniteWeight
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticLocalUpper
public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesAdmissibleTruncations
public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution
public import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Pointwise interior penalty estimates for kinetic weak capacity -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Capacity

private theorem pointwiseTerminalInteriors_timeLineDeriv {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) :
    lineDeriv ℝ φ z (1, 0) = GKEK.dT φ z := by
  let ψ : ℝ → ℝ := fun t => φ (t, z.2)
  have hpath : (fun t : ℝ => z + t • ((1 : ℝ), (0 : GKEK.Phase d))) =
      fun t => (z.1 + t, z.2) := by
    funext t
    apply Prod.ext <;> simp [Prod.smul_mk]
  have hline : (fun t : ℝ => φ (z + t • ((1 : ℝ), (0 : GKEK.Phase d)))) =
      fun t => ψ (z.1 + t) := by
    funext t
    simp only [ψ]
    rw [congrFun hpath t]
  change deriv (fun t : ℝ => φ (z + t • ((1 : ℝ), (0 : GKEK.Phase d)))) 0 = _
  rw [hline, GKEK.dT]
  change deriv (fun t : ℝ => ψ (z.1 + t)) 0 = deriv ψ z.1
  simpa using (deriv_comp_const_add ψ z.1 0)

private theorem pointwiseTerminalInteriors_qLineDeriv {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ 1 φ)
    (z : ℝ × GKEK.Phase d) (i : Fin d) :
    lineDeriv ℝ φ z (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0) =
      GKEK.gradQ φ z i := by
  let v : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0)
  let ψ : GKEK.Pos d → ℝ := fun q => φ (z.1, GKEK.Phase.mk q z.2.p)
  have hphase : ContDiff ℝ 1
      (fun q : GKEK.Pos d => GKEK.Phase.mk q z.2.p) := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
    change ContDiff ℝ 1 (e.symm ∘ fun q : GKEK.Pos d => (q, z.2.p))
    exact e.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)
  have hmap : ContDiff ℝ 1
      (fun q : GKEK.Pos d => (z.1, GKEK.Phase.mk q z.2.p)) :=
    contDiff_const.prodMk hphase
  have hphaseAt : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
    change WithLp.toLp 2 (WithLp.ofLp z.2) = z.2
    exact WithLp.toLp_ofLp 2 z.2
  have hmapAt : (z.1, GKEK.Phase.mk z.2.q z.2.p) = z := Prod.ext rfl hphaseAt
  have hφAt : ContDiffAt ℝ 1 φ (z.1, GKEK.Phase.mk z.2.q z.2.p) := by
    exact (hφ.contDiffAt).of_le (by norm_num)
  have hψ : DifferentiableAt ℝ ψ z.2.q :=
    (ContDiffAt.comp z.2.q hφAt hmap.contDiffAt).differentiableAt (by norm_num)
  have hpath : (fun t : ℝ => z + t • v) =
      fun t => (z.1, GKEK.Phase.mk
        (z.2.q + t • EuclideanSpace.single i 1) z.2.p) := by
    funext t
    apply Prod.ext
    · simp [v]
    · let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
      apply e.injective
      simp only [v, GKEK.Phase.mk, e, WithLp.prodContinuousLinearEquiv_apply,
        GKEK.Phase.q, GKEK.Phase.p]
      change (z.2 + t • GKEK.Phase.mk (EuclideanSpace.single i 1) 0).ofLp = _
      rw [WithLp.ofLp_add, WithLp.ofLp_smul]
      simp only [GKEK.Phase.mk, WithLp.ofLp_toLp]
      apply Prod.ext <;> simp [Prod.smul_mk]
  have hcomp : (fun t : ℝ => φ (z + t • v)) =
      fun t => ψ (z.2.q + t • EuclideanSpace.single i 1) := by
    funext t
    simp only [ψ]
    rw [congrFun hpath t]
  have hgrad : GKEK.gradQ φ z i = fderiv ℝ ψ z.2.q (EuclideanSpace.single i 1) := by
    unfold GKEK.gradQ
    change (gradient ψ z.2.q) i = _
    calc
      (gradient ψ z.2.q) i = inner ℝ (gradient ψ z.2.q)
          (EuclideanSpace.single i 1) := by
            rw [EuclideanSpace.inner_single_right]
            simp
      _ = fderiv ℝ ψ z.2.q (EuclideanSpace.single i 1) := inner_gradient_left
  change deriv (fun t : ℝ => φ (z + t • v)) 0 = _
  rw [hcomp]
  change lineDeriv ℝ ψ z.2.q (EuclideanSpace.single i 1) = _
  rw [hψ.lineDeriv_eq_fderiv, hgrad]

private theorem pointwiseTerminalInteriors_momentumPartialFDeriv {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ 1 φ)
    (z : ℝ × GKEK.Phase d) (i : Fin d) :
    GKEK.spacetimeMomentumPartial φ i z =
      fderiv ℝ φ z (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
  let v : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))
  let ψ : GKEK.Pos d → ℝ := fun p => φ (z.1, GKEK.Phase.mk z.2.q p)
  have hphase : ContDiff ℝ 1
      (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
    change ContDiff ℝ 1 (e.symm ∘ fun p : GKEK.Pos d => (z.2.q, p))
    exact e.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hmap : ContDiff ℝ 1
      (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) :=
    contDiff_const.prodMk hphase
  have hphaseAt : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
    change WithLp.toLp 2 (WithLp.ofLp z.2) = z.2
    exact WithLp.toLp_ofLp 2 z.2
  have hmapAt : (z.1, GKEK.Phase.mk z.2.q z.2.p) = z := Prod.ext rfl hphaseAt
  have hφAt : ContDiffAt ℝ 1 φ (z.1, GKEK.Phase.mk z.2.q z.2.p) :=
    (hφ.contDiffAt).of_le (by norm_num)
  have hψ : DifferentiableAt ℝ ψ z.2.p := by
    have hAt := ContDiffAt.comp z.2.p hφAt hmap.contDiffAt
    change DifferentiableAt ℝ ψ z.2.p
    exact hAt.differentiableAt (by norm_num)
  have hpath : (fun t : ℝ => z + t • v) =
      fun t => (z.1, GKEK.Phase.mk z.2.q
        (z.2.p + t • EuclideanSpace.single i 1)) := by
    funext t
    apply Prod.ext
    · simp [v]
    · let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
      apply e.injective
      simp only [v, GKEK.Phase.mk, e, WithLp.prodContinuousLinearEquiv_apply,
        GKEK.Phase.q, GKEK.Phase.p]
      change (z.2 + t • GKEK.Phase.mk 0 (EuclideanSpace.single i 1)).ofLp = _
      rw [WithLp.ofLp_add, WithLp.ofLp_smul]
      simp only [GKEK.Phase.mk, WithLp.ofLp_toLp]
      apply Prod.ext <;> simp [Prod.smul_mk]
  have hcomp : (fun t : ℝ => φ (z + t • v)) =
      fun t => ψ (z.2.p + t • EuclideanSpace.single i 1) := by
    funext t
    simp only [ψ]
    rw [congrFun hpath t]
  have hline :
      lineDeriv ℝ φ z v = lineDeriv ℝ ψ z.2.p (EuclideanSpace.single i 1) := by
    change deriv (fun t : ℝ => φ (z + t • v)) 0 = _
    rw [hcomp]
    rfl
  have hφd : DifferentiableAt ℝ φ z := hφAt.differentiableAt (by norm_num)
  unfold GKEK.spacetimeMomentumPartial
  rw [← hψ.lineDeriv_eq_fderiv, ← hφd.lineDeriv_eq_fderiv]
  exact hline.symm

set_option linter.style.haveILetI false in
private theorem pointwiseTerminalInteriors_momentumPartialIntegralZero {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (i : Fin d) :
    ∫ z, GKEK.spacetimeMomentumPartial φ i z ∂volume = 0 := by
  letI instPointwiseTerminalInteriorsMomentumTestHaar :
      Measure.IsAddHaarMeasure (volume : Measure (ℝ × GKEK.Phase d)) := by
    rw [Measure.volume_eq_prod ℝ (GKEK.Phase d)]
    exact Measure.prod.instIsAddHaarMeasure volume volume
  let v : ℝ × GKEK.Phase d :=
    (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))
  have hφone : ContDiff ℝ 1 φ := hφ.1.of_le (by simp)
  have hzero := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
    (E := ℝ × GKEK.Phase d) (μ := volume) hφone hφ.2 v
  have heq (z : ℝ × GKEK.Phase d) :
      fderiv ℝ φ z v = GKEK.spacetimeMomentumPartial φ i z :=
    (pointwiseTerminalInteriors_momentumPartialFDeriv φ hφone z i).symm
  have hEq :
      (∫ z, fderiv ℝ φ z v ∂volume) =
        ∫ z, GKEK.spacetimeMomentumPartial φ i z ∂volume := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall heq
  rw [hEq] at hzero
  exact hzero

private theorem pointwiseTerminalInteriors_momentumPartialContinuous {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (i : Fin d) : Continuous (GKEK.spacetimeMomentumPartial φ i) := by
  have hEq (z : ℝ × GKEK.Phase d) :
      GKEK.spacetimeMomentumPartial φ i z =
        fderiv ℝ φ z (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) :=
    pointwiseTerminalInteriors_momentumPartialFDeriv φ
      (hφ.1.of_le (by simp)) z i
  have hfun : GKEK.spacetimeMomentumPartial φ i =
      fun z => fderiv ℝ φ z
        (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
    funext z
    exact hEq z
  rw [hfun]
  exact (hφ.1.continuous_fderiv (n := ∞) (by simp)).clm_apply continuous_const

private theorem pointwiseTerminalInteriors_momentumPartialCompactSupport {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (i : Fin d) : HasCompactSupport (GKEK.spacetimeMomentumPartial φ i) := by
  have hEq (z : ℝ × GKEK.Phase d) :
      GKEK.spacetimeMomentumPartial φ i z =
        fderiv ℝ φ z (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) :=
    pointwiseTerminalInteriors_momentumPartialFDeriv φ
      (hφ.1.of_le (by simp)) z i
  have hfun : GKEK.spacetimeMomentumPartial φ i =
      fun z => fderiv ℝ φ z
        (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
    funext z
    exact hEq z
  rw [hfun]
  exact hφ.2.fderiv_apply ℝ (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))

set_option linter.style.haveILetI false in
private theorem pointwiseTerminalInteriors_integrableMulTest
    {d : ℕ} (u : ℝ × GKEK.Phase d → ℝ)
    (hu : GKEK.LocallyMemLpOn volume Set.univ u)
    (f : ℝ × GKEK.Phase d → ℝ) (hf : Continuous f)
    (hfc : HasCompactSupport f) : Integrable (fun z => u z * f z) volume := by
  let K := tsupport f
  have hK : IsCompact K := hfc.isCompact
  have huK : MemLp u 2 (volume.restrict K) := hu K hK (by simp [K])
  letI instPointwiseTerminalInteriorsFiniteRestrict :
      IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hfK : MemLp f 2 (volume.restrict K) := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
    apply MemLp.of_bound hf.measurable.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact hC z hz
  have hprod : Integrable (fun z => u z * f z) (volume.restrict K) :=
    huK.integrable_mul hfK
  have hprodOn : IntegrableOn (fun z => u z * f z) K volume := by
    simpa [IntegrableOn] using hprod
  have hsupport : Function.support (fun z => u z * f z) ⊆ K := by
    intro z hz
    by_contra hzK
    have hfz : f z = 0 := image_eq_zero_of_notMem_tsupport hzK
    simp [Function.mem_support, hfz] at hz
  exact (integrableOn_iff_integrable_of_support_subset hsupport).mp hprodOn

set_option linter.style.haveILetI false in
private theorem pointwiseTerminalInteriors_constantWeakGradient {d : ℕ} :
    GKEK.HasWeakMomentumGradientSpacetimeOn Set.univ
      (fun _ : ℝ × GKEK.Phase d => (1 : ℝ))
      (fun _ : ℝ × GKEK.Phase d => (0 : GKEK.Pos d)) := by
  refine ⟨isOpen_univ, aestronglyMeasurable_const, ?_, ?_, ?_⟩
  · intro K hK hKsub
    letI instPointwiseTerminalInteriorsConstantFiniteRestrict :
        IsFiniteMeasure (volume.restrict K) :=
      isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    exact memLp_const _
  · intro K hK hKsub
    simp
  · intro φ hφ hφsub i
    rw [setIntegral_univ]
    simpa using pointwiseTerminalInteriors_momentumPartialIntegralZero φ hφ i

private theorem pointwiseTerminalInteriors_oneMinusWeakGradient {d : ℕ}
    (u : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn Set.univ u G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn Set.univ
      (fun z => 1 - u z) (fun z => -G z) := by
  have hconst := pointwiseTerminalInteriors_constantWeakGradient (d := d)
  refine ⟨isOpen_univ, hG.2.1.neg, ?_, ?_, ?_⟩
  · intro K hK hKsub
    have hconstK := hconst.2.2.1 K hK (by simp)
    have huK := hG.2.2.1 K hK (by simp)
    change MemLp ((fun _ : ℝ × GKEK.Phase d => (1 : ℝ)) - u)
      2 (volume.restrict K)
    exact hconstK.sub huK
  · intro K hK hKsub
    exact (hG.2.2.2.1 K hK (by simp)).neg
  · intro φ hφ hφsub i
    have hpartialCont := pointwiseTerminalInteriors_momentumPartialContinuous φ hφ i
    have hpartialCompact := pointwiseTerminalInteriors_momentumPartialCompactSupport φ hφ i
    have hpartialInt : Integrable (GKEK.spacetimeMomentumPartial φ i) volume :=
      hpartialCont.integrable_of_hasCompactSupport hpartialCompact
    have huPartialInt := pointwiseTerminalInteriors_integrableMulTest u
      hG.2.2.1 (GKEK.spacetimeMomentumPartial φ i) hpartialCont hpartialCompact
    have hleft :
        (∫ z in Set.univ, (1 - u z) * GKEK.spacetimeMomentumPartial φ i z ∂volume) =
          (∫ z in Set.univ, GKEK.spacetimeMomentumPartial φ i z ∂volume) -
            ∫ z in Set.univ, u z * GKEK.spacetimeMomentumPartial φ i z ∂volume := by
      simp only [setIntegral_univ]
      have hfun : (fun z : ℝ × GKEK.Phase d =>
          (1 - u z) * GKEK.spacetimeMomentumPartial φ i z) =
          fun z => GKEK.spacetimeMomentumPartial φ i z -
            u z * GKEK.spacetimeMomentumPartial φ i z := by
        funext z
        ring
      rw [hfun, integral_sub hpartialInt huPartialInt]
    have hconstWeak := hconst.2.2.2.2 φ hφ (by simp) i
    have huWeak := hG.2.2.2.2 φ hφ (by simp) i
    refine hleft.trans ?_
    have hconstZero :
        ∫ z in Set.univ, GKEK.spacetimeMomentumPartial φ i z ∂volume = 0 := by
      simpa using hconstWeak
    rw [hconstZero, huWeak]
    simp [integral_neg]

set_option linter.style.haveILetI false in
private theorem pointwiseTerminalInteriors_integrableInnerTest {d : ℕ}
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.LocallyMemLpOn volume Set.univ G)
    (H : ℝ × GKEK.Phase d → GKEK.Pos d) (hH : Continuous H)
    (hHc : HasCompactSupport H) :
    Integrable (fun z => inner ℝ (G z) (H z)) volume := by
  let K := tsupport H
  have hK : IsCompact K := hHc.isCompact
  have hGK : MemLp G 2 (volume.restrict K) := hG K hK (by simp [K])
  letI instPointwiseTerminalInteriorsInnerFiniteRestrict :
      IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hH.continuousOn
  let C : ℝ := max C₀ 0
  have hHbound : ∀ z ∈ K, ‖H z‖ ≤ C := by
    intro z hz
    exact (hC₀ z hz).trans (le_max_left _ _)
  have hHboundAE : ∀ᵐ z ∂(volume.restrict K), ‖H z‖ ≤ C := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact hHbound z hz
  have hHTop : MemLp H ⊤ (volume.restrict K) :=
    MeasureTheory.memLp_top_of_bound hH.aestronglyMeasurable C hHboundAE
  have hnorm : MemLp (fun z => ‖G z‖ * ‖H z‖) 2 (volume.restrict K) :=
    hGK.norm.mul hHTop.norm
  have hinner2 : MemLp (fun z => inner ℝ (G z) (H z)) 2
      (volume.restrict K) := by
    apply hnorm.of_le (hGK.aestronglyMeasurable.inner hHTop.aestronglyMeasurable)
    filter_upwards with z
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using
      abs_real_inner_le_norm (G z) (H z)
  have hinner1 : MemLp (fun z => inner ℝ (G z) (H z)) 1
      (volume.restrict K) := hinner2.mono_exponent (by norm_num)
  have hinnerK : Integrable (fun z => inner ℝ (G z) (H z))
      (volume.restrict K) := memLp_one_iff_integrable.mp hinner1
  have hzero : ∀ z ∉ K, H z = 0 := by
    intro z hz
    exact image_eq_zero_of_notMem_tsupport hz
  have hinnerOn : IntegrableOn (fun z => inner ℝ (G z) (H z)) K volume := hinnerK
  have hsupport : Function.support (fun z => inner ℝ (G z) (H z)) ⊆ K := by
    intro z hz
    by_contra hzK
    have hHzero := hzero z hzK
    simp [Function.mem_support, hHzero] at hz
  exact (integrableOn_iff_integrable_of_support_subset hsupport).mp hinnerOn

private theorem pointwiseTerminalInteriors_gradPComponent {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d) :
      GKEK.gradP φ z i = GKEK.spacetimeMomentumPartial φ i z := by
  unfold GKEK.gradP GKEK.spacetimeMomentumPartial
  change (gradient (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p))
    z.2.p) i = _
  calc
    (gradient (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p) i =
        inner ℝ (gradient (fun p : GKEK.Pos d =>
          φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p) (EuclideanSpace.single i 1) := by
            rw [EuclideanSpace.inner_single_right]
            simp
    _ = fderiv ℝ (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p))
          z.2.p (EuclideanSpace.single i 1) := inner_gradient_left

private theorem pointwiseTerminalInteriors_gradPContinuous {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) :
    Continuous (GKEK.gradP φ) := by
  have hfun : GKEK.gradP φ = fun z =>
      WithLp.toLp 2 (fun i : Fin d => GKEK.spacetimeMomentumPartial φ i z) := by
    funext z
    ext i
    exact pointwiseTerminalInteriors_gradPComponent φ z i
  rw [hfun]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    pointwiseTerminalInteriors_momentumPartialContinuous φ hφ i)

private theorem pointwiseTerminalInteriors_gradPCompactSupport {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) :
    HasCompactSupport (GKEK.gradP φ) := by
  have hsupport : tsupport (GKEK.gradP φ) ⊆ tsupport φ := by
    apply closure_minimal _ (isClosed_tsupport (f := φ))
    intro z hz
    by_contra hnot
    have hfd : fderiv ℝ φ z = 0 := fderiv_of_notMem_tsupport ℝ hnot
    have hzero : GKEK.gradP φ z = 0 := by
      ext i
      rw [pointwiseTerminalInteriors_gradPComponent]
      have hpartial := pointwiseTerminalInteriors_momentumPartialFDeriv φ
        (hφ.1.of_le (by simp)) z i
      rw [hpartial, hfd]
      simp
    have hne : GKEK.gradP φ z ≠ 0 := by
      simpa [Function.mem_support] using hz
    exact hne hzero
  exact hφ.2.of_isClosed_subset (isClosed_tsupport (f := GKEK.gradP φ)) hsupport


private def pointwiseTerminalInteriorsMomentumCoordinate {d : ℕ} (i : Fin d) :
    (ℝ × GKEK.Phase d) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp
    ((WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).comp
      (ContinuousLinearMap.snd ℝ ℝ (GKEK.Phase d)))

private theorem pointwiseTerminalInteriors_transportFDeriv {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hφ : ContDiff ℝ 1 φ) :
    GKEK.kineticTransport φ z =
      fderiv ℝ φ z (1, GKEK.Phase.mk 0 0) +
        ∑ i : Fin d, z.2.p i *
          fderiv ℝ φ z (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0) := by
  rw [GKEK.kineticTransport]
  have hφd : DifferentiableAt ℝ φ z :=
    (hφ.contDiffAt).differentiableAt (by norm_num)
  have htime : GKEK.dT φ z = fderiv ℝ φ z (1, GKEK.Phase.mk 0 0) := by
    rw [← hφd.lineDeriv_eq_fderiv]
    exact (pointwiseTerminalInteriors_timeLineDeriv φ z).symm
  have hcoord (i : Fin d) : GKEK.gradQ φ z i =
      fderiv ℝ φ z (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0) := by
    rw [← hφd.lineDeriv_eq_fderiv]
    exact (pointwiseTerminalInteriors_qLineDeriv φ hφ z i).symm
  have hinner : inner ℝ z.2.p (GKEK.gradQ φ z) =
      ∑ i : Fin d, z.2.p i *
        fderiv ℝ φ z (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0) := by
    rw [PiLp.inner_apply]
    simp_rw [hcoord]
    apply Finset.sum_congr rfl
    intro i hi
    simp [mul_comm]
  rw [htime, hinner]

private theorem pointwiseTerminalInteriors_transportContinuous {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) :
    Continuous (GKEK.kineticTransport φ) := by
  let tdir : ℝ × GKEK.Phase d := (1, GKEK.Phase.mk 0 0)
  let qdir (i : Fin d) : ℝ × GKEK.Phase d :=
    (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0)
  have htimeCont : Continuous (fun z => fderiv ℝ φ z tdir) :=
    (hφ.1.continuous_fderiv (n := ∞) (by simp)).clm_apply continuous_const
  have htermCont (i : Fin d) :
      Continuous (fun z : ℝ × GKEK.Phase d => z.2.p i *
        fderiv ℝ φ z (qdir i)) := by
    have hpcont : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p i) := by
      rw [show (fun z : ℝ × GKEK.Phase d => z.2.p i) =
          pointwiseTerminalInteriorsMomentumCoordinate i by funext z; rfl]
      exact (pointwiseTerminalInteriorsMomentumCoordinate i).continuous
    have hderivCont : Continuous (fun z => fderiv ℝ φ z (qdir i)) :=
      (hφ.1.continuous_fderiv (n := ∞) (by simp)).clm_apply continuous_const
    exact hpcont.mul hderivCont
  have hsumCont : Continuous
      (fun z : ℝ × GKEK.Phase d => ∑ i : Fin d,
        z.2.p i * fderiv ℝ φ z (qdir i)) :=
    continuous_finsetSum Finset.univ (fun i _ => htermCont i)
  have hrepr (z : ℝ × GKEK.Phase d) : GKEK.kineticTransport φ z =
      fderiv ℝ φ z tdir +
        ∑ i : Fin d, z.2.p i * fderiv ℝ φ z (qdir i) :=
    pointwiseTerminalInteriors_transportFDeriv φ z (hφ.1.of_le (by simp))
  have hfun : GKEK.kineticTransport φ = fun z =>
      fderiv ℝ φ z tdir +
        ∑ i : Fin d, z.2.p i * fderiv ℝ φ z (qdir i) := by
    funext z
    exact hrepr z
  rw [hfun]
  exact htimeCont.add hsumCont

private theorem pointwiseTerminalInteriors_transportCompactSupport {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) :
    HasCompactSupport (GKEK.kineticTransport φ) := by
  let tdir : ℝ × GKEK.Phase d := (1, GKEK.Phase.mk 0 0)
  let qdir (i : Fin d) : ℝ × GKEK.Phase d :=
    (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0)
  have htimeCompact : HasCompactSupport (fun z => fderiv ℝ φ z tdir) :=
    hφ.2.fderiv_apply ℝ tdir
  have htermCompact (i : Fin d) :
      HasCompactSupport (fun z => z.2.p i * fderiv ℝ φ z (qdir i)) := by
    exact (hφ.2.fderiv_apply ℝ (qdir i)).mul_left
  have hsumCompact (s : Finset (Fin d)) :
      HasCompactSupport (fun z : ℝ × GKEK.Phase d =>
        ∑ i ∈ s, z.2.p i * fderiv ℝ φ z (qdir i)) := by
    classical
    induction s using Finset.induction_on with
    | empty => exact HasCompactSupport.zero
    | @insert i s hi ih =>
      convert (htermCompact i).add ih using 1
      ext z
      simp [Finset.sum_insert, hi]
  have hrepr (z : ℝ × GKEK.Phase d) : GKEK.kineticTransport φ z =
      fderiv ℝ φ z tdir +
        ∑ i : Fin d, z.2.p i * fderiv ℝ φ z (qdir i) :=
    pointwiseTerminalInteriors_transportFDeriv φ z (hφ.1.of_le (by simp))
  have hfun : GKEK.kineticTransport φ = fun z =>
      fderiv ℝ φ z tdir +
        ∑ i : Fin d, z.2.p i * fderiv ℝ φ z (qdir i) := by
    funext z
    exact hrepr z
  rw [hfun]
  exact htimeCompact.add (by simpa using hsumCompact Finset.univ)

set_option linter.style.haveILetI false in
/-- Helper for the pointwise terminal interiors step in the proof of Lemma
(ca:lem:kinetic-weak-capacity), : the kinetic transport term has integral zero on compactly
supported tests. -/
theorem pointwiseTerminalInteriors_transportIntegralZero {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) :
    ∫ z, GKEK.kineticTransport φ z ∂volume = 0 := by
  letI instPointwiseTerminalInteriorsAmbientHaar :
      Measure.IsAddHaarMeasure (volume : Measure (ℝ × GKEK.Phase d)) := by
    rw [Measure.volume_eq_prod ℝ (GKEK.Phase d)]
    exact Measure.prod.instIsAddHaarMeasure volume volume
  let tdir : ℝ × GKEK.Phase d := (1, GKEK.Phase.mk 0 0)
  let qdir (i : Fin d) : ℝ × GKEK.Phase d :=
    (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0)
  have hf : ContDiff ℝ 1 φ := hφ.1.of_le (by simp)
  have htime := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
    (E := ℝ × GKEK.Phase d) (μ := volume) hf hφ.2 tdir
  have htimeCont : Continuous (fun z => fderiv ℝ φ z tdir) :=
    (hφ.1.continuous_fderiv (n := ∞) (by simp)).clm_apply continuous_const
  have htimeInt : Integrable (fun z => fderiv ℝ φ z tdir) volume :=
    htimeCont.integrable_of_hasCompactSupport (hφ.2.fderiv_apply ℝ tdir)
  have hcoord (i : Fin d) :
      (fun z : ℝ × GKEK.Phase d => z.2.p i) =
        pointwiseTerminalInteriorsMomentumCoordinate i := by
    funext z
    rfl
  have htermInt (i : Fin d) :
      Integrable (fun z => z.2.p i * fderiv ℝ φ z (qdir i)) volume := by
    have hpcont : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p i) := by
      rw [hcoord i]
      exact (pointwiseTerminalInteriorsMomentumCoordinate i).continuous
    have hderivCont : Continuous (fun z => fderiv ℝ φ z (qdir i)) :=
      (hφ.1.continuous_fderiv (n := ∞) (by simp)).clm_apply continuous_const
    have hcompact : HasCompactSupport
        (fun z => z.2.p i * fderiv ℝ φ z (qdir i)) :=
      (hφ.2.fderiv_apply ℝ (qdir i)).mul_left
    exact (hpcont.mul hderivCont).integrable_of_hasCompactSupport hcompact
  have htermZero (i : Fin d) :
      ∫ z, z.2.p i * fderiv ℝ φ z (qdir i) ∂volume = 0 := by
    let P := pointwiseTerminalInteriorsMomentumCoordinate i
    let f : ℝ × GKEK.Phase d → ℝ := fun z => P z * φ z
    have hP : ContDiff ℝ 1 P := P.contDiff
    have hfprod : ContDiff ℝ 1 f := by
      dsimp [f]
      exact hP.mul hf
    have hfc : HasCompactSupport f := by
      dsimp [f]
      exact hφ.2.mul_left
    have hzero := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
      (E := ℝ × GKEK.Phase d) (μ := volume) hfprod hfc (qdir i)
    have hderiv (z : ℝ × GKEK.Phase d) :
        fderiv ℝ f z (qdir i) = z.2.p i * fderiv ℝ φ z (qdir i) := by
      have hPd : DifferentiableAt ℝ P z :=
        (P.contDiff.differentiable (n := ∞) (by simp)) z
      have hφd : DifferentiableAt ℝ φ z :=
        (hφ.1.contDiffAt).differentiableAt (by norm_num)
      rw [show f = fun y => P y * φ y by rfl, fderiv_fun_mul hPd hφd]
      have hPdir : fderiv ℝ P z (qdir i) = 0 := by
        rw [P.isBoundedLinearMap.fderiv]
        change (EuclideanSpace.proj (𝕜 := ℝ) i)
          ((WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d))
            ((ContinuousLinearMap.snd ℝ ℝ (GKEK.Phase d)) (qdir i))) = 0
        simp [qdir, GKEK.Phase.mk]
      have hzP : z.2.p i = P z := congrFun (hcoord i) z
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [hPdir, hzP]
      ring
    have hEq :
        (∫ z, fderiv ℝ f z (qdir i) ∂volume) =
          ∫ z, z.2.p i * fderiv ℝ φ z (qdir i) ∂volume := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hderiv
    rw [hEq] at hzero
    exact hzero
  have hsumInt : Integrable
      (fun z => ∑ i : Fin d, z.2.p i * fderiv ℝ φ z (qdir i)) volume :=
    integrable_finsetSum Finset.univ (fun i _ => htermInt i)
  have hsum :
      ∫ z, (∑ i : Fin d, z.2.p i * fderiv ℝ φ z (qdir i)) ∂volume = 0 := by
    calc
      _ = ∑ i : Fin d, ∫ z, z.2.p i * fderiv ℝ φ z (qdir i) ∂volume :=
        integral_finsetSum Finset.univ (fun i _ => htermInt i)
      _ = 0 := by simp [htermZero]
  have hrepr (z : ℝ × GKEK.Phase d) :
      GKEK.kineticTransport φ z =
        fderiv ℝ φ z tdir + ∑ i : Fin d,
          z.2.p i * fderiv ℝ φ z (qdir i) := by
    exact pointwiseTerminalInteriors_transportFDeriv φ z hf
  calc
    ∫ z, GKEK.kineticTransport φ z ∂volume =
        ∫ z, fderiv ℝ φ z tdir +
          ∑ i : Fin d, z.2.p i * fderiv ℝ φ z (qdir i) ∂volume := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hrepr
    _ = (∫ z, fderiv ℝ φ z tdir ∂volume) +
          ∫ z, (∑ i : Fin d, z.2.p i * fderiv ℝ φ z (qdir i)) ∂volume :=
        integral_add htimeInt hsumInt
    _ = 0 := by rw [htime, hsum]; ring

private theorem pointwiseTerminalInteriors_oneMinusEquation {d : ℕ}
    (γ ε : ℝ) (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (s u : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (heq : GKEK.KineticLocalWeakEquation Set.univ γ ε B s u G) :
    GKEK.KineticLocalWeakEquation Set.univ γ ε B (fun z => -s z)
      (fun z => 1 - u z) (fun z => -G z) := by
  rcases heq with ⟨hG, hBG, hs, hweak⟩
  have hG' := pointwiseTerminalInteriors_oneMinusWeakGradient u G hG
  have hBG' : LocallyIntegrableOn
      (fun z => inner ℝ (B z) (-G z)) Set.univ volume := by
    have hneg : LocallyIntegrableOn (fun z => -inner ℝ (B z) (G z))
        Set.univ volume := hBG.neg
    convert hneg using 1
    funext z
    simp
  have hs' : LocallyIntegrableOn (fun z => -s z) Set.univ volume := hs.neg
  refine ⟨hG', hBG', hs', ?_⟩
  intro φ hφ hφsub
  have htransportCont := pointwiseTerminalInteriors_transportContinuous φ hφ
  have htransportCompact := pointwiseTerminalInteriors_transportCompactSupport φ hφ
  have htransportInt : Integrable (GKEK.kineticTransport φ) volume :=
    htransportCont.integrable_of_hasCompactSupport htransportCompact
  have huTransportInt := pointwiseTerminalInteriors_integrableMulTest u
    hG.2.2.1 (GKEK.kineticTransport φ) htransportCont htransportCompact
  have hgradCont := pointwiseTerminalInteriors_gradPContinuous φ hφ
  have hgradCompact := pointwiseTerminalInteriors_gradPCompactSupport φ hφ
  have hGgradInt := pointwiseTerminalInteriors_integrableInnerTest G hG.2.2.2.1
    (GKEK.gradP φ) hgradCont hgradCompact
  have hBGLoc : LocallyIntegrable (fun z => inner ℝ (B z) (G z)) volume :=
    locallyIntegrableOn_univ.mp hBG
  have hsLoc : LocallyIntegrable s volume := locallyIntegrableOn_univ.mp hs
  have hBGφInt : Integrable
      (fun z => inner ℝ (B z) (G z) * φ z) volume :=
    by
      convert hBGLoc.integrable_smul_left_of_hasCompactSupport
        hφ.1.continuous hφ.2 using 1
      funext z
      ring
  have hsφInt : Integrable (fun z => s z * φ z) volume :=
    hsLoc.integrable_smul_right_of_hasCompactSupport hφ.1.continuous hφ.2
  have hRhsInt : Integrable
      (fun z => (inner ℝ (B z) (G z) + s z) * φ z) volume := by
    have hsum : Integrable
        (fun z => inner ℝ (B z) (G z) * φ z + s z * φ z) volume :=
      hBGφInt.add hsφInt
    convert hsum using 1
    funext z
    ring
  have htestZero : ∫ z, GKEK.kineticTransport φ z ∂volume = 0 :=
    pointwiseTerminalInteriors_transportIntegralZero φ hφ
  have hleft :
      (∫ z in Set.univ, (1 - u z) * GKEK.kineticTransport φ z ∂volume) =
        -(∫ z in Set.univ, u z * GKEK.kineticTransport φ z ∂volume) := by
    rw [setIntegral_univ, setIntegral_univ]
    have hfun : (fun z : ℝ × GKEK.Phase d =>
        (1 - u z) * GKEK.kineticTransport φ z) =
        fun z => GKEK.kineticTransport φ z - u z * GKEK.kineticTransport φ z := by
      funext z
      ring
    rw [hfun, integral_sub htransportInt huTransportInt, htestZero]
    ring
  have hdiff :
      (∫ z in Set.univ, inner ℝ (-G z) (GKEK.gradP φ z) ∂volume) =
        -(∫ z in Set.univ, inner ℝ (G z) (GKEK.gradP φ z) ∂volume) := by
    rw [setIntegral_univ, setIntegral_univ]
    have hfun : (fun z : ℝ × GKEK.Phase d =>
        inner ℝ (-G z) (GKEK.gradP φ z)) =
        fun z => -inner ℝ (G z) (GKEK.gradP φ z) := by
      funext z
      simp
    rw [hfun, integral_neg]
  have hlow :
      (∫ z in Set.univ, (inner ℝ (B z) (-G z) - s z) * φ z ∂volume) =
        -(∫ z in Set.univ, (inner ℝ (B z) (G z) + s z) * φ z ∂volume) := by
    rw [setIntegral_univ, setIntegral_univ]
    have hfun : (fun z : ℝ × GKEK.Phase d =>
        (inner ℝ (B z) (-G z) - s z) * φ z) =
        fun z => -((inner ℝ (B z) (G z) + s z) * φ z) := by
      funext z
      simp only [inner_neg_right]
      ring
    rw [hfun, integral_neg]
  have hnew := hweak φ hφ (by simp)
  have hnew' :
      -∫ z, u z * GKEK.kineticTransport φ z ∂volume =
        -γ * ε * ∫ z, inner ℝ (G z) (GKEK.gradP φ z) ∂volume +
          ∫ z, (inner ℝ (B z) (G z) + s z) * φ z ∂volume := by
    simpa only [setIntegral_univ] using hnew
  have hleft' :
      ∫ z, (1 - u z) * GKEK.kineticTransport φ z ∂volume =
        -(∫ z, u z * GKEK.kineticTransport φ z ∂volume) := by
    simpa only [setIntegral_univ] using hleft
  have hdiff' :
      ∫ z, inner ℝ (-G z) (GKEK.gradP φ z) ∂volume =
        -(∫ z, inner ℝ (G z) (GKEK.gradP φ z) ∂volume) := by
    simpa only [setIntegral_univ] using hdiff
  have hlow' :
      ∫ z, (inner ℝ (B z) (-G z) - s z) * φ z ∂volume =
        -(∫ z, (inner ℝ (B z) (G z) + s z) * φ z ∂volume) := by
    simpa only [setIntegral_univ] using hlow
  have hleftNeg :
      -∫ z, (1 - u z) * GKEK.kineticTransport φ z ∂volume =
        ∫ z, u z * GKEK.kineticTransport φ z ∂volume := by
    rw [hleft']
    ring
  have hfinal :
      -∫ z, (1 - u z) * GKEK.kineticTransport φ z ∂volume =
        -γ * ε * ∫ z, inner ℝ (-G z) (GKEK.gradP φ z) ∂volume +
          ∫ z, (inner ℝ (B z) (-G z) - s z) * φ z ∂volume := by
    calc
      _ = ∫ z, u z * GKEK.kineticTransport φ z ∂volume := hleftNeg
      _ = -( -γ * ε * ∫ z, inner ℝ (G z) (GKEK.gradP φ z) ∂volume +
          ∫ z, (inner ℝ (B z) (G z) + s z) * φ z ∂volume) := by
            linarith [hnew']
      _ = -γ * ε * ∫ z, inner ℝ (-G z) (GKEK.gradP φ z) ∂volume +
          ∫ z, (inner ℝ (B z) (-G z) - s z) * φ z ∂volume := by
            rw [hdiff', hlow']
            ring
  simpa only [setIntegral_univ, sub_eq_add_neg] using hfinal

private theorem pointwiseTerminalInteriors_integralRestrict {d : ℕ}
    {D E : Set (ℝ × GKEK.Phase d)} (hED : E ⊆ D)
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψE : tsupport ψ ⊆ E)
    (f : ℝ × GKEK.Phase d → ℝ)
    (hf : ∀ z, z ∉ tsupport ψ → f z = 0) :
    ∫ z in D, f z ∂volume = ∫ z in E, f z ∂volume := by
  calc
    ∫ z in D, f z ∂volume = ∫ z, f z ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      have hzE : z ∉ E := fun hz' => hz (hED hz')
      exact hf z (fun hψ => hzE (hψE hψ))
    _ = ∫ z in E, f z ∂volume := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      exact hf z (fun hψ => hz (hψE hψ))

private theorem pointwiseTerminalInteriors_weakGradientMono {d : ℕ}
    {D E : Set (ℝ × GKEK.Phase d)} (hED : E ⊆ D) (hEopen : IsOpen E)
    (u : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn D u G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn E u G := by
  rcases hG with ⟨_, hGmeas, huLoc, hGLoc, hweak⟩
  refine ⟨hEopen, hGmeas.mono_measure (Measure.restrict_mono hED le_rfl), ?_, ?_, ?_⟩
  · intro K hK hKE
    exact huLoc K hK (hKE.trans hED)
  · intro K hK hKE
    exact hGLoc K hK (hKE.trans hED)
  · intro ψ hψ hψE i
    have hpartialRestrict := pointwiseTerminalInteriors_integralRestrict hED ψ hψE
      (fun z => u z * GKEK.spacetimeMomentumPartial ψ i z) (by
        intro z hz
        have hpartial := pointwiseTerminalInteriors_momentumPartialFDeriv ψ
          (hψ.1.of_le (by simp)) z i
        have hfd : fderiv ℝ ψ z (0, GKEK.Phase.mk 0
            (EuclideanSpace.single i 1)) = 0 := by
          rw [fderiv_of_notMem_tsupport ℝ hz]
          simp
        rw [pointwiseTerminalInteriors_momentumPartialFDeriv ψ
          (hψ.1.of_le (by simp)) z i, hfd]
        simp)
    have htestRestrict := pointwiseTerminalInteriors_integralRestrict hED ψ hψE
      (fun z => G z i * ψ z) (by
        intro z hz
        have hψzero : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
        simp [hψzero])
    have hglobal := hweak ψ hψ (hψE.trans hED) i
    calc
      ∫ z in E, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume =
          ∫ z in D, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume :=
            hpartialRestrict.symm
      _ = -∫ z in D, G z i * ψ z ∂volume := hglobal
      _ = -∫ z in E, G z i * ψ z ∂volume := by rw [htestRestrict]

private theorem pointwiseTerminalInteriors_localEquationMono {d : ℕ}
    {D E : Set (ℝ × GKEK.Phase d)} (hED : E ⊆ D) (hEopen : IsOpen E)
    (γ ε : ℝ) (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (s u : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hEq : GKEK.KineticLocalWeakEquation D γ ε B s u G) :
    GKEK.KineticLocalWeakEquation E γ ε B s u G := by
  rcases hEq with ⟨hG, hBG, hs, hweak⟩
  refine ⟨pointwiseTerminalInteriors_weakGradientMono hED hEopen u G hG,
    hBG.mono_set hED, hs.mono_set hED, ?_⟩
  intro ψ hψ hψE
  have htransportRestrict := pointwiseTerminalInteriors_integralRestrict hED ψ hψE
    (fun z => u z * GKEK.kineticTransport ψ z) (by
      intro z hz
      have hderiv := GKEK.Internal.Wells.thermal_test_derivatives ψ hψ.1
      have hzdt : z ∉ tsupport (GKEK.dT ψ) := fun h => hz (hderiv.1.2 h)
      have hzq : z ∉ tsupport (GKEK.gradQ ψ) := fun h => hz (hderiv.2.1.2 h)
      have hdt : GKEK.dT ψ z = 0 := image_eq_zero_of_notMem_tsupport hzdt
      have hq : GKEK.gradQ ψ z = 0 := image_eq_zero_of_notMem_tsupport hzq
      have htzero : GKEK.kineticTransport ψ z = 0 := by
        rw [GKEK.kineticTransport, hdt, hq]
        simp
      simp [htzero])
  have hdiffusionRestrict := pointwiseTerminalInteriors_integralRestrict hED ψ hψE
    (fun z => inner ℝ (G z) (GKEK.gradP ψ z)) (by
      intro z hz
      have hgradZero : GKEK.gradP ψ z = 0 := by
        have hfd : fderiv ℝ ψ z = 0 := fderiv_of_notMem_tsupport ℝ hz
        ext i
        rw [pointwiseTerminalInteriors_gradPComponent ψ z i,
          pointwiseTerminalInteriors_momentumPartialFDeriv ψ
            (hψ.1.of_le (by simp)) z i, hfd]
        simp
      simp [hgradZero])
  have hsourceRestrict := pointwiseTerminalInteriors_integralRestrict hED ψ hψE
    (fun z => (inner ℝ (B z) (G z) + s z) * ψ z) (by
      intro z hz
      have hψzero : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [hψzero])
  rw [← htransportRestrict, ← hdiffusionRestrict, ← hsourceRestrict]
  exact hweak ψ hψ (hψE.trans hED)

private theorem pointwiseTerminalInteriors_equationSourceCongr {d : ℕ}
    {D : Set (ℝ × GKEK.Phase d)} (hD : IsOpen D)
    (γ ε : ℝ) (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (s s' u : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hEq : GKEK.KineticLocalWeakEquation D γ ε B s u G)
    (hsame : ∀ z ∈ D, s z = s' z) :
    GKEK.KineticLocalWeakEquation D γ ε B s' u G := by
  rcases hEq with ⟨hG, hBG, hs, hweak⟩
  have hsourceAE : s =ᵐ[volume.restrict D] s' := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
    exact hsame z hz
  have hs' : LocallyIntegrableOn s' D volume := hs.congr hsourceAE
  refine ⟨hG, hBG, hs', ?_⟩
  intro φ hφ hφD
  have hsource :
      ∫ z in D, (inner ℝ (B z) (G z) + s z) * φ z ∂volume =
        ∫ z in D, (inner ℝ (B z) (G z) + s' z) * φ z ∂volume := by
    apply setIntegral_congr_fun hD.measurableSet
    intro z hz
    simp [hsame z hz]
  rw [← hsource]
  exact hweak φ hφ hφD

private theorem pointwiseTerminalInteriors_penaltySourceA {d : ℕ}
    (A B : Set (GKEK.Phase d)) (k : ℝ) (u : GKEK.Phase d → ℝ)
    {x : GKEK.Phase d} (hx : x ∈ interior A) :
    k * A.indicator (fun _ => (1 : ℝ)) x -
        k * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x * u x =
      k * (1 - u x) := by
  have hxA : x ∈ A := interior_subset hx
  have hAind : A.indicator (fun _ => (1 : ℝ)) x = 1 :=
    Set.indicator_of_mem hxA _
  have hUnion : x ∈ interior A ∪ interior B := Or.inl hx
  have hUnionInd :
      (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x = 1 :=
    Set.indicator_of_mem hUnion _
  rw [hAind, hUnionInd]
  ring

private theorem pointwiseTerminalInteriors_penaltySourceB {d : ℕ}
    (A B : Set (GKEK.Phase d)) (hAB : Disjoint A B) (k : ℝ)
    (u : GKEK.Phase d → ℝ) {x : GKEK.Phase d} (hx : x ∈ interior B) :
    k * A.indicator (fun _ => (1 : ℝ)) x -
        k * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x * u x =
      -k * u x := by
  have hxB : x ∈ B := interior_subset hx
  have hxnotA : x ∉ A := by
    intro hxA
    exact Set.disjoint_left.mp hAB hxA hxB
  have hAind : A.indicator (fun _ => (1 : ℝ)) x = 0 :=
    Set.indicator_of_notMem hxnotA _
  have hUnion : x ∈ interior A ∪ interior B := Or.inr hx
  have hUnionInd :
      (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x = 1 :=
    Set.indicator_of_mem hUnion _
  rw [hAind, hUnionInd]
  ring

private theorem pointwiseTerminalInteriors_forwardStationaryLift {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (u r : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientOn Set.univ u G)
    (hEq : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε u r) :
    GKEK.KineticLocalWeakEquation Set.univ γ ε
      (fun z => -gradient U (-z.2.q) - γ • z.2.p)
      (fun z => r (GKEK.Internal.Cauchy.configurationReflection z.2))
      (fun z => u (GKEK.Internal.Cauchy.configurationReflection z.2))
      (fun z => G (GKEK.Internal.Cauchy.configurationReflection z.2)) := by
  have hsub := GKEK.Internal.Cauchy.kineticLocalEstimatesOperatorSubstitution
    U γ ε hγ hε
  rcases hsub with ⟨_, _, _, _, _, _, hbundle, _, _, _, _⟩
  have hglobal : LocallyLipschitzOn Set.univ U := locallyLipschitzOn_univ.mpr hUlip
  have hLip : LocallyLipschitzOn (GKEK.projQ (Set.univ : Set (GKEK.Phase d))) U := by
    exact hglobal.mono (by simp [GKEK.projQ])
  have hpackage := hbundle Set.univ isOpen_univ hLip u r hEq.2.1 hEq.2.2.1
  rcases hpackage with ⟨_, _, _, _, hforwardLift, hadjointLift⟩
  have hreflection (x : GKEK.Phase d) :
      GKEK.Internal.Cauchy.configurationReflection
        (GKEK.Internal.Cauchy.configurationReflection x) = x := by
    apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
    apply Prod.ext
    · simp [GKEK.Internal.Cauchy.configurationReflection, GKEK.Phase.mk,
        GKEK.Phase.q, GKEK.Phase.p, WithLp.equiv_apply, WithLp.ofLp_fst]
    · simp [GKEK.Internal.Cauchy.configurationReflection, GKEK.Phase.mk,
        GKEK.Phase.q, GKEK.Phase.p, WithLp.equiv_apply, WithLp.ofLp_snd]
  have hImage :
      GKEK.Internal.Cauchy.configurationReflection '' (Set.univ : Set (GKEK.Phase d)) =
        Set.univ := by
    ext x
    constructor
    · intro _
      exact Set.mem_univ _
    · intro _
      exact ⟨GKEK.Internal.Cauchy.configurationReflection x, Set.mem_univ _, hreflection x⟩
  have hImageExplicit :
      (fun x : GKEK.Phase d => GKEK.Phase.mk (-x.q) x.p) '' Set.univ = Set.univ := by
    ext x
    constructor
    · intro _
      exact Set.mem_univ _
    · intro _
      refine ⟨GKEK.Phase.mk (-x.q) x.p, Set.mem_univ _, ?_⟩
      simpa [GKEK.Internal.Cauchy.configurationReflection] using hreflection x
  simpa [hImageExplicit, GKEK.Internal.Cauchy.configurationReflection] using
    hforwardLift Set.univ isOpen_univ hLip u r G hG hEq Set.univ isOpen_univ

private theorem pointwiseTerminalInteriors_adjointStationaryLift {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (u r : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientOn Set.univ u G)
    (hEq : GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε u r) :
    GKEK.KineticLocalWeakEquation Set.univ γ ε
      (fun z => gradient U z.2.q - γ • z.2.p)
      (fun z => r z.2) (fun z => u z.2) (fun z => G z.2) := by
  have hsub := GKEK.Internal.Cauchy.kineticLocalEstimatesOperatorSubstitution
    U γ ε hγ hε
  rcases hsub with ⟨_, _, _, _, _, _, hbundle, _, _, _, _⟩
  have hglobal : LocallyLipschitzOn Set.univ U := locallyLipschitzOn_univ.mpr hUlip
  have hLip : LocallyLipschitzOn (GKEK.projQ (Set.univ : Set (GKEK.Phase d))) U := by
    exact hglobal.mono (by simp [GKEK.projQ])
  have hpackage := hbundle Set.univ isOpen_univ hLip u r hEq.2.1 hEq.2.2.1
  rcases hpackage with ⟨_, _, _, _, _, hadjointLift⟩
  simpa using hadjointLift Set.univ isOpen_univ u r G hG hLip hEq
    Set.univ isOpen_univ

private theorem pointwiseTerminalInteriors_globalErrorToAbsorption {d : ℕ}
    {D : Set (ℝ × GKEK.Phase d)} (hD : IsOpen D)
    (γ ε k : ℝ) (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (s e : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hEq : GKEK.KineticLocalWeakEquation Set.univ γ ε B s e G)
    (hs : ∀ z ∈ D, s z = -k * e z) :
    GKEK.KineticLocalWeakEquation D γ ε B (fun z => -k * e z) e G := by
  have hlocal := pointwiseTerminalInteriors_localEquationMono
    (D := Set.univ) (E := D) (subset_univ D) hD γ ε B s e G hEq
  exact pointwiseTerminalInteriors_equationSourceCongr hD γ ε B s
    (fun z => -k * e z) e G hlocal hs

private theorem pointwiseTerminalInteriors_adjointAErrorEquation {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ ε k : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (A B : Set (GKEK.Phase d)) (u : GKEK.Phase d → ℝ)
    (G : GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientOn Set.univ u G)
    (hEq : GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε u
      (fun x => k * A.indicator (fun _ => (1 : ℝ)) x -
        k * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x * u x))
    {D : Set (ℝ × GKEK.Phase d)} (hD : IsOpen D)
    (hDA : ∀ z ∈ D, z.2 ∈ interior A) :
    GKEK.KineticLocalWeakEquation D γ ε
      (fun z => gradient U z.2.q - γ • z.2.p)
      (fun z => -k * (1 - u z.2)) (fun z => 1 - u z.2)
      (fun z => -G z.2) := by
  let r : GKEK.Phase d → ℝ := fun x =>
    k * A.indicator (fun _ => (1 : ℝ)) x -
      k * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x * u x
  have hfull := pointwiseTerminalInteriors_adjointStationaryLift
    U hUlip γ ε hγ hε u r G hG (by simpa [r] using hEq)
  have herror := pointwiseTerminalInteriors_oneMinusEquation γ ε
    (fun z => gradient U z.2.q - γ • z.2.p)
    (fun z => r z.2) (fun z => u z.2) (fun z => G z.2) hfull
  apply pointwiseTerminalInteriors_globalErrorToAbsorption hD γ ε k
    (fun z => gradient U z.2.q - γ • z.2.p)
    (fun z => -r z.2) (fun z => 1 - u z.2) (fun z => -G z.2) herror
  intro z hz
  have hsource := pointwiseTerminalInteriors_penaltySourceA A B k u (hDA z hz)
  dsimp [r]
  rw [hsource]
  ring

private theorem pointwiseTerminalInteriors_adjointBErrorEquation {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ ε k : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (A B : Set (GKEK.Phase d)) (hAB : Disjoint A B)
    (u : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientOn Set.univ u G)
    (hEq : GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε u
      (fun x => k * A.indicator (fun _ => (1 : ℝ)) x -
        k * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x * u x))
    {D : Set (ℝ × GKEK.Phase d)} (hD : IsOpen D)
    (hDB : ∀ z ∈ D, z.2 ∈ interior B) :
    GKEK.KineticLocalWeakEquation D γ ε
      (fun z => gradient U z.2.q - γ • z.2.p)
      (fun z => -k * u z.2) (fun z => u z.2) (fun z => G z.2) := by
  let r : GKEK.Phase d → ℝ := fun x =>
    k * A.indicator (fun _ => (1 : ℝ)) x -
      k * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x * u x
  have hfull := pointwiseTerminalInteriors_adjointStationaryLift
    U hUlip γ ε hγ hε u r G hG (by simpa [r] using hEq)
  apply pointwiseTerminalInteriors_globalErrorToAbsorption hD γ ε k
    (fun z => gradient U z.2.q - γ • z.2.p)
    (fun z => r z.2) (fun z => u z.2) (fun z => G z.2) hfull
  intro z hz
  have hsource := pointwiseTerminalInteriors_penaltySourceB A B hAB k u (hDB z hz)
  dsimp [r]
  exact hsource

private theorem pointwiseTerminalInteriors_forwardAErrorEquation {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ ε k : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (A B : Set (GKEK.Phase d)) (u : GKEK.Phase d → ℝ)
    (G : GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientOn Set.univ u G)
    (hEq : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε u
      (fun x => k * A.indicator (fun _ => (1 : ℝ)) x -
        k * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x * u x))
    {D : Set (ℝ × GKEK.Phase d)} (hD : IsOpen D)
    (hDA : ∀ z ∈ D,
      GKEK.Internal.Cauchy.configurationReflection z.2 ∈ interior A) :
    GKEK.KineticLocalWeakEquation D γ ε
      (fun z => -gradient U (-z.2.q) - γ • z.2.p)
      (fun z => -k * (1 - u (GKEK.Internal.Cauchy.configurationReflection z.2)))
      (fun z => 1 - u (GKEK.Internal.Cauchy.configurationReflection z.2))
      (fun z => -G (GKEK.Internal.Cauchy.configurationReflection z.2)) := by
  let r : GKEK.Phase d → ℝ := fun x =>
    k * A.indicator (fun _ => (1 : ℝ)) x -
      k * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x * u x
  have hfull := pointwiseTerminalInteriors_forwardStationaryLift
    U hUlip γ ε hγ hε u r G hG (by simpa [r] using hEq)
  have herror := pointwiseTerminalInteriors_oneMinusEquation γ ε
    (fun z => -gradient U (-z.2.q) - γ • z.2.p)
    (fun z => r (GKEK.Internal.Cauchy.configurationReflection z.2))
    (fun z => u (GKEK.Internal.Cauchy.configurationReflection z.2))
    (fun z => G (GKEK.Internal.Cauchy.configurationReflection z.2)) hfull
  apply pointwiseTerminalInteriors_globalErrorToAbsorption hD γ ε k
    (fun z => -gradient U (-z.2.q) - γ • z.2.p)
    (fun z => -r (GKEK.Internal.Cauchy.configurationReflection z.2))
    (fun z => 1 - u (GKEK.Internal.Cauchy.configurationReflection z.2))
    (fun z => -G (GKEK.Internal.Cauchy.configurationReflection z.2)) herror
  intro z hz
  have hsource := pointwiseTerminalInteriors_penaltySourceA A B k u (hDA z hz)
  dsimp [r]
  rw [hsource]
  ring

private theorem pointwiseTerminalInteriors_forwardBErrorEquation {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ ε k : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (A B : Set (GKEK.Phase d)) (hAB : Disjoint A B)
    (u : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientOn Set.univ u G)
    (hEq : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε u
      (fun x => k * A.indicator (fun _ => (1 : ℝ)) x -
        k * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x * u x))
    {D : Set (ℝ × GKEK.Phase d)} (hD : IsOpen D)
    (hDB : ∀ z ∈ D,
      GKEK.Internal.Cauchy.configurationReflection z.2 ∈ interior B) :
    GKEK.KineticLocalWeakEquation D γ ε
      (fun z => -gradient U (-z.2.q) - γ • z.2.p)
      (fun z => -k * u (GKEK.Internal.Cauchy.configurationReflection z.2))
      (fun z => u (GKEK.Internal.Cauchy.configurationReflection z.2))
      (fun z => G (GKEK.Internal.Cauchy.configurationReflection z.2)) := by
  let r : GKEK.Phase d → ℝ := fun x =>
    k * A.indicator (fun _ => (1 : ℝ)) x -
      k * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x * u x
  have hfull := pointwiseTerminalInteriors_forwardStationaryLift
    U hUlip γ ε hγ hε u r G hG (by simpa [r] using hEq)
  apply pointwiseTerminalInteriors_globalErrorToAbsorption hD γ ε k
    (fun z => -gradient U (-z.2.q) - γ • z.2.p)
    (fun z => r (GKEK.Internal.Cauchy.configurationReflection z.2))
    (fun z => u (GKEK.Internal.Cauchy.configurationReflection z.2))
    (fun z => G (GKEK.Internal.Cauchy.configurationReflection z.2)) hfull
  intro z hz
  have hsource := pointwiseTerminalInteriors_penaltySourceB A B hAB k u (hDB z hz)
  dsimp [r]
  exact hsource

private theorem pointwiseTerminalInteriors_subsolutionCongrAE {d : ℕ}
    (D : Set (ℝ × GKEK.Phase d))
    (A : (ℝ × GKEK.Phase d) → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S : ℝ × GKEK.Phase d → ℝ)
    (u w : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hEq : u =ᵐ[volume.restrict D] w)
    (hsub : GKEK.WeakSubsolutionWithGradient D A B S w G) :
    GKEK.WeakSubsolutionWithGradient D A B S u G := by
  rcases hsub with ⟨hweak, hineq⟩
  rcases hweak with ⟨hD, hGmeas, hwloc, hGloc, hIBP⟩
  have hweak' : GKEK.HasWeakMomentumGradientSpacetimeOn D u G := by
    refine ⟨hD, hGmeas, ?_, hGloc, ?_⟩
    · intro K hK hKD
      have hEqK : u =ᵐ[volume.restrict K] w :=
        (Measure.absolutelyContinuous_of_le
          (Measure.restrict_mono_set volume hKD)).ae_eq hEq
      exact (memLp_congr_ae hEqK).2 (hwloc K hK hKD)
    · intro ψ hψ hψD i
      have hleft :
          (∫ z in D, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume) =
            ∫ z in D, w z * GKEK.spacetimeMomentumPartial ψ i z ∂volume := by
        apply integral_congr_ae
        filter_upwards [hEq] with z hz
        rw [hz]
      exact hleft.trans (hIBP ψ hψ hψD i)
  refine ⟨hweak', ?_⟩
  intro ψ hψ hψD hψnonneg
  have hleft :
      (∫ z in D, u z * GKEK.kineticTransport ψ z ∂volume) =
        ∫ z in D, w z * GKEK.kineticTransport ψ z ∂volume := by
    apply integral_congr_ae
    filter_upwards [hEq] with z hz
    rw [hz]
  rw [hleft]
  exact hineq ψ hψ hψD hψnonneg

private theorem pointwiseTerminalInteriors_openCylinder {d : ℕ}
    (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    IsOpen (GKEK.kineticOpenCylinder r hr z₀) := by
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Continuous (Prod.fst ∘
      (WithLp.homeomorphProd (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d) ∘ Prod.snd))
    exact continuous_fst.comp
      ((WithLp.homeomorphProd (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d)).continuous.comp continuous_snd)
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (Prod.snd ∘
      (WithLp.homeomorphProd (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d) ∘ Prod.snd))
    exact continuous_snd.comp
      ((WithLp.homeomorphProd (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d)).continuous.comp continuous_snd)
  have hqshift : Continuous
      (fun z : ℝ × GKEK.Phase d => z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p) :=
    (hq.sub continuous_const).sub ((continuous_fst.sub continuous_const).smul continuous_const)
  have hpshift : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p - z₀.2.p) :=
    hp.sub continuous_const
  unfold GKEK.kineticOpenCylinder
  rw [Set.ofPred_and, Set.ofPred_and, Set.ofPred_and]
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt (continuous_norm.comp hqshift) continuous_const).inter
        (isOpen_lt (continuous_norm.comp hpshift) continuous_const)))

private theorem pointwiseTerminalInteriors_openSubsetClosedCylinder {d : ℕ}
    (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    GKEK.kineticOpenCylinder r hr z₀ ⊆ GKEK.kineticCylinder r hr z₀ := by
  intro z hz
  exact ⟨hz.1, hz.2.1.le, hz.2.2.1, hz.2.2.2⟩

private theorem pointwiseTerminalInteriors_continuousLeOfAELeOnOpen
    {d : ℕ} {D : Set (ℝ × GKEK.Phase d)} (hD : IsOpen D)
    {f : ℝ × GKEK.Phase d → ℝ} {c : ℝ} {y : ℝ × GKEK.Phase d}
    (hy : y ∈ D) (hcont : ContinuousAt f y)
    (hae : ∀ᵐ x ∂(volume.restrict D), f x ≤ c) : f y ≤ c := by
  by_contra hnot
  have hlt : c < f y := lt_of_not_ge hnot
  have hDnhds : D ∈ 𝓝 y := hD.mem_nhds hy
  have hstrict : ∀ᶠ x in 𝓝 y, c < f x :=
    hcont.eventually (isOpen_Ioi.mem_nhds hlt)
  have hnhds : {x | x ∈ D ∧ c < f x} ∈ 𝓝 y := by
    filter_upwards [hDnhds, hstrict] with x hxD hxf
    exact ⟨hxD, hxf⟩
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨r, hr, hball⟩
  have hballPos : 0 < volume (Metric.ball y r) := by
    apply IsOpen.measure_pos volume Metric.isOpen_ball
    exact ⟨y, Metric.mem_ball_self hr⟩
  have hballSub : Metric.ball y r ⊆ {x | ¬ f x ≤ c} := by
    intro x hx
    exact not_le_of_gt (hball hx).2
  have hzero : (volume.restrict D) {x | ¬ f x ≤ c} = 0 := ae_iff.mp hae
  have hballD : Metric.ball y r ⊆ D := fun x hx => (hball hx).1
  have hballMeasure : (volume.restrict D) (Metric.ball y r) = volume (Metric.ball y r) := by
    rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr hballD]
  have hle : (volume.restrict D) (Metric.ball y r) ≤
      (volume.restrict D) {x | ¬ f x ≤ c} := measure_mono hballSub
  rw [hzero] at hle
  rw [hballMeasure] at hle
  exact (not_lt_of_ge hle) hballPos

private theorem pointwiseTerminalInteriors_localUpperPointwise {d : ℕ}
    (hd : 1 ≤ d) (r₁ r₀ γ ε M : ℝ)
    (hr₁ : 0 < r₁) (hr₀ : 0 < r₀) (hr : r₁ < r₀)
    (hγε : 0 < γ * ε) (hM : 0 ≤ M) (z₀ : ℝ × GKEK.Phase d)
    (τ : ℝ) (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (u : ℝ × GKEK.Phase d → ℝ) (hucont : Continuous u)
    (hBbound : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder r₀ hr₀ (z₀ + (τ, 0))), ‖B z‖ ≤ M)
    (hsub : GKEK.IsKineticCylinderUpperBoundSubsolution r₀ hr₀
      (z₀ + (τ, 0)) γ ε B u)
    (y : ℝ × GKEK.Phase d)
    (hy : y ∈ GKEK.kineticOpenCylinder r₁ hr₁ (z₀ + (τ, 0)))
    (L : ℝ) (hL : GKEK.Internal.Cauchy.localLpNorm u 2
      (GKEK.kineticCylinder r₀ hr₀ (z₀ + (τ, 0))) ≤ L) :
    ∃ C : ℝ, 0 < C ∧ u y ≤ C * L := by
  obtain ⟨C, hC, hupper⟩ := GKEK.Internal.Cauchy.kineticLocalUpper
    hd r₁ r₀ γ ε M hr₁ hr₀ hr hγε hM z₀
  have hupper := hupper τ B u hBbound hsub
  have hAEopen : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticOpenCylinder r₁ hr₁ (z₀ + (τ, 0))), u z ≤
        C * GKEK.Internal.Cauchy.localLpNorm u 2
          (GKEK.kineticCylinder r₀ hr₀ (z₀ + (τ, 0))) := by
    exact Filter.Eventually.filter_mono
      (MeasureTheory.ae_mono (Measure.restrict_mono_set volume
        (pointwiseTerminalInteriors_openSubsetClosedCylinder r₁ hr₁ (z₀ + (τ, 0))))) hupper
  have hpoint := pointwiseTerminalInteriors_continuousLeOfAELeOnOpen
    (pointwiseTerminalInteriors_openCylinder r₁ hr₁ (z₀ + (τ, 0))) hy
    (hucont.continuousAt) hAEopen
  refine ⟨C, hC, hpoint.trans ?_⟩
  exact mul_le_mul_of_nonneg_left hL (le_of_lt hC)

private theorem pointwiseTerminalInteriors_absorptionUpperSubsolution {d : ℕ}
    (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ ε k : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hk : 0 < k)
    (direction : GKEK.KineticOperatorDirection)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (u : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hBform : B = fun z =>
      if direction = .forward then -gradient U (-z.2.q) - γ • z.2.p
      else gradient U z.2.q - γ • z.2.p)
    (huCont : Continuous u)
    (huRange : ∀ z ∈ GKEK.kineticCylinder r hr z₀, 0 ≤ u z ∧ u z ≤ 1)
    (hEq : GKEK.KineticLocalWeakEquation (GKEK.kineticOpenCylinder r hr z₀)
      γ ε B (fun z => -k * u z) u G)
    (hB : GKEK.EssentiallyBoundedVectorOn volume
      (GKEK.kineticCylinder r hr z₀) B)
    (hG : MemLp G 2 (volume.restrict (GKEK.kineticCylinder r hr z₀))) :
    GKEK.IsKineticCylinderUpperBoundSubsolution r hr z₀ γ ε B u := by
  let Q := GKEK.kineticCylinder r hr z₀
  have hQmeas : MeasurableSet Q := by
    have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
      change Continuous (Prod.fst ∘ WithLp.homeomorphProd 2 _ _ ∘ Prod.snd)
      exact continuous_fst.comp ((WithLp.homeomorphProd 2 _ _).continuous.comp continuous_snd)
    have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
      change Continuous (Prod.snd ∘ WithLp.ofLp ∘ Prod.snd)
      exact continuous_snd.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp continuous_snd)
    have hqdist : Continuous (fun z : ℝ × GKEK.Phase d =>
        ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖) :=
      continuous_norm.comp ((hq.sub continuous_const).sub
        ((continuous_fst.sub continuous_const).smul continuous_const))
    have hpdist : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.p - z₀.2.p‖) :=
      continuous_norm.comp (hp.sub continuous_const)
    change MeasurableSet {z : ℝ × GKEK.Phase d | z₀.1-r^2 < z.1 ∧ z.1 ≤ z₀.1 ∧
      ‖z.2.q-z₀.2.q-(z.1-z₀.1) • z₀.2.p‖ < r^3 ∧ ‖z.2.p-z₀.2.p‖ < r}
    rw [Set.ofPred_and]
    exact (isOpen_lt continuous_const continuous_fst).measurableSet.inter
      ((isClosed_le continuous_fst continuous_const).measurableSet.inter
        ((isOpen_lt hqdist continuous_const).measurableSet.inter
          (isOpen_lt hpdist continuous_const).measurableSet))
  have huAE : ∀ᵐ z ∂volume.restrict Q, 0 ≤ u z := by
    filter_upwards [ae_restrict_mem hQmeas] with z hz
    exact (huRange z hz).1
  have huTop : GKEK.EssentiallyBoundedOn volume Q u := by
    unfold GKEK.EssentiallyBoundedOn
    apply memLp_top_of_bound (huCont.aestronglyMeasurable.restrict) 1
    filter_upwards [ae_restrict_mem hQmeas] with z hz
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(huRange z hz).1], by linarith [(huRange z hz).2]⟩
  have hc : GKEK.EssentiallyBoundedOn volume Q (fun _ : ℝ × GKEK.Phase d => k) := by
    unfold GKEK.EssentiallyBoundedOn
    apply memLp_top_of_bound (aestronglyMeasurable_const.restrict) k
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_pos hk]
  have hcNonneg : ∀ᵐ z ∂volume.restrict Q, 0 ≤ k := ae_of_all _ (fun _ => hk.le)
  have hUloc : LocallyLipschitzOn
      (GKEK.projQ ((if direction = .forward then
          (fun x : GKEK.Phase d => GKEK.Phase.mk (-x.q) x.p) else id) ''
        (Prod.snd '' GKEK.kineticOpenCylinder r hr z₀))) U := by
    exact hUlip.locallyLipschitzOn.mono (Set.subset_univ _)
  have htrunc := GKEK.Internal.Cauchy.kineticLocalEstimatesAdmissibleTruncations
    r hr z₀ U γ ε hγ hε direction B hBform hUloc hB
  rcases htrunc with ⟨hpositive, _⟩
  rcases hpositive (fun _ => k) u G hEq hc hcNonneg huAE huTop hG with
    ⟨⟨G₀, hweak, hG₀, _⟩, hlevels⟩
  have hEqAE : u =ᵐ[volume.restrict (GKEK.kineticOpenCylinder r hr z₀)]
      (fun z => max (u z) 0) := by
    apply (ae_restrict_iff'
      (pointwiseTerminalInteriors_openCylinder r hr z₀).measurableSet).2
    filter_upwards [] with z hz
    have hzQ : z ∈ Q := pointwiseTerminalInteriors_openSubsetClosedCylinder r hr z₀ hz
    exact (max_eq_left (huRange z hzQ).1).symm
  have hweakU := pointwiseTerminalInteriors_subsolutionCongrAE
    (GKEK.kineticOpenCylinder r hr z₀)
    (fun _ => (γ * ε) • ContinuousLinearMap.id ℝ (GKEK.Pos d)) B (fun _ => 0)
    u (fun z => max (u z) 0) G₀ hEqAE hweak
  refine ⟨huAE, G₀, hweakU, huTop, hG₀, hB, ?_⟩
  intro C hC
  obtain ⟨G_C, hweakC, hGC, _⟩ := hlevels C hC
  exact ⟨G_C, hweakC, hGC⟩

private def pointwiseTerminalInteriors_configurationReflectionLinIso (d : ℕ) :
    GKEK.Phase d ≃ₗᵢ[ℝ] GKEK.Phase d :=
  LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.neg ℝ)
    (LinearIsometryEquiv.refl ℝ (GKEK.Pos d))

private theorem pointwiseTerminalInteriors_configurationReflectionVolume {d : ℕ} :
    MeasurePreserving (GKEK.Internal.Cauchy.configurationReflection (d := d)) volume volume := by
  have h := LinearIsometryEquiv.measurePreserving
    (pointwiseTerminalInteriors_configurationReflectionLinIso d)
  convert h using 1
  funext x
  simp [pointwiseTerminalInteriors_configurationReflectionLinIso,
    GKEK.Internal.Cauchy.configurationReflection, GKEK.Phase.mk,
    GKEK.Phase.q, GKEK.Phase.p]

private theorem pointwiseTerminalInteriors_configurationReflectionInvolutive {d : ℕ}
    (x : GKEK.Phase d) :
    GKEK.Internal.Cauchy.configurationReflection
      (GKEK.Internal.Cauchy.configurationReflection x) = x := by
  apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
  apply Prod.ext
  · simp [GKEK.Internal.Cauchy.configurationReflection, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p, WithLp.equiv_apply, WithLp.ofLp_fst]
  · simp [GKEK.Internal.Cauchy.configurationReflection, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p, WithLp.equiv_apply, WithLp.ofLp_snd]

private def pointwiseTerminalInteriors_reflectedPotential {d : ℕ}
    (U : GKEK.Pos d → ℝ) : GKEK.Pos d → ℝ := fun q => U (-q)

private theorem pointwiseTerminalInteriors_configurationReflectionGibbs {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hUlip : LocallyLipschitz U) :
    MeasurePreserving (GKEK.Internal.Cauchy.configurationReflection (d := d))
      (GKEK.gibbs U ε)
      (GKEK.gibbs (pointwiseTerminalInteriors_reflectedPotential U) ε) := by
  let R : GKEK.Phase d → GKEK.Phase d := GKEK.Internal.Cauchy.configurationReflection
  let ρ : GKEK.Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)
  have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
    change Continuous (Prod.fst ∘ WithLp.homeomorphProd
      (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d))
    exact continuous_fst.comp
      (WithLp.homeomorphProd (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d)).continuous
  have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
    change Continuous (Prod.snd ∘ WithLp.homeomorphProd
      (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d))
    exact continuous_snd.comp
      (WithLp.homeomorphProd (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d)).continuous
  have hρ' : Measurable ρ := by
    dsimp [ρ, GKEK.gibbsDensity, GKEK.ham]
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (((hUlip.continuous.comp hq).add ((hp.norm.pow 2).div_const 2)).neg.div_const ε).measurable)
  have hR : Measurable R := by
    exact (pointwiseTerminalInteriors_configurationReflectionLinIso d).continuous.measurable
  have hvol := pointwiseTerminalInteriors_configurationReflectionVolume (d := d)
  have hdens (x : GKEK.Phase d) :
      ENNReal.ofReal (GKEK.gibbsDensity (pointwiseTerminalInteriors_reflectedPotential U)
        ε x) = ρ (R x) := by
    simp [ρ, pointwiseTerminalInteriors_reflectedPotential,
      GKEK.gibbsDensity, GKEK.ham, R,
      GKEK.Internal.Cauchy.configurationReflection, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p]
  refine ⟨hR, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hR hs]
  change (volume.withDensity ρ) (R ⁻¹' s) =
    (volume.withDensity (fun x => ENNReal.ofReal
      (GKEK.gibbsDensity (pointwiseTerminalInteriors_reflectedPotential U) ε x))) s
  rw [withDensity_apply ρ (hvol.measurable hs), withDensity_apply _ hs]
  calc
    (∫⁻ x in R ⁻¹' s, ρ x ∂volume) =
        ∫⁻ x in R ⁻¹' s, ρ (R (R x)) ∂volume := by
          apply setLIntegral_congr_fun (hvol.measurable hs)
          intro x hx
          change ρ x = ρ (R (R x))
          have hRR : R (R x) = x := by
            simpa [R] using pointwiseTerminalInteriors_configurationReflectionInvolutive x
          exact congrArg ρ hRR.symm
    _ = ∫⁻ x in s, ρ (R x) ∂volume := by
      simpa [Function.comp_def] using
        (hvol.setLIntegral_comp_preimage hs (hρ'.comp hR))
    _ = ∫⁻ x in s,
        ENNReal.ofReal (GKEK.gibbsDensity
          (pointwiseTerminalInteriors_reflectedPotential U) ε x) ∂volume := by
          apply setLIntegral_congr_fun hs
          intro x hx
          exact hdens x

private theorem pointwiseTerminalInteriors_eLpNormToRealSqrt
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ)
    (hf : MemLp f (2 : ℝ≥0∞) μ) :
    (eLpNorm f (2 : ℝ≥0∞) μ).toReal = Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal
    (p := (2 : ℝ≥0∞)) (by norm_num) (by simp) hf.aestronglyMeasurable,
    Real.sqrt_eq_rpow]
  congr 1
  · apply integral_congr_ae
    filter_upwards [] with x
    simp [Real.norm_eq_abs]
  · norm_num

private theorem pointwiseTerminalInteriors_timeLiftENorm {d : ℕ}
    (J : Set ℝ) (hJ : (volume.restrict J) Set.univ = 1)
    (μ : Measure (GKEK.Phase d)) (f : GKEK.Phase d → ℝ)
    [SFinite μ] (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun z : ℝ × GKEK.Phase d => f z.2) 2
      ((volume.restrict J).prod μ) = eLpNorm f 2 μ := by
  have hprod : AEStronglyMeasurable (fun z : ℝ × GKEK.Phase d => f z.2)
      ((volume.restrict J).prod μ) := hf.comp_snd
  have hlin : (∫⁻ z : ℝ × GKEK.Phase d, ‖f z.2‖ₑ ^ (2 : ℝ)
      ∂(volume.restrict J).prod μ) =
      (volume.restrict J) Set.univ * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
    simpa using (lintegral_prod_mul (μ := volume.restrict J) (ν := μ)
      (f := fun _ : ℝ => (1 : ℝ≥0∞)) (g := fun x : GKEK.Phase d => ‖f x‖ₑ ^ (2 : ℝ))
      aemeasurable_const (hf.eNorm.pow_const (2 : ℝ)))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hprod,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hf]
  simp only [ENNReal.toReal_ofNat]
  rw [hlin, hJ]
  norm_num

private theorem pointwiseTerminalInteriors_localUpperPointwiseFixed {d : ℕ}
    (r₁ : ℝ) (hr₁ : 0 < r₁) (z₀ : ℝ × GKEK.Phase d)
    {D : Set (ℝ × GKEK.Phase d)} (hD : IsOpen D)
    {u : ℝ × GKEK.Phase d → ℝ} {C : ℝ} {y : ℝ × GKEK.Phase d}
    (hy : y ∈ D) (hu : Continuous u)
    (hae : ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r₁ hr₁ z₀), u z ≤ C)
    (hsub : D ⊆ GKEK.kineticCylinder r₁ hr₁ z₀) : u y ≤ C := by
  have hae' : ∀ᵐ z ∂volume.restrict D, u z ≤ C := by
    exact Filter.Eventually.filter_mono
      (MeasureTheory.ae_mono (Measure.restrict_mono_set volume hsub)) hae
  exact pointwiseTerminalInteriors_continuousLeOfAELeOnOpen hD hy
    (hu.continuousAt) hae'

private theorem pointwiseTerminalInteriors_driftCompactBound {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ : ℝ) (hγ : 0 < γ) (direction : GKEK.KineticOperatorDirection) :
    ∀ K : Set (ℝ × GKEK.Phase d), IsCompact K →
      ∃ M : ℝ, 0 ≤ M ∧
        GKEK.EssentiallyBoundedVectorOn volume K
          (fun z => if direction = .forward then
            -gradient U (-z.2.q) - γ • z.2.p
          else gradient U z.2.q - γ • z.2.p) ∧
        ∀ᵐ z ∂volume.restrict K,
          ‖(if direction = .forward then
            -gradient U (-z.2.q) - γ • z.2.p
          else gradient U z.2.q - γ • z.2.p)‖ ≤ M := by
  intro K hK
  have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous (Prod.fst ∘ WithLp.homeomorphProd
      (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d))
    exact continuous_fst.comp
      (WithLp.homeomorphProd (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d)).continuous
  have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
    change Continuous (Prod.snd ∘ WithLp.homeomorphProd
      (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d))
    exact continuous_snd.comp
      (WithLp.homeomorphProd (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d)).continuous
  let Q : Set (GKEK.Pos d) := GKEK.Phase.q '' (Prod.snd '' K)
  have hQcompact : IsCompact Q := (hK.image continuous_snd).image hq
  let Qall := Q ∪ (fun q : GKEK.Pos d => -q) '' Q
  have hQall : IsCompact Qall := hQcompact.union (hQcompact.image continuous_neg)
  obtain ⟨Cgrad, hCgrad⟩ := GKEK.Internal.Cauchy.exists_norm_gradient_le_on_compact
    U Set.univ Qall isOpen_univ hQall (Set.subset_univ _) 
    (locallyLipschitzOn_univ.mpr hUlip)
  have hPcont : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.p‖) :=
    continuous_norm.comp (hp.comp continuous_snd)
  obtain ⟨P, hP⟩ := hK.bddAbove_image hPcont.continuousOn
  let P' := max P 0
  have hP' : ∀ z ∈ K, ‖z.2.p‖ ≤ P' := by
    intro z hz
    exact (hP ⟨z, hz, rfl⟩).trans (le_max_left P 0)
  have hgradQ (z : ℝ × GKEK.Phase d) (hz : z ∈ K) :
      ‖gradient U z.2.q‖ ≤ Cgrad := by
    apply hCgrad
    exact Or.inl ⟨z.2, ⟨z, hz, rfl⟩, rfl⟩
  have hgradNegQ (z : ℝ × GKEK.Phase d) (hz : z ∈ K) :
      ‖gradient U (-z.2.q)‖ ≤ Cgrad := by
    apply hCgrad
    exact Or.inr ⟨z.2.q, ⟨z.2, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
  let M : ℝ := Cgrad + γ * P'
  have hM : 0 ≤ M := by
    dsimp [M]
    exact add_nonneg Cgrad.2 (mul_nonneg hγ.le (le_max_right P 0))
  have hpoint : ∀ z ∈ K,
      ‖(if direction = .forward then
        -gradient U (-z.2.q) - γ • z.2.p
      else gradient U z.2.q - γ • z.2.p)‖ ≤ M := by
    intro z hz
    have hpz := hP' z hz
    by_cases hdir : direction = .forward
    · simp only [hdir]
      calc
        ‖-gradient U (-z.2.q) - γ • z.2.p‖ ≤
            ‖-gradient U (-z.2.q)‖ + ‖γ • z.2.p‖ := norm_sub_le _ _
        _ = ‖gradient U (-z.2.q)‖ + γ * ‖z.2.p‖ := by
          rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hγ]
        _ ≤ Cgrad + γ * P' := add_le_add (hgradNegQ z hz)
          (mul_le_mul_of_nonneg_left hpz hγ.le)
        _ = M := rfl
    · simp only [hdir]
      calc
        ‖gradient U z.2.q - γ • z.2.p‖ ≤
            ‖gradient U z.2.q‖ + ‖γ • z.2.p‖ := norm_sub_le _ _
        _ = ‖gradient U z.2.q‖ + γ * ‖z.2.p‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hγ]
        _ ≤ Cgrad + γ * P' := add_le_add (hgradQ z hz)
          (mul_le_mul_of_nonneg_left hpz hγ.le)
        _ = M := rfl
  have hLip : LocallyLipschitzOn
      (GKEK.Phase.q '' (Prod.snd '' (Set.univ : Set (ℝ × GKEK.Phase d)))) U :=
    (locallyLipschitzOn_univ.mpr hUlip).mono (Set.subset_univ _)
  have hDrift := GKEK.Internal.Cauchy.kineticLocalEstimatesOperatorSubstitution_compactDriftBounds
    (Set.univ : Set (ℝ × GKEK.Phase d)) isOpen_univ U γ hLip
  have hReflectUniv : K ⊆
      GKEK.Internal.Cauchy.spacetimeConfigurationReflection '' Set.univ := by
    intro z hz
    exact ⟨GKEK.Internal.Cauchy.spacetimeConfigurationReflection z, Set.mem_univ _, by
      change (z.1, GKEK.Internal.Cauchy.configurationReflection
        (GKEK.Internal.Cauchy.configurationReflection z.2)) = (z.1, z.2)
      exact congrArg (fun x => (z.1, x))
        (pointwiseTerminalInteriors_configurationReflectionInvolutive z.2)⟩
  have hEssential : GKEK.EssentiallyBoundedVectorOn volume K
      (fun z => if direction = .forward then
        -gradient U (-z.2.q) - γ • z.2.p
      else gradient U z.2.q - γ • z.2.p) := by
    by_cases hdir : direction = .forward
    · simpa [hdir] using hDrift.1 K hK hReflectUniv
    · simpa [hdir] using hDrift.2 K hK (Set.subset_univ _)
  have hbound : ∀ᵐ z ∂volume.restrict K,
      ‖(if direction = .forward then
        -gradient U (-z.2.q) - γ • z.2.p
      else gradient U z.2.q - γ • z.2.p)‖ ≤ M := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact hpoint z hz
  exact ⟨M, hM, hEssential, hbound⟩

set_option maxHeartbeats 400000 in
-- The compact-cylinder cover and finite maximum require the higher reduction budget.
set_option linter.style.haveILetI false in
private theorem pointwiseTerminalInteriors_localEnergyUpperBound {d : ℕ}
    (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (Udrift : GKEK.Pos d → ℝ) (hdriftlip : LocallyLipschitz Udrift)
    (direction : GKEK.KineticOperatorDirection)
    (γ ε Cε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (E : Set (GKEK.Phase d)) (hE : IsOpen E)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hBform : B = fun z =>
      if direction = .forward then -gradient Udrift (-z.2.q) - γ • z.2.p
      else gradient Udrift z.2.q - γ • z.2.p)
    (w : ℝ → GKEK.Phase d → ℝ) (G : ℝ → GKEK.Phase d → GKEK.Pos d)
    (hwcont : ∀ k, 0 < k → Continuous (w k))
    (hwrange : ∀ k, 0 < k → ∀ x, 0 ≤ w k x ∧ w k x ≤ 1)
    (hGmem : ∀ k, 0 < k → MemLp (G k) 2 (GKEK.gibbs U ε))
    (henergy : ∀ k, 0 < k →
      ∫ x in E, (w k x) ^ 2 ∂GKEK.gibbs U ε ≤ Cε / k)
    (hBcompact : ∀ K : Set (ℝ × GKEK.Phase d), IsCompact K →
      ∃ M : ℝ, 0 ≤ M ∧ GKEK.EssentiallyBoundedVectorOn volume K B ∧
        ∀ᵐ z ∂volume.restrict K, ‖B z‖ ≤ M)
    (hlocal : ∀ k, 0 < k → ∀ D : Set (ℝ × GKEK.Phase d), IsOpen D →
      (∀ z ∈ D, z.2 ∈ E) →
      GKEK.KineticLocalWeakEquation D γ ε B
        (fun z => -k * w k z.2) (fun z => w k z.2) (fun z => G k z.2)) :
    ∀ K, IsCompact K → K ⊆ E →
      ∃ C_K : ℝ, 0 ≤ C_K ∧
        ∀ k, 0 < k → ∀ x, x ∈ K → |w k x| ≤ C_K * Real.sqrt (Cε / k) := by
  intro K hK hKE
  let hconf : GKEK.Internal.Cauchy.QuadraticallyConfined U := by
    rcases hUconf with ⟨c, hc, C, hC, hbound⟩
    exact ⟨c, C, hc, hC, hbound⟩
  have hmass : GKEK.gibbs U ε Set.univ < ⊤ := by
    simpa [GKEK.gibbsTotalMass] using
      (GKEK.Internal.Cauchy.kineticDivergenceFiniteWeight
        hd U ε hε hUlip hU0 hconf).1
  letI instPointwiseTerminalInteriorsGibbsFinite :
      IsFiniteMeasure (GKEK.gibbs U ε) := ⟨hmass⟩
  obtain ⟨δE, hδE, hδEsub⟩ := hK.exists_cthickening_subset_open hE hKE
  obtain ⟨δC, hδC, hδCcompact⟩ := hK.exists_isCompact_cthickening
  let δ := min δE δC
  have hδ : 0 < δ := lt_min hδE hδC
  let K' : Set (GKEK.Phase d) := Metric.cthickening δ K
  have hK'sub : K' ⊆ E :=
    (Metric.cthickening_mono (min_le_left _ _) K).trans hδEsub
  have hK'compact : IsCompact K' := hδCcompact.of_isClosed_subset
    Metric.isClosed_cthickening (Metric.cthickening_mono (min_le_right _ _) K)
  obtain ⟨a, _, ha, _, hρ⟩ :=
    GKEK.Internal.Cauchy.gibbsDensityLocalBounds U ε hε hUlip K' hK'compact
  let c : ℝ≥0∞ := (ENNReal.ofReal a)⁻¹
  have hc : c ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr ha).ne'
  let ρ : GKEK.Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)
  have hpoint : (fun _ : GKEK.Phase d => (1 : ℝ≥0∞)) ≤ᵐ[volume.restrict K']
      (fun x => c * ρ x) := by
    filter_upwards [ae_restrict_mem hK'compact.measurableSet] with x hx
    have hmr : ENNReal.ofReal a ≤ ENNReal.ofReal (GKEK.gibbsDensity U ε x) :=
      ENNReal.ofReal_le_ofReal (hρ x hx).1
    dsimp [c, ρ]
    calc
      1 = ENNReal.ofReal a * (ENNReal.ofReal a)⁻¹ := by
        rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (GKEK.gibbsDensity U ε x) * (ENNReal.ofReal a)⁻¹ := by gcongr
      _ = (ENNReal.ofReal a)⁻¹ * ENNReal.ofReal (GKEK.gibbsDensity U ε x) := by rw [mul_comm]
  have hwith := withDensity_mono (μ := volume.restrict K') hpoint
  have hwith' : volume.restrict K' ≤
      (volume.restrict K').withDensity (fun x => c * ρ x) := by simpa using hwith
  have hscale := withDensity_smul' (μ := volume.restrict K') c ρ hc
  rw [show (fun x => c * ρ x) = c • ρ by rfl, hscale] at hwith'
  have hrestrict : (volume.restrict K').withDensity ρ =
      (GKEK.gibbs U ε).restrict K' := by
    dsimp [ρ, GKEK.gibbs, GKEK.gibbsDensity]
    rw [restrict_withDensity hK'compact.measurableSet]
  have hspace : volume.restrict K' ≤ c • (GKEK.gibbs U ε).restrict K' := by
    rw [hrestrict] at hwith'
    simpa [c] using hwith'
  let J : Set ℝ := Set.Icc (-1) 0
  have hJmass : (volume.restrict J) Set.univ = 1 := by simp [J]
  have hJvol : volume J = 1 := by simp [J]
  let Rbox : Set (ℝ × GKEK.Phase d) := J ×ˢ K'
  have hRboxcompact : IsCompact Rbox := isCompact_Icc.prod hK'compact
  obtain ⟨M, hM, hBrect, hBrectBound⟩ := hBcompact Rbox hRboxcompact
  have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
    change Continuous (Prod.snd ∘ (WithLp.homeomorphProd
      (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d)))
    exact continuous_snd.comp
      (WithLp.homeomorphProd (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d)).continuous
  obtain ⟨P, hP⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : GKEK.Pos d)).mp
      (hK.image hp).isBounded
  let P' := max P 0
  have hP' : ∀ x ∈ K, ‖x.p‖ ≤ P' := by
    intro x hx
    have hp' : ‖x.p‖ ≤ P := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hP ⟨x, hx, rfl⟩
    exact hp'.trans (le_max_left P 0)
  let r₀ := min (1 / 2 : ℝ) (δ / (2 * (2 + P')))
  have hr₀ : 0 < r₀ := lt_min (by norm_num) (div_pos hδ (by positivity))
  have hr₀one : r₀ < 1 := by
    dsimp [r₀]
    exact (min_le_left _ _).trans_lt (by norm_num)
  let r₁ := r₀ / 2
  have hr₁ : 0 < r₁ := by dsimp [r₁]; linarith
  have hr₁r₀ : r₁ < r₀ := by dsimp [r₁]; linarith
  have hradius : r₀ * (2 + P') ≤ δ := by
    dsimp [r₀]
    have hmin : min (1 / 2 : ℝ) (δ / (2 * (2 + P'))) ≤
        δ / (2 * (2 + P')) := min_le_right _ _
    calc
      min (1 / 2 : ℝ) (δ / (2 * (2 + P'))) * (2 + P') ≤
          (δ / (2 * (2 + P'))) * (2 + P') := mul_le_mul_of_nonneg_right hmin (by positivity)
      _ = δ / 2 := by
        have hden : 2 + P' ≠ 0 := by positivity
        field_simp [hden]
      _ ≤ δ := by linarith
  have hprodMeasure : (volume.restrict J).prod (volume.restrict K') ≤
      c • ((volume.restrict J).prod ((GKEK.gibbs U ε).restrict K')) := by
    calc
      (volume.restrict J).prod (volume.restrict K') ≤
          (volume.restrict J).prod (c • (GKEK.gibbs U ε).restrict K') :=
            Measure.prod_mono le_rfl hspace
      _ = c • ((volume.restrict J).prod ((GKEK.gibbs U ε).restrict K')) :=
            Measure.prod_smul_right c
  have hrectMeasure : volume.restrict (J ×ˢ K') =
      (volume.restrict J).prod (volume.restrict K') := by
    rw [Measure.volume_eq_prod]
    exact (Measure.prod_restrict J K').symm
  let V : K → Set (GKEK.Phase d) := fun x =>
    {y | (-((r₁ ^ 2) / 2), y) ∈ GKEK.kineticOpenCylinder r₁ hr₁
      (0, GKEK.Phase.mk (x.1.q + (r₁ ^ 2 / 2) • x.1.p) x.1.p)}
  have hVopen (x : K) : IsOpen (V x) := by
    apply (pointwiseTerminalInteriors_openCylinder r₁ hr₁
      (0, GKEK.Phase.mk (x.1.q + (r₁ ^ 2 / 2) • x.1.p) x.1.p)).preimage
    exact continuous_const.prodMk continuous_id
  have hVcover : K ⊆ ⋃ x, V x := by
    intro x hx
    rw [Set.mem_iUnion]
    refine ⟨⟨x, hx⟩, ?_⟩
    dsimp [V]
    have htime₁ : -r₁ ^ 2 < -r₁ ^ 2 / 2 := by nlinarith
    have htime₂ : -r₁ ^ 2 / 2 < 0 := by nlinarith
    simp only [GKEK.kineticOpenCylinder, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith [htime₁]
    · nlinarith [htime₂]
    · simpa [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
        WithLp.ofLp_fst, WithLp.ofLp_snd] using (pow_pos hr₁ 3)
    · simpa [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
        WithLp.ofLp_fst, WithLp.ofLp_snd] using hr₁
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover V hVopen hVcover
  classical
  have hcenter (x : K) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ k, 0 < k → ∀ y, y ∈ V x → |w k y| ≤ C * Real.sqrt (Cε / k) := by
    let τ : ℝ := r₁ ^ 2 / 2
    let xc : GKEK.Phase d := GKEK.Phase.mk (x.1.q + τ • x.1.p) x.1.p
    let Q : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder r₀ hr₀ (0, xc)
    have hQphase : ∀ z ∈ Q, z.2 ∈ K' := by
      intro z hz
      have htime : |z.1 + τ| ≤ r₀ ^ 2 := by
        rw [abs_le]
        constructor
        · have := hz.1
          dsimp [Q] at this
          dsimp [τ]
          nlinarith [hr₀one.le]
        · have := hz.2.1
          dsimp [Q] at this
          dsimp [τ]
          nlinarith [hr₀one.le]
      have hqsmall := hz.2.2.1
      have hpsmall := hz.2.2.2
      have hqidentity : z.2.q - x.1.q =
          (z.2.q - xc.q - z.1 • xc.p) + (z.1 + τ) • x.1.p := by
        dsimp [xc, τ, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
        module
      have hqdiff : ‖z.2.q - x.1.q‖ ≤ r₀ ^ 3 + r₀ ^ 2 * P' := by
        rw [hqidentity]
        calc
          ‖(z.2.q - xc.q - z.1 • xc.p) + (z.1 + τ) • x.1.p‖ ≤
              ‖z.2.q - xc.q - z.1 • xc.p‖ + ‖(z.1 + τ) • x.1.p‖ := norm_add_le _ _
          _ ≤ r₀ ^ 3 + r₀ ^ 2 * P' := by
            rw [norm_smul]
            have hpbound := hP' x.1 x.2
            have htime' : ‖z.1 + τ‖ * ‖x.1.p‖ ≤ r₀ ^ 2 * P' :=
              mul_le_mul htime hpbound (norm_nonneg _) (by positivity)
            have hqsmall' : ‖z.2.q - xc.q - z.1 • xc.p‖ ≤ r₀ ^ 3 := by
              simpa [Q] using hqsmall.le
            exact add_le_add hqsmall' htime'
      have hpdiff : ‖z.2.p - x.1.p‖ ≤ r₀ := by
        have hp' : ‖z.2.p - x.1.p‖ < r₀ := by
          simpa [xc, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hpsmall
        exact hp'.le
      have hnorm : ‖z.2 - x.1‖ ^ 2 =
          ‖z.2.q - x.1.q‖ ^ 2 + ‖z.2.p - x.1.p‖ ^ 2 := by
        simpa [GKEK.Phase.q, GKEK.Phase.p] using
          (WithLp.prod_norm_sq_eq_of_L2 (z.2 - x.1))
      have hqbound : r₀ ^ 3 + r₀ ^ 2 * P' ≤ r₀ * (1 + P') := by
        have h2 : r₀ ^ 2 ≤ r₀ := by nlinarith [hr₀.le, hr₀one.le]
        have h3 : r₀ ^ 3 ≤ r₀ := by nlinarith [hr₀.le, hr₀one.le]
        calc
          r₀ ^ 3 + r₀ ^ 2 * P' ≤ r₀ + r₀ * P' :=
            add_le_add h3 (mul_le_mul_of_nonneg_right h2 (le_max_right P 0))
          _ = r₀ * (1 + P') := by ring
      have hphase : dist z.2 x.1 ≤ r₀ * (2 + P') := by
        rw [dist_eq_norm]
        have hsum : ‖z.2 - x.1‖ ≤ ‖z.2.q - x.1.q‖ + ‖z.2.p - x.1.p‖ := by
          have hmul : 0 ≤ ‖z.2.q - x.1.q‖ * ‖z.2.p - x.1.p‖ :=
            mul_nonneg (norm_nonneg _) (norm_nonneg _)
          have hsquares : ‖z.2 - x.1‖ ^ 2 ≤
              (‖z.2.q - x.1.q‖ + ‖z.2.p - x.1.p‖) ^ 2 := by
            rw [hnorm]
            nlinarith
          exact (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp
            hsquares
        calc
          ‖z.2 - x.1‖ ≤ ‖z.2.q - x.1.q‖ + ‖z.2.p - x.1.p‖ := hsum
          _ ≤ r₀ * (1 + P') + r₀ := add_le_add (le_trans hqdiff hqbound) hpdiff
          _ = r₀ * (2 + P') := by ring
      exact Metric.mem_cthickening_of_dist_le z.2 x.1 δ K x.2
        (le_trans hphase hradius)
    have hQrect : Q ⊆ Set.Icc (-1) 0 ×ˢ K' := by
      intro z hz
      constructor
      · constructor
        · have := hz.1
          have htime : -r₀ ^ 2 < z.1 := by simpa using this
          have hr : -1 ≤ -r₀ ^ 2 := by nlinarith [hr₀one.le]
          exact le_trans hr htime.le
        · exact hz.2.1
      · exact hQphase z hz
    have hQopen : IsOpen (GKEK.kineticOpenCylinder r₀ hr₀ (0, xc)) :=
      pointwiseTerminalInteriors_openCylinder r₀ hr₀ (0, xc)
    have hDE : ∀ z ∈ GKEK.kineticOpenCylinder r₀ hr₀ (0, xc), z.2 ∈ E := by
      intro z hz
      apply hK'sub
      exact hQphase z
        (pointwiseTerminalInteriors_openSubsetClosedCylinder r₀ hr₀ (0, xc) hz)
    have hBbound : ∀ᵐ z ∂volume.restrict Q, ‖B z‖ ≤ max M 0 := by
      have hmono := MeasureTheory.ae_mono (Measure.restrict_mono_set volume hQrect)
      exact Filter.Eventually.filter_mono hmono
        (hBrectBound.mono fun z hz => le_trans hz (le_max_left M 0))
    have hBsub : GKEK.EssentiallyBoundedVectorOn volume Q B := by
      change MemLp B ⊤ (volume.restrict Q)
      have hBrect' : MemLp B ⊤ (volume.restrict Rbox) := by
        change GKEK.EssentiallyBoundedVectorOn volume Rbox B at hBrect
        exact hBrect
      exact hBrect'.mono_measure (Measure.restrict_mono_set volume hQrect)
    have hBsmall : ∀ᵐ z ∂volume.restrict Q, ‖B z‖ ≤ max M 0 := hBbound
    have hshift : (-r₁ ^ 2 / 2, xc) + (r₁ ^ 2 / 2, (0 : GKEK.Phase d)) =
        (0, xc) := by
      apply Prod.ext
      · simp only [Prod.fst_add]
        ring
      · simp
    have hBsmall' : ∀ᵐ z ∂volume.restrict
        (GKEK.kineticCylinder r₀ hr₀ ((-r₁ ^ 2 / 2, xc) + (r₁ ^ 2 / 2, 0))),
        ‖B z‖ ≤ max M 0 := by simpa [hshift] using hBsmall
    have hupper := GKEK.Internal.Cauchy.kineticLocalUpper hd r₁ r₀ γ ε (max M 0)
      hr₁ hr₀ hr₁r₀ (mul_pos hγ hε) (le_max_right _ _) (-r₁ ^ 2 / 2, xc)
    obtain ⟨Cup, hCup, hCupUpper⟩ := hupper
    refine ⟨Cup * (c ^ (1 / (2 : ℝ≥0∞)).toReal).toReal,
      mul_nonneg hCup.le (ENNReal.toReal_nonneg), ?_⟩
    intro k hk y hy
    have hwtop : MemLp (w k) ⊤ (GKEK.gibbs U ε) := by
      apply memLp_top_of_bound (hwcont k hk).aestronglyMeasurable 1
      filter_upwards [] with x
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hwrange k hk x).1], by linarith [(hwrange k hk x).2]⟩
    have hwmem : MemLp (w k) 2 (GKEK.gibbs U ε) :=
      hwtop.mono_exponent (by norm_num)
    have hwmemK : MemLp (w k) 2 ((GKEK.gibbs U ε).restrict K') := hwmem.restrict K'
    have hGmemK : MemLp (G k) 2 ((GKEK.gibbs U ε).restrict K') :=
      (hGmem k hk).restrict K'
    letI instPointwiseTerminalInteriorsGibbsRestrictedSFinite :
        SFinite ((GKEK.gibbs U ε).restrict K') := by infer_instance
    have hwint := hwmem.integrable_sq
    have hwintE : Integrable (fun x => (w k x) ^ 2)
        ((GKEK.gibbs U ε).restrict E) := hwint.mono_measure Measure.restrict_le_self
    have henergyK : ∫ x in K', (w k x) ^ 2 ∂GKEK.gibbs U ε ≤ Cε / k := by
      calc
        (∫ x in K', (w k x) ^ 2 ∂GKEK.gibbs U ε) ≤
            ∫ x in E, (w k x) ^ 2 ∂GKEK.gibbs U ε := by
              apply integral_mono_measure (Measure.restrict_mono_set _ hK'sub)
                (ae_of_all _ (fun x => sq_nonneg (w k x))) hwintE
        _ ≤ Cε / k := henergy k hk
    have hLpK : (eLpNorm (w k) 2 ((GKEK.gibbs U ε).restrict K')).toReal ≤
        Real.sqrt (Cε / k) := by
      rw [pointwiseTerminalInteriors_eLpNormToRealSqrt _ _ hwmemK]
      exact Real.sqrt_le_sqrt henergyK
    have hGvolK : MemLp (G k) 2 (volume.restrict K') :=
      (hGmemK.smul_measure hc).mono_measure hspace
    have hGprod : MemLp (fun z : ℝ × GKEK.Phase d => (G k) z.2) 2
        ((volume.restrict J).prod (volume.restrict K')) :=
      hGvolK.comp_snd (volume.restrict J)
    have hGrect : MemLp (fun z : ℝ × GKEK.Phase d => (G k) z.2) 2
        (volume.restrict (J ×ˢ K')) := by
      rw [hrectMeasure]
      exact hGprod
    have hGQ : MemLp (fun z : ℝ × GKEK.Phase d => (G k) z.2) 2
        (volume.restrict Q) :=
      hGrect.mono_measure (Measure.restrict_mono_set volume hQrect)
    have heq := hlocal k hk _ hQopen hDE
    have huRange : ∀ z ∈ Q, 0 ≤ w k z.2 ∧ w k z.2 ≤ 1 :=
      fun z _ => hwrange k hk z.2
    have hsub := pointwiseTerminalInteriors_absorptionUpperSubsolution r₀ hr₀ (0, xc)
      Udrift hdriftlip γ ε k hγ hε hk direction B (fun z => w k z.2)
      (fun z => (G k) z.2) hBform ((hwcont k hk).comp continuous_snd)
      huRange heq hBsub hGQ
    have hsub' : GKEK.IsKineticCylinderUpperBoundSubsolution r₀ hr₀
        ((-r₁ ^ 2 / 2, xc) + (r₁ ^ 2 / 2, 0)) γ ε B (fun z => w k z.2) := by
      simpa [hshift] using hsub
    have hupperQ := hCupUpper (r₁ ^ 2 / 2) B (fun z => w k z.2) hBsmall' hsub'
    have hupperQ' := by simpa only [hshift] using hupperQ
    let u : ℝ × GKEK.Phase d → ℝ := fun z => w k z.2
    have hlocLp : GKEK.Internal.Cauchy.localLpNorm u 2 Q ≤
        ((c ^ (1 / (2 : ℝ≥0∞)).toReal).toReal) *
          Real.sqrt (Cε / k) := by
      let μ := GKEK.gibbs U ε
      have hmeasure : volume.restrict Q ≤
          c • ((volume.restrict (Set.Icc (-1 : ℝ) 0)).prod (μ.restrict K')) := by
        rw [Measure.volume_eq_prod]
        calc
          (volume.prod volume).restrict Q ≤
              (volume.prod volume).restrict (Set.Icc (-1 : ℝ) 0 ×ˢ K') :=
            Measure.restrict_mono_set _ hQrect
          _ = (volume.restrict (Set.Icc (-1 : ℝ) 0)).prod (volume.restrict K') := by
            symm
            exact Measure.prod_restrict (Set.Icc (-1 : ℝ) 0) K'
          _ ≤ c • ((volume.restrict (Set.Icc (-1 : ℝ) 0)).prod (μ.restrict K')) := by
            simpa [μ, J] using hprodMeasure
      let f : ℝ × GKEK.Phase d → ℝ := fun z => w k z.2
      have hprodMem : MemLp f 2
          ((volume.restrict (Set.Icc (-1 : ℝ) 0)).prod (μ.restrict K')) :=
        hwmemK.comp_snd (volume.restrict (Set.Icc (-1 : ℝ) 0))
      have hprodNorm := pointwiseTerminalInteriors_timeLiftENorm
        (Set.Icc (-1 : ℝ) 0) (by simp) (μ.restrict K') (w k) hwmemK.aestronglyMeasurable
      have hboundEN := eLpNorm_le_of_measure_le_smul hmeasure (f := f) (p := (2 : ℝ≥0∞))
      have hcoeff : c ^ (1 / (2 : ℝ≥0∞)).toReal ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (by positivity) hc
      have htop : c ^ (1 / (2 : ℝ≥0∞)).toReal *
          eLpNorm f 2 ((volume.restrict (Set.Icc (-1 : ℝ) 0)).prod (μ.restrict K')) ≠ ⊤ :=
        ENNReal.mul_ne_top hcoeff hprodMem.eLpNorm_ne_top
      have hboundEN' : eLpNorm f 2 (volume.restrict Q) ≤
          c ^ (1 / (2 : ℝ≥0∞)).toReal *
            eLpNorm f 2 ((volume.restrict (Set.Icc (-1 : ℝ) 0)).prod (μ.restrict K')) := by
        simpa only [smul_eq_mul] using hboundEN
      have hreal := ENNReal.toReal_mono htop hboundEN'
      rw [ENNReal.toReal_mul, hprodNorm] at hreal
      have hcoefNonneg : 0 ≤ (c ^ (1 / (2 : ℝ≥0∞)).toReal).toReal :=
        ENNReal.toReal_nonneg
      simpa [GKEK.Internal.Cauchy.localLpNorm, f, μ] using
        (hreal.trans (mul_le_mul_of_nonneg_left hLpK hcoefNonneg))
    have hinnerOpen := pointwiseTerminalInteriors_openCylinder r₁ hr₁ (0, xc)
    have hinnerSub := pointwiseTerminalInteriors_openSubsetClosedCylinder r₁ hr₁ (0, xc)
    have hy' : (-r₁ ^ 2 / 2, y) ∈ GKEK.kineticOpenCylinder r₁ hr₁ (0, xc) := by
      simpa [V, τ, xc, neg_div] using hy
    have hpoint := pointwiseTerminalInteriors_localUpperPointwiseFixed
      r₁ hr₁ (0, xc) hinnerOpen hy' ((hwcont k hk).comp continuous_snd) hupperQ' hinnerSub
    have hpoint' : w k y ≤ Cup * GKEK.Internal.Cauchy.localLpNorm u 2 Q := by
      simpa [u] using hpoint
    rw [abs_of_nonneg (hwrange k hk y).1]
    calc
      w k y ≤ Cup * GKEK.Internal.Cauchy.localLpNorm u 2 Q := hpoint'
      _ ≤ Cup * ((c ^ (1 / (2 : ℝ≥0∞)).toReal).toReal * Real.sqrt (Cε / k)) :=
        mul_le_mul_of_nonneg_left hlocLp hCup.le
      _ = (Cup * (c ^ (1 / (2 : ℝ≥0∞)).toReal).toReal) *
          Real.sqrt (Cε / k) := by ring
  let Cx : K → ℝ := fun x => Classical.choose (hcenter x)
  have hCx (x : K) : 0 ≤ Cx x ∧
      ∀ k, 0 < k → ∀ y, y ∈ V x → |w k y| ≤ Cx x * Real.sqrt (Cε / k) :=
    Classical.choose_spec (hcenter x)
  obtain ⟨C_K, hCK, hboundK⟩ : ∃ C_K : ℝ, 0 ≤ C_K ∧
      ∀ k, 0 < k → ∀ x, x ∈ K → |w k x| ≤ C_K * Real.sqrt (Cε / k) := by
    classical
    let T : K → ℝ := fun x => Cx x
    by_cases hSempty : S = ∅
    · refine ⟨0, le_rfl, ?_⟩
      intro k hk x hx
      have hmem := hS hx
      simp [hSempty] at hmem
    · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSempty
      let Cmax := S.sup' hSne T
      refine ⟨Cmax, ?_, ?_⟩
      · obtain ⟨i, hi⟩ := hSne
        exact le_trans (hCx i).1 (Finset.le_sup' T hi)
      · intro k hk x hx
        rcases Set.mem_iUnion.mp (hS hx) with ⟨i, hi⟩
        rcases Set.mem_iUnion.mp hi with ⟨hiS, hxi⟩
        exact ((hCx i).2 k hk x hxi).trans
          (mul_le_mul_of_nonneg_right (Finset.le_sup' T hiS) (Real.sqrt_nonneg _))
  refine ⟨C_K, hCK, ?_⟩
  intro k hk x hx
  exact hboundK k hk x hx

set_option linter.style.haveILetI false in
private theorem pointwiseTerminalInteriors_squareIntegralMono {d : ℕ}
    (μ : Measure (GKEK.Phase d)) (hmass : μ Set.univ < ⊤)
    (E F : Set (GKEK.Phase d)) (hEF : E ⊆ F)
    (f : GKEK.Phase d → ℝ) (hfcont : Continuous f)
    (hfrange : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    ∫ x in E, f x ^ 2 ∂μ ≤ ∫ x in F, f x ^ 2 ∂μ := by
  letI instPointwiseTerminalInteriorsSquareFinite : IsFiniteMeasure μ := ⟨hmass⟩
  have hfTop : MemLp f ⊤ μ := by
    apply memLp_top_of_bound hfcont.aestronglyMeasurable 1
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(hfrange x).1], by linarith [(hfrange x).2]⟩
  have hf2 : MemLp f 2 μ := hfTop.mono_exponent (by norm_num)
  have hfint : Integrable (fun x => f x ^ 2) μ := hf2.integrable_sq
  have hfintF : Integrable (fun x => f x ^ 2) (μ.restrict F) :=
    hfint.mono_measure Measure.restrict_le_self
  exact integral_mono_measure (Measure.restrict_mono_set μ hEF)
    (ae_of_all _ (fun x => sq_nonneg (f x))) hfintF

private theorem pointwiseTerminalInteriors_kineticEnergyNonneg {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγε : 0 ≤ γ * ε)
    (G : GKEK.Phase d → GKEK.Pos d) :
    0 ≤ GKEK.kineticEnergy U γ ε G := by
  rw [GKEK.kineticEnergy]
  apply mul_nonneg hγε
  exact integral_nonneg_of_ae (ae_of_all _ fun x => sq_nonneg ‖G x‖)

private theorem pointwiseTerminalInteriors_extractEnergyBound
    (k Cε e0 e1 e2 : ℝ) (hk : 0 < k) (he0 : 0 ≤ e0) (he2 : 0 ≤ e2)
    (hfull : e0 + k * e1 + k * e2 ≤ Cε) : e1 ≤ Cε / k := by
  rw [le_div_iff₀ hk]
  nlinarith [hfull]

set_option maxHeartbeats 1000000 in
-- The four finite-cover applications share one large reflected configuration; the elaborator
-- needs extra fuel to check that combined witness.
set_option linter.style.haveILetI false in
/-- The pointwise terminal interiors step in the proof of Lemma (ca:lem:kinetic-weak-capacity); this
is the pointwise terminal-interior estimate used in the finite-penalty limit. -/
theorem kineticWeakCapacityPointwiseTerminalInteriors {d : ℕ}
    (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε Cε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (_hCε : 0 ≤ Cε)
    (A B : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D}) (hAB : Disjoint A.1 B.1)
    (hk hkStar : {r : ℝ // 0 < r} → C(GKEK.Phase d, ℝ))
    (Gk GStarK : {r : ℝ // 0 < r} → GKEK.Phase d → GKEK.Pos d)
    (hgrad : ∀ k, GKEK.HasWeakMomentumGradientOn Set.univ (hk k).1 (Gk k) ∧
      MemLp (Gk k) (2 : ℝ≥0∞) (GKEK.gibbs U ε) ∧
      GKEK.HasWeakMomentumGradientOn Set.univ (hkStar k).1 (GStarK k) ∧
      MemLp (GStarK k) (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (hstationary : ∀ k,
      GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε (hk k).1
        (fun x => k.1 * A.1.indicator (fun _ => (1 : ℝ)) x -
          k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * (hk k).1 x) ∧
      GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε (hkStar k).1
        (fun x => k.1 * A.1.indicator (fun _ => (1 : ℝ)) x -
          k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * (hkStar k).1 x))
    (hrange : ∀ k x, 0 ≤ (hk k).1 x ∧ (hk k).1 x ≤ 1 ∧
      0 ≤ (hkStar k).1 x ∧ (hkStar k).1 x ≤ 1)
    (henergy : ∀ k,
      GKEK.kineticEnergy U γ ε (Gk k) +
        k.1 * (∫ x in A.1, (1 - (hk k).1 x) ^ 2 ∂GKEK.gibbs U ε) +
        k.1 * (∫ x in B.1, ((hk k).1 x) ^ 2 ∂GKEK.gibbs U ε) ≤ Cε ∧
      GKEK.kineticEnergy U γ ε (GStarK k) +
        k.1 * (∫ x in A.1, (1 - (hkStar k).1 x) ^ 2 ∂GKEK.gibbs U ε) +
        k.1 * (∫ x in B.1, ((hkStar k).1 x) ^ 2 ∂GKEK.gibbs U ε) ≤ Cε) :
    (∀ K, IsCompact K → K ⊆ interior A.1 →
      ∃ C_K : ℝ, 0 ≤ C_K ∧ ∀ k x, x ∈ K →
        |1 - (hk k).1 x| ≤ C_K * Real.sqrt (Cε / k.1) ∧
        |1 - (hkStar k).1 x| ≤ C_K * Real.sqrt (Cε / k.1)) ∧
    ∀ K, IsCompact K → K ⊆ interior B.1 →
      ∃ C_K : ℝ, 0 ≤ C_K ∧ ∀ k x, x ∈ K →
        |(hk k).1 x| ≤ C_K * Real.sqrt (Cε / k.1) ∧
        |(hkStar k).1 x| ≤ C_K * Real.sqrt (Cε / k.1) := by
  classical
  let μ : Measure (GKEK.Phase d) := GKEK.gibbs U ε
  let hconf : GKEK.Internal.Cauchy.QuadraticallyConfined U := by
    rcases hUconf with ⟨c, hc, C, hC, hbound⟩
    exact ⟨c, C, hc, hC, hbound⟩
  have hmass : μ Set.univ < ⊤ := by
    simpa [μ, GKEK.gibbsTotalMass] using
      (GKEK.Internal.Cauchy.kineticDivergenceFiniteWeight
        hd U ε hε hUlip hU0 hconf).1
  letI instPointwiseTerminalInteriorsMainGibbsFinite : IsFiniteMeasure μ := ⟨hmass⟩
  let R : GKEK.Phase d → GKEK.Phase d := GKEK.Internal.Cauchy.configurationReflection
  let Uref : GKEK.Pos d → ℝ := pointwiseTerminalInteriors_reflectedPotential U
  have hRcont : Continuous R :=
    (pointwiseTerminalInteriors_configurationReflectionLinIso d).continuous.congr
      (by
        intro x
        simp [R, pointwiseTerminalInteriors_configurationReflectionLinIso,
          GKEK.Internal.Cauchy.configurationReflection, GKEK.Phase.mk,
          GKEK.Phase.q, GKEK.Phase.p])
  have hRinv (x : GKEK.Phase d) : R (R x) = x :=
    pointwiseTerminalInteriors_configurationReflectionInvolutive x
  have hUrefLip : LocallyLipschitz Uref := by
    have hneg : LocallyLipschitz (fun q : GKEK.Pos d => -q) := by
      have hL : LipschitzWith 1 (fun q : GKEK.Pos d => -q) := by
        convert (LinearIsometryEquiv.neg ℝ : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d).lipschitzWith using 1
        ext q
        rfl
      exact hL.locallyLipschitz
    change LocallyLipschitz (fun q => U (-q))
    simpa only [Function.comp_def] using hUlip.comp hneg
  have hUref0 : ∀ q, 0 ≤ Uref q := by
    intro q
    exact hU0 (-q)
  have hUrefConf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ Uref q := by
    rcases hUconf with ⟨c, hc, C, hC, hbound⟩
    refine ⟨c, hc, C, hC, ?_⟩
    intro q
    simpa [Uref, pointwiseTerminalInteriors_reflectedPotential, norm_neg] using hbound (-q)
  have hconfRef : GKEK.Internal.Cauchy.QuadraticallyConfined Uref := by
    rcases hUrefConf with ⟨c, hc, C, hC, hbound⟩
    exact ⟨c, C, hc, hC, hbound⟩
  let μref : Measure (GKEK.Phase d) := GKEK.gibbs Uref ε
  have hmassRef : μref Set.univ < ⊤ := by
    simpa [μref, GKEK.gibbsTotalMass] using
      (GKEK.Internal.Cauchy.kineticDivergenceFiniteWeight
        hd Uref ε hε hUrefLip hUref0 hconfRef).1
  letI instPointwiseTerminalInteriorsMainRefGibbsFinite : IsFiniteMeasure μref := ⟨hmassRef⟩
  have hMP : MeasurePreserving R μ μref := by
    simpa [R, μ, μref, Uref, pointwiseTerminalInteriors_reflectedPotential] using
      pointwiseTerminalInteriors_configurationReflectionGibbs U ε hUlip
  have hrefref : pointwiseTerminalInteriors_reflectedPotential Uref = U := by
    funext q
    simp [Uref, pointwiseTerminalInteriors_reflectedPotential]
  have hMPback : MeasurePreserving R μref μ := by
    simpa [R, μ, μref, hrefref] using
      pointwiseTerminalInteriors_configurationReflectionGibbs Uref ε hUrefLip
  have hRem : MeasurableEmbedding R := by
    have hEq : R = pointwiseTerminalInteriors_configurationReflectionLinIso d := by
      funext x
      simp [R, pointwiseTerminalInteriors_configurationReflectionLinIso,
        GKEK.Internal.Cauchy.configurationReflection, GKEK.Phase.mk,
        GKEK.Phase.q, GKEK.Phase.p]
    rw [hEq]
    exact
      (pointwiseTerminalInteriors_configurationReflectionLinIso d).toHomeomorph.measurableEmbedding
  let wF : ℝ → GKEK.Phase d → ℝ := fun r =>
    if hr : 0 < r then (hk ⟨r, hr⟩).1 else fun _ => 0
  let wS : ℝ → GKEK.Phase d → ℝ := fun r =>
    if hr : 0 < r then (hkStar ⟨r, hr⟩).1 else fun _ => 0
  let GF : ℝ → GKEK.Phase d → GKEK.Pos d := fun r =>
    if hr : 0 < r then Gk ⟨r, hr⟩ else fun _ => 0
  let GS : ℝ → GKEK.Phase d → GKEK.Pos d := fun r =>
    if hr : 0 < r then GStarK ⟨r, hr⟩ else fun _ => 0
  let wFA : ℝ → GKEK.Phase d → ℝ := fun r =>
    if hr : 0 < r then fun x => 1 - (hk ⟨r, hr⟩).1 (R x) else fun _ => 0
  let wSA : ℝ → GKEK.Phase d → ℝ := fun r =>
    if hr : 0 < r then fun x => 1 - (hkStar ⟨r, hr⟩).1 x else fun _ => 0
  let wFB : ℝ → GKEK.Phase d → ℝ := fun r =>
    if hr : 0 < r then fun x => (hk ⟨r, hr⟩).1 (R x) else fun _ => 0
  let wSB : ℝ → GKEK.Phase d → ℝ := fun r =>
    if hr : 0 < r then fun x => (hkStar ⟨r, hr⟩).1 x else fun _ => 0
  let GFA : ℝ → GKEK.Phase d → GKEK.Pos d := fun r =>
    if hr : 0 < r then fun x => -Gk ⟨r, hr⟩ (R x) else fun _ => 0
  let GSA : ℝ → GKEK.Phase d → GKEK.Pos d := fun r =>
    if hr : 0 < r then fun x => -GStarK ⟨r, hr⟩ x else fun _ => 0
  let GFB : ℝ → GKEK.Phase d → GKEK.Pos d := fun r =>
    if hr : 0 < r then fun x => Gk ⟨r, hr⟩ (R x) else fun _ => 0
  let GSB : ℝ → GKEK.Phase d → GKEK.Pos d := fun r =>
    if hr : 0 < r then fun x => GStarK ⟨r, hr⟩ x else fun _ => 0
  have hcontFA : ∀ r, 0 < r → Continuous (wFA r) := by
    intro r hr
    simp only [wFA, dite_eq_left hr]
    exact continuous_const.sub ((hk ⟨r, hr⟩).continuous.comp hRcont)
  have hcontSA : ∀ r, 0 < r → Continuous (wSA r) := by
    intro r hr
    simp only [wSA, dite_eq_left hr]
    exact continuous_const.sub (hkStar ⟨r, hr⟩).continuous
  have hcontFB : ∀ r, 0 < r → Continuous (wFB r) := by
    intro r hr
    simp only [wFB, dite_eq_left hr]
    exact (hk ⟨r, hr⟩).continuous.comp hRcont
  have hcontSB : ∀ r, 0 < r → Continuous (wSB r) := by
    intro r hr
    simp only [wSB, dite_eq_left hr]
    exact (hkStar ⟨r, hr⟩).continuous
  have hrangeFA : ∀ r, 0 < r → ∀ x, 0 ≤ wFA r x ∧ wFA r x ≤ 1 := by
    intro r hr x
    have hx := hrange ⟨r, hr⟩ (R x)
    simp only [wFA, dite_eq_left hr]
    exact ⟨sub_nonneg.mpr hx.2.1, sub_le_self 1 hx.1⟩
  have hrangeSA : ∀ r, 0 < r → ∀ x, 0 ≤ wSA r x ∧ wSA r x ≤ 1 := by
    intro r hr x
    have hx := (hrange ⟨r, hr⟩ x).2.2
    simp only [wSA, dite_eq_left hr]
    exact ⟨sub_nonneg.mpr hx.2, sub_le_self 1 hx.1⟩
  have hrangeFB : ∀ r, 0 < r → ∀ x, 0 ≤ wFB r x ∧ wFB r x ≤ 1 := by
    intro r hr x
    simp only [wFB, dite_eq_left hr]
    exact ⟨(hrange ⟨r, hr⟩ (R x)).1, (hrange ⟨r, hr⟩ (R x)).2.1⟩
  have hrangeSB : ∀ r, 0 < r → ∀ x, 0 ≤ wSB r x ∧ wSB r x ≤ 1 := by
    intro r hr x
    simp only [wSB, dite_eq_left hr]
    exact ⟨(hrange ⟨r, hr⟩ x).2.2.1, (hrange ⟨r, hr⟩ x).2.2.2⟩
  have hmemFA : ∀ r, 0 < r → MemLp (GFA r) 2 μref := by
    intro r hr
    have hcomp := ((hgrad ⟨r, hr⟩).2.1).comp_measurePreserving hMPback
    have hEq : GFA r = fun x => -Gk ⟨r, hr⟩ (R x) := by
      funext x
      simp [GFA, hr]
    rw [hEq]
    convert hcomp.neg using 1
    ext x
    rfl
  have hmemSA : ∀ r, 0 < r → MemLp (GSA r) 2 μ := by
    intro r hr
    have hEq : GSA r = fun x => -GStarK ⟨r, hr⟩ x := by
      funext x
      simp [GSA, hr]
    rw [hEq]
    convert (hgrad ⟨r, hr⟩).2.2.2.neg using 1
  have hmemFB : ∀ r, 0 < r → MemLp (GFB r) 2 μref := by
    intro r hr
    have hEq : GFB r = fun x => Gk ⟨r, hr⟩ (R x) := by
      funext x
      simp [GFB, hr]
    rw [hEq]
    convert ((hgrad ⟨r, hr⟩).2.1.comp_measurePreserving hMPback) using 1
    ext x
    rfl
  have hmemSB : ∀ r, 0 < r → MemLp (GSB r) 2 μ := by
    intro r hr
    have hEq : GSB r = fun x => GStarK ⟨r, hr⟩ x := by
      funext x
      simp [GSB, hr]
    rw [hEq]
    simpa [μ] using (hgrad ⟨r, hr⟩).2.2.2
  let eFA : ℝ → ℝ := fun r => ∫ x in A.1, (1 - wF r x) ^ 2 ∂μ
  let eFB : ℝ → ℝ := fun r => ∫ x in B.1, (wF r x) ^ 2 ∂μ
  let eSA : ℝ → ℝ := fun r => ∫ x in A.1, (1 - wS r x) ^ 2 ∂μ
  let eSB : ℝ → ℝ := fun r => ∫ x in B.1, (wS r x) ^ 2 ∂μ
  have henergyFA : ∀ r, 0 < r → eFA r ≤ Cε / r := by
    intro r hr
    have hA0 : 0 ≤ eFA r := by
      apply integral_nonneg_of_ae
      exact ae_of_all _ (fun x => sq_nonneg (1 - wF r x))
    have hB0 : 0 ≤ eFB r := by
      apply integral_nonneg_of_ae
      exact ae_of_all _ (fun x => sq_nonneg (wF r x))
    have hkin := pointwiseTerminalInteriors_kineticEnergyNonneg U γ ε
      (mul_nonneg hγ.le hε.le) (Gk ⟨r, hr⟩)
    have hfull : GKEK.kineticEnergy U γ ε (Gk ⟨r, hr⟩) +
        r * eFA r + r * eFB r ≤ Cε := by
      simpa [eFA, eFB, wF, hr, μ] using (henergy ⟨r, hr⟩).1
    exact pointwiseTerminalInteriors_extractEnergyBound r Cε _ _ _ hr hkin hB0 hfull
  have henergySA : ∀ r, 0 < r → eSA r ≤ Cε / r := by
    intro r hr
    have hA0 : 0 ≤ eSA r := by
      apply integral_nonneg_of_ae
      exact ae_of_all _ (fun x => sq_nonneg (1 - wS r x))
    have hB0 : 0 ≤ eSB r := by
      apply integral_nonneg_of_ae
      exact ae_of_all _ (fun x => sq_nonneg (wS r x))
    have hkin := pointwiseTerminalInteriors_kineticEnergyNonneg U γ ε
      (mul_nonneg hγ.le hε.le) (GStarK ⟨r, hr⟩)
    have hfull : GKEK.kineticEnergy U γ ε (GStarK ⟨r, hr⟩) +
        r * eSA r + r * eSB r ≤ Cε := by
      simpa [eSA, eSB, wS, hr, μ] using (henergy ⟨r, hr⟩).2
    exact pointwiseTerminalInteriors_extractEnergyBound r Cε _ _ _ hr hkin hB0 hfull
  have henergyFAint : ∀ r (hr : 0 < r),
      ∫ x in interior A.1, (1 - (hk ⟨r, hr⟩).1 x) ^ 2 ∂μ ≤ Cε / r := by
    intro r hr
    have hmono := pointwiseTerminalInteriors_squareIntegralMono μ hmass
      (interior A.1) A.1 interior_subset
      (fun x => 1 - (hk ⟨r, hr⟩).1 x)
      (continuous_const.sub (hk ⟨r, hr⟩).continuous)
      (fun x => ⟨by linarith [(hrange ⟨r, hr⟩ x).2.1],
        by exact sub_le_self 1 (hrange ⟨r, hr⟩ x).1⟩)
    have hbound := henergyFA r hr
    calc
      ∫ x in interior A.1, (1 - (hk ⟨r, hr⟩).1 x) ^ 2 ∂μ ≤
          ∫ x in A.1, (1 - (hk ⟨r, hr⟩).1 x) ^ 2 ∂μ := hmono
      _ = eFA r := by simp [eFA, wF, μ, hr]
      _ ≤ Cε / r := hbound
  have henergySAint : ∀ r (hr : 0 < r),
      ∫ x in interior A.1, (1 - (hkStar ⟨r, hr⟩).1 x) ^ 2 ∂μ ≤ Cε / r := by
    intro r hr
    have hmono := pointwiseTerminalInteriors_squareIntegralMono μ hmass
      (interior A.1) A.1 interior_subset
      (fun x => 1 - (hkStar ⟨r, hr⟩).1 x)
      (continuous_const.sub (hkStar ⟨r, hr⟩).continuous)
      (fun x => ⟨by linarith [(hrange ⟨r, hr⟩ x).2.2.2],
        by exact sub_le_self 1 (hrange ⟨r, hr⟩ x).2.2.1⟩)
    have hbound := henergySA r hr
    calc
      ∫ x in interior A.1, (1 - (hkStar ⟨r, hr⟩).1 x) ^ 2 ∂μ ≤
          ∫ x in A.1, (1 - (hkStar ⟨r, hr⟩).1 x) ^ 2 ∂μ := hmono
      _ = eSA r := by simp [eSA, wS, μ, hr]
      _ ≤ Cε / r := hbound
  have henergyFBint : ∀ r (hr : 0 < r),
      ∫ x in interior B.1, ((hk ⟨r, hr⟩).1 x) ^ 2 ∂μ ≤ Cε / r := by
    intro r hr
    have hmono := pointwiseTerminalInteriors_squareIntegralMono μ hmass
      (interior B.1) B.1 interior_subset (fun x => (hk ⟨r, hr⟩).1 x)
      (hk ⟨r, hr⟩).continuous
      (fun x => ⟨(hrange ⟨r, hr⟩ x).1, (hrange ⟨r, hr⟩ x).2.1⟩)
    have hbound := henergyFA r hr
    have hA0 : 0 ≤ eFA r := by
      apply integral_nonneg_of_ae
      exact ae_of_all _ (fun x => sq_nonneg (1 - wF r x))
    have hkin := pointwiseTerminalInteriors_kineticEnergyNonneg U γ ε
      (mul_nonneg hγ.le hε.le) (Gk ⟨r, hr⟩)
    have hfull : GKEK.kineticEnergy U γ ε (Gk ⟨r, hr⟩) +
        r * eFB r + r * eFA r ≤ Cε := by
      simpa [eFA, eFB, wF, hr, μ, add_comm, add_left_comm, add_assoc] using
        (henergy ⟨r, hr⟩).1
    have hterm : eFB r ≤ Cε / r := by
      exact pointwiseTerminalInteriors_extractEnergyBound r Cε _ (eFB r) (eFA r)
        hr hkin hA0 (by nlinarith [hfull])
    calc
      ∫ x in interior B.1, ((hk ⟨r, hr⟩).1 x) ^ 2 ∂μ ≤
          ∫ x in B.1, ((hk ⟨r, hr⟩).1 x) ^ 2 ∂μ := hmono
      _ = eFB r := by simp [eFB, wF, μ, hr]
      _ ≤ Cε / r := hterm
  have henergySBint : ∀ r (hr : 0 < r),
      ∫ x in interior B.1, ((hkStar ⟨r, hr⟩).1 x) ^ 2 ∂μ ≤ Cε / r := by
    intro r hr
    have hmono := pointwiseTerminalInteriors_squareIntegralMono μ hmass
      (interior B.1) B.1 interior_subset (fun x => (hkStar ⟨r, hr⟩).1 x)
      (hkStar ⟨r, hr⟩).continuous (fun x => (hrange ⟨r, hr⟩ x).2.2)
    have hA0 : 0 ≤ eSA r := by
      apply integral_nonneg_of_ae
      exact ae_of_all _ (fun x => sq_nonneg (1 - wS r x))
    have hkin := pointwiseTerminalInteriors_kineticEnergyNonneg U γ ε
      (mul_nonneg hγ.le hε.le) (GStarK ⟨r, hr⟩)
    have hfull : GKEK.kineticEnergy U γ ε (GStarK ⟨r, hr⟩) +
        r * eSB r + r * eSA r ≤ Cε := by
      simpa [eSA, eSB, wS, hr, μ, add_comm, add_left_comm, add_assoc] using
        (henergy ⟨r, hr⟩).2
    have hterm := pointwiseTerminalInteriors_extractEnergyBound r Cε _ (eSB r) (eSA r)
      hr hkin hA0 (by nlinarith [hfull])
    calc
      ∫ x in interior B.1, ((hkStar ⟨r, hr⟩).1 x) ^ 2 ∂μ ≤
          ∫ x in B.1, ((hkStar ⟨r, hr⟩).1 x) ^ 2 ∂μ := hmono
      _ = eSB r := by simp [eSB, wS, μ, hr]
      _ ≤ Cε / r := hterm
  let EFAref : Set (GKEK.Phase d) := R ⁻¹' interior A.1
  let EFBref : Set (GKEK.Phase d) := R ⁻¹' interior B.1
  have hEFArefOpen : IsOpen EFAref := isOpen_interior.preimage hRcont
  have hEFBrefOpen : IsOpen EFBref := isOpen_interior.preimage hRcont
  have henergyFAref : ∀ r (hr : 0 < r),
      ∫ x in EFAref, (wFA r x) ^ 2 ∂μref ≤ Cε / r := by
    intro r hr
    have hchange := hMPback.setIntegral_preimage_emb hRem
      (fun x => (1 - (hk ⟨r, hr⟩).1 x) ^ 2) (interior A.1)
    calc
      ∫ x in EFAref, (wFA r x) ^ 2 ∂μref =
          ∫ x in interior A.1, (1 - (hk ⟨r, hr⟩).1 x) ^ 2 ∂μ := by
        simpa [EFAref, wFA, R, hr] using hchange
      _ ≤ Cε / r := henergyFAint r hr
  have henergyFBref : ∀ r (hr : 0 < r),
      ∫ x in EFBref, (wFB r x) ^ 2 ∂μref ≤ Cε / r := by
    intro r hr
    have hchange := hMPback.setIntegral_preimage_emb hRem
      (fun x => ((hk ⟨r, hr⟩).1 x) ^ 2) (interior B.1)
    calc
      ∫ x in EFBref, (wFB r x) ^ 2 ∂μref =
          ∫ x in interior B.1, ((hk ⟨r, hr⟩).1 x) ^ 2 ∂μ := by
        simpa [EFBref, wFB, R, hr] using hchange
      _ ≤ Cε / r := henergyFBint r hr
  let BAdj : ℝ × GKEK.Phase d → GKEK.Pos d :=
    fun z => gradient U z.2.q - γ • z.2.p
  let BFor : ℝ × GKEK.Phase d → GKEK.Pos d :=
    fun z => -gradient U (-z.2.q) - γ • z.2.p
  have hBformAdj : BAdj = fun z =>
      if (GKEK.KineticOperatorDirection.adjoint : GKEK.KineticOperatorDirection) =
          GKEK.KineticOperatorDirection.forward then -gradient U (-z.2.q) - γ • z.2.p
      else gradient U z.2.q - γ • z.2.p := by
    funext z
    simp [BAdj]
  have hBformFor : BFor = fun z =>
      if (GKEK.KineticOperatorDirection.forward : GKEK.KineticOperatorDirection) =
          GKEK.KineticOperatorDirection.forward then -gradient U (-z.2.q) - γ • z.2.p
      else gradient U z.2.q - γ • z.2.p := by
    funext z
    simp [BFor]
  have hBcompactAdj : ∀ K : Set (ℝ × GKEK.Phase d), IsCompact K →
      ∃ M : ℝ, 0 ≤ M ∧ GKEK.EssentiallyBoundedVectorOn volume K BAdj ∧
        ∀ᵐ z ∂volume.restrict K, ‖BAdj z‖ ≤ M := by
    intro K hK
    obtain ⟨M, hM, hB, hbound⟩ :=
      pointwiseTerminalInteriors_driftCompactBound U hUlip γ hγ .adjoint K hK
    exact ⟨M, hM, by simpa [BAdj] using hB, by simpa [BAdj] using hbound⟩
  have hBcompactFor : ∀ K : Set (ℝ × GKEK.Phase d), IsCompact K →
      ∃ M : ℝ, 0 ≤ M ∧ GKEK.EssentiallyBoundedVectorOn volume K BFor ∧
        ∀ᵐ z ∂volume.restrict K, ‖BFor z‖ ≤ M := by
    intro K hK
    obtain ⟨M, hM, hB, hbound⟩ :=
      pointwiseTerminalInteriors_driftCompactBound U hUlip γ hγ .forward K hK
    exact ⟨M, hM, by simpa [BFor] using hB, by simpa [BFor] using hbound⟩
  have hlocalSA : ∀ r, 0 < r → ∀ D : Set (ℝ × GKEK.Phase d), IsOpen D →
      (∀ z ∈ D, z.2 ∈ interior A.1) →
      GKEK.KineticLocalWeakEquation D γ ε BAdj
        (fun z => -r * wSA r z.2) (fun z => wSA r z.2) (fun z => GSA r z.2) := by
    intro r hr D hD hDE
    have h := pointwiseTerminalInteriors_adjointAErrorEquation U hUlip γ ε r hγ hε
      A.1 B.1 (hkStar ⟨r, hr⟩).1 (GStarK ⟨r, hr⟩)
      (hgrad ⟨r, hr⟩).2.2.1 (hstationary ⟨r, hr⟩).2 hD
      (fun z hz => hDE z hz)
    simpa [BAdj, wSA, GSA, hr] using h
  have hlocalSB : ∀ r, 0 < r → ∀ D : Set (ℝ × GKEK.Phase d), IsOpen D →
      (∀ z ∈ D, z.2 ∈ interior B.1) →
      GKEK.KineticLocalWeakEquation D γ ε BAdj
        (fun z => -r * wSB r z.2) (fun z => wSB r z.2) (fun z => GSB r z.2) := by
    intro r hr D hD hDE
    have h := pointwiseTerminalInteriors_adjointBErrorEquation U hUlip γ ε r hγ hε
      A.1 B.1 hAB (hkStar ⟨r, hr⟩).1 (GStarK ⟨r, hr⟩)
      (hgrad ⟨r, hr⟩).2.2.1 (hstationary ⟨r, hr⟩).2 hD
      (fun z hz => hDE z hz)
    simpa [BAdj, wSB, GSB, hr] using h
  have hlocalFA : ∀ r, 0 < r → ∀ D : Set (ℝ × GKEK.Phase d), IsOpen D →
      (∀ z ∈ D, z.2 ∈ EFAref) →
      GKEK.KineticLocalWeakEquation D γ ε BFor
        (fun z => -r * wFA r z.2) (fun z => wFA r z.2) (fun z => GFA r z.2) := by
    intro r hr D hD hDE
    have h := pointwiseTerminalInteriors_forwardAErrorEquation U hUlip γ ε r hγ hε
      A.1 B.1 (hk ⟨r, hr⟩).1 (Gk ⟨r, hr⟩) (hgrad ⟨r, hr⟩).1
      (hstationary ⟨r, hr⟩).1 hD (fun z hz => hDE z hz)
    simpa [BFor, wFA, GFA, R, hr] using h
  have hlocalFB : ∀ r, 0 < r → ∀ D : Set (ℝ × GKEK.Phase d), IsOpen D →
      (∀ z ∈ D, z.2 ∈ EFBref) →
      GKEK.KineticLocalWeakEquation D γ ε BFor
        (fun z => -r * wFB r z.2) (fun z => wFB r z.2) (fun z => GFB r z.2) := by
    intro r hr D hD hDE
    have h := pointwiseTerminalInteriors_forwardBErrorEquation U hUlip γ ε r hγ hε
      A.1 B.1 hAB (hk ⟨r, hr⟩).1 (Gk ⟨r, hr⟩) (hgrad ⟨r, hr⟩).1
      (hstationary ⟨r, hr⟩).1 hD (fun z hz => hDE z hz)
    simpa [BFor, wFB, GFB, R, hr] using h
  have hAdjA := pointwiseTerminalInteriors_localEnergyUpperBound
    (hd := hd) (U := U) (hUlip := hUlip) (hU0 := hU0) (hUconf := hUconf)
    (Udrift := U) (hdriftlip := hUlip) (direction := .adjoint)
    (γ := γ) (ε := ε) (Cε := Cε) (hγ := hγ) (hε := hε)
    (E := interior A.1) (hE := isOpen_interior) (B := BAdj) (hBform := hBformAdj)
    (w := wSA) (G := GSA) (hwcont := hcontSA) (hwrange := hrangeSA)
    (hGmem := hmemSA)
    (henergy := by
      intro k hk
      simpa [wSA, μ, hk] using henergySAint k hk)
    (hBcompact := hBcompactAdj) (hlocal := hlocalSA)
  have hForA := pointwiseTerminalInteriors_localEnergyUpperBound
    (hd := hd) (U := Uref) (hUlip := hUrefLip) (hU0 := hUref0)
    (hUconf := hUrefConf) (Udrift := U) (hdriftlip := hUlip)
    (direction := .forward) (γ := γ) (ε := ε) (Cε := Cε) (hγ := hγ) (hε := hε)
    (E := EFAref) (hE := hEFArefOpen) (B := BFor) (hBform := hBformFor)
    (w := wFA) (G := GFA) (hwcont := hcontFA) (hwrange := hrangeFA)
    (hGmem := hmemFA) (henergy := henergyFAref)
    (hBcompact := hBcompactFor) (hlocal := hlocalFA)
  have hAdjB := pointwiseTerminalInteriors_localEnergyUpperBound
    (hd := hd) (U := U) (hUlip := hUlip) (hU0 := hU0) (hUconf := hUconf)
    (Udrift := U) (hdriftlip := hUlip) (direction := .adjoint)
    (γ := γ) (ε := ε) (Cε := Cε) (hγ := hγ) (hε := hε)
    (E := interior B.1) (hE := isOpen_interior) (B := BAdj) (hBform := hBformAdj)
    (w := wSB) (G := GSB) (hwcont := hcontSB) (hwrange := hrangeSB)
    (hGmem := hmemSB)
    (henergy := by
      intro k hk
      simpa [wSB, μ, hk] using henergySBint k hk)
    (hBcompact := hBcompactAdj) (hlocal := hlocalSB)
  have hForB := pointwiseTerminalInteriors_localEnergyUpperBound
    (hd := hd) (U := Uref) (hUlip := hUrefLip) (hU0 := hUref0)
    (hUconf := hUrefConf) (Udrift := U) (hdriftlip := hUlip)
    (direction := .forward) (γ := γ) (ε := ε) (Cε := Cε) (hγ := hγ) (hε := hε)
    (E := EFBref) (hE := hEFBrefOpen) (B := BFor) (hBform := hBformFor)
    (w := wFB) (G := GFB) (hwcont := hcontFB) (hwrange := hrangeFB)
    (hGmem := hmemFB) (henergy := henergyFBref)
    (hBcompact := hBcompactFor) (hlocal := hlocalFB)
  constructor
  · intro K hK hKA
    obtain ⟨Cstar, hCstar, hboundStar⟩ := hAdjA K hK hKA
    have hKrefCompact : IsCompact (R ⁻¹' K) := by
      have hImage : R '' K = R ⁻¹' K := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          change R (R x) ∈ K
          rw [hRinv]
          exact hx
        · intro hy
          change R y ∈ K at hy
          exact ⟨R y, hy, hRinv y⟩
      rw [← hImage]
      exact hK.image hRcont
    have hKrefSub : R ⁻¹' K ⊆ EFAref := by
      intro y hy
      change R y ∈ K at hy
      exact hKA hy
    obtain ⟨Cforward, hCforward, hboundForward⟩ :=
      hForA (R ⁻¹' K) hKrefCompact hKrefSub
    let C_K := max Cstar Cforward
    refine ⟨C_K, le_max_of_le_left hCstar, ?_⟩
    intro k x hx
    have hstar := hboundStar k.1 k.2 x hx
    have hRx : R x ∈ R ⁻¹' K := by
      change R (R x) ∈ K
      rw [hRinv]
      exact hx
    have hforward := hboundForward k.1 k.2 (R x) hRx
    refine ⟨?_, ?_⟩
    · simpa [wFA, wSA, R, hRinv, k.2] using
        (hforward.trans (mul_le_mul_of_nonneg_right (le_max_right Cstar Cforward)
          (Real.sqrt_nonneg _)))
    · simpa [wSA, k.2] using
        (hstar.trans (mul_le_mul_of_nonneg_right (le_max_left Cstar Cforward)
          (Real.sqrt_nonneg _)))
  · intro K hK hKB
    obtain ⟨Cstar, hCstar, hboundStar⟩ := hAdjB K hK hKB
    have hKrefCompact : IsCompact (R ⁻¹' K) := by
      have hImage : R '' K = R ⁻¹' K := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          change R (R x) ∈ K
          rw [hRinv]
          exact hx
        · intro hy
          change R y ∈ K at hy
          exact ⟨R y, hy, hRinv y⟩
      rw [← hImage]
      exact hK.image hRcont
    have hKrefSub : R ⁻¹' K ⊆ EFBref := by
      intro y hy
      change R y ∈ K at hy
      exact hKB hy
    obtain ⟨Cforward, hCforward, hboundForward⟩ :=
      hForB (R ⁻¹' K) hKrefCompact hKrefSub
    let C_K := max Cstar Cforward
    refine ⟨C_K, le_max_of_le_left hCstar, ?_⟩
    intro k x hx
    have hstar := hboundStar k.1 k.2 x hx
    have hRx : R x ∈ R ⁻¹' K := by
      change R (R x) ∈ K
      rw [hRinv]
      exact hx
    have hforward := hboundForward k.1 k.2 (R x) hRx
    refine ⟨?_, ?_⟩
    · simpa [wFB, R, hRinv, k.2] using
        (hforward.trans (mul_le_mul_of_nonneg_right (le_max_right Cstar Cforward)
          (Real.sqrt_nonneg _)))
    · simpa [wSB, k.2] using
        (hstar.trans (mul_le_mul_of_nonneg_right (le_max_left Cstar Cforward)
          (Real.sqrt_nonneg _)))

end GKEK.Internal.Capacity

end
