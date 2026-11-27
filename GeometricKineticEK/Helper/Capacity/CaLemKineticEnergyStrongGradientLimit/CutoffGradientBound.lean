/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.CaEqKineticSmoothLocalEnergy
public import GeometricKineticEK.Helper.Capacity.CaLemKineticEnergyStrongGradientLimit.CutoffForceAbsorption
public import GeometricKineticEK.Helper.Capacity.CaLemKineticEnergyStrongGradientLimit.CutoffScalarBounds
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.PhaseDensity

/-!
# Compact gradient bounds in the kinetic strong-gradient limit
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace GKEK.Internal.Capacity

private theorem kineticGradientBound_gradPEqMomentumProjection {d : ℕ}
    (f : GKEK.Phase d → ℝ) (hf : ContDiff ℝ 1 f) (x : GKEK.Phase d) :
    GKEK.gradP (fun z => f z.2) (0, x) = GKEK.Phase.p (gradient f x) := by
  ext i
  have hsplit := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
    f hf x 0 (EuclideanSpace.single i 1)
  have hfd : fderiv ℝ f x (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) =
      inner ℝ (EuclideanSpace.single i 1)
        (GKEK.gradP (fun z => f z.2) (0, x)) := by
    simpa using hsplit
  calc
    (GKEK.gradP (fun z => f z.2) (0, x)) i =
        inner ℝ (EuclideanSpace.single i 1)
          (GKEK.gradP (fun z => f z.2) (0, x)) := by
            rw [EuclideanSpace.inner_single_left]
            simp
    _ = fderiv ℝ f x (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := hfd.symm
    _ = inner ℝ (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) (gradient f x) := by
          rw [real_inner_comm]
          exact inner_gradient_left.symm
    _ = inner ℝ (EuclideanSpace.single i 1) (GKEK.Phase.p (gradient f x)) := by
          change inner ℝ (WithLp.toLp 2 (0, EuclideanSpace.single i 1))
            (gradient f x) = _
          rw [WithLp.prod_inner_apply]
          simp [GKEK.Phase.p]
    _ = (GKEK.Phase.p (gradient f x)) i := by
          rw [EuclideanSpace.inner_single_left]
          simp

private theorem kineticGradientBound_gradPContinuous {d : ℕ}
    (f : GKEK.Phase d → ℝ) (hf : ContDiff ℝ ∞ f) :
    Continuous (fun x : GKEK.Phase d =>
      GKEK.gradP (fun z => f z.2) (0, x)) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hgradient : Continuous (gradient f) := by
    change Continuous ((InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm ∘ fderiv ℝ f)
    exact (InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm.continuous.comp
      (hf1.continuous_fderiv (by norm_num))
  have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous ((Prod.snd : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d) ∘
      WithLp.ofLp)
    exact continuous_snd.comp
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).continuous
  have heq : (fun x : GKEK.Phase d =>
      GKEK.gradP (fun z => f z.2) (0, x)) =
      fun x => GKEK.Phase.p (gradient f x) := by
    funext x
    exact kineticGradientBound_gradPEqMomentumProjection f hf1 x
  rw [heq]
  exact hp.comp hgradient

private theorem kineticGradientBound_gibbsDensityContinuous {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hUlip : LocallyLipschitz U) :
    Continuous (GKEK.gibbsDensity U ε) := by
  have hU : Continuous U := LocallyLipschitz.continuous hUlip
  have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) :=
    WithLp.continuous_fst 2 _ _
  have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
    WithLp.continuous_snd 2 _ _
  have hham : Continuous (fun x : GKEK.Phase d => GKEK.ham U x) := by
    convert (hU.comp hq).add (((continuous_norm.comp hp).pow 2).div_const 2) using 1
    ext x
    rfl
  change Continuous (fun x : GKEK.Phase d => Real.exp (-GKEK.ham U x / ε))
  exact Real.continuous_exp.comp (hham.neg.div_const ε)

/-- The strong gradient limit step in the proof of Lemma (ca:lem:kinetic-energy); the smooth local
energy identity and the cutoff scalar and force estimates give a uniform unweighted gradient bound
on a compact set. -/
theorem kineticGradientLimit_cutoffGradientBound {d : ℕ}
    (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (K : Set (GKEK.Phase d)) (hK : IsCompact K)
    (χ : GKEK.Phase d → ℝ) (hχ : GKEK.IsPhaseTest χ)
    (hχnonneg : ∀ x, 0 ≤ χ x) (hχone : ∀ x ∈ K, χ x = 1)
    (B : ℝ) (hB : 0 ≤ B) (N : ℝ≥0∞) (hN : N ≠ ⊤) :
    ∃ M : ℝ, ∀ (w : GKEK.Phase d → ℝ) (_hw : ContDiff ℝ ∞ w)
      (_hwB : ∀ x ∈ tsupport χ, |w x| ≤ B)
      (r : GKEK.Phase d → ℝ) (_hr : LocallyIntegrableOn r Set.univ volume)
      (_hrnorm : eLpNorm r 1 (volume.restrict (tsupport χ)) ≤ N)
      (F : GKEK.Phase d → GKEK.Pos d)
      (_hFloc : ∀ L, IsCompact L → MemLp F 2 (volume.restrict L))
      (_hFnorm : eLpNorm F 2 (volume.restrict (tsupport χ)) ≤ 1)
      (_hweak : ∀ ψ, GKEK.IsPhaseTest ψ →
        ∫ x, ψ x * (-GKEK.generator U γ ε (fun z => w z.2) (0, x) - r x) ∂volume =
          -∫ x, inner ℝ (F x) (GKEK.gradP (fun z => ψ z.2) (0, x)) ∂volume),
      (∫ x in K, ‖GKEK.gradP (fun z => w z.2) (0, x)‖ ^ 2 ∂volume) ≤ M := by
  classical
  let S : Set (GKEK.Phase d) := tsupport χ
  have hS : IsCompact S := by
    simpa [S] using hχ.2.isCompact
  obtain ⟨A, D, hscalar⟩ :=
    GKEK.Internal.Capacity.kineticGradientLimit_cutoffScalarBounds
      U hUlip γ ε hγ hε χ hχ B hB N hN
  obtain ⟨Aforce, hforce⟩ :=
    GKEK.Internal.Capacity.kineticGradientLimit_cutoffForceAbsorption
      U hUlip γ ε hγ hε χ hχ hχnonneg B hB
  let ρ : GKEK.Phase d → ℝ := GKEK.gibbsDensity U ε
  have hρcont : Continuous ρ := kineticGradientBound_gibbsDensityContinuous U ε hUlip
  let K₀ : Set (GKEK.Phase d) := insert 0 K
  have hK₀ : IsCompact K₀ := hK.insert 0
  have hK₀nonempty : K₀.Nonempty := ⟨0, by simp [K₀]⟩
  obtain ⟨x₀, hx₀, hρmin⟩ := hK₀.exists_isMinOn hK₀nonempty hρcont.continuousOn
  let m : ℝ := ρ x₀
  have hm : 0 < m := by
    dsimp [m, ρ, GKEK.gibbsDensity]
    exact Real.exp_pos _
  have hρlower : ∀ x ∈ K, m ≤ ρ x := by
    intro x hx
    exact hρmin (by simp [K₀, hx])
  have hKS : K ⊆ S := by
    intro x hx
    apply subset_tsupport χ
    apply Function.mem_support.mpr
    rw [hχone x hx]
    norm_num
  have hDensity :=
    GKEK.Internal.Cauchy.weightedTestsEquivalencePhaseDensityOnCompact
      U ε hε Set.univ
      (hUlip.continuous.continuousOn.mono (Set.subset_univ _)) S hS
      (Set.subset_univ _)
  let ρENN : GKEK.Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (ρ x)
  have hρENNmeas : AEMeasurable ρENN (volume.restrict S) := by
    exact (ENNReal.continuous_ofReal.comp hρcont).measurable.aemeasurable.mono_measure
      Measure.restrict_le_self
  have hρENNfinite : ∀ᵐ x ∂(volume.restrict S), ρENN x < ⊤ := by
    filter_upwards with x
    exact ENNReal.ofReal_lt_top
  have hDensityEq : (GKEK.gibbs U ε).restrict S =
      (volume.restrict S).withDensity ρENN := by
    simpa [ρENN, ρ] using hDensity.2
  let C : ℝ := (2 * A + 2 * Aforce + D) / (γ * ε)
  refine ⟨C / m, ?_⟩
  intro w hw hwB r hr hrnorm F hFloc hFnorm hweak
  let gradw : GKEK.Phase d → GKEK.Pos d :=
    fun x => GKEK.gradP (fun z => w z.2) (0, x)
  let e : GKEK.Phase d → ℝ := fun x => ‖gradw x‖ ^ 2
  let fenergy : GKEK.Phase d → ℝ := fun x => χ x * e x
  let E : ℝ := ∫ x, fenergy x ∂GKEK.gibbs U ε
  have hgradwcont : Continuous gradw :=
    kineticGradientBound_gradPContinuous w hw
  have hecont : Continuous e := (continuous_norm.comp hgradwcont).pow 2
  have hfenergySupport : ∀ x, x ∉ S → fenergy x = 0 := by
    intro x hx
    simp [fenergy, e, gradw, image_eq_zero_of_notMem_tsupport hx]
  have hfenergyIndicator : fenergy =ᵐ[GKEK.gibbs U ε] S.indicator fenergy := by
    filter_upwards with x
    by_cases hx : x ∈ S
    · simp [hx]
    · simp [hx, hfenergySupport x hx]
  have henergyRestrict : E = ∫ x in S, fenergy x ∂GKEK.gibbs U ε := by
    change (∫ x, fenergy x ∂GKEK.gibbs U ε) =
      ∫ x in S, fenergy x ∂GKEK.gibbs U ε
    rw [integral_congr_ae hfenergyIndicator, integral_indicator hS.measurableSet]
  have henergyDensity :
      (∫ x in S, fenergy x ∂GKEK.gibbs U ε) =
        ∫ x in S, ρ x * fenergy x ∂volume := by
    rw [hDensityEq]
    rw [integral_withDensity_eq_integral_toReal_smul₀ hρENNmeas hρENNfinite]
    apply integral_congr_ae
    filter_upwards with x
    change ENNReal.toReal (ENNReal.ofReal (ρ x)) • fenergy x = ρ x * fenergy x
    rw [ENNReal.toReal_ofReal (by
      dsimp [ρ, GKEK.gibbsDensity]
      exact le_of_lt (Real.exp_pos _))]
    simp [smul_eq_mul]
  have hrS : IntegrableOn r S volume :=
    hr.integrableOn_compact_subset (subset_univ S) hS
  have hrMem : MemLp r 1 (volume.restrict S) :=
    memLp_one_iff_integrable.mpr hrS
  obtain ⟨hscalarSource, hscalarAdjoint⟩ := hscalar w hw.continuous hwB r hrMem hrnorm
  have hFlocS := hFloc S hS
  have hforceBound := hforce w hw hwB F hFlocS hFnorm
  have hEnergyEq : γ * ε * E =
      (∫ x, χ x * w x * r x ∂GKEK.gibbs U ε) -
        (∫ x, inner ℝ (F x)
          (GKEK.gradP (fun z => χ z.2 * w z.2 * GKEK.gibbsDensity U ε z.2) (0, x))
          ∂volume) +
        (1 / 2) * (∫ x, w x ^ 2 * GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
          ∂GKEK.gibbs U ε) := by
    simpa [E, gradw, fenergy] using
      (GKEK.Internal.Capacity.kineticSmoothLocalEnergy
        hd U hUlip γ ε hγ hε w hw χ hχ).2 r hr F hFloc hweak
  have hcutoffNonneg : 0 ≤ E := by
    apply integral_nonneg
    intro x
    exact mul_nonneg (hχnonneg x) (sq_nonneg _)
  have hsourceUpper :
      (∫ x, χ x * w x * r x ∂GKEK.gibbs U ε) ≤ A :=
    (le_abs_self _).trans hscalarSource
  have hadjointUpper :
      (1 / 2) *
          (∫ x, w x ^ 2 * GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
            ∂GKEK.gibbs U ε) ≤ D / 2 := by
    have h := (le_abs_self _).trans hscalarAdjoint
    nlinarith
  have hforceUpper :
      -(∫ x, inner ℝ (F x)
          (GKEK.gradP (fun z => χ z.2 * w z.2 * GKEK.gibbsDensity U ε z.2) (0, x))
          ∂volume) ≤ (γ * ε / 2) * E + Aforce :=
    (neg_le_abs _).trans hforceBound
  have henergyUpper :
      γ * ε * E ≤ A + (γ * ε / 2) * E + Aforce + D / 2 := by
    rw [hEnergyEq]
    linarith [hsourceUpper, hadjointUpper, hforceUpper]
  have hcutoffBound : E ≤ (2 * A + 2 * Aforce + D) / (γ * ε) := by
    apply (le_div_iff₀ (mul_pos hγ hε)).2
    nlinarith [henergyUpper]
  have hρmulnonneg : 0 ≤ᵐ[volume.restrict S] fun x => ρ x * fenergy x := by
    filter_upwards with x
    exact mul_nonneg (le_of_lt (by
      dsimp [ρ, GKEK.gibbsDensity]
      exact Real.exp_pos _)) (mul_nonneg (hχnonneg x) (sq_nonneg _))
  have hweightedK : IntegrableOn (fun x => ρ x * fenergy x) K volume := by
    exact ((hρcont.mul (hχ.1.continuous.mul hecont)).continuousOn).integrableOn_compact hK
  have hweightedS : IntegrableOn (fun x => ρ x * fenergy x) S volume := by
    exact ((hρcont.mul (hχ.1.continuous.mul hecont)).continuousOn).integrableOn_compact hS
  have hscaledGradK : IntegrableOn (fun x => m * e x) K volume := by
    exact ((continuous_const.mul hecont).continuousOn).integrableOn_compact hK
  have hpointwise : ∀ x ∈ K, m * e x ≤ ρ x * fenergy x := by
    intro x hx
    calc
      m * e x ≤ ρ x * e x := mul_le_mul_of_nonneg_right (hρlower x hx) (sq_nonneg _)
      _ = ρ x * fenergy x := by simp [fenergy, hχone x hx]
  have hmonoK :
      (∫ x in K, m * e x ∂volume) ≤
        ∫ x in K, ρ x * fenergy x ∂volume :=
    setIntegral_mono_on hscaledGradK hweightedK hK.measurableSet hpointwise
  have hmonoS :
      (∫ x in K, ρ x * fenergy x ∂volume) ≤
        ∫ x in S, ρ x * fenergy x ∂volume :=
    setIntegral_mono_set hweightedS hρmulnonneg
      (Filter.Eventually.of_forall fun x hx => hKS hx)
  have hscale :
      m * (∫ x in K, e x ∂volume) = ∫ x in K, m * e x ∂volume := by
    rw [integral_const_mul]
  have htotal :
      m * (∫ x in K, e x ∂volume) ≤ (2 * A + 2 * Aforce + D) / (γ * ε) := by
    calc
      _ = ∫ x in K, m * e x ∂volume := hscale
      _ ≤ ∫ x in K, ρ x * fenergy x ∂volume := hmonoK
      _ ≤ ∫ x in S, ρ x * fenergy x ∂volume := hmonoS
      _ = E := by rw [← henergyDensity, ← henergyRestrict]
      _ ≤ (2 * A + 2 * Aforce + D) / (γ * ε) := hcutoffBound
  apply (le_div_iff₀ hm).2
  simpa [C, e, gradw, mul_comm] using htotal

end GKEK.Internal.Capacity

end
