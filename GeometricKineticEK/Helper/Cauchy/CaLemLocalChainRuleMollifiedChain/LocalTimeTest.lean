/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.LocalL1
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.CompactTestIntegrable
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.TestOperatorData
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MollifierSupport

/-!
# Time test for the mollified local chain rule
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Convolution Pointwise Distributions Laplacian

namespace GKEK.Internal.Cauchy

private theorem localChainRuleGradientScale {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (c : ℝ) (f : E → ℝ) (x : E) (hf : DifferentiableAt ℝ f x) :
    gradient (fun y => c * f y) x = c • gradient f x := by
  unfold gradient
  rw [fderiv_const_mul hf c]
  simp

private theorem localChainRuleKernelProductAdjoint {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (direction : GKEK.KineticOperatorDirection)
    (θ : ℝ → ℝ) (k : Phase d → ℝ) (hk : ContDiff ℝ ∞ k)
    (x : Phase d) (t : ℝ) (y : Phase d) :
    GKEK.spacetimeLebesgueAdjointFor direction U γ ε
        (fun z : ℝ × Phase d => θ z.1 * k (x - z.2)) (t, y) =
      θ t * GKEK.phaseLebesgueAdjointFor direction U γ ε
        (fun y₀ => k (x - y₀)) y := by
  have hphaseQ : ContDiff ℝ ∞ (fun q : Pos d => Phase.mk q y.p) := by
    change ContDiff ℝ ∞ (fun q => WithLp.toLp 2 (q, y.p))
    exact WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const)
  have hphaseP : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk y.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (y.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hargQ : ContDiff ℝ ∞ (fun q : Pos d => x - Phase.mk q y.p) :=
    contDiff_const.sub hphaseQ
  have hargP : ContDiff ℝ ∞ (fun p : Pos d => x - Phase.mk y.q p) :=
    contDiff_const.sub hphaseP
  have hkQ : ContDiff ℝ ∞ (fun q : Pos d => k (x - Phase.mk q y.p)) := hk.comp hargQ
  have hkP : ContDiff ℝ ∞ (fun p : Pos d => k (x - Phase.mk y.q p)) := hk.comp hargP
  have hq : GKEK.gradQ
      (fun z : ℝ × Phase d => θ z.1 * k (x - z.2)) (t, y) =
      θ t • GKEK.gradQ (fun z : ℝ × Phase d => k (x - z.2)) (0, y) := by
    change gradient (fun q : Pos d => θ t * k (x - Phase.mk q y.p)) y.q = _
    exact localChainRuleGradientScale (θ t) _ y.q
      ((hkQ.differentiable (by norm_num)) y.q)
  have hp : GKEK.gradP
      (fun z : ℝ × Phase d => θ z.1 * k (x - z.2)) (t, y) =
      θ t • GKEK.gradP (fun z : ℝ × Phase d => k (x - z.2)) (0, y) := by
    change gradient (fun p : Pos d => θ t * k (x - Phase.mk y.q p)) y.p = _
    exact localChainRuleGradientScale (θ t) _ y.p
      ((hkP.differentiable (by norm_num)) y.p)
  have hlap : GKEK.lapP
      (fun z : ℝ × Phase d => θ z.1 * k (x - z.2)) (t, y) =
      θ t * GKEK.lapP (fun z : ℝ × Phase d => k (x - z.2)) (0, y) := by
    change Δ (fun p : Pos d => θ t * k (x - Phase.mk y.q p)) y.p = _
    have h := InnerProductSpace.laplacian_smul (𝕜 := ℝ)
      (f := fun p : Pos d => k (x - Phase.mk y.q p)) (x := y.p) (θ t)
      (hkP.contDiffAt.of_le (by simp))
    have hfun : (fun p : Pos d => θ t * k (x - Phase.mk y.q p)) =
        θ t • (fun p : Pos d => k (x - Phase.mk y.q p)) := by
      funext p
      simp
    rw [hfun]
    simpa [GKEK.lapP] using h
  cases direction <;>
    simp only [GKEK.spacetimeLebesgueAdjointFor, GKEK.phaseLebesgueAdjointFor,
      GKEK.spatialLebesgueAdjointFor] <;>
    rw [hq, hp, hlap] <;>
    simp only [real_inner_smul_right, GKEK.spatialLebesgueAdjoint,
      GKEK.spatialLebesgueAdjointOfAdjOp] <;> ring_nf

private theorem localChainRuleProductWeakTest {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (direction : GKEK.KineticOperatorDirection)
    (I : Set ℝ) (D : Set (Phase d)) (hI : IsOpen I) (hD : IsOpen D)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hθI : tsupport θ ⊆ I) (x : Phase d) (hx : Metric.closedBall x δ.1 ⊆ D)
    (u s : ℝ × Phase d → ℝ)
    (hEq : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ I ×ˢ D →
      GKEK.OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε u ψ =
        ∫ z in I ×ˢ D, s z * ψ z ∂(volume.prod volume)) :
    ((GKEK.IsSmoothCompactTimePhaseTest
        (fun z => θ z.1 * phaseMollifier φ δ (x - z.2)) ∧
      tsupport (fun z => θ z.1 * phaseMollifier φ δ (x - z.2)) ⊆ I ×ˢ D) ∧
      tsupport (fun z => θ z.1 * phaseMollifier φ δ (x - z.2)) ⊆
        tsupport θ ×ˢ Metric.closedBall x δ.1) ∧
    (∫ z in I ×ˢ D, u z *
        (-(deriv θ z.1 * phaseMollifier φ δ (x - z.2)) -
          θ z.1 * GKEK.phaseLebesgueAdjointFor direction U γ ε
            (fun y => phaseMollifier φ δ (x - y)) z.2)
        ∂(volume.prod volume) =
      ∫ z in I ×ˢ D,
        s z * (θ z.1 * phaseMollifier φ δ (x - z.2)) ∂(volume.prod volume)) := by
  let k : Phase d → ℝ := phaseMollifier φ δ
  let κ : Phase d → ℝ := fun y => k (x - y)
  let ψ : ℝ × Phase d → ℝ := fun z => θ z.1 * κ z.2
  have hKernel := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hk : ContDiff ℝ ∞ k := hKernel.1.1
  have hκ : ContDiff ℝ ∞ κ := hk.comp (by fun_prop)
  have hκSupport : tsupport κ ⊆ Metric.closedBall x δ.1 := by
    change closure (Function.support κ) ⊆ Metric.closedBall x δ.1
    apply closure_minimal
    · intro y hy
      have hyKernel : x - y ∈ Function.support k := by
        simpa [κ] using hy
      have hysupport : x - y ∈ tsupport k := subset_tsupport k hyKernel
      have hyball := hKernel.2.1 hysupport
      have hnorm : ‖x - y‖ ≤ δ.1 := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hyball
      rw [Metric.mem_closedBall, dist_eq_norm]
      simpa [norm_sub_rev] using hnorm
    · exact Metric.isClosed_closedBall
  have hTcompact : IsCompact (tsupport θ) := hθc
  have hBcompact : IsCompact (Metric.closedBall x δ.1) := isCompact_closedBall x δ.1
  have hProdCompact : IsCompact (tsupport θ ×ˢ Metric.closedBall x δ.1) :=
    hTcompact.prod hBcompact
  have hProdClosed : IsClosed (tsupport θ ×ˢ Metric.closedBall x δ.1) :=
    hProdCompact.isClosed
  have hψSupport : Function.support ψ ⊆ tsupport θ ×ˢ Metric.closedBall x δ.1 := by
    intro z hz
    have hzprod : θ z.1 * κ z.2 ≠ 0 := by
      simpa [Function.mem_support, ψ] using hz
    have hθne : θ z.1 ≠ 0 := fun hzero => hzprod (by simp [hzero])
    have hκne : κ z.2 ≠ 0 := fun hzero => hzprod (by simp [hzero])
    exact ⟨subset_tsupport θ (Function.mem_support.mpr hθne),
      hκSupport (subset_tsupport κ (Function.mem_support.mpr hκne))⟩
  have hψtsupport : tsupport ψ ⊆ tsupport θ ×ˢ Metric.closedBall x δ.1 :=
    closure_minimal hψSupport hProdClosed
  have hψc : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact hProdCompact hψSupport
  have hψcd : ContDiff ℝ ∞ ψ := by
    dsimp [ψ, κ]
    exact (hθ.comp (by fun_prop)).mul
      (hκ.comp (by fun_prop))
  have hψtest : GKEK.IsSmoothCompactTimePhaseTest ψ := ⟨hψcd, hψc⟩
  have hψD : tsupport ψ ⊆ I ×ˢ D := by
    intro z hz
    have hzProd := hψtsupport hz
    exact ⟨hθI hzProd.1, hx hzProd.2⟩
  have htime (z : ℝ × Phase d) :
      GKEK.dT ψ z = deriv θ z.1 * κ z.2 := by
    simp [GKEK.dT, ψ]
  have hadj (z : ℝ × Phase d) :
      GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ z =
        θ z.1 * GKEK.phaseLebesgueAdjointFor direction U γ ε κ z.2 := by
    rcases z with ⟨t, y⟩
    change GKEK.spacetimeLebesgueAdjointFor direction U γ ε
        (fun z => θ z.1 * k (x - z.2)) (t, y) = _
    simpa [κ] using localChainRuleKernelProductAdjoint U γ ε direction θ k hk x t y
  have htest := hEq ψ hψtest hψD
  refine ⟨⟨⟨hψtest, hψD⟩, hψtsupport⟩, ?_⟩
  calc
    _ = GKEK.OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε u ψ := by
      unfold GKEK.OrdinaryParabolicTestPairing
      apply MeasureTheory.integral_congr_ae
      filter_upwards [] with z
      rw [htime z, hadj z]
    _ = ∫ z in I ×ˢ D, s z * ψ z ∂(volume.prod volume) := htest
    _ = _ := by
      apply MeasureTheory.setIntegral_congr_fun (hI.prod hD).measurableSet
      intro z hz
      simp [ψ, κ, k]

/-- The mollified chain step in the proof of Lemma (ca:lem:local-chain-rule); for every compactly
supported smooth time test contained in the open time domain, the phase mollification satisfies its
scalar weak time identity and the right-hand side is integrable. -/
theorem localChainMollifiedScalarTimeTest {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (direction : GKEK.KineticOperatorDirection)
    (I : Set ℝ) (D : Set (Phase d)) (hI : IsOpen I) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (GKEK.projQ D) U)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (u s : ℝ × Phase d → ℝ)
    (hu : LocallyIntegrableOn u (I ×ˢ D) (volume.prod volume))
    (hs : LocallyIntegrableOn s (I ×ˢ D) (volume.prod volume))
    (hEq : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ I ×ˢ D →
      GKEK.OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε u ψ =
        ∫ z in I ×ˢ D, s z * ψ z ∂(volume.prod volume))
    (x : Phase d) (hx : x ∈ phaseδInterior D δ.1)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hθI : tsupport θ ⊆ I) :
    (∫ t, -(deriv θ t * spacetimePhaseMollify φ δ u t x) ∂volume) =
      ∫ t, θ t * (spacetimePhaseMollify φ δ s t x +
        ∫ y, u (t, y) * GKEK.phaseLebesgueAdjointFor direction U γ ε
          (fun y₀ => phaseMollifier φ δ (x - y₀)) y ∂volume) ∂volume ∧
    Integrable (fun t => θ t * (spacetimePhaseMollify φ δ s t x +
      ∫ y, u (t, y) * GKEK.phaseLebesgueAdjointFor direction U γ ε
        (fun y₀ => phaseMollifier φ δ (x - y₀)) y ∂volume)) volume := by
  classical
  let T : Set ℝ := tsupport θ
  let B : Set (Phase d) := Metric.closedBall x δ.1
  let K : Set (ℝ × Phase d) := T ×ˢ B
  let k : Phase d → ℝ := phaseMollifier φ δ
  let κ : Phase d → ℝ := fun y => k (x - y)
  let ψ : ℝ × Phase d → ℝ := fun z => θ z.1 * κ z.2
  let S : ℝ × Phase d → ℝ := GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ
  let P : ℝ × Phase d → ℝ := fun z => -GKEK.dT ψ z - S z
  let Fdt : ℝ × Phase d → ℝ := fun z => u z * (-GKEK.dT ψ z)
  let Fop : ℝ × Phase d → ℝ := fun z => u z * (-S z)
  let Fsrc : ℝ × Phase d → ℝ := fun z => s z * ψ z
  let J : ℝ → ℝ := fun t => ∫ y,
    u (t, y) * GKEK.phaseLebesgueAdjointFor direction U γ ε κ y ∂volume
  let R : ℝ → ℝ := fun t => spacetimePhaseMollify φ δ s t x
  have hTB : IsCompact K := hθc.prod (isCompact_closedBall x δ.1)
  have hθIsub : tsupport θ ⊆ I := hθI
  have hKsub : K ⊆ I ×ˢ D := by
    intro z hz
    exact ⟨hθIsub hz.1, hx hz.2⟩
  have hproduct := localChainRuleProductWeakTest U γ ε direction I D hI hD
    φ hφ δ θ hθ hθc hθIsub x hx u s hEq
  have hψtest : GKEK.IsSmoothCompactTimePhaseTest ψ := hproduct.1.1.1
  have hψD : tsupport ψ ⊆ I ×ˢ D := hproduct.1.1.2
  have hψK : tsupport ψ ⊆ K := hproduct.1.2
  have hKernel := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hk : ContDiff ℝ ∞ k := hKernel.1.1
  have htime (z : ℝ × Phase d) : GKEK.dT ψ z = deriv θ z.1 * κ z.2 := by
    simp [GKEK.dT, ψ]
  have hadj (z : ℝ × Phase d) :
      S z = θ z.1 * GKEK.phaseLebesgueAdjointFor direction U γ ε κ z.2 := by
    rcases z with ⟨t, y⟩
    change GKEK.spacetimeLebesgueAdjointFor direction U γ ε
      (fun z => θ z.1 * k (x - z.2)) (t, y) = _
    simpa [S, κ] using localChainRuleKernelProductAdjoint U γ ε direction θ k hk x t y
  have hproductIdentity :
      (∫ z in I ×ˢ D,
        u z * (-(GKEK.dT ψ z) - S z) ∂(volume.prod volume)) =
      ∫ z in I ×ˢ D, s z * ψ z ∂(volume.prod volume) := by
    calc
      _ = ∫ z in I ×ˢ D,
          u z * (-(deriv θ z.1 * κ z.2) -
            θ z.1 * GKEK.phaseLebesgueAdjointFor direction U γ ε κ z.2)
            ∂(volume.prod volume) := by
              apply MeasureTheory.integral_congr_ae
              filter_upwards [] with z
              rw [htime z, hadj z]
      _ = _ := hproduct.2
  have hOp := parabolicLebesgueTestOperators_compactData U γ ε hγ hε
    direction D hD hUloc ψ hψtest (by
      intro z hz
      exact ⟨Set.mem_univ _, hψD hz |>.2⟩)
  obtain ⟨Bop, hBop⟩ := hOp.2.2.2.2
  have hKdom : K ⊆ I ×ˢ D := hKsub
  have hSsm : StronglyMeasurable S := hOp.1
  have hSsupport : Function.support S ⊆ K := by
    intro z hz
    have hzt : z ∈ tsupport S := subset_tsupport S
      (Function.mem_support.mpr (by simpa [S] using hz))
    exact hψK (hOp.2.2.1 hzt)
  have hPsupport : Function.support P ⊆ K := by
    intro z hz
    have hzt : z ∈ tsupport P := subset_tsupport P
      (Function.mem_support.mpr (by simpa [P] using hz))
    exact hψK (hOp.2.2.2.1 hzt)
  have hdtData := GKEK.Internal.Wells.thermal_test_derivatives ψ hψtest.1
  have hdtCont : Continuous (GKEK.dT ψ) := hdtData.1.1.continuous
  have hdtSupport : Function.support (GKEK.dT ψ) ⊆ K := by
    intro z hz
    exact hψK (hdtData.1.2 (subset_tsupport _ hz))
  have hψSupport : Function.support ψ ⊆ K :=
    (subset_tsupport ψ).trans hψK
  have hdtBound : ∃ C : ℝ, ∀ z ∈ K, ‖GKEK.dT ψ z‖ ≤ C :=
    hTB.exists_bound_of_continuousOn hdtCont.continuousOn
  have hSBound : ∀ z ∈ K, ‖S z‖ ≤ Bop := fun z _ => (hBop z).1
  have hψBound : ∃ C : ℝ, ∀ z ∈ K, ‖ψ z‖ ≤ C :=
    hTB.exists_bound_of_continuousOn hψtest.1.continuous.continuousOn
  obtain ⟨Bdt, hBdt⟩ := hdtBound
  obtain ⟨Bψ, hBψ⟩ := hψBound
  have hFdtInt : Integrable Fdt (volume.prod volume) := by
    simpa [Fdt] using integrable_bilinear_of_compact_test
      (volume.prod volume) (I ×ˢ D) u hu (ContinuousLinearMap.mul ℝ ℝ)
      (fun z => -GKEK.dT ψ z) (hdtCont.neg.stronglyMeasurable)
      K hTB hKdom (by
        intro z hz
        have hne : GKEK.dT ψ z ≠ 0 := by
          simpa [Function.mem_support] using hz
        exact hdtSupport (Function.mem_support.mpr hne)) Bdt (fun z hz => by
          simpa [norm_neg] using hBdt z hz)
  have hFopInt : Integrable Fop (volume.prod volume) := by
    simpa [Fop, S] using integrable_bilinear_of_compact_test
      (volume.prod volume) (I ×ˢ D) u hu (ContinuousLinearMap.mul ℝ ℝ)
      (fun z => -S z) hSsm.neg K hTB hKdom (by
        intro z hz
        have hne : S z ≠ 0 := by
          simpa [Function.mem_support] using hz
        exact hSsupport (Function.mem_support.mpr hne)) Bop (fun z hz => by
          rw [norm_neg]
          exact hSBound z hz)
  have hFsrcInt : Integrable Fsrc (volume.prod volume) := by
    simpa [Fsrc, ψ] using integrable_bilinear_of_compact_test
      (volume.prod volume) (I ×ˢ D) s hs (ContinuousLinearMap.mul ℝ ℝ)
      ψ hψtest.1.continuous.stronglyMeasurable K hTB hKdom
      (by
        intro z hz
        have hne : ψ z ≠ 0 := by
          simpa [Function.mem_support] using hz
        exact hψSupport (Function.mem_support.mpr hne)) Bψ (fun z hz => hBψ z hz)
  have hFullEq : ∫ z, Fdt z + Fop z ∂(volume.prod volume) =
      ∫ z, Fsrc z ∂(volume.prod volume) := by
    have hleftSupport : Function.support (fun z => u z * P z) ⊆ I ×ˢ D := by
      intro z hz
      have hprodNe : u z * P z ≠ 0 := Function.mem_support.mp hz
      have hPne : P z ≠ 0 := by
        intro hzero
        exact hprodNe (by simp [hzero])
      exact hKsub (hPsupport (Function.mem_support.mpr hPne))
    have hrightSupport : Function.support Fsrc ⊆ I ×ˢ D := by
      intro z hz
      have hsrcNe : Fsrc z ≠ 0 := Function.mem_support.mp hz
      have hψne : ψ z ≠ 0 := by
        intro hzero
        exact hsrcNe (by simp [Fsrc, hzero])
      exact hψD (subset_tsupport ψ (Function.mem_support.mpr hψne))
    have hleftZero : ∀ z, z ∉ I ×ˢ D → u z * P z = 0 := by
      intro z hz
      by_contra hne
      exact hz (hleftSupport (Function.mem_support.mpr hne))
    have hrightZero : ∀ z, z ∉ I ×ˢ D → Fsrc z = 0 := by
      intro z hz
      by_contra hne
      exact hz (hrightSupport (Function.mem_support.mpr hne))
    have hEqUniv : ∫ z, u z * P z ∂(volume.prod volume) =
        ∫ z, Fsrc z ∂(volume.prod volume) := by
      calc
        _ = ∫ z in I ×ˢ D, u z * P z ∂(volume.prod volume) :=
          (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hleftZero).symm
        _ = ∫ z in I ×ˢ D, s z * ψ z ∂(volume.prod volume) := hproductIdentity
        _ = _ := MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hrightZero
    calc
      _ = ∫ z, u z * P z ∂(volume.prod volume) := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards [] with z
        simp [P, Fdt, Fop]
        ring
      _ = _ := hEqUniv
  have hSplit : ∫ z, Fdt z ∂(volume.prod volume) +
      ∫ z, Fop z ∂(volume.prod volume) =
        ∫ z, Fsrc z ∂(volume.prod volume) := by
    rw [← MeasureTheory.integral_add hFdtInt hFopInt]
    exact hFullEq
  have hdtFub := MeasureTheory.integral_prod Fdt hFdtInt
  have hopFub := MeasureTheory.integral_prod Fop hFopInt
  have hsrcFub := MeasureTheory.integral_prod Fsrc hFsrcInt
  have hdtInner (t : ℝ) :
      (∫ y, u (t, y) * (-GKEK.dT ψ (t, y)) ∂volume) =
        -(deriv θ t * spacetimePhaseMollify φ δ u t x) := by
    calc
      _ = ∫ y, (-deriv θ t) * (u (t, y) * κ y) ∂volume := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards [] with y
        rw [htime (t, y)]
        ring
      _ = (-deriv θ t) * ∫ y, u (t, y) * κ y ∂volume :=
        MeasureTheory.integral_const_mul _ _
      _ = _ := by simp [spacetimePhaseMollify, phaseMollify, κ, k]
  have hopInner (t : ℝ) :
      (∫ y, u (t, y) * (-S (t, y)) ∂volume) = -θ t * J t := by
    calc
      _ = ∫ y, (-θ t) *
          (u (t, y) * GKEK.phaseLebesgueAdjointFor direction U γ ε κ y)
          ∂volume := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards [] with y
        rw [hadj (t, y)]
        ring
      _ = _ := MeasureTheory.integral_const_mul _ _
  have hsrcInner (t : ℝ) :
      (∫ y, s (t, y) * ψ (t, y) ∂volume) = θ t * R t := by
    calc
      _ = ∫ y, θ t * (s (t, y) * κ y) ∂volume := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards [] with y
        simp [ψ, κ]
        ring
      _ = _ := by simp [R, spacetimePhaseMollify, phaseMollify, κ, k,
        MeasureTheory.integral_const_mul]
  have hdtOuter : ∫ z, Fdt z ∂(volume.prod volume) =
      ∫ t, -(deriv θ t * spacetimePhaseMollify φ δ u t x) ∂volume := by
    rw [hdtFub]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hdtInner)
  have hopOuter : ∫ z, Fop z ∂(volume.prod volume) =
      ∫ t, -θ t * J t ∂volume := by
    rw [hopFub]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hopInner)
  have hsrcOuter : ∫ z, Fsrc z ∂(volume.prod volume) =
      ∫ t, θ t * R t ∂volume := by
    rw [hsrcFub]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hsrcInner)
  have hOuterEq :
      (∫ t, -(deriv θ t * spacetimePhaseMollify φ δ u t x) ∂volume) +
          (∫ t, -θ t * J t ∂volume) =
        ∫ t, θ t * R t ∂volume := by
    calc
      _ = (∫ z, Fdt z ∂(volume.prod volume)) +
          (∫ z, Fop z ∂(volume.prod volume)) := by rw [hdtOuter, hopOuter]
      _ = _ := by rw [hSplit, hsrcOuter]
  have hJInt : Integrable (fun t => θ t * J t) volume := by
    have hneg : Integrable (fun t => -θ t * J t) volume :=
      hFopInt.integral_prod_left.congr
        (Filter.Eventually.of_forall hopInner)
    have heq : (fun t => -θ t * J t) = fun t => -(θ t * J t) := by
      funext t
      ring
    rw [heq] at hneg
    exact hneg.neg.congr (Filter.Eventually.of_forall fun t => by simp)
  have hRInt : Integrable (fun t => θ t * R t) volume := by
    exact hFsrcInt.integral_prod_left.congr
      (Filter.Eventually.of_forall hsrcInner)
  have hFullScalar :
      ∫ t, -(deriv θ t * spacetimePhaseMollify φ δ u t x) ∂volume =
        ∫ t, θ t * (R t + J t) ∂volume := by
    have hsum := hOuterEq
    have hJneg : ∫ t, -θ t * J t ∂volume =
        -(∫ t, θ t * J t ∂volume) := by
      have hEqFun : (fun t => -θ t * J t) = fun t => -(θ t * J t) := by
        funext t
        ring
      rw [hEqFun, MeasureTheory.integral_neg]
    rw [hJneg] at hsum
    have halg :
        (∫ t, -(deriv θ t * spacetimePhaseMollify φ δ u t x) ∂volume) =
          (∫ t, θ t * R t ∂volume) + (∫ t, θ t * J t ∂volume) := by
      linarith
    calc
      _ = (∫ t, θ t * R t ∂volume) + (∫ t, θ t * J t ∂volume) := halg
      _ = ∫ t, θ t * (R t + J t) ∂volume := by
        rw [← MeasureTheory.integral_add hRInt hJInt]
        apply MeasureTheory.integral_congr_ae
        filter_upwards [] with t
        ring
  have hthetaSumInt : Integrable (fun t => θ t * R t + θ t * J t) volume :=
    hRInt.add hJInt
  have hthetaTargetInt : Integrable (fun t => θ t * (R t + J t)) volume := by
    apply hthetaSumInt.congr
    filter_upwards [] with t
    ring
  exact ⟨hFullScalar, hthetaTargetInt⟩

end GKEK.Internal.Cauchy

end
