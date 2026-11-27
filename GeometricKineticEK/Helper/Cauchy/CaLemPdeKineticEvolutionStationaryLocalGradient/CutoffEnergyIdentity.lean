/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison.ChainRule
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.LocalPhaseAdjoint
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyCutoff.SmoothLebesguePairing
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.PhaseOperatorBounds

import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Stationary cutoff energy identity
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Laplacian

namespace GKEK.Internal.Cauchy

private theorem stationaryCutoffEnergy_gradPEqProjection {d : ℕ}
    (f : Phase d → ℝ) (hf : ContDiff ℝ ∞ f) (x : Phase d) :
    GKEK.gradP (fun z => f z.2) (0, x) = Phase.p (gradient f x) := by
  have hinner (p : Pos d) :
      inner ℝ p (GKEK.gradP (fun z => f z.2) (0, x)) =
        inner ℝ (Phase.p (gradient f x)) p := by
    have hsplit := phase_fderiv_eq_inner_gradQ_add_inner_gradP f
      (hf.of_le (by norm_num)) x 0 p
    have hgrad : inner ℝ (gradient f x) (Phase.mk 0 p) =
        fderiv ℝ f x (Phase.mk 0 p) := inner_gradient_left
    calc
      inner ℝ p (GKEK.gradP (fun z => f z.2) (0, x)) =
          fderiv ℝ f x (Phase.mk 0 p) := by simpa using hsplit.symm
      _ = inner ℝ (gradient f x) (Phase.mk 0 p) := hgrad.symm
      _ = inner ℝ (Phase.p (gradient f x)) p := by
        rw [WithLp.prod_inner_apply]
        simp [Phase.mk, Phase.p]
  let v := GKEK.gradP (fun z => f z.2) (0, x)
  let w := Phase.p (gradient f x)
  have hinner' (p : Pos d) : inner ℝ p v = inner ℝ w p := by
    simpa [v, w] using hinner p
  have hself : inner ℝ (v - w) (v - w) = 0 := by
    simp only [inner_sub_left, inner_sub_right]
    have hv := hinner' v
    have hw := hinner' w
    have hsym := real_inner_comm v w
    nlinarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

private theorem stationaryCutoffEnergy_gradPContinuous {d : ℕ}
    (f : Phase d → ℝ) (hf : ContDiff ℝ ∞ f) :
    Continuous (fun x => GKEK.gradP (fun z => f z.2) (0, x)) := by
  have hp : Continuous (Phase.p : Phase d → Pos d) := by
    change Continuous ((Prod.snd : Pos d × Pos d → Pos d) ∘ WithLp.ofLp)
    exact continuous_snd.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
  have heq : (fun x : Phase d => GKEK.gradP (fun z => f z.2) (0, x)) =
      fun x => Phase.p (gradient f x) := by
    funext x
    exact stationaryCutoffEnergy_gradPEqProjection f hf x
  rw [heq]
  change Continuous (Phase.p ∘ gradient f)
  exact hp.comp <| (InnerProductSpace.toDual ℝ (Phase d)).symm.continuous.comp
    (hf.continuous_fderiv (by norm_num))

/-- The stationary local gradient step in the proof of Lemma (ca:lem:pde-kinetic-evolution); the
stationary square chain rule gives the local cutoff energy identity. -/
theorem stationary_cutoff_energy_identity {d : ℕ} (U : Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (f : Phase d → ℝ) (hf : ContDiff ℝ ∞ f)
    (χ : Phase d → ℝ) (hχ : IsPhaseTest χ) :
    (∫ x, (χ x * f x) * (-GKEK.generator U γ ε (fun z => f z.2) (0, x)) ∂volume) =
      γ * ε * (∫ x, χ x * ‖GKEK.gradP (fun z => f z.2) (0, x)‖ ^ 2 ∂volume) -
        (1 / 2 : ℝ) *
          (∫ x, f x ^ 2 * GKEK.phaseLebesgueAdjointFor .forward U γ ε χ x ∂volume) := by
  let fT : ℝ × Phase d → ℝ := fun z => f z.2
  let f2 : Phase d → ℝ := fun x => f x ^ 2
  let f2T : ℝ × Phase d → ℝ := fun z => f z.2 ^ 2
  let Lf : Phase d → ℝ := fun x => GKEK.generator U γ ε fT (0, x)
  let Lf2 : Phase d → ℝ := fun x => GKEK.generator U γ ε f2T (0, x)
  let gradSq : Phase d → ℝ := fun x => ‖GKEK.gradP fT (0, x)‖ ^ 2
  let B : Phase d → ℝ := GKEK.phaseLebesgueAdjointFor .forward U γ ε χ
  let K : Set (Phase d) := tsupport χ
  have hK : IsCompact K := by simpa [K] using hχ.2.isCompact
  have hUloc : LocallyLipschitzOn (GKEK.projQ (Set.univ : Set (Phase d))) U := by
    simpa [GKEK.projQ] using hLip.locallyLipschitzOn
  have hf2 : ContDiff ℝ ∞ f2 := by
    dsimp [f2]
    exact hf.pow 2
  obtain ⟨G, hGsmooth, hGcompact, _, hGlocal⟩ :=
    hf2.contDiffOn.exists_contDiff_eventuallyEq_on_isCompact hK isOpen_univ
      (Set.subset_univ K)
  have hGtest : IsPhaseTest G := ⟨hGsmooth, hGcompact⟩
  have hGtop : MemLp G ⊤ volume :=
    hGsmooth.continuous.memLp_of_hasCompactSupport hGcompact
  have hχL2 : MemLp χ 2 volume :=
    hχ.1.continuous.memLp_of_hasCompactSupport hχ.2
  have hSmooth := kineticCauchySmoothLebesguePairing U γ ε hγ hε hLip G χ
    hGtest hχ .forward
  rcases hSmooth with ⟨hAG, _hBint, hBsupport, hPair⟩
  have hOperatorData := weightedTestsEquivalencePhaseOperatorData U γ ε hγ hε
    (Set.univ : Set (Phase d)) isOpen_univ hUloc .forward χ hχ (Set.subset_univ _)
  have hOmeas : Measurable (fun x => -B x) := by
    simpa [B] using hOperatorData.2.1
  have hOtsupport : tsupport (fun x => -B x) ⊆ K := by
    simpa [B, K] using hOperatorData.2.2.2.1
  obtain ⟨C, _hC, hBounds⟩ := hOperatorData.2.2.2.2
  have hObound : ∀ᵐ x ∂(volume.restrict K), ‖-B x‖ ≤ C := by
    filter_upwards [hBounds] with x hx
    simpa [B] using hx.2
  let O : Phase d → ℝ := fun x => -B x
  have hOrestricted : Integrable O (volume.restrict K) := by
    change IntegrableOn O K volume
    apply IntegrableOn.of_bound hK.measure_lt_top
      (by simpa [O] using hOmeas.aestronglyMeasurable) C
    filter_upwards [hObound] with x hx
    simpa [O] using hx
  have hOglobal : Integrable O volume := by
    apply (integrableOn_iff_integrable_of_support_subset
      ((subset_tsupport O).trans hOtsupport)).mp
    exact hOrestricted
  have hBint : Integrable B volume := by
    simpa [O] using hOglobal.neg
  have hTransfer := phaseOperator_integral_mul_congr_of_eventuallyEq U U hLip γ ε hγ hε
    .forward f2 G χ (hGsmooth.of_le (by norm_num)) hχL2
    (fun x hx => hGlocal.2 x hx) (fun _ _ => Filter.EventuallyEq.rfl) hAG
  have hIntLf2 : Integrable (fun x => χ x * Lf2 x) volume := by
    simpa [Lf2, f2T] using hTransfer.1
  have hGB : Integrable (G * B) volume := hBint.mul_of_top_right hGtop
  have hIntf2B : Integrable (fun x => f2 x * B x) volume := by
    apply hGB.congr (Filter.Eventually.of_forall ?_)
    intro x
    by_cases hx : x ∈ K
    · have hEq : G x = f2 x := (hGlocal.2 x hx).eq_of_nhds
      simp [B, hEq]
    · have hBzero : B x = 0 := by
        by_contra hne
        exact hx (hBsupport (Function.mem_support.mpr hne))
      simp [B, hBzero]
  have hAdjoint := phaseLebesgueAdjoint_pairing_of_contDiffOn U γ ε hγ hε
    .forward Set.univ isOpen_univ hUloc f2 hf2.contDiffOn χ hχ (Set.subset_univ _)
  have hPairing :
      (∫ x in Set.univ, f2 x * (-B x) ∂volume) =
        -(∫ x, χ x * Lf2 x ∂volume) := by
    simpa [GKEK.OrdinaryPhaseTestPairing, B, Lf2, f2T] using hAdjoint
  have hNegAdjoint :
      (∫ x in Set.univ, f2 x * (-B x) ∂volume) =
        -(∫ x, f2 x * B x ∂volume) := by
    simp only [MeasureTheory.setIntegral_univ]
    calc
      (∫ x, f2 x * (-B x) ∂volume) = ∫ x, -(f2 x * B x) ∂volume := by
        apply integral_congr_ae
        filter_upwards with x
        ring
      _ = -(∫ x, f2 x * B x ∂volume) := integral_neg _
  have hAdjointIdentity :
      (∫ x, f2 x * B x ∂volume) = ∫ x, χ x * Lf2 x ∂volume := by
    exact neg_injective (hNegAdjoint.symm.trans hPairing)
  have hgradContinuous : Continuous (fun x => GKEK.gradP fT (0, x)) := by
    simpa [fT] using stationaryCutoffEnergy_gradPContinuous f hf
  have hgradSqContinuous : Continuous gradSq := by
    dsimp [gradSq]
    exact (continuous_norm.comp hgradContinuous).pow 2
  have hEnergyContinuous : Continuous (fun x => χ x * gradSq x) :=
    hχ.1.continuous.mul hgradSqContinuous
  have hEnergySupport : tsupport (fun x => χ x * gradSq x) ⊆ K := by
    simpa [K, gradSq] using (tsupport_mul_subset_left :
      tsupport (fun x => χ x * ‖GKEK.gradP fT (0, x)‖ ^ 2) ⊆ tsupport χ)
  have hEnergyCompact : HasCompactSupport (fun x => χ x * gradSq x) :=
    HasCompactSupport.of_support_subset_isCompact hK <|
      (subset_tsupport _).trans hEnergySupport
  have hIntEnergy : Integrable (fun x => χ x * gradSq x) volume :=
    hEnergyContinuous.integrable_of_hasCompactSupport hEnergyCompact
  have hchain (x : Phase d) :
      Lf2 x = 2 * f x * Lf x + 2 * γ * ε * gradSq x := by
    have h := comparisonChainRule U γ ε hγ hε hLip fT
      (hf.comp (by fun_prop)) (fun t : ℝ => t ^ 2) (by fun_prop) (0, x)
    have hdt : GKEK.dT fT (0, x) = 0 := by simp [GKEK.dT, fT]
    have hdt2 : GKEK.dT f2T (0, x) = 0 := by simp [GKEK.dT, f2T]
    have hderiv : deriv (fun t : ℝ => t ^ 2) (f x) = 2 * f x := by
      simp
    have hderiv2 : deriv (deriv (fun t : ℝ => t ^ 2)) (f x) = 2 := by
      have hderivFun : deriv (fun t : ℝ => t ^ 2) = fun t => 2 * t := by
        funext t
        simp
      rw [hderivFun]
      simp
    change GKEK.dT f2T (0, x) - Lf2 x =
      deriv (fun t : ℝ => t ^ 2) (f x) *
          (GKEK.dT fT (0, x) - Lf x) -
        γ * ε * deriv (deriv (fun t : ℝ => t ^ 2)) (f x) * gradSq x at h
    rw [hdt, hdt2, hderiv, hderiv2] at h
    dsimp [Lf, Lf2] at h ⊢
    linarith
  have hIntfLf : Integrable (fun x => χ x * f x * Lf x) volume := by
    have hA : Integrable (fun x => (1 / 2 : ℝ) * (χ x * Lf2 x)) volume :=
      hIntLf2.const_mul _
    have hB' : Integrable (fun x => γ * ε * (χ x * gradSq x)) volume :=
      hIntEnergy.const_mul _
    have hpoint (x : Phase d) :
        χ x * f x * Lf x = (1 / 2 : ℝ) * (χ x * Lf2 x) -
          γ * ε * (χ x * gradSq x) := by
      rw [hchain x]
      ring
    exact (hA.sub hB').congr (Filter.Eventually.of_forall (fun x => (hpoint x).symm))
  have hIntChain :
      (∫ x, χ x * Lf2 x ∂volume) =
        2 * (∫ x, χ x * f x * Lf x ∂volume) +
          2 * γ * ε * (∫ x, χ x * gradSq x ∂volume) := by
    calc
      _ = ∫ x, 2 * (χ x * f x * Lf x) + 2 * γ * ε * (χ x * gradSq x) ∂volume := by
        apply integral_congr_ae
        filter_upwards with x
        rw [hchain x]
        ring
      _ = _ := by
        rw [integral_add (hIntfLf.const_mul 2) (hIntEnergy.const_mul (2 * γ * ε))]
        simp [integral_const_mul, mul_assoc]
  have hNegLf :
      (∫ x, (χ x * f x) * (-Lf x) ∂volume) =
        -(∫ x, χ x * f x * Lf x ∂volume) := by
    calc
      _ = ∫ x, -(χ x * f x * Lf x) ∂volume := by
        apply integral_congr_ae
        filter_upwards with x
        ring
      _ = _ := integral_neg _
  change (∫ x, (χ x * f x) * (-Lf x) ∂volume) =
      γ * ε * (∫ x, χ x * gradSq x ∂volume) -
        (1 / 2 : ℝ) * (∫ x, f2 x * B x ∂volume)
  rw [hNegLf, hAdjointIdentity, hIntChain]
  ring

end GKEK.Internal.Cauchy

end
