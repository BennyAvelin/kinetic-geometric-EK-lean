/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs
public import GeometricKineticEK.Helper.Cauchy.CaLemPositionConstant
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.LocalL1

/-! # Vanishing stationary limit for absorbed evolutions -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Capacity

private theorem pdeAbsorptionVanishingConstantVolumeAbsolutelyContinuousGibbs {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hUlip : LocallyLipschitz U) :
    volume ≪ GKEK.gibbs U ε := by
  have hρ : AEMeasurable
      (fun x : GKEK.Phase d => ENNReal.ofReal
        (Real.exp (-GKEK.ham U x / ε))) volume := by
    have hU : Continuous U := hUlip.continuous
    have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) :=
      WithLp.continuous_fst 2 _ _
    have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
      WithLp.continuous_snd 2 _ _
    have hham : Continuous (GKEK.ham U) := by
      unfold GKEK.ham
      exact (hU.comp hq).add (((continuous_norm.comp hp).pow 2).div_const 2)
    exact (ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp (hham.neg.div_const ε))).measurable.aemeasurable
  have hρpos : ∀ᵐ x ∂volume,
      ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε)) ≠ 0 := by
    filter_upwards with x
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.exp_pos _
  have h := MeasureTheory.withDensity_absolutelyContinuous' hρ hρpos
  simpa [GKEK.gibbs] using h

set_option linter.unusedVariables false in
/-- The vanishing constant step in the proof of Lemma (ca:lem:pde-absorption-decay): the stationary
limit is zero, so the absorbed evolution converges strongly to zero in Gibbs `L²`. -/
theorem pdeAbsorptionVanishingConstant {d : ℕ} (hd : 1 ≤ d)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (hUnonneg : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε j : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hj : 0 < j)
    (A B : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (v : ℝ → GKEK.Phase d → ℝ) (h : GKEK.Phase d → ℝ)
    (hstrip : ∀ T, 0 < T → IsKineticCauchySolution .forward U γ ε T
      (fun _ => 1) (fun _ => 0)
      (fun x => j * (interior A.1 ∪ interior B.1).indicator (fun _ => 1) x) v)
    (hcont : ContinuousOn (Function.uncurry v)
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))))
    (hpoint : ∀ x, Tendsto (fun t => v t x) atTop (𝓝 (h x)))
    (hL2 : Tendsto (fun t => ∫ x, (v t x - h x) ^ 2 ∂GKEK.gibbs U ε)
      atTop (𝓝 0))
    (hmem : MemLp h (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (hzero : ∃ Gv : GKEK.Phase d → GKEK.Pos d,
      GKEK.HasWeakMomentumGradientOn Set.univ h Gv ∧
      Gv =ᵐ[GKEK.gibbs U ε] (fun _ => 0) ∧
      (∀ᵐ x ∂GKEK.gibbs U ε, x ∈ interior A.1 ∪ interior B.1 → h x = 0) ∧
      WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε h (fun _ => 0)) :
    h =ᵐ[GKEK.gibbs U ε] (fun _ => 0) ∧
      Tendsto (fun t => ∫ x, (v t x) ^ 2 ∂GKEK.gibbs U ε) atTop (𝓝 0) := by
  rcases hzero with ⟨Gv, hGweak, hGzero, hOnAbsorption, hEquation⟩
  rcases hGweak with ⟨_, _, hLocLp, hGLocLp, hIBP⟩
  have hVolGibbs :=
    pdeAbsorptionVanishingConstantVolumeAbsolutelyContinuousGibbs U ε hUlip
  have hGibbsVol : GKEK.gibbs U ε ≪ volume := by
    rw [GKEK.gibbs]
    exact MeasureTheory.withDensity_absolutelyContinuous volume _
  have hGzeroVol : Gv =ᵐ[volume] (fun _ => (0 : GKEK.Pos d)) := by
    apply ae_iff.mpr
    apply hVolGibbs
    exact ae_iff.mp hGzero
  have hLoc : LocallyIntegrableOn h Set.univ volume :=
    GKEK.Internal.Cauchy.locallyIntegrableOn_of_locallyMemLpOn volume Set.univ
      isOpen_univ h hLocLp
  have hGLoc : LocallyIntegrableOn Gv Set.univ volume :=
    GKEK.Internal.Cauchy.locallyIntegrableOn_of_locallyMemLpOn volume Set.univ
      isOpen_univ Gv hGLocLp
  have hgrad : GKEK.Internal.Cauchy.HasWeakMomentumDerivativeL1On Set.univ h
      (fun _ => 0) := by
    refine ⟨hLoc, locallyIntegrableOn_zero, ?_⟩
    intro φ hφ hφsupport i
    have hweak := hIBP φ hφ hφsupport i
    calc
      ∫ x, h x * GKEK.phaseMomentumPartial φ i x ∂volume =
          -∫ x, Gv x i * φ x ∂volume := by simpa using hweak
      _ = -∫ x, (0 : GKEK.Pos d) i * φ x ∂volume := by
        congr 1
        apply integral_congr_ae
        filter_upwards [hGzeroVol] with x hx
        simp [hx]
  have hstat : WeakNegativeGeneratorEquationOn .forward
      {x : GKEK.Phase d | x.p ∈ (Set.univ : Set (GKEK.Pos d))} U γ ε h (fun _ => 0) := by
    simpa using hEquation
  obtain ⟨c, hconst⟩ := GKEK.Internal.Cauchy.positionConstant U γ ε hγ hε hUlip
    Set.univ isOpen_univ Set.univ_nonempty h hLoc hgrad .forward hstat
  rcases A.2 with ⟨Ω, hΩ, hAclosure⟩
  have hΩopen : IsOpen Ω := hΩ.2.2.isOpen
  have hΩne : Ω.Nonempty := hΩ.2.1.nonempty
  have hΩinterior : Ω ⊆ interior A.1 := by
    rw [hAclosure]
    calc
      Ω ⊆ interior Ω := subset_interior_iff_isOpen.mpr hΩopen
      _ ⊆ interior (closure Ω) := interior_mono subset_closure
  have hΩzero : ∀ᵐ x ∂volume, x ∈ Ω → h x = 0 := by
    apply ae_iff.mpr
    apply hVolGibbs
    apply ae_iff.mp
    filter_upwards [hOnAbsorption] with x hx
    intro hxΩ
    exact hx (Or.inl (hΩinterior hxΩ))
  have hc : c = 0 := by
    by_contra hne
    have hnot : ∀ᵐ x ∂volume, x ∉ Ω := by
      filter_upwards [hconst, hΩzero] with x hc hx
      intro hxΩ
      exact hne (hc.symm.trans (hx hxΩ))
    rw [ae_iff] at hnot
    have hΩnull : volume Ω = 0 := by simpa using hnot
    exact (ne_of_gt (hΩopen.measure_pos volume hΩne)) hΩnull
  have hconstZero : h =ᵐ[volume] (fun _ => (0 : ℝ)) := by
    filter_upwards [hconst] with x hx
    simp [hx, hc]
  have hconstGibbs : h =ᵐ[GKEK.gibbs U ε] (fun _ => (0 : ℝ)) := by
    apply ae_iff.mpr
    apply hGibbsVol
    exact ae_iff.mp hconstZero
  refine ⟨hconstGibbs, ?_⟩
  have hIntegrals (t : ℝ) :
      ∫ x, (v t x) ^ 2 ∂GKEK.gibbs U ε =
        ∫ x, (v t x - h x) ^ 2 ∂GKEK.gibbs U ε := by
    apply integral_congr_ae
    filter_upwards [hconstGibbs] with x hx
    simp [hx]
  have hfun : (fun t => ∫ x, (v t x) ^ 2 ∂GKEK.gibbs U ε) =
      (fun t => ∫ x, (v t x - h x) ^ 2 ∂GKEK.gibbs U ε) := by
    funext t
    exact hIntegrals t
  rw [hfun]
  exact hL2

end GKEK.Internal.Capacity

end
