/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyCutoff.SmoothLebesguePairing
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.PhaseOperatorBounds

/-! # Stationary equations for compact smooth phase tests -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Capacity

/-- A step in the proof of equation (ca:eq:pde-lifting-selection): a compact smooth phase test and
its selected kinetic operator are bounded, and the test solves the corresponding ordinary stationary
weak equation with source given by the negative operator. -/
theorem pde_lifting_smooth_stationary {d : ℕ} (direction : GKEK.KineticOperatorDirection)
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hUlip : LocallyLipschitz U) (f : GKEK.Phase d → ℝ) (hf : IsPhaseTest f) :
    let L : GKEK.Phase d → ℝ := fun x =>
      if direction = .forward then GKEK.generator U γ ε (fun z => f z.2) (0, x)
      else GKEK.adjOp U γ ε (fun z => f z.2) (0, x)
    EssentiallyBoundedOn volume Set.univ f ∧
      EssentiallyBoundedOn volume Set.univ L ∧
      WeakNegativeGeneratorEquationOn direction Set.univ U γ ε f (fun x => -L x) := by
  classical
  let L : GKEK.Phase d → ℝ := fun x =>
    if direction = .forward then GKEK.generator U γ ε (fun z => f z.2) (0, x)
    else GKEK.adjOp U γ ε (fun z => f z.2) (0, x)
  change EssentiallyBoundedOn volume Set.univ f ∧
    EssentiallyBoundedOn volume Set.univ L ∧
    WeakNegativeGeneratorEquationOn direction Set.univ U γ ε f (fun x => -L x)
  have hfMem : MemLp f ⊤ volume := hf.1.continuous.memLp_of_hasCompactSupport hf.2
  have hfLoc : LocallyIntegrableOn f Set.univ volume :=
    (hfMem.locallyIntegrable (by norm_num)).locallyIntegrableOn Set.univ
  have hUloc : LocallyLipschitzOn (Set.univ : Set (GKEK.Pos d)) U :=
    hUlip.locallyLipschitzOn (s := Set.univ)
  have hqrange : GKEK.Phase.q '' (Set.univ : Set (GKEK.Phase d)) = Set.univ := by
    ext q
    constructor
    · intro _
      exact Set.mem_univ q
    · intro _
      exact ⟨GKEK.Phase.mk q 0, Set.mem_univ _, by
        simp [GKEK.Phase.mk, GKEK.Phase.q, WithLp.ofLp_toLp]⟩
  have hUproj : LocallyLipschitzOn (GKEK.Phase.q '' (Set.univ : Set (GKEK.Phase d))) U := by
    rw [hqrange]
    exact hUloc
  let otherDirection : GKEK.KineticOperatorDirection :=
    match direction with
    | .forward => .adjoint
    | .adjoint => .forward
  let H : GKEK.Phase d → ℝ := fun x =>
    GKEK.gibbsAdjointTestOperator otherDirection U γ ε (fun z => f z.2) (0, x)
  have hdata := GKEK.Internal.Cauchy.weightedTestsEquivalencePhaseOperatorData
    U γ ε hγ hε Set.univ isOpen_univ hUproj otherDirection f hf (Set.subset_univ _)
  dsimp only at hdata
  obtain ⟨hGmeas, _, hGsupport, _, ⟨C, hC, hGbound⟩⟩ := hdata
  have hGboundSupport : ∀ᵐ x ∂(volume.restrict (tsupport f)),
      ‖-H x‖ ≤ C := by
    filter_upwards [hGbound] with x hx
    exact hx.1
  have hGboundOn : ∀ᵐ x ∂volume, x ∈ tsupport f → ‖-H x‖ ≤ C :=
    (ae_restrict_iff' hf.2.measurableSet).1 hGboundSupport
  have hGboundAll : ∀ᵐ x ∂volume, ‖-H x‖ ≤ C := by
    filter_upwards [hGboundOn] with x hx
    by_cases hxf : x ∈ tsupport f
    · exact hx hxf
    · have hxH : x ∉ tsupport (fun y => -H y) := by
        intro hxH
        exact hxf (hGsupport hxH)
      have hHzero : -H x = 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp hxH).self_of_nhds
      rw [hHzero, norm_zero]
      exact hC
  have hHmeas : Measurable H := by
    have hneg : Measurable (fun x => -(-H x)) := by
      change Measurable (-(fun x => -H x))
      exact hGmeas.neg
    convert hneg using 1
    funext x
    exact (neg_neg (H x)).symm
  have hHbound : ∀ᵐ x ∂volume, ‖H x‖ ≤ C := by
    filter_upwards [hGboundAll] with x hx
    simpa only [norm_neg] using hx
  have hHmem : MemLp H ⊤ volume :=
    memLp_top_of_bound hHmeas.aestronglyMeasurable C hHbound
  have hLH : L = H := by
    funext x
    cases direction <;> simp [L, H, otherDirection, GKEK.gibbsAdjointTestOperator]
  have hLmem : MemLp L ⊤ volume := by
    simpa only [hLH] using hHmem
  have hLloc : LocallyIntegrableOn (fun x => -L x) Set.univ volume :=
    (hLmem.neg.locallyIntegrable (by norm_num)).locallyIntegrableOn Set.univ
  refine ⟨?_, ?_, ?_⟩
  · change MemLp f ⊤ (volume.restrict Set.univ)
    simpa only [Measure.restrict_univ] using hfMem
  · change MemLp L ⊤ (volume.restrict Set.univ)
    simpa only [Measure.restrict_univ] using hLmem
  · refine ⟨isOpen_univ, hfLoc, hLloc, ?_⟩
    intro ψ hψ _
    have hpair := GKEK.Internal.Cauchy.kineticCauchySmoothLebesguePairing
      U γ ε hγ hε hUlip f ψ hf hψ direction
    have hpairEq :
        (∫ x, L x * ψ x ∂volume) =
          ∫ x, f x * GKEK.phaseLebesgueAdjointFor direction U γ ε ψ x ∂volume := by
      simpa only [L] using hpair.2.2.2
    have hnegativePair :
        (∫ x, f x * (-GKEK.phaseLebesgueAdjointFor direction U γ ε ψ x) ∂volume) =
          ∫ x, (-L x) * ψ x ∂volume := by
      simpa only [Measure.restrict_univ, mul_neg, neg_mul, integral_neg] using
        congrArg (fun r : ℝ => -r) hpairEq.symm
    simpa only [Measure.restrict_univ] using hnegativePair

end GKEK.Internal.Capacity

end
