/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CpLemKineticCsAccessExteriorCubeChains
public import GeometricKineticEK.Helper.Diffusive.CpLemKineticCsAccessWellProduct
public import GeometricKineticEK.Helper.Capacity.CaThmEnergy

/-! # Recover the unweighted chain energy from capacity -/

@[expose] public section

namespace GKEK.Internal.Diffusive

open MeasureTheory Set
open scoped ENNReal

private theorem kineticCsUndoGibbsWeight_cubeMeasurable {d : ℕ}
    (c : GKEK.Phase d × ℝ × ℝ) :
    MeasurableSet (GKEK.Internal.Wells.phaseProductCube c.1 (2 * c.2.1) (2 * c.2.2)) := by
  unfold GKEK.Internal.Wells.phaseProductCube
  have hq : Measurable (fun x : GKEK.Phase d => x.q) :=
    (WithLp.continuous_fst 2 _ _).measurable
  have hp : Measurable (fun x : GKEK.Phase d => x.p) :=
    (WithLp.continuous_snd 2 _ _).measurable
  rw [Set.ofPred_and, Set.ofPred_forall, Set.ofPred_forall]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter fun i => by
      have hcoord : Measurable (fun x : GKEK.Phase d => x.q i - c.1.q i) :=
        ((PiLp.continuous_apply 2 _ i).measurable.comp hq).sub measurable_const
      exact measurableSet_lt (measurable_abs.comp hcoord)
        (measurable_const : Measurable fun _ : GKEK.Phase d => (2 * c.2.1 : ℝ))
  · exact MeasurableSet.iInter fun i => by
      have hcoord : Measurable (fun x : GKEK.Phase d => x.p i - c.1.p i) :=
        ((PiLp.continuous_apply 2 _ i).measurable.comp hp).sub measurable_const
      exact measurableSet_lt (measurable_abs.comp hcoord)
        (measurable_const : Measurable fun _ : GKEK.Phase d => (2 * c.2.2 : ℝ))

private theorem kineticCsUndoGibbsWeight_anchorMeasurable {d : ℕ}
    (Oq Op : Set (GKEK.Pos d)) (hOq : IsOpen Oq) (hOp : IsOpen Op) :
    MeasurableSet {x : GKEK.Phase d | x.q ∈ Oq ∧ x.p ∈ Op} := by
  have hq : Measurable (fun x : GKEK.Phase d => x.q) :=
    (WithLp.continuous_fst 2 _ _).measurable
  have hp : Measurable (fun x : GKEK.Phase d => x.p) :=
    (WithLp.continuous_snd 2 _ _).measurable
  exact (hOq.measurableSet.preimage hq).inter (hOp.measurableSet.preimage hp)

private theorem kineticCsUndoGibbsWeight_hamBound {d : ℕ}
    (U : GKEK.Pos d → ℝ) (b δ Hstar : ℝ)
    (Cubes : Finset (GKEK.Phase d × ℝ × ℝ))
    (OqMinus OqPlus OpMinus OpPlus : Set (GKEK.Pos d))
    (hCubeLow : ∀ c ∈ Cubes, ∀ x ∈ GKEK.Internal.Wells.phaseProductCube c.1
      (2 * c.2.1) (2 * c.2.2), GKEK.ham U x ≤ Hstar - b * δ)
    (hAnchorLow : (∀ q ∈ OqMinus, ∀ p ∈ OpMinus,
        GKEK.ham U (GKEK.Phase.mk q p) ≤ Hstar - b * δ) ∧
      (∀ q ∈ OqPlus, ∀ p ∈ OpPlus,
        GKEK.ham U (GKEK.Phase.mk q p) ≤ Hstar - b * δ))
    (Uδ : Set (GKEK.Phase d))
    (hUnion : Uδ = {x | (∃ c, c ∈ (Cubes : Set (GKEK.Phase d × ℝ × ℝ)) ∧
      x ∈ GKEK.Internal.Wells.phaseProductCube c.1 (2 * c.2.1) (2 * c.2.2)) ∨
      (x.q ∈ OqMinus ∧ x.p ∈ OpMinus) ∨ (x.q ∈ OqPlus ∧ x.p ∈ OpPlus)}) :
    ∀ x ∈ Uδ, GKEK.ham U x ≤ Hstar - b * δ := by
  intro x hx
  rw [hUnion] at hx
  rcases hx with hcube | hminus | hplus
  · rcases hcube with ⟨c, hc, hxc⟩
    exact hCubeLow c hc x hxc
  · rcases hminus with ⟨hq, hp⟩
    have hmk : GKEK.Phase.mk x.q x.p = x := by
      apply (WithLp.ext_iff 2).mpr
      exact Prod.ext rfl rfl
    rw [← hmk]
    exact hAnchorLow.1 x.q hq x.p hp
  · rcases hplus with ⟨hq, hp⟩
    have hmk : GKEK.Phase.mk x.q x.p = x := by
      apply (WithLp.ext_iff 2).mpr
      exact Prod.ext rfl rfl
    rw [← hmk]
    exact hAnchorLow.2 x.q hq x.p hp

private theorem kineticCsUndoGibbsWeight_measureDomination {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (ε Hstar b δ : ℝ) (hε : 0 < ε)
    (K : ℝ) (hK : K = Real.exp ((Hstar - b * δ) / ε))
    (Uδ : Set (GKEK.Phase d)) (hUδ : MeasurableSet Uδ)
    (hHam : ∀ x ∈ Uδ, GKEK.ham U x ≤ Hstar - b * δ) :
    volume.restrict Uδ ≤ ENNReal.ofReal K • (GKEK.gibbs U ε).restrict Uδ := by
  have hKpos : 0 < K := by rw [hK]; exact Real.exp_pos _
  have hρmeas : Measurable (fun x : GKEK.Phase d =>
      ENNReal.ofReal (GKEK.gibbsDensity U ε x)) := by
    have hUq : Continuous (fun x : GKEK.Phase d => U x.q) :=
      hUlip.continuous.comp (WithLp.continuous_fst 2 _ _)
    have hp : Continuous (fun x : GKEK.Phase d => ‖x.p‖) :=
      continuous_norm.comp (WithLp.continuous_snd 2 _ _)
    have hham : Continuous (GKEK.ham U) := by
      change Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
      exact hUq.add ((continuous_pow 2).comp hp |>.div_const 2)
    change Measurable (fun x : GKEK.Phase d =>
      ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε)))
    exact ((Real.continuous_exp.comp (hham.neg.div_const ε)).measurable).ennreal_ofReal
  have hweight (x : GKEK.Phase d) (hx : x ∈ Uδ) :
      1 ≤ ENNReal.ofReal K * ENNReal.ofReal (GKEK.gibbsDensity U ε x) := by
    have hExp : 1 ≤ K * GKEK.gibbsDensity U ε x := by
      rw [hK, GKEK.gibbsDensity]
      rw [← Real.exp_add]
      have hquot : GKEK.ham U x / ε ≤ (Hstar - b * δ) / ε :=
        (div_le_div_iff_of_pos_right hε).2 (hHam x hx)
      rw [Real.one_le_exp_iff]
      have hdiff : 0 ≤ (Hstar - b * δ) / ε - GKEK.ham U x / ε :=
        sub_nonneg.mpr hquot
      convert hdiff using 1
      · ring
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (le_of_lt hKpos)]
    exact ENNReal.ofReal_le_ofReal hExp
  have hrestrict : (GKEK.gibbs U ε).restrict Uδ =
      (volume.restrict Uδ).withDensity
        (fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)) := by
    rw [GKEK.gibbs]
    exact MeasureTheory.restrict_withDensity hUδ _
  calc
    volume.restrict Uδ = (volume.restrict Uδ).withDensity (fun _ => (1 : ℝ≥0∞)) := by
      simp
    _ ≤ (volume.restrict Uδ).withDensity
        (fun x => ENNReal.ofReal K * ENNReal.ofReal (GKEK.gibbsDensity U ε x)) := by
      apply MeasureTheory.withDensity_mono
      filter_upwards [ae_restrict_mem hUδ] with x hx
      exact hweight x hx
    _ = (volume.restrict Uδ).withDensity
        (ENNReal.ofReal K • fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)) := by
      apply congrArg ((volume.restrict Uδ).withDensity)
      funext x
      simp [Pi.smul_apply, smul_eq_mul]
    _ = ENNReal.ofReal K • (volume.restrict Uδ).withDensity
        (fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)) := by
      rw [MeasureTheory.withDensity_smul _ hρmeas]
    _ = ENNReal.ofReal K • (GKEK.gibbs U ε).restrict Uδ := by rw [hrestrict]

/-! The full target estimate, with all source parameters and inputs retained. -/

/-- **The undo gibbs weight step in the proof of Lemma (cp:lem:kinetic-cs-access)**. The
low-Hamiltonian bound converts the Gibbs momentum energy into the unweighted energy on the finite
cube and anchor union. -/
theorem kineticCsUndoGibbsWeight {d : ℕ} (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (qa qb : GKEK.Pos d)
    (hStanding : GKEK.Standing U qa qb) (A B : Set (GKEK.Phase d)) (lam : ℝ)
    (_hLevel : GKEK.IsLevel U qa qb lam)
    (_hA : GKEK.IsTerminal U lam qa A) (_hB : GKEK.IsTerminal U lam qb B)
    (_hAB : Disjoint A B) (Hstar rstar b δ : ℝ) (_hb : 0 < b)
    (_hPlacement : ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hstar - rstar)
    (etaA etaB : Measure (GKEK.Phase d))
    (_hSource : GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
      (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) etaA etaB)
    (G : GKEK.Phase d → GKEK.Pos d)
    (_hEnergy : GKEK.kineticEnergy U γ ε G =
      ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A etaA))
    (_hGrad : GKEK.HasWeakMomentumGradientOn Set.univ
      (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) G)
    (hGradGibbs : MemLp G (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (Cubes : Finset (GKEK.Phase d × ℝ × ℝ))
    (OqMinus OqPlus OpMinus OpPlus : Set (GKEK.Pos d))
    (hAnchorOpen : IsOpen OqMinus ∧ IsOpen OqPlus ∧ IsOpen OpMinus ∧ IsOpen OpPlus)
    (_hScale : 0 < δ ∧ b * δ ≤ rstar)
    (hCubeLow : ∀ c ∈ Cubes, ∀ x ∈ GKEK.Internal.Wells.phaseProductCube c.1
      (2 * c.2.1) (2 * c.2.2), GKEK.ham U x ≤ Hstar - b * δ)
    (hAnchorLow : (∀ q ∈ OqMinus, ∀ p ∈ OpMinus,
        GKEK.ham U (GKEK.Phase.mk q p) ≤ Hstar - b * δ) ∧
      (∀ q ∈ OqPlus, ∀ p ∈ OpPlus,
        GKEK.ham U (GKEK.Phase.mk q p) ≤ Hstar - b * δ))
    (Uδ : Set (GKEK.Phase d))
    (hUnion : Uδ = {x | (∃ c, c ∈ (Cubes : Set (GKEK.Phase d × ℝ × ℝ)) ∧
      x ∈ GKEK.Internal.Wells.phaseProductCube c.1 (2 * c.2.1) (2 * c.2.2)) ∨
      (x.q ∈ OqMinus ∧ x.p ∈ OpMinus) ∨ (x.q ∈ OqPlus ∧ x.p ∈ OpPlus)}) :
    MeasurableSet Uδ ∧
      ∫ x in Uδ, ‖G x‖ ^ 2 ∂volume ≤
        (γ * ε)⁻¹ * Real.exp ((Hstar - b * δ) / ε) *
          GKEK.kineticEnergy U γ ε G := by
  have hCubeMeas (c : GKEK.Phase d × ℝ × ℝ) :=
    kineticCsUndoGibbsWeight_cubeMeasurable c
  have hAnchorMinus := kineticCsUndoGibbsWeight_anchorMeasurable OqMinus OpMinus
    hAnchorOpen.1 hAnchorOpen.2.2.1
  have hAnchorPlus := kineticCsUndoGibbsWeight_anchorMeasurable OqPlus OpPlus
    hAnchorOpen.2.1 hAnchorOpen.2.2.2
  have hCubeUnion : MeasurableSet
      {x : GKEK.Phase d | ∃ c, c ∈ (Cubes : Set (GKEK.Phase d × ℝ × ℝ)) ∧
        x ∈ GKEK.Internal.Wells.phaseProductCube c.1 (2 * c.2.1) (2 * c.2.2)} := by
    let CubeIndex := {c : GKEK.Phase d × ℝ × ℝ // c ∈ (Cubes : Set (GKEK.Phase d × ℝ × ℝ))}
    have hEq : {x : GKEK.Phase d | ∃ c,
        c ∈ (Cubes : Set (GKEK.Phase d × ℝ × ℝ)) ∧
          x ∈ GKEK.Internal.Wells.phaseProductCube c.1 (2 * c.2.1) (2 * c.2.2)} =
      ⋃ c : CubeIndex,
        GKEK.Internal.Wells.phaseProductCube c.1.1 (2 * c.1.2.1) (2 * c.1.2.2) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨c, hc, hx⟩
        exact ⟨⟨c, hc⟩, hx⟩
      · rintro ⟨⟨c, hc⟩, hx⟩
        exact ⟨c, hc, hx⟩
    rw [hEq]
    exact MeasurableSet.iUnion (fun c => hCubeMeas c.1)
  have hUnionSet : {x : GKEK.Phase d |
      (∃ c, c ∈ (Cubes : Set (GKEK.Phase d × ℝ × ℝ)) ∧
        x ∈ GKEK.Internal.Wells.phaseProductCube c.1 (2 * c.2.1) (2 * c.2.2)) ∨
        (x.q ∈ OqMinus ∧ x.p ∈ OpMinus) ∨ (x.q ∈ OqPlus ∧ x.p ∈ OpPlus)} =
      {x | ∃ c, c ∈ (Cubes : Set (GKEK.Phase d × ℝ × ℝ)) ∧
        x ∈ GKEK.Internal.Wells.phaseProductCube c.1 (2 * c.2.1) (2 * c.2.2)} ∪
        ({x | x.q ∈ OqMinus ∧ x.p ∈ OpMinus} ∪
          {x | x.q ∈ OqPlus ∧ x.p ∈ OpPlus}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union]
  have hUnionMeas : MeasurableSet Uδ := by
    rw [hUnion, hUnionSet]
    exact hCubeUnion.union (hAnchorMinus.union hAnchorPlus)
  have hHam := kineticCsUndoGibbsWeight_hamBound U b δ Hstar Cubes
    OqMinus OqPlus OpMinus OpPlus hCubeLow hAnchorLow Uδ hUnion
  have hDom := kineticCsUndoGibbsWeight_measureDomination U hStanding.lip ε Hstar b δ hε
    (Real.exp ((Hstar - b * δ) / ε)) rfl Uδ hUnionMeas hHam
  have hGInt : Integrable (fun x => ‖G x‖ ^ 2) (GKEK.gibbs U ε) := by
    simpa [Real.rpow_natCast] using hGradGibbs.integrable_norm_rpow
      (by norm_num) (by norm_num)
  have hGIntU : Integrable (fun x => ‖G x‖ ^ 2)
      ((GKEK.gibbs U ε).restrict Uδ) := hGInt.mono_measure Measure.restrict_le_self
  have hGIntScaled : Integrable (fun x => ‖G x‖ ^ 2)
      (ENNReal.ofReal (Real.exp ((Hstar - b * δ) / ε)) •
        (GKEK.gibbs U ε).restrict Uδ) := by
    exact hGIntU.smul_measure (ENNReal.ofReal_ne_top)
  have hnonneg : 0 ≤ᵐ[ENNReal.ofReal (Real.exp ((Hstar - b * δ) / ε)) •
      (GKEK.gibbs U ε).restrict Uδ] fun x => ‖G x‖ ^ 2 :=
    ae_of_all _ fun x => sq_nonneg _
  have hLocal := integral_mono_measure hDom hnonneg hGIntScaled
  have hLocal' : (∫ x in Uδ, ‖G x‖ ^ 2 ∂volume) ≤
      Real.exp ((Hstar - b * δ) / ε) *
        ∫ x in Uδ, ‖G x‖ ^ 2 ∂GKEK.gibbs U ε := by
    simpa [integral_smul_measure, ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _))]
      using hLocal
  have hGibbsRestrict : (GKEK.gibbs U ε).restrict Uδ ≤ GKEK.gibbs U ε :=
    Measure.restrict_le_self
  have hFull := integral_mono_measure hGibbsRestrict
    (ae_of_all (GKEK.gibbs U ε) fun x => sq_nonneg (‖G x‖)) hGInt
  refine ⟨hUnionMeas, ?_⟩
  calc
    ∫ x in Uδ, ‖G x‖ ^ 2 ∂volume ≤
        Real.exp ((Hstar - b * δ) / ε) *
          ∫ x, ‖G x‖ ^ 2 ∂GKEK.gibbs U ε :=
      hLocal'.trans (mul_le_mul_of_nonneg_left hFull (le_of_lt (Real.exp_pos _)))
    _ = (γ * ε)⁻¹ * Real.exp ((Hstar - b * δ) / ε) *
          GKEK.kineticEnergy U γ ε G := by
      rw [GKEK.kineticEnergy]
      have hγε : γ * ε ≠ 0 := ne_of_gt (mul_pos hγ hε)
      field_simp

end GKEK.Internal.Diffusive
