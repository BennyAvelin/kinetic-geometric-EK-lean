/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs
public import GeometricKineticEK.Helper.Std.StdLipschitzBoundaryNull

/-!
# Null boundaries for kinetic soft terminals
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace GKEK.Internal.Capacity

private noncomputable def phaseEuclideanIso (d : ℕ) :
    GKEK.Phase d ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * d)) := by
  have hdim : Module.finrank ℝ (GKEK.Phase d) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * d))) := by
    change Module.finrank ℝ
        (WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) = _
    rw [(WithLp.linearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).finrank_eq,
      Module.finrank_prod]
    simp only [finrank_euclideanSpace_fin]
    omega
  let b₁ := stdOrthonormalBasis ℝ (GKEK.Phase d)
  let b₂ := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin (2 * d)))
  exact b₁.repr.trans ((b₂.reindex (finCongr hdim.symm)).repr.symm)

private theorem phaseTerminalBoundaryNull {d : ℕ} (hd : 1 ≤ d)
    (A : Set (GKEK.Phase d)) (hA : IsBoundedLipschitzDomainClosure A) :
    volume (frontier A) = 0 ∧
      A.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) =ᵐ[volume]
        (interior A).indicator (fun _ => (1 : ℝ)) := by
  classical
  obtain ⟨Ω, hΩ, hAcl⟩ := hA
  let J := (phaseEuclideanIso d).toAffineIsometryEquiv
  let O := J '' Ω
  have hO_bounded : Bornology.IsBounded O :=
    J.isometry.lipschitzWith.isBounded_image hΩ.1
  have hO_lipschitz : O.IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (2 * d - 1))) := hΩ.2.2.image J
  have hpositive : 0 < 2 * d := by omega
  have hstd := GKEK.Internal.Std.lipschitzBoundaryNull hpositive O hO_bounded
    hO_lipschitz volume Measure.AbsolutelyContinuous.rfl
  have hmp : MeasurePreserving J (volume : Measure (GKEK.Phase d))
      (volume : Measure (EuclideanSpace ℝ (Fin (2 * d)))) :=
    AffineIsometryEquiv.measurePreserving J
  have himageClosure : J '' closure Ω = closure O := by
    simpa [O] using J.toHomeomorph.image_closure Ω
  have hpreClosure : J ⁻¹' closure O = A := by
    calc
      J ⁻¹' closure O = J ⁻¹' (J '' closure Ω) := by rw [himageClosure]
      _ = closure Ω := by exact Set.preimage_image_eq _ J.injective
      _ = A := hAcl.symm
  have hpreInterior : J ⁻¹' interior (closure O) = interior A := by
    calc
      J ⁻¹' interior (closure O) = interior (J ⁻¹' closure O) :=
        J.toHomeomorph.preimage_interior (closure O)
      _ = interior A := by rw [hpreClosure]
  have himageFrontier : J '' frontier A = frontier (closure O) := by
    calc
      J '' frontier A = J '' frontier Ω := by rw [hAcl, hΩ.2.2.frontier_closure]
      _ = frontier O := by simpa [O] using J.toHomeomorph.image_frontier Ω
      _ = frontier (closure O) := hO_lipschitz.frontier_closure.symm
  have hpreFrontier : J ⁻¹' frontier (closure O) = frontier A := by
    ext x
    constructor
    · intro hx
      have hx' : J x ∈ J '' frontier A := by rw [himageFrontier]; exact hx
      rcases hx' with ⟨y, hy, hxy⟩
      have : y = x := J.injective hxy
      simpa [this] using hy
    · intro hx
      change J x ∈ frontier (closure O)
      rw [← himageFrontier]
      exact ⟨x, hx, rfl⟩
  have hfront : volume (frontier A) = 0 := by
    calc
      volume (frontier A) = volume (J ⁻¹' frontier (closure O)) := by rw [hpreFrontier]
      _ = volume (frontier (closure O)) := hmp.measure_preimage isClosed_frontier.nullMeasurableSet
      _ = 0 := hstd.2.1
  have hOae := hstd.2.2
  have hOleft : Measurable fun y : EuclideanSpace ℝ (Fin (2 * d)) =>
      (closure O).indicator (fun _ => (1 : ℝ)) y :=
    measurable_const.indicator isClosed_closure.measurableSet
  have hOright : Measurable fun y : EuclideanSpace ℝ (Fin (2 * d)) =>
      (interior (closure O)).indicator (fun _ => (1 : ℝ)) y :=
    measurable_const.indicator isOpen_interior.measurableSet
  have hOexceptionMeas : MeasurableSet {y |
      (closure O).indicator (fun _ : EuclideanSpace ℝ (Fin (2 * d)) => (1 : ℝ)) y ≠
        (interior (closure O)).indicator (fun _ => (1 : ℝ)) y} :=
    (measurableSet_eq_fun hOleft hOright).compl
  have hOexception : volume {y |
      (closure O).indicator (fun _ : EuclideanSpace ℝ (Fin (2 * d)) => (1 : ℝ)) y ≠
        (interior (closure O)).indicator (fun _ => (1 : ℝ)) y} = 0 := by
    change ∀ᵐ y ∂volume, _ = _ at hOae
    rw [ae_iff] at hOae
    simpa only [ne_eq] using hOae
  have hpreException : J ⁻¹' {y |
      (closure O).indicator (fun _ : EuclideanSpace ℝ (Fin (2 * d)) => (1 : ℝ)) y ≠
        (interior (closure O)).indicator (fun _ => (1 : ℝ)) y} =
      {x | A.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x ≠
        (interior A).indicator (fun _ => (1 : ℝ)) x} := by
    ext x
    have hmemC : J x ∈ closure O ↔ x ∈ A := by
      change x ∈ J ⁻¹' closure O ↔ x ∈ A
      rw [hpreClosure]
    have hmemI : J x ∈ interior (closure O) ↔ x ∈ interior A := by
      change x ∈ J ⁻¹' interior (closure O) ↔ x ∈ interior A
      rw [hpreInterior]
    have hleft : (closure O).indicator (fun _ => (1 : ℝ)) (J x) =
        A.indicator (fun _ => (1 : ℝ)) x := by
      change (if J x ∈ closure O then (1 : ℝ) else 0) = _
      rw [hmemC]
      simp [Set.indicator]
    have hright : (interior (closure O)).indicator (fun _ => (1 : ℝ)) (J x) =
        (interior A).indicator (fun _ => (1 : ℝ)) x := by
      change (if J x ∈ interior (closure O) then (1 : ℝ) else 0) = _
      rw [hmemI]
      simp [Set.indicator]
    change ((closure O).indicator (fun _ => (1 : ℝ)) (J x) ≠
        (interior (closure O)).indicator (fun _ => (1 : ℝ)) (J x)) ↔ _
    rw [hleft, hright]
    simp only [Set.mem_ofPred_eq]
  have hsourceException : volume {x |
      A.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x ≠
        (interior A).indicator (fun _ => (1 : ℝ)) x} = 0 := by
    rw [← hpreException]
    calc
      volume (J ⁻¹' {y |
          (closure O).indicator (fun _ : EuclideanSpace ℝ (Fin (2 * d)) => (1 : ℝ)) y ≠
            (interior (closure O)).indicator (fun _ => (1 : ℝ)) y}) =
          volume {y |
            (closure O).indicator (fun _ : EuclideanSpace ℝ (Fin (2 * d)) => (1 : ℝ)) y ≠
              (interior (closure O)).indicator (fun _ => (1 : ℝ)) y} :=
        hmp.measure_preimage hOexceptionMeas.nullMeasurableSet
      _ = 0 := hOexception
  refine ⟨hfront, ?_⟩
  change ∀ᵐ x ∂volume, _ = _
  rw [ae_iff]
  simpa only [ne_eq] using hsourceException

/-- The terminal boundaries null step in the proof of Lemma (ca:lem:kinetic-soft): the frontiers of
bounded Lipschitz terminal closures are Lebesgue and Gibbs null, and each terminal indicator agrees
almost everywhere with its interior indicator for both measures. -/
theorem kineticSoftTerminalBoundariesNull {d : ℕ} (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (hUnonneg : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (A B : Set (GKEK.Phase d))
    (hA : IsBoundedLipschitzDomainClosure A) (hB : IsBoundedLipschitzDomainClosure B) :
    volume (frontier A) = 0 ∧ volume (frontier B) = 0 ∧
      GKEK.gibbs U ε (frontier A) = 0 ∧ GKEK.gibbs U ε (frontier B) = 0 ∧
      A.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) =ᵐ[volume]
        (interior A).indicator (fun _ => (1 : ℝ)) ∧
      B.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) =ᵐ[volume]
        (interior B).indicator (fun _ => (1 : ℝ)) ∧
      A.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) =ᵐ[GKEK.gibbs U ε]
        (interior A).indicator (fun _ => (1 : ℝ)) ∧
      B.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) =ᵐ[GKEK.gibbs U ε]
        (interior B).indicator (fun _ => (1 : ℝ)) := by
  classical
  have _hUlip := hUlip
  have _hUnonneg := hUnonneg
  have _hUconf := hUconf
  have _hγ := hγ
  have _hε := hε
  have hGibbs : GKEK.gibbs U ε ≪ volume := by
    rw [GKEK.gibbs]
    exact withDensity_absolutelyContinuous volume _
  obtain ⟨hvolA, haeA⟩ := phaseTerminalBoundaryNull hd A hA
  obtain ⟨hvolB, haeB⟩ := phaseTerminalBoundaryNull hd B hB
  refine ⟨hvolA, hvolB, hGibbs hvolA, hGibbs hvolB, haeA, haeB, ?_, ?_⟩
  · exact hGibbs.ae_le haeA
  · exact hGibbs.ae_le haeB

end GKEK.Internal.Capacity
