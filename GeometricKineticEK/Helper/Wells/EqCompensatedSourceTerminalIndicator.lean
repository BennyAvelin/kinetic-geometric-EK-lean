/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs
public import GeometricKineticEK.Helper.Std.StdLipschitzBoundaryNull

/-!
# Terminal indicator cancellation for the compensated source
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace GKEK.Internal.Wells

private noncomputable def compensatedSourcePhaseEuclideanIso (d : ℕ) :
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

private theorem compensatedSourcePhaseBoundaryNull {d : ℕ} (hd : 1 ≤ d)
    (A : Set (GKEK.Phase d))
    (hA : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure A) :
    volume (frontier A) = 0 := by
  classical
  obtain ⟨Ω, hΩ, hAcl⟩ := hA
  let J := (compensatedSourcePhaseEuclideanIso d).toAffineIsometryEquiv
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
      have hEq : y = x := J.injective hxy
      simpa [hEq] using hy
    · intro hx
      change J x ∈ frontier (closure O)
      rw [← himageFrontier]
      exact ⟨x, hx, rfl⟩
  calc
    volume (frontier A) = volume (J ⁻¹' frontier (closure O)) := by rw [hpreFrontier]
    _ = volume (frontier (closure O)) :=
      hmp.measure_preimage isClosed_frontier.nullMeasurableSet
    _ = 0 := hstd.2.1

/-- The terminal indicator step in the proof of equation (eq:compensated-source): the boundary
lifting times the union of the terminal interiors agrees almost everywhere with the first terminal
indicator, for Lebesgue and Gibbs measure. -/
theorem compensated_source_terminal_indicator {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (ε : ℝ) (hε : 0 < ε)
    (A B : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (f : GKEK.Phase d → ℝ)
    (hf : GKEK.Internal.Capacity.IsKineticBoundaryLifting A.1 B.1 f) :
    (fun x => f x * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x) =ᵐ[volume]
        A.1.indicator (fun _ => (1 : ℝ)) ∧
      (fun x => f x * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x) =ᵐ[
        GKEK.gibbs U ε] A.1.indicator (fun _ => (1 : ℝ)) := by
  classical
  have _hε : 0 < ε := hε
  have hd : 0 < d := by
    by_contra hnot
    have hd0 : d = 0 := by omega
    subst d
    have hsubPos : Subsingleton (GKEK.Pos 0) := ⟨by
      intro x y
      ext i
      exact Fin.elim0 i⟩
    have hsubPhase : Subsingleton (GKEK.Phase 0) := ⟨by
      intro x y
      apply (WithLp.equiv 2 (GKEK.Pos 0 × GKEK.Pos 0)).injective
      exact Prod.ext (hsubPos.elim _ _) (hsubPos.elim _ _)⟩
    obtain ⟨ΩA, hΩA, hAcl⟩ := A.2
    obtain ⟨ΩB, hΩB, hBcl⟩ := B.2
    obtain ⟨x, hx⟩ := hΩA.2.1.nonempty
    obtain ⟨y, hy⟩ := hΩB.2.1.nonempty
    have hA : x ∈ A.1 := by rw [hAcl]; exact subset_closure hx
    have hB : x ∈ B.1 := by
      have hxy : x = y := hsubPhase.elim x y
      rw [hxy]
      rw [hBcl]
      exact subset_closure hy
    exact (Set.disjoint_left.mp hAB) hA hB
  obtain ⟨OA, OB, hOAopen, hOBopen, hAsubOA, hBsubOB, hOAOBdisj, hfA, hfB⟩ := hf.2
  have hAfrontier : volume (frontier A.1) = 0 :=
    compensatedSourcePhaseBoundaryNull (by omega) A.1 A.2
  have hGibbs : GKEK.gibbs U ε ≪ volume := by
    rw [GKEK.gibbs]
    exact withDensity_absolutelyContinuous volume _
  have hnotFrontier : ∀ᵐ x ∂volume, x ∉ frontier A.1 := by
    rw [ae_iff]
    simpa using hAfrontier
  have hAclosed : IsClosed A.1 := by
    obtain ⟨Ω, _, hAcl⟩ := A.2
    rw [hAcl]
    exact isClosed_closure
  have hvol : (fun x => f x * (interior A.1 ∪ interior B.1).indicator
      (fun _ => (1 : ℝ)) x) =ᵐ[volume] A.1.indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [hnotFrontier] with x hx
    by_cases hxA : x ∈ A.1
    · have hxInterior : x ∈ interior A.1 := by
        by_contra hxInterior
        have hxFrontier : x ∈ frontier A.1 := by
          rw [hAclosed.frontier_eq]
          exact ⟨hxA, hxInterior⟩
        exact hx hxFrontier
      have hfx : f x = 1 := hfA x (hAsubOA hxA)
      rw [Set.indicator_of_mem (Or.inl hxInterior)]
      simp [Set.indicator, hxA, hfx]
    · have hprod : f x * (interior A.1 ∪ interior B.1).indicator
          (fun _ => (1 : ℝ)) x = 0 := by
        by_cases hxInt : x ∈ interior A.1 ∪ interior B.1
        · rcases hxInt with hxAInt | hxBInt
          · exact (hxA (interior_subset hxAInt)).elim
          · have hxB : x ∈ B.1 := interior_subset hxBInt
            have hfx : f x = 0 := hfB x (hBsubOB hxB)
            rw [Set.indicator_of_mem (Or.inr hxBInt)]
            simp [hfx]
        · rw [Set.indicator_of_notMem hxInt]
          simp
      rw [hprod]
      simp [Set.indicator, hxA]
  exact ⟨hvol, hGibbs.ae_le hvol⟩

end GKEK.Internal.Wells

end
