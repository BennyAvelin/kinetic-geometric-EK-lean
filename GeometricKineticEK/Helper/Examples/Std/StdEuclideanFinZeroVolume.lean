/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib

/-!
# Zero-dimensional Euclidean volume

Volume on `EuclideanSpace ℝ (Fin 0)` is a point mass. The zero-dimensional Hausdorff measure
agrees with counting measure on isolated subsets of the real line.
-/

@[expose] public section

open MeasureTheory Set Topology
open scoped MeasureTheory Function

namespace GKEK.Internal.Examples.Std

/-- The measure on zero-dimensional Euclidean space. Source: a standard result; the surface-measure
clause is used, with the zero-dimensional volume cases. -/
theorem euclideanFinZeroVolume :
    (volume : Measure (EuclideanSpace ℝ (Fin 0))) = Measure.dirac 0 ∧
      (∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
        (f : EuclideanSpace ℝ (Fin 0) → F),
        Integrable f volume ∧ (∫ x, f x ∂volume) = f 0) ∧
      (∀ A : Matrix (Fin 0) (Fin 0) ℝ, A.det = 1) ∧
      ∀ SigmaCut : Set ℝ, IsClosed SigmaCut →
        (∀ x ∈ SigmaCut, ∃ V : Set ℝ, IsOpen V ∧ x ∈ V ∧
          ∀ y ∈ SigmaCut, y ∈ V → y = x) →
        (Measure.euclideanHausdorffMeasure 0).restrict SigmaCut =
          Measure.count.restrict SigmaCut := by
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 0))) = Measure.dirac 0 :=
    volume_euclideanSpace_eq_dirac (Fin 0)
  refine ⟨hvol, ?_, ?_, ?_⟩
  · intro F _ _ _ f
    constructor
    · rw [hvol]
      exact integrable_dirac (by simp)
    · rw [hvol]
      exact integral_dirac f 0
  · intro A
    exact Matrix.det_isEmpty
  · intro SigmaCut hSigmaClosed hIsolated
    rw [Measure.euclideanHausdorffMeasure_zero]
    have hDiscrete : DiscreteTopology SigmaCut := by
      apply discreteTopology_iff_isOpen_singleton.mpr
      intro x
      obtain ⟨V, hV, hxV, hVuniq⟩ := hIsolated x x.property
      refine isOpen_induced_iff.mpr ⟨V, hV, ?_⟩
      ext y
      constructor
      · intro hy
        exact Subtype.ext (hVuniq y y.property hy)
      · intro hy
        have hyx : y = x := Set.mem_singleton_iff.mp hy
        subst y
        exact hxV
    have hSeparable : TopologicalSpace.SeparableSpace SigmaCut := inferInstance
    have hCountable : Countable SigmaCut :=
      (@TopologicalSpace.separableSpace_iff_countable SigmaCut _ hDiscrete).mp hSeparable
    have hSigmaMeasurable : MeasurableSet SigmaCut := hSigmaClosed.measurableSet
    ext A hA
    rw [Measure.restrict_apply' hSigmaMeasurable,
      Measure.restrict_apply' hSigmaMeasurable]
    let pts : Type := {x : SigmaCut // (x : ℝ) ∈ A}
    have hPtsCountable : Countable pts :=
      @Function.Embedding.countable pts SigmaCut hCountable
        ⟨fun x => x.val, fun x y hxy => Subtype.ext hxy⟩
    have hUnion : A ∩ SigmaCut = ⋃ x : pts, ({(x : ℝ)} : Set ℝ) := by
      ext y
      constructor
      · rintro ⟨hyA, hySigma⟩
        exact Set.mem_iUnion.mpr ⟨⟨⟨y, hySigma⟩, hyA⟩, rfl⟩
      · intro hy
        rcases Set.mem_iUnion.mp hy with ⟨x, hx⟩
        simp only [Set.mem_singleton_iff] at hx
        subst y
        exact ⟨x.property, x.val.property⟩
    have hDisjoint : Pairwise (Disjoint on fun x : pts => ({(x : ℝ)} : Set ℝ)) := by
      intro x y hxy
      change Disjoint ({(x : ℝ)} : Set ℝ) ({(y : ℝ)} : Set ℝ)
      rw [Set.disjoint_left]
      intro z hzx hzy
      simp only [Set.mem_singleton_iff] at hzx hzy
      exact hxy (Subtype.ext (Subtype.ext (hzx.symm.trans hzy)))
    have hMeasurable : ∀ x : pts, MeasurableSet ({(x : ℝ)} : Set ℝ) :=
      fun x => measurableSet_singleton _
    have hHausdorffUnion :
        MeasureTheory.Measure.hausdorffMeasure 0
            (⋃ x : pts, ({(x : ℝ)} : Set ℝ)) =
          ∑' x : pts,
            MeasureTheory.Measure.hausdorffMeasure 0 ({(x : ℝ)} : Set ℝ) :=
      @measure_iUnion pts ℝ _ (MeasureTheory.Measure.hausdorffMeasure 0) hPtsCountable
        (fun x => ({(x : ℝ)} : Set ℝ)) hDisjoint hMeasurable
    have hCountUnion :
        Measure.count (⋃ x : pts, ({(x : ℝ)} : Set ℝ)) =
          ∑' x : pts, Measure.count ({(x : ℝ)} : Set ℝ) :=
      @measure_iUnion pts ℝ _ Measure.count hPtsCountable
        (fun x => ({(x : ℝ)} : Set ℝ)) hDisjoint hMeasurable
    calc
      MeasureTheory.Measure.hausdorffMeasure 0 (A ∩ SigmaCut) =
          MeasureTheory.Measure.hausdorffMeasure 0
            (⋃ x : pts, ({(x : ℝ)} : Set ℝ)) :=
        congrArg (MeasureTheory.Measure.hausdorffMeasure 0) hUnion
      _ = ∑' x : pts, MeasureTheory.Measure.hausdorffMeasure 0 ({(x : ℝ)} : Set ℝ) :=
        hHausdorffUnion
      _ = ∑' x : pts, Measure.count ({(x : ℝ)} : Set ℝ) := by
        simp
      _ = Measure.count (⋃ x : pts, ({(x : ℝ)} : Set ℝ)) := hCountUnion.symm
      _ = Measure.count (A ∩ SigmaCut) := congrArg Measure.count hUnion.symm

end GKEK.Internal.Examples.Std

end
