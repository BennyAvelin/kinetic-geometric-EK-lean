/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-! # Lions' functional extension -/

@[expose] public section

namespace GKEK.Internal.Cauchy

private theorem lionsFunctionalExtension_injective
    {H Φ : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    (A : Φ →ₗ[ℝ] H) (α : ℝ) (hα : 0 < α)
    (hA : ∀ φ, α * ‖φ‖ ≤ ‖A φ‖) : Function.Injective A := by
  intro φ ψ h
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have hzero : A (φ - ψ) = 0 := by rw [map_sub, h, sub_self]
  have hbound : α * ‖φ - ψ‖ ≤ 0 := by
    simpa [hzero] using hA (φ - ψ)
  have hmul : α * ‖φ - ψ‖ = 0 :=
    le_antisymm hbound (mul_nonneg hα.le (norm_nonneg _))
  have hnorm : ‖φ - ψ‖ = 0 := (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hα)
  exact hnorm

private theorem lionsFunctionalExtension_range_eq
    {H Φ : Type*} [AddCommMonoid H] [Module ℝ H]
    [AddCommMonoid Φ] [Module ℝ Φ]
    (A : Φ →ₗ[ℝ] H) : (A.range : Set H) = Set.range A := by
  ext x
  rfl

private theorem lionsFunctionalExtension_orthogonalClosure
    {H Φ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    (A : Φ →ₗ[ℝ] H) (w : H) (hw : ∀ φ, inner ℝ w (A φ) = 0) :
    w ∈ A.range.topologicalClosureᗮ := by
  rw [Submodule.mem_orthogonal]
  intro x hx
  have hcontinuous : Continuous (fun y : H => inner ℝ y w) :=
    continuous_inner.comp (continuous_id.prodMk continuous_const)
  have hclosed : IsClosed {y : H | inner ℝ y w = 0} :=
    isClosed_singleton.preimage hcontinuous
  have hrange : (A.range : Set H) ⊆ {y : H | inner ℝ y w = 0} := by
    rintro y ⟨φ, rfl⟩
    exact inner_eq_zero_symm.mpr (hw φ)
  have hx' : (x : H) ∈ closure (A.range : Set H) := by
    change x ∈ (A.range.topologicalClosure : Set H) at hx
    rw [Submodule.topologicalClosure_coe] at hx
    exact hx
  exact closure_minimal hrange hclosed hx'

/-- The functional extension step in the proof of the coercive Lions representation theorem. The
bounded functional on `range A` is extended without increasing its norm, represented by a Hilbert
vector, and projected onto the closed range. -/
theorem lionsFunctionalExtension
    {H Φ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    (A : Φ →ₗ[ℝ] H) (ell : Φ →ₗ[ℝ] ℝ) (α Λ : ℝ)
    (hα : 0 < α) (hΛ : 0 ≤ Λ)
    (hA : ∀ φ, α * ‖φ‖ ≤ ‖A φ‖)
    (hell : ∀ φ, |ell φ| ≤ Λ * ‖φ‖) :
    ∃ v : H, ‖v‖ ≤ Λ / α ∧ v ∈ closure (Set.range A) ∧
      (∀ φ, inner ℝ v (A φ) = ell φ) ∧
      (∀ w : H, (∀ φ, inner ℝ w (A φ) = 0) → inner ℝ v w = 0) ∧
      ∀ w : H, w ∈ closure (Set.range A) →
        (∀ φ, inner ℝ w (A φ) = ell φ) → w = v := by
  classical
  let hinj := lionsFunctionalExtension_injective A α hα hA
  let F : A.range →ₗ[ℝ] ℝ :=
    { toFun := fun y => ell (Classical.choose y.property)
      map_add' := by
        intro y z
        have hy : A (Classical.choose y.property) = y := Classical.choose_spec y.property
        have hz : A (Classical.choose z.property) = z := Classical.choose_spec z.property
        have hyz :
            A (Classical.choose (y + z).property) = (y + z : A.range) :=
          Classical.choose_spec (y + z).property
        have hchoose :
            Classical.choose (y + z).property =
              Classical.choose y.property + Classical.choose z.property := by
          apply hinj
          calc
            A (Classical.choose (y + z).property) = (y + z : A.range) := hyz
            _ = (y : H) + z := rfl
            _ = A (Classical.choose y.property) + A (Classical.choose z.property) :=
              congrArg₂ (· + ·) hy.symm hz.symm
            _ = A (Classical.choose y.property + Classical.choose z.property) :=
              (map_add A _ _).symm
        rw [hchoose, map_add]
      map_smul' := by
        intro c y
        have hy : A (Classical.choose y.property) = y := Classical.choose_spec y.property
        have hcy :
            A (Classical.choose (c • y).property) = c • (c • (0 : H) + (y : H)) := by
          simpa using (Classical.choose_spec (c • y).property)
        have hchoose :
            Classical.choose (c • y).property = c • Classical.choose y.property := by
          apply hinj
          calc
            A (Classical.choose (c • y).property) = c • (c • 0 + y) := by simpa using hcy
            _ = c • y := by simp
            _ = c • A (Classical.choose y.property) :=
              congrArg (fun x : H => c • x) hy.symm
            _ = A (c • Classical.choose y.property) := (map_smul A c _).symm
        change ell (Classical.choose (c • y).property) = c • ell (Classical.choose y.property)
        rw [hchoose]
        exact ell.map_smul c (Classical.choose y.property)
    }
  have hphi (φ : Φ) : ‖φ‖ ≤ ‖A φ‖ / α := by
    apply (le_div_iff₀ hα).2
    simpa [mul_comm] using hA φ
  have hFbound (y : A.range) : ‖F y‖ ≤ (Λ / α) * ‖y‖ := by
    let φ := Classical.choose y.property
    have hy : A φ = y := Classical.choose_spec y.property
    calc
      ‖F y‖ = |ell φ| := by simp [F, φ]
      _ ≤ Λ * ‖φ‖ := hell φ
      _ ≤ Λ * (‖A φ‖ / α) := mul_le_mul_of_nonneg_left (hphi φ) hΛ
      _ = (Λ / α) * ‖y‖ := by
        have hyNorm : ‖(y : H)‖ = ‖A φ‖ := by
          simpa using congrArg (fun x : H => ‖x‖) hy.symm
        change Λ * (‖A φ‖ / α) = (Λ / α) * ‖(y : H)‖
        rw [hyNorm]
        ring
  let f : A.range →L[ℝ] ℝ := F.mkContinuous (Λ / α) hFbound
  have hfNorm : ‖f‖ ≤ Λ / α := by
    dsimp [f]
    exact LinearMap.mkContinuous_norm_le F (div_nonneg hΛ hα.le) hFbound
  obtain ⟨g, hg, hgNorm⟩ := exists_extension_norm_eq (A.range) f
  have hgBound : ‖g‖ ≤ Λ / α := by rw [hgNorm]; exact hfNorm
  let z : H := (InnerProductSpace.toDual ℝ H).symm g
  have hzNorm : ‖z‖ ≤ Λ / α := by
    calc
      ‖z‖ = ‖g‖ := by simp [z]
      _ ≤ Λ / α := hgBound
  have hz (x : H) : g x = inner ℝ z x := by
    exact (InnerProductSpace.toDual_symm_apply (x := x) (y := g)).symm
  let S : Submodule ℝ H := A.range.topologicalClosure
  let v : H := S.starProjection z
  have hvNorm : ‖v‖ ≤ Λ / α := by
    calc
      ‖v‖ = ‖S.starProjection z‖ := rfl
      _ ≤ ‖S.starProjection‖ * ‖z‖ := S.starProjection.le_opNorm z
      _ ≤ 1 * (Λ / α) :=
        mul_le_mul S.starProjection_norm_le hzNorm (norm_nonneg _) zero_le_one
      _ = Λ / α := one_mul _
  have hvS : v ∈ S := by
    dsimp [v]
    exact S.starProjection_apply_mem z
  have hprojOrth : z - v ∈ Sᗮ := by
    change z - S.starProjection z ∈ Sᗮ
    exact S.sub_starProjection_mem_orthogonal z
  have hAinS (φ : Φ) : A φ ∈ S := by
    apply A.range.le_topologicalClosure
    exact ⟨φ, rfl⟩
  have hgA (φ : Φ) : g (A φ) = ell φ := by
    let y : A.range := ⟨A φ, ⟨φ, rfl⟩⟩
    have hy : Classical.choose y.property = φ := by
      apply hinj
      simpa [y] using (Classical.choose_spec y.property)
    have hgy : g (A φ) = f y := by
      simpa [y] using hg y
    have hfy : f y = ell φ := by
      change F y = ell φ
      change ell (Classical.choose y.property) = ell φ
      rw [hy]
    rw [hgy, hfy]
  have hvA (φ : Φ) : inner ℝ v (A φ) = ell φ := by
    have hres := (S.mem_orthogonal' (z - v)).mp hprojOrth (A φ) (hAinS φ)
    have hinner : inner ℝ v (A φ) = inner ℝ z (A φ) := by
      rw [← sub_add_cancel z v, inner_add_left, hres, zero_add]
    calc
      inner ℝ v (A φ) = inner ℝ z (A φ) := hinner
      _ = g (A φ) := (hz (A φ)).symm
      _ = ell φ := hgA φ
  have hvClosure : v ∈ closure (Set.range A) := by
    change v ∈ (A.range.topologicalClosure : Set H) at hvS
    rw [Submodule.topologicalClosure_coe] at hvS
    simpa only [lionsFunctionalExtension_range_eq] using hvS
  refine ⟨v, hvNorm, hvClosure, hvA, ?_, ?_⟩
  · intro w hw
    have hwOrth := lionsFunctionalExtension_orthogonalClosure A w hw
    exact (S.mem_orthogonal w).mp hwOrth v hvS
  · intro w hwClosure hwA
    have hwS : w ∈ S := by
      change w ∈ (A.range.topologicalClosure : Set H)
      rw [Submodule.topologicalClosure_coe]
      simpa only [lionsFunctionalExtension_range_eq] using hwClosure
    have hdiffS : w - v ∈ S := S.sub_mem hwS hvS
    have hdiffA (φ : Φ) : inner ℝ (w - v) (A φ) = 0 := by
      rw [inner_sub_left, hwA φ, hvA φ, sub_self]
    have hdiffOrth := lionsFunctionalExtension_orthogonalClosure A (w - v) hdiffA
    have hdiffBot : w - v ∈ (⊥ : Submodule ℝ H) := by
      have hinter : w - v ∈ S ⊓ Sᗮ := ⟨hdiffS, hdiffOrth⟩
      rw [← S.orthogonal_disjoint.eq_bot]
      exact hinter
    have hdiffZero : w - v = 0 := by simpa using hdiffBot
    exact sub_eq_zero.mp hdiffZero

end GKEK.Internal.Cauchy
