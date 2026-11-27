/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Chart
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Convex.Continuous

/-!
# Local graph charts for convex boundaries
-/

@[expose] public noncomputable section

namespace GKEK.Internal.Std

open Set Filter Topology Metric

private noncomputable def convexBoundaryAxisBasis
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ}
    (hm : Module.finrank ℝ E = m + 1) (e : E) (he : ‖e‖ = 1) :
    OrthonormalBasis (Fin (1 + m)) ℝ E := by
  let s : Set (Fin (1 + m)) := {0}
  have horth : Orthonormal ℝ (s.domRestrict fun _ : Fin (1 + m) => e) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subsingleton.elim _ _
    subst j
    simp [he]
  have hdim : Module.finrank ℝ E = Fintype.card (Fin (1 + m)) := by
    simpa [Nat.add_comm] using hm
  exact Classical.choose (horth.exists_orthonormalBasis_extension_of_card_eq hdim)

private theorem convexBoundaryAxisBasis_first
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ}
    (hm : Module.finrank ℝ E = m + 1) (e : E) (he : ‖e‖ = 1) :
    convexBoundaryAxisBasis hm e he 0 = e := by
  classical
  unfold convexBoundaryAxisBasis
  let s : Set (Fin (1 + m)) := {0}
  have horth : Orthonormal ℝ (s.domRestrict fun _ : Fin (1 + m) => e) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subsingleton.elim _ _
    subst j
    simp [he]
  have hdim : Module.finrank ℝ E = Fintype.card (Fin (1 + m)) := by
    simpa [Nat.add_comm] using hm
  exact Classical.choose_spec
    (horth.exists_orthonormalBasis_extension_of_card_eq hdim) 0 (by simp [s])

private noncomputable def convexBoundaryLinearIsometry
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ}
    (hm : Module.finrank ℝ E = m + 1) (e : E) (he : ‖e‖ = 1) :
    E ≃ₗᵢ[ℝ] GKEK.Chart m := by
  letI instStdConvexBoundaryGraphLpFact : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  let b := convexBoundaryAxisBasis hm e he
  let split : EuclideanSpace ℝ (Fin (1 + m)) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m)) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
      (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin 1 ⊕ Fin m => ℝ))
  let first : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
    (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm
  exact b.repr.trans (split.trans
    (LinearIsometryEquiv.withLpProdCongr 2 first (LinearIsometryEquiv.refl ℝ _)))

private noncomputable def convexBoundaryAffineChart
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ}
    (hm : Module.finrank ℝ E = m + 1) (x e : E) (he : ‖e‖ = 1) :
    E ≃ᵃⁱ[ℝ] GKEK.Chart m :=
  (AffineIsometryEquiv.constVAdd ℝ E (-x)).trans
    (convexBoundaryLinearIsometry hm e he).toAffineIsometryEquiv

private theorem convexBoundaryLinearIsometry_axis
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ}
    (hm : Module.finrank ℝ E = m + 1) (e : E) (he : ‖e‖ = 1) :
    convexBoundaryLinearIsometry hm e he e = WithLp.toLp 2 (1, 0) := by
  classical
  let b := convexBoundaryAxisBasis hm e he
  have hrepr : b.repr e = EuclideanSpace.single (0 : Fin (1 + m)) (1 : ℝ) := by
    rw [show e = b 0 by exact (convexBoundaryAxisBasis_first hm e he).symm]
    exact b.repr_self 0
  change (LinearIsometryEquiv.withLpProdCongr 2
    (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm
    (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin m))))
      ((PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin 1 ⊕ Fin m => ℝ))
        ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm) (b.repr e))) = _
  rw [hrepr]
  have hidx : finSumFinEquiv.symm (0 : Fin (1 + m)) = Sum.inl (0 : Fin 1) := by
    apply finSumFinEquiv.injective
    simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
    apply Fin.ext
    rfl
  simp only [LinearIsometryEquiv.piLpCongrLeft_single,
    LinearIsometryEquiv.withLpProdCongr_apply, LinearIsometryEquiv.coe_refl,
    id_eq, WithLp.toLp.injEq, Prod.mk.injEq]
  constructor
  · have hsingle : (WithLp.toLp 2 (fun i : Fin 1 => if i = 0 then (1 : ℝ) else 0)) =
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext i
      fin_cases i
      rfl
    have hfirst :
        (WithLp.ofLp (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2
          (fun _ : Fin 1 ⊕ Fin m => ℝ)
          (PiLp.single 2 (Sum.inl (0 : Fin 1)) (1 : ℝ)))).1 =
          WithLp.toLp 2 (fun i : Fin 1 => if i = 0 then (1 : ℝ) else 0) := by
      ext i
      fin_cases i
      rfl
    rw [hidx]
    change (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm
      (WithLp.ofLp (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin 1 ⊕ Fin m => ℝ)
        (PiLp.single 2 (Sum.inl (0 : Fin 1)) (1 : ℝ)))).1 = 1
    rw [hfirst, hsingle]
    simp
  · rfl

private theorem convexBoundaryAffineChart_axis
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ}
    (hm : Module.finrank ℝ E = m + 1) (x e : E) (he : ‖e‖ = 1) (t : ℝ) :
    WithLp.ofLp (convexBoundaryAffineChart hm x e he (x + t • e)) = (t, 0) := by
  simp [convexBoundaryAffineChart, convexBoundaryLinearIsometry_axis]

private def convexBoundaryFiberSet {F : Type*} (K : Set (ℝ × F)) (δ : ℝ) (y : F) : Set ℝ :=
  {t | t ∈ Set.Icc (-δ) δ ∧ (t, y) ∈ K}

private def convexBoundaryHeight {F : Type*} (K : Set (ℝ × F)) (δ : ℝ) : F → ℝ :=
  fun y => sInf (convexBoundaryFiberSet K δ y)

private theorem convexBoundaryHeight_mem
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set (ℝ × F)} (hKclosed : IsClosed K)
    (δ R : ℝ) (hδ : 0 < δ)
    (hMid : ∀ y, ‖y‖ ≤ R → (δ / 2, y) ∈ K)
    (hBottom : ∀ y, ‖y‖ ≤ R → (-δ, y) ∉ K)
    {y : F} (hy : ‖y‖ ≤ R) :
    (convexBoundaryHeight K δ y, y) ∈ K ∧
      -δ < convexBoundaryHeight K δ y ∧ convexBoundaryHeight K δ y ≤ δ / 2 := by
  let A := convexBoundaryFiberSet K δ y
  have hAclosed : IsClosed A := by
    change IsClosed (Set.Icc (-δ) δ ∩ (fun t : ℝ => (t, y)) ⁻¹' K)
    exact isClosed_Icc.inter <| hKclosed.preimage
      (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => y))
  have hAmid : δ / 2 ∈ A := by
    dsimp [A, convexBoundaryFiberSet]
    constructor
    · constructor <;> linarith
    · exact hMid y hy
  have hAne : A.Nonempty := ⟨δ / 2, hAmid⟩
  have hAbdd : BddBelow A := ⟨-δ, by
    rintro t ⟨ht, _⟩
    exact ht.1⟩
  have hmin : convexBoundaryHeight K δ y ∈ A := by
    exact hAclosed.csInf_mem hAne hAbdd
  have hmin_bottom : -δ ≤ convexBoundaryHeight K δ y := hmin.1.1
  have hmin_upper : convexBoundaryHeight K δ y ≤ δ / 2 :=
    csInf_le hAbdd hAmid
  have hmin_strict : -δ < convexBoundaryHeight K δ y := by
    rcases lt_or_eq_of_le hmin_bottom with hlt | heq
    · exact hlt
    · have : (-δ, y) ∈ K := by simpa [heq] using hmin.2
      exact (hBottom y hy this).elim
  exact ⟨hmin.2, hmin_strict, hmin_upper⟩

private theorem convexBoundaryNoNegativeAxis
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set (ℝ × F)} (hKconv : Convex ℝ K)
    (δ : ℝ) (hδ : 0 < δ) (hTop : (δ, 0) ∈ interior K)
    (h0 : (0, 0) ∉ interior K) :
    ∀ t : ℝ, t < 0 → (t, 0) ∉ K := by
  intro t ht htk
  let a : ℝ := (-t) / (δ - t)
  have ha : 0 < a := div_pos (neg_pos.mpr ht) (by linarith)
  have ha' : a < 1 := by
    rw [div_lt_one₀ (by linarith : 0 < δ - t)]
    linarith
  have hzero : (t, (0 : F)) + a • ((δ, (0 : F)) - (t, (0 : F))) =
      (0, (0 : F)) := by
    ext
    · change t + a * (δ - t) = 0
      dsimp [a]
      field_simp [ne_of_gt (by linarith : 0 < δ - t)]
      ring
    · simp
  have hInt := hKconv.add_smul_sub_mem_interior htk hTop ⟨ha, ha'.le⟩
  exact h0 (hzero ▸ hInt)

private theorem convexBoundaryHeight_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set (ℝ × F)} (hKclosed : IsClosed K) (hKconv : Convex ℝ K)
    (δ R : ℝ) (hδ : 0 < δ)
    (hR : 0 ≤ R)
    (hTop : ∀ y, ‖y‖ ≤ R → (δ, y) ∈ interior K)
    (hMid : ∀ y, ‖y‖ ≤ R → (δ / 2, y) ∈ K)
    (hBottom : ∀ y, ‖y‖ ≤ R → (-δ, y) ∉ K)
    (h0 : (0, 0) ∈ frontier K) : convexBoundaryHeight K δ 0 = 0 := by
  have h0mem : (0, 0) ∈ K := by simpa [hKclosed.closure_eq] using h0.1
  have hnoint : (0, 0) ∉ interior K := h0.2
  have hNoNeg := convexBoundaryNoNegativeAxis hKconv δ hδ
    (hTop 0 (by simpa using hR)) hnoint
  have h0fiber : 0 ∈ convexBoundaryFiberSet K δ 0 := by
    dsimp [convexBoundaryFiberSet]
    constructor
    · constructor <;> linarith
    · simpa using h0mem
  have hAbdd : BddBelow (convexBoundaryFiberSet K δ 0) := by
    refine ⟨-δ, ?_⟩
    rintro t ⟨ht, _⟩
    exact ht.1
  have hle : convexBoundaryHeight K δ 0 ≤ 0 := csInf_le hAbdd h0fiber
  have hmem := convexBoundaryHeight_mem hKclosed δ R hδ hMid hBottom
    (y := (0 : F)) (by simpa using hR)
  have hge : 0 ≤ convexBoundaryHeight K δ 0 := by
    by_contra hn
    exact hNoNeg _ (lt_of_not_ge hn) hmem.1
  linarith

private theorem convexBoundaryHeight_convexOn
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set (ℝ × F)} (hKconv : Convex ℝ K) (hKclosed : IsClosed K)
    (δ R : ℝ) (hδ : 0 < δ)
    (hMid : ∀ y, ‖y‖ ≤ R → (δ / 2, y) ∈ K)
    (hBottom : ∀ y, ‖y‖ ≤ R → (-δ, y) ∉ K) :
    ConvexOn ℝ (Metric.closedBall (0 : F) R) (convexBoundaryHeight K δ) := by
  refine ⟨convex_closedBall (0 : F) R, ?_⟩
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  have hnorm₁ : ‖y₁‖ ≤ R := by simpa using hy₁
  have hnorm₂ : ‖y₂‖ ≤ R := by simpa using hy₂
  have hm₁ := convexBoundaryHeight_mem hKclosed δ R hδ hMid hBottom hnorm₁
  have hm₂ := convexBoundaryHeight_mem hKclosed δ R hδ hMid hBottom hnorm₂
  let y := a • y₁ + b • y₂
  have hyBall : y ∈ Metric.closedBall (0 : F) R :=
    convex_closedBall (0 : F) R hy₁ hy₂ ha hb hab
  have hy : ‖y‖ ≤ R := by simpa using hyBall
  have hm := convexBoundaryHeight_mem hKclosed δ R hδ hMid hBottom hy
  have hcombK :
      (a * convexBoundaryHeight K δ y₁ + b * convexBoundaryHeight K δ y₂, y) ∈ K := by
    have h := hKconv hm₁.1 hm₂.1 ha hb hab
    simpa [y] using h
  have habove : -δ ≤ a * convexBoundaryHeight K δ y₁ + b * convexBoundaryHeight K δ y₂ := by
    calc
      -δ = (a + b) * (-δ) := by rw [hab, one_mul]
      _ = a * (-δ) + b * (-δ) := by rw [add_mul]
      _ ≤ a * convexBoundaryHeight K δ y₁ + b * convexBoundaryHeight K δ y₂ :=
        add_le_add
          (mul_le_mul_of_nonneg_left (le_of_lt hm₁.2.1) ha)
          (mul_le_mul_of_nonneg_left (le_of_lt hm₂.2.1) hb)
  have hbelow :
      a * convexBoundaryHeight K δ y₁ + b * convexBoundaryHeight K δ y₂ ≤ δ := by
    calc
      a * convexBoundaryHeight K δ y₁ + b * convexBoundaryHeight K δ y₂ ≤
          a * (δ / 2) + b * (δ / 2) :=
        add_le_add
          (mul_le_mul_of_nonneg_left hm₁.2.2 ha)
          (mul_le_mul_of_nonneg_left hm₂.2.2 hb)
      _ = δ / 2 := by rw [← add_mul, hab, one_mul]
      _ ≤ δ := by linarith
  have hA : a * convexBoundaryHeight K δ y₁ + b * convexBoundaryHeight K δ y₂ ∈
      convexBoundaryFiberSet K δ y := by
    exact ⟨⟨habove, hbelow⟩, hcombK⟩
  have hAbdd : BddBelow (convexBoundaryFiberSet K δ y) := by
    refine ⟨-δ, ?_⟩
    rintro t ⟨ht, _⟩
    exact ht.1
  change sInf (convexBoundaryFiberSet K δ y) ≤
    a * convexBoundaryHeight K δ y₁ + b * convexBoundaryHeight K δ y₂
  exact csInf_le hAbdd hA

private theorem convexBoundaryHeight_lipschitz
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {K : Set (ℝ × F)} (hKconv : Convex ℝ K) (hKclosed : IsClosed K)
    (δ R r : ℝ) (hδ : 0 < δ) (hrR : r < R)
    (hMid : ∀ y, ‖y‖ ≤ R → (δ / 2, y) ∈ K)
    (hBottom : ∀ y, ‖y‖ ≤ R → (-δ, y) ∉ K) :
    ∃ L : NNReal, LipschitzOnWith L (convexBoundaryHeight K δ)
      (Metric.closedBall (0 : F) r) := by
  have hconv := convexBoundaryHeight_convexOn hKconv hKclosed δ R hδ hMid hBottom
  have hLocR := hconv.locallyLipschitzOn_interior
  have hsub : Metric.closedBall (0 : F) r ⊆ Metric.ball (0 : F) R := by
    intro y hy
    have hy' : ‖y‖ ≤ r := by simpa using hy
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hy' hrR
  have hLoc := hLocR.mono (hsub.trans Metric.ball_subset_interior_closedBall)
  exact hLoc.exists_lipschitzOnWith_of_compact (isCompact_closedBall (0 : F) r)

private def convexBoundaryCylinder {F : Type*} [Norm F] (δ r : ℝ) : Set (ℝ × F) :=
  {z | |z.1| < δ ∧ ‖z.2‖ < r}

private theorem convexBoundaryHeight_mem_iff
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set (ℝ × F)} (hKconv : Convex ℝ K) (hKclosed : IsClosed K)
    (δ R r : ℝ) (hδ : 0 < δ) (hrR : r ≤ R)
    (hTop : ∀ y, ‖y‖ ≤ R → (δ, y) ∈ K)
    (hMid : ∀ y, ‖y‖ ≤ R → (δ / 2, y) ∈ K)
    (hBottom : ∀ y, ‖y‖ ≤ R → (-δ, y) ∉ K)
    {t : ℝ} {y : F} (hz : (t, y) ∈ convexBoundaryCylinder δ r) :
    (t, y) ∈ K ↔ convexBoundaryHeight K δ y ≤ t := by
  have hyR : ‖y‖ ≤ R := (lt_of_lt_of_le hz.2 hrR).le
  have hm := convexBoundaryHeight_mem hKclosed δ R hδ hMid hBottom hyR
  constructor
  · intro htK
    have hAbdd : BddBelow (convexBoundaryFiberSet K δ y) := by
      refine ⟨-δ, ?_⟩
      rintro s ⟨hs, _⟩
      exact hs.1
    have htA : t ∈ convexBoundaryFiberSet K δ y := by
      refine ⟨?_, htK⟩
      exact ⟨le_of_lt (neg_lt_of_abs_lt hz.1), le_of_lt (lt_of_le_of_lt (le_abs_self t) hz.1)⟩
    exact csInf_le hAbdd htA
  · intro hle
    have hden : 0 < δ - convexBoundaryHeight K δ y := by linarith [hm.2.2, hδ]
    have htδ : t < δ := lt_of_le_of_lt (le_abs_self t) hz.1
    let a : ℝ := (t - convexBoundaryHeight K δ y) /
      (δ - convexBoundaryHeight K δ y)
    have ha0 : 0 ≤ a := div_nonneg (sub_nonneg.mpr hle) hden.le
    have ha1 : a ≤ 1 := by
      rw [div_le_one₀ hden]
      linarith
    have hseg :
        (convexBoundaryHeight K δ y, y) +
          a • ((δ, y) - (convexBoundaryHeight K δ y, y)) = (t, y) := by
      ext
      · change convexBoundaryHeight K δ y +
          a * (δ - convexBoundaryHeight K δ y) = t
        dsimp [a]
        field_simp [ne_of_gt hden]
        ring
      · simp
    have hKseg := hKconv.add_smul_sub_mem hm.1 (hTop y hyR) ⟨ha0, ha1⟩
    exact hseg ▸ hKseg

private theorem convexBoundaryFrontier_iff
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set (ℝ × F)} (hKconv : Convex ℝ K) (hKclosed : IsClosed K)
    (δ R r : ℝ) (hδ : 0 < δ) (hrR : r ≤ R)
    (hTop : ∀ y, ‖y‖ ≤ R → (δ, y) ∈ K)
    (hMid : ∀ y, ‖y‖ ≤ R → (δ / 2, y) ∈ K)
    (hBottom : ∀ y, ‖y‖ ≤ R → (-δ, y) ∉ K)
    (L : NNReal) (hLip : LipschitzOnWith L (convexBoundaryHeight K δ)
      (Metric.closedBall (0 : F) r))
    {t : ℝ} {y : F} (hz : (t, y) ∈ convexBoundaryCylinder δ r) :
    (t, y) ∈ frontier K ↔ convexBoundaryHeight K δ y = t := by
  let V : Set (ℝ × F) := convexBoundaryCylinder (F := F) δ r
  have hVeq : V = Set.Ioo (-δ) δ ×ˢ Metric.ball (0 : F) r := by
    ext z
    simp [V, convexBoundaryCylinder, abs_lt, Metric.mem_ball, dist_zero_right]
  have hVopen : IsOpen V := by
    rw [hVeq]
    exact isOpen_Ioo.prod isOpen_ball
  have hcont : ContinuousOn (convexBoundaryHeight K δ) (Metric.closedBall (0 : F) r) :=
    hLip.continuousOn
  have hmaps : MapsTo Prod.snd V (Metric.closedBall (0 : F) r) := by
    intro z hz'
    rw [hVeq] at hz'
    exact Metric.mem_closedBall.mpr (le_of_lt hz'.2)
  have hcomp : ContinuousOn (fun z : ℝ × F => convexBoundaryHeight K δ z.2) V :=
    hcont.comp continuousOn_snd hmaps
  have hfuncont : ContinuousOn
      (fun z : ℝ × F => z.1 - convexBoundaryHeight K δ z.2) V :=
    continuousOn_fst.sub hcomp
  let O : Set (ℝ × F) := V ∩
    (fun z : ℝ × F => z.1 - convexBoundaryHeight K δ z.2) ⁻¹' Set.Ioi 0
  have hOopen : IsOpen O := by
    exact hfuncont.isOpen_inter_preimage hVopen isOpen_Ioi
  have hOsub : O ⊆ K := by
    rintro z ⟨hzO, hgap⟩
    have hzmem := convexBoundaryHeight_mem_iff hKconv hKclosed δ R r hδ hrR
      hTop hMid hBottom hzO
    apply hzmem.mpr
    change 0 < z.1 - convexBoundaryHeight K δ z.2 at hgap
    linarith
  have hOinterior : O ⊆ interior K := by
    exact hOopen.subset_interior_iff.mpr hOsub
  have hnotint : ∀ {t : ℝ} {y : F}, (t, y) ∈ V →
      convexBoundaryHeight K δ y = t → (t, y) ∉ interior K := by
    intro t y hz hEq hInt
    have hpre : (fun s : ℝ => (s, y)) ⁻¹' interior K ∈ 𝓝 t := by
      exact (isOpen_interior.preimage (continuous_id.prodMk continuous_const)).mem_nhds hInt
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
    have htlow : -δ < t := by rw [hVeq] at hz; exact hz.1.1
    have htδ : 0 < t + δ := by linarith
    let a : ℝ := min ε (t + δ) / 2
    have ha : 0 < a := by dsimp [a]; positivity
    have haε : a < ε := by
      dsimp [a]
      have hmin : min ε (t + δ) ≤ ε := min_le_left _ _
      linarith
    have haδ : a < t + δ := by
      dsimp [a]
      have hmin : min ε (t + δ) ≤ t + δ := min_le_right _ _
      linarith
    let s := t - a
    have hslo : -δ < s := by dsimp [s]; linarith
    have hshi : s < δ := by dsimp [s]; rw [hVeq] at hz; linarith [hz.1.2]
    have hsz : (s, y) ∈ V := by
      rw [hVeq]
      exact ⟨⟨hslo, hshi⟩, (by simpa [Metric.mem_ball, dist_zero_right] using hz.2)⟩
    have hdistScalar : dist s t < ε := by
      rw [Real.dist_eq]
      rw [show s - t = -a by dsimp [s]; ring, abs_neg, abs_of_pos ha]
      exact haε
    have hsInt : (s, y) ∈ interior K := hball (Metric.mem_ball.mpr hdistScalar)
    have hsK : (s, y) ∈ K := interior_subset hsInt
    have hschar := convexBoundaryHeight_mem_iff hKconv hKclosed δ R r hδ hrR
      hTop hMid hBottom hsz
    have hslt : s < convexBoundaryHeight K δ y := by rw [hEq]; dsimp [s]; linarith
    exact (not_le_of_gt hslt) (hschar.mp hsK)
  have hmem := convexBoundaryHeight_mem_iff hKconv hKclosed δ R r hδ hrR
    hTop hMid hBottom hz
  constructor
  · intro hfront
    have hfront' : (t, y) ∈ K \ interior K := by
      simpa [hKclosed.frontier_eq] using hfront
    have hle : convexBoundaryHeight K δ y ≤ t := hmem.mp hfront'.1
    have hnotgt : ¬ convexBoundaryHeight K δ y < t := by
      intro hlt
      have hO : (t, y) ∈ O := by
        refine ⟨hz, ?_⟩
        change 0 < t - convexBoundaryHeight K δ y
        linarith
      exact hfront'.2 (hOinterior hO)
    exact le_antisymm hle (le_of_not_gt hnotgt)
  · intro hEq
    have hK : (t, y) ∈ K := hmem.mpr (by rw [hEq])
    rw [hKclosed.frontier_eq]
    exact ⟨hK, hnotint hz hEq⟩

private def convexBoundaryParamDomain {F : Type*} [NormedAddCommGroup F] (r : ℝ) : Set (ℝ × F) :=
  Set.Ioo (0 : ℝ) 1 ×ˢ Metric.ball (0 : F) r

private def convexBoundaryParamMap {F : Type*} (δ : ℝ) (h : F → ℝ) :
    (ℝ × F) → ℝ × F := fun z => (-δ + z.1 * (h z.2 + δ), z.2)

private theorem convexBoundaryExterior_pathConnected
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set (ℝ × F)} (hKconv : Convex ℝ K) (hKclosed : IsClosed K)
    (δ R r : ℝ) (hδ : 0 < δ) (hr : 0 < r) (hrR : r ≤ R)
    (hTop : ∀ y, ‖y‖ ≤ R → (δ, y) ∈ K)
    (hMid : ∀ y, ‖y‖ ≤ R → (δ / 2, y) ∈ K)
    (hBottom : ∀ y, ‖y‖ ≤ R → (-δ, y) ∉ K)
    (L : NNReal) (hLip : LipschitzOnWith L (convexBoundaryHeight K δ)
      (Metric.closedBall (0 : F) r)) :
    IsPathConnected
      (convexBoundaryCylinder δ r \ K) := by
  let D : Set (ℝ × F) := convexBoundaryParamDomain r
  let f : (ℝ × F) → (ℝ × F) := convexBoundaryParamMap δ (convexBoundaryHeight K δ)
  have hDconv : Convex ℝ D := by
    exact Convex.prod (convex_Ioo (0 : ℝ) 1) (convex_ball (0 : F) r)
  have hDne : D.Nonempty := by
    refine ⟨(1 / 2, (0 : F)), ?_⟩
    change ((1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1) ∧
      (0 : F) ∈ Metric.ball (0 : F) r
    constructor
    · norm_num
    · simpa [Metric.mem_ball] using hr
  have hDpath := hDconv.isPathConnected hDne
  have hcontH : ContinuousOn (convexBoundaryHeight K δ) (Metric.closedBall (0 : F) r) :=
    hLip.continuousOn
  have hmaps : MapsTo Prod.snd D (Metric.closedBall (0 : F) r) := by
    intro z hz
    dsimp [D, convexBoundaryParamDomain] at hz
    exact Metric.mem_closedBall.mpr (le_of_lt hz.2)
  have hcontHcomp : ContinuousOn (fun z : ℝ × F => convexBoundaryHeight K δ z.2) D :=
    hcontH.comp continuousOn_snd hmaps
  have hfcont : ContinuousOn f D := by
    dsimp [f, convexBoundaryParamMap]
    exact (continuousOn_const.add
      (continuousOn_fst.mul (hcontHcomp.add continuousOn_const))).prodMk continuousOn_snd
  have hImage : f '' D = convexBoundaryCylinder δ r \ K := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      dsimp [D, convexBoundaryParamDomain] at hp
      have hs : p.1 ∈ Set.Ioo (0 : ℝ) 1 := hp.1
      have hy : ‖p.2‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hp.2
      have hyR : ‖p.2‖ ≤ R := (lt_of_lt_of_le hy hrR).le
      have hm := convexBoundaryHeight_mem hKclosed δ R hδ hMid hBottom hyR
      have hlow : -δ < -δ + p.1 * (convexBoundaryHeight K δ p.2 + δ) := by
        have hscale : 0 < p.1 * (convexBoundaryHeight K δ p.2 + δ) :=
          mul_pos hs.1 (by linarith [hm.2.1])
        linarith
      have hupp : -δ + p.1 * (convexBoundaryHeight K δ p.2 + δ) <
          convexBoundaryHeight K δ p.2 := by
        have hscale : 0 < (1 - p.1) * (convexBoundaryHeight K δ p.2 + δ) :=
          mul_pos (by linarith [hs.2]) (by linarith [hm.2.1])
        linarith
      have hheight : convexBoundaryHeight K δ p.2 < δ :=
        lt_of_le_of_lt hm.2.2 (by linarith [hδ])
      have hcoord : |(-δ + p.1 * (convexBoundaryHeight K δ p.2 + δ))| < δ := by
        rw [abs_lt]
        constructor
        · exact hlow
        · exact hupp.trans hheight
      have hV : f p ∈ convexBoundaryCylinder δ r := by
        change |(-δ + p.1 * (convexBoundaryHeight K δ p.2 + δ))| < δ ∧ ‖p.2‖ < r
        exact ⟨hcoord, hy⟩
      have hchar := convexBoundaryHeight_mem_iff hKconv hKclosed δ R r hδ hrR
        hTop hMid hBottom hV
      have hnotK : f p ∉ K := by
        intro hK
        have hle := hchar.mp hK
        linarith
      exact ⟨hV, hnotK⟩
    · intro hz
      have hzV : z ∈ convexBoundaryCylinder δ r := hz.1
      have htRange : -δ < z.1 ∧ z.1 < δ := abs_lt.mp hzV.1
      have hy : ‖z.2‖ < r := hzV.2
      have hyR : ‖z.2‖ ≤ R := (lt_of_lt_of_le hy hrR).le
      have hm := convexBoundaryHeight_mem hKclosed δ R hδ hMid hBottom hyR
      have hchar := convexBoundaryHeight_mem_iff hKconv hKclosed δ R r hδ hrR
        hTop hMid hBottom hzV
      have hlt : z.1 < convexBoundaryHeight K δ z.2 := by
        by_contra hn
        exact hz.2 (hchar.mpr (le_of_not_gt hn))
      let s := (z.1 + δ) / (convexBoundaryHeight K δ z.2 + δ)
      have hden : 0 < convexBoundaryHeight K δ z.2 + δ := by linarith [hm.2.1]
      have hspos : 0 < s := by dsimp [s]; exact div_pos (by linarith) hden
      have hslt : s < 1 := by
        rw [div_lt_one₀ hden]
        linarith
      have hmap : f (s, z.2) = z := by
        apply Prod.ext
        · change -δ + s * (convexBoundaryHeight K δ z.2 + δ) = z.1
          dsimp [s]
          field_simp [ne_of_gt hden]
          ring
        · rfl
      refine ⟨(s, z.2), ?_, hmap⟩
      simpa [D, convexBoundaryParamDomain] using
        (show (s ∈ Set.Ioo (0 : ℝ) 1) ∧ z.2 ∈ Metric.ball 0 r from
          ⟨⟨hspos, hslt⟩, by simpa [Metric.mem_ball, dist_zero_right] using hy⟩)
  rw [← hImage]
  exact hDpath.image' hfcont

private theorem convexBoundaryAxis
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E}
    (hKconv : Convex ℝ K) (hKfull : (interior K).Nonempty)
    {x : E} (hx : x ∈ frontier K) :
    ∃ e : E, ∃ ρ : ℝ, ‖e‖ = 1 ∧ 0 < ρ ∧
      ∀ a : ℝ, 0 < a → a < ρ →
        x + a • e ∈ interior K ∧ x + (-a) • e ∉ K := by
  obtain ⟨c, hc⟩ := hKfull
  let τ : E ≃ᵃⁱ[ℝ] E := AffineIsometryEquiv.constVAdd ℝ E (-c)
  have hτc : τ c = 0 := by simp [τ]
  let S : Set E := τ '' K
  let v : E := τ x
  let ρ : ℝ := ‖v‖
  have hcx : c ≠ x := by
    intro h
    subst x
    exact (disjoint_interior_frontier (s := K)).le_bot ⟨hc, hx⟩
  have hvne : v ≠ 0 := by
    intro hv
    have heq : τ x = τ c := by
      calc
        τ x = 0 := by simpa [v] using hv
        _ = τ c := hτc.symm
    apply hcx
    exact τ.injective heq.symm
  have hρ : 0 < ρ := by
    dsimp [ρ]
    exact norm_pos_iff.mpr hvne
  let e : E := ρ⁻¹ • (-v)
  have he : ‖e‖ = 1 := by
    dsimp [e]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ), norm_neg]
    dsimp [ρ]
    rw [inv_mul_cancel₀ (ne_of_gt hρ)]
  have hSconv : Convex ℝ S := by
    dsimp [S]
    exact hKconv.affine_image τ.toAffineEquiv.toAffineMap
  have hSdef : S = τ.toHomeomorph '' K := by
    rfl
  have hSnhds : S ∈ 𝓝 (0 : E) := by
    have hzero : (0 : E) ∈ interior S := by
      rw [hSdef]
      rw [← τ.toHomeomorph.image_interior K]
      exact ⟨c, hc, hτc⟩
    filter_upwards [isOpen_interior.mem_nhds hzero] with y hy
    exact interior_subset hy
  have hvfront : v ∈ frontier S := by
    rw [hSdef]
    rw [← τ.toHomeomorph.image_frontier K]
    exact ⟨x, hx, rfl⟩
  have hgv : gauge S v = 1 :=
    (gauge_eq_one_iff_mem_frontier hSconv hSnhds).2 hvfront
  have hcoord (a : ℝ) : τ (x + a • e) = (1 - a / ρ) • v := by
    change (-c : E) + (x + a • (ρ⁻¹ • (-((-c : E) + x)))) =
      (1 - a / ρ) • ((-c : E) + x)
    module
  refine ⟨e, ρ, he, hρ, ?_⟩
  intro a ha hlt
  have hscale : 0 ≤ 1 - a / ρ := by
    have : a / ρ ≤ 1 := (div_le_one₀ hρ).2 (le_of_lt hlt)
    linarith
  have hgpos : gauge S (τ (x + a • e)) = 1 - a / ρ := by
    rw [hcoord, gauge_smul_of_nonneg hscale, hgv, smul_eq_mul, mul_one]
  have hgpos_lt : gauge S (τ (x + a • e)) < 1 := by
    rw [hgpos]
    have : 0 < a / ρ := div_pos ha hρ
    linarith
  have hpos_int : τ (x + a • e) ∈ interior S :=
    (gauge_lt_one_iff_mem_interior hSconv hSnhds).mp hgpos_lt
  have hpos_int' : τ (x + a • e) ∈ τ '' interior K := by
    rw [hSdef, ← τ.toHomeomorph.image_interior K] at hpos_int
    exact hpos_int
  obtain ⟨z, hz, hτz⟩ := hpos_int'
  have hzEq : z = x + a • e := τ.injective (hτz.trans rfl)
  refine ⟨hzEq ▸ hz, ?_⟩
  intro hneg
  have hnegS : τ (x + (-a) • e) ∈ S := ⟨x + (-a) • e, hneg, rfl⟩
  have hscaleNeg : 0 ≤ 1 + a / ρ := by positivity
  have hgneg : gauge S (τ (x + (-a) • e)) = 1 + a / ρ := by
    rw [hcoord, show 1 - (-a) / ρ = 1 + a / ρ by ring,
      gauge_smul_of_nonneg hscaleNeg, hgv, smul_eq_mul, mul_one]
  have hgneg_le : gauge S (τ (x + (-a) • e)) ≤ 1 := gauge_le_one_of_mem hnegS
  have haρ : 0 < a / ρ := div_pos ha hρ
  have : 1 < 1 + a / ρ := by linarith
  linarith

/-- The local graph description of the boundary of a convex body (the source registry has no
manuscript line range). -/
theorem convexBoundaryGraph
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ}
    (hm : Module.finrank ℝ E = m + 1)
    (K : Set E) (hKclosed : IsClosed K) (hKconv : Convex ℝ K)
    (hKcompact : IsCompact K) (hKfull : (interior K).Nonempty)
    {x : E} (hx : x ∈ frontier K) (W : Set E) (hWopen : IsOpen W) (hxW : x ∈ W) :
    ∃ Ψ : E ≃ᵃⁱ[ℝ] GKEK.Chart m, Ψ x = 0 ∧
      ∃ h : EuclideanSpace ℝ (Fin m) → ℝ, ∃ L : NNReal, ∃ r δ : ℝ,
        0 < r ∧ 0 < δ ∧
        LipschitzOnWith L h {y : EuclideanSpace ℝ (Fin m) | ‖y‖ ≤ r} ∧
        h 0 = 0 ∧
        (∀ y, ‖y‖ ≤ r → |h y| < δ) ∧
        let V : Set E :=
          {z | |(WithLp.ofLp (Ψ z)).1| < δ ∧ ‖(WithLp.ofLp (Ψ z)).2‖ < r}
        V ⊆ W ∧
        (∀ z ∈ V, z ∈ K ↔ h (WithLp.ofLp (Ψ z)).2 ≤ (WithLp.ofLp (Ψ z)).1) ∧
        (∀ z ∈ V, z ∈ frontier K ↔
          h (WithLp.ofLp (Ψ z)).2 = (WithLp.ofLp (Ψ z)).1) ∧
        IsPathConnected (V \ K) ∧ x ∈ closure (V \ K) := by
  obtain ⟨e, ρ, he, hρ, hAxis⟩ := convexBoundaryAxis hKconv hKfull hx
  let Ψ : E ≃ᵃⁱ[ℝ] GKEK.Chart m := convexBoundaryAffineChart hm x e he
  let Φ : E ≃ᵃ[ℝ] ℝ × EuclideanSpace ℝ (Fin m) :=
    Ψ.toAffineEquiv.trans
      (WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin m))).toAffineEquiv
  let H : E ≃ₜ ℝ × EuclideanSpace ℝ (Fin m) :=
    Φ.toContinuousAffineEquiv.toHomeomorph
  let F : Type := EuclideanSpace ℝ (Fin m)
  let Kc : Set (ℝ × F) := H '' K
  have hΨx : Ψ x = 0 := by
    simp [Ψ, convexBoundaryAffineChart]
  have hΦcoord (z : E) : Φ z = WithLp.ofLp (Ψ z) := by
    simp [Φ]
  have hHcoord (z : E) : H z = Φ z := by
    rfl
  have hΦaxis (t : ℝ) : Φ (x + t • e) = (t, 0) := by
    rw [hΦcoord]
    exact convexBoundaryAffineChart_axis hm x e he t
  have hHx : H x = (0, 0) := by
    rw [hHcoord, hΦcoord, hΨx]
    rfl
  have hKccompact : IsCompact Kc := hKcompact.image H.continuous
  have hKcclosed : IsClosed Kc := hKccompact.isClosed
  have hKcconv : Convex ℝ Kc := by
    change Convex ℝ (Φ '' K)
    exact hKconv.affine_image Φ.toAffineMap
  have hKcfront : (0, (0 : F)) ∈ frontier Kc := by
    rw [← H.image_frontier K]
    exact ⟨x, hx, hHx⟩
  have hWcopen : IsOpen (H '' W) := H.isOpen_image.mpr hWopen
  have hHxW : H x ∈ H '' W := ⟨x, hxW, rfl⟩
  obtain ⟨η, hη, hηball⟩ :=
    Metric.mem_nhds_iff.mp (hWcopen.mem_nhds hHxW)
  have hηball0 : Metric.ball (0, (0 : EuclideanSpace ℝ (Fin m))) η ⊆ H '' W := by
    simpa [hHx] using hηball
  let δ : ℝ := min (ρ / 2) (η / 2)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδρ : δ < ρ := by
    dsimp [δ]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hδη : δ < η := by
    dsimp [δ]
    exact (min_le_right _ _).trans_lt (by linarith)
  have hTop0 : (δ, (0 : F)) ∈ interior Kc := by
    rw [← H.image_interior K]
    exact ⟨x + δ • e, (hAxis δ hδ hδρ).1, by simpa [hHcoord] using hΦaxis δ⟩
  have hMid0 : (δ / 2, (0 : F)) ∈ interior Kc := by
    rw [← H.image_interior K]
    exact ⟨x + (δ / 2) • e, (hAxis (δ / 2) (by linarith) (by linarith)).1,
      by simpa [hHcoord] using hΦaxis (δ / 2)⟩
  have hBottom0 : (-δ, (0 : F)) ∉ Kc := by
    intro hmem
    rcases hmem with ⟨z, hzK, hHz⟩
    have hcoord : H (x + (-δ) • e) = (-δ, (0 : F)) := by
      simpa [hHcoord] using hΦaxis (-δ)
    have hzeq : z = x + (-δ) • e := H.injective (hHz.trans hcoord.symm)
    have hzoutside := (hAxis δ hδ hδρ).2
    exact hzoutside (by simpa [hzeq] using hzK)
  let Good : Set F :=
    {y | (δ, y) ∈ interior Kc ∧ (δ / 2, y) ∈ interior Kc ∧ (-δ, y) ∉ Kc}
  have hGoodOpen : IsOpen Good := by
    change IsOpen ((fun y : F => (δ, y)) ⁻¹' interior Kc ∩
      ((fun y : F => (δ / 2, y)) ⁻¹' interior Kc ∩
        (fun y : F => (-δ, y)) ⁻¹' Kcᶜ))
    exact (isOpen_interior.preimage (continuous_const.prodMk continuous_id)).inter
      ((isOpen_interior.preimage (continuous_const.prodMk continuous_id)).inter
        ((hKcclosed.isOpen_compl).preimage
          (continuous_const.prodMk continuous_id)))
  have hGood0 : (0 : F) ∈ Good := ⟨hTop0, hMid0, hBottom0⟩
  obtain ⟨ε, hε, hεball⟩ :=
    Metric.mem_nhds_iff.mp (hGoodOpen.mem_nhds hGood0)
  let R : ℝ := min (ε / 2) (η / 2)
  have hR : 0 < R := by dsimp [R]; positivity
  have hRε : R < ε := by
    dsimp [R]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hRη : R < η := by
    dsimp [R]
    exact (min_le_right _ _).trans_lt (by linarith)
  have hGoodBall (y : F) (hy : ‖y‖ ≤ R) : y ∈ Good := by
    apply hεball
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hy hRε
  have hTop : ∀ y : F, ‖y‖ ≤ R → (δ, y) ∈ interior Kc :=
    fun y hy => (hGoodBall y hy).1
  have hMid : ∀ y : F, ‖y‖ ≤ R → (δ / 2, y) ∈ Kc :=
    fun y hy => interior_subset (hGoodBall y hy).2.1
  have hBottom : ∀ y : F, ‖y‖ ≤ R → (-δ, y) ∉ Kc :=
    fun y hy => (hGoodBall y hy).2.2
  let r : ℝ := R / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  have hrRle : r ≤ R := hrR.le
  let h : F → ℝ := convexBoundaryHeight Kc δ
  obtain ⟨L, hLip⟩ :=
    convexBoundaryHeight_lipschitz hKcconv hKcclosed δ R r hδ hrR hMid hBottom
  have h0 : h 0 = 0 := by
    exact convexBoundaryHeight_zero hKcclosed hKcconv δ R hδ hR.le
      hTop hMid hBottom hKcfront
  have hBound : ∀ y : F, ‖y‖ ≤ r → |h y| < δ := by
    intro y hy
    have hyR : ‖y‖ ≤ R := hy.trans hrRle
    have hm := convexBoundaryHeight_mem hKcclosed δ R hδ hMid hBottom hyR
    rw [abs_lt]
    constructor
    · exact hm.2.1
    · calc
        h y ≤ δ / 2 := hm.2.2
        _ < δ := by linarith
  let U : Set (ℝ × F) := convexBoundaryCylinder δ r
  let V : Set E :=
    {z | |(WithLp.ofLp (Ψ z)).1| < δ ∧ ‖(WithLp.ofLp (Ψ z)).2‖ < r}
  have hViff (z : E) : z ∈ V ↔ H z ∈ U := by
    change |(WithLp.ofLp (Ψ z)).1| < δ ∧ ‖(WithLp.ofLp (Ψ z)).2‖ < r ↔ _
    rw [hHcoord, hΦcoord]
    rfl
  have hKiff (z : E) : z ∈ K ↔ H z ∈ Kc := by
    constructor
    · intro hz
      exact ⟨z, hz, rfl⟩
    · rintro ⟨w, hw, hEq⟩
      have hwz : w = z := H.injective hEq
      simpa [hwz] using hw
  have hFrontiff (z : E) : z ∈ frontier K ↔ H z ∈ frontier Kc := by
    rw [hKclosed.frontier_eq, hKcclosed.frontier_eq]
    constructor
    · intro hz
      refine ⟨(hKiff z).mp hz.1, ?_⟩
      intro hzInt
      change H z ∈ interior (H '' K) at hzInt
      rw [← H.image_interior K] at hzInt
      rcases hzInt with ⟨w, hwInt, hEq⟩
      have hwz : w = z := H.injective hEq
      exact hz.2 (by simpa [hwz] using hwInt)
    · rintro ⟨hzK, hzNotInt⟩
      refine ⟨(hKiff z).mpr hzK, ?_⟩
      intro hzInt
      have hzIntC : H z ∈ interior Kc := by
        rw [← H.image_interior K]
        exact ⟨z, hzInt, rfl⟩
      exact hzNotInt hzIntC
  have hVsubW : V ⊆ W := by
    intro z hz
    have hzcoord : H z ∈ Metric.ball (0 : ℝ × F) η := by
      rw [hHcoord, hΦcoord]
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
      apply max_lt_iff.mpr
      constructor
      · rw [Real.norm_eq_abs]
        exact hz.1.trans hδη
      · exact hz.2.trans (lt_trans hrR hRη)
    have hzw : H z ∈ H '' W := hηball0 hzcoord
    rcases hzw with ⟨w, hw, hEq⟩
    have hwz : w = z := H.injective hEq
    simpa [hwz] using hw
  have hVmember : ∀ z ∈ V,
      z ∈ K ↔ h (WithLp.ofLp (Ψ z)).2 ≤ (WithLp.ofLp (Ψ z)).1 := by
    intro z hz
    have hzU : H z ∈ U := hViff z |>.mp hz
    have hchar := convexBoundaryHeight_mem_iff hKcconv hKcclosed δ R r hδ hrRle
      (fun y hy => interior_subset (hTop y hy)) hMid hBottom hzU
    calc
      z ∈ K ↔ H z ∈ Kc := hKiff z
      _ ↔ convexBoundaryHeight Kc δ (H z).2 ≤ (H z).1 := hchar
      _ ↔ h (WithLp.ofLp (Ψ z)).2 ≤ (WithLp.ofLp (Ψ z)).1 := by
        rw [hHcoord z, hΦcoord z]
  have hVfront : ∀ z ∈ V,
      z ∈ frontier K ↔ h (WithLp.ofLp (Ψ z)).2 = (WithLp.ofLp (Ψ z)).1 := by
    intro z hz
    have hzU : H z ∈ U := hViff z |>.mp hz
    have hchar := convexBoundaryFrontier_iff hKcconv hKcclosed δ R r hδ hrRle
      (fun y hy => interior_subset (hTop y hy)) hMid hBottom L hLip hzU
    calc
      z ∈ frontier K ↔ H z ∈ frontier Kc := hFrontiff z
      _ ↔ convexBoundaryHeight Kc δ (H z).2 = (H z).1 := hchar
      _ ↔ h (WithLp.ofLp (Ψ z)).2 = (WithLp.ofLp (Ψ z)).1 := by
        rw [hHcoord z, hΦcoord z]
  have hPath := convexBoundaryExterior_pathConnected hKcconv hKcclosed δ R r
    hδ hr hrRle (fun y hy => interior_subset (hTop y hy)) hMid hBottom L hLip
  have hImagePath : H '' (V \ K) = U \ Kc := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨hViff z |>.mp hz.1, ?_⟩
      intro hpKc
      exact hz.2 ((hKiff z).mpr hpKc)
    · rintro ⟨hpU, hpKc⟩
      refine ⟨H.symm p, ?_, H.apply_symm_apply p⟩
      constructor
      · exact hViff (H.symm p) |>.mpr (by simpa using hpU)
      · intro hzK
        apply hpKc
        exact ⟨H.symm p, hzK, H.apply_symm_apply p⟩
  have hVpath : IsPathConnected (V \ K) := by
    have hPathImage : IsPathConnected (H '' (V \ K)) := by
      rw [hImagePath]
      simpa [U] using hPath
    exact (H.isPathConnected_image (s := V \ K)).mp hPathImage
  have hOriginCl : (0, (0 : F)) ∈ closure (U \ Kc) := by
    apply Metric.mem_closure_iff.mpr
    intro σ hσ
    let a : ℝ := min (δ / 2) (σ / 2)
    have ha : 0 < a := by dsimp [a]; positivity
    have haδ : a < δ := by
      dsimp [a]
      exact (min_le_left _ _).trans_lt (by linarith)
    have haσ : a < σ := by
      dsimp [a]
      exact (min_le_right _ _).trans_lt (by linarith)
    let p : ℝ × F := (-a, 0)
    have hpU : p ∈ U := by
      change |-a| < δ ∧ ‖(0 : F)‖ < r
      rw [abs_neg, abs_of_pos ha]
      exact ⟨by linarith, by simpa using hr⟩
    have hpK : p ∉ Kc := by
      have hchar := convexBoundaryHeight_mem_iff hKcconv hKcclosed δ R r hδ hrRle
        (fun y hy => interior_subset (hTop y hy)) hMid hBottom hpU
      intro hpK
      have hle : h 0 ≤ -a := by
        have := hchar.mp hpK
        simpa [p, h] using this
      rw [h0] at hle
      linarith
    have hdist : dist (0, (0 : F)) p = a := by
      simp [p, dist_eq_norm, Prod.norm_def, Real.norm_eq_abs, abs_of_pos ha, ha.le]
    refine ⟨p, ⟨hpU, hpK⟩, ?_⟩
    rw [hdist]
    exact haσ
  have hxClosure : x ∈ closure (V \ K) := by
    have hHclosure : H x ∈ closure (H '' (V \ K)) := by
      simpa [hHx, hImagePath] using hOriginCl
    rw [← H.image_closure (V \ K)] at hHclosure
    rcases hHclosure with ⟨z, hz, hEq⟩
    have hzx : z = x := H.injective hEq
    simpa [hzx] using hz
  refine ⟨Ψ, hΨx, h, L, r, δ, hr, hδ,
    (by simpa [h, Metric.closedBall, Metric.mem_closedBall, dist_zero_right] using hLip),
    h0, hBound, ?_⟩
  exact ⟨hVsubW, hVmember, hVfront, hVpath, hxClosure⟩

end GKEK.Internal.Std

end
