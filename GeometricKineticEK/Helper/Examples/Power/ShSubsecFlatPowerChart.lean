/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.EqEkChartIdentities
public import GeometricKineticEK.Frozen.Defs.DiffChart
public import GeometricKineticEK.Frozen.Defs.psNormal
public import GeometricKineticEK.Frozen.Defs.psProfiles
public import GeometricKineticEK.Frozen.Defs.psZtr
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Orientation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Basis.SMul

/-!
# Flat-power chart proof support

Checked local regularity, normalization, and orthogonal-frame lemmas for Section
(sh:subsec:flat-power). -/

@[expose] public section

namespace GKEK.Internal.Examples.Power

open MeasureTheory Set



private theorem orientedComplementFrameSum {N : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hN : 1 ≤ N) (b : OrthonormalBasis (Unit ⊕ Fin N) ℝ V)
    (n : V) (hn : ‖n‖ = 1) :
    ∃ E : OrthonormalBasis (Fin N) ℝ (ℝ ∙ n)ᗮ,
      b.toBasis.det (Sum.elim (fun _ => n) (fun i => (E i : V))) = 1 := by
  have hdim : Module.finrank ℝ V = N + 1 := by
    rw [Module.finrank_eq_card_basis b.toBasis]
    simp
    omega
  let hdimFact : Fact (Module.finrank ℝ V = N + 1) := ⟨hdim⟩
  let hfd : FiniteDimensional ℝ V :=
    @FiniteDimensional.of_fact_finrank_eq_succ ℝ V _ _ _ N hdimFact
  have hn0 : n ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn
    norm_num at hn
  let E₀ : OrthonormalBasis (Fin N) ℝ (ℝ ∙ n)ᗮ :=
    @OrthonormalBasis.fromOrthogonalSpanSingleton ℝ _ V _ _ N hdimFact n hn0
  let v : Unit ⊕ Fin N → V := Sum.elim (fun _ => n) (fun i => (E₀ i : V))
  have hv : Orthonormal ℝ v := by
    constructor
    · intro i
      cases i with
      | inl u =>
          simpa only [v, Sum.elim_inl] using hn
      | inr i =>
          change ‖E₀ i‖ = 1
          exact E₀.orthonormal.1 i
    · intro i j hij
      cases i with
      | inl u =>
          cases j with
          | inl u' => exact (hij (by simp)).elim
          | inr j =>
              have hj : (E₀ j : V) ∈ (ℝ ∙ n)ᗮ := (E₀ j).property
              rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hj
              simpa [v] using hj
      | inr i =>
          cases j with
          | inl u =>
              have hi : (E₀ i : V) ∈ (ℝ ∙ n)ᗮ := (E₀ i).property
              rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hi
              simpa [v, real_inner_comm] using hi
          | inr j =>
              have hpair := E₀.orthonormal.2 (by simpa using hij)
              simpa [v] using hpair
  have hcard : Module.finrank ℝ V = Fintype.card (Unit ⊕ Fin N) := by
    calc
      _ = N + 1 := hdim
      _ = Fintype.card (Unit ⊕ Fin N) := by simp; omega
  obtain ⟨F, hF⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard
    (hv.comp Subtype.val Subtype.val_injective)
  have hFv : (F : Unit ⊕ Fin N → V) = v := by
    funext i
    exact hF i (Set.mem_univ i)
  have hdet : b.toBasis.det v = 1 ∨ b.toBasis.det v = -1 := by
    rw [← hFv]
    exact OrthonormalBasis.det_to_matrix_orthonormalBasis_real b F
  rcases hdet with hdet | hdet
  · exact ⟨E₀, by simpa [v] using hdet⟩
  · have hNpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one hN
    let i₀ : Fin N := ⟨0, hNpos⟩
    let j₀ : Unit ⊕ Fin N := Sum.inr i₀
    let uNeg : ℝˣ := Units.mk0 (-1) (by norm_num)
    have huNeg : uNeg = (-1 : ℝˣ) := by
      ext
      simp [uNeg]
    let wTail : Fin N → ℝˣ := fun i => if i = i₀ then uNeg else 1
    let wFull : Unit ⊕ Fin N → ℝˣ :=
      Function.update (fun _ : Unit ⊕ Fin N => (1 : ℝˣ)) j₀ uNeg
    have hTailOrtho : Orthonormal ℝ (E₀.toBasis.unitsSMul wTail) := by
      apply E₀.orthonormal.orthonormal_of_forall_eq_or_eq_neg
      intro i
      rw [Module.Basis.unitsSMul_apply]
      by_cases hi : i = i₀
      · subst i
        simp [wTail, uNeg]
      · simp [wTail, hi]
    let E₁ : OrthonormalBasis (Fin N) ℝ (ℝ ∙ n)ᗮ :=
      (E₀.toBasis.unitsSMul wTail).toOrthonormalBasis hTailOrtho
    let B₀ : Module.Basis (Unit ⊕ Fin N) ℝ V := F.toBasis
    let B₁ : Module.Basis (Unit ⊕ Fin N) ℝ V := B₀.unitsSMul wFull
    let L : V ≃ₗ[ℝ] V := B₀.equiv B₁ (Equiv.refl _)
    have hprod : ∏ k : Unit ⊕ Fin N, wFull k = -1 := by
      rw [Finset.prod_update_of_mem (Finset.mem_univ j₀)]
      simp [huNeg]
    have hprodReal : ∏ k : Unit ⊕ Fin N, (wFull k : ℝ) = -1 := by
      simpa using congrArg (fun u : ℝˣ => (u : ℝ)) hprod
    have hwHead : wFull (Sum.inl ()) = 1 := by simp [wFull, j₀]
    have hwTail : ∀ i, wFull (Sum.inr i) = wTail i := by
      intro i
      by_cases hi : i = i₀
      · subst i
        simp [wFull, wTail, j₀]
      · simp [wFull, wTail, j₀, hi]
    have hdetL : LinearMap.det (L : V →ₗ[ℝ] V) = -1 := by
      rw [show (L : V →ₗ[ℝ] V) =
        (B₀.equiv B₁ (Equiv.refl _)).toLinearMap by rfl]
      rw [Module.Basis.det_basis B₁ B₀, Module.Basis.det_unitsSMul_self]
      exact hprodReal
    have hL : ∀ k, (L : V →ₗ[ℝ] V) (v k) = wFull k • v k := by
      intro k
      rw [← hFv]
      change (B₀.equiv B₁ (Equiv.refl _)) (B₀ k) = wFull k • B₀ k
      rw [Module.Basis.equiv_apply, Module.Basis.unitsSMul_apply]
      rfl
    have hE1 : ∀ i, (E₁ i : V) = (wTail i : ℝ) • (E₀ i : V) := by
      intro i
      change (((E₀.toBasis.unitsSMul wTail).toOrthonormalBasis hTailOrtho) i : V) = _
      rw [Module.Basis.coe_toOrthonormalBasis, Module.Basis.unitsSMul_apply]
      rfl
    have hframe : (L : V →ₗ[ℝ] V) ∘ v =
        Sum.elim (fun _ => n) (fun i => (E₁ i : V)) := by
      funext k
      cases k with
      | inl u =>
          simp only [Function.comp_apply, Function.comp_apply, Sum.elim_inl]
          rw [hL, hwHead]
          simp [v]
      | inr i =>
          simp only [Function.comp_apply, Function.comp_apply, Sum.elim_inr]
          rw [hL, hwTail i, hE1 i]
          change (wTail i : ℝ) • (E₀ i : V) = (wTail i : ℝ) • (E₀ i : V)
          rfl
    have hnewdet : b.toBasis.det
        (Sum.elim (fun _ => n) (fun i => (E₁ i : V))) = 1 := by
      rw [← hframe, Module.Basis.det_comp, hdetL, hdet]
      ring
    exact ⟨E₁, hnewdet⟩


/-- Local convex Gibbs regularity used by Section (sh:subsec:flat-power). -/
theorem powerChartLocalGibbsRegularity {n : ℕ}
    (U : EuclideanSpace ℝ (Fin n) → ℝ) (W : Set (EuclideanSpace ℝ (Fin n)))
    (hW : IsOpen W) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∈ W)
    (hconv : ConvexOn ℝ W U) (hUzero : U 0 = 0)
    (ρmax : ℝ)
    (hcompact : IsCompact (closure {y | y ∈ W ∧ U y < ρmax}))
    (hclosure : closure {y | y ∈ W ∧ U y < ρmax} ⊆ W) :
    LocallyLipschitzOn W U ∧
      ∀ ρ ε, 0 < ρ → ρ < ρmax → 0 < ε →
        IntegrableOn (fun y => Real.exp (-U y / ε)) {y | y ∈ W ∧ U y < ρ} volume ∧
          let Zloc : ℝ := (2 * Real.pi * ε) ^ (((n : ℝ)) / 2) *
            ∫ y in {y | y ∈ W ∧ U y < ρ}, Real.exp (-U y / ε)
          0 < Zloc := by
  have hcont : ContinuousOn U W := hconv.continuousOn hW
  constructor
  · exact hconv.locallyLipschitzOn hW
  · intro ρ ε hρ hρltMax hε
    let A : Set (EuclideanSpace ℝ (Fin n)) := {y | y ∈ W ∧ U y < ρ}
    let K : Set (EuclideanSpace ℝ (Fin n)) := closure {y | y ∈ W ∧ U y < ρmax}
    have hAopen : IsOpen A := by
      change IsOpen (W ∩ U ⁻¹' Set.Iio ρ)
      exact (hcont.isOpen_inter_preimage hW isOpen_Iio)
    have hAcompact : A ⊆ K := by
      intro y hy
      apply subset_closure
      exact ⟨hy.1, lt_trans hy.2 hρltMax⟩
    have hKsub : K ⊆ W := hclosure
    have hKcont : ContinuousOn U K := hcont.mono hKsub
    have hIntegrandCont : ContinuousOn (fun y => Real.exp (-U y / ε)) K := by
      exact Real.continuous_exp.comp_continuousOn (hKcont.neg.div_const ε)
    have hKint : IntegrableOn (fun y => Real.exp (-U y / ε)) K volume :=
      ContinuousOn.integrableOn_compact hcompact hIntegrandCont
    have hAint : IntegrableOn (fun y => Real.exp (-U y / ε)) A volume :=
      hKint.mono_set hAcompact
    have hAnon : A.Nonempty := by
      refine ⟨0, ?_⟩
      exact ⟨hzero, by simpa [A, hUzero] using hρ⟩
    have hAmeasure : 0 < volume A := hAopen.measure_pos volume hAnon
    have hnonneg : 0 ≤ᵐ[volume.restrict A] (fun y => Real.exp (-U y / ε)) :=
      Filter.Eventually.of_forall (fun y => (Real.exp_pos _).le)
    have hsupport : Function.support (fun y => Real.exp (-U y / ε)) = Set.univ := by
      ext y
      simp [Real.exp_ne_zero]
    have hintpos : 0 < ∫ y in A, Real.exp (-U y / ε) ∂volume := by
      rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnonneg hAint]
      simpa [hsupport] using hAmeasure
    have hbase : 0 < 2 * Real.pi * ε := by positivity
    have hexp : 0 ≤ ((n : ℝ)) / 2 := by positivity
    have hpow : 0 < (2 * Real.pi * ε) ^ (((n : ℝ)) / 2) :=
      Real.rpow_pos_of_pos hbase _
    constructor
    · exact hAint
    · change 0 < (2 * Real.pi * ε) ^ (((n : ℝ)) / 2) *
        ∫ y in A, Real.exp (-U y / ε)
      exact mul_pos hpow hintpos


private theorem powerDir_norm {d : ℕ}
    (Ψ : GKEK.Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1)) :
    ‖GKEK.psDir Ψ‖ = 1 := by
  dsimp [GKEK.psDir]
  rw [Ψ.linearIsometryEquiv.symm.norm_map]
  simp

private theorem powerLengthFacts (γ : ℝ) :
    0 < GKEK.psL γ ∧ GKEK.psL γ ^ 2 = 1 + γ ^ 2 := by
  constructor
  · exact Real.sqrt_pos.2 (by positivity)
  · rw [GKEK.psL, Real.sq_sqrt (by positivity)]

private theorem powerNormal_norm {d : ℕ} (γ : ℝ)
    (Ψ : GKEK.Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1)) :
    ‖GKEK.psNormal γ (GKEK.psDir Ψ)‖ = 1 := by
  have he := powerDir_norm Ψ
  have hL := powerLengthFacts γ
  have hmk : ‖GKEK.Phase.mk (γ • GKEK.psDir Ψ) (GKEK.psDir Ψ)‖ ^ 2 =
      GKEK.psL γ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
    simp only [GKEK.Phase.mk, WithLp.ofLp_toLp]
    simp only [real_inner_self_eq_norm_sq]
    simp only [norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs]
    rw [hL.2]
    ring
  have hmkNorm : ‖GKEK.Phase.mk (γ • GKEK.psDir Ψ)
      (GKEK.psDir Ψ)‖ = GKEK.psL γ := by
    have hnonneg := norm_nonneg (GKEK.Phase.mk (γ • GKEK.psDir Ψ)
      (GKEK.psDir Ψ))
    nlinarith
  rw [GKEK.psNormal, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hL.1, hmkNorm]
  exact inv_mul_cancel₀ hL.1.ne'

private theorem powerTransverse_norm {d : ℕ} (γ : ℝ)
    (Ψ : GKEK.Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1)) :
    ‖GKEK.psTransverse γ (GKEK.psDir Ψ)‖ = 1 := by
  have he := powerDir_norm Ψ
  have hL := powerLengthFacts γ
  have hmk : ‖GKEK.Phase.mk (-GKEK.psDir Ψ) (γ • GKEK.psDir Ψ)‖ ^ 2 =
      GKEK.psL γ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
    simp only [GKEK.Phase.mk, WithLp.ofLp_toLp]
    simp only [real_inner_self_eq_norm_sq]
    simp only [norm_smul, norm_neg, Real.norm_eq_abs, he, mul_one, sq_abs]
    rw [hL.2]
    ring
  have hmkNorm : ‖GKEK.Phase.mk (-GKEK.psDir Ψ)
      (γ • GKEK.psDir Ψ)‖ = GKEK.psL γ := by
    have hnonneg := norm_nonneg (GKEK.Phase.mk (-GKEK.psDir Ψ)
      (γ • GKEK.psDir Ψ))
    nlinarith
  rw [GKEK.psTransverse, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hL.1, hmkNorm]
  exact inv_mul_cancel₀ hL.1.ne'

private theorem powerNormal_transverse_orthogonal {d : ℕ} (γ : ℝ)
    (Ψ : GKEK.Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1)) :
    inner ℝ (GKEK.psNormal γ (GKEK.psDir Ψ))
      (GKEK.psTransverse γ (GKEK.psDir Ψ)) = 0 := by
  have he := powerDir_norm Ψ
  simp [GKEK.psNormal, GKEK.psTransverse, GKEK.Phase.mk,
    WithLp.prod_inner_apply, he, inner_smul_left, inner_smul_right, inner_neg_right]

private theorem powerNormal_momentum_ne_zero {d : ℕ} (γ : ℝ)
    (Ψ : GKEK.Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1)) :
    (GKEK.psNormal γ (GKEK.psDir Ψ)).p ≠ 0 := by
  have hdir := powerDir_norm Ψ
  have hL := powerLengthFacts γ
  have hdir0 : GKEK.psDir Ψ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hdir
    norm_num at hdir
  rw [GKEK.psNormal, GKEK.Phase.p, GKEK.Phase.mk, WithLp.ofLp_toLp]
  exact smul_ne_zero (inv_ne_zero hL.1.ne') hdir0


/-- The zero-dimensional transverse Gibbs mass used by Section (sh:subsec:flat-power) when `d = 1`.
-/
theorem powerChartZeroDimensionalTransverseMass
    (U : EuclideanSpace ℝ (Fin 0) → ℝ) (ρ ε : ℝ)
    (hρ : 0 < ρ) (hε : 0 < ε) (hUzero : U 0 = 0) :
    GKEK.psZtr (d := 1) U ρ ε = 1 := by
  have hset : {y : EuclideanSpace ℝ (Fin 0) | U y < ρ} = Set.univ := by
    ext y
    constructor
    · intro _
      simp
    · intro _
      have hy : y = 0 := Subsingleton.elim _ _
      subst y
      simpa [hUzero] using hρ
  rw [GKEK.psZtr, hset, volume_euclideanSpace_eq_dirac (Fin 0)]
  have hratio (y : EuclideanSpace ℝ (Fin 0)) : -U y / ε = 0 := by
    apply (div_eq_iff hε.ne').2
    rw [Subsingleton.elim y 0, hUzero, neg_zero, zero_mul]
  simp [hratio, Real.rpow_zero]

private noncomputable def orientedFrameEmbedding {d : ℕ}
    (n : GKEK.Phase d)
    (E : OrthonormalBasis (Fin (2 * d - 1)) ℝ (ℝ ∙ n)ᗮ) :
    EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d :=
  (Submodule.subtypeₗᵢ (ℝ ∙ n)ᗮ).comp E.repr.symm.toLinearIsometry

private theorem orientedFrameEmbedding_orthogonal {d : ℕ}
    (n : GKEK.Phase d)
    (E : OrthonormalBasis (Fin (2 * d - 1)) ℝ (ℝ ∙ n)ᗮ) :
    ∀ y, inner ℝ n (orientedFrameEmbedding n E y) = 0 := by
  intro y
  have hy := (E.repr.symm y).property
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hy
  simpa [orientedFrameEmbedding] using hy

private theorem powerScalarBasisOrthonormal :
    Orthonormal ℝ (Module.Basis.singleton Unit ℝ) := by
  constructor
  · intro i
    simp
  · intro i j hij
    exact False.elim (hij (Subsingleton.elim i j))

private noncomputable def powerScalarBasis : OrthonormalBasis Unit ℝ ℝ :=
  (Module.Basis.singleton Unit ℝ).toOrthonormalBasis powerScalarBasisOrthonormal

private theorem powerScalarBasis_apply (i : Unit) : powerScalarBasis i = 1 := by
  rw [show (powerScalarBasis : Unit → ℝ) =
      (Module.Basis.singleton Unit ℝ : Unit → ℝ) by
        exact Module.Basis.coe_toOrthonormalBasis _ _]
  simp [Module.Basis.singleton]

private noncomputable def powerPhaseOrthonormalBasis (d : ℕ) :
    OrthonormalBasis (Fin (2 * d)) ℝ (GKEK.Phase d) :=
  ((EuclideanSpace.basisFun (Fin d) ℝ).prod
    (EuclideanSpace.basisFun (Fin d) ℝ)).reindex
      (GKEK.Internal.Assembly.ekPhaseCoordinateIndexEquiv d)

private theorem powerPhaseOrthonormalBasis_toBasis (d : ℕ) :
    (powerPhaseOrthonormalBasis d).toBasis =
      GKEK.Internal.Assembly.ekPhaseCoordinateBasis d := by
  classical
  ext i
  cases hidx : (GKEK.Internal.Assembly.ekPhaseCoordinateIndexEquiv d).symm i <;>
    simp [powerPhaseOrthonormalBasis, GKEK.Internal.Assembly.ekPhaseCoordinateBasis, hidx]

private noncomputable def powerChartOrthonormalBasis (d : ℕ) (hd0 : 0 < d) :
    OrthonormalBasis (Fin (2 * d)) ℝ (GKEK.Chart (2 * d - 1)) := by
  exact (powerScalarBasis.prod (EuclideanSpace.basisFun (Fin (2 * d - 1)) ℝ)).reindex
    (GKEK.Internal.Assembly.ekChartCoordinateIndexEquiv d hd0)

private theorem powerChartOrthonormalBasis_toBasis (d : ℕ) (hd0 : 0 < d) :
    (powerChartOrthonormalBasis d hd0).toBasis =
      GKEK.Internal.Assembly.ekChartCoordinateBasis d hd0 := by
  classical
  ext i
  cases hidx : (GKEK.Internal.Assembly.ekChartCoordinateIndexEquiv d hd0).symm i with
  | inl j =>
      simp [powerChartOrthonormalBasis, GKEK.Internal.Assembly.ekChartCoordinateBasis,
        hidx, powerScalarBasis_apply]
  | inr j =>
      simp [powerChartOrthonormalBasis, GKEK.Internal.Assembly.ekChartCoordinateBasis, hidx]

private theorem powerFrameDeterminant_eq_basisDet {d : ℕ} (hd0 : 0 < d)
    (n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d) :
    GKEK.Internal.Assembly.ekFrameDeterminant hd0 n E =
      (powerPhaseOrthonormalBasis d).toBasis.det
        (fun i => GKEK.Internal.Assembly.ekFrameMap n E
          ((powerChartOrthonormalBasis d hd0).toBasis i)) := by
  unfold GKEK.Internal.Assembly.ekFrameDeterminant
  rw [Module.Basis.det_apply]
  rw [powerPhaseOrthonormalBasis_toBasis, powerChartOrthonormalBasis_toBasis]
  congr 1
  ext i j
  simp [Module.Basis.toMatrix, LinearMap.toMatrix_apply]

private theorem powerFrameDeterminant_reindex {d : ℕ} (hd0 : 0 < d)
    (n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d) :
    GKEK.Internal.Assembly.ekFrameDeterminant hd0 n E =
      ((GKEK.Internal.Assembly.ekPhaseCoordinateBasis d).reindex
        (GKEK.Internal.Assembly.ekChartCoordinateIndexEquiv d hd0).symm).det
        (fun i => GKEK.Internal.Assembly.ekFrameMap n E
          (((GKEK.Internal.Assembly.ekChartCoordinateBasis d hd0).reindex
            (GKEK.Internal.Assembly.ekChartCoordinateIndexEquiv d hd0).symm) i)) := by
  let e := GKEK.Internal.Assembly.ekChartCoordinateIndexEquiv d hd0
  let Bc := GKEK.Internal.Assembly.ekChartCoordinateBasis d hd0
  let Bp := GKEK.Internal.Assembly.ekPhaseCoordinateBasis d
  let f := GKEK.Internal.Assembly.ekFrameMap n E
  change Matrix.det (LinearMap.toMatrix Bc Bp f) =
    (Bp.reindex e.symm).det (fun i => f ((Bc.reindex e.symm) i))
  rw [Module.Basis.det_apply]
  have hmat : LinearMap.toMatrix (Bc.reindex e.symm) (Bp.reindex e.symm) f =
      (LinearMap.toMatrix Bc Bp f).reindex e.symm e.symm := by
    ext i j
    simp [LinearMap.toMatrix_apply, Module.Basis.repr_reindex]
  have hmat' : LinearMap.toMatrix (Bc.reindex e.symm) (Bp.reindex e.symm) f =
      (Bp.reindex e.symm).toMatrix (fun i => f ((Bc.reindex e.symm) i)) := by
    ext i j
    simp [LinearMap.toMatrix_apply, Module.Basis.toMatrix]
  calc
    Matrix.det (LinearMap.toMatrix Bc Bp f) =
        Matrix.det ((Matrix.reindex e.symm e.symm) (LinearMap.toMatrix Bc Bp f)) :=
          (Matrix.det_reindex_self e.symm (LinearMap.toMatrix Bc Bp f)).symm
    _ = Matrix.det (LinearMap.toMatrix (Bc.reindex e.symm) (Bp.reindex e.symm) f) := by
      rw [← hmat]
    _ = Matrix.det ((Bp.reindex e.symm).toMatrix
        (fun i => f ((Bc.reindex e.symm) i)) ) := congrArg Matrix.det hmat'

private noncomputable def powerChartProductBasis (d : ℕ) :
    OrthonormalBasis (Unit ⊕ Fin (2 * d - 1)) ℝ
      (GKEK.Chart (2 * d - 1)) :=
  powerScalarBasis.prod (EuclideanSpace.basisFun (Fin (2 * d - 1)) ℝ)

private noncomputable def powerPhaseSumBasis (d : ℕ) (hd0 : 0 < d) :
    OrthonormalBasis (Unit ⊕ Fin (2 * d - 1)) ℝ (GKEK.Phase d) :=
  (powerPhaseOrthonormalBasis d).reindex
    (GKEK.Internal.Assembly.ekChartCoordinateIndexEquiv d hd0).symm

private theorem powerFrameDeterminant_orientedComplement {d : ℕ} (hd0 : 0 < d)
    (n : GKEK.Phase d) (hn : ‖n‖ = 1) :
    ∃ E : OrthonormalBasis (Fin (2 * d - 1)) ℝ (ℝ ∙ n)ᗮ,
      GKEK.Internal.Assembly.ekFrameDeterminant hd0 n
        (orientedFrameEmbedding n E) = 1 := by
  let e := GKEK.Internal.Assembly.ekChartCoordinateIndexEquiv d hd0
  let Bc := GKEK.Internal.Assembly.ekChartCoordinateBasis d hd0
  let Bp := GKEK.Internal.Assembly.ekPhaseCoordinateBasis d
  let BcI := powerChartProductBasis d
  let BpI := powerPhaseSumBasis d hd0
  have hN : 1 ≤ 2 * d - 1 := by omega
  have hphase : BpI.toBasis = Bp.reindex e.symm := by
    change (powerPhaseSumBasis d hd0).toBasis =
      (GKEK.Internal.Assembly.ekPhaseCoordinateBasis d).reindex e.symm
    simp [powerPhaseSumBasis, powerPhaseOrthonormalBasis_toBasis, e]
  have hchart : BcI.toBasis = Bc.reindex e.symm := by
    change (powerChartProductBasis d).toBasis =
      (GKEK.Internal.Assembly.ekChartCoordinateBasis d hd0).reindex e.symm
    rw [← powerChartOrthonormalBasis_toBasis d hd0]
    simp only [powerChartOrthonormalBasis]
    ext i
    simp [e, powerChartProductBasis, OrthonormalBasis.prod_apply]
  obtain ⟨E₀, hdet⟩ := orientedComplementFrameSum hN BpI n hn
  let E := orientedFrameEmbedding n E₀
  have hcols : (fun i => GKEK.Internal.Assembly.ekFrameMap n E (BcI.toBasis i)) =
      Sum.elim (fun _ => n) (fun i => (E₀ i : GKEK.Phase d)) := by
    funext i
    cases i with
    | inl u =>
        simp [E, BcI, powerChartProductBasis, GKEK.Internal.Assembly.ekFrameMap,
          powerScalarBasis_apply]
    | inr i =>
        simp [E, BcI, powerChartProductBasis, GKEK.Internal.Assembly.ekFrameMap,
          orientedFrameEmbedding]
  refine ⟨E₀, ?_⟩
  calc
    GKEK.Internal.Assembly.ekFrameDeterminant hd0 n E =
        (Bp.reindex e.symm).det
          (fun i => GKEK.Internal.Assembly.ekFrameMap n E ((Bc.reindex e.symm) i)) := by
      exact powerFrameDeterminant_reindex hd0 n E
    _ = BpI.toBasis.det (Sum.elim (fun _ => n) (fun i => (E₀ i : GKEK.Phase d)) ) := by
      rw [← hphase, ← hchart]
      congr 1
    _ = 1 := hdet

private theorem powerNormal_momentum_norm_sq {d : ℕ} (γ : ℝ)
    (Ψ : GKEK.Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1)) :
    ‖(GKEK.psNormal γ (GKEK.psDir Ψ)).p‖ ^ 2 = 1 / (1 + γ ^ 2) := by
  have hL := powerLengthFacts γ
  have hdir := powerDir_norm Ψ
  change ‖(GKEK.psL γ)⁻¹ • GKEK.psDir Ψ‖ ^ 2 = _
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hL.1, hdir]
  field_simp
  rw [hL.2]
  exact div_self (by positivity)

/-- The oriented frozen chart frame for Section (sh:subsec:flat-power), including both prescribed
determinant identities. -/
theorem powerChartFrameData {d : ℕ} (hd0 : 0 < d) (γ : ℝ) (hγ : 0 < γ)
    (Ψ : GKEK.Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1)) :
    ∃ E P, GKEK.DiffChart γ (GKEK.psNormal γ (GKEK.psDir Ψ)) E P
        (γ / (1 + γ ^ 2)) ∧
      GKEK.Internal.Assembly.ekFrameDeterminant hd0
        (GKEK.psNormal γ (GKEK.psDir Ψ)) E = 1 ∧
      GKEK.Internal.Assembly.ekChartDeterminant hd0 P = 1 := by
  let n := GKEK.psNormal γ (GKEK.psDir Ψ)
  have hn : ‖n‖ = 1 := powerNormal_norm γ Ψ
  have hnp : n.p ≠ 0 := powerNormal_momentum_ne_zero γ Ψ
  obtain ⟨E₀, hEorient⟩ := powerFrameDeterminant_orientedComplement hd0 n hn
  let E := orientedFrameEmbedding n E₀
  have hE : ∀ y, inner ℝ n (E y) = 0 := orientedFrameEmbedding_orthogonal n E₀
  let z : GKEK.Phase d := GKEK.Phase.mk (Ψ.symm 0) 0
  let data := GKEK.Internal.Assembly.ekChartDataFromFrame γ hγ z n hn hnp E hE hd0 hEorient
  let P := data.val.2.1
  have hdata := data.property
  have ha : γ * ‖n.p‖ ^ 2 = γ / (1 + γ ^ 2) := by
    rw [powerNormal_momentum_norm_sq γ Ψ]
    ring
  have hP : ∀ s y, P (WithLp.toLp 2 (s, y)) =
      s • ((γ / (1 + γ ^ 2))⁻¹ • GKEK.Mγ γ n) + E y := by
    intro s y
    change data.val.2.1 (WithLp.toLp 2 (s, y)) = _
    rw [hdata.2.1 s y, ha]
  have hident := GKEK.Internal.Assembly.ekChartIdentities hd0 γ 1 hγ z n E P
    (γ / (1 + γ ^ 2)) ((γ / (1 + γ ^ 2))⁻¹ • GKEK.Mγ γ n)
    hn hnp hE hEorient hP
    (by simpa [powerNormal_momentum_norm_sq γ Ψ] using ha.symm)
    rfl
  rcases hident with ⟨_, hchartdet, _, _, _, _, _, _⟩
  refine ⟨E, P, ?_, hEorient, hchartdet⟩
  refine ⟨hn, hnp, hE, ?_, ?_⟩
  · exact (ha).symm
  · simpa using hP

private theorem powerDirCoordinate {d : ℕ}
    (Ψ : GKEK.Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1)) (x : GKEK.Pos d) :
    inner ℝ (GKEK.psDir Ψ) x =
      (WithLp.ofLp (Ψ.linearIsometryEquiv x)).1 := by
  let e := Ψ.linearIsometryEquiv
  have haxis : e (GKEK.psDir Ψ) = WithLp.toLp 2 (1, 0) := by
    simp [e, GKEK.psDir]
  have hinner := e.inner_map_map (GKEK.psDir Ψ) x
  rw [haxis, WithLp.prod_inner_apply] at hinner
  simpa [WithLp.toLp_ofLp] using hinner.symm

/-- Transverse scalar coordinates of an orthogonal frame vector in Section (sh:subsec:flat-power).
-/
theorem powerChartTransverseCoordinates {d : ℕ} (γ : ℝ)
    (Ψ : GKEK.Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1))
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (hE : ∀ y, inner ℝ (GKEK.psNormal γ (GKEK.psDir Ψ)) (E y) = 0) :
    ∀ y, (WithLp.ofLp (Ψ.linearIsometryEquiv (E y).q)).1 =
        -inner ℝ (E y) (GKEK.psTransverse γ (GKEK.psDir Ψ)) /
          GKEK.psL γ ∧
      (WithLp.ofLp (Ψ.linearIsometryEquiv (E y).p)).1 =
        γ * inner ℝ (E y) (GKEK.psTransverse γ (GKEK.psDir Ψ)) /
          GKEK.psL γ := by
  intro y
  let L := GKEK.psL γ
  let q := (WithLp.ofLp (Ψ.linearIsometryEquiv (WithLp.fst (E y)))).1
  let p := (WithLp.ofLp (Ψ.linearIsometryEquiv (WithLp.snd (E y)))).1
  let t := inner ℝ (E y) (GKEK.psTransverse γ (GKEK.psDir Ψ))
  have hL := powerLengthFacts γ
  have horth : γ * q + p = 0 := by
    have hformula :
        inner ℝ (GKEK.psNormal γ (GKEK.psDir Ψ)) (E y) =
          (γ * q + p) / GKEK.psL γ := by
      simp only [GKEK.psNormal, GKEK.psL, GKEK.Phase.mk,
        WithLp.prod_inner_apply, inner_smul_left, q, p, powerDirCoordinate]
      change (GKEK.psL γ)⁻¹ * (γ * q + p) = (γ * q + p) / GKEK.psL γ
      ring
    have hL0 : GKEK.psL γ ≠ 0 := hL.1.ne'
    have h := hE y
    rw [hformula] at h
    field_simp [hL0] at h
    simpa using h
  have ht : L * t = -q + γ * p := by
    have ht' : t = (-q + γ * p) / GKEK.psL γ := by
      simp [t, GKEK.psTransverse, GKEK.psL, GKEK.Phase.mk,
        WithLp.prod_inner_apply, inner_smul_right, inner_neg_right,
        real_inner_comm, q, p, powerDirCoordinate]
      simp only [WithLp.fst, WithLp.snd]
      ring_nf
    dsimp [L]
    rw [ht']
    field_simp [hL.1.ne']
  have hq : q = -t / L := by
    have hLsq : L ^ 2 = 1 + γ ^ 2 := by simpa [L] using hL.2
    have hqL : q * L = -t := by
      have hsum : L * t = -(1 + γ ^ 2) * q := by
        linear_combination ht + γ * horth
      have hfact : L * (t + L * q) = 0 := by
        linear_combination hsum + q * hLsq
      have hsum0 : t + L * q = 0 := (mul_eq_zero.mp hfact).resolve_left (by
        have hLpos : 0 < L := by simpa [L] using hL.1
        positivity)
      linear_combination hsum0
    have hLpos : 0 < L := by simpa [L] using hL.1
    have hL0 : L ≠ 0 := hLpos.ne'
    apply (eq_div_iff hL0).2
    nlinarith [hqL]
  have hp : p = γ * t / L := by
    rw [hq] at horth
    have hLpos : 0 < L := by simpa [L] using hL.1
    have hL0 : L ≠ 0 := hLpos.ne'
    apply (eq_div_iff hL0).2
    field_simp [hL0] at horth
    linarith
  change q = -t / GKEK.psL γ ∧ p = γ * t / GKEK.psL γ
  constructor
  · simpa [L] using hq
  · simpa [L] using hp

private noncomputable def powerChartCoordinateMap {d : ℕ}
    (Ψ : GKEK.Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1))
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (v : GKEK.Phase d) :
    EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗ[ℝ]
      WithLp 2 (ℝ × WithLp 2
        (EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1)))) := by
  let unphase : GKEK.Phase d →ₗ[ℝ] GKEK.Pos d × GKEK.Pos d :=
    (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).toLinearMap
  let q : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗ[ℝ] GKEK.Pos d :=
    (LinearMap.fst ℝ _ _).comp (unphase.comp E.toLinearMap)
  let p : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗ[ℝ] GKEK.Pos d :=
    (LinearMap.snd ℝ _ _).comp (unphase.comp E.toLinearMap)
  let chartEquiv := Ψ.linearIsometryEquiv.toLinearEquiv.toLinearMap
  let unchart : GKEK.Chart (d - 1) →ₗ[ℝ]
      ℝ × EuclideanSpace ℝ (Fin (d - 1)) :=
    (WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin (d - 1)))).toLinearMap
  let qtail : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (d - 1)) :=
    (LinearMap.snd ℝ _ _).comp (unchart.comp (chartEquiv.comp q))
  let ptail : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (d - 1)) :=
    (LinearMap.snd ℝ _ _).comp (unchart.comp (chartEquiv.comp p))
  let tmap : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗ[ℝ] ℝ :=
    ((innerSL ℝ v).toLinearMap.comp E.toLinearMap)
  let tailpack : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1))) :=
    (WithLp.linearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1)))).symm.toLinearMap.comp
        (LinearMap.prod qtail ptail)
  let V := EuclideanSpace ℝ (Fin (d - 1))
  let pack := (WithLp.linearEquiv 2 ℝ (ℝ × WithLp 2 (V × V))).symm
  exact pack.toLinearMap.comp (LinearMap.prod tmap tailpack)

private theorem powerChartCoordinateMap_apply {d : ℕ}
    (Ψ : GKEK.Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1))
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (v : GKEK.Phase d) (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
    powerChartCoordinateMap Ψ E v y = WithLp.toLp 2
        (inner ℝ v (E y), WithLp.toLp 2
          ((WithLp.ofLp (Ψ.linearIsometryEquiv (E y).q)).2,
            (WithLp.ofLp (Ψ.linearIsometryEquiv (E y).p)).2)) := by
  simp [powerChartCoordinateMap, GKEK.Phase.q, GKEK.Phase.p]

private theorem powerChartCoordinateEquiv {d : ℕ} (hd0 : 0 < d) (γ : ℝ)
    (Ψ : GKEK.Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1))
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (hE : ∀ y, inner ℝ (GKEK.psNormal γ (GKEK.psDir Ψ)) (E y) = 0) :
    ∃ Φ : EuclideanSpace ℝ (Fin (2 * d - 1)) ≃ₗᵢ[ℝ]
        WithLp 2 (ℝ × WithLp 2
          (EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1)))),
      ∀ y, Φ y = WithLp.toLp 2
        (inner ℝ (E y) (GKEK.psTransverse γ (GKEK.psDir Ψ)),
          WithLp.toLp 2
            ((WithLp.ofLp (Ψ.linearIsometryEquiv (E y).q)).2,
              (WithLp.ofLp (Ψ.linearIsometryEquiv (E y).p)).2)) := by
  let v := GKEK.psTransverse γ (GKEK.psDir Ψ)
  let f := powerChartCoordinateMap Ψ E v
  have hnorm (y : EuclideanSpace ℝ (Fin (2 * d - 1))) : ‖f y‖ = ‖y‖ := by
    let x := E y
    let qchart := Ψ.linearIsometryEquiv x.q
    let pchart := Ψ.linearIsometryEquiv x.p
    let q₁ := (WithLp.ofLp qchart).1
    let q' := (WithLp.ofLp qchart).2
    let p₁ := (WithLp.ofLp pchart).1
    let p' := (WithLp.ofLp pchart).2
    let t := inner ℝ x v
    have hcoord := powerChartTransverseCoordinates γ Ψ E hE y
    have hqcoord : q₁ = -t / GKEK.psL γ := by
      simpa [x, q₁, t, qchart, real_inner_comm] using hcoord.1
    have hpcoord : p₁ = γ * t / GKEK.psL γ := by
      simpa [x, p₁, t, pchart, real_inner_comm] using hcoord.2
    have hscalar : inner ℝ q₁ q₁ + inner ℝ p₁ p₁ = inner ℝ t t := by
      rw [hqcoord, hpcoord]
      simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      have hL := powerLengthFacts γ
      field_simp [hL.1.ne']
      rw [hL.2]
    have hq : inner ℝ x.q x.q = inner ℝ q₁ q₁ + inner ℝ q' q' := by
      calc
        inner ℝ x.q x.q = inner ℝ qchart qchart :=
          (Ψ.linearIsometryEquiv.inner_map_map x.q x.q).symm
        _ = inner ℝ q₁ q₁ + inner ℝ q' q' := by
          rw [WithLp.prod_inner_apply]
    have hp : inner ℝ x.p x.p = inner ℝ p₁ p₁ + inner ℝ p' p' := by
      calc
        inner ℝ x.p x.p = inner ℝ pchart pchart :=
          (Ψ.linearIsometryEquiv.inner_map_map x.p x.p).symm
        _ = inner ℝ p₁ p₁ + inner ℝ p' p' := by
          rw [WithLp.prod_inner_apply]
    have hphase : inner ℝ x x = inner ℝ x.q x.q + inner ℝ x.p x.p := by
      rw [WithLp.prod_inner_apply]
      simp only [GKEK.Phase.q, GKEK.Phase.p]
    have hout : inner ℝ (f y) (f y) = inner ℝ t t +
        inner ℝ q' q' + inner ℝ p' p' := by
      rw [powerChartCoordinateMap_apply]
      simp only [WithLp.prod_inner_apply]
      dsimp [x, qchart, pchart, t, q', p']
      simp only [real_inner_comm]
      ring
    have hsq : ‖f y‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      calc
        inner ℝ (f y) (f y) = inner ℝ t t + inner ℝ q' q' + inner ℝ p' p' := hout
        _ = (inner ℝ q₁ q₁ + inner ℝ q' q') +
            (inner ℝ p₁ p₁ + inner ℝ p' p') := by
          rw [← hscalar]
          ring
        _ = inner ℝ x.q x.q + inner ℝ x.p x.p := by
          rw [← hq, ← hp]
        _ = inner ℝ x x := hphase.symm
        _ = inner ℝ y y := E.inner_map_map y y
    have hn₁ := norm_nonneg (f y)
    have hn₂ := norm_nonneg y
    nlinarith
  let li : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ]
      WithLp 2 (ℝ × WithLp 2
        (EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1)))) :=
    { toLinearMap := f
      norm_map' := hnorm }
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * d - 1))) =
      Module.finrank ℝ (WithLp 2 (ℝ × WithLp 2
        (EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1))))) := by
    let V := EuclideanSpace ℝ (Fin (d - 1))
    have hinner : Module.finrank ℝ (WithLp 2 (V × V)) =
        Module.finrank ℝ (V × V) :=
      LinearEquiv.finrank_eq (WithLp.linearEquiv 2 ℝ (V × V))
    calc
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * d - 1))) = 2 * d - 1 := by simp
      _ = Module.finrank ℝ (ℝ × (V × V)) := by
        simp [V, Module.finrank_prod]
        omega
      _ = Module.finrank ℝ (ℝ × WithLp 2 (V × V)) := by
        calc
          _ = Module.finrank ℝ ℝ + Module.finrank ℝ (V × V) := by
            rw [Module.finrank_prod]
          _ = Module.finrank ℝ ℝ + Module.finrank ℝ (WithLp 2 (V × V)) := by
            rw [hinner.symm]
          _ = _ := by rw [Module.finrank_prod]
      _ = Module.finrank ℝ (WithLp 2 (ℝ × WithLp 2 (V × V))) :=
        (LinearEquiv.finrank_eq
          (WithLp.linearEquiv 2 ℝ (ℝ × WithLp 2 (V × V)))).symm
  have hker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr li.injective
  have hrange : f.range = ⊤ :=
    (LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank hdim).mp hker
  have hsurj : Function.Surjective f := LinearMap.range_eq_top.mp hrange
  refine ⟨LinearIsometryEquiv.ofSurjective li hsurj, ?_⟩
  intro y
  change f y = _
  rw [powerChartCoordinateMap_apply]
  simp [v, real_inner_comm]

private theorem powerChartLongitudinalColumn {d : ℕ} (γ : ℝ) (hγ : 0 < γ)
    (Ψ : GKEK.Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1)) :
    (γ / (1 + γ ^ 2))⁻¹ •
        GKEK.Mγ γ (GKEK.psNormal γ (GKEK.psDir Ψ)) =
      GKEK.Phase.mk ((GKEK.psL γ / γ) • GKEK.psDir Ψ) 0 := by
  let L := GKEK.psL γ
  let u := GKEK.psDir Ψ
  let n := GKEK.psNormal γ u
  have hL := powerLengthFacts γ
  have hnq : n.q = (γ / L) • u := by
    change (GKEK.psL γ)⁻¹ • (γ • u) = (γ / GKEK.psL γ) • u
    rw [smul_smul]
    apply congrArg (fun c : ℝ => c • u)
    field_simp [hL.1.ne']
  have hnp : n.p = (1 / L) • u := by
    change (GKEK.psL γ)⁻¹ • u = (1 / GKEK.psL γ) • u
    simp only [one_div]
  have hMq : (GKEK.Mγ γ n).q = (1 / L) • u := by
    simp [GKEK.Mγ, GKEK.Phase.q, GKEK.Phase.mk, hnp]
  have hMp : (GKEK.Mγ γ n).p = 0 := by
    change -n.q + γ • n.p = 0
    rw [hnq, hnp]
    simp only [smul_smul]
    rw [← neg_smul]
    rw [← add_smul]
    rw [show -(γ / L) + γ * (1 / L) = 0 by field_simp [hL.1.ne']; ring]
    simp
  have hcoef : (γ / (1 + γ ^ 2))⁻¹ * (1 / L) = L / γ := by
    have hγ0 : γ ≠ 0 := hγ.ne'
    have hL0 : L ≠ 0 := hL.1.ne'
    field_simp [hγ0, hL0]
    rw [show L ^ 2 = 1 + γ ^ 2 by simpa [L] using hL.2]
  apply WithLp.ofLp_injective
  apply Prod.ext
  · change _ • (GKEK.Mγ γ n).q = ((GKEK.psL γ / γ) • u)
    rw [hMq]
    simp only [smul_smul]
    apply congrArg (fun c : ℝ => c • u)
    exact hcoef
  · change _ • (GKEK.Mγ γ n).p = (0 : GKEK.Pos d)
    rw [hMp]
    simp

private theorem powerChartFullCoordinateParts {d : ℕ} (γ : ℝ) (hγ : 0 < γ)
    (Ψ : GKEK.Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1))
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (hE : ∀ y, inner ℝ (GKEK.psNormal γ (GKEK.psDir Ψ)) (E y) = 0)
    (hP : ∀ s y, P (WithLp.toLp 2 (s, y)) =
      s • ((γ / (1 + γ ^ 2))⁻¹ •
        GKEK.Mγ γ (GKEK.psNormal γ (GKEK.psDir Ψ))) + E y) :
    ∀ s y, let z : GKEK.Phase d := GKEK.Phase.mk (Ψ.symm 0) 0
      let t := inner ℝ (E y) (GKEK.psTransverse γ (GKEK.psDir Ψ))
      let q' := (WithLp.ofLp (Ψ.linearIsometryEquiv (E y).q)).2
      let p' := (WithLp.ofLp (Ψ.linearIsometryEquiv (E y).p)).2
      let qfull := WithLp.ofLp (Ψ.linearIsometryEquiv ((z + P (WithLp.toLp 2 (s, y))).q - Ψ.symm 0))
      let pfull := WithLp.ofLp (Ψ.linearIsometryEquiv (z + P (WithLp.toLp 2 (s, y))).p)
      qfull.1 = (GKEK.psL γ / γ) * s - t / GKEK.psL γ ∧
        qfull.2 = q' ∧ pfull.1 = γ * t / GKEK.psL γ ∧ pfull.2 = p' := by
  intro s y
  let u := GKEK.psDir Ψ
  let v := GKEK.psTransverse γ u
  let c := WithLp.toLp 2 (s, y)
  let z : GKEK.Phase d := GKEK.Phase.mk (Ψ.symm 0) 0
  let t := inner ℝ (E y) v
  let qchart := Ψ.linearIsometryEquiv (E y).q
  let pchart := Ψ.linearIsometryEquiv (E y).p
  let q₁ := (WithLp.ofLp qchart).1
  let q' := (WithLp.ofLp qchart).2
  let p₁ := (WithLp.ofLp pchart).1
  let p' := (WithLp.ofLp pchart).2
  let qfull := WithLp.ofLp (Ψ.linearIsometryEquiv ((z + P c).q - Ψ.symm 0))
  let pfull := WithLp.ofLp (Ψ.linearIsometryEquiv (z + P c).p)
  have hcolumn := powerChartLongitudinalColumn γ hγ Ψ
  have hPc : P c = s • GKEK.Phase.mk ((GKEK.psL γ / γ) • u) 0 + E y := by
    rw [hP s y, hcolumn]
  have hqshift : (z + P c).q - Ψ.symm 0 =
      s • ((GKEK.psL γ / γ) • u) + (E y).q := by
    simp [z, GKEK.Phase.q, GKEK.Phase.mk, hPc]
  have hpshift : (z + P c).p = (E y).p := by
    simp [z, GKEK.Phase.p, GKEK.Phase.mk, hPc]
  have haxis : Ψ.linearIsometryEquiv u = WithLp.toLp 2 (1, 0) := by
    simp [u, GKEK.psDir]
  have hqvector : Ψ.linearIsometryEquiv
        (s • ((GKEK.psL γ / γ) • u) + (E y).q) =
      WithLp.toLp 2 ((GKEK.psL γ / γ) * s + q₁, q') := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · simp only [map_add, map_smul, haxis, WithLp.ofLp_smul, WithLp.ofLp_add,
        smul_smul, Prod.smul_mk, Prod.fst_add, q₁, qchart]
      change s * (GKEK.psL γ / γ) * (1 : ℝ) +
        (WithLp.ofLp (Ψ.linearIsometryEquiv (E y).q)).1 =
        (GKEK.psL γ / γ) * s + (WithLp.ofLp (Ψ.linearIsometryEquiv (E y).q)).1
      ring
    · simp only [map_add, map_smul, haxis, WithLp.ofLp_smul, WithLp.ofLp_add,
        smul_smul, Prod.smul_mk, Prod.snd_add, q', qchart]
      change (s * (GKEK.psL γ / γ)) •
          (0 : EuclideanSpace ℝ (Fin (d - 1))) +
        (WithLp.ofLp (Ψ.linearIsometryEquiv (E y).q)).2 =
          (WithLp.ofLp (Ψ.linearIsometryEquiv (E y).q)).2
      simp
  have hpvector : Ψ.linearIsometryEquiv (E y).p = WithLp.toLp 2 (p₁, p') := by
    rw [WithLp.toLp_ofLp]
  have hcoord := powerChartTransverseCoordinates γ Ψ E hE y
  have hq₁ : q₁ = -t / GKEK.psL γ := by
    simpa [q₁, qchart, t, v, u, real_inner_comm] using hcoord.1
  have hp₁ : p₁ = γ * t / GKEK.psL γ := by
    simpa [p₁, pchart, t, v, u, real_inner_comm] using hcoord.2
  have hqfull : qfull = ((GKEK.psL γ / γ) * s + q₁, q') := by
    dsimp [qfull]
    rw [hqshift, hqvector]
  have hpfull : pfull = (p₁, p') := by
    dsimp [pfull]
    rw [hpshift, hpvector]
  dsimp only [z, c]
  dsimp [qfull, pfull] at hqfull hpfull
  rw [hqfull, hpfull]
  constructor
  · change (GKEK.psL γ / γ) * s + q₁ =
      (GKEK.psL γ / γ) * s - t / GKEK.psL γ
    rw [hq₁]
    ring
  · constructor
    · change q' = (WithLp.ofLp qchart).2
      rfl
    · constructor
      · change p₁ = γ * t / GKEK.psL γ
        exact hp₁
      · change p' = (WithLp.ofLp pchart).2
        rfl

set_option linter.flexible false in
private theorem powerChartFrameDeterminantOneFormula
    (n : GKEK.Phase 1)
    (E : EuclideanSpace ℝ (Fin 1) →ₗᵢ[ℝ] GKEK.Phase 1) :
    GKEK.Internal.Assembly.ekFrameDeterminant (by omega) n E =
      n.q 0 * (E (EuclideanSpace.basisFun (Fin 1) ℝ 0)).p 0 -
        (E (EuclideanSpace.basisFun (Fin 1) ℝ 0)).q 0 * n.p 0 := by
  classical
  let Bc := GKEK.Internal.Assembly.ekChartCoordinateBasis 1 (by omega)
  let Bp := GKEK.Internal.Assembly.ekPhaseCoordinateBasis 1
  let F := GKEK.Internal.Assembly.ekFrameMap n E
  let x := E (EuclideanSpace.basisFun (Fin 1) ℝ 0)
  have hmatrix : LinearMap.toMatrix Bc Bp F = !![n.q 0, x.q 0; n.p 0, x.p 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Bc, Bp, F, x, LinearMap.toMatrix_apply,
        GKEK.Internal.Assembly.ekChartCoordinateBasis,
        GKEK.Internal.Assembly.ekPhaseCoordinateBasis,
        GKEK.Internal.Assembly.ekChartCoordinateIndexEquiv,
        GKEK.Internal.Assembly.ekPhaseCoordinateIndexEquiv,
        GKEK.Internal.Assembly.ekFrameMap,
        finSumFinEquiv, Fin.addCases, Equiv.sumCongr, Fintype.equivFin,
        EuclideanSpace.basisFun_apply]
    all_goals
      first
      | change (WithLp.ofLp n).1 0 = (WithLp.ofLp n).1 0
        rfl
      | change (WithLp.ofLp n).2 0 = (WithLp.ofLp n).2 0
        rfl
      | change (WithLp.ofLp (E (EuclideanSpace.single 0 1))).1 0 =
            (WithLp.ofLp (E (EuclideanSpace.single 0 1))).1 0
        rfl
      | change (WithLp.ofLp (E (EuclideanSpace.single 0 1))).2 0 =
            (WithLp.ofLp (E (EuclideanSpace.single 0 1))).2 0
        rfl
  change Matrix.det (LinearMap.toMatrix Bc Bp F) = _
  rw [hmatrix, Matrix.det_fin_two]
  rfl

private theorem powerChartOneDimensionalVector (γ : ℝ) (_hγ : 0 < γ)
    (Ψ : GKEK.Pos 1 ≃ᵃⁱ[ℝ] GKEK.Chart 0)
    (E : EuclideanSpace ℝ (Fin 1) →ₗᵢ[ℝ] GKEK.Phase 1)
    (_hE : ∀ y, inner ℝ (GKEK.psNormal γ (GKEK.psDir Ψ)) (E y) = 0)
    (hframe : GKEK.Internal.Assembly.ekFrameDeterminant (by omega)
      (GKEK.psNormal γ (GKEK.psDir Ψ)) E = 1)
    (y : EuclideanSpace ℝ (Fin 1)) :
    E y = ((WithLp.ofLp y) ⟨0, by omega⟩) •
      GKEK.psTransverse γ (GKEK.psDir Ψ) := by
  let n := GKEK.psNormal γ (GKEK.psDir Ψ)
  let v := GKEK.psTransverse γ (GKEK.psDir Ψ)
  let e := EuclideanSpace.basisFun (Fin 1) ℝ 0
  have hrotq : v.q = -n.p := by
    simp [n, v, GKEK.psNormal, GKEK.psTransverse,
      GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]
  have hrotp : v.p = n.q := by
    simp [n, v, GKEK.psNormal, GKEK.psTransverse,
      GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]
  have hrotate (x : GKEK.Phase 1) :
      inner ℝ x v = n.q 0 * x.p 0 - x.q 0 * n.p 0 := by
    have hvq0 : v.q 0 = -n.p 0 := congrArg (fun q : GKEK.Pos 1 => q 0) hrotq
    have hvp0 : v.p 0 = n.q 0 := congrArg (fun p : GKEK.Pos 1 => p 0) hrotp
    calc
      inner ℝ x v = inner ℝ x.q v.q + inner ℝ x.p v.p := by
        change inner ℝ x.q v.q + inner ℝ x.p v.p = _
        rfl
      _ = x.q 0 * v.q 0 + x.p 0 * v.p 0 := by
        simp [PiLp.inner_apply]
        ring_nf
      _ = n.q 0 * x.p 0 - x.q 0 * n.p 0 := by
        rw [hvq0, hvp0]
        ring_nf
  have hEunit : ‖E e‖ = 1 := by
    have he : ‖e‖ = 1 := by simp [e]
    rw [E.norm_map, he]
  have hvunit : ‖v‖ = 1 := powerTransverse_norm γ Ψ
  have hEv : inner ℝ (E e) v = 1 := by
    have hdet := powerChartFrameDeterminantOneFormula n E
    rw [hframe] at hdet
    calc
      inner ℝ (E e) v = n.q 0 * (E e).p 0 - (E e).q 0 * n.p 0 := hrotate (E e)
      _ = 1 := by simpa [e] using hdet.symm
  have hEeq : E e = v := by
    have hcomm : inner ℝ v (E e) = inner ℝ (E e) v :=
      real_inner_comm (E e) v
    have hzero : inner ℝ (E e - v) (E e - v) = 0 := by
      calc
        inner ℝ (E e - v) (E e - v) =
            inner ℝ (E e) (E e) - inner ℝ (E e) v - inner ℝ v (E e) +
              inner ℝ v v := by
                simp only [inner_sub_left, inner_sub_right]
                ring_nf
        _ = 0 := by
          rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
            hEunit, hvunit, hcomm, hEv]
          norm_num
    have hsub : E e - v = 0 := inner_self_eq_zero.mp hzero
    exact sub_eq_zero.mp hsub
  let a := (WithLp.ofLp y) ⟨0, by omega⟩
  have hy : y = a • e := by
    apply WithLp.ofLp_injective
    apply funext
    intro i
    fin_cases i
    simp [a, e, EuclideanSpace.basisFun_apply]
  change E y = a • v
  calc
    E y = E (a • e) := by rw [hy]
    _ = a • E e := map_smul E _ _
    _ = a • v := by rw [hEeq]

private theorem powerChartHamiltonianIdentity {d : ℕ} (_hd0 : 0 < d)
    (γ : ℝ) (hγ : 0 < γ) (Λ m : ℝ)
    (Ψ : GKEK.Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1))
    (Uperp : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (hE : ∀ y, inner ℝ (GKEK.psNormal γ (GKEK.psDir Ψ)) (E y) = 0)
    (hP : ∀ s y, P (WithLp.toLp 2 (s, y)) =
      s • ((γ / (1 + γ ^ 2))⁻¹ •
        GKEK.Mγ γ (GKEK.psNormal γ (GKEK.psDir Ψ))) + E y) :
    let z : GKEK.Phase d := GKEK.Phase.mk (Ψ.symm 0) 0
    let g := (GKEK.psProfiles γ Λ m Ψ Uperp E).1
    let G := (GKEK.psProfiles γ Λ m Ψ Uperp E).2
    let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y =>
      Λ * (GKEK.psL γ / γ) ^ m * |s| ^ m -
        Λ * |(GKEK.psL γ / γ) * s -
          (1 / GKEK.psL γ) * inner ℝ (E y)
            (GKEK.psTransverse γ (GKEK.psDir Ψ))| ^ m
    ∀ (U : GKEK.Pos d → ℝ) (Hs : ℝ) (O : Set (GKEK.Pos d)),
      IsOpen O → Ψ.symm 0 ∈ O →
      EqOn U (fun q => Hs - Λ * |(WithLp.ofLp (Ψ q)).1| ^ m +
        Uperp (WithLp.ofLp (Ψ q)).2) O →
      ∀ s y, (z + P (WithLp.toLp 2 (s, y))).q ∈ O →
        GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) =
          Hs - g s + G y + R s y := by
  dsimp only
  intro U Hs O hO hz hU s y hqO
  let z : GKEK.Phase d := GKEK.Phase.mk (Ψ.symm 0) 0
  let x := z + P (WithLp.toLp 2 (s, y))
  let t := inner ℝ (E y) (GKEK.psTransverse γ (GKEK.psDir Ψ))
  let q' := (WithLp.ofLp (Ψ.linearIsometryEquiv (E y).q)).2
  let p' := (WithLp.ofLp (Ψ.linearIsometryEquiv (E y).p)).2
  let qfull := WithLp.ofLp (Ψ.linearIsometryEquiv (x.q - Ψ.symm 0))
  let pfull := WithLp.ofLp (Ψ.linearIsometryEquiv x.p)
  have hparts := powerChartFullCoordinateParts γ hγ Ψ E P hE hP s y
  rcases hparts with ⟨hqfirst, hqtail, hpfirst, hptail⟩
  have hzero : Ψ (Ψ.symm 0) = 0 := by simp
  have hΨq : Ψ x.q = Ψ.linearIsometryEquiv (x.q - Ψ.symm 0) := by
    have h := Ψ.map_vsub x.q (Ψ.symm 0)
    simpa [hzero] using h.symm
  have hUq : U x.q = Hs - Λ * |qfull.1| ^ m + Uperp qfull.2 := by
    have hqO' : x.q ∈ O := by simpa [x, z] using hqO
    have h := hU hqO'
    change U x.q = Hs - Λ * |(WithLp.ofLp (Ψ x.q)).1| ^ m +
      Uperp (WithLp.ofLp (Ψ x.q)).2 at h
    rw [hΨq] at h
    change U x.q = Hs - Λ * |qfull.1| ^ m + Uperp qfull.2
    exact h
  have hpnorm : ‖x.p‖ ^ 2 = pfull.1 ^ 2 + ‖pfull.2‖ ^ 2 := by
    calc
      ‖x.p‖ ^ 2 = ‖Ψ.linearIsometryEquiv x.p‖ ^ 2 := by
        rw [Ψ.linearIsometryEquiv.norm_map]
      _ = pfull.1 ^ 2 + ‖pfull.2‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp [pfull]
  change GKEK.ham U x = _
  rw [GKEK.ham, hUq, hpnorm]
  simp only [GKEK.psProfiles]
  rw [hqfirst, hqtail, hpfirst, hptail]
  ring_nf

/-- Unit, orthogonality, and nonvanishing facts for the normal and transverse vectors in Section
(sh:subsec:flat-power). -/
theorem powerChartNormalFacts {d : ℕ} (γ : ℝ)
    (Ψ : GKEK.Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1)) :
    ‖GKEK.psNormal γ (GKEK.psDir Ψ)‖ = 1 ∧
      ‖GKEK.psTransverse γ (GKEK.psDir Ψ)‖ = 1 ∧
      inner ℝ (GKEK.psNormal γ (GKEK.psDir Ψ))
        (GKEK.psTransverse γ (GKEK.psDir Ψ)) = 0 ∧
      (GKEK.psNormal γ (GKEK.psDir Ψ)).p ≠ 0 := by
  exact ⟨powerNormal_norm γ Ψ, powerTransverse_norm γ Ψ,
    powerNormal_transverse_orthogonal γ Ψ, powerNormal_momentum_ne_zero γ Ψ⟩

/-- Section (sh:subsec:flat-power): construct the oriented flat-power chart, its transverse
coordinates and profiles, local Gibbs regularity, and the local Hamiltonian identity. -/
theorem powerChart {d : ℕ}
    (hd0 : 0 < d)
    (γ : ℝ)
    (hγ : 0 < γ)
    (Λ m : ℝ)
    (hΛ : 0 < Λ)
    (hm : 2 < m)
    (Ψ : GKEK.Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1))
    (Uperp : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (hUzero : Uperp 0 = 0)
    (hsource : d = 1 ∨ ∃ W : Set (EuclideanSpace ℝ (Fin (d - 1))),
      IsOpen W ∧ Convex ℝ W ∧
      (0 : EuclideanSpace ℝ (Fin (d - 1))) ∈ W ∧
      ConvexOn ℝ W Uperp ∧
      (∀ y ∈ W, 0 ≤ Uperp y) ∧
      ∃ ρ > 0, IsCompact
        (closure {y | y ∈ W ∧ Uperp y < ρ}) ∧
        closure {y | y ∈ W ∧ Uperp y < ρ} ⊆ W) :
    ∃ E P,
      GKEK.DiffChart γ (GKEK.psNormal γ (GKEK.psDir Ψ)) E P
        (γ / (1 + γ ^ 2)) ∧
      GKEK.Internal.Assembly.ekFrameDeterminant hd0
        (GKEK.psNormal γ (GKEK.psDir Ψ)) E = 1 ∧
      GKEK.Internal.Assembly.ekChartDeterminant hd0 P = 1 ∧
      let z : GKEK.Phase d := GKEK.Phase.mk (Ψ.symm 0) 0;
      let g := (GKEK.psProfiles γ Λ m Ψ Uperp E).1;
      let G := (GKEK.psProfiles γ Λ m Ψ Uperp E).2;
      let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
        fun s y => Λ * (GKEK.psL γ / γ) ^ m * |s| ^ m - Λ *
          |(GKEK.psL γ / γ) * s -
            (1 / GKEK.psL γ) * inner ℝ (E y)
              (GKEK.psTransverse γ (GKEK.psDir Ψ))| ^ m;
      ∃ Φ : EuclideanSpace ℝ (Fin (2 * d - 1)) ≃ₗᵢ[ℝ]
        WithLp 2 (ℝ × WithLp 2
          (EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1)))),
      (∀ y, Φ y =
        WithLp.toLp 2
          (inner ℝ (E y) (GKEK.psTransverse γ (GKEK.psDir Ψ)),
            WithLp.toLp 2
              ((WithLp.ofLp (Ψ.linearIsometryEquiv (E y).q)).2,
                (WithLp.ofLp (Ψ.linearIsometryEquiv (E y).p)).2))) ∧
      (∀ s y,
        let t := inner ℝ (E y) (GKEK.psTransverse γ (GKEK.psDir Ψ));
        let q' := (WithLp.ofLp (Ψ.linearIsometryEquiv (E y).q)).2;
        let p' := (WithLp.ofLp (Ψ.linearIsometryEquiv (E y).p)).2;
        let qfull := WithLp.ofLp (Ψ.linearIsometryEquiv
          ((z + P (WithLp.toLp 2 (s, y))).q - Ψ.symm 0));
        let pfull := WithLp.ofLp (Ψ.linearIsometryEquiv
          (z + P (WithLp.toLp 2 (s, y))).p);
        qfull.1 = (GKEK.psL γ / γ) * s - t / GKEK.psL γ ∧
          qfull.2 = q' ∧
          pfull.1 = γ * t / GKEK.psL γ ∧
          pfull.2 = p' ∧
          (d = 1 → E y = ((WithLp.ofLp y) ⟨0, by omega⟩) •
            GKEK.psTransverse γ (GKEK.psDir Ψ))) ∧
      (d = 1 → ∀ ρ ε, 0 < ρ → 0 < ε → GKEK.psZtr Uperp ρ ε = 1) ∧
      (d = 1 ∨ ∀ W : Set (EuclideanSpace ℝ (Fin (d - 1))), ∀ ρmax,
        IsOpen W → Convex ℝ W →
        (0 : EuclideanSpace ℝ (Fin (d - 1))) ∈ W →
        ConvexOn ℝ W Uperp →
        (∀ y ∈ W, 0 ≤ Uperp y) →
        IsCompact (closure {y | y ∈ W ∧ Uperp y < ρmax}) →
        closure {y | y ∈ W ∧ Uperp y < ρmax} ⊆ W →
        LocallyLipschitzOn W Uperp ∧
        ∀ ρ ε, 0 < ρ → ρ < ρmax → 0 < ε →
        IntegrableOn (fun y => Real.exp (-Uperp y / ε))
          {y | y ∈ W ∧ Uperp y < ρ} volume ∧
        let Zloc : ℝ :=
          (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2) *
            ∫ y in {y | y ∈ W ∧ Uperp y < ρ}, Real.exp (-Uperp y / ε);
          0 < Zloc) ∧
      (∀ (U : GKEK.Pos d → ℝ) (Hs : ℝ) (O : Set (GKEK.Pos d)),
        IsOpen O →
        Ψ.symm 0 ∈ O →
        EqOn U
          (fun q => Hs - Λ * |(WithLp.ofLp (Ψ q)).1| ^ m +
            Uperp (WithLp.ofLp (Ψ q)).2)
          O →
        ∀ s y,
        (z + P (WithLp.toLp 2 (s, y))).q ∈ O →
        GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) = Hs - g s + G y + R s y) := by
  classical
  have _hΛused := hΛ
  have _hmUsed := hm
  obtain ⟨E, P, hchart, hframe, hdet⟩ := powerChartFrameData hd0 γ hγ Ψ
  have hchart' := hchart
  rcases hchart' with ⟨hn, hnp, hE, ha, hP⟩
  refine ⟨E, P, hchart, hframe, hdet, ?_⟩
  obtain ⟨Φ, hΦ⟩ := powerChartCoordinateEquiv hd0 γ Ψ E hE
  refine ⟨Φ, hΦ, ?_, ?_, ?_, ?_⟩
  · intro s y
    have hparts := powerChartFullCoordinateParts γ hγ Ψ E P hE hP s y
    rcases hparts with ⟨hq1, hq2, hp1, hp2⟩
    refine ⟨hq1, hq2, hp1, hp2, ?_⟩
    intro hd1
    subst d
    -- The oriented one dimensional complement is the transverse direction.
    exact powerChartOneDimensionalVector γ hγ Ψ E hE hframe y
  · intro hd1 ρ ε hρ hε
    subst d
    exact powerChartZeroDimensionalTransverseMass Uperp ρ ε hρ hε hUzero
  · right
    intro W ρmax hW hconv h0 hUconv hnonneg hcompact hclosure
    have hreg := powerChartLocalGibbsRegularity Uperp W hW h0 hUconv
      hUzero ρmax hcompact hclosure
    refine ⟨hreg.1, ?_⟩
    intro ρ ε hρ hρmax hε
    simpa only [Nat.cast_sub hd0, Nat.cast_one] using hreg.2 ρ ε hρ hρmax hε
  · intro U Hs O hO hz hU s y hqO
    -- The local potential and kinetic energy split in the adapted coordinates.
    exact powerChartHamiltonianIdentity hd0 γ hγ Λ m Ψ Uperp E P hE hP
      U Hs O hO hz hU s y hqO


end GKEK.Internal.Examples.Power
