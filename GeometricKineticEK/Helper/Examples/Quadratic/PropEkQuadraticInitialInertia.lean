/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.MorseIndexOne
public import GeometricKineticEK.Helper.Examples.Std.StdSylvesterInertia
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Initial inertia and determinant sign of the saddle Hessian
-/

@[expose] public section

namespace GKEK.Internal.Examples.Quadratic

open scoped Matrix

private noncomputable def ekInitialQuadraticForm {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) : QuadraticForm ℝ (GKEK.Pos d) :=
  (Matrix.toQuadraticForm' A).comp
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap

private theorem ekInitialQuadraticForm_equiv {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    (ekInitialQuadraticForm A).Equivalent (Matrix.toQuadraticForm' A) := by
  refine ⟨{ toLinearEquiv := WithLp.linearEquiv 2 ℝ (Fin d → ℝ), map_app' := ?_ }⟩
  intro x
  rfl

private theorem ekInitialMorseInertia {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℝ) (lam1 : ℝ) (e : GKEK.Pos d)
    (hA : GKEK.MorseIndexOne A lam1 e) :
    sigNeg (Matrix.toQuadraticForm' A) = 1 ∧
      sigPos (Matrix.toQuadraticForm' A) = d - 1 ∧
      Module.finrank ℝ (Matrix.toQuadraticForm' A).radical = 0 := by
  rcases hA with ⟨hSymm, hlam, he, heig, hperp⟩
  let Q := ekInitialQuadraticForm A
  let Vneg : Submodule ℝ (GKEK.Pos d) := ℝ ∙ e
  let Vpos : Submodule ℝ (GKEK.Pos d) := Vnegᗮ
  let eFun : Fin d → ℝ := WithLp.ofLp e
  have he0 : e ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at he
    norm_num at he
  have hDot : dotProduct eFun eFun = 1 := by
    have hInner : inner ℝ e e = dotProduct eFun eFun := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [eFun]
    rw [← hInner, inner_self_eq_norm_sq_to_K, he]
    norm_num
  have hQe : Q e = -lam1 := by
    change (Matrix.toQuadraticForm' A)
      ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)) e) = -lam1
    simp only [WithLp.linearEquiv_apply, Matrix.toQuadraticForm'_apply]
    change dotProduct (WithLp.ofLp e) (A *ᵥ WithLp.ofLp e) = -lam1
    rw [heig, dotProduct_smul, smul_eq_mul, hDot]
    ring
  have hQeq : Q.Equivalent (Matrix.toQuadraticForm' A) :=
    ekInitialQuadraticForm_equiv A
  have hPosRes : (Q.restrict Vpos).PosDef := by
    intro x hx
    rw [QuadraticMap.restrict_apply]
    have hxorth : inner ℝ (x : GKEK.Pos d) e = 0 :=
      (Submodule.mem_orthogonal_singleton_iff_inner_left).mp x.property
    have hxne : (x : GKEK.Pos d) ≠ 0 := by
      intro hx0
      exact hx (Subtype.ext hx0)
    change 0 < (Matrix.toQuadraticForm' A)
      ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)) (x : GKEK.Pos d))
    simp only [WithLp.linearEquiv_apply, Matrix.toQuadraticForm'_apply]
    change 0 < dotProduct (WithLp.ofLp (x : GKEK.Pos d))
      (A *ᵥ WithLp.ofLp (x : GKEK.Pos d))
    exact hperp x hxorth hxne
  have hNegRes : ((-Q).restrict Vneg).PosDef := by
    intro x hx
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.property
    have hcx : (x : GKEK.Pos d) = c • e := hc.symm
    have hcne : c ≠ 0 := by
      intro hc0
      apply hx
      apply Subtype.ext
      rw [hcx, hc0]
      simp
    rw [QuadraticMap.restrict_apply, hcx]
    change 0 < -Q (c • e)
    rw [QuadraticMap.map_smul, hQe]
    simp only [smul_eq_mul]
    nlinarith only [sq_pos_of_ne_zero hcne, hlam]
  have hDim : Module.finrank ℝ (GKEK.Pos d) = d := by
    simp [GKEK.Pos]
  have hVnegDim : Module.finrank ℝ Vneg = 1 :=
    finrank_span_singleton he0
  have hVposDim : Module.finrank ℝ Vpos = d - 1 := by
    apply Submodule.finrank_add_finrank_orthogonal'
    rw [hVnegDim, hDim]
    omega
  have hPosLower : d - 1 ≤ sigPos Q := by
    simpa only [hVposDim] using
      (le_sigPos_of_posDef (Q := Q) hPosRes)
  have hNegLower : 1 ≤ sigNeg Q := by
    simpa only [hVnegDim] using
      (le_sigNeg_of_negDef (Q := Q) hNegRes)
  have hPosUpper : sigPos Q + 1 ≤ d := by
    have hnonpos : ∀ x ∈ Vneg, Q x ≤ 0 := by
      intro x hx
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
      rw [← hc, QuadraticMap.map_smul, hQe]
      simp only [smul_eq_mul]
      nlinarith only [sq_nonneg c, hlam.le]
    simpa only [hVnegDim, hDim] using
      (QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := Q) (V := Vneg) hnonpos)
  have hNegUpper : sigNeg Q + (d - 1) ≤ d := by
    have hnonpos : ∀ x ∈ Vpos, (-Q) x ≤ 0 := by
      intro x hx
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hxpos : 0 < Q x := by
          have hxsub : (⟨x, hx⟩ : Vpos) ≠ 0 := by
            intro hs
            apply hx0
            exact congrArg Subtype.val hs
          simpa only [QuadraticMap.restrict_apply] using hPosRes ⟨x, hx⟩ hxsub
        change -Q x ≤ 0
        exact neg_nonpos.mpr hxpos.le
    simpa only [sigPos_neg, hVposDim, hDim] using
      (QuadraticForm.sigPos_add_finrank_le_of_nonpos
        (Q := -Q) (V := Vpos) hnonpos)
  have hSigPos : sigPos Q = d - 1 := by omega
  have hSigNeg : sigNeg Q = 1 := by omega
  have hRad : Module.finrank ℝ Q.radical = 0 := by
    have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
    rw [hSigPos, hSigNeg, hDim] at hsum
    omega
  have hApos : sigPos (Matrix.toQuadraticForm' A) = d - 1 := by
    rw [← hQeq.sigPos_eq]
    exact hSigPos
  have hAneg : sigNeg (Matrix.toQuadraticForm' A) = 1 := by
    rw [← hQeq.sigNeg_eq]
    exact hSigNeg
  have hArad : Module.finrank ℝ (Matrix.toQuadraticForm' A).radical = 0 := by
    rw [← hQeq.rank_radical_eq]
    exact hRad
  exact ⟨hAneg, hApos, hArad⟩

private theorem ekInitialDeterminantNeg {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℝ) (lam1 : ℝ) (e : GKEK.Pos d)
    (hA : GKEK.MorseIndexOne A lam1 e) : A.det < 0 := by
  have hInertia := ekInitialMorseInertia hd A lam1 e hA
  rcases hA with ⟨hSymm, hlam, he, heig, hperp⟩
  let hHerm : Matrix.IsHermitian A := Matrix.isHermitian_iff_isSymm.mpr hSymm
  let U : Matrix (Fin d) (Fin d) ℝ := ↑hHerm.eigenvectorUnitary
  have hUdet : IsUnit U.det :=
    (Matrix.isUnit_iff_isUnit_det U).mp
      (Unitary.isUnit_coe (U := hHerm.eigenvectorUnitary))
  have hDiagRaw : Matrix.transpose U * A * U =
      Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) := by
    simpa only [U, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
        hHerm.conjStarAlgAut_star_eigenvectorUnitary
  have hEval : (RCLike.ofReal ∘ hHerm.eigenvalues) = hHerm.eigenvalues := by
    funext i
    simp [RCLike.ofReal_real_eq_id]
  have hDiag : Matrix.transpose U * A * U = Matrix.diagonal hHerm.eigenvalues := by
    rw [← hEval]
    exact hDiagRaw
  have hSylv := GKEK.Internal.Examples.Std.sylvesterInertia A
    U hSymm hUdet
  have hDiagNeg :
      sigNeg (Matrix.toQuadraticForm' (Matrix.diagonal hHerm.eigenvalues)) = 1 := by
    calc
      _ = sigNeg (Matrix.toQuadraticForm' A) := by
        rw [← hDiag]
        exact hSylv.2.1
      _ = 1 := hInertia.1
  have hNegCount : {i | hHerm.eigenvalues i < 0}.ncard = 1 := by
    simpa only [Matrix.toQuadraticForm'_diagonal,
      QuadraticForm.sigNeg_weightedSumSquares] using hDiagNeg
  have hDiagRad : Module.finrank ℝ
      (Matrix.toQuadraticForm' (Matrix.diagonal hHerm.eigenvalues)).radical = 0 := by
    calc
      _ = Module.finrank ℝ (Matrix.toQuadraticForm' A).radical := by
        rw [← hDiag]
        exact hSylv.2.2
      _ = 0 := hInertia.2.2
  have hZeroCount : {i | hHerm.eigenvalues i = 0}.ncard = 0 := by
    calc
      _ = Module.finrank ℝ
          (Matrix.toQuadraticForm' (Matrix.diagonal hHerm.eigenvalues)).radical := by
        symm
        rw [Matrix.toQuadraticForm'_diagonal]
        exact QuadraticForm.finrank_radical_of_equiv_weightedSumSquares
          (QuadraticMap.Equivalent.refl _)
      _ = 0 := hDiagRad
  obtain ⟨i₀, hi₀⟩ := Set.ncard_eq_one.mp hNegCount
  have hi₀neg : hHerm.eigenvalues i₀ < 0 := by
    have : i₀ ∈ ({i | hHerm.eigenvalues i < 0} : Set (Fin d)) := by
      rw [hi₀]
      simp
    exact this
  have hZeroEmpty : ({i | hHerm.eigenvalues i = 0} : Set (Fin d)) = ∅ :=
    (Set.ncard_eq_zero (Set.toFinite _)).mp hZeroCount
  have hNoZero (i : Fin d) : hHerm.eigenvalues i ≠ 0 := by
    intro hz
    have hi : i ∈ ({j | hHerm.eigenvalues j = 0} : Set (Fin d)) := hz
    rw [hZeroEmpty] at hi
    exact hi
  have hNoOtherNeg (i : Fin d) (hi : i ≠ i₀) : ¬ hHerm.eigenvalues i < 0 := by
    intro hneg
    have hm : i ∈ ({j | hHerm.eigenvalues j < 0} : Set (Fin d)) := hneg
    rw [hi₀] at hm
    simp only [Set.mem_singleton_iff] at hm
    exact hi hm
  have hOtherPos (i : Fin d) (hi : i ≠ i₀) : 0 < hHerm.eigenvalues i := by
    rcases lt_trichotomy 0 (hHerm.eigenvalues i) with h | h | h
    · exact h
    · exact (hNoZero i h.symm).elim
    · exact (hNoOtherNeg i hi h).elim
  have hRestPos : 0 < ∏ i ∈ Finset.univ.erase i₀, hHerm.eigenvalues i :=
    Finset.prod_pos fun i hi => hOtherPos i (Finset.ne_of_mem_erase hi)
  have hProdNeg : (∏ i ∈ Finset.univ, hHerm.eigenvalues i) < 0 := by
    rw [← Finset.prod_erase_mul (Finset.univ) hHerm.eigenvalues (Finset.mem_univ i₀)]
    exact mul_neg_of_pos_of_neg hRestPos hi₀neg
  rw [hHerm.det_eq_prod_eigenvalues]
  exact hProdNeg

/-- Initial inertia and determinant sign of the saddle Hessian (the initial inertia step in the
proof of Proposition (prop:ek-quadratic)). -/
theorem propEkQuadraticInitialInertia {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℝ) (lam1 : ℝ) (e : GKEK.Pos d)
    (hA : GKEK.MorseIndexOne A lam1 e) :
    let Dstar : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
      Matrix.fromBlocks A 0 0 (1 : Matrix (Fin d) (Fin d) ℝ)
    let QA := Matrix.toQuadraticForm' A
    let QD := Matrix.toQuadraticForm' Dstar
    sigNeg QA = 1 ∧ sigPos QA = d - 1 ∧
      Module.finrank ℝ QA.radical = 0 ∧
      sigNeg QD = 1 ∧ sigPos QD = 2 * d - 1 ∧
      Module.finrank ℝ QD.radical = 0 ∧
      Dstar.det = A.det ∧ A.det < 0 ∧ A.det = -|A.det| ∧
      Dstar.det = -|A.det| := by
  let Dstar : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
    Matrix.fromBlocks A 0 0 (1 : Matrix (Fin d) (Fin d) ℝ)
  let QA := Matrix.toQuadraticForm' A
  let QI := Matrix.toQuadraticForm' (1 : Matrix (Fin d) (Fin d) ℝ)
  let QD := Matrix.toQuadraticForm' Dstar
  have hAInertia := ekInitialMorseInertia hd A lam1 e hA
  have hDetNeg := ekInitialDeterminantNeg hd A lam1 e hA
  have hBlock : QD.Equivalent (QA.prod QI) := by
    dsimp only [QD, Dstar, QA, QI]
    exact ⟨Matrix.isometryEquivFromBlocks A (1 : Matrix (Fin d) (Fin d) ℝ)⟩
  have hIpos : sigPos QI = d := by
    dsimp only [QI]
    rw [← Matrix.diagonal_one', Matrix.toQuadraticForm'_diagonal,
      QuadraticForm.sigPos_weightedSumSquares]
    simp
  have hIneg : sigNeg QI = 0 := by
    dsimp only [QI]
    rw [← Matrix.diagonal_one', Matrix.toQuadraticForm'_diagonal,
      QuadraticForm.sigNeg_weightedSumSquares]
    have hEmpty :
        ({i : Fin d | ((1 : Fin d → ℝ) i) < 0} : Set (Fin d)) = ∅ := by
      ext i
      norm_num
    rw [hEmpty]
    simp
  have hDpos : sigPos QD = 2 * d - 1 := by
    have hprod : sigPos QD = sigPos QA + sigPos QI := by
      rw [hBlock.sigPos_eq, QuadraticForm.sigPos_prod]
    rw [hprod, hAInertia.2.1, hIpos]
    omega
  have hDneg : sigNeg QD = 1 := by
    rw [hBlock.sigNeg_eq, QuadraticForm.sigNeg_prod, hAInertia.1, hIneg]
  have hDdim : Module.finrank ℝ (Fin d ⊕ Fin d → ℝ) = 2 * d := by
    simp [Fintype.card_sum, Fintype.card_fin]
    omega
  have hDrad : Module.finrank ℝ QD.radical = 0 := by
    have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := QD)
    rw [hDpos, hDneg, hDdim] at hsum
    omega
  have hDdet : Dstar.det = A.det := by
    dsimp only [Dstar]
    simp
  have hAbs : A.det = -|A.det| := by
    rw [abs_of_neg hDetNeg]
    ring
  change sigNeg QA = 1 ∧ sigPos QA = d - 1 ∧
    Module.finrank ℝ QA.radical = 0 ∧
    sigNeg QD = 1 ∧ sigPos QD = 2 * d - 1 ∧
    Module.finrank ℝ QD.radical = 0 ∧
    Dstar.det = A.det ∧ A.det < 0 ∧ A.det = -|A.det| ∧
    Dstar.det = -|A.det|
  exact ⟨hAInertia.1, hAInertia.2.1, hAInertia.2.2, hDneg, hDpos,
    hDrad, hDdet, hDetNeg, hAbs, hDdet.trans hAbs⟩

end GKEK.Internal.Examples.Quadratic

end
