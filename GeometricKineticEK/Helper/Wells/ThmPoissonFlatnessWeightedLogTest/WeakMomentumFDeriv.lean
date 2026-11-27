/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.MomentumSobolev
public import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-! # Classical representative of the weak momentum derivative -/

@[expose] public noncomputable section

set_option linter.style.haveILetI false

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GKEK.Internal.Wells

private theorem poissonWeakMomentumFDeriv_locallyMemLpOn_to_locallyIntegrableOn
    {d : ℕ} (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (f : GKEK.Phase d → ℝ)
    (hf : GKEK.LocallyMemLpOn volume D f) :
    LocallyIntegrableOn f D volume := by
  rw [locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  have hmem := hf K hK hKD
  have hKfinite : volume K < (⊤ : ℝ≥0∞) := hK.measure_lt_top
  letI instPoissonWeakMomentumFDerivFiniteMeasure :
      IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hKfinite⟩
  exact hmem.integrable (by norm_num)

private noncomputable def poissonWeakMomentumFDerivEmbedding {d : ℕ} :
    GKEK.Pos d →L[ℝ] GKEK.Phase d := by
  let E := WithLp.prodContinuousLinearEquiv (2 : ℝ≥0∞) ℝ
    (GKEK.Pos d) (GKEK.Pos d)
  exact E.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))

private theorem poissonWeakMomentumFDerivEmbedding_apply {d : ℕ}
    (p : GKEK.Pos d) :
    poissonWeakMomentumFDerivEmbedding p = GKEK.Phase.mk 0 p := by
  simp [poissonWeakMomentumFDerivEmbedding, GKEK.Phase.mk,
    WithLp.prodContinuousLinearEquiv_symm_apply]

private theorem poissonWeakMomentumFDerivMomentumSlice_hasFDeriv {d : ℕ}
    (q p : GKEK.Pos d) :
    HasFDerivAt (fun y : GKEK.Pos d => GKEK.Phase.mk q y)
      poissonWeakMomentumFDerivEmbedding p := by
  have h := (poissonWeakMomentumFDerivEmbedding (d := d)).hasFDerivAt (x := p)
  convert h.add_const (GKEK.Phase.mk q 0) using 1
  funext y
  rw [poissonWeakMomentumFDerivEmbedding_apply]
  simp only [GKEK.Phase.mk]
  change WithLp.toLp 2 (q, y) =
    WithLp.toLp 2 (0, y) + WithLp.toLp 2 (q, 0)
  rw [← WithLp.toLp_add]
  congr 1
  ext <;> simp

private theorem poissonWeakMomentumFDeriv_phaseMomentumPartial_eq_fderiv
    {d : ℕ} (φ : GKEK.Phase d → ℝ) (i : Fin d) (x : GKEK.Phase d)
    (hφ : DifferentiableAt ℝ φ x) :
    GKEK.phaseMomentumPartial φ i x =
      fderiv ℝ φ x (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
  have hE := poissonWeakMomentumFDerivMomentumSlice_hasFDeriv x.q x.p
  have hpoint : GKEK.Phase.mk x.q x.p = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp (2 : ℝ≥0∞) x
  have hφx : DifferentiableAt ℝ φ (GKEK.Phase.mk x.q x.p) := by
    simpa only [hpoint] using hφ
  have hcomp := hφx.hasFDerivAt.comp x.p hE
  have hderiv := hcomp.fderiv
  have hderiv' :
      fderiv ℝ (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p =
        fderiv ℝ φ (GKEK.Phase.mk x.q x.p) ∘L
          poissonWeakMomentumFDerivEmbedding := by
    simpa only [Function.comp_def] using hderiv
  calc
    GKEK.phaseMomentumPartial φ i x =
        fderiv ℝ (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p
          (EuclideanSpace.single i 1) := rfl
    _ = fderiv ℝ φ (GKEK.Phase.mk x.q x.p)
          (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
      rw [hderiv']
      simp [poissonWeakMomentumFDerivEmbedding_apply]

private theorem poissonWeakMomentumFDeriv_coordinate {d : ℕ}
    (χ : GKEK.Phase d → ℝ) {L : NNReal} (hχ : LipschitzWith L χ)
    (H : GKEK.Phase d → GKEK.Pos d)
    (hH : GKEK.HasWeakMomentumGradientOn Set.univ χ H) (i : Fin d) :
    (fun x => H x i) =ᵐ[volume]
      fun x => fderiv ℝ χ x (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
  classical
  let Ω : TopologicalSpace.Opens (GKEK.Phase d) := ⟨Set.univ, isOpen_univ⟩
  have hχint : LocallyIntegrableOn χ (Set.univ : Set (GKEK.Phase d)) volume :=
    poissonWeakMomentumFDeriv_locallyMemLpOn_to_locallyIntegrableOn
      Set.univ isOpen_univ χ hH.2.2.1
  have hχweak : TauCeti.HasWeakFDerivOn volume Ω χ (fderiv ℝ χ) :=
    hχ.locallyLipschitz.locallyLipschitzOn.hasWeakFDerivOn_fderiv
  let v : GKEK.Phase d := GKEK.Phase.mk 0 (EuclideanSpace.single i 1)
  have hHiLp : GKEK.LocallyMemLpOn volume Set.univ (fun x => H x i) := by
    intro K hK hKU
    exact (hH.2.2.2.1 K hK hKU).continuousLinearMap_comp
      (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hHiint : LocallyIntegrableOn (fun x => H x i) Set.univ volume :=
    poissonWeakMomentumFDeriv_locallyMemLpOn_to_locallyIntegrableOn
      Set.univ isOpen_univ (fun x => H x i) hHiLp
  have hline :
      TauCeti.HasWeakLineDerivOn volume Ω χ (fun x => H x i) v := by
    apply (TauCeti.hasWeakLineDerivOn_iff hχint hHiint).2
    intro φ hφ hφc hφsupp
    have htest : GKEK.IsPhaseTest φ := ⟨hφ, hφc⟩
    have hId := hH.2.2.2.2 φ htest (Set.subset_univ _) i
    have hpartial (x : GKEK.Phase d) :
        GKEK.phaseMomentumPartial φ i x = fderiv ℝ φ x v := by
      exact poissonWeakMomentumFDeriv_phaseMomentumPartial_eq_fderiv φ i x
        ((hφ.differentiable (by norm_num)).differentiableAt)
    have hline' (x : GKEK.Phase d) :
        lineDeriv ℝ φ x v = fderiv ℝ φ x v :=
      (hφ.differentiable (by norm_num) x).lineDeriv_eq_fderiv
    simp only [MeasureTheory.setIntegral_univ] at hId ⊢
    calc
      ∫ x, lineDeriv ℝ φ x v • χ x ∂volume =
          ∫ x, χ x * GKEK.phaseMomentumPartial φ i x ∂volume := by
            apply integral_congr_ae
            filter_upwards with x
            rw [hline' x, hpartial x]
            ring
      _ = -∫ x, φ x * H x i ∂volume := by
            rw [hId]
            congr 1
            apply integral_congr_ae
            filter_upwards with x
            ring
  have hae := hline.ae_eq (TauCeti.hasWeakFDerivOn_iff.mp hχweak v)
  simpa [Ω, v] using hae

/-- The weighted log test step in the proof of Theorem (thm:poisson-flatness), supporting the
weighted logarithmic identity: the displayed weak momentum gradient agrees almost everywhere with
the classical momentum part of the Fréchet derivative. -/
theorem poisson_weak_momentum_eq_fderiv_ae {d : ℕ}
    (χ : GKEK.Phase d → ℝ) {L : NNReal} (hχ : LipschitzWith L χ)
    (H : GKEK.Phase d → GKEK.Pos d)
    (hH : GKEK.HasWeakMomentumGradientOn Set.univ χ H) :
    ∀ᵐ x ∂volume, ∀ v : GKEK.Pos d,
      fderiv ℝ χ x (GKEK.Phase.mk 0 v) = inner ℝ v (H x) := by
  classical
  have hcoord (i : Fin d) :
      ∀ᵐ x ∂volume,
        fderiv ℝ χ x (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) = H x i := by
    filter_upwards [poissonWeakMomentumFDeriv_coordinate χ hχ H hH i] with x hx
    exact hx.symm
  have hcoordAll : ∀ᵐ x ∂volume, ∀ i : Fin d,
      fderiv ℝ χ x (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) = H x i :=
    ae_all_iff.2 hcoord
  filter_upwards [hcoordAll] with x hx
  intro v
  let b : OrthonormalBasis (Fin d) ℝ (GKEK.Pos d) :=
    EuclideanSpace.basisFun (Fin d) ℝ
  have hphase : GKEK.Phase.mk 0 v =
      ∑ i : Fin d, inner ℝ (b i) v • GKEK.Phase.mk 0 (b i) := by
    calc
      GKEK.Phase.mk 0 v = poissonWeakMomentumFDerivEmbedding v :=
        (poissonWeakMomentumFDerivEmbedding_apply v).symm
      _ = poissonWeakMomentumFDerivEmbedding
          (∑ i : Fin d, inner ℝ (b i) v • b i) := by rw [b.sum_repr' v]
      _ = ∑ i : Fin d, inner ℝ (b i) v • GKEK.Phase.mk 0 (b i) := by
        simp [poissonWeakMomentumFDerivEmbedding_apply]
  have hderiv :
      fderiv ℝ χ x (GKEK.Phase.mk 0 v) =
        ∑ i : Fin d, inner ℝ (b i) v * H x i := by
    calc
      fderiv ℝ χ x (GKEK.Phase.mk 0 v) =
          fderiv ℝ χ x
            (∑ i : Fin d, inner ℝ (b i) v • GKEK.Phase.mk 0 (b i)) :=
        congrArg (fderiv ℝ χ x) hphase
      _ = ∑ i : Fin d,
          inner ℝ (b i) v * fderiv ℝ χ x (GKEK.Phase.mk 0 (b i)) := by
        simp only [map_sum, map_smul, smul_eq_mul]
      _ = ∑ i : Fin d, inner ℝ (b i) v * H x i := by
        apply Finset.sum_congr rfl
        intro i hi
        simpa [b, EuclideanSpace.basisFun_apply] using
          congrArg (fun y : ℝ => inner ℝ (b i) v * y) (hx i)
  have hinner : inner ℝ v (H x) =
      ∑ i : Fin d, inner ℝ (b i) v * H x i := by
    calc
      inner ℝ v (H x) =
          inner ℝ (∑ i : Fin d, inner ℝ (b i) v • b i) (H x) := by
        rw [b.sum_repr' v]
      _ = ∑ i : Fin d, inner ℝ (b i) v * H x i := by
        simp [sum_inner, inner_smul_left, b, EuclideanSpace.basisFun_apply,
          EuclideanSpace.inner_single_left]
  exact hderiv.trans hinner.symm

end GKEK.Internal.Wells

end
