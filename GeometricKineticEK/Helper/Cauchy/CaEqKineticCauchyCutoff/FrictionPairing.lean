/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyCutoff.PhaseDifferentialData

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Calculus.Gradient

/-!
# Friction pairing for the kinetic cutoff argument
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace GKEK.Internal.Cauchy

private theorem kineticCauchyFrictionFiber {d : ℕ}
    (g ψ : Phase d → ℝ) (hg : IsPhaseTest g) (hψ : IsPhaseTest ψ)
    (q : Pos d) :
    (∫ p, (-inner ℝ p (gradient (fun p => g (Phase.mk q p)) p)) *
        ψ (Phase.mk q p) ∂volume) =
      ∫ p, g (Phase.mk q p) *
        (inner ℝ p (gradient (fun p => ψ (Phase.mk q p)) p) +
          (d : ℝ) * ψ (Phase.mk q p)) ∂volume := by
  let gq : Pos d → ℝ := fun p => g (Phase.mk q p)
  let ψq : Pos d → ℝ := fun p => ψ (Phase.mk q p)
  let e : Fin d → Pos d := fun i => EuclideanSpace.single i 1
  let coord : Fin d → Pos d → ℝ := fun i p => p i
  let u : Fin d → Pos d → ℝ := fun i =>
    (fun p : Pos d => coord i p * gq p) * ψq
  have hslice : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk q p) := by
    change ContDiff ℝ ∞ (fun p : Pos d => WithLp.toLp 2 (q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hgq : ContDiff ℝ ∞ gq := by
    exact hg.1.comp hslice
  have hψq : ContDiff ℝ ∞ ψq := by
    exact hψ.1.comp hslice
  have hpCont : Continuous (Phase.p : Phase d → Pos d) := by
    change Continuous ((Prod.snd : Pos d × Pos d → Pos d) ∘ WithLp.ofLp)
    exact continuous_snd.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
  have hgqCompact : HasCompactSupport gq := by
    change IsCompact (tsupport gq)
    exact hg.2.isCompact.image hpCont |>.of_isClosed_subset (isClosed_tsupport gq) (by
      change closure (Function.support gq) ⊆ Phase.p '' tsupport g
      apply closure_minimal _ (hg.2.isCompact.image hpCont).isClosed
      intro p hp
      exact ⟨Phase.mk q p, subset_tsupport g (by
        exact Function.mem_support.mpr (by simpa [gq] using Function.mem_support.mp hp)), by
          simp [Phase.p, Phase.mk]⟩)
  have hψqCompact : HasCompactSupport ψq := by
    change IsCompact (tsupport ψq)
    exact hψ.2.isCompact.image hpCont |>.of_isClosed_subset (isClosed_tsupport ψq) (by
      change closure (Function.support ψq) ⊆ Phase.p '' tsupport ψ
      apply closure_minimal _ (hψ.2.isCompact.image hpCont).isClosed
      intro p hp
      exact ⟨Phase.mk q p, subset_tsupport ψ (by
        exact Function.mem_support.mpr (by simpa [ψq] using Function.mem_support.mp hp)), by
          simp [Phase.p, Phase.mk]⟩)
  have hgGrad : Continuous (gradient gq) := hgq.continuous_gradient (by norm_num)
  have hψGrad : Continuous (gradient ψq) := hψq.continuous_gradient (by norm_num)
  have hgCoord (p : Pos d) (i : Fin d) :
      fderiv ℝ gq p (e i) = (gradient gq p) i := by
    calc
      fderiv ℝ gq p (e i) = inner ℝ (gradient gq p) (e i) := by
        exact inner_gradient_left.symm
      _ = (gradient gq p) i := by
        rw [EuclideanSpace.inner_single_right]
        simp
  have hψCoord (p : Pos d) (i : Fin d) :
      fderiv ℝ ψq p (e i) = (gradient ψq p) i := by
    calc
      fderiv ℝ ψq p (e i) = inner ℝ (gradient ψq p) (e i) := by
        exact inner_gradient_left.symm
      _ = (gradient ψq p) i := by
        rw [EuclideanSpace.inner_single_right]
        simp
  have hgInner (p : Pos d) :
      inner ℝ p (gradient gq p) = ∑ i : Fin d, p i * (gradient gq p) i := by
    rw [PiLp.inner_apply]
    simp only [Real.inner_apply]
  have hψInner (p : Pos d) :
      inner ℝ p (gradient ψq p) = ∑ i : Fin d, p i * (gradient ψq p) i := by
    rw [PiLp.inner_apply]
    simp only [Real.inner_apply]
  have hcoordDiff (p : Pos d) (i : Fin d) : DifferentiableAt ℝ (coord i) p := by
    dsimp [coord]
    fun_prop
  have hcoordCD (i : Fin d) : ContDiff ℝ ∞ (coord i) := by
    dsimp [coord]
    fun_prop
  have hcoordgCD (i : Fin d) :
      ContDiff ℝ ∞ (fun p : Pos d => coord i p * gq p) :=
    (hcoordCD i).mul hgq
  have hcoordDeriv (p : Pos d) (i : Fin d) :
      fderiv ℝ (coord i) p (e i) = 1 := by
    dsimp [coord]
    rw [(PiLp.hasFDerivAt_apply (p := 2) p i).fderiv]
    simp [e]
  have huCD (i : Fin d) : ContDiff ℝ ∞ (u i) := by
    exact (hcoordgCD i).mul hψq
  have huCompact (i : Fin d) : HasCompactSupport (u i) := by
    exact hψqCompact.mul_left
  have huDeriv (p : Pos d) (i : Fin d) :
      fderiv ℝ (u i) p (e i) =
        gq p * ψq p + p i *
          (fderiv ℝ gq p (e i) * ψq p + gq p * fderiv ℝ ψq p (e i)) := by
    have hcoordgDiff := (hcoordgCD i).differentiable (by norm_num) p
    have hprod := fderiv_mul (hcoordDiff p i)
      ((hgq.differentiable (by norm_num) p))
    have hprod' := fderiv_mul hcoordgDiff ((hψq.differentiable (by norm_num) p))
    have hcoordgEq : (fun x : Pos d => coord i x * gq x) = coord i * gq := by
      funext x
      rfl
    rw [← hcoordgEq] at hprod
    change fderiv ℝ ((fun x : Pos d => coord i x * gq x) * ψq) p (e i) = _
    rw [hprod', hprod]
    simp only [add_apply, smul_apply, hcoordDeriv]
    ring
  have hsplitSum (p : Pos d) :
      (∑ i : Fin d, p i *
          (fderiv ℝ gq p (e i) * ψq p + gq p * fderiv ℝ ψq p (e i))) =
        (∑ i : Fin d, p i * fderiv ℝ gq p (e i)) * ψq p +
          gq p * (∑ i : Fin d, p i * fderiv ℝ ψq p (e i)) := by
    calc
      _ = ∑ i : Fin d,
          (p i * fderiv ℝ gq p (e i) * ψq p +
            gq p * (p i * fderiv ℝ ψq p (e i))) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have hdivergence (p : Pos d) :
      (∑ i : Fin d, fderiv ℝ (u i) p (e i)) =
        inner ℝ p (gradient gq p) * ψq p +
          gq p * (inner ℝ p (gradient ψq p) + (d : ℝ) * ψq p) := by
    calc
      _ = ∑ i : Fin d,
          (gq p * ψq p + p i *
            (fderiv ℝ gq p (e i) * ψq p +
              gq p * fderiv ℝ ψq p (e i))) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact huDeriv p i
      _ = (d : ℝ) * (gq p * ψq p) +
          (∑ i : Fin d, p i * fderiv ℝ gq p (e i)) * ψq p +
            gq p * (∑ i : Fin d, p i * fderiv ℝ ψq p (e i)) := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
        rw [hsplitSum]
        ring
      _ = _ := by
        simp_rw [hgCoord p, hψCoord p]
        rw [← hgInner p, ← hψInner p]
        ring
  have hderivInt (i : Fin d) :
      Integrable (fun p : Pos d => fderiv ℝ (u i) p (e i)) volume :=
    TauCeti.integrable_fderiv_apply_of_hasCompactSupport
      ((huCD i).of_le (by norm_num)) (huCompact i) (e i)
  have hderivZero (i : Fin d) :
      (∫ p, fderiv ℝ (u i) p (e i) ∂volume) = 0 :=
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
      ((huCD i).of_le (by norm_num)) (huCompact i) (e i)
  have hsumZero : (∫ p, ∑ i : Fin d, fderiv ℝ (u i) p (e i) ∂volume) = 0 := by
    calc
      _ = ∑ i : Fin d, ∫ p, fderiv ℝ (u i) p (e i) ∂volume :=
        integral_finsetSum (μ := volume) Finset.univ (fun i hi => hderivInt i)
      _ = 0 := by simp [hderivZero]
  have hleftInt : Integrable
      (fun p : Pos d => inner ℝ p (gradient gq p) * ψq p) volume :=
    (continuous_inner.comp (continuous_id.prodMk hgGrad)).mul hψq.continuous
      |>.integrable_of_hasCompactSupport hψqCompact.mul_left
  have hrightInt : Integrable
      (fun p : Pos d => gq p *
        (inner ℝ p (gradient ψq p) + (d : ℝ) * ψq p)) volume := by
    have hc : Continuous (fun p : Pos d =>
        inner ℝ p (gradient ψq p) + (d : ℝ) * ψq p) := by
      exact (continuous_inner.comp (continuous_id.prodMk hψGrad)).add
        (continuous_const.mul hψq.continuous)
    exact (hgq.continuous.mul hc).integrable_of_hasCompactSupport hgqCompact.mul_right
  have hsumParts :
      (∫ p, inner ℝ p (gradient gq p) * ψq p ∂volume) +
        ∫ p, gq p * (inner ℝ p (gradient ψq p) + (d : ℝ) * ψq p) ∂volume = 0 := by
    calc
      _ = ∫ p, inner ℝ p (gradient gq p) * ψq p +
          gq p * (inner ℝ p (gradient ψq p) + (d : ℝ) * ψq p) ∂volume :=
        (integral_add hleftInt hrightInt).symm
      _ = ∫ p, ∑ i : Fin d, fderiv ℝ (u i) p (e i) ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with p
        exact (hdivergence p).symm
      _ = 0 := hsumZero
  have hleftEq :
      (∫ p, (-inner ℝ p (gradient gq p)) * ψq p ∂volume) =
        -(∫ p, inner ℝ p (gradient gq p) * ψq p ∂volume) := by
    calc
      _ = ∫ p, -(inner ℝ p (gradient gq p) * ψq p) ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with p
        ring
      _ = _ := integral_neg (fun p : Pos d => inner ℝ p (gradient gq p) * ψq p)
  rw [hleftEq]
  linarith

/-- A step in the proof of equation (ca:eq:kinetic-cauchy-cutoff); the compactly supported momentum
friction pairing identity. -/
theorem kineticCauchyLebesgueFrictionPairing {d : ℕ}
    (g ψ : Phase d → ℝ) (hg : IsPhaseTest g) (hψ : IsPhaseTest ψ) :
    let P : (Phase d → ℝ) → Phase d → Pos d :=
      fun f x => GKEK.gradP (fun z => f z.2) (0, x)
    (∫ x, (-inner ℝ x.p (P g x)) * ψ x ∂volume) =
      ∫ x, g x * (inner ℝ x.p (P ψ x) + (d : ℝ) * ψ x) ∂volume := by
  dsimp only
  let A : Phase d → ℝ := fun x =>
    (-inner ℝ x.p (GKEK.gradP (fun z => g z.2) (0, x))) * ψ x
  let B : Phase d → ℝ := fun x =>
    g x * (inner ℝ x.p (GKEK.gradP (fun z => ψ z.2) (0, x)) + (d : ℝ) * ψ x)
  let toPhase : Pos d × Pos d → Phase d := fun z => Phase.mk z.1 z.2
  have hmp : MeasurePreserving toPhase (volume.prod volume) (volume : Measure (Phase d)) := by
    change MeasurePreserving (WithLp.toLp 2) (volume : Measure (Pos d × Pos d)) volume
    simpa only [← Measure.volume_eq_prod] using
      (WithLp.volume_preserving_toLp (Pos d) (Pos d))
  have hemb : MeasurableEmbedding toPhase := by
    change MeasurableEmbedding (WithLp.toLp 2)
    exact (MeasurableEquiv.toLp 2 (Pos d × Pos d)).measurableEmbedding
  have hPgData := kineticCauchyPhaseDifferentialData g hg
  have hPψData := kineticCauchyPhaseDifferentialData ψ hψ
  dsimp only at hPgData hPψData
  obtain ⟨_, ⟨hPgCont, _⟩, _⟩ := hPgData
  obtain ⟨_, ⟨hPψCont, _⟩, _⟩ := hPψData
  have hpCont : Continuous (Phase.p : Phase d → Pos d) := by
    change Continuous ((Prod.snd : Pos d × Pos d → Pos d) ∘ WithLp.ofLp)
    exact continuous_snd.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
  have hAgCont : Continuous (fun x : Phase d =>
      inner ℝ x.p (GKEK.gradP (fun z => g z.2) (0, x))) :=
    continuous_inner.comp (hpCont.prodMk hPgCont)
  have hBψCont : Continuous (fun x : Phase d =>
      inner ℝ x.p (GKEK.gradP (fun z => ψ z.2) (0, x))) :=
    continuous_inner.comp (hpCont.prodMk hPψCont)
  have hAcont : Continuous A := by
    dsimp [A]
    exact (continuous_neg.comp hAgCont).mul hψ.1.continuous
  have hBcont : Continuous B := by
    dsimp [B]
    exact hg.1.continuous.mul
      (hBψCont.add (continuous_const.mul hψ.1.continuous))
  have hAint : Integrable A volume := by
    exact hAcont.integrable_of_hasCompactSupport hψ.2.mul_left
  have hBint : Integrable B volume := by
    exact hBcont.integrable_of_hasCompactSupport hg.2.mul_right
  have hAprod : Integrable (fun z : Pos d × Pos d => A (toPhase z)) (volume.prod volume) :=
    (hmp.integrable_comp_emb hemb).mpr hAint
  have hBprod : Integrable (fun z : Pos d × Pos d => B (toPhase z)) (volume.prod volume) :=
    (hmp.integrable_comp_emb hemb).mpr hBint
  have hAphase :
      (∫ x, A x ∂volume) =
        ∫ q, ∫ p, A (Phase.mk q p) ∂volume ∂volume := by
    calc
      _ = ∫ z : Pos d × Pos d, A (toPhase z) ∂(volume.prod volume) :=
        (hmp.integral_comp hemb _).symm
      _ = _ := by rw [integral_prod _ hAprod]
  have hBphase :
      (∫ x, B x ∂volume) =
        ∫ q, ∫ p, B (Phase.mk q p) ∂volume ∂volume := by
    calc
      _ = ∫ z : Pos d × Pos d, B (toPhase z) ∂(volume.prod volume) :=
        (hmp.integral_comp hemb _).symm
      _ = _ := by rw [integral_prod _ hBprod]
  rw [hAphase, hBphase]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun q => by
    dsimp [A, B, toPhase]
    exact kineticCauchyFrictionFiber g ψ hg hψ q

end GKEK.Internal.Cauchy

end
