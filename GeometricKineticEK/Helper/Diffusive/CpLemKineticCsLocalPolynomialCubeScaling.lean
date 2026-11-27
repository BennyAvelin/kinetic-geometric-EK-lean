/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.Defs
public import GeometricKineticEK.Helper.Wells.BcEqKineticL2
public import TauCeti.MeasureTheory.Integral.Average
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-!
# Polynomial cube scaling for the local kinetic Poincaré estimate
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology
open TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Pointwise
open TestFunction

namespace GKEK.Internal.Diffusive

private def kineticCsPolyPositionBump {d : ℕ} : ContDiffBump (0 : GKEK.Pos d) :=
  ⟨(1 / 4 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num⟩

private def kineticCsPolyMomentumBump {d : ℕ} : ContDiffBump (0 : GKEK.Pos d) :=
  ⟨(1 / 8 : ℝ), (1 / 4 : ℝ), by norm_num, by norm_num⟩

private def kineticCsPolyPositionProfile (d : ℕ) : GKEK.Pos d → ℝ :=
  kineticCsPolyPositionBump (d := d) |>.normed (volume : Measure (GKEK.Pos d))

private def kineticCsPolyMomentumProfile (d : ℕ) : GKEK.Pos d → ℝ :=
  kineticCsPolyMomentumBump (d := d) |>.normed (volume : Measure (GKEK.Pos d))

private theorem kineticCsPolyPositionProfile_props {d : ℕ} :
    ContDiff ℝ ∞ (kineticCsPolyPositionProfile d) ∧
    HasCompactSupport (kineticCsPolyPositionProfile d) ∧
    tsupport (kineticCsPolyPositionProfile d) ⊆ Metric.ball (0 : GKEK.Pos d) 1 ∧
    ∫ x, kineticCsPolyPositionProfile d x ∂volume = 1 := by
  refine ⟨(kineticCsPolyPositionBump (d := d)).contDiff_normed,
    (kineticCsPolyPositionBump (d := d)).hasCompactSupport_normed, ?_,
    (kineticCsPolyPositionBump (d := d)).integral_normed⟩
  change tsupport ((kineticCsPolyPositionBump (d := d)).normed volume) ⊆ _
  rw [(kineticCsPolyPositionBump (d := d)).tsupport_normed_eq]
  intro x hx
  have hclosed : dist x 0 ≤ (1 / 2 : ℝ) := by
    simpa [kineticCsPolyPositionBump] using Metric.mem_closedBall.mp hx
  exact Metric.mem_ball.mpr (lt_of_le_of_lt hclosed (by norm_num))

private theorem kineticCsPolyMomentumProfile_props {d : ℕ} :
    ContDiff ℝ ∞ (kineticCsPolyMomentumProfile d) ∧
    tsupport (kineticCsPolyMomentumProfile d) ⊆
      {p : GKEK.Pos d | ∀ i : Fin d, |p i| < 1 / 2} ∧
    ∫ p, kineticCsPolyMomentumProfile d p ∂volume = 1 := by
  refine ⟨(kineticCsPolyMomentumBump (d := d)).contDiff_normed, ?_,
    (kineticCsPolyMomentumBump (d := d)).integral_normed⟩
  change tsupport ((kineticCsPolyMomentumBump (d := d)).normed volume) ⊆ _
  rw [(kineticCsPolyMomentumBump (d := d)).tsupport_normed_eq]
  intro p hp i
  have hnorm : ‖p‖ ≤ (1 / 4 : ℝ) := by
    simpa [dist_eq_norm, kineticCsPolyMomentumBump] using Metric.mem_closedBall.mp hp
  have hi : |p i| ≤ ‖p‖ := by
    have hsum : 0 ≤ ∑ j : Fin d, (p j) ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg (p j)
    have hcoord : (p i) ^ 2 ≤ ∑ j : Fin d, (p j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (p j)) (Finset.mem_univ i)
    have hnormEq : ‖p‖ = Real.sqrt (∑ j : Fin d, (p j) ^ 2) := by
      simp [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
    rw [hnormEq]
    calc
      |p i| = Real.sqrt ((p i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (∑ j : Fin d, (p j) ^ 2) := Real.sqrt_le_sqrt hcoord
  linarith

private theorem kineticCsPoly_phaseToProductMeasurePreserving {d : ℕ}
    (center : GKEK.Phase d) (rq rp : ℝ) :
    MeasurePreserving (fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2)
      (volume.restrict
        ({q : GKEK.Pos d | ∀ i : Fin d, |q i - center.q i| < rq} ×ˢ
          {p : GKEK.Pos d | ∀ i : Fin d, |p i - center.p i| < rp}))
      (volume.restrict (GKEK.Internal.Wells.phaseProductCube center rq rp)) := by
  let f : GKEK.Pos d × GKEK.Pos d → GKEK.Phase d := fun y =>
    GKEK.Phase.mk y.1 y.2
  let Qq : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - center.q i| < rq}
  let Qp : Set (GKEK.Pos d) := {p | ∀ i : Fin d, |p i - center.p i| < rp}
  have hf : MeasurePreserving f (volume : Measure (GKEK.Pos d × GKEK.Pos d)) volume := by
    simpa [f, GKEK.Phase.mk] using
      (WithLp.volume_preserving_toLp (GKEK.Pos d) (GKEK.Pos d))
  have hpre : f ⁻¹' GKEK.Internal.Wells.phaseProductCube center rq rp = Qq ×ˢ Qp := by
    ext y
    simp [f, Qq, Qp, GKEK.Internal.Wells.phaseProductCube, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p]
  have hQq : MeasurableSet Qq := by simp only [Qq]; measurability
  have hQp : MeasurableSet Qp := by simp only [Qp]; measurability
  have hD : MeasurableSet (GKEK.Internal.Wells.phaseProductCube center rq rp) := by
    rw [show GKEK.Internal.Wells.phaseProductCube center rq rp =
      {x : GKEK.Phase d | x.q ∈ Qq ∧ x.p ∈ Qp} by rfl]
    have hq : Measurable (fun x : GKEK.Phase d => x.q) := by
      change Measurable (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d))
      exact (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous.measurable
    have hp : Measurable (fun x : GKEK.Phase d => x.p) := by
      change Measurable (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d))
      exact (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous.measurable
    exact (hQq.preimage hq).inter (hQp.preimage hp)
  have hrestrict := hf.restrict_preimage hD
  have hprod : (volume.restrict Qq).prod (volume.restrict Qp) =
      (volume : Measure (GKEK.Pos d × GKEK.Pos d)).restrict (Qq ×ˢ Qp) :=
    Measure.prod_restrict Qq Qp
  simpa only [f, hpre, hprod, Qq, Qp] using hrestrict

private theorem kineticCsPoly_phaseToPairMeasurePreserving {d : ℕ}
    (center : GKEK.Phase d) (rq rp : ℝ) :
    MeasurePreserving (fun x : GKEK.Phase d => (x.q, x.p))
      (volume.restrict (GKEK.Internal.Wells.phaseProductCube center rq rp))
      ((volume.restrict {q : GKEK.Pos d | ∀ i : Fin d, |q i - center.q i| < rq}).prod
        (volume.restrict {p : GKEK.Pos d | ∀ i : Fin d, |p i - center.p i| < rp})) := by
  let Qq : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - center.q i| < rq}
  let Qp : Set (GKEK.Pos d) := {p | ∀ i : Fin d, |p i - center.p i| < rp}
  let D : Set (GKEK.Phase d) := GKEK.Internal.Wells.phaseProductCube center rq rp
  let ePhase : GKEK.Phase d ≃ₜ (GKEK.Pos d × GKEK.Pos d) :=
    WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)
  have hglobal : MeasurePreserving ePhase.symm
      (volume : Measure (GKEK.Pos d × GKEK.Pos d)) volume := by
    change MeasurePreserving (WithLp.toLp 2 :
      GKEK.Pos d × GKEK.Pos d → GKEK.Phase d) _ _
    exact WithLp.volume_preserving_toLp (GKEK.Pos d) (GKEK.Pos d)
  have hmap : MeasurePreserving ePhase volume
      (volume : Measure (GKEK.Pos d × GKEK.Pos d)) :=
    MeasureTheory.MeasurePreserving.symm ePhase.toMeasurableEquiv.symm hglobal
  have hePhase (x : GKEK.Phase d) : ePhase x = (x.q, x.p) := by
    change WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d) x = (WithLp.fst x, WithLp.snd x)
    rfl
  have hpre : ePhase ⁻¹' (Qq ×ˢ Qp) = D := by
    ext x
    change ePhase x ∈ Qq ×ˢ Qp ↔ x ∈ D
    rw [hePhase x]
    simp [Qq, Qp, D, GKEK.Internal.Wells.phaseProductCube,
      GKEK.Phase.q, GKEK.Phase.p]
  have hset : MeasurableSet (Qq ×ˢ Qp) := by
    have hq : MeasurableSet Qq := by dsimp [Qq]; measurability
    have hp : MeasurableSet Qp := by dsimp [Qp]; measurability
    exact hq.prod hp
  have hrestrict := hmap.restrict_preimage hset
  have hrestricted : MeasurePreserving ePhase (volume.restrict D)
      ((volume : Measure (GKEK.Pos d × GKEK.Pos d)).restrict (Qq ×ˢ Qp)) := by
    simpa [hpre, D] using hrestrict
  have hprod : (volume.restrict Qq).prod (volume.restrict Qp) =
      (volume : Measure (GKEK.Pos d × GKEK.Pos d)).restrict (Qq ×ˢ Qp) :=
    Measure.prod_restrict Qq Qp
  have hfun : (fun x : GKEK.Phase d => (x.q, x.p)) = ePhase :=
    funext fun x => (hePhase x).symm
  rw [hfun]
  change MeasurePreserving ePhase (volume.restrict D)
    ((volume.restrict Qq).prod (volume.restrict Qp))
  rw [hprod]
  exact hrestricted

private theorem kineticCsPoly_productWeakMomentum {d : ℕ}
    (center : GKEK.Phase d) (rq rp : ℝ)
    (u : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d)
    (hweak : GKEK.HasWeakMomentumGradientOn
      (GKEK.Internal.Wells.phaseProductCube center rq rp) u G)
    (hu : MemLp u 2
      (volume.restrict (GKEK.Internal.Wells.phaseProductCube center rq rp)))
    (hG : MemLp G 2
      (volume.restrict (GKEK.Internal.Wells.phaseProductCube center rq rp)))
    (hQqOpen : IsOpen {q : GKEK.Pos d | ∀ i : Fin d, |q i - center.q i| < rq})
    (hQpOpen : IsOpen {p : GKEK.Pos d | ∀ i : Fin d, |p i - center.p i| < rp}) :
    ∀ j : Fin d,
      TauCeti.HasWeakLineDerivOn volume
        ⟨({q : GKEK.Pos d | ∀ i : Fin d, |q i - center.q i| < rq} ×ˢ
          {p : GKEK.Pos d | ∀ i : Fin d, |p i - center.p i| < rp}),
          hQqOpen.prod hQpOpen⟩
        (fun y => u (GKEK.Phase.mk y.1 y.2))
        (fun y => inner ℝ (G (GKEK.Phase.mk y.1 y.2)) (EuclideanSpace.single j 1))
        ((0 : GKEK.Pos d), EuclideanSpace.single j 1) := by
  classical
  let Qq : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - center.q i| < rq}
  let Qp : Set (GKEK.Pos d) := {p | ∀ i : Fin d, |p i - center.p i| < rp}
  let Ω : Set (GKEK.Pos d × GKEK.Pos d) := Qq ×ˢ Qp
  let D : Set (GKEK.Phase d) := GKEK.Internal.Wells.phaseProductCube center rq rp
  let up : GKEK.Pos d × GKEK.Pos d → ℝ := fun y => u (GKEK.Phase.mk y.1 y.2)
  let Gp : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d := fun y => G (GKEK.Phase.mk y.1 y.2)
  have hMP := kineticCsPoly_phaseToProductMeasurePreserving center rq rp
  have huProd : MemLp up 2 (volume.restrict Ω) := by
    change MemLp (fun y => u (GKEK.Phase.mk y.1 y.2)) 2
      (volume.restrict (Qq ×ˢ Qp))
    exact hu.comp_measurePreserving hMP
  have hGProd : MemLp Gp 2 (volume.restrict Ω) := by
    change MemLp (fun y => G (GKEK.Phase.mk y.1 y.2)) 2
      (volume.restrict (Qq ×ˢ Qp))
    exact hG.comp_measurePreserving hMP
  have huLoc : LocallyIntegrableOn up Ω volume := by
    have hloc := MeasureTheory.Lp.locallyIntegrableOn (huProd.toLp up)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    exact (locallyIntegrableOn_congr huProd.coeFn_toLp).mp hloc
  intro j
  have hGcomp : MemLp (fun y => inner ℝ (Gp y) (EuclideanSpace.single j 1))
      2 (volume.restrict Ω) := by
    have h := hGProd.continuousLinearMap_comp
      (innerSL ℝ (EuclideanSpace.single j 1))
    simpa [innerSL_apply_apply, real_inner_comm] using h
  have hGLoc : LocallyIntegrableOn
      (fun y => inner ℝ (Gp y) (EuclideanSpace.single j 1)) Ω volume := by
    have hloc := MeasureTheory.Lp.locallyIntegrableOn (hGcomp.toLp _)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    exact (locallyIntegrableOn_congr hGcomp.coeFn_toLp).mp hloc
  have hDmeas : MeasurableSet D := hweak.1.measurableSet
  let O : Opens (GKEK.Pos d × GKEK.Pos d) := ⟨Ω, hQqOpen.prod hQpOpen⟩
  refine TauCeti.hasWeakLineDerivOn_iff_testFunction.mpr
    ⟨inferInstance, ?_, ?_, ?_⟩
  · simpa [O, Ω] using huLoc
  · simpa [O, Gp, Ω] using hGLoc
  · intro φ
    let ψ : GKEK.Pos d × GKEK.Pos d → ℝ := φ
    let φphase : GKEK.Phase d → ℝ := fun x => ψ (x.q, x.p)
    have hφsmooth : ContDiff ℝ ∞ φphase := by
      change ContDiff ℝ ∞ (φ ∘ (WithLp.prodContinuousLinearEquiv
        2 ℝ (GKEK.Pos d) (GKEK.Pos d) : GKEK.Phase d →L[ℝ]
          GKEK.Pos d × GKEK.Pos d))
      exact φ.contDiff.comp (WithLp.prodContinuousLinearEquiv
        2 ℝ (GKEK.Pos d) (GKEK.Pos d)).contDiff
    let ePhase : GKEK.Phase d ≃ₜ (GKEK.Pos d × GKEK.Pos d) :=
      WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)
    have hePhase (x : GKEK.Phase d) : ePhase x = (x.q, x.p) := by
      change WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d) x =
        (WithLp.fst x, WithLp.snd x)
      rfl
    have hφpair : tsupport φphase ⊆
        ePhase ⁻¹' tsupport (φ : GKEK.Pos d × GKEK.Pos d → ℝ) := by
      have hK : IsClosed (ePhase ⁻¹' tsupport
          (φ : GKEK.Pos d × GKEK.Pos d → ℝ)) :=
        (isClosed_tsupport φ).preimage ePhase.continuous
      apply closure_minimal ?_ hK
      intro x hx
      have hx' : x ∈ Function.support φphase := by
        simpa [Function.mem_support, φphase, ψ] using hx
      have hmap : ePhase x ∈ Function.support
          (φ : GKEK.Pos d × GKEK.Pos d → ℝ) := by
        change φ (ePhase x) ≠ 0
        rw [hePhase x]
        simpa [φphase, ψ, GKEK.Phase.q, GKEK.Phase.p] using hx'
      exact subset_tsupport φ hmap
    have hφsupport : HasCompactSupport φphase := by
      change IsCompact (tsupport φphase)
      have hK : IsCompact (ePhase ⁻¹' tsupport (φ : GKEK.Pos d × GKEK.Pos d → ℝ)) :=
        ePhase.isCompact_preimage.mpr φ.hasCompactSupport
      exact hK.of_isClosed_subset (isClosed_tsupport φphase) hφpair
    have hφD : tsupport φphase ⊆ D := by
      intro x hx
      have hpair : (x.q, x.p) ∈ tsupport (φ : GKEK.Pos d × GKEK.Pos d → ℝ) := by
        have := hφpair hx
        change ePhase x ∈ tsupport (φ : GKEK.Pos d × GKEK.Pos d → ℝ) at this
        rw [hePhase x] at this
        exact this
      have hpairΩ := φ.tsupport_subset hpair
      exact (GKEK.Internal.Wells.mem_phaseProductCube center x rq rp).2 hpairΩ
    have hpartial (x : GKEK.Phase d) :
        GKEK.phaseMomentumPartial φphase j x =
          lineDeriv ℝ (φ : GKEK.Pos d × GKEK.Pos d → ℝ) (x.q, x.p)
            ((0 : GKEK.Pos d), EuclideanSpace.single j 1) := by
      let i : GKEK.Pos d → GKEK.Pos d × GKEK.Pos d := fun p => (x.q, p)
      have hi : DifferentiableAt ℝ i x.p := by fun_prop
      have hiDeriv : fderiv ℝ i x.p =
          (0 : GKEK.Pos d →L[ℝ] GKEK.Pos d).prod
            (ContinuousLinearMap.id ℝ (GKEK.Pos d)) := by
        change fderiv ℝ (fun p : GKEK.Pos d => (x.q, p)) x.p = _
        have hconst : DifferentiableAt ℝ (fun _ : GKEK.Pos d => x.q) x.p := by
          fun_prop
        have hid : DifferentiableAt ℝ (fun p : GKEK.Pos d => p) x.p :=
          differentiableAt_id
        rw [DifferentiableAt.fderiv_prodMk hconst hid]
        simp
      have hφdiff : DifferentiableAt ℝ
          (φ : GKEK.Pos d × GKEK.Pos d → ℝ) (x.q, x.p) :=
        (φ.contDiff.differentiable (by simp)) _
      have hcomp : fderiv ℝ (fun p : GKEK.Pos d => φ (x.q, p)) x.p =
          (fderiv ℝ (φ : GKEK.Pos d × GKEK.Pos d → ℝ) (x.q, x.p)).comp
            ((0 : GKEK.Pos d →L[ℝ] GKEK.Pos d).prod
              (ContinuousLinearMap.id ℝ (GKEK.Pos d))) := by
        have hcomp' := fderiv_comp (f := i) (g :=
          (φ : GKEK.Pos d × GKEK.Pos d → ℝ)) (x := x.p) hφdiff hi
        simpa [i, hiDeriv, Function.comp_def] using hcomp'
      calc
        GKEK.phaseMomentumPartial φphase j x =
            (fderiv ℝ (fun p : GKEK.Pos d => φ (x.q, p)) x.p)
              (EuclideanSpace.single j 1) := by
          rfl
        _ = (fderiv ℝ (φ : GKEK.Pos d × GKEK.Pos d → ℝ) (x.q, x.p))
              ((0 : GKEK.Pos d), EuclideanSpace.single j 1) := by
          rw [hcomp]
          simp [ContinuousLinearMap.comp_apply]
        _ = lineDeriv ℝ (φ : GKEK.Pos d × GKEK.Pos d → ℝ) (x.q, x.p)
              ((0 : GKEK.Pos d), EuclideanSpace.single j 1) :=
          ((φ.contDiff.differentiable (by simp) (x.q, x.p)).lineDeriv_eq_fderiv).symm
    rcases hweak with ⟨_, _, _, _, hIBP⟩
    have hIBP' := hIBP φphase ⟨hφsmooth, hφsupport⟩ hφD j
    let ePhase : GKEK.Phase d ≃ₜ (GKEK.Pos d × GKEK.Pos d) :=
      WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)
    have hEmb : MeasurableEmbedding
        (fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2) := by
      change MeasurableEmbedding (WithLp.toLp 2 : GKEK.Pos d × GKEK.Pos d → GKEK.Phase d)
      exact ePhase.symm.measurableEmbedding
    let Fl : GKEK.Phase d → ℝ := fun x =>
      lineDeriv ℝ (φ : GKEK.Pos d × GKEK.Pos d → ℝ) (x.q, x.p)
        ((0 : GKEK.Pos d), EuclideanSpace.single j 1) * u x
    let Fr : GKEK.Phase d → ℝ := fun x =>
      inner ℝ (G x) (EuclideanSpace.single j 1) * φphase x
    have hleftMap : ∫ y in Ω, lineDeriv ℝ
        (φ : GKEK.Pos d × GKEK.Pos d → ℝ) y
        ((0 : GKEK.Pos d), EuclideanSpace.single j 1) * up y ∂volume =
        ∫ x in D, Fl x ∂volume := by
      change ∫ y, Fl (GKEK.Phase.mk y.1 y.2) ∂(volume.restrict Ω) =
        ∫ x, Fl x ∂(volume.restrict D)
      exact hMP.integral_comp hEmb Fl
    have hrightMap : ∫ y in Ω,
        inner ℝ (Gp y) (EuclideanSpace.single j 1) * (φ : GKEK.Pos d × GKEK.Pos d → ℝ) y
        ∂volume = ∫ x in D, Fr x ∂volume := by
      change ∫ y, Fr (GKEK.Phase.mk y.1 y.2) ∂(volume.restrict Ω) =
        ∫ x, Fr x ∂(volume.restrict D)
      exact hMP.integral_comp hEmb Fr
    have hIBPset : ∫ y in Ω, lineDeriv ℝ
        (φ : GKEK.Pos d × GKEK.Pos d → ℝ) y
        ((0 : GKEK.Pos d), EuclideanSpace.single j 1) * up y ∂volume =
        -∫ y in Ω,
          (φ : GKEK.Pos d × GKEK.Pos d → ℝ) y *
            inner ℝ (Gp y) (EuclideanSpace.single j 1) ∂volume := by
      calc
        _ = ∫ x in D, u x * GKEK.phaseMomentumPartial φphase j x ∂volume := by
          rw [hleftMap]
          apply setIntegral_congr_ae
          · exact hDmeas
          · filter_upwards with x
            simp [Fl, hpartial, mul_comm]
        _ = -∫ x in D, (G x).ofLp j * φphase x ∂volume := hIBP'
        _ = -∫ x in D, Fr x ∂volume := by
          apply congrArg Neg.neg
          apply setIntegral_congr_ae hDmeas
          filter_upwards with x
          simp [Fr, EuclideanSpace.inner_single_right]
        _ = -∫ y in Ω,
            (φ : GKEK.Pos d × GKEK.Pos d → ℝ) y *
              inner ℝ (Gp y) (EuclideanSpace.single j 1) ∂volume := by
          rw [← hrightMap]
          apply congrArg Neg.neg
          apply setIntegral_congr_ae
          · exact hQqOpen.prod hQpOpen |>.measurableSet
          · filter_upwards with y
            intro hy
            simp [EuclideanSpace.inner_single_right]
            ring
    calc
      ∫ y, lineDeriv ℝ (φ : GKEK.Pos d × GKEK.Pos d → ℝ) y
          ((0 : GKEK.Pos d), EuclideanSpace.single j 1) • up y ∂volume =
        ∫ y in Ω, lineDeriv ℝ (φ : GKEK.Pos d × GKEK.Pos d → ℝ) y
          ((0 : GKEK.Pos d), EuclideanSpace.single j 1) • up y ∂volume := by
          symm
          exact TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ
            ((0 : GKEK.Pos d), EuclideanSpace.single j 1)
      _ = -∫ y in Ω, (φ : GKEK.Pos d × GKEK.Pos d → ℝ) y •
            inner ℝ (Gp y) (EuclideanSpace.single j 1) ∂volume := by
          simpa [smul_eq_mul, mul_comm] using hIBPset
      _ = -∫ y, (φ : GKEK.Pos d × GKEK.Pos d → ℝ) y •
            inner ℝ (Gp y) (EuclideanSpace.single j 1) ∂volume := by
          simpa [O, Ω] using (TauCeti.setIntegral_smul_eq_integral_smul φ
            (w := fun y => inner ℝ (Gp y) (EuclideanSpace.single j 1)))

private theorem kineticCsPolyGradBoundOnCompact {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (K : Set (GKEK.Pos d)) (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q ∈ K, ‖gradient U q‖ ≤ M := by
  classical
  have hcover : ∀ i : {x // x ∈ K}, ∃ c : ℝ≥0, ∃ V : Set (GKEK.Pos d),
      IsOpen V ∧ i.1 ∈ V ∧ LipschitzOnWith c U V := by
    intro i
    obtain ⟨c, t, ht, hLip⟩ := hUlip i.1
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ht
    exact ⟨c, Metric.ball i.1 r, Metric.isOpen_ball, Metric.mem_ball_self hr,
      hLip.mono hball⟩
  choose c V hVopen hxV hLip using hcover
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover V hVopen (by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
  let M : ℝ := ∑ i ∈ S, (c i : ℝ)
  refine ⟨M, ?_, ?_⟩
  · exact Finset.sum_nonneg fun i _ => NNReal.coe_nonneg _
  · intro q hq
    have hqcover : q ∈ ⋃ i ∈ S, V i := hS hq
    simp only [Set.mem_iUnion, Set.mem_iUnion] at hqcover
    obtain ⟨i, hi, hqi⟩ := hqcover
    have hgrad : ‖gradient U q‖ ≤ (c i : ℝ) := by
      rw [TauCeti.norm_gradient_eq_norm_fderiv]
      exact norm_fderiv_le_of_lipschitzOn ℝ ((hVopen i).mem_nhds hqi) (hLip i)
    have hle : (c i : ℝ) ≤ M := by
      dsimp [M]
      exact Finset.single_le_sum (fun j hj => NNReal.coe_nonneg _) hi
    exact hgrad.trans hle

private def kineticCsPolyPositionNeighborhood {d : ℕ}
    (Kcenters : Set (GKEK.Phase d)) (Cside : ℝ) : Set (GKEK.Pos d) :=
  (fun x : GKEK.Phase d => x.q) '' Kcenters +
    Metric.closedBall (0 : GKEK.Pos d) (Cside * Real.sqrt d + 1)

private theorem kineticCsPolyPositionNeighborhoodCompact {d : ℕ}
    (Kcenters : Set (GKEK.Phase d)) (Cside : ℝ)
    (hK : IsCompact Kcenters) :
    IsCompact (kineticCsPolyPositionNeighborhood Kcenters Cside) := by
  have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
    change Continuous (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d))
    exact (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous
  change IsCompact ((fun x : GKEK.Phase d => x.q) '' Kcenters +
    Metric.closedBall (0 : GKEK.Pos d) (Cside * Real.sqrt d + 1))
  exact (hK.image hq).add
    (isCompact_closedBall (0 : GKEK.Pos d) (Cside * Real.sqrt d + 1))

private theorem kineticCsPolyCubeSubsetPositionNeighborhood {d : ℕ}
    (Kcenters : Set (GKEK.Phase d)) (Cside : ℝ)
    (hCside : 0 ≤ Cside) (center : GKEK.Phase d) (hcenter : center ∈ Kcenters)
    (ℓ r_q : ℝ) (hℓ : ℓ ≤ 1) (hrq : r_q ≤ Cside * ℓ) :
    {q : GKEK.Pos d | ∀ i : Fin d, |q i - center.q i| < r_q} ⊆
      kineticCsPolyPositionNeighborhood Kcenters Cside := by
  intro q hq
  have hcoord : ∀ i : Fin d, |q i - center.q i| < Cside := by
    intro i
    have hi := hq i
    have : r_q ≤ Cside := hrq.trans (mul_le_of_le_one_right hCside hℓ)
    exact lt_of_lt_of_le hi this
  have hnormsq : ‖q - center.q‖ ^ 2 =
      ∑ i : Fin d, (q i - center.q i) ^ 2 := by
    have hnorm : ‖q - center.q‖ =
        Real.sqrt (∑ i : Fin d, (q i - center.q i) ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm, Real.sq_sqrt]
    exact Finset.sum_nonneg fun i _ => sq_nonneg (q i - center.q i)
  have hsum : (∑ i : Fin d, (q i - center.q i) ^ 2) ≤
      ∑ i : Fin d, Cside ^ 2 := by
    apply Finset.sum_le_sum
    intro i hi
    have habs : |q i - center.q i| ≤ Cside := (hcoord i).le
    calc
      (q i - center.q i) ^ 2 = |q i - center.q i| ^ 2 := by rw [sq_abs]
      _ ≤ Cside ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left habs (abs_nonneg (q i - center.q i)),
          mul_le_mul_of_nonneg_right habs hCside]
  have hsum' : (∑ i : Fin d, Cside ^ 2) = (d : ℝ) * Cside ^ 2 := by
    simp [Finset.sum_const, Fintype.card_fin]
  have hroot : (Real.sqrt (d : ℝ)) ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
  have hnorm : ‖q - center.q‖ ≤ Cside * Real.sqrt d := by
    have hn : 0 ≤ ‖q - center.q‖ := norm_nonneg _
    have hr : 0 ≤ Cside * Real.sqrt d := mul_nonneg hCside (Real.sqrt_nonneg _)
    have hnormBoundSq : ‖q - center.q‖ ^ 2 ≤ Cside ^ 2 * d := by
      calc
        ‖q - center.q‖ ^ 2 = ∑ i : Fin d, (q i - center.q i) ^ 2 := hnormsq
        _ ≤ ∑ i : Fin d, Cside ^ 2 := hsum
        _ = Cside ^ 2 * d := by rw [hsum']; ring
    have hrootSq : (Cside * Real.sqrt d) ^ 2 = Cside ^ 2 * d := by
      rw [mul_pow, hroot]
    nlinarith [sq_nonneg (‖q - center.q‖ - Cside * Real.sqrt d)]
  have hball : q - center.q ∈ Metric.closedBall (0 : GKEK.Pos d)
      (Cside * Real.sqrt d + 1) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hbound : ‖q - center.q‖ ≤ Cside * Real.sqrt d + 1 := by linarith
    simpa using hbound
  change q ∈ (fun x : GKEK.Phase d => x.q) '' Kcenters +
    Metric.closedBall (0 : GKEK.Pos d) (Cside * Real.sqrt d + 1)
  simp only [Set.mem_add]
  exact ⟨center.q, ⟨center, hcenter, rfl⟩, q - center.q, hball, by abel⟩

private theorem kineticCsPolyCoordinateNormBound {d : ℕ}
    (x y : GKEK.Pos d) (R : ℝ) (hR : 0 ≤ R)
    (hcoord : ∀ i : Fin d, |x i - y i| ≤ R) :
    ‖x - y‖ ≤ R * Real.sqrt d := by
  have hnormsq : ‖x - y‖ ^ 2 = ∑ i : Fin d, (x i - y i) ^ 2 := by
    have hnorm : ‖x - y‖ = Real.sqrt (∑ i : Fin d, (x i - y i) ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm, Real.sq_sqrt]
    exact Finset.sum_nonneg fun i _ => sq_nonneg (x i - y i)
  have hsum : (∑ i : Fin d, (x i - y i) ^ 2) ≤ ∑ i : Fin d, R ^ 2 := by
    apply Finset.sum_le_sum
    intro i hi
    have habs := hcoord i
    calc
      (x i - y i) ^ 2 = |x i - y i| ^ 2 := by rw [sq_abs]
      _ ≤ R ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left habs (abs_nonneg (x i - y i)),
          mul_le_mul_of_nonneg_right habs hR]
  have hsum' : (∑ i : Fin d, R ^ 2) = (d : ℝ) * R ^ 2 := by
    simp [Finset.sum_const, Fintype.card_fin]
  have hroot : (Real.sqrt (d : ℝ)) ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
  have hnormBoundSq : ‖x - y‖ ^ 2 ≤ R ^ 2 * d := by
    calc
      ‖x - y‖ ^ 2 = ∑ i : Fin d, (x i - y i) ^ 2 := hnormsq
      _ ≤ ∑ i : Fin d, R ^ 2 := hsum
      _ = R ^ 2 * d := by rw [hsum']; ring
  have hrootSq : (R * Real.sqrt d) ^ 2 = R ^ 2 * d := by rw [mul_pow, hroot]
  have hn : 0 ≤ ‖x - y‖ := norm_nonneg _
  have hr : 0 ≤ R * Real.sqrt d := mul_nonneg hR (Real.sqrt_nonneg _)
  nlinarith [sq_nonneg (‖x - y‖ - R * Real.sqrt d)]

private theorem kineticCsPolyPositionCubeClosureCompact {d : ℕ}
    (c : GKEK.Pos d) (r : ℝ) :
    IsCompact (closure {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r}) := by
  let ePos : GKEK.Pos d ≃ₜ (Fin d → ℝ) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  let K : Set (Fin d → ℝ) :=
    {q | ∀ i : Fin d, q i ∈ Set.Icc (c i - r) (c i + r)}
  have hK : IsCompact K := by
    simpa [K, Set.mem_Icc] using
      (isCompact_pi_infinite fun i : Fin d =>
        (isCompact_Icc : IsCompact (Set.Icc (c i - r) (c i + r))))
  have hKpos : IsCompact (ePos ⁻¹' K) := ePos.isCompact_preimage.mpr hK
  have hcube : {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r} ⊆ ePos ⁻¹' K := by
    intro q hq
    change ∀ i : Fin d, (ePos q) i ∈ Set.Icc (c i - r) (c i + r)
    intro i
    have hi := abs_lt.mp (hq i)
    simpa [ePos] using
      (show c i - r ≤ q i ∧ q i ≤ c i + r by constructor <;> linarith)
  have hclosure :
      closure {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r} ⊆ ePos ⁻¹' K :=
    closure_minimal hcube hKpos.isClosed
  exact hKpos.of_isClosed_subset isClosed_closure hclosure

private theorem kineticCsPolyMomentumProfile_compact {d : ℕ} :
    HasCompactSupport (kineticCsPolyMomentumProfile d) := by
  change IsCompact (tsupport (kineticCsPolyMomentumProfile d))
  apply (kineticCsPolyPositionCubeClosureCompact (0 : GKEK.Pos d) (1 / 2)).of_isClosed_subset
    (isClosed_tsupport _)
  intro p hp
  have hsupport := (kineticCsPolyMomentumProfile_props (d := d)).2.1 hp
  apply subset_closure
  simpa using hsupport

private theorem kineticCsPolyFiniteCube {d : ℕ} (center : GKEK.Phase d)
    (r_q r_p : ℝ) :
    IsFiniteMeasure
      (volume.restrict (GKEK.Internal.Wells.phaseProductCube center r_q r_p)) := by
  let Qq : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - center.q i| < r_q}
  let Qp : Set (GKEK.Pos d) := {p | ∀ i : Fin d, |p i - center.p i| < r_p}
  let F : GKEK.Pos d × GKEK.Pos d → GKEK.Phase d := fun y =>
    GKEK.Phase.mk y.1 y.2
  have hcompact : IsCompact (F '' (closure Qq ×ˢ closure Qp)) := by
    apply (kineticCsPolyPositionCubeClosureCompact center.q r_q).prod
      (kineticCsPolyPositionCubeClosureCompact center.p r_p) |>.image
    change Continuous (WithLp.toLp 2 :
      GKEK.Pos d × GKEK.Pos d → GKEK.Phase d)
    exact WithLp.prod_continuous_toLp 2 (GKEK.Pos d) (GKEK.Pos d)
  have hsubset : GKEK.Internal.Wells.phaseProductCube center r_q r_p ⊆
      F '' (closure Qq ×ˢ closure Qp) := by
    intro x hx
    have hx' := (GKEK.Internal.Wells.mem_phaseProductCube center x r_q r_p).mp hx
    refine ⟨(x.q, x.p), ⟨subset_closure hx'.1, subset_closure hx'.2⟩, ?_⟩
    rfl
  apply isFiniteMeasure_restrict.mpr
  apply ne_of_lt
  exact (measure_mono hsubset).trans_lt hcompact.measure_lt_top

private theorem kineticCsPolyAverageMinimizes {α : Type*}
    [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (f : α → ℝ) (hf : MemLp f (2 : ℝ≥0∞) μ) (c : ℝ) :
    ∫ x, ‖f x - ⨍ y, f y ∂μ‖ ^ 2 ∂μ ≤
      ∫ x, ‖f x - c‖ ^ 2 ∂μ := by
  let m : ℝ := ⨍ y, f y ∂μ
  let v : α → ℝ := fun x => f x - m
  have hv : MemLp v 2 μ := hf.sub (memLp_const m)
  have hvInt : Integrable v μ := hv.integrable (by norm_num)
  have hvSq : Integrable (fun x => v x ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using hv.integrable_sq
  have hcross : Integrable (fun x => (2 * (m - c)) * v x) μ :=
    hvInt.const_mul (2 * (m - c))
  have hconst : Integrable (fun _ : α => (m - c) ^ 2) μ := integrable_const _
  have hmean : ∫ x, v x ∂μ = 0 := by
    dsimp [v, m]
    exact integral_sub_average μ f
  have hexpand :
      ∫ x, ‖f x - c‖ ^ 2 ∂μ =
        (∫ x, v x ^ 2 ∂μ) + (∫ x, (2 * (m - c)) * v x ∂μ) +
          ∫ x, (m - c) ^ 2 ∂μ := by
    calc
      ∫ x, ‖f x - c‖ ^ 2 ∂μ =
          ∫ x, (v x ^ 2 + (2 * (m - c)) * v x + (m - c) ^ 2) ∂μ := by
            apply integral_congr_ae
            filter_upwards with x
            rw [Real.norm_eq_abs, sq_abs]
            dsimp [v]
            ring
      _ = ∫ x, v x ^ 2 + ((2 * (m - c)) * v x + (m - c) ^ 2) ∂μ := by
            congr 1
            funext x
            ring
      _ = (∫ x, v x ^ 2 ∂μ) +
          ∫ x, (2 * (m - c)) * v x + (m - c) ^ 2 ∂μ :=
            integral_add hvSq (hcross.add hconst)
      _ = (∫ x, v x ^ 2 ∂μ) + (∫ x, (2 * (m - c)) * v x ∂μ) +
          ∫ x, (m - c) ^ 2 ∂μ := by
            rw [integral_add hcross hconst]
            ring
  have hcrosszero : ∫ x, (2 * (m - c)) * v x ∂μ = 0 := by
    rw [integral_const_mul, hmean, mul_zero]
  have hconstnonneg : 0 ≤ ∫ x, (m - c) ^ 2 ∂μ :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => sq_nonneg (m - c))
  have hbound : ∫ x, v x ^ 2 ∂μ ≤ ∫ x, ‖f x - c‖ ^ 2 ∂μ := by
    rw [hexpand, hcrosszero]
    linarith
  simpa [m, v, Real.norm_eq_abs, sq_abs] using hbound

private theorem kineticCsPolyLpNormToSqrt {α E : Type*}
    [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {f : α → E} (hf : MemLp f (2 : ℝ≥0∞) μ) :
    (eLpNorm f 2 μ).toReal = Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  have hnonneg : 0 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall fun x => sq_nonneg ‖f x‖)
  have hform : eLpNorm f 2 μ =
      ENNReal.ofReal (Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ)) := by
    rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top]
    congr 1
    norm_num [Real.sqrt_eq_rpow]
  rw [hform, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

private theorem kineticCsPolyToRealBound {x y : ℝ≥0∞} {a : ℝ}
    (ha : 0 ≤ a) (hy : y ≠ (⊤ : ℝ≥0∞))
    (hxy : x ≤ ENNReal.ofReal a * y) :
    x.toReal ≤ a * y.toReal := by
  have htop : ENNReal.ofReal a * y < (⊤ : ℝ≥0∞) := by
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hy)
  have h := ENNReal.toReal_mono (ne_of_lt htop) hxy
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha] at h
  exact h

set_option maxHeartbeats 400000 in
-- The coefficient estimates expand nested finite-dimensional sums and restricted L²
-- norms; this theorem needs modest extra elaboration headroom to specialize those exact bounds.
set_option linter.style.haveILetI false in
/-- The local kinetic Poincaré constant grows at most polynomially with comparable cube scale (the
polynomial cube scaling step in the proof of Lemma (cp:lem:kinetic-cs-local)). -/
theorem kineticCsLocalPolynomialCubeScaling {d : ℕ} (U : GKEK.Pos d → ℝ)
    (γ : ℝ) (hγ : 0 < γ) (hUlip : LocallyLipschitz U)
    (Kcenters : Set (GKEK.Phase d)) (hKcompact : IsCompact Kcenters)
    (cside Cside : ℝ) (hside : 0 < cside ∧ cside ≤ Cside) :
    ∃ Q : Set (GKEK.Pos d), IsCompact Q ∧ ∃ M C N : ℝ,
      0 ≤ M ∧ 0 < C ∧ 0 ≤ N ∧
      ∀ center ∈ Kcenters, ∀ ℓ r_q r_p : ℝ,
        0 < ℓ → ℓ ≤ 1 → cside * ℓ ≤ r_q → r_q ≤ Cside * ℓ →
        cside * ℓ ≤ r_p → r_p ≤ Cside * ℓ →
        {q : GKEK.Pos d | ∀ i : Fin d, |q i - center.q i| < r_q} ⊆ Q ∧
        GKEK.EssentiallyBoundedVectorOn volume
          {q : GKEK.Pos d | ∀ i : Fin d, |q i - center.q i| < r_q}
          (gradient U) ∧
        (∀ᵐ q ∂volume.restrict
          {q : GKEK.Pos d | ∀ i : Fin d, |q i - center.q i| < r_q},
          ‖gradient U q‖ ≤ M) ∧
        ∃ C_Q : ℝ, 0 < C_Q ∧ C_Q ≤ C * ℓ ^ (-N) ∧
          ∀ ε, 0 < ε → ε ≤ 1 → ∀ f : GKEK.Phase d → ℝ,
            ∀ G : GKEK.Phase d → GKEK.Pos d,
              GKEK.WeakNegativeGeneratorEquationOn .forward
                (GKEK.Internal.Wells.phaseProductCube center r_q r_p)
                U γ ε f (fun _ => 0) →
              GKEK.HasWeakMomentumGradientOn
                (GKEK.Internal.Wells.phaseProductCube center r_q r_p) f G →
              MemLp f (2 : ℝ≥0∞)
                (volume.restrict (GKEK.Internal.Wells.phaseProductCube center r_q r_p)) →
              MemLp G (2 : ℝ≥0∞)
                (volume.restrict (GKEK.Internal.Wells.phaseProductCube center r_q r_p)) →
              Real.sqrt (∫ x in GKEK.Internal.Wells.phaseProductCube center r_q r_p,
                |f x - ⨍ y in GKEK.Internal.Wells.phaseProductCube center r_q r_p,
                  f y ∂volume| ^ 2) ≤
                C_Q * Real.sqrt
                  (∫ x in GKEK.Internal.Wells.phaseProductCube center r_q r_p,
                    ‖G x‖ ^ 2) := by
  classical
  let Q := kineticCsPolyPositionNeighborhood Kcenters Cside
  have hQcompact : IsCompact Q :=
    kineticCsPolyPositionNeighborhoodCompact Kcenters Cside hKcompact
  obtain ⟨M, hMnonneg, hMbound⟩ := kineticCsPolyGradBoundOnCompact U hUlip Q hQcompact
  have hpcont : Continuous (fun x : GKEK.Phase d => x.p) := by
    change Continuous (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d))
    exact (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous
  obtain ⟨R₀, hR₀⟩ := hKcompact.bddAbove_image
    (f := fun x : GKEK.Phase d => ‖x.p‖) hpcont.norm.continuousOn
  let R := max 0 R₀
  have hRnonneg : 0 ≤ R := le_max_left _ _
  have hcenterP : ∀ center ∈ Kcenters, ‖center.p‖ ≤ R := by
    intro center hc
    exact (hR₀ ⟨center, hc, rfl⟩).trans (le_max_right _ _)
  have hCsidepos : 0 < Cside := hside.1.trans_le hside.2
  let P₀ := R + Cside * Real.sqrt d + 1
  have hP₀nonneg : 0 ≤ P₀ := by
    dsimp [P₀]
    exact add_nonneg (add_nonneg hRnonneg
      (mul_nonneg hCsidepos.le (Real.sqrt_nonneg _))) (by norm_num)
  let θ := kineticCsPolyPositionProfile d
  let ζstar := kineticCsPolyMomentumProfile d
  let ψ := GKEK.Internal.Wells.bogovskiiUnitProfile θ
  let A := GKEK.Internal.Wells.bogovskiiA ψ
  let C₂ := GKEK.Internal.Wells.bogovskiiC2 ψ
  let Z₁ := (eLpNorm (fun p : GKEK.Pos d => ‖gradient ζstar p‖) 2 volume).toReal
  let Z₂ := (eLpNorm (fun p : GKEK.Pos d => Real.sqrt
    (∑ i : Fin d, ∑ j : Fin d,
      (fderiv ℝ (gradient ζstar) p (EuclideanSpace.single j 1) i) ^ 2)) 2 volume).toReal
  let Zζ := (eLpNorm ζstar 2 volume).toReal
  let N : ℝ := (d : ℝ) + 2
  let s₁ : ℝ := (d : ℝ) / 2 + 1
  let s₂ : ℝ := (d : ℝ) / 2 + 2
  let Bpow : ℝ := (max 1 (2 * Cside)) ^ d
  let Hkin : ℝ := Real.sqrt (C₂ ^ 2 + (A * (2 * Cside)) ^ 2)
  let Kz : ℝ := Real.sqrt d * (1 + Zζ) * (2 * Cside)
  let C : ℝ := 1 + Kz + Bpow * Hkin *
    ((P₀ * Z₁ * Kz + (M + γ * P₀) * Z₁) * cside ^ (-s₁) +
      γ * Z₂ * cside ^ (-s₂))
  have hZ₁ : 0 ≤ Z₁ := by dsimp [Z₁]; positivity
  have hZ₂ : 0 ≤ Z₂ := by dsimp [Z₂]; positivity
  have hZζ : 0 ≤ Zζ := by dsimp [Zζ]; positivity
  have hBpow : 0 < Bpow := by dsimp [Bpow]; positivity
  have hHkin : 0 ≤ Hkin := by dsimp [Hkin]; positivity
  have hKz : 0 ≤ Kz := by dsimp [Kz]; positivity
  have hs₁pos : 0 < cside ^ (-s₁) := Real.rpow_pos_of_pos hside.1 _
  have hs₂pos : 0 < cside ^ (-s₂) := Real.rpow_pos_of_pos hside.1 _
  have hcoeff₁ : 0 ≤ P₀ * Z₁ * Kz + (M + γ * P₀) * Z₁ := by positivity
  have hcoeff₂ : 0 ≤ γ * Z₂ := mul_nonneg hγ.le hZ₂
  have hFactor : 0 ≤
      (P₀ * Z₁ * Kz + (M + γ * P₀) * Z₁) * cside ^ (-s₁) +
        γ * Z₂ * cside ^ (-s₂) := by
    exact add_nonneg (mul_nonneg hcoeff₁ hs₁pos.le) (mul_nonneg hcoeff₂ hs₂pos.le)
  have hCpos : 0 < C := by
    dsimp [C]
    positivity
  have hNnonneg : 0 ≤ N := by dsimp [N]; positivity
  refine ⟨Q, hQcompact, M, C, N, hMnonneg, hCpos, hNnonneg, ?_⟩
  intro center hc ℓ r_q r_p hℓ hℓle hrqlo hrqhi hrplo hrphi
  have hQsubset :
      {q : GKEK.Pos d | ∀ i : Fin d, |q i - center.q i| < r_q} ⊆ Q := by
    exact kineticCsPolyCubeSubsetPositionNeighborhood Kcenters Cside hCsidepos.le
      center hc ℓ r_q hℓle hrqhi
  have hgradAE : ∀ᵐ q ∂volume.restrict
      {q : GKEK.Pos d | ∀ i : Fin d, |q i - center.q i| < r_q},
      ‖gradient U q‖ ≤ M := by
    have hrqpos : 0 < r_q := lt_of_lt_of_le (mul_pos hside.1 hℓ) hrqlo
    have hQqMeas : MeasurableSet
        {q : GKEK.Pos d | ∀ i : Fin d, |q i - center.q i| < r_q} := by
      have hdata := GKEK.Internal.Wells.bc_moment_cube_data center.q (2 * r_q)
        (mul_pos (by norm_num) hrqpos)
      have hrad : (2 * r_q) / 2 = r_q := by ring
      simpa [hrad] using hdata.1.measurableSet
    apply (ae_restrict_iff' hQqMeas).2
    filter_upwards with q hq
    exact hMbound q (hQsubset hq)
  have hgradMem : MemLp (gradient U) (⊤ : ℝ≥0∞)
      (volume.restrict {q : GKEK.Pos d | ∀ i : Fin d, |q i - center.q i| < r_q}) := by
    apply memLp_top_of_bound (TauCeti.measurable_gradient U).aestronglyMeasurable M hgradAE
  refine ⟨hQsubset, hgradMem, hgradAE, ?_⟩
  let C_Q := C * ℓ ^ (-N)
  have hCQpos : 0 < C_Q := by
    dsimp [C_Q]
    exact mul_pos hCpos (Real.rpow_pos_of_pos hℓ (-N))
  refine ⟨C_Q, hCQpos, le_of_eq rfl, ?_⟩
  intro ε hε hεle f G hEq hweak hf hG
  by_cases hd : d = 0
  · subst d
    letI instDiffusiveKineticCsPolyPhaseZeroSubsingleton : Subsingleton (GKEK.Phase 0) :=
      ⟨fun x y => congrArg (WithLp.toLp 2) (Subsingleton.elim x.ofLp y.ofLp)⟩
    let D := GKEK.Internal.Wells.phaseProductCube center r_q r_p
    have hDeq : D = Set.univ := by
      ext x
      simp [D]
    have hDtop : volume D ≠ (⊤ : ℝ≥0∞) := by
      have hfinite := kineticCsPolyFiniteCube center r_q r_p
      rw [← Measure.restrict_apply_univ D]
      exact hfinite.measure_univ_lt_top.ne
    have hDne : volume D ≠ 0 := by
      rw [hDeq]
      exact isOpen_univ.measure_ne_zero volume univ_nonempty
    have hmean : ∀ x ∈ D, ‖f x - ⨍ y in D, f y ∂volume‖ₑ = 0 := by
      intro x hx
      exact TauCeti.enorm_sub_setAverage_eq_zero_of_subsingleton x hDne hDtop
    have hDmeas : MeasurableSet D := by rw [hDeq]; exact MeasurableSet.univ
    have hzero : (fun x => |f x - ⨍ y in D, f y ∂volume| ^ 2) =ᵐ[
        volume.restrict D] fun _ => 0 := by
      apply (ae_restrict_iff' hDmeas).2
      filter_upwards with x hx
      have hx' := hmean x hx
      have hfx : f x - ⨍ y in D, f y ∂volume = 0 := eNorm_eq_zero.mp hx'
      simp [hfx]
    have hleft : Real.sqrt (∫ x in D,
        |f x - ⨍ y in D, f y ∂volume| ^ 2) = 0 := by
      calc
        _ = Real.sqrt (∫ x, |f x - ⨍ y in D, f y ∂volume| ^ 2
            ∂(volume.restrict D)) := by rfl
        _ = 0 := by rw [integral_congr_ae hzero]; simp
    rw [hleft]
    positivity
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    let D := GKEK.Internal.Wells.phaseProductCube center r_q r_p
    let Qq : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - center.q i| < r_q}
    let Qp : Set (GKEK.Pos d) := {p | ∀ i : Fin d, |p i - center.p i| < r_p}
    let μq : Measure (GKEK.Pos d) := volume.restrict Qq
    let μp : Measure (GKEK.Pos d) := volume.restrict Qp
    let μD : Measure (GKEK.Phase d) := volume.restrict D
    have hDfinite : IsFiniteMeasure μD := by
      simpa [μD, D] using kineticCsPolyFiniteCube center r_q r_p
    letI instDiffusiveKineticCsPolyFinitePhaseCube : IsFiniteMeasure μD := hDfinite
    have hrqpos : 0 < r_q := lt_of_lt_of_le (mul_pos hside.1 hℓ) hrqlo
    have hrppos : 0 < r_p := lt_of_lt_of_le (mul_pos hside.1 hℓ) hrplo
    have hQqHalf : Qq = {q | ∀ i : Fin d, |q i - center.q i| < (2 * r_q) / 2} := by
      ext q
      simp [Qq]
    have hQpHalf : Qp = {p | ∀ i : Fin d, |p i - center.p i| < (2 * r_p) / 2} := by
      ext p
      simp [Qp]
    have hQqData := GKEK.Internal.Wells.bc_moment_cube_data center.q (2 * r_q)
      (mul_pos (by norm_num) hrqpos)
    have hQpData := GKEK.Internal.Wells.bc_moment_cube_data center.p (2 * r_p)
      (mul_pos (by norm_num) hrppos)
    have hQqOpen : IsOpen Qq := by rw [hQqHalf]; exact hQqData.1
    have hQpOpen : IsOpen Qp := by rw [hQpHalf]; exact hQpData.1
    have hQqMeas : MeasurableSet Qq := hQqOpen.measurableSet
    have hQpMeas : MeasurableSet Qp := hQpOpen.measurableSet
    have hUmem : MemLp (gradient U) (⊤ : ℝ≥0∞) μq := by
      simpa [μq, Qq, GKEK.EssentiallyBoundedVectorOn] using hgradMem
    have hU0top : eLpNorm (fun q : GKEK.Pos d => ‖gradient U q‖)
        (⊤ : ℝ≥0∞) μq = eLpNormEssSup (gradient U) μq := by
      rw [eLpNorm_norm (gradient U) hUmem.aestronglyMeasurable]
      exact eLpNorm_exponent_top hUmem.aestronglyMeasurable
    have hU0ess : eLpNormEssSup (gradient U) μq ≤ ENNReal.ofReal M :=
      eLpNormEssSup_le_of_ae_bound (by simpa [μq] using hgradAE)
    have hU0bound :
        (eLpNorm (fun q : GKEK.Pos d => ‖gradient U q‖) (⊤ : ℝ≥0∞) μq).toReal ≤ M := by
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (hU0top ▸ hU0ess)
      rw [ENNReal.toReal_ofReal hMnonneg] at hreal
      exact hreal
    let P : ℝ := sSup (Set.image (fun p : GKEK.Pos d => ‖p‖) Qp)
    have hcenterQp : center.p ∈ Qp := by
      intro i
      simpa using hrppos
    have hrpUpper : r_p ≤ Cside := hrphi.trans
      (mul_le_of_le_one_right hCsidepos.le hℓle)
    have hPpoint : ∀ p ∈ Qp, ‖p‖ ≤ P₀ := by
      intro p hp
      have hdiff := kineticCsPolyCoordinateNormBound p center.p Cside hCsidepos.le
        (fun i => (hp i).le.trans hrpUpper)
      have hnorm := norm_add_le center.p (p - center.p)
      have hdecomp : p = center.p + (p - center.p) := by abel
      rw [hdecomp]
      dsimp [P₀]
      calc
        ‖center.p + (p - center.p)‖ ≤ ‖center.p‖ + ‖p - center.p‖ := hnorm
        _ ≤ R + Cside * Real.sqrt d := add_le_add (hcenterP center hc) hdiff
        _ ≤ R + Cside * Real.sqrt d + 1 := by linarith
    have hPupper : P ≤ P₀ := by
      dsimp [P]
      apply csSup_le (Set.image_nonempty.mpr ⟨center.p, hcenterQp⟩)
      rintro b ⟨p, hp, rfl⟩
      exact hPpoint p hp
    let θ := kineticCsPolyPositionProfile d
    let ζstar := kineticCsPolyMomentumProfile d
    have hθprops := kineticCsPolyPositionProfile_props (d := d)
    have hζprops := kineticCsPolyMomentumProfile_props (d := d)
    have hζcompact := kineticCsPolyMomentumProfile_compact (d := d)
    have hζmem : MemLp ζstar 2 volume :=
      hζprops.1.continuous.memLp_of_hasCompactSupport hζcompact
    let ζ : GKEK.Pos d → ℝ := fun p => (1 / (2 * r_p)) ^ d *
      ζstar ((1 / (2 * r_p)) • (p - center.p))
    let a : GKEK.Pos d → ℝ := fun q => ∫ p in Qp,
      f (GKEK.Phase.mk q p) * ζ p ∂volume
    let z : GKEK.Phase d → ℝ := fun x => f x - a x.q
    let rzero : GKEK.Phase d → ℝ := fun _ => 0
    have hzeroMem : MemLp rzero 2 μD := by
      exact memLp_const 0
    have hphaseMP := kineticCsPoly_phaseToProductMeasurePreserving center r_q r_p
    have hpairMP := kineticCsPoly_phaseToPairMeasurePreserving center r_q r_p
    have hFpair : MemLp (fun y : GKEK.Pos d × GKEK.Pos d =>
        f (GKEK.Phase.mk y.1 y.2)) 2
        (volume.restrict (Qq ×ˢ Qp)) := by
      change MemLp (f ∘ (fun y : GKEK.Pos d × GKEK.Pos d =>
        GKEK.Phase.mk y.1 y.2)) 2 (volume.restrict (Qq ×ˢ Qp))
      exact hf.comp_measurePreserving hphaseMP
    have hGpair : MemLp (fun y : GKEK.Pos d × GKEK.Pos d =>
        G (GKEK.Phase.mk y.1 y.2)) 2
        (volume.restrict (Qq ×ˢ Qp)) := by
      change MemLp (G ∘ (fun y : GKEK.Pos d × GKEK.Pos d =>
        GKEK.Phase.mk y.1 y.2)) 2 (volume.restrict (Qq ×ˢ Qp))
      exact hG.comp_measurePreserving hphaseMP
    have hprodWeak := kineticCsPoly_productWeakMomentum center r_q r_p f G hweak hf hG
      hQqOpen hQpOpen
    have hfluct := GKEK.Internal.Wells.bc_momentum_fluctuation hdpos
      center.q center.p (2 * r_q) (2 * r_p) (by positivity) (by positivity)
      Qq Qp hQqHalf hQpHalf hQqOpen hQpOpen
      (fun y : GKEK.Pos d × GKEK.Pos d => f (GKEK.Phase.mk y.1 y.2))
      (fun y : GKEK.Pos d × GKEK.Pos d => G (GKEK.Phase.mk y.1 y.2))
      hFpair hGpair hprodWeak ζstar hζprops.1 hζprops.2.1 hζprops.2.2
    have hKinetic := GKEK.Internal.Wells.bc_kinetic_l2 hdpos θ hθprops.1
      hθprops.2.1 hθprops.2.2.1 hθprops.2.2.2 ζstar hζprops.1
      hζprops.2.1 hζprops.2.2 γ ε r_q r_p hγ hε hεle
      hrqpos hrppos center U hUlip hgradMem f G hf hG hweak rzero hzeroMem hEq
    have hgradVector : GKEK.EssentiallyBoundedVectorOn volume Qq (gradient U) := by
      simpa [Qq, GKEK.EssentiallyBoundedVectorOn] using hgradMem
    have hmomentData : MemLp f 2 (volume.restrict D) ∧
        MemLp G 2 (volume.restrict D) ∧
        GKEK.HasWeakMomentumGradientOn D f G ∧
        MemLp rzero 1 (volume.restrict D) ∧
        GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε f rzero := by
      exact ⟨hf, hG, hweak, memLp_const 0, by simpa [rzero] using hEq⟩
    have hcoeff := GKEK.Internal.Wells.bc_moment_coefficient_bounds hdpos U hUlip
      γ ε hγ hε hεle center.q center.p (2 * r_q) (2 * r_p)
      (by positivity) (by positivity) Qq Qp hQqHalf hQpHalf hgradVector
      f G rzero ζstar hζprops.1 hζprops.2.1 hζprops.2.2 hmomentData
    rcases hKinetic with ⟨c₀, hc₀, hkineticBound⟩
    rcases hcoeff with ⟨hMraw, hNraw, hSraw, hSraw₂⟩
    rcases hfluct with ⟨haFluct, hzFluct⟩
    let μprod : Measure (GKEK.Pos d × GKEK.Pos d) := μq.prod μp
    let up : GKEK.Pos d × GKEK.Pos d → ℝ := fun y => f (GKEK.Phase.mk y.1 y.2)
    let aPair : GKEK.Pos d → ℝ := fun q => ∫ p in Qp, up (q, p) * ζ p ∂volume
    let zPair : GKEK.Pos d × GKEK.Pos d → ℝ := fun y => up y - aPair y.1
    have hQqFinite : IsFiniteMeasure μq := by
      simpa [μq, Qq, hQqHalf] using hQqData.2.2.1
    have hQpFinite : IsFiniteMeasure μp := by
      simpa [μp, Qp, hQpHalf] using hQpData.2.2.1
    letI instDiffusiveKineticCsPolyFinitePositionMeasure : IsFiniteMeasure μq := hQqFinite
    letI instDiffusiveKineticCsPolyFiniteMomentumMeasure : IsFiniteMeasure μp := hQpFinite
    have haFluct' : MemLp aPair 2 μq := by
      simpa [aPair, up, ζ, μq, Qq, Qp] using haFluct
    have hFpairProd : MemLp up 2 μprod := by
      change MemLp up 2 ((volume.restrict Qq).prod (volume.restrict Qp))
      rw [Measure.prod_restrict Qq Qp]
      exact hFpair
    have hGpairProd : MemLp (fun y : GKEK.Pos d × GKEK.Pos d =>
        G (GKEK.Phase.mk y.1 y.2)) 2 μprod := by
      change MemLp (fun y : GKEK.Pos d × GKEK.Pos d =>
        G (GKEK.Phase.mk y.1 y.2)) 2 ((volume.restrict Qq).prod (volume.restrict Qp))
      rw [Measure.prod_restrict Qq Qp]
      exact hGpair
    have haPairProd : MemLp (fun y : GKEK.Pos d × GKEK.Pos d => aPair y.1)
        2 μprod := by
      simpa [μprod] using haFluct'.comp_fst μp
    have hzPairProd : MemLp zPair 2 μprod := by
      have hfun : up - (fun y : GKEK.Pos d × GKEK.Pos d => aPair y.1) = zPair := by
        funext y
        rfl
      rw [← hfun]
      exact hFpairProd.sub haPairProd
    have hphaseCoordinates (x : GKEK.Phase d) :
        GKEK.Phase.mk x.q x.p = x := by
      change WithLp.toLp 2 (WithLp.fst x, WithLp.snd x) = x
      rw [← WithLp.toLp_ofLp (p := (2 : ℝ≥0∞)) x]
      rfl
    have hzNormEq : eLpNorm z 2 μD = eLpNorm zPair 2 μprod := by
      have h := eLpNorm_comp_measurePreserving (p := (2 : ℝ≥0∞))
        hzPairProd.aestronglyMeasurable hpairMP
      have hfun : (fun x : GKEK.Phase d =>
          (fun y : GKEK.Pos d × GKEK.Pos d => zPair y) (x.q, x.p)) = z := by
        funext x
        simpa [zPair, up, aPair, z, a, ζ, Qp] using congrArg f (hphaseCoordinates x)
      rw [← hfun]
      change eLpNorm (fun x : GKEK.Phase d => zPair (x.q, x.p)) 2
        (volume.restrict D) = eLpNorm zPair 2 μprod at h
      simpa [μD, D] using h
    have hGNormEq : eLpNorm G 2 μD =
        eLpNorm (fun y : GKEK.Pos d × GKEK.Pos d => G (GKEK.Phase.mk y.1 y.2))
          2 μprod := by
      have h := eLpNorm_comp_measurePreserving (p := (2 : ℝ≥0∞))
        hGpairProd.aestronglyMeasurable hpairMP
      have hfun : (fun x : GKEK.Phase d =>
          (fun y : GKEK.Pos d × GKEK.Pos d => G (GKEK.Phase.mk y.1 y.2))
            (x.q, x.p)) = G := by
        funext x
        simpa [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using
          congrArg G (hphaseCoordinates x)
      change eLpNorm (fun x : GKEK.Phase d => G (GKEK.Phase.mk x.q x.p)) 2
        (volume.restrict D) = eLpNorm
          (fun y : GKEK.Pos d × GKEK.Pos d => G (GKEK.Phase.mk y.1 y.2)) 2 μprod at h
      calc
        eLpNorm G 2 μD =
            eLpNorm (fun x : GKEK.Phase d => G (GKEK.Phase.mk x.q x.p)) 2 μD := by
              rw [hfun]
        _ = eLpNorm
            (fun y : GKEK.Pos d × GKEK.Pos d => G (GKEK.Phase.mk y.1 y.2)) 2 μprod := by
              simpa [μD, D] using h
    have hζnorm : eLpNorm ζstar 2 volume = ENNReal.ofReal Zζ := by
      dsimp [Zζ]
      exact (ENNReal.ofReal_toReal hζmem.eLpNorm_ne_top).symm
    let Kzr : ℝ := Real.sqrt d * (1 + Zζ) * (2 * r_p)
    have hKzr : 0 ≤ Kzr := by dsimp [Kzr]; positivity
    have h1Zζ : 0 ≤ 1 + Zζ := by linarith
    have hsqrtZζ : 0 ≤ Real.sqrt d * (1 + Zζ) :=
      mul_nonneg (Real.sqrt_nonneg _) h1Zζ
    have htwoRp : 2 * ENNReal.ofReal r_p = ENNReal.ofReal (2 * r_p) := by
      calc
        2 * ENNReal.ofReal r_p = ENNReal.ofReal 2 * ENNReal.ofReal r_p := by norm_num
        _ = ENNReal.ofReal (2 * r_p) :=
          (ENNReal.ofReal_mul (p := (2 : ℝ)) (q := r_p) (by norm_num)).symm
    have hsumZ : (1 : ENNReal) + ENNReal.ofReal Zζ = ENNReal.ofReal (1 + Zζ) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) hZζ]
    have hfluctCoeff : ENNReal.ofReal (Real.sqrt d) *
        (1 + eLpNorm ζstar 2 volume) * (2 * ENNReal.ofReal r_p) =
          ENNReal.ofReal Kzr := by
      rw [hζnorm, hsumZ,
        ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), htwoRp,
        ← ENNReal.ofReal_mul hsqrtZζ]
    have hzFluctProd : eLpNorm zPair 2 μprod ≤
        ENNReal.ofReal Kzr * eLpNorm
          (fun y : GKEK.Pos d × GKEK.Pos d => G (GKEK.Phase.mk y.1 y.2)) 2 μprod := by
      change eLpNorm zPair 2 ((volume.restrict Qq).prod (volume.restrict Qp)) ≤
        ENNReal.ofReal Kzr * eLpNorm
          (fun y : GKEK.Pos d × GKEK.Pos d => G (GKEK.Phase.mk y.1 y.2)) 2
          ((volume.restrict Qq).prod (volume.restrict Qp))
      rw [Measure.prod_restrict Qq Qp]
      have hzFluctVol := hzFluct
      rw [Measure.volume_eq_prod] at hzFluctVol
      simpa [zPair, aPair, up, ζ, hfluctCoeff] using hzFluctVol
    have hzTop : eLpNorm z 2 μD ≠ ⊤ := by
      rw [hzNormEq]
      exact hzPairProd.eLpNorm_ne_top
    have hGpairTop : eLpNorm
        (fun y : GKEK.Pos d × GKEK.Pos d => G (GKEK.Phase.mk y.1 y.2)) 2 μprod ≠ ⊤ :=
      hGpairProd.eLpNorm_ne_top
    have hGtop : eLpNorm G 2 μD ≠ ⊤ := by
      rw [hGNormEq]
      exact hGpairTop
    have hs₁nonneg : 0 ≤ s₁ := by dsimp [s₁]; positivity
    have hs₂nonneg : 0 ≤ s₂ := by dsimp [s₂]; positivity
    have hs₁leN : s₁ ≤ N := by
      dsimp [s₁, N]
      have hdcast : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
      nlinarith only [hdcast]
    have hs₂leN : s₂ ≤ N := by
      dsimp [s₂, N]
      have hdcast : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
      nlinarith only [hdcast]
    have hscale : ∀ s : ℝ, 0 ≤ s → s ≤ N →
        (2 * r_p) ^ (-s) ≤ cside ^ (-s) * ℓ ^ (-N) := by
      intro s hs hsN
      have hbase : cside * ℓ ≤ 2 * r_p :=
        hrplo.trans (by nlinarith only [hrppos])
      have hsmall := Real.rpow_le_rpow_of_nonpos (mul_pos hside.1 hℓ)
        hbase (neg_nonpos.mpr hs)
      have hmul : (cside * ℓ) ^ (-s) = cside ^ (-s) * ℓ ^ (-s) := by
        rw [Real.mul_rpow hside.1.le hℓ.le]
      have hexp : ℓ ^ (-s) ≤ ℓ ^ (-N) :=
        Real.rpow_le_rpow_of_exponent_ge hℓ hℓle (by nlinarith only [hsN])
      calc
        (2 * r_p) ^ (-s) ≤ (cside * ℓ) ^ (-s) := hsmall
        _ = cside ^ (-s) * ℓ ^ (-s) := hmul
        _ ≤ cside ^ (-s) * ℓ ^ (-N) :=
          mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hside.1.le _)
    have hBpowScale : (2 * r_p) ^ ((d : ℝ) / 2) ≤ Bpow := by
      have hexpnonneg : 0 ≤ (d : ℝ) / 2 := by positivity
      have hbase : 2 * r_p ≤ 2 * Cside :=
        mul_le_mul_of_nonneg_left hrpUpper (by norm_num)
      have h₁ := Real.rpow_le_rpow (by positivity) hbase hexpnonneg
      have h₂ := Real.rpow_le_rpow (by positivity) (le_max_right 1 (2 * Cside))
        hexpnonneg
      have hdcast : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
      have h₃ : (max 1 (2 * Cside)) ^ ((d : ℝ) / 2) ≤
          (max 1 (2 * Cside)) ^ (d : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le (le_max_left 1 (2 * Cside))
        nlinarith only [hdcast]
      have h₄ : (max 1 (2 * Cside)) ^ (d : ℝ) = Bpow := by
        simp [Bpow, Real.rpow_natCast]
      rw [← h₄]
      exact h₁.trans (h₂.trans h₃)
    have hAnonneg : 0 ≤ A := by
      dsimp [A, GKEK.Internal.Wells.bogovskiiA]
      apply mul_nonneg
      · apply mul_nonneg
        · exact ENNReal.toReal_nonneg
        · positivity
      · exact Real.sSup_nonneg (by
          intro z hz
          rcases hz with ⟨x, rfl⟩
          exact abs_nonneg _)
    have hrqUpper : r_q ≤ Cside := hrqhi.trans
      (mul_le_of_le_one_right hCsidepos.le hℓle)
    have hHkinScale :
        Real.sqrt (C₂ ^ 2 + (A * (2 * r_q)) ^ 2) ≤ Hkin := by
      dsimp [Hkin]
      apply Real.sqrt_le_sqrt
      have hprod : A * (2 * r_q) ≤ A * (2 * Cside) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hrqUpper (by norm_num)) hAnonneg
      have hprodNonneg : 0 ≤ A * (2 * r_q) := by positivity
      have hsquare : (A * (2 * r_q)) ^ 2 ≤ (A * (2 * Cside)) ^ 2 := by
        nlinarith only [hprod, hprodNonneg]
      exact add_le_add le_rfl hsquare
    have hPnonneg : 0 ≤ P := by
      dsimp [P]
      simpa [Qp, hQpHalf] using hQpData.2.2.2.1
    let ζj : Fin d → GKEK.Pos d → ℝ := fun j p =>
      -fderiv ℝ ζ p (EuclideanSpace.single j 1)
    let Mmoment : Fin d → Fin d → GKEK.Pos d → ℝ := fun i j q =>
      ∫ p in Qp, p.ofLp i * ζj j p * z (GKEK.Phase.mk q p) ∂volume
    let Nmoment : Fin d → GKEK.Pos d → ℝ := fun j q =>
      ∫ p in Qp,
        inner ℝ (ζj j p • (gradient U q + γ • p) +
          (γ * ε) • gradient (ζj j) p) (G (GKEK.Phase.mk q p)) ∂volume
    let Smoment : Fin d → GKEK.Pos d → ℝ := fun j q =>
      ∫ p in Qp, rzero (GKEK.Phase.mk q p) * ζj j p ∂volume
    let Mvec : GKEK.Pos d → ℝ := fun q =>
      Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (Mmoment i j q) ^ 2)
    let Nvec : GKEK.Pos d → ℝ := fun q =>
      Real.sqrt (∑ j : Fin d, (Nmoment j q) ^ 2)
    let Svec : GKEK.Pos d → ℝ := fun q =>
      Real.sqrt (∑ j : Fin d, (Smoment j q) ^ 2)
    let U0 : ℝ :=
      (eLpNorm (fun q : GKEK.Pos d => ‖gradient U q‖) (⊤ : ℝ≥0∞) μq).toReal
    let MrawCoeff : ℝ := P * Z₁ * (2 * r_p) ^ (-(d : ℝ) / 2 - 1)
    let NrawCoeff : ℝ := (U0 + γ * P) * Z₁ * (2 * r_p) ^ (-(d : ℝ) / 2 - 1) +
      γ * Z₂ * (2 * r_p) ^ (-(d : ℝ) / 2 - 2)
    have hU0nonneg : 0 ≤ U0 := by dsimp [U0]; positivity
    have hMraw' : eLpNorm Mvec 2 μq ≤
        ENNReal.ofReal MrawCoeff * eLpNorm z 2 μD := by
      simpa [Mvec, Mmoment, ζj, MrawCoeff, P, Z₁, μq, μD, D, Qq, Qp,
        ζ, z, a, GKEK.Internal.Wells.phaseProductCube] using hMraw
    have hNraw' : eLpNorm Nvec 2 μq ≤
        ENNReal.ofReal NrawCoeff * eLpNorm G 2 μD := by
      simpa [Nvec, Nmoment, ζj, NrawCoeff, U0, P, Z₁, Z₂, μq, μD, D,
        Qq, Qp, ζ, z, a, GKEK.Internal.Wells.phaseProductCube] using hNraw
    have hSzero : eLpNorm Svec 2 μq = 0 := by
      simp [Svec, Smoment, rzero]
    have hkineticBound' :
        (eLpNorm (fun x : GKEK.Phase d => f x - c₀) 2 μD).toReal ≤
          (eLpNorm z 2 μD).toReal +
            (2 * r_p) ^ ((d : ℝ) / 2) *
              Real.sqrt (C₂ ^ 2 + (A * (2 * r_q)) ^ 2) *
                ((eLpNorm Mvec 2 μq).toReal + (eLpNorm Nvec 2 μq).toReal +
                  (eLpNorm Svec 2 μq).toReal) := by
      simpa [Mvec, Nvec, Svec, Mmoment, Nmoment, Smoment, ζj,
        μq, μD, D, Qq, Qp, ζ, z, a] using hkineticBound
    have hexp₁ : -(d : ℝ) / 2 - 1 = -s₁ := by dsimp [s₁]; ring
    have hexp₂ : -(d : ℝ) / 2 - 2 = -s₂ := by dsimp [s₂]; ring
    have hpow₁ : (2 * r_p) ^ (-(d : ℝ) / 2 - 1) ≤
        cside ^ (-s₁) * ℓ ^ (-N) := by
      rw [hexp₁]
      exact hscale s₁ hs₁nonneg hs₁leN
    have hpow₂ : (2 * r_p) ^ (-(d : ℝ) / 2 - 2) ≤
        cside ^ (-s₂) * ℓ ^ (-N) := by
      rw [hexp₂]
      exact hscale s₂ hs₂nonneg hs₂leN
    let MscaleCoeff : ℝ := P₀ * Z₁ * cside ^ (-s₁)
    let NscaleCoeff : ℝ := (M + γ * P₀) * Z₁ * cside ^ (-s₁) +
      γ * Z₂ * cside ^ (-s₂)
    have hMrawCoeffNonneg : 0 ≤ MrawCoeff := by
      dsimp [MrawCoeff]
      positivity
    have hNrawCoeffNonneg : 0 ≤ NrawCoeff := by
      dsimp [NrawCoeff]
      apply add_nonneg
      · exact mul_nonneg (mul_nonneg
          (add_nonneg hU0nonneg (mul_nonneg hγ.le hPnonneg)) hZ₁)
          (Real.rpow_nonneg (by positivity) _)
      · exact mul_nonneg (mul_nonneg hγ.le hZ₂)
          (Real.rpow_nonneg (by positivity) _)
    have hMcoeffOrder : MrawCoeff ≤ MscaleCoeff * ℓ ^ (-N) := by
      dsimp [MrawCoeff, MscaleCoeff]
      calc
        P * Z₁ * (2 * r_p) ^ (-(d : ℝ) / 2 - 1) ≤
            P₀ * Z₁ * (2 * r_p) ^ (-(d : ℝ) / 2 - 1) := by
          apply mul_le_mul_of_nonneg_right
          · exact mul_le_mul_of_nonneg_right hPupper hZ₁
          · exact Real.rpow_nonneg (by positivity) _
        _ ≤ P₀ * Z₁ * (cside ^ (-s₁) * ℓ ^ (-N)) := by
          exact mul_le_mul_of_nonneg_left hpow₁ (by positivity)
        _ = P₀ * Z₁ * cside ^ (-s₁) * ℓ ^ (-N) := by ring
    have hU0bound' : U0 ≤ M := by
      change (eLpNorm (fun q : GKEK.Pos d => ‖gradient U q‖)
        (⊤ : ℝ≥0∞) μq).toReal ≤ M
      exact hU0bound
    have hU0Pbound : U0 + γ * P ≤ M + γ * P₀ :=
      add_le_add hU0bound' (mul_le_mul_of_nonneg_left hPupper hγ.le)
    have h2rpnonneg : 0 ≤ 2 * r_p := le_of_lt (mul_pos (by norm_num) hrppos)
    have hrawpow₁nonneg : 0 ≤ (2 * r_p) ^ (-(d : ℝ) / 2 - 1) :=
      Real.rpow_nonneg h2rpnonneg _
    have hrawpow₂nonneg : 0 ≤ (2 * r_p) ^ (-(d : ℝ) / 2 - 2) :=
      Real.rpow_nonneg h2rpnonneg _
    have hNpowfirst : (U0 + γ * P) * Z₁ * (2 * r_p) ^ (-(d : ℝ) / 2 - 1) ≤
        (M + γ * P₀) * Z₁ * (2 * r_p) ^ (-(d : ℝ) / 2 - 1) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hU0Pbound hZ₁) hrawpow₁nonneg
    have hNcoeffOrder : NrawCoeff ≤ NscaleCoeff * ℓ ^ (-N) := by
      dsimp [NrawCoeff, NscaleCoeff]
      calc
        (U0 + γ * P) * Z₁ * (2 * r_p) ^ (-(d : ℝ) / 2 - 1) +
            γ * Z₂ * (2 * r_p) ^ (-(d : ℝ) / 2 - 2) ≤
          (M + γ * P₀) * Z₁ * (2 * r_p) ^ (-(d : ℝ) / 2 - 1) +
            γ * Z₂ * (2 * r_p) ^ (-(d : ℝ) / 2 - 2) := by
          exact add_le_add hNpowfirst le_rfl
        _ ≤ (M + γ * P₀) * Z₁ * (cside ^ (-s₁) * ℓ ^ (-N)) +
              γ * Z₂ * (cside ^ (-s₂) * ℓ ^ (-N) ) := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left hpow₁
              (mul_nonneg (add_nonneg hMnonneg (mul_nonneg hγ.le hP₀nonneg)) hZ₁))
            (mul_le_mul_of_nonneg_left hpow₂ (mul_nonneg hγ.le hZ₂))
        _ = ((M + γ * P₀) * Z₁ * cside ^ (-s₁) +
              γ * Z₂ * cside ^ (-s₂)) * ℓ ^ (-N) := by
          calc
            _ = ((M + γ * P₀) * Z₁ * cside ^ (-s₁)) * ℓ ^ (-N) +
                (γ * Z₂ * cside ^ (-s₂)) * ℓ ^ (-N) := by ring
            _ = _ := by ring
    have hzFluctReal : (eLpNorm z 2 μD).toReal ≤
        Kz * (eLpNorm G 2 μD).toReal := by
      have hreal := kineticCsPolyToRealBound hKzr hGpairTop hzFluctProd
      have hreal' : (eLpNorm z 2 μD).toReal ≤
          Kzr * (eLpNorm G 2 μD).toReal := by
        simpa only [hzNormEq, hGNormEq] using hreal
      have hKzrLe : Kzr ≤ Kz := by
        dsimp [Kzr, Kz]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hrpUpper (by norm_num)) hsqrtZζ
      exact hreal'.trans (mul_le_mul_of_nonneg_right hKzrLe
        (ENNReal.toReal_nonneg))
    have hMreal : (eLpNorm Mvec 2 μq).toReal ≤
        MscaleCoeff * ℓ ^ (-N) * (eLpNorm z 2 μD).toReal := by
      have hrawReal := kineticCsPolyToRealBound hMrawCoeffNonneg hzTop hMraw'
      exact hrawReal.trans (mul_le_mul_of_nonneg_right hMcoeffOrder
        (ENNReal.toReal_nonneg))
    have hNreal : (eLpNorm Nvec 2 μq).toReal ≤
        NscaleCoeff * ℓ ^ (-N) * (eLpNorm G 2 μD).toReal := by
      have hrawReal := kineticCsPolyToRealBound hNrawCoeffNonneg hGtop hNraw'
      exact hrawReal.trans (mul_le_mul_of_nonneg_right hNcoeffOrder
        (ENNReal.toReal_nonneg))
    let gReal : ℝ := (eLpNorm G 2 μD).toReal
    let ellPow : ℝ := ℓ ^ (-N)
    let combinedCoeff : ℝ := MscaleCoeff * Kz + NscaleCoeff
    let finalCoeff : ℝ := Bpow * Hkin * combinedCoeff
    have hMscaleNonneg : 0 ≤ MscaleCoeff := by
      dsimp [MscaleCoeff]
      exact mul_nonneg (mul_nonneg hP₀nonneg hZ₁) hs₁pos.le
    have hNscaleNonneg : 0 ≤ NscaleCoeff := by
      dsimp [NscaleCoeff]
      exact add_nonneg
        (mul_nonneg (mul_nonneg
          (add_nonneg hMnonneg (mul_nonneg hγ.le hP₀nonneg)) hZ₁) hs₁pos.le)
        (mul_nonneg hcoeff₂ hs₂pos.le)
    have hellPowNonneg : 0 ≤ ellPow := by dsimp [ellPow]; positivity
    have hellPowOne : 1 ≤ ellPow := by
      dsimp [ellPow]
      rw [← Real.rpow_zero ℓ]
      exact Real.rpow_le_rpow_of_exponent_ge hℓ hℓle (by linarith [hNnonneg])
    have hgRealNonneg : 0 ≤ gReal := by dsimp [gReal]; positivity
    have hMconverted : (eLpNorm Mvec 2 μq).toReal ≤
        MscaleCoeff * Kz * ellPow * gReal := by
      have hscaleNonneg : 0 ≤ MscaleCoeff * ellPow :=
        mul_nonneg hMscaleNonneg hellPowNonneg
      calc
        (eLpNorm Mvec 2 μq).toReal ≤
            MscaleCoeff * ellPow * (eLpNorm z 2 μD).toReal := hMreal
        _ ≤ MscaleCoeff * ellPow * (Kz * gReal) :=
          mul_le_mul_of_nonneg_left hzFluctReal hscaleNonneg
        _ = MscaleCoeff * Kz * ellPow * gReal := by ring
    have hNconverted : (eLpNorm Nvec 2 μq).toReal ≤
        NscaleCoeff * ellPow * gReal := by
      change (eLpNorm Nvec 2 μq).toReal ≤
        NscaleCoeff * ℓ ^ (-N) * (eLpNorm G 2 μD).toReal
      exact hNreal
    have hSreal : (eLpNorm Svec 2 μq).toReal = 0 := by
      rw [hSzero]
      simp
    have hmomentSum :
        (eLpNorm Mvec 2 μq).toReal + (eLpNorm Nvec 2 μq).toReal +
            (eLpNorm Svec 2 μq).toReal ≤ combinedCoeff * ellPow * gReal := by
      rw [hSreal]
      dsimp [combinedCoeff, ellPow]
      calc
        (eLpNorm Mvec 2 μq).toReal + (eLpNorm Nvec 2 μq).toReal + 0 =
            (eLpNorm Mvec 2 μq).toReal + (eLpNorm Nvec 2 μq).toReal := by simp
        _ ≤ MscaleCoeff * Kz * ℓ ^ (-N) * gReal +
              NscaleCoeff * ℓ ^ (-N) * gReal := add_le_add hMconverted hNconverted
        _ = (MscaleCoeff * Kz + NscaleCoeff) * ℓ ^ (-N) * gReal := by ring
    have hpref : (2 * r_p) ^ ((d : ℝ) / 2) *
        Real.sqrt (C₂ ^ 2 + (A * (2 * r_q)) ^ 2) ≤ Bpow * Hkin := by
      calc
        _ ≤ Bpow * Real.sqrt (C₂ ^ 2 + (A * (2 * r_q)) ^ 2) :=
          mul_le_mul_of_nonneg_right hBpowScale (Real.sqrt_nonneg _)
        _ ≤ Bpow * Hkin := mul_le_mul_of_nonneg_left hHkinScale hBpow.le
    have hsumNonneg : 0 ≤
        (eLpNorm Mvec 2 μq).toReal + (eLpNorm Nvec 2 μq).toReal +
          (eLpNorm Svec 2 μq).toReal := by
      exact add_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        ENNReal.toReal_nonneg
    have hkineticScaled :
        (2 * r_p) ^ ((d : ℝ) / 2) *
          Real.sqrt (C₂ ^ 2 + (A * (2 * r_q)) ^ 2) *
          ((eLpNorm Mvec 2 μq).toReal + (eLpNorm Nvec 2 μq).toReal +
            (eLpNorm Svec 2 μq).toReal) ≤ finalCoeff * ellPow * gReal := by
      dsimp [finalCoeff]
      calc
        _ ≤ Bpow * Hkin *
            ((eLpNorm Mvec 2 μq).toReal + (eLpNorm Nvec 2 μq).toReal +
              (eLpNorm Svec 2 μq).toReal) :=
          mul_le_mul_of_nonneg_right hpref hsumNonneg
        _ ≤ Bpow * Hkin * (combinedCoeff * ellPow * gReal) :=
          mul_le_mul_of_nonneg_left hmomentSum (mul_nonneg hBpow.le hHkin)
        _ = Bpow * Hkin * combinedCoeff * ellPow * gReal := by ring
    have hrough : (eLpNorm (fun x : GKEK.Phase d => f x - c₀) 2 μD).toReal ≤
        Kz * gReal + finalCoeff * ellPow * gReal := by
      calc
        _ ≤ (eLpNorm z 2 μD).toReal +
            (2 * r_p) ^ ((d : ℝ) / 2) *
              Real.sqrt (C₂ ^ 2 + (A * (2 * r_q)) ^ 2) *
              ((eLpNorm Mvec 2 μq).toReal + (eLpNorm Nvec 2 μq).toReal +
                (eLpNorm Svec 2 μq).toReal) := hkineticBound'
        _ ≤ Kz * gReal + finalCoeff * ellPow * gReal :=
          add_le_add hzFluctReal hkineticScaled
    have hcombinedEq : combinedCoeff =
        (P₀ * Z₁ * Kz + (M + γ * P₀) * Z₁) * cside ^ (-s₁) +
          γ * Z₂ * cside ^ (-s₂) := by
      dsimp [combinedCoeff, MscaleCoeff, NscaleCoeff]
      ring
    have hCoeffLe : Kz + finalCoeff ≤ C := by
      rw [show finalCoeff = Bpow * Hkin * combinedCoeff by rfl, hcombinedEq]
      dsimp [C]
      linarith
    have hKzScale : Kz * gReal ≤ Kz * ellPow * gReal := by
      have hKzCoeff : Kz ≤ Kz * ellPow := by
        calc
          Kz = Kz * 1 := by ring
          _ ≤ Kz * ellPow := mul_le_mul_of_nonneg_left hellPowOne hKz
      calc
        Kz * gReal ≤ (Kz * ellPow) * gReal :=
          mul_le_mul_of_nonneg_right hKzCoeff hgRealNonneg
        _ = Kz * ellPow * gReal := by rfl
    have hroughFinal :
        Kz * gReal + finalCoeff * ellPow * gReal ≤ C * ellPow * gReal := by
      calc
        _ ≤ Kz * ellPow * gReal + finalCoeff * ellPow * gReal :=
          add_le_add hKzScale le_rfl
        _ = (Kz + finalCoeff) * ellPow * gReal := by ring
        _ = (Kz + finalCoeff) * (ellPow * gReal) := by ring
        _ ≤ C * (ellPow * gReal) :=
          mul_le_mul_of_nonneg_right hCoeffLe
            (mul_nonneg hellPowNonneg hgRealNonneg)
        _ = C * ellPow * gReal := by ring
    have hmainL2 : (eLpNorm (fun x : GKEK.Phase d => f x - c₀) 2 μD).toReal ≤
        C_Q * gReal := by
      calc
        _ ≤ Kz * gReal + finalCoeff * ellPow * gReal := hrough
        _ ≤ C * ellPow * gReal := hroughFinal
        _ = C_Q * gReal := by simp [C_Q, ellPow]
    have hfD : MemLp f 2 μD := by simpa [μD, D] using hf
    have hGD : MemLp G 2 μD := by simpa [μD, D] using hG
    have hfc : MemLp (fun x : GKEK.Phase d => f x - c₀) 2 μD :=
      hfD.sub (memLp_const c₀)
    have haverage : ⨍ x in D, f x ∂volume = ⨍ x, f x ∂μD := by
      rfl
    have hvariance :
        (∫ x in D, |f x - ⨍ y in D, f y ∂volume| ^ 2) ≤
          ∫ x in D, |f x - c₀| ^ 2 := by
      have h := kineticCsPolyAverageMinimizes f hfD c₀
      simpa [μD, D, haverage, Real.norm_eq_abs, sq_abs] using h
    calc
      Real.sqrt (∫ x in D, |f x - ⨍ y in D, f y ∂volume| ^ 2) ≤
          Real.sqrt (∫ x in D, |f x - c₀| ^ 2) := Real.sqrt_le_sqrt hvariance
      _ = (eLpNorm (fun x : GKEK.Phase d => f x - c₀) 2 μD).toReal := by
        symm
        simpa [μD, D, Real.norm_eq_abs, sq_abs] using kineticCsPolyLpNormToSqrt hfc
      _ ≤ C_Q * gReal := hmainL2
      _ = C_Q * Real.sqrt (∫ x in D, ‖G x‖ ^ 2) := by
        rw [← kineticCsPolyLpNormToSqrt hGD]

end GKEK.Internal.Diffusive

end
