/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.MomentumSobolev
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Differences of spacetime weak momentum gradients
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace GKEK.Internal.Cauchy

variable {d : ℕ}

private theorem comparisonDifferenceMomentumPartialContDiff
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (i : Fin d) :
    ContDiff ℝ ∞ (fun z => GKEK.spacetimeMomentumPartial ψ i z) := by
  let f : (ℝ × Phase d) → Pos d → ℝ := fun z p =>
    ψ (z.1, Phase.mk z.2.q p)
  have hq : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.q) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
      (WithLp.ofLp z.2).1)
    exact WithLp.contDiff_ofLp.fst.comp (by fun_prop)
  have hq' : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => z.1.2.q) := hq.comp (by fun_prop)
  have hpair : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => (z.1.2.q, z.2)) := hq'.prodMk (by fun_prop)
  have hphase : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => Phase.mk z.1.2.q z.2) := by
    change ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => WithLp.toLp 2 (z.1.2.q, z.2))
    exact WithLp.contDiff_toLp.comp hpair
  have hmap : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => (z.1.1, Phase.mk z.1.2.q z.2)) := by
    exact (contDiff_fst.comp contDiff_fst).prodMk hphase
  have hjoint : ContDiff ℝ ∞ (Function.uncurry f) := hψ.comp hmap
  have hp : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.p) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
      (WithLp.ofLp z.2).2)
    exact WithLp.contDiff_ofLp.snd.comp (by fun_prop)
  have hk : ContDiff ℝ ∞
      (fun _ : ℝ × Phase d => EuclideanSpace.single i (1 : ℝ)) := contDiff_const
  have hpartial := hjoint.fderiv_apply hp hk (by simp)
  simpa [GKEK.spacetimeMomentumPartial, f] using hpartial

private theorem comparisonDifferenceMomentumPartialZeroOutside
    (ψ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) (i : Fin d)
    (hz : z ∉ tsupport ψ) :
    GKEK.spacetimeMomentumPartial ψ i z = 0 := by
  let slice : Pos d → ℝ := fun p => ψ (z.1, Phase.mk z.2.q p)
  have hpair : ContDiff ℝ ∞ (fun p : Pos d => (z.2.q, p)) :=
    contDiff_const.prodMk contDiff_id
  have hphase : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk z.2.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
    exact WithLp.contDiff_toLp.comp hpair
  have hmap : Continuous (fun p : Pos d => (z.1, Phase.mk z.2.q p)) :=
    continuous_const.prodMk hphase.continuous
  have hslice : z.2.p ∉ tsupport slice := by
    intro hp
    have hpull : z.2.p ∈
        (fun p : Pos d => (z.1, Phase.mk z.2.q p)) ⁻¹' tsupport ψ :=
      tsupport_comp_subset_preimage ψ hmap hp
    have hmk : Phase.mk z.2.q z.2.p = z.2 := by
      apply (WithLp.equiv 2 (Pos d × Pos d)).injective
      apply Prod.ext
      · simp [Phase.mk, Phase.q, Phase.p, WithLp.equiv_apply, WithLp.ofLp_fst]
      · simp [Phase.mk, Phase.q, Phase.p, WithLp.equiv_apply, WithLp.ofLp_snd]
    exact hz (by simpa [hmk] using hpull)
  change fderiv ℝ slice z.2.p (EuclideanSpace.single i 1) = 0
  rw [fderiv_of_notMem_tsupport ℝ hslice]
  simp

private theorem comparisonDifferenceMomentumPartialTsupport
    (ψ : ℝ × Phase d → ℝ) (i : Fin d) :
    tsupport (fun z => GKEK.spacetimeMomentumPartial ψ i z) ⊆ tsupport ψ := by
  change closure (Function.support fun z => GKEK.spacetimeMomentumPartial ψ i z) ⊆ _
  apply closure_minimal
  · intro z hz
    by_contra hzψ
    have hzero := comparisonDifferenceMomentumPartialZeroOutside ψ z i hzψ
    have hne : GKEK.spacetimeMomentumPartial ψ i z ≠ 0 := by
      simpa [Function.mem_support] using hz
    exact hne hzero
  · exact isClosed_tsupport (f := ψ)

set_option linter.style.haveILetI false in
private theorem comparisonDifferenceMomentumLocallyIntegrable
    {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (D : Set (ℝ × Phase d)) (hD : IsOpen D) (f : ℝ × Phase d → β)
    (hf : LocallyMemLpOn volume D f) : LocallyIntegrableOn f D volume := by
  rw [MeasureTheory.locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  letI instCauchyComparisonDifferenceMomentumFiniteRestrict :
      IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  exact (hf K hK hKD).integrable (by norm_num)

/-- The difference of two displayed spacetime weak momentum gradients is the weak momentum gradient
  of the difference (the comparison step in the proof of Lemma (ca:lem:pde-kinetic-evolution);
  weak-space convention). -/
theorem comparisonDifferenceMomentum
    {d : ℕ} (D : Set (ℝ × Phase d))
    (u v : ℝ × Phase d → ℝ) (G H : ℝ × Phase d → Pos d)
    (hu : HasWeakMomentumGradientSpacetimeOn D u G)
    (hv : HasWeakMomentumGradientSpacetimeOn D v H) :
    HasWeakMomentumGradientSpacetimeOn D (fun z => u z - v z)
      (fun z => G z - H z) := by
  rcases hu with ⟨hD, hGsm, huLoc, hGLoc, huWeak⟩
  rcases hv with ⟨_, hHsm, hvLoc, hHLoc, hvWeak⟩
  refine ⟨hD, hGsm.sub hHsm, ?_, ?_, ?_⟩
  · intro K hK hKD
    exact (huLoc K hK hKD).sub (hvLoc K hK hKD)
  · intro K hK hKD
    exact (hGLoc K hK hKD).sub (hHLoc K hK hKD)
  · intro ψ hψ hψD i
    let partialPsi : ℝ × Phase d → ℝ := fun z => GKEK.spacetimeMomentumPartial ψ i z
    let leftU : ℝ × Phase d → ℝ := fun z => u z * partialPsi z
    let leftV : ℝ × Phase d → ℝ := fun z => v z * partialPsi z
    let rightG : ℝ × Phase d → ℝ := fun z => G z i * ψ z
    let rightH : ℝ × Phase d → ℝ := fun z => H z i * ψ z
    have hpartialPsiCD : ContDiff ℝ ∞ partialPsi :=
      comparisonDifferenceMomentumPartialContDiff ψ hψ.1 i
    have hDlocU : LocallyIntegrableOn u D volume :=
      comparisonDifferenceMomentumLocallyIntegrable D hD u huLoc
    have hDlocV : LocallyIntegrableOn v D volume :=
      comparisonDifferenceMomentumLocallyIntegrable D hD v hvLoc
    have hDlocG : LocallyIntegrableOn G D volume :=
      comparisonDifferenceMomentumLocallyIntegrable D hD G hGLoc
    have hDlocH : LocallyIntegrableOn H D volume :=
      comparisonDifferenceMomentumLocallyIntegrable D hD H hHLoc
    have hleftULoc : LocallyIntegrableOn leftU D volume := by
      exact hDlocU.mul_continuousOn hpartialPsiCD.continuous.continuousOn hD.isLocallyClosed
    have hleftVLoc : LocallyIntegrableOn leftV D volume := by
      exact hDlocV.mul_continuousOn hpartialPsiCD.continuous.continuousOn hD.isLocallyClosed
    let eval : Pos d →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have hcoordG : LocallyIntegrableOn (fun z => G z i) D volume := by
      have h := eval.locallyIntegrableOn_comp hDlocG
      change LocallyIntegrableOn (fun z => eval (G z)) D volume at h
      exact h
    have hcoordH : LocallyIntegrableOn (fun z => H z i) D volume := by
      have h := eval.locallyIntegrableOn_comp hDlocH
      change LocallyIntegrableOn (fun z => eval (H z)) D volume at h
      exact h
    have hrightGLoc : LocallyIntegrableOn rightG D volume := by
      exact hcoordG.mul_continuousOn hψ.1.continuous.continuousOn hD.isLocallyClosed
    have hrightHLoc : LocallyIntegrableOn rightH D volume := by
      exact hcoordH.mul_continuousOn hψ.1.continuous.continuousOn hD.isLocallyClosed
    let K : Set (ℝ × Phase d) := tsupport ψ
    have hKcompact : IsCompact K := by
      simpa [K, HasCompactSupport] using hψ.2
    have hKD : K ⊆ D := by simpa [K] using hψD
    have hleftUOn : IntegrableOn leftU K volume :=
      hleftULoc.integrableOn_compact_subset hKD hKcompact
    have hleftVOn : IntegrableOn leftV K volume :=
      hleftVLoc.integrableOn_compact_subset hKD hKcompact
    have hrightGOn : IntegrableOn rightG K volume :=
      hrightGLoc.integrableOn_compact_subset hKD hKcompact
    have hrightHOn : IntegrableOn rightH K volume :=
      hrightHLoc.integrableOn_compact_subset hKD hKcompact
    have hleftUSupport : Function.support leftU ⊆ K := by
      change Function.support (fun z => u z * partialPsi z) ⊆ tsupport ψ
      exact (subset_tsupport _).trans
        (tsupport_mul_subset_right.trans (comparisonDifferenceMomentumPartialTsupport ψ i))
    have hleftVSupport : Function.support leftV ⊆ K := by
      change Function.support (fun z => v z * partialPsi z) ⊆ tsupport ψ
      exact (subset_tsupport _).trans
        (tsupport_mul_subset_right.trans (comparisonDifferenceMomentumPartialTsupport ψ i))
    have hrightGSupport : Function.support rightG ⊆ K := by
      change Function.support (fun z => G z i * ψ z) ⊆ tsupport ψ
      exact (subset_tsupport _).trans tsupport_mul_subset_right
    have hrightHSupport : Function.support rightH ⊆ K := by
      change Function.support (fun z => H z i * ψ z) ⊆ tsupport ψ
      exact (subset_tsupport _).trans tsupport_mul_subset_right
    have hleftUInt : IntegrableOn leftU D volume := by
      have hglobal : Integrable leftU volume :=
        (integrableOn_iff_integrable_of_support_subset hleftUSupport).mp hleftUOn
      exact hglobal.integrableOn
    have hleftVInt : IntegrableOn leftV D volume := by
      have hglobal : Integrable leftV volume :=
        (integrableOn_iff_integrable_of_support_subset hleftVSupport).mp hleftVOn
      exact hglobal.integrableOn
    have hrightGInt : IntegrableOn rightG D volume := by
      have hglobal : Integrable rightG volume :=
        (integrableOn_iff_integrable_of_support_subset hrightGSupport).mp hrightGOn
      exact hglobal.integrableOn
    have hrightHInt : IntegrableOn rightH D volume := by
      have hglobal : Integrable rightH volume :=
        (integrableOn_iff_integrable_of_support_subset hrightHSupport).mp hrightHOn
      exact hglobal.integrableOn
    have hrightSub :
        (fun z => (G z - H z) i * ψ z) = fun z => rightG z - rightH z := by
      funext z
      simp [rightG, rightH, sub_mul]
    calc
      ∫ z in D, (u z - v z) * GKEK.spacetimeMomentumPartial ψ i z ∂volume
          = (∫ z in D, leftU z ∂volume) - ∫ z in D, leftV z ∂volume := by
              rw [← integral_sub hleftUInt hleftVInt]
              apply integral_congr_ae
              filter_upwards with z
              simp [leftU, leftV, partialPsi, sub_mul]
      _ = (-∫ z in D, rightG z ∂volume) - (-∫ z in D, rightH z ∂volume) := by
              rw [huWeak ψ hψ hψD i, hvWeak ψ hψ hψD i]
      _ = -∫ z in D, (G z - H z) i * ψ z ∂volume := by
              rw [hrightSub, integral_sub hrightGInt hrightHInt]
              ring

end GKEK.Internal.Cauchy

end
