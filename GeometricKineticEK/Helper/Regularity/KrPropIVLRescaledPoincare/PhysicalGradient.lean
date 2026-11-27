/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.Defs
public import GeometricKineticEK.Helper.Regularity.KrPropIVLGradientSplit
public import GeometricKineticEK.Helper.Regularity.KrEqSub.PairingsIntegrableOn
public import GeometricKineticEK.Helper.Regularity.KrEqSub.TransportPairingIntegrable

/-! # Physical weak gradient on an IVL cylinder -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Regularity

private theorem ivlPGCylinderMeasurable {d : ℕ} (s : ℝ) (hs : 0 < s) :
    MeasurableSet (GKEK.kineticCylinder (d := d) s hs
      (0, GKEK.Phase.mk 0 0)) := by
  simp only [GKEK.kineticCylinder, Set.ofPred_and]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt (by fun_prop [GKEK.Phase.q]) measurable_const).inter
        (measurableSet_lt (by fun_prop [GKEK.Phase.p]) measurable_const)))

private theorem ivlPGOpenCylinderOpen {d : ℕ} (s : ℝ) (hs : 0 < s) :
    IsOpen (GKEK.kineticOpenCylinder (d := d) s hs
      (0, GKEK.Phase.mk 0 0)) := by
  simp only [GKEK.kineticOpenCylinder, Set.ofPred_and]
  have hq0 : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Continuous (fun z : ℝ × GKEK.Phase d =>
      (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)) z.2)
    exact (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous.comp continuous_snd
  have hp0 : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × GKEK.Phase d =>
      (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)) z.2)
    exact (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous.comp continuous_snd
  have htime : Continuous (fun z : ℝ × GKEK.Phase d => z.1 - (0 : ℝ)) :=
    continuous_fst.sub continuous_const
  have hqv : Continuous (fun z : ℝ × GKEK.Phase d =>
      z.2.q - (GKEK.Phase.mk 0 0).q -
        (z.1 - 0) • (GKEK.Phase.mk 0 0).p) :=
    (hq0.sub continuous_const).sub (htime.smul continuous_const)
  have hpv : Continuous (fun z : ℝ × GKEK.Phase d =>
      z.2.p - (GKEK.Phase.mk 0 0).p) := hp0.sub continuous_const
  have hq : Continuous (fun z : ℝ × GKEK.Phase d =>
      ‖z.2.q - (GKEK.Phase.mk 0 0).q -
        (z.1 - 0) • (GKEK.Phase.mk 0 0).p‖) := continuous_norm.comp hqv
  have hp : Continuous (fun z : ℝ × GKEK.Phase d =>
      ‖z.2.p - (GKEK.Phase.mk 0 0).p‖) := continuous_norm.comp hpv
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt hq continuous_const).inter (isOpen_lt hp continuous_const)))

private theorem ivlPGTopFaceNull {d : ℕ} :
    volume {z : ℝ × GKEK.Phase d | z.1 = 0} = 0 := by
  rw [Measure.volume_eq_prod]
  rw [show {z : ℝ × GKEK.Phase d | z.1 = 0} = ({0} : Set ℝ) ×ˢ Set.univ by
    ext z
    simp]
  rw [Measure.prod_prod]
  simp

private theorem ivlPGGradientEqOnClosedCylinder {d : ℕ}
    (s : ℝ) (hs : 0 < s)
    (hU : IsOpen (GKEK.kineticOpenCylinder (d := d) s hs
      (0, GKEK.Phase.mk 0 0)))
    {f : ℝ × GKEK.Phase d → ℝ} {G₁ G₂ : ℝ × GKEK.Phase d → GKEK.Pos d}
    (hG₁ : GKEK.HasWeakMomentumGradientSpacetimeOn
      (GKEK.kineticOpenCylinder s hs (0, GKEK.Phase.mk 0 0)) f G₁)
    (hG₂ : GKEK.HasWeakMomentumGradientSpacetimeOn
      (GKEK.kineticOpenCylinder s hs (0, GKEK.Phase.mk 0 0)) f G₂) :
    G₁ =ᵐ[volume.restrict (GKEK.kineticCylinder s hs
      (0, GKEK.Phase.mk 0 0))] G₂ := by
  let Q := GKEK.kineticCylinder (d := d) s hs (0, GKEK.Phase.mk 0 0)
  let U := GKEK.kineticOpenCylinder (d := d) s hs (0, GKEK.Phase.mk 0 0)
  have hQmeas : MeasurableSet Q := by
    simpa [Q] using ivlPGCylinderMeasurable s hs
  have hUmeas : MeasurableSet U := hU.measurableSet
  have hEqU : G₁ =ᵐ[volume.restrict U] G₂ :=
    GKEK.Internal.Regularity.ivlSplitWeakGradientUnique hU hG₁ hG₂
  have hEqU' : ∀ᵐ z ∂volume, z ∈ U → G₁ z = G₂ z :=
    (ae_restrict_iff' hUmeas).1 hEqU
  have hnotTop : ∀ᵐ z : ℝ × GKEK.Phase d ∂volume, z.1 ≠ 0 := by
    rw [ae_iff]
    simpa using (ivlPGTopFaceNull (d := d))
  apply (ae_restrict_iff' hQmeas).2
  filter_upwards [hnotTop, hEqU'] with z hztop hzEq
  intro hzQ
  have hzQ' : -s ^ 2 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.q‖ < s ^ 3 ∧ ‖z.2.p‖ < s := by
    simpa [Q, GKEK.kineticCylinder, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p] using hzQ
  have htime : z.1 < 0 := lt_of_le_of_ne hzQ'.2.1 hztop
  have hzU : z ∈ U := by
    simpa [U, GKEK.kineticOpenCylinder, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p] using
        ⟨hzQ'.1, htime, hzQ'.2.2.1, hzQ'.2.2.2⟩
  exact hzEq hzU

/-- The rescaled poincare step in the proof of the kinetic intermediate value lemma: the supplied
physical momentum-gradient representative is the one used by the cylinder Sobolev bound and weak
subsolution inequality. -/
theorem ivlCylinderUseWeakGradient {d : ℕ}
    (lam Λ : ℝ) (s : ℝ) (hs : 0 < s)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (f : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d) :
    let Q := GKEK.kineticCylinder s hs (0, GKEK.Phase.mk 0 0)
    let U := GKEK.kineticOpenCylinder s hs (0, GKEK.Phase.mk 0 0)
    GKEK.IsKineticCylinderH s hs (0, GKEK.Phase.mk 0 0) f →
    GKEK.Internal.Regularity.CoefficientClass lam Λ A B (fun _ => 0) →
    GKEK.IsWeakSubsolution U A B (fun _ => 0) f →
    GKEK.HasWeakMomentumGradientSpacetimeOn U f G →
    MemLp G 2 (volume.restrict Q) ∧
      GKEK.WeakSubsolutionWithGradient U A B (fun _ => 0) f G := by
  dsimp only
  intro hH hcoef hsub hG
  let Q := GKEK.kineticCylinder (d := d) s hs (0, GKEK.Phase.mk 0 0)
  let U := GKEK.kineticOpenCylinder (d := d) s hs (0, GKEK.Phase.mk 0 0)
  have hUopen : IsOpen U := by
    simpa [U] using ivlPGOpenCylinderOpen s hs
  rcases hH with ⟨GH, _hfL2, hGHL2, hGH⟩
  rcases hsub with ⟨Gsub, hGsub, hineq⟩
  have hEqQ := ivlPGGradientEqOnClosedCylinder s hs hUopen hGH hG
  have hGL2 : MemLp G 2 (volume.restrict Q) :=
    (memLp_congr_ae hEqQ).1 hGHL2
  have hEqSub : Gsub =ᵐ[volume.restrict U] G :=
    GKEK.Internal.Regularity.ivlSplitWeakGradientUnique hUopen hGsub hG
  refine ⟨hGL2, hG, ?_⟩
  intro φ hφ hφU hφnonneg
  have hφcompact : IsCompact (tsupport φ) := by
    simpa [HasCompactSupport] using hφ.2
  have hfTest : MemLp f 2 (volume.restrict (tsupport φ)) :=
    hGsub.2.2.1 (tsupport φ) hφcompact hφU
  have hGsubTest : MemLp Gsub 2 (volume.restrict (tsupport φ)) :=
    hGsub.2.2.2.1 (tsupport φ) hφcompact hφU
  have _htransport :=
    GKEK.Internal.Regularity.subsolutionTransportPairingIntegrable f φ hφ hfTest
  have hpairings := GKEK.Internal.Regularity.subsolutionPairingsIntegrableOn
    lam Λ A B (fun _ => 0) hcoef Gsub φ hφ hGsubTest
  have hdiff :
      ∫ z in U, inner ℝ (A z (G z)) (GKEK.gradP φ z) ∂volume =
        ∫ z in U, inner ℝ (A z (Gsub z)) (GKEK.gradP φ z) ∂volume := by
    apply integral_congr_ae
    filter_upwards [hEqSub] with z hz
    simp [hz]
  have hdrift :
      ∫ z in U, (inner ℝ (B z) (G z) + 0) * φ z ∂volume =
        ∫ z in U, (inner ℝ (B z) (Gsub z) + 0) * φ z ∂volume := by
    apply integral_congr_ae
    filter_upwards [hEqSub] with z hz
    simp [hz]
  have h := hineq φ hφ hφU hφnonneg
  rw [← hdiff, ← hdrift] at h
  simpa [Pi.zero_apply, add_zero] using h

end GKEK.Internal.Regularity

end
