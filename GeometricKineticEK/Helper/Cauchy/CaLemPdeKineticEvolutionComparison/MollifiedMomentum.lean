/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison.ConvolutionDerivatives

/-!
# The weak momentum gradient of a mollification
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace GKEK.Internal.Cauchy

private theorem comparisonMollifiedMomentumPartialContDiff {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (i : Fin d) :
    ContDiff ℝ ∞ (fun z => spacetimeMomentumPartial ψ i z) := by
  let f : (ℝ × Phase d) → Pos d → ℝ := fun z p =>
    ψ (z.1, Phase.mk z.2.q p)
  have hq : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.q) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
      (WithLp.ofLp z.2).1)
    exact WithLp.contDiff_ofLp.fst.comp (by fun_prop)
  have hq' : ContDiff ℝ ∞ (fun z : (ℝ × Phase d) × Pos d => z.1.2.q) :=
    hq.comp (by fun_prop)
  have hpair : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => (z.1.2.q, z.2)) :=
    hq'.prodMk (by fun_prop)
  have hphase : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => Phase.mk z.1.2.q z.2) := by
    change ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => WithLp.toLp 2 (z.1.2.q, z.2))
    exact WithLp.contDiff_toLp.comp hpair
  have hmap : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => (z.1.1, Phase.mk z.1.2.q z.2)) :=
    (contDiff_fst.comp contDiff_fst).prodMk hphase
  have hjoint : ContDiff ℝ ∞ (Function.uncurry f) := hψ.comp hmap
  have hp : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.p) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
      (WithLp.ofLp z.2).2)
    exact WithLp.contDiff_ofLp.snd.comp (by fun_prop)
  have hk : ContDiff ℝ ∞
      (fun _ : ℝ × Phase d => EuclideanSpace.single i (1 : ℝ)) := contDiff_const
  have hpartial := hjoint.fderiv_apply hp hk (by simp)
  simpa [spacetimeMomentumPartial, f] using hpartial

private theorem comparisonMollifiedMomentumPartialZeroOutside {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) (i : Fin d)
    (hz : z ∉ tsupport ψ) : spacetimeMomentumPartial ψ i z = 0 := by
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
    have hpull := tsupport_comp_subset_preimage ψ hmap hp
    have hmk : (z.1, Phase.mk z.2.q z.2.p) = z := by
      apply Prod.ext
      · rfl
      · apply (WithLp.equiv 2 (Pos d × Pos d)).injective
        apply Prod.ext <;> simp [Phase.mk, Phase.q, Phase.p, WithLp.equiv_apply]
    exact hz (by simpa [slice, hmk] using hpull)
  change fderiv ℝ slice z.2.p (EuclideanSpace.single i 1) = 0
  rw [fderiv_of_notMem_tsupport ℝ hslice]
  simp

private theorem comparisonMollifiedMomentumPartialEqGradP {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) (i : Fin d) :
    spacetimeMomentumPartial ψ i z = gradP ψ z i := by
  unfold spacetimeMomentumPartial gradP
  calc
    fderiv ℝ (fun p : Pos d => ψ (z.1, Phase.mk z.2.q p)) z.2.p
        (EuclideanSpace.single i 1) =
      inner ℝ (gradient (fun p : Pos d => ψ (z.1, Phase.mk z.2.q p)) z.2.p)
        (EuclideanSpace.single i 1) := inner_gradient_left.symm
    _ = (gradient (fun p : Pos d => ψ (z.1, Phase.mk z.2.q p)) z.2.p) i := by
      rw [EuclideanSpace.inner_single_right]
      simp

private theorem comparisonMollifiedMomentumGradPContinuous {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) : Continuous (gradP ψ) := by
  change Continuous (fun z => WithLp.toLp 2 (fun i : Fin d => gradP ψ z i))
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
    (continuous_pi fun i =>
      (comparisonMollifiedMomentumPartialContDiff ψ hψ i).continuous.congr fun z =>
        comparisonMollifiedMomentumPartialEqGradP ψ z i)

private theorem comparisonMollifiedMomentumGradPHasCompactSupport {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψc : HasCompactSupport ψ) :
    HasCompactSupport (gradP ψ) := by
  apply HasCompactSupport.of_support_subset_isCompact hψc
  intro z hz
  by_contra hnot
  have hzero : gradP ψ z = 0 := by
    ext i
    rw [← comparisonMollifiedMomentumPartialEqGradP]
    exact comparisonMollifiedMomentumPartialZeroOutside ψ z i hnot
  have hzSupport : gradP ψ z ≠ 0 := by
    simpa only [Function.mem_support] using hz
  exact hzSupport hzero

/-- The comparison step in the proof of Lemma (ca:lem:pde-kinetic-evolution): convolution carries
the displayed weak momentum gradient through a compactly supported smooth kernel. -/
theorem comparisonMollifiedMomentum {d : ℕ}
    (D : Set (ℝ × Phase d)) (w : ℝ × Phase d → ℝ)
    (G : ℝ × Phase d → Pos d)
    (hw : HasWeakMomentumGradientSpacetimeOn D w G)
    (w₀ k : ℝ × Phase d → ℝ) (G₀ : ℝ × Phase d → Pos d)
    (hw₀ : Integrable w₀) (hG₀ : Integrable G₀)
    (hwEq : EqOn w₀ w D) (hGEq : EqOn G₀ G D)
    (hk : IsSmoothCompactTimePhaseTest k) (z : ℝ × Phase d)
    (hz : tsupport (fun y => k (z - y)) ⊆ D) :
    gradP (fun z : ℝ × Phase d => ∫ y, w₀ y * k (z - y)) z =
      ∫ y, k (z - y) • G₀ y := by
  classical
  rcases hw with ⟨hD, _, _, _, hweak⟩
  let ψ : ℝ × Phase d → ℝ := fun y => k (z - y)
  let v : ℝ × Phase d → ℝ := fun x => ∫ y, w₀ y * k (x - y)
  have hψsmooth : ContDiff ℝ ∞ ψ := by
    exact hk.1.comp (contDiff_const.sub contDiff_id)
  have hψcompact : HasCompactSupport ψ := by
    exact hk.2.comp_homeomorph (Homeomorph.subLeft z)
  have hψ : IsSmoothCompactTimePhaseTest ψ := ⟨hψsmooth, hψcompact⟩
  have hψD : tsupport ψ ⊆ D := by
    simpa [ψ] using hz
  have hconv := comparisonConvolutionDerivatives w₀ k hw₀ hk
  have hgradConv : gradP v z = -(∫ y, w₀ y • gradP ψ y) := by
    simpa [v, ψ] using (hconv.2 z).2.2.1
  have hgradContinuous : Continuous (gradP ψ) :=
    comparisonMollifiedMomentumGradPContinuous ψ hψsmooth
  have hgradCompact : HasCompactSupport (gradP ψ) :=
    comparisonMollifiedMomentumGradPHasCompactSupport ψ hψcompact
  have hderivInt : Integrable (fun y => w₀ y • gradP ψ y) volume :=
    hw₀.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      hgradContinuous hgradCompact
  have hrightInt : Integrable (fun y => ψ y • G₀ y) volume :=
    hG₀.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      hψsmooth.continuous hψcompact
  have hpartialZero (y : ℝ × Phase d) (hy : y ∉ tsupport ψ) (i : Fin d) :
      spacetimeMomentumPartial ψ i y = 0 :=
    comparisonMollifiedMomentumPartialZeroOutside ψ y i hy
  have htestZero (y : ℝ × Phase d) (hy : y ∉ tsupport ψ) : ψ y = 0 := by
    by_contra hne
    exact hy (subset_tsupport ψ (by simpa [Function.mem_support] using hne))
  have hleftSet (f : ℝ × Phase d → ℝ)
      (hf : ∀ y, y ∉ tsupport ψ → f y = 0) :
      ∫ y in D, f y ∂volume = ∫ y, f y ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hyD
    apply hf y
    intro hyψ
    exact hyD (hψD hyψ)
  have hweakZeroExtensions (i : Fin d) :
      ∫ y, w₀ y * spacetimeMomentumPartial ψ i y ∂volume =
        -∫ y, G₀ y i * ψ y ∂volume := by
    calc
      ∫ y, w₀ y * spacetimeMomentumPartial ψ i y ∂volume =
          ∫ y in D, w₀ y * spacetimeMomentumPartial ψ i y ∂volume :=
        (hleftSet _ (fun y hy => by rw [hpartialZero y hy]; simp)).symm
      _ = ∫ y in D, w y * spacetimeMomentumPartial ψ i y ∂volume := by
        apply setIntegral_congr_fun hD.measurableSet
        intro y hy
        change w₀ y * spacetimeMomentumPartial ψ i y =
          w y * spacetimeMomentumPartial ψ i y
        rw [hwEq hy]
      _ = -∫ y in D, G y i * ψ y ∂volume := hweak ψ hψ hψD i
      _ = -∫ y in D, G₀ y i * ψ y ∂volume := by
        congr 1
        apply setIntegral_congr_fun hD.measurableSet
        intro y hy
        change G y i * ψ y = G₀ y i * ψ y
        rw [hGEq hy]
      _ = -∫ y, G₀ y i * ψ y ∂volume := by
        congr 1
        exact hleftSet _ (fun y hy => by rw [htestZero y hy]; simp)
  have hderivProj (i : Fin d) :
      (∫ y, w₀ y • gradP ψ y ∂volume) i =
        ∫ y, w₀ y * spacetimeMomentumPartial ψ i y ∂volume := by
    change (EuclideanSpace.proj i) (∫ y, w₀ y • gradP ψ y ∂volume) = _
    rw [← (EuclideanSpace.proj i).integral_comp_comm hderivInt]
    congr 1
    funext y
    simp [comparisonMollifiedMomentumPartialEqGradP]
  have hrightProj (i : Fin d) :
      (∫ y, ψ y • G₀ y ∂volume) i = ∫ y, ψ y * G₀ y i ∂volume := by
    change (EuclideanSpace.proj i) (∫ y, ψ y • G₀ y ∂volume) = _
    rw [← (EuclideanSpace.proj i).integral_comp_comm hrightInt]
    congr 1
  have hweakNeg (i : Fin d) :
      -(∫ y, w₀ y * spacetimeMomentumPartial ψ i y ∂volume) =
        ∫ y, ψ y * G₀ y i ∂volume := by
    have h := hweakZeroExtensions i
    have h' : ∫ y, w₀ y * spacetimeMomentumPartial ψ i y ∂volume =
        -∫ y, ψ y * G₀ y i ∂volume := by
      simpa [mul_comm] using h
    linarith
  ext i
  calc
    (gradP v z) i =
        -(∫ y, w₀ y * spacetimeMomentumPartial ψ i y ∂volume) := by
      calc
        (gradP v z) i = (-(∫ y, w₀ y • gradP ψ y ∂volume)) i :=
          congrArg (fun H : Pos d => H i) hgradConv
        _ = -((∫ y, w₀ y • gradP ψ y ∂volume) i) := by simp
        _ = -(∫ y, w₀ y * spacetimeMomentumPartial ψ i y ∂volume) := by
          rw [hderivProj]
    _ = ∫ y, ψ y * G₀ y i ∂volume := hweakNeg i
    _ = (∫ y, ψ y • G₀ y ∂volume) i := (hrightProj i).symm
    _ = (∫ y, k (z - y) • G₀ y ∂volume) i := by rfl

end GKEK.Internal.Cauchy

end
