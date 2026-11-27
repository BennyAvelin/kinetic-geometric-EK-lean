/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyGradientOnCompact
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.SmoothPotentialSequence
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The force contribution in an ordinary parabolic pairing
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Laplacian

namespace GKEK.Internal.Cauchy

variable {d : ℕ}

private theorem comparisonForcePairingPartialEqGradP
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

set_option linter.style.haveILetI false in
private theorem comparisonForcePairingSmoothPotential
    (W : Pos d → ℝ) (hW : ContDiff ℝ ∞ W)
    (D : Set (ℝ × Phase d)) (w : ℝ × Phase d → ℝ)
    (G : ℝ × Phase d → Pos d)
    (hw : HasWeakMomentumGradientSpacetimeOn D w G)
    (ψ : ℝ × Phase d → ℝ) (hψ : IsSmoothCompactTimePhaseTest ψ)
    (hψD : tsupport ψ ⊆ D) :
    ∫ z in D, w z * inner ℝ (gradient W z.2.q) (gradP ψ z) ∂volume =
      -∫ z in D, inner ℝ (G z) (gradient W z.2.q) * ψ z ∂volume := by
  classical
  let K : Set (ℝ × Phase d) := tsupport ψ
  have hK : IsCompact K := by
    simpa [K, HasCompactSupport] using hψ.2
  have hKD : K ⊆ D := hψD
  have hKmeas : MeasurableSet K := hK.measurableSet
  let μK := volume.restrict K
  letI comparisonForcePairingFiniteK : IsFiniteMeasure μK :=
    ⟨by simpa [μK] using hK.measure_lt_top⟩
  let χ : Fin d → ℝ × Phase d → ℝ := fun i z =>
    fderiv ℝ W z.2.q (EuclideanSpace.single i 1)
  have hχsmooth (i : Fin d) : ContDiff ℝ ∞ (χ i) := by
    have hF : ContDiff ℝ ∞
        (fun y : Pos d × Pos d => fderiv ℝ W y.1 y.2) :=
      hW.contDiff_fderiv_apply (m := ∞) (by simp)
    have hq : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.q) := by
      change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
        (WithLp.ofLp z.2).1)
      exact WithLp.contDiff_ofLp.fst.comp (by fun_prop)
    have hmap : ContDiff ℝ ∞
        (fun z : ℝ × Phase d => (z.2.q, EuclideanSpace.single i (1 : ℝ))) :=
      hq.prodMk contDiff_const
    simpa only [Function.comp_def, χ] using hF.comp hmap
  have hχpartial (i j : Fin d) (z : ℝ × Phase d) :
      spacetimeMomentumPartial (χ i) j z = 0 := by
    change fderiv ℝ (fun p : Pos d => χ i (z.1, Phase.mk z.2.q p))
      z.2.p (EuclideanSpace.single j 1) = 0
    have hconst : (fun p : Pos d => χ i (z.1, Phase.mk z.2.q p)) =
        fun _ : Pos d => χ i z := by
      funext p
      simp [χ, Phase.mk, Phase.q]
    rw [hconst]
    simp
  have hgradPzero (z : ℝ × Phase d) (hz : z ∉ K) : gradP ψ z = 0 := by
    have hcut := forceEnergyMomentumCutoff ψ hψ.1
    have hnot : z ∉ tsupport (gradP ψ) := fun hz' => hz (hcut.2 hz')
    by_contra hne
    exact hnot (subset_tsupport (gradP ψ) (by simpa [Function.mem_support] using hne))
  have hpartialzero (z : ℝ × Phase d) (i : Fin d) (hz : z ∉ K) :
      spacetimeMomentumPartial ψ i z = 0 := by
    have hcut := forceEnergyMomentumCutoff ψ hψ.1
    have hnot : z ∉ tsupport (gradP ψ) := fun hz' => hz (hcut.2 hz')
    have hzero : gradP ψ z = 0 := by
      by_contra hne
      exact hnot (subset_tsupport (gradP ψ) (by simpa [Function.mem_support] using hne))
    rw [comparisonForcePairingPartialEqGradP]
    simp [hzero]
  have hψzero (z : ℝ × Phase d) (hz : z ∉ K) : ψ z = 0 := by
    by_contra hne
    exact hz (subset_tsupport ψ (by simpa [Function.mem_support] using hne))
  have hsetIntegral (f : ℝ × Phase d → ℝ)
      (hf : ∀ z, z ∉ K → f z = 0) :
      ∫ z in D, f z ∂volume = ∫ z in K, f z ∂volume := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hw.1.measurableSet hKD
    intro z hz
    exact hf z hz.2
  let χμ : Fin d → ℝ × Phase d → ℝ := fun i z => χ i z
  have hcomp (i : Fin d) :
      ∫ z in K, (χμ i z * w z) * spacetimeMomentumPartial ψ i z ∂volume =
        -∫ z in K, (χμ i z * G z i) * ψ z ∂volume := by
    have hweak := kineticForceEnergyError_smoothMultiplierWeakProduct
      D w G hw (χμ i) ψ (hχsmooth i) hψ hψD i
    simp only [χμ, hχpartial, mul_zero, add_zero] at hweak
    have hL :
        ∫ z in D, (χμ i z * w z) * spacetimeMomentumPartial ψ i z ∂volume =
          ∫ z in K, (χμ i z * w z) * spacetimeMomentumPartial ψ i z ∂volume :=
      hsetIntegral _ (fun z hz => by rw [hpartialzero z i hz]; ring_nf)
    have hR :
        ∫ z in D, (χμ i z * G z i) * ψ z ∂volume =
          ∫ z in K, (χμ i z * G z i) * ψ z ∂volume :=
      hsetIntegral _ (fun z hz => by rw [hψzero z hz]; ring_nf)
    rw [hL, hR] at hweak
    exact hweak
  have hχmem (i : Fin d) : MemLp (χμ i) ⊤ μK := by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
      (hχsmooth i).continuous.continuousOn
    apply memLp_top_of_bound (hχsmooth i).continuous.measurable.aestronglyMeasurable B
    filter_upwards [ae_restrict_mem hKmeas] with z hz
    exact hB z hz
  have hpartialmem (i : Fin d) :
      MemLp (spacetimeMomentumPartial ψ i) ⊤ μK := by
    have hcont : Continuous (spacetimeMomentumPartial ψ i) := by
      have hcoord : Continuous (fun z => (gradP ψ z) i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          (forceEnergyMomentumCutoff ψ hψ.1).1
      apply hcoord.congr
      intro z
      exact (comparisonForcePairingPartialEqGradP ψ z i).symm
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
    apply memLp_top_of_bound hcont.measurable.aestronglyMeasurable B
    filter_upwards [ae_restrict_mem hKmeas] with z hz
    exact hB z hz
  have hψmem : MemLp ψ ⊤ μK := by
    exact (hψ.1.continuous.memLp_of_hasCompactSupport hψ.2).restrict K
  have hGmem : MemLp G 2 μK := hw.2.2.2.1 K hK hKD
  have hGcoord (i : Fin d) : MemLp (fun z => G z i) 2 μK := by
    let coord : Pos d →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have h := hGmem.continuousLinearMap_comp coord
    simpa [coord, EuclideanSpace.proj, PiLp.proj_apply] using h
  have hleftInt (i : Fin d) : Integrable
      (fun z => (χμ i z * w z) * spacetimeMomentumPartial ψ i z) μK := by
    have hwK : MemLp w 2 μK := hw.2.2.1 K hK hKD
    have hmul : MemLp (fun z => χμ i z * w z) 2 μK := (hχmem i).mul hwK
    have hprod : MemLp
        (fun z => (χμ i z * w z) * spacetimeMomentumPartial ψ i z) 2 μK :=
      hmul.mul (hpartialmem i)
    exact hprod.integrable (by norm_num)
  have hrightInt (i : Fin d) : Integrable
      (fun z => (χμ i z * G z i) * ψ z) μK := by
    have hmul : MemLp (fun z => χμ i z * G z i) 2 μK :=
      (hχmem i).mul (hGcoord i)
    have hprod : MemLp (fun z => (χμ i z * G z i) * ψ z) 2 μK :=
      hmul.mul hψmem
    exact hprod.integrable (by norm_num)
  have hsumLeft :
      ∫ z in K, w z * inner ℝ (gradient W z.2.q) (gradP ψ z) ∂volume =
        ∑ i : Fin d, ∫ z in K,
          (χμ i z * w z) * spacetimeMomentumPartial ψ i z ∂volume := by
    calc
      _ = ∫ z in K, ∑ i : Fin d,
            (χμ i z * w z) * spacetimeMomentumPartial ψ i z ∂volume := by
        apply integral_congr_ae
        filter_upwards with z
        rw [PiLp.inner_apply]
        simp only [Real.inner_apply]
        have hcoeff (i : Fin d) : χμ i z = gradient W z.2.q i := by
          dsimp [χμ, χ]
          rw [← inner_gradient_left, EuclideanSpace.inner_single_right]
          simp
        have hpart (i : Fin d) :
            spacetimeMomentumPartial ψ i z = gradP ψ z i :=
          comparisonForcePairingPartialEqGradP ψ z i
        simp_rw [hcoeff, hpart]
        rw [Finset.mul_sum]
        ring_nf
      _ = ∑ i : Fin d, ∫ z in K,
            (χμ i z * w z) * spacetimeMomentumPartial ψ i z ∂volume := by
        rw [integral_finsetSum Finset.univ (fun i hi => hleftInt i)]
  have hsumRight :
      ∫ z in K, inner ℝ (G z) (gradient W z.2.q) * ψ z ∂volume =
        ∑ i : Fin d, ∫ z in K, (χμ i z * G z i) * ψ z ∂volume := by
    calc
      _ = ∫ z in K, ∑ i : Fin d, (χμ i z * G z i) * ψ z ∂volume := by
        apply integral_congr_ae
        filter_upwards with z
        rw [PiLp.inner_apply]
        simp only [Real.inner_apply]
        have hcoeff (i : Fin d) : χμ i z = gradient W z.2.q i := by
          dsimp [χμ, χ]
          rw [← inner_gradient_left, EuclideanSpace.inner_single_right]
          simp
        change (∑ i : Fin d, G z i * gradient W z.2.q i) * ψ z =
          ∑ i : Fin d, χμ i z * G z i * ψ z
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        rw [hcoeff i]
        ring_nf
      _ = ∑ i : Fin d, ∫ z in K, (χμ i z * G z i) * ψ z ∂volume := by
        rw [integral_finsetSum Finset.univ (fun i hi => hrightInt i)]
  have hleftD := hsetIntegral
    (fun z => w z * inner ℝ (gradient W z.2.q) (gradP ψ z))
    (fun z hz => by rw [hgradPzero z hz]; simp)
  have hrightD := hsetIntegral
    (fun z => inner ℝ (G z) (gradient W z.2.q) * ψ z)
    (fun z hz => by rw [hψzero z hz]; simp)
  rw [hleftD, hrightD]
  calc
    ∫ z in K, w z * inner ℝ (gradient W z.2.q) (gradP ψ z) ∂volume =
        ∑ i : Fin d, ∫ z in K,
          (χμ i z * w z) * spacetimeMomentumPartial ψ i z ∂volume := hsumLeft
    _ = -∑ i : Fin d, ∫ z in K, (χμ i z * G z i) * ψ z ∂volume := by
      rw [Finset.sum_congr rfl (fun i hi => hcomp i)]
      simp
    _ = -∫ z in K, inner ℝ (G z) (gradient W z.2.q) * ψ z ∂volume := by
      rw [hsumRight]

private theorem comparisonForcePairingPartialContDiff
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (i : Fin d) :
    ContDiff ℝ ∞ (fun z => spacetimeMomentumPartial ψ i z) := by
  let F : (ℝ × Phase d) → Pos d → ℝ := fun z p =>
    ψ (z.1, Phase.mk z.2.q p)
  have hq : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.q) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
      (WithLp.ofLp z.2).1)
    exact WithLp.contDiff_ofLp.fst.comp (by fun_prop)
  have hq' : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => z.1.2.q) := hq.comp (by fun_prop)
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
  have hjoint : ContDiff ℝ ∞ (Function.uncurry F) := hψ.comp hmap
  have hp : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.p) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
      (WithLp.ofLp z.2).2)
    exact WithLp.contDiff_ofLp.snd.comp (by fun_prop)
  have hk : ContDiff ℝ ∞
      (fun _ : ℝ × Phase d => EuclideanSpace.single i (1 : ℝ)) := contDiff_const
  simpa [spacetimeMomentumPartial, F] using hjoint.fderiv_apply hp hk (by simp)

private theorem comparisonForcePairingPartialZeroOutside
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
    have hpull : z.2.p ∈
        (fun p : Pos d => (z.1, Phase.mk z.2.q p)) ⁻¹' tsupport ψ :=
      tsupport_comp_subset_preimage ψ hmap hp
    have hmk : Phase.mk z.2.q z.2.p = z.2 := by
      apply (WithLp.equiv 2 (Pos d × Pos d)).injective
      apply Prod.ext <;>
        simp [Phase.mk, Phase.q, Phase.p, WithLp.equiv_apply]
    exact hz (by simpa [hmk] using hpull)
  change fderiv ℝ slice z.2.p (EuclideanSpace.single i 1) = 0
  rw [fderiv_of_notMem_tsupport ℝ hslice]
  simp

private theorem comparisonForcePairingPartialTsupport
    (ψ : ℝ × Phase d → ℝ) (i : Fin d) :
    tsupport (fun z => spacetimeMomentumPartial ψ i z) ⊆ tsupport ψ := by
  change closure (Function.support fun z => spacetimeMomentumPartial ψ i z) ⊆ _
  apply closure_minimal
  · intro z hz
    by_contra hψz
    have hzero := comparisonForcePairingPartialZeroOutside ψ z i hψz
    have hne : spacetimeMomentumPartial ψ i z ≠ 0 := by
      simpa [Function.mem_support] using hz
    exact hne hzero
  · exact isClosed_tsupport (f := ψ)

private def comparisonForcePairingPositionPartial
    (ψ : ℝ × Phase d → ℝ) (i : Fin d) (z : ℝ × Phase d) : ℝ :=
  fderiv ℝ (fun q : Pos d => ψ (z.1, Phase.mk q z.2.p))
    z.2.q (EuclideanSpace.single i 1)

private theorem comparisonForcePairingPositionPartialContDiff
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (i : Fin d) :
    ContDiff ℝ ∞ (comparisonForcePairingPositionPartial ψ i) := by
  let F : (ℝ × Phase d) → Pos d → ℝ := fun z q =>
    ψ (z.1, Phase.mk q z.2.p)
  have hp : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.p) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
      (WithLp.ofLp z.2).2)
    exact WithLp.contDiff_ofLp.snd.comp (by fun_prop)
  have hleft : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => z.2) := by fun_prop
  have hright : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => z.1.2.p) := hp.comp (by fun_prop)
  have hpair : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => (z.2, z.1.2.p)) := hleft.prodMk hright
  have hphase : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => Phase.mk z.2 z.1.2.p) := by
    change ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => WithLp.toLp 2 (z.2, z.1.2.p))
    exact WithLp.contDiff_toLp.comp hpair
  have htime : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => z.1.1) := by fun_prop
  have hmap : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => (z.1.1, Phase.mk z.2 z.1.2.p)) :=
    htime.prodMk hphase
  have hjoint : ContDiff ℝ ∞ (Function.uncurry F) := hψ.comp hmap
  have hq : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.q) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
      (WithLp.ofLp z.2).1)
    exact WithLp.contDiff_ofLp.fst.comp (by fun_prop)
  have hpartial : ContDiff ℝ ∞
      (fun z : ℝ × Phase d =>
        fderiv ℝ (F z) z.2.q (EuclideanSpace.single i 1)) :=
    hjoint.fderiv_apply hq contDiff_const (by simp)
  change ContDiff ℝ ∞
    (fun z : ℝ × Phase d => fderiv ℝ (fun q : Pos d => ψ (z.1, Phase.mk q z.2.p))
      z.2.q (EuclideanSpace.single i 1))
  exact hpartial

private theorem comparisonForcePairingPositionPartialZeroOutside
    (ψ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) (i : Fin d)
    (hz : z ∉ tsupport ψ) : comparisonForcePairingPositionPartial ψ i z = 0 := by
  let slice : Pos d → ℝ := fun q => ψ (z.1, Phase.mk q z.2.p)
  have hqmap : Continuous (fun q : Pos d => (z.1, Phase.mk q z.2.p)) := by
    have hphase : ContDiff ℝ ∞ (fun q : Pos d => Phase.mk q z.2.p) := by
      change ContDiff ℝ ∞ (fun q => WithLp.toLp 2 (q, z.2.p))
      exact WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const)
    exact continuous_const.prodMk hphase.continuous
  have hslice : z.2.q ∉ tsupport slice := by
    intro hq
    have hpull : z.2.q ∈
        (fun q : Pos d => (z.1, Phase.mk q z.2.p)) ⁻¹' tsupport ψ :=
      tsupport_comp_subset_preimage ψ hqmap hq
    have hmk : Phase.mk z.2.q z.2.p = z.2 := by
      apply (WithLp.equiv 2 (Pos d × Pos d)).injective
      apply Prod.ext <;>
        simp [Phase.mk, Phase.q, Phase.p, WithLp.equiv_apply]
    exact hz (by simpa [slice, hmk] using hpull)
  change fderiv ℝ slice z.2.q (EuclideanSpace.single i 1) = 0
  rw [fderiv_of_notMem_tsupport ℝ hslice]
  simp

private theorem comparisonForcePairingPositionTsupport
    (ψ : ℝ × Phase d → ℝ) (i : Fin d) :
    tsupport (comparisonForcePairingPositionPartial ψ i) ⊆ tsupport ψ := by
  change closure (Function.support (comparisonForcePairingPositionPartial ψ i)) ⊆ _
  apply closure_minimal
  · intro z hz
    by_contra hψz
    have hzero := comparisonForcePairingPositionPartialZeroOutside ψ z i hψz
    have hne : comparisonForcePairingPositionPartial ψ i z ≠ 0 := by
      simpa [Function.mem_support] using hz
    exact hne hzero
  · exact isClosed_tsupport (f := ψ)

private theorem comparisonForcePairingPositionEqGradQ
    (ψ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) (i : Fin d) :
    comparisonForcePairingPositionPartial ψ i z = gradQ ψ z i := by
  dsimp [comparisonForcePairingPositionPartial, gradQ]
  calc
    fderiv ℝ (fun q => ψ (z.1, Phase.mk q z.2.p)) z.2.q
        (EuclideanSpace.single i 1) =
      inner ℝ (gradient (fun q => ψ (z.1, Phase.mk q z.2.p)) z.2.q)
        (EuclideanSpace.single i 1) := inner_gradient_left.symm
    _ = gradient (fun q => ψ (z.1, Phase.mk q z.2.p)) z.2.q i := by
      rw [EuclideanSpace.inner_single_right]
      simp

private theorem comparisonForcePairingGradQContDiff
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (gradQ ψ) := by
  apply (contDiff_piLp (2 : ℝ≥0∞)).2
  intro i
  have heq : (fun z : ℝ × Phase d => comparisonForcePairingPositionPartial ψ i z) =
      fun z => gradQ ψ z i := by
    funext z
    exact comparisonForcePairingPositionEqGradQ ψ z i
  rw [← heq]
  exact comparisonForcePairingPositionPartialContDiff ψ hψ i

private theorem comparisonForcePairingGradPContDiff
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (gradP ψ) := by
  apply (contDiff_piLp (2 : ℝ≥0∞)).2
  intro i
  have heq : (fun z : ℝ × Phase d => spacetimeMomentumPartial ψ i z) =
      fun z => gradP ψ z i := by
    funext z
    exact comparisonForcePairingPartialEqGradP ψ z i
  rw [← heq]
  exact comparisonForcePairingPartialContDiff ψ hψ i

private theorem comparisonForcePairingLapPSum
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (z : ℝ × Phase d) :
    lapP ψ z = ∑ i : Fin d,
      spacetimeMomentumPartial (fun y => spacetimeMomentumPartial ψ i y) i z := by
  let f : Pos d → ℝ := fun p => ψ (z.1, Phase.mk z.2.q p)
  have hmap : ContDiff ℝ ∞ (fun p : Pos d => (z.1, Phase.mk z.2.q p)) := by
    have hphase : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk z.2.q p) := by
      change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
    exact contDiff_const.prodMk hphase
  have hf : ContDiff ℝ ∞ f := hψ.comp hmap
  have hsum : Δ f z.2.p = ∑ i : Fin d,
      fderiv ℝ (fun p : Pos d => fderiv ℝ f p (EuclideanSpace.single i 1))
        z.2.p (EuclideanSpace.single i 1) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
      (EuclideanSpace.basisFun (Fin d) ℝ)]
    simp only [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]
    apply Finset.sum_congr rfl
    intro i hi
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) z.2.p :=
      (contDiff_infty_iff_fderiv.mp hf).2.differentiable (by simp) z.2.p
    rw [fderiv_clm_apply hfd (differentiableAt_const _)]
    simp
  have hpartial (i : Fin d) :
      spacetimeMomentumPartial (fun y => spacetimeMomentumPartial ψ i y) i z =
        fderiv ℝ (fun p : Pos d => fderiv ℝ f p (EuclideanSpace.single i 1))
          z.2.p (EuclideanSpace.single i 1) := by
    unfold spacetimeMomentumPartial
    change fderiv ℝ
        (fun p : Pos d => fderiv ℝ f p (EuclideanSpace.single i 1))
        z.2.p (EuclideanSpace.single i 1) = _
    rfl
  unfold lapP
  change Δ f z.2.p = _
  rw [hsum]
  apply Finset.sum_congr rfl
  intro i hi
  exact (hpartial i).symm

private theorem comparisonForcePairingLapPContDiff
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (lapP ψ) := by
  have hsum : ContDiff ℝ ∞ (fun z : ℝ × Phase d =>
      ∑ i : Fin d, spacetimeMomentumPartial
        (fun y => spacetimeMomentumPartial ψ i y) i z) := by
    simpa using (ContDiff.sum (s := Finset.univ) fun i hi =>
      comparisonForcePairingPartialContDiff
        (fun y => spacetimeMomentumPartial ψ i y)
        (comparisonForcePairingPartialContDiff ψ hψ i) i)
  rw [show lapP ψ = fun z =>
      ∑ i : Fin d, spacetimeMomentumPartial
        (fun y => spacetimeMomentumPartial ψ i y) i z from by
        funext z
        exact comparisonForcePairingLapPSum ψ hψ z]
  exact hsum

private theorem comparisonForcePairingLapPZeroOutside
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (z : ℝ × Phase d) (hz : z ∉ tsupport ψ) : lapP ψ z = 0 := by
  rw [comparisonForcePairingLapPSum ψ hψ z]
  apply Finset.sum_eq_zero
  intro i hi
  apply comparisonForcePairingPartialZeroOutside
  intro hm
  exact hz ((comparisonForcePairingPartialTsupport ψ i) hm)

private theorem comparisonForcePairingTimeContDiff
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (dT ψ) := by
  let f : (ℝ × Phase d) → ℝ → ℝ := fun z t => ψ (t, z.2)
  have hslice : ContDiff ℝ ∞ (Function.uncurry f) := by
    apply hψ.comp
    exact contDiff_snd.prodMk (by fun_prop)
  have htime : ContDiff ℝ ∞ (fun z : ℝ × Phase d =>
      fderiv ℝ (f z) z.1 (1 : ℝ)) :=
    hslice.fderiv_apply (by fun_prop) contDiff_const (by simp)
  have heq : dT ψ = fun z => fderiv ℝ (f z) z.1 (1 : ℝ) := by
    funext z
    change deriv (f z) z.1 = fderiv ℝ (f z) z.1 (1 : ℝ)
    exact (fderiv_apply_one_eq_deriv (f := f z) (x := z.1)).symm
  rw [heq]
  exact htime

private theorem comparisonForcePairingTimeZeroOutside
    (ψ : ℝ × Phase d → ℝ) (z : ℝ × Phase d)
    (hz : z ∉ tsupport ψ) : dT ψ z = 0 := by
  let f : ℝ → ℝ := fun t => ψ (t, z.2)
  have hline : Continuous (fun t : ℝ => (t, z.2)) := continuous_id.prodMk continuous_const
  have hslice : z.1 ∉ tsupport f := by
    intro ht
    have hpull := tsupport_comp_subset_preimage ψ hline ht
    exact hz (by simpa [f] using hpull)
  change deriv f z.1 = 0
  exact deriv_of_notMem_tsupport hslice

private theorem comparisonForcePairingGradQZeroOutside
    (ψ : ℝ × Phase d → ℝ) (z : ℝ × Phase d)
    (hz : z ∉ tsupport ψ) : gradQ ψ z = 0 := by
  ext i
  have hzero := comparisonForcePairingPositionPartialZeroOutside ψ z i hz
  rw [← comparisonForcePairingPositionEqGradQ ψ z i]
  exact hzero

private theorem comparisonForcePairingTestOperatorsZeroOutside
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (z : ℝ × Phase d) (hz : z ∉ tsupport ψ) :
    ψ z = 0 ∧ dT ψ z = 0 ∧ gradQ ψ z = 0 ∧ gradP ψ z = 0 ∧ lapP ψ z = 0 := by
  refine ⟨?_, comparisonForcePairingTimeZeroOutside ψ z hz,
    comparisonForcePairingGradQZeroOutside ψ z hz, ?_,
    comparisonForcePairingLapPZeroOutside ψ hψ z hz⟩
  · by_contra hne
    exact hz (subset_tsupport ψ (by simpa [Function.mem_support] using hne))
  · have hcut := forceEnergyMomentumCutoff ψ hψ
    have hnot : z ∉ tsupport (gradP ψ) := fun hm => hz (hcut.2 hm)
    by_contra hne
    exact hnot (subset_tsupport (gradP ψ) (by simpa [Function.mem_support] using hne))

set_option linter.style.haveILetI false in
private theorem comparisonForcePairingPotentialIntegrationByParts
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U)
    (D : Set (ℝ × Phase d)) (w : ℝ × Phase d → ℝ)
    (G : ℝ × Phase d → Pos d)
    (hw : HasWeakMomentumGradientSpacetimeOn D w G)
    (ψ : ℝ × Phase d → ℝ) (hψ : IsSmoothCompactTimePhaseTest ψ)
    (hψD : tsupport ψ ⊆ D) :
    ∫ z in D, w z * inner ℝ (gradient U z.2.q) (gradP ψ z) ∂volume =
      -∫ z in D, inner ℝ (G z) (gradient U z.2.q) * ψ z ∂volume := by
  classical
  let K : Set (ℝ × Phase d) := tsupport ψ
  let Kphase : Set (Phase d) := Prod.snd '' K
  let μK : Measure (ℝ × Phase d) := volume.restrict K
  have hK : IsCompact K := by
    simpa [K, HasCompactSupport] using hψ.2
  have hKmeas : MeasurableSet K := hK.measurableSet
  have hKD : K ⊆ D := hψD
  have hKphase : IsCompact Kphase := by
    exact hK.image continuous_snd
  have hKphaseMeas : MeasurableSet Kphase := hKphase.measurableSet
  letI comparisonForcePairingPotentialFiniteK : IsFiniteMeasure μK :=
    ⟨by simpa [μK] using hK.measure_lt_top⟩
  have hwK : MemLp w 2 μK := by
    simpa [μK] using hw.2.2.1 K hK hKD
  have hGK : MemLp G 2 μK := by
    simpa [μK] using hw.2.2.2.1 K hK hKD
  have hgradPCut : Continuous (gradP ψ) ∧ tsupport (gradP ψ) ⊆ K := by
    simpa [K] using forceEnergyMomentumCutoff ψ hψ.1
  obtain ⟨W, C, hC, hWsmooth, _hWuniform, hWbound, hGradAE⟩ :=
    weightedTestsEquivalenceSmoothPotentialSequence U Set.univ isOpen_univ
      (by
        have hLipAll : LocallyLipschitzOn (Set.univ : Set (Pos d)) U :=
          hLip.locallyLipschitzOn (s := Set.univ)
        have hqSurj : Phase.q '' (Set.univ : Set (Phase d)) = Set.univ := by
          ext q
          constructor
          · intro _
            simp
          · intro _
            exact ⟨Phase.mk q 0, Set.mem_univ _, by simp [Phase.q, Phase.mk]⟩
        simpa [hqSurj] using hLipAll)
      Kphase hKphase (Set.subset_univ _)
  let P : Phase d → Prop := fun x =>
    Tendsto (fun j => gradient (W j) x.q) atTop (𝓝 (gradient U x.q))
  have hqcont : Continuous (fun x : Phase d => x.q) :=
    WithLp.continuous_fst 2 (Pos d) (Pos d)
  have hqK : IsCompact (Phase.q '' Kphase) := hKphase.image hqcont
  have hLipU : LocallyLipschitzOn (Set.univ : Set (Pos d)) U :=
    hLip.locallyLipschitzOn (s := Set.univ)
  have hUdata := forceEnergyGradientOnCompact U Set.univ isOpen_univ hLipU
    (Phase.q '' Kphase) hqK (Set.subset_univ _)
  have hgradUMeas : Measurable (fun z : ℝ × Phase d => gradient U z.2.q) :=
    hUdata.1.comp (hqcont.measurable.comp continuous_snd.measurable)
  have hWmeas (j : ℕ) : Measurable (gradient (W j)) := by
    have hWlip : LocallyLipschitzOn (Set.univ : Set (Pos d)) (W j) :=
      ((hWsmooth j).of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).locallyLipschitz.locallyLipschitzOn
    exact (forceEnergyGradientOnCompact (W j) Set.univ isOpen_univ hWlip
      (Phase.q '' Kphase) hqK (Set.subset_univ _)).1
  have hPae : ∀ᵐ x ∂(volume.restrict Kphase), P x := by
    filter_upwards [hGradAE] with x hx
    exact hx.2
  have hPmeas : MeasurableSet {x : Phase d | P x} := by
    have hWq (j : ℕ) : Measurable (fun x : Phase d => gradient (W j) x.q) :=
      (hWmeas j).comp hqcont.measurable
    simpa [P] using
      (MeasureTheory.measurableSet_tendsto_fun hWq (hUdata.1.comp hqcont.measurable))
  have hPglobal : ∀ᵐ x ∂volume, x ∈ Kphase → P x :=
    (ae_restrict_iff' hKphaseMeas).1 hPae
  have hPprod : ∀ᵐ z : ℝ × Phase d ∂(volume.prod volume),
      z.2 ∈ Kphase → P z.2 := by
    have hsetPhase : MeasurableSet (Kphaseᶜ ∪ {x : Phase d | P x}) :=
      hKphaseMeas.compl.union hPmeas
    have hset : MeasurableSet {z : ℝ × Phase d | z.2 ∈ Kphase → P z.2} := by
      convert hsetPhase.preimage measurable_snd using 1
      ext z
      change (z.2 ∈ Kphase → P z.2) ↔ (z.2 ∉ Kphase ∨ P z.2)
      tauto
    rw [Measure.ae_prod_iff_ae_ae hset]
    filter_upwards [] with t
    filter_upwards [hPglobal] with x hx
    exact hx
  have hPμK : ∀ᵐ z ∂μK, P z.2 := by
    have hPprodK : ∀ᵐ z ∂μK, z.2 ∈ Kphase → P z.2 := ae_restrict_of_ae hPprod
    filter_upwards [hPprodK, ae_restrict_mem hKmeas] with z hzP hzK
    exact hzP ⟨z, hzK, rfl⟩
  obtain ⟨M, hM0, hMU⟩ := hUdata.2
  obtain ⟨BGradP, hBGradP⟩ := hK.exists_bound_of_continuousOn hgradPCut.1.continuousOn
  let BP : ℝ := |BGradP| + 1
  have hBP : 0 < BP := by dsimp [BP]; positivity
  obtain ⟨Bψ₀, hBψ₀⟩ := hK.exists_bound_of_continuousOn hψ.1.continuous.continuousOn
  let Bψ : ℝ := |Bψ₀| + 1
  have hBψ : 0 < Bψ := by dsimp [Bψ]; positivity
  have hgradPBound : ∀ z ∈ K, ‖gradP ψ z‖ ≤ BP := by
    intro z hz
    have h := hBGradP z hz
    dsimp [BP]
    linarith [le_abs_self BGradP]
  have hψBound : ∀ z ∈ K, ‖ψ z‖ ≤ Bψ := by
    intro z hz
    have h := hBψ₀ z hz
    dsimp [Bψ]
    calc
      ‖ψ z‖ ≤ Bψ₀ := h
      _ ≤ |Bψ₀| + 1 := by linarith [le_abs_self Bψ₀]
  let Fleft : ℕ → ℝ × Phase d → ℝ := fun j z =>
    w z * inner ℝ (gradient (W j) z.2.q) (gradP ψ z)
  let Fright : ℕ → ℝ × Phase d → ℝ := fun j z =>
    inner ℝ (G z) (gradient (W j) z.2.q) * ψ z
  let L : ℝ × Phase d → ℝ := fun z =>
    w z * inner ℝ (gradient U z.2.q) (gradP ψ z)
  let R : ℝ × Phase d → ℝ := fun z =>
    inner ℝ (G z) (gradient U z.2.q) * ψ z
  have hleftMeas (j : ℕ) : AEStronglyMeasurable (Fleft j) μK := by
    have hgradW : Measurable (fun z : ℝ × Phase d => gradient (W j) z.2.q) :=
      (hWmeas j).comp (hqcont.measurable.comp continuous_snd.measurable)
    have hfactor : Measurable (fun z : ℝ × Phase d =>
        inner ℝ (gradient (W j) z.2.q) (gradP ψ z)) :=
      hgradW.inner hgradPCut.1.measurable
    exact hwK.aestronglyMeasurable.mul hfactor.aestronglyMeasurable
  have hrightMeas (j : ℕ) : AEStronglyMeasurable (Fright j) μK := by
    have hgradW : Measurable (fun z : ℝ × Phase d => gradient (W j) z.2.q) :=
      (hWmeas j).comp (hqcont.measurable.comp continuous_snd.measurable)
    have hgradWase : AEStronglyMeasurable (fun z : ℝ × Phase d => gradient (W j) z.2.q) μK :=
      hgradW.aestronglyMeasurable
    have hfactor : AEStronglyMeasurable (fun z : ℝ × Phase d =>
        inner ℝ (G z) (gradient (W j) z.2.q)) μK := by
      exact AEStronglyMeasurable.inner (𝕜 := ℝ) hGK.aestronglyMeasurable hgradWase
    have hψase : AEStronglyMeasurable ψ μK := hψ.1.continuous.measurable.aestronglyMeasurable
    exact hfactor.mul hψase
  have hleftBound : ∀ j, ∀ᵐ z ∂μK,
      ‖Fleft j z‖ ≤ (C * BP) * ‖w z‖ := by
    intro j
    filter_upwards [ae_restrict_mem hKmeas] with z hz
    have hzphase : z.2 ∈ Kphase := ⟨z, hz, rfl⟩
    have hgrad := hWbound j z.2 hzphase
    have hinner := norm_inner_le_norm (𝕜 := ℝ)
      (gradient (W j) z.2.q) (gradP ψ z)
    have hpp := hgradPBound z hz
    dsimp [Fleft]
    calc
      ‖w z * inner ℝ (gradient (W j) z.2.q) (gradP ψ z)‖ =
          ‖w z‖ * ‖inner ℝ (gradient (W j) z.2.q) (gradP ψ z)‖ := norm_mul _ _
      _ ≤ ‖w z‖ * (C * BP) := by
        gcongr
        calc
          ‖inner ℝ (gradient (W j) z.2.q) (gradP ψ z)‖ ≤
              ‖gradient (W j) z.2.q‖ * ‖gradP ψ z‖ := hinner
          _ ≤ C * BP := mul_le_mul hgrad hpp (norm_nonneg _) hC
      _ = (C * BP) * ‖w z‖ := by ring_nf
  have hrightBound : ∀ j, ∀ᵐ z ∂μK,
      ‖Fright j z‖ ≤ (C * Bψ) * ‖G z‖ := by
    intro j
    filter_upwards [ae_restrict_mem hKmeas] with z hz
    have hzphase : z.2 ∈ Kphase := ⟨z, hz, rfl⟩
    have hgrad := hWbound j z.2 hzphase
    have hinner := norm_inner_le_norm (𝕜 := ℝ) (G z) (gradient (W j) z.2.q)
    have hψb := hψBound z hz
    dsimp [Fright]
    calc
      ‖inner ℝ (G z) (gradient (W j) z.2.q) * ψ z‖ =
          ‖inner ℝ (G z) (gradient (W j) z.2.q)‖ * ‖ψ z‖ := norm_mul _ _
      _ ≤ (C * Bψ) * ‖G z‖ := by
        calc
          ‖inner ℝ (G z) (gradient (W j) z.2.q)‖ * ‖ψ z‖ ≤
              (‖G z‖ * C) * Bψ := by
                gcongr
                calc
                  ‖inner ℝ (G z) (gradient (W j) z.2.q)‖ ≤
                      ‖G z‖ * ‖gradient (W j) z.2.q‖ := hinner
                  _ ≤ ‖G z‖ * C := mul_le_mul_of_nonneg_left hgrad (norm_nonneg _)
          _ = (C * Bψ) * ‖G z‖ := by ring_nf
  have hboundLeft : Integrable (fun z => (C * BP) * ‖w z‖) μK := by
    have hnorm : Integrable (fun z => ‖w z‖) μK := hwK.norm.integrable (by norm_num)
    simpa [mul_assoc, mul_left_comm, mul_comm] using hnorm.const_mul (C * BP)
  have hboundRight : Integrable (fun z => (C * Bψ) * ‖G z‖) μK := by
    have hnorm : Integrable (fun z => ‖G z‖) μK := hGK.norm.integrable (by norm_num)
    simpa [mul_assoc, mul_left_comm, mul_comm] using hnorm.const_mul (C * Bψ)
  have hleftPoint : ∀ᵐ z ∂μK, Tendsto (fun j => Fleft j z) atTop (𝓝 (L z)) := by
    filter_upwards [hPμK] with z hz
    change Tendsto (fun j => gradient (W j) z.2.q) atTop
      (𝓝 (gradient U z.2.q)) at hz
    have hcont : Continuous (fun v : Pos d =>
        w z * inner ℝ v (gradP ψ z)) := by fun_prop
    have h := hcont.continuousAt.tendsto.comp hz
    change Tendsto (fun j => w z * inner ℝ (gradient (W j) z.2.q) (gradP ψ z))
      atTop (𝓝 (w z * inner ℝ (gradient U z.2.q) (gradP ψ z)))
    have hEq : (fun j => w z * inner ℝ (gradient (W j) z.2.q) (gradP ψ z)) =
        (fun v : Pos d => w z * inner ℝ v (gradP ψ z)) ∘
          (fun j => gradient (W j) z.2.q) := by
      funext j
      rfl
    rw [hEq]
    exact h
  have hrightPoint : ∀ᵐ z ∂μK, Tendsto (fun j => Fright j z) atTop (𝓝 (R z)) := by
    filter_upwards [hPμK] with z hz
    change Tendsto (fun j => gradient (W j) z.2.q) atTop
      (𝓝 (gradient U z.2.q)) at hz
    have hcont : Continuous (fun v : Pos d => inner ℝ (G z) v * ψ z) := by fun_prop
    have h := hcont.continuousAt.tendsto.comp hz
    change Tendsto (fun j => inner ℝ (G z) (gradient (W j) z.2.q) * ψ z)
      atTop (𝓝 (inner ℝ (G z) (gradient U z.2.q) * ψ z))
    have hEq : (fun j => inner ℝ (G z) (gradient (W j) z.2.q) * ψ z) =
        (fun v : Pos d => inner ℝ (G z) v * ψ z) ∘
          (fun j => gradient (W j) z.2.q) := by
      funext j
      rfl
    rw [hEq]
    exact h
  have hleftLimit : Tendsto (fun j => ∫ z, Fleft j z ∂μK) atTop
      (𝓝 (∫ z, L z ∂μK)) :=
    tendsto_integral_filter_of_dominated_convergence
      (fun z => (C * BP) * ‖w z‖)
      (Filter.Eventually.of_forall hleftMeas)
      (Filter.Eventually.of_forall hleftBound) hboundLeft hleftPoint
  have hrightLimit : Tendsto (fun j => ∫ z, Fright j z ∂μK) atTop
      (𝓝 (∫ z, R z ∂μK)) :=
    tendsto_integral_filter_of_dominated_convergence
      (fun z => (C * Bψ) * ‖G z‖)
      (Filter.Eventually.of_forall hrightMeas)
      (Filter.Eventually.of_forall hrightBound) hboundRight hrightPoint
  have hgradPzero (z : ℝ × Phase d) (hz : z ∉ K) : gradP ψ z = 0 := by
    have hnot : z ∉ tsupport (gradP ψ) := fun h => hz (hgradPCut.2 h)
    by_contra hne
    exact hnot (subset_tsupport (gradP ψ) (by simpa [Function.mem_support] using hne))
  have hψzero (z : ℝ × Phase d) (hz : z ∉ K) : ψ z = 0 := by
    by_contra hne
    exact hz (subset_tsupport ψ (by simpa [Function.mem_support] using hne))
  have hsetIntegral (f : ℝ × Phase d → ℝ) (hf : ∀ z, z ∉ K → f z = 0) :
      ∫ z in D, f z ∂volume = ∫ z in K, f z ∂volume := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hw.1.measurableSet hKD
    intro z hz
    exact hf z hz.2
  have hseq (j : ℕ) :
      ∫ z in K, Fleft j z ∂volume = -∫ z in K, Fright j z ∂volume := by
    have h := comparisonForcePairingSmoothPotential (W j) (hWsmooth j)
      D w G hw ψ hψ hψD
    have hL := hsetIntegral (Fleft j) (fun z hz => by simp [Fleft, hgradPzero z hz])
    have hR := hsetIntegral (Fright j) (fun z hz => by simp [Fright, hψzero z hz])
    rw [hL, hR] at h
    simpa [μK, Fleft, Fright] using h
  have hsame : Tendsto (fun j => ∫ z, Fleft j z ∂μK) atTop
      (𝓝 (-∫ z, R z ∂μK)) := by
    have hneg := hrightLimit.neg
    have hcongr : (fun j => ∫ z, Fleft j z ∂μK) =
        fun j => -(∫ z, Fright j z ∂μK) := by
      funext j
      simpa [μK] using hseq j
    rw [hcongr]
    exact hneg
  have hlimits : ∫ z, L z ∂μK = -∫ z, R z ∂μK :=
    tendsto_nhds_unique hleftLimit hsame
  have hleftD : ∫ z in D, L z ∂volume = ∫ z in K, L z ∂volume :=
    hsetIntegral L (fun z hz => by simp [L, hgradPzero z hz])
  have hrightD : ∫ z in D, R z ∂volume = ∫ z in K, R z ∂volume :=
    hsetIntegral R (fun z hz => by simp [R, hψzero z hz])
  rw [hleftD, hrightD]
  simpa [μK, L, R] using hlimits

private theorem comparisonForcePairingIntegrableMul
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (w c : α → ℝ) (hw : MemLp w 2 μ) (hc : AEStronglyMeasurable c μ)
    (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ᵐ x ∂μ, ‖c x‖ ≤ B) :
    Integrable (fun x => w x * c x) μ := by
  have hwNorm : Integrable (fun x => ‖w x‖) μ := hw.norm.integrable (by norm_num)
  have hbound : Integrable (fun x => B * ‖w x‖) μ := by
    simpa [mul_comm] using hwNorm.const_mul B
  apply hbound.mono (hw.aestronglyMeasurable.mul hc)
  filter_upwards [hB] with x hx
  calc
    ‖w x * c x‖ = ‖w x‖ * ‖c x‖ := norm_mul _ _
    _ ≤ ‖w x‖ * B := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    _ ≤ ‖B * ‖w x‖‖ := by
      rw [Real.norm_of_nonneg (mul_nonneg hB0 (norm_nonneg _))]
      exact le_of_eq (by ring)

/-- The comparison step in the proof of Lemma (ca:lem:pde-kinetic-evolution): the ordinary forward
parabolic pairing changes by the weak force-gradient pairing. -/
theorem comparisonForcePairing {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (_hγ : 0 < γ) (_hε : 0 < ε)
    (hLip : LocallyLipschitz U)
    (D : Set (ℝ × Phase d)) (w : ℝ × Phase d → ℝ)
    (G : ℝ × Phase d → Pos d)
    (hw : HasWeakMomentumGradientSpacetimeOn D w G)
    (ψ : ℝ × Phase d → ℝ) (hψ : IsSmoothCompactTimePhaseTest ψ)
    (hψD : tsupport ψ ⊆ D) :
    OrdinaryParabolicTestPairing .forward D U γ ε w ψ =
      OrdinaryParabolicTestPairing .forward D (fun _ => 0) γ ε w ψ +
        ∫ z in D, inner ℝ (gradient U z.2.q) (G z) * ψ z := by
  classical
  let K : Set (ℝ × Phase d) := tsupport ψ
  let Kphase : Set (Phase d) := Prod.snd '' K
  let μK : Measure (ℝ × Phase d) := volume.restrict K
  have hK : IsCompact K := by
    simpa [K, HasCompactSupport] using hψ.2
  have hKmeas : MeasurableSet K := hK.measurableSet
  have hKD : K ⊆ D := hψD
  have hKphase : IsCompact Kphase := hK.image continuous_snd
  have hqcont : Continuous (fun x : Phase d => x.q) :=
    WithLp.continuous_fst 2 (Pos d) (Pos d)
  have hqK : IsCompact (Phase.q '' Kphase) := hKphase.image hqcont
  have hLipU : LocallyLipschitzOn (Set.univ : Set (Pos d)) U :=
    hLip.locallyLipschitzOn (s := Set.univ)
  have hUdata := forceEnergyGradientOnCompact U Set.univ isOpen_univ hLipU
    (Phase.q '' Kphase) hqK (Set.subset_univ _)
  obtain ⟨M, hM0, hMU⟩ := hUdata.2
  have hgradUMeas : Measurable (fun z : ℝ × Phase d => gradient U z.2.q) :=
    hUdata.1.comp (hqcont.measurable.comp continuous_snd.measurable)
  have hgradPCut : Continuous (gradP ψ) ∧ tsupport (gradP ψ) ⊆ K := by
    simpa [K] using forceEnergyMomentumCutoff ψ hψ.1
  obtain ⟨BGradP, hBGradP⟩ := hK.exists_bound_of_continuousOn hgradPCut.1.continuousOn
  let BP : ℝ := |BGradP| + 1
  have hBP : 0 < BP := by dsimp [BP]; positivity
  have hgradPBound : ∀ z ∈ K, ‖gradP ψ z‖ ≤ BP := by
    intro z hz
    calc
      ‖gradP ψ z‖ ≤ BGradP := hBGradP z hz
      _ ≤ |BGradP| + 1 := by linarith [le_abs_self BGradP]
  let A0 : ℝ × Phase d → ℝ := fun z =>
    -dT ψ z - spacetimeLebesgueAdjointFor .forward (fun _ => 0) γ ε ψ z
  let AU : ℝ × Phase d → ℝ := fun z =>
    -dT ψ z - spacetimeLebesgueAdjointFor .forward U γ ε ψ z
  let F : ℝ × Phase d → ℝ := fun z =>
    inner ℝ (gradient U z.2.q) (gradP ψ z)
  let H : ℝ × Phase d → ℝ := fun z =>
    inner ℝ (gradient U z.2.q) (G z) * ψ z
  let f0 : ℝ × Phase d → ℝ := fun z => w z * A0 z
  let fU : ℝ × Phase d → ℝ := fun z => w z * AU z
  let fF : ℝ × Phase d → ℝ := fun z => w z * F z
  have hA0cont : Continuous A0 := by
    have hdt := comparisonForcePairingTimeContDiff ψ hψ.1
    have hq := comparisonForcePairingGradQContDiff ψ hψ.1
    have hp := comparisonForcePairingGradPContDiff ψ hψ.1
    have hlap := comparisonForcePairingLapPContDiff ψ hψ.1
    have hzeroGrad : gradient (fun _ : Pos d => (0 : ℝ)) = 0 := by
      ext i
      simp [gradient]
    have hpcoord : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.p) := by
      change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
        (WithLp.ofLp z.2).2)
      exact WithLp.contDiff_ofLp.snd.comp (by fun_prop)
    have hinnerQ : ContDiff ℝ ∞ (fun z : ℝ × Phase d =>
        inner ℝ z.2.p (gradQ ψ z)) :=
      contDiff_inner.comp (hpcoord.prodMk hq)
    have hgammaP : ContDiff ℝ ∞ (fun z : ℝ × Phase d => γ • z.2.p) := by
      fun_prop
    have hinnerP : ContDiff ℝ ∞ (fun z : ℝ × Phase d =>
        inner ℝ (γ • z.2.p) (gradP ψ z)) :=
      contDiff_inner.comp (hgammaP.prodMk hp)
    have hS0 : ContDiff ℝ ∞ (fun z : ℝ × Phase d =>
        -inner ℝ z.2.p (gradQ ψ z) +
          inner ℝ (γ • z.2.p) (gradP ψ z) + γ * (d : ℝ) * ψ z +
            γ * ε * lapP ψ z) := by
      have hcoef2 : ContDiff ℝ ∞ (fun _ : ℝ × Phase d => γ * (d : ℝ)) := contDiff_const
      have hcoef3 : ContDiff ℝ ∞ (fun _ : ℝ × Phase d => γ * ε) := contDiff_const
      have hterm2 := hcoef2.mul hψ.1
      have hterm3 := hcoef3.mul hlap
      exact hinnerQ.neg.add hinnerP |>.add hterm2 |>.add hterm3
    have hA0smooth : ContDiff ℝ ∞ A0 := by
      dsimp [A0]
      simpa [spacetimeLebesgueAdjointFor, hzeroGrad] using hdt.neg.sub hS0
    exact hA0smooth.continuous
  have hFmeas : Measurable F := by
    change Measurable (fun z : ℝ × Phase d =>
      inner ℝ (gradient U z.2.q) (gradP ψ z))
    exact hgradUMeas.inner hgradPCut.1.measurable
  have hAUeq : AU = fun z => A0 z - F z := by
    funext z
    simp [AU, A0, F, spacetimeLebesgueAdjointFor, inner_add_left,
      inner_smul_left]
    ring_nf
  have hAUmeas : Measurable AU := by
    rw [hAUeq]
    exact hA0cont.measurable.sub hFmeas
  obtain ⟨B0raw, hB0raw⟩ := hK.exists_bound_of_continuousOn hA0cont.continuousOn
  let B0 : ℝ := |B0raw| + 1
  have hB0 : 0 < B0 := by dsimp [B0]; positivity
  have hA0bound : ∀ z ∈ K, ‖A0 z‖ ≤ B0 := by
    intro z hz
    calc
      ‖A0 z‖ ≤ B0raw := hB0raw z hz
      _ ≤ |B0raw| + 1 := by linarith [le_abs_self B0raw]
  have hFbound : ∀ z ∈ K, ‖F z‖ ≤ M * BP := by
    intro z hz
    have hzphase : z.2 ∈ Kphase := ⟨z, hz, rfl⟩
    have hqmem : z.2.q ∈ Phase.q '' Kphase := ⟨z.2, hzphase, rfl⟩
    have hgradU : ‖gradient U z.2.q‖ ≤ M := hMU _ hqmem
    calc
      ‖F z‖ = ‖inner ℝ (gradient U z.2.q) (gradP ψ z)‖ := rfl
      _ ≤ ‖gradient U z.2.q‖ * ‖gradP ψ z‖ :=
        norm_inner_le_norm (𝕜 := ℝ) _ _
      _ ≤ M * BP := mul_le_mul hgradU (hgradPBound z hz) (norm_nonneg _) hM0
  let BAU : ℝ := B0 + M * BP
  have hBAU0 : 0 ≤ BAU := by dsimp [BAU]; positivity
  have hAUbound : ∀ z ∈ K, ‖AU z‖ ≤ BAU := by
    intro z hz
    rw [hAUeq]
    calc
      ‖A0 z - F z‖ ≤ ‖A0 z‖ + ‖F z‖ := norm_sub_le _ _
      _ ≤ B0 + M * BP := add_le_add (hA0bound z hz) (hFbound z hz)
  set_option linter.style.haveILetI false in
  letI comparisonForcePairingMainFiniteK : IsFiniteMeasure μK :=
    ⟨by simpa [μK] using hK.measure_lt_top⟩
  have hwK : MemLp w 2 μK := by
    simpa [μK] using hw.2.2.1 K hK hKD
  have hA0boundAE : ∀ᵐ z ∂μK, ‖A0 z‖ ≤ B0 := by
    filter_upwards [ae_restrict_mem hKmeas] with z hz
    exact hA0bound z hz
  have hAUboundAE : ∀ᵐ z ∂μK, ‖AU z‖ ≤ BAU := by
    filter_upwards [ae_restrict_mem hKmeas] with z hz
    exact hAUbound z hz
  have hFboundAE : ∀ᵐ z ∂μK, ‖F z‖ ≤ M * BP := by
    filter_upwards [ae_restrict_mem hKmeas] with z hz
    exact hFbound z hz
  have hf0Int : Integrable f0 μK :=
    comparisonForcePairingIntegrableMul w A0 hwK
      hA0cont.measurable.aestronglyMeasurable B0 (le_of_lt hB0) hA0boundAE
  have hfUInt : Integrable fU μK :=
    comparisonForcePairingIntegrableMul w AU hwK
      hAUmeas.aestronglyMeasurable BAU hBAU0 hAUboundAE
  have hfFInt : Integrable fF μK :=
    comparisonForcePairingIntegrableMul w F hwK
      hFmeas.aestronglyMeasurable (M * BP) (mul_nonneg hM0 (le_of_lt hBP)) hFboundAE
  have htestZero (z : ℝ × Phase d) (hz : z ∉ K) :=
    comparisonForcePairingTestOperatorsZeroOutside ψ hψ.1 z (by simpa [K] using hz)
  have hFzero (z : ℝ × Phase d) (hz : z ∉ K) : F z = 0 := by
    dsimp [F]
    rw [htestZero z hz |>.2.2.2.1]
    simp
  have hA0zero (z : ℝ × Phase d) (hz : z ∉ K) : A0 z = 0 := by
    simp [A0, spacetimeLebesgueAdjointFor,
      (htestZero z hz).1, (htestZero z hz).2.1, (htestZero z hz).2.2.1,
      (htestZero z hz).2.2.2.1, (htestZero z hz).2.2.2.2]
  have hAUzero (z : ℝ × Phase d) (hz : z ∉ K) : AU z = 0 := by
    rw [hAUeq]
    simp [hA0zero z hz, hFzero z hz]
  have hforceSupport (z : ℝ × Phase d) (hz : z ∉ K) : fF z = 0 := by
    simp [fF, hFzero z hz]
  have hA0Support (z : ℝ × Phase d) (hz : z ∉ K) : f0 z = 0 := by
    simp [f0, hA0zero z hz]
  have hAUSupport (z : ℝ × Phase d) (hz : z ∉ K) : fU z = 0 := by
    simp [fU, hAUzero z hz]
  have hsetIntegral (f : ℝ × Phase d → ℝ) (hf : ∀ z, z ∉ K → f z = 0) :
      ∫ z in D, f z ∂volume = ∫ z in K, f z ∂volume := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hw.1.measurableSet hKD
    intro z hz
    exact hf z hz.2
  have hpairU : OrdinaryParabolicTestPairing .forward D U γ ε w ψ =
      ∫ z in K, fU z ∂volume := by
    change (∫ z in D, fU z ∂volume) = ∫ z in K, fU z ∂volume
    exact hsetIntegral fU hAUSupport
  have hpair0 : OrdinaryParabolicTestPairing .forward D (fun _ => 0) γ ε w ψ =
      ∫ z in K, f0 z ∂volume := by
    change (∫ z in D, f0 z ∂volume) = ∫ z in K, f0 z ∂volume
    exact hsetIntegral f0 hA0Support
  have hlin : ∫ z in K, fU z ∂volume =
      (∫ z in K, f0 z ∂volume) - ∫ z in K, fF z ∂volume := by
    have hpoint (z : ℝ × Phase d) : fU z = f0 z - fF z := by
      simp [fU, f0, fF, hAUeq]
      ring
    calc
      ∫ z in K, fU z ∂volume = ∫ z in K, (f0 z - fF z) ∂volume := by
        apply setIntegral_congr_fun hKmeas
        intro z hz
        exact hpoint z
      _ = (∫ z in K, f0 z ∂volume) - ∫ z in K, fF z ∂volume := by
        simpa [μK] using (integral_sub hf0Int hfFInt)
  have hforceD : ∫ z in D, fF z ∂volume = ∫ z in K, fF z ∂volume :=
    hsetIntegral fF hforceSupport
  have hIBP : ∫ z in D, fF z ∂volume = -∫ z in D, H z ∂volume := by
    simpa [fF, F, H, real_inner_comm] using
      comparisonForcePairingPotentialIntegrationByParts U hLip D w G hw ψ hψ hψD
  calc
    OrdinaryParabolicTestPairing .forward D U γ ε w ψ = ∫ z in K, fU z ∂volume := hpairU
    _ = (∫ z in K, f0 z ∂volume) - ∫ z in K, fF z ∂volume := hlin
    _ = OrdinaryParabolicTestPairing .forward D (fun _ => 0) γ ε w ψ +
          ∫ z in D, H z ∂volume := by
      rw [← hpair0, ← hforceD, hIBP]
      ring_nf

end GKEK.Internal.Cauchy

end
