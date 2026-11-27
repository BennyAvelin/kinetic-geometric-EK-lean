/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.MomentumSobolev
public import GeometricKineticEK.Helper.Wells.EqThermalRescaled.TestDerivatives

/-!
# Weak momentum divergence for compactly supported vector fields
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace GKEK.Internal.Wells

private theorem thermal_weak_divergence_partial_zero_of_not_mem_tsupport
    {d : ℕ} (ψ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (i : Fin d) (hz : z ∉ tsupport ψ) :
    GKEK.spacetimeMomentumPartial ψ i z = 0 := by
  have hslice : z.2.p ∉ tsupport
      (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) := by
    intro hp
    have hpair : ContDiff ℝ ∞ (fun p : GKEK.Pos d => (z.2.q, p)) := by
      fun_prop
    have hphasecont : Continuous (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
      change Continuous (fun p : GKEK.Pos d => WithLp.toLp 2 (z.2.q, p))
      exact ((WithLp.contDiff_toLp (𝕜 := ℝ) (n := ∞)).comp hpair).continuous
    have hslicecont : Continuous
        (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) :=
      (Continuous.prodMk_right z.1).comp hphasecont
    have hp' := tsupport_comp_subset_preimage
      (f := fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) ψ hslicecont hp
    have hmk : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
      apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
      apply Prod.ext
      · simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
          WithLp.equiv_apply, WithLp.ofLp_fst]
      · simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
          WithLp.equiv_apply, WithLp.ofLp_snd]
    exact hz (by simpa [hmk] using hp')
  change fderiv ℝ (fun p : GKEK.Pos d =>
      ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p (EuclideanSpace.single i 1) = 0
  rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) hslice]
  simp

private theorem thermal_weak_divergence_component_support {d : ℕ}
    (F : ℝ × GKEK.Phase d → GKEK.Pos d) (i : Fin d) :
    tsupport (fun z => F z i) ⊆ tsupport F := by
  change closure (Function.support fun z => F z i) ⊆ tsupport F
  apply closure_minimal
  · intro z hz
    by_contra hzF
    have hFzero : F z = 0 := image_eq_zero_of_notMem_tsupport hzF
    have hcoord : F z i = 0 := by simp [hFzero]
    have hcoord_ne : F z i ≠ 0 := by simpa [Function.mem_support] using hz
    exact hcoord_ne hcoord
  · exact isClosed_tsupport (f := F)

private theorem thermal_weak_divergence_gradient_coord {d : ℕ}
    (f : GKEK.Pos d → ℝ) (x : GKEK.Pos d) (i : Fin d) :
    fderiv ℝ f x (EuclideanSpace.single i 1) = gradient f x i := by
  calc
    fderiv ℝ f x (EuclideanSpace.single i 1) =
        inner ℝ (gradient f x) (EuclideanSpace.single i (1 : ℝ)) :=
      (inner_gradient_left (f := f) (x := x)
        (y := EuclideanSpace.single i (1 : ℝ))).symm
    _ = gradient f x i := by
      rw [EuclideanSpace.inner_single_right]
      simp

set_option linter.style.haveILetI false
/-- The component weak-gradient identities combine into the divergence identity for a compactly
supported smooth vector field, a step in the proof of equation (eq:thermal-rescaled). -/
theorem thermal_weak_momentum_divergence {d : ℕ}
    (O : Set (ℝ × GKEK.Phase d)) (u : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn O u G)
    (F : ℝ × GKEK.Phase d → GKEK.Pos d) (hF : ContDiff ℝ ∞ F)
    (hFc : HasCompactSupport F) (hFO : tsupport F ⊆ O) :
    (∫ z in O, u z *
      (∑ i : Fin d, GKEK.spacetimeMomentumPartial (fun y => F y i) i z) ∂volume) =
      -(∫ z in O, inner ℝ (G z) (F z) ∂volume) := by
  classical
  rcases hweak with ⟨hOopen, hGmeas, huLocal, hGLocal, hderiv⟩
  let S : Set (ℝ × GKEK.Phase d) := tsupport F
  have hScompact : IsCompact S := by
    simpa [S, HasCompactSupport] using hFc
  have hSfinite : IsFiniteMeasure (volume.restrict S) := by
    apply (isFiniteMeasure_restrict).2
    exact hScompact.measure_lt_top.ne
  letI instThermalWeakDivergenceFiniteSupport : IsFiniteMeasure (volume.restrict S) :=
    hSfinite
  have hSsubO : S ⊆ O := hFO
  have huS : MemLp u (2 : ℝ≥0∞) (volume.restrict S) :=
    huLocal S hScompact hSsubO
  have hGS : MemLp G (2 : ℝ≥0∞) (volume.restrict S) :=
    hGLocal S hScompact hSsubO
  have hSmeas : MeasurableSet O := hOopen.measurableSet
  have hpartial_test (i : Fin d) :
      let fi : ℝ × GKEK.Phase d → ℝ := fun z => F z i
      GKEK.IsSmoothCompactTimePhaseTest fi := by
    dsimp
    let fi : ℝ × GKEK.Phase d → ℝ := fun z => F z i
    have hfiS : tsupport fi ⊆ S := by
      simpa [fi, S] using thermal_weak_divergence_component_support F i
    have hfi_compact : HasCompactSupport fi := by
      apply HasCompactSupport.of_support_subset_isCompact hScompact
      exact (subset_tsupport _).trans hfiS
    have hfi_smooth : ContDiff ℝ ∞ fi := by
      apply (contDiff_piLp (2 : ℝ≥0∞)).1 hF i
    exact ⟨hfi_smooth, hfi_compact⟩
  have hpartial_eq (i : Fin d) :
      (fun z => GKEK.spacetimeMomentumPartial (fun y => F y i) i z) =
        fun z => GKEK.gradP (fun y => F y i) z i := by
    funext z
    change fderiv ℝ
        (fun p : GKEK.Pos d => (fun y => F y i) (z.1, GKEK.Phase.mk z.2.q p))
        z.2.p (EuclideanSpace.single i 1) =
      (gradient (fun p : GKEK.Pos d => (fun y => F y i)
        (z.1, GKEK.Phase.mk z.2.q p)) z.2.p) i
    exact thermal_weak_divergence_gradient_coord _ _ i
  have hpartialS (i : Fin d) :
      tsupport (fun z => GKEK.spacetimeMomentumPartial (fun y => F y i) i z) ⊆ S := by
    rw [hpartial_eq]
    have hgrad := (thermal_test_derivatives (fun y => F y i)
      ((hpartial_test i).1)).2.2.1
    exact (tsupport_comp_subset (g := fun v : GKEK.Pos d => v i) rfl
      (GKEK.gradP (fun y => F y i))).trans
      (hgrad.2.trans (by
        simpa [S] using thermal_weak_divergence_component_support F i))
  have hpartial_cont (i : Fin d) :
      Continuous (fun z => GKEK.spacetimeMomentumPartial (fun y => F y i) i z) := by
    rw [hpartial_eq]
    have hgrad := (thermal_test_derivatives (fun y => F y i)
      ((hpartial_test i).1)).2.2.1
    exact ((contDiff_piLp (2 : ℝ≥0∞)).1 hgrad.1 i).continuous
  have hpartial_compact (i : Fin d) :
      HasCompactSupport
        (fun z => GKEK.spacetimeMomentumPartial (fun y => F y i) i z) := by
    apply HasCompactSupport.of_support_subset_isCompact hScompact
    exact (subset_tsupport _).trans (hpartialS i)
  have hpartialS2 (i : Fin d) :
      MemLp (fun z => GKEK.spacetimeMomentumPartial (fun y => F y i) i z)
        (2 : ℝ≥0∞) (volume.restrict S) := by
    have htop : MemLp
        (fun z => GKEK.spacetimeMomentumPartial (fun y => F y i) i z)
        (⊤ : ℝ≥0∞) volume :=
      (hpartial_cont i).memLp_of_hasCompactSupport (hpartial_compact i)
    exact (htop.mono_measure Measure.restrict_le_self).mono_exponent (by norm_num)
  have hfiS2 (i : Fin d) :
      MemLp (fun z => F z i) (2 : ℝ≥0∞) (volume.restrict S) := by
    have htop : MemLp (fun z => F z i) (⊤ : ℝ≥0∞) volume :=
      ((hpartial_test i).1.continuous).memLp_of_hasCompactSupport
        ((hpartial_test i).2)
    exact (htop.mono_measure Measure.restrict_le_self).mono_exponent (by norm_num)
  have hGcoordS (i : Fin d) :
      MemLp (fun z => G z i) (2 : ℝ≥0∞) (volume.restrict S) := by
    let L : GKEK.Pos d →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have h := hGS.continuousLinearMap_comp L
    simpa [L, EuclideanSpace.proj, PiLp.proj_apply] using h
  have hleftS (i : Fin d) :
      Integrable (fun z => u z *
        GKEK.spacetimeMomentumPartial (fun y => F y i) i z)
        (volume.restrict S) := by
    apply memLp_one_iff_integrable.mp
    exact MemLp.mul (hpqr := ENNReal.HolderConjugate.instTwoTwo)
      huS (hpartialS2 i)
  have hrightS (i : Fin d) :
      Integrable (fun z => G z i * F z i) (volume.restrict S) := by
    apply memLp_one_iff_integrable.mp
    exact MemLp.mul (hpqr := ENNReal.HolderConjugate.instTwoTwo)
      (hGcoordS i) (hfiS2 i)
  have hleftZero (i : Fin d) (z : ℝ × GKEK.Phase d) (hz : z ∉ S) :
      u z * GKEK.spacetimeMomentumPartial (fun y => F y i) i z = 0 := by
    have hzi : z ∉ tsupport (fun y => F y i) := by
      intro h
      exact hz (thermal_weak_divergence_component_support F i h)
    simp [thermal_weak_divergence_partial_zero_of_not_mem_tsupport _ z i hzi]
  have hrightZero (i : Fin d) (z : ℝ × GKEK.Phase d) (hz : z ∉ S) :
      G z i * F z i = 0 := by
    have hzi : z ∉ tsupport (fun y => F y i) := by
      intro h
      exact hz (thermal_weak_divergence_component_support F i h)
    have hFi0 : (fun y : ℝ × GKEK.Phase d => F y i) z = 0 := by
      by_contra hne
      have hsupport : z ∈ Function.support (fun y : ℝ × GKEK.Phase d => F y i) := by
        simpa [Function.mem_support] using hne
      exact hzi (subset_tsupport _ hsupport)
    have hFi0' : F z i = 0 := hFi0
    simp [hFi0']
  have hleftOS (i : Fin d) :
      ∫ z in O, u z * GKEK.spacetimeMomentumPartial (fun y => F y i) i z ∂volume =
        ∫ z in S, u z * GKEK.spacetimeMomentumPartial (fun y => F y i) i z ∂volume := by
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hSmeas hSsubO
      (fun z hz => hleftZero i z hz.2)
  have hrightOS (i : Fin d) :
      ∫ z in O, G z i * F z i ∂volume = ∫ z in S, G z i * F z i ∂volume := by
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hSmeas hSsubO
      (fun z hz => hrightZero i z hz.2)
  have hcomponentS (i : Fin d) :
      ∫ z in S, u z * GKEK.spacetimeMomentumPartial (fun y => F y i) i z ∂volume =
        -∫ z in S, G z i * F z i ∂volume := by
    have h := hderiv (fun y => F y i) (hpartial_test i)
      ((thermal_weak_divergence_component_support F i).trans hSsubO) i
    rw [hleftOS i, hrightOS i] at h
    exact h
  have hdivZero (z : ℝ × GKEK.Phase d) (hz : z ∉ S) :
      u z * (∑ i : Fin d,
        GKEK.spacetimeMomentumPartial (fun y => F y i) i z) = 0 := by
    have hsumzero : ∑ i : Fin d,
        GKEK.spacetimeMomentumPartial (fun y => F y i) i z = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hzi : z ∉ tsupport (fun y => F y i) := by
          intro h
          exact hz (thermal_weak_divergence_component_support F i h)
        exact thermal_weak_divergence_partial_zero_of_not_mem_tsupport _ z i hzi
    simp [hsumzero]
  have hinnerZero (z : ℝ × GKEK.Phase d) (hz : z ∉ S) :
      inner ℝ (G z) (F z) = 0 := by
    have hFzero : F z = 0 := image_eq_zero_of_notMem_tsupport hz
    simp [hFzero]
  have hleftSum :
      (∫ z in S, u z *
        (∑ i : Fin d, GKEK.spacetimeMomentumPartial (fun y => F y i) i z) ∂volume) =
        ∑ i : Fin d, ∫ z in S,
          u z * GKEK.spacetimeMomentumPartial (fun y => F y i) i z ∂volume := by
    calc
      (∫ z, u z *
          (∑ i : Fin d, GKEK.spacetimeMomentumPartial (fun y => F y i) i z)
          ∂(volume.restrict S)) =
          ∫ z, ∑ i : Fin d,
            u z * GKEK.spacetimeMomentumPartial (fun y => F y i) i z
            ∂(volume.restrict S) := by
              apply integral_congr_ae
              filter_upwards [] with z
              rw [Finset.mul_sum]
      _ = ∑ i : Fin d, ∫ z,
            u z * GKEK.spacetimeMomentumPartial (fun y => F y i) i z
            ∂(volume.restrict S) := by
              exact integral_finsetSum (Finset.univ : Finset (Fin d))
                (f := fun (i : Fin d) (z : ℝ × GKEK.Phase d) =>
                  u z * GKEK.spacetimeMomentumPartial (fun y => F y i) i z)
                (by intro i hi; exact hleftS i)
  have hrightSum :
      (∫ z in S, inner ℝ (G z) (F z) ∂volume) =
        ∑ i : Fin d, ∫ z in S, G z i * F z i ∂volume := by
    rw [show (fun z => inner ℝ (G z) (F z)) =
        fun z => ∑ i : Fin d, G z i * F z i by
          funext z
          exact (by simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm])]
    exact integral_finsetSum (Finset.univ : Finset (Fin d))
      (f := fun (i : Fin d) (z : ℝ × GKEK.Phase d) => G z i * F z i)
      (by intro i hi; exact hrightS i)
  have hleftO :
      ∫ z in O, u z *
        (∑ i : Fin d, GKEK.spacetimeMomentumPartial (fun y => F y i) i z) ∂volume =
        ∫ z in S, u z *
          (∑ i : Fin d, GKEK.spacetimeMomentumPartial (fun y => F y i) i z) ∂volume := by
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hSmeas hSsubO
      (fun z hz => hdivZero z hz.2)
  have hrightO :
      ∫ z in O, inner ℝ (G z) (F z) ∂volume =
        ∫ z in S, inner ℝ (G z) (F z) ∂volume := by
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hSmeas hSsubO
      (fun z hz => hinnerZero z hz.2)
  rw [hleftO, hleftSum]
  calc
    (∑ i : Fin d, ∫ z in S,
        u z * GKEK.spacetimeMomentumPartial (fun y => F y i) i z ∂volume) =
      ∑ i : Fin d, -(∫ z in S, G z i * F z i ∂volume) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hcomponentS i
    _ = -(∫ z in S, inner ℝ (G z) (F z) ∂volume) := by
      rw [hrightSum]
      simp
    _ = -(∫ z in O, inner ℝ (G z) (F z) ∂volume) := by rw [hrightO]

end GKEK.Internal.Wells

end
