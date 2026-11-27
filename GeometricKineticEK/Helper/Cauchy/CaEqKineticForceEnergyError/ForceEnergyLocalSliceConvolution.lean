/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.MomentumSobolev
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyCompactSliceConvolution
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyGuardedCompactNeighborhood
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Local slice convolution for the force-energy estimate
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Cauchy

/-- A step in the proof of equation (ca:eq:kinetic-force-energy-error); localization of the
slice-convolution conclusions used. -/
theorem forceEnergyLocalSliceConvolution {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (D : Set (ℝ × Phase d)) (hD : IsOpen D)
    (K : Set (ℝ × Phase d)) (hK : IsCompact K) (r : ℝ)
    (hguard : ∀ z ∈ K,
      Metric.closedBall z.2 r ⊆ {x : Phase d | (z.1, x) ∈ D})
    (f : ℝ × Phase d → E) (hf : LocallyMemLpOn (volume.prod volume) D f)
    (k : Phase d → ℝ) (hk : ContDiff ℝ ∞ k)
    (hkK : tsupport k ⊆ Metric.closedBall 0 r) :
    let c : ℝ × Phase d → E := fun z => ∫ y, k (z.2 - y) • f (z.1, y) ∂volume
    MemLp c 2 ((volume.prod volume).restrict K) ∧
      (∀ v : Phase d, MemLp
        (fun z => fderiv ℝ (fun x => c (z.1, x)) z.2 v)
        2 ((volume.prod volume).restrict K)) ∧
      (∀ᵐ t ∂volume, ∀ x : Phase d, (t, x) ∈ K →
        ContDiffAt ℝ ∞ (fun y => c (t, y)) x) := by
  classical
  dsimp only
  obtain ⟨K₁, L, hK₁, hKK₁, hL, hLD, hLguard⟩ :=
    forceEnergyGuardedCompactNeighborhood D hD K hK r hguard
  let fL : ℝ × Phase d → E := L.indicator f
  let cL : ℝ × Phase d → E := fun z => ∫ y, k (z.2 - y) • fL (z.1, y) ∂volume
  have hLmeas : MeasurableSet L := hL.measurableSet
  have hfL : MemLp fL 2 (volume.prod volume) := by
    exact (memLp_indicator_iff_restrict hLmeas.nullMeasurableSet).2 (hf L hL hLD)
  have hfLCompact : HasCompactSupport fL := by
    apply HasCompactSupport.of_support_subset_isCompact hL
    intro z hz
    by_contra hzL
    exact hz (by simp [fL, hzL])
  have hkCompact : HasCompactSupport k := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Phase d) r)
    exact (subset_tsupport k).trans hkK
  have hcompact := forceEnergyCompactSliceConvolution fL hfL hfLCompact k hk hkCompact
  have hcL : MemLp cL 2 (volume.prod volume) := by
    simpa only [cL] using hcompact.1
  have hcLderiv (v : Phase d) :
      MemLp (fun z : ℝ × Phase d => fderiv ℝ (fun x => cL (z.1, x)) z.2 v)
        2 (volume.prod volume) := by
    simpa only [cL] using hcompact.2.1 v
  have hcLsmooth : ∀ᵐ t ∂volume, ContDiff ℝ ∞ (fun x : Phase d => cL (t, x)) := by
    simpa only [cL] using hcompact.2.2
  let c : ℝ × Phase d → E := fun z => ∫ y, k (z.2 - y) • f (z.1, y) ∂volume
  have hcEq (z : ℝ × Phase d) (hz : z ∈ K₁) : c z = cL z := by
    dsimp [c, cL, fL]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hyk : k (z.2 - y) = 0
    · simp [hyk]
    · have hsupport : z.2 - y ∈ Function.support k := by
        exact Function.mem_support.mpr hyk
      have hts : z.2 - y ∈ tsupport k := (subset_tsupport k) hsupport
      have hyball : y ∈ Metric.closedBall z.2 r := by
        simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hkK hts
      have hyL : (z.1, y) ∈ L := interior_subset (hLguard z hz hyball)
      simp [Set.indicator_of_mem, hyL]
  have hKinterior : K ⊆ interior K₁ := hKK₁
  have hcEqK : c =ᵐ[(volume.prod volume).restrict K] cL := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact hcEq z (interior_subset (hKinterior hz))
  have hc : MemLp c 2 ((volume.prod volume).restrict K) := by
    exact (memLp_congr_ae hcEqK).2
      (hcL.mono_measure (Measure.restrict_le_self (μ := volume.prod volume) (s := K)))
  have hlocalEq (t : ℝ) (x : Phase d) (hx : (t, x) ∈ K) :
      (fun y : Phase d => c (t, y)) =ᶠ[𝓝 x]
        (fun y : Phase d => cL (t, y)) := by
    have hopen : IsOpen (interior K₁) := isOpen_interior
    have hmem : (t, x) ∈ interior K₁ := hKinterior hx
    have hnhds : interior K₁ ∈ 𝓝 (t, x) := hopen.mem_nhds hmem
    have hpull : ∀ᶠ y in 𝓝 x, (t, y) ∈ interior K₁ :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hnhds
    filter_upwards [hpull] with y hy
    exact hcEq (t, y) (interior_subset hy)
  have hderivEq (v : Phase d) :
      (fun z : ℝ × Phase d => fderiv ℝ (fun x => c (z.1, x)) z.2 v) =ᵐ[
        (volume.prod volume).restrict K]
      (fun z => fderiv ℝ (fun x => cL (z.1, x)) z.2 v) := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    have hlocal := hlocalEq z.1 z.2 hz
    have hmaps : fderiv ℝ (fun x : Phase d => c (z.1, x)) z.2 =
        fderiv ℝ (fun x : Phase d => cL (z.1, x)) z.2 :=
      Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hlocal
    exact congrArg (fun A : Phase d →L[ℝ] E => A v) hmaps
  have hderiv (v : Phase d) : MemLp
      (fun z : ℝ × Phase d => fderiv ℝ (fun x => c (z.1, x)) z.2 v)
      2 ((volume.prod volume).restrict K) := by
    apply (memLp_congr_ae (hderivEq v)).2
    exact (hcLderiv v).mono_measure
      (Measure.restrict_le_self (μ := volume.prod volume) (s := K))
  refine ⟨hc, ?_, ?_⟩
  · exact hderiv
  · filter_upwards [hcLsmooth] with t ht
    intro x hx
    exact ht.contDiffAt.congr_of_eventuallyEq (hlocalEq t x hx)

end GKEK.Internal.Cauchy
