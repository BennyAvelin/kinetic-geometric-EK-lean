/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyParabolicRegularity
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyWeakMomentumLines
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyGibbsProduct
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergySliceWeakDerivative
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyWeakLinePairing

/-!
# Parabolic weighted force pairing
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ContDiff

namespace GKEK.Internal.Cauchy

private theorem forceEnergyParabolicPairing_coordTsupportSubset
    {d : ℕ} {α : Type*} [TopologicalSpace α]
    (F : α → Pos d) (i : Fin d) :
    tsupport (fun x => F x i) ⊆ tsupport F := by
  change closure (Function.support (fun x => F x i)) ⊆ tsupport F
  apply closure_minimal
  · intro x hx
    change F x i ≠ 0 at hx
    apply subset_tsupport F
    apply Function.mem_support.mpr
    intro hFx
    apply hx
    simp [hFx]
  · exact isClosed_tsupport (f := F)

private theorem forceEnergyParabolicPairing_coordLocallyMemLp
    {d : ℕ} (O : Set (ℝ × Phase d)) (F : ℝ × Phase d → Pos d)
    (hF : LocallyMemLpOn volume O F) (i : Fin d) :
    LocallyMemLpOn volume O (fun z => F z i) := by
  intro J hJ hJO
  let coord : Pos d →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  have hcoord := (hF J hJ hJO).continuousLinearMap_comp coord
  simpa [coord, EuclideanSpace.proj, PiLp.proj_apply] using hcoord

set_option linter.style.haveILetI false in
/-- A step in the proof of equation (ca:eq:kinetic-force-energy-error); the compactly supported
parabolic momentum pairing for the Gibbs weighted product and the integration by parts. -/
theorem forceEnergyParabolicPairing {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (D : Set (ℝ × Phase d)) (hD : IsOpen D)
    (hU : LocallyLipschitzOn (GKEK.projQ (Prod.snd '' D)) U)
    (χ : ℝ × Phase d → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (K : Set (ℝ × Phase d)) (hK : IsCompact K) (hχK : tsupport χ ⊆ K)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {r : ℝ // 0 < r})
    (hguard : ∀ z ∈ K,
      Metric.closedBall z.2 δ.1 ⊆ {x : Phase d | (z.1, x) ∈ D})
    (a : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (w : ℝ × Phase d → ℝ)
    (ha : GKEK.HasWeakMomentumGradientSpacetimeOn D a G)
    (hw : LocallyMemLpOn (volume.prod volume) D w) :
    let ρ : ℝ × Phase d → ℝ := fun z => GKEK.gibbsDensity U ε z.2
    let F : ℝ × Phase d → Pos d := fun z => forceCommutator U φ δ w z.1 z.2
    let Q : ℝ × Phase d → Pos d := fun z =>
      (χ z * ρ z) • G z + (a z * ρ z) • GKEK.gradP χ z -
        (ε⁻¹ * χ z * a z * ρ z) • z.2.p
    AEStronglyMeasurable ρ ((volume.prod volume).restrict K) ∧
      MemLp F 2 ((volume.prod volume).restrict K) ∧
      MemLp (momentumDivergence F) 2 ((volume.prod volume).restrict K) ∧
      (∀ᵐ t ∂volume, ∀ x : Phase d, (t, x) ∈ K → ∀ i,
        ContDiffAt ℝ ∞ (fun p : Pos d => F (t, Phase.mk x.q p) i) x.p) ∧
      GKEK.HasWeakMomentumGradientSpacetimeOn D
        (fun z => χ z * a z * ρ z) Q ∧
      MemLp Q 2 ((volume.prod volume).restrict K) ∧
      ∫ z in K, χ z * a z * ρ z * momentumDivergence F z ∂(volume.prod volume) =
        -∫ z in K, inner ℝ (F z) (Q z) ∂(volume.prod volume) := by
  classical
  let ρ : ℝ × Phase d → ℝ := fun z => GKEK.gibbsDensity U ε z.2
  let F : ℝ × Phase d → Pos d := fun z => forceCommutator U φ δ w z.1 z.2
  let Q : ℝ × Phase d → Pos d := fun z =>
    (χ z * ρ z) • G z + (a z * ρ z) • GKEK.gradP χ z -
      (ε⁻¹ * χ z * a z * ρ z) • z.2.p
  let v : ℝ × Phase d → ℝ := fun z => χ z * a z * ρ z
  change AEStronglyMeasurable ρ ((volume.prod volume).restrict K) ∧
    MemLp F 2 ((volume.prod volume).restrict K) ∧
    MemLp (momentumDivergence F) 2 ((volume.prod volume).restrict K) ∧
    (∀ᵐ t ∂volume, ∀ x : Phase d, (t, x) ∈ K → ∀ i,
      ContDiffAt ℝ ∞ (fun p : Pos d => F (t, Phase.mk x.q p) i) x.p) ∧
    GKEK.HasWeakMomentumGradientSpacetimeOn D v Q ∧
    MemLp Q 2 ((volume.prod volume).restrict K) ∧
    ∫ z in K, v z * momentumDivergence F z ∂(volume.prod volume) =
      -∫ z in K, inner ℝ (F z) (Q z) ∂(volume.prod volume)
  have hKD : K ⊆ D := by
    intro z hz
    have hzball : z.2 ∈ Metric.closedBall z.2 δ.1 := by
      rw [Metric.mem_closedBall]
      simp [δ.2.le]
    exact hguard z hz hzball
  obtain ⟨O, hO, hKO, hOD, hFprod, hFderivprod, hFsmooth⟩ :=
    forceEnergyParabolicRegularity U D hD hU K hK φ hφ δ hguard w hw
  have hFvol : LocallyMemLpOn volume O F := by
    intro J hJ hJO
    simpa only [Measure.volume_eq_prod ℝ (Phase d)] using hFprod J hJ hJO
  have hFderivvol (i : Fin d) :
      LocallyMemLpOn volume O
        (GKEK.spacetimeMomentumPartial (fun z => F z i) i) := by
    intro J hJ hJO
    simpa only [Measure.volume_eq_prod ℝ (Phase d)] using hFderivprod i J hJ hJO
  have hprod := forceEnergyGibbsProduct U ε hε D hU χ hχ a G ha
  have hρD : ContinuousOn ρ D := hprod.1
  have hweakQ : GKEK.HasWeakMomentumGradientSpacetimeOn D v Q := hprod.2.1
  have hvD : LocallyMemLpOn volume D v := hweakQ.2.2.1
  have hQD : LocallyMemLpOn volume D Q := hweakQ.2.2.2.1
  have hvSupport : tsupport v ⊆ K := hprod.2.2.1.trans hχK
  have hQSupport : tsupport Q ⊆ K := hprod.2.2.2.trans hχK
  have hρmeas : AEStronglyMeasurable ρ ((volume.prod volume).restrict K) := by
    have hρext : Measurable (D.piecewise ρ (fun _ => 0)) :=
      hρD.measurable_piecewise continuousOn_const hD.measurableSet
    have hρeq : D.piecewise ρ (fun _ => 0) =ᵐ[(volume.prod volume).restrict K] ρ := by
      filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
      simp [hKD hz]
    exact hρext.aestronglyMeasurable.congr hρeq
  have hFmem : MemLp F 2 ((volume.prod volume).restrict K) := hFprod K hK hKO
  have hQmem : MemLp Q 2 ((volume.prod volume).restrict K) := hQD K hK hKD
  have hdivmem : MemLp (momentumDivergence F) 2
      ((volume.prod volume).restrict K) := by
    have hdivEq : momentumDivergence F = fun z =>
        ∑ i : Fin d, GKEK.spacetimeMomentumPartial (fun y => F y i) i z := by
      funext z
      rfl
    rw [hdivEq]
    exact memLp_finsetSum Finset.univ (fun i hi => hFderivprod i K hK hKO)
  have hFsmoothK : ∀ᵐ t ∂volume, ∀ x : Phase d, (t, x) ∈ K → ∀ i,
      ContDiffAt ℝ ∞ (fun p : Pos d => F (t, Phase.mk x.q p) i) x.p := by
    filter_upwards [hFsmooth] with t ht
    intro x hx i
    exact ht x (hKO hx) i
  have hvO : LocallyMemLpOn volume O v := by
    intro J hJ hJO
    exact hvD J hJ (hJO.trans hOD)
  have hQO : LocallyMemLpOn volume O Q := by
    intro J hJ hJO
    exact hQD J hJ (hJO.trans hOD)
  have hQcoordO (i : Fin d) : LocallyMemLpOn volume O (fun z => Q z i) :=
    forceEnergyParabolicPairing_coordLocallyMemLp O Q hQO i
  have hFcoordO (i : Fin d) : LocallyMemLpOn volume O (fun z => F z i) :=
    forceEnergyParabolicPairing_coordLocallyMemLp O F hFvol i
  have hlineV_D :=
    (forceEnergyWeakMomentumLines D hD v Q hvD hQD).1 hweakQ
  have hlineV (i : Fin d) :
      TauCeti.HasWeakLineDerivOn volume ⟨O, hO⟩ v (fun z => Q z i)
        (0, Phase.mk 0 (EuclideanSpace.single i 1)) :=
    (hlineV_D i).mono hOD
  have hlineF (i : Fin d) :
      TauCeti.HasWeakLineDerivOn volume ⟨O, hO⟩ (fun z => F z i)
        (GKEK.spacetimeMomentumPartial (fun z => F z i) i)
        (0, Phase.mk 0 (EuclideanSpace.single i 1)) := by
    apply forceEnergySliceWeakDerivative O hO (fun z => F z i) i
    · exact hFcoordO i
    · exact hFderivvol i
    · filter_upwards [hFsmooth] with t ht
      intro x hx
      exact (ht x hx i).differentiableAt (by simp)
  have hQiSupport (i : Fin d) : tsupport (fun z => Q z i) ⊆ K :=
    (forceEnergyParabolicPairing_coordTsupportSubset Q i).trans hQSupport
  letI instCauchyForceEnergyParabolicPairingLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) :=
    ⟨by norm_num⟩
  letI instCauchyForceEnergyParabolicPairingFiniteMeasureK :
      IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  have htermLeft (i : Fin d) :
      Integrable (fun z => v z * GKEK.spacetimeMomentumPartial (fun y => F y i) i z)
        (volume.restrict K) := by
    have hprodLp : MemLp
        (fun z => v z * GKEK.spacetimeMomentumPartial (fun y => F y i) i z)
        1 (volume.restrict K) :=
      (hvO K hK hKO).mul (hFderivvol i K hK hKO) (hpqr := by
        refine ⟨?_⟩
        rw [ENNReal.inv_two_add_inv_two]
        simp)
    exact hprodLp.integrable (by norm_num)
  have htermRight (i : Fin d) :
      Integrable (fun z => F z i * Q z i) (volume.restrict K) := by
    have hprodLp : MemLp (fun z => F z i * Q z i) 1 (volume.restrict K) :=
      (hFcoordO i K hK hKO).mul (hQcoordO i K hK hKO) (hpqr := by
        refine ⟨?_⟩
        rw [ENNReal.inv_two_add_inv_two]
        simp)
    exact hprodLp.integrable (by norm_num)
  have hpair (i : Fin d) :
      ∫ z in K, v z * GKEK.spacetimeMomentumPartial (fun y => F y i) i z ∂volume =
        -∫ z in K, F z i * Q z i ∂volume := by
    exact forceEnergyWeakLinePairing (μ := (volume : Measure (ℝ × Phase d)))
      ⟨O, hO⟩ K hK hKO (0, Phase.mk 0 (EuclideanSpace.single i 1))
      v (fun z => Q z i) (fun z => F z i)
      (GKEK.spacetimeMomentumPartial (fun z => F z i) i)
      (hlineV i) (hlineF i) hvO (hQcoordO i) (hFcoordO i) (hFderivvol i)
      hvSupport (hQiSupport i)
  have hsumLeft :
      ∫ z in K, v z * momentumDivergence F z ∂volume =
        ∑ i : Fin d,
          ∫ z in K, v z * GKEK.spacetimeMomentumPartial (fun y => F y i) i z ∂volume := by
    calc
      ∫ z in K, v z * momentumDivergence F z ∂volume =
          ∫ z in K, ∑ i : Fin d,
            v z * GKEK.spacetimeMomentumPartial (fun y => F y i) i z ∂volume := by
              apply integral_congr_ae
              filter_upwards with z
              rw [show momentumDivergence F z =
                ∑ i : Fin d, GKEK.spacetimeMomentumPartial (fun y => F y i) i z by rfl,
                Finset.mul_sum]
      _ = ∑ i : Fin d,
          ∫ z in K, v z * GKEK.spacetimeMomentumPartial (fun y => F y i) i z ∂volume := by
            rw [integral_finsetSum Finset.univ (fun i hi => htermLeft i)]
  have hsumRight :
      ∑ i : Fin d, ∫ z in K, F z i * Q z i ∂volume =
        ∫ z in K, inner ℝ (F z) (Q z) ∂volume := by
    calc
      ∑ i : Fin d, ∫ z in K, F z i * Q z i ∂volume =
          ∫ z in K, ∑ i : Fin d, F z i * Q z i ∂volume := by
            symm
            rw [integral_finsetSum Finset.univ (fun i hi => htermRight i)]
      _ = ∫ z in K, inner ℝ (F z) (Q z) ∂volume := by
            apply integral_congr_ae
            filter_upwards with z
            simp [PiLp.inner_apply, mul_comm]
  have hsumPair :
      (∑ i : Fin d,
        ∫ z in K, v z * GKEK.spacetimeMomentumPartial (fun y => F y i) i z ∂volume) =
        -(∑ i : Fin d, ∫ z in K, F z i * Q z i ∂volume) := by
    calc
      _ = ∑ i : Fin d, -(∫ z in K, F z i * Q z i ∂volume) :=
        Finset.sum_congr rfl (fun i hi => hpair i)
      _ = _ := by simp
  have hpairVolume :
      ∫ z in K, v z * momentumDivergence F z ∂volume =
        -∫ z in K, inner ℝ (F z) (Q z) ∂volume := by
    calc
      ∫ z in K, v z * momentumDivergence F z ∂volume =
          ∑ i : Fin d,
            ∫ z in K, v z * GKEK.spacetimeMomentumPartial (fun y => F y i) i z ∂volume :=
              hsumLeft
      _ = -(∑ i : Fin d, ∫ z in K, F z i * Q z i ∂volume) := hsumPair
      _ = -∫ z in K, inner ℝ (F z) (Q z) ∂volume := by rw [hsumRight]
  refine ⟨hρmeas, hFmem, hdivmem, hFsmoothK, hweakQ, hQmem, ?_⟩
  simpa only [Measure.volume_eq_prod ℝ (Phase d)] using hpairVolume

end GKEK.Internal.Cauchy

end
