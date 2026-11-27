/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MollifierSupport
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyLocalSliceConvolution
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyTimeProductLocallyMemLp
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyUnitTimeProjection
public import GeometricKineticEK.Helper.Std.StdApproximateIdentity
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.Filter

/-!
# Local `L²` convergence for phase convolutions
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open TopologicalSpace Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Cauchy

private theorem localPairing_phaseMollifier_integral {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {s : ℝ // 0 < s}) :
    ∫ x, phaseMollifier φ δ x ∂volume = 1 := by
  let a : ℝ := δ.1⁻¹
  have ha : 0 < a := by simp [a, δ.2]
  have hscale := Measure.integral_comp_smul (μ := (volume : Measure (Phase d))) φ a
  have hfinrank : Module.finrank ℝ (Phase d) = 2 * d := by
    calc
      Module.finrank ℝ (Phase d) = Module.finrank ℝ (Pos d × Pos d) :=
        (WithLp.linearEquiv 2 ℝ (Pos d × Pos d)).finrank_eq
      _ = Module.finrank ℝ (Pos d) + Module.finrank ℝ (Pos d) := Module.finrank_prod
      _ = 2 * d := by simp [Pos, two_mul]
  have hp : 0 < a ^ (2 * d) := pow_pos ha _
  have hnorm : (∫ x, phaseMollifier φ δ x ∂volume) =
      a ^ (2 * d) * ∫ x, φ (a • x) ∂volume := by
    simp only [phaseMollifier, a, ← integral_const_mul]
  rw [hnorm, hscale, hfinrank, hφ.2.2.2.2]
  rw [abs_of_pos (inv_pos.mpr hp)]
  simp only [smul_eq_mul]
  calc
    a ^ (2 * d) * ((a ^ (2 * d))⁻¹ * 1) =
        a ^ (2 * d) * (a ^ (2 * d))⁻¹ := by rw [mul_one]
    _ = 1 := mul_inv_cancel₀ (pow_ne_zero _ (ne_of_gt ha))

private theorem localPairing_phaseVolumeIsAddHaar {d : ℕ} :
    Measure.IsAddHaarMeasure (volume : Measure (Phase d)) := by
  have hmp : MeasurePreserving (WithLp.toLp 2) (volume.prod volume)
      (volume : Measure (WithLp 2 (Pos d × Pos d))) := by
    change MeasurePreserving (WithLp.toLp 2)
      (volume : Measure (Pos d × Pos d)) volume
    simpa only [← Measure.volume_eq_prod] using
      (WithLp.volume_preserving_toLp (Pos d) (Pos d))
  rw [← hmp.map_eq]
  exact ContinuousLinearEquiv.isAddHaarMeasure_map
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm)
    (volume.prod volume)

set_option linter.style.haveILetI false in
private theorem localPairing_phaseVolumeIsNegInvariant {d : ℕ} :
    Measure.IsNegInvariant (volume : Measure (Phase d)) := by
  letI instCauchyLocalPairingNegInvariantHaar :
      Measure.IsAddHaarMeasure (volume : Measure (Phase d)) :=
    localPairing_phaseVolumeIsAddHaar
  refine ⟨?_⟩
  change Measure.map Neg.neg (volume : Measure (Phase d)) = volume
  have hmap := Measure.map_addHaar_smul (volume : Measure (Phase d))
    (r := -1) (by norm_num)
  have hfun : (fun x : Phase d => (-1 : ℝ) • x) = Neg.neg := by
    funext x
    simp
  rw [← hfun, hmap]
  simp

set_option linter.style.haveILetI false in
private theorem localPairing_phaseConvolution_changeVariables
    {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : Phase d → ℝ) (f : Phase d → E) (x : Phase d) :
    (∫ y, k (x - y) • f y ∂volume) =
      ∫ y, k y • f (x - y) ∂volume := by
  letI instCauchyLocalPairingPhaseVolumeHaar : Measure.IsAddHaarMeasure
      (volume : Measure (Phase d)) := localPairing_phaseVolumeIsAddHaar
  letI instCauchyLocalPairingPhaseVolumeNegInvariant :
      Measure.IsNegInvariant (volume : Measure (Phase d)) :=
    localPairing_phaseVolumeIsNegInvariant
  let e : Phase d ≃ᵐ Phase d := MeasurableEquiv.subLeft x
  have hpres0 : MeasurePreserving (fun y : Phase d => x - y) volume volume := by
    simpa only [e] using
      (volume : Measure (Phase d)).measurePreserving_sub_left x
  have he : (fun y : Phase d => x - y) = e := by
    funext y
    rfl
  have hpres : MeasurePreserving e volume volume := by
    simpa only [he] using hpres0
  calc
    (∫ y, k (x - y) • f y ∂volume) =
        ∫ y, (fun z : Phase d => k z • f (x - z)) (e y) ∂volume := by
          apply integral_congr_ae
          filter_upwards [] with y
          rw [show e y = x - y by rfl]
          simp
    _ = ∫ z, k z • f (x - z) ∂volume := by
      exact hpres.integral_comp e.measurableEmbedding
        (fun z : Phase d => k z • f (x - z))

private theorem localPairing_phaseConvolutionMemLp
    {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {s : ℝ // 0 < s}) (f : Phase d → E)
    (hf : LocallyMemLpOn volume Set.univ f) (K : Set (Phase d))
    (hK : IsCompact K) :
    MemLp (fun x => ∫ y, phaseMollifier φ δ (x - y) • f y ∂volume)
      2 (volume.restrict K) ∧
      ContinuousOn (fun x => ∫ y, phaseMollifier φ δ (x - y) • f y ∂volume) K := by
  classical
  let liftF : ℝ × Phase d → E := fun z => f z.2
  let k : Phase d → ℝ := phaseMollifier φ δ
  let Kbar : Set (ℝ × Phase d) := Icc (0 : ℝ) 1 ×ˢ K
  have hKbar : IsCompact Kbar := by
    dsimp [Kbar]
    exact isCompact_Icc.prod hK
  have hLift : LocallyMemLpOn (volume.prod volume) Set.univ liftF := by
    have htime := (forceEnergyTimeProductLocallyMemLp Set.univ f (fun _ => (1 : ℝ))
      continuous_const ⟨0, by norm_num⟩).mp hf
    intro C hC hCuniv
    have hCprod : C ⊆ (Set.univ : Set ℝ) ×ˢ (Set.univ : Set (Phase d)) := by
      intro z hz
      exact ⟨Set.mem_univ _, Set.mem_univ _⟩
    simpa only [liftF, one_smul, Measure.volume_eq_prod] using htime C hC hCprod
  have hkernel := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hguard : ∀ z ∈ Kbar,
      Metric.closedBall z.2 δ.1 ⊆ {x : Phase d | (z.1, x) ∈ (Set.univ : Set (ℝ × Phase d))} := by
    intro z hz x hx
    exact Set.mem_univ _
  have hslice := forceEnergyLocalSliceConvolution
    (D := (Set.univ : Set (ℝ × Phase d))) isOpen_univ Kbar hKbar δ.1 hguard
    liftF hLift k hkernel.1.1 hkernel.2.1
  let conv : Phase d → E := fun x => ∫ y, k (x - y) • f y ∂volume
  have hconvLift : MemLp (fun z : ℝ × Phase d => conv z.2) 2
      ((volume.prod volume).restrict Kbar) := by
    simpa only [conv, k, liftF] using hslice.1
  have hsmooth : ∀ᵐ t ∂volume, ∀ x : Phase d, (t, x) ∈ Kbar →
      ContDiffAt ℝ ∞ (fun y : Phase d => conv y) x := by
    simpa only [conv, k, liftF] using hslice.2.2
  have hIcc : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have hIccpos : 0 < volume (Icc (0 : ℝ) 1) := by
    rw [Real.volume_Icc]
    norm_num
  have hsmoothae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      ∀ x : Phase d, (t, x) ∈ Kbar → ContDiffAt ℝ ∞ (fun y => conv y) x := by
    rw [ae_restrict_iff' hIcc.measurableSet]
    filter_upwards [hsmooth] with t ht htI
    exact ht
  obtain ⟨t, htI, htSmooth⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae (μ := (volume : Measure ℝ))
      (s := Icc (0 : ℝ) 1) (ne_of_gt hIccpos) hsmoothae
  have hconvContinuousOn : ContinuousOn conv K := by
    intro x hx
    have hAt : ContDiffAt ℝ ∞ conv x := by
      apply htSmooth x
      exact ⟨htI, hx⟩
    exact hAt.continuousAt.continuousWithinAt
  have hconvAE : AEStronglyMeasurable conv (volume.restrict K) :=
    hconvContinuousOn.aestronglyMeasurable hK.measurableSet
  have hpres := forceEnergyUnitTimeProjection K hK.measurableSet
  have hnorm : eLpNorm (fun z : ℝ × Phase d => conv z.2) 2
        ((volume.prod volume).restrict Kbar) = eLpNorm conv 2 (volume.restrict K) := by
    exact eLpNorm_comp_measurePreserving hconvAE hpres
  refine ⟨?_, ?_⟩
  · rw [memLp_iff, ← hnorm]
    exact hconvLift.eLpNorm_lt_top
  · exact hconvContinuousOn

/-- A step in the proof of equation (ca:eq:local-pairing); local `L²` membership and strong local
`L²` convergence of phase mollifications. -/
theorem localPairing_phaseConvolutionL2 {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : ℕ → {s : ℝ // 0 < s})
    (hδ : Tendsto (fun n => (δ n).1) atTop (𝓝 0))
    (f : Phase d → E) (hf : LocallyMemLpOn volume Set.univ f)
    (K : Set (Phase d)) (hK : IsCompact K) :
    let fn : ℕ → Phase d → E := fun n x =>
      ∫ y, phaseMollifier φ (δ n) (x - y) • f y ∂volume
    (∀ n, MemLp (fn n) 2 (volume.restrict K)) ∧
      Tendsto (fun n => eLpNorm (fun x => fn n x - f x) 2 (volume.restrict K))
        atTop (𝓝 0) := by
  classical
  let fn : ℕ → Phase d → E := fun n x =>
    ∫ y, phaseMollifier φ (δ n) (x - y) • f y ∂volume
  let liftF : ℝ × Phase d → E := fun z => f z.2
  let Kbar : Set (ℝ × Phase d) := Icc (0 : ℝ) 1 ×ˢ K
  have hKbar : IsCompact Kbar := by
    dsimp [Kbar]
    exact isCompact_Icc.prod hK
  have hLiftLoc : ∀ C : Set (ℝ × Phase d), IsCompact C →
      C ⊆ (Set.univ : Set (ℝ × Phase d)) →
      MemLp liftF 2 ((volume.prod volume).restrict C) := by
    have htime := (forceEnergyTimeProductLocallyMemLp Set.univ f (fun _ => (1 : ℝ))
      continuous_const ⟨0, by norm_num⟩).mp hf
    intro C hC hCuniv
    have hCprod : C ⊆ (Set.univ : Set ℝ) ×ˢ (Set.univ : Set (Phase d)) := by
      intro z hz
      exact ⟨Set.mem_univ _, Set.mem_univ _⟩
    simpa only [liftF, one_smul, Measure.volume_eq_prod] using htime C hC hCprod
  let η : ℕ → Phase d → ℝ := fun n => phaseMollifier φ (δ n)
  have hηCont : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (η n) := by
    intro n
    simpa only [η] using (phaseMollifier_isPhaseTest_and_support φ hφ (δ n)).1.1
  have hηnonneg : ∀ n x, 0 ≤ η n x := by
    intro n x
    simp only [η, phaseMollifier]
    exact mul_nonneg (pow_nonneg (inv_nonneg.mpr (δ n).2.le) _) (hφ.2.1 _)
  have hηint : ∀ n, (∫ x, η n x ∂volume) = 1 := by
    intro n
    exact localPairing_phaseMollifier_integral φ hφ (δ n)
  have hηsupport : ∀ n, tsupport (η n) ⊆ {x : Phase d | ‖x‖ ≤ (δ n).1} := by
    intro n x hx
    have hball := (phaseMollifier_isPhaseTest_and_support φ hφ (δ n)).2.1 hx
    simpa [Metric.mem_closedBall, dist_zero_right] using hball
  have hstd := GKEK.Internal.Std.approximateIdentity_localConvolutionLp
    (A := ℝ) (E := Phase d) (F := E) (p := (2 : ℝ≥0∞))
    (by norm_num) (by norm_num) (⟨Set.univ, isOpen_univ⟩ : Opens (ℝ × Phase d))
    Kbar hKbar (Set.subset_univ _) liftF hLiftLoc η (fun n => (δ n).1)
    hηCont hηnonneg hηint hηsupport (fun n => (δ n).2) hδ
  have hphaseMem (n : ℕ) :
      MemLp (fn n) 2 (volume.restrict K) ∧
        ContinuousOn (fn n) K := by
    simpa only [fn] using localPairing_phaseConvolutionMemLp φ hφ (δ n) f hf K hK
  have hpres := forceEnergyUnitTimeProjection K hK.measurableSet
  have herrorAEM (n : ℕ) :
      AEStronglyMeasurable (fun x => fn n x - f x) (volume.restrict K) :=
    (hphaseMem n).1.aestronglyMeasurable.sub
      (hf K hK (Set.subset_univ _)).aestronglyMeasurable
  have hnorm (n : ℕ) :
      eLpNorm
          (fun z : ℝ × Phase d =>
            (∫ y, (η n y) • liftF (z.1, z.2 - y) ∂volume) - liftF z)
          2 (volume.restrict Kbar) =
        eLpNorm (fun x => fn n x - f x) 2 (volume.restrict K) := by
    calc
      _ = eLpNorm (fun z : ℝ × Phase d => (fn n z.2 - f z.2))
            2 (volume.restrict Kbar) := by
          apply eLpNorm_congr_ae
          filter_upwards [] with z
          dsimp [fn, η, liftF]
          rw [← localPairing_phaseConvolution_changeVariables]
      _ = eLpNorm (fun x => fn n x - f x) 2 (volume.restrict K) :=
        eLpNorm_comp_measurePreserving (herrorAEM n) hpres
  refine ⟨?_, ?_⟩
  · intro n
    exact (hphaseMem n).1
  · exact hstd.congr' (Eventually.of_forall hnorm)

end GKEK.Internal.Cauchy

end

