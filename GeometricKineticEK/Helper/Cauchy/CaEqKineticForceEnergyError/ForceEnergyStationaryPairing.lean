/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyParabolicPairing
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyUnitTimeProjection
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyTimeProductLocallyMemLp
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyTimeProductWeakMomentum
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Stationary weighted force pairing
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace GKEK.Internal.Cauchy

private theorem forceEnergyStationaryPairing_gradLift {d : ℕ}
    (η : ℝ → ℝ) (χ : Phase d → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (t : ℝ) (x : Phase d) :
    GKEK.gradP (fun z : ℝ × Phase d => η z.1 * χ z.2) (t, x) =
      η t • GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0, x) := by
  let f : Pos d → ℝ := fun p => χ (Phase.mk x.q p)
  have hfcd : ContDiff ℝ ∞ f := by
    exact hχ.comp (by
      change ContDiff ℝ ∞ (fun p : Pos d => WithLp.toLp 2 (x.q, p))
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id))
  have hf : DifferentiableAt ℝ f x.p := by
    exact (hfcd.differentiable (by simp)).differentiableAt
  rw [GKEK.gradP, GKEK.gradP]
  change (InnerProductSpace.toDual ℝ (Pos d)).symm
      (fderiv ℝ (fun p => η t * f p) x.p) =
    η t • (InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ f x.p)
  rw [fderiv_const_mul hf]
  simp

set_option linter.style.haveILetI false in
/-- A step in the proof of equation (ca:eq:kinetic-force-energy-error); reduce the stationary
momentum pairing to the parabolic pairing using a normalized time bump, as. -/
theorem forceEnergyStationaryPairing {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (D : Set (Phase d)) (hD : IsOpen D)
    (hU : LocallyLipschitzOn (GKEK.projQ D) U)
    (χ : Phase d → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (K : Set (Phase d)) (hK : IsCompact K) (hχK : tsupport χ ⊆ K)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {r : ℝ // 0 < r})
    (hguard : ∀ x ∈ K, Metric.closedBall x δ.1 ⊆ D)
    (a : Phase d → ℝ) (G : Phase d → Pos d) (w : Phase d → ℝ)
    (ha : GKEK.HasWeakMomentumGradientOn D a G)
    (hw : LocallyMemLpOn volume D w) :
    let F : Phase d → Pos d := fun x =>
      forceCommutator U φ δ (fun z => w z.2) 0 x
    let ρ : Phase d → ℝ := fun x => GKEK.gibbsDensity U ε x
    let Q : Phase d → Pos d := fun x =>
      (χ x * ρ x) • G x + (a x * ρ x) • GKEK.gradP (fun z => χ z.2) (0, x) -
        (ε⁻¹ * χ x * a x * ρ x) • x.p
    AEStronglyMeasurable ρ (volume.restrict K) ∧
      MemLp F 2 (volume.restrict K) ∧
      MemLp (fun x => momentumDivergence (fun z : ℝ × Phase d => F z.2) (0, x))
        2 (volume.restrict K) ∧
      (∀ x ∈ K, ∀ i, ContDiffAt ℝ ∞ (fun p : Pos d => F (Phase.mk x.q p) i) x.p) ∧
      GKEK.HasWeakMomentumGradientOn D (fun x => χ x * a x * ρ x) Q ∧
      MemLp Q 2 (volume.restrict K) ∧
      ∫ x in K, χ x * a x * ρ x *
          momentumDivergence (fun z : ℝ × Phase d => F z.2) (0, x) ∂volume =
        -∫ x in K, inner ℝ (F x) (Q x) ∂volume := by
  classical
  let I : Set ℝ := Icc (0 : ℝ) 1
  let Ks : Set (ℝ × Phase d) := I ×ˢ K
  let E : Set (ℝ × Phase d) := univ ×ˢ D
  let β : ContDiffBump (1 / 2 : ℝ) :=
    ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let η : ℝ → ℝ := β.normed volume
  let χs : ℝ × Phase d → ℝ := fun z => η z.1 * χ z.2
  let as : ℝ × Phase d → ℝ := fun z => a z.2
  let Gs : ℝ × Phase d → Pos d := fun z => G z.2
  let ws : ℝ × Phase d → ℝ := fun z => w z.2
  let ρ : Phase d → ℝ := fun x => GKEK.gibbsDensity U ε x
  let F : Phase d → Pos d := fun x => forceCommutator U φ δ ws 0 x
  let Fs : ℝ × Phase d → Pos d := fun z => forceCommutator U φ δ ws z.1 z.2
  let Q : Phase d → Pos d := fun x =>
    (χ x * ρ x) • G x + (a x * ρ x) • GKEK.gradP (fun z => χ z.2) (0, x) -
      (ε⁻¹ * χ x * a x * ρ x) • x.p
  have hI : IsCompact I := isCompact_Icc
  have hImeas : MeasurableSet I := hI.measurableSet
  have hKs : IsCompact Ks := hI.prod hK
  have hKsMeas : MeasurableSet Ks := hKs.measurableSet
  have hρdef : ∀ x, ρ x = GKEK.gibbsDensity U ε x := fun _ => rfl
  have hβintegral : (∫ t, η t ∂volume) = 1 := by
    dsimp [η]
    exact β.integral_normed
  have hηsupport : tsupport η ⊆ I := by
    change tsupport (β.normed volume) ⊆ I
    rw [β.tsupport_normed_eq]
    intro t ht
    rw [Metric.mem_closedBall, Real.dist_eq] at ht
    change 0 ≤ t ∧ t ≤ 1
    have ht' := abs_le.mp ht
    constructor <;> linarith
  have hηI : (∫ t in I, η t ∂volume) = 1 := by
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero]
    · exact hβintegral
    · filter_upwards with t ht
      apply image_eq_zero_of_notMem_tsupport
      intro hts
      exact ht (hηsupport hts)
  have hηne : ∃ t, η t ≠ 0 := by
    refine ⟨(1 / 2 : ℝ), ?_⟩
    have hβint : 0 < ∫ t, β t ∂volume := β.integral_pos
    have hβcenter : β (1 / 2 : ℝ) = 1 := by
      apply β.one_of_mem_closedBall
      rw [Metric.mem_closedBall, dist_self]
      exact β.rIn_pos.le
    change β.normed volume (1 / 2 : ℝ) ≠ 0
    rw [ContDiffBump.normed_def, hβcenter]
    exact div_ne_zero one_ne_zero hβint.ne'
  have hηcd : ContDiff ℝ ∞ η := by
    change ContDiff ℝ ∞ (β.normed volume)
    exact β.contDiff_normed (n := (⊤ : ℕ∞))
  have hηcont : Continuous η := β.continuous_normed
  have hχcompact : HasCompactSupport χ := by
    change IsCompact (tsupport χ)
    exact hK.of_isClosed_subset (isClosed_tsupport (f := χ)) hχK
  have hχscd : ContDiff ℝ ∞ χs := by
    dsimp [χs]
    exact (hηcd.comp contDiff_fst).mul (hχ.comp contDiff_snd)
  have hχstime : tsupport χs ⊆ Prod.fst ⁻¹' tsupport η := by
    change tsupport ((η ∘ Prod.fst) * (χ ∘ Prod.snd)) ⊆ _
    exact tsupport_mul_subset_left.trans (tsupport_comp_subset_preimage η continuous_fst)
  have hχsphase : tsupport χs ⊆ Prod.snd ⁻¹' tsupport χ := by
    change tsupport ((η ∘ Prod.fst) * (χ ∘ Prod.snd)) ⊆ _
    exact tsupport_mul_subset_right.trans (tsupport_comp_subset_preimage χ continuous_snd)
  have hχsProductSupport : tsupport χs ⊆ tsupport η ×ˢ tsupport χ := by
    intro z hz
    exact ⟨hχstime hz, hχsphase hz⟩
  have hχsKs : tsupport χs ⊆ Ks := by
    intro z hz
    exact ⟨hηsupport (hχstime hz), hχK (hχsphase hz)⟩
  have hχscompact : HasCompactSupport χs := by
    change IsCompact (tsupport χs)
    exact (β.hasCompactSupport_normed.prod hχcompact).of_isClosed_subset
      (isClosed_tsupport (f := χs)) hχsProductSupport
  have hEs : IsOpen E := isOpen_univ.prod hD
  have hED : Prod.snd '' E = D := by
    ext x
    simp [E]
  have hUs : LocallyLipschitzOn (GKEK.projQ (Prod.snd '' E)) U := by
    simpa [hED] using hU
  have hKsD : ∀ z ∈ Ks, z.2 ∈ D := by
    rintro ⟨t, x⟩ ⟨_, hx⟩
    exact hguard x hx (by
      rw [Metric.mem_closedBall]
      simp [δ.2.le])
  have hguardS : ∀ z ∈ Ks,
      Metric.closedBall z.2 δ.1 ⊆ {x : Phase d | (z.1, x) ∈ E} := by
    intro z hz x hx
    exact ⟨mem_univ z.1, hguard z.2 hz.2 hx⟩
  have has : GKEK.HasWeakMomentumGradientSpacetimeOn E as Gs := by
    have h := (forceEnergyTimeProductWeakMomentum D a G (fun _ => (1 : ℝ))
      continuous_const ⟨0, by norm_num⟩).mp ha
    simpa [E, as, Gs, smul_eq_mul] using h
  have hws : LocallyMemLpOn (volume.prod volume) E ws := by
    have h := (forceEnergyTimeProductLocallyMemLp D w (fun _ => (1 : ℝ))
      continuous_const ⟨0, by norm_num⟩).mp hw
    simpa only [Measure.volume_eq_prod ℝ (Phase d), E, ws, one_smul] using h
  have hpar := forceEnergyParabolicPairing U ε hε E hEs hUs χs hχscd Ks hKs hχsKs
    φ hφ δ hguardS as Gs ws has hws
  rcases hpar with ⟨hρs, hFmemS, hdivmemS, hFsmoothS, hweakQs, hQmemS, hpairS⟩
  have hMP := forceEnergyUnitTimeProjection K hK.measurableSet
  let μT : Measure ℝ := volume.restrict I
  let μK : Measure (Phase d) := volume.restrict K
  have hMeasure : (volume.prod volume).restrict Ks = μT.prod μK := by
    dsimp [Ks, μT, μK]
    rw [← Measure.prod_restrict]
  have hTimeVol : 0 < volume I := by
    dsimp [I]
    rw [Real.volume_Icc]
    norm_num
  have hTimeNe : μT ≠ 0 := by
    intro hz
    have hmass : μT Set.univ = 0 := by rw [hz]; simp
    have : volume I = 0 := by simpa [μT, Measure.restrict_apply, hImeas] using hmass
    exact (ne_of_gt hTimeVol) this
  have hMPprod : MeasurePreserving Prod.snd (μT.prod μK) μK := by
    rw [← hMeasure]
    simpa [μT, μK, I, Ks] using hMP
  have hρs : AEStronglyMeasurable (fun z : ℝ × Phase d => ρ z.2)
      (μT.prod μK) := by
    simpa [hMeasure, ρ] using hρs
  have hρmeas : AEStronglyMeasurable ρ μK := hρs.of_comp_snd hTimeNe
  have hFsEq : ∀ z : ℝ × Phase d, Fs z = F z.2 := by
    intro z
    rfl
  have hFsField : Fs = fun z : ℝ × Phase d => F z.2 := funext hFsEq
  have hForceLift :
      (fun z : ℝ × Phase d => forceCommutator U φ δ ws z.1 z.2) = Fs := by
    funext z
    rfl
  have hFsource : MemLp (fun z : ℝ × Phase d => F z.2) 2 (μT.prod μK) := by
    rw [← hMeasure]
    simpa only [hForceLift, hFsField] using hFmemS
  have hFmeas : AEStronglyMeasurable F μK := hFsource.aestronglyMeasurable.of_comp_snd hTimeNe
  have hFsourceSq : Integrable (fun z : ℝ × Phase d => ‖F z.2‖ ^ 2) (μT.prod μK) :=
    (memLp_two_iff_integrable_sq_norm hFsource.aestronglyMeasurable).1 hFsource
  have hFpowAEM : AEStronglyMeasurable (fun x : Phase d => ‖F x‖ ^ 2) μK :=
    hFmeas.norm.pow 2
  have hFsourceSq' : Integrable ((fun x : Phase d => ‖F x‖ ^ 2) ∘ Prod.snd)
      (μT.prod μK) := by
    convert hFsourceSq using 1
    rfl
  have hFint : Integrable (fun x : Phase d => ‖F x‖ ^ 2) μK :=
    (hMPprod.integrable_comp hFpowAEM).mp hFsourceSq'
  have hFmem : MemLp F 2 μK :=
    (memLp_two_iff_integrable_sq_norm hFmeas).2 hFint
  let divF : Phase d → ℝ := fun x =>
    momentumDivergence (fun z : ℝ × Phase d => F z.2) (0, x)
  let divFs : ℝ × Phase d → ℝ := fun z => momentumDivergence Fs z
  have hdivFsEq (z : ℝ × Phase d) : divFs z = divF z.2 := by
    change momentumDivergence Fs z =
      momentumDivergence (fun y : ℝ × Phase d => F y.2) (0, z.2)
    rfl
  have hDivLift :
      (fun z : ℝ × Phase d =>
        momentumDivergence (fun y : ℝ × Phase d => forceCommutator U φ δ ws y.1 y.2) z) =
        divFs := by
    funext z
    rfl
  have hdivField : divFs = fun z : ℝ × Phase d => divF z.2 := by
    funext z
    exact hdivFsEq z
  have hdivsource : MemLp (fun z : ℝ × Phase d => divF z.2) 2 (μT.prod μK) := by
    rw [← hMeasure]
    simpa only [hDivLift, hdivField] using hdivmemS
  have hdivmeas : AEStronglyMeasurable divF μK :=
    hdivsource.aestronglyMeasurable.of_comp_snd hTimeNe
  have hdivsourceSq : Integrable (fun z : ℝ × Phase d => ‖divF z.2‖ ^ 2)
      (μT.prod μK) :=
    (memLp_two_iff_integrable_sq_norm hdivsource.aestronglyMeasurable).1 hdivsource
  have hdivpowAEM : AEStronglyMeasurable (fun x : Phase d => ‖divF x‖ ^ 2) μK :=
    hdivmeas.norm.pow 2
  have hdivsourceSq' : Integrable ((fun x : Phase d => ‖divF x‖ ^ 2) ∘ Prod.snd)
      (μT.prod μK) := by
    convert hdivsourceSq using 1
    rfl
  have hdivint : Integrable (fun x : Phase d => ‖divF x‖ ^ 2) μK :=
    (hMPprod.integrable_comp hdivpowAEM).mp hdivsourceSq'
  have hdivmem : MemLp divF 2 μK :=
    (memLp_two_iff_integrable_sq_norm hdivmeas).2 hdivint
  have hgoodS : ∀ᵐ t ∂volume, ∀ x : Phase d, (t, x) ∈ Ks → ∀ i,
      ContDiffAt ℝ ∞ (fun p : Pos d => Fs (t, Phase.mk x.q p) i) x.p := hFsmoothS
  have hgoodI : ∀ᵐ t ∂μT, ∀ x : Phase d, (t, x) ∈ Ks → ∀ i,
      ContDiffAt ℝ ∞ (fun p : Pos d => Fs (t, Phase.mk x.q p) i) x.p :=
    hgoodS.filter_mono (ae_mono Measure.restrict_le_self)
  have htimeMem : ∀ᵐ t ∂μT, t ∈ I := ae_restrict_mem hImeas
  letI instCauchyForceEnergyStationaryPairingAENeBot : (ae μT).NeBot :=
    ae_neBot.mpr hTimeNe
  obtain ⟨t₀, ht₀I, ht₀good⟩ := (htimeMem.and hgoodI).exists
  have hFsmooth : ∀ x ∈ K, ∀ i,
      ContDiffAt ℝ ∞ (fun p : Pos d => F (Phase.mk x.q p) i) x.p := by
    intro x hx i
    have hz : (t₀, x) ∈ Ks := ⟨ht₀I, hx⟩
    have h := ht₀good x hz i
    simpa [hFsEq] using h
  have hgradLift (z : ℝ × Phase d) : GKEK.gradP χs z =
      η z.1 • GKEK.gradP (fun y : ℝ × Phase d => χ y.2) (0, z.2) := by
    exact forceEnergyStationaryPairing_gradLift η χ hχ z.1 z.2
  have hvalue (z : ℝ × Phase d) : χs z * as z * GKEK.gibbsDensity U ε z.2 =
      η z.1 * (χ z.2 * a z.2 * ρ z.2) := by
    simp [χs, as, ρ, mul_assoc]
  have hvector (z : ℝ × Phase d) :
      (χs z * GKEK.gibbsDensity U ε z.2) • Gs z +
        (as z * GKEK.gibbsDensity U ε z.2) • GKEK.gradP χs z -
        (ε⁻¹ * χs z * as z * GKEK.gibbsDensity U ε z.2) • z.2.p =
      η z.1 • Q z.2 := by
    ext i
    simp [χs, as, Gs, ρ, Q, hgradLift, PiLp.smul_apply]
    ring
  have hQlift :
      (fun z : ℝ × Phase d =>
        (χs z * GKEK.gibbsDensity U ε z.2) • Gs z +
          (as z * GKEK.gibbsDensity U ε z.2) • GKEK.gradP χs z -
          (ε⁻¹ * χs z * as z * GKEK.gibbsDensity U ε z.2) • z.2.p) =
        (fun z => η z.1 • Q z.2) := by
    funext z
    exact hvector z
  have hpairLift :
      ∫ z in Ks, χs z * as z * GKEK.gibbsDensity U ε z.2 * divFs z
          ∂(volume.prod volume) =
        -∫ z in Ks, inner ℝ (Fs z) ((η z.1) • Q z.2) ∂(volume.prod volume) := by
    have h := hpairS
    change (∫ z in Ks, χs z * as z * GKEK.gibbsDensity U ε z.2 * divFs z
        ∂(volume.prod volume)) =
      -∫ z in Ks, inner ℝ (Fs z)
        ((fun z =>
          (χs z * GKEK.gibbsDensity U ε z.2) • Gs z +
            (as z * GKEK.gibbsDensity U ε z.2) • GKEK.gradP χs z -
            (ε⁻¹ * χs z * as z * GKEK.gibbsDensity U ε z.2) • z.2.p) z)
        ∂(volume.prod volume) at h
    calc
      _ = -∫ z in Ks, inner ℝ (Fs z)
          ((fun z =>
            (χs z * GKEK.gibbsDensity U ε z.2) • Gs z +
              (as z * GKEK.gibbsDensity U ε z.2) • GKEK.gradP χs z -
              (ε⁻¹ * χs z * as z * GKEK.gibbsDensity U ε z.2) • z.2.p) z)
          ∂(volume.prod volume) := h
      _ = -∫ z in Ks, inner ℝ (Fs z) ((η z.1) • Q z.2)
          ∂(volume.prod volume) := by
            congr 1
            apply setIntegral_congr_fun hKsMeas
            intro z hz
            exact congrArg (fun v : Pos d => inner ℝ (Fs z) v) (hvector z)
  have hweakTime : GKEK.HasWeakMomentumGradientSpacetimeOn E
      (fun z => η z.1 * (χ z.2 * a z.2 * ρ z.2))
      (fun z => η z.1 • Q z.2) := by
    simpa only [hvalue, hvector] using hweakQs
  have hweakQ : GKEK.HasWeakMomentumGradientOn D
      (fun x => χ x * a x * ρ x) Q := by
    have h := (forceEnergyTimeProductWeakMomentum D (fun x => χ x * a x * ρ x) Q
      η hηcont hηne).mpr hweakTime
    simpa using h
  have hKD : K ⊆ D := by
    intro x hx
    exact hguard x hx (by rw [Metric.mem_closedBall]; simp [δ.2.le])
  have hQmem : MemLp Q 2 μK := hweakQ.2.2.2.1 K hK hKD
  have hfactorLeft (z : ℝ × Phase d) :
      χs z * as z * GKEK.gibbsDensity U ε z.2 * divFs z =
        η z.1 * (χ z.2 * a z.2 * ρ z.2 * divF z.2) := by
    calc
      χs z * as z * GKEK.gibbsDensity U ε z.2 * divFs z =
          η z.1 * χ z.2 * a z.2 * ρ z.2 * divF z.2 := by
            simp only [χs, as, ρ, hdivFsEq]
      _ = η z.1 * (χ z.2 * a z.2 * ρ z.2 * divF z.2) := by ring
  have hleftSetIntegral :
      ∫ z in Ks, χs z * as z * GKEK.gibbsDensity U ε z.2 * divFs z
          ∂(volume.prod volume) =
        ∫ z in Ks, η z.1 * (χ z.2 * a z.2 * ρ z.2 * divF z.2)
          ∂(volume.prod volume) :=
    setIntegral_congr_fun hKsMeas (fun z _ => hfactorLeft z)
  have hpairFactorLeft :
      ∫ z in Ks, χs z * as z * GKEK.gibbsDensity U ε z.2 * divFs z ∂(volume.prod volume) =
        (∫ t in I, η t ∂volume) *
          ∫ x in K, χ x * a x * ρ x * divF x ∂volume := by
    calc
      _ = ∫ z in Ks, η z.1 * (χ z.2 * a z.2 * ρ z.2 * divF z.2)
          ∂(volume.prod volume) := hleftSetIntegral
      _ = _ := by
        simpa [Ks] using
          (setIntegral_prod_mul η (fun x => χ x * a x * ρ x * divF x) I K)
  have hfactorRight (z : ℝ × Phase d) :
      inner ℝ (Fs z) ((η z.1) • Q z.2) =
        η z.1 * inner ℝ (F z.2) (Q z.2) := by
    rw [hFsEq z, inner_smul_right]
  have hrightSetIntegral :
      ∫ z in Ks, inner ℝ (Fs z) ((η z.1) • Q z.2) ∂(volume.prod volume) =
        ∫ z in Ks, η z.1 * inner ℝ (F z.2) (Q z.2) ∂(volume.prod volume) :=
    setIntegral_congr_fun hKsMeas (fun z _ => hfactorRight z)
  have hpairFactorRight :
      ∫ z in Ks, inner ℝ (Fs z) ((η z.1) • Q z.2) ∂(volume.prod volume) =
        (∫ t in I, η t ∂volume) *
          ∫ x in K, inner ℝ (F x) (Q x) ∂volume := by
    calc
      _ = ∫ z in Ks, η z.1 * inner ℝ (F z.2) (Q z.2) ∂(volume.prod volume) :=
        hrightSetIntegral
      _ = _ := by
        simpa [Ks] using
          (setIntegral_prod_mul η (fun x => inner ℝ (F x) (Q x)) I K)
  have hpair' :
      (∫ t in I, η t ∂volume) *
          ∫ x in K, χ x * a x * ρ x * divF x ∂volume =
        -((∫ t in I, η t ∂volume) *
          ∫ x in K, inner ℝ (F x) (Q x) ∂volume) := by
    calc
      _ = ∫ z in Ks, χs z * as z * GKEK.gibbsDensity U ε z.2 * divFs z
          ∂(volume.prod volume) := hpairFactorLeft.symm
      _ = -∫ z in Ks, inner ℝ (Fs z) ((η z.1) • Q z.2) ∂(volume.prod volume) :=
            hpairLift
      _ = _ := by rw [hpairFactorRight]
  have hfinalpair :
      ∫ x in K, χ x * a x * ρ x * divF x ∂volume =
        -∫ x in K, inner ℝ (F x) (Q x) ∂volume := by
    simpa [hηI] using hpair'
  refine ⟨hρmeas, hFmem, hdivmem, hFsmooth, hweakQ, hQmem, ?_⟩
  simpa [F, ρ, Q, divF] using hfinalpair

end GKEK.Internal.Cauchy

end
