/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs
import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesAdmissibleTruncations
import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution
import GeometricKineticEK.Helper.Wells.EqThermalRescaled.TestDerivatives

/-! # Absorption subsolutions on a kinetic cylinder -/

@[expose] public noncomputable section

open MeasureTheory Set Topology
open scoped ContDiff ENNReal

namespace GKEK.Internal.Capacity

private theorem kineticSoftAbsorptionCylinder_partialZeroOutside
    {d : ℕ} (ψ : ℝ × GKEK.Phase d → ℝ)
    (i : Fin d) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport ψ) : GKEK.spacetimeMomentumPartial ψ i z = 0 := by
  let f : GKEK.Pos d → ℝ := fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)
  have hmap : Continuous (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) := by
    change Continuous (fun p => (z.1, WithLp.toLp 2 (z.2.q, p)))
    exact continuous_const.prodMk <|
      (WithLp.prod_continuous_toLp (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d)).comp
        (continuous_const.prodMk continuous_id)
  have hslice : z.2.p ∉ tsupport f := by
    intro hp
    have hpull : z.2.p ∈
        (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) ⁻¹' tsupport ψ :=
      tsupport_comp_subset_preimage ψ hmap hp
    have hmk : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
      apply WithLp.ofLp_injective
      rfl
    exact hz (by simpa [f, hmk] using hpull)
  change fderiv ℝ f z.2.p (EuclideanSpace.single i 1) = 0
  rw [fderiv_of_notMem_tsupport ℝ hslice]
  simp

private theorem kineticSoftAbsorptionCylinder_restrictWeakGradient
    {d : ℕ} (D E : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D) (hE : IsOpen E)
    (hsub : D ⊆ E) (u : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn E u G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn D u G := by
  rcases hweak with ⟨_, hGsm, huLoc, hGLoc, hIBP⟩
  have hle : volume.restrict D ≤ volume.restrict E := Measure.restrict_mono_set volume hsub
  refine ⟨hD, hGsm.mono_measure hle, ?_, ?_, ?_⟩
  · intro K hK hKD
    exact huLoc K hK (fun z hz => hsub (hKD hz))
  · intro K hK hKD
    exact hGLoc K hK (fun z hz => hsub (hKD hz))
  · intro φ hφ hφD i
    have hleft :
        ∫ z in E, u z * GKEK.spacetimeMomentumPartial φ i z ∂volume =
          ∫ z in D, u z * GKEK.spacetimeMomentumPartial φ i z ∂volume := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hE.measurableSet hsub
      intro z hz
      have hzφ : z ∉ tsupport φ := fun hts => hz.2 (hφD hts)
      simp [kineticSoftAbsorptionCylinder_partialZeroOutside φ i z hzφ]
    have hright : ∫ z in E, G z i * φ z ∂volume =
        ∫ z in D, G z i * φ z ∂volume := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hE.measurableSet hsub
      intro z hz
      have hzφ : z ∉ tsupport φ := fun hts => hz.2 (hφD hts)
      simp [image_eq_zero_of_notMem_tsupport hzφ]
    rw [← hleft, ← hright]
    exact hIBP φ hφ (hφD.trans hsub) i

private theorem kineticSoftAbsorptionCylinder_transportZeroOutside
    {d : ℕ} (ψ : ℝ × GKEK.Phase d → ℝ)
    (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ) {z : ℝ × GKEK.Phase d}
    (hz : z ∉ tsupport ψ) : GKEK.kineticTransport ψ z = 0 := by
  have hderiv := GKEK.Internal.Wells.thermal_test_derivatives ψ hψ.1
  have hψz : ψ z = 0 := by
    by_contra hne
    exact hz (subset_tsupport ψ (Function.mem_support.mpr hne))
  have hdt : GKEK.dT ψ z = 0 := by
    have hz' : z ∉ tsupport (GKEK.dT ψ) := fun h => hz (hderiv.1.2 h)
    by_contra hne
    exact hz' (subset_tsupport _ (Function.mem_support.mpr hne))
  have hq : GKEK.gradQ ψ z = 0 := by
    have hz' : z ∉ tsupport (GKEK.gradQ ψ) := fun h => hz (hderiv.2.1.2 h)
    by_contra hne
    exact hz' (subset_tsupport _ (Function.mem_support.mpr hne))
  simp [GKEK.kineticTransport, hdt, hq]

private theorem kineticSoftAbsorptionCylinder_restrictLocalEquation
    {d : ℕ} (D E : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D)
    (hE : IsOpen E) (hsub : D ⊆ E) (γ ε : ℝ)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (s u : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hEq : GKEK.KineticLocalWeakEquation E γ ε B s u G) :
    GKEK.KineticLocalWeakEquation D γ ε B s u G := by
  rcases hEq with ⟨hgrad, hBG, hs, hweak⟩
  refine ⟨kineticSoftAbsorptionCylinder_restrictWeakGradient D E hD hE hsub u G hgrad,
    hBG.mono_set hsub, hs.mono_set hsub, ?_⟩
  intro ψ hψ hψD
  have hψE : tsupport ψ ⊆ E := hψD.trans hsub
  have htransport :
      ∫ z in E, u z * GKEK.kineticTransport ψ z ∂volume =
        ∫ z in D, u z * GKEK.kineticTransport ψ z ∂volume := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hE.measurableSet hsub
    intro z hz
    have hzψ : z ∉ tsupport ψ := fun hts => hz.2 (hψD hts)
    simp [kineticSoftAbsorptionCylinder_transportZeroOutside ψ hψ hzψ]
  have hdiffusion :
      ∫ z in E, inner ℝ (G z) (GKEK.gradP ψ z) ∂volume =
        ∫ z in D, inner ℝ (G z) (GKEK.gradP ψ z) ∂volume := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hE.measurableSet hsub
    intro z hz
    have hderiv := GKEK.Internal.Wells.thermal_test_derivatives ψ hψ.1
    have hzψ : z ∉ tsupport ψ := fun hts => hz.2 (hψD hts)
    have hzgrad : z ∉ tsupport (GKEK.gradP ψ) := fun hts => hzψ (hderiv.2.2.1.2 hts)
    have hzero : GKEK.gradP ψ z = 0 := by
      by_contra hne
      exact hzgrad (subset_tsupport _ (Function.mem_support.mpr hne))
    simp [hzero]
  have hsource :
      ∫ z in E, (inner ℝ (B z) (G z) + s z) * ψ z ∂volume =
        ∫ z in D, (inner ℝ (B z) (G z) + s z) * ψ z ∂volume := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hE.measurableSet hsub
    intro z hz
    have hzψ : z ∉ tsupport ψ := fun hts => hz.2 (hψD hts)
    have hzero : ψ z = 0 := by
      by_contra hne
      exact hzψ (subset_tsupport ψ (Function.mem_support.mpr hne))
    simp [hzero]
  rw [← htransport, ← hdiffusion, ← hsource]
  exact hweak ψ hψ hψE

private theorem kineticSoftAbsorptionCylinder_weakSubsolutionCongrAE
    {d : ℕ} (D : Set (ℝ × GKEK.Phase d))
    (A : (ℝ × GKEK.Phase d) → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S : ℝ × GKEK.Phase d → ℝ)
    (u v : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hEq : u =ᵐ[volume.restrict D] v)
    (hsub : GKEK.WeakSubsolutionWithGradient D A B S v G) :
    GKEK.WeakSubsolutionWithGradient D A B S u G := by
  rcases hsub with ⟨hweak, hineq⟩
  rcases hweak with ⟨hD, hGmeas, hvloc, hGloc, hIBP⟩
  have hweak' : GKEK.HasWeakMomentumGradientSpacetimeOn D u G := by
    refine ⟨hD, hGmeas, ?_, hGloc, ?_⟩
    · intro K hK hKD
      have hEqK : u =ᵐ[volume.restrict K] v :=
        (Measure.absolutelyContinuous_of_le
          (Measure.restrict_mono_set volume hKD)).ae_eq hEq
      exact (memLp_congr_ae hEqK).2 (hvloc K hK hKD)
    · intro ψ hψ hψD i
      have hleft :
          ∫ z in D, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume =
            ∫ z in D, v z * GKEK.spacetimeMomentumPartial ψ i z ∂volume := by
        apply integral_congr_ae
        filter_upwards [hEq] with z hz
        rw [hz]
      exact hleft.trans (hIBP ψ hψ hψD i)
  refine ⟨hweak', ?_⟩
  intro ψ hψ hψD hψnonneg
  have hleft :
      ∫ z in D, u z * GKEK.kineticTransport ψ z ∂volume =
        ∫ z in D, v z * GKEK.kineticTransport ψ z ∂volume := by
    apply integral_congr_ae
    filter_upwards [hEq] with z hz
    rw [hz]
  rw [hleft]
  exact hineq ψ hψ hψD hψnonneg

private def kineticSoftAbsorptionCylinder_centerline
    {d : ℕ} (_r : ℝ) (z₀ : ℝ × GKEK.Phase d) (t : ℝ) :
    ℝ × GKEK.Phase d :=
  (t, GKEK.Phase.mk (z₀.2.q + (t - z₀.1) • z₀.2.p) z₀.2.p)

private theorem kineticSoftAbsorptionCylinder_centerline_mem
    {d : ℕ} (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) (t : ℝ)
    (htlo : z₀.1 - r ^ 2 < t) (hthi : t ≤ z₀.1) :
    kineticSoftAbsorptionCylinder_centerline r z₀ t ∈ GKEK.kineticCylinder r hr z₀ := by
  change z₀.1 - r ^ 2 < t ∧ t ≤ z₀.1 ∧
    ‖(kineticSoftAbsorptionCylinder_centerline r z₀ t).2.q - z₀.2.q -
      (t - z₀.1) • z₀.2.p‖ < r ^ 3 ∧
    ‖(kineticSoftAbsorptionCylinder_centerline r z₀ t).2.p - z₀.2.p‖ < r
  have hq :
      (kineticSoftAbsorptionCylinder_centerline r z₀ t).2.q - z₀.2.q -
        (t - z₀.1) • z₀.2.p = 0 := by
    simp [kineticSoftAbsorptionCylinder_centerline, GKEK.Phase.mk,
      GKEK.Phase.q]
  have hp :
      (kineticSoftAbsorptionCylinder_centerline r z₀ t).2.p - z₀.2.p = 0 := by
    simp [kineticSoftAbsorptionCylinder_centerline, GKEK.Phase.mk,
      GKEK.Phase.p]
  have hr3 : 0 < r ^ 3 := by positivity
  exact ⟨htlo, hthi,
    by simpa only [hq, norm_zero] using hr3,
    by simpa only [hp, norm_zero] using hr⟩

private theorem kineticSoftAbsorptionCylinder_lowerTime
    {d : ℕ} (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d)
    (hsub : GKEK.kineticCylinder r hr z₀ ⊆ Ioi 1 ×ˢ (Set.univ : Set (GKEK.Phase d))) :
    1 ≤ z₀.1 - r ^ 2 := by
  have hcenter : z₀ ∈ GKEK.kineticCylinder r hr z₀ := by
    have htime : z₀.1 - r ^ 2 < z₀.1 := by nlinarith [sq_pos_of_pos hr]
    have hcenterline : kineticSoftAbsorptionCylinder_centerline r z₀ z₀.1 = z₀ := by
      apply Prod.ext
      · rfl
      · change WithLp.toLp 2
          (z₀.2.q + (z₀.1 - z₀.1) • z₀.2.p, z₀.2.p) = z₀.2
        rw [sub_self, zero_smul, add_zero, ← WithLp.toLp_ofLp 2 z₀.2]
        simp only [GKEK.Phase.q, GKEK.Phase.p]
    simpa only [hcenterline] using
      (kineticSoftAbsorptionCylinder_centerline_mem r hr z₀ z₀.1 htime le_rfl)
  have hz₀ : 1 < z₀.1 := (hsub hcenter).1
  by_contra h
  have hlo : z₀.1 - r ^ 2 < 1 := lt_of_not_ge h
  let t : ℝ := ((z₀.1 - r ^ 2) + 1) / 2
  have htlo : z₀.1 - r ^ 2 < t := by dsimp [t]; linarith
  have htone : t < 1 := by dsimp [t]; linarith
  have hthi : t ≤ z₀.1 := (le_of_lt (lt_trans htone hz₀))
  have hz := hsub (kineticSoftAbsorptionCylinder_centerline_mem r hr z₀ t htlo hthi)
  have htpos : 1 < t := by simpa [kineticSoftAbsorptionCylinder_centerline] using hz.1
  linarith

private theorem kineticSoftAbsorptionCylinder_centeredPhaseBound
    {d : ℕ} (r : ℝ) (hr : 0 < r) (z₀ z : ℝ × GKEK.Phase d)
    (hz : z ∈ GKEK.kineticCylinder r hr z₀) :
    ‖GKEK.Phase.mk
      (z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p)
      (z.2.p - z₀.2.p)‖ ≤ r ^ 3 + r := by
  let x := GKEK.Phase.mk
    (z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p)
    (z.2.p - z₀.2.p)
  have hq : ‖x.q‖ ≤ r ^ 3 := by
    dsimp [x]
    simpa [GKEK.Phase.mk, GKEK.Phase.q] using hz.2.2.1.le
  have hp : ‖x.p‖ ≤ r := by
    dsimp [x]
    simpa [GKEK.Phase.mk, GKEK.Phase.p] using hz.2.2.2.le
  have hnormsq : ‖x‖ ^ 2 = ‖x.q‖ ^ 2 + ‖x.p‖ ^ 2 := by
    simpa [GKEK.Phase.q, GKEK.Phase.p] using
      (WithLp.prod_norm_sq_eq_of_L2 x)
  have hqx : 0 ≤ ‖x.q‖ := norm_nonneg _
  have hpx : 0 ≤ ‖x.p‖ := norm_nonneg _
  have hsum : ‖x.q‖ ^ 2 + ‖x.p‖ ^ 2 ≤ (r ^ 3 + r) ^ 2 := by
    nlinarith [mul_nonneg hqx hpx]
  have hRpos : 0 < r ^ 3 + r := by positivity
  by_contra h
  have hlt : r ^ 3 + r < ‖x‖ := lt_of_not_ge h
  have hnormpos : 0 < ‖x‖ := lt_trans hRpos hlt
  have hsq : (r ^ 3 + r) ^ 2 < ‖x‖ ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hlt) (add_pos hnormpos hRpos)]
  rw [hnormsq] at hsq
  exact (not_lt_of_ge hsum) hsq

/- The open kinetic cylinder has the usual four strict coordinate inequalities. -/
private theorem kineticSoftAbsorptionCylinder_open
    {d : ℕ} (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    IsOpen (GKEK.kineticOpenCylinder r hr z₀) := by
  have hqphase : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => (WithLp.ofLp z.2).1)
    exact continuous_fst.comp
      ((WithLp.prod_continuous_ofLp 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd)
  have hpphase : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => (WithLp.ofLp z.2).2)
    exact continuous_snd.comp
      ((WithLp.prod_continuous_ofLp 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd)
  let Fq : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p
  let Fp : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => z.2.p - z₀.2.p
  have hFq : Continuous Fq := by
    dsimp [Fq]
    exact (hqphase.sub continuous_const).sub
      ((continuous_fst.sub continuous_const).smul continuous_const)
  have hFp : Continuous Fp := by
    dsimp [Fp]
    exact hpphase.sub continuous_const
  have htimeLo : IsOpen {z : ℝ × GKEK.Phase d | z₀.1 - r ^ 2 < z.1} :=
    isOpen_lt continuous_const continuous_fst
  have htimeHi : IsOpen {z : ℝ × GKEK.Phase d | z.1 < z₀.1} :=
    isOpen_lt continuous_fst continuous_const
  have hq : IsOpen {z : ℝ × GKEK.Phase d | ‖Fq z‖ < r ^ 3} :=
    isOpen_lt (continuous_norm.comp hFq) continuous_const
  have hp : IsOpen {z : ℝ × GKEK.Phase d | ‖Fp z‖ < r} :=
    isOpen_lt (continuous_norm.comp hFp) continuous_const
  simpa only [GKEK.kineticOpenCylinder, Fq, Fp, Set.ofPred_and] using
    htimeLo.inter (htimeHi.inter (hq.inter hp))

/-- The time limit pointwise step in the proof of Lemma (ca:lem:kinetic-soft), a helper for the
pointwise-limit argument. On a compact kinetic cylinder, the absorption sign and the local equation
yield a bounded weak subsolution and all nonnegative level truncations. -/
theorem kinetic_soft_absorption_cylinder {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hUlip : LocallyLipschitz U) (c w : ℝ × GKEK.Phase d → ℝ)
    (H : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hw : ContinuousOn w (Ioi 0 ×ˢ Set.univ))
    (heq : GKEK.KineticLocalWeakEquation (Ioi 0 ×ˢ Set.univ) γ ε
      (fun z => -gradient U (-z.2.q) - γ • z.2.p)
      (fun z => -c z * w z) w H)
    (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d)
    (hsub : GKEK.kineticCylinder r hr z₀ ⊆ Ioi 1 ×ˢ Set.univ)
    (hcQ : GKEK.EssentiallyBoundedOn volume (GKEK.kineticCylinder r hr z₀) c)
    (hcNonneg : ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r hr z₀), 0 ≤ c z)
    (hwNonneg : ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r hr z₀), 0 ≤ w z) :
    let Q := GKEK.kineticCylinder r hr z₀
    let O := GKEK.kineticOpenCylinder r hr z₀
    let B : ℝ × GKEK.Phase d → GKEK.Pos d :=
      fun z => -gradient U (-z.2.q) - γ • z.2.p
    let A : (ℝ × GKEK.Phase d) → GKEK.Pos d →L[ℝ] GKEK.Pos d :=
      fun _ => (γ * ε) • ContinuousLinearMap.id ℝ (GKEK.Pos d)
    ∃ G, GKEK.WeakSubsolutionWithGradient O A B (fun _ => 0) w G ∧
      GKEK.EssentiallyBoundedOn volume Q w ∧
      MemLp G 2 (volume.restrict Q) ∧
      GKEK.EssentiallyBoundedVectorOn volume Q B ∧
      ∀ C : ℝ, 0 ≤ C → ∃ G_C,
        GKEK.WeakSubsolutionWithGradient O A B (fun _ => 0)
          (fun z => max (w z - C) 0) G_C ∧
        MemLp G_C 2 (volume.restrict Q) := by
  classical
  let Q := GKEK.kineticCylinder r hr z₀
  let O := GKEK.kineticOpenCylinder r hr z₀
  let D : Set (ℝ × GKEK.Phase d) := Ioi 0 ×ˢ Set.univ
  let B : ℝ × GKEK.Phase d → GKEK.Pos d :=
    fun z => -gradient U (-z.2.q) - γ • z.2.p
  let A : (ℝ × GKEK.Phase d) → GKEK.Pos d →L[ℝ] GKEK.Pos d :=
    fun _ => (γ * ε) • ContinuousLinearMap.id ℝ (GKEK.Pos d)
  have hDopen : IsOpen D := by dsimp [D]; exact isOpen_Ioi.prod isOpen_univ
  have hOopen : IsOpen O := by
    simpa [O] using kineticSoftAbsorptionCylinder_open r hr z₀
  have hOsubQ : O ⊆ Q := by
    intro z hz
    change z₀.1 - r ^ 2 < z.1 ∧ z.1 < z₀.1 ∧
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < r ^ 3 ∧
      ‖z.2.p - z₀.2.p‖ < r at hz
    change z₀.1 - r ^ 2 < z.1 ∧ z.1 ≤ z₀.1 ∧
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < r ^ 3 ∧
      ‖z.2.p - z₀.2.p‖ < r
    exact ⟨hz.1, le_of_lt hz.2.1, hz.2.2.1, hz.2.2.2⟩
  have hQsubD : Q ⊆ D := by
    intro z hz
    have hz' := hsub hz
    have hztime : 1 < z.1 := by
      rcases hz' with ⟨hzt, _⟩
      change 1 < z.1 at hzt
      exact hzt
    change 0 < z.1 ∧ z.2 ∈ (Set.univ : Set (GKEK.Phase d))
    exact ⟨by linarith, Set.mem_univ _⟩
  have hOsubD : O ⊆ D := hOsubQ.trans hQsubD
  have hEqO := kineticSoftAbsorptionCylinder_restrictLocalEquation
    O D hOopen hDopen hOsubD γ ε B (fun z => -c z * w z) w H heq
  have hLower : 1 ≤ z₀.1 - r ^ 2 :=
    kineticSoftAbsorptionCylinder_lowerTime r hr z₀ hsub
  let K₀ : Set (ℝ × GKEK.Phase d) :=
    Icc (-r ^ 2) 0 ×ˢ Metric.closedBall (0 : GKEK.Phase d) (r ^ 3 + r)
  let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d :=
    GKEK.kolmogorovLeftTranslate z₀
  let Kc : Set (ℝ × GKEK.Phase d) := Φ '' K₀
  have hK₀compact : IsCompact K₀ := by
    dsimp [K₀]
    exact isCompact_Icc.prod (isCompact_closedBall _ _)
  have hΦcontinuous : Continuous Φ := by
    have hqphase : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
      change Continuous (fun z : ℝ × GKEK.Phase d => (WithLp.ofLp z.2).1)
      exact continuous_fst.comp
        ((WithLp.prod_continuous_ofLp 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd)
    have hpphase : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
      change Continuous (fun z : ℝ × GKEK.Phase d => (WithLp.ofLp z.2).2)
      exact continuous_snd.comp
        ((WithLp.prod_continuous_ofLp 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd)
    change Continuous (fun z : ℝ × GKEK.Phase d =>
      (z₀.1 + z.1,
        WithLp.toLp 2 (z₀.2.q + z.2.q + z.1 • z₀.2.p, z₀.2.p + z.2.p)))
    exact (continuous_const.add continuous_fst).prodMk <|
      (WithLp.prod_continuous_toLp 2 (GKEK.Pos d) (GKEK.Pos d)).comp <|
        (((continuous_const.add hqphase).add (continuous_fst.smul continuous_const)).prodMk
          (continuous_const.add hpphase))
  have hKccompact : IsCompact Kc := by
    dsimp [Kc]
    exact hK₀compact.image hΦcontinuous
  have hRinvolutive (z : ℝ × GKEK.Phase d) :
      GKEK.Internal.Cauchy.spacetimeConfigurationReflection
        (GKEK.Internal.Cauchy.spacetimeConfigurationReflection z) = z := by
    change (z.1, GKEK.Internal.Cauchy.configurationReflection
      (GKEK.Internal.Cauchy.configurationReflection z.2)) = z
    apply Prod.ext
    · rfl
    · change WithLp.toLp 2 (-(-z.2.q), z.2.p) = z.2
      rw [← WithLp.toLp_ofLp 2 z.2]
      congr 1
      ext <;> simp [GKEK.Phase.q, GKEK.Phase.p]
  have hKcsubD : Kc ⊆ D := by
    rintro z ⟨ξ, hξ, rfl⟩
    rcases hξ with ⟨ht, _⟩
    change 0 < z₀.1 + ξ.1 ∧ ξ.2 ∈ (Set.univ : Set (GKEK.Phase d))
    exact ⟨by linarith [hLower, ht.1], trivial⟩
  have hQsubKc : Q ⊆ Kc := by
    intro z hz
    let ξ : ℝ × GKEK.Phase d :=
      (z.1 - z₀.1,
        GKEK.Phase.mk (z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p)
          (z.2.p - z₀.2.p))
    have hξtime : ξ.1 ∈ Icc (-r ^ 2) 0 := by
      dsimp [ξ]
      constructor <;> linarith [hz.1, hz.2.1]
    have hξphase : ξ.2 ∈ Metric.closedBall (0 : GKEK.Phase d) (r ^ 3 + r) := by
      apply Metric.mem_closedBall.mpr
      have hbound := kineticSoftAbsorptionCylinder_centeredPhaseBound r hr z₀ z hz
      simpa [ξ, dist_eq_norm] using hbound
    have hξ : ξ ∈ K₀ := ⟨hξtime, hξphase⟩
    have hΦξ : Φ ξ = z := by
      apply Prod.ext
      · dsimp [Φ, ξ, GKEK.kolmogorovLeftTranslate, GKEK.kolmogorovMul]
        ring
      · apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
        apply Prod.ext <;>
        simp [Φ, ξ, GKEK.kolmogorovLeftTranslate, GKEK.kolmogorovMul,
          GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
        module
    exact ⟨ξ, hξ, hΦξ⟩
  have hUlipAll : LocallyLipschitzOn (Set.univ : Set (GKEK.Pos d)) U := by
    simpa [LocallyLipschitzOn, LocallyLipschitz] using hUlip
  have hUlipProjected : LocallyLipschitzOn
      (GKEK.Phase.q '' (Prod.snd '' (Set.univ : Set (ℝ × GKEK.Phase d)))) U :=
    hUlipAll.mono (Set.subset_univ _)
  have hDrift := GKEK.Internal.Cauchy.kineticLocalEstimatesOperatorSubstitution_compactDriftBounds
    (Set.univ : Set (ℝ × GKEK.Phase d)) isOpen_univ U γ hUlipProjected
  have hBcompact : GKEK.EssentiallyBoundedVectorOn volume Kc B := by
    change GKEK.EssentiallyBoundedVectorOn volume Kc
      (fun z => -gradient U (-z.2.q) - γ • z.2.p)
    apply hDrift.1 Kc hKccompact
    intro z hz
    exact ⟨GKEK.Internal.Cauchy.spacetimeConfigurationReflection z,
      Set.mem_univ _, hRinvolutive z⟩
  have hB : GKEK.EssentiallyBoundedVectorOn volume Q B :=
    hBcompact.mono_measure (Measure.restrict_mono_set volume hQsubKc)
  have hwKc : ContinuousOn w Kc := hw.mono hKcsubD
  obtain ⟨M, hM⟩ := hKccompact.bddAbove_image (f := fun z => ‖w z‖) hwKc.norm
  have hwBoundKc : GKEK.EssentiallyBoundedOn volume Kc w := by
    apply memLp_top_of_bound (hwKc.aestronglyMeasurable hKccompact.measurableSet) M
    filter_upwards [ae_restrict_mem hKccompact.measurableSet] with z hz
    exact hM ⟨z, hz, rfl⟩
  have hwBound : GKEK.EssentiallyBoundedOn volume Q w :=
    hwBoundKc.mono_measure (Measure.restrict_mono_set volume hQsubKc)
  have hHmemKc : MemLp H 2 (volume.restrict Kc) :=
    heq.1.2.2.2.1 Kc hKccompact hKcsubD
  have hHmem : MemLp H 2 (volume.restrict Q) :=
    hHmemKc.mono_measure (Measure.restrict_mono_set volume hQsubKc)
  have hBform : B = fun z =>
      if GKEK.KineticOperatorDirection.forward = .forward then
        -gradient U (-z.2.q) - γ • z.2.p
      else gradient U z.2.q - γ • z.2.p := by
    funext z
    simp [B]
  have hUloc : LocallyLipschitzOn
      (GKEK.projQ
        ((fun x : GKEK.Phase d => GKEK.Phase.mk (-x.q) x.p) ''
          (Prod.snd '' O))) U := by
    exact hUlipAll.mono (Set.subset_univ _)
  have htrunc := GKEK.Internal.Cauchy.kineticLocalEstimatesAdmissibleTruncations
    r hr z₀ U γ ε hγ hε .forward B hBform hUloc hB
  have hpositive := htrunc.1 c w H hEqO hcQ hcNonneg hwNonneg hwBound hHmem
  rcases hpositive with ⟨⟨G₀, hG₀, hG₀mem, _hG₀rep⟩, hlevels⟩
  have hwNonnegO : ∀ᵐ z ∂volume.restrict O, 0 ≤ w z :=
    ae_restrict_of_ae_restrict_of_subset hOsubQ hwNonneg
  have hwEq : w =ᵐ[volume.restrict O] (fun z => max (w z) 0) := by
    filter_upwards [hwNonnegO] with z hz
    rw [max_eq_left hz]
  have hsubW := kineticSoftAbsorptionCylinder_weakSubsolutionCongrAE
    O A B (fun _ => (0 : ℝ)) w (fun z => max (w z) 0) G₀ hwEq hG₀
  refine ⟨G₀, hsubW, hwBound, hG₀mem, hB, ?_⟩
  intro C hC
  rcases hlevels C hC with ⟨G_C, hGC, hGCmem, _hGCrep⟩
  exact ⟨G_C, hGC, hGCmem⟩

end GKEK.Internal.Capacity

end
