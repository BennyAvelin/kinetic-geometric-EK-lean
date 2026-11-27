/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrPropLocGain
public import GeometricKineticEK.Helper.Regularity.KrThmATruncatedPowers
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! # One power-gain step in Moser iteration -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace GKEK.Internal.Regularity

private theorem powerGainOpenCylinder_isOpen {d : ℕ} (r : ℝ) (hr : 0 < r) :
    IsOpen (GKEK.kineticOpenCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0)) := by
  have ht₁ : IsOpen {z : ℝ × GKEK.Phase d | -r ^ 2 < z.1} :=
    isOpen_lt continuous_const continuous_fst
  have ht₂ : IsOpen {z : ℝ × GKEK.Phase d | z.1 < 0} :=
    isOpen_lt continuous_fst continuous_const
  have hqcont : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Continuous (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.fst z.2))
    exact (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hpcont : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.snd z.2))
    exact (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hqopen : IsOpen {z : ℝ × GKEK.Phase d | ‖z.2.q‖ < r ^ 3} :=
    isOpen_lt (continuous_norm.comp hqcont) continuous_const
  have hpopen : IsOpen {z : ℝ × GKEK.Phase d | ‖z.2.p‖ < r} :=
    isOpen_lt (continuous_norm.comp hpcont) continuous_const
  have hsets : IsOpen ({z : ℝ × GKEK.Phase d | -r ^ 2 < z.1} ∩
      ({z | z.1 < 0} ∩ ({z | ‖z.2.q‖ < r ^ 3} ∩ {z | ‖z.2.p‖ < r}))) :=
    ht₁.inter (ht₂.inter (hqopen.inter hpopen))
  convert hsets using 1
  ext z
  simp [GKEK.kineticOpenCylinder, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]

private theorem powerGainClosedCylinder_mono {d : ℕ} {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hrr : r ≤ R) :
    GKEK.kineticCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0) ⊆
      GKEK.kineticCylinder R hR (0, GKEK.Phase.mk 0 0) := by
  intro z hz
  simp only [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] at hz ⊢
  rcases hz with ⟨ht, htop, hq, hp⟩
  refine ⟨?_, htop, ?_, ?_⟩
  · have hr2 : r ^ 2 ≤ R ^ 2 := by gcongr
    nlinarith
  · have hr3 : r ^ 3 ≤ R ^ 3 := by gcongr
    exact hq.trans_le hr3
  · exact hp.trans_le hrr

private theorem powerGainOpenCylinder_mono {d : ℕ} {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hrr : r ≤ R) :
    GKEK.kineticOpenCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0) ⊆
      GKEK.kineticOpenCylinder R hR (0, GKEK.Phase.mk 0 0) := by
  intro z hz
  simp only [GKEK.kineticOpenCylinder, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] at hz ⊢
  rcases hz with ⟨ht, htop, hq, hp⟩
  refine ⟨?_, htop, ?_, ?_⟩
  · have hr2 : r ^ 2 ≤ R ^ 2 := by gcongr
    nlinarith
  · have hr3 : r ^ 3 ≤ R ^ 3 := by gcongr
    exact hq.trans_le hr3
  · exact hp.trans_le hrr

private theorem powerGainOpenCylinder_subset_closed {d : ℕ} {r : ℝ}
    (hr : 0 < r) :
    GKEK.kineticOpenCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0) ⊆
      GKEK.kineticCylinder r hr (0, GKEK.Phase.mk 0 0) := by
  intro z hz
  simp only [GKEK.kineticOpenCylinder, GKEK.kineticCylinder,
    GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] at hz ⊢
  rcases hz with ⟨ht, htop, hq, hp⟩
  exact ⟨ht, htop.le, hq, hp⟩

private noncomputable def powerGainMomentumEmbedCLM {d : ℕ} :
    GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  ((WithLp.prodContinuousLinearEquiv (2 : ℝ≥0∞) ℝ
    (GKEK.Pos d) (GKEK.Pos d)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))

private theorem powerGainMomentumEmbedCLM_apply {d : ℕ} (p : GKEK.Pos d) :
    powerGainMomentumEmbedCLM p = GKEK.Phase.mk 0 p := by
  simp [powerGainMomentumEmbedCLM, GKEK.Phase.mk, WithLp.prodContinuousLinearEquiv_symm_apply]

private noncomputable def powerGainPositionEmbedCLM {d : ℕ} :
    GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  ((WithLp.prodContinuousLinearEquiv (2 : ℝ≥0∞) ℝ
    (GKEK.Pos d) (GKEK.Pos d)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.inl ℝ (GKEK.Pos d) (GKEK.Pos d))

private theorem powerGainPositionEmbedCLM_apply {d : ℕ} (q : GKEK.Pos d) :
    powerGainPositionEmbedCLM q = GKEK.Phase.mk q 0 := by
  simp [powerGainPositionEmbedCLM, GKEK.Phase.mk, WithLp.prodContinuousLinearEquiv_symm_apply]

private theorem powerGainPhaseAdd {d : ℕ} (q p : GKEK.Pos d) :
    GKEK.Phase.mk q 0 + GKEK.Phase.mk 0 p = GKEK.Phase.mk q p := by
  change WithLp.toLp 2 (q, 0) + WithLp.toLp 2 (0, p) = WithLp.toLp 2 (q, p)
  rw [← WithLp.toLp_add]
  congr 1
  ext <;> simp

private noncomputable def powerGainSpacetimeMomentumEmbedCLM {d : ℕ} :
    GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) :=
  (ContinuousLinearMap.inr ℝ ℝ (GKEK.Phase d)).comp powerGainMomentumEmbedCLM

private theorem powerGainSpacetimeMomentumEmbedCLM_apply {d : ℕ} (p : GKEK.Pos d) :
    powerGainSpacetimeMomentumEmbedCLM p = (0, GKEK.Phase.mk 0 p) := by
  simp [powerGainSpacetimeMomentumEmbedCLM, powerGainMomentumEmbedCLM_apply]

private theorem powerGainSpacetimeMomentumSlice_hasFDeriv {d : ℕ}
    (t : ℝ) (q p : GKEK.Pos d) :
    HasFDerivAt (fun y : GKEK.Pos d => (t, GKEK.Phase.mk q y))
      powerGainSpacetimeMomentumEmbedCLM p := by
  have h := powerGainSpacetimeMomentumEmbedCLM.hasFDerivAt (x := p)
  convert h.add_const (t, GKEK.Phase.mk q 0) using 1
  funext y
  rw [powerGainSpacetimeMomentumEmbedCLM_apply]
  ext
  · simp
  · change WithLp.toLp 2 (q, y) = WithLp.toLp 2 (0, y) + WithLp.toLp 2 (q, 0)
    rw [← WithLp.toLp_add]
    congr 1
    ext <;> simp

private theorem powerGainSpacetimeMomentumPartial_eq_fderiv {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin d)
    (z : ℝ × GKEK.Phase d) :
    GKEK.spacetimeMomentumPartial φ i z =
      fderiv ℝ φ z (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
  have hE := powerGainSpacetimeMomentumSlice_hasFDeriv z.1 z.2.q z.2.p
  have hpoint : (z.1, GKEK.Phase.mk z.2.q z.2.p) = z := by congr 1
  have hφz : DifferentiableAt ℝ φ (z.1, GKEK.Phase.mk z.2.q z.2.p) := by
    simpa only [hpoint] using hφ.differentiable (by norm_num) z
  have hcomp := hφz.hasFDerivAt.comp z.2.p hE
  have hderiv := hcomp.fderiv
  calc
    GKEK.spacetimeMomentumPartial φ i z =
        fderiv ℝ (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p
          (EuclideanSpace.single i 1) := rfl
    _ = fderiv ℝ φ (z.1, GKEK.Phase.mk z.2.q z.2.p)
          (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
      change (fderiv ℝ (φ ∘ (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)))
        z.2.p) (EuclideanSpace.single i 1) = _
      rw [hderiv]
      simp only [ContinuousLinearMap.comp_apply, powerGainSpacetimeMomentumEmbedCLM_apply]
    _ = fderiv ℝ φ z (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by rw [hpoint]

private theorem powerGainSpacetimeMomentumPartial_tsupport_subset {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : IsSmoothCompactTimePhaseTest φ) (i : Fin d) :
    tsupport (fun z => GKEK.spacetimeMomentumPartial φ i z) ⊆ tsupport φ := by
  have hEq : (fun z => GKEK.spacetimeMomentumPartial φ i z) =
      fun z => fderiv ℝ φ z (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
    funext z
    exact powerGainSpacetimeMomentumPartial_eq_fderiv φ hφ.1 i z
  rw [hEq]
  exact tsupport_fderiv_apply_subset ℝ _

private theorem powerGainGradientCoordinate {d : ℕ} (g : GKEK.Pos d → ℝ)
    (x : GKEK.Pos d) (i : Fin d) :
    gradient g x i = fderiv ℝ g x (EuclideanSpace.single i 1) := by
  calc
    gradient g x i = inner ℝ (gradient g x) (EuclideanSpace.single i 1) := by
      rw [EuclideanSpace.inner_single_right]
      simp
    _ = fderiv ℝ g x (EuclideanSpace.single i 1) := inner_gradient_left

private theorem powerGainGradP_eq_partial {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (i : Fin d) (z : ℝ × GKEK.Phase d) :
    GKEK.gradP φ z i = GKEK.spacetimeMomentumPartial φ i z := by
  rw [GKEK.gradP, powerGainGradientCoordinate, GKEK.spacetimeMomentumPartial]

private theorem powerGainPositionSlice_hasFDeriv {d : ℕ}
    (t : ℝ) (q p : GKEK.Pos d) :
    HasFDerivAt (fun y : GKEK.Pos d => (t, GKEK.Phase.mk y p))
      ((ContinuousLinearMap.inr ℝ ℝ (GKEK.Phase d)).comp powerGainPositionEmbedCLM) q := by
  have hL := ((ContinuousLinearMap.inr ℝ ℝ (GKEK.Phase d)).comp
    powerGainPositionEmbedCLM).hasFDerivAt (x := q)
  convert hL.add_const (t, GKEK.Phase.mk 0 p) using 1
  funext y
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    powerGainPositionEmbedCLM_apply]
  ext
  · simp
  · rw [Prod.snd_add, powerGainPhaseAdd]

private theorem powerGainPositionSlice_fderiv {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (t : ℝ) (q p e : GKEK.Pos d) :
    fderiv ℝ (fun y : GKEK.Pos d => φ (t, GKEK.Phase.mk y p)) q e =
      fderiv ℝ φ (t, GKEK.Phase.mk q p) (0, GKEK.Phase.mk e 0) := by
  let L : GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) :=
    (ContinuousLinearMap.inr ℝ ℝ (GKEK.Phase d)).comp powerGainPositionEmbedCLM
  let a : ℝ × GKEK.Phase d := (t, GKEK.Phase.mk 0 p)
  have hmap (y : GKEK.Pos d) : L y + a = (t, GKEK.Phase.mk y p) := by
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      powerGainPositionEmbedCLM_apply]
    ext
    · simp [a]
    · rw [Prod.snd_add, powerGainPhaseAdd]
  have hpoint := hmap q
  have hL : HasFDerivAt (fun y : GKEK.Pos d => L y + a) L q :=
    (L.hasFDerivAt (x := q)).add_const a
  have hφq : DifferentiableAt ℝ φ (L q + a) := by
    simpa only [hpoint] using hφ.differentiable (by norm_num) (t, GKEK.Phase.mk q p)
  have hcomp := hφq.hasFDerivAt.comp q hL
  have hfun : (fun y : GKEK.Pos d => φ (t, GKEK.Phase.mk y p)) =
      fun y => φ (L y + a) := by
    funext y
    exact congrArg φ (hmap y).symm
  rw [hfun]
  calc
    fderiv ℝ (fun y : GKEK.Pos d => φ (L y + a)) q e =
        (fderiv ℝ φ (L q + a) ∘L L) e := by
          simpa only [Function.comp_def] using congrArg (fun F : GKEK.Pos d →L[ℝ] ℝ => F e)
            hcomp.fderiv
    _ = fderiv ℝ φ (t, GKEK.Phase.mk q p) (0, GKEK.Phase.mk e 0) := by
      rw [hpoint]
      simp [L, ContinuousLinearMap.comp_apply, powerGainPositionEmbedCLM_apply,
        GKEK.Phase.mk]

private theorem powerGainTimeDeriv_eq_fderiv {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (z : ℝ × GKEK.Phase d) :
    GKEK.dT φ z = fderiv ℝ φ z (1, GKEK.Phase.mk 0 0) := by
  let L : ℝ →L[ℝ] (ℝ × GKEK.Phase d) :=
    (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] GKEK.Phase d)
  let a : ℝ × GKEK.Phase d := (0, z.2)
  have hpoint : L z.1 + a = z := by simp [L, a]
  have hφdiff : DifferentiableAt ℝ φ (L z.1 + a) := by
    simpa only [hpoint] using hφ.differentiable (by norm_num) z
  have hL : HasFDerivAt (fun t : ℝ => L t + a) L z.1 :=
    (L.hasFDerivAt (x := z.1)).add_const a
  have hcomp := hφdiff.hasFDerivAt.comp z.1 hL
  have hline : (fun t : ℝ => φ (t, z.2)) = fun t => φ (L t + a) := by
    funext t
    simp [L, a]
  rw [GKEK.dT, hline]
  change deriv (fun t : ℝ => φ (L t + a)) z.1 = _
  have hcomp' : fderiv ℝ (fun t : ℝ => φ (L t + a)) z.1 =
      fderiv ℝ φ z ∘L L := by
    simpa only [Function.comp_def, hpoint] using hcomp.fderiv
  have hLone : L 1 = (1, 0) := by simp [L]
  have hphase0 : GKEK.Phase.mk 0 0 = (0 : GKEK.Phase d) := by
    simp [GKEK.Phase.mk]
  calc
    deriv (fun t : ℝ => φ (L t + a)) z.1 =
        fderiv ℝ (fun t : ℝ => φ (L t + a)) z.1 1 :=
      (fderiv_apply_one_eq_deriv
        (f := fun t : ℝ => φ (L t + a)) (x := z.1)).symm
    _ = fderiv ℝ φ z (1, GKEK.Phase.mk 0 0) := by
      rw [hcomp']
      change fderiv ℝ φ z (L 1) = fderiv ℝ φ z (1, GKEK.Phase.mk 0 0)
      rw [hLone, hphase0]

private theorem powerGainDerivativesZeroOutsideSupport {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (z : ℝ × GKEK.Phase d) (hz : z ∉ tsupport φ) :
    GKEK.gradP φ z = 0 ∧ GKEK.gradQ φ z = 0 ∧ GKEK.dT φ z = 0 ∧
      GKEK.kineticTransport φ z = 0 := by
  have hfd : fderiv ℝ φ z = 0 := fderiv_of_notMem_tsupport ℝ hz
  have hp : GKEK.gradP φ z = 0 := by
    ext i
    rw [powerGainGradP_eq_partial φ i z,
      powerGainSpacetimeMomentumPartial_eq_fderiv φ hφ i z]
    simp [hfd]
  have hq : GKEK.gradQ φ z = 0 := by
    ext i
    rw [GKEK.gradQ]
    change gradient (fun q : GKEK.Pos d => φ (z.1, GKEK.Phase.mk q z.2.p)) z.2.q i = 0
    calc
      _ = fderiv ℝ φ z (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0) := by
        rw [powerGainGradientCoordinate]
        rw [powerGainPositionSlice_fderiv φ hφ z.1 z.2.q z.2.p
          (EuclideanSpace.single i 1)]
        have hpoint : (z.1, GKEK.Phase.mk z.2.q z.2.p) = z := by
          congr 1
        rw [hpoint]
      _ = 0 := by simp [hfd]
  have ht : GKEK.dT φ z = 0 := by
    rw [powerGainTimeDeriv_eq_fderiv φ hφ z]
    simp [hfd]
  exact ⟨hp, hq, ht, by simp [GKEK.kineticTransport, ht, hq]⟩

private theorem powerGainRestrictSetIntegral {d : ℕ} {U V : Set (ℝ × GKEK.Phase d)}
    (hU : MeasurableSet U) (hVU : V ⊆ U) (F : ℝ × GKEK.Phase d → ℝ)
    (hFzero : ∀ z ∈ U \ V, F z = 0) :
    ∫ z in U, F z ∂volume = ∫ z in V, F z ∂volume := by
  exact MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU hVU hFzero

private theorem powerGainRestrictWeakMomentumGradient {d : ℕ}
    {U V : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) (u : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn U u G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn V u G := by
  rcases hG with ⟨_, hGmeas, huLoc, hGLoc, hderiv⟩
  refine ⟨hV, hGmeas.mono_measure (Measure.restrict_mono_set volume hVU), ?_, ?_, ?_⟩
  · intro K hK hKV
    exact huLoc K hK (hKV.trans hVU)
  · intro K hK hKV
    exact hGLoc K hK (hKV.trans hVU)
  · intro φ hφ hφV i
    have hφU : tsupport φ ⊆ U := hφV.trans hVU
    have hEq := hderiv φ hφ hφU i
    have hleft : ∫ z in U, u z * GKEK.spacetimeMomentumPartial φ i z ∂volume =
        ∫ z in V, u z * GKEK.spacetimeMomentumPartial φ i z ∂volume := by
      apply powerGainRestrictSetIntegral hU.measurableSet hVU
      intro z hz
      have hnot : z ∉ tsupport φ := fun h => hz.2 (hφV h)
      have hpartial : GKEK.spacetimeMomentumPartial φ i z = 0 := by
        rw [powerGainSpacetimeMomentumPartial_eq_fderiv φ hφ.1 i z]
        simp [fderiv_of_notMem_tsupport ℝ hnot]
      simp [hpartial]
    have hright : ∫ z in U, G z i * φ z ∂volume =
        ∫ z in V, G z i * φ z ∂volume := by
      apply powerGainRestrictSetIntegral hU.measurableSet hVU
      intro z hz
      have hnot : z ∉ tsupport φ := fun h => hz.2 (hφV h)
      have hzero : φ z = 0 := image_eq_zero_of_notMem_tsupport hnot
      simp [hzero]
    rw [hleft, hright] at hEq
    exact hEq

private theorem powerGainRestrictWeakSubsolution {d : ℕ}
    {U V : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ)
    (hsub : GKEK.IsWeakSubsolution U A B S f) :
    GKEK.IsWeakSubsolution V A B S f := by
  rcases hsub with ⟨G, hG⟩
  rcases hG with ⟨hgrad, hineq⟩
  refine ⟨G, ⟨powerGainRestrictWeakMomentumGradient hU hV hVU f G hgrad, ?_⟩⟩
  intro φ hφ hφV hφnonneg
  have hφU : tsupport φ ⊆ U := hφV.trans hVU
  have hineq' := hineq φ hφ hφU hφnonneg
  have htransport : ∫ z in U, f z * GKEK.kineticTransport φ z ∂volume =
      ∫ z in V, f z * GKEK.kineticTransport φ z ∂volume := by
    apply powerGainRestrictSetIntegral hU.measurableSet hVU
    intro z hz
    have hnot : z ∉ tsupport φ := fun h => hz.2 (hφV h)
    have hzero := (powerGainDerivativesZeroOutsideSupport φ hφ.1 z hnot).2.2.2
    simp [hzero]
  have hdiffusion : ∫ z in U, inner ℝ (A z (G z)) (GKEK.gradP φ z) ∂volume =
      ∫ z in V, inner ℝ (A z (G z)) (GKEK.gradP φ z) ∂volume := by
    apply powerGainRestrictSetIntegral hU.measurableSet hVU
    intro z hz
    have hnot : z ∉ tsupport φ := fun h => hz.2 (hφV h)
    have hzero := (powerGainDerivativesZeroOutsideSupport φ hφ.1 z hnot).1
    simp [hzero]
  have hsource : ∫ z in U, (inner ℝ (B z) (G z) + S z) * φ z ∂volume =
      ∫ z in V, (inner ℝ (B z) (G z) + S z) * φ z ∂volume := by
    apply powerGainRestrictSetIntegral hU.measurableSet hVU
    intro z hz
    have hnot : z ∉ tsupport φ := fun h => hz.2 (hφV h)
    have hzero : φ z = 0 := image_eq_zero_of_notMem_tsupport hnot
    simp [hzero]
  rw [htransport, hdiffusion, hsource] at hineq'
  exact hineq'

private theorem powerGainWeakSubsolution_source_congr {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)}
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (S T f : ℝ × GKEK.Phase d → ℝ)
    (hST : S =ᵐ[volume.restrict U] T)
    (hsub : GKEK.IsWeakSubsolution U A B S f) :
    GKEK.IsWeakSubsolution U A B T f := by
  rcases hsub with ⟨G, hG⟩
  rcases hG with ⟨hgrad, hineq⟩
  refine ⟨G, ⟨hgrad, ?_⟩⟩
  intro φ hφ hφsupport hφnonneg
  have hineq' := hineq φ hφ hφsupport hφnonneg
  have hprod : (fun z => (inner ℝ (B z) (G z) + T z) * φ z) =ᵐ[volume.restrict U]
      fun z => (inner ℝ (B z) (G z) + S z) * φ z := by
    filter_upwards [hST] with z hz
    rw [hz]
  have hEq := MeasureTheory.integral_congr_ae hprod
  rw [hEq]
  exact hineq'

private theorem powerGainRestrictCylinderH {d : ℕ} {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hrr : r ≤ R)
    (f : ℝ × GKEK.Phase d → ℝ)
    (hH : GKEK.IsKineticCylinderH R hR (0, GKEK.Phase.mk 0 0) f) :
    GKEK.IsKineticCylinderH r hr (0, GKEK.Phase.mk 0 0) f := by
  rcases hH with ⟨G, hfmem, hGmem, hgrad⟩
  have hQ := powerGainClosedCylinder_mono (d := d) hr hR hrr
  have hU := powerGainOpenCylinder_mono (d := d) hr hR hrr
  have hUopen := powerGainOpenCylinder_isOpen (d := d) r hr
  refine ⟨G, hfmem.mono_measure (Measure.restrict_mono_set volume hQ),
    hGmem.mono_measure (Measure.restrict_mono_set volume hQ),
    powerGainRestrictWeakMomentumGradient hgrad.1 hUopen hU f G hgrad⟩

private theorem powerGainClosedCylinder_measurable {d : ℕ} (r : ℝ) (hr : 0 < r) :
    MeasurableSet (GKEK.kineticCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0)) := by
  simp only [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
    sub_zero, smul_zero, zero_sub]
  have hqcont : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Continuous (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.fst z.2)
    exact (WithLp.continuous_fst 2 _ _).comp continuous_snd
  have hpcont : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.snd z.2)
    exact (WithLp.continuous_snd 2 _ _).comp continuous_snd
  change MeasurableSet {z : ℝ × GKEK.Phase d |
    -r ^ 2 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.ofLp.1‖ < r ^ 3 ∧ ‖z.2.ofLp.2‖ < r}
  have ht₁ : MeasurableSet {z : ℝ × GKEK.Phase d | -r ^ 2 < z.1} :=
    (isOpen_lt continuous_const continuous_fst).measurableSet
  have ht₂ : MeasurableSet {z : ℝ × GKEK.Phase d | z.1 ≤ 0} :=
    (isClosed_le continuous_fst continuous_const).measurableSet
  have hqcont' : Continuous (fun z : ℝ × GKEK.Phase d => z.2.ofLp.1) := hqcont
  have hpcont' : Continuous (fun z : ℝ × GKEK.Phase d => z.2.ofLp.2) := hpcont
  have hq : MeasurableSet {z : ℝ × GKEK.Phase d | ‖z.2.ofLp.1‖ < r ^ 3} :=
    (isOpen_lt (continuous_norm.comp hqcont') continuous_const).measurableSet
  have hp : MeasurableSet {z : ℝ × GKEK.Phase d | ‖z.2.ofLp.2‖ < r} :=
    (isOpen_lt (continuous_norm.comp hpcont') continuous_const).measurableSet
  exact ht₁.inter (ht₂.inter (hq.inter hp))

private theorem powerGainFatouRoot
    {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    (u uPow : α → ℝ) (β : ℝ → ℝ → ℝ) (Mseq : ℕ → ℝ)
    (p p₀ K : ℝ) (hp : 0 < p) (hp₀ : 0 < p₀) (hK : 0 < K)
    (hpowAE : (fun x => ‖u x‖ ^ p) =ᵐ[μ] uPow)
    (huNonneg : ∀ᵐ x ∂μ, 0 ≤ u x)
    (huAEM : AEStronglyMeasurable u μ)
    (huPowAEM : AEStronglyMeasurable uPow μ)
    (huPowNorm : eLpNorm uPow 2 ν =
      eLpNorm u (ENNReal.ofReal (2 * p)) ν ^ p)
    (hβAEM : ∀ n, AEStronglyMeasurable (fun x => β (Mseq n) (u x)) μ)
    (hβBound : ∀ n, eLpNorm (fun x => β (Mseq n) (u x))
      (ENNReal.ofReal p₀) μ ≤ ENNReal.ofReal K * eLpNorm uPow 2 ν)
    (hβLimit : ∀ᵐ x ∂μ, Tendsto (fun n => β (Mseq n) (u x)) atTop
      (𝓝 (u x ^ p))) :
    eLpNorm u (ENNReal.ofReal (p₀ * p)) μ ≤
      ENNReal.ofReal (Real.rpow K (1 / p)) *
        eLpNorm u (ENNReal.ofReal (2 * p)) ν := by
  have hpowEq : (fun x => u x ^ p) =ᵐ[μ] uPow := by
    filter_upwards [huNonneg, hpowAE] with x hx h
    simpa [Real.norm_eq_abs, abs_of_nonneg hx] using h
  have hβLimit' : ∀ᵐ x ∂μ, Tendsto (fun n => β (Mseq n) (u x)) atTop
      (𝓝 (uPow x)) := by
    filter_upwards [hβLimit, hpowEq] with x hx h
    simpa [h] using hx
  have hpowFatou : eLpNorm uPow (ENNReal.ofReal p₀) μ ≤
      ENNReal.ofReal K * eLpNorm uPow 2 ν :=
    Lp.eLpNorm_le_of_ae_tendsto (ι := ℕ) (u := atTop)
      (f := fun n x => β (Mseq n) (u x)) (g := uPow)
      (p := ENNReal.ofReal p₀) (μ := μ)
      (C := ENNReal.ofReal K * eLpNorm uPow 2 ν)
      (Filter.Eventually.of_forall hβBound) hβAEM huPowAEM hβLimit'
  have hpowNorm : eLpNorm uPow (ENNReal.ofReal p₀) μ =
      eLpNorm u (ENNReal.ofReal (p₀ * p)) μ ^ p := by
    have h := eLpNorm_norm_rpow (p := ENNReal.ofReal p₀) u huAEM hp
    have hexp : ENNReal.ofReal p₀ * ENNReal.ofReal p =
        ENNReal.ofReal (p₀ * p) := by
      exact (ENNReal.ofReal_mul (le_of_lt hp₀)).symm
    calc
      eLpNorm uPow (ENNReal.ofReal p₀) μ =
          eLpNorm (fun x => ‖u x‖ ^ p) (ENNReal.ofReal p₀) μ :=
        eLpNorm_congr_ae hpowAE.symm
      _ = eLpNorm u (ENNReal.ofReal (p₀ * p)) μ ^ p := by
        simpa [hexp] using h
  have hpowFatouNorm :
      eLpNorm u (ENNReal.ofReal (p₀ * p)) μ ^ p ≤
        ENNReal.ofReal K *
          eLpNorm u (ENNReal.ofReal (2 * p)) ν ^ p := by
    calc
      _ = eLpNorm uPow (ENNReal.ofReal p₀) μ := hpowNorm.symm
      _ ≤ ENNReal.ofReal K * eLpNorm uPow 2 ν := hpowFatou
      _ = ENNReal.ofReal K * eLpNorm u (ENNReal.ofReal (2 * p)) ν ^ p := by
        rw [huPowNorm]
  have hrootCoeff :
      (ENNReal.ofReal K) ^ (1 / p) = ENNReal.ofReal (Real.rpow K (1 / p)) :=
    ENNReal.ofReal_rpow_of_nonneg (le_of_lt hK) (by positivity)
  have hrootProduct :
      (ENNReal.ofReal K *
        eLpNorm u (ENNReal.ofReal (2 * p)) ν ^ p) ^ (1 / p) =
          ENNReal.ofReal (Real.rpow K (1 / p)) *
            eLpNorm u (ENNReal.ofReal (2 * p)) ν := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / p), hrootCoeff]
    rw [one_div, ENNReal.rpow_rpow_inv hp.ne']
  have hroot : eLpNorm u (ENNReal.ofReal (p₀ * p)) μ ≤
      ENNReal.ofReal (Real.rpow K (1 / p)) *
        eLpNorm u (ENNReal.ofReal (2 * p)) ν := by
    have h := ENNReal.rpow_le_rpow hpowFatouNorm (by positivity : 0 ≤ 1 / p)
    calc
      _ = (eLpNorm u (ENNReal.ofReal (p₀ * p)) μ ^ p) ^ (1 / p) := by
        symm
        rw [one_div]
        exact ENNReal.rpow_rpow_inv hp.ne' _
      _ ≤ (ENNReal.ofReal K *
          eLpNorm u (ENNReal.ofReal (2 * p)) ν ^ p) ^ (1 / p) := h
      _ = _ := hrootProduct
  exact hroot

private theorem powerGainUniformTruncatedEstimate
    {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    (β T : ℝ → α → ℝ) (uPow : α → ℝ)
    (a p p₀ Cρ' D Cbase Cprime : ℝ)
    (hp : 0 ≤ p) (hCbase : 0 ≤ Cbase) (hCprime : 0 ≤ Cprime)
    (hcoeff : Cρ' * D * Cprime ≤ Cbase * Cprime)
    (hLocalized : ∀ M, a < M →
      eLpNorm (β M) (ENNReal.ofReal p₀) μ ≤
        ENNReal.ofReal (Cρ' * D * Cprime) *
          (eLpNorm (β M) 2 ν + eLpNorm (T M) 2 ν))
    (hβNorm : ∀ M, a < M →
      eLpNorm (β M) 2 ν ≤ eLpNorm uPow 2 ν)
    (hTNorm : ∀ M, a < M →
      eLpNorm (T M) 2 ν ≤ ENNReal.ofReal p * eLpNorm uPow 2 ν) :
    ∀ M, a < M →
      eLpNorm (β M) (ENNReal.ofReal p₀) μ ≤
        ENNReal.ofReal (Cbase * (1 + p) * Cprime) * eLpNorm uPow 2 ν := by
  intro M hM
  have hsum : (1 : ℝ≥0∞) + ENNReal.ofReal p = ENNReal.ofReal (1 + p) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) hp]
  have hsumNorm : eLpNorm (β M) 2 ν + eLpNorm (T M) 2 ν ≤
      ENNReal.ofReal (1 + p) * eLpNorm uPow 2 ν := by
    calc
      _ ≤ eLpNorm uPow 2 ν + ENNReal.ofReal p * eLpNorm uPow 2 ν :=
        add_le_add (hβNorm M hM) (hTNorm M hM)
      _ = ENNReal.ofReal (1 + p) * eLpNorm uPow 2 ν := by
        rw [← hsum]
        simp [add_mul]
  calc
    _ ≤ ENNReal.ofReal (Cρ' * D * Cprime) *
        (eLpNorm (β M) 2 ν + eLpNorm (T M) 2 ν) := hLocalized M hM
    _ ≤ ENNReal.ofReal (Cbase * Cprime) *
        (ENNReal.ofReal (1 + p) * eLpNorm uPow 2 ν) := by
      gcongr
    _ = ENNReal.ofReal (Cbase * (1 + p) * Cprime) * eLpNorm uPow 2 ν := by
      calc
        _ = (ENNReal.ofReal (Cbase * Cprime) * ENNReal.ofReal (1 + p)) *
            eLpNorm uPow 2 ν := by ring_nf
        _ = ENNReal.ofReal ((Cbase * Cprime) * (1 + p)) * eLpNorm uPow 2 ν := by
          rw [← ENNReal.ofReal_mul (by positivity)]
        _ = _ := by congr 1; ring_nf

private theorem powerGainSourceRepresentative {d : ℕ} (lam Λ a : ℝ)
    (QR U : Set (ℝ × GKEK.Phase d)) (u₀ : ℝ × GKEK.Phase d → ℝ)
    (β : ℝ → ℝ → ℝ)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S : ℝ × GKEK.Phase d → ℝ)
    (hQRmeas : MeasurableSet QR) (hUmeas : MeasurableSet U) (hUQR : U ⊆ QR)
    (hu₀AEM : AEStronglyMeasurable u₀ (volume.restrict QR))
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (hβsmooth : ∀ M, a < M → ContDiff ℝ 2 (β M))
    (hβderivBound : ∀ M, a < M → ∃ C₁, 0 ≤ C₁ ∧
      ∀ x, |deriv (β M) x| ≤ C₁) :
    ∃ uRep : ℝ × GKEK.Phase d → ℝ, Measurable uRep ∧
      u₀ =ᵐ[volume.restrict U] uRep ∧ u₀ =ᵐ[volume.restrict QR] uRep ∧
      ∀ M, a < M →
        Measurable (fun z => deriv (β M) (uRep z) * S z) ∧
        MemLp (fun z => deriv (β M) (uRep z) * S z) ⊤ volume ∧
        GKEK.Internal.Regularity.CoefficientClass lam Λ A B
          (fun z => deriv (β M) (uRep z) * S z) ∧
        (fun z => deriv (β M) (u₀ z) * S z) =ᵐ[volume.restrict U]
          (fun z => deriv (β M) (uRep z) * S z) := by
  rcases hcoef with ⟨hlam, hlamΛ, hAmeas, hBmeas, hSmeas, hEll, hStop⟩
  have hSbound : MemLp S ⊤ volume := by
    simpa [GKEK.EssentiallyBoundedOn] using hStop
  have hSsup : ∀ᵐ z ∂volume, ‖S z‖ ≤ lpNorm S ⊤ volume :=
    ae_le_lpNorm_exponent_top hSbound
  have huIndAEM : AEStronglyMeasurable (QR.indicator u₀) volume :=
    (aestronglyMeasurable_indicator_iff hQRmeas).2 hu₀AEM
  let uRep : ℝ × GKEK.Phase d → ℝ := huIndAEM.mk (QR.indicator u₀)
  have huRepMeas : Measurable uRep := huIndAEM.measurable_mk
  have huRepAE : QR.indicator u₀ =ᵐ[volume] uRep := huIndAEM.ae_eq_mk
  have huRepU : u₀ =ᵐ[volume.restrict U] uRep := by
    apply (ae_restrict_iff' hUmeas).2
    filter_upwards [huRepAE] with z hz
    intro hzU
    have hzQ : z ∈ QR := hUQR hzU
    simpa [Set.indicator_of_mem hzQ] using hz
  have huRepQR : u₀ =ᵐ[volume.restrict QR] uRep := by
    apply (ae_restrict_iff' hQRmeas).2
    filter_upwards [huRepAE] with z hz
    intro hzQ
    simpa [Set.indicator_of_mem hzQ] using hz
  refine ⟨uRep, huRepMeas, huRepU, huRepQR, ?_⟩
  intro M hM
  let T : ℝ × GKEK.Phase d → ℝ :=
    fun z => deriv (β M) (uRep z) * S z
  have hβ'cont : Continuous (deriv (β M)) :=
    (hβsmooth M hM).continuous_deriv (by norm_num)
  have hTmeas : Measurable T := by
    dsimp [T]
    exact (hβ'cont.measurable.comp huRepMeas).mul hSmeas
  rcases hβderivBound M hM with ⟨C₁, hC₁, hderiv⟩
  have hbound : ∀ᵐ z ∂volume, ‖T z‖ ≤ C₁ * lpNorm S ⊤ volume := by
    filter_upwards [hSsup] with z hz
    change |deriv (β M) (uRep z) * S z| ≤ _
    rw [abs_mul]
    have hSz : |S z| ≤ lpNorm S ⊤ volume := by
      simpa [Real.norm_eq_abs] using hz
    exact mul_le_mul (hderiv (uRep z)) hSz (abs_nonneg _) hC₁
  have hTtop : MemLp T ⊤ volume :=
    memLp_top_of_bound hTmeas.aestronglyMeasurable _ hbound
  have hcoefT : GKEK.Internal.Regularity.CoefficientClass lam Λ A B T := by
    refine ⟨hlam, hlamΛ, hAmeas, hBmeas, hTmeas, hEll, ?_⟩
    simpa [GKEK.EssentiallyBoundedOn] using hTtop
  have hrawEq : (fun z => deriv (β M) (u₀ z) * S z) =ᵐ[volume.restrict U] T := by
    filter_upwards [huRepU] with z hz
    simp [T, hz]
  exact ⟨hTmeas, hTtop, hcoefT, by simpa [T] using hrawEq⟩

/-- **The power gain step in the proof of the local upper bound for kinetic subsolutions**. Proves
one power-gain step in the positive-dimensional Moser iteration. -/
theorem moserPowerGain {d : ℕ} (hd : 0 < d) (lam Λ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R ρ ρ' : ℝ, (hR : 0 < R) → R ≤ 1 →
      (hρ : 0 < ρ) → (hρρ' : ρ < ρ') → (hρ'R : ρ' ≤ R) →
      ∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
        (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ),
        GKEK.Internal.Regularity.CoefficientClass lam Λ A B S →
        GKEK.IsKineticCylinderH R hR (0, GKEK.Phase.mk 0 0) f →
        GKEK.IsWeakSubsolution
          (GKEK.kineticOpenCylinder R hR (0, GKEK.Phase.mk 0 0)) A B S f →
        (∀ᵐ z ∂volume.restrict
          (GKEK.kineticCylinder R hR (0, GKEK.Phase.mk 0 0)), 0 ≤ f z) →
        let QR : Set (ℝ × GKEK.Phase d) :=
          GKEK.kineticCylinder R hR (0, GKEK.Phase.mk 0 0)
        let Qρ : Set (ℝ × GKEK.Phase d) :=
          GKEK.kineticCylinder ρ hρ (0, GKEK.Phase.mk 0 0)
        let Qρ' : Set (ℝ × GKEK.Phase d) :=
          GKEK.kineticCylinder ρ' (by linarith) (0, GKEK.Phase.mk 0 0)
        let L : ℝ := (eLpNorm S ⊤ (volume.restrict QR)).toReal
        ∀ κ : ℝ, 0 < κ →
          let u : ℝ × GKEK.Phase d → ℝ := fun z => f z + L + κ
          ∀ p : ℝ, 1 ≤ p →
            MemLp u (ENNReal.ofReal (2 * p)) (volume.restrict Qρ') →
            let p₀ : ℝ := 2 + 1 / (2 * (d : ℝ))
            let q : ℝ := p₀ / 2
            let Cprime : ℝ := (1 + (ρ' - ρ)⁻¹) *
              (1 + (ρ' - ρ)⁻¹ ^ 2 + ρ' / ((ρ' - ρ) * ρ ^ 2) +
                1 / ((ρ' - ρ) * ρ))
            eLpNorm u (ENNReal.ofReal (2 * q * p)) (volume.restrict Qρ) ≤
              ENNReal.ofReal (Real.rpow (C * (1 + p) * Cprime) (1 / p)) *
                eLpNorm u (ENNReal.ofReal (2 * p)) (volume.restrict Qρ') := by
  obtain ⟨C₀, hC₀, hLoc⟩ := localizedGain (d := d) hd lam Λ
  let Cbase : ℝ := 2 * (d : ℝ) * C₀
  refine ⟨Cbase, by dsimp [Cbase]; positivity, ?_⟩
  intro R ρ ρ' hR hR1 hρ hρρ' hρ'R A B S f hcoef hH hweak hfNonneg
  let QR : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder R hR (0, GKEK.Phase.mk 0 0)
  let Qρ : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder ρ hρ (0, GKEK.Phase.mk 0 0)
  let Qρ' : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder ρ' (lt_trans hρ hρρ') (0, GKEK.Phase.mk 0 0)
  let Uρ' : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticOpenCylinder ρ' (lt_trans hρ hρρ') (0, GKEK.Phase.mk 0 0)
  let L : ℝ := (eLpNorm S ⊤ (volume.restrict QR)).toReal
  have hρ'pos : 0 < ρ' := lt_trans hρ hρρ'
  obtain ⟨Cρ', hCρ', hCρ'le, hLocR⟩ := hLoc ρ' hρ'pos
  have hCρ'bound : Cρ' ≤ C₀ := hCρ'le (by linarith)
  dsimp only
  intro κ hκ p hp hUp
  let a : ℝ := L + κ
  let u₀ : ℝ × GKEK.Phase d → ℝ := fun z => f z + a
  have hRen := truncatedPowerRenormalization (d := d) lam Λ R p κ hR hR1 hp hκ
    A B S f hcoef hH hweak hfNonneg
  dsimp only at hRen
  rcases hRen with ⟨β, hscalar, hmono, hlimit, hfamily⟩
  have huEq : (fun z => f z + L + κ) = u₀ := by
    funext z
    dsimp [u₀, a]
    ring_nf
  have hu₀Lp : MemLp u₀ (ENNReal.ofReal (2 * p)) (volume.restrict Qρ') := by
    have hae : (fun z => f z + L + κ) =ᵐ[volume.restrict Qρ'] u₀ := by
      filter_upwards with z
      exact congrFun huEq z
    change eLpNorm u₀ (ENNReal.ofReal (2 * p)) (volume.restrict Qρ') < (⊤ : ℝ≥0∞)
    rw [← eLpNorm_congr_ae hae]
    exact hUp
  have hQρ'Q : Qρ' ⊆ QR :=
    powerGainClosedCylinder_mono hρ'pos hR hρ'R
  have hUρ'open := powerGainOpenCylinder_isOpen (d := d) ρ' hρ'pos
  have hUρ'Q := powerGainOpenCylinder_subset_closed (d := d) hρ'pos
  have hQρ'closed : MeasurableSet Qρ' := powerGainClosedCylinder_measurable ρ' hρ'pos
  have hQRmeas : MeasurableSet QR := by
    exact powerGainClosedCylinder_measurable R hR
  have hUρ'meas : MeasurableSet Uρ' := hUρ'open.measurableSet
  have hUρ'sub : Uρ' ⊆ QR := hUρ'Q.trans hQρ'Q
  rcases hH with ⟨G, hfmem, hGmem, hgrad⟩
  have hu₀AEM : AEStronglyMeasurable u₀ (volume.restrict QR) := by
    dsimp [u₀, a]
    exact hfmem.aestronglyMeasurable.add_const _
  have hβsmooth : ∀ M, a < M → ContDiff ℝ 2 (β M) := by
    intro M hM
    exact (hscalar M hM).1
  have hβderivBound : ∀ M, a < M → ∃ C₁, 0 ≤ C₁ ∧
      ∀ x, |deriv (β M) x| ≤ C₁ := by
    intro M hM
    rcases hscalar M hM with ⟨_, _, _, hβbounds, _⟩
    rcases hβbounds with ⟨C₁, C₂, hC₁, _, hderiv, _⟩
    exact ⟨C₁, hC₁, hderiv⟩
  obtain ⟨uRep, huRepMeas, huRepU, huRepQR, hsourceData⟩ :=
    powerGainSourceRepresentative lam Λ a QR Uρ' u₀ β A B S hQRmeas hUρ'meas
      hUρ'sub hu₀AEM hcoef hβsmooth hβderivBound
  let T : ℝ → (ℝ × GKEK.Phase d → ℝ) :=
    fun M z => deriv (β M) (uRep z) * S z
  have hTmeas (M : ℝ) (hM : a < M) : Measurable (T M) := by
    simpa [T] using (hsourceData M hM).1
  have hTnormData (M : ℝ) (hM : a < M) := hsourceData M hM
  have hcoefT (M : ℝ) (hM : a < M) :
      GKEK.Internal.Regularity.CoefficientClass lam Λ A B (T M) := by
    simpa [T] using (hTnormData M hM).2.2.1
  have hURopen := powerGainOpenCylinder_isOpen (d := d) R hR
  have hUρ'UR : Uρ' ⊆ GKEK.kineticOpenCylinder R hR (0, GKEK.Phase.mk 0 0) :=
    powerGainOpenCylinder_mono hρ'pos hR hρ'R
  have hQρQρ' : Qρ ⊆ Qρ' := powerGainClosedCylinder_mono hρ hρ'pos (le_of_lt hρρ')
  let uPow : ℝ × GKEK.Phase d → ℝ := fun z => u₀ z ^ p
  let p₀ : ℝ := 2 + 1 / (2 * (d : ℝ))
  let q : ℝ := p₀ / 2
  let Cprime : ℝ := (1 + (ρ' - ρ)⁻¹) *
    (1 + (ρ' - ρ)⁻¹ ^ 2 + ρ' / ((ρ' - ρ) * ρ ^ 2) +
      1 / ((ρ' - ρ) * ρ))
  have hp₀le : 2 ≤ p₀ := by
    dsimp [p₀]
    have hpos : 0 < 1 / (2 * (d : ℝ)) := by positivity
    linarith
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp₀lt : p₀ < 2 + 1 / (d : ℝ) := by
    dsimp [p₀]
    have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
    have hrecip : 1 / (2 * (d : ℝ)) < 1 / (d : ℝ) := by
      exact one_div_lt_one_div_of_lt hdR (by nlinarith)
    linarith
  have hgap : 2 + 1 / (d : ℝ) - p₀ = 1 / (2 * (d : ℝ)) := by
    dsimp [p₀]
    field_simp [Nat.cast_ne_zero.mpr (ne_of_gt hd)]
    ring_nf
  have hgapinv : (2 + 1 / (d : ℝ) - p₀)⁻¹ = 2 * (d : ℝ) := by
    rw [hgap]
    field_simp [Nat.cast_ne_zero.mpr (ne_of_gt hd)]
  have hCprime : 0 < Cprime := by
    dsimp [Cprime]
    have hdρ : 0 < ρ' - ρ := sub_pos.mpr hρρ'
    positivity
  have hLnonneg : 0 ≤ L := by dsimp [L]; positivity
  have hU₀nonnegR' : ∀ᵐ z ∂volume.restrict Qρ', 0 ≤ u₀ z := by
    have hfnonnegR' := hfNonneg.filter_mono
      (ae_mono (Measure.restrict_mono_set volume hQρ'Q))
    filter_upwards [hfnonnegR'] with z hz
    dsimp [u₀, a]
    linarith
  have hU₀geAER : ∀ᵐ z ∂volume.restrict QR, a ≤ u₀ z := by
    have hfnonneg := hfNonneg
    filter_upwards [hfnonneg] with z hz
    dsimp [u₀]
    linarith
  have hU₀geAER' := hU₀geAER.filter_mono
    (ae_mono (Measure.restrict_mono_set volume hQρ'Q))
  have hU₀geAERho := hU₀geAER'.filter_mono
    (ae_mono (Measure.restrict_mono_set volume hQρQρ'))
  have hu₀AEMρ' : AEStronglyMeasurable u₀ (volume.restrict Qρ') :=
    hu₀AEM.mono_measure (Measure.restrict_mono_set volume hQρ'Q)
  have hu₀AEMρ : AEStronglyMeasurable u₀ (volume.restrict Qρ) :=
    hu₀AEMρ'.mono_measure (Measure.restrict_mono_set volume hQρQρ')
  have hpowMem0 := hu₀Lp.norm_rpow_div (ENNReal.ofReal p)
  have hpowAE : (fun z => ‖u₀ z‖ ^ p) =ᵐ[volume.restrict Qρ'] uPow := by
    filter_upwards [hU₀nonnegR'] with z hz
    simp [uPow, Real.norm_eq_abs, abs_of_nonneg hz]
  have hpowMem : MemLp uPow 2 (volume.restrict Qρ') := by
    have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
    have hratio : (2 : ℝ≥0∞) * ENNReal.ofReal p / ENNReal.ofReal p = 2 :=
      ENNReal.mul_div_cancel_right
        (ENNReal.ofReal_ne_zero_iff.mpr hp0) (by simp)
    have hpowMem' : MemLp (fun z => ‖u₀ z‖ ^ p) 2 (volume.restrict Qρ') := by
      simpa [ENNReal.toReal_ofReal hp0.le, hratio] using hpowMem0
    exact (memLp_congr_ae hpowAE).1 hpowMem'
  have hpowNorm : eLpNorm uPow 2 (volume.restrict Qρ') =
      eLpNorm u₀ (ENNReal.ofReal (2 * p)) (volume.restrict Qρ') ^ p := by
    have h := eLpNorm_norm_rpow (p := 2) u₀ hu₀AEMρ' hp0
    have hexp : (2 : ℝ≥0∞) * ENNReal.ofReal p = ENNReal.ofReal (2 * p) := by
      simp
    calc
      eLpNorm uPow 2 (volume.restrict Qρ') =
          eLpNorm (fun z => ‖u₀ z‖ ^ p) 2 (volume.restrict Qρ') :=
            eLpNorm_congr_ae hpowAE.symm
      _ = eLpNorm u₀ (2 * ENNReal.ofReal p) (volume.restrict Qρ') ^ p := h
      _ = eLpNorm u₀ (ENNReal.ofReal (2 * p)) (volume.restrict Qρ') ^ p := by rw [hexp]
  have hpowNormρ : eLpNorm uPow 2 (volume.restrict Qρ) ≤
      eLpNorm uPow 2 (volume.restrict Qρ') :=
    eLpNorm_mono_measure uPow (Measure.restrict_mono_set volume hQρQρ')
  have hpowAEMρ : AEStronglyMeasurable uPow (volume.restrict Qρ) :=
    hpowMem.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono_set volume hQρQρ')
  have hβmeasρ (M : ℝ) (hM : a < M) :
      AEStronglyMeasurable (fun z => β M (u₀ z)) (volume.restrict Qρ') := by
    rcases hfamily M hM with ⟨_, _, hβH⟩
    rcases powerGainRestrictCylinderH hρ'pos hR hρ'R (fun z => β M (u₀ z)) hβH with
      ⟨_, hβmem, _, _⟩
    exact hβmem.aestronglyMeasurable
  have hβnorm_bound (M : ℝ) (hM : a < M) :
      eLpNorm (fun z => β M (u₀ z)) 2 (volume.restrict Qρ') ≤
        eLpNorm uPow 2 (volume.restrict Qρ') := by
    rcases hfamily M hM with ⟨hpoint, _, _⟩
    have hpoint' := hpoint.filter_mono
      (ae_mono (Measure.restrict_mono_set volume hQρ'Q))
    apply eLpNorm_mono_ae_real (hβmeasρ M hM)
    filter_upwards [hpoint'] with z hz
    have hβnonneg : 0 ≤ β M (u₀ z) := by
      simpa [u₀, a, L, QR] using hz.1
    have hβbound : β M (u₀ z) ≤ uPow z := by
      simpa [u₀, a, L, QR, uPow] using hz.2.1
    simpa [Real.norm_eq_abs, abs_of_nonneg hβnonneg] using hβbound
  have hTnorm (M : ℝ) (hM : a < M) :
      eLpNorm (T M) 2 (volume.restrict Qρ') ≤
        ENNReal.ofReal p * eLpNorm uPow 2 (volume.restrict Qρ') := by
    rcases hfamily M hM with ⟨hpoint, _, _⟩
    have hpointρ' := hpoint.filter_mono
      (ae_mono (Measure.restrict_mono_set volume hQρ'Q))
    have hrepρ' := huRepQR.filter_mono
      (ae_mono (Measure.restrict_mono_set volume hQρ'Q))
    have hTboundρ' : ∀ᵐ z ∂volume.restrict Qρ', ‖T M z‖ ≤ p * uPow z := by
      filter_upwards [hpointρ', hrepρ'] with z hz hrep
      change |deriv (β M) (uRep z) * S z| ≤ p * uPow z
      rw [← hrep]
      simpa [u₀, a, L, uPow] using hz.2.2
    calc
      eLpNorm (T M) 2 (volume.restrict Qρ') ≤
          eLpNorm (fun z => p * uPow z) 2 (volume.restrict Qρ') :=
        eLpNorm_mono_ae_real ((hTmeas M hM).aestronglyMeasurable.restrict) hTboundρ'
      _ = ENNReal.ofReal p * eLpNorm uPow 2 (volume.restrict Qρ') := by
        rw [show (fun z => p * uPow z) = p • uPow by funext z; simp]
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hp0.le]
  have hcoeff : Cρ' * (2 + 1 / (d : ℝ) - p₀)⁻¹ * Cprime ≤ Cbase * Cprime := by
    rw [hgapinv]
    calc
      (Cρ' * (2 * (d : ℝ))) * Cprime ≤ (C₀ * (2 * (d : ℝ))) * Cprime := by
        gcongr
      _ = Cbase * Cprime := by dsimp [Cbase]; ring_nf
  have hlocalizedBound (M : ℝ) (hM : a < M) :
      eLpNorm (fun z => β M (u₀ z)) (ENNReal.ofReal p₀) (volume.restrict Qρ) ≤
        ENNReal.ofReal (Cρ' * (2 + 1 / (d : ℝ) - p₀)⁻¹ * Cprime) *
          (eLpNorm (fun z => β M (u₀ z)) 2 (volume.restrict Qρ') +
            eLpNorm (T M) 2 (volume.restrict Qρ')) := by
    rcases hfamily M hM with ⟨hpoint, hweakβraw, hHβraw⟩
    have hHβ : GKEK.IsKineticCylinderH R hR (0, GKEK.Phase.mk 0 0)
        (fun z => β M (u₀ z)) := by
      simpa [u₀, a, L, QR] using hHβraw
    have hweakβ : GKEK.IsWeakSubsolution
        (GKEK.kineticOpenCylinder R hR (0, GKEK.Phase.mk 0 0)) A B
        (fun z => deriv (β M) (u₀ z) * S z) (fun z => β M (u₀ z)) := by
      simpa [u₀, a, L, QR] using hweakβraw
    have hHβρ' := powerGainRestrictCylinderH hρ'pos hR hρ'R
      (fun z => β M (u₀ z)) hHβ
    have hweakβρ' := powerGainRestrictWeakSubsolution hURopen hUρ'open
      hUρ'UR A B (fun z => deriv (β M) (u₀ z) * S z) (fun z => β M (u₀ z)) hweakβ
    have hrawEq : (fun z => deriv (β M) (u₀ z) * S z) =ᵐ[volume.restrict Uρ'] T M := by
      simpa [T] using (hTnormData M hM).2.2.2
    have hweakβT := powerGainWeakSubsolution_source_congr A B
      (fun z => deriv (β M) (u₀ z) * S z) (T M) (fun z => β M (u₀ z))
      hrawEq hweakβρ'
    have hpointρ' := hpoint.filter_mono
      (ae_mono (Measure.restrict_mono_set volume hQρ'Q))
    have hβnonneg : ∀ᵐ z ∂volume.restrict Qρ', 0 ≤ β M (u₀ z) := by
      filter_upwards [hpointρ'] with z hz
      simpa [u₀, a, L] using hz.1
    have hgain := (hLocR ρ hρ hρρ' (0, GKEK.Phase.mk 0 0) A B (T M)
      (fun z => β M (u₀ z)) (hcoefT M hM) hHβρ' hweakβT hβnonneg).1 p₀ hp₀le hp₀lt
    simpa [Qρ, Qρ', Cprime] using hgain
  have hgainBound (M : ℝ) (hM : a < M) :=
    powerGainUniformTruncatedEstimate (fun M z => β M (u₀ z)) T uPow a p p₀ Cρ'
      ((2 + 1 / (d : ℝ) - p₀)⁻¹) Cbase Cprime (le_of_lt hp0)
      (by dsimp [Cbase]; positivity) (le_of_lt hCprime) hcoeff
      hlocalizedBound hβnorm_bound hTnorm M hM
  let Mseq : ℕ → ℝ := fun n => (n : ℝ) + a + 1
  have hMseq_tendsto : Tendsto Mseq atTop atTop := by
    simpa [Mseq, add_assoc] using
      (tendsto_atTop_add_const_right atTop (a + 1) tendsto_natCast_atTop_atTop)
  have hMseq_admissible (n : ℕ) : a < Mseq n := by
    dsimp [Mseq]
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hpowAEρ := hpowAE.filter_mono
    (ae_mono (Measure.restrict_mono_set volume hQρQρ'))
  let K : ℝ := Cbase * (1 + p) * Cprime
  have hKpos : 0 < K := by
    dsimp [K, Cbase]
    positivity
  have hβlimitSeq : ∀ᵐ z ∂volume.restrict Qρ,
      Tendsto (fun n => β (Mseq n) (u₀ z)) atTop (𝓝 (u₀ z ^ p)) := by
    filter_upwards [hU₀geAERho] with z hz
    have h := (hlimit (u₀ z) hz).comp hMseq_tendsto
    change Tendsto ((fun M : ℝ => β M (u₀ z)) ∘ Mseq) atTop
      (𝓝 (u₀ z ^ p))
    exact h
  have hU₀nonnegRho : ∀ᵐ z ∂volume.restrict Qρ, 0 ≤ u₀ z := by
    filter_upwards [hU₀geAERho] with z hz
    have ha : 0 ≤ a := by dsimp [a]; linarith [hLnonneg, hκ]
    exact le_trans ha hz
  have hroot := powerGainFatouRoot u₀ uPow β Mseq p p₀ K hp0
    (lt_of_lt_of_le (by norm_num) hp₀le) hKpos hpowAEρ hU₀nonnegRho
    hu₀AEMρ hpowAEMρ hpowNorm
    (fun n => (hβmeasρ (Mseq n) (hMseq_admissible n)).mono_measure
      (Measure.restrict_mono_set volume hQρQρ'))
    (fun n => hgainBound (Mseq n) (hMseq_admissible n)) hβlimitSeq
  have huEqρ : (fun z => f z + L + κ) =ᵐ[volume.restrict Qρ] u₀ := by
    filter_upwards with z
    exact congrFun huEq z
  have huEqρ' : (fun z => f z + L + κ) =ᵐ[volume.restrict Qρ'] u₀ := by
    filter_upwards with z
    exact congrFun huEq z
  have hqexp : 2 * q * p = p₀ * p := by
    dsimp [q]
    ring_nf
  calc
    eLpNorm (fun z => f z + L + κ) (ENNReal.ofReal (2 * q * p))
        (volume.restrict Qρ) =
      eLpNorm u₀ (ENNReal.ofReal (p₀ * p)) (volume.restrict Qρ) := by
        rw [eLpNorm_congr_ae huEqρ]
        rw [show ENNReal.ofReal (2 * q * p) = ENNReal.ofReal (p₀ * p) by rw [hqexp]]
    _ ≤ ENNReal.ofReal (Real.rpow K (1 / p)) *
        eLpNorm u₀ (ENNReal.ofReal (2 * p)) (volume.restrict Qρ') := hroot
    _ = ENNReal.ofReal (Real.rpow K (1 / p)) *
        eLpNorm (fun z => f z + L + κ) (ENNReal.ofReal (2 * p))
          (volume.restrict Qρ') := by
        rw [eLpNorm_congr_ae huEqρ']


end GKEK.Internal.Regularity

