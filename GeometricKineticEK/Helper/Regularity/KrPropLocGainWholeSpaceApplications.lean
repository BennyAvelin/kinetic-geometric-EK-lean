/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrEqLoc
public import GeometricKineticEK.Helper.Regularity.KrEqFBounds
public import GeometricKineticEK.Helper.Regularity.KrLemTaper
public import GeometricKineticEK.Helper.Regularity.KrPropLp
public import GeometricKineticEK.Helper.Regularity.KrPropTransl

/-! # Whole-space consequences of the localized gain -/

@[expose] public section

open MeasureTheory Set
open Filter TopologicalSpace
open scoped ContDiff ENNReal Topology Laplacian

namespace GKEK.Internal.Regularity

set_option linter.style.longLine false
set_option linter.style.haveILetI false

private theorem locGainWeakGradientUnique {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U)
    {f : ℝ × GKEK.Phase d → ℝ}
    {G₁ G₂ : ℝ × GKEK.Phase d → GKEK.Pos d}
    (h₁ : GKEK.HasWeakMomentumGradientSpacetimeOn U f G₁)
    (h₂ : GKEK.HasWeakMomentumGradientSpacetimeOn U f G₂) :
    G₁ =ᵐ[volume.restrict U] G₂ := by
  have hcoord (G : ℝ × GKEK.Phase d → GKEK.Pos d)
      (hG : GKEK.HasWeakMomentumGradientSpacetimeOn U f G) (i : Fin d) :
      LocallyIntegrableOn (fun z => G z i) U volume := by
    rw [locallyIntegrableOn_iff hU.isLocallyClosed]
    intro K hKU hK
    have hmem := hG.2.2.2.1 K hK hKU
    have hfinite : volume K < (∞ : ℝ≥0∞) := hK.measure_lt_top
    letI instLocGainUniqueCoordinateFinite : IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa using hfinite⟩
    have hcoordMem : MemLp (fun z => G z i) 2 (volume.restrict K) := by
      change MemLp (fun z => EuclideanSpace.proj (𝕜 := ℝ) i (G z))
        2 (volume.restrict K)
      exact hmem.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
    exact hcoordMem.integrable (by norm_num)
  have hzero (i : Fin d) : ∀ᵐ z ∂volume, z ∈ U → G₁ z i - G₂ z i = 0 := by
    have hloc : LocallyIntegrableOn (fun z => G₁ z i - G₂ z i) U volume :=
      (hcoord G₁ h₁ i).sub (hcoord G₂ h₂ i)
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    intro ψ hψsmooth hψcompact hψsupport
    have hψzero : ∀ z, z ∉ tsupport ψ → ψ z = 0 := by
      intro z hz
      exact image_eq_zero_of_notMem_tsupport hz
    have hprod (G : ℝ × GKEK.Phase d → GKEK.Pos d)
        (hG : LocallyIntegrableOn (fun z => G z i) U volume) :
        Integrable (fun z => G z i * ψ z) volume := by
      have hlocprod : LocallyIntegrableOn (fun z => G z i * ψ z) U volume :=
        hG.mul_continuousOn hψsmooth.continuous.continuousOn hU.isLocallyClosed
      have hprodK : IntegrableOn (fun z => G z i * ψ z) (tsupport ψ) volume :=
        hlocprod.integrableOn_compact_subset hψsupport hψcompact
      have hsupp : Function.support (fun z => G z i * ψ z) ⊆ tsupport ψ := by
        intro z hz
        apply subset_tsupport ψ
        apply Function.mem_support.mpr
        intro hψz
        apply hz
        simp [hψz]
      exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hprodK
    have hprod₁ := hprod G₁ (hcoord G₁ h₁ i)
    have hprod₂ := hprod G₂ (hcoord G₂ h₂ i)
    have htest : GKEK.IsSmoothCompactTimePhaseTest ψ := ⟨hψsmooth, hψcompact⟩
    have heq₁ := h₁.2.2.2.2 ψ htest hψsupport i
    have heq₂ := h₂.2.2.2.2 ψ htest hψsupport i
    have hsetEq : (∫ z in U, G₁ z i * ψ z ∂volume) =
        ∫ z in U, G₂ z i * ψ z ∂volume := by linarith
    have hwhole₁ : (∫ z in U, G₁ z i * ψ z ∂volume) =
        ∫ z, G₁ z i * ψ z ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
      intro z hz
      simp [hψzero z (fun hs => hz (hψsupport hs))]
    have hwhole₂ : (∫ z in U, G₂ z i * ψ z ∂volume) =
        ∫ z, G₂ z i * ψ z ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
      intro z hz
      simp [hψzero z (fun hs => hz (hψsupport hs))]
    have hwholeEq : (∫ z, G₁ z i * ψ z ∂volume) =
        ∫ z, G₂ z i * ψ z ∂volume := by
      calc
        _ = ∫ z in U, G₁ z i * ψ z ∂volume := hwhole₁.symm
        _ = ∫ z in U, G₂ z i * ψ z ∂volume := hsetEq
        _ = ∫ z, G₂ z i * ψ z ∂volume := hwhole₂
    have hφInt₁ : Integrable (fun z => ψ z * G₁ z i) volume := by
      simpa [mul_comm] using hprod₁
    have hφInt₂ : Integrable (fun z => ψ z * G₂ z i) volume := by
      simpa [mul_comm] using hprod₂
    change ∫ z, ψ z * (G₁ z i - G₂ z i) ∂volume = 0
    rw [show (fun z => ψ z * (G₁ z i - G₂ z i)) =
      (fun z => ψ z * G₁ z i - ψ z * G₂ z i) by funext z; ring]
    rw [integral_sub hφInt₁ hφInt₂]
    simpa [mul_comm] using (sub_eq_zero.mpr hwholeEq)
  have hall : ∀ᵐ z ∂volume, ∀ i : Fin d, z ∈ U → G₁ z i = G₂ z i :=
    ae_all_iff.2 fun i => (hzero i).mono fun z hz hzU => sub_eq_zero.mp (hz hzU)
  have hvector : ∀ᵐ z ∂volume, z ∈ U → G₁ z = G₂ z := by
    filter_upwards [hall] with z hz hzU
    ext i
    exact hz i hzU
  exact (ae_restrict_iff' hU.measurableSet).2 hvector

private def locGainPhasePairLinear {d : ℕ}
    (A B : GKEK.Pos d →L[ℝ] GKEK.Pos d) : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm :
    GKEK.Pos d × GKEK.Pos d →L[ℝ] GKEK.Phase d).comp (A.prod B)

private theorem locGainPhasePairLinear_apply {d : ℕ}
    (A B : GKEK.Pos d →L[ℝ] GKEK.Pos d) (v : GKEK.Pos d) :
    locGainPhasePairLinear A B v = GKEK.Phase.mk (A v) (B v) := rfl

private theorem locGainPhaseMkAdd {d : ℕ} (q₁ q₂ p₁ p₂ : GKEK.Pos d) :
    GKEK.Phase.mk (q₁ + q₂) (p₁ + p₂) =
      GKEK.Phase.mk q₁ p₁ + GKEK.Phase.mk q₂ p₂ := by
  apply WithLp.ofLp_injective
  simp [GKEK.Phase.mk, WithLp.ofLp_add]

private theorem locGainPhaseMkQP {d : ℕ} (x : GKEK.Phase d) :
    GKEK.Phase.mk x.q x.p = x := by
  apply WithLp.ofLp_injective
  rfl

private def locGainPhaseIntoSpaceTime {d : ℕ}
    (A : GKEK.Pos d →L[ℝ] GKEK.Phase d) :
    GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) :=
  (0 : GKEK.Pos d →L[ℝ] ℝ).prod A

private theorem locGainFDerivAffineCompApply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : F → ℝ) (L : E →L[ℝ] F) (a : F) (x v : E)
    (hg : DifferentiableAt ℝ g (L x + a)) :
    fderiv ℝ (fun y => g (L y + a)) x v = fderiv ℝ g (L x + a) (L v) := by
  have hA : HasFDerivAt (fun y : E => L y + a) L x :=
    (L.hasFDerivAt (x := x)).add_const a
  rw [show (fun y : E => g (L y + a)) = g ∘ (fun y => L y + a) by rfl,
    fderiv_comp x hg hA.differentiableAt, hA.fderiv]
  rfl

private theorem locGainPSliceFDeriv {d : ℕ}
    (g : ℝ × GKEK.Phase d → ℝ) (t : ℝ) (q p e : GKEK.Pos d)
    (hg : DifferentiableAt ℝ g (t, GKEK.Phase.mk q p)) :
    fderiv ℝ (fun x : GKEK.Pos d => g (t, GKEK.Phase.mk q x)) p e =
      fderiv ℝ g (t, GKEK.Phase.mk q p) (0, GKEK.Phase.mk 0 e) := by
  let A : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
    locGainPhasePairLinear 0 (ContinuousLinearMap.id ℝ (GKEK.Pos d))
  let L : GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) := locGainPhaseIntoSpaceTime A
  let a : ℝ × GKEK.Phase d := (t, GKEK.Phase.mk q 0)
  have hmap (x : GKEK.Pos d) : L x + a = (t, GKEK.Phase.mk q x) := by
    apply Prod.ext
    · simp [L, locGainPhaseIntoSpaceTime, a]
    · change A x + GKEK.Phase.mk q 0 = GKEK.Phase.mk q x
      rw [locGainPhasePairLinear_apply, ← locGainPhaseMkAdd]
      simp
  have hpoint : L p + a = (t, GKEK.Phase.mk q p) := hmap p
  have hcomp := locGainFDerivAffineCompApply g L a p e
    (by simpa [hpoint] using hg)
  have hfun : (fun x : GKEK.Pos d => g (t, GKEK.Phase.mk q x)) =
      fun x => g (L x + a) := by
    funext x
    rw [hmap]
  rw [hfun, hcomp, hpoint]
  calc
    _ = fderiv ℝ g (t, GKEK.Phase.mk q p) (0, A e) := by rfl
    _ = fderiv ℝ g (t, GKEK.Phase.mk q p) (0, GKEK.Phase.mk 0 e) := by
      congr 2

private theorem locGainQSliceFDeriv {d : ℕ}
    (g : ℝ × GKEK.Phase d → ℝ) (t : ℝ) (q p e : GKEK.Pos d)
    (hg : DifferentiableAt ℝ g (t, GKEK.Phase.mk q p)) :
    fderiv ℝ (fun x : GKEK.Pos d => g (t, GKEK.Phase.mk x p)) q e =
      fderiv ℝ g (t, GKEK.Phase.mk q p) (0, GKEK.Phase.mk e 0) := by
  let A : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
    locGainPhasePairLinear (ContinuousLinearMap.id ℝ (GKEK.Pos d)) 0
  let L : GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) := locGainPhaseIntoSpaceTime A
  let a : ℝ × GKEK.Phase d := (t, GKEK.Phase.mk 0 p)
  have hmap (x : GKEK.Pos d) : L x + a = (t, GKEK.Phase.mk x p) := by
    apply Prod.ext
    · simp [L, locGainPhaseIntoSpaceTime, a]
    · change A x + GKEK.Phase.mk 0 p = GKEK.Phase.mk x p
      rw [locGainPhasePairLinear_apply, ← locGainPhaseMkAdd]
      simp
  have hpoint : L q + a = (t, GKEK.Phase.mk q p) := hmap q
  have hcomp := locGainFDerivAffineCompApply g L a q e
    (by simpa [hpoint] using hg)
  have hfun : (fun x : GKEK.Pos d => g (t, GKEK.Phase.mk x p)) =
      fun x => g (L x + a) := by
    funext x
    rw [hmap]
  rw [hfun, hcomp, hpoint]
  calc
    _ = fderiv ℝ g (t, GKEK.Phase.mk q p) (0, A e) := by rfl
    _ = fderiv ℝ g (t, GKEK.Phase.mk q p) (0, GKEK.Phase.mk e 0) := by
      congr 2

private theorem locGainTimeFDeriv {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (z : ℝ × GKEK.Phase d) :
    GKEK.dT φ z = fderiv ℝ φ z (1, GKEK.Phase.mk 0 0) := by
  let L : ℝ →L[ℝ] (ℝ × GKEK.Phase d) :=
    (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] GKEK.Phase d)
  let a : ℝ × GKEK.Phase d := (0, z.2)
  have hpoint : L z.1 + a = z := by simp [L, a]
  have hcomp := locGainFDerivAffineCompApply φ L a z.1 1
    (by simpa [hpoint] using hφ.contDiffAt.differentiableAt (by norm_num))
  have hline : (fun t : ℝ => φ (t, z.2)) = fun t => φ (L t + a) := by
    funext t
    simp [L, a]
  rw [GKEK.dT, hline]
  change deriv (fun t : ℝ => φ (L t + a)) z.1 = _
  calc
    deriv (fun t : ℝ => φ (L t + a)) z.1 =
        fderiv ℝ (fun t : ℝ => φ (L t + a)) z.1 1 :=
      (fderiv_apply_one_eq_deriv
        (f := fun t : ℝ => φ (L t + a)) (x := z.1)).symm
    _ = fderiv ℝ φ z (1, GKEK.Phase.mk 0 0) := by
      rw [hpoint] at hcomp
      have hLone : L 1 = (1, GKEK.Phase.mk 0 0) := by
        apply Prod.ext
        · simp [L]
        · change (0 : GKEK.Phase d) = GKEK.Phase.mk 0 0
          apply WithLp.ofLp_injective
          change (0 : GKEK.Pos d × GKEK.Pos d) = (0, 0)
          rfl
      rw [hLone] at hcomp
      exact hcomp

private theorem locGainGradientCoordinate {d : ℕ} (g : GKEK.Pos d → ℝ)
    (x : GKEK.Pos d) (i : Fin d) :
    gradient g x i = fderiv ℝ g x (EuclideanSpace.single i 1) := by
  calc
    gradient g x i = inner ℝ (gradient g x) (EuclideanSpace.single i 1) := by
      rw [EuclideanSpace.inner_single_right]
      simp
    _ = fderiv ℝ g x (EuclideanSpace.single i 1) := inner_gradient_left

private theorem locGainDerivativesZeroOutsideSupport {d : ℕ}
    (χ : ℝ × GKEK.Phase d → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (z : ℝ × GKEK.Phase d) (hz : z ∉ tsupport χ) :
    GKEK.gradP χ z = 0 ∧ GKEK.gradQ χ z = 0 ∧ GKEK.dT χ z = 0 := by
  have hfd : fderiv ℝ χ z = 0 := fderiv_of_notMem_tsupport ℝ hz
  have hdiff : DifferentiableAt ℝ χ z := hχ.differentiable (by norm_num) z
  have hpoint : (z.1, GKEK.Phase.mk z.2.q z.2.p) = z :=
    Prod.ext rfl (locGainPhaseMkQP z.2)
  have hp : GKEK.gradP χ z = 0 := by
    ext i
    change gradient (fun p : GKEK.Pos d => χ (z.1, GKEK.Phase.mk z.2.q p))
      z.2.p i = 0
    rw [locGainGradientCoordinate, locGainPSliceFDeriv χ z.1 z.2.q z.2.p
      (EuclideanSpace.single i 1) hdiff, hpoint, hfd]
    simp
  have hq : GKEK.gradQ χ z = 0 := by
    ext i
    change gradient (fun q : GKEK.Pos d => χ (z.1, GKEK.Phase.mk q z.2.p))
      z.2.q i = 0
    rw [locGainGradientCoordinate, locGainQSliceFDeriv χ z.1 z.2.q z.2.p
      (EuclideanSpace.single i 1) hdiff, hpoint, hfd]
    simp
  have ht : GKEK.dT χ z = 0 := by
    rw [locGainTimeFDeriv χ hχ z, hfd]
    simp
  exact ⟨hp, hq, ht⟩

private theorem locGainKineticTransportSupport {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    tsupport (GKEK.kineticTransport φ) ⊆ tsupport φ := by
  change closure (Function.support (GKEK.kineticTransport φ)) ⊆ tsupport φ
  apply closure_minimal ?_ (isClosed_tsupport φ)
  intro z hz
  by_contra hnot
  have hzero := locGainDerivativesZeroOutsideSupport φ hφ z hnot
  apply hz
  simp [GKEK.kineticTransport, hzero.2.1, hzero.2.2]

private theorem locGainLapPSupport {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (_hφ : ContDiff ℝ ∞ φ) :
    tsupport (GKEK.lapP φ) ⊆ tsupport φ := by
  change closure (Function.support (GKEK.lapP φ)) ⊆ tsupport φ
  apply closure_minimal ?_ (isClosed_tsupport φ)
  intro z hz
  by_contra hnot
  let u : GKEK.Pos d → ℝ := fun p => φ (z.1, GKEK.Phase.mk z.2.q p)
  have hphaseCont : Continuous fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p := by
    change Continuous fun p : GKEK.Pos d => WithLp.toLp 2 (z.2.q, p)
    exact (WithLp.prod_continuous_toLp 2 _ _).comp
      (continuous_const.prodMk continuous_id)
  have hmapCont : Continuous fun p : GKEK.Pos d =>
      (z.1, GKEK.Phase.mk z.2.q p) := continuous_const.prodMk hphaseCont
  have hmapAt : (z.1, GKEK.Phase.mk z.2.q z.2.p) = z :=
    Prod.ext rfl (locGainPhaseMkQP z.2)
  have hnear : ∀ᶠ p : GKEK.Pos d in 𝓝 z.2.p,
      (z.1, GKEK.Phase.mk z.2.q p) ∉ tsupport φ := by
    have hopen : IsOpen (tsupport φ)ᶜ := isOpen_compl_iff.mpr (isClosed_tsupport φ)
    have hmem : (tsupport φ)ᶜ ∈ 𝓝 z := hopen.mem_nhds hnot
    have hpre := hmapCont.continuousAt.preimage_mem_nhds hmem
    filter_upwards [hpre] with p hp
    exact hp
  have hu : u =ᶠ[𝓝 z.2.p] fun _ => (0 : ℝ) := by
    filter_upwards [hnear] with p hp
    simpa [u] using image_eq_zero_of_notMem_tsupport (f := φ) hp
  have hlap := InnerProductSpace.laplacian_congr_nhds hu
  apply hz
  change (Δ u) z.2.p = 0
  simpa [u] using hlap.eq_of_nhds

set_option maxHeartbeats 800000 in
-- The dependent target nests localization, taper, gain and translation data. A first
-- 400000-heartbeat check timed out while elaborating the whole-space gain application, so this
-- declaration uses 800000.
/-- The whole space applications step in the proof of the gain of integrability and translations in
cylinders. -/
theorem localizedWholeSpaceApplications {d : ℕ} (hd : 0 < d) (lam Λ : ℝ) : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (R : ℝ) (hR : 0 < R), ∃ C_R : ℝ, 0 < C_R ∧ (R ≤ 1 → C_R ≤ C₀) ∧ ∀ (r : ℝ) (hr : 0 < r) (hrR : r < R), ∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d) (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ), GKEK.Internal.Regularity.CoefficientClass lam Λ A B S → GKEK.IsKineticCylinderH R (lt_trans hr hrR) (0, GKEK.Phase.mk 0 0) f → GKEK.IsWeakSubsolution (GKEK.kineticOpenCylinder R (lt_trans hr hrR) (0, GKEK.Phase.mk 0 0)) A B S f → (∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder R (lt_trans hr hrR) (0, GKEK.Phase.mk 0 0)), 0 ≤ f z) → let τ₀ : ℝ := max 1 (R ^ 2); let s : ℝ := (r + R) / 2; let Qr : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder r hr (0, GKEK.Phase.mk 0 0); let QR : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder R (lt_trans hr hrR) (0, GKEK.Phase.mk 0 0); let Cprime : ℝ := (1 + (R - r)⁻¹) * (1 + (R - r)⁻¹ ^ 2 + R / ((R - r) * r ^ 2) + 1 / ((R - r) * r)) ; ∀ σ : ℝ, 0 < σ → σ < r ^ 2 / 4 → ∃ gσ : ℝ × GKEK.Phase d → ℝ, ∃ F₁σ : ℝ × GKEK.Phase d → GKEK.Pos d, ∃ F₂σ : ℝ × GKEK.Phase d → ℝ, ∃ mσ : Measure (ℝ × GKEK.Phase d), HasCompactSupport gσ ∧ HasCompactSupport F₁σ ∧ HasCompactSupport F₂σ ∧ Integrable gσ ∧ Integrable F₁σ ∧ Integrable F₂σ ∧ MemLp F₁σ 2 volume ∧ MemLp F₂σ 2 volume ∧ IsFiniteMeasure mσ ∧ IsCompact mσ.support ∧ Function.support gσ ⊆ {z | -s ^ 2 < z.1 ∧ z.1 ≤ -σ} ∧ Function.support F₁σ ⊆ {z | -s ^ 2 < z.1 ∧ z.1 ≤ -σ} ∧ Function.support F₂σ ⊆ {z | -s ^ 2 < z.1 ∧ z.1 ≤ -σ} ∧ (∀ z ∈ mσ.support, -s ^ 2 < z.1 ∧ z.1 ≤ -σ) ∧ (∀ z ∈ Function.support gσ, -τ₀ ≤ z.1 ∧ z.1 ≤ 0) ∧ (∀ z ∈ Function.support F₁σ, -τ₀ ≤ z.1 ∧ z.1 ≤ 0) ∧ (∀ z ∈ Function.support F₂σ, -τ₀ ≤ z.1 ∧ z.1 ≤ 0) ∧ (∀ z ∈ mσ.support, -τ₀ ≤ z.1 ∧ z.1 ≤ 0) ∧ (∀ᵐ z ∂volume, 0 ≤ gσ z) ∧ (∀ z ∈ Qr, z.1 ≤ -2 * σ → gσ z = f z) ∧ (∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → ∫ z, gσ z * (-GKEK.kineticTransport φ z - GKEK.lapP φ z) ∂volume = -∫ z, inner ℝ (F₁σ z) (GKEK.gradP φ z) ∂volume + ∫ z, F₂σ z * φ z ∂volume - ∫ z, φ z ∂mσ) ∧ (eLpNorm F₁σ 2 volume).toReal + (eLpNorm F₂σ 2 volume).toReal ≤ C_R * Cprime * ((eLpNorm f 2 (volume.restrict QR)).toReal + (eLpNorm S 2 (volume.restrict QR)).toReal) ∧ ∫ z, ‖F₁σ z‖ ∂volume + ∫ z, |F₂σ z| ∂volume + (mσ Set.univ).toReal ≤ C_R * R ^ (2 * d + 1) * Cprime * ((eLpNorm f 2 (volume.restrict QR)).toReal + (eLpNorm S 2 (volume.restrict QR)).toReal) ∧ (∀ p : ℝ, 2 ≤ p → p < 2 + 1 / (d : ℝ) → MemLp gσ (ENNReal.ofReal p) (volume.restrict {z | z.1 ≤ 0}) ∧ (eLpNorm gσ (ENNReal.ofReal p) (volume.restrict {z | z.1 ≤ 0})).toReal ≤ C_R * (2 + 1 / (d : ℝ) - p)⁻¹ * ((eLpNorm F₁σ 2 volume).toReal + (eLpNorm F₂σ 2 volume).toReal)) ∧ (∀ a : GKEK.Pos d, ‖a‖ ≤ 1 → ∫ z in {z | z.1 ≤ 0}, |gσ (z.1, GKEK.Phase.mk (z.2.q + a) z.2.p) - gσ z| ∂volume ≤ C_R * Real.rpow ‖a‖ (1 / 3 : ℝ) * (∫ z, ‖F₁σ z‖ ∂volume + ∫ z, |F₂σ z| ∂volume + (mσ Set.univ).toReal)) := by
  classical
  obtain ⟨Cvol, hCvol, hForcing⟩ := localizedForcingBounds (d := d)
  obtain ⟨Cforce, hCforce, hForcing⟩ := hForcing lam Λ
  obtain ⟨Ccut, hCcut, hLocal⟩ := localizationFormula (d := d) lam Λ
  obtain ⟨Ctrans, hCtrans, hTranslation⟩ :=
    wholeSpaceTranslationEstimate (d := d)
  let gainCert1 := wholeSpaceGainOfIntegrability (d := d) hd 1 (by norm_num)
  let Cgain1 : ℝ := Classical.choose gainCert1
  have hGainPair1 := Classical.choose_spec gainCert1
  have hCgain1 : 0 < Cgain1 := hGainPair1.1
  have hGain1 := hGainPair1.2
  let Kforce : ℝ := Cforce * max 1 Ccut
  let C₀ : ℝ := max Kforce (max (2 * Cvol * Kforce) (max Cgain1 Ctrans))
  have hKforce : 0 < Kforce := by positivity
  have hC₀ : 0 < C₀ := by
    dsimp [C₀]
    positivity
  have hKforce₀ : Kforce ≤ C₀ := by
    dsimp [C₀]
    exact le_max_left _ _
  have hL1₀ : 2 * Cvol * Kforce ≤ C₀ := by
    dsimp [C₀]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hGain₀ : Cgain1 ≤ C₀ := by
    dsimp [C₀]
    exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hTrans₀ : Ctrans ≤ C₀ := by
    dsimp [C₀]
    exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨C₀, hC₀, ?_⟩
  intro R hR
  let τ₀ : ℝ := max 1 (R ^ 2)
  let gainCertR :=
    wholeSpaceGainOfIntegrability (d := d) hd τ₀ (by dsimp [τ₀]; exact le_max_left _ _)
  let CgainR : ℝ := Classical.choose gainCertR
  have hGainPairR := Classical.choose_spec gainCertR
  have hCgainR : 0 < CgainR := hGainPairR.1
  have hGainR := hGainPairR.2
  let C_R : ℝ := max C₀ (if R ≤ 1 then Cgain1 else CgainR)
  have hC_R : 0 < C_R := by dsimp [C_R]; positivity
  have hKforceR : Kforce ≤ C_R := by
    dsimp [C_R]
    exact le_trans hKforce₀ (le_max_left _ _)
  have hL1R : 2 * Cvol * Kforce ≤ C_R := by
    dsimp [C_R]
    exact le_trans hL1₀ (le_max_left _ _)
  have hCgain1R : Cgain1 ≤ C_R := by
    by_cases h : R ≤ 1
    · simp [C_R, h]
    · exact le_trans hGain₀ (by simp [C_R, h])
  have hGainConst : (if R ≤ 1 then Cgain1 else CgainR) ≤ C_R := le_max_right _ _
  have hTransR : Ctrans ≤ C_R := by
    dsimp [C_R]
    exact le_trans hTrans₀ (le_max_left _ _)
  have hC_Rsmall : R ≤ 1 → C_R ≤ C₀ := by
    intro hRsmall
    simpa [C_R, hRsmall] using (max_eq_left hGain₀).le
  refine ⟨C_R, hC_R, hC_Rsmall, ?_⟩
  intro r hr hrR A B S f hcoef hH hsub hnonneg
  dsimp only
  intro σ hσ hσr
  let s : ℝ := (r + R) / 2
  let Cprime : ℝ := (1 + (R - r)⁻¹) *
    (1 + (R - r)⁻¹ ^ 2 + R / ((R - r) * r ^ 2) + 1 / ((R - r) * r))
  let Qr : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder r hr (0, GKEK.Phase.mk 0 0)
  let QR : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder R (lt_trans hr hrR) (0, GKEK.Phase.mk 0 0)
  let U : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticOpenCylinder R (lt_trans hr hrR) (0, GKEK.Phase.mk 0 0)
  have hs : 0 < s := by dsimp [s]; linarith
  have hsR : s < R := by dsimp [s]; linarith
  have hsq : s ^ 2 < R ^ 2 := by nlinarith
  have hsq3 : s ^ 3 < R ^ 3 := by nlinarith
  have hQRmeasure := centered_kinetic_cylinder_measure (d := d) R hR
  letI instLocGainQRFinite : IsFiniteMeasure (volume.restrict QR) :=
    ⟨by simpa [QR] using hQRmeasure.2⟩
  have hUopen : IsOpen U := by
    dsimp [U]
    let c : ℝ × GKEK.Phase d := 0
    have hcenter : (0, GKEK.Phase.mk (0 : GKEK.Pos d) 0) = c := by
      ext <;> simp [c, GKEK.Phase.mk]
    rw [hcenter]
    simp only [GKEK.kineticOpenCylinder]
    change IsOpen {z : ℝ × GKEK.Phase d | c.1 - R ^ 2 < z.1 ∧ z.1 < c.1 ∧
      ‖z.2.q - c.2.q - (z.1 - c.1) • c.2.p‖ < R ^ 3 ∧
      ‖z.2.p - c.2.p‖ < R}
    have hq : Continuous fun z : ℝ × GKEK.Phase d => z.2.q := by
      change Continuous fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
        (WithLp.ofLp z.2).1
      exact (WithLp.continuous_fst 2 _ _).comp continuous_snd
    have hp : Continuous fun z : ℝ × GKEK.Phase d => z.2.p := by
      change Continuous fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
        (WithLp.ofLp z.2).2
      exact (WithLp.continuous_snd 2 _ _).comp continuous_snd
    have h1 : IsOpen {z : ℝ × GKEK.Phase d | c.1 - R ^ 2 < z.1} :=
      isOpen_lt continuous_const continuous_fst
    have h2 : IsOpen {z : ℝ × GKEK.Phase d | z.1 < c.1} :=
      isOpen_lt continuous_fst continuous_const
    have hpos : Continuous fun z : ℝ × GKEK.Phase d =>
        z.2.q - c.2.q - (z.1 - c.1) • c.2.p := by
      exact (hq.sub continuous_const).sub
        ((continuous_fst.sub continuous_const).smul continuous_const)
    have hvel : Continuous fun z : ℝ × GKEK.Phase d => z.2.p - c.2.p :=
      hp.sub continuous_const
    have h3 : IsOpen {z : ℝ × GKEK.Phase d |
        ‖z.2.q - c.2.q - (z.1 - c.1) • c.2.p‖ < R ^ 3} :=
      isOpen_lt (continuous_norm.comp hpos) continuous_const
    have h4 : IsOpen {z : ℝ × GKEK.Phase d | ‖z.2.p - c.2.p‖ < R} :=
      isOpen_lt (continuous_norm.comp hvel) continuous_const
    simpa only [Set.ofPred_and] using h1.inter (h2.inter (h3.inter h4))
  have hUQR : U ⊆ QR := by
    intro z hz
    rcases hz with ⟨htlo, hthi, hq, hp⟩
    exact ⟨htlo, le_of_lt hthi, hq, hp⟩
  have hKcut := hLocal R r hR hr hrR
  rcases hKcut with ⟨χ, hχsmooth, hχcompact, hχrange, hχone, hχsupport,
    hχgrad, hχtransport, hLocalData⟩
  obtain ⟨g, m, hweak, hmregular, hmfinite, hEquation, hLocalRemainder⟩ :=
    hLocalData A B S f hcoef hH hsub hnonneg
  let m₀ : Measure {z : ℝ × GKEK.Phase d // z ∈ U} :=
    Measure.withDensity m (fun z => ENNReal.ofReal (χ z.1))
  change Measure.Regular m₀ ∧ IsFiniteMeasureOnCompacts m₀ ∧ _ at hLocalRemainder
  rcases hLocalRemainder with ⟨hm₀regular, hm₀finite, hLocalRemainder⟩
  change _ ∧ _ ∧ ∃ K : Set (ℝ × GKEK.Phase d), _ at hLocalRemainder
  rcases hLocalRemainder with ⟨hF₁support, hF₂support, hLocalRemainder⟩
  change ∃ K : Set (ℝ × GKEK.Phase d), _ at hLocalRemainder
  obtain ⟨K, hKcompact, hKmargin, hfχK, hF₁K, hF₂K, hm₀K, hLocalEq⟩ :=
    hLocalRemainder
  let fχ : ℝ × GKEK.Phase d → ℝ := fun z => if z.1 ≤ 0 then χ z * f z else 0
  let F₁ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    if z.1 < 0 then
      χ z • ((A z - ContinuousLinearMap.id ℝ (GKEK.Pos d)) (g z)) -
        f z • GKEK.gradP χ z
    else 0
  let F₂ : ℝ × GKEK.Phase d → ℝ := fun z =>
    if z.1 < 0 then
      -inner ℝ (A z (g z)) (GKEK.gradP χ z) +
        χ z * inner ℝ (B z) (g z) + χ z * S z +
          f z * GKEK.kineticTransport χ z
    else 0
  let G₀ : ℝ × GKEK.Phase d → GKEK.Pos d := Classical.choose hsub
  let F₁bd : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    if z.1 < 0 then
      χ z • ((A z - ContinuousLinearMap.id ℝ (GKEK.Pos d)) (G₀ z)) -
        f z • GKEK.gradP χ z
    else 0
  let F₂bd : ℝ × GKEK.Phase d → ℝ := fun z =>
    if z.1 < 0 then
      -inner ℝ (A z (G₀ z)) (GKEK.gradP χ z) +
        χ z * inner ℝ (B z) (G₀ z) + χ z * S z +
          f z * GKEK.kineticTransport χ z
    else 0
  have hKmarginR : K ⊆ {z : ℝ × GKEK.Phase d |
      -R ^ 2 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.q‖ < R ^ 3 ∧ ‖z.2.p‖ < R} := by
    intro z hz
    rcases hKmargin hz with ⟨ht, ht0, hq, hp⟩
    refine ⟨?_, ht0, ?_, ?_⟩
    · have htime : -R ^ 2 < -s ^ 2 := by nlinarith [hsq]
      exact lt_trans htime ht
    · exact lt_trans hq hsq3
    · exact lt_trans hp hsR
  have hgK : tsupport fχ ⊆ K := hfχK
  have hF₁K' : tsupport F₁ ⊆ K := by simpa [F₁] using hF₁K
  have hF₂K' : tsupport F₂ ⊆ K := by simpa [F₂] using hF₂K
  have hgcompact : HasCompactSupport fχ := by
    change IsCompact (tsupport fχ)
    exact hKcompact.of_isClosed_subset (isClosed_tsupport _) hgK
  have hF₁compact : HasCompactSupport F₁ := by
    change IsCompact (tsupport F₁)
    exact hKcompact.of_isClosed_subset (isClosed_tsupport _) hF₁K'
  have hF₂compact : HasCompactSupport F₂ := by
    change IsCompact (tsupport F₂)
    exact hKcompact.of_isClosed_subset (isClosed_tsupport _) hF₂K'
  have hForcingResult := hForcing Ccut hCcut R r hR hr hrR
      A B S f hcoef hH hsub hnonneg χ hχsmooth hχcompact hχrange hχone
      (by
        intro z hz
        rcases hχsupport (subset_tsupport χ hz) with ⟨ht, hq, hp⟩
        exact ⟨ht, hq, hp⟩) hχgrad hχtransport
  change Integrable F₁bd ∧ Integrable F₂bd ∧ MemLp F₁bd 2 volume ∧
    MemLp F₂bd 2 volume ∧
    ((eLpNorm F₁bd 2 volume).toReal + (eLpNorm F₂bd 2 volume).toReal ≤
      Cforce * max 1 Ccut * Cprime *
        ((eLpNorm f 2 (volume.restrict QR)).toReal +
          (eLpNorm S 2 (volume.restrict QR)).toReal) ∧
    ∫ z, ‖F₁bd z‖ ∂volume + ∫ z, |F₂bd z| ∂volume ≤
      Cvol * R ^ (2 * d + 1) *
        ((eLpNorm F₁bd 2 volume).toReal + (eLpNorm F₂bd 2 volume).toReal)) at hForcingResult
  rcases hForcingResult with
    ⟨hF₁boundInt, hF₂boundInt, hF₁boundMem, hF₂boundMem, hFboundL2, hFboundL1⟩
  have hweak₀ : GKEK.WeakSubsolutionWithGradient U A B S f G₀ :=
    Classical.choose_spec hsub
  have hGae : g =ᵐ[volume.restrict U] G₀ :=
    locGainWeakGradientUnique hUopen hweak.1 hweak₀.1
  have hF₁ae : F₁ =ᵐ[volume] U.indicator F₁bd := by
    have hinside : F₁ =ᵐ[volume.restrict U]
        F₁bd := by
      filter_upwards [hGae] with z hgz
      simp [F₁, F₁bd, hgz]
    have hcond := (ae_restrict_iff' hUopen.measurableSet).1 hinside
    filter_upwards [hcond] with z hz
    by_cases hzU : z ∈ U
    · simpa [hzU] using hz hzU
    · have hzF : F₁ z = 0 := by
        by_cases hzt : 0 ≤ z.1
        · simp [F₁, hzt]
        · by_contra hne
          have hzK : z ∈ K := hF₁K' (subset_tsupport F₁ (Function.mem_support.mpr hne))
          rcases hKmarginR hzK with ⟨_, _, hq, hp⟩
          have ht : z.1 < 0 := lt_of_not_ge hzt
          have hzU' : z ∈ U := by
            simpa [U, GKEK.kineticOpenCylinder, GKEK.Phase.mk,
              GKEK.Phase.q, GKEK.Phase.p] using
                (show -R ^ 2 < z.1 ∧ z.1 < 0 ∧ ‖z.2.q‖ < R ^ 3 ∧ ‖z.2.p‖ < R
                  from ⟨(hKmarginR hzK).1, ht, hq, hp⟩)
          exact (hzU hzU').elim
      simp [hzU, hzF]
  have hF₂ae : F₂ =ᵐ[volume] U.indicator F₂bd := by
    have hinside : F₂ =ᵐ[volume.restrict U]
        F₂bd := by
      filter_upwards [hGae] with z hgz
      simp [F₂, F₂bd, hgz]
    have hcond := (ae_restrict_iff' hUopen.measurableSet).1 hinside
    filter_upwards [hcond] with z hz
    by_cases hzU : z ∈ U
    · simpa [hzU] using hz hzU
    · have hzF : F₂ z = 0 := by
        by_cases hzt : 0 ≤ z.1
        · simp [F₂, hzt]
        · by_contra hne
          have hzK : z ∈ K := hF₂K' (subset_tsupport F₂ (Function.mem_support.mpr hne))
          rcases hKmarginR hzK with ⟨_, _, hq, hp⟩
          have ht : z.1 < 0 := lt_of_not_ge hzt
          have hzU' : z ∈ U := by
            simpa [U, GKEK.kineticOpenCylinder, GKEK.Phase.mk,
              GKEK.Phase.q, GKEK.Phase.p] using
                (show -R ^ 2 < z.1 ∧ z.1 < 0 ∧ ‖z.2.q‖ < R ^ 3 ∧ ‖z.2.p‖ < R
                  from ⟨(hKmarginR hzK).1, ht, hq, hp⟩)
          exact (hzU hzU').elim
      simp [hzU, hzF]
  have hF₁boundMem' : MemLp (U.indicator F₁bd) 2 volume := by
    exact hF₁boundMem.indicator hUopen.measurableSet.nullMeasurableSet
  have hF₂boundMem' : MemLp (U.indicator F₂bd) 2 volume := by
    exact hF₂boundMem.indicator hUopen.measurableSet.nullMeasurableSet
  have hF₁mem : MemLp F₁ 2 volume := (memLp_congr_ae hF₁ae).mpr hF₁boundMem'
  have hF₂mem : MemLp F₂ 2 volume := (memLp_congr_ae hF₂ae).mpr hF₂boundMem'
  have hF₁int : Integrable F₁ volume := by
    exact (hF₁boundInt.indicator hUopen.measurableSet).congr hF₁ae.symm
  have hF₂int : Integrable F₂ volume := by
    exact (hF₂boundInt.indicator hUopen.measurableSet).congr hF₂ae.symm
  have hF₁norm : (eLpNorm F₁ 2 volume).toReal ≤
      (eLpNorm F₁bd 2 volume).toReal := by
    have hnorm : eLpNorm F₁ 2 volume ≤
        eLpNorm F₁bd 2 volume := by
      rw [eLpNorm_congr_ae hF₁ae]
      exact eLpNorm_indicator_le _ hUopen.measurableSet.nullMeasurableSet
    exact ENNReal.toReal_mono hF₁boundMem.eLpNorm_ne_top hnorm
  have hF₂norm : (eLpNorm F₂ 2 volume).toReal ≤
      (eLpNorm F₂bd 2 volume).toReal := by
    have hnorm : eLpNorm F₂ 2 volume ≤
        eLpNorm F₂bd 2 volume := by
      rw [eLpNorm_congr_ae hF₂ae]
      exact eLpNorm_indicator_le _ hUopen.measurableSet.nullMeasurableSet
    exact ENNReal.toReal_mono hF₂boundMem.eLpNorm_ne_top hnorm
  have hF₁L1 : ∫ z, ‖F₁ z‖ ∂volume ≤ ∫ z, ‖(fun z => if z.1 < 0 then
      χ z • ((A z - ContinuousLinearMap.id ℝ (GKEK.Pos d)) (G₀ z)) -
        f z • GKEK.gradP χ z else 0) z‖ ∂volume := by
    apply integral_mono_ae hF₁int.norm hF₁boundInt.norm
    filter_upwards [hF₁ae] with z hz
    rw [hz]
    by_cases hzU : z ∈ U <;> simp [hzU]
  have hF₂L1 : ∫ z, |F₂ z| ∂volume ≤ ∫ z, |(fun z => if z.1 < 0 then
      -inner ℝ (A z (G₀ z)) (GKEK.gradP χ z) +
        χ z * inner ℝ (B z) (G₀ z) + χ z * S z +
          f z * GKEK.kineticTransport χ z else 0) z| ∂volume := by
    apply integral_mono_ae hF₂int.norm hF₂boundInt.norm
    filter_upwards [hF₂ae] with z hz
    rw [hz]
    by_cases hzU : z ∈ U <;> simp [hzU]
  have hFboundsL2 : (eLpNorm F₁ 2 volume).toReal +
      (eLpNorm F₂ 2 volume).toReal ≤ Kforce * Cprime *
        ((eLpNorm f 2 (volume.restrict QR)).toReal +
          (eLpNorm S 2 (volume.restrict QR)).toReal) := by
    have hsum := hFboundL2
    have hforce : Cforce * max 1 Ccut = Kforce := rfl
    dsimp [Cprime] at hsum ⊢
    rw [hforce] at hsum
    exact le_trans (add_le_add hF₁norm hF₂norm) hsum
  have hFboundsL1 : ∫ z, ‖F₁ z‖ ∂volume + ∫ z, |F₂ z| ∂volume ≤
      Cvol * R ^ (2 * d + 1) *
        ((eLpNorm F₁bd 2 volume).toReal + (eLpNorm F₂bd 2 volume).toReal) := by
    calc
      _ ≤ ∫ z, ‖(fun z => if z.1 < 0 then
          χ z • ((A z - ContinuousLinearMap.id ℝ (GKEK.Pos d)) (G₀ z)) -
            f z • GKEK.gradP χ z else 0) z‖ ∂volume +
          ∫ z, |(fun z => if z.1 < 0 then
            -inner ℝ (A z (G₀ z)) (GKEK.gradP χ z) +
              χ z * inner ℝ (B z) (G₀ z) + χ z * S z +
                f z * GKEK.kineticTransport χ z else 0) z| ∂volume :=
        add_le_add hF₁L1 hF₂L1
      _ ≤ Cvol * R ^ (2 * d + 1) *
          ((eLpNorm F₁bd 2 volume).toReal +
            (eLpNorm F₂bd 2 volume).toReal) := hFboundL1
  let η : ℝ → ℝ := fun t => 1 - Real.smoothTransition ((t + 2 * σ) / σ)
  have hηsmooth : ContDiff ℝ ∞ η := by
    dsimp [η]
    exact contDiff_const.sub <| Real.smoothTransition.contDiff.comp <| by fun_prop
  have hηmono : Antitone η := by
    intro x y hxy
    have harg : (x + 2 * σ) / σ ≤ (y + 2 * σ) / σ :=
      div_le_div_of_nonneg_right (by linarith) hσ.le
    have htrans := Real.smoothTransition.monotone harg
    dsimp [η]
    linarith
  have hηrange : ∀ t, 0 ≤ η t ∧ η t ≤ 1 := by
    intro t
    dsimp [η]
    constructor <;> linarith [Real.smoothTransition.nonneg ((t + 2 * σ) / σ),
      Real.smoothTransition.le_one ((t + 2 * σ) / σ)]
  have hηone : ∀ t, t ≤ -2 * σ → η t = 1 := by
    intro t ht
    dsimp [η]
    rw [Real.smoothTransition.zero_of_nonpos]
    · norm_num
    · exact (div_nonpos_of_nonpos_of_nonneg (by linarith) hσ.le)
  have hηzero : ∀ t, -σ ≤ t → η t = 0 := by
    intro t ht
    dsimp [η]
    rw [Real.smoothTransition.one_of_one_le]
    · norm_num
    · apply (le_div_iff₀ hσ).2
      linarith
  have hσR : σ < R ^ 2 / 4 := by
    have hr2R2 : r ^ 2 < R ^ 2 := by nlinarith
    linarith
  let Gsupport : ∀ z ∈ Function.support fχ, -R ^ 2 ≤ z.1 ∧ z.1 ≤ 0 := by
    intro z hz
    have hzK : z ∈ K := hgK (subset_tsupport fχ hz)
    rcases hKmarginR hzK with ⟨ht, ht0, _, _⟩
    exact ⟨le_of_lt ht, ht0⟩
  let F₁support : ∀ z ∈ Function.support F₁, -R ^ 2 ≤ z.1 ∧ z.1 ≤ 0 := by
    intro z hz
    have hzK : z ∈ K := hF₁K' (subset_tsupport F₁ hz)
    rcases hKmarginR hzK with ⟨ht, ht0, _, _⟩
    exact ⟨le_of_lt ht, ht0⟩
  let F₂support : ∀ z ∈ Function.support F₂, -R ^ 2 ≤ z.1 ∧ z.1 ≤ 0 := by
    intro z hz
    have hzK : z ∈ K := hF₂K' (subset_tsupport F₂ hz)
    rcases hKmarginR hzK with ⟨ht, ht0, _, _⟩
    exact ⟨le_of_lt ht, ht0⟩
  have hgNonneg : ∀ᵐ z ∂volume.restrict QR, 0 ≤ fχ z := by
    filter_upwards [hnonneg] with z hz
    by_cases hzt : z.1 ≤ 0
    · simp only [fχ, ite_eq_left hzt]
      exact mul_nonneg (hχrange z).1 hz
    · simp only [fχ, ite_eq_right hzt]
      norm_num
  have hgInt : IntegrableOn fχ U volume := by
    rcases hH with ⟨G_H, hfmem, _, _⟩
    have hfIntQR : Integrable f (volume.restrict QR) :=
      hfmem.integrable (by norm_num)
    have hKQR : K ⊆ QR := by
      intro z hz
      simpa [QR, GKEK.kineticCylinder, GKEK.Phase.mk,
        GKEK.Phase.q, GKEK.Phase.p] using hKmarginR hz
    have hfIntQRon : IntegrableOn f QR volume := hfIntQR
    have hfIntK : IntegrableOn f K volume := hfIntQRon.mono_set hKQR
    have hχmeas : AEStronglyMeasurable χ (volume.restrict K) :=
      hχsmooth.continuous.aestronglyMeasurable
    have hχbound : ∀ᵐ z ∂volume.restrict K, ‖χ z‖ ≤ 1 := by
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_nonneg (hχrange z).1]
      exact (hχrange z).2
    have hprodIntK : Integrable (fun z => χ z * f z) (volume.restrict K) := by
      simpa only [mul_comm] using hfIntK.mul_bdd hχmeas hχbound
    have hχfAE : fχ =ᵐ[volume.restrict K] (fun z => χ z * f z) := by
      apply (ae_restrict_iff' hKcompact.measurableSet).2
      filter_upwards with z hz
      rcases hKmarginR hz with ⟨_, hzt, _, _⟩
      simp [fχ, hzt]
    have hfχIntK : Integrable fχ (volume.restrict K) :=
      hprodIntK.congr hχfAE.symm
    have hfχsupport : Function.support fχ ⊆ K := by
      intro z hz
      exact hgK (subset_tsupport fχ hz)
    have hfχInt : Integrable fχ volume :=
      (integrableOn_iff_integrable_of_support_subset hfχsupport).mp hfχIntK
    exact hfχInt.integrableOn
  have hgTime : ∀ z ∈ Function.support fχ, -R ^ 2 ≤ z.1 ∧ z.1 ≤ 0 := Gsupport
  have hF₁Time : ∀ z ∈ Function.support F₁, -R ^ 2 ≤ z.1 ∧ z.1 ≤ 0 := F₁support
  have hF₂Time : ∀ z ∈ Function.support F₂, -R ^ 2 ≤ z.1 ∧ z.1 ≤ 0 := F₂support
  have hEqTaper : ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ →
      tsupport φ ⊆ U ∩ {z | z.1 < 0} →
      ∫ z in U, fχ z * (-GKEK.kineticTransport φ z - GKEK.lapP φ z) ∂volume =
        -∫ z in U, inner ℝ (F₁ z) (GKEK.gradP φ z) ∂volume +
          ∫ z in U, F₂ z * φ z ∂volume -
            ∫ z : {z : ℝ × GKEK.Phase d // z ∈ U}, φ z.1 ∂m₀ := by
    intro φ hφ hφsupport
    have htransportSupport := locGainKineticTransportSupport φ hφ.1
    have hlapSupport := locGainLapPSupport φ hφ.1
    have hgradZero (z : ℝ × GKEK.Phase d) (hz : z ∉ tsupport φ) :
        GKEK.gradP φ z = 0 := (locGainDerivativesZeroOutsideSupport φ hφ.1 z hz).1
    have htransZero (z : ℝ × GKEK.Phase d) (hz : z ∉ tsupport φ) :
        GKEK.kineticTransport φ z = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hzT
      exact hz (htransportSupport hzT)
    have hlapZero (z : ℝ × GKEK.Phase d) (hz : z ∉ tsupport φ) :
        GKEK.lapP φ z = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hzL
      exact hz (hlapSupport hzL)
    have hφZero (z : ℝ × GKEK.Phase d) (hz : z ∉ tsupport φ) : φ z = 0 :=
      image_eq_zero_of_notMem_tsupport hz
    have hleft : ∫ z in U, fχ z *
        (-GKEK.kineticTransport φ z - GKEK.lapP φ z) ∂volume =
        ∫ z, fχ z * (-GKEK.kineticTransport φ z - GKEK.lapP φ z) ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
      intro z hz
      have hzφ : z ∉ tsupport φ := fun h => hz (hφsupport h |>.1)
      simp [htransZero z hzφ, hlapZero z hzφ]
    have hflux : ∫ z in U, inner ℝ (F₁ z) (GKEK.gradP φ z) ∂volume =
        ∫ z, inner ℝ (F₁ z) (GKEK.gradP φ z) ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
      intro z hz
      have hzφ : z ∉ tsupport φ := fun h => hz (hφsupport h |>.1)
      simp [hgradZero z hzφ]
    have hsource : ∫ z in U, F₂ z * φ z ∂volume =
        ∫ z, F₂ z * φ z ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
      intro z hz
      have hzφ : z ∉ tsupport φ := fun h => hz (hφsupport h |>.1)
      simp [hφZero z hzφ]
    have hglobal := hLocalEq φ hφ hφsupport
    calc
      _ = ∫ z, fχ z * (-GKEK.kineticTransport φ z - GKEK.lapP φ z) ∂volume := hleft
      _ = -∫ z, inner ℝ (F₁ z) (GKEK.gradP φ z) ∂volume +
            ∫ z, F₂ z * φ z ∂volume -
              ∫ z : {z : ℝ × GKEK.Phase d // z ∈ U}, φ z.1 ∂m₀ := hglobal
      _ = -∫ z in U, inner ℝ (F₁ z) (GKEK.gradP φ z) ∂volume +
            ∫ z in U, F₂ z * φ z ∂volume -
              ∫ z : {z : ℝ × GKEK.Phase d // z ∈ U}, φ z.1 ∂m₀ := by
        rw [← hflux, ← hsource]
  let η : ℝ → ℝ := fun t => 1 - Real.smoothTransition ((t + 2 * σ) / σ)
  let gσ : ℝ × GKEK.Phase d → ℝ := fun z => if z ∈ U then η z.1 * fχ z else 0
  let F₁σ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    if z ∈ U then η z.1 • F₁ z else 0
  let F₂σ : ℝ × GKEK.Phase d → ℝ := fun z =>
    if z ∈ U then η z.1 * F₂ z else 0
  let mσ : Measure (ℝ × GKEK.Phase d) :=
    Measure.withDensity (Measure.map Subtype.val m₀) (fun z => ENNReal.ofReal (η z.1)) +
      Measure.withDensity volume (fun z => ENNReal.ofReal
        (-deriv η z.1 * (if z ∈ U then fχ z else 0)))
  have hηsmooth : ContDiff ℝ ∞ η := by
    dsimp [η]
    exact contDiff_const.sub <| Real.smoothTransition.contDiff.comp <| by fun_prop
  have hηmono : Antitone η := by
    intro x y hxy
    have harg : (x + 2 * σ) / σ ≤ (y + 2 * σ) / σ :=
      div_le_div_of_nonneg_right (by linarith) hσ.le
    have htrans := Real.smoothTransition.monotone harg
    dsimp [η]
    linarith
  have hηrange : ∀ t, 0 ≤ η t ∧ η t ≤ 1 := by
    intro t
    dsimp [η]
    constructor <;> linarith [Real.smoothTransition.nonneg ((t + 2 * σ) / σ),
      Real.smoothTransition.le_one ((t + 2 * σ) / σ)]
  have hηone : ∀ t, t ≤ -2 * σ → η t = 1 := by
    intro t ht
    dsimp [η]
    rw [Real.smoothTransition.zero_of_nonpos]
    · norm_num
    · exact (div_nonpos_of_nonpos_of_nonneg (by linarith) hσ.le)
  have hηzero : ∀ t, -σ ≤ t → η t = 0 := by
    intro t ht
    dsimp [η]
    rw [Real.smoothTransition.one_of_one_le]
    · norm_num
    · apply (le_div_iff₀ hσ).2
      linarith
  have hσR : σ < R ^ 2 / 4 := by
    have hr2R2 : r ^ 2 < R ^ 2 := by nlinarith
    linarith
  have hTaper := terminalTaperLemma (d := d) R hR fχ F₁ F₂ m₀
    hgInt hF₁int.integrableOn hF₂int.integrableOn
    hgcompact hF₁compact hF₂compact hm₀regular hm₀finite hgNonneg
    hgTime hF₁Time hF₂Time K hKcompact hKmarginR hgK hF₁K' hF₂K' hm₀K
    hEqTaper σ hσ hσR η hηsmooth hηmono hηrange hηone hηzero
  obtain ⟨hKσcompact, hKσU, hgσKσ, hF₁σKσ, hF₂σKσ, hmσKσ,
    hgσint, hF₁σint, hF₂σint, hgσcompact, hF₁σcompact, hF₂σcompact,
    hgσtime, hF₁σtime, hF₂σtime, hmσtime, hmσfinite, hmσsupportCompact,
    hmass, hmassBound, hTestTaper⟩ := hTaper
  letI instLocGainTaperMeasureFinite : IsFiniteMeasure mσ := hmσfinite
  letI instLocGainTaperHolderFact : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hηmem : MemLp (fun z : ℝ × GKEK.Phase d => η z.1) ⊤ volume := by
    apply memLp_top_of_bound (hηsmooth.continuous.comp continuous_fst).aestronglyMeasurable 1
    filter_upwards with z
    change ‖η z.1‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (hηrange z.1).1]
    exact hηrange z.1 |>.2
  have hF₁σmem : MemLp F₁σ 2 volume := by
    have hmul : MemLp (fun z : ℝ × GKEK.Phase d => η z.1 • F₁ z) 2 volume :=
      MemLp.smul hηmem hF₁mem
    have hindicator := hmul.indicator hUopen.measurableSet.nullMeasurableSet
    have hEq : F₁σ = U.indicator (fun z => η z.1 • F₁ z) := by
      funext z
      by_cases hz : z ∈ U <;> simp [F₁σ, Set.indicator, hz]
    rw [hEq]
    exact hindicator
  have hF₂σmem : MemLp F₂σ 2 volume := by
    have hmul : MemLp (fun z : ℝ × GKEK.Phase d => η z.1 * F₂ z) 2 volume :=
      MemLp.mul hηmem hF₂mem
    have hindicator := hmul.indicator hUopen.measurableSet.nullMeasurableSet
    have hEq : F₂σ = U.indicator (fun z => η z.1 * F₂ z) := by
      funext z
      by_cases hz : z ∈ U <;> simp [F₂σ, Set.indicator, hz]
    rw [hEq]
    exact hindicator
  have hF₁σnorm : (eLpNorm F₁σ 2 volume).toReal ≤
      (eLpNorm F₁ 2 volume).toReal := by
    have hnorm : eLpNorm F₁σ 2 volume ≤ eLpNorm F₁ 2 volume := by
      apply eLpNorm_mono_ae hF₁σmem.aestronglyMeasurable
      filter_upwards with z
      by_cases hz : z ∈ U
      · have hpt : ‖η z.1 • F₁ z‖ ≤ ‖F₁ z‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hηrange z.1).1]
          calc
            η z.1 * ‖F₁ z‖ ≤ 1 * ‖F₁ z‖ :=
              mul_le_mul_of_nonneg_right (hηrange z.1).2 (norm_nonneg _)
            _ = ‖F₁ z‖ := one_mul _
        simpa [F₁σ, hz] using hpt
      · simp [F₁σ, hz]
    exact ENNReal.toReal_mono hF₁mem.eLpNorm_ne_top hnorm
  have hF₂σnorm : (eLpNorm F₂σ 2 volume).toReal ≤
      (eLpNorm F₂ 2 volume).toReal := by
    have hnorm : eLpNorm F₂σ 2 volume ≤ eLpNorm F₂ 2 volume := by
      apply eLpNorm_mono_ae hF₂σmem.aestronglyMeasurable
      filter_upwards with z
      by_cases hz : z ∈ U
      · have hpt : |η z.1 * F₂ z| ≤ |F₂ z| := by
          rw [abs_mul, abs_of_nonneg (hηrange z.1).1]
          calc
            η z.1 * |F₂ z| ≤ 1 * |F₂ z| :=
              mul_le_mul_of_nonneg_right (hηrange z.1).2 (abs_nonneg _)
            _ = |F₂ z| := one_mul _
        simpa [F₂σ, U, hz, Real.norm_eq_abs] using hpt
      · simp [F₂σ, hz, Real.norm_eq_abs]
    exact ENNReal.toReal_mono hF₂mem.eLpNorm_ne_top hnorm
  have hF₁σL1 : ∫ z, ‖F₁σ z‖ ∂volume ≤ ∫ z, ‖F₁ z‖ ∂volume := by
    apply integral_mono_ae hF₁σint.norm hF₁int.norm
    filter_upwards with z
    by_cases hz : z ∈ U
    · have hpt : ‖η z.1 • F₁ z‖ ≤ ‖F₁ z‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hηrange z.1).1]
        calc
          η z.1 * ‖F₁ z‖ ≤ 1 * ‖F₁ z‖ :=
            mul_le_mul_of_nonneg_right (hηrange z.1).2 (norm_nonneg _)
          _ = ‖F₁ z‖ := one_mul _
      simpa [F₁σ, U, hz] using hpt
    · simp [U, hz]
  have hF₂σL1 : ∫ z, |F₂σ z| ∂volume ≤ ∫ z, |F₂ z| ∂volume := by
    apply integral_mono_ae hF₂σint.norm hF₂int.norm
    filter_upwards with z
    by_cases hz : z ∈ U
    · have hpt : |η z.1 * F₂ z| ≤ |F₂ z| := by
        rw [abs_mul, abs_of_nonneg (hηrange z.1).1]
        calc
          η z.1 * |F₂ z| ≤ 1 * |F₂ z| :=
            mul_le_mul_of_nonneg_right (hηrange z.1).2 (abs_nonneg _)
          _ = |F₂ z| := one_mul _
      simpa [F₂σ, U, hz] using hpt
    · simp [U, hz]
  have hmassGlobal : (mσ Set.univ).toReal ≤ ∫ z, |F₂ z| ∂volume := by
    calc
      (mσ Set.univ).toReal = ∫ z in U, η z.1 * F₂ z ∂volume := by
        simpa [mσ] using hmass
      _ ≤ ∫ z in U, |F₂ z| ∂volume := hmassBound
      _ = ∫ z, U.indicator (fun z => |F₂ z|) z ∂volume := by
        rw [← integral_indicator hUopen.measurableSet]
      _ ≤ ∫ z, |F₂ z| ∂volume := by
        apply integral_mono (hF₂int.norm.indicator hUopen.measurableSet) hF₂int.norm
        intro z
        by_cases hz : z ∈ U <;> simp [Set.indicator, hz]
  have hFσL2 : (eLpNorm F₁σ 2 volume).toReal +
      (eLpNorm F₂σ 2 volume).toReal ≤
        C_R * Cprime * ((eLpNorm f 2 (volume.restrict QR)).toReal +
          (eLpNorm S 2 (volume.restrict QR)).toReal) := by
    calc
      _ ≤ (eLpNorm F₁ 2 volume).toReal + (eLpNorm F₂ 2 volume).toReal :=
        add_le_add hF₁σnorm hF₂σnorm
      _ ≤ Kforce * Cprime *
          ((eLpNorm f 2 (volume.restrict QR)).toReal +
            (eLpNorm S 2 (volume.restrict QR)).toReal) := hFboundsL2
      _ ≤ C_R * Cprime *
          ((eLpNorm f 2 (volume.restrict QR)).toReal +
            (eLpNorm S 2 (volume.restrict QR)).toReal) := by
        have hprime : 0 ≤ Cprime := by positivity
        have hdata : 0 ≤ (eLpNorm f 2 (volume.restrict QR)).toReal +
            (eLpNorm S 2 (volume.restrict QR)).toReal := by positivity
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hKforceR hprime) hdata
  have hFσL1 : (∫ z, ‖F₁σ z‖ ∂volume + ∫ z, |F₂σ z| ∂volume) +
      (mσ Set.univ).toReal ≤ C_R * R ^ (2 * d + 1) * Cprime *
        ((eLpNorm f 2 (volume.restrict QR)).toReal +
          (eLpNorm S 2 (volume.restrict QR)).toReal) := by
    have hL1base : ∫ z, ‖F₁ z‖ ∂volume + ∫ z, |F₂ z| ∂volume ≤
        Cvol * R ^ (2 * d + 1) *
          ((eLpNorm F₁bd 2 volume).toReal + (eLpNorm F₂bd 2 volume).toReal) :=
      hFboundsL1
    have hFboundL2' : (eLpNorm F₁bd 2 volume).toReal +
        (eLpNorm F₂bd 2 volume).toReal ≤ Kforce * Cprime *
          ((eLpNorm f 2 (volume.restrict QR)).toReal +
            (eLpNorm S 2 (volume.restrict QR)).toReal) := by
      have hforce : Cforce * max 1 Ccut = Kforce := rfl
      rw [hforce] at hFboundL2
      exact hFboundL2
    have hCvolPos : 0 ≤ Cvol := le_of_lt hCvol
    have hRpow : 0 ≤ R ^ (2 * d + 1) := by positivity
    have hprime : 0 ≤ Cprime := by positivity
    have hdata : 0 ≤ (eLpNorm f 2 (volume.restrict QR)).toReal +
        (eLpNorm S 2 (volume.restrict QR)).toReal := by positivity
    have hF₁L1nonneg : 0 ≤ ∫ z, ‖F₁ z‖ ∂volume :=
      integral_nonneg fun _ => norm_nonneg _
    calc
      _ ≤ (∫ z, ‖F₁ z‖ ∂volume + ∫ z, |F₂ z| ∂volume) +
          ∫ z, |F₂ z| ∂volume := by
        exact add_le_add (add_le_add hF₁σL1 hF₂σL1) hmassGlobal
      _ ≤ 2 * (∫ z, ‖F₁ z‖ ∂volume + ∫ z, |F₂ z| ∂volume) := by
        linarith [hF₁L1nonneg]
      _ ≤ 2 * (Cvol * R ^ (2 * d + 1) *
          ((eLpNorm F₁bd 2 volume).toReal +
            (eLpNorm F₂bd 2 volume).toReal)) := by
        exact mul_le_mul_of_nonneg_left hL1base (by norm_num)
      _ ≤ 2 * (Cvol * R ^ (2 * d + 1) *
          (Kforce * Cprime *
            ((eLpNorm f 2 (volume.restrict QR)).toReal +
              (eLpNorm S 2 (volume.restrict QR)).toReal))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hFboundL2' (mul_nonneg hCvolPos hRpow))
          (by norm_num)
      _ ≤ C_R * R ^ (2 * d + 1) * Cprime *
          ((eLpNorm f 2 (volume.restrict QR)).toReal +
            (eLpNorm S 2 (volume.restrict QR)).toReal) := by
        have hcoeff : 2 * Cvol * Kforce ≤ C_R := hL1R
        calc
          _ = (2 * Cvol * Kforce) * R ^ (2 * d + 1) * Cprime *
              ((eLpNorm f 2 (volume.restrict QR)).toReal +
                (eLpNorm S 2 (volume.restrict QR)).toReal) := by ring
          _ ≤ C_R * R ^ (2 * d + 1) * Cprime *
              ((eLpNorm f 2 (volume.restrict QR)).toReal +
                (eLpNorm S 2 (volume.restrict QR)).toReal) := by
            gcongr
  have hKσmargin : ∀ z ∈ K ∩ {z : ℝ × GKEK.Phase d | z.1 ≤ -σ},
      -s ^ 2 < z.1 ∧ z.1 ≤ -σ := by
    intro z hz
    exact ⟨(hKmargin hz.1).1, hz.2⟩
  have hτ₀gtR : s ^ 2 < τ₀ := by
    dsimp [τ₀]
    exact lt_of_lt_of_le hsq (le_max_right _ _)
  have hTaperSupportTime : ∀ z ∈ K ∩ {z : ℝ × GKEK.Phase d | z.1 ≤ -σ},
      -τ₀ < z.1 ∧ z.1 ≤ 0 := by
    intro z hz
    rcases hKσmargin z hz with ⟨htlo, hthi⟩
    have htneg : -σ < 0 := neg_lt_zero.mpr hσ
    have hstrict : -τ₀ < -s ^ 2 := by linarith [hτ₀gtR]
    exact ⟨lt_trans hstrict htlo, le_trans hthi (le_of_lt htneg)⟩
  have hgσNonneg : ∀ᵐ z ∂volume, 0 ≤ gσ z := by
    have hUQRmeasure : volume.restrict U ≤ volume.restrict QR :=
      Measure.restrict_mono hUQR le_rfl
    have hnonnegU := MeasureTheory.ae_mono hUQRmeasure hgNonneg
    have hglobal := (ae_restrict_iff' hUopen.measurableSet).1 hnonnegU
    filter_upwards [hglobal] with z hz
    by_cases hzU : z ∈ U
    · simp only [gσ, ite_eq_left hzU]
      exact mul_nonneg (hηrange z.1).1 (hz hzU)
    · simp only [gσ, ite_eq_right hzU]
      norm_num
  have hgσeq : ∀ z ∈ Qr, z.1 ≤ -2 * σ → gσ z = f z := by
    intro z hzQ hzt
    have hzshape : -r ^ 2 < z.1 ∧ z.1 ≤ 0 ∧
        ‖z.2.q‖ < r ^ 3 ∧ ‖z.2.p‖ < r := by
      simpa [Qr, GKEK.kineticCylinder, GKEK.Phase.mk,
        GKEK.Phase.q, GKEK.Phase.p] using hzQ
    have hneg : -2 * σ < 0 := by linarith only [hσ]
    have hzU : z ∈ U := by
      have htime : -R ^ 2 < z.1 := by
        have hr2R2 : r ^ 2 < R ^ 2 :=
          pow_lt_pow_left₀ hrR (by positivity) (by norm_num)
        exact lt_trans (by linarith only [hr2R2]) hzshape.1
      have hr3R3 : r ^ 3 < R ^ 3 :=
        pow_lt_pow_left₀ hrR (by positivity) (by norm_num)
      have hq : ‖z.2.q‖ < R ^ 3 := lt_trans hzshape.2.2.1 hr3R3
      have hp : ‖z.2.p‖ < R := lt_trans hzshape.2.2.2 hrR
      simpa [U, GKEK.kineticOpenCylinder, GKEK.Phase.mk,
        GKEK.Phase.q, GKEK.Phase.p] using
          (show -R ^ 2 < z.1 ∧ z.1 < 0 ∧
            ‖z.2.q‖ < R ^ 3 ∧ ‖z.2.p‖ < R from
            ⟨htime, lt_of_le_of_lt hzt hneg, hq, hp⟩)
    have hχz : χ z = 1 := hχone z hzQ
    change (if z ∈ U then η z.1 * fχ z else 0) = f z
    have hzt0 : z.1 < 0 := lt_of_le_of_lt hzt hneg
    simp [hzU, hηone z.1 hzt, fχ, le_of_lt hzt0, hχz]
  have hEquation : ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ →
      ∫ z, gσ z * (-GKEK.kineticTransport φ z - GKEK.lapP φ z) ∂volume =
        -∫ z, inner ℝ (F₁σ z) (GKEK.gradP φ z) ∂volume +
          ∫ z, F₂σ z * φ z ∂volume - ∫ z, φ z ∂mσ := by
    intro φ hφ
    exact (hTestTaper φ hφ).2.2.2.2
  let CgainActive : ℝ := if R ≤ 1 then Cgain1 else CgainR
  have hCgainActive : CgainActive ≤ C_R := by
    simpa [CgainActive] using hGainConst
  have hτ₀small : R ≤ 1 → τ₀ = 1 := by
    intro hRsmall
    have hR2 : R ^ 2 ≤ 1 := by nlinarith only [hR, hRsmall]
    dsimp [τ₀]
    exact max_eq_left hR2
  have hGainENN : ∀ p : ℝ, 2 ≤ p → p < 2 + 1 / (d : ℝ) →
      eLpNorm gσ (ENNReal.ofReal p) (volume.restrict {z : ℝ × GKEK.Phase d | z.1 ≤ 0}) ≤
        ENNReal.ofReal (CgainActive * (2 + 1 / (d : ℝ) - p)⁻¹) *
          (eLpNorm F₁σ 2 volume + eLpNorm F₂σ 2 volume) := by
    intro p hp hpUpper
    by_cases hRsmall : R ≤ 1
    · have h := hGain1 gσ F₁σ F₂σ mσ hgσint hF₁σint hF₂σint
        hF₁σmem hF₂σmem hgσcompact hF₁σcompact hF₂σcompact
        hmσsupportCompact
        (by
          intro z hz
          simpa [hτ₀small hRsmall] using
            hTaperSupportTime z (hF₁σKσ (subset_tsupport F₁σ hz)))
        (by
          intro z hz
          simpa [hτ₀small hRsmall] using
            hTaperSupportTime z (hF₂σKσ (subset_tsupport F₂σ hz)))
        (by
          intro z hz
          simpa [hτ₀small hRsmall] using hTaperSupportTime z (hmσKσ hz))
        hgσNonneg hEquation p hp hpUpper
      simpa [CgainActive, Cgain1, hRsmall] using h
    · have h := hGainR gσ F₁σ F₂σ mσ hgσint hF₁σint hF₂σint
        hF₁σmem hF₂σmem hgσcompact hF₁σcompact hF₂σcompact
        hmσsupportCompact
        (by
          intro z hz
          exact hTaperSupportTime z (hF₁σKσ (subset_tsupport F₁σ hz)))
        (by
          intro z hz
          exact hTaperSupportTime z (hF₂σKσ (subset_tsupport F₂σ hz)))
        (by intro z hz; exact hTaperSupportTime z (hmσKσ hz))
        hgσNonneg hEquation p hp hpUpper
      simpa [CgainActive, CgainR, hRsmall] using h
  have hGainReal : ∀ p : ℝ, 2 ≤ p → p < 2 + 1 / (d : ℝ) →
      MemLp gσ (ENNReal.ofReal p) (volume.restrict {z : ℝ × GKEK.Phase d | z.1 ≤ 0}) ∧
      (eLpNorm gσ (ENNReal.ofReal p)
        (volume.restrict {z : ℝ × GKEK.Phase d | z.1 ≤ 0})).toReal ≤
          C_R * (2 + 1 / (d : ℝ) - p)⁻¹ *
            ((eLpNorm F₁σ 2 volume).toReal + (eLpNorm F₂σ 2 volume).toReal) := by
    intro p hp hpUpper
    let D : ℝ := 2 + 1 / (d : ℝ) - p
    have hD : 0 < D := by dsimp [D]; linarith
    have hgain := hGainENN p hp hpUpper
    have hsumTop : eLpNorm F₁σ 2 volume + eLpNorm F₂σ 2 volume < ⊤ :=
      ENNReal.add_lt_top.mpr ⟨hF₁σmem.eLpNorm_lt_top, hF₂σmem.eLpNorm_lt_top⟩
    have hcoefNonneg : 0 ≤ CgainActive * D⁻¹ :=
      mul_nonneg (le_of_lt (by
        by_cases hRsmall : R ≤ 1
        · simpa [CgainActive, Cgain1, hRsmall] using hCgain1
        · simpa [CgainActive, CgainR, hRsmall] using hCgainR)) (inv_nonneg.mpr hD.le)
    have hRHSfinite : ENNReal.ofReal (CgainActive * D⁻¹) *
        (eLpNorm F₁σ 2 volume + eLpNorm F₂σ 2 volume) < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsumTop
    have hmem : MemLp gσ (ENNReal.ofReal p)
        (volume.restrict {z : ℝ × GKEK.Phase d | z.1 ≤ 0}) := by
      rw [memLp_iff]
      exact hgain.trans_lt hRHSfinite
    refine ⟨hmem, ?_⟩
    have hreal := ENNReal.toReal_mono (ne_of_lt hRHSfinite) hgain
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcoefNonneg,
      ENNReal.toReal_add hF₁σmem.eLpNorm_ne_top hF₂σmem.eLpNorm_ne_top] at hreal
    have hfactor : 0 ≤ D⁻¹ := inv_nonneg.mpr hD.le
    have hsumReal : 0 ≤ (eLpNorm F₁σ 2 volume).toReal +
        (eLpNorm F₂σ 2 volume).toReal := by positivity
    calc
      _ ≤ CgainActive * D⁻¹ *
          ((eLpNorm F₁σ 2 volume).toReal +
            (eLpNorm F₂σ 2 volume).toReal) := hreal
      _ ≤ C_R * D⁻¹ *
          ((eLpNorm F₁σ 2 volume).toReal +
            (eLpNorm F₂σ 2 volume).toReal) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCgainActive hfactor) hsumReal
      _ = C_R * (2 + 1 / (d : ℝ) - p)⁻¹ *
          ((eLpNorm F₁σ 2 volume).toReal +
            (eLpNorm F₂σ 2 volume).toReal) := by simp [D]
  have hF₁σL1eq : ∫ z, ‖F₁σ z‖ ∂volume =
      (eLpNorm F₁σ 1 volume).toReal := by
    rw [integral_norm_eq_lintegral_eNorm hF₁σint.aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm hF₁σint.aestronglyMeasurable]
  have hF₂σL1eq : ∫ z, |F₂σ z| ∂volume =
      (eLpNorm F₂σ 1 volume).toReal := by
    have hnorm : ∫ z, ‖F₂σ z‖ ∂volume =
        (eLpNorm F₂σ 1 volume).toReal := by
      rw [integral_norm_eq_lintegral_eNorm hF₂σint.aestronglyMeasurable,
        eLpNorm_one_eq_lintegral_eNorm hF₂σint.aestronglyMeasurable]
    simpa [Real.norm_eq_abs] using hnorm
  have hTranslationResult := hTranslation τ₀
      (by dsimp [τ₀]; exact le_max_left _ _)
      gσ F₁σ F₂σ mσ hgσint hF₁σint hF₂σint
      hgσcompact hF₁σcompact hF₂σcompact hmσsupportCompact
      (by intro z hz; exact hTaperSupportTime z (hF₁σKσ (subset_tsupport F₁σ hz)))
      (by intro z hz; exact hTaperSupportTime z (hF₂σKσ (subset_tsupport F₂σ hz)))
      (by intro z hz; exact hTaperSupportTime z (hmσKσ hz)) hEquation
  have hSupportG : Function.support gσ ⊆ {z | -s ^ 2 < z.1 ∧ z.1 ≤ -σ} := by
    intro z hz
    exact hKσmargin z (hgσKσ (subset_tsupport gσ hz))
  have hSupportF₁ : Function.support F₁σ ⊆ {z | -s ^ 2 < z.1 ∧ z.1 ≤ -σ} := by
    intro z hz
    exact hKσmargin z (hF₁σKσ (subset_tsupport F₁σ hz))
  have hSupportF₂ : Function.support F₂σ ⊆ {z | -s ^ 2 < z.1 ∧ z.1 ≤ -σ} := by
    intro z hz
    exact hKσmargin z (hF₂σKσ (subset_tsupport F₂σ hz))
  have hSupportM : ∀ z ∈ mσ.support, -s ^ 2 < z.1 ∧ z.1 ≤ -σ := by
    intro z hz
    exact hKσmargin z (hmσKσ hz)
  have hTimeG : ∀ z ∈ Function.support gσ, -τ₀ ≤ z.1 ∧ z.1 ≤ 0 := by
    intro z hz
    exact ⟨le_of_lt (hTaperSupportTime z (hgσKσ (subset_tsupport gσ hz))).1,
      (hTaperSupportTime z (hgσKσ (subset_tsupport gσ hz))).2⟩
  have hTimeF₁ : ∀ z ∈ Function.support F₁σ, -τ₀ ≤ z.1 ∧ z.1 ≤ 0 := by
    intro z hz
    exact ⟨le_of_lt (hTaperSupportTime z (hF₁σKσ (subset_tsupport F₁σ hz))).1,
      (hTaperSupportTime z (hF₁σKσ (subset_tsupport F₁σ hz))).2⟩
  have hTimeF₂ : ∀ z ∈ Function.support F₂σ, -τ₀ ≤ z.1 ∧ z.1 ≤ 0 := by
    intro z hz
    exact ⟨le_of_lt (hTaperSupportTime z (hF₂σKσ (subset_tsupport F₂σ hz))).1,
      (hTaperSupportTime z (hF₂σKσ (subset_tsupport F₂σ hz))).2⟩
  have hTimeM : ∀ z ∈ mσ.support, -τ₀ ≤ z.1 ∧ z.1 ≤ 0 := by
    intro z hz
    exact ⟨le_of_lt (hTaperSupportTime z (hmσKσ hz)).1,
      (hTaperSupportTime z (hmσKσ hz)).2⟩
  have hFσL2target := by simpa only [Cprime, QR] using hFσL2
  have hFσL1target := by simpa only [Cprime, QR] using hFσL1
  have hTranslationBound : ∀ a : GKEK.Pos d, ‖a‖ ≤ 1 →
      ∫ z in {z | z.1 ≤ 0},
        |gσ (z.1, GKEK.Phase.mk (z.2.q + a) z.2.p) - gσ z| ∂volume ≤
          C_R * Real.rpow ‖a‖ (1 / 3 : ℝ) *
            (∫ z, ‖F₁σ z‖ ∂volume + ∫ z, |F₂σ z| ∂volume + (mσ Set.univ).toReal) := by
    intro a ha
    have h := hTranslationResult a ha
    rw [← hF₁σL1eq, ← hF₂σL1eq] at h
    calc
      _ ≤ Ctrans * Real.rpow ‖a‖ (1 / 3 : ℝ) *
          ((∫ z, ‖F₁σ z‖ ∂volume + ∫ z, |F₂σ z| ∂volume) +
            (mσ Set.univ).toReal) := by simpa using h
      _ ≤ C_R * Real.rpow ‖a‖ (1 / 3 : ℝ) *
          ((∫ z, ‖F₁σ z‖ ∂volume + ∫ z, |F₂σ z| ∂volume) +
            (mσ Set.univ).toReal) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hTransR
            (Real.rpow_nonneg (norm_nonneg _) _)) (by positivity)
  refine ⟨gσ, F₁σ, F₂σ, mσ, ?_⟩
  refine ⟨hgσcompact, hF₁σcompact, hF₂σcompact, hgσint, hF₁σint,
    hF₂σint, hF₁σmem, hF₂σmem, hmσfinite, hmσsupportCompact,
    hSupportG, hSupportF₁, hSupportF₂, hSupportM,
    hTimeG, hTimeF₁, hTimeF₂, hTimeM, hgσNonneg, hgσeq, hEquation,
    hFσL2target, hFσL1target, hGainReal, hTranslationBound⟩

end GKEK.Internal.Regularity
