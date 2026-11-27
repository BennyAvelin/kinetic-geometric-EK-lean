/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs
import GeometricKineticEK.Helper.Cauchy.CaEqKineticLocalHolder
import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution

/-! # The stationary kinetic soft potential is locally Hölder continuous -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Capacity

private theorem kineticSoftStationaryHolder_reflectedLift {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hUlip : LocallyLipschitz U) (h : GKEK.Phase d → ℝ)
    (r : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d)
    (heq : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε h r)
    (hgrad : GKEK.HasWeakMomentumGradientOn Set.univ h G) :
    GKEK.KineticLocalWeakEquation Set.univ γ ε
      (fun z => -gradient U (-z.2.q) - γ • z.2.p)
      (fun z => r (GKEK.Phase.mk (-z.2.q) z.2.p))
      (fun z => h (GKEK.Phase.mk (-z.2.q) z.2.p))
      (fun z => G (GKEK.Phase.mk (-z.2.q) z.2.p)) ∧
    ∀ K : Set (ℝ × GKEK.Phase d), IsCompact K →
      GKEK.EssentiallyBoundedVectorOn volume K
        (fun z : ℝ × GKEK.Phase d => -gradient U (-z.2.q) - γ • z.2.p) := by
  have hLip : LocallyLipschitzOn (GKEK.projQ Set.univ) U := by
    have hglobal : LocallyLipschitzOn Set.univ U :=
      locallyLipschitzOn_univ.mpr hUlip
    exact hglobal.mono (by simp [GKEK.projQ])
  have hsub := GKEK.Internal.Cauchy.kineticLocalEstimatesOperatorSubstitution
    U γ ε hγ hε
  have hbundle := by
    rcases hsub with ⟨_, _, _, _, _, _, hbundle, _, _, _, _⟩
    exact hbundle
  have hpackage := hbundle Set.univ isOpen_univ hLip h r heq.2.1 heq.2.2.1
  rcases hpackage with ⟨_, hdrift, _, _, hlift, _⟩
  have hresult := hlift Set.univ isOpen_univ hLip h r G hgrad heq
    Set.univ isOpen_univ
  have hreflection (x : GKEK.Phase d) :
      GKEK.Phase.mk (-(GKEK.Phase.mk (-x.q) x.p).q)
        (GKEK.Phase.mk (-x.q) x.p).p = x := by
    apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
    apply Prod.ext
    · simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
        WithLp.equiv_apply, WithLp.ofLp_fst]
    · simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
        WithLp.equiv_apply, WithLp.ofLp_snd]
  have hImage :
      (fun x : GKEK.Phase d => GKEK.Phase.mk (-x.q) x.p) '' Set.univ = Set.univ := by
    ext x
    constructor
    · intro _
      exact Set.mem_univ _
    · intro _
      refine ⟨GKEK.Phase.mk (-x.q) x.p, Set.mem_univ _, ?_⟩
      exact hreflection x
  refine ⟨?_, ?_⟩
  · simpa [hImage] using hresult
  · intro K hK
    have hLip' : LocallyLipschitzOn
        (GKEK.Phase.q '' (Prod.snd '' (Set.univ : Set (ℝ × GKEK.Phase d)))) U := by
      simpa [GKEK.projQ] using hLip
    apply (hdrift Set.univ isOpen_univ hLip').1 K hK
    intro z hz
    refine ⟨(z.1, GKEK.Phase.mk (-z.2.q) z.2.p), Set.mem_univ _, ?_⟩
    exact congrArg (fun x => (z.1, x)) (hreflection z.2)

private theorem kineticSoftStationaryHolder_zeroOffTsupport
    {α β : Type*} [TopologicalSpace α] [T2Space α] [Zero β]
    (f : α → β) (S : Set α) (hSupp : tsupport f ⊆ S) {z : α}
    (hz : z ∉ S) : f z = 0 := by
  have hz' : z ∉ tsupport f := fun h => hz (hSupp h)
  by_contra hne
  exact hz' (subset_tsupport f (by simpa [Function.mem_support] using hne))

private theorem kineticSoftStationaryHolder_partialEqGradP {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d) :
    GKEK.spacetimeMomentumPartial ψ i z = GKEK.gradP ψ z i := by
  unfold GKEK.spacetimeMomentumPartial GKEK.gradP
  calc
    fderiv ℝ (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p
        (EuclideanSpace.single i 1) =
      inner ℝ (gradient (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p)
        (EuclideanSpace.single i 1) := inner_gradient_left.symm
    _ = (gradient (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p) i := by
      rw [EuclideanSpace.inner_single_right]
      simp

private theorem kineticSoftStationaryHolder_derivativesZeroOff
    {d : ℕ} (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (z : ℝ × GKEK.Phase d) (hz : z ∉ tsupport ψ) :
    GKEK.dT ψ z = 0 ∧ GKEK.gradQ ψ z = 0 ∧ GKEK.gradP ψ z = 0 := by
  have hderiv := GKEK.Internal.Wells.thermal_test_derivatives ψ hψ
  have hdt : GKEK.dT ψ z = 0 :=
    kineticSoftStationaryHolder_zeroOffTsupport (GKEK.dT ψ) (tsupport ψ)
      hderiv.1.2 hz
  have hq : GKEK.gradQ ψ z = 0 :=
    kineticSoftStationaryHolder_zeroOffTsupport (GKEK.gradQ ψ) (tsupport ψ)
      hderiv.2.1.2 hz
  have hp : GKEK.gradP ψ z = 0 :=
    kineticSoftStationaryHolder_zeroOffTsupport (GKEK.gradP ψ) (tsupport ψ)
      hderiv.2.2.1.2 hz
  exact ⟨hdt, hq, hp⟩

private theorem kineticSoftStationaryHolder_partialZeroOff
    {d : ℕ} (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (z : ℝ × GKEK.Phase d) (i : Fin d) (hz : z ∉ tsupport ψ) :
    GKEK.spacetimeMomentumPartial ψ i z = 0 := by
  rw [kineticSoftStationaryHolder_partialEqGradP]
  exact congrArg (fun v : GKEK.Pos d => v i)
    (kineticSoftStationaryHolder_derivativesZeroOff ψ hψ z hz).2.2

private theorem kineticSoftStationaryHolder_transportZeroOff
    {d : ℕ} (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (z : ℝ × GKEK.Phase d) (hz : z ∉ tsupport ψ) :
    GKEK.kineticTransport ψ z = 0 := by
  rw [GKEK.kineticTransport]
  rw [(kineticSoftStationaryHolder_derivativesZeroOff ψ hψ z hz).1,
    (kineticSoftStationaryHolder_derivativesZeroOff ψ hψ z hz).2.1]
  simp

private theorem kineticSoftStationaryHolder_integralRestrict
    {d : ℕ} {D E : Set (ℝ × GKEK.Phase d)} (hED : E ⊆ D)
    (ψ : ℝ × GKEK.Phase d → ℝ)
    (hψE : tsupport ψ ⊆ E)
    (f : ℝ × GKEK.Phase d → ℝ)
    (hf : ∀ z, z ∉ tsupport ψ → f z = 0) :
    ∫ z in D, f z ∂volume = ∫ z in E, f z ∂volume := by
  calc
    ∫ z in D, f z ∂volume = ∫ z, f z ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      have hzE : z ∉ E := fun hz' => hz (hED hz')
      exact hf z (fun hφ => hzE (hψE hφ))
    _ = ∫ z in E, f z ∂volume := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      exact hf z (fun hφ => hz (hψE hφ))

private theorem kineticSoftStationaryHolder_weakGradientMono
    {d : ℕ} {D E : Set (ℝ × GKEK.Phase d)} (hED : E ⊆ D)
    (hEopen : IsOpen E) (u : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn D u G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn E u G := by
  rcases hG with ⟨_, hGmeas, huLoc, hGLoc, hweak⟩
  refine ⟨hEopen, ?_, ?_, ?_, ?_⟩
  · exact hGmeas.mono_measure (Measure.restrict_mono hED le_rfl)
  · intro K hK hKE
    exact huLoc K hK (hKE.trans hED)
  · intro K hK hKE
    exact hGLoc K hK (hKE.trans hED)
  · intro ψ hψ hψE i
    have hpartialRestrict := kineticSoftStationaryHolder_integralRestrict
      hED ψ hψE (fun z => u z * GKEK.spacetimeMomentumPartial ψ i z) (by
        intro z hz
        rw [kineticSoftStationaryHolder_partialZeroOff ψ hψ.1 z i hz]
        simp)
    have htestRestrict := kineticSoftStationaryHolder_integralRestrict
      hED ψ hψE (fun z => G z i * ψ z) (by
        intro z hz
        have hψzero : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
        simp [hψzero])
    have hglobal := hweak ψ hψ (hψE.trans hED) i
    calc
      ∫ z in E, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume =
          ∫ z in D, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume :=
            hpartialRestrict.symm
      _ = -∫ z in D, G z i * ψ z ∂volume := hglobal
      _ = -∫ z in E, G z i * ψ z ∂volume := by rw [htestRestrict]

private theorem kineticSoftStationaryHolder_localEquationMono
    {d : ℕ} {D E : Set (ℝ × GKEK.Phase d)} (hED : E ⊆ D)
    (hEopen : IsOpen E) (γ ε : ℝ) (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (s u : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hEq : GKEK.KineticLocalWeakEquation D γ ε B s u G) :
    GKEK.KineticLocalWeakEquation E γ ε B s u G := by
  rcases hEq with ⟨hG, hBG, hs, hweak⟩
  refine ⟨kineticSoftStationaryHolder_weakGradientMono hED hEopen u G hG,
    hBG.mono_set hED, hs.mono_set hED, ?_⟩
  intro ψ hψ hψE
  have hTransport := kineticSoftStationaryHolder_integralRestrict hED ψ
    hψE (fun z => u z * GKEK.kineticTransport ψ z) (by
      intro z hz
      rw [kineticSoftStationaryHolder_transportZeroOff ψ hψ.1 z hz]
      simp)
  have hDiffusion := kineticSoftStationaryHolder_integralRestrict hED ψ
    hψE (fun z => inner ℝ (G z) (GKEK.gradP ψ z)) (by
      intro z hz
      rw [(kineticSoftStationaryHolder_derivativesZeroOff ψ hψ.1 z hz).2.2]
      simp)
  have hSource := kineticSoftStationaryHolder_integralRestrict hED ψ
    hψE (fun z => (inner ℝ (B z) (G z) + s z) * ψ z) (by
      intro z hz
      have hψzero : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [hψzero])
  rw [← hTransport, ← hDiffusion, ← hSource]
  exact hweak ψ hψ (hψE.trans hED)

private def kineticSoftStationaryHolder_center {d : ℕ} : ℝ × GKEK.Phase d :=
  (-1, 0)

private def kineticSoftStationaryHolder_reflect {d : ℕ} (x : GKEK.Phase d) :
    GKEK.Phase d := GKEK.Internal.Cauchy.configurationReflection x

private def kineticSoftStationaryHolder_reflectLinIso (d : ℕ) :
    GKEK.Phase d ≃ₗᵢ[ℝ] GKEK.Phase d :=
  LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.neg ℝ)
    (LinearIsometryEquiv.refl ℝ (GKEK.Pos d))

private theorem kineticSoftStationaryHolder_reflectLinIso_apply {d : ℕ}
    (x : GKEK.Phase d) : kineticSoftStationaryHolder_reflectLinIso d x =
      kineticSoftStationaryHolder_reflect x := by
  unfold kineticSoftStationaryHolder_reflectLinIso kineticSoftStationaryHolder_reflect
    GKEK.Internal.Cauchy.configurationReflection
  rw [LinearIsometryEquiv.withLpProdCongr_apply]
  rfl

private theorem kineticSoftStationaryHolder_reflectInvolutive {d : ℕ}
    (x : GKEK.Phase d) : kineticSoftStationaryHolder_reflect
      (kineticSoftStationaryHolder_reflect x) = x := by
  apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
  apply Prod.ext <;> simp [kineticSoftStationaryHolder_reflect,
    GKEK.Internal.Cauchy.configurationReflection, GKEK.Phase.mk, GKEK.Phase.q,
    GKEK.Phase.p, WithLp.equiv_apply, WithLp.ofLp_fst, WithLp.ofLp_snd]

private theorem kineticSoftStationaryHolder_reflectVolumePreserving {d : ℕ} :
    MeasurePreserving (kineticSoftStationaryHolder_reflect : GKEK.Phase d → GKEK.Phase d)
      volume volume := by
  have h := LinearIsometryEquiv.measurePreserving
    (kineticSoftStationaryHolder_reflectLinIso d)
  have hEq : (kineticSoftStationaryHolder_reflectLinIso d : GKEK.Phase d → GKEK.Phase d) =
      kineticSoftStationaryHolder_reflect := funext kineticSoftStationaryHolder_reflectLinIso_apply
  rw [← hEq]
  exact h

private theorem kineticSoftStationaryHolder_openCylinder {d : ℕ}
    (r : ℝ) (hr : 0 < r) : IsOpen
      (GKEK.kineticOpenCylinder r hr
        (kineticSoftStationaryHolder_center (d := d))) := by
  have htimeLo : IsOpen {z : ℝ × GKEK.Phase d | -1 - r ^ 2 < z.1} :=
    isOpen_lt continuous_const continuous_fst
  have htimeHi : IsOpen {z : ℝ × GKEK.Phase d | z.1 < -1} :=
    isOpen_lt continuous_fst continuous_const
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Continuous (Prod.fst ∘ WithLp.homeomorphProd (2 : ℝ≥0∞)
      (GKEK.Pos d) (GKEK.Pos d) ∘ Prod.snd)
    exact continuous_fst.comp
      ((WithLp.homeomorphProd (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d)).continuous.comp
        continuous_snd)
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (Prod.snd ∘ WithLp.ofLp ∘ Prod.snd)
    exact continuous_snd.comp
      ((WithLp.prod_continuous_ofLp (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d)).comp
        continuous_snd)
  have hqOpen : IsOpen {z : ℝ × GKEK.Phase d | ‖z.2.q‖ < r ^ 3} :=
    isOpen_lt (continuous_norm.comp hq) continuous_const
  have hpOpen : IsOpen {z : ℝ × GKEK.Phase d | ‖z.2.p‖ < r} :=
    isOpen_lt (continuous_norm.comp hp) continuous_const
  have h : IsOpen ({z : ℝ × GKEK.Phase d | -1 - r ^ 2 < z.1} ∩
      {z | z.1 < -1} ∩ {z | ‖z.2.q‖ < r ^ 3} ∩ {z | ‖z.2.p‖ < r}) := by
    simpa only [inter_assoc] using htimeLo.inter (htimeHi.inter (hqOpen.inter hpOpen))
  convert h using 1
  ext z
  simp [GKEK.kineticOpenCylinder, kineticSoftStationaryHolder_center,
    GKEK.Phase.q, GKEK.Phase.p, and_assoc]

private theorem kineticSoftStationaryHolder_cylinderBounded {d : ℕ}
    (r : ℝ) (hr : 0 < r) :
    GKEK.kineticCylinder r hr kineticSoftStationaryHolder_center ⊆
      Metric.closedBall (0 : ℝ × GKEK.Phase d) (2 + r ^ 2 + r ^ 3 + r) := by
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  have ht : ‖z.1‖ ≤ 1 + r ^ 2 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have h := hz.1
      dsimp [kineticSoftStationaryHolder_center] at h
      nlinarith [sq_nonneg r]
    · have h := hz.2.1
      dsimp [kineticSoftStationaryHolder_center] at h
      nlinarith [sq_nonneg r]
  have hq : ‖z.2.q‖ < r ^ 3 := by
    simpa [GKEK.kineticCylinder, kineticSoftStationaryHolder_center,
      GKEK.Phase.q, GKEK.Phase.p] using hz.2.2.1
  have hp : ‖z.2.p‖ < r := by
    simpa [GKEK.kineticCylinder, kineticSoftStationaryHolder_center,
      GKEK.Phase.q, GKEK.Phase.p] using hz.2.2.2
  have hphase : ‖z.2‖ ≤ ‖z.2.q‖ + ‖z.2.p‖ := by
    have hnq : 0 ≤ ‖z.2.q‖ := norm_nonneg _
    have hnp : 0 ≤ ‖z.2.p‖ := norm_nonneg _
    have hnx : 0 ≤ ‖z.2‖ := norm_nonneg _
    have hsq := WithLp.prod_norm_sq_eq_of_L2 z.2
    have hsq' : ‖z.2‖ ^ 2 = ‖z.2.q‖ ^ 2 + ‖z.2.p‖ ^ 2 := by
      simpa [GKEK.Phase.q, GKEK.Phase.p] using hsq
    nlinarith [hsq', sq_nonneg (‖z.2.q‖ + ‖z.2.p‖), mul_nonneg hnq hnp]
  have hcoord : ‖z.2‖ ≤ r ^ 3 + r := by
    exact hphase.trans (add_le_add hq.le hp.le)
  have hRtime : ‖z.1‖ ≤ 2 + r ^ 2 + r ^ 3 + r := by
    have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
    have hr3 : 0 ≤ r ^ 3 := pow_nonneg hr.le 3
    nlinarith
  have hRphase : ‖z.2‖ ≤ 2 + r ^ 2 + r ^ 3 + r := by
    have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
    have hr3 : 0 ≤ r ^ 3 := pow_nonneg hr.le 3
    nlinarith
  simpa only [Prod.norm_def, max_le_iff] using And.intro hRtime hRphase

private theorem kineticSoftStationaryHolder_localData {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε k : ℝ)
    (h : GKEK.Phase d → ℝ) (r : GKEK.Phase d → ℝ)
    (G : GKEK.Phase d → GKEK.Pos d) (hbound : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (hrbound : ∀ x, |r x| ≤ k)
    (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hEq : GKEK.KineticLocalWeakEquation Set.univ γ ε
      (fun z => -gradient U (-z.2.q) - γ • z.2.p)
      (fun z => r (kineticSoftStationaryHolder_reflect z.2))
      (fun z => h (kineticSoftStationaryHolder_reflect z.2))
      (fun z => G (kineticSoftStationaryHolder_reflect z.2)))
    (hDrift : ∀ K : Set (ℝ × GKEK.Phase d), IsCompact K →
      GKEK.EssentiallyBoundedVectorOn volume K
        (fun z : ℝ × GKEK.Phase d => -gradient U (-z.2.q) - γ • z.2.p)) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ᵐ z ∂volume.restrict
        (GKEK.kineticCylinder r₀ hr₀ kineticSoftStationaryHolder_center),
        ‖-gradient U (-z.2.q) - γ • z.2.p‖ ≤ M) ∧
      GKEK.IsKineticCylinderLocalWeakSolution r₀ hr₀
        kineticSoftStationaryHolder_center γ ε
        (fun z => -gradient U (-z.2.q) - γ • z.2.p)
        (fun z => r (kineticSoftStationaryHolder_reflect z.2))
        (fun z => h (kineticSoftStationaryHolder_reflect z.2)) := by
  let B : ℝ × GKEK.Phase d → GKEK.Pos d :=
    fun z => -gradient U (-z.2.q) - γ • z.2.p
  let s : ℝ × GKEK.Phase d → ℝ :=
    fun z => r (kineticSoftStationaryHolder_reflect z.2)
  let u : ℝ × GKEK.Phase d → ℝ :=
    fun z => h (kineticSoftStationaryHolder_reflect z.2)
  let H : ℝ × GKEK.Phase d → GKEK.Pos d :=
    fun z => G (kineticSoftStationaryHolder_reflect z.2)
  let C : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder r₀ hr₀ (kineticSoftStationaryHolder_center (d := d))
  let R : ℝ := 2 + r₀ ^ 2 + r₀ ^ 3 + r₀
  let K := Metric.closedBall (0 : ℝ × GKEK.Phase d) R
  have hKcompact : IsCompact K := isCompact_closedBall _ _
  have hCK : C ⊆ K := by
    simpa [C, K, R] using kineticSoftStationaryHolder_cylinderBounded r₀ hr₀
  have hUL2K : MemLp u (2 : ℝ≥0∞) (volume.restrict K) := by
    exact hEq.1.2.2.1 K hKcompact (subset_univ K)
  have hHL2C : MemLp H (2 : ℝ≥0∞) (volume.restrict C) := by
    have hKmem : MemLp H (2 : ℝ≥0∞) (volume.restrict K) :=
      hEq.1.2.2.2.1 K hKcompact (subset_univ K)
    exact hKmem.mono_measure (Measure.restrict_mono_set volume hCK)
  have huStrongC : AEStronglyMeasurable u (volume.restrict C) :=
    hUL2K.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono_set volume hCK)
  have huTop : GKEK.EssentiallyBoundedOn volume C u := by
    unfold GKEK.EssentiallyBoundedOn
    apply memLp_top_of_bound huStrongC 1
    apply ae_of_all
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · exact (hbound (kineticSoftStationaryHolder_reflect z.2)).2
    · exact (hbound (kineticSoftStationaryHolder_reflect z.2)).1
  have hsIntK : IntegrableOn s K volume := by
    have hsLoc : LocallyIntegrableOn s Set.univ volume := hEq.2.2.1
    exact (locallyIntegrableOn_univ.mp hsLoc).integrableOn_isCompact hKcompact
  have hsStrongC : AEStronglyMeasurable s (volume.restrict C) :=
    hsIntK.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono_set volume hCK)
  have hsTop : GKEK.EssentiallyBoundedOn volume C s := by
    unfold GKEK.EssentiallyBoundedOn
    apply memLp_top_of_bound hsStrongC k
    apply ae_of_all
    intro z
    rw [Real.norm_eq_abs]
    exact hrbound (kineticSoftStationaryHolder_reflect z.2)
  have hBtopK : MemLp B (⊤ : ℝ≥0∞) (volume.restrict K) := by
    simpa [GKEK.EssentiallyBoundedVectorOn, B, K] using hDrift K hKcompact
  have hBtopC : MemLp B (⊤ : ℝ≥0∞) (volume.restrict C) :=
    hBtopK.mono_measure (Measure.restrict_mono_set volume hCK)
  let M : ℝ := (eLpNormEssSup B (volume.restrict C)).toReal + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hBfinite : eLpNormEssSup B (volume.restrict C) < ⊤ := by
    rw [← eLpNorm_exponent_top hBtopC.aestronglyMeasurable]
    exact hBtopC.eLpNorm_lt_top
  have hBbound : ∀ᵐ z ∂volume.restrict C, ‖B z‖ ≤ M := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup B (volume.restrict C)] with z hz
    have hz' := ENNReal.toReal_mono (ne_of_lt hBfinite) hz
    have hn : ‖B z‖ ≤ (eLpNormEssSup B (volume.restrict C)).toReal := by
      simpa using hz'
    exact hn.trans (by dsimp [M]; linarith)
  have hlocalEq : GKEK.KineticLocalWeakEquation
      (GKEK.kineticOpenCylinder r₀ hr₀ kineticSoftStationaryHolder_center)
      γ ε B s u H := by
    exact kineticSoftStationaryHolder_localEquationMono
      (D := Set.univ)
      (E := GKEK.kineticOpenCylinder r₀ hr₀
        (kineticSoftStationaryHolder_center (d := d)))
      (subset_univ _) (kineticSoftStationaryHolder_openCylinder r₀ hr₀)
      γ ε B s u H hEq
  refine ⟨M, hM, ?_, ?_⟩
  · simpa [B, C] using hBbound
  · refine ⟨H, ?_, ?_, hHL2C, ?_, ?_⟩
    · simpa [B, s, u, H] using hlocalEq
    · simpa [GKEK.EssentiallyBoundedOn, u, C] using huTop
    · simpa [GKEK.EssentiallyBoundedVectorOn, B, C] using hBtopC
    · simpa [GKEK.EssentiallyBoundedOn, s, C] using hsTop

private def kineticSoftStationaryHolder_section {d : ℕ} (r : ℝ) :
    Set (GKEK.Phase d) :=
  {x | ‖x.q‖ < r ^ 3 ∧ ‖x.p‖ < r}

private theorem kineticSoftStationaryHolder_openSubsetCylinder {d : ℕ}
    (r : ℝ) (hr : 0 < r) :
    GKEK.kineticOpenCylinder r hr (kineticSoftStationaryHolder_center (d := d)) ⊆
      GKEK.kineticCylinder r hr (kineticSoftStationaryHolder_center (d := d)) := by
  intro z hz
  exact ⟨hz.1, le_of_lt hz.2.1, hz.2.2⟩

private theorem kineticSoftStationaryHolder_sectionOpen {d : ℕ} (r : ℝ) :
    IsOpen (kineticSoftStationaryHolder_section r : Set (GKEK.Phase d)) := by
  have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous (Prod.fst ∘ WithLp.homeomorphProd (2 : ℝ≥0∞)
      (GKEK.Pos d) (GKEK.Pos d))
    exact continuous_fst.comp
      (WithLp.homeomorphProd (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d)).continuous
  have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous (Prod.snd ∘ WithLp.ofLp)
    exact continuous_snd.comp
      (WithLp.prod_continuous_ofLp (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d))
  change IsOpen ({x : GKEK.Phase d | ‖x.q‖ < r ^ 3} ∩
    {x : GKEK.Phase d | ‖x.p‖ < r})
  exact (isOpen_lt (continuous_norm.comp hq) continuous_const).inter
    (isOpen_lt (continuous_norm.comp hp) continuous_const)

private theorem kineticSoftStationaryHolder_sectionPoint {d : ℕ}
    (n : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (-2) (-1))
    {x : GKEK.Phase d}
    (hx : x ∈ kineticSoftStationaryHolder_section ((n : ℝ) + 1)) :
    (t, x) ∈ GKEK.kineticOpenCylinder ((n : ℝ) + 1)
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)
      (kineticSoftStationaryHolder_center (d := d)) := by
  have hnnonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hr : 1 ≤ (n : ℝ) + 1 := by nlinarith
  have htime : -1 - ((n : ℝ) + 1) ^ 2 < t := by
    have hsq : 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [sq_nonneg ((n : ℝ) + 1 - 1)]
    dsimp [Set.Ioo] at ht
    nlinarith
  simp only [GKEK.kineticOpenCylinder, Set.mem_ofPred_eq,
    kineticSoftStationaryHolder_center, GKEK.Phase.q, GKEK.Phase.p,
    WithLp.ofLp_zero, sub_neg_eq_add]
  refine ⟨htime, ht.2, ?_, ?_⟩
  · simpa [GKEK.Phase.q, GKEK.Phase.p, kineticSoftStationaryHolder_center,
      WithLp.ofLp_fst, WithLp.ofLp_snd] using hx.1
  · simpa [GKEK.Phase.q, GKEK.Phase.p, kineticSoftStationaryHolder_center,
      WithLp.ofLp_fst, WithLp.ofLp_snd] using hx.2

private theorem kineticSoftStationaryHolder_sectionCover {d : ℕ}
    (x : GKEK.Phase d) :
    ∃ n : ℕ, x ∈ kineticSoftStationaryHolder_section ((n : ℝ) + 1) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max ‖x.q‖ ‖x.p‖)
  refine ⟨n, ?_⟩
  have hq : ‖x.q‖ < (n : ℝ) + 1 := by
    have := le_max_left ‖x.q‖ ‖x.p‖
    linarith
  have hp : ‖x.p‖ < (n : ℝ) + 1 := by
    have := le_max_right ‖x.q‖ ‖x.p‖
    linarith
  have hnnonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn1 : 1 ≤ (n : ℝ) + 1 := by nlinarith
  have hn3 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 3 := by
    nlinarith [sq_nonneg ((n : ℝ) + 1), sq_nonneg ((n : ℝ) + 1 - 1)]
  exact ⟨lt_of_lt_of_le hq hn3, hp⟩

private theorem kineticSoftStationaryHolder_reflectDist {d : ℕ}
    (x y : GKEK.Phase d) :
    dist (kineticSoftStationaryHolder_reflect x)
        (kineticSoftStationaryHolder_reflect y) = dist x y := by
  rw [← kineticSoftStationaryHolder_reflectLinIso_apply x,
    ← kineticSoftStationaryHolder_reflectLinIso_apply y]
  exact (kineticSoftStationaryHolder_reflectLinIso d).isometry.dist_eq x y

private theorem kineticSoftStationaryHolder_localHolder {d : ℕ}
    (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (γ ε k : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (_hk : 0 < k)
    (h : GKEK.Phase d → ℝ) (r : GKEK.Phase d → ℝ)
    (G : GKEK.Phase d → GKEK.Pos d)
    (hbound : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (hrbound : ∀ x, |r x| ≤ k)
    (hEq : GKEK.KineticLocalWeakEquation Set.univ γ ε
      (fun z => -gradient U (-z.2.q) - γ • z.2.p)
      (fun z => r (kineticSoftStationaryHolder_reflect z.2))
      (fun z => h (kineticSoftStationaryHolder_reflect z.2))
      (fun z => G (kineticSoftStationaryHolder_reflect z.2)))
    (hDrift : ∀ K : Set (ℝ × GKEK.Phase d), IsCompact K →
      GKEK.EssentiallyBoundedVectorOn volume K
        (fun z : ℝ × GKEK.Phase d => -gradient U (-z.2.q) - γ • z.2.p))
    (n : ℕ) :
    ∃ α : ℝ, ∃ C : ℝ, ∃ v : ℝ × GKEK.Phase d → ℝ, 0 < α ∧ 0 < C ∧
      ContinuousOn v (GKEK.kineticCylinder ((n : ℝ) + 1)
        (by positivity) kineticSoftStationaryHolder_center) ∧
      v =ᵐ[volume.restrict (GKEK.kineticCylinder ((n : ℝ) + 1)
        (by positivity) kineticSoftStationaryHolder_center)]
        (fun z => h (kineticSoftStationaryHolder_reflect z.2)) ∧
      ∀ z z', z ∈ GKEK.kineticCylinder ((n : ℝ) + 1) (by positivity)
          kineticSoftStationaryHolder_center →
        z' ∈ GKEK.kineticCylinder ((n : ℝ) + 1) (by positivity)
          kineticSoftStationaryHolder_center →
        |v z - v z'| ≤ C *
          (GKEK.Internal.Cauchy.localLpNorm
              (fun z => h (kineticSoftStationaryHolder_reflect z.2)) 2
              (GKEK.kineticCylinder ((n : ℝ) + 2) (by positivity)
                kineticSoftStationaryHolder_center) +
            GKEK.Internal.Cauchy.localLpNorm
              (fun z => r (kineticSoftStationaryHolder_reflect z.2)) ⊤
              (GKEK.kineticCylinder ((n : ℝ) + 2) (by positivity)
                kineticSoftStationaryHolder_center)) * ‖z - z'‖ ^ α := by
  let r₁ : ℝ := (n : ℝ) + 1
  let r₀ : ℝ := (n : ℝ) + 2
  have hr₁ : 0 < r₁ := by dsimp [r₁]; positivity
  have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  have hr : r₁ < r₀ := by dsimp [r₁, r₀]; linarith
  obtain ⟨M, hM, hMbound, hsolution⟩ :=
    kineticSoftStationaryHolder_localData U γ ε k h r G hbound hrbound r₀ hr₀ hEq hDrift
  have hMbound' : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder r₀ hr₀ ((0, 0) + (-1, 0))),
      ‖-gradient U (-z.2.q) - γ • z.2.p‖ ≤ M := by
    simpa [kineticSoftStationaryHolder_center] using hMbound
  have hsolution' : GKEK.IsKineticCylinderLocalWeakSolution r₀ hr₀
      ((0, 0) + (-1, 0)) γ ε
      (fun z => -gradient U (-z.2.q) - γ • z.2.p)
      (fun z => r (kineticSoftStationaryHolder_reflect z.2))
      (fun z => h (kineticSoftStationaryHolder_reflect z.2)) := by
    simpa [kineticSoftStationaryHolder_center] using hsolution
  obtain ⟨α, C, hα, hC, hholder⟩ :=
    GKEK.Internal.Cauchy.kineticLocalHolder hd r₁ r₀ γ ε M hr₁ hr₀ hr
      (mul_pos hγ hε) hM (0, 0)
  obtain ⟨v, hvcont, hvae, hvholder⟩ :=
    hholder (-1) (fun z => -gradient U (-z.2.q) - γ • z.2.p)
      (fun z => r (kineticSoftStationaryHolder_reflect z.2))
      (fun z => h (kineticSoftStationaryHolder_reflect z.2)) hMbound' hsolution'
  refine ⟨α, C, ⟨v, hα, hC, ?_, ?_, ?_⟩⟩
  · simpa [r₁, kineticSoftStationaryHolder_center] using hvcont
  · have hcenter : (0 : ℝ × GKEK.Phase d) + (-1, 0) =
        kineticSoftStationaryHolder_center := by
      ext <;> simp [kineticSoftStationaryHolder_center]
    have hvae' : v =ᵐ[volume.restrict
        (GKEK.kineticCylinder r₁ hr₁ kineticSoftStationaryHolder_center)]
        (fun z => h (kineticSoftStationaryHolder_reflect z.2)) := by
      rw [← hcenter]
      exact hvae
    simpa [r₁] using hvae'
  · intro z z' hz hz'
    have hz'' : z ∈ GKEK.kineticCylinder r₁ hr₁
        ((0, 0) + (-1, 0)) := by
      simpa [r₁, kineticSoftStationaryHolder_center] using hz
    have hz''' : z' ∈ GKEK.kineticCylinder r₁ hr₁
        ((0, 0) + (-1, 0)) := by
      simpa [r₁, kineticSoftStationaryHolder_center] using hz'
    simpa [r₁, r₀, kineticSoftStationaryHolder_center] using
      (hvholder z hz'').2 z z' hz'' hz'''

private theorem kineticSoftStationaryHolder_sliceContinuous {d : ℕ}
    (n : ℕ) (t : ℝ) (ht : t ∈ Set.Ioo (-2) (-1))
    (v : ℝ × GKEK.Phase d → ℝ)
    (hv : ContinuousOn v (GKEK.kineticCylinder ((n : ℝ) + 1)
      (by positivity) kineticSoftStationaryHolder_center)) :
    ContinuousOn (fun x => v (t, x))
      (kineticSoftStationaryHolder_section ((n : ℝ) + 1)) := by
  apply hv.comp (continuous_const.prodMk continuous_id).continuousOn
  intro x hx
  exact kineticSoftStationaryHolder_openSubsetCylinder ((n : ℝ) + 1) (by positivity)
    (kineticSoftStationaryHolder_sectionPoint n ht hx)

private theorem kineticSoftStationaryHolder_sliceAE {d : ℕ}
    (n : ℕ) (h : GKEK.Phase d → ℝ)
    (v : ℝ × GKEK.Phase d → ℝ)
    (hv : v =ᵐ[volume.restrict (GKEK.kineticCylinder ((n : ℝ) + 1)
      (by positivity) kineticSoftStationaryHolder_center)]
    (fun z => h (kineticSoftStationaryHolder_reflect z.2))) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo (-2) (-1)),
      (fun x => v (t, x)) =ᵐ[volume.restrict
        (kineticSoftStationaryHolder_section ((n : ℝ) + 1))]
        (fun x => h (kineticSoftStationaryHolder_reflect x)) := by
  let I : Set ℝ := Set.Ioo (-2) (-1)
  let S : Set (GKEK.Phase d) :=
    kineticSoftStationaryHolder_section (d := d) ((n : ℝ) + 1)
  have hrect : I ×ˢ S ⊆ GKEK.kineticCylinder ((n : ℝ) + 1) (by positivity)
      kineticSoftStationaryHolder_center := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    exact kineticSoftStationaryHolder_openSubsetCylinder ((n : ℝ) + 1) (by positivity)
      (kineticSoftStationaryHolder_sectionPoint n hs hx)
  have hrectAE : v =ᵐ[volume.restrict (I ×ˢ S)]
      (fun z => h (kineticSoftStationaryHolder_reflect z.2)) :=
    ae_restrict_of_ae_restrict_of_subset hrect hv
  have hprod : (volume.restrict I).prod (volume.restrict S) =
      (volume : Measure (ℝ × GKEK.Phase d)).restrict (I ×ˢ S) := by
    calc
      (volume.restrict I).prod (volume.restrict S) =
          ((volume : Measure ℝ).prod (volume : Measure (GKEK.Phase d))).restrict
            (I ×ˢ S) := Measure.prod_restrict I S
      _ = (volume : Measure (ℝ × GKEK.Phase d)).restrict (I ×ˢ S) := by
        rw [Measure.volume_eq_prod]
  have hprodAE : v =ᵐ[(volume.restrict I).prod (volume.restrict S)]
      (fun z => h (kineticSoftStationaryHolder_reflect z.2)) := by
    rw [hprod]
    exact hrectAE
  have hcurried := Measure.ae_ae_eq_curry_of_prod hprodAE
  have hslice : ∀ᵐ s ∂volume.restrict I,
      (fun x => v (s, x)) =ᵐ[volume.restrict S]
        (fun x => h (kineticSoftStationaryHolder_reflect x)) := by
    filter_upwards [hcurried] with s hs
    exact hs
  simpa [I, S] using hslice

private theorem kineticSoftStationaryHolder_sliceCompatible {d : ℕ}
    (n m : ℕ) (t : ℝ) (ht : t ∈ Set.Ioo (-2) (-1))
    (u : GKEK.Phase d → ℝ)
    (v w : ℝ × GKEK.Phase d → ℝ)
    (hvcont : ContinuousOn v (GKEK.kineticCylinder ((n : ℝ) + 1)
      (by positivity) kineticSoftStationaryHolder_center))
    (hwcont : ContinuousOn w (GKEK.kineticCylinder ((m : ℝ) + 1)
      (by positivity) kineticSoftStationaryHolder_center))
    (hvae : (fun x => v (t, x)) =ᵐ[volume.restrict
      (kineticSoftStationaryHolder_section ((n : ℝ) + 1))]
      (fun x => u x))
    (hwae : (fun x => w (t, x)) =ᵐ[volume.restrict
      (kineticSoftStationaryHolder_section ((m : ℝ) + 1))]
      (fun x => u x)) :
    EqOn (fun x => v (t, x)) (fun x => w (t, x))
      (kineticSoftStationaryHolder_section ((n : ℝ) + 1) ∩
        kineticSoftStationaryHolder_section ((m : ℝ) + 1)) := by
  let S : Set (GKEK.Phase d) :=
    kineticSoftStationaryHolder_section (d := d) ((n : ℝ) + 1)
  let T : Set (GKEK.Phase d) :=
    kineticSoftStationaryHolder_section (d := d) ((m : ℝ) + 1)
  let W := S ∩ T
  have hWopen : IsOpen W :=
    (kineticSoftStationaryHolder_sectionOpen _).inter
      (kineticSoftStationaryHolder_sectionOpen _)
  have hvaeW : (fun x => v (t, x)) =ᵐ[volume.restrict W] (fun x => u x) :=
    ae_restrict_of_ae_restrict_of_subset (by intro x hx; exact hx.1) hvae
  have hwaeW : (fun x => w (t, x)) =ᵐ[volume.restrict W] (fun x => u x) :=
    ae_restrict_of_ae_restrict_of_subset (by intro x hx; exact hx.2) hwae
  have hrep : (fun x => v (t, x)) =ᵐ[volume.restrict W] (fun x => w (t, x)) :=
    hvaeW.trans hwaeW.symm
  have hvSlice := kineticSoftStationaryHolder_sliceContinuous n t ht v hvcont
  have hwSlice := kineticSoftStationaryHolder_sliceContinuous m t ht w hwcont
  have hvW : ContinuousOn (fun x => v (t, x)) W := by
    apply hvSlice.mono
    intro x hx
    exact hx.1
  have hwW : ContinuousOn (fun x => w (t, x)) W := by
    apply hwSlice.mono
    intro x hx
    exact hx.2
  simpa [S, T, W] using Measure.eqOn_open_of_ae_eq hrep hWopen hvW hwW

/-- The stationary Hölder step in the proof of Lemma (ca:lem:kinetic-soft): the stationary soft
potential has one continuous representative that is locally Hölder. -/
theorem kineticSoftStationaryHolder {d : ℕ}
    (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε k : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hk : 0 < k)
    (h : GKEK.Phase d → ℝ) (r : GKEK.Phase d → ℝ)
    (G : GKEK.Phase d → GKEK.Pos d)
    (heq : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε h r)
    (hgrad : GKEK.HasWeakMomentumGradientOn Set.univ h G)
    (hGmem : MemLp G (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (hbound : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (hrbound : ∀ x, |r x| ≤ k) :
    ∃ hRep : C(GKEK.Phase d, ℝ),
      hRep.1 =ᵐ[GKEK.gibbs U ε] h ∧
      ∀ K, IsCompact K → ∃ C α : ℝ, 0 < α ∧
        ∀ x y, x ∈ K → y ∈ K →
          |hRep x - hRep y| ≤ C * dist x y ^ α := by
  classical
  have _hU0 := hU0
  have _hUconf := hUconf
  have _hGmem := hGmem
  have _hk := hk
  let u : GKEK.Phase d → ℝ := fun x => h (kineticSoftStationaryHolder_reflect x)
  obtain ⟨hEq, hDrift⟩ :=
    kineticSoftStationaryHolder_reflectedLift U γ ε hγ hε hUlip h r G heq hgrad
  have hLocalEx (n : ℕ) := kineticSoftStationaryHolder_localHolder hd U γ ε k
    hγ hε hk h r G hbound hrbound hEq hDrift n
  let α : ℕ → ℝ := fun n => Classical.choose (hLocalEx n)
  let hCEx (n : ℕ) := Classical.choose_spec (hLocalEx n)
  let C : ℕ → ℝ := fun n => Classical.choose (hCEx n)
  let hVEx (n : ℕ) := Classical.choose_spec (hCEx n)
  let v : ℕ → (ℝ × GKEK.Phase d → ℝ) := fun n => Classical.choose (hVEx n)
  have hprops (n : ℕ) := Classical.choose_spec (hVEx n)
  have hslice (n : ℕ) : ∀ᵐ t ∂volume.restrict (Set.Ioo (-2) (-1)),
      (fun x => v n (t, x)) =ᵐ[volume.restrict
        (kineticSoftStationaryHolder_section ((n : ℝ) + 1))] u :=
    kineticSoftStationaryHolder_sliceAE n h (v n) (hprops n).2.2.2.1
  have hgood : ∀ᵐ t ∂volume.restrict (Set.Ioo (-2) (-1)), ∀ n,
      (fun x => v n (t, x)) =ᵐ[volume.restrict
        (kineticSoftStationaryHolder_section ((n : ℝ) + 1))] u :=
    ae_all_iff.2 hslice
  let I : Set ℝ := Set.Ioo (-2) (-1)
  have hImeasure : (volume.restrict (Set.Ioo (-2 : ℝ) (-1)))
      (Set.Ioo (-2 : ℝ) (-1)) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_self]
    exact ne_of_gt ((Measure.measure_Ioo_pos volume).2 (by norm_num : (-2 : ℝ) < -1))
  have hgoodI : ∀ᵐ t ∂(volume.restrict I).restrict I, ∀ n,
      (fun x => v n (t, x)) =ᵐ[volume.restrict
        (kineticSoftStationaryHolder_section ((n : ℝ) + 1))] u :=
    hgood.filter_mono (ae_mono Measure.restrict_le_self)
  obtain ⟨t₀, ht₀, htgood⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hImeasure hgoodI
  have ht₀I : t₀ ∈ Set.Ioo (-2) (-1) := by simpa [I] using ht₀
  have hsliceGood (n : ℕ) :
      (fun x => v n (t₀, x)) =ᵐ[volume.restrict
        (kineticSoftStationaryHolder_section ((n : ℝ) + 1))] u := htgood n
  have hcompat (n m : ℕ) :
      EqOn (fun x => v n (t₀, x)) (fun x => v m (t₀, x))
        (kineticSoftStationaryHolder_section ((n : ℝ) + 1) ∩
          kineticSoftStationaryHolder_section ((m : ℝ) + 1)) :=
    kineticSoftStationaryHolder_sliceCompatible n m t₀ ht₀I u (v n) (v m)
      (hprops n).2.2.1 (hprops m).2.2.1 (hsliceGood n) (hsliceGood m)
  let idx : GKEK.Phase d → ℕ := fun x => Classical.choose
    (kineticSoftStationaryHolder_sectionCover x)
  have hidx (x : GKEK.Phase d) :
      x ∈ kineticSoftStationaryHolder_section ((idx x : ℝ) + 1) :=
    Classical.choose_spec (kineticSoftStationaryHolder_sectionCover x)
  let f : GKEK.Phase d → ℝ := fun x => v (idx x) (t₀, x)
  have hfEqOn (n : ℕ) : EqOn f (fun x => v n (t₀, x))
      (kineticSoftStationaryHolder_section ((n : ℝ) + 1)) := by
    intro x hx
    change v (idx x) (t₀, x) = v n (t₀, x)
    exact hcompat (idx x) n ⟨hidx x, hx⟩
  have hfcont : Continuous f := by
    apply continuousOn_univ.mp
    apply continuousOn_of_locally_continuousOn
    intro x hx
    obtain ⟨n, hn⟩ := kineticSoftStationaryHolder_sectionCover x
    refine ⟨kineticSoftStationaryHolder_section ((n : ℝ) + 1),
      kineticSoftStationaryHolder_sectionOpen _, hn, ?_⟩
    have hsliceCont := kineticSoftStationaryHolder_sliceContinuous n t₀ ht₀I
      (v n) (hprops n).2.2.1
    simpa only [Set.univ_inter] using
      hsliceCont.congr (fun y hy => hfEqOn n hy)
  have hReflectCont : Continuous (kineticSoftStationaryHolder_reflect :
      GKEK.Phase d → GKEK.Phase d) := by
    have hEq : (kineticSoftStationaryHolder_reflectLinIso d :
        GKEK.Phase d → GKEK.Phase d) = kineticSoftStationaryHolder_reflect :=
      funext kineticSoftStationaryHolder_reflectLinIso_apply
    rw [← hEq]
    exact (kineticSoftStationaryHolder_reflectLinIso d).continuous
  let hRep : C(GKEK.Phase d, ℝ) :=
    ⟨fun x => f (kineticSoftStationaryHolder_reflect x), hfcont.comp hReflectCont⟩
  have hfSectionAE (n : ℕ) : f =ᵐ[volume.restrict
      (kineticSoftStationaryHolder_section ((n : ℝ) + 1))] u := by
    filter_upwards [hsliceGood n,
      ae_restrict_mem (kineticSoftStationaryHolder_sectionOpen _).measurableSet]
      with x hxu hx
    exact (hfEqOn n hx).trans hxu
  have hcover : (⋃ n : ℕ,
      kineticSoftStationaryHolder_section (d := d) ((n : ℝ) + 1)) =
      (Set.univ : Set (GKEK.Phase d)) := by
    ext x
    constructor
    · intro _
      exact Set.mem_univ x
    · intro _
      obtain ⟨n, hn⟩ := kineticSoftStationaryHolder_sectionCover (d := d) x
      exact Set.mem_iUnion.mpr ⟨n, hn⟩
  have hfUnionAE : f =ᵐ[volume.restrict
      (⋃ n : ℕ, kineticSoftStationaryHolder_section ((n : ℝ) + 1))] u := by
    change ∀ᵐ x ∂volume.restrict
      (⋃ n : ℕ, kineticSoftStationaryHolder_section ((n : ℝ) + 1)), f x = u x
    rw [ae_restrict_iUnion_iff]
    intro n
    exact hfSectionAE n
  have hfAE : f =ᵐ[volume] u := by
    simpa [hcover] using hfUnionAE
  have hPres := kineticSoftStationaryHolder_reflectVolumePreserving (d := d)
  have hRepAEvol : hRep.1 =ᵐ[volume] h := by
    have hcomp := hPres.quasiMeasurePreserving.ae_eq_comp hfAE
    filter_upwards [hcomp] with x hx
    change f (kineticSoftStationaryHolder_reflect x) = h x
    simpa [u, kineticSoftStationaryHolder_reflectInvolutive] using hx
  have hGibbsAbs : GKEK.gibbs U ε ≪ volume := by
    rw [GKEK.gibbs]
    exact withDensity_absolutelyContinuous volume _
  have hRepAE : hRep.1 =ᵐ[GKEK.gibbs U ε] h := hGibbsAbs.ae_eq hRepAEvol
  refine ⟨hRep, hRepAE, ?_⟩
  intro K hK
  have hKref : IsCompact (kineticSoftStationaryHolder_reflect '' K) :=
    hK.image hReflectCont
  have hqcont : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous (Prod.fst ∘ WithLp.homeomorphProd (2 : ℝ≥0∞)
      (GKEK.Pos d) (GKEK.Pos d))
    exact continuous_fst.comp
      (WithLp.homeomorphProd (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d)).continuous
  have hpcont : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous (Prod.snd ∘ WithLp.ofLp)
    exact continuous_snd.comp
      (WithLp.prod_continuous_ofLp (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d))
  obtain ⟨bq, hbq⟩ := hKref.bddAbove_image
    (f := fun x : GKEK.Phase d => ‖x.q‖) (continuous_norm.comp hqcont).continuousOn
  obtain ⟨bp, hbp⟩ := hKref.bddAbove_image
    (f := fun x : GKEK.Phase d => ‖x.p‖) (continuous_norm.comp hpcont).continuousOn
  obtain ⟨N, hN⟩ := exists_nat_gt (max bq bp)
  have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hN1 : 1 ≤ (N : ℝ) + 1 := by nlinarith
  have hN3 : (N : ℝ) + 1 ≤ ((N : ℝ) + 1) ^ 3 := by
    nlinarith [sq_nonneg ((N : ℝ) + 1), sq_nonneg ((N : ℝ) + 1 - 1)]
  have hKsection (x : GKEK.Phase d) (hx : x ∈ K) :
      kineticSoftStationaryHolder_reflect x ∈
        kineticSoftStationaryHolder_section ((N : ℝ) + 1) := by
    have hxin : kineticSoftStationaryHolder_reflect x ∈
        kineticSoftStationaryHolder_reflect '' K := ⟨x, hx, rfl⟩
    have hq : ‖(kineticSoftStationaryHolder_reflect x).q‖ ≤ bq :=
      hbq ⟨kineticSoftStationaryHolder_reflect x, hxin, rfl⟩
    have hp : ‖(kineticSoftStationaryHolder_reflect x).p‖ ≤ bp :=
      hbp ⟨kineticSoftStationaryHolder_reflect x, hxin, rfl⟩
    have hq' : ‖(kineticSoftStationaryHolder_reflect x).q‖ < (N : ℝ) := by
      exact lt_of_le_of_lt hq (lt_of_le_of_lt (le_max_left bq bp) hN)
    have hp' : ‖(kineticSoftStationaryHolder_reflect x).p‖ < (N : ℝ) := by
      exact lt_of_le_of_lt hp (lt_of_le_of_lt (le_max_right bq bp) hN)
    have hNlt1 : (N : ℝ) < (N : ℝ) + 1 := by linarith
    refine ⟨lt_of_lt_of_le (lt_trans hq' hNlt1) hN3, ?_⟩
    exact lt_trans hp' hNlt1
  let A : ℝ := C N *
    (GKEK.Internal.Cauchy.localLpNorm
        (fun z => h (kineticSoftStationaryHolder_reflect z.2)) 2
        (GKEK.kineticCylinder ((N : ℝ) + 2) (by positivity)
          kineticSoftStationaryHolder_center) +
      GKEK.Internal.Cauchy.localLpNorm
        (fun z => r (kineticSoftStationaryHolder_reflect z.2)) ⊤
        (GKEK.kineticCylinder ((N : ℝ) + 2) (by positivity)
          kineticSoftStationaryHolder_center))
  refine ⟨A, α N, (hprops N).1, ?_⟩
  intro x y hx hy
  have hxS := hKsection x hx
  have hyS := hKsection y hy
  have hxC := kineticSoftStationaryHolder_openSubsetCylinder ((N : ℝ) + 1) (by positivity)
    (kineticSoftStationaryHolder_sectionPoint N ht₀I hxS)
  have hyC := kineticSoftStationaryHolder_openSubsetCylinder ((N : ℝ) + 1) (by positivity)
    (kineticSoftStationaryHolder_sectionPoint N ht₀I hyS)
  have hrepX : hRep.1 x = v N (t₀, kineticSoftStationaryHolder_reflect x) := by
    change f (kineticSoftStationaryHolder_reflect x) = _
    exact hfEqOn N hxS
  have hrepY : hRep.1 y = v N (t₀, kineticSoftStationaryHolder_reflect y) := by
    change f (kineticSoftStationaryHolder_reflect y) = _
    exact hfEqOn N hyS
  have hsliceHolder := (hprops N).2.2.2.2
    (t₀, kineticSoftStationaryHolder_reflect x)
    (t₀, kineticSoftStationaryHolder_reflect y) hxC hyC
  have hnorm : ‖(t₀, kineticSoftStationaryHolder_reflect x) -
      (t₀, kineticSoftStationaryHolder_reflect y)‖ = dist x y := by
    rw [Prod.norm_def]
    simp only [Prod.fst_sub, sub_self, norm_zero, Prod.snd_sub]
    rw [← dist_eq_norm, max_eq_right dist_nonneg]
    exact kineticSoftStationaryHolder_reflectDist x y
  calc
    |hRep.1 x - hRep.1 y| =
        |v N (t₀, kineticSoftStationaryHolder_reflect x) -
          v N (t₀, kineticSoftStationaryHolder_reflect y)| := by rw [hrepX, hrepY]
    _ ≤ C N *
        (GKEK.Internal.Cauchy.localLpNorm
            (fun z => h (kineticSoftStationaryHolder_reflect z.2)) 2
            (GKEK.kineticCylinder ((N : ℝ) + 2) (by positivity)
              kineticSoftStationaryHolder_center) +
          GKEK.Internal.Cauchy.localLpNorm
            (fun z => r (kineticSoftStationaryHolder_reflect z.2)) ⊤
            (GKEK.kineticCylinder ((N : ℝ) + 2) (by positivity)
              kineticSoftStationaryHolder_center)) *
          ‖(t₀, kineticSoftStationaryHolder_reflect x) -
            (t₀, kineticSoftStationaryHolder_reflect y)‖ ^ α N := hsliceHolder
    _ = A * dist x y ^ α N := by rw [hnorm]

end GKEK.Internal.Capacity

end
