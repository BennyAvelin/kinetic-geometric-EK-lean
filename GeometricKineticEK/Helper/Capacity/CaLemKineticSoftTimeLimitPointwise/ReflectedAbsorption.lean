/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution

/-! # Reflection of the absorbed spacetime equation -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace GKEK.Internal.Capacity

private def kineticSoftReflectedAbsorptionPhaseIso (d : ℕ) :
    GKEK.Phase d ≃ₗᵢ[ℝ] GKEK.Phase d :=
  LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.neg ℝ)
    (LinearIsometryEquiv.refl ℝ (GKEK.Pos d))

private theorem kineticSoftReflectedAbsorptionPhaseIso_apply {d : ℕ}
    (x : GKEK.Phase d) :
    kineticSoftReflectedAbsorptionPhaseIso d x =
      GKEK.Internal.Cauchy.configurationReflection x := by
  unfold kineticSoftReflectedAbsorptionPhaseIso
  rw [LinearIsometryEquiv.withLpProdCongr_apply]
  rfl

private theorem kineticSoftReflectedAbsorptionReflectionContinuous (d : ℕ) :
    Continuous
      (GKEK.Internal.Cauchy.spacetimeConfigurationReflection :
        ℝ × GKEK.Phase d → ℝ × GKEK.Phase d) := by
  have hPhase : Continuous
      (GKEK.Internal.Cauchy.configurationReflection :
        GKEK.Phase d → GKEK.Phase d) :=
    (kineticSoftReflectedAbsorptionPhaseIso d).continuous.congr
      (fun x => kineticSoftReflectedAbsorptionPhaseIso_apply x)
  exact Continuous.prodMk continuous_fst (hPhase.comp continuous_snd)

private theorem kineticSoftReflectedAbsorptionReflectionContDiff (d : ℕ) :
    ContDiff ℝ ∞
      (GKEK.Internal.Cauchy.spacetimeConfigurationReflection :
        ℝ × GKEK.Phase d → ℝ × GKEK.Phase d) := by
  have hPhase : ContDiff ℝ ∞
      (GKEK.Internal.Cauchy.configurationReflection :
        GKEK.Phase d → GKEK.Phase d) := by
    have hEq :
        (GKEK.Internal.Cauchy.configurationReflection :
          GKEK.Phase d → GKEK.Phase d) = kineticSoftReflectedAbsorptionPhaseIso d := by
      funext x
      exact (kineticSoftReflectedAbsorptionPhaseIso_apply x).symm
    rw [hEq]
    exact (kineticSoftReflectedAbsorptionPhaseIso d).contDiff
  change ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
    (z.1, GKEK.Internal.Cauchy.configurationReflection z.2))
  exact contDiff_fst.prodMk (hPhase.comp contDiff_snd)

private theorem kineticSoftReflectedAbsorptionReflectionInvolutive {d : ℕ}
    (z : ℝ × GKEK.Phase d) :
    GKEK.Internal.Cauchy.spacetimeConfigurationReflection
        (GKEK.Internal.Cauchy.spacetimeConfigurationReflection z) = z := by
  simp only [GKEK.Internal.Cauchy.spacetimeConfigurationReflection,
    GKEK.Internal.Cauchy.configurationReflection, GKEK.Phase.mk,
    GKEK.Phase.q, GKEK.Phase.p, neg_neg]

private def kineticSoftReflectedAbsorptionReflectionHomeomorph (d : ℕ) :
    (ℝ × GKEK.Phase d) ≃ₜ (ℝ × GKEK.Phase d) :=
  Homeomorph.mk
    { toFun := GKEK.Internal.Cauchy.spacetimeConfigurationReflection
      invFun := GKEK.Internal.Cauchy.spacetimeConfigurationReflection
      left_inv := kineticSoftReflectedAbsorptionReflectionInvolutive
      right_inv := kineticSoftReflectedAbsorptionReflectionInvolutive }
    (kineticSoftReflectedAbsorptionReflectionContinuous d)
    (kineticSoftReflectedAbsorptionReflectionContinuous d)

private theorem kineticSoftReflectedAbsorptionTest_comp {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ)
    (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ) :
    GKEK.IsSmoothCompactTimePhaseTest
      (fun z => ψ (GKEK.Internal.Cauchy.spacetimeConfigurationReflection z)) := by
  change GKEK.IsTest
    (fun z => ψ (GKEK.Internal.Cauchy.spacetimeConfigurationReflection z))
  rcases hψ with ⟨hSmooth, hCompact⟩
  refine ⟨hSmooth.comp (kineticSoftReflectedAbsorptionReflectionContDiff d), ?_⟩
  change HasCompactSupport
    (fun z => ψ (kineticSoftReflectedAbsorptionReflectionHomeomorph d z))
  exact hCompact.comp_homeomorph
    (kineticSoftReflectedAbsorptionReflectionHomeomorph d)

private theorem kineticSoftReflectedAbsorptionTest_comp_support {d : ℕ}
    (D : Set (ℝ × GKEK.Phase d))
    (ψ : ℝ × GKEK.Phase d → ℝ)
    (hψ : tsupport ψ ⊆
      GKEK.Internal.Cauchy.spacetimeConfigurationReflection '' D) :
    tsupport (fun z => ψ (GKEK.Internal.Cauchy.spacetimeConfigurationReflection z)) ⊆ D := by
  have hInj : Function.Injective
      (GKEK.Internal.Cauchy.spacetimeConfigurationReflection :
        ℝ × GKEK.Phase d → ℝ × GKEK.Phase d) := by
    intro x y hxy
    calc
      x = GKEK.Internal.Cauchy.spacetimeConfigurationReflection
          (GKEK.Internal.Cauchy.spacetimeConfigurationReflection x) :=
        (kineticSoftReflectedAbsorptionReflectionInvolutive x).symm
      _ = GKEK.Internal.Cauchy.spacetimeConfigurationReflection
          (GKEK.Internal.Cauchy.spacetimeConfigurationReflection y) := by rw [hxy]
      _ = y := kineticSoftReflectedAbsorptionReflectionInvolutive y
  change tsupport
    (ψ ∘ kineticSoftReflectedAbsorptionReflectionHomeomorph d) ⊆ D
  rw [tsupport_comp_eq_preimage ψ (kineticSoftReflectedAbsorptionReflectionHomeomorph d)]
  calc
    (kineticSoftReflectedAbsorptionReflectionHomeomorph d) ⁻¹' tsupport ψ ⊆
        GKEK.Internal.Cauchy.spacetimeConfigurationReflection ⁻¹'
          (GKEK.Internal.Cauchy.spacetimeConfigurationReflection '' D) :=
      Set.preimage_mono hψ
    _ = D := Set.preimage_image_eq D hInj

set_option linter.style.haveILetI false in
private theorem kineticSoftReflectedAbsorption_locallyIntegrable
    {d : ℕ} (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D)
    (w : ℝ × GKEK.Phase d → ℝ)
    (hw : GKEK.LocallyMemLpOn volume D w) :
    LocallyIntegrableOn w D (volume.prod volume) := by
  have hwVol : LocallyIntegrableOn w D volume := by
    rw [MeasureTheory.locallyIntegrableOn_iff hD.isLocallyClosed]
    intro K hKD hK
    let instKineticSoftReflectedAbsorptionFiniteRestrict :
        IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa using hK.measure_lt_top⟩
    letI := instKineticSoftReflectedAbsorptionFiniteRestrict
    exact (hw K hK hKD).integrable (by norm_num)
  simpa only [Measure.volume_eq_prod] using hwVol

/-- The absorbed equation and compact drift bound survive configuration reflection (the time limit
pointwise step in the proof of Lemma (ca:lem:kinetic-soft)). -/
theorem kinetic_soft_reflected_absorption {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hUlip : LocallyLipschitz U)
    (c w : ℝ × GKEK.Phase d → ℝ) (H : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hs : LocallyIntegrableOn (fun z => -c z * w z)
      (Ioi 0 ×ˢ Set.univ) (volume.prod volume))
    (hH : GKEK.HasWeakMomentumGradientSpacetimeOn (Ioi 0 ×ˢ Set.univ) w H)
    (heq : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ →
      tsupport ψ ⊆ Ioi 0 ×ˢ Set.univ →
      GKEK.OrdinaryParabolicTestPairing .forward (Ioi 0 ×ˢ Set.univ)
        U γ ε w ψ =
        ∫ z in Ioi 0 ×ˢ Set.univ, (-c z * w z) * ψ z ∂(volume.prod volume)) :
    let R := GKEK.Internal.Cauchy.spacetimeConfigurationReflection (d := d)
    let B : ℝ × GKEK.Phase d → GKEK.Pos d :=
      fun z => -gradient U (-z.2.q) - γ • z.2.p
    GKEK.KineticLocalWeakEquation (Ioi 0 ×ˢ Set.univ) γ ε B
      (fun z => -c (R z) * w (R z)) (w ∘ R) (H ∘ R) ∧
    ∀ K : Set (ℝ × GKEK.Phase d), IsCompact K →
      K ⊆ Ioi 0 ×ˢ Set.univ →
      GKEK.EssentiallyBoundedVectorOn volume K B := by
  let D : Set (ℝ × GKEK.Phase d) := Ioi 0 ×ˢ Set.univ
  let R : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d :=
    GKEK.Internal.Cauchy.spacetimeConfigurationReflection
  let B : ℝ × GKEK.Phase d → GKEK.Pos d :=
    fun z => -gradient U (-z.2.q) - γ • z.2.p
  have hDopen : IsOpen D := isOpen_Ioi.prod isOpen_univ
  have hRinvol : ∀ z, R (R z) = z := by
    exact kineticSoftReflectedAbsorptionReflectionInvolutive
  have hRimage : R '' D = D := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨by simpa [R, GKEK.Internal.Cauchy.spacetimeConfigurationReflection] using hy.1,
        trivial⟩
    · intro hz
      refine ⟨R z, ⟨?_, trivial⟩, hRinvol z⟩
      simpa [R, GKEK.Internal.Cauchy.spacetimeConfigurationReflection] using hz.1
  have hProjection : GKEK.Phase.q '' (Prod.snd '' D) = Set.univ := by
    ext q
    constructor
    · intro _
      exact Set.mem_univ q
    · intro _
      refine ⟨GKEK.Phase.mk q 0, ⟨((1 : ℝ), GKEK.Phase.mk q 0), ?_, rfl⟩, ?_⟩
      · simp [D]
      · rfl
  have hUlipOn : LocallyLipschitzOn (GKEK.Phase.q '' (Prod.snd '' D)) U := by
    rw [hProjection]
    exact (locallyLipschitzOn_univ).2 hUlip
  have hwloc : LocallyIntegrableOn w D (volume.prod volume) :=
    kineticSoftReflectedAbsorption_locallyIntegrable D hDopen w hH.2.2.1
  have hconverted :=
    (GKEK.Internal.Cauchy.kineticLocalEstimatesOperatorSubstitution
      U γ ε hγ hε).2.2.2.2.2.1 D hDopen hUlipOn w (fun z => -c z * w z)
        H hwloc hs hH
  have htestEquation :
      ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ →
        tsupport ψ ⊆ R '' D →
        GKEK.OrdinaryParabolicTestPairing .forward D U γ ε w
          (fun z => ψ (R z)) =
          ∫ z in D, (-c z * w z) * ψ (R z) ∂(volume.prod volume) := by
    intro ψ hψ hψsupport
    have hψR := kineticSoftReflectedAbsorptionTest_comp ψ hψ
    have hψRsupport : tsupport (fun z => ψ (R z)) ⊆ D := by
      simpa only [R] using
        (kineticSoftReflectedAbsorptionTest_comp_support D ψ (by simpa only [R] using hψsupport))
    simpa only [R] using heq (fun z => ψ (R z)) hψR hψRsupport
  have hkineticReflected := hconverted.1.mp htestEquation
  have hkinetic : GKEK.KineticLocalWeakEquation D γ ε B
      (fun z => -c (R z) * w (R z)) (w ∘ R) (H ∘ R) := by
    rw [← hRimage]
    change GKEK.KineticLocalWeakEquation
      ((fun z : ℝ × GKEK.Phase d => (z.1, GKEK.Phase.mk (-z.2.q) z.2.p)) '' D)
      γ ε (fun z => -gradient U (-z.2.q) - γ • z.2.p)
      (fun z => -c (z.1, GKEK.Phase.mk (-z.2.q) z.2.p) *
        w (z.1, GKEK.Phase.mk (-z.2.q) z.2.p))
      (fun z => w (z.1, GKEK.Phase.mk (-z.2.q) z.2.p))
      (fun z => H (z.1, GKEK.Phase.mk (-z.2.q) z.2.p))
    exact hkineticReflected
  have hdriftBounds :=
    GKEK.Internal.Cauchy.kineticLocalEstimatesOperatorSubstitution_compactDriftBounds
      D hDopen U γ hUlipOn
  refine ⟨hkinetic, ?_⟩
  intro K hK hKD
  have hKD' : K ⊆ R '' D := by
    simpa only [hRimage] using hKD
  simpa only [B, R, GKEK.Internal.Cauchy.spacetimeConfigurationReflection] using
    hdriftBounds.1 K hK hKD'

end GKEK.Internal.Capacity

end
