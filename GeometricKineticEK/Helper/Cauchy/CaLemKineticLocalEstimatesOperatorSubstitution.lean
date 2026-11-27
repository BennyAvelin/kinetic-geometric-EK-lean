/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.WeakSolutions
public import GeometricKineticEK.Frozen.Defs.projQ
public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution.CompactForceBound
public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution.AdjointFluxConversion
public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution.StationaryLocalIntegrability
public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution.StationaryOrdinaryPairings
public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution.StationaryWeakMomentumGradient

/-!
# Coordinate substitutions for local kinetic estimates
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Laplacian ENNReal NNReal

namespace GKEK.Internal.Cauchy

/-- Configuration reflection used in the coordinate substitutions (the operator substitution step in
the proof of Lemma (ca:lem:kinetic-local-estimates)). -/
def configurationReflection {d : ℕ} (x : Phase d) : Phase d :=
  Phase.mk (-x.q) x.p

/-- Time--phase extension of configuration reflection (the operator substitution step in the proof
of Lemma (ca:lem:kinetic-local-estimates)). -/
def spacetimeConfigurationReflection {d : ℕ} (z : ℝ × Phase d) : ℝ × Phase d :=
  (z.1, configurationReflection z.2)

private def configurationReflectionLinIso (d : ℕ) : Phase d ≃ₗᵢ[ℝ] Phase d :=
  LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.neg ℝ)
    (LinearIsometryEquiv.refl ℝ (Pos d))

private theorem configurationReflectionLinIso_apply {d : ℕ} (x : Phase d) :
    configurationReflectionLinIso d x = configurationReflection x := by
  unfold configurationReflectionLinIso configurationReflection
  rw [LinearIsometryEquiv.withLpProdCongr_apply]
  rfl

private theorem phaseQ_isOpenMap (d : ℕ) :
    IsOpenMap (Phase.q : Phase d → Pos d) := by
  change IsOpenMap
    (Prod.fst ∘ (WithLp.homeomorphProd (2 : ℝ≥0∞) (Pos d) (Pos d)))
  exact IsOpenMap.comp isOpenMap_fst
    (WithLp.homeomorphProd (2 : ℝ≥0∞) (Pos d) (Pos d)).isOpenMap

private theorem phaseQ_continuous (d : ℕ) :
    Continuous (Phase.q : Phase d → Pos d) := by
  change Continuous
    (Prod.fst ∘ (WithLp.homeomorphProd (2 : ℝ≥0∞) (Pos d) (Pos d)))
  exact continuous_fst.comp
    (WithLp.homeomorphProd (2 : ℝ≥0∞) (Pos d) (Pos d)).continuous

private theorem phaseP_continuous (d : ℕ) :
    Continuous (fun x : Phase d => x.p) := by
  change Continuous (Prod.snd ∘ WithLp.ofLp)
  exact continuous_snd.comp
    (WithLp.prod_continuous_ofLp (2 : ℝ≥0∞) (Pos d) (Pos d))

private theorem configurationProjection_open {d : ℕ}
    (D : Set (ℝ × Phase d)) (hD : IsOpen D) :
    IsOpen (Phase.q '' (Prod.snd '' D)) := by
  exact phaseQ_isOpenMap d (Prod.snd '' D) (isOpenMap_snd _ hD)

private theorem measurable_gradient {d : ℕ} (U : Pos d → ℝ) :
    Measurable (gradient U) := by
  change Measurable (fun q => (InnerProductSpace.toDual ℝ (Pos d)).symm
    (fderiv ℝ U q))
  exact (InnerProductSpace.toDual ℝ (Pos d)).symm.continuous.measurable.comp
    (measurable_fderiv ℝ U)

private theorem momentum_norm_bounded_on_compact {d : ℕ}
    (K : Set (ℝ × Phase d)) (hK : IsCompact K) :
    ∃ P : ℝ, ∀ z ∈ K, ‖z.2.p‖ ≤ P := by
  have hpPhase : Continuous (fun x : Phase d => x.p) := by
    change Continuous (Prod.snd ∘ WithLp.ofLp)
    exact continuous_snd.comp
      (WithLp.prod_continuous_ofLp (2 : ℝ≥0∞) (Pos d) (Pos d))
  have hp : Continuous (fun z : ℝ × Phase d => z.2.p) := hpPhase.comp continuous_snd
  obtain ⟨P, hP⟩ := hK.bddAbove_image (continuous_norm.comp hp).continuousOn
  refine ⟨max P 0, fun z hz => ?_⟩
  exact (hP ⟨z, hz, rfl⟩).trans (le_max_left _ _)

private theorem forwardDrift_essentiallyBoundedOn_compact {d : ℕ}
    (D : Set (ℝ × Phase d)) (hD : IsOpen D) (U : Pos d → ℝ) (γ : ℝ)
    (hLip : LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U)
    (K : Set (ℝ × Phase d)) (hK : IsCompact K)
    (hKD : K ⊆ spacetimeConfigurationReflection '' D) :
    GKEK.EssentiallyBoundedVectorOn volume K
      (fun z => -gradient U (-z.2.q) - γ • z.2.p) := by
  let E : Set (Pos d) := Phase.q '' (Prod.snd '' D)
  let Q : Set (Pos d) := (fun z : ℝ × Phase d => -Phase.q z.2) '' K
  have hEopen : IsOpen E := configurationProjection_open D hD
  have hQcompact : IsCompact Q := by
    apply hK.image
    exact continuous_neg.comp ((phaseQ_continuous d).comp continuous_snd)
  have hQE : Q ⊆ E := by
    intro q hq
    rcases hq with ⟨z, hzK, rfl⟩
    rcases hKD hzK with ⟨z₀, hz₀D, hR⟩
    refine ⟨z₀.2, ⟨z₀, hz₀D, rfl⟩, ?_⟩
    have hh' : -Phase.q z₀.2 = Phase.q z.2 := by
      have hh := congrArg (fun w : ℝ × Phase d => Phase.q w.2) hR
      simpa [spacetimeConfigurationReflection, configurationReflection,
        Phase.mk, Phase.q] using hh
    have hq : Phase.q z₀.2 = -Phase.q z.2 := by
      simpa using congrArg (fun q : Pos d => -q) hh'
    change Phase.q z₀.2 = -Phase.q z.2
    exact hq
  obtain ⟨Cgrad, hgrad⟩ :=
    GKEK.Internal.Cauchy.exists_norm_gradient_le_on_compact
      U E Q hEopen hQcompact hQE hLip
  obtain ⟨P, hp⟩ := momentum_norm_bounded_on_compact K hK
  let C : ℝ := (Cgrad : ℝ) + |γ| * P
  have hBmeas : Measurable (fun z : ℝ × Phase d =>
      -gradient U (-z.2.q) - γ • z.2.p) := by
    have hforce : Measurable (fun z : ℝ × Phase d => gradient U (-z.2.q)) :=
      (measurable_gradient U).comp
        (continuous_neg.comp ((phaseQ_continuous d).comp continuous_snd)).measurable
    have hpmeas : Measurable (fun z : ℝ × Phase d => z.2.p) := by
      exact ((phaseP_continuous d).comp continuous_snd).measurable
    exact hforce.neg.sub (hpmeas.const_smul γ)
  have hbound : ∀ z ∈ K,
      ‖-gradient U (-z.2.q) - γ • z.2.p‖ ≤ C := by
    intro z hz
    have hforce : -z.2.q ∈ Q := ⟨z, hz, rfl⟩
    have hgrad' := hgrad (-z.2.q) hforce
    calc
      ‖-gradient U (-z.2.q) - γ • z.2.p‖ ≤
          ‖gradient U (-z.2.q)‖ + ‖γ • z.2.p‖ := by
        calc
          ‖-gradient U (-z.2.q) - γ • z.2.p‖ ≤
              ‖-gradient U (-z.2.q)‖ + ‖γ • z.2.p‖ := norm_sub_le _ _
          _ = ‖gradient U (-z.2.q)‖ + ‖γ • z.2.p‖ := by rw [norm_neg]
      _ = ‖gradient U (-z.2.q)‖ + |γ| * ‖z.2.p‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (Cgrad : ℝ) + |γ| * P := by
        exact add_le_add hgrad' (mul_le_mul_of_nonneg_left (hp z hz) (abs_nonneg γ))
      _ = C := rfl
  unfold GKEK.EssentiallyBoundedVectorOn
  apply memLp_top_of_bound (μ := volume.restrict K) hBmeas.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  exact hbound z hz

private theorem adjointDrift_essentiallyBoundedOn_compact {d : ℕ}
    (D : Set (ℝ × Phase d)) (hD : IsOpen D) (U : Pos d → ℝ) (γ : ℝ)
    (hLip : LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U)
    (K : Set (ℝ × Phase d)) (hK : IsCompact K) (hKD : K ⊆ D) :
    GKEK.EssentiallyBoundedVectorOn volume K
      (fun z => gradient U z.2.q - γ • z.2.p) := by
  let E : Set (Pos d) := Phase.q '' (Prod.snd '' D)
  let Q : Set (Pos d) := Phase.q '' (Prod.snd '' K)
  have hEopen : IsOpen E := configurationProjection_open D hD
  have hQcompact : IsCompact Q := by
    exact (hK.image continuous_snd).image (phaseQ_continuous d)
  have hQE : Q ⊆ E := by
    intro q hq
    rcases hq with ⟨x, hx, rfl⟩
    rcases hx with ⟨z, hzK, rfl⟩
    exact ⟨z.2, ⟨z, hKD hzK, rfl⟩, rfl⟩
  obtain ⟨Cgrad, hgrad⟩ :=
    GKEK.Internal.Cauchy.exists_norm_gradient_le_on_compact
      U E Q hEopen hQcompact hQE hLip
  obtain ⟨P, hp⟩ := momentum_norm_bounded_on_compact K hK
  let C : ℝ := (Cgrad : ℝ) + |γ| * P
  have hBmeas : Measurable (fun z : ℝ × Phase d =>
      gradient U z.2.q - γ • z.2.p) := by
    have hforce : Measurable (fun z : ℝ × Phase d => gradient U z.2.q) :=
      (measurable_gradient U).comp
        ((phaseQ_continuous d).comp continuous_snd).measurable
    have hpmeas : Measurable (fun z : ℝ × Phase d => z.2.p) :=
      ((phaseP_continuous d).comp continuous_snd).measurable
    exact hforce.sub (hpmeas.const_smul γ)
  have hbound : ∀ z ∈ K, ‖gradient U z.2.q - γ • z.2.p‖ ≤ C := by
    intro z hz
    have hforce : z.2.q ∈ Q := ⟨z.2, ⟨z, hz, rfl⟩, rfl⟩
    have hgrad' := hgrad z.2.q hforce
    calc
      ‖gradient U z.2.q - γ • z.2.p‖ ≤
          ‖gradient U z.2.q‖ + ‖γ • z.2.p‖ := norm_sub_le _ _
      _ = ‖gradient U z.2.q‖ + |γ| * ‖z.2.p‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (Cgrad : ℝ) + |γ| * P :=
        add_le_add hgrad' (mul_le_mul_of_nonneg_left (hp z hz) (abs_nonneg γ))
      _ = C := rfl
  unfold GKEK.EssentiallyBoundedVectorOn
  apply memLp_top_of_bound (μ := volume.restrict K) hBmeas.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  exact hbound z hz

private theorem configurationReflection_involutive {d : ℕ} (x : Phase d) :
    configurationReflection (configurationReflection x) = x := by
  simp only [configurationReflection, Phase.mk, Phase.q, Phase.p, neg_neg]

private theorem configurationReflection_volume_preserving (d : ℕ) :
    MeasurePreserving (configurationReflection : Phase d → Phase d) volume volume := by
  have h := LinearIsometryEquiv.measurePreserving (configurationReflectionLinIso d)
  convert h using 1
  exact funext fun x => configurationReflectionLinIso_apply x

private theorem configurationReflection_continuous (d : ℕ) :
    Continuous (configurationReflection : Phase d → Phase d) := by
  exact (configurationReflectionLinIso d).continuous.congr
    (fun x => configurationReflectionLinIso_apply x)

private theorem spacetimeConfigurationReflection_continuous (d : ℕ) :
    Continuous (spacetimeConfigurationReflection : ℝ × Phase d → ℝ × Phase d) := by
  exact Continuous.prodMk continuous_fst
    ((configurationReflection_continuous d).comp continuous_snd)

private theorem configurationReflection_contDiff (d : ℕ) :
    ContDiff ℝ ∞ (configurationReflection : Phase d → Phase d) := by
  have hEq : (configurationReflection : Phase d → Phase d) = configurationReflectionLinIso d := by
    funext x
    exact (configurationReflectionLinIso_apply x).symm
  rw [hEq]
  exact (configurationReflectionLinIso d).contDiff

private theorem spacetimeConfigurationReflection_contDiff (d : ℕ) :
    ContDiff ℝ ∞ (spacetimeConfigurationReflection : ℝ × Phase d → ℝ × Phase d) := by
  change ContDiff ℝ ∞ (fun z : ℝ × Phase d => (z.1, configurationReflection z.2))
  refine contDiff_fst.prodMk ?_
  exact (configurationReflection_contDiff d).comp contDiff_snd

private theorem spacetimeConfigurationReflection_involutive {d : ℕ} (z : ℝ × Phase d) :
    spacetimeConfigurationReflection (spacetimeConfigurationReflection z) = z := by
  simp [spacetimeConfigurationReflection, configurationReflection_involutive]

private def configurationReflectionHomeomorph (d : ℕ) : Phase d ≃ₜ Phase d :=
  Homeomorph.mk
    { toFun := configurationReflection
      invFun := configurationReflection
      left_inv := configurationReflection_involutive
      right_inv := configurationReflection_involutive }
    (configurationReflection_continuous d) (configurationReflection_continuous d)

private def spacetimeConfigurationReflectionHomeomorph (d : ℕ) :
    (ℝ × Phase d) ≃ₜ (ℝ × Phase d) :=
  Homeomorph.mk
    { toFun := spacetimeConfigurationReflection
      invFun := spacetimeConfigurationReflection
      left_inv := spacetimeConfigurationReflection_involutive
      right_inv := spacetimeConfigurationReflection_involutive }
    (spacetimeConfigurationReflection_continuous d)
    (spacetimeConfigurationReflection_continuous d)


private theorem tsupport_comp_spacetimeReflection {d : ℕ} (ψ : ℝ × Phase d → ℝ) :
    tsupport (fun z => ψ (spacetimeConfigurationReflection z)) =
      spacetimeConfigurationReflectionHomeomorph d ⁻¹' tsupport ψ := by
  exact tsupport_comp_eq_preimage ψ (spacetimeConfigurationReflectionHomeomorph d)

private theorem tsupport_comp_phaseReflection {d : ℕ} (φ : Phase d → ℝ) :
    tsupport (fun x => φ (configurationReflection x)) =
      configurationReflectionHomeomorph d ⁻¹' tsupport φ := by
  exact tsupport_comp_eq_preimage φ (configurationReflectionHomeomorph d)

private theorem configReflection_preimage_image {d : ℕ} (D : Set (ℝ × Phase d)) :
    spacetimeConfigurationReflection ⁻¹' (spacetimeConfigurationReflection '' D) = D :=
  Set.preimage_image_eq D (by
    intro x y h
    have hh := congrArg spacetimeConfigurationReflection h
    simpa only [spacetimeConfigurationReflection_involutive] using hh)

private theorem spacetimeReflection_image_eq_preimage {d : ℕ}
    (D : Set (ℝ × Phase d)) :
    spacetimeConfigurationReflection '' D = spacetimeConfigurationReflection ⁻¹' D := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    change spacetimeConfigurationReflection (spacetimeConfigurationReflection y) ∈ D
    simpa only [spacetimeConfigurationReflection_involutive] using hy
  · intro hz
    exact ⟨spacetimeConfigurationReflection z, hz,
      spacetimeConfigurationReflection_involutive z⟩

private theorem phaseReflection_preimage_image {d : ℕ} (D : Set (Phase d)) :
    configurationReflection ⁻¹' (configurationReflection '' D) = D :=
  Set.preimage_image_eq D (by
    intro x y h
    have hh := congrArg configurationReflection h
    simpa only [configurationReflection_involutive] using hh)

private theorem tsupport_comp_spacetimeReflection_image {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (D : Set (ℝ × Phase d))
    (hψ : tsupport ψ ⊆ D) :
    tsupport (fun z => ψ (spacetimeConfigurationReflection z)) ⊆
      spacetimeConfigurationReflection '' D := by
  rw [tsupport_comp_spacetimeReflection]
  intro z hz
  exact ⟨spacetimeConfigurationReflection z, hψ hz,
    spacetimeConfigurationReflection_involutive z⟩

private theorem tsupport_comp_spacetimeReflection_subset {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (D : Set (ℝ × Phase d))
    (hψ : tsupport ψ ⊆ spacetimeConfigurationReflection '' D) :
    tsupport (fun z => ψ (spacetimeConfigurationReflection z)) ⊆ D := by
  rw [tsupport_comp_spacetimeReflection]
  calc
    spacetimeConfigurationReflectionHomeomorph d ⁻¹' tsupport ψ ⊆
        spacetimeConfigurationReflection ⁻¹' (spacetimeConfigurationReflection '' D) :=
      Set.preimage_mono hψ
    _ = D := configReflection_preimage_image D

private theorem tsupport_comp_phaseReflection_image {d : ℕ}
    (φ : Phase d → ℝ) (D : Set (Phase d)) (hφ : tsupport φ ⊆ D) :
    tsupport (fun x => φ (configurationReflection x)) ⊆ configurationReflection '' D := by
  rw [tsupport_comp_phaseReflection]
  intro x hx
  exact ⟨configurationReflection x, hφ hx, configurationReflection_involutive x⟩

private theorem tsupport_comp_phaseReflection_subset {d : ℕ}
    (φ : Phase d → ℝ) (D : Set (Phase d))
    (hφ : tsupport φ ⊆ configurationReflection '' D) :
    tsupport (fun x => φ (configurationReflection x)) ⊆ D := by
  rw [tsupport_comp_phaseReflection]
  calc
    configurationReflectionHomeomorph d ⁻¹' tsupport φ ⊆
        configurationReflection ⁻¹' (configurationReflection '' D) :=
      Set.preimage_mono hφ
    _ = D := phaseReflection_preimage_image D

private theorem smoothCompactTest_reflection {d : ℕ} (ψ : ℝ × Phase d → ℝ)
    (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ) :
    GKEK.IsSmoothCompactTimePhaseTest (fun z => ψ (spacetimeConfigurationReflection z)) := by
  change GKEK.IsTest (fun z => ψ (spacetimeConfigurationReflection z))
  rcases hψ with ⟨hψsmooth, hψcompact⟩
  constructor
  · exact hψsmooth.comp (spacetimeConfigurationReflection_contDiff d)
  · change HasCompactSupport (fun z => ψ (spacetimeConfigurationReflectionHomeomorph d z))
    exact hψcompact.comp_homeomorph (spacetimeConfigurationReflectionHomeomorph d)

private theorem smoothPhaseTest_reflection {d : ℕ} (φ : Phase d → ℝ)
    (hφ : GKEK.IsPhaseTest φ) :
    GKEK.IsPhaseTest (fun x => φ (configurationReflection x)) := by
  rcases hφ with ⟨hφsmooth, hφcompact⟩
  constructor
  · exact hφsmooth.comp (configurationReflection_contDiff d)
  · change HasCompactSupport (fun x => φ (configurationReflectionHomeomorph d x))
    exact hφcompact.comp_homeomorph (configurationReflectionHomeomorph d)

private theorem spacetimeConfigurationReflection_volume_preserving (d : ℕ) :
    MeasurePreserving (spacetimeConfigurationReflection : ℝ × Phase d → ℝ × Phase d)
      (volume.prod volume) (volume.prod volume) := by
  exact MeasurePreserving.id volume |>.prod (configurationReflection_volume_preserving d)

private theorem spacetimeConfigurationReflectionLebesguePreserving (d : ℕ) :
    MeasurePreserving (spacetimeConfigurationReflection : ℝ × Phase d → ℝ × Phase d)
      volume volume := by
  convert spacetimeConfigurationReflection_volume_preserving d using 1

private def configurationReflectionMeasurableEquiv (d : ℕ) : Phase d ≃ᵐ Phase d :=
  MeasurableEquiv.ofInvolutive configurationReflection
    (configurationReflection_involutive) (configurationReflection_continuous d).measurable

private def spacetimeConfigurationReflectionMeasurableEquiv (d : ℕ) :
    (ℝ × Phase d) ≃ᵐ (ℝ × Phase d) :=
  MeasurableEquiv.ofInvolutive spacetimeConfigurationReflection
    (spacetimeConfigurationReflection_involutive)
    (spacetimeConfigurationReflection_continuous d).measurable

private theorem setIntegral_reflection {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (e : α → α) (he : MeasurableEmbedding e)
    (hμ : MeasurePreserving e μ μ) (D : Set α)
    (hD : MeasurableSet D) (f : α → ℝ) :
    ∫ x in D, f (e x) ∂μ = ∫ x in e '' D, f x ∂μ := by
  let A : Set α := e '' D
  have hA : MeasurableSet A := he.measurableSet_image.2 hD
  have hpre : e ⁻¹' A = D := by
    dsimp [A]
    exact Set.preimage_image_eq D he.injective
  calc
    ∫ x in D, f (e x) ∂μ = ∫ x in e ⁻¹' A, f (e x) ∂μ := by
      rw [← hpre]
    _ = ∫ x in A, f x ∂μ := hμ.setIntegral_preimage_emb he f A
    _ = ∫ x in e '' D, f x ∂μ := by rfl

private theorem gradient_neg_comp_local {d : ℕ} (f : Pos d → ℝ) (x : Pos d) :
    gradient (fun q => f (-q)) x = -gradient f (-x) := by
  have hfun : (fun q : Pos d => f (-q)) = fun q => f ((-1 : ℝ) • q) := by
    funext q
    simp
  rw [hfun, gradient, gradient, fderiv_comp_smul]
  simp

private theorem gradient_configurationReflection_comp {d : ℕ}
    (f : ℝ × Phase d → ℝ) (z : ℝ × Phase d) :
    GKEK.gradQ (fun z => f (spacetimeConfigurationReflection z)) z =
      -GKEK.gradQ f (spacetimeConfigurationReflection z) := by
  simp only [GKEK.gradQ]
  exact gradient_neg_comp_local (fun q => f (z.1, Phase.mk q z.2.p)) z.2.q

private theorem gradient_p_configurationReflection_comp {d : ℕ}
    (f : ℝ × Phase d → ℝ) (z : ℝ × Phase d) :
    GKEK.gradP (fun z => f (spacetimeConfigurationReflection z)) z =
      GKEK.gradP f (spacetimeConfigurationReflection z) := by
  rfl

private theorem laplacian_p_configurationReflection_comp {d : ℕ}
    (f : ℝ × Phase d → ℝ) (z : ℝ × Phase d) :
    GKEK.lapP (fun z => f (spacetimeConfigurationReflection z)) z =
      GKEK.lapP f (spacetimeConfigurationReflection z) := by
  rfl

private theorem gradient_configurationReflection_potential {d : ℕ}
    (U : Pos d → ℝ) (q : Pos d) :
    gradient (fun x => U (-x)) q = -gradient U (-q) := by
  exact gradient_neg_comp_local U q

private theorem dT_configurationReflection_comp {d : ℕ} (ψ : ℝ × Phase d → ℝ)
    (z : ℝ × Phase d) :
    GKEK.dT (fun z => ψ (spacetimeConfigurationReflection z)) z =
      GKEK.dT ψ (spacetimeConfigurationReflection z) := by
  rfl

private theorem spacetimeAdjoint_configurationReflection {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (φ : ℝ × Phase d → ℝ)
    (z : ℝ × Phase d) :
    GKEK.spacetimeLebesgueAdjointFor .forward U γ ε
      (fun z => φ (spacetimeConfigurationReflection z)) z =
    GKEK.spacetimeLebesgueAdjointFor .adjoint (fun q => U (-q)) γ ε φ
      (spacetimeConfigurationReflection z) := by
  have hU : gradient (fun q => U (-q)) (-z.2.q) = -gradient U z.2.q := by
    rw [gradient_configurationReflection_potential]
    simp
  simp only [GKEK.spacetimeLebesgueAdjointFor, gradient_configurationReflection_comp,
    gradient_p_configurationReflection_comp, laplacian_p_configurationReflection_comp]
  simp only [spacetimeConfigurationReflection, configurationReflection, Phase.mk,
    Phase.q, Phase.p]
  have hU' := hU
  simp only [Phase.q] at hU'
  rw [hU']
  simp only [inner_neg_left, inner_neg_right, inner_sub_left, inner_add_left,
    inner_smul_left]
  ring

private theorem ordinaryParabolicPairing_configurationReflection {d : ℕ}
    (D : Set (ℝ × Phase d)) (hD : MeasurableSet D) (U : Pos d → ℝ)
    (γ ε : ℝ) (u ψ : ℝ × Phase d → ℝ) :
    GKEK.OrdinaryParabolicTestPairing .forward D U γ ε u
        (fun z => ψ (spacetimeConfigurationReflection z)) =
      GKEK.OrdinaryParabolicTestPairing .adjoint
        (spacetimeConfigurationReflection '' D) (fun q => U (-q)) γ ε
        (fun z => u (spacetimeConfigurationReflection z)) ψ := by
  let R : ℝ × Phase d → ℝ × Phase d := spacetimeConfigurationReflection
  let μ : Measure (ℝ × Phase d) := volume.prod volume
  let F : ℝ × Phase d → ℝ := fun z =>
    u (R z) * (-GKEK.dT ψ z -
      GKEK.spacetimeLebesgueAdjointFor .adjoint (fun q => U (-q)) γ ε ψ z)
  have hR (z : ℝ × Phase d) : R (R z) = z := spacetimeConfigurationReflection_involutive z
  have hIntegrand (z : ℝ × Phase d) :
      u z * (-GKEK.dT (fun z => ψ (R z)) z -
        GKEK.spacetimeLebesgueAdjointFor .forward U γ ε (fun z => ψ (R z)) z) = F (R z) := by
    dsimp [F]
    rw [dT_configurationReflection_comp, spacetimeAdjoint_configurationReflection]
    rw [hR]
  unfold GKEK.OrdinaryParabolicTestPairing
  calc
    ∫ z in D, u z * (-GKEK.dT (fun z => ψ (R z)) z -
        GKEK.spacetimeLebesgueAdjointFor .forward U γ ε (fun z => ψ (R z)) z) ∂μ =
      ∫ z in D, F (R z) ∂μ := by
        apply setIntegral_congr_fun hD
        intro z hz
        exact hIntegrand z
    _ = ∫ z in R '' D, F z ∂μ :=
      setIntegral_reflection spacetimeConfigurationReflection
        (spacetimeConfigurationReflectionMeasurableEquiv d).measurableEmbedding
        (spacetimeConfigurationReflection_volume_preserving d) D hD F
    _ = ∫ z in R '' D, u (R z) *
        (-GKEK.dT ψ z -
          GKEK.spacetimeLebesgueAdjointFor .adjoint (fun q => U (-q)) γ ε ψ z) ∂μ := by
        rfl

private theorem phaseMomentumPartial_configurationReflection {d : ℕ}
    (φ : Phase d → ℝ) (i : Fin d) (x : Phase d) :
    GKEK.phaseMomentumPartial (fun x => φ (configurationReflection x)) i x =
      GKEK.phaseMomentumPartial φ i (configurationReflection x) := by
  rfl

private theorem phaseReflection_image_eq_preimage {d : ℕ} (D : Set (Phase d)) :
    configurationReflection '' D = configurationReflection ⁻¹' D := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa only [Set.mem_preimage, configurationReflection_involutive] using hy
  · intro hx
    refine ⟨configurationReflection x, ?_, configurationReflection_involutive x⟩
    simpa only [Set.mem_preimage] using hx

private theorem locallyMemLp_phaseReflection {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (D : Set (Phase d)) (f : Phase d → E)
    (hf : GKEK.LocallyMemLpOn volume D f) :
    GKEK.LocallyMemLpOn volume (configurationReflection '' D)
      (fun x => f (configurationReflection x)) := by
  intro K hK hKD
  let Kpre : Set (Phase d) := configurationReflection ⁻¹' K
  have hKpre : IsCompact Kpre := by
    change IsCompact (configurationReflection ⁻¹' K)
    rw [← phaseReflection_image_eq_preimage]
    exact hK.image (configurationReflection_continuous d)
  have hKpred : Kpre ⊆ D := by
    intro x hx
    have hxR : configurationReflection x ∈ configurationReflection ⁻¹' D := by
      rw [← phaseReflection_image_eq_preimage D]
      exact hKD hx
    simpa only [Set.mem_preimage, configurationReflection_involutive] using hxR
  have hmem := hf Kpre hKpre hKpred
  have hdouble : configurationReflection ⁻¹' Kpre = K := by
    ext x
    simp [Kpre, configurationReflection_involutive]
  have hpres := (configurationReflection_volume_preserving d).restrict_preimage_emb
    (configurationReflectionMeasurableEquiv d).measurableEmbedding Kpre
  have hpres' : MeasurePreserving configurationReflection (volume.restrict K)
      (volume.restrict Kpre) := by
    convert hpres using 1
    exact congrArg (fun S : Set (Phase d) => volume.restrict S) hdouble.symm
  simpa only [Function.comp_def] using hmem.comp_measurePreserving hpres'

private theorem memLp_phaseReflection {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (D : Set (Phase d)) (f : Phase d → E)
    (hf : MemLp f 2 (volume.restrict D)) :
    MemLp (fun x => f (configurationReflection x))
      2 (volume.restrict (configurationReflection '' D)) := by
  have hpres := (configurationReflection_volume_preserving d).restrict_preimage_emb
    (configurationReflectionMeasurableEquiv d).measurableEmbedding D
  have hpres' : MeasurePreserving configurationReflection
      (volume.restrict (configurationReflection '' D)) (volume.restrict D) := by
    convert hpres using 1
    exact congrArg (fun S : Set (Phase d) => volume.restrict S)
      (phaseReflection_image_eq_preimage D)
  simpa only [Function.comp_def] using hf.comp_measurePreserving hpres'

private theorem locallyIntegrable_phaseReflection {d : ℕ}
    (D : Set (Phase d)) (f : Phase d → ℝ)
    (hf : LocallyIntegrableOn f D volume) :
    LocallyIntegrableOn (fun x => f (configurationReflection x))
      (configurationReflection '' D) volume := by
  intro x hx
  rcases hx with ⟨y, hyD, rfl⟩
  have hpres := configurationReflection_volume_preserving d
  let D' : Set (Phase d) := configurationReflection '' D
  have hmap :=
    (configurationReflectionMeasurableEquiv d).measurableEmbedding.integrableAtFilter_map_iff
      (l := 𝓝[D'] (configurationReflection y)) (μ := volume) (f := f)
  have hset : configurationReflection '' D' = D := by
    dsimp [D']
    rw [Set.image_image]
    ext z
    simp [configurationReflection_involutive]
  have hnhds :
      (𝓝[D'] (configurationReflection y)).map configurationReflection = 𝓝[D] y := by
    have htmp := (configurationReflectionHomeomorph d).isEmbedding.map_nhdsWithin_eq
      D' (configurationReflection y)
    change (𝓝[D'] (configurationReflection y)).map configurationReflection =
      𝓝[configurationReflection '' D'] (configurationReflection (configurationReflection y))
      at htmp
    rw [hset] at htmp
    simpa only [configurationReflection_involutive] using htmp
  have hcomp : IntegrableAtFilter f
      ((𝓝[D'] (configurationReflection y)).map configurationReflection)
      (volume.map configurationReflection) := by
    rw [hpres.map_eq, hnhds]
    exact hf y hyD
  change IntegrableAtFilter (fun x => f (configurationReflection x))
    (𝓝[configurationReflection '' D] (configurationReflection y)) volume
  exact hmap.mp hcomp

private theorem locallyIntegrable_spacetimeReflection {d : ℕ}
    (D : Set (ℝ × Phase d)) (f : ℝ × Phase d → ℝ)
    (hf : LocallyIntegrableOn f D volume) :
    LocallyIntegrableOn (fun z => f (spacetimeConfigurationReflection z))
      (spacetimeConfigurationReflection '' D) volume := by
  intro z hz
  rcases hz with ⟨y, hyD, rfl⟩
  let D' := spacetimeConfigurationReflection '' D
  have hmap :=
    (spacetimeConfigurationReflectionMeasurableEquiv d).measurableEmbedding.integrableAtFilter_map_iff
      (l := 𝓝[D'] (spacetimeConfigurationReflection y)) (μ := volume) (f := f)
  have hset : spacetimeConfigurationReflection '' D' = D := by
    dsimp [D']
    rw [Set.image_image]
    ext z
    simp [spacetimeConfigurationReflection_involutive]
  have hnhds :
      (𝓝[D'] (spacetimeConfigurationReflection y)).map spacetimeConfigurationReflection = 𝓝[D] y := by
    have htmp := (spacetimeConfigurationReflectionHomeomorph d).isEmbedding.map_nhdsWithin_eq
      D' (spacetimeConfigurationReflection y)
    change (𝓝[D'] (spacetimeConfigurationReflection y)).map spacetimeConfigurationReflection =
      𝓝[spacetimeConfigurationReflection '' D']
        (spacetimeConfigurationReflection (spacetimeConfigurationReflection y)) at htmp
    rw [hset] at htmp
    simpa only [spacetimeConfigurationReflection_involutive] using htmp
  have hcomp : IntegrableAtFilter f
      ((𝓝[D'] (spacetimeConfigurationReflection y)).map spacetimeConfigurationReflection)
      (volume.map spacetimeConfigurationReflection) := by
    rw [(spacetimeConfigurationReflectionLebesguePreserving d).map_eq, hnhds]
    exact hf y hyD
  change IntegrableAtFilter (fun z => f (spacetimeConfigurationReflection z))
    (𝓝[spacetimeConfigurationReflection '' D] (spacetimeConfigurationReflection y)) volume
  exact hmap.mp hcomp

private theorem locallyMemLp_spacetimeReflection {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (D : Set (ℝ × Phase d)) (f : ℝ × Phase d → E)
    (hf : GKEK.LocallyMemLpOn volume D f) :
    GKEK.LocallyMemLpOn volume (spacetimeConfigurationReflection '' D)
      (fun z => f (spacetimeConfigurationReflection z)) := by
  intro K hK hKD
  let Kpre : Set (ℝ × Phase d) := spacetimeConfigurationReflection ⁻¹' K
  have hKpre : IsCompact Kpre := by
    change IsCompact (spacetimeConfigurationReflection ⁻¹' K)
    rw [← spacetimeReflection_image_eq_preimage]
    exact hK.image (spacetimeConfigurationReflection_continuous d)
  have hKpred : Kpre ⊆ D := by
    intro z hz
    have hzR : spacetimeConfigurationReflection z ∈
        spacetimeConfigurationReflection ⁻¹' D := by
      rw [← spacetimeReflection_image_eq_preimage D]
      exact hKD hz
    simpa only [Set.mem_preimage, spacetimeConfigurationReflection_involutive] using hzR
  have hmem := hf Kpre hKpre hKpred
  have hdouble : spacetimeConfigurationReflection ⁻¹' Kpre = K := by
    ext z
    simp [Kpre, spacetimeConfigurationReflection_involutive]
  have hpres := (spacetimeConfigurationReflectionLebesguePreserving d).restrict_preimage_emb
    (spacetimeConfigurationReflectionMeasurableEquiv d).measurableEmbedding Kpre
  have hpres' : MeasurePreserving spacetimeConfigurationReflection
      (volume.restrict K) (volume.restrict Kpre) := by
    convert hpres using 1
    exact congrArg (fun S : Set (ℝ × Phase d) => (volume.prod volume).restrict S)
      hdouble.symm
  simpa only [Function.comp_def] using hmem.comp_measurePreserving hpres'

private theorem memLp_spacetimeReflection {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (D : Set (ℝ × Phase d)) (f : ℝ × Phase d → E)
    (hf : MemLp f 2 (volume.restrict D)) :
    MemLp (fun z => f (spacetimeConfigurationReflection z)) 2
      (volume.restrict (spacetimeConfigurationReflection '' D)) := by
  have hpres := (spacetimeConfigurationReflectionLebesguePreserving d).restrict_preimage_emb
    (spacetimeConfigurationReflectionMeasurableEquiv d).measurableEmbedding D
  have hpres' : MeasurePreserving spacetimeConfigurationReflection
      (volume.restrict (spacetimeConfigurationReflection '' D)) (volume.restrict D) := by
    convert hpres using 1
    exact congrArg (fun S : Set (ℝ × Phase d) => (volume.prod volume).restrict S)
      (spacetimeReflection_image_eq_preimage D)
  simpa only [Function.comp_def] using hf.comp_measurePreserving hpres'

private theorem weakMomentumGradientSpacetime_reflection {d : ℕ}
    (D : Set (ℝ × Phase d)) (u : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn D u G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn (spacetimeConfigurationReflection '' D)
      (fun z => u (spacetimeConfigurationReflection z))
      (fun z => G (spacetimeConfigurationReflection z)) := by
  rcases hG with ⟨hD, hGmeas, hUloc, hGloc, hIBP⟩
  unfold GKEK.HasWeakMomentumGradientSpacetimeOn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [spacetimeReflection_image_eq_preimage]
    exact hD.preimage (spacetimeConfigurationReflection_continuous d)
  · have hpres := (spacetimeConfigurationReflectionLebesguePreserving d).restrict_preimage_emb
      (spacetimeConfigurationReflectionMeasurableEquiv d).measurableEmbedding D
    have hpres' : MeasurePreserving spacetimeConfigurationReflection
        (volume.restrict (spacetimeConfigurationReflection '' D)) (volume.restrict D) := by
      convert hpres using 1
      exact congrArg (fun S : Set (ℝ × Phase d) => (volume.prod volume).restrict S)
        (spacetimeReflection_image_eq_preimage D)
    simpa only [Function.comp_def] using hGmeas.comp_measurePreserving hpres'
  · exact locallyMemLp_spacetimeReflection D u hUloc
  · exact locallyMemLp_spacetimeReflection D G hGloc
  · intro ψ hψ hψsupp i
    have hcomp := hIBP (fun z => ψ (spacetimeConfigurationReflection z))
      (smoothCompactTest_reflection ψ hψ)
      (tsupport_comp_spacetimeReflection_subset ψ D hψsupp) i
    have hleft :
        ∫ z in D, u z * GKEK.spacetimeMomentumPartial
            (fun z => ψ (spacetimeConfigurationReflection z)) i z ∂volume =
          ∫ z in D, (fun y => u (spacetimeConfigurationReflection y) *
            GKEK.spacetimeMomentumPartial ψ i y) (spacetimeConfigurationReflection z) ∂volume := by
      apply setIntegral_congr_fun hD.measurableSet
      intro z hz
      change u z * GKEK.spacetimeMomentumPartial
          (fun w => ψ (spacetimeConfigurationReflection w)) i z =
        u (spacetimeConfigurationReflection (spacetimeConfigurationReflection z)) *
          GKEK.spacetimeMomentumPartial ψ i (spacetimeConfigurationReflection z)
      rw [spacetimeConfigurationReflection_involutive]
      rfl
    have hright :
        ∫ z in D, G z i * ψ (spacetimeConfigurationReflection z) ∂volume =
          ∫ z in D, (fun y => G (spacetimeConfigurationReflection y) i * ψ y)
            (spacetimeConfigurationReflection z) ∂volume := by
      apply setIntegral_congr_fun hD.measurableSet
      intro z hz
      simp only [spacetimeConfigurationReflection_involutive]
    have hcompProd :
        ∫ z in D, u z * GKEK.spacetimeMomentumPartial
            (fun z => ψ (spacetimeConfigurationReflection z)) i z ∂(volume.prod volume) =
          -∫ z in D, G z i * ψ (spacetimeConfigurationReflection z)
            ∂(volume.prod volume) := by
      simpa only [Measure.volume_eq_prod] using hcomp
    have hleftProd :
        ∫ z in D, u z * GKEK.spacetimeMomentumPartial
            (fun z => ψ (spacetimeConfigurationReflection z)) i z ∂(volume.prod volume) =
          ∫ z in D, (fun y => u (spacetimeConfigurationReflection y) *
            GKEK.spacetimeMomentumPartial ψ i y) (spacetimeConfigurationReflection z)
            ∂(volume.prod volume) := by
      simpa only [Measure.volume_eq_prod] using hleft
    rw [hleftProd] at hcompProd
    have hleft' :
        ∫ z in D, (fun y => u (spacetimeConfigurationReflection y) *
          GKEK.spacetimeMomentumPartial ψ i y) (spacetimeConfigurationReflection z)
          ∂(volume.prod volume) =
          ∫ z in spacetimeConfigurationReflection '' D, u (spacetimeConfigurationReflection z) *
            GKEK.spacetimeMomentumPartial ψ i z ∂(volume.prod volume) := by
      have href := setIntegral_reflection spacetimeConfigurationReflection
        (spacetimeConfigurationReflectionMeasurableEquiv d).measurableEmbedding
        (spacetimeConfigurationReflection_volume_preserving d) D hD.measurableSet
        (fun y => u (spacetimeConfigurationReflection y) *
          GKEK.spacetimeMomentumPartial ψ i y)
      simpa only [Function.comp_def, spacetimeConfigurationReflection_involutive] using href
    have hright' :
        ∫ z in D, G z i * ψ (spacetimeConfigurationReflection z) ∂(volume.prod volume) =
          ∫ z in spacetimeConfigurationReflection '' D,
            G (spacetimeConfigurationReflection z) i * ψ z ∂(volume.prod volume) := by
      have href := setIntegral_reflection spacetimeConfigurationReflection
        (spacetimeConfigurationReflectionMeasurableEquiv d).measurableEmbedding
        (spacetimeConfigurationReflection_volume_preserving d) D hD.measurableSet
        (fun y => G (spacetimeConfigurationReflection y) i * ψ y)
      simpa only [Function.comp_def, spacetimeConfigurationReflection_involutive] using href
    rw [hleft'] at hcompProd
    rw [hright'] at hcompProd
    simpa only [Function.comp_def, spacetimeConfigurationReflection_involutive,
      Measure.volume_eq_prod] using hcompProd

/-- Configuration reflection carries local weak momentum gradients without a global `L²` bound (the
operator substitution step in the proof of Lemma (ca:lem:kinetic-local-estimates)). -/
theorem kineticLocalEstimatesOperatorSubstitution_phaseWeakGradientReflectionLocal {d : ℕ}
    (D : Set (Phase d)) (w : Phase d → ℝ) (G : Phase d → Pos d)
    (hG : GKEK.HasWeakMomentumGradientOn D w G) :
    GKEK.HasWeakMomentumGradientOn (configurationReflection '' D)
      (fun x => w (configurationReflection x)) (fun x => G (configurationReflection x)) := by
  rcases hG with ⟨hD, hGmeas, hWloc, hGloc, hIBP⟩
  unfold GKEK.HasWeakMomentumGradientOn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [phaseReflection_image_eq_preimage]
    exact hD.preimage (configurationReflection_continuous d)
  · have hpres := (configurationReflection_volume_preserving d).restrict_preimage_emb
      (configurationReflectionMeasurableEquiv d).measurableEmbedding D
    have hpres' : MeasurePreserving configurationReflection
        (volume.restrict (configurationReflection '' D)) (volume.restrict D) := by
      convert hpres using 1
      exact congrArg (fun S : Set (Phase d) => volume.restrict S)
        (phaseReflection_image_eq_preimage D)
    simpa only [Function.comp_def] using hGmeas.comp_measurePreserving hpres'
  · exact locallyMemLp_phaseReflection D w hWloc
  · exact locallyMemLp_phaseReflection D G hGloc
  · intro φ hφ hφsupp i
    have hcomp := hIBP (fun x => φ (configurationReflection x))
      (smoothPhaseTest_reflection φ hφ)
      (tsupport_comp_phaseReflection_subset φ D hφsupp) i
    have hleft :
        ∫ x in D, w x * GKEK.phaseMomentumPartial
            (fun x => φ (configurationReflection x)) i x ∂volume =
          ∫ x in D, (fun y => w (configurationReflection y) *
            GKEK.phaseMomentumPartial φ i y) (configurationReflection x) ∂volume := by
      apply setIntegral_congr_fun hD.measurableSet
      intro x hx
      simp only [phaseMomentumPartial_configurationReflection,
        configurationReflection_involutive]
    have hright :
        ∫ x in D, G x i * φ (configurationReflection x) ∂volume =
          ∫ x in D, (fun y => G (configurationReflection y) i * φ y)
            (configurationReflection x) ∂volume := by
      apply setIntegral_congr_fun hD.measurableSet
      intro x hx
      simp only [configurationReflection_involutive]
    rw [hleft] at hcomp
    rw [setIntegral_reflection configurationReflection
      (configurationReflectionMeasurableEquiv d).measurableEmbedding
      (configurationReflection_volume_preserving d) D hD.measurableSet
      (fun y => w (configurationReflection y) * GKEK.phaseMomentumPartial φ i y)] at hcomp
    rw [hright] at hcomp
    rw [setIntegral_reflection configurationReflection
      (configurationReflectionMeasurableEquiv d).measurableEmbedding
      (configurationReflection_volume_preserving d) D hD.measurableSet
      (fun y => G (configurationReflection y) i * φ y)] at hcomp
    simpa only [Function.comp_def, phaseMomentumPartial_configurationReflection,
      configurationReflection_involutive] using hcomp

private theorem configurationReflection_locallyLipschitzOn {d : ℕ}
    (D : Set (Phase d)) (U : Pos d → ℝ)
    (hLip : LocallyLipschitzOn (GKEK.projQ D) U) :
    LocallyLipschitzOn (GKEK.projQ (configurationReflection '' D))
      (fun q => U (-q)) := by
  let N : Pos d ≃ₗᵢ[ℝ] Pos d := LinearIsometryEquiv.neg ℝ
  let E : Set (Pos d) := GKEK.projQ D
  let E' : Set (Pos d) := GKEK.projQ (configurationReflection '' D)
  have hN (q : Pos d) : N q = -q := rfl
  have hE : E' = N ⁻¹' E := by
    ext q
    constructor
    · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨y, hy, ?_⟩
      simp [hN, configurationReflection, Phase.mk, Phase.q]
    · rintro ⟨y, hy, hq⟩
      have hqval : q = -y.q := by
        have hneg := congrArg (fun x : Pos d => -x) hq
        simpa [N] using hneg.symm
      refine ⟨configurationReflection y, ⟨y, hy, rfl⟩, ?_⟩
      simpa [configurationReflection, Phase.mk, Phase.q] using hqval.symm
  have hEImage : N '' E' = E := by
    rw [hE]
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hq
      refine ⟨N.symm q, ?_, by simp⟩
      simpa using hq
  intro q hq
  have hqE : N q ∈ E := by
    change q ∈ E' at hq
    rw [hE] at hq
    exact hq
  rcases hLip hqE with ⟨K, s, hs, hUs⟩
  let s' : Set (Pos d) := N ⁻¹' s
  have hnhds : (𝓝[E'] q).map N = 𝓝[E] (N q) := by
    let n : Pos d ≃ₜ Pos d := N.toHomeomorph
    have h := n.isEmbedding.map_nhdsWithin_eq E' q
    change (𝓝[E'] q).map N = 𝓝[N '' E'] (N q) at h
    rw [hEImage] at h
    exact h
  have hs' : s' ∈ 𝓝[E'] q := by
    have hsMap : s ∈ (𝓝[E'] q).map N := by rw [hnhds]; exact hs
    simpa [s'] using Filter.mem_map.mp hsMap
  have hNlip : LipschitzOnWith 1 N s' := by
    intro x hx y hy
    exact N.lipschitzWith x y
  have hmaps : MapsTo N s' s := fun _ hx => hx
  have hcomp : LipschitzOnWith (K * 1) (U ∘ N) s' := hUs.comp hNlip hmaps
  refine ⟨K * 1, s', hs', ?_⟩
  simpa [N, Function.comp_def] using hcomp

private theorem spacetimeReflection_locallyLipschitzOn {d : ℕ}
    (D : Set (ℝ × Phase d)) (U : Pos d → ℝ)
    (hLip : LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U) :
    LocallyLipschitzOn
      (Phase.q '' (Prod.snd '' (spacetimeConfigurationReflection '' D)))
      (fun q => U (-q)) := by
  have hphase := configurationReflection_locallyLipschitzOn
    (Prod.snd '' D) U hLip
  apply hphase.mono
  intro q hq
  rcases hq with ⟨x, ⟨z, hz, rfl⟩, rfl⟩
  rcases hz with ⟨y, hy, rfl⟩
  refine ⟨configurationReflection y.2, ?_, ?_⟩
  · exact ⟨y.2, ⟨y, hy, rfl⟩, rfl⟩
  · simp [spacetimeConfigurationReflection, configurationReflection, Phase.q]

private theorem stationaryOrdinaryEquation_lift {d : ℕ}
    {D : Set (Phase d)} (hD : IsOpen D)
    (direction : GKEK.KineticOperatorDirection) (U : Pos d → ℝ)
    (hLip : LocallyLipschitzOn (GKEK.projQ D) U) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (w r : Phase d → ℝ)
    (hEq : GKEK.WeakNegativeGeneratorEquationOn direction D U γ ε w r)
    (I : Set ℝ) (_hI : IsOpen I) :
    ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ I ×ˢ D →
      GKEK.OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε
        (fun z => w z.2) ψ =
      ∫ z in I ×ˢ D, r z.2 * ψ z ∂(volume.prod volume) := by
  intro ψ hψ hψD
  have hSlices := GKEK.Internal.Cauchy.ordinaryParabolicPairing_stationary_eq_integral_slices
    hD direction U hLip γ ε hγ hε w r hEq.2.1 hEq.2.2.1 ψ hψ hψD
  have htime :
      (∫ t in I, GKEK.OrdinaryPhaseTestPairing direction D U γ ε w
        (fun x => ψ (t, x)) ∂volume) =
      ∫ t in I, (∫ x in D, r x * ψ (t, x) ∂volume) ∂volume := by
    apply integral_congr_ae
    filter_upwards [] with t
    exact hEq.2.2.2 (fun x => ψ (t, x)) (hSlices.1 t).1 (hSlices.1 t).2
  calc
    _ = ∫ t in I, GKEK.OrdinaryPhaseTestPairing direction D U γ ε w
          (fun x => ψ (t, x)) ∂volume := hSlices.2.2.2.1
    _ = ∫ t in I, (∫ x in D, r x * ψ (t, x) ∂volume) ∂volume := htime
    _ = ∫ z in I ×ˢ D, r z.2 * ψ z ∂(volume.prod volume) := hSlices.2.2.2.2.symm

private theorem stationaryOrdinaryInequality_lift {d : ℕ}
    {D : Set (Phase d)} (hD : IsOpen D)
    (direction : GKEK.KineticOperatorDirection) (U : Pos d → ℝ)
    (hLip : LocallyLipschitzOn (GKEK.projQ D) U) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (kind : GKEK.DistributionInequalityKind)
    (w r : Phase d → ℝ) (hw : LocallyIntegrableOn w D volume)
    (hr : LocallyIntegrableOn r D volume)
    (hineq : ∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ D →
      (∀ x, 0 ≤ φ x) →
      kind.Holds (GKEK.OrdinaryPhaseTestPairing direction D U γ ε w φ)
        (∫ x in D, r x * φ x ∂volume))
    (I : Set ℝ) (_hI : IsOpen I) :
    ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ I ×ˢ D →
      (∀ z, 0 ≤ ψ z) →
      kind.Holds
        (GKEK.OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε
          (fun z => w z.2) ψ)
        (∫ z in I ×ˢ D, r z.2 * ψ z ∂(volume.prod volume)) := by
  intro ψ hψ hψD hψnonneg
  have hSlices := GKEK.Internal.Cauchy.ordinaryParabolicPairing_stationary_eq_integral_slices
    hD direction U hLip γ ε hγ hε w r hw hr ψ hψ hψD
  cases kind with
  | subsolution =>
      change GKEK.OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε
          (fun z => w z.2) ψ ≤ _
      rw [hSlices.2.2.2.1, hSlices.2.2.2.2]
      apply MeasureTheory.integral_mono_ae hSlices.2.1 hSlices.2.2.1
      filter_upwards [] with t
      exact hineq (fun x => ψ (t, x)) (hSlices.1 t).1 (hSlices.1 t).2
        (fun x => hψnonneg (t, x))
  | supersolution =>
      change GKEK.OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε
          (fun z => w z.2) ψ ≥ _
      rw [hSlices.2.2.2.1, hSlices.2.2.2.2]
      apply MeasureTheory.integral_mono_ae hSlices.2.2.1 hSlices.2.1
      filter_upwards [] with t
      exact hineq (fun x => ψ (t, x)) (hSlices.1 t).1 (hSlices.1 t).2
        (fun x => hψnonneg (t, x))

private theorem phaseAdjoint_configurationReflection {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (φ : Phase d → ℝ) (x : Phase d) :
    GKEK.phaseLebesgueAdjointFor .forward U γ ε
        (fun x => φ (configurationReflection x)) x =
      GKEK.phaseLebesgueAdjointFor .adjoint (fun q => U (-q)) γ ε φ
        (configurationReflection x) := by
  change GKEK.spacetimeLebesgueAdjointFor .forward U γ ε
      (fun z => φ (configurationReflection z.2)) (0, x) =
    GKEK.spacetimeLebesgueAdjointFor .adjoint (fun q => U (-q)) γ ε
      (fun z => φ z.2) (0, configurationReflection x)
  simpa only [spacetimeConfigurationReflection, configurationReflection] using
    spacetimeAdjoint_configurationReflection U γ ε (fun z => φ z.2) (0, x)

private theorem ordinaryPhasePairing_configurationReflection {d : ℕ}
    (D : Set (Phase d)) (hD : MeasurableSet D) (U : Pos d → ℝ)
    (γ ε : ℝ) (w φ : Phase d → ℝ) :
    GKEK.OrdinaryPhaseTestPairing .forward D U γ ε w
        (fun x => φ (configurationReflection x)) =
      GKEK.OrdinaryPhaseTestPairing .adjoint (configurationReflection '' D)
        (fun q => U (-q)) γ ε (fun x => w (configurationReflection x)) φ := by
  let R : Phase d → Phase d := configurationReflection
  let F : Phase d → ℝ := fun x => w (R x) *
    (-GKEK.phaseLebesgueAdjointFor .adjoint (fun q => U (-q)) γ ε φ x)
  have hR (x : Phase d) : R (R x) = x := configurationReflection_involutive x
  have hIntegrand (x : Phase d) :
      w x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε
        (fun x => φ (R x)) x) = F (R x) := by
    dsimp [F]
    rw [phaseAdjoint_configurationReflection, hR]
  unfold GKEK.OrdinaryPhaseTestPairing
  calc
    ∫ x in D, w x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε
        (fun x => φ (R x)) x) ∂volume = ∫ x in D, F (R x) ∂volume := by
      apply setIntegral_congr_fun hD
      intro x hx
      exact hIntegrand x
    _ = ∫ x in R '' D, F x ∂volume :=
      setIntegral_reflection configurationReflection
        (configurationReflectionMeasurableEquiv d).measurableEmbedding
        (configurationReflection_volume_preserving d) D hD F
    _ = ∫ x in R '' D, w (R x) *
        (-GKEK.phaseLebesgueAdjointFor .adjoint (fun q => U (-q)) γ ε φ x) ∂volume := by
      rfl

private theorem phaseSourceIntegral_configurationReflection {d : ℕ}
    (D : Set (Phase d)) (hD : IsOpen D) (r φ : Phase d → ℝ) :
    ∫ x in D, r x * φ (configurationReflection x) ∂volume =
      ∫ x in configurationReflection '' D, r (configurationReflection x) * φ x ∂volume := by
  let R : Phase d → Phase d := configurationReflection
  let F : Phase d → ℝ := fun x => r (R x) * φ x
  have hR (x : Phase d) : R (R x) = x := configurationReflection_involutive x
  calc
    ∫ x in D, r x * φ (R x) ∂volume = ∫ x in D, F (R x) ∂volume := by
      apply setIntegral_congr_fun hD.measurableSet
      intro x hx
      simp [F, hR]
    _ = ∫ x in R '' D, F x ∂volume :=
      setIntegral_reflection configurationReflection
        (configurationReflectionMeasurableEquiv d).measurableEmbedding
        (configurationReflection_volume_preserving d) D hD.measurableSet F
    _ = ∫ x in R '' D, r (R x) * φ x ∂volume := by rfl

private theorem ordinaryPhaseEquation_configurationReflection {d : ℕ}
    (D : Set (Phase d)) (hD : IsOpen D) (U : Pos d → ℝ) (γ ε : ℝ)
    (w r : Phase d → ℝ) :
    ((∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ D →
        GKEK.OrdinaryPhaseTestPairing .forward D U γ ε w φ =
          ∫ x in D, r x * φ x ∂volume) ↔
      ∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ configurationReflection '' D →
        GKEK.OrdinaryPhaseTestPairing .adjoint (configurationReflection '' D)
          (fun q => U (-q)) γ ε (fun x => w (configurationReflection x)) φ =
          ∫ x in configurationReflection '' D,
            r (configurationReflection x) * φ x ∂volume) := by
  constructor
  · intro h φ hφ hsupp
    have hcomp := h (fun x => φ (configurationReflection x))
      (smoothPhaseTest_reflection φ hφ)
      (tsupport_comp_phaseReflection_subset φ D hsupp)
    rw [ordinaryPhasePairing_configurationReflection D hD.measurableSet U γ ε w φ,
      phaseSourceIntegral_configurationReflection D hD r φ] at hcomp
    exact hcomp
  · intro h φ hφ hsupp
    have hcomp := h (fun x => φ (configurationReflection x))
      (smoothPhaseTest_reflection φ hφ)
      (tsupport_comp_phaseReflection_image φ D hsupp)
    have hpair := ordinaryPhasePairing_configurationReflection D hD.measurableSet
      U γ ε w (fun x => φ (configurationReflection x))
    rw [← hpair] at hcomp
    have hsource := phaseSourceIntegral_configurationReflection D hD r
      (fun x => φ (configurationReflection x))
    rw [← hsource] at hcomp
    simpa only [Function.comp_def, configurationReflection_involutive] using hcomp

private theorem ordinaryPhaseInequality_configurationReflection {d : ℕ}
    (kind : GKEK.DistributionInequalityKind) (D : Set (Phase d))
    (hD : IsOpen D) (U : Pos d → ℝ) (γ ε : ℝ)
    (w r : Phase d → ℝ) :
    ((∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ D → (∀ x, 0 ≤ φ x) →
        kind.Holds (GKEK.OrdinaryPhaseTestPairing .forward D U γ ε w φ)
          (∫ x in D, r x * φ x ∂volume)) ↔
      ∀ φ, GKEK.IsPhaseTest φ →
        tsupport φ ⊆ configurationReflection '' D → (∀ x, 0 ≤ φ x) →
        kind.Holds
          (GKEK.OrdinaryPhaseTestPairing .adjoint (configurationReflection '' D)
            (fun q => U (-q)) γ ε (fun x => w (configurationReflection x)) φ)
          (∫ x in configurationReflection '' D,
            r (configurationReflection x) * φ x ∂volume)) := by
  constructor
  · intro h φ hφ hsupp hnonneg
    have hcomp := h (fun x => φ (configurationReflection x))
      (smoothPhaseTest_reflection φ hφ)
      (tsupport_comp_phaseReflection_subset φ D hsupp)
      (fun x => hnonneg (configurationReflection x))
    rw [ordinaryPhasePairing_configurationReflection D hD.measurableSet U γ ε w φ,
      phaseSourceIntegral_configurationReflection D hD r φ] at hcomp
    exact hcomp
  · intro h φ hφ hsupp hnonneg
    have hcomp := h (fun x => φ (configurationReflection x))
      (smoothPhaseTest_reflection φ hφ)
      (tsupport_comp_phaseReflection_image φ D hsupp)
      (fun x => hnonneg (configurationReflection x))
    have hpair := ordinaryPhasePairing_configurationReflection D hD.measurableSet
      U γ ε w (fun x => φ (configurationReflection x))
    rw [← hpair] at hcomp
    have hsource := phaseSourceIntegral_configurationReflection D hD r
      (fun x => φ (configurationReflection x))
    rw [← hsource] at hcomp
    simpa only [Function.comp_def, configurationReflection_involutive] using hcomp

private theorem parabolicSourceIntegral_configurationReflection {d : ℕ}
    (D : Set (ℝ × Phase d)) (hD : IsOpen D) (s ψ : ℝ × Phase d → ℝ) :
    ∫ z in D, s z * ψ (spacetimeConfigurationReflection z) ∂(volume.prod volume) =
      ∫ z in spacetimeConfigurationReflection '' D,
        s (spacetimeConfigurationReflection z) * ψ z ∂(volume.prod volume) := by
  let R : ℝ × Phase d → ℝ × Phase d := spacetimeConfigurationReflection
  let F : ℝ × Phase d → ℝ := fun z => s (R z) * ψ z
  have hR (z : ℝ × Phase d) : R (R z) = z := spacetimeConfigurationReflection_involutive z
  calc
    ∫ z in D, s z * ψ (R z) ∂(volume.prod volume) =
        ∫ z in D, F (R z) ∂(volume.prod volume) := by
      apply setIntegral_congr_fun hD.measurableSet
      intro z hz
      simp [F, hR]
    _ = ∫ z in R '' D, F z ∂(volume.prod volume) :=
      setIntegral_reflection spacetimeConfigurationReflection
        (spacetimeConfigurationReflectionMeasurableEquiv d).measurableEmbedding
        (spacetimeConfigurationReflection_volume_preserving d) D hD.measurableSet F
    _ = ∫ z in R '' D, s (R z) * ψ z ∂(volume.prod volume) := by rfl

private theorem ordinaryParabolicEquation_configurationReflection {d : ℕ}
    (D : Set (ℝ × Phase d)) (hD : IsOpen D) (U : Pos d → ℝ) (γ ε : ℝ)
    (u s : ℝ × Phase d → ℝ) :
    ((∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D →
        GKEK.OrdinaryParabolicTestPairing .forward D U γ ε u ψ =
          ∫ z in D, s z * ψ z ∂(volume.prod volume)) ↔
      ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ →
        tsupport ψ ⊆ spacetimeConfigurationReflection '' D →
        GKEK.OrdinaryParabolicTestPairing .adjoint
          (spacetimeConfigurationReflection '' D) (fun q => U (-q)) γ ε
          (fun z => u (spacetimeConfigurationReflection z)) ψ =
          ∫ z in spacetimeConfigurationReflection '' D,
            s (spacetimeConfigurationReflection z) * ψ z ∂(volume.prod volume)) := by
  constructor
  · intro h ψ hψ hsupp
    have hcomp := h (fun z => ψ (spacetimeConfigurationReflection z))
      (smoothCompactTest_reflection ψ hψ)
      (tsupport_comp_spacetimeReflection_subset ψ D hsupp)
    rw [ordinaryParabolicPairing_configurationReflection D hD.measurableSet U γ ε u ψ,
      parabolicSourceIntegral_configurationReflection D hD s ψ] at hcomp
    exact hcomp
  · intro h ψ hψ hsupp
    have hcomp := h (fun z => ψ (spacetimeConfigurationReflection z))
      (smoothCompactTest_reflection ψ hψ)
      (tsupport_comp_spacetimeReflection_image ψ D hsupp)
    have hpair := ordinaryParabolicPairing_configurationReflection D hD.measurableSet
      U γ ε u (fun z => ψ (spacetimeConfigurationReflection z))
    rw [← hpair] at hcomp
    have hsource := parabolicSourceIntegral_configurationReflection D hD s
      (fun z => ψ (spacetimeConfigurationReflection z))
    rw [← hsource] at hcomp
    simpa only [Function.comp_def, spacetimeConfigurationReflection_involutive] using hcomp

private theorem spacetimeReflection_image_prod {d : ℕ} (I : Set ℝ)
    (D : Set (Phase d)) :
    spacetimeConfigurationReflection '' (I ×ˢ D) =
      I ×ˢ (configurationReflection '' D) := by
  change (Prod.map (fun t : ℝ => t) configurationReflection) '' (I ×ˢ D) = _
  rw [Set.prodMap_image_prod, Set.image_id']

private theorem ordinaryParabolicInequality_configurationReflection {d : ℕ}
    (kind : GKEK.DistributionInequalityKind) (D : Set (ℝ × Phase d))
    (hD : IsOpen D) (U : Pos d → ℝ) (γ ε : ℝ) (u s : ℝ × Phase d → ℝ) :
    ((∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D →
        (∀ z, 0 ≤ ψ z) →
        kind.Holds (GKEK.OrdinaryParabolicTestPairing .forward D U γ ε u ψ)
          (∫ z in D, s z * ψ z ∂(volume.prod volume))) ↔
      ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ →
        tsupport ψ ⊆ spacetimeConfigurationReflection '' D → (∀ z, 0 ≤ ψ z) →
        kind.Holds
          (GKEK.OrdinaryParabolicTestPairing .adjoint
            (spacetimeConfigurationReflection '' D) (fun q => U (-q)) γ ε
            (fun z => u (spacetimeConfigurationReflection z)) ψ)
          (∫ z in spacetimeConfigurationReflection '' D,
            s (spacetimeConfigurationReflection z) * ψ z ∂(volume.prod volume))) := by
  constructor
  · intro h ψ hψ hsupp hnonneg
    have hcomp := h (fun z => ψ (spacetimeConfigurationReflection z))
      (smoothCompactTest_reflection ψ hψ)
      (tsupport_comp_spacetimeReflection_subset ψ D hsupp)
      (fun z => hnonneg (spacetimeConfigurationReflection z))
    rw [ordinaryParabolicPairing_configurationReflection D hD.measurableSet U γ ε u ψ,
      parabolicSourceIntegral_configurationReflection D hD s ψ] at hcomp
    exact hcomp
  · intro h ψ hψ hsupp hnonneg
    have hcomp := h (fun z => ψ (spacetimeConfigurationReflection z))
      (smoothCompactTest_reflection ψ hψ)
      (tsupport_comp_spacetimeReflection_image ψ D hsupp)
      (fun z => hnonneg (spacetimeConfigurationReflection z))
    have hpair := ordinaryParabolicPairing_configurationReflection D hD.measurableSet
      U γ ε u (fun z => ψ (spacetimeConfigurationReflection z))
    rw [← hpair] at hcomp
    have hsource := parabolicSourceIntegral_configurationReflection D hD s
      (fun z => ψ (spacetimeConfigurationReflection z))
    rw [← hsource] at hcomp
    simpa only [Function.comp_def, spacetimeConfigurationReflection_involutive] using hcomp

private theorem operatorSubstitution_forwardEquationConversion {d : ℕ}
    {D : Set (ℝ × Phase d)} (hD : IsOpen D)
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U)
    (u s : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hs : LocallyIntegrableOn s D (volume.prod volume))
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn D u G) :
    ((∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ →
        tsupport ψ ⊆ spacetimeConfigurationReflection '' D →
        GKEK.OrdinaryParabolicTestPairing .forward D U γ ε u
          (fun z => ψ (spacetimeConfigurationReflection z)) =
          ∫ z in D, s z * ψ (spacetimeConfigurationReflection z)
            ∂(volume.prod volume)) ↔
      GKEK.KineticLocalWeakEquation (spacetimeConfigurationReflection '' D) γ ε
        (fun z => -gradient U (-z.2.q) - γ • z.2.p)
        (fun z => s (spacetimeConfigurationReflection z))
        (fun z => u (spacetimeConfigurationReflection z))
        (fun z => G (spacetimeConfigurationReflection z))) := by
  let R : ℝ × Phase d → ℝ × Phase d := spacetimeConfigurationReflection (d := d)
  let Uref : Pos d → ℝ := fun q => U (-q)
  let D' := R '' D
  let u' : ℝ × Phase d → ℝ := fun z => u (R z)
  let s' : ℝ × Phase d → ℝ := fun z => s (R z)
  let G' : ℝ × Phase d → Pos d := fun z => G (R z)
  let B : ℝ × Phase d → Pos d := fun z => gradient Uref z.2.q - γ • z.2.p
  have hs' : LocallyIntegrableOn s' D' volume :=
    locallyIntegrable_spacetimeReflection D s hs
  have hLip' : LocallyLipschitzOn (Phase.q '' (Prod.snd '' D')) Uref := by
    simpa only [D', Uref] using spacetimeReflection_locallyLipschitzOn D U hLip
  have hG' : GKEK.HasWeakMomentumGradientSpacetimeOn D' u' G' := by
    exact weakMomentumGradientSpacetime_reflection D u G hG
  have hconversion :=
    (GKEK.Internal.Cauchy.ordinaryParabolicPairing_adjoint_flux_conversions
      (D := D') Uref γ ε hγ hε hLip' u' s' G' hs' hG').1
  have htransport :
      ((∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D' →
          GKEK.OrdinaryParabolicTestPairing .forward D U γ ε u
            (fun z => ψ (R z)) = ∫ z in D, s z * ψ (R z)
              ∂(volume.prod volume)) ↔
        ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D' →
          GKEK.OrdinaryParabolicTestPairing .adjoint D' Uref γ ε u' ψ =
            ∫ z in D', s' z * ψ z ∂(volume.prod volume)) := by
    constructor
    · intro h ψ hψ hψD
      have hcomp := h ψ hψ hψD
      rw [ordinaryParabolicPairing_configurationReflection D hD.measurableSet
        U γ ε u ψ, parabolicSourceIntegral_configurationReflection D hD s ψ] at hcomp
      exact hcomp
    · intro h ψ hψ hψD
      have hpair := ordinaryParabolicPairing_configurationReflection D
        hD.measurableSet U γ ε u ψ
      have hsource := parabolicSourceIntegral_configurationReflection D hD s ψ
      calc
        GKEK.OrdinaryParabolicTestPairing .forward D U γ ε u (fun z => ψ (R z)) =
            GKEK.OrdinaryParabolicTestPairing .adjoint D' Uref γ ε u' ψ := hpair
        _ = ∫ z in D', s' z * ψ z ∂(volume.prod volume) := h ψ hψ hψD
        _ = ∫ z in D, s z * ψ (R z) ∂(volume.prod volume) := hsource.symm
  have hiff :
      ((∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D' →
          GKEK.OrdinaryParabolicTestPairing .forward D U γ ε u
            (fun z => ψ (R z)) = ∫ z in D, s z * ψ (R z)
              ∂(volume.prod volume)) ↔
        GKEK.KineticLocalWeakEquation D' γ ε B s' u' G') :=
    htransport.trans hconversion
  simpa [R, D', Uref, B, u', s', G', gradient_configurationReflection_potential,
    spacetimeConfigurationReflection, configurationReflection] using hiff

private theorem operatorSubstitution_adjointEquationConversion {d : ℕ}
    {D : Set (ℝ × Phase d)}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U)
    (u s : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hs : LocallyIntegrableOn s D (volume.prod volume))
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn D u G) :
    ((∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D →
        GKEK.OrdinaryParabolicTestPairing .adjoint D U γ ε u ψ =
          ∫ z in D, s z * ψ z ∂(volume.prod volume)) ↔
      GKEK.KineticLocalWeakEquation D γ ε
        (fun z => gradient U z.2.q - γ • z.2.p) s u G) := by
  exact (GKEK.Internal.Cauchy.ordinaryParabolicPairing_adjoint_flux_conversions
    (D := D) U γ ε hγ hε hLip u s G hs hG).1

private theorem operatorSubstitution_fluxInequalityConversions {d : ℕ}
    {D : Set (ℝ × Phase d)} (hD : IsOpen D)
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U)
    (u s : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hs : LocallyIntegrableOn s D (volume.prod volume))
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn D u G)
    (kind : GKEK.DistributionInequalityKind) :
    ((∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ →
        tsupport ψ ⊆ spacetimeConfigurationReflection '' D → (∀ z, 0 ≤ ψ z) →
        kind.Holds
          (GKEK.OrdinaryParabolicTestPairing .forward D U γ ε u
            (fun z => ψ (spacetimeConfigurationReflection z)))
          (∫ z in D, s z * ψ (spacetimeConfigurationReflection z)
            ∂(volume.prod volume)))
      ↔
      (∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ →
        tsupport ψ ⊆ spacetimeConfigurationReflection '' D → (∀ z, 0 ≤ ψ z) →
        kind.Holds
          (-∫ z in spacetimeConfigurationReflection '' D,
            u (spacetimeConfigurationReflection z) * GKEK.kineticTransport ψ z ∂volume)
          (-γ * ε * ∫ z in spacetimeConfigurationReflection '' D,
              inner ℝ (G (spacetimeConfigurationReflection z)) (GKEK.gradP ψ z)
                ∂volume +
            ∫ z in spacetimeConfigurationReflection '' D,
              (inner ℝ ((fun z => -gradient U (-z.2.q) - γ • z.2.p) z)
                (G (spacetimeConfigurationReflection z)) +
                s (spacetimeConfigurationReflection z)) * ψ z ∂volume))) ∧
    ((∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D →
        (∀ z, 0 ≤ ψ z) →
        kind.Holds (GKEK.OrdinaryParabolicTestPairing .adjoint D U γ ε u ψ)
          (∫ z in D, s z * ψ z ∂(volume.prod volume)))
      ↔
      (∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D →
        (∀ z, 0 ≤ ψ z) →
        kind.Holds
          (-∫ z in D, u z * GKEK.kineticTransport ψ z ∂volume)
          (-γ * ε * ∫ z in D, inner ℝ (G z) (GKEK.gradP ψ z) ∂volume +
            ∫ z in D,
              (inner ℝ ((fun z => gradient U z.2.q - γ • z.2.p) z) (G z) + s z) * ψ z
                ∂volume))) := by
  let R : ℝ × Phase d → ℝ × Phase d := spacetimeConfigurationReflection (d := d)
  let D' := R '' D
  let Uref : Pos d → ℝ := fun q => U (-q)
  let u' : ℝ × Phase d → ℝ := fun z => u (R z)
  let s' : ℝ × Phase d → ℝ := fun z => s (R z)
  let G' : ℝ × Phase d → Pos d := fun z => G (R z)
  let Bf : ℝ × Phase d → Pos d := fun z => -gradient U (-z.2.q) - γ • z.2.p
  let Ba : ℝ × Phase d → Pos d := fun z => gradient U z.2.q - γ • z.2.p
  have hs' : LocallyIntegrableOn s' D' volume :=
    locallyIntegrable_spacetimeReflection D s hs
  have hLip' : LocallyLipschitzOn (Phase.q '' (Prod.snd '' D')) Uref := by
    simpa only [D', Uref] using spacetimeReflection_locallyLipschitzOn D U hLip
  have hG' : GKEK.HasWeakMomentumGradientSpacetimeOn D' u' G' :=
    weakMomentumGradientSpacetime_reflection D u G hG
  have hconversion :=
    (GKEK.Internal.Cauchy.ordinaryParabolicPairing_adjoint_flux_conversions
      (D := D') Uref γ ε hγ hε hLip' u' s' G' hs' hG').2
  have hconversion' :
      ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D' →
        (∀ z, 0 ≤ ψ z) →
        (kind.Holds
          (GKEK.OrdinaryParabolicTestPairing .adjoint D' Uref γ ε u' ψ)
          (∫ z in D', s' z * ψ z ∂(volume.prod volume)) ↔
        kind.Holds
          (-∫ z in D', u' z * GKEK.kineticTransport ψ z ∂volume)
          (-γ * ε * ∫ z in D', inner ℝ (G' z) (GKEK.gradP ψ z) ∂volume +
            ∫ z in D', (inner ℝ (Bf z) (G' z) + s' z) * ψ z ∂volume)) := by
    intro ψ hψ hψD hψnonneg
    simpa [Uref, Bf, gradient_configurationReflection_potential] using
      hconversion kind ψ hψ hψD
  constructor
  · constructor
    · intro h ψ hψ hψD hψnonneg
      have hcomp := h ψ hψ hψD hψnonneg
      rw [ordinaryParabolicPairing_configurationReflection D hD.measurableSet
        U γ ε u ψ, parabolicSourceIntegral_configurationReflection D hD s ψ] at hcomp
      exact (hconversion' ψ hψ hψD hψnonneg).mp hcomp
    · intro h ψ hψ hψD hψnonneg
      have hconv := (hconversion' ψ hψ hψD hψnonneg).mpr
        (h ψ hψ hψD hψnonneg)
      have hpair := ordinaryParabolicPairing_configurationReflection D
        hD.measurableSet U γ ε u ψ
      have hsource := parabolicSourceIntegral_configurationReflection D hD s ψ
      rw [hpair, hsource]
      exact hconv
  · constructor
    · intro h ψ hψ hψD hψnonneg
      exact (GKEK.Internal.Cauchy.ordinaryParabolicPairing_adjoint_flux_conversions
        (D := D) U γ ε hγ hε hLip u s G hs hG).2 kind ψ hψ hψD |>.mp
          (h ψ hψ hψD hψnonneg)
    · intro h ψ hψ hψD hψnonneg
      exact (GKEK.Internal.Cauchy.ordinaryParabolicPairing_adjoint_flux_conversions
        (D := D) U γ ε hγ hε hLip u s G hs hG).2 kind ψ hψ hψD |>.mpr
          (h ψ hψ hψD hψnonneg)

private theorem stationary_timeProduct_projQ_lipschitzOn {d : ℕ}
    (I : Set ℝ) (D : Set (Phase d)) (U : Pos d → ℝ)
    (hLip : LocallyLipschitzOn (GKEK.projQ D) U) :
    LocallyLipschitzOn (Phase.q '' (Prod.snd '' (I ×ˢ D))) U := by
  apply hLip.mono
  rintro q ⟨x, ⟨z, hz, rfl⟩, rfl⟩
  exact ⟨z.2, hz.2, rfl⟩

private theorem operatorSubstitution_forwardStationaryKineticLift {d : ℕ}
    (D : Set (Phase d)) (hD : IsOpen D) (U : Pos d → ℝ)
    (hLip : LocallyLipschitzOn (GKEK.projQ D) U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (w r : Phase d → ℝ) (G : Phase d → Pos d)
    (hG : GKEK.HasWeakMomentumGradientOn D w G)
    (hEq : GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε w r)
    (I : Set ℝ) (hI : IsOpen I) :
    GKEK.KineticLocalWeakEquation (I ×ˢ (configurationReflection '' D)) γ ε
      (fun z => -gradient U (-z.2.q) - γ • z.2.p)
      (fun z => r (configurationReflection z.2))
      (fun z => w (configurationReflection z.2))
      (fun z => G (configurationReflection z.2)) := by
  let D' := configurationReflection '' D
  let Uref : Pos d → ℝ := fun q => U (-q)
  let w' : Phase d → ℝ := fun x => w (configurationReflection x)
  let r' : Phase d → ℝ := fun x => r (configurationReflection x)
  let G' : Phase d → Pos d := fun x => G (configurationReflection x)
  have hD' : IsOpen D' := by
    change IsOpen (configurationReflection '' D)
    rw [phaseReflection_image_eq_preimage]
    exact hD.preimage (configurationReflection_continuous d)
  have hEq' : GKEK.WeakNegativeGeneratorEquationOn .adjoint D' Uref γ ε w' r' := by
    rcases hEq with ⟨_, hw, hr, heq⟩
    have heq' := (ordinaryPhaseEquation_configurationReflection D hD U γ ε w r).mp heq
    change IsOpen D' ∧ LocallyIntegrableOn w' D' volume ∧
      LocallyIntegrableOn r' D' volume ∧
      (∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ D' →
        GKEK.OrdinaryPhaseTestPairing .adjoint D' Uref γ ε w' φ =
          ∫ x in D', r' x * φ x ∂volume)
    exact ⟨hD', locallyIntegrable_phaseReflection D w hw,
      locallyIntegrable_phaseReflection D r hr, by
        simpa [D', Uref, w', r', configurationReflection] using heq'⟩
  have hLip' : LocallyLipschitzOn (GKEK.projQ D') Uref := by
    simpa [D', Uref] using configurationReflection_locallyLipschitzOn D U hLip
  have hG' : GKEK.HasWeakMomentumGradientOn D' w' G' := by
    exact kineticLocalEstimatesOperatorSubstitution_phaseWeakGradientReflectionLocal D w G hG
  have hGsp : GKEK.HasWeakMomentumGradientSpacetimeOn (I ×ˢ D')
      (fun z => w' z.2) (fun z => G' z.2) :=
    GKEK.Internal.Cauchy.hasWeakMomentumGradientSpacetimeOn_stationary
      (I := I) (D := D') hI w' G' hG'
  have hOrd := stationaryOrdinaryEquation_lift hD' .adjoint Uref hLip' γ ε hγ hε
    w' r' hEq' I hI
  have hs : LocallyIntegrableOn (fun z : ℝ × Phase d => r' z.2)
      (I ×ˢ D') (volume.prod volume) :=
    GKEK.Internal.Cauchy.locallyIntegrableOn_snd_time_prod r' hEq'.2.2.1
  have hLipsp := stationary_timeProduct_projQ_lipschitzOn I D' Uref hLip'
  have hKinetic :=
    (GKEK.Internal.Cauchy.ordinaryParabolicPairing_adjoint_flux_conversions
      (D := I ×ˢ D') Uref γ ε hγ hε hLipsp
      (fun z => w' z.2) (fun z => r' z.2) (fun z => G' z.2) hs hGsp).1.mp hOrd
  simpa [D', Uref, w', r', G', configurationReflection,
    gradient_configurationReflection_potential] using hKinetic

private theorem operatorSubstitution_adjointStationaryKineticLift {d : ℕ}
    (D : Set (Phase d)) (hD : IsOpen D) (U : Pos d → ℝ)
    (hLip : LocallyLipschitzOn (GKEK.projQ D) U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (w r : Phase d → ℝ) (G : Phase d → Pos d)
    (hG : GKEK.HasWeakMomentumGradientOn D w G)
    (hEq : GKEK.WeakNegativeGeneratorEquationOn .adjoint D U γ ε w r)
    (I : Set ℝ) (hI : IsOpen I) :
    GKEK.KineticLocalWeakEquation (I ×ˢ D) γ ε
      (fun z => gradient U z.2.q - γ • z.2.p)
      (fun z => r z.2) (fun z => w z.2) (fun z => G z.2) := by
  have hGsp : GKEK.HasWeakMomentumGradientSpacetimeOn (I ×ˢ D)
      (fun z => w z.2) (fun z => G z.2) :=
    GKEK.Internal.Cauchy.hasWeakMomentumGradientSpacetimeOn_stationary
      (I := I) (D := D) hI w G hG
  have hOrd := stationaryOrdinaryEquation_lift hD .adjoint U hLip γ ε hγ hε
    w r hEq I hI
  have hs : LocallyIntegrableOn (fun z : ℝ × Phase d => r z.2)
      (I ×ˢ D) (volume.prod volume) :=
    GKEK.Internal.Cauchy.locallyIntegrableOn_snd_time_prod r hEq.2.2.1
  have hLipsp := stationary_timeProduct_projQ_lipschitzOn I D U hLip
  exact (GKEK.Internal.Cauchy.ordinaryParabolicPairing_adjoint_flux_conversions
    (D := I ×ˢ D) U γ ε hγ hε hLipsp (fun z => w z.2) (fun z => r z.2)
    (fun z => G z.2) hs hGsp).1.mp hOrd

private theorem operatorSubstitution_forwardStationaryInequalityLift {d : ℕ}
    (kind : GKEK.DistributionInequalityKind) (D : Set (Phase d))
    (hD : IsOpen D) (U : Pos d → ℝ)
    (hLip : LocallyLipschitzOn (GKEK.projQ D) U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (w r : Phase d → ℝ) (hw : LocallyIntegrableOn w D volume)
    (hr : LocallyIntegrableOn r D volume)
    (hineq : ∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ D →
      (∀ x, 0 ≤ φ x) →
      kind.Holds (GKEK.OrdinaryPhaseTestPairing .forward D U γ ε w φ)
        (∫ x in D, r x * φ x ∂volume))
    (I : Set ℝ) (hI : IsOpen I) :
    ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ →
      tsupport ψ ⊆ I ×ˢ (configurationReflection '' D) → (∀ z, 0 ≤ ψ z) →
      kind.Holds
        (GKEK.OrdinaryParabolicTestPairing .adjoint
          (I ×ˢ (configurationReflection '' D)) (fun q => U (-q)) γ ε
          (fun z => w (configurationReflection z.2)) ψ)
        (∫ z in I ×ˢ (configurationReflection '' D),
          r (configurationReflection z.2) * ψ z ∂(volume.prod volume)) := by
  let D' := configurationReflection '' D
  let Uref : Pos d → ℝ := fun q => U (-q)
  let w' : Phase d → ℝ := fun x => w (configurationReflection x)
  let r' : Phase d → ℝ := fun x => r (configurationReflection x)
  have hD' : IsOpen D' := by
    change IsOpen (configurationReflection '' D)
    rw [phaseReflection_image_eq_preimage]
    exact hD.preimage (configurationReflection_continuous d)
  have hLip' : LocallyLipschitzOn (GKEK.projQ D') Uref := by
    simpa [D', Uref] using configurationReflection_locallyLipschitzOn D U hLip
  have hw' : LocallyIntegrableOn w' D' volume :=
    locallyIntegrable_phaseReflection D w hw
  have hr' : LocallyIntegrableOn r' D' volume :=
    locallyIntegrable_phaseReflection D r hr
  have hineq' :=
    (ordinaryPhaseInequality_configurationReflection kind D hD U γ ε w r).mp hineq
  intro ψ hψ hψD hψnonneg
  exact stationaryOrdinaryInequality_lift hD' .adjoint Uref hLip' γ ε hγ hε
    kind w' r' hw' hr' hineq' I hI ψ hψ hψD hψnonneg

private theorem operatorSubstitution_adjointStationaryInequalityLift {d : ℕ}
    (kind : GKEK.DistributionInequalityKind) (D : Set (Phase d))
    (hD : IsOpen D) (U : Pos d → ℝ)
    (hLip : LocallyLipschitzOn (GKEK.projQ D) U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (w r : Phase d → ℝ) (hw : LocallyIntegrableOn w D volume)
    (hr : LocallyIntegrableOn r D volume)
    (hineq : ∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ D →
      (∀ x, 0 ≤ φ x) →
      kind.Holds (GKEK.OrdinaryPhaseTestPairing .adjoint D U γ ε w φ)
        (∫ x in D, r x * φ x ∂volume))
    (I : Set ℝ) (hI : IsOpen I) :
    ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ I ×ˢ D →
      (∀ z, 0 ≤ ψ z) →
      kind.Holds
        (GKEK.OrdinaryParabolicTestPairing .adjoint (I ×ˢ D) U γ ε
          (fun z => w z.2) ψ)
        (∫ z in I ×ˢ D, r z.2 * ψ z ∂(volume.prod volume)) := by
  intro ψ hψ hψD hψnonneg
  exact stationaryOrdinaryInequality_lift hD .adjoint U hLip γ ε hγ hε
    kind w r hw hr hineq I hI ψ hψ hψD hψnonneg

/-- Reflection transfers the forward ordinary parabolic equation to the adjoint equation (the
operator substitution step in the proof of Lemma (ca:lem:kinetic-local-estimates)). -/
theorem kineticLocalEstimatesOperatorSubstitution_parabolicEquationReflection {d : ℕ}
    (D : Set (ℝ × Phase d)) (hD : IsOpen D) (U : Pos d → ℝ) (γ ε : ℝ)
    (_hγ : 0 < γ) (_hε : 0 < ε)
    (_hLip : LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U)
    (u s : ℝ × Phase d → ℝ)
    (_hu : LocallyIntegrableOn u D (volume.prod volume))
    (_hs : LocallyIntegrableOn s D (volume.prod volume)) :
    ((∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D →
        GKEK.OrdinaryParabolicTestPairing .forward D U γ ε u ψ =
          ∫ z in D, s z * ψ z ∂(volume.prod volume)) ↔
      ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ →
        tsupport ψ ⊆ spacetimeConfigurationReflection '' D →
        GKEK.OrdinaryParabolicTestPairing .adjoint
          (spacetimeConfigurationReflection '' D) (fun q => U (-q)) γ ε
          (fun z => u (spacetimeConfigurationReflection z)) ψ =
          ∫ z in spacetimeConfigurationReflection '' D,
            s (spacetimeConfigurationReflection z) * ψ z ∂(volume.prod volume)) :=
  ordinaryParabolicEquation_configurationReflection D hD U γ ε u s

/-- Reflection transfers nonnegative ordinary parabolic inequalities between the forward and adjoint
pairings (the operator substitution step in the proof of Lemma (ca:lem:kinetic-local-estimates)). -/
theorem kineticLocalEstimatesOperatorSubstitution_parabolicInequalityReflection {d : ℕ}
    (kind : GKEK.DistributionInequalityKind) (D : Set (ℝ × Phase d))
    (hD : IsOpen D) (U : Pos d → ℝ) (γ ε : ℝ)
    (_hγ : 0 < γ) (_hε : 0 < ε)
    (_hLip : LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U)
    (u s : ℝ × Phase d → ℝ)
    (_hu : LocallyIntegrableOn u D (volume.prod volume))
    (_hs : LocallyIntegrableOn s D (volume.prod volume)) :
    ((∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D →
        (∀ z, 0 ≤ ψ z) →
        kind.Holds (GKEK.OrdinaryParabolicTestPairing .forward D U γ ε u ψ)
          (∫ z in D, s z * ψ z ∂(volume.prod volume))) ↔
      ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ →
        tsupport ψ ⊆ spacetimeConfigurationReflection '' D →
        (∀ z, 0 ≤ ψ z) →
        kind.Holds
          (GKEK.OrdinaryParabolicTestPairing .adjoint
            (spacetimeConfigurationReflection '' D) (fun q => U (-q)) γ ε
            (fun z => u (spacetimeConfigurationReflection z)) ψ)
          (∫ z in spacetimeConfigurationReflection '' D,
            s (spacetimeConfigurationReflection z) * ψ z ∂(volume.prod volume))) :=
  ordinaryParabolicInequality_configurationReflection kind D hD U γ ε u s

/-- Configuration reflection transfers the stationary forward equation to the reflected adjoint
equation (the operator substitution step in the proof of Lemma (ca:lem:kinetic-local-estimates)). -/
theorem kineticLocalEstimatesOperatorSubstitution_phaseEquationReflection {d : ℕ}
    (D : Set (Phase d)) (hD : IsOpen D) (U : Pos d → ℝ) (γ ε : ℝ)
    (_hγ : 0 < γ) (_hε : 0 < ε)
    (_hLip : LocallyLipschitzOn (GKEK.projQ D) U)
    (w r : Phase d → ℝ) (_hw : LocallyIntegrableOn w D volume)
    (_hr : LocallyIntegrableOn r D volume) :
    ((∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ D →
        GKEK.OrdinaryPhaseTestPairing .forward D U γ ε w φ =
          ∫ x in D, r x * φ x ∂volume) ↔
      ∀ φ, GKEK.IsPhaseTest φ →
        tsupport φ ⊆ configurationReflection '' D →
        GKEK.OrdinaryPhaseTestPairing .adjoint (configurationReflection '' D)
          (fun q => U (-q)) γ ε (fun x => w (configurationReflection x)) φ =
          ∫ x in configurationReflection '' D,
            r (configurationReflection x) * φ x ∂volume) :=
  ordinaryPhaseEquation_configurationReflection D hD U γ ε w r

/-- The stationary weak generator equation is equivalent to the reflected adjoint equation (the
operator substitution step in the proof of Lemma (ca:lem:kinetic-local-estimates)). -/
theorem kineticLocalEstimatesOperatorSubstitution_stationaryEquationReflection {d : ℕ}
    (D : Set (Phase d)) (hD : IsOpen D) (U : Pos d → ℝ)
    (γ ε : ℝ) (_hγ : 0 < γ) (_hε : 0 < ε)
    (_hLip : LocallyLipschitzOn (GKEK.projQ D) U) (w r : Phase d → ℝ) :
    (GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε w r ↔
      GKEK.WeakNegativeGeneratorEquationOn .adjoint
        (configurationReflection '' D) (fun q => U (-q)) γ ε
        (fun x => w (configurationReflection x))
        (fun x => r (configurationReflection x))) := by
  constructor
  · intro h
    rcases h with ⟨hopen, hw, hr, heq⟩
    refine ⟨?_, locallyIntegrable_phaseReflection D w hw,
      locallyIntegrable_phaseReflection D r hr, ?_⟩
    · rw [phaseReflection_image_eq_preimage]
      exact hopen.preimage (configurationReflection_continuous d)
    · exact (ordinaryPhaseEquation_configurationReflection D hD U γ ε w r).mp heq
  · intro h
    rcases h with ⟨hopen, hw, hr, heq⟩
    have hD' : IsOpen (configurationReflection '' D) := by
      rw [phaseReflection_image_eq_preimage]
      exact hD.preimage (configurationReflection_continuous d)
    have hImage : configurationReflection '' (configurationReflection '' D) = D := by
      rw [Set.image_image]
      ext x
      simp [configurationReflection_involutive]
    have hwback : LocallyIntegrableOn w D volume := by
      have hback := locallyIntegrable_phaseReflection
        (configurationReflection '' D) (fun x => w (configurationReflection x)) hw
      simpa only [hImage, Function.comp_def, configurationReflection_involutive] using hback
    have hrback : LocallyIntegrableOn r D volume := by
      have hback := locallyIntegrable_phaseReflection
        (configurationReflection '' D) (fun x => r (configurationReflection x)) hr
      simpa only [hImage, Function.comp_def, configurationReflection_involutive] using hback
    have hEqBack :=
      (ordinaryPhaseEquation_configurationReflection D hD U γ ε w r).mpr heq
    exact ⟨hD, hwback, hrback, hEqBack⟩

/-- Configuration reflection preserves the weak momentum-gradient class and global local-domain `L²`
membership (the operator substitution step in the proof of Lemma (ca:lem:kinetic-local-estimates)).
-/
theorem kineticLocalEstimatesOperatorSubstitution_phaseWeakGradientReflection {d : ℕ}
    (D : Set (Phase d)) (w : Phase d → ℝ) (G : Phase d → Pos d)
    (hG : GKEK.HasWeakMomentumGradientOn D w G)
    (hGmem : MemLp G 2 (volume.restrict D)) :
    GKEK.HasWeakMomentumGradientOn (configurationReflection '' D)
      (fun x => w (configurationReflection x))
      (fun x => G (configurationReflection x)) ∧
      MemLp (fun x => G (configurationReflection x)) 2
        (volume.restrict (configurationReflection '' D)) := by
  exact ⟨kineticLocalEstimatesOperatorSubstitution_phaseWeakGradientReflectionLocal D w G hG,
    memLp_phaseReflection D G hGmem⟩

/-- Spacetime configuration reflection preserves the weak momentum-gradient class and global
local-domain `L²` membership (the operator substitution step in the proof of Lemma
(ca:lem:kinetic-local-estimates)). -/
theorem kineticLocalEstimatesOperatorSubstitution_spacetimeWeakGradientReflection {d : ℕ}
    (D : Set (ℝ × Phase d)) (u : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn D u G)
    (hGmem : MemLp G 2 (volume.restrict D)) :
    GKEK.HasWeakMomentumGradientSpacetimeOn (spacetimeConfigurationReflection '' D)
      (fun z => u (spacetimeConfigurationReflection z))
      (fun z => G (spacetimeConfigurationReflection z)) ∧
      MemLp (fun z => G (spacetimeConfigurationReflection z)) 2
        (volume.restrict (spacetimeConfigurationReflection '' D)) := by
  exact ⟨weakMomentumGradientSpacetime_reflection D u G hG,
    memLp_spacetimeReflection D G hGmem⟩

/-- Time-product domains commute with configuration reflection in the ordinary equation pairing (the
operator substitution step in the proof of Lemma (ca:lem:kinetic-local-estimates)). -/
theorem kineticLocalEstimatesOperatorSubstitution_timeProductEquationReflection {d : ℕ}
    (D : Set (Phase d)) (hD : IsOpen D) (I : Set ℝ) (hI : IsOpen I)
    (U : Pos d → ℝ) (γ ε : ℝ) (_hγ : 0 < γ) (_hε : 0 < ε)
    (_hLip : LocallyLipschitzOn (GKEK.projQ D) U)
    (u s : ℝ × Phase d → ℝ)
    (_hu : LocallyIntegrableOn u (I ×ˢ D) (volume.prod volume))
    (_hs : LocallyIntegrableOn s (I ×ˢ D) (volume.prod volume)) :
    ((∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ I ×ˢ D →
        GKEK.OrdinaryParabolicTestPairing .forward (I ×ˢ D) U γ ε u ψ =
          ∫ z in I ×ˢ D, s z * ψ z ∂(volume.prod volume)) ↔
      ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ →
        tsupport ψ ⊆ I ×ˢ (configurationReflection '' D) →
        GKEK.OrdinaryParabolicTestPairing .adjoint
          (I ×ˢ (configurationReflection '' D)) (fun q => U (-q)) γ ε
          (fun z => u (z.1, configurationReflection z.2)) ψ =
          ∫ z in I ×ˢ (configurationReflection '' D),
            s (z.1, configurationReflection z.2) * ψ z ∂(volume.prod volume)) := by
  have hEq := ordinaryParabolicEquation_configurationReflection
    (I ×ˢ D) (hI.prod hD) U γ ε u s
  rw [spacetimeReflection_image_prod] at hEq
  simpa [spacetimeConfigurationReflection] using hEq

/-- Both prescribed kinetic drifts are essentially bounded on compact subsets of their respective
domains (the operator substitution step in the proof of Lemma (ca:lem:kinetic-local-estimates)). -/
theorem kineticLocalEstimatesOperatorSubstitution_compactDriftBounds {d : ℕ}
    (D : Set (ℝ × Phase d)) (hD : IsOpen D) (U : Pos d → ℝ)
    (γ : ℝ) (hLip : LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U) :
    (∀ K : Set (ℝ × Phase d), IsCompact K →
      K ⊆ (fun z : ℝ × Phase d => (z.1, Phase.mk (-z.2.q) z.2.p)) '' D →
      GKEK.EssentiallyBoundedVectorOn volume K
        (fun z => -gradient U (-z.2.q) - γ • z.2.p)) ∧
    (∀ K : Set (ℝ × Phase d), IsCompact K → K ⊆ D →
      GKEK.EssentiallyBoundedVectorOn volume K
        (fun z => gradient U z.2.q - γ • z.2.p)) := by
  constructor
  · intro K hK hKD
    exact forwardDrift_essentiallyBoundedOn_compact D hD U γ hLip K hK hKD
  · intro K hK hKD
    exact adjointDrift_essentiallyBoundedOn_compact D hD U γ hLip K hK hKD

/-- Proves the full operator substitution package used by kinetic local estimates (the operator
substitution step in the proof of Lemma (ca:lem:kinetic-local-estimates)). -/
theorem kineticLocalEstimatesOperatorSubstitution {d : ℕ} (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) : let Rq : ℝ × Phase d → ℝ × Phase d := fun z => (z.1, Phase.mk (-z.2.q) z.2.p); let Rphase : Phase d → Phase d := fun x => Phase.mk (-x.q) x.p; let Uref : Pos d → ℝ := fun q => U (-q); let Bforward : ℝ × Phase d → Pos d := fun z => -gradient U (-z.2.q) - γ • z.2.p; let Badjoint : ℝ × Phase d → Pos d := fun z => gradient U z.2.q - γ • z.2.p; ((∀ D : Set (ℝ × Phase d), IsOpen D → LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U → ∀ u s : ℝ × Phase d → ℝ, LocallyIntegrableOn u D (volume.prod volume) → LocallyIntegrableOn s D (volume.prod volume) → ((∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D → GKEK.OrdinaryParabolicTestPairing .forward D U γ ε u ψ = ∫ z in D, s z * ψ z ∂(volume.prod volume)) ↔ ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ Rq '' D → GKEK.OrdinaryParabolicTestPairing .adjoint (Rq '' D) Uref γ ε (fun z => u (Rq z)) ψ = ∫ z in Rq '' D, s (Rq z) * ψ z ∂(volume.prod volume))) ∧ (∀ kind : GKEK.DistributionInequalityKind, ∀ D : Set (ℝ × Phase d), IsOpen D → LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U → ∀ u s : ℝ × Phase d → ℝ, LocallyIntegrableOn u D (volume.prod volume) → LocallyIntegrableOn s D (volume.prod volume) → ((∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D → (∀ z, 0 ≤ ψ z) → kind.Holds (GKEK.OrdinaryParabolicTestPairing .forward D U γ ε u ψ) (∫ z in D, s z * ψ z ∂(volume.prod volume))) ↔ ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ Rq '' D → (∀ z, 0 ≤ ψ z) → kind.Holds (GKEK.OrdinaryParabolicTestPairing .adjoint (Rq '' D) Uref γ ε (fun z => u (Rq z)) ψ) (∫ z in Rq '' D, s (Rq z) * ψ z ∂(volume.prod volume)))) ∧ (∀ D : Set (Phase d), IsOpen D → LocallyLipschitzOn (GKEK.projQ D) U → ∀ w r : Phase d → ℝ, LocallyIntegrableOn w D volume → LocallyIntegrableOn r D volume → ((∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ D → GKEK.OrdinaryPhaseTestPairing .forward D U γ ε w φ = ∫ x in D, r x * φ x ∂volume) ↔ ∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ Rphase '' D → GKEK.OrdinaryPhaseTestPairing .adjoint (Rphase '' D) Uref γ ε (fun x => w (Rphase x)) φ = ∫ x in Rphase '' D, r (Rphase x) * φ x ∂volume)) ∧ (∀ D : Set (Phase d), ∀ w : Phase d → ℝ, ∀ G : Phase d → Pos d, HasWeakMomentumGradientOn D w G → MemLp G 2 (volume.restrict D) → HasWeakMomentumGradientOn (Rphase '' D) (fun x => w (Rphase x)) (fun x => G (Rphase x)) ∧ MemLp (fun x => G (Rphase x)) 2 (volume.restrict (Rphase '' D))) ∧ (∀ D : Set (Phase d), IsOpen D → LocallyLipschitzOn (GKEK.projQ D) U → ∀ I : Set ℝ, IsOpen I → ∀ u s : ℝ × Phase d → ℝ, LocallyIntegrableOn u (I ×ˢ D) (volume.prod volume) → LocallyIntegrableOn s (I ×ˢ D) (volume.prod volume) → ((∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ I ×ˢ D → GKEK.OrdinaryParabolicTestPairing .forward (I ×ˢ D) U γ ε u ψ = ∫ z in I ×ˢ D, s z * ψ z ∂(volume.prod volume)) ↔ ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ I ×ˢ (Rphase '' D) → GKEK.OrdinaryParabolicTestPairing .adjoint (I ×ˢ (Rphase '' D)) Uref γ ε (fun (z : ℝ × Phase d) => u (z.1, Rphase z.2)) ψ = ∫ z in I ×ˢ (Rphase '' D), s (z.1, Rphase z.2) * ψ z ∂(volume.prod volume))) ∧ (∀ D : Set (ℝ × Phase d), IsOpen D → LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U → ∀ u s : ℝ × Phase d → ℝ, ∀ G : ℝ × Phase d → Pos d, LocallyIntegrableOn u D (volume.prod volume) → LocallyIntegrableOn s D (volume.prod volume) → HasWeakMomentumGradientSpacetimeOn D u G → ((∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ Rq '' D → GKEK.OrdinaryParabolicTestPairing .forward D U γ ε u (fun z => ψ (Rq z)) = ∫ z in D, s z * ψ (Rq z) ∂(volume.prod volume)) ↔ GKEK.KineticLocalWeakEquation (Rq '' D) γ ε Bforward (fun z => s (Rq z)) (fun z => u (Rq z)) (fun z => G (Rq z))) ∧ ((∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D → GKEK.OrdinaryParabolicTestPairing .adjoint D U γ ε u ψ = ∫ z in D, s z * ψ z ∂(volume.prod volume)) ↔ GKEK.KineticLocalWeakEquation D γ ε Badjoint s u G)) ∧ (∀ D : Set (Phase d), IsOpen D → LocallyLipschitzOn (GKEK.projQ D) U → ∀ w r : Phase d → ℝ, LocallyIntegrableOn w D volume → LocallyIntegrableOn r D volume → (GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε w r ↔ GKEK.WeakNegativeGeneratorEquationOn .adjoint (Rphase '' D) Uref γ ε (fun x => w (Rphase x)) (fun x => r (Rphase x))) ∧ (∀ D : Set (ℝ × Phase d), IsOpen D → LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U → (∀ K : Set (ℝ × Phase d), IsCompact K → K ⊆ Rq '' D → EssentiallyBoundedVectorOn volume K Bforward) ∧ (∀ K : Set (ℝ × Phase d), IsCompact K → K ⊆ D → EssentiallyBoundedVectorOn volume K Badjoint)) ∧ (∀ D : Set (ℝ × Phase d), IsOpen D → LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U → ∀ (u : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d), HasWeakMomentumGradientSpacetimeOn D u G → MemLp G 2 (volume.restrict D) → HasWeakMomentumGradientSpacetimeOn (Rq '' D) (fun z => u (Rq z)) (fun z => G (Rq z)) ∧ MemLp (fun z => G (Rq z)) 2 (volume.restrict (Rq '' D))) ∧ (∀ kind : GKEK.DistributionInequalityKind, ∀ D : Set (ℝ × Phase d), IsOpen D → LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U → ∀ u s : ℝ × Phase d → ℝ, ∀ G : ℝ × Phase d → Pos d, LocallyIntegrableOn u D (volume.prod volume) → LocallyIntegrableOn s D (volume.prod volume) → HasWeakMomentumGradientSpacetimeOn D u G → ((∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ Rq '' D → (∀ z, 0 ≤ ψ z) → kind.Holds (GKEK.OrdinaryParabolicTestPairing .forward D U γ ε u (fun z => ψ (Rq z))) (∫ z in D, s z * ψ (Rq z) ∂(volume.prod volume))) ↔ ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ Rq '' D → (∀ z, 0 ≤ ψ z) → kind.Holds (-∫ z in Rq '' D, u (Rq z) * kineticTransport ψ z ∂volume) (-γ * ε * ∫ z in Rq '' D, inner ℝ (G (Rq z)) (gradP ψ z) ∂volume + ∫ z in Rq '' D, (inner ℝ (Bforward z) (G (Rq z)) + s (Rq z)) * ψ z ∂volume)) ∧ ((∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D → (∀ z, 0 ≤ ψ z) → kind.Holds (GKEK.OrdinaryParabolicTestPairing .adjoint D U γ ε u ψ) (∫ z in D, s z * ψ z ∂(volume.prod volume))) ↔ ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D → (∀ z, 0 ≤ ψ z) → kind.Holds (-∫ z in D, u z * kineticTransport ψ z ∂volume) (-γ * ε * ∫ z in D, inner ℝ (G z) (gradP ψ z) ∂volume + ∫ z in D, (inner ℝ (Badjoint z) (G z) + s z) * ψ z ∂volume))) ∧ (∀ D : Set (Phase d), IsOpen D → LocallyLipschitzOn (GKEK.projQ D) U → ∀ w r : Phase d → ℝ, ∀ G : Phase d → Pos d, HasWeakMomentumGradientOn D w G → GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε w r → ∀ I : Set ℝ, IsOpen I → GKEK.KineticLocalWeakEquation (I ×ˢ (Rphase '' D)) γ ε Bforward (fun z => r (Rphase z.2)) (fun z => w (Rphase z.2)) (fun z => G (Rphase z.2))) ∧ (∀ D : Set (Phase d), IsOpen D → ∀ w r : Phase d → ℝ, ∀ G : Phase d → Pos d, HasWeakMomentumGradientOn D w G → LocallyLipschitzOn (GKEK.projQ D) U → GKEK.WeakNegativeGeneratorEquationOn .adjoint D U γ ε w r → ∀ I : Set ℝ, IsOpen I → GKEK.KineticLocalWeakEquation (I ×ˢ D) γ ε Badjoint (fun z => r z.2) (fun z => w z.2) (fun z => G z.2))) ∧ (∀ D : Set (Phase d), IsOpen D → LocallyLipschitzOn (GKEK.projQ D) U → ∀ w : Phase d → ℝ, ∀ G : Phase d → Pos d, HasWeakMomentumGradientOn D w G → GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε w (fun _ => 0) → ∀ I : Set ℝ, IsOpen I → GKEK.KineticLocalWeakEquation (I ×ˢ (Rphase '' D)) γ ε Bforward (fun _ => 0) (fun z => w (Rphase z.2)) (fun z => G (Rphase z.2))) ∧ (∀ D : Set (Phase d), IsOpen D → LocallyLipschitzOn (GKEK.projQ D) U → ∀ w : Phase d → ℝ, ∀ G : Phase d → Pos d, HasWeakMomentumGradientOn D w G → GKEK.WeakNegativeGeneratorEquationOn .adjoint D U γ ε w (fun _ => 0) → ∀ I : Set ℝ, IsOpen I → GKEK.KineticLocalWeakEquation (I ×ˢ D) γ ε Badjoint (fun _ => 0) (fun z => w z.2) (fun z => G z.2)) ∧ (∀ kind : GKEK.DistributionInequalityKind, ∀ D : Set (Phase d), IsOpen D → LocallyLipschitzOn (GKEK.projQ D) U → ∀ w r : Phase d → ℝ, LocallyIntegrableOn w D volume → LocallyIntegrableOn r D volume → (∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ D → (∀ x, 0 ≤ φ x) → kind.Holds (GKEK.OrdinaryPhaseTestPairing .forward D U γ ε w φ) (∫ x in D, r x * φ x ∂volume)) → ∀ I : Set ℝ, IsOpen I → ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ I ×ˢ (Rphase '' D) → (∀ z, 0 ≤ ψ z) → kind.Holds (GKEK.OrdinaryParabolicTestPairing .adjoint (I ×ˢ (Rphase '' D)) Uref γ ε (fun z => w (Rphase z.2)) ψ) (∫ z in I ×ˢ (Rphase '' D), r (Rphase z.2) * ψ z ∂(volume.prod volume))) ∧ (∀ kind : GKEK.DistributionInequalityKind, ∀ D : Set (Phase d), IsOpen D → LocallyLipschitzOn (GKEK.projQ D) U → ∀ w r : Phase d → ℝ, LocallyIntegrableOn w D volume → LocallyIntegrableOn r D volume → (∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ D → (∀ x, 0 ≤ φ x) → kind.Holds (GKEK.OrdinaryPhaseTestPairing .adjoint D U γ ε w φ) (∫ x in D, r x * φ x ∂volume)) → ∀ I : Set ℝ, IsOpen I → ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ I ×ˢ D → (∀ z, 0 ≤ ψ z) → kind.Holds (GKEK.OrdinaryParabolicTestPairing .adjoint (I ×ˢ D) U γ ε (fun z => w z.2) ψ) (∫ z in I ×ˢ D, r z.2 * ψ z ∂(volume.prod volume)))) := by
  refine ⟨?_, ?_⟩
  · intro D hD hLip u s hu hs
    exact kineticLocalEstimatesOperatorSubstitution_parabolicEquationReflection
      D hD U γ ε hγ hε hLip u s hu hs
  · refine ⟨?_, ?_⟩
    · intro kind D hD hLip u s hu hs
      exact kineticLocalEstimatesOperatorSubstitution_parabolicInequalityReflection
        kind D hD U γ ε hγ hε hLip u s hu hs
    · refine ⟨?_, ?_⟩
      · intro D hD hLip w r hw hr
        exact kineticLocalEstimatesOperatorSubstitution_phaseEquationReflection
          D hD U γ ε hγ hε hLip w r hw hr
      · refine ⟨?_, ?_⟩
        · intro D w G hG hGmem
          exact kineticLocalEstimatesOperatorSubstitution_phaseWeakGradientReflection D w G hG hGmem
        · refine ⟨?_, ?_⟩
          · intro D hD hLip I hI u s hu hs
            exact kineticLocalEstimatesOperatorSubstitution_timeProductEquationReflection
              D hD I hI U γ ε hγ hε hLip u s hu hs
          · refine ⟨?_, ?_⟩
            · intro D hD hLip u s G hu hs hG
              constructor
              · exact operatorSubstitution_forwardEquationConversion hD U γ ε hγ hε hLip u s G hs hG
              · exact operatorSubstitution_adjointEquationConversion U γ ε hγ hε hLip u s G hs hG
            · refine ⟨?_, ?_⟩
              · intro D hD hLip w r hw hr
                constructor
                · exact kineticLocalEstimatesOperatorSubstitution_stationaryEquationReflection
                    D hD U γ ε hγ hε hLip w r
                · refine ⟨?_, ?_⟩
                  · intro D hD hLip
                    exact kineticLocalEstimatesOperatorSubstitution_compactDriftBounds D hD U γ hLip
                  · refine ⟨?_, ?_⟩
                    · intro D hD hLip u G hG hGmem
                      exact kineticLocalEstimatesOperatorSubstitution_spacetimeWeakGradientReflection D u G hG hGmem
                    · refine ⟨?_, ?_⟩
                      · intro kind D hD hLip u s G hu hs hG
                        exact operatorSubstitution_fluxInequalityConversions hD U γ ε hγ hε hLip u s G hs hG kind
                      · refine ⟨?_, ?_⟩
                        · intro D hD hLip w r G hG hEq I hI
                          exact operatorSubstitution_forwardStationaryKineticLift D hD U hLip γ ε hγ hε w r G hG hEq I hI
                        · intro D hD w r G hG hLip hEq I hI
                          exact operatorSubstitution_adjointStationaryKineticLift D hD U hLip γ ε hγ hε w r G hG hEq I hI
              · refine ⟨?_, ?_⟩
                · intro D hD hLip w G hG hEq I hI
                  exact operatorSubstitution_forwardStationaryKineticLift D hD U hLip γ ε hγ hε w (fun _ => 0) G hG hEq I hI
                · refine ⟨?_, ?_⟩
                  · intro D hD hLip w G hG hEq I hI
                    exact operatorSubstitution_adjointStationaryKineticLift D hD U hLip γ ε hγ hε w (fun _ => 0) G hG hEq I hI
                  · refine ⟨?_, ?_⟩
                    · intro kind D hD hLip w r hw hr hineq I hI
                      exact operatorSubstitution_forwardStationaryInequalityLift kind D hD U hLip γ ε hγ hε w r hw hr hineq I hI
                    · intro kind D hD hLip w r hw hr hineq I hI
                      exact operatorSubstitution_adjointStationaryInequalityLift kind D hD U hLip γ ε hγ hε w r hw hr hineq I hI

end GKEK.Internal.Cauchy

end
