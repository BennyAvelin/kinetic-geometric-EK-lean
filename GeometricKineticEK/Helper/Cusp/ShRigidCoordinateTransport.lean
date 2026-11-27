/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs
public import GeometricKineticEK.Helper.Cusp.ShRigidCoordinateTransportMomentumGradient
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolution
public import GeometricKineticEK.Foundations.WeakSolutions
public import GeometricKineticEK.Frozen.Defs.gibbs
public import GeometricKineticEK.Frozen.Defs.hitTime

/-! # Transport under rigid phase-space coordinates -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Laplacian

namespace GKEK.Internal.Cusp

private noncomputable def cuspRigidCoordinateTransportPhaseLinear (d : ℕ)
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) :
    Phase d ≃ₗᵢ[ℝ] Phase d :=
  LinearIsometryEquiv.withLpProdCongr 2 O O

private noncomputable def cuspRigidCoordinateTransportPhaseShift (d : ℕ)
    (q₀ : Pos d) : Phase d :=
  Phase.mk q₀ 0

private noncomputable def cuspRigidPositionAffine {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) : Pos d ≃ᵃⁱ[ℝ] Pos d :=
  O.toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.vaddConst ℝ (-O q₀))

private theorem cuspRigidPositionAffine_apply {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ q : Pos d) :
    cuspRigidPositionAffine O q₀ q = O (q - q₀) := by
  change (AffineIsometryEquiv.vaddConst ℝ (-O q₀)) (O q) = _
  rw [AffineIsometryEquiv.coe_vaddConst]
  rw [O.map_sub]
  rfl

private theorem cuspRigidPositionAffine_symm_apply {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ q : Pos d) :
    (cuspRigidPositionAffine O q₀).symm q = O.symm q + q₀ := by
  change O.toAffineIsometryEquiv.symm
    ((AffineIsometryEquiv.vaddConst ℝ (-O q₀)).symm q) = _
  rw [AffineIsometryEquiv.coe_vaddConst_symm]
  simp only [vsub_eq_sub, sub_neg_eq_add]
  change O.toAffineIsometryEquiv.symm (q + O q₀) = _
  apply O.injective
  calc
    O (O.toAffineIsometryEquiv.symm (q + O q₀)) =
        O.toAffineIsometryEquiv (O.toAffineIsometryEquiv.symm (q + O q₀)) := rfl
    _ = q + O q₀ := O.toAffineIsometryEquiv.apply_symm_apply _
    _ = O (O.symm q + q₀) := by simp [map_add]

private noncomputable def cuspRigidCoordinateTransportPhaseMap {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    Phase d → Phase d :=
  fun x => cuspRigidCoordinateTransportPhaseLinear d O
    (x - cuspRigidCoordinateTransportPhaseShift d q₀)

private noncomputable def cuspRigidCoordinateTransportPhaseMapInv {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    Phase d → Phase d :=
  fun x => (cuspRigidCoordinateTransportPhaseLinear d O).symm x +
    cuspRigidCoordinateTransportPhaseShift d q₀

private theorem cuspRigidCoordinateTransportPhaseMap_apply {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d)
    (q₀ : Pos d) (x : Phase d) :
    cuspRigidCoordinateTransportPhaseMap O q₀ x = Phase.mk (O (x.q - q₀)) (O x.p) := by
  simp [cuspRigidCoordinateTransportPhaseMap, cuspRigidCoordinateTransportPhaseLinear,
    cuspRigidCoordinateTransportPhaseShift, Phase.mk,
    Phase.q, Phase.p, LinearIsometryEquiv.withLpProdCongr_apply]

private theorem cuspRigidCoordinateTransportPhaseMapInv_apply {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d)
    (q₀ : Pos d) (x : Phase d) :
    cuspRigidCoordinateTransportPhaseMapInv O q₀ x =
      Phase.mk (O.symm x.q + q₀) (O.symm x.p) := by
  simp only [cuspRigidCoordinateTransportPhaseMapInv,
    cuspRigidCoordinateTransportPhaseLinear, cuspRigidCoordinateTransportPhaseShift,
    Phase.mk, Phase.q, Phase.p]
  rw [← WithLp.toLp_add]
  apply congrArg (WithLp.toLp (2 : ℝ≥0∞))
  ext <;> simp

private theorem cuspRigidCoordinateTransportPhaseMap_leftInv {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d)
    (q₀ : Pos d) (x : Phase d) :
    cuspRigidCoordinateTransportPhaseMapInv O q₀
      (cuspRigidCoordinateTransportPhaseMap O q₀ x) = x := by
  rw [cuspRigidCoordinateTransportPhaseMapInv_apply, cuspRigidCoordinateTransportPhaseMap_apply]
  rw [← WithLp.toLp_ofLp (2 : ℝ≥0∞) x]
  apply congrArg (WithLp.toLp (2 : ℝ≥0∞))
  ext <;> simp [Phase.mk, Phase.q, Phase.p]

private theorem cuspRigidCoordinateTransportPhaseMap_rightInv {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d)
    (q₀ : Pos d) (x : Phase d) :
    cuspRigidCoordinateTransportPhaseMap O q₀
      (cuspRigidCoordinateTransportPhaseMapInv O q₀ x) = x := by
  rw [cuspRigidCoordinateTransportPhaseMap_apply, cuspRigidCoordinateTransportPhaseMapInv_apply]
  rw [← WithLp.toLp_ofLp (2 : ℝ≥0∞) x]
  apply congrArg (WithLp.toLp (2 : ℝ≥0∞))
  ext <;> simp [Phase.mk, Phase.q, Phase.p]

private theorem cuspRigidCoordinateTransportPhaseMap_measurePreserving {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    MeasurePreserving (cuspRigidCoordinateTransportPhaseMap O q₀)
      (volume : Measure (Phase d)) volume := by
  have hcoords : MeasurePreserving (WithLp.ofLp : Phase d → Pos d × Pos d)
      volume (volume.prod volume) := WithLp.volume_preserving_ofLp (Pos d) (Pos d)
  have hq : MeasurePreserving (fun q : Pos d => O (q - q₀)) volume volume := by
    have hsub := (volume : Measure (Pos d)).measurePreserving_sub_left q₀
    have hneg := LinearIsometryEquiv.measurePreserving
      (LinearIsometryEquiv.neg ℝ : Pos d ≃ₗᵢ[ℝ] Pos d)
    have hshift := hneg.comp hsub
    have h := (LinearIsometryEquiv.measurePreserving O).comp hshift
    convert h using 1
    funext q
    simp [sub_eq_add_neg]
  have hp := LinearIsometryEquiv.measurePreserving O
  have hprod : MeasurePreserving
      (fun x : Pos d × Pos d => (O (x.1 - q₀), O x.2))
      (volume.prod volume) (volume.prod volume) := by
    convert hq.prod hp using 1
    funext x
    rfl
  have h := (WithLp.volume_preserving_toLp (Pos d) (Pos d)).comp
    (hprod.comp hcoords)
  convert h using 1
  funext x
  rw [cuspRigidCoordinateTransportPhaseMap_apply]
  rfl

private theorem cuspRigidCoordinateTransportPhaseMap_continuous {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    Continuous (cuspRigidCoordinateTransportPhaseMap O q₀) := by
  change Continuous (fun x => cuspRigidCoordinateTransportPhaseLinear d O
    (x - cuspRigidCoordinateTransportPhaseShift d q₀))
  exact (cuspRigidCoordinateTransportPhaseLinear d O).continuous.comp
    (continuous_id.sub continuous_const)

private theorem cuspRigidCoordinateTransportPhaseMapInv_continuous {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    Continuous (cuspRigidCoordinateTransportPhaseMapInv O q₀) := by
  change Continuous (fun x => (cuspRigidCoordinateTransportPhaseLinear d O).symm x +
    cuspRigidCoordinateTransportPhaseShift d q₀)
  exact ((cuspRigidCoordinateTransportPhaseLinear d O).symm.continuous.comp
    continuous_id).add continuous_const

private theorem cuspRigidCoordinateTransportPhaseMap_contDiff {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    ContDiff ℝ ∞ (cuspRigidCoordinateTransportPhaseMap O q₀) := by
  change ContDiff ℝ ∞ (fun x => cuspRigidCoordinateTransportPhaseLinear d O
    (x - cuspRigidCoordinateTransportPhaseShift d q₀))
  exact (cuspRigidCoordinateTransportPhaseLinear d O).contDiff.comp (contDiff_id.sub contDiff_const)

private theorem cuspRigidCoordinateTransportPhaseMapInv_contDiff {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    ContDiff ℝ ∞ (cuspRigidCoordinateTransportPhaseMapInv O q₀) := by
  change ContDiff ℝ ∞
    (fun x => (cuspRigidCoordinateTransportPhaseLinear d O).symm x +
      cuspRigidCoordinateTransportPhaseShift d q₀)
  exact (cuspRigidCoordinateTransportPhaseLinear d O).symm.contDiff.add contDiff_const

private noncomputable def cuspRigidCoordinateTransportPhaseHomeomorph {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) : Phase d ≃ₜ Phase d :=
  Homeomorph.mk
    { toFun := cuspRigidCoordinateTransportPhaseMap O q₀
      invFun := cuspRigidCoordinateTransportPhaseMapInv O q₀
      left_inv := cuspRigidCoordinateTransportPhaseMap_leftInv O q₀
      right_inv := cuspRigidCoordinateTransportPhaseMap_rightInv O q₀ }
    (cuspRigidCoordinateTransportPhaseMap_continuous O q₀)
    (cuspRigidCoordinateTransportPhaseMapInv_continuous O q₀)

private noncomputable def cuspRigidCoordinateTransportSpacetimeMap {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) : ℝ × Phase d → ℝ × Phase d :=
  fun z => (z.1, cuspRigidCoordinateTransportPhaseMap O q₀ z.2)

private noncomputable def cuspRigidCoordinateTransportSpacetimeMapInv {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) : ℝ × Phase d → ℝ × Phase d :=
  fun z => (z.1, cuspRigidCoordinateTransportPhaseMapInv O q₀ z.2)

private noncomputable def cuspRigidCoordinateTransportSpacetimeHomeomorph {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) : ℝ × Phase d ≃ₜ ℝ × Phase d :=
  Homeomorph.prodCongr (Homeomorph.refl ℝ)
    (cuspRigidCoordinateTransportPhaseHomeomorph O q₀)

private theorem cuspRigidCoordinateTransportSpacetimeHomeomorph_apply {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) (z : ℝ × Phase d) :
    cuspRigidCoordinateTransportSpacetimeHomeomorph O q₀ z =
      cuspRigidCoordinateTransportSpacetimeMap O q₀ z := rfl

private theorem cuspRigidCoordinateTransportSpacetimeMap_measurePreserving
    {d : ℕ} (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    MeasurePreserving (cuspRigidCoordinateTransportSpacetimeMap O q₀)
      (volume : Measure (ℝ × Phase d)) volume := by
  have hprod := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (cuspRigidCoordinateTransportPhaseMap_measurePreserving O q₀)
  have hmap : cuspRigidCoordinateTransportSpacetimeMap O q₀ =
      Prod.map id (cuspRigidCoordinateTransportPhaseMap O q₀) := by
    funext z
    rfl
  rw [hmap]
  simpa only [Measure.volume_eq_prod] using hprod

private theorem cuspRigidCoordinateTransportSpacetime_prodPreserving
    {d : ℕ} {μt : Measure ℝ} [SFinite μt] {μ₁ μ₂ : Measure (Phase d)}
    [SFinite μ₁]
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d)
    (hphase : MeasurePreserving (cuspRigidCoordinateTransportPhaseMap O q₀) μ₁ μ₂) :
    MeasurePreserving (cuspRigidCoordinateTransportSpacetimeMap O q₀)
      (μt.prod μ₁) (μt.prod μ₂) := by
  have hprod := (MeasurePreserving.id μt).prod hphase
  have hmap : cuspRigidCoordinateTransportSpacetimeMap O q₀ =
      Prod.map id (cuspRigidCoordinateTransportPhaseMap O q₀) := by
    funext z
    rfl
  rw [hmap]
  exact hprod


private theorem rigidTransport_hamiltonian {d : ℕ} (U : Pos d → ℝ)
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) (x : Phase d) :
    ham (fun q => U (O.symm q + q₀))
      (Phase.mk (O (x.q - q₀)) (O x.p)) = ham U x := by
  simp [ham, Phase.mk, Phase.q, Phase.p, O.map_sub, O.symm_apply_apply, O.norm_map]

private theorem rigidTransport_gibbsDensity {d : ℕ} (U : Pos d → ℝ) (ε : ℝ)
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) (x : Phase d) :
    gibbsDensity (fun q => U (O.symm q + q₀)) ε
      (Phase.mk (O (x.q - q₀)) (O x.p)) = gibbsDensity U ε x := by
  simp only [gibbsDensity, rigidTransport_hamiltonian]


private theorem rigidTransport_gibbs_map {d : ℕ} (U : Pos d → ℝ) (ε : ℝ)
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    Measure.map (cuspRigidCoordinateTransportPhaseMap O q₀) (gibbs U ε) =
      gibbs (fun q => U (O.symm q + q₀)) ε := by
  let Φ := cuspRigidCoordinateTransportPhaseMap O q₀
  let V : Pos d → ℝ := fun q => U (O.symm q + q₀)
  let ρU : Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-ham U x / ε))
  let ρV : Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-ham V x / ε))
  have hρ : ∀ x, ρV (Φ x) = ρU x := by
    intro x
    dsimp [ρU, ρV, Φ, V]
    rw [cuspRigidCoordinateTransportPhaseMap_apply]
    rw [rigidTransport_hamiltonian]
  have hpres := cuspRigidCoordinateTransportPhaseMap_measurePreserving O q₀
  have hemb := (cuspRigidCoordinateTransportPhaseHomeomorph O q₀).measurableEmbedding
  apply Measure.ext
  intro s hs
  change (Measure.map Φ (volume.withDensity ρU)) s = (volume.withDensity ρV) s
  rw [Measure.map_apply hpres.measurable hs,
    withDensity_apply ρU (hs.preimage hpres.measurable)]
  rw [withDensity_apply ρV hs]
  calc
    ∫⁻ x in Φ ⁻¹' s, ρU x ∂volume = ∫⁻ x in Φ ⁻¹' s, ρV (Φ x) ∂volume := by
      apply lintegral_congr_ae
      filter_upwards [] with x
      exact (hρ x).symm
    _ = ∫⁻ y in s, ρV y ∂volume := hpres.setLIntegral_comp_preimage_emb hemb ρV s

private theorem rigidTransport_gibbs_measurePreserving {d : ℕ} (U : Pos d → ℝ)
    (ε : ℝ) (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    MeasurePreserving (cuspRigidCoordinateTransportPhaseMap O q₀) (gibbs U ε)
      (gibbs (fun q => U (O.symm q + q₀)) ε) := by
  refine ⟨(cuspRigidCoordinateTransportPhaseHomeomorph O q₀).measurable, ?_⟩
  exact rigidTransport_gibbs_map U ε O q₀

set_option linter.style.haveILetI false in
private theorem rigidTransport_gibbsSpacetime_measurePreserving {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d)
    (I : Set ℝ) :
    MeasurePreserving (cuspRigidCoordinateTransportSpacetimeMap O q₀)
      ((volume.restrict I).prod (gibbs U ε))
      ((volume.restrict I).prod (gibbs (fun q => U (O.symm q + q₀)) ε)) := by
  letI rigidTransportSourceGibbsSFinite : SFinite (gibbs U ε) := by
    dsimp [gibbs]
    infer_instance
  exact cuspRigidCoordinateTransportSpacetime_prodPreserving O q₀
    (rigidTransport_gibbs_measurePreserving U ε O q₀)

set_option linter.style.haveILetI false in
private theorem rigidTransport_gibbsSpacetimeInv_measurePreserving {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d)
    (I : Set ℝ) :
    MeasurePreserving (cuspRigidCoordinateTransportSpacetimeMapInv O q₀)
      ((volume.restrict I).prod (gibbs (fun q => U (O.symm q + q₀)) ε))
      ((volume.restrict I).prod (gibbs U ε)) := by
  let H := cuspRigidCoordinateTransportSpacetimeHomeomorph O q₀
  have hforward := rigidTransport_gibbsSpacetime_measurePreserving U ε O q₀ I
  have hinv := MeasurePreserving.symm H.toMeasurableEquiv hforward
  have hfun : cuspRigidCoordinateTransportSpacetimeMapInv O q₀ = H.symm := by
    funext z
    rfl
  rw [hfun]
  exact hinv

private theorem rigidTransport_gibbsInv_measurePreserving {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    MeasurePreserving (cuspRigidCoordinateTransportPhaseMapInv O q₀)
      (gibbs (fun q => U (O.symm q + q₀)) ε) (gibbs U ε) := by
  exact MeasurePreserving.symm
    (cuspRigidCoordinateTransportPhaseHomeomorph O q₀).toMeasurableEquiv
    (rigidTransport_gibbs_measurePreserving U ε O q₀)

private theorem rigidTransport_phaseInv_volume_measurePreserving {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    MeasurePreserving (cuspRigidCoordinateTransportPhaseMapInv O q₀)
      (volume : Measure (Phase d)) volume := by
  exact MeasurePreserving.symm
    (cuspRigidCoordinateTransportPhaseHomeomorph O q₀).toMeasurableEquiv
    (cuspRigidCoordinateTransportPhaseMap_measurePreserving O q₀)

private theorem rigidTransport_phaseImage_mem {d : ℕ}
    (B : Set (Phase d)) (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) (y : Phase d) :
    y ∈ cuspRigidCoordinateTransportPhaseMap O q₀ '' B ↔
      cuspRigidCoordinateTransportPhaseMapInv O q₀ y ∈ B := by
  constructor
  · rintro ⟨x, hx, hxy⟩
    have hinv : cuspRigidCoordinateTransportPhaseMapInv O q₀ y = x := by
      rw [← hxy]
      exact cuspRigidCoordinateTransportPhaseMap_leftInv O q₀ x
    rw [hinv]
    exact hx
  · intro hy
    exact ⟨cuspRigidCoordinateTransportPhaseMapInv O q₀ y, hy,
      cuspRigidCoordinateTransportPhaseMap_rightInv O q₀ y⟩

private theorem rigidTransport_spacetimeVolumeInv_restrict {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) (I : Set ℝ)
    (hI : MeasurableSet I) :
    MeasurePreserving (cuspRigidCoordinateTransportSpacetimeMapInv O q₀)
      ((volume : Measure (ℝ × Phase d)).restrict (I ×ˢ Set.univ))
      ((volume : Measure (ℝ × Phase d)).restrict (I ×ˢ Set.univ)) := by
  let H := cuspRigidCoordinateTransportSpacetimeHomeomorph O q₀
  have hglobal : MeasurePreserving (cuspRigidCoordinateTransportSpacetimeMap O q₀)
      (volume : Measure (ℝ × Phase d)) volume :=
    cuspRigidCoordinateTransportSpacetimeMap_measurePreserving O q₀
  have hglobalInv : MeasurePreserving (cuspRigidCoordinateTransportSpacetimeMapInv O q₀)
      (volume : Measure (ℝ × Phase d)) volume := by
    exact MeasurePreserving.symm H.toMeasurableEquiv hglobal
  have hpre : cuspRigidCoordinateTransportSpacetimeMapInv O q₀ ⁻¹'
      (I ×ˢ (Set.univ : Set (Phase d))) = I ×ˢ Set.univ := by
    ext z
    simp [cuspRigidCoordinateTransportSpacetimeMapInv,
      cuspRigidCoordinateTransportPhaseMapInv]
  have hrestrict := hglobalInv.restrict_preimage (hI.prod MeasurableSet.univ)
  simpa only [hpre] using hrestrict

private theorem rigidTransport_phaseIndicator_preimage {d : ℕ}
    (B : Set (Phase d)) (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    (fun y => (cuspRigidCoordinateTransportPhaseMap O q₀ '' B)ᶜ.indicator
        (fun _ : Phase d => (1 : ℝ)) y) =
      (fun y => Bᶜ.indicator (fun _ : Phase d => (1 : ℝ))
        (cuspRigidCoordinateTransportPhaseMapInv O q₀ y)) := by
  classical
  funext y
  have hmem : y ∈ cuspRigidCoordinateTransportPhaseMap O q₀ '' B ↔
      cuspRigidCoordinateTransportPhaseMapInv O q₀ y ∈ B := by
    constructor
    · rintro ⟨x, hx, hxy⟩
      have hinv : cuspRigidCoordinateTransportPhaseMapInv O q₀ y = x := by
        rw [← hxy]
        exact cuspRigidCoordinateTransportPhaseMap_leftInv O q₀ x
      rw [hinv]
      exact hx
    · intro hy
      exact ⟨cuspRigidCoordinateTransportPhaseMapInv O q₀ y, hy,
        cuspRigidCoordinateTransportPhaseMap_rightInv O q₀ y⟩
  have hmem' : y ∈ (cuspRigidCoordinateTransportPhaseMap O q₀ '' B)ᶜ ↔
      cuspRigidCoordinateTransportPhaseMapInv O q₀ y ∈ Bᶜ := by
    simpa only [Set.mem_compl_iff] using hmem.not
  simp [Set.indicator, hmem']

set_option linter.style.haveILetI false in
private theorem rigidTransport_locallyMemLpToLocallyIntegrable
    {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Set (ℝ × Phase d)) (hD : IsOpen D) (f : ℝ × Phase d → E)
    (hf : GKEK.LocallyMemLpOn volume D f) : LocallyIntegrableOn f D volume := by
  rw [locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  have hmem := hf K hK hKD
  have hKfinite : volume K < (⊤ : ℝ≥0∞) := hK.measure_lt_top
  haveI rigidTransportFiniteRestrictedMeasure : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hKfinite⟩
  exact hmem.integrable (by norm_num)

private theorem rigidTransport_weakSpacetimeGradient {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) (D : Set (ℝ × Phase d))
    (u : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hW : GKEK.HasWeakMomentumGradientSpacetimeOn D u G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn
      (cuspRigidCoordinateTransportSpacetimeMap O q₀ '' D)
      (fun z => u (cuspRigidCoordinateTransportSpacetimeMapInv O q₀ z))
      (fun z => O (G (cuspRigidCoordinateTransportSpacetimeMapInv O q₀ z))) := by
  have hWorig := hW
  rcases hW with ⟨hD, hGmeas, huMem, hGMem, hIBP⟩
  have huLoc := rigidTransport_locallyMemLpToLocallyIntegrable D hD u huMem
  have hGLoc := rigidTransport_locallyMemLpToLocallyIntegrable D hD G hGMem
  have hCusp : GKEK.Internal.Cusp.CuspWeakMomentumGradientSpacetimeOn D u G :=
    ⟨hD, huLoc, hGLoc, hIBP⟩
  have hMT := GKEK.Internal.Cusp.cuspRigidMomentumGradientTransport O q₀
  dsimp only at hMT
  have htransport := hMT.2 D hD u G hCusp
  rcases htransport with ⟨_, hHasTransport⟩
  have hresult := hHasTransport hWorig
  have hMap : cuspRigidCoordinateTransportSpacetimeMap O q₀ =
      (fun z => (z.1, Phase.mk (O (z.2.q - q₀)) (O z.2.p))) := by
    funext z
    simp [cuspRigidCoordinateTransportSpacetimeMap,
      cuspRigidCoordinateTransportPhaseMap_apply]
  have hInvMap : cuspRigidCoordinateTransportSpacetimeMapInv O q₀ =
      (fun z => (z.1, Phase.mk (O.symm z.2.q + q₀) (O.symm z.2.p))) := by
    funext z
    simp [cuspRigidCoordinateTransportSpacetimeMapInv,
      cuspRigidCoordinateTransportPhaseMapInv_apply]
  simpa only [hMap, hInvMap] using hresult

private theorem rigidTransport_spacetimeMap_contDiff {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    ContDiff ℝ ∞ (cuspRigidCoordinateTransportSpacetimeMap O q₀) := by
  exact contDiff_fst.prodMk
    ((cuspRigidCoordinateTransportPhaseMap_contDiff O q₀).comp contDiff_snd)

private theorem rigidTransport_finiteStripTest_comp {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) (T : ℝ)
    (ψ : ℝ × Phase d → ℝ) (hψ : GKEK.IsFiniteStripCauchyTest T ψ) :
    GKEK.IsFiniteStripCauchyTest T
      (fun z => ψ (cuspRigidCoordinateTransportSpacetimeMap O q₀ z)) := by
  refine ⟨?_, ?_⟩
  · constructor
    · exact hψ.1.1.comp (rigidTransport_spacetimeMap_contDiff O q₀)
    · exact hψ.1.2.comp_homeomorph (cuspRigidCoordinateTransportSpacetimeHomeomorph O q₀)
  · have htsupp : tsupport (fun z => ψ (cuspRigidCoordinateTransportSpacetimeMap O q₀ z)) =
        (cuspRigidCoordinateTransportSpacetimeHomeomorph O q₀) ⁻¹' tsupport ψ := by
      have hfun : (fun z => ψ (cuspRigidCoordinateTransportSpacetimeMap O q₀ z)) =
          ψ ∘ cuspRigidCoordinateTransportSpacetimeHomeomorph O q₀ := rfl
      rw [hfun]
      exact tsupport_comp_eq_preimage ψ (cuspRigidCoordinateTransportSpacetimeHomeomorph O q₀)
    rw [Set.disjoint_left]
    intro z hz hzt
    have hzψ : cuspRigidCoordinateTransportSpacetimeHomeomorph O q₀ z ∈ tsupport ψ := by
      rw [htsupp] at hz
      exact hz
    have hzt' : (cuspRigidCoordinateTransportSpacetimeHomeomorph O q₀ z).1 = T := by
      simpa [cuspRigidCoordinateTransportSpacetimeHomeomorph,
        cuspRigidCoordinateTransportSpacetimeMap] using hzt.1
    exact (Set.disjoint_left.mp hψ.2) hzψ ⟨hzt', Set.mem_univ _⟩

private theorem rigidTransport_dT_comp {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) (ψ : ℝ × Phase d → ℝ)
    (z : ℝ × Phase d) :
    dT (fun y => ψ (cuspRigidCoordinateTransportSpacetimeMap O q₀ y)) z =
      dT ψ (cuspRigidCoordinateTransportSpacetimeMap O q₀ z) := by
  simp [dT, cuspRigidCoordinateTransportSpacetimeMap]

private theorem rigidTransport_gibbs_totalMass {d : ℕ} (U : Pos d → ℝ) (ε : ℝ)
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    gibbsTotalMass (fun q => U (O.symm q + q₀)) ε = gibbsTotalMass U ε := by
  have h := rigidTransport_gibbs_map U ε O q₀
  have huniv := congrArg (fun μ : Measure (Phase d) => μ Set.univ) h
  rw [gibbsTotalMass, gibbsTotalMass]
  calc
    (gibbs (fun q => U (O.symm q + q₀)) ε) Set.univ =
        (Measure.map (cuspRigidCoordinateTransportPhaseMap O q₀) (gibbs U ε))
          Set.univ := huniv.symm
    _ = (gibbs U ε) Set.univ := by
      have hpres := cuspRigidCoordinateTransportPhaseMap_measurePreserving O q₀
      rw [Measure.map_apply hpres.measurable MeasurableSet.univ]
      simp


private theorem rigidTransport_standing {d : ℕ} (U : Pos d → ℝ) (qa qb : Pos d)
    (hstand : GKEK.Standing U qa qb) (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    GKEK.Standing (fun q => U (O.symm q + q₀)) (O (qa - q₀)) (O (qb - q₀)) := by
  let F : Pos d → Pos d := fun q => O (q - q₀)
  let FInv : Pos d → Pos d := fun q => O.symm q + q₀
  have hFcont : Continuous F := O.continuous.comp (continuous_id.sub continuous_const)
  have hFInvCont : Continuous FInv := (O.symm.continuous.comp continuous_id).add continuous_const
  have hFInvF (q : Pos d) : FInv (F q) = q := by
    simp [F, FInv, O.map_sub, O.symm_apply_apply]
  have hFFInv (q : Pos d) : F (FInv q) = q := by
    simp [F, FInv, O.map_sub, O.apply_symm_apply]
  have hMin (q : Pos d) :
      IsLocalMin (fun y => U (O.symm y + q₀)) (F q) ↔ IsLocalMin U q := by
    constructor
    · intro hy
      have h := hy.comp_continuous (g := F) hFcont.continuousAt
      simpa [F, Function.comp_def, O.map_sub, O.symm_apply_apply] using h
    · intro hx
      have hx' : IsLocalMin U (FInv (F q)) := by rw [hFInvF]; exact hx
      have h := hx'.comp_continuous (g := FInv) (b := F q) hFInvCont.continuousAt
      simpa [F, FInv, Function.comp_def, O.map_sub, O.symm_apply_apply] using h
  have hshift : LipschitzWith 1 FInv := by
    intro x y
    have hdiff : FInv x - FInv y = O.symm (x - y) := by
      simp [FInv, map_sub]
    have hdist : dist (FInv x) (FInv y) = dist x y := by
      rw [dist_eq_norm, dist_eq_norm, hdiff, O.symm.norm_map]
    rw [edist_dist, hdist, edist_dist]
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change LocallyLipschitz (U ∘ FInv)
    exact hstand.lip.comp hshift.locallyLipschitz
  · intro y
    exact hstand.nonneg (FInv y)
  · obtain ⟨c, hc, C, hC⟩ := hstand.coercive
    refine ⟨c / 2, by positivity, C + c * ‖q₀‖ ^ 2, ?_⟩
    intro y
    let x := FInv y
    have hxmap : O (x - q₀) = y := by
      dsimp [x, FInv]
      simp [O.apply_symm_apply]
    have hnorm : ‖y‖ ≤ ‖x‖ + ‖q₀‖ := by
      calc
        ‖y‖ = ‖x - q₀‖ := by rw [← hxmap, O.norm_map]
        _ ≤ ‖x‖ + ‖q₀‖ := norm_sub_le _ _
    have hnormSq : ‖y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖q₀‖ ^ 2 := by
      calc
        ‖y‖ ^ 2 ≤ (‖x‖ + ‖q₀‖) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hnorm
        _ ≤ 2 * ‖x‖ ^ 2 + 2 * ‖q₀‖ ^ 2 := by
          nlinarith [sq_nonneg (‖x‖ - ‖q₀‖)]
    have hscaled := mul_le_mul_of_nonneg_left hnormSq hc.le
    have hcoercive := hC x
    dsimp [x, FInv, F] at hcoercive ⊢
    nlinarith
  · intro h
    apply hstand.ne
    have := congrArg FInv h
    simpa [F, FInv, O.map_sub, O.symm_apply_apply] using this
  · ext y
    constructor
    · intro hy
      have hy' : IsLocalMin (fun q => U (O.symm q + q₀)) (F (FInv y)) := by
        rw [hFFInv]
        exact hy
      have hx : IsLocalMin U (FInv y) := (hMin (FInv y)).mp hy'
      have hxset : FInv y ∈ {q | IsLocalMin U q} := hx
      rw [hstand.minima] at hxset
      have hmem : FInv y ∈ ({qa, qb} : Set (Pos d)) := hxset
      rcases (Set.mem_insert_iff.mp hmem) with hqa | hrest
      · left
        calc
          y = F (FInv y) := (hFFInv y).symm
          _ = F qa := by rw [hqa]
      · have hqb : FInv y = qb := by simpa only [Set.mem_singleton_iff] using hrest
        right
        calc
          y = F (FInv y) := (hFFInv y).symm
          _ = F qb := by rw [hqb]
    · intro hy
      rcases (Set.mem_insert_iff.mp hy) with hqa | hrest
      · have hminqa : IsLocalMin U qa := by
          change qa ∈ {q | IsLocalMin U q}
          have hpair : qa ∈ ({qa, qb} : Set (Pos d)) := by simp
          rw [← hstand.minima] at hpair
          exact hpair
        rw [hqa]
        exact (hMin qa).mpr hminqa
      · have hqb : y = F qb := by simpa only [Set.mem_singleton_iff] using hrest
        have hminqb : IsLocalMin U qb := by
          change qb ∈ {q | IsLocalMin U q}
          have hpair : qb ∈ ({qa, qb} : Set (Pos d)) := by simp
          rw [← hstand.minima] at hpair
          exact hpair
        rw [hqb]
        exact (hMin qb).mpr hminqb





private theorem rigidTransport_commHeight {d : ℕ} (U : Pos d → ℝ)
    (qa qb : Pos d) (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    GKEK.Raw.commHeight (fun q => U (O.symm q + q₀))
      (Phase.mk (O (qa - q₀)) 0) (Phase.mk (O (qb - q₀)) 0) =
    GKEK.Raw.commHeight U (Phase.mk qa 0) (Phase.mk qb 0) := by
  let ΦC : ContinuousMap (Phase d) (Phase d) :=
    ⟨cuspRigidCoordinateTransportPhaseMap O q₀,
      cuspRigidCoordinateTransportPhaseMap_continuous O q₀⟩
  let ΦinvC : ContinuousMap (Phase d) (Phase d) :=
    ⟨cuspRigidCoordinateTransportPhaseMapInv O q₀,
      cuspRigidCoordinateTransportPhaseMapInv_continuous O q₀⟩
  let APath := {σ : ContinuousMap unitInterval (Phase d) //
    σ 0 = Phase.mk qa 0 ∧ σ 1 = Phase.mk qb 0}
  let BPath := {σ : ContinuousMap unitInterval (Phase d) //
    σ 0 = Phase.mk (O (qa - q₀)) 0 ∧ σ 1 = Phase.mk (O (qb - q₀)) 0}
  have hqa : cuspRigidCoordinateTransportPhaseMap O q₀ (Phase.mk qa 0) =
      Phase.mk (O (qa - q₀)) 0 := by
    rw [cuspRigidCoordinateTransportPhaseMap_apply]
    simp [Phase.mk, Phase.q, Phase.p]
  have hqb : cuspRigidCoordinateTransportPhaseMap O q₀ (Phase.mk qb 0) =
      Phase.mk (O (qb - q₀)) 0 := by
    rw [cuspRigidCoordinateTransportPhaseMap_apply]
    simp [Phase.mk, Phase.q, Phase.p]
  have hqaInv : cuspRigidCoordinateTransportPhaseMapInv O q₀
      (Phase.mk (O qa - O q₀) 0) = Phase.mk qa 0 := by
    rw [cuspRigidCoordinateTransportPhaseMapInv_apply]
    simp [Phase.mk, Phase.q, Phase.p, O.symm_apply_apply]
  have hqbInv : cuspRigidCoordinateTransportPhaseMapInv O q₀
      (Phase.mk (O qb - O q₀) 0) = Phase.mk qb 0 := by
    rw [cuspRigidCoordinateTransportPhaseMapInv_apply]
    simp [Phase.mk, Phase.q, Phase.p, O.symm_apply_apply]
  let pathForward : APath → BPath := fun σ =>
    ⟨ΦC.comp σ.1, by
      constructor
      · simp [ΦC, σ.2.1, hqa]
      · simp [ΦC, σ.2.2, hqb]⟩
  let pathBackward : BPath → APath := fun σ =>
    ⟨ΦinvC.comp σ.1, by
      constructor
      · simp [ΦinvC, σ.2.1, hqaInv]
      · simp [ΦinvC, σ.2.2, hqbInv]⟩
  have hforward (x : Phase d) :
      ham (fun q => U (O.symm q + q₀))
          (cuspRigidCoordinateTransportPhaseMap O q₀ x) = ham U x := by
    simpa [cuspRigidCoordinateTransportPhaseMap_apply] using
      rigidTransport_hamiltonian U O q₀ x
  have hbackward (x : Phase d) :
      ham U (cuspRigidCoordinateTransportPhaseMapInv O q₀ x) =
        ham (fun q => U (O.symm q + q₀)) x := by
    have h := hforward (cuspRigidCoordinateTransportPhaseMapInv O q₀ x)
    rw [cuspRigidCoordinateTransportPhaseMap_rightInv] at h
    exact h.symm
  have hsupForward (σ : APath) :
      (⨆ t : unitInterval,
        ham (fun q => U (O.symm q + q₀)) ((pathForward σ).1 t)) =
      ⨆ t : unitInterval, ham U (σ.1 t) := by
    apply iSup_congr
    intro t
    change ham (fun q => U (O.symm q + q₀))
      (cuspRigidCoordinateTransportPhaseMap O q₀ (σ.1 t)) = _
    exact hforward (σ.1 t)
  have hsupBackward (σ : BPath) :
      (⨆ t : unitInterval, ham U ((pathBackward σ).1 t)) =
      ⨆ t : unitInterval,
        ham (fun q => U (O.symm q + q₀)) (σ.1 t) := by
    apply iSup_congr
    intro t
    change ham U (cuspRigidCoordinateTransportPhaseMapInv O q₀ (σ.1 t)) = _
    exact hbackward (σ.1 t)
  let pathEquiv : APath ≃ BPath :=
    { toFun := pathForward
      invFun := pathBackward
      left_inv := by
        intro σ
        apply Subtype.ext
        ext t
        simp [pathForward, pathBackward, ΦC, ΦinvC,
          cuspRigidCoordinateTransportPhaseMap_leftInv]
      right_inv := by
        intro σ
        apply Subtype.ext
        ext t
        simp [pathForward, pathBackward, ΦC, ΦinvC,
          cuspRigidCoordinateTransportPhaseMap_rightInv] }
  unfold GKEK.Raw.commHeight
  change (⨅ σ : BPath, ⨆ t : unitInterval,
      ham (fun q => U (O.symm q + q₀)) (σ.1 t)) =
    ⨅ σ : APath, ⨆ t : unitInterval, ham U (σ.1 t)
  have hinf : (⨅ σ : APath, ⨆ t : unitInterval, ham U (σ.1 t)) =
      ⨅ σ : BPath, ⨆ t : unitInterval,
        ham (fun q => U (O.symm q + q₀)) (σ.1 t) := by
    apply Equiv.iInf_congr pathEquiv
    exact hsupForward
  exact hinf.symm

private theorem rigidTransport_isLevel {d : ℕ} (U : Pos d → ℝ)
    (qa qb : Pos d) (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    GKEK.IsLevel (fun q => U (O.symm q + q₀))
      (O (qa - q₀)) (O (qb - q₀)) lam := by
  refine ⟨?_, ?_⟩
  · have hqa : U (O.symm (O (qa - q₀)) + q₀) = U qa := by
      simp [O.map_sub, O.symm_apply_apply]
    have hqb : U (O.symm (O (qb - q₀)) + q₀) = U qb := by
      simp [O.map_sub, O.symm_apply_apply]
    simpa [hqa, hqb] using hlevel.1
  · rw [rigidTransport_commHeight U qa qb O q₀]
    exact hlevel.2

private theorem rigidTransport_tiltedEllipsoid {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ qa : Pos d) (θ r : ℝ) :
    cuspRigidCoordinateTransportPhaseMap O q₀ '' tiltedEllipsoid qa θ r =
      tiltedEllipsoid (O (qa - q₀)) θ r := by
  have hmem (x : Phase d) :
      x ∈ tiltedEllipsoid qa θ r ↔
        cuspRigidCoordinateTransportPhaseMap O q₀ x ∈
          tiltedEllipsoid (O (qa - q₀)) θ r := by
    rw [cuspRigidCoordinateTransportPhaseMap_apply]
    change (‖x.q - qa‖ ^ 2 + ‖x.p + θ • (x.q - qa)‖ ^ 2 ≤ r ^ 2) ↔
      (‖O (x.q - q₀) - O (qa - q₀)‖ ^ 2 +
        ‖O x.p + θ • (O (x.q - q₀) - O (qa - q₀))‖ ^ 2 ≤ r ^ 2)
    have hq : ‖O (x.q - q₀) - O (qa - q₀)‖ = ‖x.q - qa‖ := by
      calc
        ‖O (x.q - q₀) - O (qa - q₀)‖ = ‖O ((x.q - q₀) - (qa - q₀))‖ := by
          rw [← O.map_sub]
        _ = ‖(x.q - q₀) - (qa - q₀)‖ := O.norm_map _
        _ = ‖x.q - qa‖ := by congr 1; abel
    have hp : O x.p + θ • (O (x.q - q₀) - O (qa - q₀)) =
        O (x.p + θ • (x.q - qa)) := by
      rw [← O.map_sub]
      have hsub : (x.q - q₀) - (qa - q₀) = x.q - qa := by abel
      rw [hsub, ← O.map_smul, ← O.map_add]
    rw [hq, hp, O.norm_map]
  let H := cuspRigidCoordinateTransportPhaseHomeomorph O q₀
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hmem x).mp hx
  · intro hy
    have hΦ : cuspRigidCoordinateTransportPhaseMap O q₀ (H.symm y) = y :=
      H.apply_symm_apply y
    refine ⟨H.symm y, (hmem (H.symm y)).mpr ?_, hΦ⟩
    rw [hΦ]
    exact hy


private theorem rigidTransport_wellMap {d : ℕ} (U : Pos d → ℝ) (qa : Pos d)
    (lam : ℝ) (hqa : U qa < lam) (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    cuspRigidCoordinateTransportPhaseHomeomorph O q₀ ''
      well U lam (Phase.mk qa 0) =
    well (fun q => U (O.symm q + q₀)) lam
      (Phase.mk (O (qa - q₀)) 0) := by
  let H := cuspRigidCoordinateTransportPhaseHomeomorph O q₀
  let E : Set (Phase d) := {x | ham U x ≤ lam}
  let E' : Set (Phase d) :=
    {x | ham (fun q => U (O.symm q + q₀)) x ≤ lam}
  have hcenter : Phase.mk qa 0 ∈ E := by
    change ham U (Phase.mk qa 0) ≤ lam
    simpa [ham, Phase.mk, Phase.q, Phase.p] using hqa.le
  have hcenterMap : H (Phase.mk qa 0) = Phase.mk (O (qa - q₀)) 0 := by
    change cuspRigidCoordinateTransportPhaseMap O q₀ (Phase.mk qa 0) = _
    rw [cuspRigidCoordinateTransportPhaseMap_apply]
    simp [Phase.mk, Phase.q, Phase.p]
  have himage : H '' E = E' := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change ham U x ≤ lam at hx
      change ham (fun q => U (O.symm q + q₀))
        (cuspRigidCoordinateTransportPhaseMap O q₀ x) ≤ lam
      rw [cuspRigidCoordinateTransportPhaseMap_apply,
        rigidTransport_hamiltonian U O q₀ x]
      exact hx
    · intro hy
      refine ⟨H.symm y, ?_, H.apply_symm_apply y⟩
      change ham U (H.symm y) ≤ lam
      have hh := rigidTransport_hamiltonian U O q₀ (H.symm y)
      have hmap : Phase.mk (O ((H.symm y).q - q₀)) (O (H.symm y).p) = y := by
        calc
          Phase.mk (O ((H.symm y).q - q₀)) (O (H.symm y).p) =
              cuspRigidCoordinateTransportPhaseMap O q₀ (H.symm y) :=
                (cuspRigidCoordinateTransportPhaseMap_apply O q₀ (H.symm y)).symm
          _ = H (H.symm y) := rfl
          _ = y := H.apply_symm_apply y
      have hEq : ham (fun q => U (O.symm q + q₀)) y = ham U (H.symm y) := by
        calc
          ham (fun q => U (O.symm q + q₀)) y =
              ham (fun q => U (O.symm q + q₀))
                (Phase.mk (O ((H.symm y).q - q₀)) (O (H.symm y).p) : Phase d) :=
            congrArg (ham (fun q => U (O.symm q + q₀))) hmap.symm
          _ = ham U (H.symm y) := hh
      change ham (fun q => U (O.symm q + q₀)) y ≤ lam at hy
      rw [hEq] at hy
      exact hy
  change H '' connectedComponentIn E (Phase.mk qa 0) =
    connectedComponentIn E' (Phase.mk (O (qa - q₀)) 0)
  rw [← himage, ← hcenterMap]
  exact H.image_connectedComponentIn hcenter

private theorem rigidTransport_terminal {d : ℕ} (U : Pos d → ℝ)
    (lam : ℝ) (qa : Pos d) (A : Set (Phase d)) (hqa : U qa < lam)
    (hA : GKEK.IsTerminal U lam qa A)
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    GKEK.IsTerminal (fun q => U (O.symm q + q₀)) lam (O (qa - q₀))
      (cuspRigidCoordinateTransportPhaseMap O q₀ '' A) := by
  rcases hA.1 with ⟨θ, r, hθ, hr, hAeq⟩
  refine ⟨⟨θ, r, hθ, hr, ?_⟩, ?_⟩
  · rw [hAeq]
    exact rigidTransport_tiltedEllipsoid O q₀ qa θ r
  · intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    have hwell := rigidTransport_wellMap U qa lam hqa O q₀
    rw [← hwell]
    exact ⟨x, hA.2 hx, rfl⟩

private theorem rigidTransport_disjointImage {d : ℕ}
    (A B : Set (Phase d)) (hAB : Disjoint A B)
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    Disjoint (cuspRigidCoordinateTransportPhaseMap O q₀ '' A)
      (cuspRigidCoordinateTransportPhaseMap O q₀ '' B) := by
  rw [Set.disjoint_left]
  intro y hyA hyB
  rcases hyA with ⟨a, ha, rfl⟩
  rcases hyB with ⟨b, hb, hab⟩
  have hba : b = a := by
    change cuspRigidCoordinateTransportPhaseHomeomorph O q₀ b =
      cuspRigidCoordinateTransportPhaseHomeomorph O q₀ a at hab
    exact (cuspRigidCoordinateTransportPhaseHomeomorph O q₀).injective hab
  exact (Set.disjoint_left.mp hAB) ha (hba ▸ hb)

private theorem rigidTransport_homeomorphImage_iff {E : Type*}
    [TopologicalSpace E] (H : E ≃ₜ E) (S : Set E) (y : E) :
    y ∈ H '' S ↔ H.symm y ∈ S := by
  constructor
  · rintro ⟨x, hx, hxy⟩
    rw [← hxy, H.symm_apply_apply]
    exact hx
  · intro hy
    exact ⟨H.symm y, hy, H.apply_symm_apply y⟩

private theorem rigidTransport_c1Domain {d m : ℕ}
    (hd : Module.finrank ℝ (Pos d) = m + 1) (O : Pos d ≃ₗᵢ[ℝ] Pos d)
    (q₀ : Pos d) (D : Set (Pos d)) (hD : GKEK.IsC1Domain D hd) :
    GKEK.IsC1Domain (cuspRigidPositionAffine O q₀ '' D) hd := by
  let F := cuspRigidPositionAffine O q₀
  let H := F.toHomeomorph
  change GKEK.IsC1Domain (H '' D) hd
  refine ⟨H.isOpenMap D hD.1, ?_⟩
  intro y hy
  have hyimage : y ∈ H '' frontier D := by
    rw [H.image_frontier]
    exact hy
  rcases hyimage with ⟨x, hx, hxy⟩
  rcases hD.2 x hx with ⟨Ψ, h, hh, V, hV, hlocal⟩
  let Ψ' : Pos d ≃ᵃⁱ[ℝ] Chart m := F.symm.trans Ψ
  let V' : Set (Pos d) := H.symm ⁻¹' V
  refine ⟨Ψ', h, hh, V', ?_, ?_⟩
  · have hxy' : H.symm y = x := by
      rw [← hxy]
      exact H.symm_apply_apply x
    have hV' : V ∈ 𝓝 (H.symm y) := by simpa [hxy'] using hV
    exact H.symm.continuous.continuousAt.preimage_mem_nhds hV'
  · intro y' hy'
    have hyV : H.symm y' ∈ V := hy'
    have hcoords : Ψ' y' = Ψ (H.symm y') := rfl
    have hdomain : y' ∈ H '' D ↔ H.symm y' ∈ D :=
      rigidTransport_homeomorphImage_iff H D y'
    have hboundary : y' ∈ frontier (H '' D) ↔ H.symm y' ∈ frontier D := by
      rw [← H.image_frontier]
      exact rigidTransport_homeomorphImage_iff H (frontier D) y'
    have hlocal' := hlocal (H.symm y') hyV
    change (y' ∈ H '' D ↔ (Ψ' y').ofLp.1 < h (Ψ' y').ofLp.2) ∧
      (y' ∈ frontier (H '' D) ↔ (Ψ' y').ofLp.1 = h (Ψ' y').ofLp.2)
    rw [hdomain, hboundary, hcoords]
    exact hlocal'

private theorem rigidTransport_projQ {d : ℕ} (O : Pos d ≃ₗᵢ[ℝ] Pos d)
    (q₀ : Pos d) (A : Set (Phase d)) :
    GKEK.projQ (cuspRigidCoordinateTransportPhaseMap O q₀ '' A) =
      cuspRigidPositionAffine O q₀ '' GKEK.projQ A := by
  change Phase.q '' (cuspRigidCoordinateTransportPhaseMap O q₀ '' A) =
    cuspRigidPositionAffine O q₀ '' (Phase.q '' A)
  rw [Set.image_image]
  have hfun :
      (fun x : Phase d => Phase.q (cuspRigidCoordinateTransportPhaseMap O q₀ x)) =
        cuspRigidPositionAffine O q₀ ∘ Phase.q := by
    funext x
    change Phase.q
        (cuspRigidCoordinateTransportPhaseMap O q₀ x) =
      cuspRigidPositionAffine O q₀ (Phase.q x)
    rw [cuspRigidCoordinateTransportPhaseMap_apply]
    simp [Phase.q, Phase.mk, cuspRigidPositionAffine_apply]
  rw [hfun, Set.image_image]
  change (fun x : Phase d => cuspRigidPositionAffine O q₀ (Phase.q x)) '' A =
    (fun x : Phase d => cuspRigidPositionAffine O q₀ (Phase.q x)) '' A
  rfl

private theorem rigidTransport_configArea {d : ℕ} (U : Pos d → ℝ) (ε : ℝ)
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) (S : Set (Pos d)) :
    (∫⁻ q in cuspRigidPositionAffine O q₀ '' S,
      ENNReal.ofReal (Real.exp (-U ((cuspRigidPositionAffine O q₀).symm q) / ε))
        ∂μHE[d - 1]) =
      (∫⁻ q in S, ENNReal.ofReal (Real.exp (-U q / ε)) ∂μHE[d - 1]) := by
  let F := cuspRigidPositionAffine O q₀
  let H := F.toHomeomorph
  have hpres : MeasurePreserving F μHE[d - 1] μHE[d - 1] := by
    refine ⟨F.continuous.measurable, ?_⟩
    rw [F.isometry.map_euclideanHausdorffMeasure (d := d - 1)]
    simp
  let f : Pos d → ℝ≥0∞ := fun q => ENNReal.ofReal (Real.exp (-U (F.symm q) / ε))
  have hchange := hpres.setLIntegral_comp_preimage_emb H.measurableEmbedding f (F '' S)
  calc
    (∫⁻ q in F '' S, ENNReal.ofReal (Real.exp (-U (F.symm q) / ε)) ∂μHE[d - 1]) =
        ∫⁻ q in F '' S, f q ∂μHE[d - 1] := rfl
    _ = ∫⁻ q in F ⁻¹' (F '' S), f (F q) ∂μHE[d - 1] := hchange.symm
    _ = ∫⁻ q in S, ENNReal.ofReal (Real.exp (-U q / ε)) ∂μHE[d - 1] := by
      rw [Set.preimage_image_eq _ F.injective]
      simp [f, F]

private theorem rigidTransport_configCut_forward {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) (_hstand : GKEK.Standing U qa qb) (ε : ℝ) (_hε : 0 < ε)
    (A B : Set (Phase d)) (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d)
    (S : Set (Pos d)) (hS : S ∈ GKEK.configCuts hd U A B) :
    cuspRigidPositionAffine O q₀ '' S ∈ GKEK.configCuts hd
      (fun q => U (O.symm q + q₀))
      (cuspRigidCoordinateTransportPhaseMap O q₀ '' A)
      (cuspRigidCoordinateTransportPhaseMap O q₀ '' B) := by
  rcases hS with ⟨D, hSboundary, hD, hAin, hBout, hfinite⟩
  let F := cuspRigidPositionAffine O q₀
  let H := F.toHomeomorph
  have hHF : (H : Pos d → Pos d) = F := rfl
  refine ⟨F '' D, ?_, rigidTransport_c1Domain hd O q₀ D hD, ?_, ?_, ?_⟩
  · rw [hSboundary, ← hHF, H.image_frontier]
  · rw [rigidTransport_projQ]
    exact Set.image_mono hAin
  · rw [rigidTransport_projQ]
    intro q hq hqcl
    rcases hq with ⟨x, hx, rfl⟩
    have hnot : x ∉ closure D := hBout hx
    have himage : F x ∈ H '' closure D := by
      rw [H.image_closure]
      exact hqcl
    rcases himage with ⟨y, hy, hxy⟩
    have hyx : y = x := F.injective hxy
    exact hnot (hyx ▸ hy)
  · filter_upwards [hfinite] with η hη
    have harea :
        (∫⁻ q in F '' S, ENNReal.ofReal
          (Real.exp (-U (O.symm q + q₀) / η)) ∂μHE[d - 1]) =
          (∫⁻ q in S, ENNReal.ofReal (Real.exp (-U q / η)) ∂μHE[d - 1]) := by
      simpa only [cuspRigidPositionAffine_symm_apply] using
        rigidTransport_configArea U η O q₀ S
    rw [harea]
    exact hη

private theorem rigidTransport_positionAffine_inverse {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    cuspRigidPositionAffine O.symm (-O q₀) =
      (cuspRigidPositionAffine O q₀).symm := by
  ext q
  rw [cuspRigidPositionAffine_apply, cuspRigidPositionAffine_symm_apply]
  simp [map_add]

private theorem rigidTransport_phaseMap_inverse {d : ℕ}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    cuspRigidCoordinateTransportPhaseMap O.symm (-O q₀) =
      cuspRigidCoordinateTransportPhaseMapInv O q₀ := by
  funext x
  rw [cuspRigidCoordinateTransportPhaseMap_apply,
    cuspRigidCoordinateTransportPhaseMapInv_apply]
  congr 1
  simp [map_add]

private theorem rigidTransport_configCut_iff {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) (hstand : GKEK.Standing U qa qb) (ε : ℝ) (hε : 0 < ε)
    (A B : Set (Phase d)) (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d)
    (S : Set (Pos d)) :
    S ∈ GKEK.configCuts hd U A B ↔
      cuspRigidPositionAffine O q₀ '' S ∈ GKEK.configCuts hd
        (fun q => U (O.symm q + q₀))
        (cuspRigidCoordinateTransportPhaseMap O q₀ '' A)
        (cuspRigidCoordinateTransportPhaseMap O q₀ '' B) := by
  constructor
  · exact rigidTransport_configCut_forward hd U qa qb hstand ε hε A B O q₀ S
  · intro hS
    let V : Pos d → ℝ := fun q => U (O.symm q + q₀)
    let F := cuspRigidPositionAffine O q₀
    have hcomp : (fun x => cuspRigidCoordinateTransportPhaseMap O.symm (-O q₀)
        (cuspRigidCoordinateTransportPhaseMap O q₀ x)) = id := by
      funext x
      rw [rigidTransport_phaseMap_inverse]
      exact cuspRigidCoordinateTransportPhaseMap_leftInv O q₀ x
    have hAimage : cuspRigidCoordinateTransportPhaseMap O.symm (-O q₀) ''
        (cuspRigidCoordinateTransportPhaseMap O q₀ '' A) = A := by
      rw [Set.image_image, hcomp]
      simp
    have hBimage : cuspRigidCoordinateTransportPhaseMap O.symm (-O q₀) ''
        (cuspRigidCoordinateTransportPhaseMap O q₀ '' B) = B := by
      rw [Set.image_image, hcomp]
      simp
    have hfinv : cuspRigidPositionAffine O.symm (-O q₀) = F.symm :=
      rigidTransport_positionAffine_inverse O q₀
    have himage : cuspRigidPositionAffine O.symm (-O q₀) '' (F '' S) = S := by
      rw [hfinv, Set.image_image]
      simp [F]
    have himageF : F.symm '' (F '' S) = S := by
      simpa only [hfinv] using himage
    have hpotential :
        (fun q => V (O.symm.symm q + -O q₀)) = U := by
      funext q
      simp [V, add_assoc]
    have hVstand : GKEK.Standing V (O (qa - q₀)) (O (qb - q₀)) :=
      rigidTransport_standing U qa qb hstand O q₀
    have hback := rigidTransport_configCut_forward hd V
      (O (qa - q₀)) (O (qb - q₀)) hVstand ε hε
      (cuspRigidCoordinateTransportPhaseMap O q₀ '' A)
      (cuspRigidCoordinateTransportPhaseMap O q₀ '' B)
      O.symm (-O q₀) (F '' S) hS
    have hback' := hback
    change cuspRigidPositionAffine O.symm (-O q₀) '' (F '' S) ∈
      GKEK.configCuts hd (fun q => V (O.symm.symm q + -O q₀))
        (cuspRigidCoordinateTransportPhaseMap O.symm (-O q₀) ''
          (cuspRigidCoordinateTransportPhaseMap O q₀ '' A))
        (cuspRigidCoordinateTransportPhaseMap O.symm (-O q₀) ''
          (cuspRigidCoordinateTransportPhaseMap O q₀ '' B)) at hback'
    rw [hfinv] at hback'
    rw [himageF, hpotential, hAimage, hBimage] at hback'
    exact hback'

private theorem rigidTransport_configArea_transformed {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d)
    (S : Set (Pos d)) :
    (∫⁻ q in cuspRigidPositionAffine O q₀ '' S,
      ENNReal.ofReal (Real.exp (-U (O.symm q + q₀) / ε)) ∂μHE[d - 1]) =
      (∫⁻ q in S, ENNReal.ofReal (Real.exp (-U q / ε)) ∂μHE[d - 1]) := by
  simpa only [cuspRigidPositionAffine_symm_apply] using
    rigidTransport_configArea U ε O q₀ S

/-- The transport of the cusp equations under rigid changes of coordinates, sourced. Rigid
coordinates give a weight-preserving bijection on configuration cuts and preserve the cusp geometric
capacity. -/
theorem cuspRigidConfigCutTransport {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) (hstand : GKEK.Standing U qa qb) (ε : ℝ) (hε : 0 < ε)
    (A B : Set (Phase d)) (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    let Fq := fun q => O (q - q₀)
    let Φ : Phase d → Phase d := fun x => Phase.mk (Fq x.q) (O x.p)
    let V := fun q => U (O.symm q + q₀)
    let A' := Φ '' A
    let B' := Φ '' B
    (∀ S, S ∈ GKEK.configCuts hd U A B ↔ Fq '' S ∈ GKEK.configCuts hd V A' B') ∧
    (∀ S, (∫⁻ q in Fq '' S, ENNReal.ofReal (Real.exp (-V q / ε)) ∂μHE[d - 1]) =
      (∫⁻ q in S, ENNReal.ofReal (Real.exp (-U q / ε)) ∂μHE[d - 1])) ∧
    GKEK.capCusp hd U A B ε = GKEK.capCusp hd V A' B' ε := by
  dsimp only
  let F := cuspRigidPositionAffine O q₀
  let Ψ := cuspRigidCoordinateTransportPhaseMap O q₀
  let A₀ := Ψ '' A
  let B₀ := Ψ '' B
  let C := GKEK.configCuts hd U A B
  let C' := GKEK.configCuts hd (fun q => U (O.symm q + q₀)) A₀ B₀
  let areaU : Set (Pos d) → ℝ≥0∞ := fun S =>
    ∫⁻ q in S, ENNReal.ofReal (Real.exp (-U q / ε)) ∂μHE[d - 1]
  let areaV : Set (Pos d) → ℝ≥0∞ := fun S =>
    ∫⁻ q in S, ENNReal.ofReal (Real.exp (-U (O.symm q + q₀) / ε)) ∂μHE[d - 1]
  have hcut : ∀ S, S ∈ C ↔ F '' S ∈ C' := by
    intro S
    exact rigidTransport_configCut_iff hd U qa qb hstand ε hε A B O q₀ S
  have harea : ∀ S, areaV (F '' S) = areaU S := by
    intro S
    exact rigidTransport_configArea_transformed U ε O q₀ S
  have hround (S : Set (Pos d)) : F '' (F.symm '' S) = S := by
    ext q
    simp [F]
  have hinf : (⨅ S ∈ C, areaU S) = ⨅ S ∈ C', areaV S := by
    apply le_antisymm
    · apply le_iInf
      intro T
      apply le_iInf
      intro hT
      let S := F.symm '' T
      have hmem : F '' S ∈ C' := by
        simpa [S, hround] using hT
      have hS : S ∈ C := (hcut S).2 hmem
      calc
        (⨅ S ∈ C, areaU S) ≤ areaU S :=
          iInf_le_of_le S (iInf_le_of_le hS le_rfl)
        _ = areaV (F '' S) := (harea S).symm
        _ = areaV T := by rw [hround]
    · apply le_iInf
      intro S
      apply le_iInf
      intro hS
      have hT : F '' S ∈ C' := (hcut S).1 hS
      calc
        (⨅ S ∈ C', areaV S) ≤ areaV (F '' S) :=
          iInf_le_of_le (F '' S) (iInf_le_of_le hT le_rfl)
        _ = areaU S := harea S
  refine ⟨?_, ?_, ?_⟩
  · intro S
    simpa only [C, C', F, Ψ, A₀, B₀, cuspRigidPositionAffine_apply,
      cuspRigidCoordinateTransportPhaseMap_apply] using hcut S
  · intro S
    simpa only [F, areaU, areaV, cuspRigidPositionAffine_apply] using harea S
  · have hC' : GKEK.configCuts hd (fun q => U (O.symm q + q₀))
        ((fun x => Phase.mk (O (x.q - q₀)) (O x.p)) '' A)
        ((fun x => Phase.mk (O (x.q - q₀)) (O x.p)) '' B) = C' := by
      simp [C', A₀, B₀, Ψ, cuspRigidCoordinateTransportPhaseMap_apply]
    simp only [GKEK.capCusp]
    rw [hC']
    change ENNReal.ofReal (ε * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2)) *
      (⨅ S ∈ C, areaU S) =
      ENNReal.ofReal (ε * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2)) *
        (⨅ S ∈ C', areaV S)
    rw [hinf]

private theorem rigidTransport_ae_differentiableAt_of_locallyLipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [MeasureTheory.Measure.IsAddHaarMeasure μ]
    (g : E → ℝ) (hg : LocallyLipschitz g) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ g x := by
  have hballs (n : ℕ) :
      ∀ᵐ x ∂μ,
        x ∈ Metric.closedBall (0 : E) (n : ℝ) →
          DifferentiableWithinAt ℝ g (Metric.closedBall (0 : E) (n : ℝ)) x := by
    obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall (0 : E) (n : ℝ)) hg.locallyLipschitzOn
    exact hK.ae_differentiableWithinAt_of_mem
  have hballDiff (n : ℕ) :
      ∀ᵐ x ∂(μ.restrict (Metric.ball (0 : E) (n : ℝ))),
        DifferentiableAt ℝ g x := by
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [hballs (n + 1)] with x hx hxball
    have hinner : x ∈ Metric.ball (0 : E) ((n + 1 : ℕ) : ℝ) :=
      Metric.ball_subset_ball (by norm_num) hxball
    have hclosed : x ∈ Metric.closedBall (0 : E) ((n + 1 : ℕ) : ℝ) :=
      Metric.ball_subset_closedBall hinner
    exact (hx hclosed).differentiableAt (Metric.closedBall_mem_nhds_of_mem hinner)
  have hcover : (⋃ n : ℕ, Metric.ball (0 : E) (n : ℝ)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt (dist x (0 : E))
    exact ⟨n, by simpa using hn⟩
  have hAE := (ae_restrict_iUnion_iff (μ := μ)
    (s := fun n : ℕ => Metric.ball (0 : E) (n : ℝ))
    (p := fun x => DifferentiableAt ℝ g x)).2 hballDiff
  simpa [hcover] using hAE

private theorem rigidTransport_gradient_comp_isometry_shift
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] (L : E ≃ₗᵢ[ℝ] E) (b : E)
    (g : E → ℝ) (x : E) (hg : DifferentiableAt ℝ g (L x + b)) :
    gradient (fun y => g (L y + b)) x = L.symm (gradient g (L x + b)) := by
  have hL : HasFDerivAt (fun y : E => L y + b) L.toContinuousLinearMap x := by
    have h : HasFDerivAt (fun y : E => L y) L.toContinuousLinearMap x :=
      L.toContinuousLinearMap.hasFDerivAt
    simpa using h.add_const b
  have hfd : fderiv ℝ (fun y : E => g (L y + b)) x =
      (fderiv ℝ g (L x + b)).comp L.toContinuousLinearMap := by
    rw [show (fun y : E => g (L y + b)) = g ∘ (fun y => L y + b) by rfl]
    rw [fderiv_comp x hg hL.differentiableAt, hL.fderiv]
  apply (InnerProductSpace.toDual ℝ E).injective
  apply ContinuousLinearMap.ext
  intro v
  rw [toDual_gradient, InnerProductSpace.toDual_apply_apply]
  rw [hfd, ContinuousLinearMap.comp_apply, ← inner_gradient_left]
  change inner ℝ (gradient g (L x + b)) (L v) =
    inner ℝ (L.symm (gradient g (L x + b))) v
  exact (L.symm.inner_map_eq_flip (gradient g (L x + b)) v).symm

private theorem rigidTransport_laplacian_comp_linearIsometryEquiv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] (L : E ≃ₗᵢ[ℝ] E) (g : E → ℝ)
    (hg : ContDiff ℝ 2 g) (x : E) :
    Δ (fun y => g (L y)) x = Δ g (L x) := by
  let b := stdOrthonormalBasis ℝ E
  let c := b.map L
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (fun y => g (L y)) b]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g c]
  apply Finset.sum_congr rfl
  intro i hi
  have hcomp := L.toContinuousLinearMap.iteratedFDeriv_comp_right (n := 2) hg x
    (i := 2) (by norm_num)
  change iteratedFDeriv ℝ 2 (g ∘ L) x = _ at hcomp
  rw [show (fun y : E => g (L y)) = g ∘ L by rfl]
  rw [hcomp]
  simp only [LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, b, c,
    OrthonormalBasis.map_apply]
  congr 1
  funext j
  fin_cases j <;> simp

private theorem rigidTransport_ae_phaseDifferentiable {d : ℕ} (U : Pos d → ℝ)
    (hUlip : LocallyLipschitz U) :
    ∀ᵐ x ∂(volume : Measure (Phase d)), DifferentiableAt ℝ U x.q := by
  have hdiff := rigidTransport_ae_differentiableAt_of_locallyLipschitz
    (volume : Measure (Pos d)) U hUlip
  have hdiffSet : MeasurableSet {q : Pos d | DifferentiableAt ℝ U q} :=
    measurableSet_of_differentiableAt ℝ U
  let bad : Set (Pos d × Pos d) := {y | ¬ DifferentiableAt ℝ U y.1}
  have hbad : MeasurableSet bad := by
    exact hdiffSet.compl.preimage measurable_fst
  have hprodBad : ∀ᵐ y ∂((volume : Measure (Pos d)).prod (volume : Measure (Pos d))),
      y ∉ bad := by
    apply (Measure.ae_prod_iff_ae_ae hbad.compl).2
    filter_upwards [hdiff] with q hq
    filter_upwards [] with p
    simpa [bad] using hq
  have hprod : ∀ᵐ y ∂((volume : Measure (Pos d)).prod (volume : Measure (Pos d))),
      DifferentiableAt ℝ U y.1 := by
    simpa [bad] using hprodBad
  have hbadNull : (volume : Measure (Pos d × Pos d)) bad = 0 := by
    have h := (ae_iff.mp hprod)
    simpa [bad, Measure.volume_eq_prod] using h
  have hcoords := WithLp.volume_preserving_ofLp (Pos d) (Pos d)
  have hphaseNull : (volume : Measure (Phase d))
      {x | ¬ DifferentiableAt ℝ U x.q} = 0 := by
    have hset : {x : Phase d | ¬ DifferentiableAt ℝ U x.q} =
        WithLp.ofLp ⁻¹' bad := by
      ext x
      simp [bad, Phase.q]
    rw [hset, hcoords.measure_preimage hbad.nullMeasurableSet]
    exact hbadNull
  exact ae_iff.mpr hphaseNull

private theorem rigidTransport_ae_timePhaseDifferentiable {d : ℕ} (U : Pos d → ℝ)
    (hUlip : LocallyLipschitz U) :
    ∀ᵐ z ∂(volume : Measure (ℝ × Phase d)), DifferentiableAt ℝ U z.2.q := by
  have hphase := rigidTransport_ae_phaseDifferentiable U hUlip
  have hdiffSet : MeasurableSet {q : Pos d | DifferentiableAt ℝ U q} :=
    measurableSet_of_differentiableAt ℝ U
  have hqmeas : Measurable (Phase.q : Phase d → Pos d) := by
    change Measurable (WithLp.fst : Phase d → Pos d)
    exact (WithLp.continuous_fst (2 : ℝ≥0∞) (Pos d) (Pos d)).measurable
  have hsetPhase : MeasurableSet
      {x : Phase d | DifferentiableAt ℝ U x.q} := hdiffSet.preimage hqmeas
  have hset : MeasurableSet
      {z : ℝ × Phase d | DifferentiableAt ℝ U z.2.q} :=
    hsetPhase.preimage measurable_snd
  have hprod : ∀ᵐ z ∂((volume : Measure ℝ).prod (volume : Measure (Phase d))),
      DifferentiableAt ℝ U z.2.q := by
    rw [Measure.ae_prod_iff_ae_ae hset]
    filter_upwards [] with t
    exact hphase
  simpa [Measure.volume_eq_prod] using hprod

private theorem rigidTransport_forceGradientAt {d : ℕ} (U : Pos d → ℝ)
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ q : Pos d)
    (hq : DifferentiableAt ℝ U q) :
    gradient (fun y => U (O.symm y + q₀)) (O (q - q₀)) = O (gradient U q) := by
  have hq' : DifferentiableAt ℝ U (O.symm (O (q - q₀)) + q₀) := by
    simpa using hq
  have hchain := rigidTransport_gradient_comp_isometry_shift
    O.symm q₀ U (O (q - q₀)) hq'
  simpa [O.map_sub, O.symm_apply_apply] using hchain

private theorem rigidTransport_forceGradient_ae_gibbs {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d)
    (hUlip : LocallyLipschitz U) :
    ∀ᵐ x ∂(gibbs U ε),
      gradient (fun q => U (O.symm q + q₀)) (O (x.q - q₀)) =
        O (gradient U x.q) := by
  have hvol := rigidTransport_ae_phaseDifferentiable U hUlip
  have hAC : gibbs U ε ≪ (volume : Measure (Phase d)) := by
    dsimp [gibbs]
    exact withDensity_absolutelyContinuous volume _
  filter_upwards [hvol.filter_mono hAC.ae_le] with x hx
  exact rigidTransport_forceGradientAt U O q₀ x.q hx

private theorem rigidTransport_ae_timePhaseForceGradient {d : ℕ} (U : Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    ∀ᵐ z ∂(volume : Measure (ℝ × Phase d)),
      gradient (fun q => U (O.symm q + q₀)) (O (z.2.q - q₀)) =
        O (gradient U z.2.q) := by
  filter_upwards [rigidTransport_ae_timePhaseDifferentiable U hUlip] with z hdiff
  exact rigidTransport_forceGradientAt U O q₀ z.2.q hdiff

private theorem rigidTransport_gradientQ {d : ℕ} (ψ : ℝ × Phase d → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d)
    (z : ℝ × Phase d) :
    gradQ (fun y => ψ (y.1, Phase.mk (O (y.2.q - q₀)) (O y.2.p))) z =
      O.symm (gradQ ψ (z.1, Phase.mk (O (z.2.q - q₀)) (O z.2.p))) := by
  let g : Pos d → ℝ := fun q => ψ (z.1, Phase.mk q (O z.2.p))
  let b : Pos d := -O q₀
  have hpair : ContDiff ℝ ∞ (fun q : Pos d => (q, O z.2.p)) := by fun_prop
  have hphase : ContDiff ℝ ∞ (fun q : Pos d => Phase.mk q (O z.2.p)) :=
    WithLp.contDiff_toLp.comp hpair
  have harg : ContDiff ℝ ∞ (fun q : Pos d => (z.1, Phase.mk q (O z.2.p))) := by
    exact contDiff_const.prodMk hphase
  have hgInf : ContDiff ℝ ∞ g := by
    dsimp [g]
    exact hψ.comp harg
  have hgC1 : ContDiff ℝ 1 g := hgInf.of_le (by norm_num)
  have hgd : DifferentiableAt ℝ g (O (z.2.q - q₀)) :=
    hgC1.contDiffAt.differentiableAt (by norm_num)
  have h := rigidTransport_gradient_comp_isometry_shift O b g z.2.q (by
    simpa [g, b, sub_eq_add_neg] using hgd)
  change gradient (fun q => ψ (z.1, Phase.mk (O (q - q₀)) (O z.2.p))) z.2.q =
    O.symm (gradient (fun q => ψ (z.1, Phase.mk q (O z.2.p))) (O (z.2.q - q₀)))
  have hfun : (fun q => ψ (z.1, Phase.mk (O (q - q₀)) (O z.2.p))) =
      fun q => g (O q + b) := by
    funext q
    simp [g, b, sub_eq_add_neg]
  rw [hfun]
  have hresult : gradient (fun q => g (O q + b)) z.2.q =
      O.symm (gradient g (O z.2.q + b)) := h
  rw [hresult]
  simp [g, b, sub_eq_add_neg]

private theorem rigidTransport_gradientP {d : ℕ} (ψ : ℝ × Phase d → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d)
    (z : ℝ × Phase d) :
    gradP (fun y => ψ (y.1, Phase.mk (O (y.2.q - q₀)) (O y.2.p))) z =
      O.symm (gradP ψ (z.1, Phase.mk (O (z.2.q - q₀)) (O z.2.p))) := by
  let g : Pos d → ℝ := fun p => ψ (z.1, Phase.mk (O (z.2.q - q₀)) p)
  have hpair : ContDiff ℝ ∞ (fun p : Pos d => (O (z.2.q - q₀), p)) := by fun_prop
  have hphase : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk (O (z.2.q - q₀)) p) :=
    WithLp.contDiff_toLp.comp hpair
  have harg : ContDiff ℝ ∞
      (fun p : Pos d => (z.1, Phase.mk (O (z.2.q - q₀)) p)) := by
    exact contDiff_const.prodMk hphase
  have hgInf : ContDiff ℝ ∞ g := by
    dsimp [g]
    exact hψ.comp harg
  have hgC1 : ContDiff ℝ 1 g := hgInf.of_le (by norm_num)
  have hgd : DifferentiableAt ℝ g (O z.2.p) :=
    hgC1.contDiffAt.differentiableAt (by norm_num)
  have h := rigidTransport_gradient_comp_isometry_shift O 0 g z.2.p (by simpa using hgd)
  change gradient (fun p => ψ (z.1, Phase.mk (O (z.2.q - q₀)) (O p))) z.2.p =
    O.symm (gradient (fun p => ψ (z.1, Phase.mk (O (z.2.q - q₀)) p)) (O z.2.p))
  simpa [g] using h

private theorem rigidTransport_lapP {d : ℕ} (ψ : ℝ × Phase d → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d)
    (z : ℝ × Phase d) :
    lapP (fun y => ψ (y.1, Phase.mk (O (y.2.q - q₀)) (O y.2.p))) z =
      lapP ψ (z.1, Phase.mk (O (z.2.q - q₀)) (O z.2.p)) := by
  let g : Pos d → ℝ := fun p => ψ (z.1, Phase.mk (O (z.2.q - q₀)) p)
  have hgc : ContDiff ℝ 2 g := by
    have hpair : ContDiff ℝ ∞ (fun p : Pos d => (O (z.2.q - q₀), p)) := by fun_prop
    have hphase : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk (O (z.2.q - q₀)) p) :=
      WithLp.contDiff_toLp.comp hpair
    have harg : ContDiff ℝ ∞
        (fun p : Pos d => (z.1, Phase.mk (O (z.2.q - q₀)) p)) :=
      contDiff_const.prodMk hphase
    have hgInf : ContDiff ℝ ∞ g := by
      dsimp [g]
      exact hψ.comp harg
    exact hgInf.of_le (by norm_num)
  have h := rigidTransport_laplacian_comp_linearIsometryEquiv O g hgc z.2.p
  change Δ (fun p => ψ (z.1, Phase.mk (O (z.2.q - q₀)) (O p))) z.2.p =
    Δ (fun p => ψ (z.1, Phase.mk (O (z.2.q - q₀)) p)) (O z.2.p)
  simpa [g] using h

private theorem rigidTransport_operatorAt {d : ℕ} (U : Pos d → ℝ)
    (γ ε : ℝ) (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) (z : ℝ × Phase d)
    (hforce : gradient (fun q => U (O.symm q + q₀)) (O (z.2.q - q₀)) =
      O (gradient U z.2.q)) :
    generator U γ ε (fun y => ψ (y.1, Phase.mk (O (y.2.q - q₀)) (O y.2.p))) z =
      generator (fun q => U (O.symm q + q₀)) γ ε ψ
        (z.1, Phase.mk (O (z.2.q - q₀)) (O z.2.p)) ∧
    adjOp U γ ε (fun y => ψ (y.1, Phase.mk (O (y.2.q - q₀)) (O y.2.p))) z =
      adjOp (fun q => U (O.symm q + q₀)) γ ε ψ
        (z.1, Phase.mk (O (z.2.q - q₀)) (O z.2.p)) := by
  have hq := rigidTransport_gradientQ ψ hψ O q₀ z
  have hp := rigidTransport_gradientP ψ hψ O q₀ z
  have hL := rigidTransport_lapP ψ hψ O q₀ z
  have hpq (g : Pos d) :
      inner ℝ z.2.p (O.symm g) = inner ℝ (O z.2.p) g :=
    (O.inner_map_eq_flip z.2.p g).symm
  have hpp (g : Pos d) :
      inner ℝ (gradient U z.2.q + γ • z.2.p) (O.symm g) =
        inner ℝ (O (gradient U z.2.q + γ • z.2.p)) g :=
    (O.inner_map_eq_flip (gradient U z.2.q + γ • z.2.p) g).symm
  have hpm (g : Pos d) :
      inner ℝ (gradient U z.2.q - γ • z.2.p) (O.symm g) =
        inner ℝ (O (gradient U z.2.q - γ • z.2.p)) g :=
    (O.inner_map_eq_flip (gradient U z.2.q - γ • z.2.p) g).symm
  have hforce' :
      gradient (fun q => U (O.symm q + q₀)) (O (z.2.q - q₀)) =
        O (gradient U z.2.q) := hforce
  have hqcoord : (Phase.mk (O (z.2.q - q₀)) (O z.2.p)).q =
      O (z.2.q - q₀) := by simp [Phase.q, Phase.mk]
  have hpcoord : (Phase.mk (O (z.2.q - q₀)) (O z.2.p)).p = O z.2.p :=
    by simp [Phase.p, Phase.mk]
  constructor
  · simp only [generator]
    rw [hq, hp, hL, hpq, hpp, hqcoord, hpcoord]
    simp only [map_add, map_smul]
    rw [← hforce']
  · simp only [adjOp]
    rw [hq, hp, hL, hpq, hpm, hqcoord, hpcoord]
    simp only [map_sub, map_smul]
    rw [← hforce']
    simp only [map_sub]

private theorem rigidTransport_operatorAt_ae_gibbs {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d)
    (hUlip : LocallyLipschitz U) (ψ : ℝ × Phase d → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (t : ℝ) :
    ∀ᵐ x ∂(gibbs U ε),
      adjOp U γ ε (fun y => ψ (y.1, cuspRigidCoordinateTransportPhaseMap O q₀ y.2))
          (t, x) =
        adjOp (fun q => U (O.symm q + q₀)) γ ε ψ
          (t, cuspRigidCoordinateTransportPhaseMap O q₀ x) := by
  filter_upwards [rigidTransport_forceGradient_ae_gibbs U ε O q₀
      hUlip] with x hx
  simpa only [cuspRigidCoordinateTransportPhaseMap_apply] using
    (rigidTransport_operatorAt U γ ε ψ hψ O q₀ (t, x) hx).2

private theorem rigidTransport_operator {d : ℕ} (U : Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (γ ε : ℝ) (ψ : ℝ × Phase d → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    ∀ᵐ z ∂(volume : Measure (ℝ × Phase d)),
      generator U γ ε (fun y => ψ (y.1, Phase.mk (O (y.2.q - q₀)) (O y.2.p))) z =
        generator (fun q => U (O.symm q + q₀)) γ ε ψ
          (z.1, Phase.mk (O (z.2.q - q₀)) (O z.2.p)) ∧
      adjOp U γ ε (fun y => ψ (y.1, Phase.mk (O (y.2.q - q₀)) (O y.2.p))) z =
        adjOp (fun q => U (O.symm q + q₀)) γ ε ψ
          (z.1, Phase.mk (O (z.2.q - q₀)) (O z.2.p)) := by
  filter_upwards [rigidTransport_ae_timePhaseForceGradient U hUlip O q₀] with z hforce
  exact rigidTransport_operatorAt U γ ε ψ hψ O q₀ z hforce

/-- Helper export for the transport of the cusp equations under rigid changes of coordinates,
sourced. It records the transported Hamiltonian, Gibbs normalization and standing assumptions. -/
theorem cuspRigidCoordinateBase {d : ℕ} (U : Pos d → ℝ) (qa qb : Pos d)
    (hstand : GKEK.Standing U qa qb) (ε : ℝ) (hε : 0 < ε)
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    (∀ x, ham (fun q => U (O.symm q + q₀))
      (Phase.mk (O (x.q - q₀)) (O x.p)) = ham U x) ∧
    (∀ x, gibbsDensity (fun q => U (O.symm q + q₀)) ε
      (Phase.mk (O (x.q - q₀)) (O x.p)) = gibbsDensity U ε x) ∧
    Measure.map (fun x => Phase.mk (O (x.q - q₀)) (O x.p)) (gibbs U ε) =
      gibbs (fun q => U (O.symm q + q₀)) ε ∧
    gibbsTotalMass (fun q => U (O.symm q + q₀)) ε = gibbsTotalMass U ε ∧
    GKEK.Standing (fun q => U (O.symm q + q₀)) (O (qa - q₀)) (O (qb - q₀)) := by
  have _positiveEpsilon := hε
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact rigidTransport_hamiltonian U O q₀ x
  · intro x
    exact rigidTransport_gibbsDensity U ε O q₀ x
  · have hfun : (fun x : Phase d => Phase.mk (O (x.q - q₀)) (O x.p)) =
        cuspRigidCoordinateTransportPhaseMap O q₀ := by
      funext x
      exact (cuspRigidCoordinateTransportPhaseMap_apply O q₀ x).symm
    rw [hfun]
    exact rigidTransport_gibbs_map U ε O q₀
  · exact rigidTransport_gibbs_totalMass U ε O q₀
  · exact rigidTransport_standing U qa qb hstand O q₀


/-- Helper export for the transport of the cusp equations under rigid changes of coordinates,
sourced. It transports the common level, both terminals, their tilted ellipsoids, and disjointness
under the fixed phase-space isometry. -/
theorem cuspRigidGeometricTransport {d : ℕ} (U : Pos d → ℝ)
    (qa qb : Pos d) (hstand : GKEK.Standing U qa qb) (lam : ℝ)
    (hlevel : GKEK.IsLevel U qa qb lam)
    (A B : Set (Phase d)) (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B) (hAB : Disjoint A B)
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    let Φ : Phase d → Phase d := fun x => Phase.mk (O (x.q - q₀)) (O x.p)
    GKEK.IsLevel (fun q => U (O.symm q + q₀)) (O (qa - q₀)) (O (qb - q₀)) lam ∧
    (GKEK.IsTerminal (fun q => U (O.symm q + q₀)) lam (O (qa - q₀)) (Φ '' A)) ∧
    (GKEK.IsTerminal (fun q => U (O.symm q + q₀)) lam (O (qb - q₀)) (Φ '' B)) ∧
    (∀ θ r, 0 < θ → 0 < r →
      Φ '' tiltedEllipsoid qa θ r = tiltedEllipsoid (O (qa - q₀)) θ r) ∧
    (∀ θ r, 0 < θ → 0 < r →
      Φ '' tiltedEllipsoid qb θ r = tiltedEllipsoid (O (qb - q₀)) θ r) ∧
    Disjoint (Φ '' A) (Φ '' B) := by
  have _standing := hstand
  let Φ : Phase d → Phase d := fun x => Phase.mk (O (x.q - q₀)) (O x.p)
  have hΦ : Φ = cuspRigidCoordinateTransportPhaseMap O q₀ := by
    funext x
    exact (cuspRigidCoordinateTransportPhaseMap_apply O q₀ x).symm
  have hqa : U qa < lam := lt_of_le_of_lt (le_max_left _ _) hlevel.1
  have hqb : U qb < lam := lt_of_le_of_lt (le_max_right _ _) hlevel.1
  refine ⟨rigidTransport_isLevel U qa qb lam hlevel O q₀, ?_, ?_, ?_, ?_, ?_⟩
  · change GKEK.IsTerminal (fun q => U (O.symm q + q₀)) lam
      (O (qa - q₀)) (Φ '' A)
    rw [hΦ]
    exact rigidTransport_terminal U lam qa A hqa hA O q₀
  · change GKEK.IsTerminal (fun q => U (O.symm q + q₀)) lam
      (O (qb - q₀)) (Φ '' B)
    rw [hΦ]
    exact rigidTransport_terminal U lam qb B hqb hB O q₀
  · intro θ r hθ hr
    change Φ '' tiltedEllipsoid qa θ r = tiltedEllipsoid (O (qa - q₀)) θ r
    rw [hΦ]
    exact rigidTransport_tiltedEllipsoid O q₀ qa θ r
  · intro θ r hθ hr
    change Φ '' tiltedEllipsoid qb θ r = tiltedEllipsoid (O (qb - q₀)) θ r
    rw [hΦ]
    exact rigidTransport_tiltedEllipsoid O q₀ qb θ r
  · change Disjoint (Φ '' A) (Φ '' B)
    rw [hΦ]
    exact rigidTransport_disjointImage A B hAB O q₀

/-- Helper export for the transport of the cusp equations under rigid changes of coordinates,
sourced. It proves the a.e. generator and Gibbs-adjoint intertwining under the rigid phase-space
coordinates. -/
theorem cuspRigidOperatorTransport {d : ℕ} (U : Pos d → ℝ)
    (qa qb : Pos d) (hstand : GKEK.Standing U qa qb)
    (γ : ℝ) (hγ : 0 < γ) (ε : ℝ) (hε : 0 < ε)
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d)
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    ∀ᵐ z ∂(volume : Measure (ℝ × Phase d)),
      generator U γ ε (fun y => ψ (y.1, Phase.mk (O (y.2.q - q₀)) (O y.2.p))) z =
        generator (fun q => U (O.symm q + q₀)) γ ε ψ
          (z.1, Phase.mk (O (z.2.q - q₀)) (O z.2.p)) ∧
      adjOp U γ ε (fun y => ψ (y.1, Phase.mk (O (y.2.q - q₀)) (O y.2.p))) z =
        adjOp (fun q => U (O.symm q + q₀)) γ ε ψ
          (z.1, Phase.mk (O (z.2.q - q₀)) (O z.2.p)) := by
  have _positiveGamma := hγ
  have _positiveEpsilon := hε
  exact rigidTransport_operator U hstand.lip γ ε ψ hψ O q₀

private theorem rigidTransport_finiteKilledSolution {d : ℕ}
    (U : Pos d → ℝ) (γ ε T k : ℝ) (hk : 0 < k) (B : Set (Phase d))
    (u : ℝ → Phase d → ℝ) (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d)
    (hUlip : LocallyLipschitz U)
    (hsol : IsFiniteStripKilledSolution U γ ε T k B u) :
    IsFiniteStripKilledSolution (fun q => U (O.symm q + q₀)) γ ε T k
      (cuspRigidCoordinateTransportPhaseMap O q₀ '' B)
      (fun t y => u t (cuspRigidCoordinateTransportPhaseMapInv O q₀ y)) := by
  let Φ := cuspRigidCoordinateTransportPhaseMap O q₀
  let Φinv := cuspRigidCoordinateTransportPhaseMapInv O q₀
  let V : Pos d → ℝ := fun q => U (O.symm q + q₀)
  let B' := Φ '' B
  let v : ℝ → Phase d → ℝ := fun t y => u t (Φinv y)
  let H := cuspRigidCoordinateTransportSpacetimeMap O q₀
  let Hinv := cuspRigidCoordinateTransportSpacetimeMapInv O q₀
  let μU := gibbs U ε
  let μV := gibbs V ε
  have volMP : MeasurePreserving Φinv (volume : Measure (Phase d)) volume := by
    simpa only [Φinv] using rigidTransport_phaseInv_volume_measurePreserving O q₀
  change IsKineticCauchySolution .forward U γ ε T
    (Bᶜ.indicator (fun _ => 1)) (fun _ => 0)
    (fun x => k * B.indicator (fun _ => 1) x) u at hsol
  rcases hsol with ⟨hdata, hbounded, hinitial, hgraph, hslice, hcont, hweak⟩
  change IsKineticCauchySolution .forward V γ ε T
    (B'ᶜ.indicator (fun _ => 1)) (fun _ => 0)
    (fun x => k * B'.indicator (fun _ => 1) x) v
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hdata with ⟨hT, hf, hg, hκ, hκpos⟩
    constructor
    · exact hT
    · refine ⟨?_, ?_, ?_, ?_⟩
      · have hvolMP : MeasurePreserving Φinv (volume : Measure (Phase d)) volume := by
          simpa only [Φinv] using volMP
        have hvolMP' := hvolMP.restrict_preimage MeasurableSet.univ
        have hcomp := hf.comp_measurePreserving hvolMP'
        have hpre : (fun y => B'ᶜ.indicator (fun _ => (1 : ℝ)) y) =
            (fun y => Bᶜ.indicator (fun _ => (1 : ℝ)) (Φinv y)) := by
          simpa [B', Φ, Φinv] using rigidTransport_phaseIndicator_preimage B O q₀
        change MemLp (fun y => B'ᶜ.indicator (fun _ => (1 : ℝ)) y) ⊤
          (volume.restrict (Set.univ : Set (Phase d)))
        rw [hpre]
        simpa [Function.comp_def] using hcomp
      · exact MemLp.zero
      · have hvolMP : MeasurePreserving Φinv (volume : Measure (Phase d)) volume := by
          simpa only [Φinv] using volMP
        have hvolMP' := hvolMP.restrict_preimage MeasurableSet.univ
        have hcomp := hκ.comp_measurePreserving hvolMP'
        have hκeq : (fun y => k * B'.indicator (fun _ => (1 : ℝ)) y) =
            fun y => (fun x => k * B.indicator (fun _ => (1 : ℝ)) x) (Φinv y) := by
          funext y
          classical
          simp only [Set.indicator]
          rw [rigidTransport_phaseImage_mem B O q₀ y]
        rw [hκeq]
        exact hcomp
      · filter_upwards [] with y
        simp only [Set.indicator]
        split_ifs <;> positivity
  · have hMP := rigidTransport_spacetimeVolumeInv_restrict O q₀
      (Icc (0 : ℝ) T) measurableSet_Icc
    have hcomp := hbounded.comp_measurePreserving hMP
    have hvEq : Function.uncurry v = (Function.uncurry u) ∘ Hinv := by
      funext z
      rfl
    change MemLp (Function.uncurry v) ⊤
      (volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (Phase d))))
    rw [hvEq]
    exact hcomp
  · have hMP := rigidTransport_gibbsInv_measurePreserving U ε O q₀
    have hcomp := hMP.quasiMeasurePreserving.ae_eq_comp hinitial
    have hpre : (fun y => (B'ᶜ).indicator (fun _ => (1 : ℝ)) y) =
        (fun y => (Bᶜ).indicator (fun _ => (1 : ℝ)) (Φinv y)) := by
      simpa [B', Φ, Φinv] using rigidTransport_phaseIndicator_preimage B O q₀
    filter_upwards [hcomp] with y hy
    rw [congrFun hpre y]
    simpa [v, Φinv, V] using hy
  · rcases hgraph with ⟨G, huMem, hGMem, hweakG⟩
    let Gv : ℝ × Phase d → Pos d := fun z => O (G (Hinv z))
    have hMPInv : MeasurePreserving Hinv
        ((volume.restrict (Ioo 0 T)).prod μV)
        ((volume.restrict (Ioo 0 T)).prod μU) := by
      simpa [Hinv, μU, μV, V] using
        rigidTransport_gibbsSpacetimeInv_measurePreserving U ε O q₀ (Ioo 0 T)
    have huV := huMem.comp_measurePreserving hMPInv
    have hGVcomp := hGMem.comp_measurePreserving hMPInv
    have hGV := hGVcomp.continuousLinearMap_comp O.toContinuousLinearMap
    have hW := rigidTransport_weakSpacetimeGradient O q₀
      (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) (Function.uncurry u) G hweakG
    have hDimage : H '' (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) =
        Ioo 0 T ×ˢ Set.univ := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        simpa [H, cuspRigidCoordinateTransportSpacetimeMap,
          cuspRigidCoordinateTransportPhaseMap] using hw
      · intro hz
        refine ⟨Hinv z, ?_, ?_⟩
        · simpa [Hinv, cuspRigidCoordinateTransportSpacetimeMapInv,
            cuspRigidCoordinateTransportPhaseMapInv] using hz
        · simp [H, Hinv, cuspRigidCoordinateTransportSpacetimeMap,
            cuspRigidCoordinateTransportSpacetimeMapInv,
            cuspRigidCoordinateTransportPhaseMap,
            cuspRigidCoordinateTransportPhaseMapInv]
    have hWvDirect : HasWeakMomentumGradientSpacetimeOn
        (Ioo 0 T ×ˢ (Set.univ : Set (Phase d)))
        (fun z => u z.1 (Φinv z.2))
        (fun z => O (G (z.1, Φinv z.2))) := by
        simpa [hDimage, H, Hinv, Φinv, cuspRigidCoordinateTransportSpacetimeMap,
        cuspRigidCoordinateTransportSpacetimeMapInv,
        cuspRigidCoordinateTransportPhaseMapInv] using hW
    have hWv : HasWeakMomentumGradientSpacetimeOn
        (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) (Function.uncurry v) Gv := by
      change HasWeakMomentumGradientSpacetimeOn _
        (fun z => u z.1 (Φinv z.2)) (fun z => O (G (z.1, Φinv z.2)))
      exact hWvDirect
    refine ⟨Gv, ?_, ?_, hWv⟩
    · have huVdirect : MemLp (fun z => u z.1 (Φinv z.2)) 2
          ((volume.restrict (Ioo 0 T)).prod μV) := by
        simpa [Hinv, Φinv, cuspRigidCoordinateTransportSpacetimeMapInv,
          cuspRigidCoordinateTransportPhaseMapInv, Function.comp_def] using huV
      change MemLp (fun z => u z.1 (Φinv z.2)) 2
        ((volume.restrict (Ioo 0 T)).prod μV)
      exact huVdirect
    · simpa [Gv, Hinv, cuspRigidCoordinateTransportSpacetimeMapInv,
        cuspRigidCoordinateTransportPhaseMapInv] using hGV
  · intro t ht
    have hMP := rigidTransport_gibbsInv_measurePreserving U ε O q₀
    have hcomp := (hslice t ht).comp_measurePreserving hMP
    change MemLp (u t ∘ Φinv) 2 μV
    simpa [Function.comp_def, V] using hcomp
  · intro t₀ ht₀
    have hEq (t : ℝ) :
        (∫ y, (v t y - v t₀ y) ^ 2 ∂μV) =
          ∫ x, (u t x - u t₀ x) ^ 2 ∂μU := by
      have hMP := rigidTransport_gibbsInv_measurePreserving U ε O q₀
      simpa [v, Φinv, V, μU, μV] using hMP.integral_comp
        (cuspRigidCoordinateTransportPhaseHomeomorph O q₀).symm.measurableEmbedding
        (fun x => (u t x - u t₀ x) ^ 2)
    have hfun : (fun t => ∫ y, (v t y - v t₀ y) ^ 2 ∂μV) =
        fun t => ∫ x, (u t x - u t₀ x) ^ 2 ∂μU := by
      funext t
      exact hEq t
    rw [hfun]
    exact hcont t₀ ht₀
  · intro ψ hψ
    let ψU : ℝ × Phase d → ℝ := fun z => ψ (H z)
    have hψU := rigidTransport_finiteStripTest_comp O q₀ T ψ hψ
    have hsource := hweak ψU hψU
    have hleftInner (t : ℝ) :
        (∫ y, v t y * (-dT ψ (t, y) - adjOp V γ ε ψ (t, y)
          + (k * B'.indicator (fun _ => (1 : ℝ)) y) * ψ (t, y)) ∂μV) =
        ∫ x, u t x * (-dT ψU (t, x) - adjOp U γ ε ψU (t, x)
          + (k * B.indicator (fun _ => (1 : ℝ)) x) * ψU (t, x)) ∂μU := by
      let F : Phase d → ℝ := fun y => v t y * (-dT ψ (t, y) - adjOp V γ ε ψ (t, y)
        + (k * B'.indicator (fun _ => (1 : ℝ)) y) * ψ (t, y))
      have hMP := rigidTransport_gibbs_measurePreserving U ε O q₀
      rw [← hMP.integral_comp
        (cuspRigidCoordinateTransportPhaseHomeomorph O q₀).measurableEmbedding F]
      apply integral_congr_ae
      filter_upwards [rigidTransport_operatorAt_ae_gibbs U γ ε O q₀ hUlip
        ψ hψ.1.1 t] with x hx
      have htestMap : ψU = fun z => ψ (z.1, Φ z.2) := by
        funext z
        simp [ψU, H, Φ, cuspRigidCoordinateTransportSpacetimeMap]
      have hdt : dT ψU (t, x) = dT ψ (t, Φ x) := by
        simpa [htestMap, H, Φ, cuspRigidCoordinateTransportSpacetimeMap] using
          rigidTransport_dT_comp O q₀ ψ (t, x)
      have hκpoint : B'.indicator (fun _ => (1 : ℝ)) (Φ x) =
          B.indicator (fun _ => (1 : ℝ)) x := by
        classical
        simp only [Set.indicator]
        rw [rigidTransport_phaseImage_mem B O q₀ (Φ x)]
        simp [Φ, cuspRigidCoordinateTransportPhaseMap_leftInv]
      have hInv : Φinv (Φ x) = x := by
        simpa only [Φinv, Φ] using cuspRigidCoordinateTransportPhaseMap_leftInv O q₀ x
      change u t (Φinv (Φ x)) * (-dT ψ (t, Φ x) - adjOp V γ ε ψ (t, Φ x)
        + (k * B'.indicator (fun _ => (1 : ℝ)) (Φ x)) * ψ (t, Φ x)) =
        u t x * (-dT ψU (t, x) - adjOp U γ ε ψU (t, x)
          + (k * B.indicator (fun _ => (1 : ℝ)) x) * ψU (t, x))
      rw [hInv, hdt, htestMap, hx, hκpoint]
    have hleft :
        (∫ t in Ioo 0 T, ∫ y, v t y * (-dT ψ (t, y) - adjOp V γ ε ψ (t, y)
          + (k * B'.indicator (fun _ => (1 : ℝ)) y) * ψ (t, y)) ∂μV ∂volume) =
        ∫ t in Ioo 0 T, ∫ x, u t x * (-dT ψU (t, x) - adjOp U γ ε ψU (t, x)
          + (k * B.indicator (fun _ => (1 : ℝ)) x) * ψU (t, x)) ∂μU ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with t
      exact hleftInner t
    have hinit :
        (∫ y, (B'ᶜ).indicator (fun _ => (1 : ℝ)) y * ψ (0, y) ∂μV) =
          ∫ x, (Bᶜ).indicator (fun _ => (1 : ℝ)) x * ψU (0, x) ∂μU := by
      let F : Phase d → ℝ := fun y => (B'ᶜ).indicator (fun _ => (1 : ℝ)) y * ψ (0, y)
      have hMP := rigidTransport_gibbs_measurePreserving U ε O q₀
      rw [← hMP.integral_comp
        (cuspRigidCoordinateTransportPhaseHomeomorph O q₀).measurableEmbedding F]
      apply integral_congr_ae
      filter_upwards [] with x
      have hind : (B'ᶜ).indicator (fun _ => (1 : ℝ)) (Φ x) =
          Bᶜ.indicator (fun _ => (1 : ℝ)) x := by
        classical
        have hmem' : Φ x ∈ B' ↔ x ∈ B := by
          simpa [B', Φ, Φinv, cuspRigidCoordinateTransportPhaseMap_leftInv] using
            rigidTransport_phaseImage_mem B O q₀ (Φ x)
        simp only [Set.indicator, Set.mem_compl_iff]
        rw [hmem']
      have htest : ψU (0, x) = ψ (0, Φ x) := by
        simp [ψU, H, Φ, cuspRigidCoordinateTransportSpacetimeMap]
      change (B'ᶜ).indicator (fun _ => (1 : ℝ)) (Φ x) * ψ (0, Φ x) =
        Bᶜ.indicator (fun _ => (1 : ℝ)) x * ψU (0, x)
      rw [hind, htest]
    have hsource' :
        (∫ t in Ioo 0 T, ∫ x, u t x * (-dT ψU (t, x)
          - adjOp U γ ε ψU (t, x)
          + (k * B.indicator (fun _ => (1 : ℝ)) x) * ψU (t, x)) ∂μU ∂volume) =
        ∫ x, (Bᶜ).indicator (fun _ => (1 : ℝ)) x * ψU (0, x) ∂μU := by
      simpa [GKEK.gibbsAdjointTestOperator] using hsource
    have hfinal :
        (∫ t in Ioo 0 T, ∫ y, v t y * (-dT ψ (t, y) - adjOp V γ ε ψ (t, y)
          + (k * B'.indicator (fun _ => (1 : ℝ)) y) * ψ (t, y)) ∂μV ∂volume) =
        ∫ y, (B'ᶜ).indicator (fun _ => (1 : ℝ)) y * ψ (0, y) ∂μV := by
      calc
      (∫ t in Ioo 0 T, ∫ y, v t y * (-dT ψ (t, y) - adjOp V γ ε ψ (t, y)
        + (k * B'.indicator (fun _ => (1 : ℝ)) y) * ψ (t, y)) ∂μV ∂volume) =
          ∫ t in Ioo 0 T, ∫ x, u t x * (-dT ψU (t, x) - adjOp U γ ε ψU (t, x)
            + (k * B.indicator (fun _ => (1 : ℝ)) x) * ψU (t, x)) ∂μU ∂volume := hleft
      _ = ∫ x, (Bᶜ).indicator (fun _ => (1 : ℝ)) x * ψU (0, x) ∂μU := hsource'
      _ = ∫ y, (B'ᶜ).indicator (fun _ => (1 : ℝ)) y * ψ (0, y) ∂μV := hinit.symm
    simpa [GKEK.gibbsAdjointTestOperator] using hfinal

private theorem rigidTransport_finiteKilledSolutionRepresentatives {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1)
    (U : Pos d → ℝ) (qa qb : Pos d) (hstand : Standing U qa qb)
    (γ ε T k : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T) (hk : 0 < k)
    (B : Set (Phase d)) (u : ℝ → Phase d → ℝ)
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d)
    (hsol : IsFiniteStripKilledSolution U γ ε T k B u) :
    ∃ v : ℝ → Phase d → ℝ,
      IsFiniteStripKilledSolution (fun q => U (O.symm q + q₀)) γ ε T k
        (cuspRigidCoordinateTransportPhaseMap O q₀ '' B) v ∧
      (∀ t ∈ Icc 0 T, v t =ᵐ[gibbs (fun q => U (O.symm q + q₀)) ε]
        (fun y => u t (cuspRigidCoordinateTransportPhaseMapInv O q₀ y))) ∧
      ∃ uRep vRep : ℝ × Phase d → ℝ,
        (∀ t ∈ Ioo 0 T, (fun x => uRep (t, x)) =ᵐ[gibbs U ε] (u t)) ∧
        (∀ t ∈ Ioo 0 T, (fun x => vRep (t, x)) =ᵐ[
          gibbs (fun q => U (O.symm q + q₀)) ε] (v t)) ∧
        ContinuousOn uRep (Ioo 0 T ×ˢ Set.univ) ∧
        ContinuousOn vRep (Ioo 0 T ×ˢ Set.univ) ∧
        ∀ t ∈ Ioo 0 T, ∀ x,
          vRep (t, cuspRigidCoordinateTransportPhaseMap O q₀ x) = uRep (t, x) := by
  let V : Pos d → ℝ := fun q => U (O.symm q + q₀)
  let Φ := cuspRigidCoordinateTransportPhaseMap O q₀
  let Φinv := cuspRigidCoordinateTransportPhaseMapInv O q₀
  let B' := Φ '' B
  let v : ℝ → Phase d → ℝ := fun t y => u t (Φinv y)
  let Hinv := cuspRigidCoordinateTransportSpacetimeMapInv O q₀
  let H := cuspRigidCoordinateTransportSpacetimeHomeomorph O q₀
  have hHsymm : H.symm = Hinv := by
    funext z
    rfl
  let μU := gibbs U ε
  let μV := gibbs V ε
  have hdNat : d = (d - 1) + 1 := by simpa using hd
  have hdPos : 1 ≤ d := by omega
  have hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U := by
    obtain ⟨c, hc, C, hcoercive⟩ := hstand.coercive
    refine ⟨c, max C 0, hc, le_max_right _ _, ?_⟩
    intro q
    calc
      c * ‖q‖ ^ 2 - max C 0 ≤ c * ‖q‖ ^ 2 - C :=
        sub_le_sub_left (le_max_left C 0) _
      _ ≤ U q := hcoercive q
  have hconfNonneg : ∀ q, 0 ≤ U q := hstand.nonneg
  let f : Phase d → ℝ := Bᶜ.indicator (fun _ => (1 : ℝ))
  let g : ℝ × Phase d → ℝ := fun _ => 0
  let κ : Phase d → ℝ := fun x => k * B.indicator (fun _ => (1 : ℝ)) x
  have hsolution : IsKineticCauchySolution .forward U γ ε T f g κ u := by
    simpa [IsFiniteStripKilledSolution, f, g, κ] using hsol
  have hPde :=
    (GKEK.Internal.Cauchy.pdeKineticEvolution hdPos U γ ε hγ hε hstand.lip).2.2.1
      T hT hconfNonneg hConf f g κ hsolution.data.2 .forward
  rcases hPde with ⟨u₀, hu₀, huniq, _, _, _, hRep⟩
  rcases hRep with ⟨uRep, huRepCont, huRepAE, _⟩
  have hAC : μU ≪ (volume : Measure (Phase d)) := by
    dsimp [μU, gibbs]
    exact withDensity_absolutelyContinuous volume _
  let vRep : ℝ × Phase d → ℝ := fun z => uRep (Hinv z)
  have huRepOn : ContinuousOn uRep (Ioo 0 T ×ˢ Set.univ) :=
    huRepCont.mono (Set.prod_mono Ioo_subset_Ioc_self (Subset.rfl))
  have hvRepOn : ContinuousOn vRep (Ioo 0 T ×ˢ Set.univ) := by
    apply huRepOn.comp
      H.symm.continuous.continuousOn
    intro z hz
    rw [hHsymm]
    simpa [Hinv, cuspRigidCoordinateTransportSpacetimeMapInv,
      cuspRigidCoordinateTransportPhaseMapInv] using hz
  have huRepAEGibbs (t : ℝ) (ht : t ∈ Ioo 0 T) :
      (fun x => uRep (t, x)) =ᵐ[μU] u t := by
    have htpos : 0 < t := ht.1
    have htle : t ≤ T := le_of_lt ht.2
    have hRepVol := huRepAE t htpos htle
    have hRepμ := hAC.ae_eq hRepVol
    have huniqμ := huniq u hsolution t ⟨le_of_lt ht.1, htle⟩
    exact hRepμ.trans huniqμ
  have hvRepAEGibbs (t : ℝ) (ht : t ∈ Ioo 0 T) :
      (fun y => vRep (t, y)) =ᵐ[μV] v t := by
    have hcomp :=
      (rigidTransport_gibbsInv_measurePreserving U ε O q₀).quasiMeasurePreserving.ae_eq_comp
        (huRepAEGibbs t ht)
    simpa [vRep, Hinv, v, Φinv, μU, μV, V,
      cuspRigidCoordinateTransportSpacetimeMapInv,
      cuspRigidCoordinateTransportPhaseMapInv, Function.comp_def] using hcomp
  have hpoint : ∀ t ∈ Ioo 0 T, ∀ x, vRep (t, Φ x) = uRep (t, x) := by
    intro t ht x
    change uRep (t, Φinv (Φ x)) = uRep (t, x)
    rw [show Φinv (Φ x) = x by
      simpa [Φinv, Φ] using cuspRigidCoordinateTransportPhaseMap_leftInv O q₀ x]
  refine ⟨v, ?_, ?_, ⟨uRep, vRep, ?_, ?_, huRepOn, hvRepOn, hpoint⟩⟩
  · exact rigidTransport_finiteKilledSolution U γ ε T k hk B u O q₀ hstand.lip hsol
  · intro t ht
    exact Filter.Eventually.of_forall (fun y => rfl)
  · intro t ht
    exact huRepAEGibbs t ht
  · intro t ht
    exact hvRepAEGibbs t ht

private theorem rigidTransport_test_comp {d : ℕ} (O : Pos d ≃ₗᵢ[ℝ] Pos d)
    (q₀ : Pos d) (ψ : ℝ × Phase d → ℝ) (hψ : IsTest ψ) :
    IsTest (fun z => ψ (cuspRigidCoordinateTransportSpacetimeMap O q₀ z)) := by
  refine ⟨hψ.1.comp (rigidTransport_spacetimeMap_contDiff O q₀), ?_⟩
  exact hψ.2.comp_homeomorph (cuspRigidCoordinateTransportSpacetimeHomeomorph O q₀)

private theorem rigidTransport_tsupp_comp {d : ℕ} (O : Pos d ≃ₗᵢ[ℝ] Pos d)
    (q₀ : Pos d) (ψ : ℝ × Phase d → ℝ) :
    tsupport (fun z => ψ (cuspRigidCoordinateTransportSpacetimeMap O q₀ z)) =
      (cuspRigidCoordinateTransportSpacetimeHomeomorph O q₀) ⁻¹' tsupport ψ := by
  have hfun : (fun z => ψ (cuspRigidCoordinateTransportSpacetimeMap O q₀ z)) =
      ψ ∘ cuspRigidCoordinateTransportSpacetimeHomeomorph O q₀ := rfl
  rw [hfun]
  exact tsupport_comp_eq_preimage ψ (cuspRigidCoordinateTransportSpacetimeHomeomorph O q₀)

private theorem rigidTransport_continuousPositiveTimeSlice {d : ℕ}
    (w : ℝ → Phase d → ℝ)
    (hw : ContinuousOn (Function.uncurry w) (Ioi 0 ×ˢ (Set.univ : Set (Phase d))))
    (s : ℝ) (hs : 0 < s) : Continuous (w s) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hx : (s, x) ∈ Ioi 0 ×ˢ (Set.univ : Set (Phase d)) := by
    exact Set.mem_prod.mpr ⟨hs, Set.mem_univ _⟩
  have hAt := hw.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hx)
  have hmap : ContinuousAt (fun y : Phase d => (s, y)) x :=
    continuousAt_const.prodMk continuousAt_id
  have hcomp := hAt.comp hmap
  change ContinuousAt (w s) x
  exact hcomp

private theorem rigidTransport_penalizedSolution {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (B : Set (Phase d)) (k : ℝ)
    (w : ℝ → Phase d → ℝ) (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d)
    (hUlip : LocallyLipschitz U) (hpen : IsPenalizedSolution U γ ε B k w) :
    IsPenalizedSolution (fun q => U (O.symm q + q₀)) γ ε
      (cuspRigidCoordinateTransportPhaseMap O q₀ '' B) k
      (fun t y => w t (cuspRigidCoordinateTransportPhaseMapInv O q₀ y)) := by
  let Φ := cuspRigidCoordinateTransportPhaseMap O q₀
  let Φinv := cuspRigidCoordinateTransportPhaseMapInv O q₀
  let V : Pos d → ℝ := fun q => U (O.symm q + q₀)
  let B' := Φ '' B
  let wV : ℝ → Phase d → ℝ := fun t y => w t (Φinv y)
  let H := cuspRigidCoordinateTransportSpacetimeMap O q₀
  let Hinv := cuspRigidCoordinateTransportSpacetimeMapInv O q₀
  let μU := gibbs U ε
  let μV := gibbs V ε
  let hPhaseInv := rigidTransport_gibbsInv_measurePreserving U ε O q₀
  let hSpInv := rigidTransport_gibbsSpacetimeInv_measurePreserving U ε O q₀
  have hVol : MeasurePreserving H (volume : Measure (ℝ × Phase d)) volume :=
    cuspRigidCoordinateTransportSpacetimeMap_measurePreserving O q₀
  have hVolInv : MeasurePreserving Hinv (volume : Measure (ℝ × Phase d)) volume := by
    exact MeasurePreserving.symm
      (cuspRigidCoordinateTransportSpacetimeHomeomorph O q₀).toMeasurableEquiv hVol
  have hHsymm : Hinv = (cuspRigidCoordinateTransportSpacetimeHomeomorph O q₀).symm := by
    funext z
    rfl
  have hΦleft (x : Phase d) : Φinv (Φ x) = x := by
    simpa [Φinv, Φ] using cuspRigidCoordinateTransportPhaseMap_leftInv O q₀ x
  have hΦright (x : Phase d) : Φ (Φinv x) = x := by
    simpa [Φinv, Φ] using cuspRigidCoordinateTransportPhaseMap_rightInv O q₀ x
  have hpre : (fun y => B'ᶜ.indicator (fun _ => (1 : ℝ)) y) =
      fun y => Bᶜ.indicator (fun _ => (1 : ℝ)) (Φinv y) := by
    simpa [B', Φ, Φinv] using rigidTransport_phaseIndicator_preimage B O q₀
  have hBimage (y : Phase d) : y ∈ B' ↔ Φinv y ∈ B := by
    simpa [B', Φ, Φinv] using rigidTransport_phaseImage_mem B O q₀ y
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Measurable (Function.uncurry wV)
    have hfun : Function.uncurry wV = Function.uncurry w ∘ Hinv := by
      funext z
      rfl
    rw [hfun]
    exact hpen.meas.comp hVolInv.measurable
  · rcases hpen.bdd with ⟨C, hC⟩
    refine ⟨C, ?_⟩
    intro t ht y
    simpa [wV, Φinv] using hC t ht (Φinv y)
  · intro t₀ ht₀
    have hEq (t : ℝ) :
        (∫ y, (wV t y - wV t₀ y) ^ 2 ∂μV) =
          ∫ x, (w t x - w t₀ x) ^ 2 ∂μU := by
      simpa [wV, Φinv, μU, μV, V] using hPhaseInv.integral_comp
        (cuspRigidCoordinateTransportPhaseHomeomorph O q₀).symm.measurableEmbedding
        (fun x => (w t x - w t₀ x) ^ 2)
    have hfun : (fun t => ∫ y, (wV t y - wV t₀ y) ^ 2 ∂μV) =
        fun t => ∫ x, (w t x - w t₀ x) ^ 2 ∂μU := by
      funext t
      exact hEq t
    rw [hfun]
    exact hpen.cont_L2 t₀ ht₀
  · have hinit := hPhaseInv.quasiMeasurePreserving.ae_eq_comp hpen.init
    filter_upwards [hinit] with y hy
    exact hy.trans (congrFun hpre y).symm
  · rcases hpen.grad with ⟨G, hGmeas, hGenergy, hGweak⟩
    let Gv : ℝ → Phase d → Pos d := fun t y => O (G t (Φinv y))
    refine ⟨Gv, ?_, ?_, ?_⟩
    · have hmeas' : Measurable (Function.uncurry G ∘ Hinv) :=
        hGmeas.comp hVolInv.measurable
      have hmeasO := O.continuous.measurable.comp hmeas'
      change Measurable (Function.uncurry Gv)
      have hfun : Function.uncurry Gv = O ∘ (Function.uncurry G ∘ Hinv) := by
        funext z
        rfl
      rw [hfun]
      exact hmeasO
    · intro T hT
      have hsectionMeas (t : ℝ) : Measurable (fun x => ‖G t x‖ₑ ^ 2) := by
        have hGtime : Measurable (fun x : Phase d => G t x) :=
          hGmeas.comp (measurable_const.prodMk measurable_id)
        exact (measurable_eNorm.comp hGtime).pow_const 2
      have hEq (t : ℝ) :
          ∫⁻ y, ‖Gv t y‖ₑ ^ 2 ∂μV = ∫⁻ x, ‖G t x‖ₑ ^ 2 ∂μU := by
        have hcomp := hPhaseInv.lintegral_comp (hsectionMeas t)
        have hnorm : (fun y => ‖Gv t y‖ₑ ^ 2) =
            fun y => ‖G t (Φinv y)‖ₑ ^ 2 := by
          funext y
          simp [Gv, ← ofReal_norm, O.norm_map]
        rw [hnorm]
        simpa [Function.comp_def, Φinv, μU, μV, V] using hcomp
      have houter :
          ∫⁻ t in Icc 0 T, ∫⁻ y, ‖Gv t y‖ₑ ^ 2 ∂μV =
            ∫⁻ t in Icc 0 T, ∫⁻ x, ‖G t x‖ₑ ^ 2 ∂μU := by
        apply setLIntegral_congr_fun measurableSet_Icc
        intro t ht
        exact hEq t
      rw [houter]
      exact hGenergy T hT
    · intro ψ hψ hsupp
      let ψU : ℝ × Phase d → ℝ := fun z => ψ (H z)
      have hψU := rigidTransport_test_comp O q₀ ψ hψ
      have hsuppU : tsupport ψU ⊆ Ioi 0 ×ˢ (Set.univ : Set (Phase d)) := by
        intro z hz
        have hz' : H z ∈ tsupport ψ := by
          rw [show ψU = (fun y => ψ (H y)) by rfl,
            rigidTransport_tsupp_comp O q₀ ψ] at hz
          exact hz
        have htime : (H z).1 = z.1 := by simp [H, cuspRigidCoordinateTransportSpacetimeMap]
        simpa [htime] using hsupp hz'
      have hsrc := hGweak ψU hψU hsuppU
      let a : ℝ × Phase d → Pos d := fun z => w z.1 z.2 • gradP ψU z
      let b : ℝ × Phase d → Pos d := fun z => ψU z • G z.1 z.2
      let F : ℝ × Phase d → Pos d := fun z => wV z.1 z.2 • gradP ψ z
      let K : ℝ × Phase d → Pos d := fun z => ψ z • Gv z.1 z.2
      have hgradP (z : ℝ × Phase d) : gradP ψU z = O.symm (gradP ψ (H z)) := by
        simpa only [ψU, H, Φ, cuspRigidCoordinateTransportSpacetimeMap,
          cuspRigidCoordinateTransportPhaseMap_apply] using
          rigidTransport_gradientP ψ hψ.1 O q₀ z
      have hΦinvH (z : ℝ × Phase d) : Φinv ((H z).2) = z.2 := by
        simpa [H, Φinv, Φ, cuspRigidCoordinateTransportSpacetimeMap] using hΦleft z.2
      have hleft :
          O (∫ z, a z ∂(volume : Measure (ℝ × Phase d))) =
            ∫ z, F z ∂(volume : Measure (ℝ × Phase d)) := by
        calc
          _ = ∫ z, O (a z) ∂(volume : Measure (ℝ × Phase d)) :=
            (O.toLinearIsometry.integral_comp_comm a).symm
          _ = ∫ z, F (H z) ∂(volume : Measure (ℝ × Phase d)) := by
            apply integral_congr_ae
            filter_upwards [] with z
            simp [a, F, wV, H, Φ, hΦleft, hgradP,
              cuspRigidCoordinateTransportSpacetimeMap]
          _ = ∫ z, F z ∂(volume : Measure (ℝ × Phase d)) :=
            hVol.integral_comp
              (cuspRigidCoordinateTransportSpacetimeHomeomorph O q₀).measurableEmbedding F
      have hright :
          O (∫ z, b z ∂(volume : Measure (ℝ × Phase d))) =
            ∫ z, K z ∂(volume : Measure (ℝ × Phase d)) := by
        calc
          _ = ∫ z, O (b z) ∂(volume : Measure (ℝ × Phase d)) :=
            (O.toLinearIsometry.integral_comp_comm b).symm
          _ = ∫ z, K (H z) ∂(volume : Measure (ℝ × Phase d)) := by
            apply integral_congr_ae
            filter_upwards [] with z
            simp [b, K, Gv, ψU, H, Φ, hΦleft,
              cuspRigidCoordinateTransportSpacetimeMap]
          _ = ∫ z, K z ∂(volume : Measure (ℝ × Phase d)) :=
            hVol.integral_comp
              (cuspRigidCoordinateTransportSpacetimeHomeomorph O q₀).measurableEmbedding K
      have hmapWeak : O (∫ z, a z ∂(volume : Measure (ℝ × Phase d))) =
          O (-∫ z, b z ∂(volume : Measure (ℝ × Phase d))) := by
        exact congrArg O hsrc
      calc
        ∫ z, F z ∂(volume : Measure (ℝ × Phase d)) =
            O (∫ z, a z ∂(volume : Measure (ℝ × Phase d))) := hleft.symm
        _ = O (-∫ z, b z ∂(volume : Measure (ℝ × Phase d))) := hmapWeak
        _ = -O (∫ z, b z ∂(volume : Measure (ℝ × Phase d))) := map_neg O _
        _ = -∫ z, K z ∂(volume : Measure (ℝ × Phase d)) := by rw [hright]
  · intro ψ hψ
    let ψU : ℝ × Phase d → ℝ := fun z => ψ (H z)
    have hψU := rigidTransport_test_comp O q₀ ψ hψ
    have hsource := hpen.weak ψU hψU
    have hleft (t : ℝ) :
        ∫ y, wV t y * (-dT ψ (t, y) - adjOp V γ ε ψ (t, y)
          + k * B'.indicator (fun _ => (1 : ℝ)) y * ψ (t, y)) ∂μV =
        ∫ x, w t x * (-dT ψU (t, x) - adjOp U γ ε ψU (t, x)
          + k * B.indicator (fun _ => (1 : ℝ)) x * ψU (t, x)) ∂μU := by
      let F : Phase d → ℝ := fun y => wV t y * (-dT ψ (t, y) - adjOp V γ ε ψ (t, y)
        + k * B'.indicator (fun _ => (1 : ℝ)) y * ψ (t, y))
      rw [← rigidTransport_gibbs_measurePreserving U ε O q₀ |>.integral_comp
        (cuspRigidCoordinateTransportPhaseHomeomorph O q₀).measurableEmbedding F]
      apply integral_congr_ae
      filter_upwards [rigidTransport_operatorAt_ae_gibbs U γ ε O q₀ hUlip ψ hψ.1 t]
        with x hx
      have htestMap : ψU = fun z => ψ (z.1, Φ z.2) := by
        funext z
        simp [ψU, H, Φ, cuspRigidCoordinateTransportSpacetimeMap]
      have hdt : dT ψU (t, x) = dT ψ (t, Φ x) := by
        simpa [htestMap, H, Φ, cuspRigidCoordinateTransportSpacetimeMap] using
          rigidTransport_dT_comp O q₀ ψ (t, x)
      have hκpoint : B'.indicator (fun _ => (1 : ℝ)) (Φ x) =
          B.indicator (fun _ => (1 : ℝ)) x := by
        classical
        simp only [Set.indicator]
        rw [rigidTransport_phaseImage_mem B O q₀ (Φ x)]
        simp [Φ, cuspRigidCoordinateTransportPhaseMap_leftInv]
      change w t (Φinv (Φ x)) * (-dT ψ (t, Φ x) - adjOp V γ ε ψ (t, Φ x)
        + k * B'.indicator (fun _ => (1 : ℝ)) (Φ x) * ψ (t, Φ x)) =
        w t x * (-dT ψU (t, x) - adjOp U γ ε ψU (t, x)
          + k * B.indicator (fun _ => (1 : ℝ)) x * ψU (t, x))
      rw [hΦleft x, hdt, htestMap, hx, hκpoint]
    have hleftAll :
        (∫ t in Ioi 0, ∫ y, wV t y * (-dT ψ (t, y) - adjOp V γ ε ψ (t, y)
          + k * B'.indicator (fun _ => (1 : ℝ)) y * ψ (t, y)) ∂μV ∂volume) =
        ∫ t in Ioi 0, ∫ x, w t x * (-dT ψU (t, x) - adjOp U γ ε ψU (t, x)
          + k * B.indicator (fun _ => (1 : ℝ)) x * ψU (t, x)) ∂μU ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with t
      exact hleft t
    have hinit :
        ∫ y, B'ᶜ.indicator (fun _ => (1 : ℝ)) y * ψ (0, y) ∂μV =
          ∫ x, Bᶜ.indicator (fun _ => (1 : ℝ)) x * ψU (0, x) ∂μU := by
      let F : Phase d → ℝ := fun y => B'ᶜ.indicator (fun _ => (1 : ℝ)) y * ψ (0, y)
      rw [← rigidTransport_gibbs_measurePreserving U ε O q₀ |>.integral_comp
        (cuspRigidCoordinateTransportPhaseHomeomorph O q₀).measurableEmbedding F]
      apply integral_congr_ae
      filter_upwards [] with x
      have hind : B'ᶜ.indicator (fun _ => (1 : ℝ)) (Φ x) =
          Bᶜ.indicator (fun _ => (1 : ℝ)) x := by
        classical
        have hmem' : Φ x ∈ B' ↔ x ∈ B := by
          simpa [B', Φ, Φinv, cuspRigidCoordinateTransportPhaseMap_leftInv] using
            rigidTransport_phaseImage_mem B O q₀ (Φ x)
        simp only [Set.indicator, Set.mem_compl_iff]
        rw [hmem']
      have htest : ψU (0, x) = ψ (0, Φ x) := by
        simp [ψU, H, Φ, cuspRigidCoordinateTransportSpacetimeMap]
      change B'ᶜ.indicator (fun _ => (1 : ℝ)) (Φ x) * ψ (0, Φ x) =
        Bᶜ.indicator (fun _ => (1 : ℝ)) x * ψU (0, x)
      rw [hind, htest]
    have hfinal :
        (∫ t in Ioi 0, ∫ y, wV t y * (-dT ψ (t, y) - adjOp V γ ε ψ (t, y)
          + k * B'.indicator (fun _ => (1 : ℝ)) y * ψ (t, y)) ∂μV ∂volume) =
        ∫ y, B'ᶜ.indicator (fun _ => (1 : ℝ)) y * ψ (0, y) ∂μV := by
      calc
        _ = ∫ t in Ioi 0, ∫ x, w t x * (-dT ψU (t, x) - adjOp U γ ε ψU (t, x)
            + k * B.indicator (fun _ => (1 : ℝ)) x * ψU (t, x)) ∂μU ∂volume := hleftAll
        _ = ∫ x, Bᶜ.indicator (fun _ => (1 : ℝ)) x * ψU (0, x) ∂μU := hsource
        _ = _ := hinit.symm
    exact hfinal
  · have hcont := hpen.cont
    have hmaps (z : ℝ × Phase d) (hz : z ∈ Ioi 0 ×ˢ (Set.univ : Set (Phase d))) :
        (cuspRigidCoordinateTransportSpacetimeHomeomorph O q₀).symm z ∈
          Ioi 0 ×ˢ (Set.univ : Set (Phase d)) := by
      rcases z with ⟨t, y⟩
      rcases Set.mem_prod.mp hz with ⟨ht, hy⟩
      apply Set.mem_prod.mpr
      constructor
      · simpa [cuspRigidCoordinateTransportSpacetimeHomeomorph,
        cuspRigidCoordinateTransportSpacetimeMapInv,
        cuspRigidCoordinateTransportPhaseMapInv] using ht
      · exact Set.mem_univ _
    have hcontV := hcont.comp
      (cuspRigidCoordinateTransportSpacetimeHomeomorph O q₀).symm.continuous.continuousOn hmaps
    rw [← hHsymm] at hcontV
    change ContinuousOn (Function.uncurry wV) (Ioi 0 ×ˢ (Set.univ : Set (Phase d)))
    have hfun : Function.uncurry wV = Function.uncurry w ∘ Hinv := by
      funext z
      rfl
    rw [hfun]
    exact hcontV

/-- The transport of the cusp equations under rigid changes of coordinates, sourced. Rigid
phase-space isometries preserve the standing cusp geometry, Gibbs normalization, operators,
configuration cuts and capacity, and transport both finite-strip and penalized killed solutions with
their common positive-time representatives. -/
theorem cuspRigidCoordinateTransport {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) (hstand : Standing U qa qb) (lam γ ε : ℝ)
    (hlevel : IsLevel U qa qb lam) (hγ : 0 < γ) (hε : 0 < ε)
    (A B : Set (Phase d)) (hA : IsTerminal U lam qa A)
    (hB : IsTerminal U lam qb B) (hAB : Disjoint A B)
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (q₀ : Pos d) :
    let Fq := fun q => O (q - q₀)
    let Φ : Phase d → Phase d := fun x => Phase.mk (Fq x.q) (O x.p)
    let Φinv : Phase d → Phase d :=
      fun x => Phase.mk (O.symm x.q + q₀) (O.symm x.p)
    let V := fun q => U (O.symm q + q₀)
    let A' := Φ '' A
    let B' := Φ '' B
    (∀ x, ham V (Φ x) = ham U x) ∧
    (∀ x, gibbsDensity V ε (Φ x) = gibbsDensity U ε x) ∧
    Measure.map Φ (gibbs U ε) = gibbs V ε ∧
    gibbsTotalMass V ε = gibbsTotalMass U ε ∧
    Standing V (Fq qa) (Fq qb) ∧
    IsLevel V (Fq qa) (Fq qb) lam ∧
    IsTerminal V lam (Fq qa) A' ∧
    IsTerminal V lam (Fq qb) B' ∧
    (∀ θ r, 0 < θ → 0 < r →
      Φ '' tiltedEllipsoid qa θ r = tiltedEllipsoid (Fq qa) θ r) ∧
    (∀ θ r, 0 < θ → 0 < r →
      Φ '' tiltedEllipsoid qb θ r = tiltedEllipsoid (Fq qb) θ r) ∧
    Disjoint A' B' ∧
    (∀ (ψ : ℝ × Phase d → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∀ᵐ z ∂(volume : Measure (ℝ × Phase d)),
        generator U γ ε (fun y => ψ (y.1, Φ y.2)) z =
            generator V γ ε ψ (z.1, Φ z.2) ∧
          adjOp U γ ε (fun y => ψ (y.1, Φ y.2)) z =
            adjOp V γ ε ψ (z.1, Φ z.2)) ∧
    (∀ S, S ∈ configCuts hd U A B ↔ Fq '' S ∈ configCuts hd V A' B') ∧
    (∀ S,
      (∫⁻ q in Fq '' S, ENNReal.ofReal (Real.exp (-V q / ε)) ∂μHE[d - 1]) =
        (∫⁻ q in S, ENNReal.ofReal (Real.exp (-U q / ε)) ∂μHE[d - 1])) ∧
    capCusp hd U A B ε = capCusp hd V A' B' ε ∧
    (∀ T k, 0 < T → 0 < k → ∀ u,
      IsFiniteStripKilledSolution U γ ε T k B u →
      ∃ v : ℝ → Phase d → ℝ,
        IsFiniteStripKilledSolution V γ ε T k B' v ∧
        (∀ t ∈ Icc 0 T, v t =ᵐ[gibbs V ε] (fun y => u t (Φinv y))) ∧
        ∃ uRep vRep : ℝ × Phase d → ℝ,
          (∀ t ∈ Ioo 0 T, (fun x => uRep (t, x)) =ᵐ[gibbs U ε] (u t)) ∧
          (∀ t ∈ Ioo 0 T, (fun x => vRep (t, x)) =ᵐ[gibbs V ε] (v t)) ∧
          ContinuousOn uRep (Ioo 0 T ×ˢ Set.univ) ∧
          ContinuousOn vRep (Ioo 0 T ×ˢ Set.univ) ∧
          ∀ t ∈ Ioo 0 T, ∀ x, vRep (t, Φ x) = uRep (t, x)) ∧
    (∀ wU : ℝ → ℝ → Phase d → ℝ,
      (∀ k, 0 < k → IsPenalizedSolution U γ ε B k (wU k)) →
      ∃ wV : ℝ → ℝ → Phase d → ℝ,
        (∀ k, 0 < k → IsPenalizedSolution V γ ε B' k (wV k)) ∧
        (∀ k, 0 < k → ∀ s, 0 < s →
          Continuous (wU k s) ∧ Continuous (wV k s) ∧
          ∀ x, wV k s (Φ x) = wU k s x) ∧
        ∀ x, x ∉ B →
          Raw.hitTime (fun k s => wU k s) x =
            Raw.hitTime (fun k s => wV k s) (Φ x)) := by
  classical
  let Fq : Pos d → Pos d := fun q => O (q - q₀)
  let Φ : Phase d → Phase d := fun x => Phase.mk (Fq x.q) (O x.p)
  let Φinv : Phase d → Phase d := fun x => Phase.mk (O.symm x.q + q₀) (O.symm x.p)
  let V : Pos d → ℝ := fun q => U (O.symm q + q₀)
  let A' := Φ '' A
  let B' := Φ '' B
  have hΦleft (x : Phase d) : Φinv (Φ x) = x := by
    simpa [Fq, Φ, Φinv, cuspRigidCoordinateTransportPhaseMap_apply,
      cuspRigidCoordinateTransportPhaseMapInv_apply] using
      cuspRigidCoordinateTransportPhaseMap_leftInv O q₀ x
  have hΦinvEq : Φinv = cuspRigidCoordinateTransportPhaseMapInv O q₀ := by
    funext y
    exact (cuspRigidCoordinateTransportPhaseMapInv_apply O q₀ y).symm
  have hbase := cuspRigidCoordinateBase U qa qb hstand ε hε O q₀
  have hgeom := cuspRigidGeometricTransport U qa qb hstand lam hlevel A B hA hB hAB O q₀
  have hop := cuspRigidOperatorTransport U qa qb hstand γ hγ ε hε O q₀
  have hcuts := cuspRigidConfigCutTransport hd U qa qb hstand ε hε A B O q₀
  refine ⟨?_, ?_⟩
  · simpa [Fq, Φ, V, cuspRigidCoordinateTransportPhaseMap_apply] using hbase.1
  · refine ⟨?_, ?_⟩
    · simpa [Fq, Φ, V, cuspRigidCoordinateTransportPhaseMap_apply] using hbase.2.1
    · refine ⟨?_, ?_⟩
      · simpa [Fq, Φ, V, cuspRigidCoordinateTransportPhaseMap_apply] using hbase.2.2.1
      · refine ⟨?_, ?_⟩
        · simpa [Fq, Φ, V] using hbase.2.2.2.1
        · refine ⟨?_, ?_⟩
          · simpa [Fq, V] using hbase.2.2.2.2
          · refine ⟨?_, ?_⟩
            · simpa [Fq, V] using hgeom.1
            · refine ⟨?_, ?_⟩
              · simpa [Fq, Φ, V, A', cuspRigidCoordinateTransportPhaseMap_apply] using hgeom.2.1
              · refine ⟨?_, ?_⟩
                · simpa [Fq, Φ, V, B', cuspRigidCoordinateTransportPhaseMap_apply]
                    using hgeom.2.2.1
                · refine ⟨?_, ?_⟩
                  · simpa [Fq, Φ, cuspRigidCoordinateTransportPhaseMap_apply] using hgeom.2.2.2.1
                  · refine ⟨?_, ?_⟩
                    · simpa [Fq, Φ, cuspRigidCoordinateTransportPhaseMap_apply]
                        using hgeom.2.2.2.2.1
                    · refine ⟨?_, ?_⟩
                      · simpa [Φ, A', B', cuspRigidCoordinateTransportPhaseMap_apply]
                          using hgeom.2.2.2.2.2
                      · refine ⟨?_, ?_⟩
                        · intro ψ hψ hsupp
                          exact hop ψ hψ
                        · refine ⟨?_, ?_⟩
                          · simpa [Fq, Φ, V, A', B', cuspRigidCoordinateTransportPhaseMap_apply]
                              using hcuts.1
                          · refine ⟨?_, ?_⟩
                            · simpa [Fq, V] using hcuts.2.1
                            · refine ⟨?_, ?_⟩
                              · simpa [Fq, V, A', B', Φ] using hcuts.2.2
                              · refine ⟨?_, ?_⟩
                                · intro T k hT hk u hu
                                  simpa [Φ, Φinv, V, B',
                                      cuspRigidCoordinateTransportPhaseMap_apply,
                                      cuspRigidCoordinateTransportPhaseMapInv_apply] using
                                    rigidTransport_finiteKilledSolutionRepresentatives
                                      hd U qa qb hstand γ ε T k hγ hε hT hk B u O q₀ hu
                                · intro wU hwU
                                  let wV : ℝ → ℝ → Phase d → ℝ :=
                                    fun k s y => wU k s (Φinv y)
                                  refine ⟨wV, ?_, ?_, ?_⟩
                                  · intro k hk
                                    simpa [wV, Φ, Φinv, V, B',
                                      cuspRigidCoordinateTransportPhaseMap_apply,
                                      cuspRigidCoordinateTransportPhaseMapInv_apply] using
                                      rigidTransport_penalizedSolution U γ ε B k (wU k) O q₀
                                        hstand.lip (hwU k hk)
                                  · intro k hk s hs
                                    have hpen := hwU k hk
                                    have hUcont := rigidTransport_continuousPositiveTimeSlice
                                      (wU k) hpen.cont s hs
                                    have hVcont : Continuous (wV k s) := by
                                      change Continuous (fun y => wU k s (Φinv y))
                                      rw [hΦinvEq]
                                      exact hUcont.comp
                                        (cuspRigidCoordinateTransportPhaseMapInv_continuous O q₀)
                                    refine ⟨hUcont, hVcont, ?_⟩
                                    intro x
                                    change wU k s (Φinv (Φ x)) = wU k s x
                                    rw [hΦleft x]
                                  · intro x hx
                                    change GKEK.Raw.hitTime (fun k s => wU k s) x =
                                      GKEK.Raw.hitTime (fun k s => wV k s)
                                        (Phase.mk (O (x.q - q₀)) (O x.p))
                                    have hpoint (k : ℝ) (s : ℝ) :
                                        wV k s (Phase.mk (O (x.q - q₀)) (O x.p)) = wU k s x := by
                                      rw [← show Φ x = Phase.mk (O (x.q - q₀)) (O x.p) by
                                        simp [Φ, Fq]]
                                      change wU k s (Φinv (Φ x)) = wU k s x
                                      rw [hΦleft x]
                                    simp only [GKEK.Raw.hitTime, hpoint]

end GKEK.Internal.Cusp

end
