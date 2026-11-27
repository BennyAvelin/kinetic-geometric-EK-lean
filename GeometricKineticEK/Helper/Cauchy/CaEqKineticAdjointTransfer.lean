/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticAdjoint

/-!
# Transfer kinetic equations and solution properties through momentum reflection
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Laplacian

namespace GKEK.Internal.Cauchy

private instance instCaEqKineticAdjointTransferGibbsSFinite {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) : SFinite (GKEK.gibbs U ε) := by
  dsimp [GKEK.gibbs]
  infer_instance

private def momentumReflectionLinIso (d : ℕ) : Phase d ≃ₗᵢ[ℝ] Phase d :=
  LinearIsometryEquiv.withLpProdCongr 2
    (LinearIsometryEquiv.refl ℝ (Pos d)) (LinearIsometryEquiv.neg ℝ)

private theorem momentumReflectionLinIso_apply {d : ℕ} (x : Phase d) :
    momentumReflectionLinIso d x = GKEK.momentumReflection x := by
  unfold momentumReflectionLinIso
  rw [LinearIsometryEquiv.withLpProdCongr_apply]
  rfl

private theorem momentumReflection_involutive (d : ℕ) (x : Phase d) :
    GKEK.momentumReflection (GKEK.momentumReflection x) = x := by
  simp only [GKEK.momentumReflection, GKEK.Phase.mk, GKEK.Phase.q,
    GKEK.Phase.p, neg_neg]

private def momentumReflectionMeasurableEquiv (d : ℕ) : Phase d ≃ᵐ Phase d :=
  MeasurableEquiv.ofInvolutive GKEK.momentumReflection
    (fun x => momentumReflection_involutive d x) (by
      have hcont : Continuous (GKEK.momentumReflection : Phase d → Phase d) := by
        exact (momentumReflectionLinIso d).continuous.congr
          (fun x => momentumReflectionLinIso_apply x)
      exact hcont.measurable)

private theorem momentumReflection_volume_preserving (d : ℕ) :
    MeasurePreserving (GKEK.momentumReflection : Phase d → Phase d) volume volume := by
  have h := LinearIsometryEquiv.measurePreserving (momentumReflectionLinIso d)
  convert h using 1
  exact funext fun x => momentumReflectionLinIso_apply x

private theorem momentumReflection_gibbsDensity (d : ℕ) (U : Pos d → ℝ)
    (ε : ℝ) (x : Phase d) :
    GKEK.gibbsDensity U ε (GKEK.momentumReflection x) = GKEK.gibbsDensity U ε x := by
  simp [GKEK.gibbsDensity, GKEK.ham, GKEK.momentumReflection, GKEK.Phase.mk,
    GKEK.Phase.q, GKEK.Phase.p]

private theorem momentumReflection_gibbs_map (d : ℕ) (U : Pos d → ℝ) (ε : ℝ)
    (hU : Measurable U) :
    Measure.map GKEK.momentumReflection (GKEK.gibbs U ε) = GKEK.gibbs U ε := by
  let ρ : Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)
  have hρ : Measurable ρ := by
    have hq : Measurable (fun x : Phase d => x.q) := by
      change Measurable (fun x : Phase d => (WithLp.prodContinuousLinearEquiv
        2 ℝ (Pos d) (Pos d) x).1)
      exact (continuous_fst.comp (WithLp.prodContinuousLinearEquiv
        2 ℝ (Pos d) (Pos d)).continuous).measurable
    have hp : Measurable (fun x : Phase d => x.p) := by
      change Measurable (fun x : Phase d => (WithLp.prodContinuousLinearEquiv
        2 ℝ (Pos d) (Pos d) x).2)
      exact (continuous_snd.comp (WithLp.prodContinuousLinearEquiv
        2 ℝ (Pos d) (Pos d)).continuous).measurable
    have hUq : Measurable (fun x : Phase d => U x.q) := hU.comp hq
    have hp2 : Measurable (fun x : Phase d => ‖x.p‖ ^ 2) := by fun_prop
    dsimp [ρ, GKEK.gibbsDensity, GKEK.ham]
    exact ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp ((hUq.add (hp2.div_const 2)).neg.div_const ε))
  have heven : ∀ x, ρ (GKEK.momentumReflection x) = ρ x := by
    intro x
    simp [ρ, momentumReflection_gibbsDensity]
  have hvol := momentumReflection_volume_preserving d
  change Measure.map GKEK.momentumReflection (volume.withDensity ρ) =
    volume.withDensity ρ
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hvol.measurable hs,
    withDensity_apply ρ (hvol.measurable hs), withDensity_apply ρ hs]
  calc
    (∫⁻ x in GKEK.momentumReflection ⁻¹' s, ρ x ∂volume) =
        ∫⁻ x in GKEK.momentumReflection ⁻¹' s, ρ (GKEK.momentumReflection x) ∂volume := by
      apply setLIntegral_congr_fun (hvol.measurable hs)
      intro x hx
      exact (heven x).symm
    _ = ∫⁻ x in s, ρ x ∂volume := hvol.setLIntegral_comp_preimage hs hρ

/-- The basic measure, norm, continuity, order, and compact-uniform facts for momentum reflection
(the transfer step in the proof of equation (ca:eq:kinetic-adjoint)). -/
theorem kineticAdjointTransfer_basic (d : ℕ) (U : Pos d → ℝ) (ε : ℝ) :
    let R : Phase d → Phase d := GKEK.momentumReflection;
    ((Measurable U → Measure.map R (GKEK.gibbs U ε) = GKEK.gibbs U ε) ∧
      (∀ x, GKEK.gibbsDensity U ε (R x) = GKEK.gibbsDensity U ε x) ∧
      (∀ A : Set (Phase d), R '' (R '' A) = A) ∧
      (∀ (w : Phase d → ℝ) (K : Set (Phase d)), IsCompact K →
        (ContinuousOn w K ↔ ContinuousOn (fun x => w (R x)) (R '' K))) ∧
      (∀ w : Phase d → ℝ, Measurable U → MemLp w 2 (GKEK.gibbs U ε) →
        MemLp (fun x => w (R x)) 2 (GKEK.gibbs U ε) ∧
          ∫ x, (w (R x))^2 ∂GKEK.gibbs U ε = ∫ x, w x^2 ∂GKEK.gibbs U ε) ∧
      (∀ w₁ w₂ : Phase d → ℝ, (∀ x, w₁ x ≤ w₂ x) ↔ ∀ x, w₁ (R x) ≤ w₂ (R x)) ∧
      (∀ w₁ w₂ : Phase d → ℝ, ∀ K : Set (Phase d), IsCompact K → ∀ η : ℝ,
        0 ≤ η → ((∀ x ∈ K, |w₁ x-w₂ x| ≤ η) ↔
          ∀ x ∈ R '' K, |w₁ (R x)-w₂ (R x)| ≤ η))) := by
  dsimp
  constructor
  · intro hU
    exact momentumReflection_gibbs_map d U ε hU
  · constructor
    · intro x
      exact momentumReflection_gibbsDensity d U ε x
    · constructor
      · intro A
        ext x
        simp only [Set.mem_image]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
          simpa only [momentumReflection_involutive] using hz
        · intro hx
          exact ⟨GKEK.momentumReflection x, ⟨x, hx, rfl⟩,
            momentumReflection_involutive d x⟩
      · constructor
        · intro w K hK
          have hR : Continuous (GKEK.momentumReflection : Phase d → Phase d) := by
            exact (momentumReflectionLinIso d).continuous.congr
              (fun x => momentumReflectionLinIso_apply x)
          constructor
          · intro hw
            apply hw.comp hR.continuousOn
            intro x hx
            rcases hx with ⟨y, hy, rfl⟩
            simpa only [momentumReflection_involutive] using hy
          · intro hw
            have hcomp := hw.comp hR.continuousOn (by
              intro x hx
              exact ⟨x, hx, rfl⟩)
            simpa only [Function.comp_def, momentumReflection_involutive] using hcomp
        · constructor
          · intro w hU hw
            have hmap := momentumReflection_gibbs_map d U ε hU
            have hpres : MeasurePreserving GKEK.momentumReflection
                (GKEK.gibbs U ε) (GKEK.gibbs U ε) :=
              ⟨(momentumReflectionMeasurableEquiv d).measurable, hmap⟩
            constructor
            · simpa only [Function.comp_def] using hw.comp_measurePreserving hpres
            · simpa only [Function.comp_def] using
                hpres.integral_comp (momentumReflectionMeasurableEquiv d).measurableEmbedding
                  (fun x => w x ^ 2)
          · constructor
            · intro w₁ w₂
              constructor
              · intro h x
                simpa only [momentumReflection_involutive] using
                  h (GKEK.momentumReflection x)
              · intro h x
                simpa only [momentumReflection_involutive] using
                  h (GKEK.momentumReflection x)
            · intro w₁ w₂ K hK η hη
              constructor
              · intro h x hx
                rcases hx with ⟨y, hy, rfl⟩
                simpa only [momentumReflection_involutive] using h y hy
              · intro h x hx
                simpa only [momentumReflection_involutive] using
                  h (GKEK.momentumReflection x) ⟨x, hx, rfl⟩

private noncomputable def momentumReflectionDomainHomeomorph (d : ℕ)
    (D : Set (Phase d)) : {x // x ∈ D} ≃ₜ {x // x ∈ GKEK.momentumReflection '' D} :=
  (momentumReflectionLinIso d).toHomeomorph.isEmbedding.homeomorphImage D

private def momentumReflectionHomeomorph (d : ℕ) : Phase d ≃ₜ Phase d :=
  (momentumReflectionLinIso d).toHomeomorph

private theorem momentumReflectionHomeomorph_apply {d : ℕ} (x : Phase d) :
    momentumReflectionHomeomorph d x = GKEK.momentumReflection x :=
  momentumReflectionLinIso_apply x

private theorem momentumReflection_image_eq {d : ℕ} (D : Set (Phase d)) :
    (momentumReflectionHomeomorph d) '' D = GKEK.momentumReflection '' D := by
  ext y
  simp only [Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, momentumReflectionHomeomorph_apply x⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (momentumReflectionHomeomorph_apply x).symm⟩

private theorem momentumReflection_isPhaseTest {d : ℕ} (φ : Phase d → ℝ)
    (hφ : GKEK.IsPhaseTest φ) :
    GKEK.IsPhaseTest (fun x => φ (GKEK.momentumReflection x)) := by
  constructor
  · have hR : ContDiff ℝ (∞ : ℕ∞ω) (GKEK.momentumReflection : Phase d → Phase d) := by
      rw [← funext (momentumReflectionLinIso_apply (d := d))]
      exact (momentumReflectionLinIso d).contDiff
    exact hφ.1.comp hR
  · have hc := hφ.2.comp_homeomorph (momentumReflectionHomeomorph d)
    have hfun : (fun x => φ (GKEK.momentumReflection x)) =
        φ ∘ (momentumReflectionHomeomorph d) := by
      funext x
      simp only [Function.comp_apply, momentumReflectionHomeomorph_apply]
    rw [hfun]
    exact hc

private theorem momentumReflection_tsupport_comp {d : ℕ} (φ : Phase d → ℝ) :
    tsupport (fun x => φ (GKEK.momentumReflection x)) =
      GKEK.momentumReflection ⁻¹' tsupport φ := by
  have hfun : (fun x => φ (GKEK.momentumReflection x)) =
      φ ∘ (momentumReflectionHomeomorph d) := by
    funext x
    simp only [Function.comp_apply, momentumReflectionHomeomorph_apply]
  rw [hfun, tsupport_comp_eq_preimage]
  ext x
  simp only [Set.mem_preimage]
  rw [momentumReflectionHomeomorph_apply]

private theorem momentumReflection_tsupport_image_iff {d : ℕ}
    (D : Set (Phase d)) (φ : Phase d → ℝ) :
    tsupport φ ⊆ GKEK.momentumReflection '' D ↔
      tsupport (fun x => φ (GKEK.momentumReflection x)) ⊆ D := by
  rw [momentumReflection_tsupport_comp]
  constructor
  · intro h x hx
    change GKEK.momentumReflection x ∈ tsupport φ at hx
    rcases h hx with ⟨y, hy, hxy⟩
    have hEq : x = y := by
      simpa only [momentumReflection_involutive] using
        congrArg GKEK.momentumReflection hxy.symm
    simpa [hEq] using hy
  · intro h y hy
    have hmem : GKEK.momentumReflection y ∈
        GKEK.momentumReflection ⁻¹' tsupport φ := by
      change GKEK.momentumReflection (GKEK.momentumReflection y) ∈ tsupport φ
      simpa only [momentumReflection_involutive] using hy
    exact ⟨GKEK.momentumReflection y, h hmem, momentumReflection_involutive d y⟩

private theorem momentumReflection_locallyIntegrableOn_iff {d : ℕ}
    (D : Set (Phase d)) (hD : IsOpen D) (w : Phase d → ℝ) :
    LocallyIntegrableOn (fun x => w (GKEK.momentumReflection x))
        (GKEK.momentumReflection '' D) volume ↔
      LocallyIntegrableOn w D volume := by
  have hR := momentumReflectionHomeomorph d
  have hvol := momentumReflection_volume_preserving d
  have hEmb := (momentumReflectionHomeomorph d).measurableEmbedding
  have hmapVol : Measure.map (momentumReflectionHomeomorph d) volume = volume := by
    change Measure.map (momentumReflectionLinIso d) volume = volume
    exact (LinearIsometryEquiv.measurePreserving (momentumReflectionLinIso d)).map_eq
  have himageOpen : IsOpen (GKEK.momentumReflection '' D) := by
    rw [← momentumReflection_image_eq D]
    exact (momentumReflectionHomeomorph d).isOpenMap D hD
  unfold LocallyIntegrableOn
  constructor
  · intro h x hx
    have hxInt : IntegrableAtFilter w (𝓝 x) volume := by
      have h' := h (GKEK.momentumReflection x)
        ⟨x, hx, rfl⟩
      rw [nhdsWithin_eq_nhds.2
        (himageOpen.mem_nhds ⟨x, hx, rfl⟩)] at h'
      have hmap := hEmb.integrableAtFilter_map_iff (l := 𝓝 (GKEK.momentumReflection x))
        (μ := volume) (f := w)
      have hmap' : IntegrableAtFilter w (𝓝 x) volume ↔
          IntegrableAtFilter (fun z => w (GKEK.momentumReflection z))
            (𝓝 (GKEK.momentumReflection x)) volume := by
        rw [(momentumReflectionHomeomorph d).map_nhds_eq, hmapVol] at hmap
        have hcenter : momentumReflectionHomeomorph d (GKEK.momentumReflection x) = x := by
          rw [momentumReflectionHomeomorph_apply, momentumReflection_involutive]
        rw [hcenter] at hmap
        have hcomp : (w ∘ (momentumReflectionHomeomorph d)) =
            fun z => w (GKEK.momentumReflection z) := by
          funext z
          exact congrArg w (momentumReflectionHomeomorph_apply z)
        rw [hcomp] at hmap
        exact hmap
      exact hmap'.mpr h'
    rw [nhdsWithin_eq_nhds.2 (hD.mem_nhds hx)]
    exact hxInt
  · intro h x hx
    have hxInt : IntegrableAtFilter (fun z => w (GKEK.momentumReflection z))
        (𝓝 x) volume := by
      have hx' : GKEK.momentumReflection x ∈ D := by
        rcases hx with ⟨y, hy, hxy⟩
        have : y = GKEK.momentumReflection x := by
          simpa only [momentumReflection_involutive] using congrArg GKEK.momentumReflection hxy
        simpa [this] using hy
      have h' := h (GKEK.momentumReflection x) hx'
      rw [nhdsWithin_eq_nhds.2 (hD.mem_nhds hx')] at h'
      have hmap := hEmb.integrableAtFilter_map_iff
        (l := 𝓝 x) (μ := volume) (f := w)
      have hmap' : IntegrableAtFilter w (𝓝 (GKEK.momentumReflection x)) volume ↔
          IntegrableAtFilter (fun z => w (GKEK.momentumReflection z)) (𝓝 x) volume := by
        rw [(momentumReflectionHomeomorph d).map_nhds_eq, hmapVol] at hmap
        have hcenter : momentumReflectionHomeomorph d x = GKEK.momentumReflection x :=
          momentumReflectionHomeomorph_apply x
        rw [hcenter] at hmap
        have hcomp : (w ∘ (momentumReflectionHomeomorph d)) =
            fun z => w (GKEK.momentumReflection z) := by
          funext z
          exact congrArg w (momentumReflectionHomeomorph_apply z)
        rw [hcomp] at hmap
        exact hmap
      exact hmap'.mp h'
    rw [nhdsWithin_eq_nhds.2 (himageOpen.mem_nhds hx)]
    exact hxInt

private theorem momentumReflection_gibbs_restrict_map {d : ℕ}
    (D : Set (Phase d)) (hD : IsOpen D) (U : Pos d → ℝ) (ε : ℝ) :
    Measure.map GKEK.momentumReflection ((GKEK.gibbs U ε).restrict D) =
      (GKEK.gibbs U ε).restrict (GKEK.momentumReflection '' D) := by
  let ρ : Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)
  have hvol := momentumReflection_volume_preserving d
  have hEmb := (momentumReflectionHomeomorph d).measurableEmbedding
  have heven : ∀ x, ρ (GKEK.momentumReflection x) = ρ x := by
    intro x
    simp [ρ, momentumReflection_gibbsDensity]
  have himageOpen : IsOpen (GKEK.momentumReflection '' D) := by
    rw [← momentumReflection_image_eq D]
    exact (momentumReflectionHomeomorph d).isOpenMap D hD
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hvol.measurable hs]
  rw [Measure.restrict_apply (hvol.measurable hs), Measure.restrict_apply hs]
  change (volume.withDensity ρ) (GKEK.momentumReflection ⁻¹' s ∩ D) =
    (volume.withDensity ρ) (s ∩ GKEK.momentumReflection '' D)
  have hPre : MeasurableSet (GKEK.momentumReflection ⁻¹' s ∩ D) :=
    (hvol.measurable hs).inter hD.measurableSet
  have hImage : MeasurableSet (s ∩ GKEK.momentumReflection '' D) :=
    hs.inter himageOpen.measurableSet
  have hset : GKEK.momentumReflection '' (D ∩ GKEK.momentumReflection ⁻¹' s) =
      GKEK.momentumReflection '' D ∩ s := by
    ext y
    constructor
    · rintro ⟨x, ⟨hxD, hxs⟩, rfl⟩
      exact ⟨⟨x, hxD, rfl⟩, hxs⟩
    · rintro ⟨⟨x, hxD, rfl⟩, hys⟩
      exact ⟨x, ⟨hxD, hys⟩, rfl⟩
  rw [withDensity_apply ρ hPre, withDensity_apply ρ hImage]
  rw [Set.inter_comm (GKEK.momentumReflection ⁻¹' s) D]
  calc
    ∫⁻ x in D ∩ GKEK.momentumReflection ⁻¹' s, ρ x ∂volume =
        ∫⁻ x in D ∩ GKEK.momentumReflection ⁻¹' s,
          ρ (GKEK.momentumReflection x) ∂volume := by
            apply setLIntegral_congr_fun (hD.measurableSet.inter (hvol.measurable hs))
            intro x hx
            exact (heven x).symm
    _ = ∫⁻ y in GKEK.momentumReflection '' (D ∩ GKEK.momentumReflection ⁻¹' s),
          ρ y ∂volume := hvol.setLIntegral_comp_emb hEmb ρ _
    _ = ∫⁻ y in GKEK.momentumReflection '' D ∩ s, ρ y ∂volume := by
          rw [hset]
    _ = ∫⁻ y in s ∩ GKEK.momentumReflection '' D, ρ y ∂volume := by
          rw [Set.inter_comm (GKEK.momentumReflection '' D) s]

private theorem momentumReflection_testOperator_conj {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (x : Phase d) :
    GKEK.adjOp U γ ε (fun z => φ (GKEK.momentumReflection z.2)) (0, x) =
      GKEK.generator U γ ε (fun z => φ z.2)
        (0, GKEK.momentumReflection x) := by
  let V : Pos d → ℝ := fun q => inner ℝ (gradient U x.q) q
  have hVdiff : ContDiff ℝ 1 V := by
    dsimp [V]
    exact ContDiff.inner ℝ (contDiff_const) (contDiff_id)
  have hVlip : LocallyLipschitz V := hVdiff.locallyLipschitz
  have hφR : GKEK.IsPhaseC2Test (fun y => φ (GKEK.momentumReflection y)) := by
    have htest := momentumReflection_isPhaseTest φ hφ
    exact ⟨htest.1.of_le (by norm_num), htest.2⟩
  have hconj := GKEK.Internal.Cauchy.kineticAdjoint hd V γ ε hγ hε hVlip
    (fun y => φ (GKEK.momentumReflection y)) hφR x
  have hgrad : gradient V x.q = gradient U x.q := by
    let z := gradient V x.q - gradient U x.q
    have h' : inner ℝ (gradient V x.q) z = inner ℝ (gradient U x.q) z := by
      rw [inner_gradient_left]
      dsimp [V]
      change fderiv ℝ (fun t : Pos d => inner ℝ (gradient U x.q) (id t)) x.q z = _
      rw [fderiv_inner_apply ℝ (x := x.q)
        (f := fun _ : Pos d => gradient U x.q) (g := id)
        (differentiableAt_const (x := x.q) (gradient U x.q))
        (differentiableAt_id (x := x.q)) z]
      simp
    have hz : inner ℝ z z = 0 := by
      calc
        inner ℝ z z = inner ℝ (gradient V x.q) z - inner ℝ (gradient U x.q) z := by
          rw [inner_sub_left]
        _ = 0 := by rw [h']; ring
    have hz0 : z = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp hz
    have hz0' : gradient V x.q - gradient U x.q = 0 := by simpa [z] using hz0
    exact sub_eq_zero.mp hz0'
  have hgradR : gradient V (GKEK.momentumReflection x).q =
      gradient U (GKEK.momentumReflection x).q := by
    simpa only [GKEK.momentumReflection, GKEK.Phase.mk, GKEK.Phase.q] using hgrad
  simp only [GKEK.adjOp, GKEK.generator] at hconj
  rw [hgrad, hgradR] at hconj
  simpa only [GKEK.adjOp, GKEK.generator, GKEK.momentumReflection,
    GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, Function.comp_def,
    neg_neg, momentumReflection_involutive] using hconj

private theorem momentumReflection_gradient_neg_comp {d : ℕ}
    (f : Pos d → ℝ) (x : Pos d) :
    gradient (fun p => f (-p)) x = -gradient f (-x) := by
  have hfun : (fun p : Pos d => f (-p)) = fun p => f ((-1 : ℝ) • p) := by
    funext p
    simp
  rw [hfun, gradient, gradient, fderiv_comp_smul]
  simp

private theorem momentumReflection_phaseSliceContDiff {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ 2 φ) (q : Pos d) :
    ContDiff ℝ 2 (fun p : Pos d => φ (Phase.mk q p)) := by
  let L : Pos d →ₗ[ℝ] Phase d :=
    (WithLp.linearEquiv 2 ℝ (Pos d × Pos d)).symm.toLinearMap.comp
      (LinearMap.inr ℝ (Pos d) (Pos d))
  let f : Pos d → Phase d := fun p => Phase.mk q p
  have hmap (p : Pos d) : f p = L p + f 0 := by
    change WithLp.toLp 2 (q, p) =
      WithLp.toLp 2 (0, p) + WithLp.toLp 2 (q, 0)
    rw [← WithLp.toLp_add]
    congr 1
    ext <;> simp
  let A : Pos d →ᵃ[ℝ] Phase d := AffineMap.mk' f L 0 (by
    intro p
    simpa using hmap p)
  let Ac : Pos d →ᴬ[ℝ] Phase d := ⟨A, A.continuous_of_finiteDimensional⟩
  have hA : ContDiff ℝ 2 (A : Pos d → Phase d) := Ac.contDiff
  simpa [Function.comp_def, A, f] using hφ.comp hA

private theorem momentumReflection_laplacian_neg_comp {d : ℕ}
    (f : Pos d → ℝ) (x : Pos d) (hf : ContDiff ℝ 2 f) :
    Δ (fun p => f (-p)) x = Δ f (-x) := by
  let n : Pos d →L[ℝ] Pos d := -ContinuousLinearMap.id ℝ (Pos d)
  have hfun : (fun p : Pos d => f (-p)) = f ∘ n := by
    funext p
    simp [n]
  rw [hfun, InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  have hderiv := n.iteratedFDeriv_comp_right hf x (i := 2) (by norm_num)
  dsimp only [Function.comp_apply]
  rw [hderiv]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, n,
    neg_apply, ContinuousLinearMap.id_apply]
  apply Finset.sum_congr rfl
  intro i hi
  have hv : (fun j : Fin 2 =>
      -![(stdOrthonormalBasis ℝ (Pos d)) i, (stdOrthonormalBasis ℝ (Pos d)) i] j) =
      fun j => (-1 : ℝ) • ![(stdOrthonormalBasis ℝ (Pos d)) i,
        (stdOrthonormalBasis ℝ (Pos d)) i] j := by
    funext j
    simp
  rw [hv]
  rw [ContinuousMultilinearMap.map_smul_univ]
  norm_num

private theorem momentumReflection_gradQ_comp {d : ℕ}
    (φ : Phase d → ℝ) (x : Phase d) :
    GKEK.gradQ (fun z => φ (GKEK.momentumReflection z.2)) (0, x) =
      GKEK.gradQ (fun z => φ z.2) (0, GKEK.momentumReflection x) := by
  simp [GKEK.gradQ, GKEK.momentumReflection, GKEK.Phase.mk,
    GKEK.Phase.q, GKEK.Phase.p]

private theorem momentumReflection_gradP_comp {d : ℕ}
    (φ : Phase d → ℝ) (x : Phase d) :
    GKEK.gradP (fun z => φ (GKEK.momentumReflection z.2)) (0, x) =
      -GKEK.gradP (fun z => φ z.2) (0, GKEK.momentumReflection x) := by
  dsimp [GKEK.gradP, GKEK.momentumReflection, GKEK.Phase.mk,
    GKEK.Phase.q, GKEK.Phase.p]
  change gradient (fun p => φ (Phase.mk x.q (-p))) x.p =
    -gradient (fun p => φ (Phase.mk x.q p)) (-x.p)
  exact momentumReflection_gradient_neg_comp (fun p => φ (Phase.mk x.q p)) x.p

private theorem momentumReflection_lapP_comp {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ 2 φ) (x : Phase d) :
    GKEK.lapP (fun z => φ (GKEK.momentumReflection z.2)) (0, x) =
      GKEK.lapP (fun z => φ z.2) (0, GKEK.momentumReflection x) := by
  have hs := momentumReflection_phaseSliceContDiff φ hφ x.q
  dsimp [GKEK.lapP, GKEK.momentumReflection, GKEK.Phase.mk,
    GKEK.Phase.q, GKEK.Phase.p]
  change Δ (fun p => φ (Phase.mk x.q (-p))) x.p =
    Δ (fun p => φ (Phase.mk x.q p)) (-x.p)
  exact momentumReflection_laplacian_neg_comp
    (fun p => φ (Phase.mk x.q p)) x.p hs

private theorem momentumReflection_phaseMomentumPartial_comp {d : ℕ}
    (φ : Phase d → ℝ) (i : Fin d) (x : Phase d) :
    GKEK.phaseMomentumPartial (fun y => φ (GKEK.momentumReflection y)) i x =
      -GKEK.phaseMomentumPartial φ i (GKEK.momentumReflection x) := by
  unfold GKEK.phaseMomentumPartial GKEK.momentumReflection
    GKEK.Phase.q GKEK.Phase.p GKEK.Phase.mk
  change fderiv ℝ (fun p => φ (Phase.mk x.q (-p))) x.p
      (EuclideanSpace.single i 1) =
    -fderiv ℝ (fun p => φ (Phase.mk x.q p)) (-x.p)
      (EuclideanSpace.single i 1)
  have hgrad := momentumReflection_gradient_neg_comp
    (fun p => φ (Phase.mk x.q p)) x.p
  rw [← inner_gradient_left, hgrad, inner_neg_left, inner_gradient_left]

private theorem momentumReflection_spatialLebesgueAdjoint_conj {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (φ : Phase d → ℝ)
    (hφ : ContDiff ℝ 2 φ) (x : Phase d) :
    GKEK.spatialLebesgueAdjointOfAdjOp U γ ε φ (GKEK.momentumReflection x) =
      GKEK.spatialLebesgueAdjoint U γ ε
        (fun y => φ (GKEK.momentumReflection y)) x := by
  simp only [GKEK.spatialLebesgueAdjointOfAdjOp, GKEK.spatialLebesgueAdjoint]
  rw [momentumReflection_gradQ_comp, momentumReflection_gradP_comp,
    momentumReflection_lapP_comp φ hφ x]
  simp only [GKEK.momentumReflection, GKEK.Phase.mk, GKEK.Phase.q,
    GKEK.Phase.p, inner_neg_left, inner_neg_right, inner_add_left,
    inner_sub_left, inner_smul_left, smul_neg]
  ring

private def timeMomentumReflectionHomeomorph (d : ℕ) :
    (ℝ × Phase d) ≃ₜ (ℝ × Phase d) :=
  Homeomorph.prodCongr (Homeomorph.refl ℝ) (momentumReflectionHomeomorph d)

private theorem timeMomentumReflectionHomeomorph_apply {d : ℕ}
    (z : ℝ × Phase d) :
    timeMomentumReflectionHomeomorph d z = (z.1, GKEK.momentumReflection z.2) := rfl

private theorem timeMomentumReflection_involutive {d : ℕ} (z : ℝ × Phase d) :
    timeMomentumReflectionHomeomorph d (timeMomentumReflectionHomeomorph d z) = z := by
  ext <;> simp [timeMomentumReflectionHomeomorph_apply, momentumReflection_involutive]

private theorem timeMomentumReflection_image_eq {d : ℕ}
    (I : Set ℝ) (D : Set (Phase d)) :
    timeMomentumReflectionHomeomorph d '' (I ×ˢ D) =
      I ×ˢ (GKEK.momentumReflection '' D) := by
  change (Prod.map id GKEK.momentumReflection) '' (I ×ˢ D) =
    I ×ˢ (GKEK.momentumReflection '' D)
  rw [Set.prodMap_image_prod, Set.image_id]

private theorem measurePreserving_involutive_symm {α : Type*} [MeasurableSpace α]
    (f : α → α) (hf : Measurable f) (hinvol : ∀ x, f (f x) = x)
    {μ ν : Measure α} (h : MeasurePreserving f μ ν) :
    MeasurePreserving f ν μ := by
  refine ⟨hf, ?_⟩
  calc
    Measure.map f ν = (Measure.map f μ).map f := by rw [h.map_eq]
    _ = Measure.map (f ∘ f) μ := Measure.map_map hf hf
    _ = μ := by
      have hcomp : f ∘ f = id := by
        funext x
        exact hinvol x
      have hmap := congrArg (fun g : α → α => Measure.map g μ) hcomp
      simpa only [Measure.map_id] using hmap


private theorem timeMomentumReflection_volumePreserving {d : ℕ} :
    MeasurePreserving (timeMomentumReflectionHomeomorph d)
      (volume.prod volume) (volume.prod volume) := by
  exact MeasurePreserving.prod (MeasurePreserving.id volume)
    (momentumReflection_volume_preserving d)

private theorem timeMomentumReflection_volumeRestrictPreserving {d : ℕ}
    (S : Set (ℝ × Phase d)) :
    MeasurePreserving (timeMomentumReflectionHomeomorph d)
      (volume.restrict S)
      (volume.restrict (timeMomentumReflectionHomeomorph d '' S)) :=
  timeMomentumReflection_volumePreserving.restrict_image_emb
    (timeMomentumReflectionHomeomorph d).measurableEmbedding S

private theorem timeMomentumReflection_volumeRestrictPreserving_symm {d : ℕ}
    (S : Set (ℝ × Phase d)) :
    MeasurePreserving (timeMomentumReflectionHomeomorph d)
      (volume.restrict (timeMomentumReflectionHomeomorph d '' S))
      (volume.restrict S) :=
  measurePreserving_involutive_symm (timeMomentumReflectionHomeomorph d)
    (timeMomentumReflectionHomeomorph d).measurable
    (fun z => timeMomentumReflection_involutive z)
    (timeMomentumReflection_volumeRestrictPreserving S)


private theorem timeMomentumReflection_memLp_comp_iff {d : ℕ}
    {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (S : Set (ℝ × Phase d)) (f : ℝ × Phase d → β)
    (p : ℝ≥0∞) :
    MemLp (fun z => f (timeMomentumReflectionHomeomorph d z)) p
        (volume.restrict (timeMomentumReflectionHomeomorph d '' S)) ↔
      MemLp f p (volume.restrict S) := by
  constructor
  · intro h
    have hcomp := h.comp_measurePreserving
      (timeMomentumReflection_volumeRestrictPreserving S)
    have hfun : (fun z => f (timeMomentumReflectionHomeomorph d z)) ∘
        timeMomentumReflectionHomeomorph d = f := by
      funext z
      simp only [Function.comp_apply, timeMomentumReflection_involutive]
    simpa only [hfun] using hcomp
  · intro h
    have hcomp := h.comp_measurePreserving
      (timeMomentumReflection_volumeRestrictPreserving_symm S)
    simpa only [Function.comp_def] using hcomp

private theorem timeMomentumReflection_test {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ) :
    GKEK.IsSmoothCompactTimePhaseTest (fun z => ψ (z.1, GKEK.momentumReflection z.2)) := by
  have hR : ContDiff ℝ (∞ : ℕ∞ω) (GKEK.momentumReflection : Phase d → Phase d) := by
    rw [← funext (momentumReflectionLinIso_apply (d := d))]
    exact (momentumReflectionLinIso d).contDiff
  have hE : ContDiff ℝ (∞ : ℕ∞ω) (timeMomentumReflectionHomeomorph d :
      (ℝ × Phase d) → (ℝ × Phase d)) := by
    exact contDiff_fst.prodMk (hR.comp contDiff_snd)
  constructor
  · have hcomp := hψ.1.comp hE
    have hfun : (fun z => ψ (z.1, GKEK.momentumReflection z.2)) =
        ψ ∘ timeMomentumReflectionHomeomorph d := by
      funext z
      simp only [Function.comp_apply, timeMomentumReflectionHomeomorph_apply]
    rw [hfun]
    exact hcomp
  · exact hψ.2.comp_homeomorph (timeMomentumReflectionHomeomorph d)

private theorem timeMomentumReflection_tsupport_comp {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) :
    tsupport (fun z => ψ (z.1, GKEK.momentumReflection z.2)) =
      (timeMomentumReflectionHomeomorph d) ⁻¹' tsupport ψ := by
  have hfun : (fun z => ψ (z.1, GKEK.momentumReflection z.2)) =
      ψ ∘ timeMomentumReflectionHomeomorph d := by
    funext z
    simp only [Function.comp_apply, timeMomentumReflectionHomeomorph_apply]
  rw [hfun, tsupport_comp_eq_preimage]

private theorem timeMomentumReflection_tsupport_image_iff {d : ℕ}
    (I : Set ℝ) (D : Set (Phase d)) (ψ : ℝ × Phase d → ℝ) :
    tsupport ψ ⊆ I ×ˢ (GKEK.momentumReflection '' D) ↔
      tsupport (fun z => ψ (z.1, GKEK.momentumReflection z.2)) ⊆ I ×ˢ D := by
  rw [← timeMomentumReflection_image_eq, timeMomentumReflection_tsupport_comp]
  constructor
  · intro h z hz
    have hz' : timeMomentumReflectionHomeomorph d z ∈ tsupport ψ := hz
    rcases h hz' with ⟨y, hy, heq⟩
    have hEq : timeMomentumReflectionHomeomorph d z =
        timeMomentumReflectionHomeomorph d y := by
      simpa only [timeMomentumReflectionHomeomorph_apply] using heq.symm
    have : z = y := (timeMomentumReflectionHomeomorph d).injective hEq
    simpa [this] using hy
  · intro h z hz
    let x := (timeMomentumReflectionHomeomorph d).symm z
    have hx : x ∈ (timeMomentumReflectionHomeomorph d) ⁻¹' tsupport ψ := by
      change timeMomentumReflectionHomeomorph d x ∈ tsupport ψ
      simpa [x] using hz
    have hxS := h hx
    exact ⟨x, hxS, by simp [x]⟩

private theorem timeMomentumReflection_phaseSliceTest {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (t : ℝ) : GKEK.IsPhaseTest (fun x => ψ (t, x)) := by
  have hslice : ContDiff ℝ (∞ : ℕ∞ω) (fun x : Phase d => ψ (t, x)) := by
    exact hψ.1.comp (by fun_prop)
  have hcompact : IsCompact ((fun z : ℝ × Phase d => z.2) '' tsupport ψ) :=
    hψ.2.image continuous_snd
  refine ⟨hslice, HasCompactSupport.of_support_subset_isCompact hcompact ?_⟩
  intro x hx
  have hxval : ψ (t, x) ≠ 0 := by
    simpa only [Function.mem_support] using hx
  have hsupport : (t, x) ∈ Function.support ψ := by
    simpa only [Function.mem_support] using hxval
  exact ⟨(t, x), subset_tsupport ψ hsupport, rfl⟩

private theorem timeMomentumReflection_gibbsRestrictMap {d : ℕ}
    (I : Set ℝ) (D : Set (Phase d)) (hD : IsOpen D)
    (U : Pos d → ℝ) (ε : ℝ) :
    Measure.map (timeMomentumReflectionHomeomorph d)
        ((volume.prod (GKEK.gibbs U ε)).restrict (I ×ˢ D)) =
      (volume.prod (GKEK.gibbs U ε)).restrict
        (I ×ˢ (GKEK.momentumReflection '' D)) := by
  have hphase : MeasurePreserving GKEK.momentumReflection
      ((GKEK.gibbs U ε).restrict D)
      ((GKEK.gibbs U ε).restrict (GKEK.momentumReflection '' D)) :=
    ⟨(momentumReflectionMeasurableEquiv d).measurable,
      momentumReflection_gibbs_restrict_map D hD U ε⟩
  have htime : MeasurePreserving id (volume.restrict I) (volume.restrict I) :=
    MeasurePreserving.id _
  have hprod := MeasurePreserving.prod htime hphase
  have hmap := hprod.map_eq
  rw [Measure.prod_restrict, Measure.prod_restrict] at hmap
  change Measure.map (timeMomentumReflectionHomeomorph d)
      ((volume.prod (GKEK.gibbs U ε)).restrict (I ×ˢ D)) =
    (volume.prod (GKEK.gibbs U ε)).restrict
      (I ×ˢ (GKEK.momentumReflection '' D))
  exact hmap

private theorem timeMomentumReflection_timeGibbsPreserving {d : ℕ}
    (I : Set ℝ) (U : Pos d → ℝ) (ε : ℝ) :
    MeasurePreserving (timeMomentumReflectionHomeomorph d)
      ((volume.restrict I).prod (GKEK.gibbs U ε))
      ((volume.restrict I).prod (GKEK.gibbs U ε)) := by
  have hmap := timeMomentumReflection_gibbsRestrictMap I univ isOpen_univ U ε
  have hUniv : GKEK.momentumReflection '' (Set.univ : Set (Phase d)) = Set.univ := by
    ext x
    simp only [Set.mem_image, Set.mem_univ]
    constructor
    · intro _
      trivial
    · intro _
      exact ⟨GKEK.momentumReflection x, trivial, momentumReflection_involutive d x⟩
  refine ⟨(timeMomentumReflectionHomeomorph d).measurable, ?_⟩
  calc
    Measure.map (timeMomentumReflectionHomeomorph d)
        ((volume.restrict I).prod (GKEK.gibbs U ε)) =
      Measure.map (timeMomentumReflectionHomeomorph d)
        ((volume.prod (GKEK.gibbs U ε)).restrict (I ×ˢ univ)) := by
          rw [Measure.restrict_prod_eq_prod_univ]
    _ = (volume.prod (GKEK.gibbs U ε)).restrict (I ×ˢ univ) := by
          rw [timeMomentumReflection_gibbsRestrictMap I univ isOpen_univ U ε, hUniv]
    _ = (volume.restrict I).prod (GKEK.gibbs U ε) :=
          (Measure.restrict_prod_eq_prod_univ
            (μ := volume) (ν := GKEK.gibbs U ε) I).symm


private theorem timeMomentumReflection_testOperator_conj {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε)
    (ψ : ℝ × Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (t : ℝ) (x : Phase d) :
    GKEK.generator U γ ε ψ (t, GKEK.momentumReflection x) =
      GKEK.adjOp U γ ε
        (fun z => ψ (z.1, GKEK.momentumReflection z.2)) (t, x) := by
  have hslice := timeMomentumReflection_phaseSliceTest ψ hψ t
  have hconj := momentumReflection_testOperator_conj hd U γ ε hγ hε
    (fun y => ψ (t, y)) hslice x
  simpa only [GKEK.adjOp, GKEK.generator, GKEK.gradQ, GKEK.gradP, GKEK.lapP,
    GKEK.momentumReflection, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
    Function.comp_def] using hconj.symm

private theorem timeMomentumReflection_dT_comp {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (t : ℝ) (x : Phase d) :
    GKEK.dT (fun z => ψ (z.1, GKEK.momentumReflection z.2)) (t, x) =
      GKEK.dT ψ (t, GKEK.momentumReflection x) := by
  rfl

private theorem timeMomentumReflection_gibbsWeightedParabolicPairing {d : ℕ}
    (hd : 1 ≤ d) (I : Set ℝ) (D : Set (Phase d)) (hD : IsOpen D)
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (w ψ : ℝ × Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ) :
    GKEK.GibbsWeightedParabolicTestPairing .adjoint
        (I ×ˢ (GKEK.momentumReflection '' D)) U γ ε
        (fun z => w (z.1, GKEK.momentumReflection z.2)) ψ =
      GKEK.GibbsWeightedParabolicTestPairing .forward (I ×ˢ D) U γ ε w
        (fun z => ψ (z.1, GKEK.momentumReflection z.2)) := by
  let μD := (volume.prod (GKEK.gibbs U ε)).restrict (I ×ˢ D)
  let μRD := (volume.prod (GKEK.gibbs U ε)).restrict
    (I ×ˢ (GKEK.momentumReflection '' D))
  have hpres : MeasurePreserving (timeMomentumReflectionHomeomorph d) μD μRD :=
    ⟨(timeMomentumReflectionHomeomorph d).measurable,
      timeMomentumReflection_gibbsRestrictMap I D hD U ε⟩
  have hEmb := (timeMomentumReflectionHomeomorph d).measurableEmbedding
  unfold GKEK.GibbsWeightedParabolicTestPairing
  change
    (∫ y, w (y.1, GKEK.momentumReflection y.2) *
      (-GKEK.dT ψ y - GKEK.generator U γ ε ψ y) ∂μRD) =
    ∫ z, w z *
      (-GKEK.dT (fun z => ψ (z.1, GKEK.momentumReflection z.2)) z -
        GKEK.adjOp U γ ε (fun z => ψ (z.1, GKEK.momentumReflection z.2)) z) ∂μD
  rw [← hpres.integral_comp hEmb (fun y =>
    w (y.1, GKEK.momentumReflection y.2) *
      (-GKEK.dT ψ y - GKEK.generator U γ ε ψ y))]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [timeMomentumReflectionHomeomorph_apply]
  simp only [momentumReflection_involutive]
  rw [timeMomentumReflection_dT_comp, timeMomentumReflection_testOperator_conj
    hd U γ ε hγ hε ψ hψ z.1 z.2]

private theorem timeMomentumReflection_locallyIntegrableOn_iff {d : ℕ}
    (I : Set ℝ) (D : Set (Phase d)) (hI : IsOpen I) (hD : IsOpen D)
    (w : ℝ × Phase d → ℝ) :
    LocallyIntegrableOn (fun z => w (z.1, GKEK.momentumReflection z.2))
        (I ×ˢ (GKEK.momentumReflection '' D)) (volume.prod volume) ↔
      LocallyIntegrableOn w (I ×ˢ D) (volume.prod volume) := by
  let E := timeMomentumReflectionHomeomorph d
  let S := I ×ˢ D
  let μ : Measure (ℝ × Phase d) := volume.prod volume
  have hμ : MeasurePreserving E μ μ := by
    exact MeasurePreserving.prod (MeasurePreserving.id volume)
      (momentumReflection_volume_preserving d)
  have hmap : Measure.map E μ = μ := hμ.map_eq
  have hEmb := E.measurableEmbedding
  have hS : IsOpen S := hI.prod hD
  have hImage : E '' S = I ×ˢ (GKEK.momentumReflection '' D) :=
    timeMomentumReflection_image_eq I D
  have hImageOpen : IsOpen (I ×ˢ (GKEK.momentumReflection '' D)) := by
    rw [← hImage]
    exact E.isOpenMap S hS
  have hInv (z : ℝ × Phase d) : E (E z) = z := by
    ext <;> simp [E, timeMomentumReflectionHomeomorph_apply,
      momentumReflection_involutive]
  unfold LocallyIntegrableOn
  constructor
  · intro h z hz
    have hcomp : IntegrableAtFilter w (𝓝 z) μ := by
      have hzImage : E z ∈ I ×ˢ (GKEK.momentumReflection '' D) := by
        rw [← hImage]
        exact ⟨z, hz, rfl⟩
      have h' := h (E z) hzImage
      rw [nhdsWithin_eq_nhds.2 (hImageOpen.mem_nhds hzImage)] at h'
      have hmap' := hEmb.integrableAtFilter_map_iff
        (l := 𝓝 (E z)) (μ := μ) (f := w)
      rw [E.map_nhds_eq, hmap] at hmap'
      rw [hInv] at hmap'
      have hfun : (w ∘ E) = fun z => w (z.1, GKEK.momentumReflection z.2) := by
        funext z
        rfl
      rw [hfun] at hmap'
      exact hmap'.mpr h'
    rw [nhdsWithin_eq_nhds.2 (hS.mem_nhds hz)]
    exact hcomp
  · intro h z hz
    have hzS : E z ∈ S := by
      have hzImage : z ∈ E '' S := by rw [hImage]; exact hz
      rcases hzImage with ⟨y, hy, hEq⟩
      have hEq' := congrArg E hEq
      rw [hInv] at hEq'
      simpa [hEq'] using hy
    have hcomp : IntegrableAtFilter (w ∘ E) (𝓝 z) μ := by
      have h' := h (E z) hzS
      rw [nhdsWithin_eq_nhds.2 (hS.mem_nhds hzS)] at h'
      have hmap' := hEmb.integrableAtFilter_map_iff
        (l := 𝓝 z) (μ := μ) (f := w)
      rw [E.map_nhds_eq, hmap] at hmap'
      exact hmap'.mp h'
    have hfun : (w ∘ E) = fun z => w (z.1, GKEK.momentumReflection z.2) := by
      funext z
      rfl
    have hcomp' : IntegrableAtFilter
        (fun z => w (z.1, GKEK.momentumReflection z.2)) (𝓝 z) μ := by
      rw [← hfun]
      exact hcomp
    rw [nhdsWithin_eq_nhds.2 (hImageOpen.mem_nhds hz)]
    exact hcomp'

private theorem timeMomentumReflection_locallyMemLpOn_comp_iff {d : ℕ}
    {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (S : Set (ℝ × Phase d)) (f : ℝ × Phase d → β) :
    GKEK.LocallyMemLpOn volume (timeMomentumReflectionHomeomorph d '' S)
        (fun z => f (timeMomentumReflectionHomeomorph d z)) ↔
      GKEK.LocallyMemLpOn volume S f := by
  unfold GKEK.LocallyMemLpOn
  constructor
  · intro h K hK hKS
    let KE := timeMomentumReflectionHomeomorph d '' K
    have hKE : IsCompact KE := (timeMomentumReflectionHomeomorph d).isCompact_image.mpr hK
    have hKES : KE ⊆ timeMomentumReflectionHomeomorph d '' S := Set.image_mono hKS
    have hmem := h KE hKE hKES
    have hcomp := hmem.comp_measurePreserving
      (timeMomentumReflection_volumeRestrictPreserving K)
    have hfun : (fun z => f (timeMomentumReflectionHomeomorph d z)) ∘
        timeMomentumReflectionHomeomorph d = f := by
      funext z
      simp only [Function.comp_apply, timeMomentumReflection_involutive]
    simpa only [hfun] using hcomp
  · intro h K hK hKS
    let KPre := timeMomentumReflectionHomeomorph d '' K
    have hKPre : IsCompact KPre := (timeMomentumReflectionHomeomorph d).isCompact_image.mpr hK
    have hKPreS : KPre ⊆ S := by
      rintro z ⟨y, hy, rfl⟩
      rcases hKS hy with ⟨x, hx, hyx⟩
      have : timeMomentumReflectionHomeomorph d y = x := by
        rw [← hyx, timeMomentumReflection_involutive]
      exact this ▸ hx
    have hmem := h KPre hKPre hKPreS
    have hcomp := hmem.comp_measurePreserving
      (timeMomentumReflection_volumeRestrictPreserving K)
    simpa only [Function.comp_def] using hcomp

private theorem timeMomentumReflection_volume_sourcePairing {d : ℕ}
    (S : Set (ℝ × Phase d)) (r φ : ℝ × Phase d → ℝ) :
    (∫ z in timeMomentumReflectionHomeomorph d '' S,
      r (timeMomentumReflectionHomeomorph d z) * φ z ∂volume) =
    ∫ z in S, r z * φ (timeMomentumReflectionHomeomorph d z) ∂volume := by
  have hpres := timeMomentumReflection_volumeRestrictPreserving S
  have hEmb := (timeMomentumReflectionHomeomorph d).measurableEmbedding
  change (∫ z, r (timeMomentumReflectionHomeomorph d z) * φ z
      ∂(volume.restrict (timeMomentumReflectionHomeomorph d '' S))) =
    ∫ z, r z * φ (timeMomentumReflectionHomeomorph d z) ∂(volume.restrict S)
  rw [← hpres.integral_comp hEmb
    (fun y => r (timeMomentumReflectionHomeomorph d y) * φ y)]
  apply integral_congr_ae
  filter_upwards [] with z
  simp only [timeMomentumReflection_involutive]

private theorem timeMomentumReflection_spacetimeMomentumPartial_comp {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (i : Fin d) (z : ℝ × Phase d) :
    GKEK.spacetimeMomentumPartial
        (fun y => ψ (y.1, GKEK.momentumReflection y.2)) i z =
      -GKEK.spacetimeMomentumPartial ψ i
        (z.1, GKEK.momentumReflection z.2) := by
  simpa only [GKEK.spacetimeMomentumPartial, GKEK.phaseMomentumPartial,
    timeMomentumReflectionHomeomorph_apply] using
    (momentumReflection_phaseMomentumPartial_comp
      (fun x => ψ (z.1, x)) i z.2)

private theorem timeMomentumReflection_weakMomentumGradient {d : ℕ}
    (I : Set ℝ) (hI : IsOpen I) (D : Set (Phase d)) (hD : IsOpen D)
    (u : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn (I ×ˢ D) u G) :
    ∃ H : ℝ × Phase d → Pos d,
      GKEK.HasWeakMomentumGradientSpacetimeOn
        (I ×ˢ (GKEK.momentumReflection '' D))
        (fun z => u (timeMomentumReflectionHomeomorph d z)) H ∧
      ∀ z, H z = -G (timeMomentumReflectionHomeomorph d z) := by
  rcases hG with ⟨_, hAES, huLoc, hGLoc, hIBP⟩
  let H : ℝ × Phase d → Pos d := fun z => -G (timeMomentumReflectionHomeomorph d z)
  let S := I ×ˢ D
  have hImage : timeMomentumReflectionHomeomorph d '' S =
      I ×ˢ (GKEK.momentumReflection '' D) := timeMomentumReflection_image_eq I D
  have hImageOpen : IsOpen (I ×ˢ (GKEK.momentumReflection '' D)) := by
    rw [← hImage]
    exact (timeMomentumReflectionHomeomorph d).isOpenMap S (hI.prod hD)
  have hpresInv := timeMomentumReflection_volumeRestrictPreserving_symm S
  have hAEScomp : AEStronglyMeasurable
      (fun z => G (timeMomentumReflectionHomeomorph d z))
      (volume.restrict (timeMomentumReflectionHomeomorph d '' S)) :=
    hAES.comp_measurePreserving hpresInv
  have hAEScomp' : AEStronglyMeasurable
      (fun z => G (timeMomentumReflectionHomeomorph d z))
      (volume.restrict (I ×ˢ (GKEK.momentumReflection '' D))) := by
    rw [← hImage]
    exact hAEScomp
  have hAESH : AEStronglyMeasurable H
      (volume.restrict (I ×ˢ (GKEK.momentumReflection '' D))) := by
    convert hAEScomp'.neg using 1
  have huLocR : GKEK.LocallyMemLpOn volume
      (I ×ˢ (GKEK.momentumReflection '' D))
      (fun z => u (timeMomentumReflectionHomeomorph d z)) := by
    rw [← hImage]
    exact (timeMomentumReflection_locallyMemLpOn_comp_iff S u).2 huLoc
  have hGLocR : GKEK.LocallyMemLpOn volume
      (I ×ˢ (GKEK.momentumReflection '' D))
      (fun z => G (timeMomentumReflectionHomeomorph d z)) := by
    rw [← hImage]
    exact (timeMomentumReflection_locallyMemLpOn_comp_iff S G).2 hGLoc
  have hHLoc : GKEK.LocallyMemLpOn volume
      (I ×ˢ (GKEK.momentumReflection '' D)) H := by
    unfold GKEK.LocallyMemLpOn at hGLocR ⊢
    intro K hK hKS
    convert (hGLocR K hK hKS).neg using 1
  refine ⟨H, ?_, ?_⟩
  · refine ⟨hImageOpen, hAESH, huLocR, hHLoc, ?_⟩
    intro ψ hψ hsupp i
    have hψR := timeMomentumReflection_test ψ hψ
    have hsuppR := (timeMomentumReflection_tsupport_image_iff I D ψ).1 hsupp
    have he := hIBP (fun z => ψ (z.1, GKEK.momentumReflection z.2))
      hψR hsuppR i
    have hpartial : ∀ z,
        GKEK.spacetimeMomentumPartial ψ i (timeMomentumReflectionHomeomorph d z) =
          -GKEK.spacetimeMomentumPartial
            (fun y => ψ (y.1, GKEK.momentumReflection y.2)) i z := by
      intro z
      rw [timeMomentumReflectionHomeomorph_apply,
        timeMomentumReflection_spacetimeMomentumPartial_comp]
      simp only [neg_neg]
    calc
      ∫ z in I ×ˢ (GKEK.momentumReflection '' D),
          u (timeMomentumReflectionHomeomorph d z) *
            GKEK.spacetimeMomentumPartial ψ i z ∂volume =
        ∫ z in S, u z * GKEK.spacetimeMomentumPartial ψ i
          (timeMomentumReflectionHomeomorph d z) ∂volume :=
            by
              rw [← hImage]
              exact timeMomentumReflection_volume_sourcePairing S u
                (fun z => GKEK.spacetimeMomentumPartial ψ i z)
      _ = -∫ z in S, u z * GKEK.spacetimeMomentumPartial
            (fun y => ψ (y.1, GKEK.momentumReflection y.2)) i z ∂volume := by
            rw [← integral_neg]
            apply integral_congr_ae
            filter_upwards [] with z
            rw [hpartial z]
            ring
      _ = ∫ z in S, G z i * ψ (z.1, GKEK.momentumReflection z.2) ∂volume := by
            rw [he]
            ring
      _ = ∫ z in I ×ˢ (GKEK.momentumReflection '' D),
          G (timeMomentumReflectionHomeomorph d z) i * ψ z ∂volume := by
            rw [← hImage]
            simpa only [timeMomentumReflectionHomeomorph_apply] using
              (timeMomentumReflection_volume_sourcePairing S (fun z => G z i) ψ).symm
      _ = -∫ z in I ×ˢ (GKEK.momentumReflection '' D), H z i * ψ z ∂volume := by
            rw [← integral_neg]
            apply integral_congr_ae
            filter_upwards [] with z
            simp [H]
  · intro z
    rfl

private def timeMomentumReflectionDomainHomeomorph {d : ℕ}
    (I : Set ℝ) (D : Set (Phase d)) :
    {z // z ∈ I ×ˢ D} ≃ₜ {z // z ∈ I ×ˢ (GKEK.momentumReflection '' D)} := by
  let e := (timeMomentumReflectionHomeomorph d).isEmbedding.homeomorphImage (I ×ˢ D)
  exact e.trans (Homeomorph.setCongr (timeMomentumReflection_image_eq I D))

private theorem timeMomentumReflectionDomainHomeomorph_apply {d : ℕ}
    (I : Set ℝ) (D : Set (Phase d)) (z : {z // z ∈ I ×ˢ D}) :
    (timeMomentumReflectionDomainHomeomorph I D z : ℝ × Phase d) =
      (z.1.1, GKEK.momentumReflection z.1.2) := by
  change (timeMomentumReflectionHomeomorph d z.1 : ℝ × Phase d) = _
  exact timeMomentumReflectionHomeomorph_apply z.1

private noncomputable def timeMomentumReflectionSignedRadon {d : ℕ}
    (I : Set ℝ) (D : Set (Phase d))
    (σ : GKEK.SignedRadonMeasureOn (I ×ˢ D)) :
    GKEK.SignedRadonMeasureOn (I ×ˢ (GKEK.momentumReflection '' D)) := by
  let e := timeMomentumReflectionDomainHomeomorph I D
  refine ⟨σ.positive.map e, σ.negative.map e, ?_, ?_, ?_⟩
  · exact σ.positive_regular.map e
  · exact σ.negative_regular.map e
  · rcases σ.mutuallySingular with ⟨s, hs, hpos, hneg⟩
    refine ⟨e '' s, e.measurableEmbedding.measurableSet_image.2 hs, ?_, ?_⟩
    · rw [Measure.map_apply e.measurable (e.measurableEmbedding.measurableSet_image.2 hs)]
      rw [Set.preimage_image_eq _ e.injective]
      exact hpos
    · rw [Measure.map_apply e.measurable
        (e.measurableEmbedding.measurableSet_image.2 hs).compl]
      have hpre : e ⁻¹' (e '' s)ᶜ = sᶜ := by
        ext x
        simp [e.injective]
      rw [hpre]
      exact hneg

private theorem timeMomentumReflectionSignedRadon_pairing {d : ℕ}
    (I : Set ℝ) (D : Set (Phase d))
    (σ : GKEK.SignedRadonMeasureOn (I ×ˢ D)) (ψ : ℝ × Phase d → ℝ) :
    GKEK.signedRadonPairing (timeMomentumReflectionSignedRadon I D σ) ψ =
      GKEK.signedRadonPairing σ
        (fun z => ψ (z.1, GKEK.momentumReflection z.2)) := by
  let e := timeMomentumReflectionDomainHomeomorph I D
  change
    (∫ y : {z // z ∈ I ×ˢ (GKEK.momentumReflection '' D)}, ψ y.1
      ∂Measure.map e σ.positive) -
      (∫ y : {z // z ∈ I ×ˢ (GKEK.momentumReflection '' D)}, ψ y.1
      ∂Measure.map e σ.negative) = _
  rw [e.measurableEmbedding.integral_map, e.measurableEmbedding.integral_map]
  simp only [signedRadonPairing, e, timeMomentumReflectionDomainHomeomorph_apply]


private theorem timeMomentumReflection_parabolicWeightedEquation {d : ℕ}
    (hd : 1 ≤ d) (I : Set ℝ) (hI : IsOpen I)
    (D : Set (Phase d)) (hD : IsOpen D)
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (σ : GKEK.SignedRadonMeasureOn (I ×ˢ D)) :
    ∀ w : ℝ × Phase d → ℝ,
      GKEK.GibbsWeightedParabolicDistributionEquationOn .forward
          (I ×ˢ D) U γ ε w σ ↔
        GKEK.GibbsWeightedParabolicDistributionEquationOn .adjoint
          (I ×ˢ (GKEK.momentumReflection '' D)) U γ ε
          (fun z => w (z.1, GKEK.momentumReflection z.2))
          (timeMomentumReflectionSignedRadon I D σ) := by
  intro w
  constructor
  · rintro ⟨_, hloc, heq⟩
    refine ⟨?_, (timeMomentumReflection_locallyIntegrableOn_iff I D hI hD w).2 hloc,
      ?_⟩
    · rw [← timeMomentumReflection_image_eq I D]
      exact (timeMomentumReflectionHomeomorph d).isOpenMap (I ×ˢ D) (hI.prod hD)
    · intro ψ hψ hsupp
      let ψ₀ : ℝ × Phase d → ℝ := fun z => ψ (z.1, GKEK.momentumReflection z.2)
      have hψ₀ := timeMomentumReflection_test ψ hψ
      have hsupp₀ := (timeMomentumReflection_tsupport_image_iff I D ψ).1 hsupp
      have he := heq ψ₀ hψ₀ hsupp₀
      calc
        GKEK.GibbsWeightedParabolicTestPairing .adjoint
            (I ×ˢ (GKEK.momentumReflection '' D)) U γ ε
            (fun z => w (z.1, GKEK.momentumReflection z.2)) ψ =
          GKEK.GibbsWeightedParabolicTestPairing .forward (I ×ˢ D) U γ ε w ψ₀ :=
            timeMomentumReflection_gibbsWeightedParabolicPairing hd I D hD U γ ε
              hγ hε w ψ hψ
        _ = GKEK.signedRadonPairing σ ψ₀ := he
        _ = GKEK.signedRadonPairing
            (timeMomentumReflectionSignedRadon I D σ) ψ :=
              (timeMomentumReflectionSignedRadon_pairing I D σ ψ).symm
  · rintro ⟨_, hloc, heq⟩
    refine ⟨hI.prod hD,
      (timeMomentumReflection_locallyIntegrableOn_iff I D hI hD w).1 hloc, ?_⟩
    intro ψ hψ hsupp
    let φ : ℝ × Phase d → ℝ := fun z => ψ (z.1, GKEK.momentumReflection z.2)
    have hφ := timeMomentumReflection_test ψ hψ
    have hφsupp := (timeMomentumReflection_tsupport_image_iff I D φ).2 (by
      simpa only [φ, momentumReflection_involutive] using hsupp)
    have he := heq φ hφ hφsupp
    have hpair := timeMomentumReflection_gibbsWeightedParabolicPairing
      hd I D hD U γ ε hγ hε w φ hφ
    have hsource := timeMomentumReflectionSignedRadon_pairing I D σ φ
    calc
      GKEK.GibbsWeightedParabolicTestPairing .forward (I ×ˢ D) U γ ε w ψ =
          GKEK.GibbsWeightedParabolicTestPairing .forward (I ×ˢ D) U γ ε w
            (fun z => φ (z.1, GKEK.momentumReflection z.2)) := by
              congr 1
              funext z
              simp [φ, momentumReflection_involutive]
      _ = GKEK.GibbsWeightedParabolicTestPairing .adjoint
          (I ×ˢ (GKEK.momentumReflection '' D)) U γ ε
          (fun z => w (z.1, GKEK.momentumReflection z.2)) φ := hpair.symm
      _ = GKEK.signedRadonPairing (timeMomentumReflectionSignedRadon I D σ) φ := he
      _ = GKEK.signedRadonPairing σ ψ := by
            rw [timeMomentumReflectionSignedRadon_pairing]
            congr 1
            funext z
            simp [φ, momentumReflection_involutive]

private theorem timeMomentumReflection_parabolicWeightedInequality {d : ℕ}
    (hd : 1 ≤ d) (I : Set ℝ) (hI : IsOpen I)
    (D : Set (Phase d)) (hD : IsOpen D)
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (σ : GKEK.SignedRadonMeasureOn (I ×ˢ D)) :
    ∀ kind : GKEK.DistributionInequalityKind, ∀ w : ℝ × Phase d → ℝ,
      GKEK.GibbsWeightedParabolicDistributionInequalityOn kind .forward
          (I ×ˢ D) U γ ε w σ ↔
        GKEK.GibbsWeightedParabolicDistributionInequalityOn kind .adjoint
          (I ×ˢ (GKEK.momentumReflection '' D)) U γ ε
          (fun z => w (z.1, GKEK.momentumReflection z.2))
          (timeMomentumReflectionSignedRadon I D σ) := by
  intro kind w
  constructor
  · rintro ⟨_, hloc, hineq⟩
    refine ⟨?_, (timeMomentumReflection_locallyIntegrableOn_iff I D hI hD w).2 hloc,
      ?_⟩
    · rw [← timeMomentumReflection_image_eq I D]
      exact (timeMomentumReflectionHomeomorph d).isOpenMap (I ×ˢ D) (hI.prod hD)
    · intro ψ hψ hsupp hnonneg
      let ψ₀ : ℝ × Phase d → ℝ := fun z => ψ (z.1, GKEK.momentumReflection z.2)
      have hψ₀ := timeMomentumReflection_test ψ hψ
      have hsupp₀ := (timeMomentumReflection_tsupport_image_iff I D ψ).1 hsupp
      have hnonneg₀ : ∀ z, 0 ≤ ψ₀ z := by
        intro z
        exact hnonneg (z.1, GKEK.momentumReflection z.2)
      have he := hineq ψ₀ hψ₀ hsupp₀ hnonneg₀
      rw [timeMomentumReflection_gibbsWeightedParabolicPairing hd I D hD U γ ε
        hγ hε w ψ hψ, timeMomentumReflectionSignedRadon_pairing I D σ ψ]
      exact he
  · rintro ⟨_, hloc, hineq⟩
    refine ⟨hI.prod hD,
      (timeMomentumReflection_locallyIntegrableOn_iff I D hI hD w).1 hloc, ?_⟩
    intro ψ hψ hsupp hnonneg
    let φ : ℝ × Phase d → ℝ := fun z => ψ (z.1, GKEK.momentumReflection z.2)
    have hφ := timeMomentumReflection_test ψ hψ
    have hφsupp := (timeMomentumReflection_tsupport_image_iff I D φ).2 (by
      simpa only [φ, momentumReflection_involutive] using hsupp)
    have hφnonneg : ∀ z, 0 ≤ φ z := by
      intro z
      exact hnonneg (z.1, GKEK.momentumReflection z.2)
    have he := hineq φ hφ hφsupp hφnonneg
    have hpair := timeMomentumReflection_gibbsWeightedParabolicPairing
      hd I D hD U γ ε hγ hε w φ hφ
    have hsource := timeMomentumReflectionSignedRadon_pairing I D σ φ
    rw [hpair, hsource] at he
    simpa only [φ, momentumReflection_involutive] using he

private theorem momentumReflection_ordinaryPhasePairing {d : ℕ}
    (D : Set (Phase d)) (U : Pos d → ℝ) (γ ε : ℝ)
    (w φ : Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    GKEK.OrdinaryPhaseTestPairing .adjoint
        (GKEK.momentumReflection '' D) U γ ε
        (fun x => w (GKEK.momentumReflection x)) φ =
      GKEK.OrdinaryPhaseTestPairing .forward D U γ ε w
        (fun x => φ (GKEK.momentumReflection x)) := by
  let μD := volume.restrict D
  let μRD := volume.restrict (GKEK.momentumReflection '' D)
  have hpres : MeasurePreserving GKEK.momentumReflection μD μRD :=
    (momentumReflection_volume_preserving d).restrict_image_emb
      (momentumReflectionMeasurableEquiv d).measurableEmbedding D
  have hEmb := (momentumReflectionMeasurableEquiv d).measurableEmbedding
  unfold GKEK.OrdinaryPhaseTestPairing
  change
    (∫ y, w (GKEK.momentumReflection y) *
      (-GKEK.spatialLebesgueAdjointOfAdjOp U γ ε φ y) ∂μRD) =
    ∫ x, w x *
      (-GKEK.spatialLebesgueAdjoint U γ ε
        (fun z => φ (GKEK.momentumReflection z)) x) ∂μD
  rw [← hpres.integral_comp hEmb
    (fun y => w (GKEK.momentumReflection y) *
      (-GKEK.spatialLebesgueAdjointOfAdjOp U γ ε φ y))]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [momentumReflection_involutive]
  rw [← momentumReflection_spatialLebesgueAdjoint_conj U γ ε φ
    (hφ.1.of_le (by norm_num)) x]


private theorem momentumReflection_volumeRestrictPreserving {d : ℕ}
    (D : Set (Phase d)) :
    MeasurePreserving GKEK.momentumReflection (volume.restrict D)
      (volume.restrict (GKEK.momentumReflection '' D)) :=
  (momentumReflection_volume_preserving d).restrict_image_emb
    (momentumReflectionMeasurableEquiv d).measurableEmbedding D

private theorem momentumReflection_volumeRestrictPreserving_symm {d : ℕ}
    (D : Set (Phase d)) :
    MeasurePreserving GKEK.momentumReflection
      (volume.restrict (GKEK.momentumReflection '' D)) (volume.restrict D) :=
  measurePreserving_involutive_symm GKEK.momentumReflection
    (momentumReflectionMeasurableEquiv d).measurable
    (momentumReflection_involutive d) (momentumReflection_volumeRestrictPreserving D)

private theorem momentumReflection_gibbsRestrictPreserving {d : ℕ}
    (D : Set (Phase d)) (hD : IsOpen D) (U : Pos d → ℝ) (ε : ℝ) :
    MeasurePreserving GKEK.momentumReflection
      ((GKEK.gibbs U ε).restrict D)
      ((GKEK.gibbs U ε).restrict (GKEK.momentumReflection '' D)) :=
  ⟨(momentumReflectionMeasurableEquiv d).measurable,
    momentumReflection_gibbs_restrict_map D hD U ε⟩

private theorem momentumReflection_gibbsRestrictPreserving_symm {d : ℕ}
    (D : Set (Phase d)) (hD : IsOpen D) (U : Pos d → ℝ) (ε : ℝ) :
    MeasurePreserving GKEK.momentumReflection
      ((GKEK.gibbs U ε).restrict (GKEK.momentumReflection '' D))
      ((GKEK.gibbs U ε).restrict D) :=
  measurePreserving_involutive_symm GKEK.momentumReflection
    (momentumReflectionMeasurableEquiv d).measurable
    (momentumReflection_involutive d)
    (momentumReflection_gibbsRestrictPreserving D hD U ε)

private theorem measurePreserving_ae_comp_iff {α : Type*} [MeasurableSpace α]
    {f : α → α} {μ : Measure α} (hEmb : MeasurableEmbedding f)
    (hpres : MeasurePreserving f μ μ) (P : α → Prop) :
    (∀ᵐ x ∂μ, P (f x)) ↔ ∀ᵐ x ∂μ, P x := by
  have h := hEmb.ae_map_iff (μ := μ) (p := P)
  simpa only [hpres.map_eq] using h.symm

private theorem measurePreserving_aeEq_comp_iff {α β : Type*} [MeasurableSpace α]
    [NormedAddCommGroup β] {f : α → α} {μ : Measure α}
    (hEmb : MeasurableEmbedding f) (hpres : MeasurePreserving f μ μ)
    (g₁ g₂ : α → β) :
    (fun x => g₁ (f x)) =ᵐ[μ] (fun x => g₂ (f x)) ↔ g₁ =ᵐ[μ] g₂ := by
  change (∀ᵐ x ∂μ, g₁ (f x) = g₂ (f x)) ↔ ∀ᵐ x ∂μ, g₁ x = g₂ x
  exact measurePreserving_ae_comp_iff hEmb hpres (fun x => g₁ x = g₂ x)

private theorem momentumReflection_memLp_comp_iff {d : ℕ}
    {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (μ : Measure (Phase d)) (hpres : MeasurePreserving GKEK.momentumReflection μ μ)
    (f : Phase d → β) (p : ℝ≥0∞) :
    MemLp (fun x => f (GKEK.momentumReflection x)) p μ ↔ MemLp f p μ := by
  constructor
  · intro h
    have hcomp := h.comp_measurePreserving hpres
    have hfun : (fun x => f (GKEK.momentumReflection x)) ∘
        GKEK.momentumReflection = f := by
      funext x
      simp only [Function.comp_apply, momentumReflection_involutive]
    simpa only [hfun] using hcomp
  · intro h
    have hcomp := h.comp_measurePreserving hpres
    simpa only [Function.comp_def] using hcomp

private theorem momentumReflection_gibbsPreserving {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hU : Measurable U) :
    MeasurePreserving GKEK.momentumReflection (GKEK.gibbs U ε) (GKEK.gibbs U ε) :=
  ⟨(momentumReflectionMeasurableEquiv d).measurable,
    momentumReflection_gibbs_map d U ε hU⟩

private theorem momentumReflection_gibbs_memLp_comp_iff {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hU : Measurable U)
    (f : Phase d → ℝ) (p : ℝ≥0∞) :
    MemLp (fun x => f (GKEK.momentumReflection x)) p (GKEK.gibbs U ε) ↔
      MemLp f p (GKEK.gibbs U ε) :=
  momentumReflection_memLp_comp_iff (GKEK.gibbs U ε)
    (momentumReflection_gibbsPreserving U ε hU) f p

private theorem timeMomentumReflection_finiteStripTest {d : ℕ}
    (T : ℝ) (ψ : ℝ × Phase d → ℝ)
    (hψ : GKEK.IsFiniteStripCauchyTest T ψ) :
    GKEK.IsFiniteStripCauchyTest T
      (fun z => ψ (z.1, GKEK.momentumReflection z.2)) := by
  refine ⟨timeMomentumReflection_test ψ hψ.1, ?_⟩
  rw [timeMomentumReflection_tsupport_comp]
  apply Set.disjoint_left.mpr
  intro z hz hT
  have hsupport : timeMomentumReflectionHomeomorph d z ∈ tsupport ψ := hz
  have hterminal : timeMomentumReflectionHomeomorph d z ∈
      ({T} ×ˢ (Set.univ : Set (Phase d))) := by
    rcases hT with ⟨ht, _⟩
    exact ⟨by simpa only [timeMomentumReflectionHomeomorph_apply] using ht, trivial⟩
  exact (Set.disjoint_left.mp hψ.2) hsupport hterminal

private theorem timeMomentumReflection_cauchyWeak_forwardToAdjoint {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hU : Measurable U)
    (T : ℝ) (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ)
    (κ : Phase d → ℝ) (u : ℝ → Phase d → ℝ) :
    GKEK.KineticCauchyWeakForm .forward U γ ε T
        (fun x => f (GKEK.momentumReflection x))
        (fun z => g (z.1, GKEK.momentumReflection z.2))
        (fun x => κ (GKEK.momentumReflection x))
        (fun t x => u t (GKEK.momentumReflection x)) →
      GKEK.KineticCauchyWeakForm .adjoint U γ ε T f g κ u := by
  intro h ψ hψ
  let φ : ℝ × Phase d → ℝ :=
    fun z => ψ (z.1, GKEK.momentumReflection z.2)
  have hφ := timeMomentumReflection_finiteStripTest T ψ hψ
  have he := h φ hφ
  have hpres := momentumReflection_gibbsPreserving U ε hU
  have hEmb := (momentumReflectionMeasurableEquiv d).measurableEmbedding
  have hLeft (t : ℝ) :
      (∫ x, u t (GKEK.momentumReflection x) *
        (-GKEK.dT φ (t,x) - GKEK.adjOp U γ ε φ (t,x)
          + κ (GKEK.momentumReflection x) * φ (t,x)) ∂GKEK.gibbs U ε) =
      ∫ x, u t x *
        (-GKEK.dT ψ (t,x) - GKEK.generator U γ ε ψ (t,x)
          + κ x * ψ (t,x)) ∂GKEK.gibbs U ε := by
    calc
      _ = ∫ x, (fun y => u t y *
            (-GKEK.dT ψ (t,y) - GKEK.generator U γ ε ψ (t,y)
              + κ y * ψ (t,y))) (GKEK.momentumReflection x)
          ∂GKEK.gibbs U ε := by
            apply integral_congr_ae
            filter_upwards [] with x
            rw [timeMomentumReflection_dT_comp,
              ← timeMomentumReflection_testOperator_conj hd U γ ε hγ hε ψ hψ.1 t x]
      _ = ∫ x, u t x *
          (-GKEK.dT ψ (t,x) - GKEK.generator U γ ε ψ (t,x)
            + κ x * ψ (t,x)) ∂GKEK.gibbs U ε :=
              hpres.integral_comp hEmb
                (fun y => u t y * (-GKEK.dT ψ (t,y) - GKEK.generator U γ ε ψ (t,y)
                  + κ y * ψ (t,y)))
  have hSource (t : ℝ) :
      (∫ x, g (t, GKEK.momentumReflection x) * φ (t,x) ∂GKEK.gibbs U ε) =
      ∫ x, g (t,x) * ψ (t,x) ∂GKEK.gibbs U ε := by
    simpa only [φ] using hpres.integral_comp hEmb
      (fun y => g (t,y) * ψ (t,y))
  have hInitial :
      (∫ x, f (GKEK.momentumReflection x) * φ (0,x) ∂GKEK.gibbs U ε) =
      ∫ x, f x * ψ (0,x) ∂GKEK.gibbs U ε := by
    simpa only [φ] using hpres.integral_comp hEmb
      (fun y => f y * ψ (0,y))
  change
    (∫ t in Ioo 0 T, ∫ x,
      u t (GKEK.momentumReflection x) *
        (-GKEK.dT φ (t,x) - GKEK.adjOp U γ ε φ (t,x)
          + κ (GKEK.momentumReflection x) * φ (t,x))
        ∂GKEK.gibbs U ε ∂volume) =
    (∫ t in Ioo 0 T, ∫ x,
      g (t, GKEK.momentumReflection x) * φ (t,x)
        ∂GKEK.gibbs U ε ∂volume)
      + ∫ x, f (GKEK.momentumReflection x) * φ (0,x) ∂GKEK.gibbs U ε
    at he
  change
    (∫ t in Ioo 0 T, ∫ x,
      u t x * (-GKEK.dT ψ (t,x) - GKEK.generator U γ ε ψ (t,x)
        + κ x * ψ (t,x)) ∂GKEK.gibbs U ε ∂volume) =
    (∫ t in Ioo 0 T, ∫ x, g (t,x) * ψ (t,x)
      ∂GKEK.gibbs U ε ∂volume)
      + ∫ x, f x * ψ (0,x) ∂GKEK.gibbs U ε
  calc
    _ = ∫ t in Ioo 0 T, ∫ x,
        u t (GKEK.momentumReflection x) *
          (-GKEK.dT φ (t,x) - GKEK.adjOp U γ ε φ (t,x)
            + κ (GKEK.momentumReflection x) * φ (t,x))
          ∂GKEK.gibbs U ε ∂volume := by
            apply integral_congr_ae
            filter_upwards [] with t
            exact (hLeft t).symm
    _ = _ := he
    _ = (∫ t in Ioo 0 T, ∫ x, g (t,x) * ψ (t,x)
          ∂GKEK.gibbs U ε ∂volume)
        + ∫ x, f x * ψ (0,x) ∂GKEK.gibbs U ε := by
            congr 1
            · apply integral_congr_ae
              filter_upwards [] with t
              exact hSource t

private theorem timeMomentumReflection_cauchyWeak_adjointToForward {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hU : Measurable U)
    (T : ℝ) (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ)
    (κ : Phase d → ℝ) (u : ℝ → Phase d → ℝ) :
    GKEK.KineticCauchyWeakForm .adjoint U γ ε T f g κ u →
      GKEK.KineticCauchyWeakForm .forward U γ ε T
        (fun x => f (GKEK.momentumReflection x))
        (fun z => g (z.1, GKEK.momentumReflection z.2))
        (fun x => κ (GKEK.momentumReflection x))
        (fun t x => u t (GKEK.momentumReflection x)) := by
  intro h ψ hψ
  let φ : ℝ × Phase d → ℝ :=
    fun z => ψ (z.1, GKEK.momentumReflection z.2)
  have hφ := timeMomentumReflection_finiteStripTest T ψ hψ
  have he := h φ hφ
  have hpres := momentumReflection_gibbsPreserving U ε hU
  have hEmb := (momentumReflectionMeasurableEquiv d).measurableEmbedding
  have hSource (t : ℝ) :
      (∫ x, g (t, GKEK.momentumReflection x) * ψ (t,x)
        ∂GKEK.gibbs U ε) =
      ∫ x, g (t,x) * φ (t,x) ∂GKEK.gibbs U ε := by
    simpa [φ, momentumReflection_involutive] using hpres.integral_comp hEmb
      (fun y => g (t,y) * φ (t,y))
  have hInitial :
      (∫ x, f (GKEK.momentumReflection x) * ψ (0,x)
        ∂GKEK.gibbs U ε) =
      ∫ x, f x * φ (0,x) ∂GKEK.gibbs U ε := by
    simpa [φ, momentumReflection_involutive] using hpres.integral_comp hEmb
      (fun y => f y * φ (0,y))
  have hLeft (t : ℝ) :
      (∫ x, u t (GKEK.momentumReflection x) *
        (-GKEK.dT ψ (t,x) - GKEK.adjOp U γ ε ψ (t,x)
          + κ (GKEK.momentumReflection x) * ψ (t,x)) ∂GKEK.gibbs U ε) =
      ∫ x, u t x *
        (-GKEK.dT φ (t,x) - GKEK.generator U γ ε φ (t,x)
          + κ x * φ (t,x)) ∂GKEK.gibbs U ε := by
    let F : Phase d → ℝ := fun y => u t y *
      (-GKEK.dT φ (t,y) - GKEK.generator U γ ε φ (t,y) + κ y * φ (t,y))
    calc
      _ = ∫ x, F (GKEK.momentumReflection x) ∂GKEK.gibbs U ε := by
            apply integral_congr_ae
            filter_upwards [] with x
            have hdt : GKEK.dT φ (t, GKEK.momentumReflection x) =
                GKEK.dT ψ (t,x) := by
              rw [← timeMomentumReflection_dT_comp φ t x]
              congr 1
              funext z
              simp [φ, momentumReflection_involutive]
            have hop : GKEK.generator U γ ε φ (t, GKEK.momentumReflection x) =
                GKEK.adjOp U γ ε ψ (t,x) := by
              simpa [φ, momentumReflection_involutive] using
                (timeMomentumReflection_testOperator_conj hd U γ ε hγ hε
                  φ hφ.1 t x)
            dsimp [F]
            rw [hdt, hop]
            simp only [φ, momentumReflection_involutive]
      _ = ∫ x, F x ∂GKEK.gibbs U ε :=
            hpres.integral_comp hEmb F
  change
    (∫ t in Ioo 0 T, ∫ x,
      u t (GKEK.momentumReflection x) *
        (-GKEK.dT ψ (t,x) - GKEK.adjOp U γ ε ψ (t,x)
          + κ (GKEK.momentumReflection x) * ψ (t,x))
        ∂GKEK.gibbs U ε ∂volume) =
    (∫ t in Ioo 0 T, ∫ x,
      g (t, GKEK.momentumReflection x) * ψ (t,x)
        ∂GKEK.gibbs U ε ∂volume)
      + ∫ x, f (GKEK.momentumReflection x) * ψ (0,x) ∂GKEK.gibbs U ε
  calc
    _ = ∫ t in Ioo 0 T, ∫ x,
        u t x * (-GKEK.dT φ (t,x) - GKEK.generator U γ ε φ (t,x)
          + κ x * φ (t,x))
          ∂GKEK.gibbs U ε ∂volume := by
            apply integral_congr_ae
            filter_upwards [] with t
            exact hLeft t
    _ = _ := he
    _ = (∫ t in Ioo 0 T, ∫ x,
          g (t, GKEK.momentumReflection x) * ψ (t,x)
          ∂GKEK.gibbs U ε ∂volume)
        + ∫ x, f (GKEK.momentumReflection x) * ψ (0,x)
          ∂GKEK.gibbs U ε := by
            congr 1
            · apply integral_congr_ae
              filter_upwards [] with t
              exact (hSource t).symm
            · exact hInitial.symm
    _ = _ := rfl

private theorem momentumReflection_locallyMemLpOn_comp_iff {d : ℕ}
    {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (D : Set (Phase d)) (f : Phase d → β) :
    GKEK.LocallyMemLpOn volume (GKEK.momentumReflection '' D)
        (fun x => f (GKEK.momentumReflection x)) ↔
      GKEK.LocallyMemLpOn volume D f := by
  unfold GKEK.LocallyMemLpOn
  constructor
  · intro h K hK hKD
    let KR := GKEK.momentumReflection '' K
    have hKR : IsCompact KR := (momentumReflectionHomeomorph d).isCompact_image.mpr hK
    have hKRD : KR ⊆ GKEK.momentumReflection '' D := Set.image_mono hKD
    have hmem := h KR hKR hKRD
    have hcomp := hmem.comp_measurePreserving
      (momentumReflection_volumeRestrictPreserving K)
    have hfun : (fun x => f (GKEK.momentumReflection x)) ∘
        GKEK.momentumReflection = f := by
      funext x
      simp only [Function.comp_apply, momentumReflection_involutive]
    simpa only [hfun] using hcomp
  · intro h K hK hKD
    let KPre := GKEK.momentumReflection '' K
    have hKPre : IsCompact KPre := (momentumReflectionHomeomorph d).isCompact_image.mpr hK
    have hKPreD : KPre ⊆ D := by
      rintro x ⟨y, hy, rfl⟩
      rcases hKD hy with ⟨z, hz, hyz⟩
      have : GKEK.momentumReflection y = z := by
        rw [← hyz, momentumReflection_involutive]
      exact this ▸ hz
    have hmem := h KPre hKPre hKPreD
    have hcomp := hmem.comp_measurePreserving
      (momentumReflection_volumeRestrictPreserving K)
    simpa only [Function.comp_def] using hcomp

private theorem momentumReflection_volume_sourcePairing {d : ℕ}
    (D : Set (Phase d)) (r φ : Phase d → ℝ) :
    (∫ x in GKEK.momentumReflection '' D,
      r (GKEK.momentumReflection x) * φ x ∂volume) =
    ∫ x in D, r x * φ (GKEK.momentumReflection x) ∂volume := by
  let μD := volume.restrict D
  let μRD := volume.restrict (GKEK.momentumReflection '' D)
  have hpres : MeasurePreserving GKEK.momentumReflection μD μRD :=
    (momentumReflection_volume_preserving d).restrict_image_emb
      (momentumReflectionMeasurableEquiv d).measurableEmbedding D
  have hEmb := (momentumReflectionMeasurableEquiv d).measurableEmbedding
  change (∫ x, r (GKEK.momentumReflection x) * φ x ∂μRD) =
    ∫ x, r x * φ (GKEK.momentumReflection x) ∂μD
  rw [← hpres.integral_comp hEmb
    (fun y => r (GKEK.momentumReflection y) * φ y)]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [momentumReflection_involutive]

private theorem momentumReflection_gibbsWeightedPhasePairing {d : ℕ}
    (hd : 1 ≤ d) (D : Set (Phase d)) (hD : IsOpen D)
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (w φ : Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    GKEK.GibbsWeightedPhaseTestPairing .adjoint
        (GKEK.momentumReflection '' D) U γ ε (fun x => w (GKEK.momentumReflection x)) φ =
      GKEK.GibbsWeightedPhaseTestPairing .forward D U γ ε w
        (fun x => φ (GKEK.momentumReflection x)) := by
  let μD := (GKEK.gibbs U ε).restrict D
  let μRD := (GKEK.gibbs U ε).restrict (GKEK.momentumReflection '' D)
  have hpres : MeasurePreserving GKEK.momentumReflection μD μRD :=
    ⟨(momentumReflectionMeasurableEquiv d).measurable,
      momentumReflection_gibbs_restrict_map D hD U ε⟩
  have hEmb := (momentumReflectionMeasurableEquiv d).measurableEmbedding
  unfold GKEK.GibbsWeightedPhaseTestPairing
  change
    (∫ y, w (GKEK.momentumReflection y) *
      (-GKEK.generator U γ ε (fun z => φ z.2) (0, y)) ∂μRD) =
    ∫ x, w x *
      (-GKEK.adjOp U γ ε (fun z => φ (GKEK.momentumReflection z.2)) (0, x)) ∂μD
  rw [← hpres.integral_comp hEmb
    (fun y => w (GKEK.momentumReflection y) *
      (-GKEK.generator U γ ε (fun z => φ z.2) (0, y)))]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [momentumReflection_involutive]
  rw [← momentumReflection_testOperator_conj hd U γ ε hγ hε φ hφ x]

private theorem momentumReflectionDomainHomeomorph_apply {d : ℕ}
    (D : Set (Phase d)) (x : {x // x ∈ D}) :
    (momentumReflectionDomainHomeomorph d D x : Phase d) = GKEK.momentumReflection x := by
  change momentumReflectionLinIso d x = GKEK.momentumReflection x
  exact momentumReflectionLinIso_apply x.1

private noncomputable def momentumReflectionSignedRadon {d : ℕ} (D : Set (Phase d))
    (σ : GKEK.SignedRadonMeasureOn D) :
    GKEK.SignedRadonMeasureOn (GKEK.momentumReflection '' D) := by
  let e := momentumReflectionDomainHomeomorph d D
  refine ⟨σ.positive.map e, σ.negative.map e, ?_, ?_, ?_⟩
  · exact σ.positive_regular.map e
  · exact σ.negative_regular.map e
  · rcases σ.mutuallySingular with ⟨s, hs, hpos, hneg⟩
    refine ⟨e '' s, e.measurableEmbedding.measurableSet_image.2 hs, ?_, ?_⟩
    · rw [Measure.map_apply e.measurable (e.measurableEmbedding.measurableSet_image.2 hs)]
      rw [Set.preimage_image_eq _ e.injective]
      exact hpos
    · rw [Measure.map_apply e.measurable
        (e.measurableEmbedding.measurableSet_image.2 hs).compl]
      have hpre : e ⁻¹' (e '' s)ᶜ = sᶜ := by
        ext x
        simp [e.injective]
      rw [hpre]
      exact hneg

private theorem momentumReflectionSignedRadon_pairing {d : ℕ} (D : Set (Phase d))
    (σ : GKEK.SignedRadonMeasureOn D) (φ : Phase d → ℝ) :
    GKEK.signedRadonPairing (momentumReflectionSignedRadon D σ) φ =
      GKEK.signedRadonPairing σ (fun x => φ (GKEK.momentumReflection x)) := by
  let e := momentumReflectionDomainHomeomorph d D
  change
    (∫ y : {x // x ∈ GKEK.momentumReflection '' D}, φ y.1 ∂Measure.map e σ.positive) -
      (∫ y : {x // x ∈ GKEK.momentumReflection '' D}, φ y.1 ∂Measure.map e σ.negative) = _
  rw [e.measurableEmbedding.integral_map, e.measurableEmbedding.integral_map]
  simp only [signedRadonPairing, e, momentumReflectionDomainHomeomorph_apply]


/-- Push a locally finite signed Radon source forward under momentum reflection, with the
corresponding compact-test pairing identity (the transfer step in the proof of equation
(ca:eq:kinetic-adjoint)). -/
theorem kineticAdjointTransfer_signedRadon {d : ℕ} (D : Set (Phase d))
    (σ : GKEK.SignedRadonMeasureOn D) :
    ∃ σR : GKEK.SignedRadonMeasureOn (GKEK.momentumReflection '' D),
      ∀ φ,
        GKEK.signedRadonPairing σR φ =
          GKEK.signedRadonPairing σ (fun x => φ (GKEK.momentumReflection x)) := by
  refine ⟨momentumReflectionSignedRadon D σ, ?_⟩
  intro φ
  exact momentumReflectionSignedRadon_pairing D σ φ

private theorem momentumReflection_stationary_weightedEquation {d : ℕ}
    (hd : 1 ≤ d) (D : Set (Phase d)) (hD : IsOpen D)
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (σ : GKEK.SignedRadonMeasureOn D) :
    ∀ w : Phase d → ℝ,
      GKEK.GibbsWeightedDistributionEquationOn .forward D U γ ε w σ ↔
        GKEK.GibbsWeightedDistributionEquationOn .adjoint
          (GKEK.momentumReflection '' D) U γ ε
          (fun x => w (GKEK.momentumReflection x))
          (momentumReflectionSignedRadon D σ) := by
  intro w
  constructor
  · rintro ⟨_, hloc, heq⟩
    refine ⟨?_, (momentumReflection_locallyIntegrableOn_iff D hD w).2 hloc, ?_⟩
    · rw [← momentumReflection_image_eq D]
      exact (momentumReflectionHomeomorph d).isOpenMap D hD
    · intro φ hφ hsupp
      have hψtest := momentumReflection_isPhaseTest φ hφ
      have hψsupp := (momentumReflection_tsupport_image_iff D φ).1 hsupp
      have he := heq (fun x => φ (GKEK.momentumReflection x)) hψtest hψsupp
      calc
        GKEK.GibbsWeightedPhaseTestPairing .adjoint
            (GKEK.momentumReflection '' D) U γ ε
            (fun x => w (GKEK.momentumReflection x)) φ =
          GKEK.GibbsWeightedPhaseTestPairing .forward D U γ ε w
            (fun x => φ (GKEK.momentumReflection x)) :=
              momentumReflection_gibbsWeightedPhasePairing hd D hD U γ ε hγ hε w φ hφ
        _ = GKEK.signedRadonPairing σ
            (fun x => φ (GKEK.momentumReflection x)) := he
        _ = GKEK.signedRadonPairing (momentumReflectionSignedRadon D σ) φ :=
              (momentumReflectionSignedRadon_pairing D σ φ).symm
  · rintro ⟨_, hloc, heq⟩
    refine ⟨hD, (momentumReflection_locallyIntegrableOn_iff D hD w).1 hloc, ?_⟩
    intro ψ hψ hsupp
    let φ := fun x => ψ (GKEK.momentumReflection x)
    have hφtest := momentumReflection_isPhaseTest ψ hψ
    have hφsupp := (momentumReflection_tsupport_image_iff D φ).2 (by
      simpa only [φ, momentumReflection_involutive] using hsupp)
    have he := heq φ hφtest hφsupp
    have hpair := momentumReflection_gibbsWeightedPhasePairing
      hd D hD U γ ε hγ hε w φ hφtest
    have hs := momentumReflectionSignedRadon_pairing D σ φ
    calc
      GKEK.GibbsWeightedPhaseTestPairing .forward D U γ ε w ψ =
          GKEK.GibbsWeightedPhaseTestPairing .forward D U γ ε w
            (fun x => φ (GKEK.momentumReflection x)) := by
              congr 1
              funext x
              simp [φ, momentumReflection_involutive]
      _ = GKEK.GibbsWeightedPhaseTestPairing .adjoint
          (GKEK.momentumReflection '' D) U γ ε
          (fun x => w (GKEK.momentumReflection x)) φ := hpair.symm
      _ = GKEK.signedRadonPairing (momentumReflectionSignedRadon D σ) φ := he
      _ = GKEK.signedRadonPairing σ ψ := by
            rw [momentumReflectionSignedRadon_pairing]
            congr 1
            funext x
            simp [φ, momentumReflection_involutive]

private theorem momentumReflection_stationary_weightedInequality {d : ℕ}
    (hd : 1 ≤ d) (D : Set (Phase d)) (hD : IsOpen D)
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (σ : GKEK.SignedRadonMeasureOn D) :
    ∀ kind : GKEK.DistributionInequalityKind, ∀ w : Phase d → ℝ,
      GKEK.GibbsWeightedDistributionInequalityOn kind .forward D U γ ε w σ ↔
        GKEK.GibbsWeightedDistributionInequalityOn kind .adjoint
          (GKEK.momentumReflection '' D) U γ ε
          (fun x => w (GKEK.momentumReflection x))
          (momentumReflectionSignedRadon D σ) := by
  intro kind w
  constructor
  · rintro ⟨_, hloc, hineq⟩
    refine ⟨?_, (momentumReflection_locallyIntegrableOn_iff D hD w).2 hloc, ?_⟩
    · rw [← momentumReflection_image_eq D]
      exact (momentumReflectionHomeomorph d).isOpenMap D hD
    · intro φ hφ hsupp hnonneg
      have hψtest := momentumReflection_isPhaseTest φ hφ
      have hψsupp := (momentumReflection_tsupport_image_iff D φ).1 hsupp
      have hψnonneg : ∀ x, 0 ≤ φ (GKEK.momentumReflection x) := by
        intro x
        exact hnonneg (GKEK.momentumReflection x)
      have he := hineq (fun x => φ (GKEK.momentumReflection x)) hψtest hψsupp hψnonneg
      rw [momentumReflection_gibbsWeightedPhasePairing hd D hD U γ ε hγ hε w φ hφ,
        momentumReflectionSignedRadon_pairing D σ φ]
      exact he
  · rintro ⟨_, hloc, hineq⟩
    refine ⟨hD, (momentumReflection_locallyIntegrableOn_iff D hD w).1 hloc, ?_⟩
    intro ψ hψ hsupp hnonneg
    let φ := fun x => ψ (GKEK.momentumReflection x)
    have hφtest := momentumReflection_isPhaseTest ψ hψ
    have hφsupp := (momentumReflection_tsupport_image_iff D φ).2 (by
      simpa only [φ, momentumReflection_involutive] using hsupp)
    have hφnonneg : ∀ x, 0 ≤ φ x := by
      intro x
      exact hnonneg (GKEK.momentumReflection x)
    have he := hineq φ hφtest hφsupp hφnonneg
    have hpair := momentumReflection_gibbsWeightedPhasePairing
      hd D hD U γ ε hγ hε w φ hφtest
    have hs := momentumReflectionSignedRadon_pairing D σ φ
    rw [hpair, hs] at he
    simpa only [φ, momentumReflection_involutive] using he

private theorem momentumReflection_stationary_ordinaryWeakEquation {d : ℕ}
    (D : Set (Phase d)) (hD : IsOpen D) (U : Pos d → ℝ) (γ ε : ℝ)
    (w r : Phase d → ℝ) :
    GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε w r ↔
      GKEK.WeakNegativeGeneratorEquationOn .adjoint
        (GKEK.momentumReflection '' D) U γ ε
        (fun x => w (GKEK.momentumReflection x))
        (fun x => r (GKEK.momentumReflection x)) := by
  constructor
  · rintro ⟨_, hw, hr, heq⟩
    refine ⟨?_, (momentumReflection_locallyIntegrableOn_iff D hD w).2 hw,
      (momentumReflection_locallyIntegrableOn_iff D hD r).2 hr, ?_⟩
    · rw [← momentumReflection_image_eq D]
      exact (momentumReflectionHomeomorph d).isOpenMap D hD
    · intro φ hφ hsupp
      let ψ := fun x => φ (GKEK.momentumReflection x)
      have hψtest := momentumReflection_isPhaseTest φ hφ
      have hψsupp := (momentumReflection_tsupport_image_iff D φ).1 hsupp
      have he := heq ψ hψtest hψsupp
      calc
        GKEK.OrdinaryPhaseTestPairing .adjoint
            (GKEK.momentumReflection '' D) U γ ε
            (fun x => w (GKEK.momentumReflection x)) φ =
          GKEK.OrdinaryPhaseTestPairing .forward D U γ ε w ψ :=
            momentumReflection_ordinaryPhasePairing D U γ ε w φ hφ
        _ = ∫ x in D, r x * ψ x ∂volume := he
        _ = ∫ x in GKEK.momentumReflection '' D,
              r (GKEK.momentumReflection x) * φ x ∂volume := by
            simpa only [ψ] using
              (momentumReflection_volume_sourcePairing D r φ).symm
  · rintro ⟨_, hw, hr, heq⟩
    refine ⟨hD, (momentumReflection_locallyIntegrableOn_iff D hD w).1 hw,
      (momentumReflection_locallyIntegrableOn_iff D hD r).1 hr, ?_⟩
    intro ψ hψ hsupp
    let φ := fun x => ψ (GKEK.momentumReflection x)
    have hφtest := momentumReflection_isPhaseTest ψ hψ
    have hφsupp := (momentumReflection_tsupport_image_iff D φ).2 (by
      simpa only [φ, momentumReflection_involutive] using hsupp)
    have he := heq φ hφtest hφsupp
    calc
      GKEK.OrdinaryPhaseTestPairing .forward D U γ ε w ψ =
          GKEK.OrdinaryPhaseTestPairing .adjoint
            (GKEK.momentumReflection '' D) U γ ε
            (fun x => w (GKEK.momentumReflection x)) φ := by
              symm
              simpa only [φ, momentumReflection_involutive] using
                momentumReflection_ordinaryPhasePairing D U γ ε w φ hφtest
      _ = ∫ x in GKEK.momentumReflection '' D,
            r (GKEK.momentumReflection x) * φ x ∂volume := he
      _ = ∫ x in D, r x * ψ x ∂volume := by
          rw [momentumReflection_volume_sourcePairing]
          congr 1
          funext x
          simp only [φ, momentumReflection_involutive]

private theorem momentumReflection_weakMomentumGradient {d : ℕ}
    (D : Set (Phase d)) (hD : IsOpen D)
    (U : Pos d → ℝ) (ε : ℝ) (w : Phase d → ℝ) (G : Phase d → Pos d)
    (hG : GKEK.HasWeakMomentumGradientOn D w G)
    (hGmem : MemLp G 2 ((GKEK.gibbs U ε).restrict D)) :
    ∃ H : Phase d → Pos d,
      GKEK.HasWeakMomentumGradientOn (GKEK.momentumReflection '' D)
        (fun x => w (GKEK.momentumReflection x)) H ∧
      (∀ x, H x = -G (GKEK.momentumReflection x)) ∧
      MemLp H 2 ((GKEK.gibbs U ε).restrict (GKEK.momentumReflection '' D)) ∧
      ∫ x in GKEK.momentumReflection '' D, ‖H x‖^2 ∂GKEK.gibbs U ε =
        ∫ x in D, ‖G x‖^2 ∂GKEK.gibbs U ε := by
  rcases hG with ⟨_, hAES, hwLoc, hGLoc, hIBP⟩
  let H : Phase d → Pos d := fun x => -G (GKEK.momentumReflection x)
  have hRDopen : IsOpen (GKEK.momentumReflection '' D) := by
    rw [← momentumReflection_image_eq D]
    exact (momentumReflectionHomeomorph d).isOpenMap D hD
  have hpresVolInv := momentumReflection_volumeRestrictPreserving_symm D
  have hAEScomp : AEStronglyMeasurable
      (fun x => G (GKEK.momentumReflection x))
      (volume.restrict (GKEK.momentumReflection '' D)) := by
    exact hAES.comp_measurePreserving hpresVolInv
  have hAESH : AEStronglyMeasurable H
      (volume.restrict (GKEK.momentumReflection '' D)) := by
    convert hAEScomp.neg using 1
  have hwLocR : GKEK.LocallyMemLpOn volume (GKEK.momentumReflection '' D)
      (fun x => w (GKEK.momentumReflection x)) :=
    (momentumReflection_locallyMemLpOn_comp_iff D w).2 hwLoc
  have hGLocR : GKEK.LocallyMemLpOn volume (GKEK.momentumReflection '' D)
      (fun x => G (GKEK.momentumReflection x)) :=
    (momentumReflection_locallyMemLpOn_comp_iff D G).2 hGLoc
  have hHLoc : GKEK.LocallyMemLpOn volume (GKEK.momentumReflection '' D) H := by
    unfold GKEK.LocallyMemLpOn at hGLocR ⊢
    intro K hK hKD
    convert (hGLocR K hK hKD).neg using 1
  have hGibbsInv := momentumReflection_gibbsRestrictPreserving_symm D hD U ε
  have hHmem : MemLp H 2
      ((GKEK.gibbs U ε).restrict (GKEK.momentumReflection '' D)) := by
    have hcomp := hGmem.comp_measurePreserving hGibbsInv
    convert hcomp.neg using 1
    funext x
    rfl
  have hEnergy := hGibbsInv.integral_comp
    (momentumReflectionMeasurableEquiv d).measurableEmbedding (fun x => ‖G x‖^2)
  refine ⟨H, ?_, ?_, hHmem, ?_⟩
  · refine ⟨hRDopen, hAESH, hwLocR, hHLoc, ?_⟩
    intro φ hφ hsupp i
    have hφR := momentumReflection_isPhaseTest φ hφ
    have hsuppR := (momentumReflection_tsupport_image_iff D φ).1 hsupp
    have he := hIBP (fun x => φ (GKEK.momentumReflection x)) hφR hsuppR i
    have hpartial : ∀ x,
        GKEK.phaseMomentumPartial φ i (GKEK.momentumReflection x) =
          -GKEK.phaseMomentumPartial
            (fun y => φ (GKEK.momentumReflection y)) i x := by
      intro x
      rw [momentumReflection_phaseMomentumPartial_comp]
      simp only [neg_neg]
    calc
      ∫ x in GKEK.momentumReflection '' D,
          w (GKEK.momentumReflection x) * GKEK.phaseMomentumPartial φ i x
          ∂volume =
        ∫ x in D, w x * GKEK.phaseMomentumPartial φ i
          (GKEK.momentumReflection x) ∂volume :=
            momentumReflection_volume_sourcePairing D w
              (fun x => GKEK.phaseMomentumPartial φ i x)
      _ = -∫ x in D,
          w x * GKEK.phaseMomentumPartial
            (fun y => φ (GKEK.momentumReflection y)) i x ∂volume := by
            rw [← integral_neg]
            apply integral_congr_ae
            filter_upwards [] with x
            rw [hpartial x]
            ring
      _ = ∫ x in D, G x i * φ (GKEK.momentumReflection x) ∂volume := by
            rw [he]
            ring
      _ = ∫ x in GKEK.momentumReflection '' D,
          G (GKEK.momentumReflection x) i * φ x ∂volume :=
            (momentumReflection_volume_sourcePairing D (fun x => G x i) φ).symm
      _ = -∫ x in GKEK.momentumReflection '' D, H x i * φ x ∂volume := by
            rw [← integral_neg]
            apply integral_congr_ae
            filter_upwards [] with x
            simp [H]
  · intro x
    rfl
  · simpa [H] using hEnergy

private theorem timeMomentumReflection_univImage {d : ℕ} :
    GKEK.momentumReflection '' (Set.univ : Set (Phase d)) = Set.univ := by
  ext x
  constructor
  · intro _
    trivial
  · intro _
    exact ⟨GKEK.momentumReflection x, trivial,
      momentumReflection_involutive d x⟩

private theorem timeMomentumReflection_stripImage {d : ℕ} (I : Set ℝ) :
    timeMomentumReflectionHomeomorph d ''
        (I ×ˢ (Set.univ : Set (Phase d))) =
      I ×ˢ (Set.univ : Set (Phase d)) := by
  rw [timeMomentumReflection_image_eq]
  rw [timeMomentumReflection_univImage]

private theorem timeMomentumReflection_memLpInvariant_iff {d : ℕ}
    {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (I : Set ℝ) (f : ℝ × Phase d → β) (p : ℝ≥0∞) :
    MemLp (fun z => f (timeMomentumReflectionHomeomorph d z)) p
        (volume.restrict (I ×ˢ (Set.univ : Set (Phase d)))) ↔
      MemLp f p (volume.restrict (I ×ˢ (Set.univ : Set (Phase d)))) := by
  have h := timeMomentumReflection_memLp_comp_iff
    (I ×ˢ (Set.univ : Set (Phase d))) f p
  simpa only [timeMomentumReflection_stripImage] using h

private theorem timeMomentumReflection_essentiallyBoundedStrip_iff {d : ℕ}
    (I : Set ℝ) (f : ℝ × Phase d → ℝ) :
    GKEK.EssentiallyBoundedOn volume
        (I ×ˢ (Set.univ : Set (Phase d)))
        (fun z => f (timeMomentumReflectionHomeomorph d z)) ↔
      GKEK.EssentiallyBoundedOn volume
        (I ×ˢ (Set.univ : Set (Phase d))) f := by
  exact timeMomentumReflection_memLpInvariant_iff I f ⊤

private theorem momentumReflection_boundedCauchyData_iff {d : ℕ}
    (T : ℝ) (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ)
    (κ : Phase d → ℝ) :
    GKEK.IsBoundedKineticCauchyData T
        (fun x => f (GKEK.momentumReflection x))
        (fun z => g (z.1, GKEK.momentumReflection z.2))
        (fun x => κ (GKEK.momentumReflection x)) ↔
      GKEK.IsBoundedKineticCauchyData T f g κ := by
  have hVol := momentumReflection_volume_preserving d
  have hEmb := (momentumReflectionMeasurableEquiv d).measurableEmbedding
  have hfiff : GKEK.EssentiallyBoundedOn volume Set.univ
        (fun x => f (GKEK.momentumReflection x)) ↔
      GKEK.EssentiallyBoundedOn volume Set.univ f := by
    unfold GKEK.EssentiallyBoundedOn
    simpa only [Measure.restrict_univ] using
      momentumReflection_memLp_comp_iff volume hVol f ⊤
  have hκiff : GKEK.EssentiallyBoundedOn volume Set.univ
        (fun x => κ (GKEK.momentumReflection x)) ↔
      GKEK.EssentiallyBoundedOn volume Set.univ κ := by
    unfold GKEK.EssentiallyBoundedOn
    simpa only [Measure.restrict_univ] using
      momentumReflection_memLp_comp_iff volume hVol κ ⊤
  have hStrip := timeMomentumReflection_essentiallyBoundedStrip_iff
    (Ioo 0 T) g
  unfold GKEK.IsBoundedKineticCauchyData
  constructor
  · rintro ⟨hf, hg, hκ, hnonneg⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hfiff.1 hf
    · have hg' : GKEK.EssentiallyBoundedOn volume
          (Ioo 0 T ×ˢ (Set.univ : Set (Phase d)))
          (fun z => g (timeMomentumReflectionHomeomorph d z)) := by
        simpa only [GKEK.EssentiallyBoundedOn, Function.uncurry,
          timeMomentumReflectionHomeomorph_apply] using hg
      exact hStrip.1 hg'
    · exact hκiff.1 hκ
    · exact (measurePreserving_ae_comp_iff hEmb hVol
        (fun x => 0 ≤ κ x)).1 hnonneg
  · rintro ⟨hf, hg, hκ, hnonneg⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hfiff.2 hf
    · have hg' := hStrip.2 hg
      simpa only [GKEK.EssentiallyBoundedOn, Function.uncurry,
        timeMomentumReflectionHomeomorph_apply] using hg'
    · exact hκiff.2 hκ
    · exact (measurePreserving_ae_comp_iff hEmb hVol
        (fun x => 0 ≤ κ x)).2 hnonneg

private theorem timeMomentumReflection_boundedSolution_iff {d : ℕ}
    (T : ℝ) (u : ℝ → Phase d → ℝ) :
    GKEK.EssentiallyBoundedOn volume
        (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))
        (Function.uncurry (fun t x => u t (GKEK.momentumReflection x))) ↔
      GKEK.EssentiallyBoundedOn volume
        (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) (Function.uncurry u) := by
  change GKEK.EssentiallyBoundedOn volume
      (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))
      (fun z => u z.1 (GKEK.momentumReflection z.2)) ↔ _
  exact timeMomentumReflection_essentiallyBoundedStrip_iff (Icc 0 T)
    (Function.uncurry u)

private theorem timeMomentumReflection_cauchyGraphSpace_map {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ)
    (u : ℝ → Phase d → ℝ) :
    GKEK.KineticCauchyGraphSpace U ε T u →
      GKEK.KineticCauchyGraphSpace U ε T
        (fun t x => u t (GKEK.momentumReflection x)) := by
  intro hGraph
  rcases hGraph with ⟨G, huMem, hGmem, hGrad⟩
  let I := Ioo 0 T
  let S := I ×ˢ (Set.univ : Set (Phase d))
  let μ := (volume.restrict I).prod (GKEK.gibbs U ε)
  let E := timeMomentumReflectionHomeomorph d
  have hpres : MeasurePreserving E μ μ := by
    simpa only [I, μ] using timeMomentumReflection_timeGibbsPreserving I U ε
  have huRmem : MemLp
      (Function.uncurry (fun t x => u t (GKEK.momentumReflection x)))
      (2 : ℝ≥0∞) μ := by
    have hcomp := huMem.comp_measurePreserving hpres
    have hcomp' : MemLp
        (fun z => Function.uncurry u (z.1, GKEK.momentumReflection z.2))
        (2 : ℝ≥0∞) μ := by
      simpa only [Function.comp_def, E, timeMomentumReflectionHomeomorph_apply]
        using hcomp
    change MemLp
      (fun z => Function.uncurry u (z.1, GKEK.momentumReflection z.2))
      (2 : ℝ≥0∞) μ
    exact hcomp'
  rcases timeMomentumReflection_weakMomentumGradient I isOpen_Ioo
      Set.univ isOpen_univ (Function.uncurry u) G hGrad with
    ⟨H, hGradR, hHrep⟩
  have hGcomp : MemLp (fun z => G (E z)) (2 : ℝ≥0∞) μ := by
    have hcomp := hGmem.comp_measurePreserving hpres
    simpa only [Function.comp_def, E] using hcomp
  have hHmem : MemLp H (2 : ℝ≥0∞) μ := by
    convert hGcomp.neg using 1
    funext z
    exact hHrep z
  have hGradR' : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ (Set.univ : Set (Phase d)))
      (Function.uncurry (fun t x => u t (GKEK.momentumReflection x))) H := by
    change GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ (Set.univ : Set (Phase d)))
      (fun z => Function.uncurry u (z.1, GKEK.momentumReflection z.2)) H
    simpa only [I, timeMomentumReflection_univImage,
      timeMomentumReflectionHomeomorph_apply] using hGradR
  exact ⟨H, huRmem, hHmem, hGradR'⟩

private theorem timeMomentumReflection_cauchyGraphSpace_iff {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ)
    (u : ℝ → Phase d → ℝ) :
    GKEK.KineticCauchyGraphSpace U ε T
        (fun t x => u t (GKEK.momentumReflection x)) ↔
      GKEK.KineticCauchyGraphSpace U ε T u := by
  constructor
  · intro h
    have h' := timeMomentumReflection_cauchyGraphSpace_map U ε T
      (fun t x => u t (GKEK.momentumReflection x)) h
    simpa only [momentumReflection_involutive] using h'
  · exact timeMomentumReflection_cauchyGraphSpace_map U ε T u

private theorem timeMomentumReflection_cauchyL2Continuity_iff {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hU : Measurable U)
    (u : ℝ → Phase d → ℝ) :
    GKEK.KineticL2ContinuousOnStrip U ε T
        (fun t x => u t (GKEK.momentumReflection x)) ↔
      GKEK.KineticL2ContinuousOnStrip U ε T u := by
  have hpres := momentumReflection_gibbsPreserving U ε hU
  have hEmb := (momentumReflectionMeasurableEquiv d).measurableEmbedding
  constructor
  · rintro ⟨hslice, hcont⟩
    refine ⟨?_, ?_⟩
    · intro t ht
      exact (momentumReflection_gibbs_memLp_comp_iff U ε hU (u t) 2).1
        (by simpa only [Function.comp_def] using hslice t ht)
    · intro t₀ ht₀
      have hEq : (fun t => ∫ x, (u t x - u t₀ x)^2 ∂GKEK.gibbs U ε) =
          fun t => ∫ x,
            (u t (GKEK.momentumReflection x) -
              u t₀ (GKEK.momentumReflection x))^2 ∂GKEK.gibbs U ε := by
        funext t
        symm
        exact hpres.integral_comp hEmb
          (fun x => (u t x - u t₀ x)^2)
      rw [hEq]
      exact hcont t₀ ht₀
  · rintro ⟨hslice, hcont⟩
    refine ⟨?_, ?_⟩
    · intro t ht
      exact (momentumReflection_gibbs_memLp_comp_iff U ε hU (u t) 2).2
        (hslice t ht)
    · intro t₀ ht₀
      have hEq : (fun t => ∫ x,
          (u t (GKEK.momentumReflection x) -
            u t₀ (GKEK.momentumReflection x))^2 ∂GKEK.gibbs U ε) =
          fun t => ∫ x, (u t x - u t₀ x)^2 ∂GKEK.gibbs U ε := by
        funext t
        exact hpres.integral_comp hEmb
          (fun x => (u t x - u t₀ x)^2)
      rw [hEq]
      exact hcont t₀ ht₀

private theorem kineticCauchySolutionReflection_iff {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (T : ℝ) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (_hU0 : ∀ q, 0 ≤ U q)
    (_hConf : QuadraticallyConfined U)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ)
    (κ : Phase d → ℝ) (u : ℝ → Phase d → ℝ) :
    GKEK.IsKineticCauchySolution .forward U γ ε T
        (fun x => f (GKEK.momentumReflection x))
        (fun z => g (z.1, GKEK.momentumReflection z.2))
        (fun x => κ (GKEK.momentumReflection x))
        (fun t x => u t (GKEK.momentumReflection x)) ↔
      GKEK.IsKineticCauchySolution .adjoint U γ ε T f g κ u := by
  have hU : Measurable U := hLip.continuous.measurable
  have hGibbs := momentumReflection_gibbsPreserving U ε hU
  have hEmb := (momentumReflectionMeasurableEquiv d).measurableEmbedding
  have hData := momentumReflection_boundedCauchyData_iff T f g κ
  have hBounded := timeMomentumReflection_boundedSolution_iff T u
  have hGraph := timeMomentumReflection_cauchyGraphSpace_iff U ε T u
  have hCont := timeMomentumReflection_cauchyL2Continuity_iff U ε T hU u
  constructor
  · intro h
    have hInitial :
        (fun x => u 0 (GKEK.momentumReflection x)) =ᵐ[GKEK.gibbs U ε]
          (fun x => f (GKEK.momentumReflection x)) := by
      exact h.initial
    have hL2 := hCont.1 ⟨h.slice_L2, h.cont_L2⟩
    exact ⟨⟨h.data.1, hData.1 h.data.2⟩,
      hBounded.1 h.bounded,
      (measurePreserving_aeEq_comp_iff hEmb hGibbs (u 0) f).1 hInitial,
      hGraph.1 h.graph, hL2.1, hL2.2,
      timeMomentumReflection_cauchyWeak_forwardToAdjoint
        hd U γ ε hγ hε hU T f g κ u h.weak⟩
  · intro h
    have hInitial : (u 0) =ᵐ[GKEK.gibbs U ε] f := h.initial
    have hInitialR :
        (fun x => u 0 (GKEK.momentumReflection x)) =ᵐ[GKEK.gibbs U ε]
          (fun x => f (GKEK.momentumReflection x)) :=
      (measurePreserving_aeEq_comp_iff hEmb hGibbs (u 0) f).2 hInitial
    have hL2 := hCont.2 ⟨h.slice_L2, h.cont_L2⟩
    exact ⟨⟨hT, hData.2 h.data.2⟩,
      hBounded.2 h.bounded,
      hInitialR,
      hGraph.2 h.graph, hL2.1, hL2.2,
      timeMomentumReflection_cauchyWeak_adjointToForward
        hd U γ ε hγ hε hU T f g κ u h.weak⟩

/-- Transfer the stationary, parabolic, gradient, and finite-strip Cauchy properties through
momentum reflection (the transfer step in the proof of equation (ca:eq:kinetic-adjoint)). -/
theorem kineticAdjointTransfer {d : ℕ} (hd : 1 ≤ d) (U : Pos d → ℝ)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) :
    let R : Phase d → Phase d := GKEK.momentumReflection;
    ((Measurable U → Measure.map R (GKEK.gibbs U ε) = GKEK.gibbs U ε) ∧
      (∀ x, GKEK.gibbsDensity U ε (R x) = GKEK.gibbsDensity U ε x) ∧
      (∀ A : Set (Phase d), R '' (R '' A) = A) ∧
      (∀ (w : Phase d → ℝ) (K : Set (Phase d)), IsCompact K →
        (ContinuousOn w K ↔ ContinuousOn (fun x => w (R x)) (R '' K))) ∧
      (∀ w : Phase d → ℝ, Measurable U → MemLp w 2 (GKEK.gibbs U ε) →
        MemLp (fun x => w (R x)) 2 (GKEK.gibbs U ε) ∧
          ∫ x, (w (R x))^2 ∂GKEK.gibbs U ε = ∫ x, w x^2 ∂GKEK.gibbs U ε) ∧
      (∀ w₁ w₂ : Phase d → ℝ,
        (∀ x, w₁ x ≤ w₂ x) ↔ ∀ x, w₁ (R x) ≤ w₂ (R x)) ∧
      (∀ w₁ w₂ : Phase d → ℝ, ∀ K : Set (Phase d), IsCompact K →
        ∀ η : ℝ, 0 ≤ η →
          ((∀ x ∈ K, |w₁ x-w₂ x| ≤ η) ↔
            ∀ x ∈ R '' K, |w₁ (R x)-w₂ (R x)| ≤ η))) ∧
    (∀ D : Set (Phase d), IsOpen D →
      LocallyLipschitzOn (GKEK.projQ D) U →
      ∀ σ : GKEK.SignedRadonMeasureOn D,
        ∃ σR : GKEK.SignedRadonMeasureOn (R '' D),
          (∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ R '' D →
            GKEK.signedRadonPairing σR φ =
              GKEK.signedRadonPairing σ (fun x => φ (R x))) ∧
          (∀ w : Phase d → ℝ,
            GKEK.GibbsWeightedDistributionEquationOn .forward D U γ ε w σ ↔
              GKEK.GibbsWeightedDistributionEquationOn .adjoint (R '' D) U γ ε
                (fun x => w (R x)) σR) ∧
          (∀ kind : GKEK.DistributionInequalityKind, ∀ w : Phase d → ℝ,
            GKEK.GibbsWeightedDistributionInequalityOn kind .forward D U γ ε w σ ↔
              GKEK.GibbsWeightedDistributionInequalityOn kind .adjoint (R '' D) U γ ε
                (fun x => w (R x)) σR) ∧
          (∀ w r : Phase d → ℝ,
            GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε w r ↔
              GKEK.WeakNegativeGeneratorEquationOn .adjoint (R '' D) U γ ε
                (fun x => w (R x)) (fun x => r (R x)))) ∧
    (∀ I : Set ℝ, IsOpen I → ∀ D : Set (Phase d), IsOpen D →
      LocallyLipschitzOn (GKEK.projQ D) U →
      ∀ σ : GKEK.SignedRadonMeasureOn (I ×ˢ D),
        ∃ σR : GKEK.SignedRadonMeasureOn (I ×ˢ (R '' D)),
          (∀ ψ : ℝ × Phase d → ℝ, GKEK.IsSmoothCompactTimePhaseTest ψ →
            tsupport ψ ⊆ I ×ˢ (R '' D) →
            GKEK.signedRadonPairing σR ψ =
              GKEK.signedRadonPairing σ (fun z => ψ (z.1,R z.2))) ∧
          (∀ w : ℝ × Phase d → ℝ,
            GKEK.GibbsWeightedParabolicDistributionEquationOn .forward
              (I ×ˢ D) U γ ε w σ ↔
            GKEK.GibbsWeightedParabolicDistributionEquationOn .adjoint
              (I ×ˢ (R '' D)) U γ ε (fun z => w (z.1,R z.2)) σR) ∧
          (∀ kind : GKEK.DistributionInequalityKind, ∀ w : ℝ × Phase d → ℝ,
            GKEK.GibbsWeightedParabolicDistributionInequalityOn kind .forward
              (I ×ˢ D) U γ ε w σ ↔
            GKEK.GibbsWeightedParabolicDistributionInequalityOn kind .adjoint
              (I ×ˢ (R '' D)) U γ ε (fun z => w (z.1,R z.2)) σR)) ∧
    (∀ D : Set (Phase d), IsOpen D →
      LocallyLipschitzOn (GKEK.projQ D) U →
      ∀ w : Phase d → ℝ, ∀ G : Phase d → Pos d,
        HasWeakMomentumGradientOn D w G →
        MemLp G 2 ((GKEK.gibbs U ε).restrict D) →
        ∃ H : Phase d → Pos d,
          HasWeakMomentumGradientOn (R '' D) (fun x => w (R x)) H ∧
          (∀ x, H x = -G (R x)) ∧
          MemLp H 2 ((GKEK.gibbs U ε).restrict (R '' D)) ∧
          ∫ x in R '' D, ‖H x‖^2 ∂GKEK.gibbs U ε =
            ∫ x in D, ‖G x‖^2 ∂GKEK.gibbs U ε) ∧
    (∀ T : ℝ, 0 < T → (hLip : LocallyLipschitz U) →
      (hU0 : ∀ q, 0 ≤ U q) → (hConf : QuadraticallyConfined U) →
      ∀ f g κ u,
        GKEK.IsKineticCauchySolution .forward U γ ε T
          (fun x => f (R x)) (fun z => g (z.1,R z.2))
          (fun x => κ (R x)) (fun t x => u t (R x)) ↔
        GKEK.IsKineticCauchySolution .adjoint U γ ε T f g κ u) ∧
    (∀ T : ℝ, 0 < T → (hLip : LocallyLipschitz U) →
      (hU0 : ∀ q, 0 ≤ U q) → (hConf : QuadraticallyConfined U) →
      ∀ k : ℝ, 0 < k → ∀ A B : Set (Phase d), MeasurableSet A →
        MeasurableSet B → ∀ f g u,
          GKEK.IsKineticCauchySolution .forward U γ ε T
            (fun x => f (R x)) (fun z => g (z.1,R z.2))
            (fun x => k * Set.indicator (R '' A ∪ R '' B) (fun _ => (1 : ℝ)) x)
            (fun t x => u t (R x)) ↔
          GKEK.IsKineticCauchySolution .adjoint U γ ε T f g
            (fun x => k * Set.indicator (A ∪ B) (fun _ => (1 : ℝ)) x) u) := by
  dsimp
  let R : Phase d → Phase d := GKEK.momentumReflection
  refine ⟨kineticAdjointTransfer_basic d U ε, ?_⟩
  refine ⟨?_, ?_⟩
  · intro D hD _hLipD σ
    let σR := momentumReflectionSignedRadon D σ
    refine ⟨σR, ?_⟩
    refine ⟨?_, ?_⟩
    · intro φ _hφ _hsupp
      exact momentumReflectionSignedRadon_pairing D σ φ
    · refine ⟨?_, ?_⟩
      · intro w
        simpa only [σR] using
          momentumReflection_stationary_weightedEquation
            hd D hD U γ ε hγ hε σ w
      · refine ⟨?_, ?_⟩
        · intro kind w
          simpa only [σR] using
            momentumReflection_stationary_weightedInequality
              hd D hD U γ ε hγ hε σ kind w
        · intro w r
          exact momentumReflection_stationary_ordinaryWeakEquation
            D hD U γ ε w r
  · refine ⟨?_, ?_⟩
    · intro I hI D hD _hLipD σ
      let σR := timeMomentumReflectionSignedRadon I D σ
      refine ⟨σR, ?_⟩
      refine ⟨?_, ?_⟩
      · intro ψ _hψ _hsupp
        exact timeMomentumReflectionSignedRadon_pairing I D σ ψ
      · refine ⟨?_, ?_⟩
        · intro w
          simpa only [σR] using
            timeMomentumReflection_parabolicWeightedEquation
              hd I hI D hD U γ ε hγ hε σ w
        · intro kind w
          simpa only [σR] using
            timeMomentumReflection_parabolicWeightedInequality
              hd I hI D hD U γ ε hγ hε σ kind w
    · refine ⟨?_, ?_⟩
      · intro D hD _hLipD w G hG hGmem
        exact momentumReflection_weakMomentumGradient D hD U ε w G hG hGmem
      · refine ⟨?_, ?_⟩
        · intro T hT hLip hU0 hConf f g κ u
          exact kineticCauchySolutionReflection_iff
            hd U γ ε hγ hε T hT hLip hU0 hConf f g κ u
        · intro T hT hLip hU0 hConf k _hk A B _hA _hB f g u
          let κ : Phase d → ℝ := fun x =>
            k * Set.indicator (A ∪ B) (fun _ => (1 : ℝ)) x
          have hset (x : Phase d) :
              x ∈ R '' A ∪ R '' B ↔ R x ∈ A ∪ B := by
            constructor
            · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
              · exact Or.inl (by simpa [R, momentumReflection_involutive] using hy)
              · exact Or.inr (by simpa [R, momentumReflection_involutive] using hy)
            · rintro (hx | hx)
              · exact Or.inl ⟨R x, hx, by simpa [R] using momentumReflection_involutive d x⟩
              · exact Or.inr ⟨R x, hx, by simpa [R] using momentumReflection_involutive d x⟩
          have hindicator (x : Phase d) :
              Set.indicator (R '' A ∪ R '' B) (fun _ => (1 : ℝ)) x =
                Set.indicator (A ∪ B) (fun _ => (1 : ℝ)) (R x) := by
            by_cases hx : x ∈ R '' A ∪ R '' B
            · have hRx : R x ∈ A ∪ B := (hset x).mp hx
              simp [Set.indicator, hx, hRx]
            · have hRx : R x ∉ A ∪ B := fun h => hx ((hset x).mpr h)
              simp [Set.indicator, hx, hRx]
          have hκ : (fun x => κ (R x)) =
              (fun x => k * Set.indicator (R '' A ∪ R '' B)
                (fun _ => (1 : ℝ)) x) := by
            funext x
            dsimp [κ]
            rw [← hindicator x]
          rw [← hκ]
          exact kineticCauchySolutionReflection_iff
            hd U γ ε hγ hε T hT hLip hU0 hConf f g κ u

end GKEK.Internal.Cauchy

end
