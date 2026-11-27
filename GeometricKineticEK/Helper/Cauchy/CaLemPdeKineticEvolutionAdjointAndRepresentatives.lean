/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticAdjointTransfer
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyEnergy
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionPositivePartEnergy
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionPositiveTimeHolder
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionStationaryAsCauchy
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionStationaryEnergy
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionStripConstruction
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionStrongTimeContinuity
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionUniqueness

/-! # Adjoint kinetic Cauchy evolution and force representatives -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Cauchy

private def adjointRepReflectionLinIso (d : ℕ) : Phase d ≃ₗᵢ[ℝ] Phase d :=
  LinearIsometryEquiv.withLpProdCongr 2
    (LinearIsometryEquiv.refl ℝ (Pos d)) (LinearIsometryEquiv.neg ℝ)

private theorem adjointRepReflectionLinIso_apply {d : ℕ} (x : Phase d) :
    adjointRepReflectionLinIso d x = GKEK.momentumReflection x := by
  unfold adjointRepReflectionLinIso
  rw [LinearIsometryEquiv.withLpProdCongr_apply]
  rfl

private theorem adjointRepReflection_involutive {d : ℕ} (x : Phase d) :
    GKEK.momentumReflection (GKEK.momentumReflection x) = x := by
  simp only [GKEK.momentumReflection, GKEK.Phase.mk, GKEK.Phase.q,
    GKEK.Phase.p, neg_neg]

private def adjointRepReflectionHomeomorph (d : ℕ) : Phase d ≃ₜ Phase d :=
  (adjointRepReflectionLinIso d).toHomeomorph

private def adjointRepTimeReflectionHomeomorph (d : ℕ) :
    (ℝ × Phase d) ≃ₜ (ℝ × Phase d) :=
  Homeomorph.prodCongr (Homeomorph.refl ℝ) (adjointRepReflectionHomeomorph d)

private theorem adjointRepTimeReflectionHomeomorph_apply {d : ℕ}
    (z : ℝ × Phase d) :
    adjointRepTimeReflectionHomeomorph d z = (z.1, GKEK.momentumReflection z.2) := rfl

private theorem adjointRepTimeReflection_involutive {d : ℕ} (z : ℝ × Phase d) :
    adjointRepTimeReflectionHomeomorph d (adjointRepTimeReflectionHomeomorph d z) = z := by
  ext <;> simp only [adjointRepTimeReflectionHomeomorph_apply,
    adjointRepReflection_involutive]

private theorem adjointRepTimeReflection_image {d : ℕ} (I : Set ℝ) :
    adjointRepTimeReflectionHomeomorph d '' (I ×ˢ (Set.univ : Set (Phase d))) =
      I ×ˢ Set.univ := by
  ext z
  constructor
  · rintro ⟨y, ⟨hy, _⟩, rfl⟩
    exact ⟨hy, Set.mem_univ _⟩
  · intro hz
    refine ⟨adjointRepTimeReflectionHomeomorph d z, ⟨hz.1, Set.mem_univ _⟩, ?_⟩
    simp only [adjointRepTimeReflectionHomeomorph_apply,
      adjointRepReflection_involutive]

private theorem adjointRepTimeReflectionMeasurePreserving {d : ℕ} :
    MeasurePreserving (adjointRepTimeReflectionHomeomorph d)
      (volume.prod volume) (volume.prod volume) := by
  have hphase : MeasurePreserving (GKEK.momentumReflection : Phase d → Phase d)
      volume volume := by
    have h := LinearIsometryEquiv.measurePreserving (adjointRepReflectionLinIso d)
    convert h using 1
    exact funext adjointRepReflectionLinIso_apply
  exact MeasurePreserving.prod (MeasurePreserving.id volume) hphase

private theorem adjointRepTimeReflectionVolumeRestrictPreserving {d : ℕ}
    (S : Set (ℝ × Phase d)) :
    MeasurePreserving (adjointRepTimeReflectionHomeomorph d)
      (volume.restrict S)
      (volume.restrict (adjointRepTimeReflectionHomeomorph d '' S)) :=
  adjointRepTimeReflectionMeasurePreserving.restrict_image_emb
    (adjointRepTimeReflectionHomeomorph d).measurableEmbedding S

private theorem adjointRepMeasurePreservingInvolutiveSymm {α : Type*}
    [MeasurableSpace α] (f : α → α) (hf : Measurable f)
    (hinvol : ∀ x, f (f x) = x) {μ ν : Measure α}
    (h : MeasurePreserving f μ ν) : MeasurePreserving f ν μ := by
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

private theorem adjointRepTimeReflectionVolumeRestrictPreservingSymm {d : ℕ}
    (S : Set (ℝ × Phase d)) :
    MeasurePreserving (adjointRepTimeReflectionHomeomorph d)
      (volume.restrict (adjointRepTimeReflectionHomeomorph d '' S))
      (volume.restrict S) := by
  exact adjointRepMeasurePreservingInvolutiveSymm _
    (adjointRepTimeReflectionHomeomorph d).measurable
    adjointRepTimeReflection_involutive
    (adjointRepTimeReflectionVolumeRestrictPreserving S)

private theorem adjointRepTimeReflectionLocallyMemLpCompIff {d : ℕ}
    {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (S : Set (ℝ × Phase d)) (f : ℝ × Phase d → β) :
    GKEK.LocallyMemLpOn volume
        (adjointRepTimeReflectionHomeomorph d '' S)
        (fun z => f (adjointRepTimeReflectionHomeomorph d z)) ↔
      GKEK.LocallyMemLpOn volume S f := by
  unfold GKEK.LocallyMemLpOn
  constructor
  · intro h K hK hKS
    let KE := adjointRepTimeReflectionHomeomorph d '' K
    have hKE : IsCompact KE :=
      (adjointRepTimeReflectionHomeomorph d).isCompact_image.mpr hK
    have hKES : KE ⊆ adjointRepTimeReflectionHomeomorph d '' S :=
      Set.image_mono hKS
    have hmem := h KE hKE hKES
    have hcomp := hmem.comp_measurePreserving
      (adjointRepTimeReflectionVolumeRestrictPreserving K)
    have hfun : (fun z => f (adjointRepTimeReflectionHomeomorph d z)) ∘
        adjointRepTimeReflectionHomeomorph d = f := by
      funext z
      simp only [Function.comp_apply, adjointRepTimeReflection_involutive]
    simpa only [hfun] using hcomp
  · intro h K hK hKS
    let KPre := adjointRepTimeReflectionHomeomorph d '' K
    have hKPre : IsCompact KPre :=
      (adjointRepTimeReflectionHomeomorph d).isCompact_image.mpr hK
    have hKPreS : KPre ⊆ S := by
      rintro z ⟨y, hy, rfl⟩
      rcases hKS hy with ⟨x, hx, hyx⟩
      have : adjointRepTimeReflectionHomeomorph d y = x := by
        rw [← hyx, adjointRepTimeReflection_involutive]
      exact this ▸ hx
    have hmem := h KPre hKPre hKPreS
    have hcomp := hmem.comp_measurePreserving
      (adjointRepTimeReflectionVolumeRestrictPreserving K)
    simpa only [Function.comp_def] using hcomp

private theorem adjointRepTimeReflectionVolumeSourcePairing {d : ℕ}
    (S : Set (ℝ × Phase d)) (r φ : ℝ × Phase d → ℝ) :
    (∫ z in adjointRepTimeReflectionHomeomorph d '' S,
      r (adjointRepTimeReflectionHomeomorph d z) * φ z ∂volume) =
    ∫ z in S, r z * φ (adjointRepTimeReflectionHomeomorph d z) ∂volume := by
  have hpres := adjointRepTimeReflectionVolumeRestrictPreserving S
  have hEmb := (adjointRepTimeReflectionHomeomorph d).measurableEmbedding
  change (∫ z, r (adjointRepTimeReflectionHomeomorph d z) * φ z
      ∂(volume.restrict (adjointRepTimeReflectionHomeomorph d '' S))) =
    ∫ z, r z * φ (adjointRepTimeReflectionHomeomorph d z) ∂(volume.restrict S)
  rw [← hpres.integral_comp hEmb
    (fun y => r (adjointRepTimeReflectionHomeomorph d y) * φ y)]
  apply integral_congr_ae
  filter_upwards [] with z
  simp only [adjointRepTimeReflection_involutive]

private theorem adjointRepGradientNegComp {d : ℕ} (f : Pos d → ℝ) (x : Pos d) :
    gradient (fun p => f (-p)) x = -gradient f (-x) := by
  have hfun : (fun p : Pos d => f (-p)) = fun p => f ((-1 : ℝ) • p) := by
    funext p
    simp
  rw [hfun, gradient, gradient, fderiv_comp_smul]
  simp

private theorem adjointRepPhaseMomentumPartialComp {d : ℕ}
    (φ : Phase d → ℝ) (i : Fin d) (x : Phase d) :
    GKEK.phaseMomentumPartial (fun y => φ (GKEK.momentumReflection y)) i x =
      -GKEK.phaseMomentumPartial φ i (GKEK.momentumReflection x) := by
  unfold GKEK.phaseMomentumPartial GKEK.momentumReflection
    GKEK.Phase.q GKEK.Phase.p GKEK.Phase.mk
  change fderiv ℝ (fun p => φ (Phase.mk x.q (-p))) x.p
      (EuclideanSpace.single i 1) =
    -fderiv ℝ (fun p => φ (Phase.mk x.q p)) (-x.p)
      (EuclideanSpace.single i 1)
  have hgrad := adjointRepGradientNegComp (fun p => φ (Phase.mk x.q p)) x.p
  rw [← inner_gradient_left, hgrad, inner_neg_left, inner_gradient_left]

private theorem adjointRepTimeReflectionMomentumPartialComp {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (i : Fin d) (z : ℝ × Phase d) :
    GKEK.spacetimeMomentumPartial
        (fun y => ψ (y.1, GKEK.momentumReflection y.2)) i z =
      -GKEK.spacetimeMomentumPartial ψ i
        (z.1, GKEK.momentumReflection z.2) := by
  simpa only [GKEK.spacetimeMomentumPartial, GKEK.phaseMomentumPartial,
    adjointRepTimeReflectionHomeomorph_apply] using
    (adjointRepPhaseMomentumPartialComp (fun x => ψ (z.1, x)) i z.2)

private theorem adjointRepTimeReflectionWeakGradient {d : ℕ}
    (I : Set ℝ) (hI : IsOpen I) (u : ℝ × Phase d → ℝ)
    (G : ℝ × Phase d → Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn
      (I ×ˢ (Set.univ : Set (Phase d))) u G) :
    ∃ H : ℝ × Phase d → Pos d,
      GKEK.HasWeakMomentumGradientSpacetimeOn
        (I ×ˢ (Set.univ : Set (Phase d)))
        (fun z => u (z.1, GKEK.momentumReflection z.2)) H ∧
      ∀ z, H z = -G (z.1, GKEK.momentumReflection z.2) := by
  classical
  let D : Set (ℝ × Phase d) := I ×ˢ (Set.univ : Set (Phase d))
  let E : (ℝ × Phase d) ≃ₜ (ℝ × Phase d) := adjointRepTimeReflectionHomeomorph d
  let H : ℝ × Phase d → Pos d := fun z => -G (E z)
  rcases hG with ⟨hD, hGmeas, huLoc, hGLoc, hIBP⟩
  have hDopen : IsOpen D := by
    dsimp [D]
    exact hI.prod isOpen_univ
  have hDimage : E '' D = D := by
    simpa [D, E] using adjointRepTimeReflection_image (d := d) I
  have hpres : MeasurePreserving E (volume.restrict D) (volume.restrict D) := by
    have h := adjointRepTimeReflectionVolumeRestrictPreserving D
    simpa only [D, E, hDimage] using h
  have hComp : ContDiff ℝ ∞ (E : (ℝ × Phase d) → (ℝ × Phase d)) := by
    have hR : ContDiff ℝ (∞ : ℕ∞ω) (GKEK.momentumReflection : Phase d → Phase d) := by
      have hlin : ContDiff ℝ (∞ : ℕ∞ω)
          (adjointRepReflectionLinIso d : Phase d → Phase d) :=
        (adjointRepReflectionLinIso d).contDiff
      have happly : (adjointRepReflectionLinIso d : Phase d → Phase d) =
          GKEK.momentumReflection := by
        funext x
        exact adjointRepReflectionLinIso_apply x
      rw [← happly]
      exact hlin
    change ContDiff ℝ ∞ (fun z : ℝ × Phase d => (z.1, GKEK.momentumReflection z.2))
    exact contDiff_fst.prodMk (hR.comp contDiff_snd)
  have hAES : AEStronglyMeasurable H (volume.restrict D) := by
    have h := hGmeas.comp_measurePreserving hpres
    have hneg := h.neg
    convert hneg using 1
    funext z
    rfl
  have hImageCompact (K : Set (ℝ × Phase d)) (hK : IsCompact K) :
      IsCompact (E '' K) := hK.image E.continuous
  have hImageSubset (K : Set (ℝ × Phase d)) (hKD : K ⊆ D) : E '' K ⊆ D := by
    calc
      E '' K ⊆ E '' D := Set.image_mono hKD
      _ = D := hDimage
  have huLocR : GKEK.LocallyMemLpOn volume D (fun z => u (E z)) := by
    have hloc := (adjointRepTimeReflectionLocallyMemLpCompIff D u).2 huLoc
    have hDimage' : adjointRepTimeReflectionHomeomorph d '' D = D := by
      simpa [E] using hDimage
    simpa [E, hDimage'] using hloc
  have hHLoc : GKEK.LocallyMemLpOn volume D H := by
    have hloc := (adjointRepTimeReflectionLocallyMemLpCompIff D G).2 hGLoc
    have hlocNeg : GKEK.LocallyMemLpOn volume D (fun z => -G (E z)) := by
      unfold GKEK.LocallyMemLpOn at hloc ⊢
      intro K hK hKD
      have hKD' : K ⊆ adjointRepTimeReflectionHomeomorph d '' D := by
        rw [hDimage]
        exact hKD
      exact (hloc K hK hKD').neg
    simpa [H] using hlocNeg
  refine ⟨H, ⟨hDopen, hAES, huLocR, hHLoc, ?_⟩, ?_⟩
  · intro ψ hψ hψD i
    let ψR : ℝ × Phase d → ℝ := fun z => ψ (E z)
    have hψR : GKEK.IsSmoothCompactTimePhaseTest ψR := by
      refine ⟨?_, ?_⟩
      · change ContDiff ℝ ∞ (ψ ∘ E)
        exact hψ.1.comp hComp
      · have hc : HasCompactSupport (ψ ∘ E) := hψ.2.comp_homeomorph E
        change HasCompactSupport (ψ ∘ E)
        exact hc
    have hψRsup : tsupport ψR ⊆ D := by
      rw [show ψR = ψ ∘ E by rfl, tsupport_comp_eq_preimage]
      intro z hz
      have hz' : E z ∈ D := hψD hz
      simpa [D, E, adjointRepTimeReflectionHomeomorph_apply] using hz'
    have hweak := hIBP ψR hψR (by simpa [D] using hψRsup) i
    have hpartial (z : ℝ × Phase d) :
        GKEK.spacetimeMomentumPartial ψ i (E z) =
          -GKEK.spacetimeMomentumPartial ψR i z := by
      have h := adjointRepTimeReflectionMomentumPartialComp ψ i z
      have h' : GKEK.spacetimeMomentumPartial ψR i z =
          -GKEK.spacetimeMomentumPartial ψ i (E z) := by
        simpa [ψR, E, adjointRepTimeReflectionHomeomorph_apply] using h
      linarith
    calc
      ∫ z in D, u (E z) * GKEK.spacetimeMomentumPartial ψ i z ∂volume =
          ∫ z in D, u z * GKEK.spacetimeMomentumPartial ψ i (E z) ∂volume := by
            conv_lhs => rw [← hDimage]
            exact adjointRepTimeReflectionVolumeSourcePairing D u
              (GKEK.spacetimeMomentumPartial ψ i)
      _ = -∫ z in D, u z * GKEK.spacetimeMomentumPartial ψR i z ∂volume := by
            rw [← integral_neg]
            apply integral_congr_ae
            filter_upwards [] with z
            rw [hpartial z]
            ring
      _ = ∫ z in D, G z i * ψR z ∂volume := by
            rw [hweak]
            ring
      _ = ∫ z in D, G (E z) i * ψ z ∂volume := by
            have hpair := adjointRepTimeReflectionVolumeSourcePairing D
              (fun z => G z i) ψ
            calc
              ∫ z in D, G z i * ψR z ∂volume =
                  ∫ z in D, G z i * ψ (E z) ∂volume := by rfl
              _ = ∫ z in E '' D, G (E z) i * ψ z ∂volume := by
                    exact hpair.symm
              _ = ∫ z in D, G (E z) i * ψ z ∂volume := by
                    rw [hDimage]
      _ = -∫ z in D, H z i * ψ z ∂volume := by
            rw [← integral_neg]
            apply integral_congr_ae
            filter_upwards [] with z
            simp [H]
  · intro z
    rfl

private theorem adjointRepPhaseForceAE {d : ℕ} {F F' : Pos d → Pos d}
    (hFF : F =ᵐ[volume] F') :
    (fun x : Phase d => F x.q) =ᵐ[volume] fun x => F' x.q := by
  have hprod : (fun z : Pos d × Pos d => F z.1) =ᵐ[volume.prod volume]
      fun z => F' z.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Pos d)))
      (ν := (volume : Measure (Pos d)))).ae_eq_comp hFF
  have hWithLp : MeasurePreserving (WithLp.ofLp : Phase d → Pos d × Pos d)
      volume (volume.prod volume) :=
    WithLp.volume_preserving_ofLp (U := Pos d) (V := Pos d)
  have hphase := hWithLp.quasiMeasurePreserving.ae_eq_comp hprod
  filter_upwards [hphase] with x hx
  change F x.q = F' x.q at hx
  exact hx

private theorem adjointRepReflectionVolumePreserving {d : ℕ} :
    MeasurePreserving (GKEK.momentumReflection : Phase d → Phase d) volume volume := by
  have h := LinearIsometryEquiv.measurePreserving (adjointRepReflectionLinIso d)
  convert h using 1
  exact funext adjointRepReflectionLinIso_apply

private theorem adjointRepWeakForceCongr {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (D : Set (Phase d))
    (F F' : Pos d → Pos d) (γ ε : ℝ) (w r : Phase d → ℝ)
    (hFF : F =ᵐ[volume] F') :
    WeakNegativeGeneratorEquationWithForceOn direction D F γ ε w r ↔
      WeakNegativeGeneratorEquationWithForceOn direction D F' γ ε w r := by
  have hforce := adjointRepPhaseForceAE hFF
  constructor <;> intro h
  · rcases h with ⟨hD, hw, hr, hweak⟩
    refine ⟨hD, hw, hr, ?_⟩
    intro φ hφ hφD
    calc
      ∫ x in D, w x * (-spatialLebesgueAdjointWithForce direction F' γ ε φ x) ∂volume =
          ∫ x in D, w x * (-spatialLebesgueAdjointWithForce direction F γ ε φ x) ∂volume := by
            apply integral_congr_ae
            filter_upwards [hforce.filter_mono ae_restrict_le] with x hx
            cases direction <;>
              simp [spatialLebesgueAdjointWithForce, hx]
      _ = ∫ x in D, r x * φ x ∂volume := hweak φ hφ hφD
  · rcases h with ⟨hD, hw, hr, hweak⟩
    refine ⟨hD, hw, hr, ?_⟩
    intro φ hφ hφD
    calc
      ∫ x in D, w x * (-spatialLebesgueAdjointWithForce direction F γ ε φ x) ∂volume =
          ∫ x in D, w x * (-spatialLebesgueAdjointWithForce direction F' γ ε φ x) ∂volume := by
            apply integral_congr_ae
            filter_upwards [hforce.filter_mono ae_restrict_le] with x hx
            cases direction <;>
              simp [spatialLebesgueAdjointWithForce, hx]
      _ = ∫ x in D, r x * φ x ∂volume := hweak φ hφ hφD

private theorem adjointRepCauchyForceIntegralEq {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : Pos d → ℝ)
    (F F' : Pos d → Pos d) (γ ε T : ℝ)
    (κ : Phase d → ℝ) (u : ℝ → Phase d → ℝ)
    (hFF : (fun x : Phase d => F x.q) =ᵐ[GKEK.gibbs U ε]
      fun x => F' x.q) (ψ : ℝ × Phase d → ℝ) :
    ∫ t in Ioo 0 T, ∫ x,
      u t x * (-GKEK.dT ψ (t, x)
        - gibbsAdjointTestOperatorWithForce direction F γ ε ψ (t, x)
        + κ x * ψ (t, x)) ∂(GKEK.gibbs U ε) ∂volume =
      ∫ t in Ioo 0 T, ∫ x,
      u t x * (-GKEK.dT ψ (t, x)
        - gibbsAdjointTestOperatorWithForce direction F' γ ε ψ (t, x)
          + κ x * ψ (t, x)) ∂(GKEK.gibbs U ε) ∂volume := by
  have hinner (t : ℝ) :
      ∫ x, u t x * (-GKEK.dT ψ (t, x)
        - gibbsAdjointTestOperatorWithForce direction F γ ε ψ (t, x)
        + κ x * ψ (t, x)) ∂(GKEK.gibbs U ε) =
      ∫ x, u t x * (-GKEK.dT ψ (t, x)
        - gibbsAdjointTestOperatorWithForce direction F' γ ε ψ (t, x)
        + κ x * ψ (t, x)) ∂(GKEK.gibbs U ε) := by
    apply integral_congr_ae
    filter_upwards [hFF] with x hx
    cases direction <;>
      simp [gibbsAdjointTestOperatorWithForce,
        adjOpWithForce, generatorWithForce, hx]
  apply integral_congr_ae
  filter_upwards [] with t
  exact hinner t

private theorem adjointRepCauchyForceCongr {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : Pos d → ℝ)
    (F F' : Pos d → Pos d) (γ ε T : ℝ) (f : Phase d → ℝ)
    (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ) (u : ℝ → Phase d → ℝ)
    (hFF : (fun x : Phase d => F x.q) =ᵐ[GKEK.gibbs U ε]
      fun x => F' x.q) :
    IsKineticCauchySolutionWithForce direction U F γ ε T f g κ u ↔
      IsKineticCauchySolutionWithForce direction U F' γ ε T f g κ u := by
  constructor <;> intro h
  · rcases h with ⟨hadm, hweak⟩
    refine ⟨hadm, ?_⟩
    intro ψ hψ
    calc
      ∫ t in Ioo 0 T, ∫ x,
          u t x * (-GKEK.dT ψ (t, x)
            - gibbsAdjointTestOperatorWithForce direction F' γ ε ψ (t, x)
            + κ x * ψ (t, x)) ∂(GKEK.gibbs U ε) ∂volume =
        ∫ t in Ioo 0 T, ∫ x,
          u t x * (-GKEK.dT ψ (t, x)
            - gibbsAdjointTestOperatorWithForce direction F γ ε ψ (t, x)
            + κ x * ψ (t, x)) ∂(GKEK.gibbs U ε) ∂volume :=
              (adjointRepCauchyForceIntegralEq direction U F F' γ ε T κ u
                hFF ψ).symm
      _ = ∫ t in Ioo 0 T, ∫ x, g (t, x) * ψ (t, x) ∂GKEK.gibbs U ε ∂volume
          + ∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε := hweak ψ hψ
  · rcases h with ⟨hadm, hweak⟩
    refine ⟨hadm, ?_⟩
    intro ψ hψ
    calc
      ∫ t in Ioo 0 T, ∫ x,
          u t x * (-GKEK.dT ψ (t, x)
            - gibbsAdjointTestOperatorWithForce direction F γ ε ψ (t, x)
            + κ x * ψ (t, x)) ∂(GKEK.gibbs U ε) ∂volume =
        ∫ t in Ioo 0 T, ∫ x,
          u t x * (-GKEK.dT ψ (t, x)
            - gibbsAdjointTestOperatorWithForce direction F' γ ε ψ (t, x)
            + κ x * ψ (t, x)) ∂(GKEK.gibbs U ε) ∂volume :=
              adjointRepCauchyForceIntegralEq direction U F F' γ ε T κ u
                hFF ψ
      _ = ∫ t in Ioo 0 T, ∫ x, g (t, x) * ψ (t, x) ∂GKEK.gibbs U ε ∂volume
          + ∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε := hweak ψ hψ

private theorem adjointRepStationaryWeakReflection {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (w r : Phase d → ℝ) :
    WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε
        (fun x => w (GKEK.momentumReflection x))
        (fun x => r (GKEK.momentumReflection x)) ↔
      WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε w r := by
  have hProj : GKEK.projQ (Set.univ : Set (Phase d)) = Set.univ := by
    ext q
    simp only [GKEK.projQ, Set.mem_image, Set.mem_univ, true_and]
    constructor
    · intro _
      trivial
    · intro _
      exact ⟨Phase.mk q 0, rfl⟩
  have hLipProj : LocallyLipschitzOn
      (GKEK.projQ (Set.univ : Set (Phase d))) U := by
    rw [hProj]
    exact locallyLipschitzOn_univ.mpr hLip
  let σ₀ : SignedRadonMeasureOn (Set.univ : Set (Phase d)) := by
    refine ⟨0, 0, ?_, ?_, ?_⟩
    · infer_instance
    · infer_instance
    · refine ⟨∅, MeasurableSet.empty, ?_, ?_⟩ <;> simp
  have hTransfer := kineticAdjointTransfer hd U γ ε hγ hε
  rcases hTransfer with ⟨_basic, hStationary, _parabolic, _gradient, _solution, _special⟩
  obtain ⟨σR, _pair, _weighted, _inequality, hweak⟩ :=
    hStationary (Set.univ : Set (Phase d)) isOpen_univ hLipProj σ₀
  have h := hweak (fun x => w (GKEK.momentumReflection x))
    (fun x => r (GKEK.momentumReflection x))
  have hImage : GKEK.momentumReflection '' (Set.univ : Set (Phase d)) = Set.univ := by
    ext x
    constructor
    · intro _
      trivial
    · intro _
      exact ⟨GKEK.momentumReflection x, Set.mem_univ _,
        adjointRepReflection_involutive x⟩
  simpa [hImage, adjointRepReflection_involutive] using h

private theorem adjointRepStationaryEnergy {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (direction : GKEK.KineticOperatorDirection)
    (w r : Phase d → ℝ)
    (hw : WeakNegativeGeneratorEquationOn direction Set.univ U γ ε w r)
    (hwBound : EssentiallyBoundedOn volume Set.univ w)
    (hrBound : EssentiallyBoundedOn volume Set.univ r) :
    ∃ G : Phase d → Pos d,
      HasWeakMomentumGradientOn Set.univ w G ∧ MemLp G 2 (GKEK.gibbs U ε) ∧
        γ * ε * ∫ x, ‖G x‖ ^ 2 ∂GKEK.gibbs U ε =
          ∫ x, r x * w x ∂GKEK.gibbs U ε := by
  cases direction
  · exact pdeKineticEvolutionStationaryEnergy hd U γ ε hγ hε hLip hU0 hConf
      w r hw ⟨hwBound, hrBound⟩
  · have hRvol := adjointRepReflectionVolumePreserving (d := d)
    have hUmeas : Measurable U := hLip.continuous.measurable
    have hBasic := kineticAdjointTransfer_basic d U ε
    have hGibbsPres : MeasurePreserving (GKEK.momentumReflection : Phase d → Phase d)
        (GKEK.gibbs U ε) (GKEK.gibbs U ε) :=
      ⟨(adjointRepReflectionHomeomorph d).measurable, hBasic.1 hUmeas⟩
    have hLipAll : LocallyLipschitzOn (Set.univ : Set (Pos d)) U := by
      simpa [LocallyLipschitzOn, LocallyLipschitz] using hLip
    have hLipProj : LocallyLipschitzOn
        (GKEK.projQ (Set.univ : Set (Phase d))) U := by
      have hProj : GKEK.projQ (Set.univ : Set (Phase d)) = Set.univ := by
        ext q
        simp only [GKEK.projQ, Set.mem_image, Set.mem_univ, true_and]
        constructor
        · intro _
          trivial
        · intro _
          exact ⟨Phase.mk q 0, rfl⟩
      rw [hProj]
      exact locallyLipschitzOn_univ.mpr hLip
    have hForward : WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε
        (fun x => w (GKEK.momentumReflection x))
        (fun x => r (GKEK.momentumReflection x)) :=
      (adjointRepStationaryWeakReflection hd U γ ε hγ hε hLip w r).mpr hw
    have hwRBound : EssentiallyBoundedOn volume Set.univ
        (fun x => w (GKEK.momentumReflection x)) := by
      have hwMem : MemLp w ⊤ volume := by
        simpa [EssentiallyBoundedOn] using hwBound
      have hwRMem := hwMem.comp_measurePreserving hRvol
      simpa [EssentiallyBoundedOn, Function.comp_def] using hwRMem
    have hrRBound : EssentiallyBoundedOn volume Set.univ
        (fun x => r (GKEK.momentumReflection x)) := by
      have hrMem : MemLp r ⊤ volume := by
        simpa [EssentiallyBoundedOn] using hrBound
      have hrRMem := hrMem.comp_measurePreserving hRvol
      simpa [EssentiallyBoundedOn, Function.comp_def] using hrRMem
    obtain ⟨G, hG, hGmem, henergy⟩ :=
      pdeKineticEvolutionStationaryEnergy hd U γ ε hγ hε hLip hU0 hConf
        (fun x => w (GKEK.momentumReflection x))
        (fun x => r (GKEK.momentumReflection x)) hForward ⟨hwRBound, hrRBound⟩
    have hGmem' : MemLp G 2 ((GKEK.gibbs U ε).restrict Set.univ) := by
      simpa using hGmem
    have hTransfer := kineticAdjointTransfer hd U γ ε hγ hε
    rcases hTransfer with ⟨_basic, _stationary, _parabolic, hGradient, _solution, _special⟩
    obtain ⟨H, hH, hHpoint, hHmem, _hLebesgueEnergy⟩ :=
      hGradient (Set.univ : Set (Phase d)) isOpen_univ hLipProj
        (fun x => w (GKEK.momentumReflection x)) G hG hGmem'
    have hImage : GKEK.momentumReflection '' (Set.univ : Set (Phase d)) = Set.univ := by
      ext x
      constructor
      · intro _
        trivial
      · intro _
        exact ⟨GKEK.momentumReflection x, Set.mem_univ _,
          adjointRepReflection_involutive x⟩
    have hHmem' : MemLp H 2 (GKEK.gibbs U ε) := by
      simpa [hImage] using hHmem
    have hNorm : ∫ x, ‖H x‖ ^ 2 ∂GKEK.gibbs U ε =
        ∫ x, ‖G x‖ ^ 2 ∂GKEK.gibbs U ε := by
      calc
        ∫ x, ‖H x‖ ^ 2 ∂GKEK.gibbs U ε =
            ∫ x, ‖G (GKEK.momentumReflection x)‖ ^ 2 ∂GKEK.gibbs U ε := by
              apply integral_congr_ae
              filter_upwards [] with x
              rw [hHpoint x]
              simp
        _ = ∫ x, ‖G x‖ ^ 2 ∂GKEK.gibbs U ε := by
              simpa only [Function.comp_apply] using
                hGibbsPres.integral_comp
                  (adjointRepReflectionHomeomorph d).measurableEmbedding
                  (fun x => ‖G x‖ ^ 2)
    have hSource : ∫ x, r (GKEK.momentumReflection x) *
        w (GKEK.momentumReflection x) ∂GKEK.gibbs U ε =
        ∫ x, r x * w x ∂GKEK.gibbs U ε := by
      simpa only [Function.comp_apply] using
        hGibbsPres.integral_comp
          (adjointRepReflectionHomeomorph d).measurableEmbedding
          (fun x => r x * w x)
    refine ⟨H, ?_, hHmem', ?_⟩
    · simpa [hImage, adjointRepReflection_involutive] using hH
    calc
      γ * ε * ∫ x, ‖H x‖ ^ 2 ∂GKEK.gibbs U ε =
          γ * ε * ∫ x, ‖G x‖ ^ 2 ∂GKEK.gibbs U ε := by rw [hNorm]
      _ = ∫ x, r (GKEK.momentumReflection x) *
          w (GKEK.momentumReflection x) ∂GKEK.gibbs U ε := henergy
      _ = ∫ x, r x * w x ∂GKEK.gibbs U ε := hSource

private theorem adjointRepReflectEssentiallyBounded {d : ℕ}
    (f : Phase d → ℝ) (hf : EssentiallyBoundedOn volume Set.univ f) :
    EssentiallyBoundedOn volume Set.univ (fun x => f (GKEK.momentumReflection x)) := by
  have hvol := adjointRepReflectionVolumePreserving (d := d)
  have hfmem : MemLp f ⊤ volume := by
    simpa [EssentiallyBoundedOn] using hf
  have hcomp := hfmem.comp_measurePreserving hvol
  simpa [EssentiallyBoundedOn, Function.comp_def] using hcomp

private theorem adjointRepStationaryAsCauchy {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hT : 0 < T) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (κ w g₀ : Phase d → ℝ)
    (hκ : EssentiallyBoundedOn volume Set.univ κ)
    (hκnonneg : ∀ᵐ x ∂volume, 0 ≤ κ x)
    (hw : EssentiallyBoundedOn volume Set.univ w)
    (hg₀ : EssentiallyBoundedOn volume Set.univ g₀)
    (hstat : WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε w
      (fun x => g₀ x - κ x * w x)) :
    IsKineticCauchySolution .adjoint U γ ε T w (fun z => g₀ z.2) κ
      (fun _ x => w x) := by
  have hForwardWeak := (adjointRepStationaryWeakReflection hd U γ ε hγ hε hLip w
    (fun x => g₀ x - κ x * w x)).mpr hstat
  have hForward := pdeKineticEvolutionStationaryAsCauchy hd U γ ε T hγ hε hT
    hLip hU0 hConf (fun x => κ (GKEK.momentumReflection x))
    (fun x => w (GKEK.momentumReflection x))
    (fun x => g₀ (GKEK.momentumReflection x))
    (adjointRepReflectEssentiallyBounded κ hκ)
    ((adjointRepReflectionVolumePreserving (d := d)).quasiMeasurePreserving.ae
      hκnonneg)
    (adjointRepReflectEssentiallyBounded w hw)
    (adjointRepReflectEssentiallyBounded g₀ hg₀) hForwardWeak
  have hTransfer := kineticAdjointTransfer hd U γ ε hγ hε
  rcases hTransfer with ⟨_basic, _stationary, _parabolic, _gradient,
    hSolution, _special⟩
  have hReflect := hSolution T hT hLip hU0 hConf w
    (fun z => g₀ z.2) κ (fun _ x => w x)
  exact hReflect.mp hForward

private theorem adjointRepCanonicalForceEquiv {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : Pos d → ℝ)
    (F : Pos d → Pos d) (γ ε T : ℝ) (f : Phase d → ℝ)
    (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ) (u : ℝ → Phase d → ℝ)
    (hF : (fun x : Phase d => F x.q) =ᵐ[GKEK.gibbs U ε]
      fun x => gradient U x.q) :
    IsKineticCauchySolutionWithForce direction U F γ ε T f g κ u ↔
      GKEK.IsKineticCauchySolution direction U γ ε T f g κ u := by
  have hForce := adjointRepCauchyForceCongr direction U F (gradient U)
    γ ε T f g κ u hF
  have hCanonical : IsKineticCauchySolutionWithForce direction U (gradient U)
      γ ε T f g κ u ↔ GKEK.IsKineticCauchySolution direction U γ ε T f g κ u := by
    constructor
    · intro h
      rcases h with ⟨hAdm, hWeak⟩
      rcases hAdm with ⟨hT, hData, hBounded, hGraph, hCont, hInitial⟩
      have hWeak' : GKEK.KineticCauchyWeakForm direction U γ ε T f g κ u := by
        intro ψ hψ
        convert hWeak ψ hψ using 1
        simp only [GKEK.gibbsAdjointTestOperator, GKEK.adjOp, GKEK.generator,
          gibbsAdjointTestOperatorWithForce, adjOpWithForce, generatorWithForce]
        rfl
      exact ⟨⟨hT, hData⟩, hBounded, hInitial, hGraph, hCont.1, hCont.2, hWeak'⟩
    · intro h
      have hAdm : GKEK.KineticCauchyComparisonAdmissible U ε T f g κ u :=
        ⟨h.data.1, h.data.2, h.bounded, h.graph, ⟨h.slice_L2, h.cont_L2⟩, h.initial⟩
      have hWeak' : KineticCauchyWeakFormWithForce direction U (gradient U)
          γ ε T f g κ u := by
        intro ψ hψ
        convert h.weak ψ hψ using 1
        simp only [GKEK.gibbsAdjointTestOperator, GKEK.adjOp, GKEK.generator,
          gibbsAdjointTestOperatorWithForce, adjOpWithForce, generatorWithForce]
        rfl
      exact ⟨hAdm, hWeak'⟩
  exact hForce.trans hCanonical

private theorem adjointRepForwardStripPackage {d : ℕ} (hd : 1 ≤ d)
    (U : Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hT : 0 < T) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q) (hConf : QuadraticallyConfined U)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (hdata : GKEK.IsBoundedKineticCauchyData T f g κ) :
    ∃ u G uCont,
      GKEK.IsKineticCauchySolution .forward U γ ε T f g κ u ∧
      MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) ∧
      GKEK.HasWeakMomentumGradientSpacetimeOn
        (Ioo 0 T ×ˢ Set.univ) (Function.uncurry u) G ∧
      (∀ t, t ∈ Icc 0 T →
        (1 / 2) * ∫ x, (u t x) ^ 2 ∂GKEK.gibbs U ε +
          ∫ s in Ioo 0 t,
            (γ * ε * ∫ x, ‖G (s, x)‖ ^ 2 ∂GKEK.gibbs U ε +
              ∫ x, κ x * (u s x) ^ 2 ∂GKEK.gibbs U ε) ∂volume =
        (1 / 2) * ∫ x, f x ^ 2 ∂GKEK.gibbs U ε +
          ∫ s in Ioo 0 t, ∫ x, g (s, x) * u s x ∂GKEK.gibbs U ε ∂volume) ∧
      (∀ t, t ∈ Icc 0 T → ∀ᵐ x ∂GKEK.gibbs U ε,
        |u t x| ≤ (eLpNorm f ∞ volume).toReal +
          t * (eLpNorm g ∞ ((volume.restrict (Ioo 0 T)).prod volume)).toReal) ∧
      KineticL2ContinuousOnStrip U ε T u ∧
      ContinuousOn uCont (Ioc 0 T ×ˢ Set.univ) ∧
      (∀ t, 0 < t → t ≤ T → (fun x => uCont (t, x)) =ᵐ[volume] u t) ∧
      (∀ a b, 0 < a → a < b → b ≤ T → ∀ K : Set (Phase d), IsCompact K →
        ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ z z', z.1 ∈ Icc a b → z'.1 ∈ Icc a b →
          z.2 ∈ K → z'.2 ∈ K → |uCont z - uCont z'| ≤ C * ‖z - z'‖ ^ α) := by
  obtain ⟨u, hstrip⟩ := pdeKineticEvolutionStripConstruction hd U γ ε T
    hγ hε hT hLip hU0 hConf f g κ hdata
  rcases hstrip with ⟨hweak, hbounded, hgraph, hweakCont, htrace, hbound, hstrong⟩
  rcases hgraph with ⟨G, _huMem, hGmem, hG⟩
  let hstrip : LionsFiniteStripOutput U γ ε T f g κ u :=
    ⟨hweak, hbounded, ⟨G, _huMem, hGmem, hG⟩, hweakCont, htrace, hbound, hstrong⟩
  have hL2 := pdeKineticEvolutionStrongTimeContinuity hd U γ ε T hγ hε hT
    hLip hU0 hConf f g κ u hdata hstrip G hGmem hG
  have hweak' : GKEK.KineticCauchyWeakForm .forward U γ ε T f g κ u := by
    simpa [GKEK.LionsWeakForm] using hweak
  have hu : GKEK.IsKineticCauchySolution .forward U γ ε T f g κ u :=
    ⟨⟨hT, hdata⟩, hbounded, htrace, ⟨G, _huMem, hGmem, hG⟩,
      hL2.1, hL2.2, hweak'⟩
  obtain ⟨uCont, huCont, huContAE, huHolder⟩ :=
    pdeKineticEvolutionPositiveTimeHolder hd U γ ε T hγ hε hT
      hLip hU0 hConf f g κ u hu
  have henergy := kineticCauchyEnergy hd U γ ε T hγ hε hT hLip hU0 hConf
    f g κ u hdata hstrip G hGmem hG
  exact ⟨u, G, uCont, hu, hGmem, hG, henergy, hbound, hL2,
    huCont, huContAE, huHolder⟩

private theorem adjointRepGibbsMeasurePreserving {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hU : Measurable U) :
    MeasurePreserving (GKEK.momentumReflection : Phase d → Phase d)
      (GKEK.gibbs U ε) (GKEK.gibbs U ε) := by
  have hBasic := kineticAdjointTransfer_basic d U ε
  exact ⟨(adjointRepReflectionHomeomorph d).measurable, hBasic.1 hU⟩

set_option linter.style.haveILetI false in
private theorem adjointRepWeightedStripMeasurePreserving {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hU : Measurable U) :
    MeasurePreserving (adjointRepTimeReflectionHomeomorph d)
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
  letI instAdjointRepGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  exact MeasurePreserving.prod (MeasurePreserving.id _)
    (adjointRepGibbsMeasurePreserving U ε hU)

private theorem adjointRepReflectedData {d : ℕ}
    (T : ℝ) (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ)
    (κ : Phase d → ℝ)
    (hdata : GKEK.IsBoundedKineticCauchyData T f g κ) :
    GKEK.IsBoundedKineticCauchyData T
      (fun x => f (GKEK.momentumReflection x))
      (fun z => g (z.1, GKEK.momentumReflection z.2))
      (fun x => κ (GKEK.momentumReflection x)) := by
  rcases hdata with ⟨hf, hg, hκ, hκnonneg⟩
  have hphase := adjointRepReflectionVolumePreserving (d := d)
  have htime := adjointRepTimeReflectionVolumeRestrictPreserving
    (d := d) (Ioo 0 T ×ˢ (Set.univ : Set (Phase d)))
  have htime' : MeasurePreserving (adjointRepTimeReflectionHomeomorph d)
      ((volume.restrict (Ioo 0 T)).prod volume)
      ((volume.restrict (Ioo 0 T)).prod volume) := by
    simpa only [adjointRepTimeReflection_image, Measure.restrict_prod_eq_prod_univ,
      Measure.volume_eq_prod] using htime
  have hfR : EssentiallyBoundedOn volume Set.univ
      (fun x => f (GKEK.momentumReflection x)) :=
    adjointRepReflectEssentiallyBounded f hf
  have hκR : EssentiallyBoundedOn volume Set.univ
      (fun x => κ (GKEK.momentumReflection x)) :=
    adjointRepReflectEssentiallyBounded κ hκ
  have hg' : MemLp g ⊤
      ((volume.restrict (Ioo 0 T)).prod volume) := by
    simpa [EssentiallyBoundedOn, Measure.restrict_prod_eq_prod_univ,
      Measure.volume_eq_prod] using hg
  have hgR' := hg'.comp_measurePreserving htime'
  have hgR : EssentiallyBoundedOn volume
      (Ioo 0 T ×ˢ (Set.univ : Set (Phase d)))
      (fun z => g (z.1, GKEK.momentumReflection z.2)) := by
    simpa [EssentiallyBoundedOn, Measure.restrict_prod_eq_prod_univ,
      Measure.volume_eq_prod, adjointRepTimeReflectionHomeomorph_apply,
      Function.comp_def] using hgR'
  have hκnonnegR : ∀ᵐ x ∂volume, 0 ≤ κ (GKEK.momentumReflection x) :=
    hphase.quasiMeasurePreserving.ae hκnonneg
  exact ⟨hfR, hgR, hκR, hκnonnegR⟩

private theorem adjointRepReflectedL2Continuous {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hU : Measurable U)
    (u : ℝ → Phase d → ℝ)
    (hu : KineticL2ContinuousOnStrip U ε T u) :
    KineticL2ContinuousOnStrip U ε T
      (fun t x => u t (GKEK.momentumReflection x)) := by
  have hpres := adjointRepGibbsMeasurePreserving U ε hU
  refine ⟨?_, ?_⟩
  · intro t ht
    exact (hu.1 t ht).comp_measurePreserving hpres
  · intro t₀ ht₀
    have hEq : (fun t => ∫ x,
        (u t (GKEK.momentumReflection x) -
          u t₀ (GKEK.momentumReflection x)) ^ 2 ∂GKEK.gibbs U ε) =
      fun t => ∫ x, (u t x - u t₀ x) ^ 2 ∂GKEK.gibbs U ε := by
      funext t
      simpa only [Function.comp_apply] using hpres.integral_comp
        (adjointRepReflectionHomeomorph d).measurableEmbedding
        (fun x => (u t x - u t₀ x) ^ 2)
    rw [hEq]
    exact hu.2 t₀ ht₀

private theorem adjointRepReflectedAffineBound {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hU : Measurable U)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (u : ℝ → Phase d → ℝ)
    (hbound : ∀ t, t ∈ Icc 0 T → ∀ᵐ x ∂GKEK.gibbs U ε,
      |u t x| ≤ (eLpNorm f ∞ volume).toReal +
        t * (eLpNorm g ∞ ((volume.restrict (Ioo 0 T)).prod volume)).toReal) :
    ∀ t, t ∈ Icc 0 T → ∀ᵐ x ∂GKEK.gibbs U ε,
      |u t (GKEK.momentumReflection x)| ≤
        (eLpNorm (fun x => f (GKEK.momentumReflection x)) ∞ volume).toReal +
          t * (eLpNorm (fun z => g (z.1, GKEK.momentumReflection z.2)) ∞
            ((volume.restrict (Ioo 0 T)).prod volume)).toReal := by
  have hphase := adjointRepReflectionVolumePreserving (d := d)
  have htime := MeasurePreserving.prod (MeasurePreserving.id (volume.restrict (Ioo 0 T)))
    hphase
  have hGibbs := adjointRepGibbsMeasurePreserving U ε hU
  have hfmem : MemLp f ∞ volume := by
    simpa [EssentiallyBoundedOn] using hdata.1
  have hfNorm : eLpNorm (fun x => f (GKEK.momentumReflection x)) ∞ volume =
      eLpNorm f ∞ volume := by
    simpa [Function.comp_def] using
      eLpNorm_comp_measurePreserving hfmem.aestronglyMeasurable hphase
  have hgmem : MemLp g ∞ ((volume.restrict (Ioo 0 T)).prod volume) := by
    simpa [EssentiallyBoundedOn, Measure.restrict_prod_eq_prod_univ,
      Measure.volume_eq_prod] using hdata.2.1
  have hgNorm : eLpNorm (fun z => g (z.1, GKEK.momentumReflection z.2)) ∞
      ((volume.restrict (Ioo 0 T)).prod volume) =
      eLpNorm g ∞ ((volume.restrict (Ioo 0 T)).prod volume) := by
    have hgNorm' := eLpNorm_comp_measurePreserving (p := ⊤)
      hgmem.aestronglyMeasurable htime
    have hfun : g ∘ Prod.map id GKEK.momentumReflection =
        (fun z => g (z.1, GKEK.momentumReflection z.2)) := by
      funext z
      rcases z with ⟨t, x⟩
      rfl
    simpa only [hfun, Function.comp_def] using hgNorm'
  intro t ht
  have hbound' := hGibbs.quasiMeasurePreserving.ae (hbound t ht)
  filter_upwards [hbound'] with x hx
  have hx' := hx
  rw [← hfNorm, ← hgNorm] at hx'
  exact hx'

private theorem adjointRepAdjointEnergyFromReflectedForward {d : ℕ}
    (U : Pos d → ℝ) (γ ε T : ℝ) (hU : Measurable U)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (v : ℝ → Phase d → ℝ) (F : ℝ × Phase d → Pos d)
    (henergy : ∀ t, t ∈ Icc 0 T →
      (1 / 2) * ∫ x, (v t x) ^ 2 ∂GKEK.gibbs U ε +
        ∫ s in Ioo 0 t,
          (γ * ε * ∫ x, ‖F (s, x)‖ ^ 2 ∂GKEK.gibbs U ε +
            ∫ x, κ (GKEK.momentumReflection x) * (v s x) ^ 2
              ∂GKEK.gibbs U ε) ∂volume =
      (1 / 2) * ∫ x, (f (GKEK.momentumReflection x)) ^ 2
          ∂GKEK.gibbs U ε +
        ∫ s in Ioo 0 t, ∫ x,
          g (s, GKEK.momentumReflection x) * v s x
            ∂GKEK.gibbs U ε ∂volume) :
    ∀ t, t ∈ Icc 0 T →
      (1 / 2) * ∫ x, (v t (GKEK.momentumReflection x)) ^ 2
          ∂GKEK.gibbs U ε +
        ∫ s in Ioo 0 t,
          (γ * ε * ∫ x, ‖-F (s, GKEK.momentumReflection x)‖ ^ 2
              ∂GKEK.gibbs U ε +
            ∫ x, κ x * (v s (GKEK.momentumReflection x)) ^ 2
              ∂GKEK.gibbs U ε) ∂volume =
      (1 / 2) * ∫ x, f x ^ 2 ∂GKEK.gibbs U ε +
        ∫ s in Ioo 0 t, ∫ x,
          g (s, x) * v s (GKEK.momentumReflection x)
            ∂GKEK.gibbs U ε ∂volume := by
  have hphase := adjointRepGibbsMeasurePreserving U ε hU
  have hSlice (t : ℝ) :
      ∫ x, (v t (GKEK.momentumReflection x)) ^ 2 ∂GKEK.gibbs U ε =
        ∫ x, (v t x) ^ 2 ∂GKEK.gibbs U ε := by
    simpa only [Function.comp_apply] using hphase.integral_comp
      (adjointRepReflectionHomeomorph d).measurableEmbedding
      (fun x => (v t x) ^ 2)
  have hGrad (s : ℝ) :
      ∫ x, ‖-F (s, GKEK.momentumReflection x)‖ ^ 2 ∂GKEK.gibbs U ε =
        ∫ x, ‖F (s, x)‖ ^ 2 ∂GKEK.gibbs U ε := by
    simpa [norm_neg] using hphase.integral_comp
      (adjointRepReflectionHomeomorph d).measurableEmbedding
      (fun x => ‖F (s, x)‖ ^ 2)
  have hKappa (s : ℝ) :
      ∫ x, κ x * (v s (GKEK.momentumReflection x)) ^ 2 ∂GKEK.gibbs U ε =
        ∫ x, κ (GKEK.momentumReflection x) * (v s x) ^ 2
          ∂GKEK.gibbs U ε := by
    have hcomp := hphase.integral_comp
      (adjointRepReflectionHomeomorph d).measurableEmbedding
      (fun x => κ (GKEK.momentumReflection x) * (v s x) ^ 2)
    simpa [adjointRepReflection_involutive] using hcomp
  have hSource (s : ℝ) :
      ∫ x, g (s, x) * v s (GKEK.momentumReflection x)
          ∂GKEK.gibbs U ε =
        ∫ x, g (s, GKEK.momentumReflection x) * v s x
          ∂GKEK.gibbs U ε := by
    have hcomp := hphase.integral_comp
      (adjointRepReflectionHomeomorph d).measurableEmbedding
      (fun x => g (s, GKEK.momentumReflection x) * v s x)
    simpa [adjointRepReflection_involutive] using hcomp
  have hInitial :
      ∫ x, f x ^ 2 ∂GKEK.gibbs U ε =
        ∫ x, (f (GKEK.momentumReflection x)) ^ 2 ∂GKEK.gibbs U ε := by
    simpa only [Function.comp_apply] using (hphase.integral_comp
      (adjointRepReflectionHomeomorph d).measurableEmbedding
      (fun x => (f x) ^ 2)).symm
  intro t ht
  have hTime :
      ∫ s in Ioo 0 t,
        (γ * ε * ∫ x, ‖-F (s, GKEK.momentumReflection x)‖ ^ 2
            ∂GKEK.gibbs U ε +
          ∫ x, κ x * (v s (GKEK.momentumReflection x)) ^ 2
            ∂GKEK.gibbs U ε) ∂volume =
      ∫ s in Ioo 0 t,
        (γ * ε * ∫ x, ‖F (s, x)‖ ^ 2 ∂GKEK.gibbs U ε +
          ∫ x, κ (GKEK.momentumReflection x) * (v s x) ^ 2
            ∂GKEK.gibbs U ε) ∂volume := by
    apply integral_congr_ae
    filter_upwards [] with s
    rw [hGrad, hKappa]
  have hSourceTime :
      ∫ s in Ioo 0 t, ∫ x,
        g (s, x) * v s (GKEK.momentumReflection x)
          ∂GKEK.gibbs U ε ∂volume =
      ∫ s in Ioo 0 t, ∫ x,
        g (s, GKEK.momentumReflection x) * v s x
          ∂GKEK.gibbs U ε ∂volume := by
    apply integral_congr_ae
    filter_upwards [] with s
    exact hSource s
  calc
    (1 / 2) * ∫ x, (v t (GKEK.momentumReflection x)) ^ 2
        ∂GKEK.gibbs U ε +
      ∫ s in Ioo 0 t,
        (γ * ε * ∫ x, ‖-F (s, GKEK.momentumReflection x)‖ ^ 2
            ∂GKEK.gibbs U ε +
          ∫ x, κ x * (v s (GKEK.momentumReflection x)) ^ 2
            ∂GKEK.gibbs U ε) ∂volume =
        (1 / 2) * ∫ x, (v t x) ^ 2 ∂GKEK.gibbs U ε +
          ∫ s in Ioo 0 t,
            (γ * ε * ∫ x, ‖F (s, x)‖ ^ 2 ∂GKEK.gibbs U ε +
              ∫ x, κ (GKEK.momentumReflection x) * (v s x) ^ 2
                ∂GKEK.gibbs U ε) ∂volume := by rw [hSlice, hTime]
    _ = (1 / 2) * ∫ x, (f (GKEK.momentumReflection x)) ^ 2
          ∂GKEK.gibbs U ε +
        ∫ s in Ioo 0 t, ∫ x,
          g (s, GKEK.momentumReflection x) * v s x
            ∂GKEK.gibbs U ε ∂volume := henergy t ht
    _ = (1 / 2) * ∫ x, f x ^ 2 ∂GKEK.gibbs U ε +
        ∫ s in Ioo 0 t, ∫ x,
          g (s, x) * v s (GKEK.momentumReflection x)
            ∂GKEK.gibbs U ε ∂volume := by rw [hInitial, hSourceTime]

private theorem adjointRepForwardReflectedEnergy {d : ℕ}
    (U : Pos d → ℝ) (γ ε T : ℝ) (hU : Measurable U)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ) (F : ℝ × Phase d → Pos d)
    (henergy : ∀ t, t ∈ Icc 0 T →
      (1 / 2) * ∫ x, (u t x) ^ 2 ∂GKEK.gibbs U ε +
        ∫ s in Ioo 0 t,
          (γ * ε * ∫ x, ‖F (s, x)‖ ^ 2 ∂GKEK.gibbs U ε +
            ∫ x, κ x * (u s x) ^ 2 ∂GKEK.gibbs U ε) ∂volume =
      (1 / 2) * ∫ x, f x ^ 2 ∂GKEK.gibbs U ε +
        ∫ s in Ioo 0 t, ∫ x, g (s, x) * u s x
          ∂GKEK.gibbs U ε ∂volume) :
    ∀ t, t ∈ Icc 0 T →
      (1 / 2) * ∫ x, (u t (GKEK.momentumReflection x)) ^ 2
          ∂GKEK.gibbs U ε +
        ∫ s in Ioo 0 t,
          (γ * ε * ∫ x, ‖-F (s, GKEK.momentumReflection x)‖ ^ 2
              ∂GKEK.gibbs U ε +
            ∫ x, κ (GKEK.momentumReflection x) *
              (u s (GKEK.momentumReflection x)) ^ 2
              ∂GKEK.gibbs U ε) ∂volume =
      (1 / 2) * ∫ x, (f (GKEK.momentumReflection x)) ^ 2
          ∂GKEK.gibbs U ε +
        ∫ s in Ioo 0 t, ∫ x,
          g (s, GKEK.momentumReflection x) *
            u s (GKEK.momentumReflection x)
            ∂GKEK.gibbs U ε ∂volume := by
  have hphase := adjointRepGibbsMeasurePreserving U ε hU
  have hSlice (t : ℝ) :
      ∫ x, (u t (GKEK.momentumReflection x)) ^ 2 ∂GKEK.gibbs U ε =
        ∫ x, (u t x) ^ 2 ∂GKEK.gibbs U ε := by
    simpa only [Function.comp_apply] using hphase.integral_comp
      (adjointRepReflectionHomeomorph d).measurableEmbedding
      (fun x => (u t x) ^ 2)
  have hGrad (s : ℝ) :
        ∫ x, ‖-F (s, GKEK.momentumReflection x)‖ ^ 2 ∂GKEK.gibbs U ε =
        ∫ x, ‖F (s, x)‖ ^ 2 ∂GKEK.gibbs U ε := by
    simpa [norm_neg] using hphase.integral_comp
      (adjointRepReflectionHomeomorph d).measurableEmbedding
      (fun x => ‖F (s, x)‖ ^ 2)
  have hKappa (s : ℝ) :
      ∫ x, κ (GKEK.momentumReflection x) *
          (u s (GKEK.momentumReflection x)) ^ 2 ∂GKEK.gibbs U ε =
        ∫ x, κ x * (u s x) ^ 2 ∂GKEK.gibbs U ε := by
    simpa only [Function.comp_apply] using hphase.integral_comp
      (adjointRepReflectionHomeomorph d).measurableEmbedding
      (fun x => κ x * (u s x) ^ 2)
  have hSource (s : ℝ) :
      ∫ x, g (s, GKEK.momentumReflection x) *
          u s (GKEK.momentumReflection x) ∂GKEK.gibbs U ε =
        ∫ x, g (s, x) * u s x ∂GKEK.gibbs U ε := by
    simpa only [Function.comp_apply] using hphase.integral_comp
      (adjointRepReflectionHomeomorph d).measurableEmbedding
      (fun x => g (s, x) * u s x)
  have hInitial :
      ∫ x, (f (GKEK.momentumReflection x)) ^ 2 ∂GKEK.gibbs U ε =
        ∫ x, f x ^ 2 ∂GKEK.gibbs U ε := by
    simpa only [Function.comp_apply] using hphase.integral_comp
      (adjointRepReflectionHomeomorph d).measurableEmbedding
      (fun x => f x ^ 2)
  intro t ht
  have hTime :
      ∫ s in Ioo 0 t,
        (γ * ε * ∫ x, ‖-F (s, GKEK.momentumReflection x)‖ ^ 2
            ∂GKEK.gibbs U ε +
          ∫ x, κ (GKEK.momentumReflection x) *
            (u s (GKEK.momentumReflection x)) ^ 2
            ∂GKEK.gibbs U ε) ∂volume =
      ∫ s in Ioo 0 t,
        (γ * ε * ∫ x, ‖F (s, x)‖ ^ 2 ∂GKEK.gibbs U ε +
          ∫ x, κ x * (u s x) ^ 2 ∂GKEK.gibbs U ε) ∂volume := by
    apply integral_congr_ae
    filter_upwards [] with s
    rw [hGrad, hKappa]
  have hSourceTime :
      ∫ s in Ioo 0 t, ∫ x,
        g (s, GKEK.momentumReflection x) *
          u s (GKEK.momentumReflection x) ∂GKEK.gibbs U ε ∂volume =
      ∫ s in Ioo 0 t, ∫ x, g (s, x) * u s x
        ∂GKEK.gibbs U ε ∂volume := by
    apply integral_congr_ae
    filter_upwards [] with s
    exact hSource s
  calc
    (1 / 2) * ∫ x, (u t (GKEK.momentumReflection x)) ^ 2
        ∂GKEK.gibbs U ε +
      ∫ s in Ioo 0 t,
        (γ * ε * ∫ x, ‖-F (s, GKEK.momentumReflection x)‖ ^ 2
            ∂GKEK.gibbs U ε +
          ∫ x, κ (GKEK.momentumReflection x) *
            (u s (GKEK.momentumReflection x)) ^ 2
            ∂GKEK.gibbs U ε) ∂volume =
        (1 / 2) * ∫ x, (u t x) ^ 2 ∂GKEK.gibbs U ε +
          ∫ s in Ioo 0 t,
            (γ * ε * ∫ x, ‖F (s, x)‖ ^ 2 ∂GKEK.gibbs U ε +
              ∫ x, κ x * (u s x) ^ 2 ∂GKEK.gibbs U ε) ∂volume := by
      rw [hSlice, hTime]
    _ = (1 / 2) * ∫ x, f x ^ 2 ∂GKEK.gibbs U ε +
        ∫ s in Ioo 0 t, ∫ x, g (s, x) * u s x
          ∂GKEK.gibbs U ε ∂volume := henergy t ht
    _ = (1 / 2) * ∫ x, (f (GKEK.momentumReflection x)) ^ 2
          ∂GKEK.gibbs U ε +
        ∫ s in Ioo 0 t, ∫ x,
          g (s, GKEK.momentumReflection x) *
            u s (GKEK.momentumReflection x)
            ∂GKEK.gibbs U ε ∂volume := by rw [hInitial, hSourceTime]

private theorem adjointRepReflectedWeakGradientPackage {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hU : Measurable U)
    (u : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ Set.univ) u G)
    (hGmem : MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))) :
    ∃ H : ℝ × Phase d → Pos d,
      GKEK.HasWeakMomentumGradientSpacetimeOn
        (Ioo 0 T ×ˢ Set.univ)
        (fun z => u (z.1, GKEK.momentumReflection z.2)) H ∧
      MemLp H 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) ∧
      (∀ z, H z = -G (z.1, GKEK.momentumReflection z.2)) := by
  obtain ⟨H, hH, hHpoint⟩ := adjointRepTimeReflectionWeakGradient
    (Ioo 0 T) isOpen_Ioo u G hG
  have htime := adjointRepWeightedStripMeasurePreserving U ε T hU
  have hGcomp : MemLp (fun z => G (adjointRepTimeReflectionHomeomorph d z)) 2
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
    simpa only [Function.comp_def] using hGmem.comp_measurePreserving htime
  have hneg : MemLp
      (fun z => -G (adjointRepTimeReflectionHomeomorph d z)) 2
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := hGcomp.neg
  have hAE : (fun z => -G (adjointRepTimeReflectionHomeomorph d z)) =ᵐ[
      (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)] H := by
    filter_upwards [] with z
    rw [hHpoint z]
    rfl
  have hHmem : MemLp H 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) :=
    (memLp_congr_ae (p := (2 : ℝ≥0∞)) hAE).mp hneg
  exact ⟨H, hH, hHmem, hHpoint⟩

private theorem adjointRepTimeReflectionIsometry {d : ℕ} :
    Isometry (adjointRepTimeReflectionHomeomorph d) := by
  have hR : Isometry (GKEK.momentumReflection : Phase d → Phase d) := by
    convert (adjointRepReflectionLinIso d).isometry using 1
    funext x
    exact adjointRepReflectionLinIso_apply x
  have h := Isometry.prodMap (isometry_id : Isometry (id : ℝ → ℝ)) hR
  convert h using 1
  funext z
  exact adjointRepTimeReflectionHomeomorph_apply z

private theorem adjointRepReflectedHolder {d : ℕ}
    (T : ℝ) (uCont : ℝ × Phase d → ℝ)
    (hcont : ContinuousOn uCont (Ioc 0 T ×ˢ Set.univ))
    (hHolder : ∀ a b, 0 < a → a < b → b ≤ T →
      ∀ K : Set (Phase d), IsCompact K →
        ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ z z',
          z.1 ∈ Icc a b → z'.1 ∈ Icc a b → z.2 ∈ K → z'.2 ∈ K →
            |uCont z - uCont z'| ≤ C * ‖z - z'‖ ^ α) :
    ∃ uContR : ℝ × Phase d → ℝ,
      ContinuousOn uContR (Ioc 0 T ×ˢ Set.univ) ∧
      (∀ t, 0 < t → t ≤ T →
        (fun x => uContR (t, x)) =ᵐ[volume]
          (fun x => uCont (t, GKEK.momentumReflection x))) ∧
      (∀ a b, 0 < a → a < b → b ≤ T →
        ∀ K : Set (Phase d), IsCompact K →
          ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ z z',
            z.1 ∈ Icc a b → z'.1 ∈ Icc a b → z.2 ∈ K → z'.2 ∈ K →
              |uContR z - uContR z'| ≤ C * ‖z - z'‖ ^ α) := by
  let E := adjointRepTimeReflectionHomeomorph d
  let uContR : ℝ × Phase d → ℝ := fun z => uCont (E z)
  have hEset : ∀ z, z ∈ Ioc 0 T ×ˢ (Set.univ : Set (Phase d)) →
      E z ∈ Ioc 0 T ×ˢ (Set.univ : Set (Phase d)) := by
    intro z hz
    simpa [E, adjointRepTimeReflectionHomeomorph_apply] using hz
  have hcontR : ContinuousOn uContR (Ioc 0 T ×ˢ (Set.univ : Set (Phase d))) := by
    apply hcont.comp (E.continuous.continuousOn)
    intro z hz
    exact hEset z hz
  have hAER : ∀ t, 0 < t → t ≤ T →
      (fun x => uContR (t, x)) =ᵐ[volume]
        (fun x => uCont (t, GKEK.momentumReflection x)) := by
    intro t ht htT
    filter_upwards [] with x
    rfl
  refine ⟨uContR, hcontR, hAER, ?_⟩
  intro a b ha hab hb K hK
  let KR := GKEK.momentumReflection '' K
  have hKR : IsCompact KR := hK.image
    (adjointRepReflectionHomeomorph d).continuous
  obtain ⟨α, C, hα, hC, hbound⟩ := hHolder a b ha hab hb KR hKR
  refine ⟨α, C, hα, hC, ?_⟩
  intro z z' hz hz' hKz hKz'
  have hbound' := hbound (E z) (E z') hz hz'
    ⟨z.2, hKz, by simp [E, adjointRepTimeReflectionHomeomorph_apply]⟩
    ⟨z'.2, hKz', by simp [E, adjointRepTimeReflectionHomeomorph_apply]⟩
  have hR : Isometry (GKEK.momentumReflection : Phase d → Phase d) := by
    convert (adjointRepReflectionLinIso d).isometry using 1
    funext x
    exact adjointRepReflectionLinIso_apply x
  have hphaseNorm : ‖GKEK.momentumReflection z.2 -
      GKEK.momentumReflection z'.2‖ = ‖z.2 - z'.2‖ := by
    simpa only [dist_eq_norm] using hR.dist_eq z.2 z'.2
  simpa only [uContR, E, adjointRepTimeReflectionHomeomorph_apply,
    Prod.norm_def, Prod.fst_sub, Prod.snd_sub, hphaseNorm] using hbound'

private theorem adjointRepPhaseSliceTest {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (t : ℝ) : GKEK.IsPhaseTest (fun x => ψ (t, x)) := by
  have hcompact : IsCompact ((fun z : ℝ × Phase d => z.2) '' tsupport ψ) :=
    hψ.2.image continuous_snd
  refine ⟨hψ.1.comp (by fun_prop),
    HasCompactSupport.of_support_subset_isCompact hcompact ?_⟩
  intro x hx
  have hxval : ψ (t, x) ≠ 0 := by simpa only [Function.mem_support] using hx
  exact ⟨(t, x), subset_tsupport ψ (by simpa only [Function.mem_support] using hxval), rfl⟩

private theorem adjointRepReflectedPhaseTest {d : ℕ}
    (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    GKEK.IsPhaseC2Test (fun x => φ (GKEK.momentumReflection x)) := by
  have hR : ContDiff ℝ ∞ (GKEK.momentumReflection : Phase d → Phase d) := by
    have hlin : ContDiff ℝ ∞ (adjointRepReflectionLinIso d : Phase d → Phase d) :=
      (adjointRepReflectionLinIso d).contDiff
    have heq : (adjointRepReflectionLinIso d : Phase d → Phase d) =
        GKEK.momentumReflection := by funext x; exact adjointRepReflectionLinIso_apply x
    rw [← heq]
    exact hlin
  have htest : GKEK.IsPhaseTest (fun x => φ (GKEK.momentumReflection x)) := by
    have hcomp := hφ.1.comp hR
    have heq : (fun x => φ (GKEK.momentumReflection x)) =
        φ ∘ GKEK.momentumReflection := by funext x; rfl
    rw [heq]
    exact ⟨hcomp, hφ.2.comp_homeomorph (adjointRepReflectionHomeomorph d)⟩
  exact ⟨htest.1.of_le (by norm_num), htest.2⟩

private theorem adjointRepTestOperatorConj {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (ψ : ℝ × Phase d → ℝ)
    (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ) (t : ℝ) (x : Phase d) :
    GKEK.adjOp U γ ε ψ (t, GKEK.momentumReflection x) =
    GKEK.generator U γ ε
      (fun z => ψ (z.1, GKEK.momentumReflection z.2)) (t, x) := by
  let φ : Phase d → ℝ := fun y => ψ (t, y)
  have hφ := adjointRepPhaseSliceTest ψ hψ t
  have hφC2 : GKEK.IsPhaseC2Test φ :=
    ⟨hφ.1.of_le (by norm_num), hφ.2⟩
  have hconj := GKEK.Internal.Cauchy.kineticAdjoint hd U γ ε hγ hε hLip φ hφC2
    (GKEK.momentumReflection x)
  simpa [φ, adjointRepReflection_involutive, GKEK.adjOp, GKEK.generator,
    GKEK.gradQ, GKEK.gradP, GKEK.lapP] using hconj

private theorem adjointRepTimeReflectionTest {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ) :
    GKEK.IsSmoothCompactTimePhaseTest
      (fun z => ψ (z.1, GKEK.momentumReflection z.2)) := by
  have hR : ContDiff ℝ ∞ (GKEK.momentumReflection : Phase d → Phase d) := by
    have hlin : ContDiff ℝ ∞ (adjointRepReflectionLinIso d : Phase d → Phase d) :=
      (adjointRepReflectionLinIso d).contDiff
    have heq : (adjointRepReflectionLinIso d : Phase d → Phase d) =
        GKEK.momentumReflection := by funext x; exact adjointRepReflectionLinIso_apply x
    rw [← heq]
    exact hlin
  have hE : ContDiff ℝ ∞ (adjointRepTimeReflectionHomeomorph d :
      (ℝ × Phase d) → (ℝ × Phase d)) := by
    exact contDiff_fst.prodMk (hR.comp contDiff_snd)
  have hfun : (fun z => ψ (z.1, GKEK.momentumReflection z.2)) =
      ψ ∘ adjointRepTimeReflectionHomeomorph d := by funext z; rfl
  rw [hfun]
  exact ⟨hψ.1.comp hE,
    hψ.2.comp_homeomorph (adjointRepTimeReflectionHomeomorph d)⟩

private theorem adjointRepTimeReflectionTsupport {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) :
    tsupport (fun z => ψ (z.1, GKEK.momentumReflection z.2)) =
      (adjointRepTimeReflectionHomeomorph d) ⁻¹' tsupport ψ := by
  have hfun : (fun z => ψ (z.1, GKEK.momentumReflection z.2)) =
      ψ ∘ adjointRepTimeReflectionHomeomorph d := by funext z; rfl
  rw [hfun, tsupport_comp_eq_preimage]

private theorem adjointRepOpenStripTest {d : ℕ} {T : ℝ}
    (ψ : ℝ × Phase d → ℝ)
    (_hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hψD : tsupport ψ ⊆ Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) :
    tsupport (fun z => ψ (z.1, GKEK.momentumReflection z.2)) ⊆
      Ioo 0 T ×ˢ (Set.univ : Set (Phase d)) := by
  rw [adjointRepTimeReflectionTsupport]
  intro z hz
  have hz' : adjointRepTimeReflectionHomeomorph d z ∈ tsupport ψ := by
    simpa only [Set.mem_preimage] using hz
  have hzD := hψD hz'
  exact ⟨by simpa only [adjointRepTimeReflectionHomeomorph_apply] using hzD.1,
    Set.mem_univ _⟩

private theorem adjointRepComparisonLeftIntegral {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (u : ℝ → Phase d → ℝ) (κ : Phase d → ℝ)
    (ψ : ℝ × Phase d → ℝ)
    (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ) :
    (∫ t in Ioo 0 T, ∫ x,
      u t (GKEK.momentumReflection x) *
        (-GKEK.dT ψ (t, x) - GKEK.adjOp U γ ε ψ (t, x) +
          κ (GKEK.momentumReflection x) * ψ (t, x)) ∂GKEK.gibbs U ε ∂volume) =
    (∫ t in Ioo 0 T, ∫ x,
      u t x * (-GKEK.dT (fun z => ψ (z.1, GKEK.momentumReflection z.2)) (t, x) -
        GKEK.generator U γ ε
          (fun z => ψ (z.1, GKEK.momentumReflection z.2)) (t, x) +
        κ x * ψ (t, GKEK.momentumReflection x)) ∂GKEK.gibbs U ε ∂volume) := by
  have hpres := adjointRepGibbsMeasurePreserving U ε hLip.continuous.measurable
  have hEmb := (adjointRepReflectionHomeomorph d).measurableEmbedding
  have hslice (t : ℝ) :
      (∫ x, u t (GKEK.momentumReflection x) *
        (-GKEK.dT ψ (t, x) - GKEK.adjOp U γ ε ψ (t, x) +
          κ (GKEK.momentumReflection x) * ψ (t, x)) ∂GKEK.gibbs U ε) =
      ∫ x, u t x *
        (-GKEK.dT (fun z => ψ (z.1, GKEK.momentumReflection z.2)) (t, x) -
          GKEK.generator U γ ε
            (fun z => ψ (z.1, GKEK.momentumReflection z.2)) (t, x) +
          κ x * ψ (t, GKEK.momentumReflection x)) ∂GKEK.gibbs U ε := by
    let F : Phase d → ℝ := fun y => u t y *
      (-GKEK.dT ψ (t, GKEK.momentumReflection y) -
        GKEK.adjOp U γ ε ψ (t, GKEK.momentumReflection y) +
        κ y * ψ (t, GKEK.momentumReflection y))
    calc
      _ = ∫ x, F (GKEK.momentumReflection x) ∂GKEK.gibbs U ε := by
        apply integral_congr_ae
        filter_upwards [] with x
        dsimp [F]
        simp only [adjointRepReflection_involutive]
      _ = ∫ x, F x ∂GKEK.gibbs U ε := hpres.integral_comp hEmb F
      _ = ∫ x, u t x *
          (-GKEK.dT (fun z => ψ (z.1, GKEK.momentumReflection z.2)) (t, x) -
            GKEK.generator U γ ε
              (fun z => ψ (z.1, GKEK.momentumReflection z.2)) (t, x) +
            κ x * ψ (t, GKEK.momentumReflection x)) ∂GKEK.gibbs U ε := by
        apply integral_congr_ae
        filter_upwards [] with x
        dsimp [F]
        have hdt : GKEK.dT ψ (t, GKEK.momentumReflection x) =
            GKEK.dT (fun z => ψ (z.1, GKEK.momentumReflection z.2)) (t, x) := by
          rfl
        have hop := adjointRepTestOperatorConj hd U γ ε hγ hε hLip ψ hψ t x
        rw [hdt, hop]
  apply integral_congr_ae
  filter_upwards [] with t
  exact hslice t

private theorem adjointRepComparisonSourceIntegral {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hU : Measurable U)
    (g : ℝ × Phase d → ℝ) (ψ : ℝ × Phase d → ℝ) :
    (∫ t in Ioo 0 T, ∫ x,
      g (t, GKEK.momentumReflection x) * ψ (t, x) ∂GKEK.gibbs U ε ∂volume) =
    (∫ t in Ioo 0 T, ∫ x,
      g (t, x) * ψ (t, GKEK.momentumReflection x)
        ∂GKEK.gibbs U ε ∂volume) := by
  have hpres := adjointRepGibbsMeasurePreserving U ε hU
  have hEmb := (adjointRepReflectionHomeomorph d).measurableEmbedding
  apply integral_congr_ae
  filter_upwards [] with t
  simpa [adjointRepReflection_involutive] using hpres.integral_comp hEmb
    (fun x => g (t, x) * ψ (t, GKEK.momentumReflection x))

private theorem adjointRepComparisonAdmissibleReflection {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hU : Measurable U)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ)
    (h : GKEK.KineticCauchyComparisonAdmissible U ε T f g κ u) :
    GKEK.KineticCauchyComparisonAdmissible U ε T
      (fun x => f (GKEK.momentumReflection x))
      (fun z => g (z.1, GKEK.momentumReflection z.2))
      (fun x => κ (GKEK.momentumReflection x))
      (fun t x => u t (GKEK.momentumReflection x)) := by
  rcases h with ⟨hT, hdata, hbounded, hgraph, hcont, hinitial⟩
  have hdataR := adjointRepReflectedData T f g κ hdata
  have hEclosed : MeasurePreserving (adjointRepTimeReflectionHomeomorph d)
      ((volume.restrict (Icc 0 T)).prod volume)
      ((volume.restrict (Icc 0 T)).prod volume) := by
    have h := adjointRepTimeReflectionVolumeRestrictPreserving
      (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))
    simpa only [adjointRepTimeReflection_image, Measure.restrict_prod_eq_prod_univ,
      Measure.volume_eq_prod] using h
  have hboundedR : EssentiallyBoundedOn volume
      (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))
      (Function.uncurry (fun t x => u t (GKEK.momentumReflection x))) := by
    have hmem : MemLp (Function.uncurry u) ⊤
        ((volume.restrict (Icc 0 T)).prod volume) := by
      simpa [EssentiallyBoundedOn, Measure.restrict_prod_eq_prod_univ,
        Measure.volume_eq_prod] using hbounded
    have hcomp := hmem.comp_measurePreserving hEclosed
    have hfun : Function.uncurry (fun t x => u t (GKEK.momentumReflection x)) =
        Function.uncurry u ∘ adjointRepTimeReflectionHomeomorph d := by
      funext z
      rcases z with ⟨t, x⟩
      rfl
    simpa [EssentiallyBoundedOn, Measure.restrict_prod_eq_prod_univ,
      Measure.volume_eq_prod, hfun] using hcomp
  have hgraphR : KineticCauchyGraphSpace U ε T
      (fun t x => u t (GKEK.momentumReflection x)) := by
    rcases hgraph with ⟨G, huMem, hGmem, hG⟩
    obtain ⟨H, hH, hHmem, _⟩ :=
      adjointRepReflectedWeakGradientPackage U ε T hU
        (Function.uncurry u) G hG hGmem
    have hν := adjointRepWeightedStripMeasurePreserving U ε T hU
    have huMemR := huMem.comp_measurePreserving hν
    have hfun : Function.uncurry (fun t x => u t (GKEK.momentumReflection x)) =
        Function.uncurry u ∘ adjointRepTimeReflectionHomeomorph d := by
      funext z
      rcases z with ⟨t, x⟩
      rfl
    refine ⟨H, ?_, hHmem, ?_⟩
    · simpa [hfun] using huMemR
    · have huncurry : Function.uncurry (fun t x =>
          u t (GKEK.momentumReflection x)) =
        (fun z => u z.1 (GKEK.momentumReflection z.2)) := by
          funext z
          rfl
      rw [huncurry]
      exact hH
  have hinitialR :
      (fun x => u 0 (GKEK.momentumReflection x)) =ᵐ[GKEK.gibbs U ε]
        fun x => f (GKEK.momentumReflection x) := by
    have hpres := adjointRepGibbsMeasurePreserving U ε hU
    exact hpres.quasiMeasurePreserving.ae hinitial
  exact ⟨hT, hdataR, hboundedR, hgraphR,
    adjointRepReflectedL2Continuous U ε T hU u hcont, hinitialR⟩

private theorem adjointRepSubsolutionToForward {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ)
    (h : GKEK.IsKineticCauchySubsolution .adjoint U γ ε T f g κ u) :
    GKEK.IsKineticCauchySubsolution .forward U γ ε T
      (fun x => f (GKEK.momentumReflection x))
      (fun z => g (z.1, GKEK.momentumReflection z.2))
      (fun x => κ (GKEK.momentumReflection x))
      (fun t x => u t (GKEK.momentumReflection x)) := by
  have hU := hLip.continuous.measurable
  refine ⟨adjointRepComparisonAdmissibleReflection U ε T hU f g κ u h.1, ?_⟩
  intro ψ hψ hψD hψnonneg
  let φ : ℝ × Phase d → ℝ := fun z => ψ (z.1, GKEK.momentumReflection z.2)
  have hφ : GKEK.IsSmoothCompactTimePhaseTest φ := adjointRepTimeReflectionTest ψ hψ
  have hφD : tsupport φ ⊆ Ioo 0 T ×ˢ (Set.univ : Set (Phase d)) :=
    adjointRepOpenStripTest ψ hψ hψD
  have hφnonneg : ∀ z, 0 ≤ φ z := by
    intro z
    exact hψnonneg (adjointRepTimeReflectionHomeomorph d z)
  have hweak := h.2 φ hφ hφD hφnonneg
  calc
    _ = (∫ t in Ioo 0 T, ∫ x,
        u t x * (-GKEK.dT φ (t, x) - GKEK.generator U γ ε φ (t, x) +
          κ x * φ (t, x)) ∂GKEK.gibbs U ε ∂volume) :=
      adjointRepComparisonLeftIntegral hd U γ ε T hγ hε hLip u κ ψ hψ
    _ ≤ ∫ t in Ioo 0 T, ∫ x, g (t, x) * φ (t, x)
        ∂GKEK.gibbs U ε ∂volume := hweak
    _ = _ := by
      simpa [φ] using (adjointRepComparisonSourceIntegral U ε T hU g ψ).symm

private theorem adjointRepSupersolutionToForward {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ)
    (h : GKEK.IsKineticCauchySupersolution .adjoint U γ ε T f g κ u) :
    GKEK.IsKineticCauchySupersolution .forward U γ ε T
      (fun x => f (GKEK.momentumReflection x))
      (fun z => g (z.1, GKEK.momentumReflection z.2))
      (fun x => κ (GKEK.momentumReflection x))
      (fun t x => u t (GKEK.momentumReflection x)) := by
  have hU := hLip.continuous.measurable
  refine ⟨adjointRepComparisonAdmissibleReflection U ε T hU f g κ u h.1, ?_⟩
  intro ψ hψ hψD hψnonneg
  let φ : ℝ × Phase d → ℝ := fun z => ψ (z.1, GKEK.momentumReflection z.2)
  have hφ : GKEK.IsSmoothCompactTimePhaseTest φ := adjointRepTimeReflectionTest ψ hψ
  have hφD : tsupport φ ⊆ Ioo 0 T ×ˢ (Set.univ : Set (Phase d)) :=
    adjointRepOpenStripTest ψ hψ hψD
  have hφnonneg : ∀ z, 0 ≤ φ z := by
    intro z
    exact hψnonneg (adjointRepTimeReflectionHomeomorph d z)
  have hweak := h.2 φ hφ hφD hφnonneg
  calc
    _ = (∫ t in Ioo 0 T, ∫ x,
        u t x * (-GKEK.dT φ (t, x) - GKEK.generator U γ ε φ (t, x) +
          κ x * φ (t, x)) ∂GKEK.gibbs U ε ∂volume) :=
      adjointRepComparisonLeftIntegral hd U γ ε T hγ hε hLip u κ ψ hψ
    _ ≥ ∫ t in Ioo 0 T, ∫ x, g (t, x) * φ (t, x)
        ∂GKEK.gibbs U ε ∂volume := hweak
    _ = _ := by
      simpa [φ] using (adjointRepComparisonSourceIntegral U ε T hU g ψ).symm

private theorem adjointRepSolutionToForward {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q) (hConf : QuadraticallyConfined U)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ)
    (h : GKEK.IsKineticCauchySolution .adjoint U γ ε T f g κ u) :
    GKEK.IsKineticCauchySolution .forward U γ ε T
      (fun x => f (GKEK.momentumReflection x))
      (fun z => g (z.1, GKEK.momentumReflection z.2))
      (fun x => κ (GKEK.momentumReflection x))
      (fun t x => u t (GKEK.momentumReflection x)) := by
  rcases kineticAdjointTransfer hd U γ ε hγ hε with
    ⟨_basic, _stationary, _parabolic, _gradient, hSolution, _special⟩
  exact (hSolution T h.data.1 hLip hU0 hConf f g κ u).mpr h

private theorem adjointRepLpNormSqrt {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal = Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  rw [toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (p := (2 : ℝ≥0∞))
      (by norm_num) (by simp) hf.aestronglyMeasurable,
    Real.sqrt_eq_rpow]
  congr 1
  · apply integral_congr_ae
    filter_upwards [] with x
    simp [Real.norm_eq_abs]
  · norm_num

/-- The adjoint and representatives step in the proof of Lemma (ca:lem:pde-kinetic-evolution).
Transfer the finite-strip conclusions by momentum reflection and identify force representatives
through their almost-everywhere agreement. -/
theorem pdeKineticEvolutionAdjointAndRepresentatives {d : ℕ} (hd : 1 ≤ d) (U : Pos d → ℝ) (γ
  ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hLip : LocallyLipschitz U) : (∀ direction :
  GKEK.KineticOperatorDirection, ∀ D : Set (Phase d), IsOpen D → ∀ w r : Phase d → ℝ,
  WeakNegativeGeneratorEquationWithForceOn direction D (gradient U) γ ε w r ↔
  GKEK.WeakNegativeGeneratorEquationOn direction D U γ ε w r) ∧ (∀ (direction :
  GKEK.KineticOperatorDirection) (F F' : Pos d → Pos d), Measurable F → Measurable F' → (∀ K :
  Set (Pos d), IsCompact K → EssentiallyBoundedVectorOn volume K F) → (∀ K : Set (Pos d),
  IsCompact K → EssentiallyBoundedVectorOn volume K F') → (∀ᵐ q ∂volume, F q = gradient U q) →
  (∀ᵐ q ∂volume, F' q = gradient U q) → (∀ D w r, WeakNegativeGeneratorEquationWithForceOn
  direction D F γ ε w r ↔ WeakNegativeGeneratorEquationWithForceOn direction D F' γ ε w r) ∧ (∀
  T : ℝ, 0 < T → (hU0 : ∀ q, 0 ≤ U q) → (hConf : QuadraticallyConfined U) → ∀ (f : Phase d → ℝ)
  (g : ℝ × Phase d → ℝ) (κ₀ : Phase d → ℝ), GKEK.IsBoundedKineticCauchyData T f g κ₀ → ∀ (v : ℝ
  → Phase d → ℝ), IsKineticCauchySolutionWithForce direction U F γ ε T f g κ₀ v ↔
  IsKineticCauchySolutionWithForce direction U F' γ ε T f g κ₀ v)) ∧ (∀ direction :
  GKEK.KineticOperatorDirection, (hU0 : ∀ q, 0 ≤ U q) → (hConf : QuadraticallyConfined U) → ∀ w
  r : Phase d → ℝ, GKEK.WeakNegativeGeneratorEquationOn direction Set.univ U γ ε w r →
  EssentiallyBoundedOn volume Set.univ w → EssentiallyBoundedOn volume Set.univ r → ∃ G : Phase
  d → Pos d, HasWeakMomentumGradientOn Set.univ w G ∧ MemLp G 2 (GKEK.gibbs U ε) ∧ γ * ε * ∫ x,
  ‖G x‖^2 ∂GKEK.gibbs U ε = ∫ x, r x * w x ∂GKEK.gibbs U ε) ∧ (∀ w κ g₀ : Phase d → ℝ,
  EssentiallyBoundedOn volume Set.univ w → EssentiallyBoundedOn volume Set.univ κ → (∀ᵐ x
  ∂volume, 0 ≤ κ x) → EssentiallyBoundedOn volume Set.univ g₀ →
  GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε w (fun x => g₀ x - κ x * w x) →
  ∀ T : ℝ, 0 < T → (hU0 : ∀ q, 0 ≤ U q) → (hConf : QuadraticallyConfined U) →
  GKEK.IsKineticCauchySolution .adjoint U γ ε T w (fun z => g₀ z.2) κ (fun _ x => w x)) ∧ (∀ T
  : ℝ, 0 < T → (hU0 : ∀ q, 0 ≤ U q) → (hConf : QuadraticallyConfined U) → ∀ (F : Pos d → Pos
  d), Measurable F → (∀ K : Set (Pos d), IsCompact K → EssentiallyBoundedVectorOn volume K F) →
  (∀ᵐ q ∂volume, F q = gradient U q) → ∀ (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ₀ : Phase d
  → ℝ), GKEK.IsBoundedKineticCauchyData T f g κ₀ → ∀ (direction :
  GKEK.KineticOperatorDirection) (v : ℝ → Phase d → ℝ), IsKineticCauchySolutionWithForce
  direction U F γ ε T f g κ₀ v ↔ GKEK.IsKineticCauchySolution direction U γ ε T f g κ₀ v) ∧ (∀
  T : ℝ, (hT : 0 < T) → (hU0 : ∀ q, 0 ≤ U q) → (hConf : QuadraticallyConfined U) → ∀ f : Phase
  d → ℝ, ∀ g : ℝ × Phase d → ℝ, ∀ κ : Phase d → ℝ, GKEK.IsBoundedKineticCauchyData T f g κ → ∀
  direction : GKEK.KineticOperatorDirection, ∃ u : ℝ → Phase d → ℝ, ∃ G H : ℝ × Phase d → Pos
  d, ∃ uCont : ℝ × Phase d → ℝ, GKEK.IsKineticCauchySolution direction U γ ε T f g κ u ∧
  GKEK.IsKineticCauchySolution (if direction = .forward then .adjoint else .forward) U γ ε T
  (fun x => f (GKEK.momentumReflection x)) (fun z => g (z.1,GKEK.momentumReflection z.2)) (fun
  x => κ (GKEK.momentumReflection x)) (fun t x => u t (GKEK.momentumReflection x)) ∧ MemLp G 2
  ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) ∧ GKEK.HasWeakMomentumGradientSpacetimeOn
  (Ioo 0 T ×ˢ Set.univ) (Function.uncurry u) G ∧ MemLp H 2 ((volume.restrict (Ioo 0 T)).prod
  (GKEK.gibbs U ε)) ∧ GKEK.HasWeakMomentumGradientSpacetimeOn (Ioo 0 T ×ˢ Set.univ) (fun z => u
  z.1 (GKEK.momentumReflection z.2)) H ∧ (∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U
  ε)), H z = -G (z.1,GKEK.momentumReflection z.2)) ∧ (∀ t, t ∈ Icc 0 T → (1 / 2) * ∫ x, (u t
  x)^2 ∂GKEK.gibbs U ε + ∫ s in Ioo 0 t, (γ * ε * ∫ x, ‖G (s,x)‖^2 ∂GKEK.gibbs U ε + ∫ x, κ x *
  (u s x)^2 ∂GKEK.gibbs U ε) ∂volume = (1 / 2) * ∫ x, f x^2 ∂GKEK.gibbs U ε + ∫ s in Ioo 0 t, ∫
  x, g (s,x) * u s x ∂GKEK.gibbs U ε ∂volume) ∧ (∀ t, t ∈ Icc 0 T → ∀ᵐ x ∂GKEK.gibbs U ε, |u t
  x| ≤ (eLpNorm f ⊤ volume).toReal + t * (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod
  volume)).toReal) ∧ (∀ t, t ∈ Icc 0 T → (1 / 2) * ∫ x, (u t (GKEK.momentumReflection x))^2
  ∂GKEK.gibbs U ε + ∫ s in Ioo 0 t, (γ * ε * ∫ x, ‖H (s,x)‖^2 ∂GKEK.gibbs U ε + ∫ x, κ
  (GKEK.momentumReflection x) * (u s (GKEK.momentumReflection x))^2 ∂GKEK.gibbs U ε) ∂volume =
  (1 / 2) * ∫ x, (f (GKEK.momentumReflection x))^2 ∂GKEK.gibbs U ε + ∫ s in Ioo 0 t, ∫ x, g
  (s,(GKEK.momentumReflection x)) * u s (GKEK.momentumReflection x) ∂GKEK.gibbs U ε ∂volume) ∧
  (∀ t, t ∈ Icc 0 T → ∀ᵐ x ∂GKEK.gibbs U ε, |u t (GKEK.momentumReflection x)| ≤ (eLpNorm (fun x
  => f (GKEK.momentumReflection x)) ⊤ volume).toReal + t * (eLpNorm (fun z => g
  (z.1,GKEK.momentumReflection z.2)) ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal) ∧
  GKEK.KineticL2ContinuousOnStrip U ε T u ∧ (ContinuousOn uCont (Ioc 0 T ×ˢ Set.univ) ∧ (∀ t, 0
  < t → t ≤ T → (fun x => uCont (t,x)) =ᵐ[volume] u t) ∧ ∀ a b : ℝ, 0 < a → a < b → b ≤ T → ∀ K
  : Set (Phase d), IsCompact K → ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ z z', z.1 ∈ Icc a b → z'.1 ∈ Icc
  a b → z.2 ∈ K → z'.2 ∈ K → |uCont z-uCont z'| ≤ C * ‖z-z'‖^α)) ∧ (∀ T : ℝ, 0 < T → (hU0 : ∀
  q, 0 ≤ U q) → (hConf : QuadraticallyConfined U) → ∀ (κ : Phase d → ℝ) (f₁ f₂ : Phase d → ℝ)
  (g₁ g₂ : ℝ × Phase d → ℝ) (u₁ u₂ : ℝ → Phase d → ℝ), GKEK.IsKineticCauchySubsolution .adjoint
  U γ ε T f₁ g₁ κ u₁ → GKEK.IsKineticCauchySupersolution .adjoint U γ ε T f₂ g₂ κ u₂ → (∀ᵐ x
  ∂GKEK.gibbs U ε, f₁ x ≤ f₂ x) → (∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)),
  g₁ z ≤ g₂ z) → ∀ t, t ∈ Icc 0 T → u₁ t ≤ᵐ[GKEK.gibbs U ε] u₂ t) ∧ (∀ T : ℝ, 0 < T → (hU0 : ∀
  q, 0 ≤ U q) → (hConf : QuadraticallyConfined U) → ∀ (κ : Phase d → ℝ) (f₁ f₂ : Phase d → ℝ)
  (g : ℝ × Phase d → ℝ) (u₁ u₂ : ℝ → Phase d → ℝ), GKEK.IsKineticCauchySolution .adjoint U γ ε
  T f₁ g κ u₁ → GKEK.IsKineticCauchySolution .adjoint U γ ε T f₂ g κ u₂ → ∀ t, t ∈ Icc 0 T →
  (eLpNorm (fun x => max (u₁ t x - u₂ t x) 0) 2 (GKEK.gibbs U ε)).toReal ≤ (eLpNorm (fun x =>
  max (f₁ x - f₂ x) 0) 2 (GKEK.gibbs U ε)).toReal) ∧ (∀ T : ℝ, 0 < T → (hU0 : ∀ q, 0 ≤ U q) →
  (hConf : QuadraticallyConfined U) → ∀ (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d →
  ℝ), GKEK.IsBoundedKineticCauchyData T f g κ → ∀ (u v : ℝ → Phase d → ℝ),
  GKEK.IsKineticCauchySolution .adjoint U γ ε T f g κ u → GKEK.IsKineticCauchySolution .adjoint
  U γ ε T f g κ v → ∀ t, t ∈ Icc 0 T → u t =ᵐ[GKEK.gibbs U ε] v t) := by
  classical
  refine ⟨?_, ?_⟩
  · intro direction D hD w r
    cases direction <;> simp [WeakNegativeGeneratorEquationWithForceOn,
      GKEK.WeakNegativeGeneratorEquationOn,
      spatialLebesgueAdjointWithForce,
      GKEK.phaseLebesgueAdjointFor,
      GKEK.spatialLebesgueAdjointFor,
      GKEK.spatialLebesgueAdjoint,
      GKEK.spatialLebesgueAdjointOfAdjOp]
  · refine ⟨?_, ?_⟩
    · intro direction F F' _hF _hF' _hFb _hF'b hFgrad hF'grad
      have hFF : F =ᵐ[volume] F' := by
        filter_upwards [hFgrad, hF'grad] with q hq hq'
        exact hq.trans hq'.symm
      have hphase := adjointRepPhaseForceAE hFF
      have hAC : GKEK.gibbs U ε ≪ volume := by
        dsimp [GKEK.gibbs]
        exact withDensity_absolutelyContinuous volume _
      have hGibbs := hphase.filter_mono hAC.ae_le
      refine ⟨?_, ?_⟩
      · intro D w r
        exact adjointRepWeakForceCongr direction D F F' γ ε w r hFF
      · intro T hT hU0 hConf f g κ hData v
        exact adjointRepCauchyForceCongr direction U F F' γ ε T f g κ v hGibbs
    · refine ⟨?_, ?_⟩
      · intro direction hU0 hConf w r hw hwBound hrBound
        exact adjointRepStationaryEnergy hd U γ ε hγ hε hLip hU0 hConf
          direction w r hw hwBound hrBound
      · refine ⟨?_, ?_⟩
        · intro w κ g₀ hwb hκb hκnonneg hg₀b hstat T hT hU0 hConf
          exact adjointRepStationaryAsCauchy hd U γ ε T hγ hε hT hLip hU0 hConf
            κ w g₀ hκb hκnonneg hwb hg₀b hstat
        · refine ⟨?_, ?_⟩
          · intro T hT hU0 hConf F hF hFb hFgrad f g κ₀ hData direction v
            have hphase := adjointRepPhaseForceAE hFgrad
            have hAC : GKEK.gibbs U ε ≪ volume := by
              dsimp [GKEK.gibbs]
              exact withDensity_absolutelyContinuous volume _
            have hGibbs := hphase.filter_mono hAC.ae_le
            exact adjointRepCanonicalForceEquiv direction U F γ ε T f g κ₀ v hGibbs
          · refine ⟨?_, ?_⟩
            · intro T hT hU0 hConf f g κ hdata direction
              have hUmeas : Measurable U := hLip.continuous.measurable
              cases direction with
              | forward =>
                  obtain ⟨u, G, uCont, hu, hGmem, hG, henergy, hbound,
                    hL2, huCont, huContAE, huHolder⟩ :=
                    adjointRepForwardStripPackage hd U γ ε T hγ hε hT
                      hLip hU0 hConf f g κ hdata
                  obtain ⟨H, hH, hHmem, hHpoint⟩ :=
                    adjointRepReflectedWeakGradientPackage U ε T hUmeas
                      (Function.uncurry u) G hG hGmem
                  have hTransfer := kineticAdjointTransfer hd U γ ε hγ hε
                  rcases hTransfer with ⟨_basic, _stationary, _parabolic,
                    _gradient, hSolution, _special⟩
                  have hReflectSolution := hSolution T hT hLip hU0 hConf
                    (fun x => f (GKEK.momentumReflection x))
                    (fun z => g (z.1, GKEK.momentumReflection z.2))
                    (fun x => κ (GKEK.momentumReflection x))
                    (fun t x => u t (GKEK.momentumReflection x))
                  have hAdjointReflect : IsKineticCauchySolution .adjoint U γ ε T
                      (fun x => f (GKEK.momentumReflection x))
                      (fun z => g (z.1, GKEK.momentumReflection z.2))
                      (fun x => κ (GKEK.momentumReflection x))
                      (fun t x => u t (GKEK.momentumReflection x)) := by
                    apply hReflectSolution.mp
                    simpa [adjointRepReflection_involutive] using hu
                  have hRefEnergy := adjointRepForwardReflectedEnergy
                    U γ ε T hUmeas f g κ u G henergy
                  have hRefEnergy' : ∀ t, t ∈ Icc 0 T →
                      (1 / 2) * ∫ x, (u t (GKEK.momentumReflection x)) ^ 2
                          ∂GKEK.gibbs U ε +
                        ∫ s in Ioo 0 t,
                          (γ * ε * ∫ x, ‖H (s, x)‖ ^ 2 ∂GKEK.gibbs U ε +
                            ∫ x, κ (GKEK.momentumReflection x) *
                              (u s (GKEK.momentumReflection x)) ^ 2
                              ∂GKEK.gibbs U ε) ∂volume =
                      (1 / 2) * ∫ x, (f (GKEK.momentumReflection x)) ^ 2
                          ∂GKEK.gibbs U ε +
                        ∫ s in Ioo 0 t, ∫ x,
                          g (s, GKEK.momentumReflection x) *
                            u s (GKEK.momentumReflection x)
                            ∂GKEK.gibbs U ε ∂volume := by
                    intro t ht
                    simpa [hHpoint] using hRefEnergy t ht
                  have hRefBound := adjointRepReflectedAffineBound
                    U ε T hUmeas f g κ hdata u hbound
                  have hHrel : ∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod
                      (GKEK.gibbs U ε)),
                      H z = -G (z.1, GKEK.momentumReflection z.2) :=
                    ae_of_all _ hHpoint
                  refine ⟨u, G, H, uCont, ?_⟩
                  refine ⟨hu, ?_⟩
                  refine ⟨hAdjointReflect, ?_⟩
                  refine ⟨hGmem, ?_⟩
                  refine ⟨hG, ?_⟩
                  refine ⟨hHmem, ?_⟩
                  refine ⟨hH, ?_⟩
                  refine ⟨hHrel, ?_⟩
                  refine ⟨henergy, ?_⟩
                  refine ⟨hbound, ?_⟩
                  refine ⟨hRefEnergy', ?_⟩
                  refine ⟨hRefBound, ?_⟩
                  refine ⟨hL2, ?_⟩
                  exact ⟨huCont, huContAE, huHolder⟩
              | adjoint =>
                  have hdataR := adjointRepReflectedData T f g κ hdata
                  obtain ⟨v, F, vCont, hv, hFmem, hF, henergy, hbound,
                    hL2, hvCont, hvContAE, hvHolder⟩ :=
                    adjointRepForwardStripPackage hd U γ ε T hγ hε hT
                      hLip hU0 hConf
                      (fun x => f (GKEK.momentumReflection x))
                      (fun z => g (z.1, GKEK.momentumReflection z.2))
                      (fun x => κ (GKEK.momentumReflection x)) hdataR
                  let u : ℝ → Phase d → ℝ := fun t x =>
                    v t (GKEK.momentumReflection x)
                  obtain ⟨G, hG, hGmem, hGpoint⟩ :=
                    adjointRepReflectedWeakGradientPackage U ε T hUmeas
                      (Function.uncurry v) F hF hFmem
                  have hTransfer := kineticAdjointTransfer hd U γ ε hγ hε
                  rcases hTransfer with ⟨_basic, _stationary, _parabolic,
                    _gradient, hSolution, _special⟩
                  have hReflectSolution := hSolution T hT hLip hU0 hConf f g κ u
                  have hAdjoint : IsKineticCauchySolution .adjoint U γ ε T f g κ u :=
                    hReflectSolution.mp (by
                      simpa [u, adjointRepReflection_involutive] using hv)
                  have hAdjointEnergy := adjointRepAdjointEnergyFromReflectedForward
                    U γ ε T hUmeas f g κ v F henergy
                  have hAdjointBound := adjointRepReflectedAffineBound
                    U ε T hUmeas
                    (fun x => f (GKEK.momentumReflection x))
                    (fun z => g (z.1, GKEK.momentumReflection z.2))
                    (fun x => κ (GKEK.momentumReflection x)) hdataR v hbound
                  have hAdjointBound' : ∀ t, t ∈ Icc 0 T →
                      ∀ᵐ x ∂GKEK.gibbs U ε,
                        |u t x| ≤ (eLpNorm f ∞ volume).toReal +
                          t * (eLpNorm g ∞
                            ((volume.restrict (Ioo 0 T)).prod volume)).toReal := by
                    intro t ht
                    simpa [u, adjointRepReflection_involutive] using hAdjointBound t ht
                  obtain ⟨uCont, huCont, huContRefAE, huHolder⟩ :=
                    adjointRepReflectedHolder T vCont hvCont hvHolder
                  have hvol := adjointRepReflectionVolumePreserving (d := d)
                  have huContAE : ∀ t, 0 < t → t ≤ T →
                      (fun x => uCont (t, x)) =ᵐ[volume] u t := by
                    intro t ht htT
                    have hcomp : (fun x => vCont (t, GKEK.momentumReflection x)) =ᵐ[
                        volume] u t := by
                      filter_upwards [hvol.quasiMeasurePreserving.ae
                        (hvContAE t ht htT)] with x hx
                      simpa [u] using hx
                    exact (huContRefAE t ht htT).trans hcomp
                  have hAdjointReflectedEnergy : ∀ t, t ∈ Icc 0 T →
                      (1 / 2) * ∫ x, (u t (GKEK.momentumReflection x)) ^ 2
                          ∂GKEK.gibbs U ε +
                        ∫ s in Ioo 0 t,
                          (γ * ε * ∫ x, ‖F (s, x)‖ ^ 2 ∂GKEK.gibbs U ε +
                            ∫ x, κ (GKEK.momentumReflection x) *
                              (u s (GKEK.momentumReflection x)) ^ 2
                              ∂GKEK.gibbs U ε) ∂volume =
                      (1 / 2) * ∫ x, (f (GKEK.momentumReflection x)) ^ 2
                          ∂GKEK.gibbs U ε +
                        ∫ s in Ioo 0 t, ∫ x,
                          g (s, GKEK.momentumReflection x) *
                            u s (GKEK.momentumReflection x)
                            ∂GKEK.gibbs U ε ∂volume := by
                    intro t ht
                    simpa [u, adjointRepReflection_involutive] using henergy t ht
                  have hAdjointReflectedBound : ∀ t, t ∈ Icc 0 T →
                      ∀ᵐ x ∂GKEK.gibbs U ε,
                        |u t (GKEK.momentumReflection x)| ≤
                          (eLpNorm (fun x => f (GKEK.momentumReflection x)) ∞
                            volume).toReal +
                            t * (eLpNorm (fun z => g (z.1,
                              GKEK.momentumReflection z.2)) ∞
                              ((volume.restrict (Ioo 0 T)).prod volume)).toReal := by
                    intro t ht
                    simpa [u, adjointRepReflection_involutive] using hbound t ht
                  have hAdjointEnergy' : ∀ t, t ∈ Icc 0 T →
                      (1 / 2) * ∫ x, (u t x) ^ 2 ∂GKEK.gibbs U ε +
                        ∫ s in Ioo 0 t,
                          (γ * ε * ∫ x, ‖G (s, x)‖ ^ 2 ∂GKEK.gibbs U ε +
                            ∫ x, κ x * (u s x) ^ 2 ∂GKEK.gibbs U ε) ∂volume =
                      (1 / 2) * ∫ x, f x ^ 2 ∂GKEK.gibbs U ε +
                        ∫ s in Ioo 0 t, ∫ x, g (s, x) * u s x
                          ∂GKEK.gibbs U ε ∂volume := by
                    intro t ht
                    simpa [u, hGpoint, adjointRepReflection_involutive] using
                      hAdjointEnergy t ht
                  have hGTarget : GKEK.HasWeakMomentumGradientSpacetimeOn
                      (Ioo 0 T ×ˢ Set.univ)
                      (fun z => u z.1 (GKEK.momentumReflection z.2)) F := by
                    have hfun : (fun z => u z.1
                        (GKEK.momentumReflection z.2)) = Function.uncurry v := by
                      funext z
                      simp [u, Function.uncurry, adjointRepReflection_involutive]
                    rw [hfun]
                    exact hF
                  refine ⟨u, G, F, uCont, ?_⟩
                  refine ⟨hAdjoint, ?_⟩
                  refine ⟨?_, ?_⟩
                  · simpa [KineticOperatorDirection, u,
                      adjointRepReflection_involutive] using hv
                  · refine ⟨hGmem, ?_⟩
                    refine ⟨hG, ?_⟩
                    refine ⟨hFmem, ?_⟩
                    refine ⟨hGTarget, ?_⟩
                    refine ⟨?_, ?_⟩
                    · filter_upwards [] with z
                      rw [hGpoint (z.1, GKEK.momentumReflection z.2)]
                      simp [adjointRepReflection_involutive]
                    · refine ⟨hAdjointEnergy', ?_⟩
                      refine ⟨hAdjointBound', ?_⟩
                      refine ⟨hAdjointReflectedEnergy, ?_⟩
                      refine ⟨hAdjointReflectedBound, ?_⟩
                      refine ⟨adjointRepReflectedL2Continuous U ε T hUmeas v hL2, ?_⟩
                      exact ⟨huCont, huContAE, huHolder⟩
            · refine ⟨?_, ?_⟩
              · intro T hT hU0 hConf κ f₁ f₂ g₁ g₂ u₁ u₂ hu₁ hu₂ hf hg
                have hUmeas : Measurable U := hLip.continuous.measurable
                have hphase := adjointRepGibbsMeasurePreserving U ε hUmeas
                have hstrip := adjointRepWeightedStripMeasurePreserving U ε T hUmeas
                have hu₁F := adjointRepSubsolutionToForward hd U γ ε T hγ hε hLip
                  f₁ g₁ κ u₁ hu₁
                have hu₂F := adjointRepSupersolutionToForward hd U γ ε T hγ hε hLip
                  f₂ g₂ κ u₂ hu₂
                have hfR : ∀ᵐ x ∂GKEK.gibbs U ε,
                    f₁ (GKEK.momentumReflection x) ≤
                      f₂ (GKEK.momentumReflection x) := hphase.quasiMeasurePreserving.ae hf
                have hgR : ∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod
                    (GKEK.gibbs U ε)),
                    g₁ (z.1, GKEK.momentumReflection z.2) ≤
                      g₂ (z.1, GKEK.momentumReflection z.2) := by
                  simpa only [adjointRepTimeReflectionHomeomorph_apply] using
                    hstrip.quasiMeasurePreserving.ae hg
                have hcomp := pdeKineticEvolutionComparison hd U γ ε T hγ hε hT
                  hLip hU0 hConf
                  (fun x => f₁ (GKEK.momentumReflection x))
                  (fun x => f₂ (GKEK.momentumReflection x))
                  (fun z => g₁ (z.1, GKEK.momentumReflection z.2))
                  (fun z => g₂ (z.1, GKEK.momentumReflection z.2))
                  (fun x => κ (GKEK.momentumReflection x))
                  (fun t x => u₁ t (GKEK.momentumReflection x))
                  (fun t x => u₂ t (GKEK.momentumReflection x)) hu₁F hu₂F hfR hgR
                intro t ht
                have hcompR := hphase.quasiMeasurePreserving.ae (hcomp t ht)
                filter_upwards [hcompR] with x hx
                simpa [adjointRepReflection_involutive] using hx
              · refine ⟨?_, ?_⟩
                · intro T hT hU0 hConf κ f₁ f₂ g u₁ u₂ hu₁ hu₂
                  have hUmeas : Measurable U := hLip.continuous.measurable
                  let f₁R : Phase d → ℝ := fun x => f₁ (GKEK.momentumReflection x)
                  let f₂R : Phase d → ℝ := fun x => f₂ (GKEK.momentumReflection x)
                  let gR : ℝ × Phase d → ℝ := fun z =>
                    g (z.1, GKEK.momentumReflection z.2)
                  let κR : Phase d → ℝ := fun x => κ (GKEK.momentumReflection x)
                  let u₁R : ℝ → Phase d → ℝ := fun t x =>
                    u₁ t (GKEK.momentumReflection x)
                  let u₂R : ℝ → Phase d → ℝ := fun t x =>
                    u₂ t (GKEK.momentumReflection x)
                  have hu₁F := adjointRepSolutionToForward hd U γ ε T hγ hε hLip
                    hU0 hConf f₁ g κ u₁ hu₁
                  have hu₂F := adjointRepSolutionToForward hd U γ ε T hγ hε hLip
                    hU0 hConf f₂ g κ u₂ hu₂
                  rcases hu₁F.graph with ⟨G₁, _, _, hG₁⟩
                  rcases hu₂F.graph with ⟨G₂, _, _, hG₂⟩
                  obtain ⟨Gplus, _hGplus, _hGplusAE, hEnergy⟩ :=
                    pdeKineticEvolutionPositivePartEnergy hd U γ ε T hγ hε hT
                      hLip hU0 hConf f₁R f₂R gR gR κR u₁R u₂R G₁ G₂ hu₁F hu₂F
                      hG₁ hG₂
                  have hphase := adjointRepGibbsMeasurePreserving U ε hUmeas
                  have hphaseEmb := (adjointRepReflectionHomeomorph d).measurableEmbedding
                  intro t ht
                  let p : Phase d → ℝ := fun x => max (u₁ t x - u₂ t x) 0
                  let p₀ : Phase d → ℝ := fun x => max (f₁ x - f₂ x) 0
                  let pR : Phase d → ℝ := fun x =>
                    max (u₁R t x - u₂R t x) 0
                  let p₀R : Phase d → ℝ := fun x => max (f₁R x - f₂R x) 0
                  have hDiss : 0 ≤ γ * ε *
                      ∫ s in Ioo 0 t, ∫ x, ‖Gplus (s, x)‖ ^ 2
                        ∂GKEK.gibbs U ε ∂volume := by
                    apply mul_nonneg (mul_nonneg hγ.le hε.le)
                    exact integral_nonneg fun s => integral_nonneg fun x => sq_nonneg _
                  have hκAE : ∀ᵐ x ∂GKEK.gibbs U ε, 0 ≤ κR x := by
                    have hAC : GKEK.gibbs U ε ≪ volume := by
                      dsimp [GKEK.gibbs]
                      exact withDensity_absolutelyContinuous volume _
                    exact hAC.ae_le hu₁F.data.2.2.2.2
                  have hAbs : 0 ≤ ∫ s in Ioo 0 t, ∫ x,
                      κR x * max (u₁R s x - u₂R s x) 0 ^ 2
                        ∂GKEK.gibbs U ε ∂volume := by
                    apply integral_nonneg
                    intro s
                    apply integral_nonneg_of_ae
                    filter_upwards [hκAE] with x hx
                    exact mul_nonneg hx (sq_nonneg _)
                  have hEnergyClean :
                      (1 / 2) * ∫ x, max (u₁R t x - u₂R t x) 0 ^ 2
                          ∂GKEK.gibbs U ε +
                        γ * ε * ∫ s in Ioo 0 t, ∫ x, ‖Gplus (s, x)‖ ^ 2
                          ∂GKEK.gibbs U ε ∂volume +
                        ∫ s in Ioo 0 t, ∫ x,
                          κR x * max (u₁R s x - u₂R s x) 0 ^ 2
                            ∂GKEK.gibbs U ε ∂volume ≤
                      (1 / 2) * ∫ x, max (f₁R x - f₂R x) 0 ^ 2
                          ∂GKEK.gibbs U ε := by
                    simpa [gR] using hEnergy t ht
                  have hIntR :
                      ∫ x, max (u₁R t x - u₂R t x) 0 ^ 2
                          ∂GKEK.gibbs U ε ≤
                      ∫ x, max (f₁R x - f₂R x) 0 ^ 2 ∂GKEK.gibbs U ε := by
                    nlinarith [hEnergyClean, hDiss, hAbs]
                  have hIntEq :
                      ∫ x, pR x ^ 2 ∂GKEK.gibbs U ε =
                        ∫ x, p x ^ 2 ∂GKEK.gibbs U ε := by
                    have heq := hphase.integral_comp hphaseEmb (fun x => p x ^ 2)
                    simpa [pR, p, u₁R, u₂R, adjointRepReflection_involutive] using heq
                  have hInt₀Eq :
                      ∫ x, p₀R x ^ 2 ∂GKEK.gibbs U ε =
                        ∫ x, p₀ x ^ 2 ∂GKEK.gibbs U ε := by
                    have heq := hphase.integral_comp hphaseEmb (fun x => p₀ x ^ 2)
                    simpa [p₀R, p₀, f₁R, f₂R,
                      adjointRepReflection_involutive] using heq
                  have hInt :
                      ∫ x, p x ^ 2 ∂GKEK.gibbs U ε ≤
                        ∫ x, p₀ x ^ 2 ∂GKEK.gibbs U ε := by
                    calc
                      _ = ∫ x, pR x ^ 2 ∂GKEK.gibbs U ε := hIntEq.symm
                      _ ≤ ∫ x, p₀R x ^ 2 ∂GKEK.gibbs U ε := by
                        simpa [pR, p₀R] using hIntR
                      _ = ∫ x, p₀ x ^ 2 ∂GKEK.gibbs U ε := hInt₀Eq
                  have hDiffMem : MemLp (fun x => u₁ t x - u₂ t x) 2
                      (GKEK.gibbs U ε) :=
                    (hu₁.slice_L2 t ht).sub (hu₂.slice_L2 t ht)
                  have hpMem : MemLp p 2 (GKEK.gibbs U ε) := by
                    apply hDiffMem.of_le
                      ((continuous_id.max continuous_const).comp_aestronglyMeasurable
                        hDiffMem.aestronglyMeasurable)
                    filter_upwards [] with x
                    change ‖max (u₁ t x - u₂ t x) 0‖ ≤
                      ‖u₁ t x - u₂ t x‖
                    rw [Real.norm_eq_abs, Real.norm_eq_abs]
                    by_cases hx : 0 ≤ u₁ t x - u₂ t x
                    · rw [max_eq_left hx]
                    · rw [max_eq_right (le_of_not_ge hx)]
                      simp
                  have hF₁mem : MemLp f₁ 2 (GKEK.gibbs U ε) := by
                    exact (memLp_congr_ae hu₁.initial.symm).2
                      (hu₁.slice_L2 0 ⟨le_rfl, hT.le⟩)
                  have hF₂mem : MemLp f₂ 2 (GKEK.gibbs U ε) := by
                    exact (memLp_congr_ae hu₂.initial.symm).2
                      (hu₂.slice_L2 0 ⟨le_rfl, hT.le⟩)
                  have hp₀Mem : MemLp p₀ 2 (GKEK.gibbs U ε) := by
                    have hdiff := hF₁mem.sub hF₂mem
                    apply hdiff.of_le
                      ((continuous_id.max continuous_const).comp_aestronglyMeasurable
                        hdiff.aestronglyMeasurable)
                    filter_upwards [] with x
                    change ‖max (f₁ x - f₂ x) 0‖ ≤ ‖f₁ x - f₂ x‖
                    rw [Real.norm_eq_abs, Real.norm_eq_abs]
                    by_cases hx : 0 ≤ f₁ x - f₂ x
                    · rw [max_eq_left hx]
                    · rw [max_eq_right (le_of_not_ge hx)]
                      simp
                  rw [adjointRepLpNormSqrt _ p hpMem,
                    adjointRepLpNormSqrt _ p₀ hp₀Mem]
                  exact Real.sqrt_le_sqrt hInt
                · intro T hT hU0 hConf f g κ hdata u v hu hv
                  have hUmeas : Measurable U := hLip.continuous.measurable
                  have huF := adjointRepSolutionToForward hd U γ ε T hγ hε hLip
                    hU0 hConf f g κ u hu
                  have hvF := adjointRepSolutionToForward hd U γ ε T hγ hε hLip
                    hU0 hConf f g κ v hv
                  have huniq := pdeKineticEvolutionUniqueness hd U γ ε T hγ hε hT
                    hLip hU0 hConf (fun x => f (GKEK.momentumReflection x))
                    (fun z => g (z.1, GKEK.momentumReflection z.2))
                    (fun x => κ (GKEK.momentumReflection x))
                    (fun t x => u t (GKEK.momentumReflection x))
                    (fun t x => v t (GKEK.momentumReflection x)) huF hvF
                  have hphase := adjointRepGibbsMeasurePreserving U ε hUmeas
                  intro t ht
                  have huniqR := hphase.quasiMeasurePreserving.ae (huniq t ht)
                  filter_upwards [huniqR] with x hx
                  simpa [adjointRepReflection_involutive] using hx

end GKEK.Internal.Cauchy

end
