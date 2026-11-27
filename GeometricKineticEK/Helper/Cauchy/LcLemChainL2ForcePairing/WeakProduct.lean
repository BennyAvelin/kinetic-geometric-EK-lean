/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra
public import GeometricKineticEK.Helper.Cauchy.LcLemChainFullSlabConvergence.PhaseMollifierGradientFormula
public import GeometricKineticEK.Helper.Cauchy.LcLemChainL2ForcePairing.CutoffGradient
public import GeometricKineticEK.Helper.Cauchy.LcLemChainL2ForcePairing.MomentumLineDerivative
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Weak momentum derivative of the cutoff chain-rule product
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology
open TestFunction
open scoped ContDiff Distributions

namespace GKEK.Internal.Cauchy

private theorem lionsForcePairingSupportedLocallyMemLp {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (T : ℝ) (K : Set (Phase d)) (hK : MeasurableSet K)
    (f : ℝ × Phase d → E)
    (hf : MemLp f 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)))
    (hzero : ∀ z, z.2 ∉ K → f z = 0) :
    GKEK.LocallyMemLpOn volume
      (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) f := by
  classical
  intro L hL hLD
  let S : Set (ℝ × Phase d) := L ∩ (Set.univ ×ˢ K)
  have hSmeas : MeasurableSet S :=
    hL.measurableSet.inter (MeasurableSet.univ.prod hK)
  have hSsubset : S ⊆ Ioo 0 T ×ˢ K := by
    rintro z ⟨hzL, -, hzK⟩
    exact ⟨(hLD hzL).1, hzK⟩
  have hμeq : (volume.restrict (Ioo 0 T)).prod (volume.restrict K) =
      (volume : Measure (ℝ × Phase d)).restrict (Ioo 0 T ×ˢ K) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ (Phase d)]
  have hSle : (volume : Measure (ℝ × Phase d)).restrict S ≤
      (volume : Measure (ℝ × Phase d)).restrict (Ioo 0 T ×ˢ K) :=
    Measure.restrict_mono hSsubset le_rfl
  have hfS : MemLp f 2 ((volume : Measure (ℝ × Phase d)).restrict S) := by
    have hf' : MemLp f 2 ((volume : Measure (ℝ × Phase d)).restrict
        (Ioo 0 T ×ˢ K)) := by
      rw [← hμeq]
      exact hf
    exact hf'.mono_measure hSle
  have hind : MemLp (S.indicator f) 2 (volume : Measure (ℝ × Phase d)) :=
    (memLp_indicator_iff_restrict hSmeas.nullMeasurableSet).2 hfS
  have hindL : MemLp (S.indicator f) 2
      ((volume : Measure (ℝ × Phase d)).restrict L) :=
    hind.mono_measure Measure.restrict_le_self
  have heq : f =ᵐ[(volume : Measure (ℝ × Phase d)).restrict L] S.indicator f := by
    filter_upwards [ae_restrict_mem hL.measurableSet] with z hzL
    by_cases hzK : z.2 ∈ K
    · have hzS : z ∈ S := ⟨hzL, Set.mem_univ _, hzK⟩
      simp [S, hzS]
    · simp [S, hzK, hzero z hzK]
  exact (memLp_congr_ae heq).2 hindL

private theorem lionsForcePairingLocallyMemLpToLocallyIntegrable {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Set (ℝ × Phase d)) (hD : IsOpen D) (f : ℝ × Phase d → E)
    (hf : GKEK.LocallyMemLpOn volume D f) :
    LocallyIntegrableOn f D (volume.prod volume) := by
  rw [locallyIntegrableOn_iff hD.isLocallyClosed]
  intro L hLD hL
  have hfinite : IsFiniteMeasure ((volume : Measure (ℝ × Phase d)).restrict L) :=
    isFiniteMeasure_restrict.mpr hL.measure_ne_top
  exact @MeasureTheory.MemLp.integrable (ℝ × Phase d) E _ _ inferInstance inferInstance
    2 (by norm_num) f hfinite (hf L hL hLD)

private theorem lionsForcePairingPartialEqLineDeriv {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (i : Fin d)
    (z : ℝ × Phase d) :
    GKEK.spacetimeMomentumPartial ψ i z =
      lineDeriv ℝ ψ z (0, Phase.mk 0 (EuclideanSpace.single i 1)) := by
  let e : Pos d := EuclideanSpace.single i 1
  let slice : Pos d → ℝ := fun p => ψ (z.1, Phase.mk z.2.q p)
  let direction : ℝ × Phase d := (0, Phase.mk 0 e)
  have hphase : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk z.2.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hmap : ContDiff ℝ ∞ (fun p : Pos d => (z.1, Phase.mk z.2.q p)) :=
    contDiff_const.prodMk hphase
  have hsliceCD : ContDiff ℝ ∞ slice := hψ.comp hmap
  have hslice : DifferentiableAt ℝ slice z.2.p :=
    (hsliceCD.differentiable (by simp)).differentiableAt
  have hcurve : HasDerivAt (fun t : ℝ => z.2.p + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z.2.p
  have hslice0 : z.2.p + (0 : ℝ) • e = z.2.p := by simp
  have hslice' : DifferentiableAt ℝ slice (z.2.p + (0 : ℝ) • e) := by
    simpa only [hslice0] using hslice
  have hcomp := hslice'.hasFDerivAt.comp_hasDerivAt 0 hcurve
  have hpath (t : ℝ) :
      z + t • direction = (z.1, Phase.mk z.2.q (z.2.p + t • e)) := by
    apply Prod.ext
    · simp [direction]
    · apply (WithLp.equiv 2 (Pos d × Pos d)).injective
      apply Prod.ext <;>
        simp [direction, Phase.mk, Phase.q, Phase.p, e, WithLp.ofLp_add, WithLp.ofLp_smul]
  have hline : HasDerivAt (fun t : ℝ => ψ (z + t • direction))
      (fderiv ℝ slice z.2.p e) 0 := by
    convert hcomp using 1
    · funext t
      exact congrArg ψ (hpath t)
    · simp
  change fderiv ℝ slice z.2.p e = _
  rw [← hline.deriv]
  rfl

set_option linter.style.haveILetI false in
private theorem lionsForcePairingPhaseVolumeIsAddHaar {d : ℕ} :
    MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure (Phase d)) := by
  letI instCauchyLionsWeakProductPosHaar :
      MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure (Pos d)) := by infer_instance
  letI instCauchyLionsWeakProductPosProdHaar :
      MeasureTheory.Measure.IsAddHaarMeasure
        ((volume : Measure (Pos d)).prod (volume : Measure (Pos d))) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  letI instCauchyLionsWeakProductProductVolumeHaar :
      MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure (Pos d × Pos d)) := by
    simpa only [← Measure.volume_eq_prod] using instCauchyLionsWeakProductPosProdHaar
  have hmp : MeasurePreserving (WithLp.toLp 2) (volume.prod volume)
      (volume : Measure (Phase d)) := by
    change MeasurePreserving (WithLp.toLp 2)
      (volume : Measure (Pos d × Pos d)) volume
    simpa only [← Measure.volume_eq_prod] using
      (WithLp.volume_preserving_toLp (Pos d) (Pos d))
  rw [← hmp.map_eq]
  change ((volume : Measure (Pos d × Pos d)).map (WithLp.toLp 2)).IsAddHaarMeasure
  have he : (WithLp.toLp 2 : Pos d × Pos d → Phase d) =
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm := by
    funext x
    rfl
  rw [he]
  exact ContinuousLinearEquiv.isAddHaarMeasure_map
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm)
    (volume : Measure (Pos d × Pos d))

set_option linter.style.haveILetI false
/-- The L² force pairing step in the proof of the initial-value chain rule for the L² weak class.
The cutoff chain-rule product has the displayed weak momentum gradient on the open time slab. -/
theorem lionsForcePairingWeakProduct {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε)
    (χ : Phase d → ℝ) (hχ : ContDiff ℝ 1 χ)
    (K : Set (Phase d)) (hK : MeasurableSet K) (hχK : tsupport χ ⊆ K)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {r : ℝ // 0 < r}) (u : ℝ × Phase d → ℝ)
    (hu : LocallyIntegrableOn u
      (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) (volume.prod volume)) :
    let μ := (volume.restrict (Ioo 0 T)).prod (volume.restrict K)
    let v : ℝ × Phase d → ℝ := fun z => spacetimePhaseMollify φ δ u z.1 z.2
    let w : ℝ × Phase d → ℝ := fun z =>
      χ z.2 * deriv β (v z) * GKEK.gibbsDensity U ε z.2
    let Q : ℝ × Phase d → Pos d := fun z =>
      (χ z.2 * GKEK.gibbsDensity U ε z.2 * deriv (deriv β) (v z)) •
          GKEK.gradP v z +
        (deriv β (v z) * GKEK.gibbsDensity U ε z.2) •
          GKEK.gradP (fun y => χ y.2) z -
        (ε⁻¹ * χ z.2 * deriv β (v z) * GKEK.gibbsDensity U ε z.2) • z.2.p
    MemLp w 2 μ → MemLp Q 2 μ →
      GKEK.HasWeakMomentumGradientSpacetimeOn
        (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) w Q := by
  classical
  intro μTarget vTarget wTarget QTarget hw hQ
  let D : Set (ℝ × Phase d) := Ioo 0 T ×ˢ (Set.univ : Set (Phase d))
  let μK : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (volume.restrict K)
  let v : ℝ × Phase d → ℝ := fun z => spacetimePhaseMollify φ δ u z.1 z.2
  let w : ℝ × Phase d → ℝ := fun z =>
    χ z.2 * deriv β (v z) * GKEK.gibbsDensity U ε z.2
  let Q : ℝ × Phase d → Pos d := fun z =>
    (χ z.2 * GKEK.gibbsDensity U ε z.2 * deriv (deriv β) (v z)) •
        GKEK.gradP v z +
      (deriv β (v z) * GKEK.gibbsDensity U ε z.2) •
        GKEK.gradP (fun y => χ y.2) z -
      (ε⁻¹ * χ z.2 * deriv β (v z) * GKEK.gibbsDensity U ε z.2) • z.2.p
  change MemLp w 2 μK at hw
  change MemLp Q 2 μK at hQ
  change GKEK.HasWeakMomentumGradientSpacetimeOn D w Q
  have hD : IsOpen D := isOpen_Ioo.prod isOpen_univ
  have hw' : MemLp w 2 μK := by
    simpa [w, v, μK] using hw
  have hQ' : MemLp Q 2 μK := by
    simpa [Q, w, v, μK] using hQ
  have hgradχsupport : tsupport (fun x : Phase d =>
      GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0, x)) ⊆ K :=
    (lionsForcePairingCutoffGradient χ hχ).2.trans hχK
  have hwzero : ∀ z, z.2 ∉ K → w z = 0 := by
    intro z hz
    have hχzero : χ z.2 = 0 :=
      image_eq_zero_of_notMem_tsupport (fun ht => hz (hχK ht))
    simp [w, hχzero]
  have hQzero : ∀ z, z.2 ∉ K → Q z = 0 := by
    intro z hz
    have hχzero : χ z.2 = 0 :=
      image_eq_zero_of_notMem_tsupport (fun ht => hz (hχK ht))
    have hx : z.2 ∉ tsupport (fun x : Phase d =>
        GKEK.gradP (fun y : ℝ × Phase d => χ y.2) (0, x)) :=
      fun ht => hz (hgradχsupport ht)
    have hgradχzero : GKEK.gradP (fun y : ℝ × Phase d => χ y.2) z = 0 := by
      have hzero : (fun x : Phase d =>
          GKEK.gradP (fun y : ℝ × Phase d => χ y.2) (0, x)) z.2 = 0 :=
        @image_eq_zero_of_notMem_tsupport (Phase d) (Pos d) _ _
          (fun x => GKEK.gradP (fun y : ℝ × Phase d => χ y.2) (0, x)) z.2 hx
      have htime : GKEK.gradP (fun y : ℝ × Phase d => χ y.2) z =
          GKEK.gradP (fun y : ℝ × Phase d => χ y.2) (0, z.2) := by
        ext i
        rfl
      rw [htime]
      exact hzero
    simp [Q, hχzero, hgradχzero]
  have hwLoc : GKEK.LocallyMemLpOn volume D w :=
    lionsForcePairingSupportedLocallyMemLp T K hK w hw' hwzero
  have hQLoc : GKEK.LocallyMemLpOn volume D Q :=
    lionsForcePairingSupportedLocallyMemLp T K hK Q hQ' hQzero
  have hwInt := lionsForcePairingLocallyMemLpToLocallyIntegrable D hD w hwLoc
  have hQInt := lionsForcePairingLocallyMemLpToLocallyIntegrable D hD Q hQLoc
  have hQAEM : AEStronglyMeasurable Q (volume.restrict D) := hQInt.aestronglyMeasurable
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  have huSlice := aeLocallyIntegrableOnTimeSlice (Ioo 0 T)
    (Set.univ : Set (Phase d)) isOpen_Ioo isOpen_univ u hu
  letI instCauchyLionsWeakProductTimeSliceFst :
      QuasiMeasurePreserving Prod.fst (μt.prod (volume : Measure (Phase d))) μt :=
    Measure.quasiMeasurePreserving_fst
  have huSliceSpacetime := instCauchyLionsWeakProductTimeSliceFst.ae huSlice
  have hmeasure : μt.prod (volume : Measure (Phase d)) =
      (volume : Measure (ℝ × Phase d)).restrict D := by
    dsimp [μt, D]
    rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod ℝ (Phase d)]
  have huSliceD : ∀ᵐ z ∂(volume.restrict D),
      LocallyIntegrableOn (fun x => u (z.1, x)) (Set.univ : Set (Phase d)) volume := by
    rw [← hmeasure]
    exact huSliceSpacetime
  let wGood : ℝ × Phase d → ℝ := fun z =>
    if h : LocallyIntegrableOn (fun x => u (z.1, x))
      (Set.univ : Set (Phase d)) volume then w z else 0
  let QGood : ℝ × Phase d → Pos d := fun z =>
    if h : LocallyIntegrableOn (fun x => u (z.1, x))
      (Set.univ : Set (Phase d)) volume then Q z else 0
  have hwGoodAE : wGood =ᵐ[volume.restrict D] w := by
    filter_upwards [huSliceD] with z hz
    simp [wGood, hz]
  have hQGoodAE : QGood =ᵐ[volume.restrict D] Q := by
    filter_upwards [huSliceD] with z hz
    simp [QGood, hz]
  have hwGoodInt : LocallyIntegrableOn wGood D (volume.prod volume) :=
    hwInt.congr hwGoodAE.symm
  have hQGoodInt : LocallyIntegrableOn QGood D (volume.prod volume) :=
    hQInt.congr hQGoodAE.symm
  have hcoordInt (i : Fin d) :
      LocallyIntegrableOn (fun z => QGood z i) D (volume.prod volume) := by
    let coord : Pos d →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have h := coord.locallyIntegrableOn_comp hQGoodInt
    change LocallyIntegrableOn (fun z : ℝ × Phase d => (QGood z).ofLp i)
      D (volume.prod volume) at h
    exact h
  letI instCauchyLionsWeakProductPhaseHaar :
      MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure (Phase d)) :=
    lionsForcePairingPhaseVolumeIsAddHaar
  letI instCauchyLionsWeakProductSpacetimeHaar :
      MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure (ℝ × Phase d)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hline (i : Fin d) :
      TauCeti.HasWeakLineDerivOn (volume : Measure (ℝ × Phase d))
        ⟨D, hD⟩ wGood (fun z => QGood z i)
        (0, Phase.mk 0 (EuclideanSpace.single i 1)) := by
    apply TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt hwGoodInt (hcoordInt i)
    intro z hz
    by_cases hslice : LocallyIntegrableOn (fun x => u (z.1, x))
        (Set.univ : Set (Phase d)) volume
    · have hsliceInt : LocallyIntegrable (fun x => u (z.1, x)) volume :=
        locallyIntegrableOn_univ.mp hslice
      let f₀ : Phase d → ℝ := fun x => u (z.1, x)
      have hsmooth := lionsPhaseMollifyGradPFormula f₀ hsliceInt φ hφ δ
      let f : Phase d → ℝ := phaseMollify φ δ f₀
      have hfSmooth : ContDiff ℝ 1 f := hsmooth.1.of_le (by norm_num)
      have hprod := lionsForcePairingMomentumLineDerivative U ε hε χ hχ β hβ
        f hfSmooth z.2 i
      let e : Pos d := EuclideanSpace.single i 1
      have hphaseLine (s : ℝ) :
          Phase.mk z.2.q (z.2.p + s • e) = z.2 + s • Phase.mk 0 e := by
        apply WithLp.ofLp_injective
        apply Prod.ext <;>
          simp [e, Phase.mk, Phase.q, Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul]
      have hpoint (s : ℝ) :
          z + s • (0, Phase.mk 0 e) =
            (z.1, Phase.mk z.2.q (z.2.p + s • e)) := by
        apply Prod.ext
        · simp
        · exact (hphaseLine s).symm
      have hfv (x : Phase d) :
          spacetimePhaseMollify φ δ u z.1 x = f x := by
        rfl
      have heq :
          (fun s : ℝ => wGood (z + s • (0, Phase.mk 0 e))) =
            (fun s => χ (z.2 + s • Phase.mk 0 e) *
              deriv β (f (z.2 + s • Phase.mk 0 e)) *
              GKEK.gibbsDensity U ε (z.2 + s • Phase.mk 0 e)) := by
        funext s
        rw [hpoint s]
        rw [hphaseLine s]
        simp only [wGood, dite_eq_left hslice, w, v]
        rw [hfv]
      have hprod' := hprod.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => congrFun heq s)
      change HasDerivAt (fun s : ℝ =>
        wGood (z + s • (0, Phase.mk 0 e))) (QGood z i) 0
      convert hprod' using 1
      · have hqGood : QGood z = Q z := by simp [QGood, hslice]
        have hgradv : GKEK.gradP v z =
            GKEK.gradP (fun y : ℝ × Phase d => f y.2) (0, z.2) := by
          have hsliceEq :
              (fun p : Pos d => v (z.1, Phase.mk z.2.q p)) =
                (fun p : Pos d => f (Phase.mk z.2.q p)) := by
            funext p
            exact hfv (Phase.mk z.2.q p)
          unfold GKEK.gradP
          rw [hsliceEq]
        have hgradχ : GKEK.gradP (fun y : ℝ × Phase d => χ y.2) z =
            GKEK.gradP (fun y : ℝ × Phase d => χ y.2) (0, z.2) := by
          unfold GKEK.gradP
          rfl
        have hqform : Q z =
            (χ z.2 * GKEK.gibbsDensity U ε z.2 * deriv (deriv β) (f z.2)) •
                GKEK.gradP (fun y : ℝ × Phase d => f y.2) (0, z.2) +
              (deriv β (f z.2) * GKEK.gibbsDensity U ε z.2) •
                GKEK.gradP (fun y : ℝ × Phase d => χ y.2) (0, z.2) -
              (ε⁻¹ * χ z.2 * deriv β (f z.2) * GKEK.gibbsDensity U ε z.2) • z.2.p := by
          have hfvz : v z = f z.2 := by
            change spacetimePhaseMollify φ δ u z.1 z.2 = f z.2
            exact hfv z.2
          dsimp only [Q]
          rw [hgradv, hgradχ, hfvz]
        rw [hqGood, hqform]
        simp [smul_eq_mul]
    · have hfun :
          (fun s : ℝ => wGood (z + s •
            (0, Phase.mk 0 (EuclideanSpace.single i 1)))) = fun _ => (0 : ℝ) := by
        funext s
        have htime : (z + s •
            (0, Phase.mk 0 (EuclideanSpace.single i 1))).1 = z.1 := by simp
        simp [wGood, hslice]
      change HasDerivAt (fun s : ℝ =>
        wGood (z + s • (0, Phase.mk 0 (EuclideanSpace.single i 1))))
        (QGood z i) 0
      rw [hfun]
      have hqGood : QGood z = 0 := by simp [QGood, hslice]
      rw [hqGood]
      exact hasDerivAt_const 0 0
  have htest (ψ : ℝ × Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
      (hψD : tsupport ψ ⊆ D) (i : Fin d) :
      ∫ z in D, w z * GKEK.spacetimeMomentumPartial ψ i z ∂(volume : Measure (ℝ × Phase d)) =
        -∫ z in D, Q z i * ψ z ∂(volume : Measure (ℝ × Phase d)) := by
    let ψD : 𝓓(⟨D, hD⟩, ℝ) := ⟨ψ, hψ.1, hψ.2, hψD⟩
    have hiff := TauCeti.hasWeakLineDerivOn_iff_testFunction
      (μ := volume) (Ω := ⟨D, hD⟩) (u := wGood)
      (u' := fun z => QGood z i)
      (v := (0, Phase.mk 0 (EuclideanSpace.single i 1)))
    have hid := (hiff.1 (hline i)).2.2.2 ψD
    have hwset : ∀ᵐ z ∂(volume : Measure (ℝ × Phase d)),
        z ∈ D → wGood z = w z :=
      (ae_restrict_iff' hD.measurableSet).mp hwGoodAE
    have hQset : ∀ᵐ z ∂(volume : Measure (ℝ × Phase d)),
        z ∈ D → QGood z i = Q z i := by
      have hcoord : (fun z => QGood z i) =ᵐ[volume.restrict D]
          (fun z => Q z i) :=
        hQGoodAE.mono fun z hz => congrArg (fun g : Pos d => g i) hz
      exact (ae_restrict_iff' hD.measurableSet).mp hcoord
    have hid' :
        ∫ z in D, lineDeriv ℝ ψ z
          (0, Phase.mk 0 (EuclideanSpace.single i 1)) * wGood z ∂volume =
          -∫ z in D, ψ z * QGood z i ∂volume := by
      calc
        ∫ z in D, lineDeriv ℝ ψ z
            (0, Phase.mk 0 (EuclideanSpace.single i 1)) * wGood z ∂volume =
            ∫ z in D, lineDeriv ℝ (ψD : ℝ × Phase d → ℝ) z
              (0, Phase.mk 0 (EuclideanSpace.single i 1)) * wGood z ∂volume := by
                apply setIntegral_congr_fun hD.measurableSet
                intro z hz
                rfl
        _ = ∫ z in D, lineDeriv ℝ (ψD : ℝ × Phase d → ℝ) z
            (0, Phase.mk 0 (EuclideanSpace.single i 1)) • wGood z ∂volume := by
              simp only [smul_eq_mul]
        _ = ∫ z, lineDeriv ℝ (ψD : ℝ × Phase d → ℝ) z
            (0, Phase.mk 0 (EuclideanSpace.single i 1)) • wGood z ∂volume :=
              TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
                ψD (0, Phase.mk 0 (EuclideanSpace.single i 1))
        _ = -∫ z, (ψD : ℝ × Phase d → ℝ) z • (QGood z i) ∂volume := hid
        _ = -∫ z in D, (ψD : ℝ × Phase d → ℝ) z * QGood z i ∂volume := by
              rw [← TauCeti.setIntegral_smul_eq_integral_smul
                (μ := volume) (Ω := ⟨D, hD⟩) (w := fun z => QGood z i) ψD]
              rfl
        _ = -∫ z in D, ψ z * QGood z i ∂volume := by rfl
    have hlineEq : ∀ z, GKEK.spacetimeMomentumPartial ψ i z =
        lineDeriv ℝ ψ z (0, Phase.mk 0 (EuclideanSpace.single i 1)) := by
      intro z
      exact lionsForcePairingPartialEqLineDeriv ψ hψ.1 i z
    calc
      ∫ z in D, w z * GKEK.spacetimeMomentumPartial ψ i z ∂volume =
          ∫ z in D, lineDeriv ℝ ψ z
            (0, Phase.mk 0 (EuclideanSpace.single i 1)) * wGood z ∂volume := by
              apply setIntegral_congr_ae hD.measurableSet
              filter_upwards [hwset] with z hwz
              intro hzD
              rw [hlineEq z, hwz hzD]
              ring
      _ = -∫ z in D, ψ z * QGood z i ∂volume := hid'
      _ = -∫ z in D, ψ z * Q z i ∂volume := by
          congr 1
          apply setIntegral_congr_ae hD.measurableSet
          filter_upwards [hQset] with z hQz
          intro hzD
          rw [hQz hzD]
      _ = -∫ z in D, Q z i * ψ z ∂volume := by
          congr 1
          apply setIntegral_congr_fun hD.measurableSet
          intro z hz
          ring
  refine ⟨hD, hQAEM, hwLoc, hQLoc, ?_⟩
  intro ψ hψ hψD i
  exact htest ψ hψ hψD i
set_option linter.style.haveILetI true

end GKEK.Internal.Cauchy

end
