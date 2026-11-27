/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolution
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.ParabolicOperatorBounds
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison

/-! # Time translation of the global kinetic Cauchy solution -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Laplacian

namespace GKEK.Internal.Wells

private theorem cauchyTimeTranslation_timeShiftPreserving (s : ℝ) (I : Set ℝ) :
    MeasurePreserving (fun t : ℝ => t + s) (volume.restrict I)
      (volume.restrict ((fun t : ℝ => t + s) '' I)) := by
  have hwhole : MeasurePreserving (fun t : ℝ => t + s) (volume : Measure ℝ) volume := by
    refine ⟨by fun_prop, ?_⟩
    have hHaar : Measure.IsAddHaarMeasure (volume : Measure ℝ) := by infer_instance
    have hm : Measure.map (fun t : ℝ => s + t) volume = volume :=
      hHaar.toIsAddLeftInvariant.map_add_left_eq_self s
    convert hm using 1
    congr 1
    funext t
    exact (add_comm s t).symm
  refine ⟨by fun_prop, ?_⟩
  let e : Homeomorph ℝ ℝ :=
    { toFun := fun t => t + s
      invFun := fun t => t - s
      left_inv := by intro t; ring
      right_inv := by intro t; ring
      continuous_toFun := continuous_id.add continuous_const
      continuous_invFun := continuous_id.sub continuous_const }
  have he : MeasurableEmbedding (fun t : ℝ => t + s) := e.toMeasurableEquiv.measurableEmbedding
  have hpre : (fun t : ℝ => t + s) ⁻¹' ((fun t : ℝ => t + s) '' I) = I := by
    rw [Set.preimage_image_eq _ (by intro x y h; dsimp at h; exact add_right_cancel h)]
  calc
    (volume.restrict I).map (fun t : ℝ => t + s) =
        (volume.restrict ((fun t : ℝ => t + s) ⁻¹' ((fun t : ℝ => t + s) '' I))).map
          (fun t => t + s) := by rw [hpre]
    _ = (volume.map (fun t : ℝ => t + s)).restrict ((fun t : ℝ => t + s) '' I) :=
      (he.restrict_map volume _).symm
    _ = volume.restrict ((fun t : ℝ => t + s) '' I) := by rw [hwhole.map_eq]

private theorem cauchyTimeTranslation_timeShiftIooPreserving (a b s : ℝ) :
    MeasurePreserving (fun t : ℝ => t + s) (volume.restrict (Set.Ioo a b))
      (volume.restrict (Set.Ioo (a + s) (b + s))) := by
  have hshift : (fun t : ℝ => t + s) '' Set.Ioo a b = Set.Ioo (a + s) (b + s) := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by linarith, by linarith⟩
    · intro ht
      refine ⟨t - s, ?_, by ring⟩
      constructor <;> linarith
  simpa only [hshift] using cauchyTimeTranslation_timeShiftPreserving s (Set.Ioo a b)

private theorem cauchyTimeTranslation_timeShiftIccPreserving (a b s : ℝ) :
    MeasurePreserving (fun t : ℝ => t + s) (volume.restrict (Set.Icc a b))
      (volume.restrict (Set.Icc (a + s) (b + s))) := by
  have hshift : (fun t : ℝ => t + s) '' Set.Icc a b = Set.Icc (a + s) (b + s) := by
    ext t
    simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by linarith, by linarith⟩
    · intro ht
      refine ⟨t - s, ?_, by ring⟩
      constructor <;> linarith
  simpa only [hshift] using cauchyTimeTranslation_timeShiftPreserving s (Set.Icc a b)

private theorem cauchyTimeTranslation_IooImage (a b s : ℝ) :
    (fun t : ℝ => t + s) '' Set.Ioo a b = Set.Ioo (a + s) (b + s) := by
  ext t
  simp only [Set.mem_image, Set.mem_Ioo]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨by linarith, by linarith⟩
  · intro ht
    refine ⟨t - s, ?_, by ring⟩
    constructor <;> linarith

private theorem cauchyTimeTranslation_IccImage (a b s : ℝ) :
    (fun t : ℝ => t + s) '' Set.Icc a b = Set.Icc (a + s) (b + s) := by
  ext t
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨by linarith, by linarith⟩
  · intro ht
    refine ⟨t - s, ?_, by ring⟩
    constructor <;> linarith

private theorem cauchyTimeTranslation_IccStripImage {d : ℕ} (a b s : ℝ) :
    (fun z : ℝ × GKEK.Phase d => (z.1 + s, z.2)) ''
      (Set.Icc a b ×ˢ (Set.univ : Set (GKEK.Phase d))) =
      Set.Icc (a + s) (b + s) ×ˢ (Set.univ : Set (GKEK.Phase d)) := by
  change Prod.map (fun t : ℝ => t + s) id ''
    (Set.Icc a b ×ˢ (Set.univ : Set (GKEK.Phase d))) = _
  rw [Set.prodMap_image_prod]
  rw [cauchyTimeTranslation_IccImage]
  simp

private theorem cauchyTimeTranslation_IooStripImage {d : ℕ} (a b s : ℝ) :
    (fun z : ℝ × GKEK.Phase d => (z.1 + s, z.2)) ''
      (Set.Ioo a b ×ˢ (Set.univ : Set (GKEK.Phase d))) =
      Set.Ioo (a + s) (b + s) ×ˢ (Set.univ : Set (GKEK.Phase d)) := by
  change Prod.map (fun t : ℝ => t + s) id ''
    (Set.Ioo a b ×ˢ (Set.univ : Set (GKEK.Phase d))) = _
  rw [Set.prodMap_image_prod]
  rw [cauchyTimeTranslation_IooImage]
  simp

private instance instWellsCauchyTimeTranslationGibbsSFinite {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) : SFinite (GKEK.gibbs U ε) := by
  dsimp [GKEK.gibbs]
  infer_instance

private theorem cauchyTimeTranslation_spaceTimeIooPreserving {d : ℕ}
    (a b s : ℝ) (μ : Measure (GKEK.Phase d)) [SFinite μ] :
    MeasurePreserving (fun z : ℝ × GKEK.Phase d => (z.1 + s, z.2))
      ((volume.restrict (Set.Ioo a b)).prod μ)
      ((volume.restrict (Set.Ioo (a + s) (b + s))).prod μ) := by
  exact (cauchyTimeTranslation_timeShiftIooPreserving a b s).prod
    (MeasurePreserving.id μ)

private theorem cauchyTimeTranslation_volumeShiftPreserving {d : ℕ} (s : ℝ) :
    MeasurePreserving (fun z : ℝ × GKEK.Phase d => (z.1 + s, z.2))
      (volume : Measure (ℝ × GKEK.Phase d)) volume := by
  have hHaar : Measure.IsAddHaarMeasure (volume : Measure (ℝ × GKEK.Phase d)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hleft : Measure.map (fun z : ℝ × GKEK.Phase d => (s, 0) + z) volume = volume :=
    hHaar.toIsAddLeftInvariant.map_add_left_eq_self (s, 0)
  have hcomm : (fun z : ℝ × GKEK.Phase d => (s, 0) + z) =
      fun z => z + (s, 0) := by
    funext z
    exact add_comm _ _
  rw [hcomm] at hleft
  refine ⟨by fun_prop, ?_⟩
  convert hleft using 1
  congr 1
  funext z
  exact Prod.ext (by simp) (by simp)

private theorem cauchyTimeTranslation_volumeStripPreserving {d : ℕ} (s : ℝ)
    (D D' : Set (ℝ × GKEK.Phase d))
    (himage : (fun z : ℝ × GKEK.Phase d => (z.1 + s, z.2)) '' D = D') :
    MeasurePreserving (fun z : ℝ × GKEK.Phase d => (z.1 + s, z.2))
      (volume.restrict D) (volume.restrict D') := by
  let e : Homeomorph (ℝ × GKEK.Phase d) (ℝ × GKEK.Phase d) :=
    { toFun := fun z => (z.1 + s, z.2)
      invFun := fun z => (z.1 - s, z.2)
      left_inv := by intro z; exact Prod.ext (by ring) rfl
      right_inv := by intro z; exact Prod.ext (by ring) rfl
      continuous_toFun := (continuous_fst.add continuous_const).prodMk continuous_snd
      continuous_invFun := (continuous_fst.sub continuous_const).prodMk continuous_snd }
  have he : MeasurableEmbedding (fun z : ℝ × GKEK.Phase d => (z.1 + s, z.2)) :=
    e.toMeasurableEquiv.measurableEmbedding
  have hwhole := cauchyTimeTranslation_volumeShiftPreserving (d := d) s
  refine ⟨by fun_prop, ?_⟩
  have hpre : (fun z : ℝ × GKEK.Phase d => (z.1 + s, z.2)) ⁻¹' D' = D := by
    rw [← himage]
    rw [Set.preimage_image_eq _ (by
      intro x y h
      have h' : x.1 + s = y.1 + s ∧ x.2 = y.2 := by simpa using h
      exact Prod.ext (add_right_cancel h'.1) h'.2)]
  calc
    (volume.restrict D).map (fun z : ℝ × GKEK.Phase d => (z.1 + s, z.2)) =
        (volume.restrict ((fun z : ℝ × GKEK.Phase d => (z.1 + s, z.2)) ⁻¹' D')).map
          (fun z => (z.1 + s, z.2)) := by rw [hpre]
    _ = (volume.map (fun z : ℝ × GKEK.Phase d => (z.1 + s, z.2))).restrict D' :=
      (he.restrict_map volume D').symm
    _ = volume.restrict D' := by rw [hwhole.map_eq]

private theorem cauchyTimeTranslation_integral_substrip {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (D D' : Set α) (f : α → ℝ)
    (hD : MeasurableSet D) (hD' : MeasurableSet D') (hsub : D' ⊆ D)
    (hzero : ∀ x, x ∈ D → x ∉ D' → f x = 0) :
    ∫ x in D, f x ∂μ = ∫ x in D', f x ∂μ := by
  rw [← integral_indicator₀ hD.nullMeasurableSet, ← integral_indicator₀ hD'.nullMeasurableSet]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx' : x ∈ D'
  · have hx : x ∈ D := hsub hx'
    simp [hx', hx]
  · by_cases hx : x ∈ D
    · simp [hx, hx', hzero x hx hx']
    · simp [hx, hx']

private theorem cauchyTimeTranslation_spacetimeMomentumPartial_zero
    {d : ℕ} (ψ : ℝ × GKEK.Phase d → ℝ) (i : Fin d)
    (z : ℝ × GKEK.Phase d) (hz : z ∉ tsupport ψ) :
    GKEK.spacetimeMomentumPartial ψ i z = 0 := by
  have hslice : z.2.p ∉ tsupport (fun p : GKEK.Pos d =>
      ψ (z.1, GKEK.Phase.mk z.2.q p)) := by
    intro hp
    let f : GKEK.Pos d → ℝ × GKEK.Phase d := fun p =>
      (z.1, GKEK.Phase.mk z.2.q p)
    have hf : Continuous f := by
      dsimp [f]
      exact (continuous_const.prodMk
        ((WithLp.prod_continuous_toLp 2 (GKEK.Pos d) (GKEK.Pos d)).comp
          (continuous_const.prodMk continuous_id)))
    have hp' := tsupport_comp_subset_preimage ψ hf hp
    have hp'' : (z.1, GKEK.Phase.mk z.2.q z.2.p) ∈ tsupport ψ := by
      simpa [f] using hp'
    have hphase : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
      change WithLp.toLp 2 ((WithLp.ofLp z.2).1, (WithLp.ofLp z.2).2) = z.2
      rw [Prod.mk.eta]
    exact hz (by simpa [hphase] using hp'')
  simp [GKEK.spacetimeMomentumPartial, fderiv_of_notMem_tsupport ℝ hslice]

private theorem cauchyTimeTranslation_weakMomentumGradient {d : ℕ}
    {s T : ℝ} (hs : 0 < s)
    (v : ℝ → GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Set.Ioo 0 (s + T) ×ˢ (Set.univ : Set (GKEK.Phase d)))
      (Function.uncurry v) G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn
      (Set.Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))
      (fun z => v (z.1 + s) z.2) (fun z => G (z.1 + s, z.2)) := by
  classical
  let D : Set (ℝ × GKEK.Phase d) := Set.Ioo 0 T ×ˢ Set.univ
  let D' : Set (ℝ × GKEK.Phase d) := Set.Ioo s (s + T) ×ˢ Set.univ
  let D₀ : Set (ℝ × GKEK.Phase d) := Set.Ioo 0 (s + T) ×ˢ Set.univ
  let F : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z => (z.1 + s, z.2)
  have himage : F '' D = D' := by
    change Prod.map (fun t : ℝ => t + s) id ''
      (Set.Ioo 0 T ×ˢ Set.univ) = Set.Ioo s (s + T) ×ˢ Set.univ
    rw [Set.prodMap_image_prod]
    have ht : (fun t : ℝ => t + s) '' Set.Ioo 0 T = Set.Ioo s (s + T) := by
      ext t
      simp only [Set.mem_image, Set.mem_Ioo]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨by linarith, by linarith⟩
      · intro ht
        refine ⟨t - s, ?_, by ring⟩
        constructor <;> linarith
    simp [ht]
  have hD'sub : D' ⊆ D₀ := by
    intro z hz
    rcases hz with ⟨⟨hzlo, hzhi⟩, hzphase⟩
    exact ⟨⟨by linarith, hzhi⟩, hzphase⟩
  have hFmp : MeasurePreserving F (volume.restrict D) (volume.restrict D') :=
    cauchyTimeTranslation_volumeStripPreserving s D D' himage
  rcases hG with ⟨_, hGasm, hvLocal, hGLocal, hweak⟩
  refine ⟨isOpen_Ioo.prod isOpen_univ, ?_, ?_, ?_, ?_⟩
  · have hGasm' : AEStronglyMeasurable G (volume.restrict D') :=
      hGasm.mono_measure (Measure.restrict_mono_set volume hD'sub)
    exact hGasm'.comp_quasiMeasurePreserving hFmp.quasiMeasurePreserving
  · intro K hK hKD
    let K' := F '' K
    have hK'compact : IsCompact K' := hK.image (by fun_prop)
    have hK'sub : K' ⊆ D₀ := by
      rintro z ⟨y, hy, rfl⟩
      have hyD := hKD hy
      rcases hyD with ⟨⟨hyt, hyT⟩, hyx⟩
      exact ⟨⟨by dsimp [F]; linarith, by dsimp [F]; linarith⟩, hyx⟩
    have hKmp : MeasurePreserving F (volume.restrict K) (volume.restrict K') := by
      apply cauchyTimeTranslation_volumeStripPreserving s K K'
      rfl
    exact (hvLocal K' hK'compact hK'sub).comp_measurePreserving hKmp
  · intro K hK hKD
    let K' := F '' K
    have hK'compact : IsCompact K' := hK.image (by fun_prop)
    have hK'sub : K' ⊆ D₀ := by
      rintro z ⟨y, hy, rfl⟩
      have hyD := hKD hy
      rcases hyD with ⟨⟨hyt, hyT⟩, hyx⟩
      exact ⟨⟨by dsimp [F]; linarith, by dsimp [F]; linarith⟩, hyx⟩
    have hKmp : MeasurePreserving F (volume.restrict K) (volume.restrict K') := by
      apply cauchyTimeTranslation_volumeStripPreserving s K K'
      rfl
    exact (hGLocal K' hK'compact hK'sub).comp_measurePreserving hKmp
  · intro ψ hψ hψD i
    let e : Homeomorph (ℝ × GKEK.Phase d) (ℝ × GKEK.Phase d) :=
      { toFun := fun z => (z.1 - s, z.2)
        invFun := fun z => (z.1 + s, z.2)
        left_inv := by intro z; exact Prod.ext (by ring) rfl
        right_inv := by intro z; exact Prod.ext (by ring) rfl
        continuous_toFun := (continuous_fst.sub continuous_const).prodMk continuous_snd
        continuous_invFun := (continuous_fst.add continuous_const).prodMk continuous_snd }
    let ψ₀ : ℝ × GKEK.Phase d → ℝ := fun z => ψ (z.1 - s, z.2)
    have hψ₀smooth : ContDiff ℝ ∞ ψ₀ := by
      exact hψ.1.comp (by fun_prop)
    have hψ₀compact : HasCompactSupport ψ₀ := hψ.2.comp_homeomorph e
    have hψ₀ : GKEK.IsSmoothCompactTimePhaseTest ψ₀ := ⟨hψ₀smooth, hψ₀compact⟩
    have hψ₀comp : tsupport ψ₀ ⊆
        (fun z : ℝ × GKEK.Phase d => (z.1 - s, z.2)) ⁻¹' tsupport ψ := by
      change tsupport (ψ ∘ fun z : ℝ × GKEK.Phase d => (z.1 - s, z.2)) ⊆ _
      exact tsupport_comp_subset_preimage ψ (by fun_prop)
    have hψ₀supp : tsupport ψ₀ ⊆ D' := by
      intro z hz
      have hz' : (z.1 - s, z.2) ∈ tsupport ψ := hψ₀comp hz
      have hzD : (z.1 - s, z.2) ∈ Set.Ioo 0 T ×ˢ Set.univ := hψD hz'
      rcases hzD with ⟨⟨hlo, hhi⟩, _⟩
      change z ∈ Set.Ioo s (s + T) ×ˢ Set.univ
      exact ⟨⟨by linarith, by linarith⟩, Set.mem_univ _⟩
    have hψ₀eq : ∀ z, ψ₀ (F z) = ψ z := by
      intro z
      simp [ψ₀, F]
    have hderivEq : ∀ z, GKEK.spacetimeMomentumPartial ψ₀ i (F z) =
        GKEK.spacetimeMomentumPartial ψ i z := by
      intro z
      simp [GKEK.spacetimeMomentumPartial, ψ₀, F]
    have hleftZero : ∀ z, z ∈ D₀ → z ∉ D' →
        Function.uncurry v z * GKEK.spacetimeMomentumPartial ψ₀ i z = 0 := by
      intro z hzD hz'
      have hzSupport : z ∉ tsupport ψ₀ := fun hzS => hz' (hψ₀supp hzS)
      rw [cauchyTimeTranslation_spacetimeMomentumPartial_zero ψ₀ i z hzSupport]
      ring
    have hrightZero : ∀ z, z ∈ D₀ → z ∉ D' → G z i * ψ₀ z = 0 := by
      intro z hzD hz'
      have hzSupport : z ∉ tsupport ψ₀ := fun hzS => hz' (hψ₀supp hzS)
      have hzero : ψ₀ z = 0 := by
        by_contra hne
        exact hzSupport (subset_closure hne)
      rw [hzero]
      ring
    have hweak₀ := hweak ψ₀ hψ₀ (by
      intro z hz
      exact hD'sub (hψ₀supp hz)) i
    have hD₀meas : MeasurableSet D₀ := by
      dsimp [D₀]
      exact measurableSet_Ioo.prod MeasurableSet.univ
    have hD'meas : MeasurableSet D' := by
      dsimp [D']
      exact measurableSet_Ioo.prod MeasurableSet.univ
    rw [cauchyTimeTranslation_integral_substrip volume D₀ D' _ hD₀meas hD'meas
      hD'sub hleftZero] at hweak₀
    rw [cauchyTimeTranslation_integral_substrip volume D₀ D' _ hD₀meas hD'meas
      hD'sub hrightZero] at hweak₀
    let Fhomeo : Homeomorph (ℝ × GKEK.Phase d) (ℝ × GKEK.Phase d) :=
      { toFun := F
        invFun := fun z => (z.1 - s, z.2)
        left_inv := by intro z; dsimp [F]; exact Prod.ext (by ring) rfl
        right_inv := by intro z; dsimp [F]; exact Prod.ext (by ring) rfl
        continuous_toFun := by
          dsimp [F]
          exact (continuous_fst.add continuous_const).prodMk continuous_snd
        continuous_invFun := (continuous_fst.sub continuous_const).prodMk continuous_snd }
    have hFembed : MeasurableEmbedding F := Fhomeo.toMeasurableEquiv.measurableEmbedding
    have hchangeL :
        ∫ z in D', Function.uncurry v z * GKEK.spacetimeMomentumPartial ψ₀ i z ∂volume =
          ∫ z in D, Function.uncurry v (F z) *
            GKEK.spacetimeMomentumPartial ψ₀ i (F z) ∂volume := by
      exact (hFmp.integral_comp hFembed
        (fun z => Function.uncurry v z * GKEK.spacetimeMomentumPartial ψ₀ i z)).symm
    have hchangeR :
        ∫ z in D', G z i * ψ₀ z ∂volume =
          ∫ z in D, G (F z) i * ψ₀ (F z) ∂volume := by
      exact (hFmp.integral_comp hFembed (fun z => G z i * ψ₀ z)).symm
    rw [hchangeL, hchangeR] at hweak₀
    simpa [D, F, Function.uncurry, hderivEq, hψ₀eq] using hweak₀

private theorem cauchyTimeTranslation_operator_mulTime {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (γ ε : ℝ) (a : ℝ → ℝ) (ψ : ℝ × GKEK.Phase d → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (z : ℝ × GKEK.Phase d) :
    GKEK.gibbsAdjointTestOperator direction U γ ε
      (fun w => a w.1 * ψ w) z =
      a z.1 * GKEK.gibbsAdjointTestOperator direction U γ ε ψ z := by
  have hqMap : ContDiff ℝ ∞ (fun q : GKEK.Pos d =>
      (z.1, GKEK.Phase.mk q z.2.p)) := by
    change ContDiff ℝ ∞ (fun q : GKEK.Pos d =>
      (z.1, WithLp.toLp (2 : ℝ≥0∞) (q, z.2.p)))
    exact contDiff_const.prodMk <|
      WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const)
  have hpMap : ContDiff ℝ ∞ (fun p : GKEK.Pos d =>
      (z.1, GKEK.Phase.mk z.2.q p)) := by
    change ContDiff ℝ ∞ (fun p : GKEK.Pos d =>
      (z.1, WithLp.toLp (2 : ℝ≥0∞) (z.2.q, p)))
    exact contDiff_const.prodMk <|
      WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hqSmooth : ContDiff ℝ ∞ (fun q : GKEK.Pos d =>
      ψ (z.1, GKEK.Phase.mk q z.2.p)) := hψ.comp hqMap
  have hpSmooth : ContDiff ℝ ∞ (fun p : GKEK.Pos d =>
      ψ (z.1, GKEK.Phase.mk z.2.q p)) := hψ.comp hpMap
  have hgradQ : GKEK.gradQ (fun w => a w.1 * ψ w) z = a z.1 • GKEK.gradQ ψ z := by
    change (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm
        (fderiv ℝ (fun q => a z.1 * ψ (z.1, GKEK.Phase.mk q z.2.p)) z.2.q) =
      a z.1 • (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm
        (fderiv ℝ (fun q => ψ (z.1, GKEK.Phase.mk q z.2.p)) z.2.q)
    rw [fderiv_const_mul
      (hqSmooth.differentiable (by norm_num) |>.differentiableAt)]
    exact map_smul _ _ _
  have hgradP : GKEK.gradP (fun w => a w.1 * ψ w) z = a z.1 • GKEK.gradP ψ z := by
    change (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm
        (fderiv ℝ (fun p => a z.1 * ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p) =
      a z.1 • (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm
        (fderiv ℝ (fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p)
    rw [fderiv_const_mul
      (hpSmooth.differentiable (by norm_num) |>.differentiableAt)]
    exact map_smul _ _ _
  have hlapP : GKEK.lapP (fun w => a w.1 * ψ w) z =
      a z.1 * GKEK.lapP ψ z := by
    change Δ (fun p => a z.1 * ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p = _
    have heq : (fun p : GKEK.Pos d => a z.1 * ψ (z.1, GKEK.Phase.mk z.2.q p)) =
        fun p => a z.1 • ψ (z.1, GKEK.Phase.mk z.2.q p) := by
      funext p
      simp
    rw [heq]
    change Δ (a z.1 • (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)))
      z.2.p = _
    rw [InnerProductSpace.laplacian_smul (𝕜 := ℝ) (a z.1)
      ((hpSmooth.of_le (by simp)).contDiffAt)]
    rfl
  cases direction <;>
    simp [GKEK.gibbsAdjointTestOperator, GKEK.adjOp, GKEK.generator,
      hgradQ, hgradP, hlapP, inner_smul_right] <;> ring

private theorem cauchyTimeTranslation_operator_timeShift {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (γ ε s : ℝ) (ψ : ℝ × GKEK.Phase d → ℝ)
    (z : ℝ × GKEK.Phase d) :
    GKEK.gibbsAdjointTestOperator direction U γ ε
        (fun w => ψ (w.1 - s, w.2)) z =
      GKEK.gibbsAdjointTestOperator direction U γ ε ψ (z.1 - s, z.2) := by
  cases direction <;>
    simp [GKEK.gibbsAdjointTestOperator, GKEK.adjOp, GKEK.generator,
      GKEK.gradQ, GKEK.gradP, GKEK.lapP]

private theorem cauchyTimeTranslation_dT_timeShift {d : ℕ} (s : ℝ)
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (z : ℝ × GKEK.Phase d) :
    GKEK.dT (fun w => ψ (w.1 - s, w.2)) (z.1 + s, z.2) = GKEK.dT ψ z := by
  let f : ℝ → ℝ := fun t => ψ (t, z.2)
  have hf : ContDiff ℝ ∞ f := hψ.comp (contDiff_id.prodMk contDiff_const)
  have hbase : HasDerivAt f (deriv f z.1) z.1 :=
    (hf.differentiable (by norm_num) z.1).hasDerivAt
  have hbase' : HasDerivAt f (deriv f (z.1 + s - s)) (z.1 + s - s) := by
    have hz : z.1 + s - s = z.1 := by ring
    simpa [hz] using hbase
  have hshift : HasDerivAt (fun t : ℝ => t - s) 1 (z.1 + s) :=
    (hasDerivAt_id (z.1 + s)).sub_const s
  have hcomp := hbase'.comp (z.1 + s) hshift
  change deriv (fun t => ψ (t - s, z.2)) (z.1 + s) = deriv f z.1
  simpa [f, Function.comp_def] using hcomp.deriv

private noncomputable def cauchyTimeTranslationCutoff (s δ : ℝ) : ℝ → ℝ :=
  fun t => Real.smoothTransition ((t - (s - δ)) / δ)

private theorem cauchyTimeTranslation_cutoffTest {d : ℕ} (s T δ : ℝ)
    (ψ : ℝ × GKEK.Phase d → ℝ)
    (hψ : GKEK.IsFiniteStripCauchyTest T ψ) :
    GKEK.IsFiniteStripCauchyTest (s + T)
      (fun z => cauchyTimeTranslationCutoff s δ z.1 * ψ (z.1 - s, z.2)) := by
  let e : Homeomorph (ℝ × GKEK.Phase d) (ℝ × GKEK.Phase d) :=
    { toFun := fun z => (z.1 - s, z.2)
      invFun := fun z => (z.1 + s, z.2)
      left_inv := by intro z; exact Prod.ext (by ring) rfl
      right_inv := by intro z; exact Prod.ext (by ring) rfl
      continuous_toFun := (continuous_fst.sub continuous_const).prodMk continuous_snd
      continuous_invFun := (continuous_fst.add continuous_const).prodMk continuous_snd }
  let ψShift : ℝ × GKEK.Phase d → ℝ := fun z => ψ (z.1 - s, z.2)
  let cutoff : ℝ × GKEK.Phase d → ℝ := fun z => cauchyTimeTranslationCutoff s δ z.1
  have heContDiff : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => (z.1 - s, z.2)) := by
    exact (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
  have hψShiftSmooth : ContDiff ℝ ∞ ψShift := by
    exact hψ.1.1.comp heContDiff
  have hψShiftCompact : HasCompactSupport ψShift := by
    change HasCompactSupport (ψ ∘ (e : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d))
    exact hψ.1.2.comp_homeomorph e
  have hcutoffSmooth : ContDiff ℝ ∞ cutoff := by
    have htime : ContDiff ℝ ∞ (cauchyTimeTranslationCutoff s δ) := by
      exact Real.smoothTransition.contDiff.comp
        ((contDiff_id.sub contDiff_const).div_const δ)
    exact htime.comp contDiff_fst
  have hprodSmooth : ContDiff ℝ ∞ (fun z => cutoff z * ψShift z) :=
    hcutoffSmooth.mul hψShiftSmooth
  have hprodCompact : HasCompactSupport (fun z => cutoff z * ψShift z) :=
    hψShiftCompact.mul_left
  have hprodSupport : tsupport (fun z => cutoff z * ψShift z) ⊆ tsupport ψShift :=
    tsupport_mul_subset_right
  have hterm : Disjoint (tsupport (fun z => cutoff z * ψShift z))
      ({s + T} ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    apply Set.disjoint_left.mpr
    intro z hz hzterm
    have hzshift : z ∈ tsupport ψShift := hprodSupport hz
    have htsupport : tsupport ψShift =
        (e : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d) ⁻¹' tsupport ψ := by
      change tsupport (ψ ∘ (e : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d)) = _
      exact tsupport_comp_eq_preimage ψ e
    rw [htsupport] at hzshift
    have hzsource : (z.1 - s, z.2) ∈ tsupport ψ := hzshift
    have hzterminal : (T, z.2) ∈ tsupport ψ := by
      have hzfst : z.1 = s + T := by simpa using hzterm.1
      simpa [hzfst] using hzsource
    have hbad := (Set.disjoint_left.mp hψ.2) hzterminal
      (by exact ⟨rfl, Set.mem_univ _⟩)
    exact hbad
  exact ⟨⟨hprodSmooth, hprodCompact⟩, hterm⟩

private theorem cauchyTimeTranslationCutoff_zero {s δ t : ℝ} (hδ : 0 < δ)
    (ht : t ≤ s - δ) : cauchyTimeTranslationCutoff s δ t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  rw [div_le_iff₀ hδ]
  linarith

private theorem cauchyTimeTranslationCutoff_one {s δ t : ℝ} (hδ : 0 < δ)
    (ht : s ≤ t) : cauchyTimeTranslationCutoff s δ t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ hδ]
  linarith

private theorem cauchyTimeTranslation_cutoffIntegral_tendsto {d : ℕ}
    (μ : Measure (GKEK.Phase d)) (s T : ℝ) (hs : 0 < s)
    (F : ℝ × GKEK.Phase d → ℝ)
    (hF : Integrable F ((volume.restrict (Set.Ioo 0 (s + T))).prod μ)) :
    Tendsto
      (fun n : ℕ => ∫ z,
        cauchyTimeTranslationCutoff s (s / (n + 2 : ℝ)) z.1 * F z
          ∂((volume.restrict (Set.Ioo 0 (s + T))).prod μ))
      atTop
      (𝓝 (∫ z,
        (Set.Ici s ×ˢ (Set.univ : Set (GKEK.Phase d))).indicator F z
          ∂((volume.restrict (Set.Ioo 0 (s + T))).prod μ))) := by
  let ν : Measure (ℝ × GKEK.Phase d) :=
    (volume.restrict (Set.Ioo 0 (s + T))).prod μ
  have hδ : Tendsto (fun n : ℕ => s / (n + 2 : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat s).comp
      (tendsto_add_atTop_nat 2)
    change Tendsto (fun n : ℕ => s / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) at h
    simpa only [Nat.cast_add, Nat.cast_ofNat] using h
  have hχmeas (n : ℕ) : Measurable (fun z : ℝ × GKEK.Phase d =>
      cauchyTimeTranslationCutoff s (s / (n + 2 : ℝ)) z.1) := by
    have hcont : Continuous (cauchyTimeTranslationCutoff s (s / (n + 2 : ℝ))) := by
      exact Real.smoothTransition.continuous.comp
        ((continuous_id.sub continuous_const).div_const (s / (n + 2 : ℝ)))
    exact hcont.comp continuous_fst |>.measurable
  have hbound (n : ℕ) (z : ℝ × GKEK.Phase d) :
      ‖cauchyTimeTranslationCutoff s (s / (n + 2 : ℝ)) z.1 * F z‖ ≤ ‖F z‖ := by
    rw [norm_mul]
    have hδn : 0 < s / (n + 2 : ℝ) := by positivity
    have hχ₀ := Real.smoothTransition.nonneg
      ((z.1 - (s - s / (n + 2 : ℝ))) / (s / (n + 2 : ℝ)))
    have hχ₁ := Real.smoothTransition.le_one
      ((z.1 - (s - s / (n + 2 : ℝ))) / (s / (n + 2 : ℝ)))
    have hχabs : |cauchyTimeTranslationCutoff s (s / (n + 2 : ℝ)) z.1| ≤ 1 := by
      change |Real.smoothTransition
        ((z.1 - (s - s / (n + 2 : ℝ))) / (s / (n + 2 : ℝ)))| ≤ 1
      rw [abs_of_nonneg hχ₀]
      exact hχ₁
    simpa [Real.norm_eq_abs] using mul_le_of_le_one_left (abs_nonneg (F z)) hχabs
  have hpointwise (z : ℝ × GKEK.Phase d) :
      Tendsto (fun n : ℕ => cauchyTimeTranslationCutoff s
        (s / (n + 2 : ℝ)) z.1 * F z) atTop
        (𝓝 ((Set.Ici s ×ˢ (Set.univ : Set (GKEK.Phase d))).indicator F z)) := by
    by_cases hts : z.1 < s
    · have hsmall : ∀ᶠ n : ℕ in atTop, s / (n + 2 : ℝ) < s - z.1 :=
        hδ.eventually (Iio_mem_nhds (by linarith))
      have hzero : ∀ᶠ n : ℕ in atTop,
          cauchyTimeTranslationCutoff s (s / (n + 2 : ℝ)) z.1 = 0 := by
        filter_upwards [hsmall] with n hn
        apply cauchyTimeTranslationCutoff_zero (by positivity)
        linarith
      have hlim : (Set.Ici s ×ˢ (Set.univ : Set (GKEK.Phase d))).indicator F z = 0 := by
        simp [Set.indicator, hts]
      rw [hlim]
      have hzero' : (fun n : ℕ => cauchyTimeTranslationCutoff s
          (s / (n + 2 : ℝ)) z.1 * F z) =ᶠ[atTop] fun _ => (0 : ℝ) := by
        filter_upwards [hzero] with n hn
        simp [hn]
      exact tendsto_const_nhds.congr' (hzero'.mono fun n hn => hn.symm)
    · have hts' : s ≤ z.1 := le_of_not_gt hts
      have hone : ∀ n : ℕ,
          cauchyTimeTranslationCutoff s (s / (n + 2 : ℝ)) z.1 = 1 := by
        intro n
        apply cauchyTimeTranslationCutoff_one (by positivity)
        exact hts'
      have hlim : (Set.Ici s ×ˢ (Set.univ : Set (GKEK.Phase d))).indicator F z = F z := by
        simp [Set.indicator, hts']
      rw [hlim]
      have hone' : (fun n : ℕ => cauchyTimeTranslationCutoff s
          (s / (n + 2 : ℝ)) z.1 * F z) =ᶠ[atTop] fun _ => F z := by
        filter_upwards [] with n
        simp [hone n]
      exact tendsto_const_nhds.congr' (hone'.mono fun n hn => hn.symm)
  have hFmeas : AEStronglyMeasurable F ν := hF.aestronglyMeasurable
  have hseqmeas (n : ℕ) : AEStronglyMeasurable
      (fun z : ℝ × GKEK.Phase d =>
        cauchyTimeTranslationCutoff s (s / (n + 2 : ℝ)) z.1 * F z) ν :=
    (hχmeas n).aestronglyMeasurable.mul hFmeas
  have hdom : Integrable (fun z : ℝ × GKEK.Phase d => ‖F z‖) ν := hF.norm
  have hboundAE (n : ℕ) : ∀ᵐ z ∂ν,
      ‖cauchyTimeTranslationCutoff s (s / (n + 2 : ℝ)) z.1 * F z‖ ≤ ‖F z‖ :=
    ae_of_all ν (hbound n)
  have hlimAE : ∀ᵐ z ∂ν, Tendsto
      (fun n : ℕ => cauchyTimeTranslationCutoff s (s / (n + 2 : ℝ)) z.1 * F z)
      atTop (𝓝 ((Set.Ici s ×ˢ (Set.univ : Set (GKEK.Phase d))).indicator F z)) :=
    ae_of_all ν hpointwise
  simpa [ν] using tendsto_integral_of_dominated_convergence
    (fun z => ‖F z‖) hseqmeas hdom hboundAE hlimAE

private theorem cauchyTimeTranslation_dT_mulTime {d : ℕ}
    (s δ : ℝ) (ψ : ℝ × GKEK.Phase d → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (z : ℝ × GKEK.Phase d) :
    GKEK.dT (fun w => cauchyTimeTranslationCutoff s δ w.1 * ψ (w.1 - s, w.2)) z =
      deriv (cauchyTimeTranslationCutoff s δ) z.1 * ψ (z.1 - s, z.2) +
        cauchyTimeTranslationCutoff s δ z.1 * GKEK.dT ψ (z.1 - s, z.2) := by
  let a := cauchyTimeTranslationCutoff s δ
  let b : ℝ → ℝ := fun t => ψ (t - s, z.2)
  have ha : DifferentiableAt ℝ a z.1 := by
    have hc : ContDiff ℝ ∞ a := by
      dsimp [a]
      exact Real.smoothTransition.contDiff.comp
        ((contDiff_id.sub contDiff_const).div_const δ)
    exact hc.differentiable (by norm_num) z.1
  have hb : DifferentiableAt ℝ b z.1 := by
    have hbcd : ContDiff ℝ ∞ b := by
      dsimp [b]
      exact hψ.comp ((contDiff_id.sub contDiff_const).prodMk contDiff_const)
    exact hbcd.differentiable (by norm_num) z.1
  have hbderiv : deriv b z.1 = GKEK.dT ψ (z.1 - s, z.2) := by
    have hslice : ContDiff ℝ ∞ (fun t : ℝ => ψ (t, z.2)) := by
      exact hψ.comp (contDiff_id.prodMk contDiff_const)
    have hbase : HasDerivAt (fun t => ψ (t, z.2))
        (GKEK.dT ψ (z.1 - s, z.2)) (z.1 - s) := by
      exact (hslice.differentiable (by norm_num) (z.1 - s)).hasDerivAt
    have hshift : HasDerivAt (fun t : ℝ => t - s) 1 z.1 :=
      (hasDerivAt_id z.1).sub_const s
    have hcomp := hbase.comp z.1 hshift
    simpa [b, GKEK.dT, Function.comp_def] using hcomp.deriv
  have hprod := ha.hasDerivAt.mul hb.hasDerivAt
  have hfun : a * b = fun t => a t * b t := by
    funext t
    rfl
  rw [hfun] at hprod
  change deriv (fun t => cauchyTimeTranslationCutoff s δ t * ψ (t - s, z.2)) z.1 = _
  simpa [a, b, hbderiv] using hprod.deriv

private theorem cauchyTimeTranslation_derivSmoothTransition_zero_of_neg {x : ℝ}
    (hx : x < 0) : deriv Real.smoothTransition x = 0 := by
  have hτ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have heq : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact Real.smoothTransition.zero_of_nonpos hy.le
  have hderiv : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x :=
    (hτ.differentiable (by simp) x).hasDerivAt
  exact (hderiv.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_const x 0)

private theorem cauchyTimeTranslation_derivSmoothTransition_zero_of_one_lt {x : ℝ}
    (hx : 1 < x) : deriv Real.smoothTransition x = 0 := by
  have hτ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have heq : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact Real.smoothTransition.one_of_one_le hy.le
  have hderiv : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x :=
    (hτ.differentiable (by simp) x).hasDerivAt
  exact (hderiv.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_const x 1)

private theorem cauchyTimeTranslationCutoff_deriv {s δ t : ℝ} :
    deriv (cauchyTimeTranslationCutoff s δ) t =
      deriv Real.smoothTransition ((t - (s - δ)) / δ) / δ := by
  have hinner : HasDerivAt (fun y : ℝ => (y - (s - δ)) / δ) (1 / δ) t := by
    exact ((hasDerivAt_id t).sub_const (s - δ)).div_const δ
  have houter : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((t - (s - δ)) / δ))
      ((t - (s - δ)) / δ) := by
    have hτ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    exact (hτ.differentiable (by simp)
      ((t - (s - δ)) / δ)).hasDerivAt
  have hcomp := houter.comp t hinner
  change deriv (Real.smoothTransition ∘ fun y : ℝ => (y - (s - δ)) / δ) t = _
  rw [hcomp.deriv]
  simp [div_eq_mul_inv]

private theorem cauchyTimeTranslationCutoff_deriv_nonneg {s δ t : ℝ}
    (hδ : 0 < δ) : 0 ≤ deriv (cauchyTimeTranslationCutoff s δ) t := by
  rw [cauchyTimeTranslationCutoff_deriv]
  exact div_nonneg Real.smoothTransition.monotone.deriv_nonneg hδ.le

private theorem cauchyTimeTranslationCutoff_deriv_zero_before {s δ t : ℝ}
    (hδ : 0 < δ) (ht : t < s - δ) :
    deriv (cauchyTimeTranslationCutoff s δ) t = 0 := by
  rw [cauchyTimeTranslationCutoff_deriv]
  have hx : (t - (s - δ)) / δ < 0 := (div_lt_iff₀ hδ).2 (by linarith)
  rw [cauchyTimeTranslation_derivSmoothTransition_zero_of_neg hx]
  simp

private theorem cauchyTimeTranslationCutoff_deriv_zero_after {s δ t : ℝ}
    (hδ : 0 < δ) (ht : s < t) :
    deriv (cauchyTimeTranslationCutoff s δ) t = 0 := by
  rw [cauchyTimeTranslationCutoff_deriv]
  have hx : 1 < (t - (s - δ)) / δ := (lt_div_iff₀ hδ).2 (by linarith)
  rw [cauchyTimeTranslation_derivSmoothTransition_zero_of_one_lt hx]
  simp

private theorem cauchyTimeTranslationCutoff_integral_deriv {s δ : ℝ}
    (hδ : 0 < δ) :
    ∫ t in (s - δ)..s, deriv (cauchyTimeTranslationCutoff s δ) t = 1 := by
  let χ := cauchyTimeTranslationCutoff s δ
  have hχ : ContDiff ℝ ∞ χ := by
    dsimp [χ, cauchyTimeTranslationCutoff]
    exact Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const δ)
  have hfund : ∫ t in (s - δ)..s, deriv χ t = χ s - χ (s - δ) :=
    intervalIntegral.integral_deriv_eq_sub
      (fun t _ => hχ.differentiable (by norm_num) t)
      ((hχ.continuous_deriv (by norm_num)).intervalIntegrable (s - δ) s)
  have hleft : χ (s - δ) = 0 := by
    dsimp [χ]
    exact cauchyTimeTranslationCutoff_zero hδ le_rfl
  have hright : χ s = 1 := by
    dsimp [χ]
    exact cauchyTimeTranslationCutoff_one hδ le_rfl
  rw [hfund, hleft, hright]
  norm_num

private theorem cauchyTimeTranslation_cutoffDerivativePairing_tendsto
    {s S : ℝ} (hs : 0 < s) (hsS : s < S) (Q : ℝ → ℝ)
    (hQ : ContinuousOn Q (Set.Icc 0 S)) :
    Tendsto
      (fun n : ℕ => ∫ t in Set.Ioo 0 S,
        deriv (cauchyTimeTranslationCutoff s (s / (n + 2 : ℝ))) t * Q t ∂volume)
      atTop (𝓝 (Q s)) := by
  have hδ : Tendsto (fun n : ℕ => s / (n + 2 : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat s).comp
      (tendsto_add_atTop_nat 2)
    change Tendsto (fun n : ℕ => s / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) at h
    simpa only [Nat.cast_add, Nat.cast_ofNat] using h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η : ℝ := ε / 2
  have hη : 0 < η := by dsimp [η]; linarith
  have hsN : Set.Icc 0 S ∈ 𝓝 s :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨hs, hsS⟩) (by
      intro t ht
      exact ⟨ht.1.le, ht.2.le⟩)
  have hQat : ContinuousAt Q s := by
    rw [ContinuousAt, ← nhdsWithin_eq_nhds.2 hsN]
    exact hQ.continuousWithinAt ⟨hs.le, hsS.le⟩
  have hQclose : ∀ᶠ t : ℝ in 𝓝 s, |Q t - Q s| < η := by
    have h := hQat.tendsto.eventually (Metric.ball_mem_nhds (Q s) hη)
    filter_upwards [h] with t ht
    simpa [Real.dist_eq] using ht
  rcases Metric.mem_nhds_iff.mp hQclose with ⟨r, hr, hball⟩
  have hsmallRadius : ∀ᶠ n : ℕ in atTop, s / (n + 2 : ℝ) < r :=
    hδ.eventually (Iio_mem_nhds hr)
  filter_upwards [hsmallRadius] with n hδsmall
  let δ : ℝ := s / (n + 2 : ℝ)
  let a : ℝ := s - δ
  let χ : ℝ → ℝ := cauchyTimeTranslationCutoff s δ
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hδlt : δ < s := by
    dsimp [δ]
    have hn : (1 : ℝ) < (n : ℝ) + 2 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    exact (div_lt_iff₀ (by positivity)).2 (by nlinarith)
  have ha : 0 < a := by dsimp [a]; linarith
  have has : a < s := by dsimp [a]; linarith
  have hS : s < S := hsS
  have hχ : ContDiff ℝ ∞ χ := by
    dsimp [χ, cauchyTimeTranslationCutoff]
    exact Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const δ)
  have hQband : ContinuousOn Q (Set.Icc a s) := hQ.mono (by
    intro t ht
    exact ⟨le_trans ha.le ht.1, le_trans ht.2 hsS.le⟩)
  have hfunCont : ContinuousOn (fun t : ℝ => deriv χ t * Q t) (Set.Icc a s) :=
    (hχ.continuous_deriv (by norm_num)).continuousOn.mul hQband
  have hband :
      (∫ t in Set.Ioo 0 S, deriv χ t * Q t ∂volume) =
        ∫ t in a..s, deriv χ t * Q t := by
    have hzero (t : ℝ) (ht : t ∈ Set.Ioo 0 S) (htnot : t ∉ Set.Icc a s) :
        deriv χ t * Q t = 0 := by
      have hside : t < a ∨ s < t := by
        by_cases hleft : t < a
        · exact Or.inl hleft
        · by_cases hright : s < t
          · exact Or.inr hright
          · exact False.elim (htnot ⟨le_of_not_gt hleft, le_of_not_gt hright⟩)
      rcases hside with hleft | hright
      · have hbefore : t < s - δ := by simpa [a, δ] using hleft
        rw [cauchyTimeTranslationCutoff_deriv_zero_before hδpos hbefore]
        simp
      · have hafter : s < t := hright
        rw [cauchyTimeTranslationCutoff_deriv_zero_after hδpos hafter]
        simp
    have hIcc :
        (∫ t in Set.Ioo 0 S, deriv χ t * Q t ∂volume) =
          ∫ t in Set.Icc a s, deriv χ t * Q t ∂volume := by
      apply cauchyTimeTranslation_integral_substrip volume (Set.Ioo 0 S)
        (Set.Icc a s) (fun t => deriv χ t * Q t) measurableSet_Ioo
        measurableSet_Icc
      · intro t ht
        exact ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hS⟩
      · exact hzero
    calc
      _ = ∫ t in Set.Icc a s, deriv χ t * Q t ∂volume := hIcc
      _ = ∫ t in Set.Ioo a s, deriv χ t * Q t ∂volume := by
        rw [integral_Icc_eq_integral_Ioo]
      _ = ∫ t in a..s, deriv χ t * Q t := by
        calc
          _ = ∫ t in Set.Ioc a s, deriv χ t * Q t ∂volume :=
            integral_Ioc_eq_integral_Ioo.symm
          _ = ∫ t in a..s, deriv χ t * Q t := by
            rw [intervalIntegral.integral_of_le has.le]
  have hmass := cauchyTimeTranslationCutoff_integral_deriv (s := s) (δ := δ) hδpos
  have hbandClose : ∀ t ∈ Set.Icc a s, |Q t - Q s| < η := by
    intro t ht
    have hts : dist t s ≤ δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
      have hleft : s - δ ≤ t := by simpa [a] using ht.1
      linarith
    have hdist : dist t s < r := lt_of_le_of_lt hts (by simpa [δ] using hδsmall)
    exact hball (by simpa [Metric.mem_ball, dist_comm] using hdist)
  have hmass := cauchyTimeTranslationCutoff_integral_deriv (s := s) (δ := δ) hδpos
  have hmass' : ∫ t in a..s, deriv χ t = 1 := by
    simpa [a, χ] using hmass
  have hdecomp :
      (∫ t in a..s, deriv χ t * Q t) - Q s =
        ∫ t in a..s, deriv χ t * (Q t - Q s) := by
    have hterm1 : IntervalIntegrable (fun t : ℝ => deriv χ t * Q t) volume a s :=
      hfunCont.intervalIntegrable_of_Icc has.le
    have hterm2 : IntervalIntegrable (fun t : ℝ => Q s * deriv χ t) volume a s :=
      (continuous_const.mul (hχ.continuous_deriv (by norm_num))).continuousOn
        |>.intervalIntegrable_of_Icc has.le
    calc
      _ = (∫ t in a..s, deriv χ t * Q t) - Q s * 1 := by ring
      _ = (∫ t in a..s, deriv χ t * Q t) -
          Q s * (∫ t in a..s, deriv χ t) := by rw [hmass']
      _ = ∫ t in a..s, (deriv χ t * Q t - Q s * deriv χ t) := by
        rw [intervalIntegral.integral_sub hterm1 hterm2]
        simp [intervalIntegral.integral_const_mul]
      _ = ∫ t in a..s, deriv χ t * (Q t - Q s) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [] with t ht
        ring_nf
  have hnorm : |∫ t in a..s, deriv χ t * (Q t - Q s)| ≤ η := by
    calc
      _ = ‖∫ t in a..s, deriv χ t * (Q t - Q s)‖ := by rw [Real.norm_eq_abs]
      _ ≤ ∫ t in a..s, ‖deriv χ t * (Q t - Q s)‖ :=
        intervalIntegral.norm_integral_le_integral_norm has.le
      _ = ∫ t in a..s, |deriv χ t * (Q t - Q s)| := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [] with t ht
        exact Real.norm_eq_abs _
      _ ≤ ∫ t in a..s, η * deriv χ t := by
        apply intervalIntegral.integral_mono_on has.le
        · exact (continuous_abs.comp_continuousOn
            ((hχ.continuous_deriv (by norm_num)).continuousOn.mul
              (hQband.sub continuousOn_const))).intervalIntegrable_of_Icc has.le
        · exact (continuous_const.mul (hχ.continuous_deriv (by norm_num))).intervalIntegrable a s
        · intro t ht
          have hderiv : 0 ≤ deriv χ t := cauchyTimeTranslationCutoff_deriv_nonneg hδpos
          rw [abs_mul, abs_of_nonneg hderiv]
          simpa [mul_comm] using
            mul_le_mul_of_nonneg_left (le_of_lt (hbandClose t ht)) hderiv
      _ = η := by
        rw [intervalIntegral.integral_const_mul]
        rw [hmass']
        ring
  have hclose : |(∫ t in a..s, deriv χ t * Q t) - Q s| ≤ η := by
    rw [hdecomp]
    exact hnorm
  have hdist : dist (∫ t in Set.Ioo 0 S, deriv χ t * Q t ∂volume) (Q s) ≤ η := by
    rw [Real.dist_eq, hband]
    exact hclose
  have hηε : η < ε := by dsimp [η]; linarith
  exact lt_of_le_of_lt hdist hηε


private theorem cauchyTimeTranslation_absIntegral_mul_le_sqrt
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (f g : α → ℝ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hpq : (2 : ℝ).HolderConjugate 2 :=
    (Real.holderConjugate_iff).2 ⟨by norm_num, by norm_num⟩
  have hholder := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq (p := 2) (q := 2) hpq
    (by simpa using hf) (by simpa using hg)
  have hprod : ∫ x, |f x| * |g x| ∂μ ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
    have hnormf : (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) =
        Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
      rw [Real.sqrt_eq_rpow]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with x
      simpa only [Real.norm_eq_abs, Real.rpow_ofNat] using sq_abs (f x)
    have hnormg : (∫ x, ‖g x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) =
        Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
      rw [Real.sqrt_eq_rpow]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with x
      simpa only [Real.norm_eq_abs, Real.rpow_ofNat] using sq_abs (g x)
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    simpa [Real.norm_eq_abs, hnormf, hnormg] using hholder
  calc
    |∫ x, f x * g x ∂μ| ≤ ∫ x, |f x * g x| ∂μ := abs_integral_le_integral_abs
    _ = ∫ x, |f x| * |g x| ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact abs_mul (f x) (g x)
    _ ≤ _ := hprod

private theorem cauchyTimeTranslation_testSlice_memLp {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ)
    (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (μ : Measure (GKEK.Phase d)) [IsFiniteMeasure μ] (r : ℝ) :
    MemLp (fun x => ψ (r, x)) 2 μ := by
  let K : Set (GKEK.Phase d) := Prod.snd '' tsupport ψ
  have hK : IsCompact K := hψ.2.isCompact.image continuous_snd
  have hslice : Continuous (fun x : GKEK.Phase d => ψ (r, x)) :=
    hψ.1.continuous.comp (continuous_const.prodMk continuous_id)
  have hsupport : Function.support (fun x : GKEK.Phase d => ψ (r, x)) ⊆ K := by
    intro x hx
    have hx' : (r, x) ∈ tsupport ψ := by
      apply tsupport_comp_subset_preimage ψ (by fun_prop)
      exact subset_tsupport _ hx
    exact ⟨(r, x), hx', rfl⟩
  have hcompact : HasCompactSupport (fun x : GKEK.Phase d => ψ (r, x)) :=
    HasCompactSupport.of_support_subset_isCompact hK hsupport
  exact hslice.memLp_of_hasCompactSupport hcompact

private theorem cauchyTimeTranslation_testSlice_square_tendsto {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ)
    (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (μ : Measure (GKEK.Phase d)) [IsFiniteMeasure μ] (s : ℝ) :
    Tendsto (fun t => ∫ x, (ψ (t - s, x) - ψ (0, x)) ^ 2 ∂μ) (𝓝 s) (𝓝 0) := by
  have hUC : UniformContinuous ψ := hψ.2.uniformContinuous_of_continuous hψ.1.continuous
  have hnonneg (t : ℝ) : 0 ≤ ∫ x, (ψ (t - s, x) - ψ (0, x)) ^ 2 ∂μ := by
    apply integral_nonneg
    intro x
    exact sq_nonneg _
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hm : 0 ≤ μ.real Set.univ := by
    rw [Measure.real_def]
    exact ENNReal.toReal_nonneg
  let η : ℝ := Real.sqrt (ε / (μ.real Set.univ + 1))
  have hη : 0 < η := by
    dsimp [η]
    apply Real.sqrt_pos.2
    apply div_pos hε
    linarith
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp hUC η hη
  filter_upwards [Metric.ball_mem_nhds s hδ] with t ht
  have hpoint (x : GKEK.Phase d) :
      (ψ (t - s, x) - ψ (0, x)) ^ 2 ≤ η ^ 2 := by
    have hdist : dist (t - s, x) (0, x) = |t - s| := by
      simp [dist_eq_norm]
    have hdiff := hclose (a := (t - s, x)) (b := (0, x)) (by simpa [dist_eq_norm] using ht)
    have habs : |ψ (t - s, x) - ψ (0, x)| ≤ η := by
      simpa [Real.dist_eq] using hdiff.le
    nlinarith [sq_abs (ψ (t - s, x) - ψ (0, x)), abs_nonneg (ψ (t - s, x) - ψ (0, x))]
  have hmem : MemLp (fun x => ψ (t - s, x) - ψ (0, x)) 2 μ :=
    (cauchyTimeTranslation_testSlice_memLp ψ hψ μ (t - s)).sub
      (cauchyTimeTranslation_testSlice_memLp ψ hψ μ 0)
  have hint : Integrable (fun x => (ψ (t - s, x) - ψ (0, x)) ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using
      hmem.integrable_norm_rpow (by norm_num) (by norm_num)
  have hconst : Integrable (fun _ : GKEK.Phase d => η ^ 2) μ := integrable_const _
  have hupper : ∫ x, (ψ (t - s, x) - ψ (0, x)) ^ 2 ∂μ ≤
      η ^ 2 * μ.real Set.univ := by
    calc
      _ ≤ ∫ _x, η ^ 2 ∂μ := integral_mono_ae hint hconst (ae_of_all μ hpoint)
      _ = η ^ 2 * μ.real Set.univ := by simp [integral_const, smul_eq_mul, mul_comm]
  have hηsq : η ^ 2 = ε / (μ.real Set.univ + 1) := by
    dsimp [η]
    exact Real.sq_sqrt (div_nonneg hε.le (by positivity))
  have hupper' : η ^ 2 * μ.real Set.univ < ε := by
    rw [hηsq]
    have hden : 0 < μ.real Set.univ + 1 := by linarith
    field_simp [ne_of_gt hden]
    nlinarith [hm, hε]
  have hbound := hupper.trans_lt hupper'
  simpa [Real.dist_eq, abs_of_nonneg (hnonneg t)] using hbound

private theorem cauchyTimeTranslation_movingTestPairing_tendsto {d : ℕ}
    (μ : Measure (GKEK.Phase d)) [IsFiniteMeasure μ]
    (v : ℝ → GKEK.Phase d → ℝ) (T s : ℝ) (hs : s ∈ Set.Icc 0 T)
    (hcont : ∀ t₀ ∈ Set.Icc 0 T,
      Tendsto (fun t => ∫ x, (v t x - v t₀ x) ^ 2 ∂μ)
        (𝓝[Set.Icc 0 T] t₀) (𝓝 0))
    (hslice : ∀ t ∈ Set.Icc 0 T, MemLp (v t) 2 μ)
    (ψ : ℝ × GKEK.Phase d → ℝ)
    (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ) :
    Tendsto (fun t => ∫ x, v t x * ψ (t - s, x) ∂μ)
      (𝓝[Set.Icc 0 T] s) (𝓝 (∫ x, v s x * ψ (0, x) ∂μ)) := by
  let q : ℝ → ℝ := fun t => ∫ x, (v t x - v s x) ^ 2 ∂μ
  let r : ℝ → ℝ := fun t => ∫ x, (ψ (t - s, x) - ψ (0, x)) ^ 2 ∂μ
  let m : ℝ → ℝ := fun t => ∫ x, (v t x) ^ 2 ∂μ
  let A : ℝ → ℝ := fun t => ∫ x, (v t x - v s x) * ψ (0, x) ∂μ
  let B : ℝ → ℝ := fun t => ∫ x, v t x * (ψ (t - s, x) - ψ (0, x)) ∂μ
  let F : ℝ → ℝ := fun t => ∫ x, v t x * ψ (t - s, x) ∂μ
  have hq : Tendsto q (𝓝[Set.Icc 0 T] s) (𝓝 0) := by
    simpa [q] using hcont s hs
  have hroot : Tendsto (fun t => Real.sqrt (q t)) (𝓝[Set.Icc 0 T] s) (𝓝 0) := by
    simpa [q, Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hq
  have hr : Tendsto r (𝓝[Set.Icc 0 T] s) (𝓝 0) := by
    have h := cauchyTimeTranslation_testSlice_square_tendsto ψ hψ μ s
    simpa [r] using h.mono_left (nhdsWithin_le_nhds)
  have hrroot : Tendsto (fun t => Real.sqrt (r t)) (𝓝[Set.Icc 0 T] s) (𝓝 0) := by
    simpa [r, Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hr
  have htest0 : MemLp (fun x => ψ (0, x)) 2 μ :=
    cauchyTimeTranslation_testSlice_memLp ψ hψ μ 0
  have htest0sq : Integrable (fun x => (ψ (0, x)) ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using
      htest0.integrable_norm_rpow (by norm_num) (by norm_num)
  have htest0sq_nonneg : 0 ≤ ∫ x, (ψ (0, x)) ^ 2 ∂μ := by
    apply integral_nonneg
    intro x
    exact sq_nonneg _
  have htest0root_nonneg : 0 ≤ Real.sqrt (∫ x, (ψ (0, x)) ^ 2 ∂μ) := Real.sqrt_nonneg _
  have hA_bound : ∀ᶠ t in 𝓝[Set.Icc 0 T] s,
      |A t| ≤ Real.sqrt (q t) * Real.sqrt (∫ x, (ψ (0, x)) ^ 2 ∂μ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hdiff : MemLp (fun x => v t x - v s x) 2 μ := (hslice t ht).sub (hslice s hs)
    have hbound := cauchyTimeTranslation_absIntegral_mul_le_sqrt μ
      (fun x => v t x - v s x) (fun x => ψ (0, x)) hdiff htest0
    simpa [A, q] using hbound
  have hA_tendsto : Tendsto A (𝓝[Set.Icc 0 T] s) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hsmall : ∀ᶠ t in 𝓝[Set.Icc 0 T] s,
        Real.sqrt (q t) * Real.sqrt (∫ x, (ψ (0, x)) ^ 2 ∂μ) < ε := by
      have hmul := hroot.mul_const (Real.sqrt (∫ x, (ψ (0, x)) ^ 2 ∂μ))
      have hlim : 0 * Real.sqrt (∫ x, (ψ (0, x)) ^ 2 ∂μ) < ε := by
        simpa using hε
      filter_upwards [hmul.eventually (Iio_mem_nhds hlim)] with t ht
      simpa [mul_comm] using ht
    filter_upwards [hA_bound, hsmall] with t hbound hsmall
    simpa [Real.dist_eq, abs_of_nonneg (abs_nonneg (A t))] using lt_of_le_of_lt hbound hsmall
  have hm_s_nonneg : 0 ≤ m s := by
    dsimp [m]
    apply integral_nonneg
    intro x
    exact sq_nonneg _
  have hm_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[Set.Icc 0 T] s, m t ≤ C := by
    let C : ℝ := 8 + 2 * m s
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hqsmall : ∀ᶠ t in 𝓝[Set.Icc 0 T] s, q t < 4 := by
      have hsmall := hroot.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 2))
      filter_upwards [hsmall] with t ht
      have hqnonneg : 0 ≤ q t := by
        dsimp [q]
        apply integral_nonneg
        intro x
        exact sq_nonneg _
      have hsquare := Real.sq_sqrt hqnonneg
      have hsqrt_nonneg := Real.sqrt_nonneg (q t)
      dsimp [q] at hsquare
      dsimp [q] at hsqrt_nonneg
      nlinarith
    have hm_est : ∀ᶠ t in 𝓝[Set.Icc 0 T] s, m t ≤ C := by
      filter_upwards [self_mem_nhdsWithin, hqsmall] with t ht htq
      have hdiffMem : MemLp (fun x => v t x - v s x) 2 μ := (hslice t ht).sub (hslice s hs)
      have hdiffSq : Integrable (fun x => (v t x - v s x) ^ 2) μ := by
        simpa [Real.norm_eq_abs, sq_abs] using
          hdiffMem.integrable_norm_rpow (by norm_num) (by norm_num)
      have hvsSq : Integrable (fun x => (v s x) ^ 2) μ := by
        simpa [Real.norm_eq_abs, sq_abs] using
          (hslice s hs).integrable_norm_rpow (by norm_num) (by norm_num)
      have hvtSq : Integrable (fun x => (v t x) ^ 2) μ := by
        simpa [Real.norm_eq_abs, sq_abs] using
          (hslice t ht).integrable_norm_rpow (by norm_num) (by norm_num)
      have hpoint (x : GKEK.Phase d) : (v t x) ^ 2 ≤
          2 * (v t x - v s x) ^ 2 + 2 * (v s x) ^ 2 := by
        nlinarith [sq_nonneg (v t x - 2 * v s x)]
      have hmajorInt : Integrable
          (fun x => 2 * (v t x - v s x) ^ 2 + 2 * (v s x) ^ 2) μ :=
        (hdiffSq.const_mul 2).add (hvsSq.const_mul 2)
      have hmajor : ∫ x, (v t x) ^ 2 ∂μ ≤
          2 * q t + 2 * m s := by
        calc
          _ ≤ ∫ x, (2 * (v t x - v s x) ^ 2 + 2 * (v s x) ^ 2) ∂μ :=
            integral_mono_ae hvtSq hmajorInt (ae_of_all μ hpoint)
          _ = 2 * q t + 2 * m s := by
            rw [integral_add (hdiffSq.const_mul 2) (hvsSq.const_mul 2)]
            simp [q, m, integral_const_mul]
      dsimp [m, C]
      dsimp [m] at hmajor ⊢
      linarith
    exact ⟨C, hC, hm_est⟩
  rcases hm_bound with ⟨Cm, hCm, hm_eventually⟩
  have hB_bound : ∀ᶠ t in 𝓝[Set.Icc 0 T] s,
      |B t| ≤ Real.sqrt Cm * Real.sqrt (r t) := by
    filter_upwards [self_mem_nhdsWithin, hm_eventually] with t ht hmt
    have htestt : MemLp (fun x => ψ (t - s, x)) 2 μ :=
      cauchyTimeTranslation_testSlice_memLp ψ hψ μ (t - s)
    have htestDiff : MemLp (fun x => ψ (t - s, x) - ψ (0, x)) 2 μ :=
      htestt.sub htest0
    have hbound := cauchyTimeTranslation_absIntegral_mul_le_sqrt μ
      (v t) (fun x => ψ (t - s, x) - ψ (0, x)) (hslice t ht) htestDiff
    have hmt_nonneg : 0 ≤ m t := by
      dsimp [m]
      apply integral_nonneg
      intro x
      exact sq_nonneg _
    have hsqrtm : Real.sqrt (m t) ≤ Real.sqrt Cm := Real.sqrt_le_sqrt hmt
    have hrnonneg : 0 ≤ Real.sqrt (r t) := Real.sqrt_nonneg _
    have hbound' : |B t| ≤ Real.sqrt (m t) * Real.sqrt (r t) := by
      simpa [B, m, r] using hbound
    exact hbound'.trans (mul_le_mul_of_nonneg_right hsqrtm hrnonneg)
  have hB_tendsto : Tendsto B (𝓝[Set.Icc 0 T] s) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hmul : Tendsto (fun t => Real.sqrt Cm * Real.sqrt (r t))
        (𝓝[Set.Icc 0 T] s) (𝓝 (Real.sqrt Cm * 0)) := by
      exact tendsto_const_nhds.mul hrroot
    have hlim : Real.sqrt Cm * 0 < ε := by simpa using hε
    have hsmall : ∀ᶠ t in 𝓝[Set.Icc 0 T] s, Real.sqrt Cm * Real.sqrt (r t) < ε := by
      filter_upwards [hmul.eventually (Iio_mem_nhds hlim)] with t ht
      simpa using ht
    filter_upwards [hB_bound, hsmall] with t hbound hsmall
    simpa [Real.dist_eq, abs_of_nonneg (abs_nonneg (B t))] using lt_of_le_of_lt hbound hsmall
  have hF_eq : ∀ᶠ t in 𝓝[Set.Icc 0 T] s, F t = F s + A t + B t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hdiff : MemLp (fun x => v t x - v s x) 2 μ := (hslice t ht).sub (hslice s hs)
    have htestt : MemLp (fun x => ψ (t - s, x)) 2 μ :=
      cauchyTimeTranslation_testSlice_memLp ψ hψ μ (t - s)
    have htest0 : MemLp (fun x => ψ (0, x)) 2 μ := htest0
    have hprod1 : Integrable (fun x => (v t x - v s x) * ψ (0, x)) μ :=
      hdiff.integrable_mul htest0
    have hprod2 : Integrable (fun x => v s x * ψ (0, x)) μ :=
      (hslice s hs).integrable_mul htest0
    have hprod3 : Integrable (fun x => v t x * (ψ (t - s, x) - ψ (0, x))) μ := by
      exact (hslice t ht).integrable_mul (htestt.sub htest0)
    have hprod4 : Integrable (fun x => v t x * ψ (t - s, x)) μ :=
      (hslice t ht).integrable_mul htestt
    have hpoint (x : GKEK.Phase d) :
        v t x * ψ (t - s, x) =
          v s x * ψ (0, x) + (v t x - v s x) * ψ (0, x) +
            v t x * (ψ (t - s, x) - ψ (0, x)) := by ring
    have hpointInt :
        ∫ x, v t x * ψ (t - s, x) ∂μ =
          ∫ x, v s x * ψ (0, x) ∂μ +
            ∫ x, (v t x - v s x) * ψ (0, x) ∂μ +
              ∫ x, v t x * (ψ (t - s, x) - ψ (0, x)) ∂μ := by
      calc
        _ = ∫ x, v s x * ψ (0, x) + (v t x - v s x) * ψ (0, x) +
            v t x * (ψ (t - s, x) - ψ (0, x)) ∂μ :=
          integral_congr_ae (ae_of_all μ hpoint)
        _ = ∫ x, (v s x * ψ (0, x) + (v t x - v s x) * ψ (0, x)) +
            v t x * (ψ (t - s, x) - ψ (0, x)) ∂μ := by
          exact integral_congr_ae (ae_of_all μ (fun x => by ring))
        _ = (∫ x, v s x * ψ (0, x) + (v t x - v s x) * ψ (0, x) ∂μ) +
            ∫ x, v t x * (ψ (t - s, x) - ψ (0, x)) ∂μ :=
          integral_add (hprod2.add hprod1) hprod3
        _ = _ := by rw [integral_add hprod2 hprod1]
    simpa [F, A, B, add_assoc] using hpointInt
  have hsum : Tendsto (fun t => A t + B t) (𝓝[Set.Icc 0 T] s) (𝓝 0) := by
    simpa using hA_tendsto.add hB_tendsto
  have hF_tendsto : Tendsto F (𝓝[Set.Icc 0 T] s) (𝓝 (F s)) := by
    have htarget : Tendsto (fun t => (F s + A t) + B t)
        (𝓝[Set.Icc 0 T] s) (𝓝 (F s)) := by
      simpa using (tendsto_const_nhds.add hA_tendsto).add hB_tendsto
    have hgeq : (fun t => (F s + A t) + B t) =ᶠ[𝓝[Set.Icc 0 T] s] F :=
      hF_eq.mono fun t ht => by simpa [add_assoc] using ht.symm
    exact htarget.congr' hgeq
  simpa [F] using hF_tendsto

private theorem cauchyTimeTranslation_movingTestPairing_continuous {d : ℕ}
    (μ : Measure (GKEK.Phase d)) [IsFiniteMeasure μ]
    (v : ℝ → GKEK.Phase d → ℝ) (S s : ℝ)
    (hcont : ∀ t₀ ∈ Set.Icc 0 S,
      Tendsto (fun t => ∫ x, (v t x - v t₀ x) ^ 2 ∂μ)
        (𝓝[Set.Icc 0 S] t₀) (𝓝 0))
    (hslice : ∀ t ∈ Set.Icc 0 S, MemLp (v t) 2 μ)
    (ψ : ℝ × GKEK.Phase d → ℝ)
    (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ) :
    ContinuousOn (fun t => ∫ x, v t x * ψ (t - s, x) ∂μ) (Set.Icc 0 S) := by
  intro t₀ ht₀
  let ξ : ℝ × GKEK.Phase d → ℝ := fun z => ψ (z.1 + (t₀ - s), z.2)
  let e : Homeomorph (ℝ × GKEK.Phase d) (ℝ × GKEK.Phase d) :=
    { toFun := fun z => (z.1 + (t₀ - s), z.2)
      invFun := fun z => (z.1 - (t₀ - s), z.2)
      left_inv := by intro z; exact Prod.ext (by ring) rfl
      right_inv := by intro z; exact Prod.ext (by ring) rfl
      continuous_toFun := (continuous_fst.add continuous_const).prodMk continuous_snd
      continuous_invFun := (continuous_fst.sub continuous_const).prodMk continuous_snd }
  have hecd : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      (z.1 + (t₀ - s), z.2)) := by fun_prop
  have hξfun : ξ = ψ ∘ (e : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d) := by
    funext z
    rfl
  have hξ : GKEK.IsSmoothCompactTimePhaseTest ξ := by
    refine ⟨?_, ?_⟩
    · rw [hξfun]
      exact hψ.1.comp hecd
    · rw [hξfun]
      exact hψ.2.comp_homeomorph e
  have hpair := cauchyTimeTranslation_movingTestPairing_tendsto
    μ v S t₀ ht₀ hcont hslice ξ hξ
  have hpairEq (t : ℝ) :
      (∫ x, v t x * ξ (t - t₀, x) ∂μ) = ∫ x, v t x * ψ (t - s, x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [] with x
    simp [ξ]
  have heq : (fun t => ∫ x, v t x * ξ (t - t₀, x) ∂μ) =ᶠ[𝓝[Set.Icc 0 S] t₀]
      (fun t => ∫ x, v t x * ψ (t - s, x) ∂μ) :=
    Filter.Eventually.of_forall hpairEq
  have htarget : (∫ x, v t₀ x * ξ (0, x) ∂μ) =
      ∫ x, v t₀ x * ψ (t₀ - s, x) ∂μ := by
    simpa using hpairEq t₀
  change Tendsto (fun t => ∫ x, v t x * ψ (t - s, x) ∂μ)
    (𝓝[Set.Icc 0 S] t₀) (𝓝 (∫ x, v t₀ x * ψ (t₀ - s, x) ∂μ))
  simpa [htarget] using hpair.congr' heq

/-- The time translation step in the proof of item (item:cauchy-existence). A bounded
continuous-in-space representative of the positive-time Gibbs trace can be chosen from the
finite-strip evolution estimate. -/
theorem cauchyTimeTranslation_boundedTraceRepresentative {d : ℕ}
    (hd : 1 ≤ d) (direction : GKEK.KineticOperatorDirection)
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (f : GKEK.Phase d → ℝ) (g₀ : GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (hu : kineticCauchySolution direction U hU_lip hU_nonneg hU_confined
      γ hγ ε hε f (fun z => g₀ z.2) κ u)
    (s : ℝ) (hs : 0 < s) :
    ∃ f_s : GKEK.Phase d → ℝ,
      Measurable f_s ∧ (∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f_s x| ≤ C) ∧
      f_s =ᵐ[GKEK.gibbs U ε] u s := by
  classical
  rcases hu with ⟨_, _, _, hf_bound, hκ_bound, hg_bound, hκ_nonneg, hu_strip⟩
  let T : ℝ := s + 1
  have hT : 0 < T := by dsimp [T]; linarith
  have hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U := hU_confined
  have hdata : GKEK.IsBoundedKineticCauchyData T f (fun z => g₀ z.2) κ := by
    refine ⟨hf_bound, ?_, hκ_bound, hκ_nonneg⟩
    unfold GKEK.EssentiallyBoundedOn at *
    apply hg_bound.mono_measure
    apply Measure.restrict_mono_set volume
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact ⟨ht.1, hx⟩
  have hExist :=
    (GKEK.Internal.Cauchy.pdeKineticEvolution hd U γ ε hγ hε hU_lip).2.2.1
      T hT hU_nonneg hConf f (fun z => g₀ z.2) κ hdata direction
  rcases hExist with ⟨v, hv, huniq, hvBound, _, _, hRep⟩
  rcases hRep with ⟨vCont, hvCont, hvContAE, _⟩
  have huT : GKEK.IsKineticCauchySolution direction U γ ε T f
      (fun z => g₀ z.2) κ u := hu_strip T hT
  have huniqS := huniq u huT s ⟨le_of_lt hs, by dsimp [T]; linarith⟩
  have hboundS := hvBound s ⟨le_of_lt hs, by dsimp [T]; linarith⟩
  let C : ℝ := (eLpNorm f ⊤ volume).toReal +
    s * (eLpNorm (fun z : ℝ × GKEK.Phase d => g₀ z.2) ⊤
      ((volume.restrict (Set.Ioo 0 T)).prod volume)).toReal
  have hCnonneg : 0 ≤ C := by
    dsimp [C]
    positivity
  have hGibbsVolume : GKEK.gibbs U ε ≪ volume := by
    dsimp [GKEK.gibbs]
    exact MeasureTheory.withDensity_absolutelyContinuous _ _
  have hvContAE_s : (fun x => vCont (s, x)) =ᵐ[volume] v s :=
    hvContAE s hs (by dsimp [T]; linarith)
  have hvContAE_s_gibbs : (fun x => vCont (s, x)) =ᵐ[GKEK.gibbs U ε] v s :=
    hGibbsVolume.ae_eq hvContAE_s
  have hvBoundGibbs : ∀ᵐ x ∂GKEK.gibbs U ε,
      |v s x| ≤ (eLpNorm f ⊤ volume).toReal +
        s * (eLpNorm (fun z : ℝ × GKEK.Phase d => g₀ z.2) ⊤
          ((volume.restrict (Set.Ioo 0 T)).prod volume)).toReal := hboundS
  have hSliceContinuous : Continuous (fun x : GKEK.Phase d => vCont (s, x)) := by
    apply continuousOn_univ.mp
    apply hvCont.comp (continuous_const.prodMk continuous_id).continuousOn
    intro x hx
    change s ∈ Set.Ioc 0 T ∧ x ∈ Set.univ
    exact ⟨⟨hs, by dsimp [T]; linarith⟩, Set.mem_univ _⟩
  let f_s : GKEK.Phase d → ℝ := fun x =>
    max (-C) (min (vCont (s, x)) C)
  have hf_s_meas : Measurable f_s := by
    dsimp [f_s]
    exact Measurable.max measurable_const
      (Measurable.min hSliceContinuous.measurable measurable_const)
  have hf_s_bound : ∀ x, |f_s x| ≤ C := by
    intro x
    rw [abs_le]
    constructor
    · exact le_max_left _ _
    · exact max_le (by linarith) (min_le_right _ _)
  have hvContBound : ∀ᵐ x ∂GKEK.gibbs U ε,
      |vCont (s, x)| ≤ (eLpNorm f ⊤ volume).toReal +
        s * (eLpNorm (fun z : ℝ × GKEK.Phase d => g₀ z.2) ⊤
          ((volume.restrict (Set.Ioo 0 T)).prod volume)).toReal := by
    filter_upwards [hvContAE_s_gibbs, hvBoundGibbs] with x hEq hBound
    simpa [hEq] using hBound
  have hvContBoundC : ∀ᵐ x ∂GKEK.gibbs U ε, |vCont (s, x)| ≤ C := by
    filter_upwards [hvContBound] with x hx
    simpa [C] using hx
  have hclamp : f_s =ᵐ[GKEK.gibbs U ε] (fun x => vCont (s, x)) := by
    filter_upwards [hvContBoundC] with x hx
    dsimp [f_s]
    rcases abs_le.mp hx with ⟨hlo, hhi⟩
    simp [max_eq_right hlo, min_eq_left hhi]
  have hfinal : f_s =ᵐ[GKEK.gibbs U ε] u s := by
    exact hclamp.trans (hvContAE_s_gibbs.trans huniqS)
  exact ⟨f_s, hf_s_meas, ⟨C, hCnonneg, hf_s_bound⟩, hfinal⟩

set_option linter.style.haveILetI false in
private theorem cauchyTimeTranslation_weakShift {d : ℕ}
    (direction : GKEK.KineticOperatorDirection)
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (f g₀ κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (s T : ℝ) (hs : 0 < s) (hT : 0 < T)
    (f_s : GKEK.Phase d → ℝ)
    (hf_s : f_s =ᵐ[GKEK.gibbs U ε] u s)
    (huS : GKEK.IsKineticCauchySolution direction U γ ε (s + T)
      f (fun z => g₀ z.2) κ u) :
    GKEK.KineticCauchyWeakForm direction U γ ε T f_s
      (fun z => g₀ z.2) κ (fun t x => u (t + s) x) := by
  classical
  intro ψ hψ
  let S : ℝ := s + T
  let μ : Measure (GKEK.Phase d) := GKEK.gibbs U ε
  let τ : Measure ℝ := volume.restrict (Set.Ioo 0 S)
  let ν : Measure (ℝ × GKEK.Phase d) := τ.prod μ
  let νL : Measure (ℝ × GKEK.Phase d) := τ.prod volume
  let D : Set (ℝ × GKEK.Phase d) := Set.Ioo 0 S ×ˢ Set.univ
  let ξ : ℝ × GKEK.Phase d → ℝ := fun z => ψ (z.1 - s, z.2)
  let K : Set (ℝ × GKEK.Phase d) := tsupport ξ
  have hSpos : 0 < S := by dsimp [S]; linarith
  have hsS : s < S := by dsimp [S]; linarith
  have hμle : μ ≤ volume := by
    change GKEK.gibbs U ε ≤ volume
    rw [GKEK.gibbs]
    calc
      volume.withDensity (fun x => ENNReal.ofReal
          (Real.exp (-GKEK.ham U x / ε))) ≤
          volume.withDensity (fun _ : GKEK.Phase d => (1 : ℝ≥0∞)) := by
        apply withDensity_mono
        filter_upwards [] with x
        apply ENNReal.ofReal_le_one.mpr
        rw [Real.exp_le_one_iff]
        have hham : 0 ≤ GKEK.ham U x := by
          rw [GKEK.ham]
          exact add_nonneg (hU_nonneg x.q) (by positivity)
        have hquot : 0 ≤ GKEK.ham U x / ε := div_nonneg hham hε.le
        have hneg : -GKEK.ham U x / ε = -(GKEK.ham U x / ε) := by ring
        rw [hneg]
        linarith
      _ = volume := by
        change volume.withDensity (1 : GKEK.Phase d → ℝ≥0∞) = volume
        exact withDensity_one
  have hνle : ν ≤ νL := by
    dsimp [ν, νL, τ, μ]
    exact Measure.prod_mono le_rfl hμle
  have hνLvol : νL ≤ volume.prod volume := by
    dsimp [νL, τ]
    exact Measure.prod_mono Measure.restrict_le_self le_rfl
  have hνvol : ν ≤ volume.prod volume := hνle.trans hνLvol
  have hνLeq : νL = (volume.prod volume).restrict D := by
    dsimp [νL, τ, D]
    rw [Measure.restrict_prod_eq_prod_univ]
  have hdataS : GKEK.IsBoundedKineticCauchyData S f
      (fun z => g₀ z.2) κ := by
    simpa [S] using huS.data.2
  rcases hdataS with ⟨_, hgS, hκS, _⟩
  have hDclosed : D ⊆ Set.Icc 0 S ×ˢ Set.univ := by
    rintro ⟨t, x⟩ ⟨⟨ht0, htS⟩, hx⟩
    exact ⟨⟨ht0.le, htS.le⟩, hx⟩
  have huL : MemLp (Function.uncurry u) ⊤ νL := by
    have huD := huS.bounded.mono_measure (Measure.restrict_mono_set volume hDclosed)
    rw [hνLeq]
    exact huD
  have hgL : MemLp (fun z : ℝ × GKEK.Phase d => g₀ z.2) ⊤ νL := by
    change MemLp (fun z : ℝ × GKEK.Phase d => g₀ z.2) ⊤
      (volume.restrict D) at hgS
    rw [hνLeq]
    exact hgS
  haveI instWellsCauchyTimeTranslationFiniteTime : IsFiniteMeasure τ := by
    refine ⟨?_⟩
    dsimp [τ]
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top
  have hκL : MemLp (fun z : ℝ × GKEK.Phase d => κ z.2) ⊤ νL := by
    have hκVol : MemLp κ ⊤ volume := by
      simpa [GKEK.EssentiallyBoundedOn] using hκS
    simpa [νL, τ, Measure.restrict_univ] using hκVol.comp_snd τ
  have huν := huL.mono_measure hνle
  have hgν := hgL.mono_measure hνle
  have hκν := hκL.mono_measure hνle
  have htestSmooth : ContDiff ℝ ∞ ξ := by
    exact (hψ.1.1).comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
  have htestCompact : HasCompactSupport ξ := by
    let e : Homeomorph (ℝ × GKEK.Phase d) (ℝ × GKEK.Phase d) :=
      { toFun := fun z => (z.1 - s, z.2)
        invFun := fun z => (z.1 + s, z.2)
        left_inv := by intro z; exact Prod.ext (by ring) rfl
        right_inv := by intro z; exact Prod.ext (by ring) rfl
        continuous_toFun := (continuous_fst.sub continuous_const).prodMk continuous_snd
        continuous_invFun := (continuous_fst.add continuous_const).prodMk continuous_snd }
    change HasCompactSupport (ψ ∘ (e : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d))
    exact hψ.1.2.comp_homeomorph e
  have hξtest : GKEK.IsSmoothCompactTimePhaseTest ξ := ⟨htestSmooth, htestCompact⟩
  have hK : IsCompact K := by simpa [K, HasCompactSupport] using hξtest.2
  have hKmeas : MeasurableSet K := hK.measurableSet
  have hνKle : (ν.restrict K) ≤ (volume.prod volume).restrict K :=
    Measure.restrict_mono_measure hνvol K
  have hsourceK : MemLp (fun z : ℝ × GKEK.Phase d => g₀ z.2) ⊤ (ν.restrict K) :=
    (hgν.mono_measure (Measure.restrict_le_self))
  have huK : MemLp (Function.uncurry u) ⊤ (ν.restrict K) :=
    huν.mono_measure Measure.restrict_le_self
  have hκK : MemLp (fun z : ℝ × GKEK.Phase d => κ z.2) ⊤ (ν.restrict K) :=
    hκν.mono_measure Measure.restrict_le_self
  have hLipUniv : LocallyLipschitzOn
      (GKEK.Phase.q '' Prod.snd '' (Set.univ : Set (ℝ × GKEK.Phase d))) U := by
    have hLipAll : LocallyLipschitzOn (Set.univ : Set (GKEK.Pos d)) U := by
      simpa [LocallyLipschitzOn, LocallyLipschitz] using hU_lip
    exact hLipAll.mono (Set.subset_univ _)
  obtain ⟨hAmeas, _, hAsupport, _, COp, hCOp, hAbounds⟩ :=
    GKEK.Internal.Cauchy.weightedTestsEquivalenceParabolicOperatorData
      U γ ε hγ hε Set.univ isOpen_univ hLipUniv direction ξ hξtest (Set.subset_univ _)
  let A : ℝ × GKEK.Phase d → ℝ := fun z =>
    -GKEK.dT ξ z - GKEK.gibbsAdjointTestOperator direction U γ ε ξ z
  let E : ℝ × GKEK.Phase d → ℝ := fun z =>
    u z.1 z.2 * (A z + κ z.2 * ξ z)
  let R : ℝ × GKEK.Phase d → ℝ := fun z => g₀ z.2 * ξ z
  let H : ℝ × GKEK.Phase d → ℝ := fun z => u z.1 z.2 * ξ z
  have hAmeas' : Measurable A := by simpa [A] using hAmeas
  have hAsupport' : tsupport A ⊆ K := by simpa [A, K] using hAsupport
  have hAonK : ∀ᵐ z ∂(ν.restrict K), ‖A z‖ ≤ COp := by
    have hLeb : ∀ᵐ z ∂((volume.prod volume).restrict K), ‖A z‖ ≤ COp := by
      filter_upwards [hAbounds] with z hz
      simpa [A, K] using hz.1
    exact (Measure.absolutelyContinuous_of_le hνKle).ae_le hLeb
  have hAzero : ∀ z, z ∉ K → A z = 0 := by
    intro z hz
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact hz (hAsupport' h)
  have hAonK' : ∀ᵐ z ∂ν, z ∈ K → ‖A z‖ ≤ COp :=
    (ae_restrict_iff' hKmeas).1 hAonK
  have hAbound : ∀ᵐ z ∂ν, ‖A z‖ ≤ max COp 0 := by
    filter_upwards [hAonK'] with z hz
    by_cases hzk : z ∈ K
    · exact (hz hzk).trans (le_max_left _ _)
    · rw [hAzero z hzk]
      simp
  have hAmemK : MemLp A ⊤ (ν.restrict K) := by
    apply memLp_top_of_bound hAmeas'.aestronglyMeasurable COp
    exact hAonK
  obtain ⟨Bψ, hBψ⟩ := hK.exists_bound_of_continuousOn htestSmooth.continuous.continuousOn
  let Cψ : ℝ := |Bψ| + 1
  have hξbound : ∀ z, ‖ξ z‖ ≤ Cψ := by
    intro z
    by_cases hz : z ∈ K
    · exact (hBψ z hz).trans (by dsimp [Cψ]; linarith [le_abs_self Bψ])
    · have hzero : ξ z = 0 := image_eq_zero_of_notMem_tsupport hz
      have hC : 0 ≤ |Bψ| + 1 := add_nonneg (abs_nonneg Bψ) (by norm_num)
      simpa [hzero, Cψ] using hC
  have hξmemK : MemLp ξ ⊤ (ν.restrict K) := by
    apply memLp_top_of_bound htestSmooth.continuous.measurable.aestronglyMeasurable Cψ
    exact ae_of_all _ hξbound
  haveI instWellsCauchyTranslationCompactStripFinite :
      IsFiniteMeasure (ν.restrict K) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    calc
      ν K ≤ (volume.prod volume) K := hνvol K
      _ < ⊤ := by simpa [Measure.volume_eq_prod] using hK.measure_lt_top
  have hE_memK : MemLp E ⊤ (ν.restrict K) := by
    have hcoef : MemLp (fun z => A z + κ z.2 * ξ z) ⊤ (ν.restrict K) :=
      hAmemK.add
        (MemLp.mul (p := ⊤) (q := ⊤) (r := ⊤) hκK hξmemK)
    have hprod := MemLp.mul (p := ⊤) (q := ⊤) (r := ⊤) huK hcoef
    change MemLp (Function.uncurry u *
      (fun z => A z + κ z.2 * ξ z)) ⊤ (ν.restrict K) at hprod
    change MemLp (Function.uncurry u *
      (fun z => A z + κ z.2 * ξ z)) ⊤ (ν.restrict K)
    exact hprod
  have hR_memK : MemLp R ⊤ (ν.restrict K) := by
    have hprod := MemLp.mul (p := ⊤) (q := ⊤) (r := ⊤) hsourceK hξmemK
    change MemLp ((fun z => g₀ z.2) * ξ) ⊤ (ν.restrict K)
    exact hprod
  have hH_memK : MemLp H ⊤ (ν.restrict K) := by
    have hprod := MemLp.mul (p := ⊤) (q := ⊤) (r := ⊤) huK hξmemK
    change MemLp (Function.uncurry u * ξ) ⊤ (ν.restrict K)
    exact hprod
  have hE_intK : Integrable E (ν.restrict K) := hE_memK.integrable (by norm_num)
  have hR_intK : Integrable R (ν.restrict K) := hR_memK.integrable (by norm_num)
  have hH_intK : Integrable H (ν.restrict K) := hH_memK.integrable (by norm_num)
  have hEzero : ∀ z, z ∉ K → E z = 0 := by
    intro z hz
    simp [E, ξ, hAzero z hz, image_eq_zero_of_notMem_tsupport hz]
  have hRzero : ∀ z, z ∉ K → R z = 0 := by
    intro z hz
    simp [R, image_eq_zero_of_notMem_tsupport hz]
  have hHzero : ∀ z, z ∉ K → H z = 0 := by
    intro z hz
    simp [H, image_eq_zero_of_notMem_tsupport hz]
  have hEindicator : K.indicator E = E := by
    funext z
    by_cases hz : z ∈ K <;> simp [hz, hEzero z]
  have hRindicator : K.indicator R = R := by
    funext z
    by_cases hz : z ∈ K <;> simp [hz, hRzero z]
  have hHindicator : K.indicator H = H := by
    funext z
    by_cases hz : z ∈ K <;> simp [hz, hHzero z]
  have hEint : Integrable E ν := by
    rw [← hEindicator]
    exact (integrable_indicator_iff hKmeas).2 hE_intK
  have hRint : Integrable R ν := by
    rw [← hRindicator]
    exact (integrable_indicator_iff hKmeas).2 hR_intK
  have hHint : Integrable H ν := by
    rw [← hHindicator]
    exact (integrable_indicator_iff hKmeas).2 hH_intK
  have hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U := hU_confined
  letI instWellsCauchyTimeTranslationGibbsFinite : IsFiniteMeasure μ :=
    GKEK.Internal.Cauchy.pdeKineticEvolutionComparisonGibbsFinite
      U ε hε hU_lip hConf
  let Q : ℝ → ℝ := fun t => ∫ x, u t x * ψ (t - s, x) ∂μ
  have hQcontinuous : ContinuousOn Q (Set.Icc 0 S) :=
    cauchyTimeTranslation_movingTestPairing_continuous μ u S s
      huS.cont_L2 huS.slice_L2 ψ hψ.1
  have hQtrace : Q s = ∫ x, f_s x * ψ (0, x) ∂μ := by
    have heq : (fun x => u s x * ψ (0, x)) =ᵐ[μ]
        (fun x => f_s x * ψ (0, x)) := by
      filter_upwards [hf_s] with x hx
      rw [← hx]
    change (∫ x, u s x * ψ (s - s, x) ∂μ) = _
    rw [sub_self]
    exact integral_congr_ae heq
  have hcutE := cauchyTimeTranslation_cutoffIntegral_tendsto μ s T hs E hEint
  have hcutR := cauchyTimeTranslation_cutoffIntegral_tendsto μ s T hs R hRint
  have hDbarmeas : MeasurableSet
      (Set.Ici s ×ˢ (Set.univ : Set (GKEK.Phase d))) :=
    measurableSet_Ici.prod MeasurableSet.univ
  have hνDbar : ν.restrict (Set.Ici s ×ˢ Set.univ) =
      (volume.restrict (Set.Ioo s S)).prod μ := by
    change (τ.prod μ).restrict (Set.Ici s ×ˢ Set.univ) = _
    rw [← Measure.restrict_prod_eq_prod_univ]
    congr 1
    dsimp [τ]
    rw [Measure.restrict_restrict measurableSet_Ici]
    rw [show Set.Ici s ∩ Set.Ioo 0 S = Set.Ico s S by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ici, Set.mem_Ico]
      constructor
      · rintro ⟨hts, ⟨ht0, htS⟩⟩
        exact ⟨hts, htS⟩
      · rintro ⟨hts, htS⟩
        exact ⟨hts, ⟨by linarith [hs], htS⟩⟩]
    exact Measure.restrict_congr_set Ioo_ae_eq_Ico.symm
  have hcutE_open : (∫ z,
      (Set.Ici s ×ˢ Set.univ).indicator E z ∂ν) =
      ∫ z, E z ∂((volume.restrict (Set.Ioo s S)).prod μ) := by
    calc
      _ = ∫ z in (Set.Ici s ×ˢ Set.univ), E z ∂ν := by
        rw [integral_indicator hDbarmeas]
      _ = ∫ z, E z ∂(ν.restrict (Set.Ici s ×ˢ Set.univ)) := rfl
      _ = _ := by rw [hνDbar]
  have hcutR_open : (∫ z,
      (Set.Ici s ×ˢ Set.univ).indicator R z ∂ν) =
      ∫ z, R z ∂((volume.restrict (Set.Ioo s S)).prod μ) := by
    calc
      _ = ∫ z in (Set.Ici s ×ˢ Set.univ), R z ∂ν := by
        rw [integral_indicator hDbarmeas]
      _ = ∫ z, R z ∂(ν.restrict (Set.Ici s ×ˢ Set.univ)) := rfl
      _ = _ := by rw [hνDbar]
  let τ₀ : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  let ν₀ : Measure (ℝ × GKEK.Phase d) := τ₀.prod μ
  let F : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z => (z.1 + s, z.2)
  have hMP : MeasurePreserving F ν₀ ((volume.restrict (Set.Ioo s S)).prod μ) := by
    have h := cauchyTimeTranslation_spaceTimeIooPreserving
      (d := d) 0 T s μ
    simpa [F, ν₀, τ₀, S, add_comm] using h
  let e : Homeomorph (ℝ × GKEK.Phase d) (ℝ × GKEK.Phase d) :=
    { toFun := F
      invFun := fun z => (z.1 - s, z.2)
      left_inv := by intro z; exact Prod.ext (by dsimp [F]; ring) rfl
      right_inv := by intro z; exact Prod.ext (by dsimp [F]; ring) rfl
      continuous_toFun := by dsimp [F]; fun_prop
      continuous_invFun := by fun_prop }
  have hFembed : MeasurableEmbedding F := e.toMeasurableEquiv.measurableEmbedding
  have hEchange :
      (∫ z, E z ∂((volume.restrict (Set.Ioo s S)).prod μ)) =
        ∫ z, E (F z) ∂ν₀ := by
    exact (hMP.integral_comp hFembed E).symm
  have hRchange :
      (∫ z, R z ∂((volume.restrict (Set.Ioo s S)).prod μ)) =
        ∫ z, R (F z) ∂ν₀ := by
    exact (hMP.integral_comp hFembed R).symm
  have hEopen : Integrable E ((volume.restrict (Set.Ioo s S)).prod μ) := by
    rw [← hνDbar]
    exact hEint.mono_measure Measure.restrict_le_self
  have hRopen : Integrable R ((volume.restrict (Set.Ioo s S)).prod μ) := by
    rw [← hνDbar]
    exact hRint.mono_measure Measure.restrict_le_self
  have hEtargetInt : Integrable (fun z => E (F z)) ν₀ := by
    exact (hMP.integrable_comp_emb hFembed).mpr hEopen
  have hRtargetInt : Integrable (fun z => R (F z)) ν₀ := by
    exact (hMP.integrable_comp_emb hFembed).mpr hRopen
  have hEtarget :
      (∫ z, E (F z) ∂ν₀) =
        ∫ t in Set.Ioo 0 T, ∫ x,
          u (t + s) x * (-GKEK.dT ψ (t, x)
            - GKEK.gibbsAdjointTestOperator direction U γ ε ψ (t, x)
            + κ x * ψ (t, x)) ∂μ ∂volume := by
    have hEfubini : Integrable (Function.uncurry (fun t x => E (F (t, x))))
        (τ₀.prod μ) := by
      change Integrable (Function.uncurry (fun t x => E (F (t, x))))
        (τ₀.prod μ) at hEtargetInt
      exact hEtargetInt
    have hFubini := (integral_integral hEfubini).symm
    calc
      _ = ∫ t in Set.Ioo 0 T, ∫ x, E (F (t, x)) ∂μ ∂volume := by
        simpa [ν₀, τ₀] using hFubini
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with t
        apply integral_congr_ae
        filter_upwards [] with x
        have hdt := cauchyTimeTranslation_dT_timeShift s ψ hψ.1.1 (t, x)
        have hop := cauchyTimeTranslation_operator_timeShift direction U γ ε s ψ (t + s, x)
        have hdt' : GKEK.dT ξ (t + s, x) = GKEK.dT ψ (t, x) := by
          simpa [ξ] using hdt
        have hop' : GKEK.gibbsAdjointTestOperator direction U γ ε ξ (t + s, x) =
            GKEK.gibbsAdjointTestOperator direction U γ ε ψ (t, x) := by
          simpa [ξ, add_sub_cancel_right] using hop
        have hξ' : ξ (t + s, x) = ψ (t, x) := by simp [ξ]
        simp only [E, F, A, hdt', hop', hξ']
  have hRtarget :
      (∫ z, R (F z) ∂ν₀) =
        ∫ t in Set.Ioo 0 T, ∫ x, g₀ x * ψ (t, x) ∂μ ∂volume := by
    have hRfubini : Integrable (Function.uncurry (fun t x => R (F (t, x))))
        (τ₀.prod μ) := by
      change Integrable (Function.uncurry (fun t x => R (F (t, x))))
        (τ₀.prod μ) at hRtargetInt
      exact hRtargetInt
    have hFubini := (integral_integral hRfubini).symm
    calc
      _ = ∫ t in Set.Ioo 0 T, ∫ x, R (F (t, x)) ∂μ ∂volume := by
        simpa [ν₀, τ₀] using hFubini
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with t
        apply integral_congr_ae
        filter_upwards [] with x
        simp [R, ξ, F, add_sub_cancel_right]
  have hbulkIdentity :
      (∫ z, (Set.Ici s ×ˢ Set.univ).indicator E z ∂ν) =
        (∫ t in Set.Ioo 0 T, ∫ x,
          u (t + s) x * (-GKEK.dT ψ (t, x)
            - GKEK.gibbsAdjointTestOperator direction U γ ε ψ (t, x)
            + κ x * ψ (t, x)) ∂μ ∂volume) := by
    rw [hcutE_open, hEchange, hEtarget]
  have hsourceIdentity :
      (∫ z, (Set.Ici s ×ˢ Set.univ).indicator R z ∂ν) =
        (∫ t in Set.Ioo 0 T, ∫ x, g₀ x * ψ (t, x) ∂μ ∂volume) := by
    rw [hcutR_open, hRchange, hRtarget]
  let χ : ℕ → ℝ → ℝ := fun n => cauchyTimeTranslationCutoff s (s / (n + 2 : ℝ))
  let φcut : ℕ → ℝ × GKEK.Phase d → ℝ := fun n z => χ n z.1 * ξ z
  let BE : ℕ → ℝ := fun n => ∫ z, χ n z.1 * E z ∂ν
  let BR : ℕ → ℝ := fun n => ∫ z, χ n z.1 * R z ∂ν
  let BD : ℕ → ℝ := fun n => ∫ z, deriv (χ n) z.1 * H z ∂ν
  have hχnonneg (n : ℕ) (t : ℝ) : 0 ≤ χ n t := by
    dsimp [χ, cauchyTimeTranslationCutoff]
    exact Real.smoothTransition.nonneg _
  have hχleone (n : ℕ) (t : ℝ) : χ n t ≤ 1 := by
    dsimp [χ, cauchyTimeTranslationCutoff]
    exact Real.smoothTransition.le_one _
  have hχBound (n : ℕ) (z : ℝ × GKEK.Phase d) : ‖χ n z.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hχnonneg n z.1)]
    exact hχleone n z.1
  have hχMeas (n : ℕ) : Measurable (fun z : ℝ × GKEK.Phase d => χ n z.1) := by
    have hχsmooth : ContDiff ℝ ∞ (χ n) := by
      dsimp [χ, cauchyTimeTranslationCutoff]
      exact Real.smoothTransition.contDiff.comp
        ((contDiff_id.sub contDiff_const).div_const (s / (n + 2 : ℝ)))
    have hc : Continuous (χ n) := hχsmooth.continuous
    exact hc.comp continuous_fst |>.measurable
  have hχsmooth (n : ℕ) : ContDiff ℝ ∞ (χ n) := by
    dsimp [χ, cauchyTimeTranslationCutoff]
    exact Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const (s / (n + 2 : ℝ)))
  have hχderivCont (n : ℕ) : Continuous (deriv (χ n)) := by
    exact (hχsmooth n).continuous_deriv (by norm_num)
  have hχderivMeas (n : ℕ) :
      Measurable (fun z : ℝ × GKEK.Phase d => deriv (χ n) z.1) :=
    (hχderivCont n).comp continuous_fst |>.measurable
  have hχEint (n : ℕ) : Integrable (fun z => χ n z.1 * E z) ν := by
    have h := hEint.mul_bdd (hχMeas n).aestronglyMeasurable
      (ae_of_all ν (fun z => hχBound n z))
    exact h.congr (ae_of_all ν (fun z => by ring))
  have hχRint (n : ℕ) : Integrable (fun z => χ n z.1 * R z) ν := by
    have h := hRint.mul_bdd (hχMeas n).aestronglyMeasurable
      (ae_of_all ν (fun z => hχBound n z))
    exact h.congr (ae_of_all ν (fun z => by ring))
  have hχderivBound (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ z : ℝ × GKEK.Phase d, ‖deriv (χ n) z.1‖ ≤ C := by
    let δ : ℝ := s / (n + 2 : ℝ)
    let a : ℝ := s - δ
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hχ : ContDiff ℝ ∞ (χ n) := by
      dsimp [χ, δ, cauchyTimeTranslationCutoff]
      exact Real.smoothTransition.contDiff.comp
        ((contDiff_id.sub contDiff_const).div_const (s / (n + 2 : ℝ)))
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hχ.continuous_deriv (by norm_num)).continuousOn
    let C : ℝ := max B 0
    refine ⟨C, le_max_right _ _, ?_⟩
    intro z
    by_cases ht : z.1 ∈ Set.Icc a s
    · exact (hB z.1 ht).trans (le_max_left _ _)
    · have hside : z.1 < a ∨ s < z.1 := by
        by_cases hleft : z.1 < a
        · exact Or.inl hleft
        · by_cases hright : s < z.1
          · exact Or.inr hright
          · exact False.elim (ht ⟨le_of_not_gt hleft, le_of_not_gt hright⟩)
      rcases hside with hleft | hright
      · rw [cauchyTimeTranslationCutoff_deriv_zero_before hδ (by simpa [a] using hleft)]
        simp [C]
      · rw [cauchyTimeTranslationCutoff_deriv_zero_after hδ hright]
        simp [C]
  have hderivHInt (n : ℕ) : Integrable (fun z => deriv (χ n) z.1 * H z) ν := by
    rcases hχderivBound n with ⟨C, hC, hbound⟩
    have hmul : Integrable (fun z => H z * deriv (χ n) z.1) ν :=
      hHint.mul_bdd (hχderivMeas n).aestronglyMeasurable
        (ae_of_all ν (fun z => by simpa using hbound z))
    exact hmul.congr (ae_of_all ν (fun z => by ring))
  have hδpos (n : ℕ) : 0 < s / (n + 2 : ℝ) := by positivity
  have hδlt (n : ℕ) : s / (n + 2 : ℝ) < s := by
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < n + 2)).2
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [hs, hn]
  have hweakCut (n : ℕ) :
      ∫ t in Set.Ioo 0 S, ∫ x,
        (χ n t * E (t, x) - deriv (χ n) t * H (t, x)) ∂μ ∂volume =
      ∫ t in Set.Ioo 0 S, ∫ x, χ n t * R (t, x) ∂μ ∂volume := by
    have htestn : GKEK.IsFiniteStripCauchyTest (s + T)
        (φcut n) := by
      simpa [φcut, χ, ξ] using
        cauchyTimeTranslation_cutoffTest s T (s / (n + 2 : ℝ)) ψ hψ
    have hweakn := huS.weak (φcut n) htestn
    have hdt (z : ℝ × GKEK.Phase d) :
        GKEK.dT (φcut n) z =
          deriv (χ n) z.1 * ξ z + χ n z.1 * GKEK.dT ξ z := by
      dsimp [φcut]
      have hmul := cauchyTimeTranslation_dT_mulTime
        s (s / (n + 2 : ℝ)) ψ hψ.1.1 z
      have hshift : GKEK.dT ξ z = GKEK.dT ψ (z.1 - s, z.2) := by
        have h := cauchyTimeTranslation_dT_timeShift s ψ hψ.1.1
          (z.1 - s, z.2)
        simpa [ξ] using h
      rw [← hshift] at hmul
      exact hmul
    have hop (z : ℝ × GKEK.Phase d) :
        GKEK.gibbsAdjointTestOperator direction U γ ε (φcut n) z =
          χ n z.1 * GKEK.gibbsAdjointTestOperator direction U γ ε ξ z := by
      dsimp [φcut]
      exact cauchyTimeTranslation_operator_mulTime direction U γ ε
        (χ n) ξ htestSmooth z
    have hpoint (z : ℝ × GKEK.Phase d) :
        u z.1 z.2 * (-GKEK.dT (φcut n) z
          - GKEK.gibbsAdjointTestOperator direction U γ ε (φcut n) z
          + κ z.2 * (φcut n) z) =
        χ n z.1 * E z - deriv (χ n) z.1 * H z := by
      rw [hdt z, hop z]
      simp only [E, A, H, φcut]
      ring
    have hsourcePoint (z : ℝ × GKEK.Phase d) :
        g₀ z.2 * (φcut n) z = χ n z.1 * R z := by
      simp only [φcut, R]
      ring
    have hcutStart (x : GKEK.Phase d) : (φcut n) (0, x) = 0 := by
      have hzero : χ n 0 = 0 := by
        change cauchyTimeTranslationCutoff s (s / (n + 2 : ℝ)) 0 = 0
        exact cauchyTimeTranslationCutoff_zero (hδpos n) (by linarith [hδlt n])
      simp [φcut, hzero]
    have hleft :
        (∫ t in Set.Ioo 0 S, ∫ x,
          u t x * (-GKEK.dT (φcut n) (t, x)
            - GKEK.gibbsAdjointTestOperator direction U γ ε (φcut n) (t, x)
            + κ x * (φcut n) (t, x)) ∂μ ∂volume) =
        ∫ t in Set.Ioo 0 S, ∫ x,
          χ n t * E (t, x) - deriv (χ n) t * H (t, x) ∂μ ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with t
      apply integral_congr_ae
      filter_upwards [] with x
      exact hpoint (t, x)
    have hright :
        (∫ t in Set.Ioo 0 S, ∫ x, g₀ x * (φcut n) (t, x) ∂μ ∂volume) =
        ∫ t in Set.Ioo 0 S, ∫ x, χ n t * R (t, x) ∂μ ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with t
      apply integral_congr_ae
      filter_upwards [] with x
      exact hsourcePoint (t, x)
    have hinit : ∫ x, f x * (φcut n) (0, x) ∂μ = 0 := by
      calc
        _ = ∫ _x, (0 : ℝ) ∂μ := by
          apply integral_congr_ae
          filter_upwards [] with x
          simp [hcutStart x]
        _ = 0 := by simp
    rw [hleft, hright, hinit, add_zero] at hweakn
    exact hweakn
  have hdiffInt (n : ℕ) :
      Integrable (fun z => χ n z.1 * E z - deriv (χ n) z.1 * H z) ν :=
    (hχEint n).sub (hderivHInt n)
  have hdiffProd (n : ℕ) :
      (∫ t in Set.Ioo 0 S, ∫ x,
        χ n t * E (t, x) - deriv (χ n) t * H (t, x) ∂μ ∂volume) =
      ∫ z, χ n z.1 * E z - deriv (χ n) z.1 * H z ∂ν := by
    simpa [ν, τ] using
      (integral_prod (fun z => χ n z.1 * E z - deriv (χ n) z.1 * H z)
        (hdiffInt n)).symm
  have hsourceProd (n : ℕ) :
      (∫ t in Set.Ioo 0 S, ∫ x, χ n t * R (t, x) ∂μ ∂volume) =
      ∫ z, χ n z.1 * R z ∂ν := by
    simpa [ν, τ] using
      (integral_prod (fun z => χ n z.1 * R z) (hχRint n)).symm
  have hseqIdentity (n : ℕ) : BE n - BD n = BR n := by
    have h := hweakCut n
    rw [hdiffProd, hsourceProd, integral_sub (hχEint n) (hderivHInt n)] at h
    exact h
  have hBDiter (n : ℕ) :
      BD n = ∫ t in Set.Ioo 0 S, ∫ x, deriv (χ n) t * H (t, x) ∂μ ∂volume := by
    simpa [BD, ν, τ] using
      integral_prod (fun z => deriv (χ n) z.1 * H z) (hderivHInt n)
  have hBDeq (n : ℕ) :
      BD n = ∫ t in Set.Ioo 0 S, deriv (χ n) t * Q t ∂volume := by
    rw [hBDiter n]
    apply integral_congr_ae
    filter_upwards [] with t
    rw [integral_const_mul]
  have hcutD := cauchyTimeTranslation_cutoffDerivativePairing_tendsto
    hs hsS Q hQcontinuous
  have hBDtendsto : Tendsto (fun n : ℕ => BD n) atTop (𝓝 (Q s)) := by
    apply hcutD.congr'
    filter_upwards [] with n
    exact (hBDeq n).symm
  have hBEtendsto : Tendsto (fun n : ℕ => BE n) atTop
      (𝓝 (∫ z, (Set.Ici s ×ˢ Set.univ).indicator E z ∂ν)) := by
    simpa [BE] using hcutE
  have hBRtendsto : Tendsto (fun n : ℕ => BR n) atTop
      (𝓝 (∫ z, (Set.Ici s ×ˢ Set.univ).indicator R z ∂ν)) := by
    simpa [BR] using hcutR
  have hlimitEq :
      (∫ z, (Set.Ici s ×ˢ Set.univ).indicator E z ∂ν) - Q s =
        ∫ z, (Set.Ici s ×ˢ Set.univ).indicator R z ∂ν := by
    have hdiffTendsto := (hBEtendsto.sub hBDtendsto).congr'
      (Filter.Eventually.of_forall hseqIdentity)
    exact tendsto_nhds_unique hdiffTendsto hBRtendsto
  have hlimitIdentity :
      (∫ z, (Set.Ici s ×ˢ Set.univ).indicator E z ∂ν) =
        (∫ z, (Set.Ici s ×ˢ Set.univ).indicator R z ∂ν) +
          ∫ x, f_s x * ψ (0, x) ∂μ := by
    have h := hlimitEq
    rw [hQtrace] at h
    linarith
  rw [hbulkIdentity, hsourceIdentity] at hlimitIdentity
  exact hlimitIdentity

/-- The time translation step in the proof of item (item:cauchy-existence). For every positive-time
translate, this supplies the bounded trace datum and all finite-strip solution-class fields,
including the translated weighted weak identity. -/
theorem cauchyTimeTranslation_regularFields {d : ℕ} (hd : 1 ≤ d)
    (direction : GKEK.KineticOperatorDirection)
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (f : GKEK.Phase d → ℝ) (g₀ : GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (hu : kineticCauchySolution direction U hU_lip hU_nonneg hU_confined
      γ hγ ε hε f (fun z => g₀ z.2) κ u) :
    ∀ s : ℝ, 0 < s →
      ∃ f_s : GKEK.Phase d → ℝ,
        Measurable f_s ∧ (∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f_s x| ≤ C) ∧
        f_s =ᵐ[GKEK.gibbs U ε] u s ∧
        ∀ T : ℝ, 0 < T →
          GKEK.IsBoundedKineticCauchyData T f_s (fun z => g₀ z.2) κ ∧
          GKEK.EssentiallyBoundedOn volume
            (Set.Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))
            (Function.uncurry (fun t x => u (t + s) x)) ∧
          (fun x => u (0 + s) x) =ᵐ[GKEK.gibbs U ε] f_s ∧
          GKEK.KineticCauchyGraphSpace U ε T (fun t x => u (t + s) x) ∧
          (∀ t ∈ Set.Icc 0 T, MemLp (fun x => u (t + s) x)
            (2 : ℝ≥0∞) (GKEK.gibbs U ε)) ∧
          (∀ t₀ ∈ Set.Icc 0 T,
            Tendsto (fun t => ∫ x,
              (u (t + s) x - u (t₀ + s) x) ^ 2 ∂GKEK.gibbs U ε)
              (𝓝[Set.Icc 0 T] t₀) (𝓝 0)) ∧
          GKEK.KineticCauchyWeakForm direction U γ ε T f_s
            (fun z => g₀ z.2) κ (fun t x => u (t + s) x) := by
  classical
  rcases hu with ⟨hf_meas, hκ_meas, hg_meas, hf_bound, hκ_bound, hg_bound,
    hκ_nonneg, hu_strip⟩
  intro s hs
  obtain ⟨f_s, hf_s_meas, hf_s_bound, hf_s_ae⟩ :=
    cauchyTimeTranslation_boundedTraceRepresentative hd direction U hU_lip hU_nonneg
      hU_confined γ ε hγ hε f g₀ κ u
      ⟨hf_meas, hκ_meas, hg_meas, hf_bound, hκ_bound, hg_bound, hκ_nonneg, hu_strip⟩ s hs
  rcases hf_s_bound with ⟨C, hC, hf_s_pointwise_bound⟩
  refine ⟨f_s, hf_s_meas, ⟨C, hC, hf_s_pointwise_bound⟩, hf_s_ae, ?_⟩
  intro T hT
  let S : ℝ := s + T
  have hS : 0 < S := by dsimp [S]; linarith
  have huS : GKEK.IsKineticCauchySolution direction U γ ε S
      f (fun z => g₀ z.2) κ u := hu_strip S hS
  have hdataS : GKEK.IsBoundedKineticCauchyData S f (fun z => g₀ z.2) κ := huS.data.2
  rcases hdataS with ⟨_, hgS, _, _⟩
  let uShift : ℝ → GKEK.Phase d → ℝ := fun t x => u (t + s) x
  let Dclosed : Set (ℝ × GKEK.Phase d) :=
    Set.Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))
  let DclosedImage : Set (ℝ × GKEK.Phase d) :=
    Set.Icc s (s + T) ×ˢ (Set.univ : Set (GKEK.Phase d))
  let DclosedSource : Set (ℝ × GKEK.Phase d) :=
    Set.Icc 0 S ×ˢ (Set.univ : Set (GKEK.Phase d))
  have hclosedImage :
      (fun z : ℝ × GKEK.Phase d => (z.1 + s, z.2)) '' Dclosed = DclosedImage := by
    simpa [Dclosed, DclosedImage, add_comm] using
      cauchyTimeTranslation_IccStripImage (d := d) 0 T s
  have hclosedSub : DclosedImage ⊆ DclosedSource := by
    intro z hz
    rcases hz with ⟨⟨hzlo, hzhi⟩, hx⟩
    refine ⟨⟨by linarith, ?_⟩, hx⟩
    simpa [S] using hzhi
  have hclosedMP : MeasurePreserving
      (fun z : ℝ × GKEK.Phase d => (z.1 + s, z.2))
      (volume.restrict Dclosed) (volume.restrict DclosedImage) :=
    cauchyTimeTranslation_volumeStripPreserving s Dclosed DclosedImage hclosedImage
  have hboundedSource : MemLp (Function.uncurry u) ⊤ (volume.restrict DclosedSource) := by
    simpa [GKEK.EssentiallyBoundedOn, DclosedSource, S] using huS.bounded
  have hboundedImage : MemLp (Function.uncurry u) ⊤
      (volume.restrict DclosedImage) :=
    hboundedSource.mono_measure (Measure.restrict_mono_set volume hclosedSub)
  have hboundedShiftRaw := hboundedImage.comp_measurePreserving hclosedMP
  have hboundedShift : MemLp (Function.uncurry uShift) ⊤ (volume.restrict Dclosed) := by
    have huncurry : Function.uncurry uShift = Function.uncurry u ∘
        (fun z : ℝ × GKEK.Phase d => (z.1 + s, z.2)) := by
      funext z
      rfl
    rw [huncurry]
    exact hboundedShiftRaw
  have hsmallSource : Set.Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)) ⊆
      Set.Ioo 0 S ×ˢ (Set.univ : Set (GKEK.Phase d)) := by
    rintro ⟨t, x⟩ ⟨⟨ht0, htT⟩, hx⟩
    refine ⟨⟨ht0, ?_⟩, hx⟩
    dsimp [S]
    linarith
  have hsmallMeasure :
      volume.restrict (Set.Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) ≤
        volume.restrict (Set.Ioo 0 S ×ˢ (Set.univ : Set (GKEK.Phase d))) :=
    Measure.restrict_mono_set volume hsmallSource
  have hgSmall : GKEK.EssentiallyBoundedOn volume
      (Set.Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) (fun z => g₀ z.2) := by
    exact hgS.mono_measure hsmallMeasure
  have hdataShift : GKEK.IsBoundedKineticCauchyData T f_s
      (fun z => g₀ z.2) κ := by
    refine ⟨?_, hgSmall, hκ_bound, hκ_nonneg⟩
    change GKEK.EssentiallyBoundedOn volume Set.univ f_s
    rw [GKEK.EssentiallyBoundedOn, Measure.restrict_univ]
    apply memLp_top_of_bound hf_s_meas.aestronglyMeasurable C
    exact Filter.Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs] using hf_s_pointwise_bound x
  have hinitialShift : uShift 0 =ᵐ[GKEK.gibbs U ε] f_s := by
    simpa [uShift] using hf_s_ae.symm
  have hgraphSource := huS.graph
  rcases hgraphSource with ⟨G, huGraphS, hGGraphS, hGweakS⟩
  let Dopen : Set (ℝ × GKEK.Phase d) :=
    Set.Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))
  let DopenImage : Set (ℝ × GKEK.Phase d) :=
    Set.Ioo s (s + T) ×ˢ (Set.univ : Set (GKEK.Phase d))
  have hopenImage :
      (fun z : ℝ × GKEK.Phase d => (z.1 + s, z.2)) '' Dopen = DopenImage := by
    have htime := cauchyTimeTranslation_IooStripImage (d := d) 0 T s
    have hTS : T + s = s + T := by ring
    rw [hTS] at htime
    simpa [Dopen, DopenImage] using htime
  have hopenSub : DopenImage ⊆ Set.Ioo 0 S ×ˢ (Set.univ : Set (GKEK.Phase d)) := by
    rintro z hz
    rcases z with ⟨t, x⟩
    rcases hz with ⟨ht, hx⟩
    rcases ht with ⟨hts, htS⟩
    refine ⟨⟨by linarith, ?_⟩, hx⟩
    dsimp [S] at htS ⊢
    linarith
  have hgraphMeasureSub :
      (volume.restrict (Set.Ioo s (s + T))).prod (GKEK.gibbs U ε) ≤
        (volume.restrict (Set.Ioo 0 S)).prod (GKEK.gibbs U ε) := by
    apply Measure.prod_mono
    · exact Measure.restrict_mono_set volume (by
        intro t ht
        rcases ht with ⟨hts, htupper⟩
        constructor
        · exact lt_trans hs hts
        · dsimp [S]
          linarith)
    · exact le_rfl
  have hgraphMP := cauchyTimeTranslation_spaceTimeIooPreserving
    (d := d) 0 T s (GKEK.gibbs U ε)
  have hgraphMP' : MeasurePreserving (fun z : ℝ × GKEK.Phase d => (z.1 + s, z.2))
      ((volume.restrict (Set.Ioo 0 T)).prod (GKEK.gibbs U ε))
      ((volume.restrict (Set.Ioo s (s + T))).prod (GKEK.gibbs U ε)) := by
    simpa only [zero_add, add_comm T s] using hgraphMP
  have huGraphImage := huGraphS.mono_measure hgraphMeasureSub
  have hGGraphImage := hGGraphS.mono_measure hgraphMeasureSub
  have huGraphShift : MemLp (Function.uncurry uShift) 2
      ((volume.restrict (Set.Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
    have hraw := huGraphImage.comp_measurePreserving hgraphMP'
    have huncurry : Function.uncurry uShift = Function.uncurry u ∘
        (fun z : ℝ × GKEK.Phase d => (z.1 + s, z.2)) := by
      funext z
      rfl
    rw [huncurry]
    exact hraw
  have hGGraphShift : MemLp (fun z => G (z.1 + s, z.2)) 2
      ((volume.restrict (Set.Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
    change MemLp (G ∘ (fun z : ℝ × GKEK.Phase d => (z.1 + s, z.2))) 2 _
    exact hGGraphImage.comp_measurePreserving hgraphMP'
  have hGweakShift := cauchyTimeTranslation_weakMomentumGradient hs u G hGweakS
  have hgraphShift : GKEK.KineticCauchyGraphSpace U ε T uShift :=
    ⟨fun z => G (z.1 + s, z.2), huGraphShift, hGGraphShift, hGweakShift⟩
  have hsliceShift : ∀ t ∈ Set.Icc 0 T,
      MemLp (uShift t) (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
    intro t ht
    rcases ht with ⟨ht0, htT⟩
    have ht' : t + s ∈ Set.Icc 0 S := by
      constructor
      · linarith
      · dsimp [S]
        linarith
    simpa [uShift] using huS.slice_L2 (t + s) ht'
  have hmap : ∀ t₀ ∈ Set.Icc 0 T,
      Tendsto (fun t => t + s) (𝓝[Set.Icc 0 T] t₀)
        (𝓝[Set.Icc 0 S] (t₀ + s)) := by
    intro t₀ ht₀
    rcases ht₀ with ⟨ht₀0, ht₀T⟩
    have ht₀' : t₀ + s ∈ Set.Icc 0 S := by
      constructor
      · linarith
      · dsimp [S]
        linarith
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(continuous_id.add continuous_const).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    rcases ht with ⟨ht0, htT⟩
    constructor
    · linarith
    · dsimp [S]
      linarith
  have hcontShift : ∀ t₀ ∈ Set.Icc 0 T,
      Tendsto (fun t => ∫ x,
        (uShift t x - uShift t₀ x) ^ 2 ∂GKEK.gibbs U ε)
        (𝓝[Set.Icc 0 T] t₀) (𝓝 0) := by
    intro t₀ ht₀
    have ht₀mem := ht₀
    rcases ht₀ with ⟨ht₀0, ht₀T⟩
    have ht₀' : t₀ + s ∈ Set.Icc 0 S := by
      constructor
      · linarith
      · dsimp [S]
        linarith
    have hcont := huS.cont_L2 (t₀ + s) ht₀'
    have hcont' := hcont.comp (hmap t₀ ht₀mem)
    simpa [Function.comp_def, uShift] using hcont'
  have hweakShift := cauchyTimeTranslation_weakShift direction U hU_lip
    hU_nonneg hU_confined γ ε hγ hε f g₀ κ u s T hs hT f_s hf_s_ae huS
  exact ⟨hdataShift, hboundedShift, hinitialShift, hgraphShift,
    hsliceShift, hcontShift, hweakShift⟩

/-- The full time-translation conclusion for the time translation step in the proof of item
(item:cauchy-existence). The datum is a fixed bounded measurable representative of the Gibbs-a.e.
trace, shared by every translated finite horizon. -/
theorem cauchy_time_translation {d : ℕ} (hd : 1 ≤ d)
    (direction : GKEK.KineticOperatorDirection)
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (f : GKEK.Phase d → ℝ) (g₀ : GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (hu : kineticCauchySolution direction U hU_lip hU_nonneg hU_confined
      γ hγ ε hε f (fun z => g₀ z.2) κ u) :
    ∀ s : ℝ, 0 < s → ∃ f_s : GKEK.Phase d → ℝ,
      Measurable f_s ∧ (∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f_s x| ≤ C) ∧
      f_s =ᵐ[GKEK.gibbs U ε] u s ∧
      kineticCauchySolution direction U hU_lip hU_nonneg hU_confined
        γ hγ ε hε f_s (fun z => g₀ z.2) κ (fun t => u (t + s)) := by
  intro s hs
  obtain ⟨f_s, hf_s_meas, hf_s_bound, hf_s_ae, hfields⟩ :=
    cauchyTimeTranslation_regularFields hd direction U hU_lip hU_nonneg
      hU_confined γ ε hγ hε f g₀ κ u hu s hs
  rcases hu with ⟨hf_meas, hκ_meas, hg_meas, _hf_bound, hκ_bound,
    hg_bound, hκ_nonneg, _hu_strip⟩
  rcases hf_s_bound with ⟨C, hC, hfsBound⟩
  have hf_s_domain : GKEK.MeasurableOnDomain Set.univ f_s := by
    change Measurable (fun x : {x // x ∈ (Set.univ : Set (GKEK.Phase d))} => f_s x.1)
    exact hf_s_meas.comp measurable_subtype_coe
  have hf_s_essentiallyBounded :
      GKEK.EssentiallyBoundedOn volume Set.univ f_s := by
    change MemLp f_s ⊤ (volume.restrict Set.univ)
    rw [Measure.restrict_univ]
    apply memLp_top_of_bound hf_s_meas.aestronglyMeasurable C
    filter_upwards [] with x
    simpa [Real.norm_eq_abs] using hfsBound x
  refine ⟨f_s, hf_s_meas, ⟨C, hC, hfsBound⟩, hf_s_ae, ?_⟩
  unfold kineticCauchySolution
  refine ⟨hf_s_domain, hκ_meas, hg_meas, hf_s_essentiallyBounded,
    hκ_bound, hg_bound, hκ_nonneg, ?_⟩
  intro T hT
  rcases hfields T hT with
    ⟨hdata, hbounded, hinitial, hgraph, hslice, hcontinuous, hweak⟩
  exact ⟨⟨hT, hdata⟩, hbounded, hinitial, hgraph, hslice, hcontinuous, hweak⟩

end GKEK.Internal.Wells

end
