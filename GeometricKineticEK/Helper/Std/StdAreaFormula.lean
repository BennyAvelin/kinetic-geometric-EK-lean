/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity
public import TauCeti.MeasureTheory.Function.AreaFormula.Integral
public import TauCeti.MeasureTheory.Measure.Hausdorff
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Bilipschitz
public import TauCeti.Geometry.MeasureTheory.Rectifiable.TangentCone
public import TauCeti.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.Calculus.Rademacher

/-!
# Euclidean area formula helpers

The area formula. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace GKEK.Internal.Std

/-- The area formula. An injective differentiable chart with injective derivative pushes its
Jacobian-weighted Lebesgue measure to normalized Hausdorff measure on its image. -/
theorem areaFormulaChartMeasure
    {P Q : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
    [MeasurableSpace Q] [BorelSpace Q] {θ : P → Q} {t : Set P}
    (ht : MeasurableSet t) (hd : ∀ x ∈ t, DifferentiableAt ℝ θ x)
    (hderiv : ∀ x ∈ t, Function.Injective (fderiv ℝ θ x))
    (hinj : Set.InjOn θ t) :
    Measure.map (t.domRestrict θ)
        (Measure.comap Subtype.val
          (volume.withDensity fun x ↦ ENNReal.ofReal (fderiv ℝ θ x).normDet)) =
      μHE[Module.finrank ℝ P].restrict (θ '' t) := by
  exact TauCeti.restrict_map_withDensity_normDet_fderiv_eq_euclideanHausdorffMeasure
    ht hd hderiv hinj

private theorem areaFormula_countablyRectifiable_of_cover
    {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
    {m : ℕ} {S : Set P} (A₀ : ℕ → Set (EuclideanSpace ℝ (Fin m)))
    (patch₀ : ∀ i, A₀ i → P)
    (hpatch₀ : ∀ i, ∃ C : ℝ≥0, LipschitzWith C (patch₀ i))
    (hcover₀ : μHE[m] (S \ (⋃ i, Set.range (patch₀ i))) = 0) :
    TauCeti.CountablyRectifiable m S :=
  TauCeti.countablyRectifiable_iff.mpr ⟨A₀, patch₀, hpatch₀, hcover₀⟩

private theorem areaFormula_subtype_image_nullMeasurable
    {P : Type*} [MeasurableSpace P] {S : Set P} {μ : Measure P}
    (hS : NullMeasurableSet S μ) {U : Set {x : P // x ∈ S}}
    (hU : MeasurableSet U) :
    NullMeasurableSet ((Subtype.val : {x : P // x ∈ S} → P) '' U) (μ.restrict S) := by
  rcases (MeasurableSpace.measurableSet_comap).mp hU with ⟨B, hB, rfl⟩
  have hImage :
      (Subtype.val : {x : P // x ∈ S} → P) '' (Subtype.val ⁻¹' B) = S ∩ B := by
    rw [Set.image_preimage_eq_inter_range]
    simp [inter_comm]
  rw [hImage]
  apply (nullMeasurableSet_restrict hS).2
  simpa [inter_assoc, inter_left_comm, inter_comm] using hS.inter hB.nullMeasurableSet

private theorem areaFormula_comap_subtype_apply
    {P : Type*} [MeasurableSpace P] {S : Set P} {μ : Measure P}
    (hS : NullMeasurableSet S μ) (U : Set {x : P // x ∈ S})
    (hU : MeasurableSet U) :
    Measure.comap Subtype.val (μ.restrict S) U = μ ((Subtype.val : {x : P // x ∈ S} → P) '' U) := by
  rw [Measure.comap_apply₀ _ _ Subtype.val_injective
    (fun t ht ↦ areaFormula_subtype_image_nullMeasurable hS ht) hU.nullMeasurableSet]
  rw [Measure.restrict_apply₀' hS]
  have hsub : (Subtype.val : {x : P // x ∈ S} → P) '' U ⊆ S := by
    rintro y ⟨x, hx, rfl⟩
    exact x.property
  rw [Set.inter_eq_left.mpr hsub]

private theorem areaFormula_map_comap_subtype
    {P : Type*} [MeasurableSpace P] {S : Set P} {μ : Measure P}
    (hS : NullMeasurableSet S μ) :
    Measure.map (Subtype.val : {x : P // x ∈ S} → P)
      (Measure.comap Subtype.val (μ.restrict S)) = μ.restrict S := by
  ext B hB
  rw [Measure.map_apply measurable_subtype_coe hB,
    areaFormula_comap_subtype_apply hS _ (measurableSet_preimage measurable_subtype_coe hB)]
  have hImage :
      (Subtype.val : {x : P // x ∈ S} → P) '' (Subtype.val ⁻¹' B) = S ∩ B := by
    rw [Set.image_preimage_eq_inter_range]
    simp [inter_comm]
  rw [hImage, Measure.restrict_apply hB]
  exact congrArg μ (inter_comm S B)

private theorem areaFormula_exists_measurable_weight_extension
    {P : Type*} [MeasurableSpace P] {S piece : Set P}
    (hpiece : MeasurableSet piece) (hpieceS : piece ⊆ S)
    (b : {x : P // x ∈ S} → ℝ≥0∞) (hb : Measurable b) :
    ∃ g : P → ℝ≥0∞, Measurable g ∧
      ∀ x hx, g x = b ⟨x, hpieceS hx⟩ := by
  classical
  let bpiece : piece → ℝ≥0∞ := fun x ↦ b ⟨x.1, hpieceS x.2⟩
  have hbpiece : Measurable bpiece := by
    apply hb.comp
    exact measurable_subtype_coe.subtype_mk
  obtain ⟨g, hg, hgeq⟩ :=
    (MeasurableEmbedding.subtype_coe hpiece).exists_measurable_extend hbpiece
      (fun _ ↦ ⟨0⟩)
  refine ⟨g, hg, ?_⟩
  intro x hx
  have h := congrFun hgeq ⟨x, hx⟩
  simpa [Function.comp_def, bpiece] using h

private theorem areaFormula_fiber_pullback
    {P Q : Type*} {S : Set P} (π : P → Q)
    (w : Q → ℝ≥0∞) (b : {x : P // x ∈ S} → ℝ≥0∞)
    (h : ∀ x, b x = w (π x.1)) (y : Q) :
    (∑' x : {x : {x : P // x ∈ S} // π x.1 = y}, b x.1) =
      w y * (Set.encard {x : {x : P // x ∈ S} | π x.1 = y} : ℝ≥0∞) := by
  classical
  let e : {x : {x : P // x ∈ S} // π x.1 = y} ≃
      {x : {x : P // x ∈ S} | π x.1 = y} :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  calc
    (∑' x : {x : {x : P // x ∈ S} // π x.1 = y}, b x.1) =
        ∑' x : {x : {x : P // x ∈ S} // π x.1 = y}, w y :=
      tsum_congr fun x ↦ by rw [h x.1, x.2]
    _ = _ := by
      simpa only [mul_comm] using
        (e.tsum_eq (fun _ ↦ w y)).trans
          (ENNReal.tsum_set_const
            (s := {x : {x : P // x ∈ S} | π x.1 = y}) (c := w y))

private theorem areaFormula_approxDiff
    {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin m) → F) (A : Set (EuclideanSpace ℝ (Fin m)))
    (u : EuclideanSpace ℝ (Fin m))
    (hdf : DifferentiableAt ℝ f u) (ε : ℝ) (hε : 0 < ε) :
    Tendsto
      (fun ρ : ℝ ↦ volume {v ∈ A ∩
        closedBall u ρ | ε * dist v u <
          ‖f v - f u - (fderiv ℝ f u) (v - u)‖} /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) ρ))
      (𝓝[>] 0) (𝓝 0) := by
  have hsmall : ∀ᶠ v in 𝓝 u,
      ‖f v - f u - (fderiv ℝ f u) (v - u)‖ ≤ ε * ‖v - u‖ := by
    have h := hdf.hasFDerivAt.isLittleO
    exact h.def hε
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hsmall
  have heventually : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), ρ < r := by
    have hnear : ∀ᶠ ρ : ℝ in 𝓝 (0 : ℝ), ρ < r := by
      filter_upwards [Iio_mem_nhds hr] with ρ hρ
      exact hρ
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hnear] with ρ hρ
    exact hρ
  have hzero : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      volume {v ∈ A ∩ closedBall u ρ |
        ε * dist v u < ‖f v - f u - (fderiv ℝ f u) (v - u)‖} /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) ρ) = 0 := by
    filter_upwards [heventually] with ρ hρ
    have hempty : {v ∈ A ∩ closedBall u ρ |
        ε * dist v u < ‖f v - f u - (fderiv ℝ f u) (v - u)‖} = ∅ := by
      ext v
      simp only [mem_ofPred_eq, mem_inter_iff, mem_closedBall,
        mem_empty_iff_false, iff_false, not_and]
      intro hvA hbad
      have hvn : dist v u < r := lt_of_le_of_lt hvA.2 hρ
      have hrem := hball (Metric.mem_ball.mpr hvn)
      exact (not_lt_of_ge hrem) hbad
    rw [hempty]
    simp only [measure_empty, ENNReal.zero_div]
  have heq : (fun ρ : ℝ ↦
      volume {v ∈ A ∩ closedBall u ρ |
        ε * dist v u < ‖f v - f u - (fderiv ℝ f u) (v - u)‖} /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) ρ)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun _ ↦ (0 : ℝ≥0∞) := by
    filter_upwards [hzero] with ρ hρ
    exact hρ
  exact tendsto_const_nhds.congr' heq.symm

private theorem areaFormula_coneDensity
    {m : ℕ} {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
    (f : EuclideanSpace ℝ (Fin m) → P) (A : Set (EuclideanSpace ℝ (Fin m)))
    (u : EuclideanSpace ℝ (Fin m)) (L : Submodule ℝ P)
    (hlocal : ∀ ε > (0 : ℝ), ∃ r > 0, ∀ z ∈ f '' A,
      dist z (f u) < r → infDist (z - f u) (L : Set P) ≤ ε * dist z (f u)) :
    ∀ ε > (0 : ℝ), Tendsto
      (fun ρ : ℝ ↦ μHE[m] {z ∈ (f '' A) ∩ closedBall (f u) ρ |
        ε * dist z (f u) < infDist (z - f u) (L : Set P)} /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) ρ))
      (𝓝[>] 0) (𝓝 0) := by
  intro ε hε
  obtain ⟨r, hr, hcone⟩ := hlocal ε hε
  have heventually : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), ρ < r := by
    have hnear : ∀ᶠ ρ : ℝ in 𝓝 (0 : ℝ), ρ < r := by
      filter_upwards [Iio_mem_nhds hr] with ρ hρ
      exact hρ
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hnear] with ρ hρ
    exact hρ
  have hzero : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      μHE[m] {z ∈ (f '' A) ∩ closedBall (f u) ρ |
        ε * dist z (f u) < infDist (z - f u) (L : Set P)} /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) ρ) = 0 := by
    filter_upwards [heventually] with ρ hρ
    have hempty : {z ∈ (f '' A) ∩ closedBall (f u) ρ |
        ε * dist z (f u) < infDist (z - f u) (L : Set P)} = ∅ := by
      ext z
      simp only [mem_ofPred_eq, mem_inter_iff, mem_closedBall, mem_empty_iff_false,
        iff_false, not_and]
      intro hz hbad
      have hdist : dist z (f u) < r := lt_of_le_of_lt hz.2 hρ
      exact (not_lt_of_ge (hcone z hz.1 hdist)) hbad
    rw [hempty]
    simp only [measure_empty, ENNReal.zero_div]
  have heq : (fun ρ : ℝ ↦
      μHE[m] {z ∈ (f '' A) ∩ closedBall (f u) ρ |
        ε * dist z (f u) < infDist (z - f u) (L : Set P)} /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) ρ)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun _ ↦ (0 : ℝ≥0∞) := by
    filter_upwards [hzero] with ρ hρ
    exact hρ
  exact tendsto_const_nhds.congr' heq.symm

private theorem areaFormula_exists_regular_partition
    {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
    {m : ℕ} {S : Set P} (hS : TauCeti.CountablyRectifiable m S)
    (hSm : NullMeasurableSet S μHE[m]) :
    ∃ (A : ℕ → Set (EuclideanSpace ℝ (Fin m)))
      (φ : ℕ → EuclideanSpace ℝ (Fin m) → P) (pieces : ℕ → Set P),
      (∀ i, MeasurableSet (A i) ∧ MeasurableSet (pieces i) ∧ pieces i ⊆ S ∧
        pieces i = φ i '' A i) ∧
      (∀ i j, i ≠ j → Disjoint (pieces i) (pieces j)) ∧
      μHE[m] (S \ ⋃ i, pieces i) = 0 ∧
      (∀ i, ∃ C L : ℝ≥0, LipschitzWith C (φ i) ∧
        AntilipschitzWith L ((A i).domRestrict (φ i))) ∧
      ∀ i u, u ∈ A i → DifferentiableAt ℝ (φ i) u ∧
        (fderiv ℝ (φ i) u).normDet ≠ 0 := by
  classical
  obtain ⟨T, hTS, hTm, hTae⟩ := hSm.exists_measurable_subset_ae_eq
  obtain ⟨A₀, φ, hA₀m, hBi, hcover⟩ := hS.exists_bilipschitz_cover
  choose C L hLip hAnti using hBi
  let reg (i : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
    {u | DifferentiableAt ℝ (φ i) u ∧ (fderiv ℝ (φ i) u).normDet ≠ 0}
  have hregm (i : ℕ) : MeasurableSet (reg i) :=
    TauCeti.measurableSet_setOf_differentiableAt_normDet_ne_zero (φ i)
  have hbad (i : ℕ) : μHE[m] (φ i '' (reg i)ᶜ) = 0 := by
    simpa only [finrank_euclideanSpace_fin] using
      (hLip i).euclideanHausdorffMeasure_image_compl_setOf_regular
  let B (i : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
    A₀ i ∩ reg i ∩ (φ i) ⁻¹' T
  have hBm (i : ℕ) : MeasurableSet (B i) := by
    exact ((hA₀m i).inter (hregm i)).inter (hTm.preimage (hLip i).continuous.measurable)
  have hBsub (i : ℕ) : B i ⊆ A₀ i := fun _ hx ↦ hx.1.1
  have hinj (i : ℕ) : Set.InjOn (φ i) (B i) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val ((hAnti i).injective
      (a₁ := ⟨x, hBsub i hx⟩) (a₂ := ⟨y, hBsub i hy⟩) hxy)
  let p (i : ℕ) : Set P := φ i '' B i
  have hpm (i : ℕ) : MeasurableSet (p i) :=
    (hBm i).image_of_continuousOn_injOn (hLip i).continuous.continuousOn (hinj i)
  have hpS (i : ℕ) : p i ⊆ S := by
    rintro y ⟨u, hu, rfl⟩
    exact hTS hu.2
  have hregcover : μHE[m] (S \ ⋃ i, p i) = 0 := by
    have hTbad : μHE[m] (S \ T) = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hTae.symm] with x hx
      exact fun h ↦ h.2 (hx.mp h.1)
    have hbadUnion : μHE[m] (⋃ i, φ i '' (reg i)ᶜ) = 0 :=
      measure_iUnion_null hbad
    apply measure_mono_null ?_ (measure_union_null hTbad
      (measure_union_null hcover hbadUnion))
    intro x hx
    by_cases hxt : x ∈ T
    · by_cases hraw : x ∈ ⋃ i, φ i '' A₀ i
      · obtain ⟨i, hxi⟩ := mem_iUnion.mp hraw
        obtain ⟨u, hu, rfl⟩ := hxi
        by_cases hreg : u ∈ reg i
        · exfalso
          apply hx.2
          exact mem_iUnion.mpr ⟨i, ⟨u, ⟨⟨hu, hreg⟩, hxt⟩, rfl⟩⟩
        · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨i, ⟨u, hreg, rfl⟩⟩))
      · exact Or.inr (Or.inl ⟨hx.1, hraw⟩)
    · exact Or.inl ⟨hx.1, hxt⟩
  let pieces : ℕ → Set P := disjointed p
  let A : ℕ → Set (EuclideanSpace ℝ (Fin m)) := fun i ↦ B i ∩ (φ i) ⁻¹' pieces i
  have hpiecesm (i : ℕ) : MeasurableSet (pieces i) := MeasurableSet.disjointed hpm i
  have hAm (i : ℕ) : MeasurableSet (A i) :=
    (hBm i).inter ((hpiecesm i).preimage (hLip i).continuous.measurable)
  have hpiecesEq (i : ℕ) : pieces i = φ i '' A i := by
    ext y
    constructor
    · intro hy
      have hsub : pieces i ⊆ p i := disjointed_subset p i
      obtain ⟨u, hu, rfl⟩ := hsub hy
      exact ⟨u, ⟨hu, hy⟩, rfl⟩
    · rintro ⟨u, ⟨hu, hy⟩, rfl⟩
      exact hy
  have hpiecesS (i : ℕ) : pieces i ⊆ S := (disjointed_subset p i).trans (hpS i)
  have hAntiA (i : ℕ) : AntilipschitzWith (L i) ((A i).domRestrict (φ i)) := by
    intro x y
    change edist x.1 y.1 ≤ (L i : ℝ≥0) * edist (φ i x.1) (φ i y.1)
    simpa only [Subtype.edist_eq, Set.domRestrict_apply] using
      (hAnti i) (⟨x.1, hBsub i x.2.1⟩) (⟨y.1, hBsub i y.2.1⟩)
  refine ⟨A, φ, pieces, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨hAm i, hpiecesm i, hpiecesS i, hpiecesEq i⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with hij' | hji
    · exact disjoint_disjointed_of_lt p hij'
    · exact (disjoint_disjointed_of_lt p hji).symm
  · simpa only [pieces, iUnion_disjointed] using hregcover
  · intro i
    exact ⟨C i, L i, hLip i, hAntiA i⟩
  · intro i u hu
    exact ⟨hu.1.1.2.1, hu.1.1.2.2⟩

private theorem areaFormula_invFunOn_lipschitz
    {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] {φ : E → P} {A : Set E}
    {L : ℝ≥0} (hAnti : AntilipschitzWith L (A.domRestrict φ))
    (hinj : Set.InjOn φ A) :
    LipschitzOnWith L (Function.invFunOn φ A) (φ '' A) := by
  classical
  intro x hx y hy
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  have hleftu : Function.invFunOn φ A (φ u) = u := by
    apply hinj (Function.invFunOn_apply_mem hu) hu
    exact Function.invFunOn_apply_eq hu
  have hleftv : Function.invFunOn φ A (φ v) = v := by
    apply hinj (Function.invFunOn_apply_mem hv) hv
    exact Function.invFunOn_apply_eq hv
  rw [hleftu, hleftv]
  have hdist : dist u v ≤ (L : ℝ) * dist (φ u) (φ v) := by
    simpa only [Subtype.dist_eq, Set.domRestrict_apply] using
      (hAnti).le_mul_dist ⟨u, hu⟩ ⟨v, hv⟩
  have hdistE := ENNReal.ofReal_le_ofReal hdist
  simpa [edist_dist, ENNReal.ofReal_mul] using hdistE

private theorem areaFormula_exists_auxiliary_data
    {P Q : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
    [MeasurableSpace Q] [BorelSpace Q]
    {m : ℕ} {S : Set P} (hS : TauCeti.CountablyRectifiable m S)
    (hSm : NullMeasurableSet S μHE[m]) (π : P → Q) (K : ℝ≥0)
    (hπ : LipschitzOnWith K π S) :
    ∃ (A : ℕ → Set (EuclideanSpace ℝ (Fin m)))
      (φ : ℕ → EuclideanSpace ℝ (Fin m) → P)
      (ψ : ℕ → EuclideanSpace ℝ (Fin m) → Q)
      (pieces : ℕ → Set P) (J : P → ℝ≥0∞),
      (∀ i, MeasurableSet (A i) ∧ MeasurableSet (pieces i) ∧ pieces i ⊆ S ∧
        pieces i = φ i '' A i) ∧
      (∀ i j, i ≠ j → Disjoint (pieces i) (pieces j)) ∧
      μHE[m] (S \ ⋃ i, pieces i) = 0 ∧
      (∀ i, ∃ C L : ℝ≥0, LipschitzWith C (φ i) ∧
        AntilipschitzWith L ((A i).domRestrict (φ i))) ∧
      (∀ i, ∃ C : ℝ≥0, LipschitzWith C (ψ i)) ∧
      (∀ i u, u ∈ A i → ψ i u = π (φ i u)) ∧ Measurable J ∧
      (∀ i, ∀ᵐ u ∂volume, u ∈ A i →
        Function.Injective (fderiv ℝ (φ i) u) ∧
        (fderiv ℝ (φ i) u).normDet ≠ 0 ∧
        Module.finrank ℝ (LinearMap.range (fderiv ℝ (φ i) u).toLinearMap) = m ∧
        (∀ ε > (0 : ℝ), Tendsto (fun ρ : ℝ ↦
          μHE[m] {z ∈ pieces i ∩ closedBall (φ i u) ρ | ε * dist z (φ i u) <
            infDist (z - φ i u) (LinearMap.range (fderiv ℝ (φ i) u).toLinearMap : Set P)} /
            volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) ρ)) (𝓝[>] 0) (𝓝 0)) ∧
        (∀ ε > (0 : ℝ), Tendsto (fun ρ : ℝ ↦
          volume {v ∈ A i ∩ closedBall u ρ | ε * dist v u <
            ‖φ i v - φ i u - (fderiv ℝ (φ i) u) (v - u)‖} /
            volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) ρ)) (𝓝[>] 0) (𝓝 0)) ∧
        (∀ ε > (0 : ℝ), Tendsto (fun ρ : ℝ ↦
          volume {v ∈ A i ∩ closedBall u ρ | ε * dist v u <
            ‖ψ i v - ψ i u - (fderiv ℝ (ψ i) u) (v - u)‖} /
            volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) ρ)) (𝓝[>] 0) (𝓝 0)) ∧
        J (φ i u) = ENNReal.ofReal ((fderiv ℝ (ψ i) u).normDet) /
          ENNReal.ofReal ((fderiv ℝ (φ i) u).normDet)) ∧
      ∀ i u, u ∈ A i → DifferentiableAt ℝ (φ i) u ∧
        (fderiv ℝ (φ i) u).normDet ≠ 0 := by
  classical
  obtain ⟨A, φ, pieces, hparts, hdisj, hcover, hbilip, hregular⟩ :=
    areaFormula_exists_regular_partition hS hSm
  choose Cφ L hφLip hAnti using hbilip
  have hψon (i : ℕ) : LipschitzOnWith (K * Cφ i)
      (fun u : EuclideanSpace ℝ (Fin m) ↦ π (φ i u)) (A i) := by
    intro u hu v hv
    have huS : φ i u ∈ S := by
      apply hparts i |>.2.2.1
      rw [hparts i |>.2.2.2]
      exact ⟨u, hu, rfl⟩
    have hvS : φ i v ∈ S := by
      apply hparts i |>.2.2.1
      rw [hparts i |>.2.2.2]
      exact ⟨v, hv, rfl⟩
    calc
      edist (π (φ i u)) (π (φ i v)) ≤ K * edist (φ i u) (φ i v) := hπ huS hvS
      _ ≤ K * (Cφ i * edist u v) := by gcongr; exact hφLip i u v
      _ = K * Cφ i * edist u v := by ring
  have hψex (i : ℕ) : ∃ C : ℝ≥0, ∃ ψ : EuclideanSpace ℝ (Fin m) → Q,
      LipschitzWith C ψ ∧ ∀ u ∈ A i, ψ u = π (φ i u) := by
    obtain ⟨ψ, hψ, hEq⟩ := (hψon i).extend_finite_dimension
    exact ⟨lipschitzExtensionConstant Q * (K * Cφ i), ψ, hψ,
      fun u hu ↦ (hEq hu).symm⟩
  choose Cψ ψ hψLip hψeq using hψex
  have hInvLip (i : ℕ) : LipschitzOnWith (L i) (Function.invFunOn (φ i) (A i))
      (pieces i) := by
    rw [(hparts i).2.2.2]
    exact areaFormula_invFunOn_lipschitz (hAnti i)
      (injOn_iff_injective.mpr (hAnti i).injective)
  have hUex (i : ℕ) : ∃ CU : ℝ≥0, ∃ U : P → EuclideanSpace ℝ (Fin m),
      LipschitzWith CU U ∧ ∀ x ∈ pieces i,
        Function.invFunOn (φ i) (A i) x = U x := by
    obtain ⟨U, hU, hEq⟩ := (hInvLip i).extend_finite_dimension
    exact ⟨lipschitzExtensionConstant (EuclideanSpace ℝ (Fin m)) * L i, U, hU,
      fun x hx ↦ hEq hx⟩
  choose CU U hULip hUeq using hUex
  let R (i : ℕ) (x : P) : ℝ≥0∞ :=
    ENNReal.ofReal ((fderiv ℝ (ψ i) (U i x)).normDet) /
      ENNReal.ofReal ((fderiv ℝ (φ i) (U i x)).normDet)
  let J : P → ℝ≥0∞ := fun x ↦ ∑' i, if x ∈ pieces i then R i x else 0
  have hRm (i : ℕ) : Measurable (R i) := by
    have hmψ : Measurable (fun x : EuclideanSpace ℝ (Fin m) ↦
        ENNReal.ofReal ((fderiv ℝ (ψ i) x).normDet)) :=
      ENNReal.measurable_ofReal.comp
        (ContinuousLinearMap.continuous_normDet.measurable.comp (measurable_fderiv ℝ (ψ i)))
    have hmφ : Measurable (fun x : EuclideanSpace ℝ (Fin m) ↦
        ENNReal.ofReal ((fderiv ℝ (φ i) x).normDet)) :=
      ENNReal.measurable_ofReal.comp
        (ContinuousLinearMap.continuous_normDet.measurable.comp (measurable_fderiv ℝ (φ i)))
    exact (hmψ.comp (hULip i).continuous.measurable).div
      (hmφ.comp (hULip i).continuous.measurable)
  have hJm : Measurable J := by
    apply Measurable.tsum
    intro i
    exact Measurable.ite ((hparts i).2.1.preimage measurable_id) (hRm i) measurable_const
  have hJratio (i : ℕ) (u : EuclideanSpace ℝ (Fin m)) (hu : u ∈ A i) :
      J (φ i u) = ENNReal.ofReal ((fderiv ℝ (ψ i) u).normDet) /
        ENNReal.ofReal ((fderiv ℝ (φ i) u).normDet) := by
    have hx : φ i u ∈ pieces i := by
      rw [(hparts i).2.2.2]
      exact ⟨u, hu, rfl⟩
    have hU : U i (φ i u) = u := by
      rw [← hUeq i (φ i u) hx]
      apply injOn_iff_injective.mpr (hAnti i).injective
      · exact Function.invFunOn_apply_mem hu
      · exact hu
      · exact Function.invFunOn_apply_eq hu
    have hsum : (∑' j, if φ i u ∈ pieces j then R j (φ i u) else 0) = R i (φ i u) := by
      rw [tsum_eq_single i]
      · simp [hx]
      · intro j hji
        have hnot : φ i u ∉ pieces j := (disjoint_left.mp (hdisj j i hji).symm) hx
        simp [hnot]
    calc
      J (φ i u) = ∑' j, if φ i u ∈ pieces j then R j (φ i u) else 0 := rfl
      _ = R i (φ i u) := hsum
      _ = _ := by simp [R, hU]
  refine ⟨A, φ, ψ, pieces, J, hparts, hdisj, hcover, ?_, ?_, hψeq, hJm, ?_⟩
  · intro i
    exact ⟨Cφ i, L i, hφLip i, hAnti i⟩
  · intro i
    exact ⟨Cψ i, hψLip i⟩
  · refine ⟨?_, hregular⟩
    intro i
    filter_upwards [(hψLip i).ae_differentiableAt] with u hψdiff hu
    rcases hregular i u hu with ⟨hφdiff, hφdet⟩
    have hφinj : Function.Injective (fderiv ℝ (φ i) u) := by
      exact ((fderiv ℝ (φ i) u).toLinearMap.normDet_ne_zero_tfae.out 1 5).mp hφdet
    have hφrange : Module.finrank ℝ (LinearMap.range (fderiv ℝ (φ i) u).toLinearMap) = m := by
      simpa only [finrank_euclideanSpace_fin] using
        LinearMap.finrank_range_of_inj hφinj
    have hlocalImage (ε : ℝ) (hε : 0 < ε) : ∃ r > 0, ∀ z ∈ φ i '' A i,
        dist z (φ i u) < r →
          infDist (z - φ i u) (LinearMap.range (fderiv ℝ (φ i) u).toLinearMap : Set P) ≤
            ε * dist z (φ i u) := by
      exact hφdiff.hasFDerivAt.hasFDerivWithinAt.exists_pos_forall_infDist_range_le
        hu (hAnti i) hε
    refine ⟨hφinj, hφdet, hφrange, ?_, ?_, ?_, ?_⟩
    · simpa only [(hparts i).2.2.2] using areaFormula_coneDensity (φ i) (A i) u
        (LinearMap.range (fderiv ℝ (φ i) u).toLinearMap) hlocalImage
    · intro ε hε
      exact areaFormula_approxDiff (φ i) (A i) u hφdiff ε hε
    · intro ε hε
      exact areaFormula_approxDiff (ψ i) (A i) u hψdiff ε hε
    · exact hJratio i u hu

private theorem areaFormula_chartPiece_integral
    {P Q : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
    [MeasurableSpace Q] [BorelSpace Q]
    {m : ℕ} (A : Set (EuclideanSpace ℝ (Fin m)))
    (φ : EuclideanSpace ℝ (Fin m) → P) (ψ : EuclideanSpace ℝ (Fin m) → Q)
    (piece : Set P) (J g : P → ℝ≥0∞)
    (hA : MeasurableSet A)
    (hpieceEq : piece = φ '' A)
    (hφdiff : ∀ u ∈ A, DifferentiableAt ℝ φ u)
    (hφderiv : ∀ u ∈ A, Function.Injective (fderiv ℝ φ u))
    (hφinj : Set.InjOn φ A)
    (hJratio : ∀ᵐ u ∂volume, u ∈ A →
      J (φ u) = ENNReal.ofReal ((fderiv ℝ ψ u).normDet) /
        ENNReal.ofReal ((fderiv ℝ φ u).normDet)) :
    (∫⁻ x in piece, J x * g x ∂μHE[m]) =
      (∫⁻ u in A, ENNReal.ofReal ((fderiv ℝ ψ u).normDet) * g (φ u) ∂volume) := by
  classical
  have hchart := TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul
    hA hφdiff hφderiv hφinj (fun x ↦ J x * g x)
  calc
    (∫⁻ x in piece, J x * g x ∂μHE[m]) =
        ∫⁻ x in φ '' A, J x * g x ∂μHE[m] := by rw [hpieceEq]
    _ = ∫⁻ u in A, ENNReal.ofReal ((fderiv ℝ φ u).normDet) *
          (J (φ u) * g (φ u)) ∂volume := by
      simpa only [finrank_euclideanSpace_fin] using hchart
    _ = ∫⁻ u in A, ENNReal.ofReal ((fderiv ℝ ψ u).normDet) *
          g (φ u) ∂volume := by
      refine setLIntegral_congr_fun_ae hA ?_
      filter_upwards [hJratio] with u hu huA
      have hden : ENNReal.ofReal ((fderiv ℝ φ u).normDet) ≠ 0 := by
        have hdet : (fderiv ℝ φ u).normDet ≠ 0 :=
          ((fderiv ℝ φ u).toLinearMap.normDet_ne_zero_tfae.out 1 5).mpr (hφderiv u huA)
        exact ENNReal.ofReal_ne_zero_iff.mpr
          (lt_of_le_of_ne (LinearMap.normDet_nonneg _) (Ne.symm hdet))
      have hdenTop : ENNReal.ofReal ((fderiv ℝ φ u).normDet) ≠ ∞ :=
        ENNReal.ofReal_lt_top.ne
      rw [(hu huA), ← mul_assoc, ENNReal.mul_div_cancel hden hdenTop]

private theorem areaFormula_lintegral_partition
    {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
    {S : Set P} {m : ℕ}
    (hSm : NullMeasurableSet S μHE[m]) (pieces : ℕ → Set P)
    (hpieces : ∀ i, MeasurableSet (pieces i) ∧ pieces i ⊆ S)
    (hdisj : ∀ i j, i ≠ j → Disjoint (pieces i) (pieces j))
    (hcover : μHE[m] (S \ ⋃ i, pieces i) = 0)
    (f : {x : P // x ∈ S} → ℝ≥0∞) :
    (∫⁻ x, f x ∂(Measure.comap Subtype.val (μHE[m].restrict S))) =
      ∑' i, ∫⁻ x in (Subtype.val : {x : P // x ∈ S} → P) ⁻¹' pieces i,
        f x ∂(Measure.comap Subtype.val (μHE[m].restrict S)) := by
  classical
  let ν : Measure {x : P // x ∈ S} := Measure.comap Subtype.val (μHE[m].restrict S)
  let U : Set {x : P // x ∈ S} :=
    (Subtype.val : {x : P // x ∈ S} → P) ⁻¹' ⋃ i, pieces i
  have hUm : MeasurableSet U := by
    exact (MeasurableSet.iUnion fun i ↦ (hpieces i).1).preimage measurable_subtype_coe
  have hUi (i : ℕ) : MeasurableSet
      ((Subtype.val : {x : P // x ∈ S} → P) ⁻¹' pieces i) :=
    (hpieces i).1.preimage measurable_subtype_coe
  have hUeq : U = ⋃ i, (Subtype.val : {x : P // x ∈ S} → P) ⁻¹' pieces i := by
    ext x
    simp [U]
  have hdisji : Pairwise (fun i j : ℕ ↦ Disjoint
      ((Subtype.val : {x : P // x ∈ S} → P) ⁻¹' pieces i)
      ((Subtype.val : {x : P // x ∈ S} → P) ⁻¹' pieces j)) := by
    intro i j hij
    exact (hdisj i j hij).preimage Subtype.val
  have hImage :
      (Subtype.val : {x : P // x ∈ S} → P) '' Uᶜ = S \ ⋃ i, pieces i := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, by simpa [U] using hy⟩
    · rintro ⟨hxS, hxnot⟩
      exact ⟨⟨x, hxS⟩, by simpa [U] using hxnot, rfl⟩
  have hnull : ν Uᶜ = 0 := by
    rw [areaFormula_comap_subtype_apply hSm _ (hUm.compl), hImage, hcover]
  have hcov : ∀ᵐ x ∂ν, x ∈ U := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hx
    simpa using hx
  calc
    (∫⁻ x, f x ∂ν) = ∫⁻ x, U.indicator f x ∂ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [hcov] with x hx
      simp [hx]
    _ = ∫⁻ x in U, f x ∂ν := lintegral_indicator hUm f
    _ = ∫⁻ x in ⋃ i, (Subtype.val : {x : P // x ∈ S} → P) ⁻¹' pieces i,
          f x ∂ν := by rw [hUeq]
    _ = _ := lintegral_iUnion hUi hdisji f

private theorem areaFormula_sourcePiece_integral
    {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
    {S piece : Set P} {m : ℕ} (hSm : NullMeasurableSet S μHE[m])
    (J g : P → ℝ≥0∞) (b : {x : P // x ∈ S} → ℝ≥0∞)
    (hJ : Measurable J) (hg : Measurable g)
    (hpiece : MeasurableSet piece) (hpieceS : piece ⊆ S)
    (hg_eq : ∀ x hx, g x = b ⟨x, hpieceS hx⟩) :
    (∫⁻ x in (Subtype.val : {x : P // x ∈ S} → P) ⁻¹' piece,
      J x.1 * b x ∂(Measure.comap Subtype.val (μHE[m].restrict S))) =
    (∫⁻ x in piece, J x * g x ∂μHE[m]) := by
  classical
  let ν : Measure {x : P // x ∈ S} := Measure.comap Subtype.val (μHE[m].restrict S)
  have hmap := areaFormula_map_comap_subtype hSm
  have hmapPiece : (ν.restrict
      ((Subtype.val : {x : P // x ∈ S} → P) ⁻¹' piece)).map Subtype.val =
      μHE[m].restrict piece := by
    rw [← Measure.restrict_map measurable_subtype_coe hpiece, hmap,
      Measure.restrict_restrict_of_subset hpieceS]
  calc
    (∫⁻ x in (Subtype.val : {x : P // x ∈ S} → P) ⁻¹' piece,
        J x.1 * b x ∂ν) =
      ∫⁻ x in (Subtype.val : {x : P // x ∈ S} → P) ⁻¹' piece,
        J x.1 * g x.1 ∂ν := by
          refine setLIntegral_congr_fun ?_ ?_
          · exact hpiece.preimage measurable_subtype_coe
          · intro x hx
            have hx' : x.1 ∈ piece := hx
            have hsub : (⟨x.1, hpieceS hx'⟩ : {x : P // x ∈ S}) = x :=
              Subtype.ext rfl
            calc
              J x.1 * b x = J x.1 * b ⟨x.1, hpieceS hx'⟩ := by rw [hsub]
              _ = J x.1 * g x.1 := by rw [hg_eq x.1 hx']
    _ = ∫⁻ x in piece, J x * g x ∂(Measure.map Subtype.val ν) := by
      symm
      exact setLIntegral_map hpiece (hJ.mul hg) measurable_subtype_coe
    _ = ∫⁻ x in piece, J x * g x ∂μHE[m].restrict S := by rw [hmap]
    _ = ∫⁻ x in piece, J x * g x ∂μHE[m] := by
      rw [Measure.restrict_restrict_of_subset hpieceS]

private theorem areaFormula_fiber_sum_chart
    {P Q : Type*} {m : ℕ} (A : Set (EuclideanSpace ℝ (Fin m)))
    (φ : EuclideanSpace ℝ (Fin m) → P) (ψ : EuclideanSpace ℝ (Fin m) → Q)
    (piece : Set P) (π : P → Q) (g : P → ℝ≥0∞)
    (hpieceEq : piece = φ '' A)
    (hφinj : Set.InjOn φ A) (hψeq : ∀ u ∈ A, ψ u = π (φ u)) (y : Q) :
    (∑' u : {u : EuclideanSpace ℝ (Fin m) // u ∈ A ∧ ψ u = y},
      g (φ u)) =
    ∑' x : {x : P // x ∈ piece ∧ π x = y}, g x.1 := by
  classical
  let e : {u : EuclideanSpace ℝ (Fin m) // u ∈ A ∧ ψ u = y} ≃
      {x : P // x ∈ piece ∧ π x = y} :=
    { toFun := fun u ↦ ⟨φ u, ⟨by rw [hpieceEq]; exact ⟨u, u.property.1, rfl⟩,
        by rw [← hψeq u u.property.1, u.property.2]⟩⟩
      invFun := fun x ↦
        let hx : ∃ u ∈ A, φ u = x.1 := by
          rcases (show x.1 ∈ φ '' A by simpa [hpieceEq] using x.property.1) with
            ⟨u, hu, hxu⟩
          exact ⟨u, hu, hxu⟩
        ⟨Function.invFunOn φ A x.1,
          ⟨Function.invFunOn_mem hx,
            by rw [hψeq _ (Function.invFunOn_mem hx), Function.invFunOn_eq hx, x.property.2]⟩⟩
      left_inv := by
        intro u
        apply Subtype.ext
        exact hφinj (Function.invFunOn_apply_mem u.property.1) u.property.1
          (Function.invFunOn_apply_eq u.property.1)
      right_inv := by
        intro x
        apply Subtype.ext
        have hx : ∃ u ∈ A, φ u = x.1 := by
          rcases (show x.1 ∈ φ '' A by simpa [hpieceEq] using x.property.1) with
            ⟨u, hu, hxu⟩
          exact ⟨u, hu, hxu⟩
        exact Function.invFunOn_eq hx }
  exact e.tsum_eq (fun x ↦ g x.1)

private theorem areaFormula_tsum_fiber_disjoint
    {P Q : Type*} {pieces : ℕ → Set P} (hdisj : ∀ i j, i ≠ j →
      Disjoint (pieces i) (pieces j)) (π : P → Q) (g : P → ℝ≥0∞) (y : Q) :
    (∑' i, ∑' x : {x : P // x ∈ pieces i ∧ π x = y}, g x.1) =
      ∑' x : {x : P // x ∈ (⋃ i, pieces i) ∧ π x = y}, g x.1 := by
  classical
  let F (i : ℕ) : Set P := pieces i ∩ π ⁻¹' {y}
  have hset : (⋃ i, F i) = {x : P | x ∈ (⋃ i, pieces i) ∧ π x = y} := by
    ext x
    simp [F]
  have hdisjF : ∀ i j, i ≠ j → Disjoint (F i) (F j) := by
    intro i j hij
    exact (hdisj i j hij).mono inter_subset_left inter_subset_left
  let e : {x : P // x ∈ (⋃ i, pieces i) ∧ π x = y} ≃
      {x : P // x ∈ ⋃ i, F i} :=
    { toFun := fun x ↦ ⟨x.1, by
        rw [hset]
        exact x.2⟩
      invFun := fun x ↦ ⟨x.1, by
        change x.1 ∈ {z : P | z ∈ (⋃ i, pieces i) ∧ π z = y}
        rw [← hset]
        exact x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hTsum :
      (∑' x : {x : P // x ∈ ⋃ i, F i}, g x.1) =
        ∑' i, ∑' x : {x : P // x ∈ F i}, g x.1 := by
    rw [tsum_iUnion]
    intro i _ j _ hij
    exact hdisjF i j hij
  exact hTsum.symm.trans (e.tsum_eq fun x ↦ g x.1).symm

private theorem areaFormula_fiber_partition_ae
    {P Q : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
    [MeasurableSpace Q] [BorelSpace Q]
    {m : ℕ} (hdim : Module.finrank ℝ Q = m) {S : Set P}
    (π : P → Q) (K : ℝ≥0) (hπ : LipschitzOnWith K π S)
    (A : ℕ → Set (EuclideanSpace ℝ (Fin m)))
    (φ : ℕ → EuclideanSpace ℝ (Fin m) → P)
    (ψ : ℕ → EuclideanSpace ℝ (Fin m) → Q) (pieces : ℕ → Set P)
    (b : {x : P // x ∈ S} → ℝ≥0∞)
    (hparts : ∀ i, MeasurableSet (A i) ∧ MeasurableSet (pieces i) ∧
      pieces i ⊆ S ∧ pieces i = φ i '' A i)
    (hdisj : ∀ i j, i ≠ j → Disjoint (pieces i) (pieces j))
    (hcover : μHE[m] (S \ ⋃ i, pieces i) = 0)
    (hφinj : ∀ i, Set.InjOn (φ i) (A i))
    (hψeq : ∀ i u, u ∈ A i → ψ i u = π (φ i u)) :
    ∀ᵐ y ∂μHE[Module.finrank ℝ Q],
      (∑' x : {x : {x : P // x ∈ S} // π x.1 = y}, b x.1) =
        ∑' i, ∑' u : {u : EuclideanSpace ℝ (Fin m) // u ∈ A i ∧ ψ i u = y},
          b ⟨φ i u, (hparts i).2.2.1 (by rw [(hparts i).2.2.2]; exact ⟨u, u.property.1, rfl⟩)⟩ := by
  classical
  let T : Set P := ⋃ i, pieces i
  let bP : P → ℝ≥0∞ := fun x ↦ if hx : x ∈ S then b ⟨x, hx⟩ else 0
  have hTS : T ⊆ S := by
    intro x hx
    rcases mem_iUnion.mp hx with ⟨i, hxi⟩
    exact (hparts i).2.2.1 hxi
  have hπN : LipschitzOnWith K π (S \ T) := hπ.mono sdiff_subset
  have hImageNull : μHE[m] (π '' (S \ T)) = 0 := by
    have hle := hπN.euclideanHausdorffMeasure_image_le m
    rw [hcover, mul_zero] at hle
    exact nonpos_iff_eq_zero.mp hle
  have hImageNullQ : μHE[Module.finrank ℝ Q] (π '' (S \ T)) = 0 := by
    simpa [hdim] using hImageNull
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hImageNullQ] with y hy
  have hfiberEq (x : P) :
      (x ∈ S ∧ π x = y) ↔ (x ∈ T ∧ π x = y) := by
    constructor
    · rintro ⟨hxS, hπx⟩
      by_cases hxT : x ∈ T
      · exact ⟨hxT, hπx⟩
      · exfalso
        apply hy
        exact ⟨x, ⟨hxS, hxT⟩, hπx⟩
    · rintro ⟨hxT, hπx⟩
      exact ⟨hTS hxT, hπx⟩
  let eS : {x : {x : P // x ∈ S} // π x.1 = y} ≃
      {x : P // x ∈ S ∧ π x = y} :=
    { toFun := fun x ↦ ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
      invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := by intro x; apply Subtype.ext; apply Subtype.ext; rfl
      right_inv := by intro x; apply Subtype.ext; rfl }
  let eST : {x : P // x ∈ S ∧ π x = y} ≃ {x : P // x ∈ T ∧ π x = y} :=
    { toFun := fun x ↦ ⟨x.1, hfiberEq x.1 |>.mp x.2⟩
      invFun := fun x ↦ ⟨x.1, hfiberEq x.1 |>.mpr x.2⟩
      left_inv := by intro x; apply Subtype.ext; rfl
      right_inv := by intro x; apply Subtype.ext; rfl }
  have hSsum :
      (∑' x : {x : {x : P // x ∈ S} // π x.1 = y}, b x.1) =
        ∑' x : {x : P // x ∈ S ∧ π x = y}, bP x.1 := by
    calc
      _ = ∑' x : {x : {x : P // x ∈ S} // π x.1 = y}, bP x.1.1 := by
        apply tsum_congr
        intro x
        simp [bP, x.1.2]
      _ = _ := eS.tsum_eq fun x ↦ bP x.1
  have hSTsum :
      (∑' x : {x : P // x ∈ S ∧ π x = y}, bP x.1) =
        ∑' x : {x : P // x ∈ T ∧ π x = y}, bP x.1 :=
    eST.tsum_eq fun x ↦ bP x.1
  have hTSsum :
      (∑' x : {x : P // x ∈ T ∧ π x = y}, bP x.1) =
        ∑' i, ∑' x : {x : P // x ∈ pieces i ∧ π x = y}, bP x.1 :=
    (areaFormula_tsum_fiber_disjoint hdisj π bP y).symm
  have hChartSum :
      (∑' i, ∑' x : {x : P // x ∈ pieces i ∧ π x = y}, bP x.1) =
        ∑' i, ∑' u : {u : EuclideanSpace ℝ (Fin m) // u ∈ A i ∧ ψ i u = y},
          bP (φ i u) := by
    apply tsum_congr
    intro i
    exact (areaFormula_fiber_sum_chart (A i) (φ i) (ψ i) (pieces i) π bP
      (hparts i).2.2.2 (hφinj i) (hψeq i) y).symm
  have hbP_i (i : ℕ) (u : EuclideanSpace ℝ (Fin m)) (hu : u ∈ A i) :
      bP (φ i u) = b ⟨φ i u, (hparts i).2.2.1 (by
        rw [(hparts i).2.2.2]
        exact ⟨u, hu, rfl⟩)⟩ := by
    have hφS : φ i u ∈ S := (hparts i).2.2.1 (by
      rw [(hparts i).2.2.2]
      exact ⟨u, hu, rfl⟩)
    simp [bP, hφS]
  have hFibSum :
      (∑' i, ∑' u : {u : EuclideanSpace ℝ (Fin m) // u ∈ A i ∧ ψ i u = y},
        bP (φ i u)) =
      ∑' i, ∑' u : {u : EuclideanSpace ℝ (Fin m) // u ∈ A i ∧ ψ i u = y},
        b ⟨φ i u, (hparts i).2.2.1 (by
          rw [(hparts i).2.2.2]
          exact ⟨u, u.property.1, rfl⟩)⟩ := by
    apply tsum_congr
    intro i
    apply tsum_congr
    intro u
    exact hbP_i i u.1 u.2.1
  exact hSsum.trans (hSTsum.trans (hTSsum.trans (hChartSum.trans hFibSum)))

private theorem areaFormula_paramFiber_tsum_eq
    {E Q : Type*} {A : Set E} {f : E → Q} (g : E → ℝ≥0∞) (y : Q) :
    (∑' x : {x : E // x ∈ A ∧ f x = y}, g x.1) =
      ∑' x : {x : E // x ∈ A ∩ f ⁻¹' {y}}, g x.1 := by
  let e : {x : E // x ∈ A ∧ f x = y} ≃ {x : E // x ∈ A ∩ f ⁻¹' {y}} :=
    { toFun := fun x ↦ ⟨x.1, ⟨x.2.1, x.2.2⟩⟩
      invFun := fun x ↦ ⟨x.1, ⟨x.2.1, x.2.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact e.tsum_eq fun x ↦ g x.1

private theorem areaFormula_weighted_formula
    {P Q : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
    [MeasurableSpace Q] [BorelSpace Q]
    {m : ℕ} (hdim : Module.finrank ℝ Q = m) {S : Set P}
    (hSm : NullMeasurableSet S μHE[m]) (π : P → Q) (K : ℝ≥0)
    (hπ : LipschitzOnWith K π S)
    (A : ℕ → Set (EuclideanSpace ℝ (Fin m)))
    (φ : ℕ → EuclideanSpace ℝ (Fin m) → P)
    (ψ : ℕ → EuclideanSpace ℝ (Fin m) → Q) (pieces : ℕ → Set P)
    (J : P → ℝ≥0∞)
    (hparts : ∀ i, MeasurableSet (A i) ∧ MeasurableSet (pieces i) ∧
      pieces i ⊆ S ∧ pieces i = φ i '' A i)
    (hdisj : ∀ i j, i ≠ j → Disjoint (pieces i) (pieces j))
    (hcover : μHE[m] (S \ ⋃ i, pieces i) = 0)
    (hbilip : ∀ i, ∃ C L : ℝ≥0, LipschitzWith C (φ i) ∧
      AntilipschitzWith L ((A i).domRestrict (φ i)))
    (hψlip : ∀ i, ∃ C : ℝ≥0, LipschitzWith C (ψ i))
    (hψeq : ∀ i u, u ∈ A i → ψ i u = π (φ i u))
    (hJmeas : Measurable J)
    (hJratio : ∀ i, ∀ᵐ u ∂volume, u ∈ A i →
      J (φ i u) = ENNReal.ofReal ((fderiv ℝ (ψ i) u).normDet) /
        ENNReal.ofReal ((fderiv ℝ (φ i) u).normDet))
    (hφregular : ∀ i u, u ∈ A i → DifferentiableAt ℝ (φ i) u ∧
      (fderiv ℝ (φ i) u).normDet ≠ 0)
    (b : {x : P // x ∈ S} → ℝ≥0∞) (hb : Measurable b) :
    (∫⁻ x, J (x : P) * b x ∂(Measure.comap Subtype.val (μHE[m].restrict S))) =
      (∫⁻ y, ∑' x : {x : {x : P // x ∈ S} // π x.1 = y}, b x.1
        ∂μHE[Module.finrank ℝ Q]) := by
  classical
  choose Cφ L hφLip hAnti using hbilip
  choose Cψ hψLip using hψlip
  have hφinj (i : ℕ) : Set.InjOn (φ i) (A i) := by
    intro u hu v hv huv
    exact congrArg Subtype.val ((hAnti i).injective
      (a₁ := ⟨u, hu⟩) (a₂ := ⟨v, hv⟩) huv)
  have hφderiv (i : ℕ) (u : EuclideanSpace ℝ (Fin m)) (hu : u ∈ A i) :
      Function.Injective (fderiv ℝ (φ i) u) := by
    exact ((fderiv ℝ (φ i) u).toLinearMap.normDet_ne_zero_tfae.out 1 5).mp
      (hφregular i u hu).2
  have hgext (i : ℕ) : ∃ g : P → ℝ≥0∞, Measurable g ∧
      ∀ x hx, g x = b ⟨x, (hparts i).2.2.1 hx⟩ :=
    areaFormula_exists_measurable_weight_extension (hparts i).2.1
      (hparts i).2.2.1 b hb
  choose g hg hg_eq using hgext
  let q (i : ℕ) : EuclideanSpace ℝ (Fin m) → ℝ≥0∞ := fun u ↦ g i (φ i u)
  have hq (i : ℕ) : Measurable (q i) := (hg i).comp (hφLip i).continuous.measurable
  let fib (i : ℕ) (y : Q) : ℝ≥0∞ :=
    ∑' u : {u : EuclideanSpace ℝ (Fin m) // u ∈ A i ∧ ψ i u = y},
      b ⟨φ i u, (hparts i).2.2.1 (by
        rw [(hparts i).2.2.2]
        exact ⟨u, u.property.1, rfl⟩)⟩
  have hfibEq (i : ℕ) (y : Q) :
      (∑' u : {u : EuclideanSpace ℝ (Fin m) // u ∈ A i ∧ ψ i u = y}, q i u.1) =
        fib i y := by
    apply tsum_congr
    intro u
    have hmem : φ i u.1 ∈ pieces i := by
      rw [(hparts i).2.2.2]
      exact ⟨u.1, u.2.1, rfl⟩
    simp [q, hg_eq i (φ i u.1) hmem]
  have hfibAEMeas (i : ℕ) : AEMeasurable (fib i) μHE[m] := by
    have h := (hψLip i).aemeasurable_tsum_fiber
      (hparts i).1.nullMeasurableSet (hq i)
    have h' : AEMeasurable (fun y ↦
        ∑' u : {u : EuclideanSpace ℝ (Fin m) // u ∈ A i ∧ ψ i u = y}, q i u.1)
        μHE[m] := by
      have h'' : AEMeasurable (fun y ↦
          ∑' u : {u : EuclideanSpace ℝ (Fin m) // u ∈ A i ∩ (ψ i) ⁻¹' {y}}, q i u.1)
          μHE[m] := by simpa only [finrank_euclideanSpace_fin] using h
      exact h''.congr (Filter.Eventually.of_forall fun y ↦
        (areaFormula_paramFiber_tsum_eq (A := A i) (f := ψ i) (q i) y).symm)
    exact h'.congr (Filter.Eventually.of_forall (hfibEq i))
  have hpieceFormula (i : ℕ) :
      (∫⁻ x in (Subtype.val : {x : P // x ∈ S} → P) ⁻¹' pieces i,
        J x.1 * b x ∂(Measure.comap Subtype.val (μHE[m].restrict S))) =
      (∫⁻ y, fib i y ∂μHE[m]) := by
    have hsource := areaFormula_sourcePiece_integral hSm J (g i) b hJmeas (hg i)
      (hparts i).2.1 (hparts i).2.2.1 (hg_eq i)
    have hchart := areaFormula_chartPiece_integral (A i) (φ i) (ψ i) (pieces i)
      J (g i) (hparts i).1
      (hparts i).2.2.2
      (fun u hu ↦ (hφregular i u hu).1)
      (fun u hu ↦ hφderiv i u hu) (hφinj i) (hJratio i)
    have hmult := (hψLip i).lintegral_normDet_fderiv_mul_eq_lintegral_tsum
      (hparts i).1.nullMeasurableSet (hq i)
    have hmult' :
        (∫⁻ u in A i, ENNReal.ofReal ((fderiv ℝ (ψ i) u).normDet) * q i u ∂volume) =
          ∫⁻ y, fib i y ∂μHE[m] := by
      calc
        _ = ∫⁻ y, (∑' u : {u : EuclideanSpace ℝ (Fin m) //
              u ∈ A i ∩ (ψ i) ⁻¹' {y}}, q i u.1) ∂μHE[m] := by
          simpa only [finrank_euclideanSpace_fin] using hmult
        _ = ∫⁻ y, (∑' u : {u : EuclideanSpace ℝ (Fin m) // u ∈ A i ∧ ψ i u = y},
              q i u.1) ∂μHE[m] := by
          apply lintegral_congr
          intro y
          exact (areaFormula_paramFiber_tsum_eq (A := A i) (f := ψ i) (q i) y).symm
        _ = _ := by
          apply lintegral_congr
          intro y
          exact hfibEq i y
    exact hsource.trans (hchart.trans hmult')
  have hsourceSum := areaFormula_lintegral_partition hSm pieces
    (fun i ↦ ⟨(hparts i).2.1, (hparts i).2.2.1⟩) hdisj hcover
    (fun x ↦ J x.1 * b x)
  have hfiberAE := areaFormula_fiber_partition_ae hdim (S := S) π K hπ A φ ψ pieces b
    hparts hdisj hcover (fun i ↦ hφinj i) hψeq
  calc
    (∫⁻ x, J (x : P) * b x ∂(Measure.comap Subtype.val (μHE[m].restrict S))) =
        ∑' i, ∫⁻ x in (Subtype.val : {x : P // x ∈ S} → P) ⁻¹' pieces i,
          J x.1 * b x ∂(Measure.comap Subtype.val (μHE[m].restrict S)) := hsourceSum
    _ = ∑' i, ∫⁻ y, fib i y ∂μHE[m] := tsum_congr hpieceFormula
    _ = ∫⁻ y, ∑' i, fib i y ∂μHE[m] := (lintegral_tsum hfibAEMeas).symm
    _ = ∫⁻ y, ∑' x : {x : {x : P // x ∈ S} // π x.1 = y}, b x.1
        ∂μHE[Module.finrank ℝ Q] := by
      simpa only [hdim] using (lintegral_congr_ae hfiberAE).symm

private theorem areaFormula_forall_euclideanZero_of_ae
    {m : ℕ} (hm : m = 0) (p : EuclideanSpace ℝ (Fin m) → Prop)
    (hp : ∀ᵐ u ∂volume, p u) : ∀ u, p u := by
  subst m
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 0))) = Measure.count := by
    rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 0]
    simp [Measure.euclideanHausdorffMeasure_zero,
      TauCeti.hausdorffMeasure_zero_eq_count]
  have hbad : volume {u : EuclideanSpace ℝ (Fin 0) | ¬ p u} = 0 := by
    exact ae_iff.mp hp
  intro u
  by_contra hu
  have hsub : ({u} : Set (EuclideanSpace ℝ (Fin 0))) ⊆ {v | ¬ p v} := by
    intro v hv
    have hv' : v = u := mem_singleton_iff.mp hv
    subst v
    exact hu
  have hle : volume ({u} : Set (EuclideanSpace ℝ (Fin 0))) ≤
      volume {v : EuclideanSpace ℝ (Fin 0) | ¬ p v} := measure_mono hsub
  rw [hbad] at hle
  have hpos : 0 < volume ({u} : Set (EuclideanSpace ℝ (Fin 0))) := by
    rw [hvol]
    simp
  exact (not_le_of_gt hpos) hle

private theorem areaFormula_normDet_zeroDomain
    {m : ℕ} (hm : m = 0) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (f : EuclideanSpace ℝ (Fin m) →L[ℝ] V) : f.normDet = 1 := by
  rw [LinearMap.normDet_eq_prod_singularValues]
  simp [hm]

private theorem areaFormula_zeroDim_jacobian
    {P Q : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
    [MeasurableSpace Q] [BorelSpace Q]
    {m : ℕ} (hm : m = 0) {S : Set P} (A : ℕ → Set (EuclideanSpace ℝ (Fin m)))
    (φ : ℕ → EuclideanSpace ℝ (Fin m) → P)
    (ψ : ℕ → EuclideanSpace ℝ (Fin m) → Q)
    (pieces : ℕ → Set P) (J : P → ℝ≥0∞)
    (hparts : ∀ i, MeasurableSet (A i) ∧ MeasurableSet (pieces i) ∧
      pieces i ⊆ S ∧ pieces i = φ i '' A i)
    (hcover : μHE[m] (S \ ⋃ i, pieces i) = 0)
    (hratio : ∀ i, ∀ᵐ u ∂volume, u ∈ A i →
      J (φ i u) = ENNReal.ofReal ((fderiv ℝ (ψ i) u).normDet) /
        ENNReal.ofReal ((fderiv ℝ (φ i) u).normDet)) :
    ∀ x : {x : P // x ∈ S}, J x.1 = 1 := by
  classical
  have hcountP : (μHE[m] : Measure P) = Measure.count := by
    rw [hm]
    simp
  intro x
  have hcoverCount : Measure.count (S \ ⋃ i, pieces i) = 0 := by
    simpa only [hcountP] using hcover
  have hxT : x.1 ∈ ⋃ i, pieces i := by
    by_contra hxT
    have hsub : ({x.1} : Set P) ⊆ S \ ⋃ i, pieces i := by
      intro y hy
      have hyx : y = x.1 := mem_singleton_iff.mp hy
      subst y
      exact ⟨x.2, hxT⟩
    have hle := (measure_mono hsub).trans_eq hcoverCount
    simp at hle
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hxT
  rw [(hparts i).2.2.2] at hxi
  obtain ⟨u, hu, hux⟩ := hxi
  have hφdet : (fderiv ℝ (φ i) u).normDet = 1 :=
    areaFormula_normDet_zeroDomain hm (fderiv ℝ (φ i) u)
  have hψdet : (fderiv ℝ (ψ i) u).normDet = 1 :=
    areaFormula_normDet_zeroDomain hm (fderiv ℝ (ψ i) u)
  have hratioPoint := areaFormula_forall_euclideanZero_of_ae
    hm (fun v ↦ v ∈ A i → J (φ i v) =
      ENNReal.ofReal ((fderiv ℝ (ψ i) v).normDet) /
        ENNReal.ofReal ((fderiv ℝ (φ i) v).normDet)) (hratio i) u
  rw [← hux, hratioPoint hu, hψdet, hφdet]
  simp

private theorem areaFormula_zeroDim_count_integral
    {P Q : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
    [MeasurableSpace Q] [BorelSpace Q]
    {S : Set P} (π : P → Q) (hQzero : Module.finrank ℝ Q = 0)
    (b : {x : P // x ∈ S} → ℝ≥0∞) :
    (∫⁻ x, b x ∂(Measure.count : Measure {x : P // x ∈ S})) =
      (∫⁻ y, ∑' x : {x : {x : P // x ∈ S} // π x.1 = y}, b x.1
        ∂(Measure.count : Measure Q)) := by
  classical
  have hQsub : Subsingleton Q := Module.finrank_zero_iff.mp hQzero
  let fiber (y : Q) := {x : {x : P // x ∈ S} // π x.1 = y}
  let F (y : Q) := ∑' x : fiber y, b x.1
  let e0 : {x : P // x ∈ S} ≃ fiber (0 : Q) :=
    { toFun := fun x ↦ ⟨x, hQsub.elim _ _⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := by intro x; apply Subtype.ext; rfl }
  have hsource :
      (∑' x : {x : P // x ∈ S}, b x) = F 0 :=
    e0.tsum_eq fun x ↦ b x.1
  have hQcount : (Measure.count : Measure Q) = Measure.dirac (0 : Q) :=
    @Subsingleton.count_eq_dirac Q _ hQsub 0
  calc
    _ = ∑' x : {x : P // x ∈ S}, b x := by rw [lintegral_count]
    _ = F 0 := hsource
    _ = _ := by simp [hQcount, F, fiber]

/-- The area formula. The theorem fixes one measurable chart Jacobian, proves its weighted fiber
formula and zero-dimensional case, and includes the injective chart measure identity used later. -/
theorem areaFormula :
    (∀ {P Q : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
      [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
      [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
      [MeasurableSpace Q] [BorelSpace Q] {m : ℕ}
      (_hdim : Module.finrank ℝ Q = m) {S : Set P}
      (A₀ : ℕ → Set (EuclideanSpace ℝ (Fin m)))
      (patch₀ : ∀ i, A₀ i → P)
      (_hpatch₀ : ∀ i, ∃ C : ℝ≥0, LipschitzWith C (patch₀ i))
      (_hcover₀ : μHE[m] (S \ (⋃ i, Set.range (patch₀ i))) = 0)
      (_hSm : NullMeasurableSet S μHE[m]) (π : P → Q) (K : ℝ≥0)
      (_hπ : LipschitzOnWith K π S),
      ∃ A : ℕ → Set (EuclideanSpace ℝ (Fin m)),
      ∃ φ : ℕ → EuclideanSpace ℝ (Fin m) → P,
      ∃ ψ : ℕ → EuclideanSpace ℝ (Fin m) → Q,
      ∃ pieces : ℕ → Set P, ∃ J : P → ℝ≥0∞,
        (∀ i, MeasurableSet (A i) ∧ MeasurableSet (pieces i) ∧
          pieces i ⊆ S ∧ pieces i = φ i '' A i) ∧
        (∀ i j, i ≠ j → Disjoint (pieces i) (pieces j)) ∧
        μHE[m] (S \ (⋃ i, pieces i)) = 0 ∧
        (∀ i, ∃ C L : ℝ≥0, LipschitzWith C (φ i) ∧
          AntilipschitzWith L ((A i).domRestrict (φ i))) ∧
        (∀ i, ∃ C : ℝ≥0, LipschitzWith C (ψ i)) ∧
        (∀ i u, u ∈ A i → ψ i u = π (φ i u)) ∧ Measurable J ∧
        (∀ i, ∀ᵐ u ∂volume, u ∈ A i →
          Function.Injective (fderiv ℝ (φ i) u) ∧
          (fderiv ℝ (φ i) u).normDet ≠ 0 ∧
          Module.finrank ℝ (LinearMap.range (fderiv ℝ (φ i) u).toLinearMap) = m ∧
          (∀ ε > (0 : ℝ), Tendsto
            (fun ρ : ℝ ↦ μHE[m] {z ∈ pieces i ∩ closedBall (φ i u) ρ |
              ε * dist z (φ i u) <
                infDist (z - φ i u)
                  (LinearMap.range (fderiv ℝ (φ i) u).toLinearMap : Set P)} /
              volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) ρ))
            (𝓝[>] 0) (𝓝 0)) ∧
          (∀ ε > (0 : ℝ), Tendsto
            (fun ρ : ℝ ↦ volume {v ∈ A i ∩ closedBall u ρ |
              ε * dist v u < ‖φ i v - φ i u - (fderiv ℝ (φ i) u) (v - u)‖} /
              volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) ρ))
            (𝓝[>] 0) (𝓝 0)) ∧
          (∀ ε > (0 : ℝ), Tendsto
            (fun ρ : ℝ ↦ volume {v ∈ A i ∩ closedBall u ρ |
              ε * dist v u < ‖ψ i v - ψ i u - (fderiv ℝ (ψ i) u) (v - u)‖} /
              volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) ρ))
            (𝓝[>] 0) (𝓝 0)) ∧
          J (φ i u) = ENNReal.ofReal ((fderiv ℝ (ψ i) u).normDet) /
            ENNReal.ofReal ((fderiv ℝ (φ i) u).normDet)) ∧
        (∀ b : {x : P // x ∈ S} → ℝ≥0∞, Measurable b →
          (∫⁻ x, J (x : P) * b x ∂
            (Measure.comap Subtype.val (μHE[m].restrict S))) =
            (∫⁻ y, ∑' x : {x : {x : P // x ∈ S} // π x.1 = y}, b x.1
              ∂μHE[Module.finrank ℝ Q])) ∧
        (m = 0 →
          (∀ x : {x : P // x ∈ S}, J (x : P) = 1) ∧
          ∀ b : {x : P // x ∈ S} → ℝ≥0∞, Measurable b →
            (∫⁻ x, b x ∂(Measure.count : Measure {x : P // x ∈ S})) =
              (∫⁻ y, ∑' x : {x : {x : P // x ∈ S} // π x.1 = y}, b x.1
                ∂(Measure.count : Measure Q))) ∧
        (∀ w : Q → ℝ≥0∞, Measurable w →
          ∀ b : {x : P // x ∈ S} → ℝ≥0∞, Measurable b →
            (∀ x, b x = w (π x.1)) → ∀ y,
              (∑' x : {x : {x : P // x ∈ S} // π x.1 = y}, b x.1) =
                w y * (Set.encard {x : {x : P // x ∈ S} | π x.1 = y} : ℝ≥0∞))) ∧
        (∀ {P Q : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
          [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
          [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
          [MeasurableSpace Q] [BorelSpace Q] {θ : P → Q} {t : Set P},
          MeasurableSet t → (∀ x ∈ t, DifferentiableAt ℝ θ x) →
          (∀ x ∈ t, Function.Injective (fderiv ℝ θ x)) → InjOn θ t →
          Measure.map (t.domRestrict θ)
            (Measure.comap Subtype.val
              (volume.withDensity fun x ↦ ENNReal.ofReal (fderiv ℝ θ x).normDet)) =
            μHE[Module.finrank ℝ P].restrict (θ '' t)) := by
  refine ⟨?_, areaFormulaChartMeasure⟩
  intro P Q instPNorm instPIP instPFD instPMeas instPBorel
    instQNorm instQIP instQFD instQMeas instQBorel m hdim S A₀ patch₀
    hpatch₀ hcover₀ hSm π K hπ
  obtain hS := areaFormula_countablyRectifiable_of_cover A₀ patch₀ hpatch₀ hcover₀
  obtain ⟨A, φ, ψ, pieces, J, hparts, hdisj, hcover, hbilip,
    hψlip, hψeq, hJmeas, hgeo, hregular⟩ :=
      areaFormula_exists_auxiliary_data hS hSm π K hπ
  have hratio : ∀ i, ∀ᵐ u ∂volume, u ∈ A i →
      J (φ i u) = ENNReal.ofReal ((fderiv ℝ (ψ i) u).normDet) /
        ENNReal.ofReal ((fderiv ℝ (φ i) u).normDet) := by
    intro i
    filter_upwards [hgeo i] with u hu
    intro huA
    rcases hu huA with ⟨_, _, _, _, _, _, hratio⟩
    exact hratio
  refine ⟨A, φ, ψ, pieces, J, hparts, hdisj, hcover, hbilip,
    hψlip, hψeq, hJmeas, hgeo, ?_, ?_, ?_⟩
  · intro b hb
    exact areaFormula_weighted_formula hdim hSm π K hπ A φ ψ pieces J
      hparts hdisj hcover hbilip hψlip hψeq hJmeas hratio hregular b hb
  · intro hm
    refine ⟨areaFormula_zeroDim_jacobian hm A φ ψ pieces J hparts hcover hratio, ?_⟩
    intro b hb
    exact areaFormula_zeroDim_count_integral π (hdim.trans hm) b
  · intro w hw b hb hpull y
    exact areaFormula_fiber_pullback π w b hpull y

end GKEK.Internal.Std
