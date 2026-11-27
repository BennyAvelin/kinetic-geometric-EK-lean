/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.MeasureTheory.Measure.Prod
public import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Nullity of bounded Lipschitz boundaries
-/

@[expose] public noncomputable section

namespace GKEK.Internal.Std

open Set MeasureTheory

private theorem lipschitzGraph_volume_null
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (γ : E → ℝ) {K : NNReal} (hγ : LipschitzWith K γ) :
    (volume : Measure (WithLp 2 (ℝ × E))) {z | z.fst = γ z.snd} = 0 := by
  let G : Set (E × ℝ) := {z | z.2 = γ z.1}
  have hGmeas : MeasurableSet G :=
    measurableSet_eq_fun measurable_snd (hγ.continuous.measurable.comp measurable_fst)
  have hGzero : (volume : Measure (E × ℝ)) G = 0 := by
    rw [Measure.volume_eq_prod E ℝ]
    exact MeasureTheory.Measure.prod_graph_eq_zero hγ.continuous.measurable
  let e : WithLp 2 (ℝ × E) → ℝ × E := (MeasurableEquiv.toLp 2 (ℝ × E)).symm
  have he : MeasurePreserving e (volume : Measure (WithLp 2 (ℝ × E)))
      (volume : Measure (ℝ × E)) :=
    by simpa [e] using
      (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℝ E)
  have hswap : MeasurePreserving Prod.swap
      (volume : Measure (ℝ × E)) (volume : Measure (E × ℝ)) := by
    rw [Measure.volume_eq_prod ℝ E, Measure.volume_eq_prod E ℝ]
    exact Measure.measurePreserving_swap
  have hcomp := hswap.comp he
  have hpre : (fun z : WithLp 2 (ℝ × E) => Prod.swap (e z)) ⁻¹' G =
      {z | z.fst = γ z.snd} := by
    ext z
    simp [G, e]
  calc
    (volume : Measure (WithLp 2 (ℝ × E)))
        {z : WithLp 2 (ℝ × E) | z.fst = γ z.snd} =
        volume ((fun z : WithLp 2 (ℝ × E) => Prod.swap (e z)) ⁻¹' G) := by
      rw [hpre]
    _ = volume G := hcomp.measure_preimage hGmeas.nullMeasurableSet
    _ = 0 := hGzero

private theorem lipschitzGraph_measurable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (γ : E → ℝ) {K : NNReal} (hγ : LipschitzWith K γ) :
    MeasurableSet {z : WithLp 2 (ℝ × E) | z.fst = γ z.snd} := by
  exact measurableSet_eq_fun (by fun_prop)
    (hγ.continuous.measurable.comp (by fun_prop))

private theorem lipschitzChartGraph_preimage_null
    {F E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) {K : NNReal}
    (hγ : LipschitzWith K γ) :
    (volume : Measure F) (e ⁻¹' {z | z.fst = γ z.snd}) = 0 := by
  calc
    (volume : Measure F) (e ⁻¹' {z | z.fst = γ z.snd}) =
        (volume : Measure (WithLp 2 (ℝ × E))) {z | z.fst = γ z.snd} :=
      (AffineIsometryEquiv.measurePreserving e).measure_preimage
        (lipschitzGraph_measurable γ hγ).nullMeasurableSet
    _ = 0 := lipschitzGraph_volume_null γ hγ

/-- **The Lebesgue-nullity of boundaries of bounded Lipschitz domains.** A bounded Lipschitz domain
has null frontier, as does its closure, and closure and interior indicators agree almost everywhere
for every measure absolutely continuous with respect to Lebesgue measure. -/
theorem lipschitzBoundaryNull {d : ℕ} (hd : 0 < d)
    (O : Set (EuclideanSpace ℝ (Fin d))) (hO : Bornology.IsBounded O)
    (hLip : O.IsLipschitzDomain (EuclideanSpace ℝ (Fin (d - 1))))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (hμ : μ ≪ volume) :
    volume (frontier O) = 0 ∧ volume (frontier (closure O)) = 0 ∧
      (∀ᵐ x ∂μ, (closure O).indicator
        (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) x =
        (interior (closure O)).indicator
        (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) x) := by
  classical
  have _hdWitness := hd
  obtain ⟨K, m, e, γ, h, r, hc, hcover⟩ :=
    hLip.exists_finite_cover_of_isBounded hO
  have hchartNull : ∀ i : Fin m,
      volume (e i ⁻¹' {z | z.fst = γ i z.snd}) = 0 := by
    intro i
    exact lipschitzChartGraph_preimage_null (e i) (γ i) (hc i).lipschitzWith
  have hfrontierSub : frontier O ⊆ ⋃ i : Fin m,
      e i ⁻¹' {z | z.fst = γ i z.snd} := by
    intro x hx
    rcases mem_iUnion.1 (hcover hx) with ⟨i, hxi⟩
    have hxcyl : e i x ∈ TauCeti.normalCylinder (h i) (r i) := hxi
    have hxgraph : e i x ∈ {z | z.fst = γ i z.snd} := by
      have hxmem : e i x ∈ e i '' frontier O ∩ TauCeti.normalCylinder (h i) (r i) :=
        ⟨⟨x, hx, rfl⟩, hxcyl⟩
      exact (hc i).image_frontier_inter_normalCylinder ▸ hxmem |>.1
    exact mem_iUnion.2 ⟨i, hxgraph⟩
  have hUnionNull : volume (⋃ i : Fin m,
      e i ⁻¹' {z | z.fst = γ i z.snd}) = 0 :=
    measure_iUnion_null hchartNull
  have hfirst : volume (frontier O) = 0 := measure_mono_null hfrontierSub hUnionNull
  have hsecond : volume (frontier (closure O)) = 0 := by
    rw [hLip.frontier_closure]
    exact hfirst
  have hμfrontier : μ (frontier (closure O)) = 0 := hμ hsecond
  have hae : ∀ᵐ x ∂μ, x ∉ frontier (closure O) := by
    rw [ae_iff]
    simpa using hμfrontier
  refine ⟨hfirst, hsecond, ?_⟩
  filter_upwards [hae] with x hx
  have hxnot : x ∉ closure O \ interior (closure O) := by
    rw [← isClosed_closure.frontier_eq]
    exact hx
  have hmem : x ∈ closure O ↔ x ∈ interior (closure O) := by
    constructor
    · intro hcl
      by_contra hint
      exact hxnot ⟨hcl, hint⟩
    · exact fun hi => interior_subset hi
  by_cases hcl : x ∈ closure O
  · have hint : x ∈ interior (closure O) := hmem.mp hcl
    simp [Set.indicator, hcl, hint]
  · have hint : x ∉ interior (closure O) := fun hi => hcl (hmem.mpr hi)
    simp [Set.indicator, hcl, hint]

end GKEK.Internal.Std
