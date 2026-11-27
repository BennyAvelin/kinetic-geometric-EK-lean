/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Std.StdGaussGreen.GaussGreenUnderGraphFlux

/-!
# Gauss–Green flux in a local affine chart
-/

@[expose] public noncomputable section

open MeasureTheory Set Topology
open scoped Gradient

namespace GKEK.Internal.Std

private theorem gaussGreenLocalChartVolumePreserving
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} (Ψ : E ≃ᵃⁱ[ℝ] GKEK.Chart m) :
    MeasurePreserving Ψ (volume : Measure E) (volume : Measure (GKEK.Chart m)) := by
  have hlinear : MeasurePreserving (Ψ.linearIsometryEquiv : E → GKEK.Chart m)
      (volume : Measure E) (volume : Measure (GKEK.Chart m)) :=
    Ψ.linearIsometryEquiv.measurePreserving
  have htranslate : MeasurePreserving
      (fun z : GKEK.Chart m ↦ z + Ψ 0) volume volume :=
    measurePreserving_add_right volume (Ψ 0)
  have hrepr : (Ψ : E → GKEK.Chart m) = fun x ↦ Ψ.linear x + Ψ 0 := by
    exact (Ψ : E →ᵃ[ℝ] GKEK.Chart m).decomp
  rw [hrepr]
  exact htranslate.comp hlinear

private theorem gaussGreenLocalChartDivergenceIntegrable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (X : E → E) (hX : ContDiff ℝ 1 X) (hXs : HasCompactSupport X)
    (O : Set E) :
    IntegrableOn (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ X x).toLinearMap) O volume := by
  let b := stdOrthonormalBasis ℝ E
  have htr (x : E) :
      LinearMap.trace ℝ E (fderiv ℝ X x).toLinearMap =
        ∑ i, inner ℝ (b i) ((fderiv ℝ X x) (b i)) := by
    simpa using LinearMap.trace_eq_sum_inner (fderiv ℝ X x).toLinearMap b
  have hcont : Continuous
      (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ X x).toLinearMap) := by
    simp_rw [htr]
    apply continuous_finsetSum
    intro i hi
    exact continuous_const.inner
      ((hX.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have hsupp : HasCompactSupport
      (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ X x).toLinearMap) := by
    exact (hXs.fderiv ℝ).comp_left
      (g := fun A : E →L[ℝ] E ↦ LinearMap.trace ℝ E A.toLinearMap) (by simp)
  exact (hcont.integrable_of_hasCompactSupport hsupp).integrableOn

private theorem gaussGreenLocalChartSetIntegralRestrictCompact
    {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure α} {f : α → F} {K s : Set α} (hK : MeasurableSet K)
    (hf : ∀ x, x ∉ K → f x = 0) :
    (∫ x in s, f x ∂μ) = ∫ x in s ∩ K, f x ∂μ := by
  calc
    (∫ x in s, f x ∂μ) = ∫ x in K, f x ∂(μ.restrict s) := by
      symm
      exact setIntegral_eq_integral_of_forall_compl_eq_zero hf
    _ = ∫ x in s ∩ K, f x ∂μ := by
      rw [Measure.restrict_restrict hK]
      rw [inter_comm]

/-- The flux identity localized to one affine subgraph chart.

A step in the proof of the divergence theorem on one-sided C¹ domains. -/
theorem gaussGreenLocalChartFlux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} (Ψ : E ≃ᵃⁱ[ℝ] GKEK.Chart m)
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (hh : ContDiff ℝ 1 h)
    (O V : Set E) (X : E → E) (hX : ContDiff ℝ 1 X)
    (hXs : HasCompactSupport X) (hXV : tsupport X ⊆ V)
    (hchart : ∀ y ∈ V,
      (y ∈ O ↔ (WithLp.ofLp (Ψ y)).1 < h (WithLp.ofLp (Ψ y)).2) ∧
      (y ∈ frontier O ↔ (WithLp.ofLp (Ψ y)).1 = h (WithLp.ofLp (Ψ y)).2)) :
    IntegrableOn
      (fun x ↦ inner ℝ (X x)
        (‖Ψ.linear.symm (WithLp.toLp 2
          ((1 : ℝ), -gradient h (WithLp.ofLp (Ψ x)).2))‖⁻¹ •
          Ψ.linear.symm (WithLp.toLp 2
            ((1 : ℝ), -gradient h (WithLp.ofLp (Ψ x)).2))))
      (frontier O) μHE[m] ∧
      (∫ x in O, LinearMap.trace ℝ E (fderiv ℝ X x).toLinearMap) =
        (∫ x in frontier O, inner ℝ (X x)
          (‖Ψ.linear.symm (WithLp.toLp 2
            ((1 : ℝ), -gradient h (WithLp.ofLp (Ψ x)).2))‖⁻¹ •
            Ψ.linear.symm (WithLp.toLp 2
              ((1 : ℝ), -gradient h (WithLp.ofLp (Ψ x)).2))) ∂μHE[m]) := by
  classical
  let L := Ψ.linearIsometryEquiv
  let Y : GKEK.Chart m → GKEK.Chart m := fun z ↦ L (X (Ψ.symm z))
  let D : Set (GKEK.Chart m) :=
    {z | (WithLp.ofLp z).1 < h (WithLp.ofLp z).2}
  let Γ : Set (GKEK.Chart m) :=
    {z | (WithLp.ofLp z).1 = h (WithLp.ofLp z).2}
  let K : Set (GKEK.Chart m) := Ψ '' tsupport X
  let divX (x : E) := LinearMap.trace ℝ E (fderiv ℝ X x).toLinearMap
  let divY (z : GKEK.Chart m) :=
    LinearMap.trace ℝ (GKEK.Chart m) (fderiv ℝ Y z).toLinearMap
  let fluxX (x : E) := inner ℝ (X x)
    (‖L.symm (WithLp.toLp 2
      ((1 : ℝ), -gradient h (WithLp.ofLp (Ψ x)).2))‖⁻¹ •
      L.symm (WithLp.toLp 2
        ((1 : ℝ), -gradient h (WithLp.ofLp (Ψ x)).2)))
  let fluxY (z : GKEK.Chart m) := inner ℝ (Y z)
    (‖WithLp.toLp 2
      ((1 : ℝ), -gradient h (WithLp.ofLp z).2)‖⁻¹ •
      WithLp.toLp 2 ((1 : ℝ), -gradient h (WithLp.ofLp z).2))
  have hK : IsCompact K := hXs.isCompact.image Ψ.toHomeomorph.continuous
  have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
  have hYsupport : Function.support Y ⊆ K := by
    intro z hz
    rw [Function.mem_support] at hz
    refine ⟨Ψ.symm z, ?_, by simp⟩
    by_contra hx
    apply hz
    simp [Y, image_eq_zero_of_notMem_tsupport hx]
  have hYtsupport : tsupport Y ⊆ K := by
    change closure (Function.support Y) ⊆ K
    exact closure_minimal hYsupport hK.isClosed
  have hYs : HasCompactSupport Y := HasCompactSupport.of_support_subset_isCompact hK hYsupport
  have hlinSymm : Ψ.symm.linearIsometryEquiv = L.symm := by rfl
  have hSymmRepr : (Ψ.symm : GKEK.Chart m → E) =
      fun z ↦ (L.symm : GKEK.Chart m →L[ℝ] E) z + Ψ.symm 0 := by
    funext z
    calc
      Ψ.symm z = Ψ.symm.linearIsometryEquiv z + Ψ.symm 0 := by
        simpa only [vadd_eq_add, zero_add, add_zero] using (Ψ.symm).map_vadd 0 z
      _ = (L.symm : GKEK.Chart m →L[ℝ] E) z + Ψ.symm 0 := by rfl
  have hSymmCont : ContDiff ℝ 1 (Ψ.symm : GKEK.Chart m → E) := by
    rw [hSymmRepr]
    exact (L.symm : GKEK.Chart m →L[ℝ] E).contDiff.add contDiff_const
  have hYcont : ContDiff ℝ 1 Y := by
    change ContDiff ℝ 1 (fun z ↦ L (X (Ψ.symm z)))
    exact ((L : E →L[ℝ] GKEK.Chart m).contDiff.comp hX).comp hSymmCont
  have hFderiv (x : E) :
      fderiv ℝ (fun x : E ↦ L (X x)) x =
        (L : E →L[ℝ] GKEK.Chart m).comp (fderiv ℝ X x) := by
    calc
      fderiv ℝ (fun x : E ↦ L (X x)) x =
          fderiv ℝ ((fun y : E ↦ L y) ∘ X) x := rfl
      _ = fderiv ℝ (fun y : E ↦ L y) (X x) ∘SL fderiv ℝ X x :=
        fderiv_comp x (L : E →L[ℝ] GKEK.Chart m).differentiableAt
          (hX.differentiable (by norm_num) x)
      _ = _ := by
        change fderiv ℝ (L : E →L[ℝ] GKEK.Chart m) (X x) ∘SL fderiv ℝ X x = _
        rw [(L : E →L[ℝ] GKEK.Chart m).fderiv]
  have hSymmFderiv (z : GKEK.Chart m) :
      fderiv ℝ (Ψ.symm : GKEK.Chart m → E) z =
        (L.symm : GKEK.Chart m →L[ℝ] E) := by
    rw [hSymmRepr, fderiv_add_const]
    exact (L.symm : GKEK.Chart m →L[ℝ] E).fderiv
  have hYFderiv (z : GKEK.Chart m) :
      fderiv ℝ Y z =
        (L : E →L[ℝ] GKEK.Chart m).comp
          ((fderiv ℝ X (Ψ.symm z)).comp (L.symm : GKEK.Chart m →L[ℝ] E)) := by
    calc
      fderiv ℝ Y z =
          fderiv ℝ ((fun x : E ↦ L (X x)) ∘ Ψ.symm) z := rfl
      _ = fderiv ℝ (fun x : E ↦ L (X x)) (Ψ.symm z) ∘SL
          fderiv ℝ (Ψ.symm : GKEK.Chart m → E) z :=
        fderiv_comp z
          (((L : E →L[ℝ] GKEK.Chart m).contDiff.comp hX).differentiable
            (by norm_num) (Ψ.symm z))
          (hSymmCont.differentiable (by norm_num) z)
      _ = _ := by
        rw [hFderiv, hSymmFderiv]
        simp only [ContinuousLinearMap.comp_assoc]
  have hTrace (z : GKEK.Chart m) : divY z = divX (Ψ.symm z) := by
    have hconj : (fderiv ℝ Y z).toLinearMap =
        L.toLinearEquiv.conj (fderiv ℝ (X) (Ψ.symm z)).toLinearMap := by
      ext w
      rw [hYFderiv]
      change L ((fderiv ℝ X (Ψ.symm z)) (L.symm w)) =
        L ((fderiv ℝ X (Ψ.symm z)) (L.symm w))
      rfl
    change LinearMap.trace ℝ (GKEK.Chart m) (fderiv ℝ Y z).toLinearMap = _
    rw [hconj]
    exact LinearMap.trace_conj' _ L.toLinearEquiv
  have hFlux (x : E) : fluxY (Ψ x) = fluxX x := by
    let n : GKEK.Chart m := WithLp.toLp 2
      ((1 : ℝ), -gradient h (WithLp.ofLp (Ψ x)).2)
    have hn : ‖L.symm n‖ = ‖n‖ := L.symm.norm_map n
    have hvec : ‖n‖⁻¹ • n = L (‖L.symm n‖⁻¹ • L.symm n) := by
      rw [hn]
      simp
    calc
      fluxY (Ψ x) = inner ℝ (L (X x)) (‖n‖⁻¹ • n) := by
        simp [fluxY, Y, n]
      _ = inner ℝ (L (X x)) (L (‖L.symm n‖⁻¹ • L.symm n)) := by rw [hvec]
      _ = inner ℝ (X x) (‖L.symm n‖⁻¹ • L.symm n) := L.inner_map_map _ _
      _ = fluxX x := by simp [fluxX, n]
  have hVol := gaussGreenLocalChartVolumePreserving Ψ
  have hSurf : MeasurePreserving Ψ (μHE[m] : Measure E) (μHE[m] : Measure (GKEK.Chart m)) :=
    Ψ.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure m
  have hImageO : (Ψ '' O) ∩ K = D ∩ K := by
    ext z
    constructor
    · rintro ⟨⟨x, hxO, rfl⟩, ⟨x', hx', hxx'⟩⟩
      have hxx : x = x' := Ψ.injective hxx'.symm
      have hxO' : x' ∈ O := hxx ▸ hxO
      have hxD : Ψ x ∈ D := by
        rw [hxx]
        exact (hchart x' (hXV hx')).1.mp hxO'
      exact ⟨hxD, ⟨x', hx', hxx'⟩⟩
    · rintro ⟨hzD, ⟨x, hx, rfl⟩⟩
      exact ⟨⟨x, (hchart x (hXV hx)).1.mpr (by simpa [D] using hzD), rfl⟩,
        ⟨x, hx, rfl⟩⟩
  have hImageFrontier : (Ψ '' frontier O) ∩ K = Γ ∩ K := by
    ext z
    constructor
    · rintro ⟨⟨x, hxO, rfl⟩, ⟨x', hx', hxx'⟩⟩
      have hxx : x = x' := Ψ.injective hxx'.symm
      have hxO' : x' ∈ frontier O := hxx ▸ hxO
      have hxΓ : Ψ x ∈ Γ := by
        rw [hxx]
        exact (hchart x' (hXV hx')).2.mp hxO'
      exact ⟨hxΓ, ⟨x', hx', hxx'⟩⟩
    · rintro ⟨hzΓ, ⟨x, hx, rfl⟩⟩
      exact ⟨⟨x, (hchart x (hXV hx)).2.mpr (by simpa [Γ] using hzΓ), rfl⟩,
        ⟨x, hx, rfl⟩⟩
  have hdivYzero : ∀ z, z ∉ K → divY z = 0 := by
    intro z hz
    have hzy : z ∉ tsupport Y := fun h => hz (hYtsupport h)
    simp [divY, fderiv_of_notMem_tsupport ℝ hzy]
  have hfluxYzero : ∀ z, z ∉ K → fluxY z = 0 := by
    intro z hz
    have hzy : z ∉ tsupport Y := fun h => hz (hYtsupport h)
    simp [fluxY, image_eq_zero_of_notMem_tsupport hzy]
  have hdivInt := gaussGreenLocalChartDivergenceIntegrable X hX hXs O
  have hgg := gaussGreenUnderGraphFlux h hh Y hYcont hYs
  have hΓmeas : MeasurableSet Γ := by
    let H := EuclideanSpace ℝ (Fin m)
    let q := WithLp.prod_continuous_ofLp 2 ℝ H
    have hfst : Continuous (fun z : GKEK.Chart m ↦ (WithLp.ofLp z).1) :=
      continuous_fst.comp q
    have hsnd : Continuous (fun z : GKEK.Chart m ↦ (WithLp.ofLp z).2) :=
      continuous_snd.comp q
    have hheight : Continuous (fun z : GKEK.Chart m ↦ h (WithLp.ofLp z).2) :=
      hh.continuous.comp hsnd
    change MeasurableSet {z : GKEK.Chart m | (WithLp.ofLp z).1 = h (WithLp.ofLp z).2}
    exact (isClosed_eq hfst hheight).measurableSet
  have hImageFrontierMeas : MeasurableSet (Ψ '' frontier O) := by
    exact (Ψ.toHomeomorph.isClosedMap (frontier O) isClosed_frontier).measurableSet
  have hGammaFluxInt : IntegrableOn fluxY Γ μHE[m] := by
    simpa [Γ, fluxY] using hgg.2.2.1
  have hGammaIndicatorInt : Integrable (Γ.indicator fluxY) μHE[m] :=
    (integrable_indicator_iff hΓmeas).2 hGammaFluxInt
  have hImageFrontierFluxInt : IntegrableOn fluxY (Ψ '' frontier O) μHE[m] := by
    change Integrable fluxY ((μHE[m] : Measure (GKEK.Chart m)).restrict (Ψ '' frontier O))
    have heq : fluxY =ᵐ[(μHE[m] : Measure (GKEK.Chart m)).restrict (Ψ '' frontier O)]
        Γ.indicator fluxY := by
      apply (ae_restrict_iff' hImageFrontierMeas).2
      exact Filter.Eventually.of_forall fun z hzA ↦ by
        by_cases hzΓ : z ∈ Γ
        · simp [hzΓ]
        · have hzK : z ∉ K := by
            intro hzK
            have hz : z ∈ (Ψ '' frontier O) ∩ K := ⟨hzA, hzK⟩
            have hz' : z ∈ Γ ∩ K := by rw [← hImageFrontier]; exact hz
            exact hzΓ hz'.1
          simp [hzΓ, hfluxYzero z hzK]
    exact (integrable_congr heq).2 hGammaIndicatorInt.restrict
  have hfluxCompInt : IntegrableOn (fun x : E ↦ fluxY (Ψ x)) (frontier O) μHE[m] :=
    (hSurf.integrableOn_image Ψ.toHomeomorph.measurableEmbedding
      (f := fluxY) (s := frontier O)).mp hImageFrontierFluxInt
  have hfluxInt : IntegrableOn fluxX (frontier O) μHE[m] := by
    change Integrable fluxX ((μHE[m] : Measure E).restrict (frontier O))
    exact (integrable_congr (Filter.Eventually.of_forall hFlux)).mp hfluxCompInt
  refine ⟨hfluxInt, ?_⟩
  calc
    (∫ x in O, divX x ∂volume) = ∫ z in Ψ '' O, divY z ∂volume := by
      calc
        _ = ∫ x in O, divY (Ψ x) ∂volume := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun x => by
            simpa using (hTrace (Ψ x)).symm
        _ = _ := (hVol.setIntegral_image_emb Ψ.toHomeomorph.measurableEmbedding divY O).symm
    _ = ∫ z in (Ψ '' O) ∩ K, divY z ∂volume :=
      gaussGreenLocalChartSetIntegralRestrictCompact hKmeas hdivYzero (s := Ψ '' O)
    _ = ∫ z in D ∩ K, divY z ∂volume := by
      rw [hImageO]
    _ = ∫ z in D, divY z ∂volume :=
      (gaussGreenLocalChartSetIntegralRestrictCompact hKmeas hdivYzero (s := D)).symm
    _ = ∫ z in Γ, fluxY z ∂μHE[m] := hgg.2.2.2
    _ = ∫ z in Γ ∩ K, fluxY z ∂μHE[m] :=
      gaussGreenLocalChartSetIntegralRestrictCompact hKmeas hfluxYzero (s := Γ)
    _ = ∫ z in (Ψ '' frontier O) ∩ K, fluxY z ∂μHE[m] := by
      rw [hImageFrontier]
    _ = ∫ z in Ψ '' frontier O, fluxY z ∂μHE[m] :=
      (gaussGreenLocalChartSetIntegralRestrictCompact hKmeas hfluxYzero
        (s := Ψ '' frontier O)).symm
    _ = ∫ x in frontier O, fluxX x ∂μHE[m] := by
      calc
        _ = ∫ x in frontier O, fluxY (Ψ x) ∂μHE[m] :=
          hSurf.setIntegral_image_emb Ψ.toHomeomorph.measurableEmbedding fluxY
            (frontier O)
        _ = _ := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall hFlux

end GKEK.Internal.Std

end
