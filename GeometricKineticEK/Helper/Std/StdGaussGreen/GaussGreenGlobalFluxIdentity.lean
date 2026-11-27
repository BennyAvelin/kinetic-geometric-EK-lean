/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Std.StdGaussGreen.GaussGreenBoundaryIntegrable
public import GeometricKineticEK.Helper.Std.StdGaussGreen.GaussGreenFiniteChartLocalization
public import GeometricKineticEK.Helper.Std.StdGaussGreen.GaussGreenLocalChartFlux
public import GeometricKineticEK.Helper.Std.StdGaussGreen.GaussGreenOffFrontierVolume
public import GeometricKineticEK.Helper.Std.StdGaussGreen.GaussGreenVolumeIntegrable

/-!
# The global Gauss–Green flux identity
-/

@[expose] public noncomputable section

open MeasureTheory Set Topology
open scoped Gradient

namespace GKEK.Internal.Std

private theorem gaussGreenGlobalIntegrableFinsetSum {ι E : Type*}
    [MeasurableSpace E] {μ : Measure E} (s : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
      have htail : ∀ j ∈ s, Integrable (f j) μ := fun j hj => hf j (by simp [hj])
      have htailInt : Integrable (fun x ↦ ∑ j ∈ s, f j x) μ := ih htail
      convert (hf i (by simp [his])).add htailInt using 1
      ext x
      simp [Finset.sum_insert, his]

private theorem gaussGreenGlobalIntegralFinsetSum {ι E : Type*}
    [MeasurableSpace E] {μ : Measure E} (s : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
      have htail : ∀ j ∈ s, Integrable (f j) μ := fun j hj => hf j (by simp [hj])
      have htailInt := gaussGreenGlobalIntegrableFinsetSum s f htail
      calc
        ∫ x, (∑ j ∈ insert i s, f j x) ∂μ =
            ∫ x, (f i x + ∑ j ∈ s, f j x) ∂μ := by
              congr 1
              ext x
              simp [Finset.sum_insert, his]
        _ = (∫ x, f i x ∂μ) + ∫ x, (∑ j ∈ s, f j x) ∂μ :=
          integral_add (hf i (by simp [his])) htailInt
        _ = (∫ x, f i x ∂μ) + ∑ j ∈ s, ∫ x, f j x ∂μ := by rw [ih htail]
        _ = ∑ j ∈ insert i s, ∫ x, f j x ∂μ := by simp [Finset.sum_insert, his]

private theorem gaussGreenGlobalSetIntegralCongr {E F : Type*}
    [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure E} {s : Set E} (hs : MeasurableSet s) (f g : E → F)
    (hfg : EqOn f g s) :
    (∫ x in s, f x ∂μ) = ∫ x in s, g x ∂μ := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hs] with x hx
  exact hfg hx

/-- The global flux identity for a compactly supported vector field, a step in the proof of the
divergence theorem on one-sided C¹ domains. -/
theorem gaussGreenGlobalFluxIdentity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} (hm : Module.finrank ℝ E = m + 1) (O : Set E)
    (hO : GKEK.IsC1Domain O hm) (X : E → E) (hX : ContDiff ℝ 1 X)
    (hXs : HasCompactSupport X) (ν : E → E)
    (hν : ∀ x ∈ frontier O,
      ∀ (Ψ : E ≃ᵃⁱ[ℝ] GKEK.Chart m)
        (h : EuclideanSpace ℝ (Fin m) → ℝ) (V : Set E),
        V ∈ 𝓝 x → ContDiff ℝ 1 h →
        (∀ y ∈ V,
          (y ∈ O ↔ (WithLp.ofLp (Ψ y)).1 < h (WithLp.ofLp (Ψ y)).2) ∧
          (y ∈ frontier O ↔ (WithLp.ofLp (Ψ y)).1 = h (WithLp.ofLp (Ψ y)).2)) →
        ν x = ‖Ψ.linear.symm
            (WithLp.toLp 2 ((1 : ℝ), -gradient h (WithLp.ofLp (Ψ x)).2))‖⁻¹ •
          Ψ.linear.symm (WithLp.toLp 2
            ((1 : ℝ), -gradient h (WithLp.ofLp (Ψ x)).2))) :
    (∫ x in O, LinearMap.trace ℝ E (fderiv ℝ X x).toLinearMap) =
      (∫ x in frontier O, inner ℝ (X x) (ν x) ∂μHE[m]) := by
  classical
  obtain ⟨n, Y, hdecomp, hpieces⟩ :=
    gaussGreenFiniteChartLocalization hm O hO X hX hXs
  let divX : E → ℝ := fun x ↦ LinearMap.trace ℝ E (fderiv ℝ X x).toLinearMap
  let divY : Fin n → E → ℝ := fun i x ↦
    LinearMap.trace ℝ E (fderiv ℝ (Y i) x).toLinearMap
  let fluxY : Fin n → E → ℝ := fun i x ↦ inner ℝ (Y i x) (ν x)
  have hfd (x : E) : fderiv ℝ X x = ∑ i : Fin n, fderiv ℝ (Y i) x := by
    rw [show X = fun x ↦ ∑ i : Fin n, Y i x from funext hdecomp]
    exact fderiv_fun_sum fun i _ ↦ (hpieces i).1.differentiable (by norm_num) x
  have hdivsum (x : E) : divX x = ∑ i : Fin n, divY i x := by
    simp only [divX, divY]
    rw [hfd x]
    simp
  have hfluxsum (x : E) : inner ℝ (X x) (ν x) = ∑ i : Fin n, fluxY i x := by
    dsimp [fluxY]
    rw [hdecomp x, sum_inner]
  have hdivIntegrable (i : Fin n) : IntegrableOn (divY i) O volume := by
    simpa [divY] using gaussGreenVolumeIntegrable (hpieces i).1 (hpieces i).2.1 O
  have hfluxIntegrable (i : Fin n) :
      IntegrableOn (fluxY i) (frontier O) μHE[m] := by
    simpa [fluxY] using
      gaussGreenBoundaryIntegrable hm O hO (Y i) (hpieces i).1 (hpieces i).2.1 ν hν
  have hfrontierMeas : MeasurableSet (frontier O) := isClosed_frontier.measurableSet
  have hpiece (i : Fin n) :
      (∫ x in O, divY i x ∂volume) =
        (∫ x in frontier O, fluxY i x ∂μHE[m]) := by
    obtain ⟨hYi, hYsi, hsupp⟩ := hpieces i
    rcases hsupp with hinside | hexterior | hchart
    · have hzeroDiv := gaussGreenOffFrontierVolume O (Y i) hYi hYsi (Or.inl hinside)
      have hfluxZero :
          (∫ x in frontier O, fluxY i x ∂μHE[m]) = 0 := by
        have hEq : EqOn (fluxY i) (fun _ ↦ (0 : ℝ)) (frontier O) := by
          intro x hx
          have hxnotO : x ∉ O := by
            intro hxO
            exact (disjoint_frontier_iff_isOpen.mpr hO.1).le_bot ⟨hx, hxO⟩
          have hxnotSupp : x ∉ tsupport (Y i) := fun hxSupp ↦ hxnotO (hinside hxSupp)
          simp [fluxY, image_eq_zero_of_notMem_tsupport hxnotSupp]
        rw [gaussGreenGlobalSetIntegralCongr hfrontierMeas _ _ hEq]
        simp
      rw [hzeroDiv, hfluxZero]
    · have hdisjoint : Disjoint (tsupport (Y i)) O := by
        apply disjoint_left.mpr
        intro x hxSupp hxO
        exact (hexterior hxSupp) (subset_closure hxO)
      have hzeroDiv :=
        gaussGreenOffFrontierVolume O (Y i) hYi hYsi (Or.inr hdisjoint)
      have hfluxZero :
          (∫ x in frontier O, fluxY i x ∂μHE[m]) = 0 := by
        have hEq : EqOn (fluxY i) (fun _ ↦ (0 : ℝ)) (frontier O) := by
          intro x hx
          have hxcl : x ∈ closure O := frontier_subset_closure hx
          have hxnotSupp : x ∉ tsupport (Y i) := by
            intro hxSupp
            exact (hexterior hxSupp) hxcl
          simp [fluxY, image_eq_zero_of_notMem_tsupport hxnotSupp]
        rw [gaussGreenGlobalSetIntegralCongr hfrontierMeas _ _ hEq]
        simp
      rw [hzeroDiv, hfluxZero]
    · rcases hchart with ⟨Ψ, h, V, hVopen, hh, hYV, hchart⟩
      let νchart : E → E := fun x ↦
        ‖Ψ.linear.symm
            (WithLp.toLp 2 ((1 : ℝ), -gradient h (WithLp.ofLp (Ψ x)).2))‖⁻¹ •
          Ψ.linear.symm (WithLp.toLp 2
            ((1 : ℝ), -gradient h (WithLp.ofLp (Ψ x)).2))
      have hlocal := gaussGreenLocalChartFlux Ψ h hh O V (Y i) hYi hYsi hYV hchart
      have hEq : EqOn (fun x ↦ inner ℝ (Y i x) (νchart x)) (fluxY i)
          (frontier O) := by
        intro x hx
        by_cases hxSupp : x ∈ tsupport (Y i)
        · have hxV : x ∈ V := hYV hxSupp
          have hνx := hν x hx Ψ h V (hVopen.mem_nhds hxV) hh hchart
          simp only [νchart, fluxY]
          rw [hνx]
        · have hYi0 : Y i x = 0 := image_eq_zero_of_notMem_tsupport hxSupp
          simp [νchart, fluxY, hYi0]
      calc
        (∫ x in O, divY i x ∂volume) =
            (∫ x in frontier O, inner ℝ (Y i x) (νchart x) ∂μHE[m]) := by
              change (∫ x in O, LinearMap.trace ℝ E
                (fderiv ℝ (Y i) x).toLinearMap ∂volume) = _
              exact hlocal.2
        _ = (∫ x in frontier O, fluxY i x ∂μHE[m]) :=
          gaussGreenGlobalSetIntegralCongr hfrontierMeas _ _ hEq
  have hsumDiv :
      (∫ x in O, (∑ i : Fin n, divY i x) ∂volume) =
        ∑ i : Fin n, (∫ x in O, divY i x ∂volume) := by
    simpa using (gaussGreenGlobalIntegralFinsetSum
      (μ := volume.restrict O) (Finset.univ : Finset (Fin n))
      (fun i x ↦ divY i x) (fun i _ ↦ hdivIntegrable i))
  have hsumFlux :
      (∫ x in frontier O, (∑ i : Fin n, fluxY i x) ∂μHE[m]) =
        ∑ i : Fin n, (∫ x in frontier O, fluxY i x ∂μHE[m]) := by
    simpa using (gaussGreenGlobalIntegralFinsetSum
      (μ := (μHE[m] : Measure E).restrict (frontier O))
      (Finset.univ : Finset (Fin n)) (fun i x ↦ fluxY i x)
      (fun i _ ↦ hfluxIntegrable i))
  calc
    (∫ x in O, divX x ∂volume) =
        (∫ x in O, (∑ i : Fin n, divY i x) ∂volume) := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall hdivsum
    _ = ∑ i : Fin n, (∫ x in O, divY i x ∂volume) := hsumDiv
    _ = ∑ i : Fin n, (∫ x in frontier O, fluxY i x ∂μHE[m]) :=
          Finset.sum_congr rfl fun i _ ↦ hpiece i
    _ = (∫ x in frontier O, (∑ i : Fin n, fluxY i x) ∂μHE[m]) := hsumFlux.symm
    _ = (∫ x in frontier O, inner ℝ (X x) (ν x) ∂μHE[m]) := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun x ↦ (hfluxsum x).symm

end GKEK.Internal.Std

end
