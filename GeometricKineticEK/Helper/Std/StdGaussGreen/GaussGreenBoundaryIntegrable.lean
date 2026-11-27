/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Std.StdGaussGreen.GaussGreenFiniteChartLocalization
public import GeometricKineticEK.Helper.Std.StdGaussGreen.GaussGreenLocalChartFlux

/-!
# Integrability of the Gauss–Green boundary flux
-/

@[expose] public noncomputable section

open MeasureTheory Set Topology
open scoped Gradient

namespace GKEK.Internal.Std

/-- The boundary flux is integrable for a compactly supported `C¹` field. A step in the proof of the
divergence theorem on one-sided C¹ domains. -/
theorem gaussGreenBoundaryIntegrable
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
    IntegrableOn (fun x ↦ inner ℝ (X x) (ν x)) (frontier O) μHE[m] := by
  classical
  obtain ⟨n, Y, hdecomp, hY⟩ :=
    gaussGreenFiniteChartLocalization hm O hO X hX hXs
  have hfrontierMeas : MeasurableSet (frontier O) := isClosed_frontier.measurableSet
  let f : Fin n → E → ℝ := fun i x ↦ inner ℝ (Y i x) (ν x)
  have hpiece (i : Fin n) : IntegrableOn (f i) (frontier O) μHE[m] := by
    obtain ⟨hYi, hYsi, hsupp⟩ := hY i
    rcases hsupp with hinside | hexterior | hchart
    · have hEq : EqOn (fun _ : E ↦ (0 : ℝ)) (f i) (frontier O) := by
        intro x hx
        have hxnotO : x ∉ O := by
          intro hxO
          exact (disjoint_frontier_iff_isOpen.mpr hO.1).le_bot ⟨hx, hxO⟩
        have hxnotSupp : x ∉ tsupport (Y i) := fun hxSupp ↦ hxnotO (hinside hxSupp)
        simp [f, image_eq_zero_of_notMem_tsupport hxnotSupp]
      exact integrableOn_zero.congr_fun hEq hfrontierMeas
    · have hEq : EqOn (fun _ : E ↦ (0 : ℝ)) (f i) (frontier O) := by
        intro x hx
        have hxcl : x ∈ closure O := frontier_subset_closure hx
        have hxnotSupp : x ∉ tsupport (Y i) := by
          intro hxSupp
          exact (hexterior hxSupp) hxcl
        simp [f, image_eq_zero_of_notMem_tsupport hxnotSupp]
      exact integrableOn_zero.congr_fun hEq hfrontierMeas
    · rcases hchart with ⟨Ψ, h, V, hVopen, hh, hYV, hchart⟩
      let νchart : E → E := fun x ↦
        ‖Ψ.linear.symm
          (WithLp.toLp 2 ((1 : ℝ), -gradient h (WithLp.ofLp (Ψ x)).2))‖⁻¹ •
        Ψ.linear.symm (WithLp.toLp 2
          ((1 : ℝ), -gradient h (WithLp.ofLp (Ψ x)).2))
      have hchartInt :
          IntegrableOn (fun x ↦ inner ℝ (Y i x) (νchart x))
            (frontier O) μHE[m] :=
        (gaussGreenLocalChartFlux Ψ h hh O V (Y i) hYi hYsi hYV hchart).1
      have hEq : EqOn (fun x ↦ inner ℝ (Y i x) (νchart x)) (f i) (frontier O) := by
        intro x hx
        by_cases hxSupp : x ∈ tsupport (Y i)
        · have hxV : x ∈ V := hYV hxSupp
          have hVx : V ∈ 𝓝 x := hVopen.mem_nhds hxV
          have hνx := hν x hx Ψ h V hVx hh hchart
          simp only [f]
          rw [hνx]
        · have hYi0 : Y i x = 0 := image_eq_zero_of_notMem_tsupport hxSupp
          simp [f, νchart, hYi0]
      exact hchartInt.congr_fun hEq hfrontierMeas
  have hsum (s : Finset (Fin n)) :
      IntegrableOn (fun x ↦ Finset.sum s (fun i ↦ f i x)) (frontier O) μHE[m] := by
    induction s using Finset.induction_on with
    | empty =>
        simp
    | @insert i s his ih =>
        have heq :
            (fun x ↦ Finset.sum (insert i s) (fun j ↦ f j x)) =
              f i + (fun x ↦ Finset.sum s (fun j ↦ f j x)) := by
          funext x
          exact Finset.sum_insert his
        rw [heq]
        exact (hpiece i).add ih
  have hsumEq : EqOn
      (fun x ↦ Finset.sum (Finset.univ : Finset (Fin n)) (fun i ↦ f i x))
      (fun x ↦ inner ℝ (X x) (ν x)) (frontier O) := by
    intro x hx
    dsimp [f]
    rw [hdecomp x, sum_inner]
  exact (hsum Finset.univ).congr_fun hsumEq hfrontierMeas

end GKEK.Internal.Std

end
