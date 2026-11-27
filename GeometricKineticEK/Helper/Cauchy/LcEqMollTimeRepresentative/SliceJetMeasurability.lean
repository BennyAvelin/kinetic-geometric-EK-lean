/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Phase

/-!
# Strong measurability of spatial jets on time slices
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace GKEK.Internal.Cauchy

private theorem stronglyMeasurable_param_fderiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℝ × E → F) (hg : StronglyMeasurable g)
    (hDiff : ∀ t, Differentiable ℝ (fun x : E => g (t, x))) :
    StronglyMeasurable (fun z : ℝ × E => fderiv ℝ (fun x : E => g (z.1, x)) z.2) := by
  classical
  let b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := Module.finBasis ℝ E
  let coord : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ :=
    fun i => (ContinuousLinearMap.proj i).comp b.equivFunL.toContinuousLinearMap
  let step : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let quotient : ℕ → Fin (Module.finrank ℝ E) → ℝ × E → F :=
    fun n i z => (step n)⁻¹ • (g (z.1, z.2 + step n • b i) - g z)
  let approx : ℕ → ℝ × E → E →L[ℝ] F :=
    fun n z => ∑ i, (coord i).smulRight (quotient n i z)
  have hshift (n : ℕ) (i : Fin (Module.finrank ℝ E)) :
      Measurable (fun z : ℝ × E => (z.1, z.2 + step n • b i)) := by
    exact measurable_fst.prodMk ((continuous_snd.add continuous_const).measurable)
  have hquotient (n : ℕ) (i : Fin (Module.finrank ℝ E)) :
      StronglyMeasurable (fun z : ℝ × E => quotient n i z) := by
    have hshifted : StronglyMeasurable (fun z : ℝ × E => g (z.1, z.2 + step n • b i)) := by
      exact hg.comp_measurable (hshift n i)
    change StronglyMeasurable
      ((step n)⁻¹ • (fun z : ℝ × E => g (z.1, z.2 + step n • b i) - g z))
    exact (hshifted.sub hg).const_smul _
  have hterm (n : ℕ) (i : Fin (Module.finrank ℝ E)) :
      StronglyMeasurable (fun z : ℝ × E => (coord i).smulRight (quotient n i z)) := by
    exact (ContinuousLinearMap.smulRightL ℝ E F (coord i)).continuous
      |>.comp_stronglyMeasurable (hquotient n i)
  have happrox (n : ℕ) : StronglyMeasurable (approx n) := by
    change StronglyMeasurable (fun z => ∑ i ∈ Finset.univ,
      (coord i).smulRight (quotient n i z))
    exact Finset.stronglyMeasurable_fun_sum Finset.univ (fun i hi => hterm n i)
  have hstep : Tendsto step atTop (nhdsWithin (0 : ℝ) {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    filter_upwards with n
    change step n ≠ 0
    simp only [step]
    positivity
  have hquotient_tendsto (z : ℝ × E) (i : Fin (Module.finrank ℝ E)) :
      Tendsto (fun n => quotient n i z) atTop
        (𝓝 (fderiv ℝ (fun x : E => g (z.1, x)) z.2 (b i))) := by
    have hline : HasLineDerivAt ℝ (fun x : E => g (z.1, x))
        (fderiv ℝ (fun x : E => g (z.1, x)) z.2 (b i)) z.2 (b i) := by
      have hfd : HasFDerivAt (fun x : E => g (z.1, x))
          (fderiv ℝ (fun x : E => g (z.1, x)) z.2) z.2 :=
        (hDiff z.1 z.2).hasFDerivAt
      exact hfd.hasLineDerivAt (b i)
    have hslope := hline.tendsto_slope_zero.comp hstep
    apply hslope.congr
    intro n
    simp [quotient, step]
  have hsum_tendsto (z : ℝ × E) (s : Finset (Fin (Module.finrank ℝ E))) :
      Tendsto (fun n => ∑ i ∈ s, (coord i).smulRight (quotient n i z)) atTop
        (𝓝 (∑ i ∈ s, (coord i).smulRight
          (fderiv ℝ (fun x : E => g (z.1, x)) z.2 (b i)))) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        have hmap : Tendsto (fun y : F => (coord i).smulRight y)
            (𝓝 (fderiv ℝ (fun x : E => g (z.1, x)) z.2 (b i)))
            (𝓝 ((coord i).smulRight
              (fderiv ℝ (fun x : E => g (z.1, x)) z.2 (b i)))) := by
          exact (ContinuousLinearMap.smulRightL ℝ E F (coord i)).continuous.tendsto _
        exact (hmap.comp (hquotient_tendsto z i)).add ih
  have hsum_repr (z : ℝ × E) :
      ∑ i, (coord i).smulRight (fderiv ℝ (fun x : E => g (z.1, x)) z.2 (b i)) =
        fderiv ℝ (fun x : E => g (z.1, x)) z.2 := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply]
    calc
      ∑ i, coord i x • fderiv ℝ (fun x : E => g (z.1, x)) z.2 (b i) =
          ∑ i, (b.repr x i) • fderiv ℝ (fun x : E => g (z.1, x)) z.2 (b i) := by
            congr 1
      _ = fderiv ℝ (fun x : E => g (z.1, x)) z.2
          (∑ i, (b.repr x i) • b i) := by
            symm
            calc
              _ = ∑ i, fderiv ℝ (fun x : E => g (z.1, x)) z.2
                  ((b.repr x i) • b i) :=
                    map_sum (fderiv ℝ (fun x : E => g (z.1, x)) z.2)
                      (fun i => (b.repr x i) • b i) Finset.univ
              _ = _ := by simp
      _ = fderiv ℝ (fun x : E => g (z.1, x)) z.2 x := by rw [b.sum_repr]
  have happrox_tendsto (z : ℝ × E) :
      Tendsto (fun n => approx n z) atTop
        (𝓝 (fderiv ℝ (fun x : E => g (z.1, x)) z.2)) := by
    have hsum := hsum_tendsto z Finset.univ
    simpa [approx, hsum_repr z] using hsum
  apply stronglyMeasurable_of_tendsto atTop happrox
  apply tendsto_pi_nhds.mpr
  exact happrox_tendsto

/-- The time representative step in the proof of the mollified equation through the initial time:
every spatial iterated derivative of a jointly measurable function with smooth time slices is
strongly measurable as a function of time and space. -/
theorem lionsStronglyMeasurable_phaseSliceIteratedFDeriv {d : ℕ}
    (D : ℝ × Phase d → ℝ) (hD : Measurable D) (k : ℕ)
    (hSmooth : ∀ t, ContDiff ℝ k (fun x : Phase d => D (t, x))) :
    StronglyMeasurable
      (fun z : ℝ × Phase d => iteratedFDeriv ℝ k (fun x : Phase d => D (z.1, x)) z.2) := by
  induction k with
  | zero =>
      simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def] using
        (continuousMultilinearCurryFin0 ℝ (Phase d) ℝ).symm.continuous.comp_stronglyMeasurable
          hD.stronglyMeasurable
  | succ k ih =>
      have hJet : StronglyMeasurable
          (fun z : ℝ × Phase d =>
            iteratedFDeriv ℝ k (fun x : Phase d => D (z.1, x)) z.2) := by
        apply ih
        intro t
        exact (hSmooth t).of_le (by exact_mod_cast Nat.le_succ k)
      have hJetDiff (t : ℝ) : Differentiable ℝ
          (fun x : Phase d => iteratedFDeriv ℝ k (fun y : Phase d => D (t, y)) x) :=
        (hSmooth t).differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
      have hFDeriv := stronglyMeasurable_param_fderiv
        (fun z : ℝ × Phase d => iteratedFDeriv ℝ k
          (fun x : Phase d => D (z.1, x)) z.2) hJet hJetDiff
      simpa only [iteratedFDeriv_succ_eq_comp_left, Function.comp_def] using
        Continuous.comp_stronglyMeasurable
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Phase d) ℝ).symm.continuous
          hFDeriv

end GKEK.Internal.Cauchy
