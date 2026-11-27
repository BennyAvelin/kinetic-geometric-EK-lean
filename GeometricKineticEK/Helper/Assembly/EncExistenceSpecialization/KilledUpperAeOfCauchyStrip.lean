/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.LcLemBoundsPositivePart
import GeometricKineticEK.Helper.Cauchy.CaEqKineticDivergenceFiniteWeight
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison.SliceEnergy

/-! # Gibbs-a.e. upper slices of a bounded Cauchy solution -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace GKEK.Internal.Assembly

set_option linter.style.haveILetI false

/-- A step in the proof of the specialization of the Cauchy lemma to Borel sets and global time,
with the finite-strip Cauchy solution class. -/
theorem killed_upper_ae_of_cauchy_strip {d : ℕ} (hd : 0 < d)
    (U : GKEK.Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U)
    (f κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (hf : ∀ x, |f x| ≤ 1)
    (hSol : GKEK.IsKineticCauchySolution .forward U γ ε T f (fun _ => 0) κ u) :
    ∀ t ∈ Set.Icc 0 T, u t ≤ᵐ[GKEK.gibbs U ε] (fun _ => 1) := by
  have hMass := GKEK.Internal.Cauchy.kineticDivergenceFiniteWeight
    (show 1 ≤ d by omega) U ε hε hUlip hU0 hConf
  letI instAssemblyKilledUpperAeOfCauchyStripGibbsFinite :
      IsFiniteMeasure (GKEK.gibbs U ε) := by
    refine ⟨?_⟩
    simpa [GKEK.gibbsTotalMass] using hMass.1
  have hdata : GKEK.IsBoundedKineticCauchyData T f (fun _ => 0) κ := by
    refine ⟨hSol.data.2.1, ?_, hSol.data.2.2.2.1, hSol.data.2.2.2.2⟩
    change MemLp (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) ⊤
      (volume.restrict (Set.Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))))
    exact MemLp.zero
  have hfLp : MemLp f (⊤ : ℝ≥0∞) volume := by
    simpa [GKEK.EssentiallyBoundedOn] using hdata.1
  have hfBound : ∀ᵐ x ∂volume, ‖f x‖ ≤ 1 := by
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact hf x
  have hfNorm : eLpNorm f ⊤ volume ≤ (1 : ℝ≥0∞) := by
    rw [eLpNorm_exponent_top hfLp.aestronglyMeasurable]
    simpa using eLpNormEssSup_le_of_ae_bound hfBound
  have hfNormReal : (eLpNorm f ⊤ volume).toReal ≤ 1 := by
    calc
      (eLpNorm f ⊤ volume).toReal ≤ (1 : ℝ≥0∞).toReal :=
        ENNReal.toReal_mono (by simp) hfNorm
      _ = 1 := by norm_num
  have hLions := GKEK.Internal.Cauchy.lionsPositivePartBound
    (show 1 ≤ d by omega) U γ ε T hγ hε hSol.data.1 hUlip hU0 hConf
    f (fun _ => 0) κ u hdata hSol.graph hSol.weak
  have hLebBound :
      ∀ᵐ z ∂(volume.restrict (Set.Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))),
        u z.1 z.2 ≤ 1 := by
    filter_upwards [hLions] with z hz
    have hz' : |u z.1 z.2| ≤ (eLpNorm f ⊤ volume).toReal := by
      simpa using hz
    exact (le_abs_self _).trans (hz'.trans hfNormReal)
  have hGibbsAC : GKEK.gibbs U ε ≪ (volume : Measure (GKEK.Phase d)) := by
    rw [GKEK.gibbs]
    exact withDensity_absolutelyContinuous _ _
  have hTimeProd :
      (volume.restrict (Set.Ioo 0 T)).prod (volume : Measure (GKEK.Phase d)) =
        volume.restrict (Set.Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    have h := Measure.prod_restrict (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (GKEK.Phase d))) (Set.Ioo 0 T) Set.univ
    simpa only [Measure.restrict_univ,
      ← Measure.volume_eq_prod ℝ (GKEK.Phase d)] using h
  have hProductAC :
      (volume.restrict (Set.Ioo 0 T)).prod (GKEK.gibbs U ε) ≪
        (volume.restrict (Set.Ioo 0 T)).prod (volume : Measure (GKEK.Phase d)) :=
    Measure.AbsolutelyContinuous.prod
      (Measure.AbsolutelyContinuous.refl (volume.restrict (Set.Ioo 0 T))) hGibbsAC
  have hProductBound :
      ∀ᵐ z ∂((volume.restrict (Set.Ioo 0 T)).prod (GKEK.gibbs U ε)),
        u z.1 z.2 ≤ 1 := by
    have hLebProduct :
        ∀ᵐ z ∂((volume.restrict (Set.Ioo 0 T)).prod
          (volume : Measure (GKEK.Phase d))), u z.1 z.2 ≤ 1 := by
      rw [hTimeProd]
      exact hLebBound
    exact hProductAC.ae_le hLebProduct
  have hSliceBound : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      ∀ᵐ x ∂GKEK.gibbs U ε, u t x ≤ 1 :=
    Measure.ae_ae_of_ae_prod hProductBound
  let w : ℝ → GKEK.Phase d → ℝ := fun t x => u t x - 1
  have hw : ∀ t ∈ Set.Icc 0 T, MemLp (w t) 2 (GKEK.gibbs U ε) := by
    intro t ht
    exact (hSol.slice_L2 t ht).sub (memLp_const 1)
  have hPositivePartContinuous : ∀ t₀ ∈ Set.Icc 0 T,
      Tendsto (fun t => ∫ x,
        (max (w t x) 0 - max (w t₀ x) 0) ^ 2 ∂GKEK.gibbs U ε)
        (𝓝[Set.Icc 0 T] t₀) (𝓝 0) := by
    intro t₀ ht₀
    let F : ℝ → ℝ := fun t => ∫ x,
      (max (w t x) 0 - max (w t₀ x) 0) ^ 2 ∂GKEK.gibbs U ε
    let A : ℝ → ℝ := fun t => ∫ x,
      (u t x - u t₀ x) ^ 2 ∂GKEK.gibbs U ε
    have hAtendsto : Tendsto A (𝓝[Set.Icc 0 T] t₀) (𝓝 0) := by
      simpa [A] using hSol.cont_L2 t₀ ht₀
    have hFnonneg : ∀ᶠ t in 𝓝[Set.Icc 0 T] t₀, 0 ≤ F t := by
      filter_upwards [self_mem_nhdsWithin] with t _
      exact integral_nonneg fun x => sq_nonneg _
    have hFle : ∀ᶠ t in 𝓝[Set.Icc 0 T] t₀, F t ≤ A t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hwt : MemLp (w t) 2 (GKEK.gibbs U ε) := hw t ht
      have hwt₀ : MemLp (w t₀) 2 (GKEK.gibbs U ε) := hw t₀ ht₀
      have hdiff : MemLp (fun x => u t x - u t₀ x) 2 (GKEK.gibbs U ε) :=
        (hSol.slice_L2 t ht).sub (hSol.slice_L2 t₀ ht₀)
      have hmajor : Integrable (fun x => (u t x - u t₀ x) ^ 2)
          (GKEK.gibbs U ε) := hdiff.integrable_sq
      have hp_t : AEStronglyMeasurable (fun x => max (w t x) 0)
          (GKEK.gibbs U ε) :=
        (continuous_id.max continuous_const).comp_aestronglyMeasurable
          hwt.aestronglyMeasurable
      have hp_t₀ : AEStronglyMeasurable (fun x => max (w t₀ x) 0)
          (GKEK.gibbs U ε) :=
        (continuous_id.max continuous_const).comp_aestronglyMeasurable
          hwt₀.aestronglyMeasurable
      have hFmeas : AEStronglyMeasurable
          (fun x => (max (w t x) 0 - max (w t₀ x) 0) ^ 2)
          (GKEK.gibbs U ε) := (hp_t.sub hp_t₀).pow 2
      have hpoint (x : GKEK.Phase d) :
          (max (w t x) 0 - max (w t₀ x) 0) ^ 2 ≤
            (u t x - u t₀ x) ^ 2 := by
        have hmax := abs_max_sub_max_le_abs (w t x) (w t₀ x) 0
        have hsq := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hmax
        calc
          (max (w t x) 0 - max (w t₀ x) 0) ^ 2 ≤
              (w t x - w t₀ x) ^ 2 := by simpa only [sq_abs] using hsq
          _ = (u t x - u t₀ x) ^ 2 := by dsimp [w]; ring
      have hFint : Integrable
          (fun x => (max (w t x) 0 - max (w t₀ x) 0) ^ 2)
          (GKEK.gibbs U ε) := by
        refine hmajor.mono' hFmeas (ae_of_all _ fun x => ?_)
        change ‖(max (w t x) 0 - max (w t₀ x) 0) ^ 2‖ ≤
          (u t x - u t₀ x) ^ 2
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hpoint x
      have hinter := integral_mono hFint hmajor hpoint
      simpa [F, A] using hinter
    change Tendsto F (𝓝[Set.Icc 0 T] t₀) (𝓝 0)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hAtendsto hFnonneg hFle
  let E : ℝ → ℝ := fun t => ∫ x, max (w t x) 0 ^ 2 ∂GKEK.gibbs U ε
  have hEcontinuous : ContinuousOn E (Set.Icc 0 T) := by
    have h := GKEK.Internal.Cauchy.comparisonSliceEnergy
      (GKEK.gibbs U ε) T w hw hPositivePartContinuous
    simpa [E] using h
  have hEzeroOpen : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), E t = 0 := by
    filter_upwards [hSliceBound] with t ht
    have hzero : (fun x => max (w t x) 0 ^ 2) =ᵐ[GKEK.gibbs U ε] fun _ => 0 := by
      filter_upwards [ht] with x hx
      have hwt : w t x ≤ 0 := by
        dsimp [w]
        linarith
      simp [max_eq_right hwt]
    simpa [E] using integral_congr_ae hzero
  have hEzeroClosed : E =ᵐ[volume.restrict (Set.Icc 0 T)] fun _ => 0 := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact hEzeroOpen
  have hEeq : EqOn E (fun _ => (0 : ℝ)) (Set.Icc 0 T) :=
    Measure.eqOn_Icc_of_ae_eq volume (ne_of_lt hSol.data.1)
      hEzeroClosed hEcontinuous continuousOn_const
  intro t ht
  have hEt : E t = 0 := hEeq ht
  have hwt : MemLp (w t) 2 (GKEK.gibbs U ε) := hw t ht
  have hpositivePart : MemLp (fun x => max (w t x) 0) 2 (GKEK.gibbs U ε) := by
    apply (hwt.sup (MemLp.zero :
      MemLp (fun _ : GKEK.Phase d => (0 : ℝ)) 2 (GKEK.gibbs U ε))).ae_eq
    filter_upwards with x
    change w t x ⊔ (0 : ℝ) = max (w t x) 0
    rfl
  have hpositivePartZero :
      (fun x => max (w t x) 0 ^ 2) =ᵐ[GKEK.gibbs U ε] fun _ => 0 := by
    apply (integral_eq_zero_iff_of_nonneg
      (fun x => sq_nonneg (max (w t x) 0)) hpositivePart.integrable_sq).mp
    simpa [E] using hEt
  filter_upwards [hpositivePartZero] with x hx
  have hsquare : max (w t x) 0 ^ 2 = 0 := by simpa using hx
  have hmax : max (w t x) 0 = 0 := by
    have hnonneg : 0 ≤ max (w t x) 0 := le_max_right _ _
    nlinarith [sq_nonneg (max (w t x) 0)]
  have hwle : w t x ≤ 0 := by
    by_contra h
    have hpos : 0 < w t x := lt_of_not_ge h
    rw [max_eq_left (le_of_lt hpos)] at hmax
    linarith
  dsimp [w] at hwle
  linarith

end GKEK.Internal.Assembly

end
