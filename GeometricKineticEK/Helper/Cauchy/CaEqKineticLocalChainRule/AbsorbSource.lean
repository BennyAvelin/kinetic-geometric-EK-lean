/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.ParabolicOperatorBounds

/-! # Absorbing the bounded zeroth-order term in the finite-strip identity -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace GKEK.Internal.Cauchy

private theorem kineticLocalChainRuleAbsorbGibbsFiniteOnCompacts {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (_hε : 0 < ε) (hLip : LocallyLipschitz U) :
    IsFiniteMeasureOnCompacts (GKEK.gibbs U ε) := by
  have hUcont : Continuous U := hLip.continuous
  have hq : Continuous (Phase.q : Phase d → Pos d) :=
    WithLp.continuous_fst 2 (Pos d) (Pos d)
  have hp : Continuous (Phase.p : Phase d → Pos d) :=
    WithLp.continuous_snd 2 (Pos d) (Pos d)
  have hham : Continuous (GKEK.ham U) := by
    unfold GKEK.ham
    exact (hUcont.comp hq).add
      (((continuous_norm.comp hp).pow 2).div_const 2)
  have hρ : Continuous (GKEK.gibbsDensity U ε) := by
    unfold GKEK.gibbsDensity
    exact Real.continuous_exp.comp ((hham.neg).div_const ε)
  refine ⟨?_⟩
  intro K hK
  change (volume.withDensity
    (fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x))) K < ⊤
  rw [withDensity_apply _ hK.measurableSet]
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hρ.continuousOn
  let C : ℝ := max C₀ 0
  let c : ℝ≥0∞ := ENNReal.ofReal C
  have hc : c ≠ ⊤ := ENNReal.ofReal_ne_top
  calc
    ∫⁻ x in K, ENNReal.ofReal (GKEK.gibbsDensity U ε x) ∂volume ≤
        ∫⁻ x in K, c ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      apply ENNReal.ofReal_le_ofReal
      have habs : |GKEK.gibbsDensity U ε x| ≤ C₀ := by
        simpa [Real.norm_eq_abs] using hC₀ x hx
      have hval : GKEK.gibbsDensity U ε x ≤ C₀ := (abs_le.mp habs).2
      exact hval.trans (le_max_left _ _)
    _ = c * volume K := by simp [c]
    _ < ⊤ := ENNReal.mul_lt_top hc.lt_top hK.measure_lt_top

set_option linter.style.haveILetI false in
private theorem kineticLocalChainRuleAbsorbGibbsStripFiniteOnCompacts {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U) :
    IsFiniteMeasureOnCompacts
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
  letI instCauchyAbsorbGibbsFiniteOnCompacts :
      IsFiniteMeasureOnCompacts (GKEK.gibbs U ε) :=
    kineticLocalChainRuleAbsorbGibbsFiniteOnCompacts U ε hε hLip
  infer_instance

set_option linter.style.haveILetI false in
/-- A step in the proof of equation (ca:eq:kinetic-local-chain-rule): the weighted finite-strip
identity with absorption `κ` yields the Lions identity with source `g - κu`. -/
theorem kineticLocalChainRuleAbsorbSource {d : ℕ} (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ)
    (hweak : GKEK.KineticCauchyWeakForm .forward U γ ε T f g κ u)
    (hu : MemLp (Function.uncurry u) 2
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hg : MemLp g 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hκ : MemLp (fun z : ℝ × Phase d => κ z.2) ⊤
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))) :
    GKEK.LionsWeakFormR U γ ε T f
      (fun z => g z - κ z.2 * u z.1 z.2) u := by
  let μ : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  let ν : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (volume : Measure (Phase d))
  let r : ℝ × Phase d → ℝ := fun z => g z - κ z.2 * u z.1 z.2
  letI instCauchyAbsorbGibbsFiniteOnCompacts :
      IsFiniteMeasureOnCompacts (GKEK.gibbs U ε) :=
    kineticLocalChainRuleAbsorbGibbsFiniteOnCompacts U ε hε hLip
  letI instCauchyAbsorbStripFiniteOnCompacts : IsFiniteMeasureOnCompacts μ := by
    dsimp [μ]
    infer_instance
  intro ψ hψ
  have hK : IsCompact (tsupport ψ) := hψ.1.2
  let A : ℝ × Phase d → ℝ := fun z => -GKEK.dT ψ z - GKEK.adjOp U γ ε ψ z
  let Kψ : ℝ × Phase d → ℝ := fun z => κ z.2 * ψ z
  have hUloc : LocallyLipschitzOn
      (Phase.q '' Prod.snd '' (Set.univ : Set (ℝ × Phase d))) U := by
    have hsrange : Prod.snd '' (Set.univ : Set (ℝ × Phase d)) = Set.univ := by
      ext x
      simp
    have hqrange : Phase.q '' (Set.univ : Set (Phase d)) = Set.univ := by
      ext q
      simp only [Set.mem_image, Set.mem_univ, true_and]
      constructor
      · intro _
        trivial
      · intro _
        exact ⟨Phase.mk q 0, rfl⟩
    rw [hsrange, hqrange]
    exact hLip.locallyLipschitzOn.mono (Set.subset_univ _)
  have hOperator := weightedTestsEquivalenceParabolicOperatorData
    U γ ε hγ hε Set.univ isOpen_univ hUloc .forward ψ hψ.1 (by
      exact subset_univ _)
  have hAmeas : Measurable A := by
    simpa [A, GKEK.gibbsAdjointTestOperator] using hOperator.1
  have hAsupport : tsupport A ⊆ tsupport ψ := by
    simpa [A, GKEK.gibbsAdjointTestOperator] using hOperator.2.2.1
  obtain ⟨C, hC0, hC⟩ := hOperator.2.2.2.2
  have hμν : μ ≪ ν := by
    dsimp [μ, ν]
    exact Measure.AbsolutelyContinuous.prod
      (Measure.AbsolutelyContinuous.refl (volume.restrict (Ioo 0 T))) (by
      unfold GKEK.gibbs
      exact withDensity_absolutelyContinuous _ _)
  have hμKνK : μ.restrict (tsupport ψ) ≪ ν.restrict (tsupport ψ) :=
    hμν.restrict (tsupport ψ)
  have hνle : ν ≤ volume.prod volume := by
    dsimp [ν]
    exact Measure.prod_mono Measure.restrict_le_self le_rfl
  have hνKle : ν.restrict (tsupport ψ) ≤
      (volume.prod volume).restrict (tsupport ψ) :=
    Measure.restrict_mono_measure hνle (tsupport ψ)
  have hAboundKV : ∀ᵐ z ∂((volume.prod volume).restrict (tsupport ψ)),
      ‖A z‖ ≤ C := by
    filter_upwards [hC] with z hz
    simpa [A, GKEK.gibbsAdjointTestOperator] using hz.1
  have hAboundKν : ∀ᵐ z ∂(ν.restrict (tsupport ψ)), ‖A z‖ ≤ C :=
    (Measure.absolutelyContinuous_of_le hνKle).ae_le hAboundKV
  have hAboundOnK : ∀ᵐ z ∂μ, z ∈ tsupport ψ → ‖A z‖ ≤ C :=
    (ae_restrict_iff' hK.measurableSet).1 (hμKνK.ae_le hAboundKν)
  have hAbound : ∀ᵐ z ∂μ, ‖A z‖ ≤ C := by
    filter_upwards [hAboundOnK] with z hz
    by_cases hzK : z ∈ tsupport ψ
    · exact hz hzK
    · have hAzero : A z = 0 := by
        by_contra hne
        apply hzK
        exact hAsupport (by
          change z ∈ closure (Function.support A)
          exact subset_closure (Function.mem_support.mpr hne))
      simp [hAzero, hC0]
  have hAcompact : HasCompactSupport A := by
    exact hK.of_isClosed_subset (isClosed_tsupport (f := A)) hAsupport
  have hA2 : MemLp A (2 : ℝ≥0∞) μ :=
    hAcompact.memLp_of_bound hAmeas.aestronglyMeasurable C hAbound
  have hψ2 : MemLp ψ (2 : ℝ≥0∞) μ :=
    hψ.1.1.continuous.memLp_of_hasCompactSupport hψ.1.2
  have hκψ2 : MemLp Kψ (2 : ℝ≥0∞) μ := by
    change MemLp ((fun z : ℝ × Phase d => κ z.2) * ψ) (2 : ℝ≥0∞) μ
    exact hκ.mul hψ2
  have hκu2 : MemLp (fun z : ℝ × Phase d => κ z.2 * u z.1 z.2)
      (2 : ℝ≥0∞) μ := by
    change MemLp ((fun z : ℝ × Phase d => κ z.2) * Function.uncurry u)
      (2 : ℝ≥0∞) μ
    exact hκ.mul hu
  have hr2 : MemLp r (2 : ℝ≥0∞) μ := by
    change MemLp (g - fun z : ℝ × Phase d => κ z.2 * u z.1 z.2)
      (2 : ℝ≥0∞) μ
    exact hg.sub hκu2
  have hUA : Integrable (fun z : ℝ × Phase d => Function.uncurry u z * A z) μ :=
    hu.integrable_mul hA2
  have hUK : Integrable (fun z : ℝ × Phase d => Function.uncurry u z * Kψ z) μ :=
    hu.integrable_mul hκψ2
  have hgψ : Integrable (fun z : ℝ × Phase d => g z * ψ z) μ :=
    hg.integrable_mul hψ2
  have hrψ : Integrable (fun z : ℝ × Phase d => r z * ψ z) μ :=
    hr2.integrable_mul hψ2
  have hUAiter :
      (∫ t in Ioo 0 T, ∫ x, u t x * A (t, x) ∂GKEK.gibbs U ε ∂volume) =
        ∫ z, Function.uncurry u z * A z ∂μ := by
    symm
    simpa [μ, A, Function.uncurry] using
      integral_prod (fun z : ℝ × Phase d => Function.uncurry u z * A z) hUA
  have hUKiter :
      (∫ t in Ioo 0 T, ∫ x, u t x * Kψ (t, x) ∂GKEK.gibbs U ε ∂volume) =
        ∫ z, Function.uncurry u z * Kψ z ∂μ := by
    symm
    simpa [μ, Kψ, Function.uncurry] using
      integral_prod (fun z : ℝ × Phase d => Function.uncurry u z * Kψ z) hUK
  have hgψiter :
      (∫ t in Ioo 0 T, ∫ x, g (t, x) * ψ (t, x)
        ∂GKEK.gibbs U ε ∂volume) = ∫ z, g z * ψ z ∂μ := by
    symm
    simpa [μ] using integral_prod (fun z : ℝ × Phase d => g z * ψ z) hgψ
  have hrψiter :
      (∫ t in Ioo 0 T, ∫ x, r (t, x) * ψ (t, x)
        ∂GKEK.gibbs U ε ∂volume) = ∫ z, r z * ψ z ∂μ := by
    symm
    simpa [μ] using integral_prod (fun z : ℝ × Phase d => r z * ψ z) hrψ
  have hrawIter :
      (∫ t in Ioo 0 T, ∫ x, u t x * (A (t, x) + Kψ (t, x))
        ∂GKEK.gibbs U ε ∂volume) =
      ∫ z, (Function.uncurry u z * A z + Function.uncurry u z * Kψ z) ∂μ := by
    have hprod := integral_prod
      (fun z : ℝ × Phase d =>
        Function.uncurry u z * A z + Function.uncurry u z * Kψ z)
      (hUA.add hUK)
    simpa [μ, A, Kψ, Function.uncurry, mul_add] using hprod.symm
  have hraw :
      (∫ t in Ioo 0 T, ∫ x, u t x * (A (t, x) + Kψ (t, x))
        ∂GKEK.gibbs U ε ∂volume) =
        (∫ t in Ioo 0 T, ∫ x, g (t, x) * ψ (t, x)
          ∂GKEK.gibbs U ε ∂volume) +
          ∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε := by
    simpa [GKEK.KineticCauchyWeakForm, GKEK.gibbsAdjointTestOperator,
      GKEK.adjOp, A, Kψ] using hweak ψ hψ
  have hweakProd :
      (∫ z, (Function.uncurry u z * A z +
        Function.uncurry u z * Kψ z) ∂μ) =
        (∫ z, g z * ψ z ∂μ) + ∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε := by
    calc
      _ = ∫ t in Ioo 0 T, ∫ x,
          u t x * (A (t, x) + Kψ (t, x)) ∂GKEK.gibbs U ε ∂volume := hrawIter.symm
      _ = _ := hraw
      _ = _ := by rw [hgψiter]
  have hrProd :
      (∫ z, r z * ψ z ∂μ) =
        (∫ z, g z * ψ z ∂μ) -
          ∫ z, Function.uncurry u z * Kψ z ∂μ := by
    calc
      _ = ∫ z, (g z * ψ z - Function.uncurry u z * Kψ z) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with z
        dsimp [r, Kψ, Function.uncurry]
        ring
      _ = _ := integral_sub hgψ hUK
  have htargetProd :
      (∫ z, Function.uncurry u z * A z ∂μ) =
        (∫ z, r z * ψ z ∂μ) + ∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε := by
    calc
      _ = (∫ z, (Function.uncurry u z * A z +
          Function.uncurry u z * Kψ z) ∂μ) -
            ∫ z, Function.uncurry u z * Kψ z ∂μ := by
        rw [integral_add hUA hUK]
        ring
      _ = ((∫ z, g z * ψ z ∂μ) +
          ∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε) -
            ∫ z, Function.uncurry u z * Kψ z ∂μ := by rw [hweakProd]
      _ = (∫ z, r z * ψ z ∂μ) +
          ∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε := by linarith [hrProd]
  have htargetIter :
      (∫ t in Ioo 0 T, ∫ x, u t x * A (t, x)
        ∂GKEK.gibbs U ε ∂volume) =
      (∫ t in Ioo 0 T, ∫ x, r (t, x) * ψ (t, x)
        ∂GKEK.gibbs U ε ∂volume) +
        ∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε := by
    calc
      _ = ∫ z, Function.uncurry u z * A z ∂μ := hUAiter
      _ = _ := htargetProd
      _ = _ := by rw [hrψiter]
  simpa [GKEK.LionsWeakFormR, GKEK.KineticCauchyWeakForm,
    GKEK.gibbsAdjointTestOperator, GKEK.adjOp, A, r] using htargetIter

end GKEK.Internal.Cauchy

end
