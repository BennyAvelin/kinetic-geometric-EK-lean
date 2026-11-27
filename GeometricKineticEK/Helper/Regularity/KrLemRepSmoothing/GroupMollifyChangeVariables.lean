/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrLemGroupJacobians

/-! # Change of variables for group mollification -/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace GKEK.Internal.Regularity

private instance instKrKernelChangeVariablesVolumeAddLeftInvariant {d : ℕ} :
    (volume : Measure (ℝ × GKEK.Phase d)).IsAddLeftInvariant where
  map_add_left_eq_self a := by
    have hprod : MeasurePreserving
        (Prod.map (fun t : ℝ => a.1 + t)
          (fun x : GKEK.Phase d => a.2 + x))
        ((volume : Measure ℝ).prod (volume : Measure (GKEK.Phase d)))
        ((volume : Measure ℝ).prod (volume : Measure (GKEK.Phase d))) :=
      MeasurePreserving.prod
        (measurePreserving_add_left (volume : Measure ℝ) a.1)
        (measurePreserving_add_left (volume : Measure (GKEK.Phase d)) a.2)
    have hfun : (fun z : ℝ × GKEK.Phase d => a + z) =
        Prod.map (fun t : ℝ => a.1 + t)
          (fun x : GKEK.Phase d => a.2 + x) := by
      funext z
      rfl
    rw [Measure.volume_eq_prod, hfun, hprod.map_eq]

private instance instKrKernelChangeVariablesVolumeHaar {d : ℕ} :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × GKEK.Phase d)) := {}

private theorem krKernelChangeVariables_measurePreservingOfJacobian
    {d : ℕ} (T : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d)
    (hbij : Function.Bijective T) (hT : ContDiff ℝ ∞ T)
    (hdet : ∀ z, |LinearMap.det (fderiv ℝ T z).toLinearMap| = 1) :
    MeasurePreserving T (volume : Measure (ℝ × GKEK.Phase d)) volume := by
  have hdiff : ∀ z, HasFDerivWithinAt T (fderiv ℝ T z) Set.univ z := by
    intro z
    exact ((hT.differentiable (by simp) z).hasFDerivAt).hasFDerivWithinAt
  have hdet' : ∀ z, |(fderiv ℝ T z).det| = 1 := by
    intro z
    simpa using hdet z
  have hmap := map_withDensity_abs_det_fderiv_eq_addHaar (μ := volume) (s := Set.univ)
    (f := T) (f' := fun z => fderiv ℝ T z) MeasurableSet.univ
    (fun z _ => hdiff z) (Set.injOn_univ.mpr hbij.1)
  refine ⟨hT.continuous.measurable, ?_⟩
  simpa [Set.image_univ_of_surjective hbij.2, hdet'] using hmap

private theorem krKernelChangeVariables_invMulMeasurePreserving
    {d : ℕ} (z : ℝ × GKEK.Phase d) :
    MeasurePreserving
      (fun w : ℝ × GKEK.Phase d =>
        GKEK.kolmogorovMul (GKEK.kolmogorovInv w) z) volume volume := by
  rcases groupJacobians z with ⟨_, hright, hinv, _, hrightCD, hinvCD, hdet⟩
  have hinvMP := krKernelChangeVariables_measurePreservingOfJacobian
    GKEK.kolmogorovInv hinv hinvCD (fun w => (hdet w).2.2)
  have hrightMP := krKernelChangeVariables_measurePreservingOfJacobian
    (fun u => GKEK.kolmogorovMul u z) hright hrightCD (fun w => (hdet w).2.1)
  change MeasurePreserving ((fun u => GKEK.kolmogorovMul u z) ∘
    GKEK.kolmogorovInv) volume volume
  exact hrightMP.comp hinvMP

private theorem krKernelChangeVariables_invMulIdentity
    {d : ℕ} (a z : ℝ × GKEK.Phase d) :
    GKEK.kolmogorovMul z
        (GKEK.kolmogorovInv
          (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)) = a := by
  ext
  · simp [GKEK.kolmogorovMul, GKEK.kolmogorovInv]
  · apply WithLp.ofLp_injective 2
    simp only [GKEK.kolmogorovMul, GKEK.kolmogorovInv,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
      WithLp.ofLp_toLp]
    apply Prod.ext
    · module
    · module

private theorem krKernelChangeVariables_mulInvMulIdentity
    {d : ℕ} (z w : ℝ × GKEK.Phase d) :
    GKEK.kolmogorovMul
        (GKEK.kolmogorovInv
          (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w))) z = w := by
  ext
  · simp [GKEK.kolmogorovMul, GKEK.kolmogorovInv]
  · apply WithLp.ofLp_injective 2
    simp only [GKEK.kolmogorovMul, GKEK.kolmogorovInv,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
      WithLp.ofLp_toLp]
    apply Prod.ext
    · module
    · module

private def krKernelChangeVariablesHomeomorph {d : ℕ}
    (z : ℝ × GKEK.Phase d) :
    (ℝ × GKEK.Phase d) ≃ₜ (ℝ × GKEK.Phase d) := by
  rcases groupJacobians z with ⟨_, _, _, hleftCD, hrightCD, hinvCD, _⟩
  have hT : ContDiff ℝ ∞ (fun a : ℝ × GKEK.Phase d =>
      GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) :=
    hrightCD.comp hinvCD
  have hS : ContDiff ℝ ∞ (fun w : ℝ × GKEK.Phase d =>
      GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) :=
    hleftCD.comp hinvCD
  exact
    { toFun := fun a => GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z
      invFun := fun w => GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)
      left_inv := by
        intro a
        exact krKernelChangeVariables_invMulIdentity a z
      right_inv := by
        intro w
        exact krKernelChangeVariables_mulInvMulIdentity z w
      continuous_toFun := hT.continuous
      continuous_invFun := hS.continuous }

private theorem krKernelChangeVariables_kernelBound
    {d : ℕ} (ρ : ℝ × GKEK.Phase d → ℝ) (hρ : Continuous ρ)
    (hρc : HasCompactSupport ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, ‖ρ a‖ ≤ C := by
  obtain ⟨C, hC⟩ := hρc.bddAbove_image hρ.norm.continuousOn
  refine ⟨max C 0, le_max_right .., ?_⟩
  intro a
  by_cases ha : a ∈ tsupport ρ
  · exact (hC ⟨a, ha, rfl⟩).trans (le_max_left ..)
  · have ha0 : ρ a = 0 := by
      by_contra hn
      exact ha (subset_closure (Function.mem_support.mpr hn))
    simp [ha0]

/-- Theorem the smoothing step in the proof of the whole-space retarded representation: the
group-mollified Bochner integral is the corresponding integral against the kernel `w ↦ ρ(z ∘ w⁻¹)`.
-/
theorem group_mollify_eq_kernel_integral {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℝ × GKEK.Phase d → E) (hF : Integrable F)
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρ : Continuous ρ)
    (hρc : HasCompactSupport ρ) (z : ℝ × GKEK.Phase d) :
    Integrable (fun w =>
      ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) • F w) volume ∧
    (∫ a, ρ a • F
      (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) ∂volume) =
      ∫ w, ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) • F w ∂volume := by
  let T : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Phase d) := fun a =>
    GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z
  let S : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Phase d) := fun w =>
    GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)
  obtain ⟨C, hCnonneg, hC⟩ := krKernelChangeVariables_kernelBound ρ hρ hρc
  have hρS : Continuous (fun w => ρ (S w)) := hρ.comp
    ((krKernelChangeVariablesHomeomorph z).symm.continuous_toFun)
  have hkernel : Integrable (fun w => ρ (S w) • F w) volume :=
    hF.bdd_smul C hρS.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => hC (S w))
  have hMP : MeasurePreserving T volume volume := by
    change MeasurePreserving
      (fun a : ℝ × GKEK.Phase d =>
        GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) volume volume
    exact krKernelChangeVariables_invMulMeasurePreserving z
  have hchange := hMP.integral_comp
    (krKernelChangeVariablesHomeomorph z).toMeasurableEquiv.measurableEmbedding
    (fun w => ρ (S w) • F w)
  refine ⟨?_, ?_⟩
  · simpa [S] using hkernel
  · calc
      (∫ a, ρ a • F (T a) ∂volume) =
          ∫ a, (ρ (S (T a))) • F (T a) ∂volume := by
            apply integral_congr_ae
            filter_upwards with a
            change ρ a • F (T a) =
              ρ (GKEK.kolmogorovMul z
                (GKEK.kolmogorovInv
                  (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z))) • F (T a)
            rw [krKernelChangeVariables_invMulIdentity]
      _ = ∫ w, ρ (S w) • F w ∂volume := by
        simpa using hchange
      _ = ∫ w, ρ (GKEK.kolmogorovMul z
            (GKEK.kolmogorovInv w)) • F w ∂volume := rfl

end GKEK.Internal.Regularity

end
