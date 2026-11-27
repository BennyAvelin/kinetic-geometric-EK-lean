/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.FiberKernelIntegrable

/-!
# Transposition of a fiber convolution on rectangles
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Cauchy

set_option linter.style.haveILetI false in
/-- A step in the proof of equation (ca:eq:kinetic-mollified-equation). This is the bilinear Fubini
identity that transposes a bounded fiber kernel between the function and its test. -/
theorem fiberConvolution_transpose_on_rectangles {A X E F : Type*}
    [MeasurableSpace A] [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure A) (ν : Measure X) [SFinite μ] [SFinite ν]
    (T : Set A) (hT : MeasurableSet T) (K K' : Set X)
    (hK : MeasurableSet K) (hK' : MeasurableSet K')
    (hKfinite : ν K < (∞ : ℝ≥0∞))
    (k : X × X → ℝ) (hk : Measurable k) (M : ℝ)
    (hM : ∀ p, ‖k p‖ ≤ M)
    (hfootprint : ∀ x ∈ K, ∀ y ∉ K', k (x, y) = 0)
    (f : A × X → E)
    (hf : IntegrableOn f (T ×ˢ K') (μ.prod ν))
    (L : E →L[ℝ] F →L[ℝ] ℝ)
    (b : A × X → F) (hb : StronglyMeasurable b)
    (B : ℝ) (hB : ∀ z ∈ T ×ˢ K, ‖b z‖ ≤ B) :
    let g : A × X → E := fun z => ∫ y, k (z.2,y) • f (z.1,y) ∂ν
    let c : A × X → F := fun z => ∫ x in K, k (x,z.2) • b (z.1,x) ∂ν
    IntegrableOn (fun z => L (g z) (b z)) (T ×ˢ K) (μ.prod ν) ∧
      IntegrableOn (fun z => L (f z) (c z)) (T ×ˢ K') (μ.prod ν) ∧
      (∫ z in T ×ˢ K, L (g z) (b z) ∂(μ.prod ν)) =
        ∫ z in T ×ˢ K', L (f z) (c z) ∂(μ.prod ν) := by
  classical
  let μT : Measure A := μ.restrict T
  let νK : Measure X := ν.restrict K
  let νK' : Measure X := ν.restrict K'
  let g : A × X → E := fun z => ∫ y, k (z.2,y) • f (z.1,y) ∂ν
  let c : A × X → F := fun z => ∫ x, k (x,z.2) • b (z.1,x) ∂νK
  let H : (A × X) × X → E := fun p => k (p.1.2,p.2) • f (p.1.1,p.2)
  let P : (A × X) × X → ℝ := fun p => L (H p) (b p.1)
  let M₀ : ℝ := max M 0
  let B₀ : ℝ := max B 0
  let C₁ : ℝ := ‖L‖ * B₀
  let R : ℝ := (M₀ * B₀) * (ν K).toReal
  let C₂ : ℝ := ‖L‖ * R
  let ePerm : ((A × X) × X) ≃ᵐ ((A × X) × X) :=
    (MeasurableEquiv.prodAssoc.trans
      ((MeasurableEquiv.refl A).prodCongr MeasurableEquiv.prodComm)).trans
      MeasurableEquiv.prodAssoc.symm
  let Q : (A × X) × X → F :=
    fun p => k (p.2,p.1.2) • b (p.1.1,p.2)
  let P' : (A × X) × X → ℝ :=
    fun p => P ((p.1.1,p.2),p.1.2)
  let triple : Measure ((A × X) × X) := ((μT.prod νK).prod νK')
  let triple' : Measure ((A × X) × X) := ((μT.prod νK').prod νK)
  letI cauchyFiberTransposeFiniteNuK : IsFiniteMeasure νK :=
    ⟨by simpa [νK] using hKfinite⟩
  have hOuterK : ∀ᵐ z ∂(μT.prod νK), z ∈ T ×ˢ K := by
    change ∀ᵐ z ∂((μ.restrict T).prod (ν.restrict K)), z ∈ T ×ˢ K
    rw [Measure.prod_restrict T K]
    exact ae_restrict_mem (hT.prod hK)
  have hOuterK' : ∀ᵐ z ∂(μT.prod νK'), z ∈ T ×ˢ K' := by
    change ∀ᵐ z ∂((μ.restrict T).prod (ν.restrict K')), z ∈ T ×ˢ K'
    rw [Measure.prod_restrict T K']
    exact ae_restrict_mem (hT.prod hK')
  have hTripleK : ∀ᵐ p ∂triple, p.1 ∈ T ×ˢ K := by
    have hmeas : MeasurableSet {p : (A × X) × X | p.1 ∈ T ×ˢ K} :=
      (hT.prod hK).preimage measurable_fst
    rw [Measure.ae_prod_iff_ae_ae hmeas]
    filter_upwards [hOuterK] with z hz
    exact ae_of_all _ fun _ => hz
  have hH : Integrable H triple := by
    simpa [H, triple, μT, νK, νK'] using
      (integrable_fiberKernel_on_rectangles μ ν T K K' hKfinite k hk M hM f hf)
  have hPae : AEStronglyMeasurable P triple := by
    have hbTriple : AEStronglyMeasurable (fun p : (A × X) × X => b p.1) triple := by
      exact hb.aestronglyMeasurable.comp_fst
    simpa [P, H] using L.aestronglyMeasurable_comp₂ hH.aestronglyMeasurable hbTriple
  have hPbound : ∀ᵐ p ∂triple, ‖P p‖ ≤ C₁ * ‖H p‖ := by
    filter_upwards [hTripleK] with p hp
    have hbnd : ‖b p.1‖ ≤ B₀ := (hB p.1 hp).trans (le_max_left B 0)
    calc
      ‖L (H p) (b p.1)‖ ≤ ‖L‖ * ‖H p‖ * ‖b p.1‖ := L.le_opNorm₂ _ _
      _ ≤ ‖L‖ * ‖H p‖ * B₀ :=
        mul_le_mul_of_nonneg_left hbnd (mul_nonneg (norm_nonneg L) (norm_nonneg (H p)))
      _ = C₁ * ‖H p‖ := by simp [C₁, mul_left_comm, mul_comm]
  have hP : Integrable P triple := by
    have hmajor : Integrable (fun p => C₁ * ‖H p‖) triple := hH.norm.const_mul C₁
    exact hmajor.mono' hPae hPbound
  have hLeftInnerInt : Integrable (fun z => ∫ y, P (z,y) ∂νK') (μT.prod νK) :=
    hP.integral_prod_left
  have hLeftInnerEq :
      (fun z => ∫ y, P (z,y) ∂νK') =ᵐ[μT.prod νK] fun z => L (g z) (b z) := by
    filter_upwards [hH.prod_right_ae, hOuterK] with z hzInt hzK
    let v : X → E := fun y => H (z,y)
    have hvsupp : Function.support v ⊆ K' := by
      intro y hy
      by_contra hy'
      have hkzero := hfootprint z.2 hzK.2 y hy'
      exact (Function.mem_support.mp hy) (by simp [v, H, hkzero])
    have hvOn : IntegrableOn v K' ν := by
      change Integrable v (ν.restrict K')
      simpa [v, H, νK'] using hzInt
    have hv : Integrable v ν :=
      (integrableOn_iff_integrable_of_support_subset hvsupp).mp hvOn
    have hvEq : (∫ y, v y ∂ν) = ∫ y, v y ∂νK' := by
      change (∫ y, v y ∂ν) = ∫ y in K', v y ∂ν
      symm
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
        have hkzero := hfootprint z.2 hzK.2 y hy
        simp [v, H, hkzero]
    calc
      (∫ y, P (z,y) ∂νK') =
          ∫ y, ((ContinuousLinearMap.apply ℝ ℝ (b z)).comp L) (v y) ∂νK' := by
        rfl
      _ = ((ContinuousLinearMap.apply ℝ ℝ (b z)).comp L) (∫ y, v y ∂νK') :=
        ContinuousLinearMap.integral_comp_comm _ hzInt
      _ = L (g z) (b z) := by
        rw [← hvEq]
        rfl
  have hLeftPair : Integrable (fun z => L (g z) (b z)) (μT.prod νK) := by
    exact hLeftInnerInt.congr hLeftInnerEq
  have hQsm : StronglyMeasurable Q := by
    have hbQ : StronglyMeasurable (fun p : (A × X) × X => b (p.1.1,p.2)) := by
      exact hb.comp_measurable (measurable_fst.fst.prodMk measurable_snd)
    have hkQ : Measurable (fun p : (A × X) × X => k (p.2,p.1.2)) :=
      hk.comp (measurable_snd.prodMk measurable_fst.snd)
    change StronglyMeasurable (fun p : (A × X) × X => k (p.2,p.1.2) • b (p.1.1,p.2))
    exact hkQ.stronglyMeasurable.smul hbQ
  have hcSM : StronglyMeasurable c := by
    change StronglyMeasurable (fun z : A × X => ∫ x, k (x,z.2) • b (z.1,x) ∂νK)
    exact hQsm.integral_prod_right'
  have hcBound : ∀ t ∈ T, ∀ y, ‖c (t,y)‖ ≤ R := by
    intro t ht y
    have hbSlice : StronglyMeasurable (fun x => b (t,x)) := by
      exact hb.comp_measurable (measurable_const.prodMk measurable_id)
    have hkSlice : Measurable (fun x => k (x,y)) :=
      hk.comp (measurable_id.prodMk measurable_const)
    have hqsm : StronglyMeasurable (fun x => k (x,y) • b (t,x)) :=
      hkSlice.stronglyMeasurable.smul hbSlice
    have hqBound :
        ∀ᵐ x ∂νK, ‖k (x,y) • b (t,x)‖ ≤ M₀ * B₀ := by
      filter_upwards [ae_restrict_mem hK] with x hx
      have hkBound : ‖k (x,y)‖ ≤ M₀ := (hM (x,y)).trans (le_max_left M 0)
      have hbBound : ‖b (t,x)‖ ≤ B₀ :=
        (hB (t,x) ⟨ht,hx⟩).trans (le_max_left B 0)
      calc
        ‖k (x,y) • b (t,x)‖ = ‖k (x,y)‖ * ‖b (t,x)‖ := norm_smul _ _
        _ ≤ M₀ * B₀ :=
          mul_le_mul hkBound hbBound (norm_nonneg (b (t,x))) (le_max_right M 0)
    have hqOn : IntegrableOn (fun x => k (x,y) • b (t,x)) K ν :=
      Measure.integrableOn_of_bounded (ne_of_lt hKfinite) hqsm.aestronglyMeasurable hqBound
    have hq : Integrable (fun x => k (x,y) • b (t,x)) νK := by
      simpa [IntegrableOn, νK] using hqOn
    have hqnorm : Integrable (fun _ : X => M₀ * B₀) νK := integrable_const _
    have hnorm := norm_integral_le_of_norm_le hqnorm hqBound
    change ‖∫ x, k (x,y) • b (t,x) ∂νK‖ ≤ R
    calc
      ‖∫ x, k (x,y) • b (t,x) ∂νK‖ ≤ ∫ x, M₀ * B₀ ∂νK := hnorm
      _ = R := by simp [R, νK, Measure.real_def, mul_assoc, mul_comm]
  have hf' : Integrable f (μT.prod νK') := by
    change Integrable f ((μ.restrict T).prod (ν.restrict K'))
    rw [Measure.prod_restrict]
    exact hf
  have hRightAesm : AEStronglyMeasurable (fun z => L (f z) (c z)) (μT.prod νK') :=
    L.aestronglyMeasurable_comp₂ hf'.aestronglyMeasurable hcSM.aestronglyMeasurable
  have hRightBound : ∀ᵐ z ∂(μT.prod νK'),
      ‖L (f z) (c z)‖ ≤ C₂ * ‖f z‖ := by
    filter_upwards [hOuterK'] with z hz
    have hc := hcBound z.1 hz.1 z.2
    calc
      ‖L (f z) (c z)‖ ≤ ‖L‖ * ‖f z‖ * ‖c z‖ := L.le_opNorm₂ _ _
      _ ≤ ‖L‖ * ‖f z‖ * R :=
        mul_le_mul_of_nonneg_left hc (mul_nonneg (norm_nonneg L) (norm_nonneg (f z)))
      _ = C₂ * ‖f z‖ := by simp [C₂, mul_assoc, mul_comm]
  have hRightPair : Integrable (fun z => L (f z) (c z)) (μT.prod νK') := by
    have hmajor : Integrable (fun z => C₂ * ‖f z‖) (μT.prod νK') := hf'.norm.const_mul C₂
    exact hmajor.mono' hRightAesm hRightBound
  let hAssoc₁ := measurePreserving_prodAssoc μT νK νK'
  let hSwap := (MeasurePreserving.id μT).prod
    (Measure.measurePreserving_swap (μ := νK) (ν := νK'))
  let hAssoc₂ := measurePreserving_prodAssoc μT νK' νK
  let hPerm : MeasurePreserving ePerm triple triple' := by
    exact hAssoc₂.symm.comp (hSwap.comp hAssoc₁)
  have hePermForward (t : A) (x y : X) :
      ePerm ((t,x),y) = ((t,y),x) := by
    change (((Equiv.prodAssoc A X X).trans
      ((Equiv.refl A).prodCongr (Equiv.prodComm X X))).trans
      (Equiv.prodAssoc A X X).symm) ((t,x),y) = ((t,y),x)
    simp
  have hP' : Integrable P' triple' := by
    have hcomp : Integrable (P' ∘ ePerm) triple := by
      have heq : P' ∘ ePerm =ᵐ[triple] P := by
        filter_upwards with p
        simp [P', hePermForward]
      exact hP.congr heq.symm
    exact (hPerm.integrable_comp_emb ePerm.measurableEmbedding).mp hcomp
  have hRightInnerInt :
      Integrable (fun z => ∫ x, P' (z,x) ∂νK) (μT.prod νK') :=
    hP'.integral_prod_left
  have hRightInnerEq :
      (fun z => ∫ x, P' (z,x) ∂νK) =ᵐ[μT.prod νK'] fun z => L (f z) (c z) := by
    filter_upwards [hOuterK'] with z hz
    have hbSlice : StronglyMeasurable (fun x => b (z.1,x)) := by
      exact hb.comp_measurable (measurable_const.prodMk measurable_id)
    have hkSlice : Measurable (fun x => k (x,z.2)) :=
      hk.comp (measurable_id.prodMk measurable_const)
    have hqsm : StronglyMeasurable (fun x => k (x,z.2) • b (z.1,x)) :=
      hkSlice.stronglyMeasurable.smul hbSlice
    have hqBound :
        ∀ᵐ x ∂νK, ‖k (x,z.2) • b (z.1,x)‖ ≤ M₀ * B₀ := by
      filter_upwards [ae_restrict_mem hK] with x hx
      have hkBound : ‖k (x,z.2)‖ ≤ M₀ :=
        (hM (x,z.2)).trans (le_max_left M 0)
      have hbBound : ‖b (z.1,x)‖ ≤ B₀ :=
        (hB (z.1,x) ⟨hz.1,hx⟩).trans (le_max_left B 0)
      calc
        ‖k (x,z.2) • b (z.1,x)‖ = ‖k (x,z.2)‖ * ‖b (z.1,x)‖ := norm_smul _ _
        _ ≤ M₀ * B₀ :=
          mul_le_mul hkBound hbBound (norm_nonneg (b (z.1,x))) (le_max_right M 0)
    have hqOn : IntegrableOn (fun x => k (x,z.2) • b (z.1,x)) K ν :=
      Measure.integrableOn_of_bounded (ne_of_lt hKfinite) hqsm.aestronglyMeasurable hqBound
    have hq : Integrable (fun x => k (x,z.2) • b (z.1,x)) νK := by
      simpa [IntegrableOn, νK] using hqOn
    have hbilin :
        (fun x => P' (z,x)) = fun x => (L (f z)) (Q (z,x)) := by
      funext x
      simp [P', P, H, Q, map_smul, smul_eq_mul]
    calc
      (∫ x, P' (z,x) ∂νK) = ∫ x, (L (f z)) (Q (z,x)) ∂νK := by
        rw [hbilin]
      _ = (L (f z)) (∫ x, Q (z,x) ∂νK) :=
        ContinuousLinearMap.integral_comp_comm (L (f z)) hq
      _ = L (f z) (c z) := rfl
  have hLeftOuter :
      (∫ z, L (g z) (b z) ∂(μT.prod νK)) = ∫ p, P p ∂triple := by
    calc
      (∫ z, L (g z) (b z) ∂(μT.prod νK)) =
          ∫ z, ∫ y, P (z,y) ∂νK' ∂(μT.prod νK) :=
        integral_congr_ae hLeftInnerEq.symm
      _ = ∫ p, P p ∂triple := (integral_prod P hP).symm
  have hRightOuter :
      (∫ z, L (f z) (c z) ∂(μT.prod νK')) = ∫ p, P' p ∂triple' := by
    calc
      (∫ z, L (f z) (c z) ∂(μT.prod νK')) =
          ∫ z, ∫ x, P' (z,x) ∂νK ∂(μT.prod νK') :=
        integral_congr_ae hRightInnerEq.symm
      _ = ∫ p, P' p ∂triple' := (integral_prod P' hP').symm
  have hTripleEq : (∫ p, P p ∂triple) = ∫ p, P' p ∂triple' := by
    calc
      (∫ p, P p ∂triple) = ∫ p, P' (ePerm p) ∂triple := by
        apply integral_congr_ae
        exact ae_of_all _ fun p => by simp [P', hePermForward]
      _ = ∫ p, P' p ∂triple' := hPerm.integral_comp' P'
  refine ⟨?_, ?_, ?_⟩
  · change Integrable (fun z => L (g z) (b z)) ((μ.prod ν).restrict (T ×ˢ K))
    rw [← Measure.prod_restrict T K]
    exact hLeftPair
  · change Integrable (fun z => L (f z) (c z)) ((μ.prod ν).restrict (T ×ˢ K'))
    rw [← Measure.prod_restrict T K']
    exact hRightPair
  · change (∫ z, L (g z) (b z) ∂((μ.prod ν).restrict (T ×ˢ K))) =
      ∫ z, L (f z) (c z) ∂((μ.prod ν).restrict (T ×ˢ K'))
    rw [← Measure.prod_restrict T K, ← Measure.prod_restrict T K']
    exact hLeftOuter.trans (hTripleEq.trans hRightOuter.symm)
end GKEK.Internal.Cauchy

end
