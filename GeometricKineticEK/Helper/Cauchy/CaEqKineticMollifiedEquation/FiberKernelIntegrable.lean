/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrability of a fiber kernel on product rectangles
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
set_option linter.style.haveILetI false

namespace GKEK.Internal.Cauchy

/-- A step in the proof of equation (ca:eq:kinetic-mollified-equation). A bounded measurable fiber
kernel preserves integrability on the associated restricted triple-product rectangle. -/
theorem integrable_fiberKernel_on_rectangles {A X E : Type*}
    [MeasurableSpace A] [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure A) (ν : Measure X) [SFinite μ] [SFinite ν]
    (T : Set A) (K K' : Set X) (hK : ν K < (∞ : ℝ≥0∞))
    (k : X × X → ℝ) (hk : Measurable k) (M : ℝ) (hM : ∀ p, ‖k p‖ ≤ M)
    (f : A × X → E) (hf : IntegrableOn f (T ×ˢ K') (μ.prod ν)) :
    Integrable (fun p : (A × X) × X => k (p.1.2, p.2) • f (p.1.1, p.2))
      (((μ.restrict T).prod (ν.restrict K)).prod (ν.restrict K')) := by
  let μT : Measure A := μ.restrict T
  let νK : Measure X := ν.restrict K
  let νK' : Measure X := ν.restrict K'
  -- This named local instance is required by the finite-fiber product lemma.
  letI cauchyFiberKernelIntegrableFiniteNuK : IsFiniteMeasure νK :=
    ⟨by simpa [νK] using hK⟩
  have hf' : Integrable f (μT.prod νK') := by
    change Integrable f ((μ.restrict T).prod (ν.restrict K'))
    rw [Measure.prod_restrict]
    exact hf
  have hfLift : Integrable (fun p : (A × X) × X => f p.1) ((μT.prod νK').prod νK) :=
    hf'.comp_fst νK
  let hAssoc₁ := measurePreserving_prodAssoc μT νK νK'
  let hSwap := (MeasurePreserving.id μT).prod
    (Measure.measurePreserving_swap (μ := νK) (ν := νK'))
  let hAssoc₂ := measurePreserving_prodAssoc μT νK' νK
  let eSwap : A × (X × X) ≃ᵐ A × (X × X) :=
    (MeasurableEquiv.refl A).prodCongr MeasurableEquiv.prodComm
  let ePerm : ((A × X) × X) ≃ᵐ ((A × X) × X) :=
    (MeasurableEquiv.prodAssoc.trans eSwap).trans MeasurableEquiv.prodAssoc.symm
  let hPerm : MeasurePreserving ePerm
      (((μT.prod νK).prod νK')) ((μT.prod νK').prod νK) := by
    exact hAssoc₂.symm.comp (hSwap.comp hAssoc₁)
  have hfRect : Integrable
      (fun p : (A × X) × X => f (p.1.1, p.2)) (((μT.prod νK).prod νK')) := by
    exact (hPerm.integrable_comp_emb
      (MeasurableEquiv.measurableEmbedding _)).mpr hfLift
  have hk' : Measurable (fun p : (A × X) × X => k (p.1.2, p.2)) := by
    exact hk.comp (measurable_fst.snd.prodMk measurable_snd)
  exact hfRect.bdd_smul M hk'.aestronglyMeasurable (ae_of_all _ fun p => hM _)

end GKEK.Internal.Cauchy
