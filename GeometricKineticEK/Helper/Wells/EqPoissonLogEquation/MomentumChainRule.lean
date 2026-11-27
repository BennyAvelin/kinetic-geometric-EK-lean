/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Std.StdSobolevChainRule
public import GeometricKineticEK.Helper.Wells.EqPoissonLogEquation.ProductWeakGradient

/-! # Composition rule for weak momentum gradients -/

@[expose] public noncomputable section

open MeasureTheory Set Topology
open Filter
open scoped ContDiff ENNReal

set_option linter.style.haveILetI false

namespace GKEK.Internal.Wells

private def poissonMomentumChainProductEquiv {d : ℕ} :
    (GKEK.Pos d × GKEK.Pos d) ≃L[ℝ] GKEK.Phase d :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm

private def poissonMomentumChainProductHomeomorph {d : ℕ} :
    GKEK.Pos d × GKEK.Pos d ≃ₜ GKEK.Phase d :=
  (poissonMomentumChainProductEquiv (d := d)).toHomeomorph

private theorem poissonMomentumChainProductMeasurePreserving (d : ℕ) :
    MeasurePreserving (poissonMomentumChainProductEquiv (d := d)) volume volume := by
  exact WithLp.volume_preserving_toLp (GKEK.Pos d) (GKEK.Pos d)

private theorem poissonMomentumChainProductMemLpOnCompact {d : ℕ} {β : Type*}
    [NormedAddCommGroup β] [NormedSpace ℝ β] [MeasurableSpace β] [BorelSpace β]
    (D : Set (GKEK.Phase d)) (f : GKEK.Phase d → β)
    (hf : GKEK.LocallyMemLpOn volume D f)
    (K : Set (GKEK.Pos d × GKEK.Pos d)) (hK : IsCompact K)
    (hKD : K ⊆ (poissonMomentumChainProductEquiv (d := d)) ⁻¹' D) :
    MemLp (fun z => f (poissonMomentumChainProductEquiv z)) 2 (volume.restrict K) := by
  let e := poissonMomentumChainProductEquiv (d := d)
  let E := e '' K
  have hEcompact : IsCompact E := hK.image e.continuous
  have hED : E ⊆ D := by
    rintro x ⟨z, hz, rfl⟩
    exact hKD hz
  have hLp : MemLp f 2 (volume.restrict E) := hf E hEcompact hED
  have hmp : MeasurePreserving e (volume.restrict K) (volume.restrict E) := by
    simpa [E] using (poissonMomentumChainProductMeasurePreserving d).restrict_image_emb
      e.toHomeomorph.measurableEmbedding K
  exact hLp.comp_measurePreserving hmp

/-- **A step in the proof of equation (eq:poisson-log-equation)**: composition by a `C¹` scalar
function with bounded derivative carries a weak momentum gradient to the scalar chain-rule gradient.
-/
theorem poisson_momentum_gradient_comp {d : ℕ}
    (D : Set (GKEK.Phase d)) (u : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientOn D u G)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 1 β)
    (hβb : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, |deriv β r| ≤ C) :
    GKEK.HasWeakMomentumGradientOn D (fun x => β (u x))
      (fun x => deriv β (u x) • G x) := by
  let e := poissonMomentumChainProductEquiv (d := d)
  let eH := poissonMomentumChainProductHomeomorph (d := d)
  let Ω : TopologicalSpace.Opens (GKEK.Pos d × GKEK.Pos d) :=
    ⟨e ⁻¹' D, hG.1.preimage e.continuous⟩
  have huProd : ∀ K : Set (GKEK.Pos d × GKEK.Pos d), IsCompact K →
      K ⊆ (Ω : Set (GKEK.Pos d × GKEK.Pos d)) →
      MemLp (fun z => u (e z)) 2 (volume.restrict K) := by
    intro K hK hKΩ
    exact poissonMomentumChainProductMemLpOnCompact D u hG.2.2.1 K hK hKΩ
  have hGProd : GKEK.LocallyMemLpOn volume (e ⁻¹' D) (fun z => G (e z)) := by
    intro K hK hKΩ
    exact poissonMomentumChainProductMemLpOnCompact D G hG.2.2.2.1 K hK hKΩ
  let c : GKEK.Pos d ≃L[ℝ] (Fin d → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  have hGcoord : ∀ K : Set (GKEK.Pos d × GKEK.Pos d), IsCompact K →
      K ⊆ (Ω : Set (GKEK.Pos d × GKEK.Pos d)) →
      MemLp (fun z => fun j : Fin d => G (e z) j) 2 (volume.restrict K) := by
    intro K hK hKΩ
    have hcomp := (hGProd K hK hKΩ).continuousLinearMap_comp c.toContinuousLinearMap
    have heq : (fun z => c (G (e z))) = fun z => fun j : Fin d => G (e z) j := by
      funext z j
      simp [c]
    exact (MeasureTheory.memLp_congr_ae
      (Eventually.of_forall fun z => congrFun heq z)).mp hcomp
  have hweakProd : ∀ i : Fin d,
      TauCeti.HasWeakLineDerivOn volume Ω (fun z => u (e z))
        (fun z => G (e z) i) (0, EuclideanSpace.single i 1) :=
    (poisson_momentum_gradient_prod_iff D hG.1 u G hG.2.2.1 hG.2.2.2.1).mp
      hG.2.2.2.2
  have hstd := GKEK.Internal.Std.sobolevChainRule Ω (fun z => u (e z))
    (fun z j => G (e z) j) huProd hGcoord hweakProd
  have hstdβ := hstd.1 β hβ hβb
  have hcompLocal : GKEK.LocallyMemLpOn volume D (fun x => β (u x)) := by
    intro K hK hKD
    let K' : Set (GKEK.Pos d × GKEK.Pos d) := e.symm '' K
    have hK' : IsCompact K' := hK.image e.symm.continuous
    have hK'Ω : K' ⊆ (Ω : Set (GKEK.Pos d × GKEK.Pos d)) := by
      rintro z ⟨x, hx, rfl⟩
      exact hKD hx
    have hLp' := (hstdβ.1 K' hK' hK'Ω).1
    have hMPsymm : MeasurePreserving e.symm volume volume :=
      MeasureTheory.MeasurePreserving.symm eH.toMeasurableEquiv
        (poissonMomentumChainProductMeasurePreserving d)
    have hMap : Measure.map e.symm (volume.restrict K) = volume.restrict K' := by
      have hpre : e.symm ⁻¹' K' = K := by
        ext x
        simp [K']
      rw [← hpre]
      exact (hMPsymm.restrict_preimage hK'.measurableSet).map_eq
    have hLpMap : MemLp (fun z => β (u (e z))) 2
        (Measure.map e.symm (volume.restrict K)) := by
      rw [hMap]
      exact hLp'
    have hcomp := hLpMap.comp_of_map e.symm.continuous.measurable.aemeasurable
    have heq : (fun x => (fun z => β (u (e z))) (e.symm x)) =
        fun x => β (u x) := by
      funext x
      simp
    exact (MeasureTheory.memLp_congr_ae
      (Eventually.of_forall fun x => congrFun heq x)).mp hcomp
  obtain ⟨C, hC, hCb⟩ := hβb
  have huLocInt : LocallyIntegrableOn u D volume := by
    rw [locallyIntegrableOn_iff hG.1.isLocallyClosed]
    intro K hKD hK
    have hLp := hG.2.2.1 K hK hKD
    have hKfinite : volume K < (∞ : ℝ≥0∞) := hK.measure_lt_top
    letI instWellsPoissonMomentumChainFiniteCompactRestrict :
        IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hKfinite⟩
    exact hLp.integrable (by norm_num)
  have huAEMeasurable : AEStronglyMeasurable u (volume.restrict D) :=
    huLocInt.aestronglyMeasurable
  have hcoefMeasurable : AEStronglyMeasurable (fun x => deriv β (u x))
      (volume.restrict D) :=
    (hβ.continuous_deriv le_rfl).comp_aestronglyMeasurable huAEMeasurable
  have hgradMeasurable : AEStronglyMeasurable
      (fun x => deriv β (u x) • G x) (volume.restrict D) :=
    hcoefMeasurable.smul hG.2.1
  have hgradLocal : GKEK.LocallyMemLpOn volume D (fun x => deriv β (u x) • G x) := by
    intro K hK hKD
    have hLpG := hG.2.2.2.1 K hK hKD
    have hcoefK : AEStronglyMeasurable (fun x => deriv β (u x)) (volume.restrict K) :=
      (hβ.continuous_deriv le_rfl).comp_aestronglyMeasurable
        (hG.2.2.1 K hK hKD).aestronglyMeasurable
    have hmeas : AEStronglyMeasurable
        (fun x => deriv β (u x) • G x) (volume.restrict K) :=
      hcoefK.smul hLpG.aestronglyMeasurable
    refine hLpG.of_le_mul (c := C) hmeas ?_
    filter_upwards with x
    calc
      ‖deriv β (u x) • G x‖ = |deriv β (u x)| * ‖G x‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      _ ≤ C * ‖G x‖ := mul_le_mul_of_nonneg_right (hCb (u x)) (norm_nonneg _)
  have hweakComp : ∀ i : Fin d,
      TauCeti.HasWeakLineDerivOn volume Ω (fun z => β (u (e z)))
        (fun z => (deriv β (u (e z)) • G (e z)) i)
        (0, EuclideanSpace.single i 1) := by
    intro i
    simpa [Pi.smul_apply, smul_eq_mul] using hstdβ.2 i
  have hphaseComp :=
    (poisson_momentum_gradient_prod_iff D hG.1 (fun x => β (u x))
      (fun x => deriv β (u x) • G x) hcompLocal hgradLocal).mpr hweakComp
  exact ⟨hG.1, hgradMeasurable, hcompLocal, hgradLocal, hphaseComp⟩

end GKEK.Internal.Wells

end
