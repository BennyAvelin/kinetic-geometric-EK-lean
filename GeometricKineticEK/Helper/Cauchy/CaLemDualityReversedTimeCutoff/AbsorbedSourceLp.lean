/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison

/-! # L² control of the absorbed source in the reversed-time cutoff argument -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

set_option linter.style.haveILetI false

namespace GKEK.Internal.Cauchy

private theorem dualityCutoffAbsorbedSourceLp_aebound
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ)
    (hf : MemLp f (⊤ : ℝ≥0∞) μ) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ (eLpNorm f (⊤ : ℝ≥0∞) μ).toReal := by
  have htop : eLpNorm f (⊤ : ℝ≥0∞) μ = eLpNormEssSup f μ :=
    eLpNorm_exponent_top hf.aestronglyMeasurable
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  have hx' := ENNReal.toReal_mono
    (ne_of_lt (by rw [← htop]; exact hf.eLpNorm_lt_top)) hx
  rw [← htop] at hx'
  simpa using hx'

/-- The reversed time cutoff step in the proof of Lemma (ca:lem:duality): the source after
absorption belongs to strip Gibbs `L²`. -/
theorem dualityCutoffAbsorbedSourceLp {d : ℕ} (U : Pos d → ℝ) (ε T : ℝ)
    (hε : 0 < ε) (hLip : LocallyLipschitz U) (hConf : QuadraticallyConfined U)
    (u : ℝ × Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (hu : MemLp u 2 ((volume.restrict (Ioo 0 T)).prod (gibbs U ε)))
    (hg : EssentiallyBoundedOn volume (Ioo 0 T ×ˢ (univ : Set (Phase d))) g)
    (hκ : MemLp κ ∞ volume) :
    MemLp (fun z => g z - κ z.2 * u z) 2
      ((volume.restrict (Ioo 0 T)).prod (gibbs U ε)) := by
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  let μ : Measure (ℝ × Phase d) := μt.prod (gibbs U ε)
  let D : Set (ℝ × Phase d) := Ioo 0 T ×ˢ (univ : Set (Phase d))
  letI instCauchyDualityCutoffAbsorbedSourceLpTimeFinite : IsFiniteMeasure μt := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top
  letI instCauchyDualityCutoffAbsorbedSourceLpGibbsFinite :
      IsFiniteMeasure (gibbs U ε) :=
    pdeKineticEvolutionComparisonGibbsFinite U ε hε hLip hConf
  letI instCauchyDualityCutoffAbsorbedSourceLpStripFinite : IsFiniteMeasure μ := by
    dsimp [μ]
    infer_instance
  -- Identify the strip restriction with the Lebesgue product measure.
  have hDprod : volume.restrict D = μt.prod (volume : Measure (Phase d)) := by
    rw [Measure.volume_eq_prod ℝ (Phase d)]
    simpa [D, μt] using
      (Measure.restrict_prod_eq_prod_univ
        (μ := volume) (ν := volume) (Ioo 0 T)).symm
  change MemLp g (⊤ : ℝ≥0∞) (volume.restrict D) at hg
  have hgLeb : MemLp g (⊤ : ℝ≥0∞) (μt.prod (volume : Measure (Phase d))) := by
    rw [← hDprod]
    exact hg
  -- Transfer the spatial Gibbs density and product source measure.
  have hGibbsAC : gibbs U ε ≪ (volume : Measure (Phase d)) := by
    rw [gibbs]
    exact withDensity_absolutelyContinuous (volume : Measure (Phase d)) _
  have hStripAC : μ ≪ μt.prod (volume : Measure (Phase d)) := by
    dsimp [μ]
    exact Measure.AbsolutelyContinuous.prod
      (Measure.absolutelyContinuous_refl μt) hGibbsAC
  have hgBoundLeb := dualityCutoffAbsorbedSourceLp_aebound
    (μt.prod (volume : Measure (Phase d))) g hgLeb
  have hgBound : ∀ᵐ z ∂μ,
      ‖g z‖ ≤ (eLpNorm g (⊤ : ℝ≥0∞)
        (μt.prod (volume : Measure (Phase d)))).toReal :=
    hStripAC.ae_le hgBoundLeb
  have hgStrong : AEStronglyMeasurable g μ := hgLeb.aestronglyMeasurable.mono_ac hStripAC
  have hgTop : MemLp g (⊤ : ℝ≥0∞) μ :=
    memLp_top_of_bound hgStrong _ hgBound
  have hgTwo : MemLp g (2 : ℝ≥0∞) μ := hgTop.mono_exponent (by norm_num)
  -- Pull the bounded coefficient back through the product second projection.
  change MemLp κ (⊤ : ℝ≥0∞) volume at hκ
  have hsnd : QuasiMeasurePreserving (Prod.snd : ℝ × Phase d → Phase d)
      μ (gibbs U ε) := by
    dsimp [μ, μt]
    exact Measure.quasiMeasurePreserving_snd
  have hκBound := dualityCutoffAbsorbedSourceLp_aebound volume κ hκ
  have hκBoundGibbs : ∀ᵐ x ∂gibbs U ε,
      ‖κ x‖ ≤ (eLpNorm κ (⊤ : ℝ≥0∞) volume).toReal :=
    hGibbsAC.ae_le hκBound
  have hκBoundStrip : ∀ᵐ z ∂μ,
      ‖κ z.2‖ ≤ (eLpNorm κ (⊤ : ℝ≥0∞) volume).toReal := by
    exact hsnd.ae (p := fun x : Phase d =>
      ‖κ x‖ ≤ (eLpNorm κ (⊤ : ℝ≥0∞) volume).toReal) hκBoundGibbs
  have hκStrongGibbs : AEStronglyMeasurable κ (gibbs U ε) :=
    hκ.aestronglyMeasurable.mono_ac hGibbsAC
  have hκStrong : AEStronglyMeasurable (fun z : ℝ × Phase d => κ z.2) μ :=
    hκStrongGibbs.comp_quasiMeasurePreserving hsnd
  have hκStrip : MemLp (fun z : ℝ × Phase d => κ z.2) (⊤ : ℝ≥0∞) μ :=
    memLp_top_of_bound hκStrong _ hκBoundStrip
  have hκu : MemLp (fun z : ℝ × Phase d => κ z.2 * u z) (2 : ℝ≥0∞) μ :=
    hκStrip.mul hu
  change MemLp (fun z : ℝ × Phase d => g z - κ z.2 * u z) (2 : ℝ≥0∞) μ
  exact hgTwo.sub hκu

end GKEK.Internal.Cauchy
