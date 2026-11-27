/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticDivergenceFiniteWeight
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionPositivePartEnergy.GibbsLeVolume

/-!
# Weighted bounds for the positive-part energy argument
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Cauchy

set_option linter.style.haveILetI false

/-- The positive part energy step in the proof of Lemma (ca:lem:pde-kinetic-evolution), used in the
positive-part energy proof: finite Gibbs mass and the Lebesgue essential bounds of the state,
source, and phase coefficient transfer to the Gibbs-weighted spacetime measure. -/
theorem positivePartEnergyWeightedBounds {d : ℕ} (hd : 1 ≤ d)
    (U : Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q) (hConf : QuadraticallyConfined U)
    (w g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (hw : EssentiallyBoundedOn volume (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) w)
    (hg : EssentiallyBoundedOn volume (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) g)
    (hκ : EssentiallyBoundedOn volume Set.univ κ) :
    let ν := (volume.restrict (Ioo 0 T)).prod (gibbs U ε)
    IsFiniteMeasure (gibbs U ε) ∧ MemLp w ⊤ ν ∧ MemLp g ⊤ ν ∧
      MemLp (fun z => κ z.2) ⊤ ν := by
  let time : Measure ℝ := volume.restrict (Ioo 0 T)
  let ν₀ : Measure (ℝ × Phase d) := time.prod volume
  let ν : Measure (ℝ × Phase d) := time.prod (gibbs U ε)
  have hweight := kineticDivergenceFiniteWeight hd U ε hε hLip hU0 hConf
  have hGibbsFinite : IsFiniteMeasure (gibbs U ε) := by
    refine ⟨?_⟩
    simpa [GKEK.gibbsTotalMass] using hweight.1
  letI instWeightedBoundsGibbsFinite : IsFiniteMeasure (gibbs U ε) := hGibbsFinite
  letI instWeightedBoundsTimeFinite : IsFiniteMeasure time := by
    refine ⟨?_⟩
    dsimp [time]
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top
  have hν₀eq : ν₀ = volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) := by
    dsimp [ν₀, time]
    rw [Measure.restrict_prod_eq_prod_univ, Measure.volume_eq_prod]
  have hGibbsLe : gibbs U ε ≤ (volume : Measure (Phase d)) :=
    positivePartEnergyGibbsLeVolume U ε hε hLip hU0
  have hνle : ν ≤ ν₀ := by
    dsimp [ν, ν₀]
    exact Measure.prod_mono le_rfl hGibbsLe
  have hν₀leClosed : ν₀ ≤ volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) := by
    rw [hν₀eq]
    exact Measure.restrict_mono_set volume
      (Set.prod_mono Ioo_subset_Icc_self (Subset.rfl))
  have hw₀ : MemLp w ⊤ ν₀ := by
    have hw' : MemLp w ⊤
        (volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))) := by
      simpa only [EssentiallyBoundedOn] using hw
    exact MemLp.mono_measure hν₀leClosed hw'
  have hg₀ : MemLp g ⊤ ν₀ := by
    simpa only [EssentiallyBoundedOn, hν₀eq] using hg
  have hκvol : MemLp κ ⊤ (volume : Measure (Phase d)) := by
    simpa only [EssentiallyBoundedOn, Measure.restrict_univ] using hκ
  have hκ₀ : MemLp (fun z : ℝ × Phase d => κ z.2) ⊤ ν₀ := by
    dsimp [ν₀]
    exact MemLp.comp_snd hκvol time
  refine ⟨hGibbsFinite, ?_, ?_, ?_⟩
  · exact MemLp.mono_measure hνle hw₀
  · exact MemLp.mono_measure hνle hg₀
  · exact MemLp.mono_measure hνle hκ₀

end GKEK.Internal.Cauchy

end
