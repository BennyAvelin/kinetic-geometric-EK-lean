/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

/-! # Lebesgue bounds on the open time strip -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Cauchy

set_option linter.style.haveILetI false in
/-- A step in the proof of equation (ca:eq:kinetic-local-chain-rule): transfer the finite-strip
Lebesgue `L∞` bounds to the open strip and any dominated phase-space measure. -/
theorem kineticLocalChainRuleStripTop {d : ℕ} (ν : Measure (Phase d)) [SFinite ν]
    (hν : ν ≤ volume) (T : ℝ) (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ)
    (κ : Phase d → ℝ) (u : ℝ → Phase d → ℝ)
    (hf : GKEK.EssentiallyBoundedOn volume Set.univ f)
    (hg : GKEK.EssentiallyBoundedOn volume
      (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) g)
    (hκ : GKEK.EssentiallyBoundedOn volume Set.univ κ)
    (hbounded : GKEK.EssentiallyBoundedOn volume
      (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) (Function.uncurry u)) :
    let μ := (volume.restrict (Ioo 0 T)).prod ν
    MemLp f ⊤ ν ∧ MemLp (Function.uncurry u) ⊤ μ ∧ MemLp g ⊤ μ ∧
      MemLp (fun z : ℝ × Phase d => κ z.2) ⊤ μ := by
  let μT : Measure ℝ := volume.restrict (Ioo 0 T)
  let μ : Measure (ℝ × Phase d) := μT.prod ν
  have hLebStrip : μT.prod volume =
      volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) := by
    dsimp [μT]
    simpa only [Measure.volume_eq_prod] using
      (Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := volume) (s := Ioo 0 T))
  have hμLeb : μ ≤ μT.prod volume := by
    dsimp [μ]
    exact Measure.prod_mono le_rfl hν
  have hfν : MemLp f ⊤ ν := by
    have hfvol : MemLp f ⊤ volume := by
      simpa [GKEK.EssentiallyBoundedOn] using hf
    exact hfvol.mono_measure hν
  have hgLeb : MemLp g ⊤ (μT.prod volume) := by
    rw [hLebStrip]
    simpa [GKEK.EssentiallyBoundedOn] using hg
  have hgμ : MemLp g ⊤ μ := hgLeb.mono_measure hμLeb
  have hstripSub : Ioo 0 T ×ˢ (Set.univ : Set (Phase d)) ⊆
      Icc 0 T ×ˢ (Set.univ : Set (Phase d)) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact ⟨⟨le_of_lt ht.1, le_of_lt ht.2⟩, hx⟩
  have huClosed : MemLp (Function.uncurry u) ⊤
      (volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))) := by
    simpa [GKEK.EssentiallyBoundedOn] using hbounded
  have huLeb : MemLp (Function.uncurry u) ⊤ (μT.prod volume) := by
    rw [hLebStrip]
    exact huClosed.mono_measure (Measure.restrict_mono hstripSub le_rfl)
  have huμ : MemLp (Function.uncurry u) ⊤ μ := huLeb.mono_measure hμLeb
  have hκν : MemLp κ ⊤ ν := by
    have hκvol : MemLp κ ⊤ volume := by
      simpa [GKEK.EssentiallyBoundedOn] using hκ
    exact hκvol.mono_measure hν
  letI instCauchyKineticLocalChainRuleStripTopTimeFinite : IsFiniteMeasure μT := by
    dsimp [μT]
    infer_instance
  have hκμ : MemLp (fun z : ℝ × Phase d => κ z.2) ⊤ μ := by
    simpa [μ] using hκν.comp_snd μT
  change MemLp f ⊤ ν ∧ MemLp (Function.uncurry u) ⊤ μ ∧
    MemLp g ⊤ μ ∧ MemLp (fun z : ℝ × Phase d => κ z.2) ⊤ μ
  exact ⟨hfν, huμ, hgμ, hκμ⟩

end GKEK.Internal.Cauchy
