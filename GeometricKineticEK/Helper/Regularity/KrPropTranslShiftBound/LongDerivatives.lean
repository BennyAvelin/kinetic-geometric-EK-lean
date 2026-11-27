/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrEqK1
public import GeometricKineticEK.Helper.Regularity.KrPropTranslShiftBound.CutoffDerivative
public import GeometricKineticEK.Helper.Regularity.KrPropTranslShiftBound.DerivativeRegularity
public import GeometricKineticEK.Helper.Regularity.KrPropTranslShiftBound.RetardedRegularity

/-! # Integrability of long-cutoff retarded kernel derivatives -/

@[expose] public section

open MeasureTheory
open Set
open scoped ContDiff

namespace GKEK.Internal.Regularity

/-- The shift bound step in the proof of the whole-space translation estimate. -/
theorem retardedKernels_long_positionFDeriv_integrable {d : ℕ}
    (τ ε : ℝ) (hε : 0 < ε) (χ : ℝ → ℝ) (hχ : Measurable χ)
    (hχone : ∀ t, t ≤ 1 → χ t = 1)
    (hχrange : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1) :
    let G : ℝ × GKEK.Phase d → ℝ := fun z => GKEK.Internal.Regularity.retardedKernel z.1 z.2
    let k₁ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
      z.1 • GKEK.gradQ G z + GKEK.gradP G z
    let Gτ : ℝ × GKEK.Phase d → ℝ := fun z =>
      if 0 < z.1 ∧ z.1 ≤ τ then G z else 0
    let k₁τ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
      if 0 < z.1 ∧ z.1 ≤ τ then k₁ z else 0
    let Glong : ℝ × GKEK.Phase d → ℝ := fun z => (1 - χ (z.1 / ε)) * Gτ z
    let k₁long : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
      (1 - χ (z.1 / ε)) • k₁τ z
    let dXG : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] ℝ := fun z =>
      fderiv ℝ (fun q : GKEK.Pos d => Glong (z.1, GKEK.Phase.mk q z.2.p)) z.2.q
    let dXk₁ : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d := fun z =>
      fderiv ℝ (fun q : GKEK.Pos d => k₁long (z.1, GKEK.Phase.mk q z.2.p)) z.2.q
    (Measurable dXG ∧ Integrable dXG volume) ∧
      (Measurable dXk₁ ∧ Integrable dXk₁ volume) := by
  classical
  let G : ℝ × GKEK.Phase d → ℝ := fun z => GKEK.Internal.Regularity.retardedKernel z.1 z.2
  let k₁ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    z.1 • GKEK.gradQ G z + GKEK.gradP G z
  let dXG : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] ℝ := fun z =>
    fderiv ℝ (fun q : GKEK.Pos d => G (z.1, GKEK.Phase.mk q z.2.p)) z.2.q
  let dXk₁ : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d := fun z =>
    fderiv ℝ (fun q : GKEK.Pos d => k₁ (z.1, GKEK.Phase.mk q z.2.p)) z.2.q
  obtain ⟨C, hC, hderiv⟩ := derivativeKernelBounds (d := d)
  obtain ⟨_, _, hderiv₁⟩ := hderiv 1 (by norm_num)
  have hGpow : IntegrableOn (fun t : ℝ => Real.rpow t (-(3 / 2 : ℝ)))
      (Icc ε τ) volume := by
    apply (continuousOn_id.rpow_const ?_).integrableOn_Icc
    intro t ht
    exact Or.inl (ne_of_gt (lt_of_lt_of_le hε ht.1))
  have hk₁pow : IntegrableOn (fun t : ℝ => Real.rpow t (-2 : ℝ))
      (Icc ε τ) volume := by
    apply (continuousOn_id.rpow_const ?_).integrableOn_Icc
    intro t ht
    exact Or.inl (ne_of_gt (lt_of_lt_of_le hε ht.1))
  have hGpowC : IntegrableOn
      (fun t : ℝ => C * Real.rpow t (-(3 / 2 : ℝ))) (Icc ε τ) volume := by
    exact hGpow.const_mul C
  have hk₁powC : IntegrableOn
      (fun t : ℝ => C * Real.rpow t (-2 : ℝ)) (Icc ε τ) volume := by
    exact hk₁pow.const_mul C
  have hGmajorant : IntegrableOn
      (fun t : ℝ => C * Real.rpow t (-(3 / 2 : ℝ))) (Ioc ε τ) volume := by
    apply hGpowC.mono_set
    intro t ht
    exact ⟨le_of_lt ht.1, ht.2⟩
  have hk₁majorant : IntegrableOn
      (fun t : ℝ => C * Real.rpow t (-2 : ℝ)) (Ioc ε τ) volume := by
    apply hk₁powC.mono_set
    intro t ht
    exact ⟨le_of_lt ht.1, ht.2⟩
  have hGcont : ContDiffOn ℝ 1 G {z | 0 < z.1} := by
    exact (retardedKernel_contDiffOn_posTime (d := d)).of_le (by norm_num)
  have hk₁cont : ContDiffOn ℝ 1 k₁ {z | 0 < z.1} := by
    exact derivativeKernel_contDiffOn_posTime (d := d)
  have hGbound : ∀ t ∈ Ioc ε τ,
      eLpNorm (fun x : GKEK.Phase d =>
        fderiv ℝ (fun q : GKEK.Pos d => G (t, GKEK.Phase.mk q x.p)) x.q)
          1 volume ≤ ENNReal.ofReal (C * Real.rpow t (-(3 / 2 : ℝ))) := by
    intro t ht
    have htpos : 0 < t := lt_trans hε ht.1
    rcases hderiv₁ t htpos with ⟨_, _, _, _, hfinite, hreal, _⟩
    have hfinite' : eLpNorm (fun x : GKEK.Phase d =>
        fderiv ℝ (fun q : GKEK.Pos d => G (t, GKEK.Phase.mk q x.p)) x.q)
          1 volume < ⊤ := by
      simpa [G, dXG] using hfinite
    have hreal' : (eLpNorm (fun x : GKEK.Phase d =>
        fderiv ℝ (fun q : GKEK.Pos d => G (t, GKEK.Phase.mk q x.p)) x.q)
          1 volume).toReal ≤ C * Real.rpow t (-(3 / 2 : ℝ)) := by
      simpa [G, dXG] using hreal
    calc
      _ = ENNReal.ofReal (eLpNorm (fun x : GKEK.Phase d =>
          fderiv ℝ (fun q : GKEK.Pos d => G (t, GKEK.Phase.mk q x.p)) x.q)
            1 volume).toReal := by
        symm
        exact ENNReal.ofReal_toReal hfinite'.ne
      _ ≤ ENNReal.ofReal (C * Real.rpow t (-(3 / 2 : ℝ))) :=
        ENNReal.ofReal_le_ofReal hreal'
  have hk₁bound : ∀ t ∈ Ioc ε τ,
      eLpNorm (fun x : GKEK.Phase d =>
        fderiv ℝ (fun q : GKEK.Pos d => k₁ (t, GKEK.Phase.mk q x.p)) x.q)
          1 volume ≤ ENNReal.ofReal (C * Real.rpow t (-2 : ℝ)) := by
    intro t ht
    have htpos : 0 < t := lt_trans hε ht.1
    rcases hderiv₁ t htpos with ⟨_, _, hfinite, hreal, _, _, _⟩
    have hfinite' : eLpNorm (fun x : GKEK.Phase d =>
        fderiv ℝ (fun q : GKEK.Pos d => k₁ (t, GKEK.Phase.mk q x.p)) x.q)
          1 volume < ⊤ := by
      simpa [k₁, dXk₁] using hfinite
    have hreal' : (eLpNorm (fun x : GKEK.Phase d =>
        fderiv ℝ (fun q : GKEK.Pos d => k₁ (t, GKEK.Phase.mk q x.p)) x.q)
          1 volume).toReal ≤ C * Real.rpow t (-2 : ℝ) := by
      simpa [k₁, dXk₁] using hreal
    calc
      _ = ENNReal.ofReal (eLpNorm (fun x : GKEK.Phase d =>
          fderiv ℝ (fun q : GKEK.Pos d => k₁ (t, GKEK.Phase.mk q x.p)) x.q)
            1 volume).toReal := by
        symm
        exact ENNReal.ofReal_toReal hfinite'.ne
      _ ≤ ENNReal.ofReal (C * Real.rpow t (-2 : ℝ)) :=
        ENNReal.ofReal_le_ofReal hreal'
  have hGlong := measurable_integrable_longCutoff_positionFDeriv
    (τ := τ) (ε := ε) hε χ hχ hχone hχrange G hGcont
    (fun t => C * Real.rpow t (-(3 / 2 : ℝ))) hGmajorant hGbound
  have hk₁long := measurable_integrable_longCutoff_positionFDeriv
    (τ := τ) (ε := ε) hε χ hχ hχone hχrange k₁ hk₁cont
    (fun t => C * Real.rpow t (-2 : ℝ)) hk₁majorant hk₁bound
  dsimp only
  constructor
  · simpa [G, dXG, GKEK.Internal.Regularity.retardedKernel] using hGlong
  · simpa [G, k₁, dXk₁, GKEK.Internal.Regularity.retardedKernel] using hk₁long

end GKEK.Internal.Regularity

end
