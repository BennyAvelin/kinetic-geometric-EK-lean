/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrKNorms
public import GeometricKineticEK.Helper.Regularity.KrLemKernelDifferentialIdentities

/-! # Full kernel lemma -/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace GKEK.Internal.Regularity

/-- The full positive-time kernel lemma, including its equations and derivative norms (the
Kolmogorov kernel identities and norms). -/
theorem fullKernelLemma {d : ℕ} :
    (∀ t : ℝ, 0 < t →
      let G : ℝ × GKEK.Phase d → ℝ := fun z => retardedKernel z.1 z.2
      let Gt : GKEK.Phase d → ℝ := fun x => G (t, x)
      (∀ x, 0 < Gt x) ∧
      ContDiff ℝ ∞ Gt ∧
      (∀ n : ℕ, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        ∀ x, ‖iteratedFDeriv ℝ n Gt x‖ ≤ C * Real.exp (-c * ‖x‖ ^ 2)) ∧
      (∀ x v : GKEK.Pos d,
        kineticTransport G (t, GKEK.Phase.mk x v) -
            GKEK.lapP G (t, GKEK.Phase.mk x v) = 0 ∧
        GKEK.dT G (t, GKEK.Phase.mk x v) -
            ∑ i : Fin d,
              fderiv ℝ
                (fun y : ℝ × GKEK.Phase d =>
                  fderiv ℝ G y
                    (0, GKEK.Phase.mk (t • EuclideanSpace.single i 1)
                      (EuclideanSpace.single i 1)))
                (t, GKEK.Phase.mk x v)
                (0, GKEK.Phase.mk (t • EuclideanSpace.single i 1)
                  (EuclideanSpace.single i 1)) = 0) ∧
      ∫ x : GKEK.Phase d, Gt x ∂volume = 1) ∧
    ∀ n : ℕ, ∀ ix : Fin n → Fin d, ∀ isX : Fin n → Bool, ∀ q : ℝ, 1 ≤ q →
      ∃ c : ℝ, 0 ≤ c ∧ ∀ t : ℝ, 0 < t →
        let Gt : GKEK.Phase d → ℝ := fun x => retardedKernel t x
        let dxCount : ℝ :=
          (Finset.univ.filter (fun i : Fin n => isX i = true)).card
        let dvCount : ℝ := (n : ℝ) - dxCount
        let D : GKEK.Phase d → ℝ := fun y =>
          iteratedFDeriv ℝ n Gt y
            (fun i => if isX i then
              GKEK.Phase.mk (EuclideanSpace.single (ix i) 1) 0
              else GKEK.Phase.mk 0 (EuclideanSpace.single (ix i) 1))
        (eLpNorm (fun y : GKEK.Phase d => |D y|) (ENNReal.ofReal q) volume < ⊤) ∧
        (eLpNorm (fun y : GKEK.Phase d => |D y|) (ENNReal.ofReal q) volume).toReal =
          c * Real.rpow t
            (-(3 / 2 * dxCount + 1 / 2 * dvCount +
              2 * (d : ℝ) * (1 - 1 / q))) := by
  constructor
  · intro t ht
    let G : ℝ × GKEK.Phase d → ℝ := fun z => retardedKernel z.1 z.2
    let Gt : GKEK.Phase d → ℝ := fun x => G (t, x)
    have hpos :
        (∀ x : GKEK.Phase d, 0 < Gt x) ∧
        ContDiff ℝ ∞ Gt ∧
        (∀ n : ℕ, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
          ∀ x : GKEK.Phase d,
            ‖iteratedFDeriv ℝ n Gt x‖ ≤ C * Real.exp (-c * ‖x‖ ^ 2)) ∧
        ∫ x : GKEK.Phase d, Gt x ∂volume = 1 := by
      simpa [G, Gt] using (kernelPos (d := d) (t := t) ht)
    rcases hpos with ⟨hpositive, hsmooth, hdecay, hmass⟩
    refine ⟨hpositive, hsmooth, hdecay, ?_, hmass⟩
    intro x v
    have hid := kernelDifferentialIdentities (d := d) t ht x v
    simpa [G] using hid.2
  · intro n ix isX q hq
    exact kernelDerivativeNormScaling (d := d) n ix isX q hq

end GKEK.Internal.Regularity

end
