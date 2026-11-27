/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs

/-!
# Entrance value of the longitudinal barrier

Equation (sh:eq:long-start). -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Interval

namespace GKEK.Internal.Cusp

/-- Proves equation (sh:eq:long-start): at the entrance, the prescribed initial energy makes the
longitudinal square vanish. -/
theorem cuspLongitudinalEntranceBound {d : ℕ} {a₀ : ℝ}
    (f : ℝ → ℝ) (_hfconvex : ConvexOn ℝ Set.univ f)
    (_hfnonneg : ∀ t, 0 ≤ f t) (hfzero : f 0 = 0)
    (_hsharp : Filter.Tendsto (fun t : ℝ => f t / t ^ 2)
      (nhdsWithin 0 (Ioi 0)) atTop)
    (P C : ℝ) (_hP : 0 < P) (_hC : 0 < C)
    (G : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (Y₀ : Set (EuclideanSpace ℝ (Fin (d - 1))))
    (Rtilde : ℝ → EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (force : CuspGeneralForceSide a₀ 1 Y₀ f G Rtilde)
    (ε δ θ K _γ : ℝ) (hε : 0 < ε) (_hδ : 0 < δ)
    (_hδa : δ < force.controls.a₁) (_hθ : 0 < θ)
    (_hK : 1 ≤ K) (_hγ : 0 < _γ) (Ebar : ℝ → ℝ)
    (hE0 : Ebar 0 = ε * P ^ 2 / 2) :
    cuspLongitudinalBarrier f force.controls.F force.controls.k C
        force.controls.C_R force.controls.b ε θ K δ Ebar 0
        (Real.sqrt ε * P) =
      ∫ t in (0 : ℝ)..δ,
        (C * ε / (θ ^ 2 * (ε + f t) ^ (3 / 2 : ℝ)) +
          C * (force.controls.F t + force.controls.C_R * K ^ force.controls.b *
            (ε ^ force.controls.b + force.controls.k t ^ force.controls.b)) /
            (θ * (ε + f t))) ∂volume := by
  have hstart : (Real.sqrt ε * P) ^ 2 / 2 - f 0 = Ebar 0 := by
    rw [hfzero, hE0, mul_pow, Real.sq_sqrt hε.le]
    ring
  unfold cuspLongitudinalBarrier
  simp [hstart]

end GKEK.Internal.Cusp

end
