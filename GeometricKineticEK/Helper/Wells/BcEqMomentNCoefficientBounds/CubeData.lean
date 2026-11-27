/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Pos
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Moment coefficient cube data

Finite volume and a finite radius bound for the momentum cube in the explicit momentum coefficient
bounds for the Bogovskii moment estimate. -/

@[expose] public noncomputable section

open MeasureTheory Set Topology

namespace GKEK.Internal.Wells

private theorem bcMomentCubeClosureCompact {d : ℕ} (c : GKEK.Pos d) (r : ℝ) :
    IsCompact (closure {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r}) := by
  let ePos : GKEK.Pos d ≃ₜ (Fin d → ℝ) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  let K : Set (Fin d → ℝ) :=
    {q | ∀ i : Fin d, q i ∈ Set.Icc (c i - r) (c i + r)}
  have hK : IsCompact K := by
    simpa [K, Set.mem_Icc] using
      (isCompact_pi_infinite fun i : Fin d =>
        (isCompact_Icc : IsCompact (Set.Icc (c i - r) (c i + r))))
  have hKpos : IsCompact (ePos ⁻¹' K) := ePos.isCompact_preimage.mpr hK
  have hcube : {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r} ⊆ ePos ⁻¹' K := by
    intro q hq
    change ∀ i : Fin d, (ePos q) i ∈ Set.Icc (c i - r) (c i + r)
    intro i
    have hi := abs_lt.mp (hq i)
    simpa [ePos] using
      (show c i - r ≤ q i ∧ q i ≤ c i + r by constructor <;> linarith)
  have hclosure :
      closure {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r} ⊆ ePos ⁻¹' K :=
    closure_minimal hcube hKpos.isClosed
  exact hKpos.of_isClosed_subset isClosed_closure hclosure

/-- The momentum cube is open, has compact closure and finite restricted volume, and its nonnegative
norm supremum bounds every point (a step in the proof of the explicit momentum coefficient bounds
for the Bogovskii moment estimate). -/
theorem bc_moment_cube_data {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ) (hℓ : 0 < ℓ) :
    let Q : Set (GKEK.Pos d) := {p | ∀ i : Fin d, |p i - c i| < ℓ / 2}
    let P := sSup (Set.image (fun p : GKEK.Pos d => ‖p‖) Q)
    IsOpen Q ∧ IsCompact (closure Q) ∧ IsFiniteMeasure (volume.restrict Q) ∧
      0 ≤ P ∧ ∀ p ∈ Q, ‖p‖ ≤ P := by
  dsimp only
  let Q : Set (GKEK.Pos d) := {p | ∀ i : Fin d, |p i - c i| < ℓ / 2}
  let P : ℝ := sSup (Set.image (fun p : GKEK.Pos d => ‖p‖) Q)
  have hQopen : IsOpen Q := by
    have hcoord (i : Fin d) : Continuous (fun p : GKEK.Pos d => p i) := by
      change Continuous (fun p : PiLp 2 (fun _ : Fin d => ℝ) => p.ofLp i)
      exact PiLp.continuous_apply 2 _ i
    have hstrip (i : Fin d) : IsOpen {p : GKEK.Pos d | |p i - c i| < ℓ / 2} :=
      isOpen_lt (continuous_abs.comp ((hcoord i).sub continuous_const)) continuous_const
    have hset : Q = ⋂ i : Fin d, {p : GKEK.Pos d | |p i - c i| < ℓ / 2} := by
      ext p
      simp [Q]
    rw [hset]
    exact isOpen_iInter_of_finite hstrip
  have hQcompact : IsCompact (closure Q) := by
    exact bcMomentCubeClosureCompact c (ℓ / 2)
  have hQfinite : IsFiniteMeasure (volume.restrict Q) := by
    apply isFiniteMeasure_restrict.mpr
    apply ne_of_lt
    refine lt_of_le_of_lt (measure_mono subset_closure) ?_
    exact hQcompact.measure_lt_top
  have hcQ : c ∈ Q := by
    change ∀ i : Fin d, |c i - c i| < ℓ / 2
    intro i
    simpa using (half_pos hℓ)
  have hcompactNorm : IsCompact ((fun p : GKEK.Pos d => ‖p‖) '' closure Q) :=
    IsCompact.image hQcompact continuous_norm
  have himageSubset :
      (fun p : GKEK.Pos d => ‖p‖) '' Q ⊆
        (fun p : GKEK.Pos d => ‖p‖) '' closure Q := by
    rintro x ⟨p, hp, rfl⟩
    exact ⟨p, subset_closure hp, rfl⟩
  have hPbounded : BddAbove ((fun p : GKEK.Pos d => ‖p‖) '' Q) :=
    hcompactNorm.bddAbove.mono himageSubset
  have hcImage : ‖c‖ ∈ (fun p : GKEK.Pos d => ‖p‖) '' Q := ⟨c, hcQ, rfl⟩
  have hPcenter : ‖c‖ ≤ P := le_csSup hPbounded hcImage
  refine ⟨hQopen, hQcompact, hQfinite, le_trans (norm_nonneg c) hPcenter, ?_⟩
  intro p hp
  exact le_csSup hPbounded ⟨p, hp, rfl⟩

end GKEK.Internal.Wells
