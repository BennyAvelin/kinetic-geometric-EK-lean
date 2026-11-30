/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.DiffProfiles

/-!
# Gibbs weight bound on the active set
-/

@[expose] public noncomputable section

namespace GKEK.Internal.Examples.Defect

open MeasureTheory Set

/-- The weight bound step in the proof of Lemma (lem:ek-defect-powers). -/
theorem weight_bound {d : ℕ} (U : Pos d → ℝ) (z : Phase d)
    (P : Chart (2 * d - 1) ≃L[ℝ] Phase d) (Hs rs r₀ : ℝ)
    (I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (ω : ℝ → ℝ)
    (hprof : GKEK.DiffProfiles U z P Hs rs I r₀ g G ω)
    (C θ κ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hκ : 1 < κ)
    (hR : let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y =>
      GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
      ∀ᵐ c' ∂(volume.restrict (I.1 ×ˢ I.2)),
        -θ * G c'.2 - C * g c'.1 ^ κ ≤ R c'.1 c'.2) :
    let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y =>
      GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
    ∀ ε δ : ℝ, 0 < ε → 0 < 2 * δ → 2 * δ < 4 * rs →
      ∀ᵐ c' ∂(volume.restrict ({s | g s < 2 * δ} ×ˢ I.2)),
        Real.exp (-(G c'.2 + R c'.1 c'.2) / ε) ≤
          Real.exp (max C 0 * (2 * δ) ^ κ / ε) *
            Real.exp (-(1 - θ) * G c'.2 / ε) := by
  have _hθ0 := hθ0
  have _hθ1 := hθ1
  dsimp only at hR
  have hg_convex : ConvexOn ℝ univ g := hprof.2.1
  have hG_convex : ConvexOn ℝ univ G := hprof.2.2.1
  have hg_nonneg : ∀ s, 0 ≤ g s := hprof.2.2.2.1
  have hI : I = ({s | g s < 4 * rs}, {y | G y < rs}) := by
    dsimp only [GKEK.DiffProfiles] at hprof
    rcases hprof with ⟨_, _, _, _, _, _, _, _, _, htail⟩
    rcases htail with ⟨_, _, _, _, _, _, _, _, htail⟩
    rcases htail with ⟨_, hI⟩
    exact hI
  let K : ℝ := max C 0
  have hKnonneg : 0 ≤ K := le_max_right C 0
  have hKC : C ≤ K := le_max_left C 0
  have hg_cont : Continuous g := by
    have hcont : ContinuousOn g univ := hg_convex.continuousOn isOpen_univ
    simpa only [continuousOn_univ] using hcont
  have hG_cont : Continuous G := by
    have hcont : ContinuousOn G univ := hG_convex.continuousOn isOpen_univ
    simpa only [continuousOn_univ] using hcont
  dsimp only
  intro ε δ hε hδ hδrs
  let A : Set ℝ := {s | g s < 2 * δ}
  have hA_sub : A ⊆ I.1 := by
    intro s hs
    rw [hI]
    change g s < 2 * δ at hs
    exact lt_trans hs hδrs
  have hA_meas : MeasurableSet A := by
    change MeasurableSet (g ⁻¹' Set.Iio (2 * δ))
    exact (hg_cont.isOpen_preimage _ isOpen_Iio).measurableSet
  have hY_meas : MeasurableSet I.2 := by
    rw [hI]
    exact (hG_cont.isOpen_preimage _ isOpen_Iio).measurableSet
  have hE_meas : MeasurableSet (A ×ˢ I.2) := hA_meas.prod hY_meas
  have hsubset : A ×ˢ I.2 ⊆ I.1 ×ˢ I.2 := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    exact ⟨hA_sub hs, hy⟩
  have hmeasure : volume.restrict (A ×ˢ I.2) ≤ volume.restrict (I.1 ×ˢ I.2) :=
    Measure.restrict_mono_set volume hsubset
  have hRactive : ∀ᵐ c' ∂(volume.restrict (A ×ˢ I.2)),
      -θ * G c'.2 - C * g c'.1 ^ κ ≤
        GKEK.ham U (z + P (WithLp.toLp 2 (c'.1, c'.2))) -
          (Hs - g c'.1 + G c'.2) := by
    exact Filter.Eventually.filter_mono (MeasureTheory.ae_mono hmeasure) hR
  filter_upwards [hRactive, ae_restrict_mem hE_meas] with c' hR' hc'
  rcases hc' with ⟨hs, _⟩
  change g c'.1 < 2 * δ at hs
  have hg_lt : g c'.1 < 2 * δ := hs
  have hgpow_nonneg : 0 ≤ g c'.1 ^ κ := Real.rpow_nonneg (hg_nonneg c'.1) κ
  have hgpow_le : g c'.1 ^ κ ≤ (2 * δ) ^ κ :=
    Real.rpow_le_rpow (hg_nonneg c'.1) (le_of_lt hg_lt) (by linarith only [hκ])
  have hcost : C * g c'.1 ^ κ ≤ K * (2 * δ) ^ κ :=
    mul_le_mul hKC hgpow_le hgpow_nonneg hKnonneg
  have hbase : (1 - θ) * G c'.2 - K * (2 * δ) ^ κ ≤
      G c'.2 +
        (GKEK.ham U (z + P (WithLp.toLp 2 (c'.1, c'.2))) -
          (Hs - g c'.1 + G c'.2)) := by
    linarith only [hR', hcost]
  have hnum : -(G c'.2 +
      (GKEK.ham U (z + P (WithLp.toLp 2 (c'.1, c'.2))) -
        (Hs - g c'.1 + G c'.2))) ≤
      K * (2 * δ) ^ κ - (1 - θ) * G c'.2 := by
    linarith only [hbase]
  have hexp :
      -(G c'.2 +
        (GKEK.ham U (z + P (WithLp.toLp 2 (c'.1, c'.2))) -
          (Hs - g c'.1 + G c'.2))) / ε ≤
        K * (2 * δ) ^ κ / ε - (1 - θ) * G c'.2 / ε := by
    calc
      _ ≤ (K * (2 * δ) ^ κ - (1 - θ) * G c'.2) / ε :=
        div_le_div_of_nonneg_right hnum (le_of_lt hε)
      _ = _ := by ring
  calc
    _ ≤ Real.exp (K * (2 * δ) ^ κ / ε - (1 - θ) * G c'.2 / ε) :=
      Real.exp_monotone hexp
    _ = Real.exp (K * (2 * δ) ^ κ / ε) *
          Real.exp (-(1 - θ) * G c'.2 / ε) := by
      rw [show K * (2 * δ) ^ κ / ε - (1 - θ) * G c'.2 / ε =
        K * (2 * δ) ^ κ / ε + (-(1 - θ) * G c'.2 / ε) by ring,
        Real.exp_add]
    _ = Real.exp (max C 0 * (2 * δ) ^ κ / ε) *
          Real.exp (-(1 - θ) * G c'.2 / ε) := by rw [← show K = max C 0 from rfl]

end GKEK.Internal.Examples.Defect

end
