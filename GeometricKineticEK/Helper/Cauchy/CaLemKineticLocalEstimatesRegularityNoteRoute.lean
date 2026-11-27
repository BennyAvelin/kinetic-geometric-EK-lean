/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Regularity.KrSecInterfaceLocalHolder
public import GeometricKineticEK.Helper.Regularity.KrSecInterfaceLocalUpper

/-! # Local kinetic estimates through the regularity-note route -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Cauchy

private theorem kineticLocalEstimatesCylinderBounded {d : ℕ}
    (r : ℝ) (hr : 0 < r) (z₀ : ℝ × Phase d) :
    Bornology.IsBounded (GKEK.kineticCylinder r hr z₀) := by
  rw [Metric.isBounded_iff_subset_closedBall z₀]
  let K : ℝ := r ^ 2 + r ^ 3 + r ^ 2 * ‖z₀.2.p‖ + r + 1
  refine ⟨K, ?_⟩
  intro z hz
  simp only [GKEK.kineticCylinder, Set.mem_ofPred_eq] at hz
  rcases hz with ⟨ht, htop, hq, hp⟩
  have htime : ‖z.1 - z₀.1‖ ≤ r ^ 2 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hqsplit : z.2.q - z₀.2.q =
      (z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p) +
        (z.1 - z₀.1) • z₀.2.p := by
    abel
  have hqdiff : ‖z.2.q - z₀.2.q‖ ≤ r ^ 3 + r ^ 2 * ‖z₀.2.p‖ := by
    rw [hqsplit]
    calc
      ‖(z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p) +
          (z.1 - z₀.1) • z₀.2.p‖ ≤
          ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ +
            ‖(z.1 - z₀.1) • z₀.2.p‖ := norm_add_le _ _
      _ ≤ r ^ 3 + r ^ 2 * ‖z₀.2.p‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add (le_of_lt hq)
          (mul_le_mul_of_nonneg_right htime (norm_nonneg _))
  have hpdiff : ‖z.2.p - z₀.2.p‖ ≤ r := le_of_lt hp
  have hphaseSq : ‖z.2 - z₀.2‖ ^ 2 =
      ‖z.2.q - z₀.2.q‖ ^ 2 + ‖z.2.p - z₀.2.p‖ ^ 2 := by
    simpa [GKEK.Phase.q, GKEK.Phase.p] using
      WithLp.prod_norm_sq_eq_of_L2 (z.2 - z₀.2)
  have hphase : ‖z.2 - z₀.2‖ ≤
      ‖z.2.q - z₀.2.q‖ + ‖z.2.p - z₀.2.p‖ := by
    nlinarith [mul_nonneg (norm_nonneg (z.2.q - z₀.2.q))
      (norm_nonneg (z.2.p - z₀.2.p)), norm_nonneg (z.2 - z₀.2),
      norm_nonneg (z.2.q - z₀.2.q), norm_nonneg (z.2.p - z₀.2.p)]
  have hphaseBound : ‖z.2 - z₀.2‖ ≤ K := by
    dsimp [K]
    linarith [hqdiff, hpdiff, sq_nonneg r, norm_nonneg z₀.2.p]
  have hnorm : ‖z - z₀‖ = max ‖z.1 - z₀.1‖ ‖z.2 - z₀.2‖ := by
    simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
  have hnormBound : ‖z - z₀‖ ≤ K := by
    rw [hnorm]
    apply max_le
    · apply htime.trans
      dsimp [K]
      nlinarith [sq_nonneg r, mul_nonneg (sq_nonneg r) hr.le,
        mul_nonneg (sq_nonneg r) (norm_nonneg z₀.2.p)]
    · exact hphaseBound
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact hnormBound

private theorem kineticLocalEstimatesCylinderFinite {d : ℕ}
    (r : ℝ) (hr : 0 < r) (z₀ : ℝ × Phase d) :
    volume (GKEK.kineticCylinder r hr z₀) < ⊤ := by
  exact (kineticLocalEstimatesCylinderBounded r hr z₀).measure_lt_top

private theorem kineticLocalEstimatesUpperClassH {d : ℕ}
    (r : ℝ) (hr : 0 < r) (z₀ : ℝ × Phase d) (γ ε : ℝ)
    (B : ℝ × Phase d → Pos d) (u : ℝ × Phase d → ℝ)
    (hupper : GKEK.IsKineticCylinderUpperBoundSubsolution r hr z₀ γ ε B u) :
    GKEK.IsKineticCylinderH r hr z₀ u := by
  rcases hupper with ⟨_hnonneg, G, hweak, huBound, hGmem, _hBmem, _htruncate⟩
  rcases hweak with ⟨hGrad, _hInequality⟩
  have huTop : MemLp u ⊤ (volume.restrict (GKEK.kineticCylinder r hr z₀)) := by
    simpa [GKEK.EssentiallyBoundedOn] using huBound
  have hfinite := kineticLocalEstimatesCylinderFinite r hr z₀
  let instCaLemKineticLocalEstimatesFiniteCylinder :
      IsFiniteMeasure (volume.restrict (GKEK.kineticCylinder r hr z₀)) :=
    (isFiniteMeasure_restrict).2 hfinite.ne
  have huTwo : MemLp u (2 : ℝ≥0∞)
      (volume.restrict (GKEK.kineticCylinder r hr z₀)) :=
    huTop.mono_exponent (by norm_num)
  exact ⟨G, huTwo, hGmem, hGrad⟩

/-- The regularity note route step in the proof of Lemma (ca:lem:kinetic-local-estimates): the local
Hölder and upper estimates hold uniformly under common time translations, with constants chosen from
the two regularity interfaces. -/
theorem kineticLocalEstimatesRegularityNoteRoute {d : ℕ} (hd : 1 ≤ d)
    (r₁ r₀ γ ε M : ℝ) (hr₁ : 0 < r₁) (hr₀ : 0 < r₀) (hr : r₁ < r₀)
    (hγε : 0 < γ * ε) (hM : 0 ≤ M) (z₀ : ℝ × Phase d) :
    ∃ α C Cupper : ℝ, 0 < α ∧ 0 < C ∧ 0 < Cupper ∧
      (∀ τ : ℝ, ∀ B : ℝ × Phase d → Pos d, ∀ s u : ℝ × Phase d → ℝ,
        (∀ᵐ z ∂volume.restrict
          (GKEK.kineticCylinder r₀ hr₀ (z₀ + (τ, 0))), ‖B z‖ ≤ M) →
        GKEK.IsKineticCylinderLocalWeakSolution r₀ hr₀ (z₀ + (τ, 0)) γ ε B s u →
        ∃ v : ℝ × Phase d → ℝ,
          ContinuousOn v (GKEK.kineticCylinder r₁ hr₁ (z₀ + (τ, 0))) ∧
          (∀ᵐ z ∂volume.restrict
            (GKEK.kineticCylinder r₁ hr₁ (z₀ + (τ, 0))), v z = u z) ∧
          (∀ z ∈ GKEK.kineticCylinder r₁ hr₁ (z₀ + (τ, 0)),
            |v z| ≤ C *
              (GKEK.Internal.Cauchy.localLpNorm u 2
                (GKEK.kineticCylinder r₀ hr₀ (z₀ + (τ, 0))) +
                GKEK.Internal.Cauchy.localLpNorm s ⊤
                  (GKEK.kineticCylinder r₀ hr₀ (z₀ + (τ, 0)))) ∧
          ∀ z z', z ∈ GKEK.kineticCylinder r₁ hr₁ (z₀ + (τ, 0)) →
            z' ∈ GKEK.kineticCylinder r₁ hr₁ (z₀ + (τ, 0)) →
            |v z - v z'| ≤ C *
              (GKEK.Internal.Cauchy.localLpNorm u 2
                (GKEK.kineticCylinder r₀ hr₀ (z₀ + (τ, 0))) +
                GKEK.Internal.Cauchy.localLpNorm s ⊤
                  (GKEK.kineticCylinder r₀ hr₀ (z₀ + (τ, 0)))) *
              ‖z - z'‖ ^ α)) ∧
      (∀ τ : ℝ, ∀ B : ℝ × Phase d → Pos d, ∀ u : ℝ × Phase d → ℝ,
        (∀ᵐ z ∂volume.restrict
          (GKEK.kineticCylinder r₀ hr₀ (z₀ + (τ, 0))), ‖B z‖ ≤ M) →
        GKEK.IsKineticCylinderUpperBoundSubsolution r₀ hr₀ (z₀ + (τ, 0))
          γ ε B u →
        ∀ᵐ z ∂volume.restrict
          (GKEK.kineticCylinder r₁ hr₁ (z₀ + (τ, 0))),
          u z ≤ Cupper * GKEK.Internal.Cauchy.localLpNorm u 2
            (GKEK.kineticCylinder r₀ hr₀ (z₀ + (τ, 0)))) := by
  have hdpos : 0 < d := lt_of_lt_of_le Nat.zero_lt_one hd
  obtain ⟨α, C₀, hα, _hαlt, hC₀, hHolder⟩ :=
    GKEK.Internal.Regularity.localHolderInterface (d := d) hdpos
      r₁ r₀ γ ε M hr₁ hr hγε hM
  let C : ℝ := C₀ * (1 + ‖z₀.2.p‖) ^ α
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos hC₀ (by positivity)
  let Λ : ℝ := max (γ * ε) M
  obtain ⟨Cupper, hCupper, hUpper⟩ :=
    GKEK.Internal.Regularity.localUpperInterface (d := d) hdpos
      (γ * ε) Λ r₁ r₀ hr₁ hr
  refine ⟨α, C, Cupper, hα, hC, hCupper, ?_, ?_⟩
  · intro τ B s u hB hlocal
    let zτ : ℝ × Phase d := z₀ + (τ, 0)
    have hvelocity : ‖zτ.2.p‖ = ‖z₀.2.p‖ := by
      simp [zτ]
    obtain ⟨v, hcont, hae, hpoint, hholder⟩ := hHolder zτ B s u hlocal hB
    refine ⟨v, hcont, hae, ?_⟩
    intro z hz
    refine ⟨?_, ?_⟩
    · simpa [C, GKEK.Internal.Cauchy.localLpNorm, hvelocity] using hpoint z hz
    · intro z₁ z₂ hz₁ hz₂
      simpa [C, GKEK.Internal.Cauchy.localLpNorm, hvelocity, dist_eq_norm] using
        hholder z₁ hz₁ z₂ hz₂
  · intro τ B u hB hupper
    let zτ : ℝ × Phase d := z₀ + (τ, 0)
    have hBbound : ∀ᵐ z ∂volume.restrict
        (GKEK.kineticCylinder r₀ hr₀ zτ), ‖B z‖ ≤ Λ := by
      filter_upwards [hB] with z hz
      exact hz.trans (le_max_right _ _)
    have hH := kineticLocalEstimatesUpperClassH r₀ hr₀ zτ γ ε B u hupper
    have hnonneg := hupper.1
    have hbound := hUpper zτ γ ε B u hγε
      ⟨le_rfl, le_max_left _ _⟩ hH hupper hBbound hnonneg
    rcases hbound with ⟨_, _, _, _, _, _, hlocalUpper⟩
    simpa [GKEK.Internal.Cauchy.localLpNorm] using hlocalUpper

end GKEK.Internal.Cauchy

end
