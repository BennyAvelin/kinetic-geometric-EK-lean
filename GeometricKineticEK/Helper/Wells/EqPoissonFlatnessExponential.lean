/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqPoissonFlatnessPolynomial

/-! # Exponential relative flatness at a strict local minimum -/

@[expose] public noncomputable section

open MeasureTheory Set Topology Filter

namespace GKEK.Internal.Wells

private theorem poissonFlatnessExponential_absorb {d : ℕ}
    (Δ c C : ℝ) (hgap : 0 < Δ / 4 - c) :
    ∃ εs : ℝ, 0 < εs ∧ ∀ ε : ℝ, 0 < ε → ε < εs →
      C * ε ^ (-(3 * (d : ℝ) / 2)) *
        Real.exp (-((Δ / 4 - c) / ε)) ≤ 1 := by
  let s : ℝ := 3 * (d : ℝ) / 2
  let δ : ℝ := Δ / 4 - c
  have hδ : 0 < δ := hgap
  have hlim : Tendsto
      (fun x : ℝ => C * (x ^ s * Real.exp (-δ * x))) atTop (𝓝 0) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s δ hδ).const_mul C
  have hsmall : ∀ᶠ x : ℝ in atTop, C * (x ^ s * Real.exp (-δ * x)) < 1 :=
    hlim.eventually (isOpen_Iio.mem_nhds (by norm_num))
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 hsmall
  let εs : ℝ := (max X 1)⁻¹
  have hmax : 0 < max X 1 := lt_of_lt_of_le zero_lt_one (le_max_right X 1)
  refine ⟨εs, inv_pos.mpr hmax, ?_⟩
  intro ε hε hεs
  have hεmax : ε * max X 1 < 1 := by
    have hεs' : ε < 1 / max X 1 := by simpa [εs, one_div] using hεs
    exact (lt_div_iff₀ hmax).1 hεs'
  have hXinv : X ≤ ε⁻¹ := by
    by_cases hXnonpos : X ≤ 0
    · exact hXnonpos.trans (inv_pos.mpr hε).le
    · have hXpos : 0 < X := lt_of_not_ge hXnonpos
      have hεX : ε * X ≤ ε * max X 1 :=
        mul_le_mul_of_nonneg_left (le_max_left X 1) hε.le
      have hprod : ε * X < 1 := lt_of_le_of_lt hεX hεmax
      have hdiv : X < 1 / ε := (lt_div_iff₀ hε).2 (by simpa [mul_comm] using hprod)
      exact le_of_lt (by simpa [one_div] using hdiv)
  have htail := hX ε⁻¹ hXinv
  have hpow : ε ^ (-(3 * (d : ℝ) / 2)) = ε⁻¹ ^ s := by
    rw [Real.rpow_def_of_pos hε, Real.rpow_def_of_pos (inv_pos.mpr hε), Real.log_inv]
    congr 1
    dsimp [s]
    ring
  have hexp : -((Δ / 4 - c) / ε) = -δ * ε⁻¹ := by
    dsimp [δ]
    field_simp [ne_of_gt hε]
  have hlt : C * ε ^ (-(3 * (d : ℝ) / 2)) *
      Real.exp (-((Δ / 4 - c) / ε)) < 1 := by
    calc
      C * ε ^ (-(3 * (d : ℝ) / 2)) * Real.exp (-((Δ / 4 - c) / ε)) =
          C * (ε⁻¹ ^ s * Real.exp (-δ * ε⁻¹)) := by
        rw [hpow, hexp]
        ring
      _ < 1 := by simpa using htail
  exact hlt.le

/-- Equation (eq:poisson-flatness-exponential): the polynomial prefactor is absorbed by any strictly
smaller exponential rate, uniformly for all nonnegative local Poisson solutions. -/
theorem poisson_flatness_exponential {d : ℕ} (hd : 0 < d)
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U) (γ : ℝ) (hγ : 0 < γ)
    (q₀ : GKEK.Pos d)
    (hU_strict : ∃ r : ℝ, 0 < r ∧ ∀ q, ‖q - q₀‖ < r → q ≠ q₀ → U q₀ < U q)
    (D : Set (GKEK.Phase d)) (hD_open : IsOpen D)
    (hx₀D : GKEK.Phase.mk q₀ 0 ∈ D) (ϱ : ℝ) (hϱ : 0 < ϱ)
    (hballD : Metric.closedBall (GKEK.Phase.mk q₀ 0) ϱ ⊆ D)
    (hbarrier : ∀ x ∈ Metric.closedBall (GKEK.Phase.mk q₀ 0) ϱ,
      x ≠ GKEK.Phase.mk q₀ 0 →
        GKEK.ham U (GKEK.Phase.mk q₀ 0) < GKEK.ham U x)
    (b₁ b₂ b₃ r_q r_p : ℝ) (xQ : GKEK.Phase d)
    (hlevels : GKEK.ham U (GKEK.Phase.mk q₀ 0) < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧
      ∀ x, dist x (GKEK.Phase.mk q₀ 0) = ϱ → b₃ < GKEK.ham U x)
    (h_rq : 0 < r_q) (h_rp : 0 < r_p)
    (Q V : Set (GKEK.Phase d))
    (hQ : Q = GKEK.Internal.Wells.phaseProductCube xQ r_q r_p)
    (hQ_open : IsOpen Q) (hx₀Q : GKEK.Phase.mk q₀ 0 ∈ Q)
    (hQsub : closure Q ⊆ {x | GKEK.ham U x < b₁})
    (hV_open : IsOpen V) (hx₀V : GKEK.Phase.mk q₀ 0 ∈ V)
    (hVQ : closure V ⊆ Q)
    (hΔ : 0 < b₁ - sSup (Set.image (GKEK.ham U) Q))
    (ε₀ : ℝ) (hε₀ : 0 < ε₀ ∧ ε₀ ≤ 1) :
    ∀ c : ℝ, 0 < c → c < (b₁ - sSup (Set.image (GKEK.ham U) Q)) / 4 →
      ∃ C_c : ℝ, ∃ ε_c : ℝ, 0 < ε_c ∧ ε_c ≤ ε₀ ∧
        ∀ ε : ℝ, 0 < ε → ε < ε_c → ∀ T : GKEK.Phase d → ℝ,
          GKEK.IsLocalPoissonSolution D U γ ε T →
          (∀ᵐ x ∂(volume.restrict D), 0 ≤ T x) →
          ∃ T' : GKEK.Phase d → ℝ,
            ContinuousOn T' D ∧
            (∀ᵐ x ∂(volume.restrict D), T' x = T x) ∧
            0 < T' (GKEK.Phase.mk q₀ 0) ∧
            sSup (Set.image (fun x => |T' x / T' (GKEK.Phase.mk q₀ 0) - 1|) V) ≤
              C_c * Real.exp (-c / ε) := by
  obtain ⟨C₀, εbase, hεbase, hεbase_le, hpoly⟩ :=
    poisson_flatness_polynomial hd U hU_lip γ hγ q₀ hU_strict
      D hD_open hx₀D ϱ hϱ hballD hbarrier b₁ b₂ b₃ r_q r_p xQ hlevels
      h_rq h_rp Q V hQ hQ_open hx₀Q hQsub hV_open hx₀V hVQ hΔ
  intro c hc hcrange
  have hgap : 0 < (b₁ - sSup (Set.image (GKEK.ham U) Q)) / 4 - c := by
    linarith
  obtain ⟨εabs, hεabs, habs⟩ := poissonFlatnessExponential_absorb
    (d := d) (b₁ - sSup (Set.image (GKEK.ham U) Q)) c |C₀| hgap
  let εc : ℝ := min ε₀ (min εbase εabs)
  have hεc : 0 < εc := lt_min hε₀.1 (lt_min hεbase hεabs)
  have hεc₀ : εc ≤ ε₀ := (min_le_left _ _)
  have hεcbase : εc ≤ εbase := (min_le_right _ _).trans (min_le_left _ _)
  have hεcabs : εc ≤ εabs := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨1, εc, hεc, hεc₀, ?_⟩
  intro ε hε hεsmall T hT hTnonneg
  obtain ⟨T', hT'cont, hT'ae, hT'center, hT'poly⟩ :=
    hpoly ε hε (lt_of_lt_of_le hεsmall hεcbase) T hT hTnonneg
  have habs' := habs ε hε (lt_of_lt_of_le hεsmall hεcabs)
  have hexponent : (-(3 * (d : ℝ)) / 2) = -(3 * (d : ℝ) / 2) := by ring
  have hexpNeg :
      -(((b₁ - sSup (Set.image (GKEK.ham U) Q)) / 4 - c) / ε) =
        -((b₁ - sSup (Set.image (GKEK.ham U) Q)) / 4 - c) / ε := by ring
  have habs'' : |C₀| * ε ^ (-(3 * (d : ℝ)) / 2) *
      Real.exp (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / 4 - c) / ε) ≤ 1 := by
    simpa only [hexponent, hexpNeg] using habs'
  have htailprod :
      (|C₀| * ε ^ (-(3 * (d : ℝ)) / 2) *
        Real.exp (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / 4 - c) / ε) *
        Real.exp (-c / ε)) ≤ 1 * Real.exp (-c / ε) :=
    mul_le_mul_of_nonneg_right habs'' (by positivity)
  refine ⟨T', hT'cont, hT'ae, hT'center, ?_⟩
  calc
    sSup (Set.image (fun x => |T' x / T' (GKEK.Phase.mk q₀ 0) - 1|) V) ≤
        C₀ * ε ^ (-(3 * (d : ℝ)) / 2) *
          Real.exp (-(b₁ - sSup (Set.image (GKEK.ham U) Q)) / (4 * ε)) := hT'poly
    _ ≤ |C₀| * ε ^ (-(3 * (d : ℝ)) / 2) *
          Real.exp (-(b₁ - sSup (Set.image (GKEK.ham U) Q)) / (4 * ε)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity)) (by positivity)
    _ = (|C₀| * ε ^ (-(3 * (d : ℝ)) / 2)) *
          Real.exp (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / 4 - c) / ε) *
          Real.exp (-c / ε) := by
      have hexp : -(b₁ - sSup (Set.image (GKEK.ham U) Q)) / (4 * ε) =
          -((b₁ - sSup (Set.image (GKEK.ham U) Q)) / 4 - c) / ε + -c / ε := by
        field_simp [ne_of_gt hε]
        ring
      calc
        _ = (|C₀| * ε ^ (-(3 * (d : ℝ)) / 2)) *
            Real.exp (-(b₁ - sSup (Set.image (GKEK.ham U) Q)) / (4 * ε)) := by ring
        _ = (|C₀| * ε ^ (-(3 * (d : ℝ)) / 2)) *
            Real.exp (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / 4 - c) / ε + -c / ε) := by
          rw [hexp]
        _ = (|C₀| * ε ^ (-(3 * (d : ℝ)) / 2)) *
            (Real.exp (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / 4 - c) / ε) *
              Real.exp (-c / ε)) := by rw [Real.exp_add]
        _ = _ := by ring
    _ ≤ 1 * Real.exp (-c / ε) := htailprod

end GKEK.Internal.Wells

end
