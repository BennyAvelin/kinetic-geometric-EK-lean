/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.MetricSpace.Thickening
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessRemoveLogRegularization

/-! # Polynomial relative flatness at a strict local minimum -/

@[expose] public section

open MeasureTheory Set Topology Filter

namespace GKEK.Internal.Wells

private theorem poissonFlatnessPolynomial_segmentMemCube {d : ℕ}
    (c xQ x : GKEK.Phase d) (r_q r_p t : ℝ)
    (hc : c ∈ phaseProductCube xQ r_q r_p)
    (hx : (∀ i : Fin d, |x.q i - xQ.q i| ≤ r_q) ∧
      ∀ i : Fin d, |x.p i - xQ.p i| ≤ r_p)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 - t) • c + t • x ∈ phaseProductCube xQ r_q r_p := by
  simp only [mem_phaseProductCube] at hc hx ⊢
  refine ⟨?_, ?_⟩
  · intro i
    have hform : ((1 - t) • c + t • x).q i - xQ.q i =
        (1 - t) * (c.q i - xQ.q i) + t * (x.q i - xQ.q i) := by
      simp [GKEK.Phase.q, WithLp.ofLp_add, WithLp.ofLp_smul, smul_eq_mul]
      ring
    rw [hform]
    have hca := hc.1 i
    have hxa := hx.1 i
    have hgapc : 0 < r_q - |c.q i - xQ.q i| := by linarith
    have hgapx : 0 ≤ r_q - |x.q i - xQ.q i| := by linarith
    have ht1' : 0 ≤ 1 - t := by linarith
    have ht1pos : 0 < 1 - t := by linarith
    have hgap : 0 < (1 - t) * (r_q - |c.q i - xQ.q i|) +
        t * (r_q - |x.q i - xQ.q i|) := by
      have hfirst := mul_pos ht1pos hgapc
      have hsecond := mul_nonneg ht0 hgapx
      linarith
    have hbound : |(1 - t) * (c.q i - xQ.q i) +
        t * (x.q i - xQ.q i)| ≤
          (1 - t) * |c.q i - xQ.q i| + t * |x.q i - xQ.q i| := by
      calc
        _ ≤ |(1 - t) * (c.q i - xQ.q i)| + |t * (x.q i - xQ.q i)| := abs_add_le _ _
        _ = _ := by
          rw [abs_mul, abs_of_nonneg ht1', abs_mul, abs_of_nonneg ht0]
    have hstrict : (1 - t) * |c.q i - xQ.q i| +
        t * |x.q i - xQ.q i| < r_q := by
      have hsum : (1 - t) * (r_q - |c.q i - xQ.q i|) +
          t * (r_q - |x.q i - xQ.q i|) =
          r_q - ((1 - t) * |c.q i - xQ.q i| + t * |x.q i - xQ.q i|) := by
        ring
      linarith [hgap]
    exact hbound.trans_lt hstrict
  · intro i
    have hform : ((1 - t) • c + t • x).p i - xQ.p i =
        (1 - t) * (c.p i - xQ.p i) + t * (x.p i - xQ.p i) := by
      simp [GKEK.Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul, smul_eq_mul]
      ring
    rw [hform]
    have hcp := hc.2 i
    have hxp := hx.2 i
    have hgapc : 0 < r_p - |c.p i - xQ.p i| := by linarith
    have hgapx : 0 ≤ r_p - |x.p i - xQ.p i| := by linarith
    have ht1' : 0 ≤ 1 - t := by linarith
    have ht1pos : 0 < 1 - t := by linarith
    have hgap : 0 < (1 - t) * (r_p - |c.p i - xQ.p i|) +
        t * (r_p - |x.p i - xQ.p i|) := by
      have hfirst := mul_pos ht1pos hgapc
      have hsecond := mul_nonneg ht0 hgapx
      linarith
    have hbound : |(1 - t) * (c.p i - xQ.p i) +
        t * (x.p i - xQ.p i)| ≤
          (1 - t) * |c.p i - xQ.p i| + t * |x.p i - xQ.p i| := by
      calc
        _ ≤ |(1 - t) * (c.p i - xQ.p i)| + |t * (x.p i - xQ.p i)| := abs_add_le _ _
        _ = _ := by
          rw [abs_mul, abs_of_nonneg ht1', abs_mul, abs_of_nonneg ht0]
    have hstrict : (1 - t) * |c.p i - xQ.p i| +
        t * |x.p i - xQ.p i| < r_p := by
      have hsum : (1 - t) * (r_p - |c.p i - xQ.p i|) +
          t * (r_p - |x.p i - xQ.p i|) =
          r_p - ((1 - t) * |c.p i - xQ.p i| + t * |x.p i - xQ.p i|) := by
        ring
      linarith [hgap]
    exact hbound.trans_lt hstrict

private theorem poissonFlatnessPolynomial_closureCube_subset_closedBall {d : ℕ}
    (U : GKEK.Pos d → ℝ) (q₀ : GKEK.Pos d) (ϱ b₁ b₂ b₃ r_q r_p : ℝ)
    (xQ : GKEK.Phase d) (Q : Set (GKEK.Phase d))
    (hQ : Q = phaseProductCube xQ r_q r_p) (hϱ : 0 < ϱ)
    (hlevels : GKEK.ham U (GKEK.Phase.mk q₀ 0) < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧
      ∀ x, dist x (GKEK.Phase.mk q₀ 0) = ϱ → b₃ < GKEK.ham U x)
    (hx₀Q : GKEK.Phase.mk q₀ 0 ∈ Q)
    (hQsub : closure Q ⊆ {x | GKEK.ham U x < b₁}) :
    closure Q ⊆ Metric.closedBall (GKEK.Phase.mk q₀ 0) ϱ := by
  let x₀ : GKEK.Phase d := GKEK.Phase.mk q₀ 0
  have hx₀cube : x₀ ∈ phaseProductCube xQ r_q r_p := by simpa [hQ] using hx₀Q
  have hclosureCube : ∀ z ∈ closure Q,
      (∀ i : Fin d, |z.q i - xQ.q i| ≤ r_q) ∧
        ∀ i : Fin d, |z.p i - xQ.p i| ≤ r_p := by
    have hQsubset : Q ⊆ {z | (∀ i : Fin d, |z.q i - xQ.q i| ≤ r_q) ∧
        ∀ i : Fin d, |z.p i - xQ.p i| ≤ r_p} := by
      intro z hz
      have hz' : (∀ i : Fin d, |z.q i - xQ.q i| < r_q) ∧
          ∀ i : Fin d, |z.p i - xQ.p i| < r_p := by
        simpa [hQ, phaseProductCube] using hz
      exact ⟨fun i => (hz'.1 i).le, fun i => (hz'.2 i).le⟩
    have hqcont : ∀ i : Fin d, Continuous (fun z : GKEK.Phase d => |z.q i - xQ.q i|) := by
      intro i
      fun_prop [GKEK.Phase.q]
    have hpcont : ∀ i : Fin d, Continuous (fun z : GKEK.Phase d => |z.p i - xQ.p i|) := by
      intro i
      fun_prop [GKEK.Phase.p]
    have hqclosed : IsClosed {z : GKEK.Phase d | ∀ i : Fin d, |z.q i - xQ.q i| ≤ r_q} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_Iic.preimage (hqcont i)
    have hpclosed : IsClosed {z : GKEK.Phase d | ∀ i : Fin d, |z.p i - xQ.p i| ≤ r_p} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_Iic.preimage (hpcont i)
    have hclosed : IsClosed {z : GKEK.Phase d | (∀ i : Fin d, |z.q i - xQ.q i| ≤ r_q) ∧
        ∀ i : Fin d, |z.p i - xQ.p i| ≤ r_p} := by
      rw [Set.ofPred_and]
      exact hqclosed.inter hpclosed
    exact fun z hz => closure_minimal hQsubset hclosed hz
  intro x hxcl
  by_contra hxball
  have hdist : ϱ < dist x₀ x := by simpa [x₀, dist_comm] using hxball
  have hdistpos : 0 < dist x₀ x := lt_trans hϱ hdist
  let t : ℝ := ϱ / dist x₀ x
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t < 1 := by dsimp [t]; exact (div_lt_one hdistpos).2 hdist
  let y : GKEK.Phase d := (1 - t) • x₀ + t • x
  have hyQcube : y ∈ phaseProductCube xQ r_q r_p := by
    dsimp [y]
    exact poissonFlatnessPolynomial_segmentMemCube x₀ xQ x r_q r_p t
      hx₀cube (hclosureCube x hxcl) ht0 ht1
  have hyQ : y ∈ Q := by simpa [hQ] using hyQcube
  have hycl : y ∈ closure Q := subset_closure hyQ
  have hdistY : dist y x₀ = ϱ := by
    have hysub : y - x₀ = t • (x - x₀) := by dsimp [y]; module
    calc
      dist y x₀ = ‖y - x₀‖ := dist_eq_norm _ _
      _ = ‖t • (x - x₀)‖ := by rw [hysub]
      _ = t * dist x₀ x := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, dist_eq_norm]
        rw [norm_sub_rev]
      _ = ϱ := by dsimp [t]; field_simp [ne_of_gt hdistpos]
  have hylo := hQsub hycl
  have hyhi := hlevels.2.2.2 y hdistY
  have hb13 : b₁ < b₃ := lt_trans hlevels.2.1 hlevels.2.2.1
  change GKEK.ham U y < b₁ at hylo
  linarith

private theorem poissonFlatnessPolynomial_smallError {d : ℕ}
    (Δ C : ℝ) (hΔ : 0 < Δ) :
    ∃ εs : ℝ, 0 < εs ∧ ∀ ε : ℝ, 0 < ε → ε < εs →
      C * ε ^ (-(3 * (d : ℝ) / 2)) * Real.exp (-(Δ / (4 * ε))) ≤ 1 / 2 := by
  let s : ℝ := 3 * (d : ℝ) / 2
  let b : ℝ := Δ / 4
  have hb : 0 < b := by dsimp [b]; positivity
  have hlim : Tendsto (fun x : ℝ => C * (x ^ s * Real.exp (-b * x))) atTop (𝓝 0) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s b hb).const_mul C
  have hsmall : ∀ᶠ x : ℝ in atTop, C * (x ^ s * Real.exp (-b * x)) < 1 / 2 :=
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
      have hεX : ε * X ≤ ε * max X 1 := mul_le_mul_of_nonneg_left (le_max_left X 1) hε.le
      have hprod : ε * X < 1 := lt_of_le_of_lt hεX hεmax
      have hdiv : X < 1 / ε := (lt_div_iff₀ hε).2 (by simpa [mul_comm] using hprod)
      exact le_of_lt (by simpa [one_div] using hdiv)
  have htail := hX ε⁻¹ hXinv
  have hpow : ε ^ (-(3 * (d : ℝ) / 2)) = ε⁻¹ ^ s := by
    rw [Real.rpow_def_of_pos hε, Real.rpow_def_of_pos (inv_pos.mpr hε), Real.log_inv]
    congr 1
    dsimp [s]
    ring
  have hexp : -(Δ / (4 * ε)) = -b * ε⁻¹ := by
    dsimp [b]
    field_simp [ne_of_gt hε]
  have hlt : C * ε ^ (-(3 * (d : ℝ) / 2)) * Real.exp (-(Δ / (4 * ε))) < 1 / 2 := by
    calc
      C * ε ^ (-(3 * (d : ℝ) / 2)) * Real.exp (-(Δ / (4 * ε))) =
          C * (ε⁻¹ ^ s * Real.exp (-b * ε⁻¹)) := by rw [hpow, hexp]; ring
      _ < 1 / 2 := by simpa using htail
  exact hlt.le

/-! The center-value normalization completes the estimate in the manuscript after the limiting
normalizer has been removed. -/

/-- Equation (eq:poisson-flatness-polynomial): the continuous representative is positive at the
center and has the uniform polynomial relative flatness bound on `V`. -/
theorem poisson_flatness_polynomial {d : ℕ} (hd : 0 < d)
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
    (hΔ : 0 < b₁ - sSup (Set.image (GKEK.ham U) Q)) :
    ∃ C₀ : ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ T : GKEK.Phase d → ℝ,
        GKEK.IsLocalPoissonSolution D U γ ε T →
        (∀ᵐ x ∂(volume.restrict D), 0 ≤ T x) →
        ∃ T' : GKEK.Phase d → ℝ,
          ContinuousOn T' D ∧
          (∀ᵐ x ∂(volume.restrict D), T' x = T x) ∧
          0 < T' (GKEK.Phase.mk q₀ 0) ∧
          sSup (Set.image (fun x => |T' x / T' (GKEK.Phase.mk q₀ 0) - 1|) V) ≤
            C₀ * ε ^ (-(3 * (d : ℝ)) / 2) *
              Real.exp (-(b₁ - sSup (Set.image (GKEK.ham U) Q)) / (4 * ε)) := by
  let x₀ : GKEK.Phase d := GKEK.Phase.mk q₀ 0
  have hQball := poissonFlatnessPolynomial_closureCube_subset_closedBall
    U q₀ ϱ b₁ b₂ b₃ r_q r_p xQ Q hQ hϱ hlevels hx₀Q hQsub
  have hQcompact : IsCompact (closure Q) := by
    apply (ProperSpace.isCompact_closedBall x₀ ϱ).of_isClosed_subset isClosed_closure
    exact hQball
  have hVclosureQ : closure V ⊆ closure Q := fun x hx => subset_closure (hVQ hx)
  have hVcompact : IsCompact (closure V) :=
    hQcompact.of_isClosed_subset isClosed_closure hVclosureQ
  obtain ⟨δ, hδ, hcthick⟩ := hVcompact.exists_cthickening_subset_open hQ_open hVQ
  let V' : Set (GKEK.Phase d) := Metric.thickening δ (closure V)
  have hV'_open : IsOpen V' := by
    dsimp [V']
    exact Metric.isOpen_thickening
  have hV'_bounded : Bornology.IsBounded V' := hVcompact.isBounded.thickening
  have hVclosure' : closure V ⊆ V' := by
    simpa [V'] using Metric.closure_subset_thickening hδ (closure V)
  have hV'Q : closure V' ⊆ Q := by
    dsimp [V']
    exact (Metric.closure_thickening_subset_cthickening δ (closure V)).trans hcthick
  obtain ⟨C, hC, εbase, hεbase, hεbasele, hflat⟩ :=
    poisson_flatness_remove_log_regularization hd U hU_lip γ hγ q₀ hU_strict
      D hD_open hx₀D ϱ hϱ hballD hbarrier b₁ b₂ b₃ r_q r_p xQ hlevels
      h_rq h_rp Q V hQ hQ_open hx₀Q hQsub hV_open hx₀V hVQ hΔ
      V' hV'_open hV'_bounded hVclosure' hV'Q
  let Δ : ℝ := b₁ - sSup (Set.image (GKEK.ham U) Q)
  obtain ⟨εsmall, hεsmall, hsmall⟩ := poissonFlatnessPolynomial_smallError Δ C hΔ
  let ε₀ : ℝ := min εbase εsmall
  have hε₀ : 0 < ε₀ := lt_min hεbase hεsmall
  have hε₀le : ε₀ ≤ 1 := (min_le_left _ _).trans hεbasele
  refine ⟨4 * C, ε₀, hε₀, hε₀le, ?_⟩
  intro ε hε hε₀' T hT hTnonneg
  have hεbase' : ε < εbase := lt_of_lt_of_le hε₀' (min_le_left _ _)
  have hεsmall' : ε < εsmall := lt_of_lt_of_le hε₀' (min_le_right _ _)
  obtain ⟨T', hT'cont, hT'ae, hT'nonneg, M, hMpos, hMlim, hnorm⟩ :=
    hflat ε hε hεbase' T hT hTnonneg
  let F : ℝ := ε ^ (-(3 * (d : ℝ) / 2)) *
    Real.exp (-(Δ / (4 * ε)))
  let E : ℝ := C * F
  have hE : E ≤ 1 / 2 := by
    simpa [E, F, Δ, mul_assoc] using hsmall ε hε hεsmall'
  have hE_nonneg : 0 ≤ E := by positivity
  have hx₀V' : x₀ ∈ V := by simpa [x₀] using hx₀V
  have hcenter : |T' x₀ / M - 1| ≤ E := by
    simpa [E, F, Δ, mul_assoc] using hnorm x₀ hx₀V'
  have hcenterLower : 1 / 2 ≤ T' x₀ / M := by
    have hlow := (abs_le.mp hcenter).1
    linarith
  have hT₀pos : 0 < T' x₀ := by
    have hmul : 0 < (T' x₀ / M) * M := mul_pos (by linarith) hMpos
    have heq : (T' x₀ / M) * M = T' x₀ := by field_simp
    rw [heq] at hmul
    exact hmul
  have hpoint : ∀ x ∈ V, |T' x / T' x₀ - 1| ≤ 4 * E := by
    intro x hxV
    let a : ℝ := T' x / M
    let b : ℝ := T' x₀ / M
    have hax : |a - 1| ≤ E := by simpa [a, E, F, Δ, mul_assoc] using hnorm x hxV
    have hbx : |b - 1| ≤ E := by simpa [b, E, F, Δ, mul_assoc] using hnorm x₀ hx₀V'
    have hb : 1 / 2 ≤ b := hcenterLower
    have hbpos : 0 < b := by linarith
    have hdiff : |a - b| ≤ 2 * E := by
      calc
        |a - b| = |(a - 1) - (b - 1)| := by congr 1; ring
        _ ≤ |a - 1| + |b - 1| := abs_sub _ _
        _ ≤ E + E := add_le_add hax hbx
        _ = 2 * E := by ring
    have hscaled : 2 * E ≤ 4 * E * b := by
      have hprod : 0 ≤ 4 * E * (b - 1 / 2) :=
        mul_nonneg (mul_nonneg (by norm_num) hE_nonneg) (sub_nonneg.mpr hb)
      nlinarith
    have hratio : T' x / T' x₀ - 1 = (a - b) / b := by
      dsimp [a, b]
      field_simp [ne_of_gt hMpos, ne_of_gt hT₀pos]
    rw [hratio, abs_div, abs_of_pos hbpos]
    calc
      |a - b| / b ≤ (2 * E) / b := div_le_div_of_nonneg_right hdiff hbpos.le
      _ ≤ 4 * E := (div_le_iff₀ hbpos).2 hscaled
  refine ⟨T', hT'cont, hT'ae, hT₀pos, ?_⟩
  apply csSup_le
  · exact ⟨|T' x₀ / T' x₀ - 1|, ⟨x₀, hx₀V, rfl⟩⟩
  · rintro y ⟨x, hxV, rfl⟩
    have hbound := hpoint x hxV
    have hexponent : (-(3 * (d : ℝ)) / 2) = -(3 * (d : ℝ) / 2) := by ring
    have hexp : -((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (4 * ε)) =
        (sSup (Set.image (GKEK.ham U) Q) - b₁) / (4 * ε) := by ring
    simpa [x₀, E, F, Δ, mul_assoc, hexponent, hexp] using hbound

end GKEK.Internal.Wells

end
