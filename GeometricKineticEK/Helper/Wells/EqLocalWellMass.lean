/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.wellMass
public import GeometricKineticEK.Helper.Wells.EqWellMass
public import GeometricKineticEK.Helper.Wells.EqLocalMassLowerBound
public import GeometricKineticEK.Helper.Wells.ThmWellMassGaussianTruncation
public import GeometricKineticEK.Helper.Wells.ThmWellMassWellEnergyGap

/-! # Local starting-well Gibbs mass

Equation (eq:local-well-mass). The full-well asymptotic equation (eq:well-mass) is combined with the
energy gap outside a small product ball `D_r` and the exact factorization of the Gibbs mass of
`D_r`. -/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

namespace GKEK.Internal.Wells

/-- The product ball `D_r = B_d(q_a, r) × B_d(0, r)` of the. -/
private abbrev localWellMassBox {d : ℕ} (q_a : GKEK.Pos d) (r : ℝ) : Set (GKEK.Phase d) :=
  {x | x.q ∈ Metric.ball q_a r ∧ x.p ∈ Metric.ball (0 : GKEK.Pos d) r}

private theorem localWellMass_phase_q_continuous {d : ℕ} :
    Continuous (fun x : GKEK.Phase d => x.q) := by
  change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => (WithLp.ofLp x).1)
  fun_prop

private theorem localWellMass_phase_p_continuous {d : ℕ} :
    Continuous (fun x : GKEK.Phase d => x.p) := by
  change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => (WithLp.ofLp x).2)
  fun_prop

private theorem localWellMass_box_measurable {d : ℕ} (q_a : GKEK.Pos d) (r : ℝ) :
    MeasurableSet (localWellMassBox q_a r) :=
  (measurableSet_ball.preimage localWellMass_phase_q_continuous.measurable).inter
    (measurableSet_ball.preimage localWellMass_phase_p_continuous.measurable)

private theorem localWellMass_ham_mk_zero {d : ℕ} (U : GKEK.Pos d → ℝ) (q : GKEK.Pos d) :
    GKEK.ham U (GKEK.Phase.mk q 0) = U q := by
  simp [GKEK.ham, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]

/-- Under `Standing`, the dimension is positive: `q_a ≠ q_b` is impossible in `Pos 0`. -/
private theorem localWellMass_dim_pos {d : ℕ} {U : GKEK.Pos d → ℝ} {q_a q_b : GKEK.Pos d}
    (hStanding : GKEK.Standing U q_a q_b) : 0 < d := by
  by_contra hnot
  have hd0 : d = 0 := Nat.eq_zero_of_not_pos hnot
  subst d
  exact hStanding.ne (Subsingleton.elim _ _)

/-- A connected component inside a closed set is closed. -/
private theorem localWellMass_isClosed_well {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hham : Continuous (GKEK.ham U)) (lam : ℝ) (x : GKEK.Phase d) :
    IsClosed (GKEK.well U lam x) := by
  have hF : IsClosed {y : GKEK.Phase d | GKEK.ham U y ≤ lam} := isClosed_le hham continuous_const
  by_cases hx : x ∈ {y : GKEK.Phase d | GKEK.ham U y ≤ lam}
  · refine isClosed_of_closure_subset ?_
    exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx))
      (closure_minimal (connectedComponentIn_subset _ x) hF)
  · change IsClosed (connectedComponentIn {y : GKEK.Phase d | GKEK.ham U y ≤ lam} x)
    rw [connectedComponentIn_eq_empty hx]
    exact isClosed_empty

/-- Compactness of the starting well, a small product ball inside it, and the strict energy gap on
the rest of the well (the well energy gap step in the proof of Theorem (thm:well-mass)). -/
private theorem localWellMass_geometry {d : ℕ} (hd : 0 < d) (U : GKEK.Pos d → ℝ)
    (q_a q_b : GKEK.Pos d) (hStanding : GKEK.Standing U q_a q_b) (lam : ℝ)
    (hlam : max (U q_a) (U q_b) < lam ∧
      lam < GKEK.Raw.commHeight U (GKEK.Phase.mk q_a 0) (GKEK.Phase.mk q_b 0)) :
    IsCompact (GKEK.well U lam (GKEK.Phase.mk q_a 0)) ∧
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
        localWellMassBox q_a r ⊆ GKEK.well U lam (GKEK.Phase.mk q_a 0) ∧
          ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ GKEK.well U lam (GKEK.Phase.mk q_a 0),
            x ∉ localWellMassBox q_a r → U q_a + δ ≤ GKEK.ham U x := by
  obtain ⟨hham, hcompact, hmin, hstrict⟩ :=
    GKEK.Internal.Standing.hamiltonianSublevels hd U q_a q_b hStanding
  let H : ContinuousMap (GKEK.Phase d) ℝ := ⟨GKEK.ham U, hham⟩
  have hxab : GKEK.Phase.mk q_a 0 ≠ GKEK.Phase.mk q_b 0 := by
    intro h
    exact hStanding.ne (congrArg GKEK.Phase.q h)
  have hHa : H (GKEK.Phase.mk q_a 0) = U q_a := localWellMass_ham_mk_zero U q_a
  have hHb : H (GKEK.Phase.mk q_b 0) = U q_b := localWellMass_ham_mk_zero U q_b
  have hstrict_of : ∀ x : GKEK.Phase d, (∃ s ∈ nhds x, ∀ y ∈ s, y ≠ x →
      GKEK.ham U x < GKEK.ham U y) →
      ∃ r : ℝ, 0 < r ∧ ∀ y, dist y x < r → y ≠ x → H x < H y := by
    intro x ⟨s, hs, hlt⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs
    exact ⟨r, hr, fun y hy hyx => hlt y (hball hy) hyx⟩
  have hminima : ∀ x, IsLocalMin H x → x = GKEK.Phase.mk q_a 0 ∨ x = GKEK.Phase.mk q_b 0 := by
    intro x hx
    have hx' : x ∈ {x : GKEK.Phase d | IsLocalMin (GKEK.ham U) x} := hx
    rw [hmin] at hx'
    simpa using hx'
  obtain ⟨-, hsep⟩ := GKEK.Internal.Wells.separator hd H hcompact (GKEK.Phase.mk q_a 0)
    (GKEK.Phase.mk q_b 0) hxab (hstrict_of _ (hstrict _ (by simp)))
    (hstrict_of _ (hstrict _ (by simp)))
    hminima
  have hlo : max (H (GKEK.Phase.mk q_a 0)) (H (GKEK.Phase.mk q_b 0)) < lam := by
    rw [hHa, hHb]
    exact hlam.1
  obtain ⟨hKa, hKb, -, -, -, -, hdisj, -, -⟩ := hsep lam hlo hlam.2
  have hmem : ∀ x ∈ ({GKEK.Phase.mk q_a 0, GKEK.Phase.mk q_b 0} : Set (GKEK.Phase d)),
      IsLocalMin (GKEK.ham U) x := by
    intro x hx
    have : x ∈ {x : GKEK.Phase d | IsLocalMin (GKEK.ham U) x} := by rw [hmin]; exact hx
    exact this
  refine ⟨hKa, ?_⟩
  obtain ⟨-, r₀, hr₀, hr⟩ := well_energy_gap (GKEK.ham U) hham lam (GKEK.Phase.mk q_a 0)
    (GKEK.Phase.mk q_b 0)
    (by rw [localWellMass_ham_mk_zero]; exact lt_of_le_of_lt (le_max_left _ _) hlam.1)
    (by rw [localWellMass_ham_mk_zero]; exact lt_of_le_of_lt (le_max_right _ _) hlam.1)
    (hmem _ (by simp)) (hmem _ (by simp)) hxab
    hminima _ _ rfl rfl hKa hKb hdisj
  refine ⟨r₀, hr₀, fun r hr0 hrle => ?_⟩
  obtain ⟨hcl, δ, hδ, hδ'⟩ := hr r hr0 hrle
  have hbox : localWellMassBox q_a r = {y : GKEK.Phase d |
      ‖y.q - (GKEK.Phase.mk q_a 0).q‖ < r ∧ ‖y.p - (GKEK.Phase.mk q_a 0).p‖ < r} := by
    ext x
    simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, Metric.mem_ball, dist_eq_norm]
  rw [hbox]
  refine ⟨subset_closure.trans (hcl.trans inter_subset_right), δ, hδ, fun x hx hxD => ?_⟩
  have := hδ' x hx hxD
  rwa [localWellMass_ham_mk_zero] at this

/-- Gibbs mass of a measurable piece of the well on which `ham U ≥ m`. -/
private theorem localWellMass_gibbs_tail_le {d : ℕ} (U : GKEK.Pos d → ℝ) {ε : ℝ} (hε : 0 < ε)
    {S : Set (GKEK.Phase d)} (hS : MeasurableSet S) (m : ℝ) (hm : ∀ x ∈ S, m ≤ GKEK.ham U x) :
    GKEK.gibbs U ε S ≤ ENNReal.ofReal (Real.exp (-m / ε)) * volume S := by
  rw [GKEK.gibbs, withDensity_apply _ hS, ← setLIntegral_const]
  refine setLIntegral_mono' hS fun x hx => ?_
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg (hm x hx)) hε.le))

/-- Real form of the tail bound on `K \ D`, with the volume of the compact well `K`. -/
private theorem localWellMass_tail_real {d : ℕ} (U : GKEK.Pos d → ℝ) {ε : ℝ} (hε : 0 < ε)
    {K D : Set (GKEK.Phase d)} (hKc : IsCompact K) (hKm : MeasurableSet K)
    (hDm : MeasurableSet D) (m : ℝ) (hm : ∀ x ∈ K, x ∉ D → m ≤ GKEK.ham U x) :
    (GKEK.gibbs U ε (K \ D)).toReal ≤ (volume K).toReal * Real.exp (-m / ε) := by
  have hS : MeasurableSet (K \ D) := hKm.diff hDm
  have h1 := localWellMass_gibbs_tail_le U hε hS m (fun x hx => hm x hx.1 hx.2)
  have hvol : volume (K \ D) ≤ volume K := measure_mono sdiff_subset
  have hfin : ENNReal.ofReal (Real.exp (-m / ε)) * volume K ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKc.measure_lt_top.ne
  have h2 := ENNReal.toReal_mono hfin (h1.trans (by gcongr))
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), mul_comm] at h2

/-- Polynomial times exponential in `ε⁻¹`: the error quotient is bounded by this. -/
private theorem localWellMass_ratio_eq (V κ₀ Ua δ s ε : ℝ) (hκ : 0 < κ₀) (hε : 0 < ε) :
    V * Real.exp (-(Ua + δ) / ε) / (κ₀ * ε ^ s * Real.exp (-Ua / ε)) =
      V / κ₀ * ((ε⁻¹) ^ s * Real.exp (-δ * ε⁻¹)) := by
  have hexp : Real.exp (-(Ua + δ) / ε) = Real.exp (-Ua / ε) * Real.exp (-δ * ε⁻¹) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [hexp, Real.inv_rpow hε.le]
  have h1 : ε ^ s ≠ 0 := (Real.rpow_pos_of_pos hε s).ne'
  have h2 : Real.exp (-Ua / ε) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

/-- The relative tail error tends to zero. -/
private theorem localWellMass_tail_tendsto (V κ₀ Ua δ s ε₀ : ℝ) (a c : ℝ → ℝ)
    (hκ : 0 < κ₀) (hδ : 0 < δ) (hε₀ : 0 < ε₀)
    (hc : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → 0 ≤ c ε ∧ c ε ≤ V * Real.exp (-(Ua + δ) / ε))
    (ha : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → κ₀ * ε ^ s * Real.exp (-Ua / ε) ≤ a ε) :
    Tendsto (fun ε : ℝ => c ε / a ε) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun ε : ℝ => V / κ₀ * ((ε⁻¹) ^ s * Real.exp (-δ * ε⁻¹)))
      (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s δ hδ).comp
      (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
    simpa using h.const_mul (V / κ₀)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
    have hpos := Real.rpow_pos_of_pos hε.1 s
    exact div_nonneg (hc ε hε.1 hε.2).1
      ((by positivity : 0 ≤ κ₀ * ε ^ s * Real.exp (-Ua / ε)).trans (ha ε hε.1 hε.2))
  · filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
    have hlow : 0 < κ₀ * ε ^ s * Real.exp (-Ua / ε) := by
      have := Real.rpow_pos_of_pos hε.1 s
      positivity
    rw [← localWellMass_ratio_eq V κ₀ Ua δ s ε hκ hε.1]
    exact (div_le_div_of_nonneg_right (hc ε hε.1 hε.2).2 (hlow.le.trans (ha ε hε.1 hε.2))).trans
      (div_le_div_of_nonneg_left ((hc ε hε.1 hε.2).1.trans (hc ε hε.1 hε.2).2) hlow
        (ha ε hε.1 hε.2))

/-- Abstract combination of the four limits used in the source proof. -/
private theorem localWellMass_combine {N a b c I G P W : ℝ → ℝ}
    (h1 : Tendsto (fun ε => N ε / a ε) (𝓝[>] 0) (𝓝 1))
    (h2 : Tendsto (fun ε => c ε / a ε) (𝓝[>] 0) (𝓝 0))
    (hsum : ∀ᶠ ε in 𝓝[>] (0 : ℝ), a ε = b ε + c ε)
    (hapos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < a ε)
    (hb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), b ε = I ε * G ε)
    (hW : ∀ᶠ ε in 𝓝[>] (0 : ℝ), W ε = P ε * I ε)
    (hP : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < P ε)
    (h3 : Tendsto (fun ε => G ε / P ε) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun ε => N ε / W ε) (𝓝[>] 0) (𝓝 1) := by
  have hba : Tendsto (fun ε => b ε / a ε) (𝓝[>] 0) (𝓝 1) := by
    have h : Tendsto (fun ε => 1 - c ε / a ε) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h2
    refine h.congr' ?_
    filter_upwards [hsum, hapos] with ε hs hp
    have hne : a ε ≠ 0 := hp.ne'
    rw [eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne, one_mul]
    linarith
  have hab : Tendsto (fun ε => a ε / b ε) (𝓝[>] 0) (𝓝 1) := by
    simpa [inv_div] using hba.inv₀ one_ne_zero
  have hbne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), b ε ≠ 0 := by
    filter_upwards [hba.eventually_ne one_ne_zero] with ε hε hb0
    exact hε (by simp [hb0])
  have h3' : Tendsto (fun ε => b ε / W ε) (𝓝[>] 0) (𝓝 1) := by
    refine h3.congr' ?_
    filter_upwards [hb, hW, hP, hbne] with ε hbε hWε hPε hbn
    have hI : I ε ≠ 0 := fun h0 => hbn (by rw [hbε, h0, zero_mul])
    rw [hbε, hWε]
    field_simp
  have hmain := (h1.mul hab).mul h3'
  rw [show (1 : ℝ) = 1 * 1 * 1 by norm_num]
  refine hmain.congr' ?_
  filter_upwards [hapos, hbne] with ε hap hbn
  field_simp

/-- Local finiteness of the Gibbs measure at positive temperature. -/
private theorem localWellMass_gibbs_locFinite {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hham : Continuous (GKEK.ham U)) (ε : ℝ) : IsLocallyFiniteMeasure (GKEK.gibbs U ε) := by
  have hcont : Continuous (fun x : GKEK.Phase d => Real.exp (-GKEK.ham U x / ε)) :=
    Real.continuous_exp.comp (hham.neg.div_const ε)
  exact IsLocallyFiniteMeasure.withDensity_ofReal hcont

/-- Equation (eq:local-well-mass). There is a radius `r₀`, fixed by the terminal geometry alone,
such that for every `0 < r ≤ r₀` the adjoint mass `∫ h*_ε dμ_ε` equals `(1 + o(1))` times the frozen
`GKEK.wellMass U q_a r ε = (2πε)^{d/2} ∫_{B_d(q_a,r)} e^{-U/ε} dq`. The proof composes equation
(eq:well-mass) (full-well mass), the energy gap on `K_a(λ) \ D_r`, the lower bound equation
(eq:local-mass-lower-bound), and the Gibbs factorization on `D_r = B_d(q_a,r) × B_d(0,r)`. -/
theorem local_well_mass_asymptotic {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (q_a q_b : GKEK.Pos d) (hStanding : GKEK.Standing U q_a q_b)
    (γ lam : ℝ) (hγ : 0 < γ)
    (hlam : max (U q_a) (U q_b) < lam ∧
      lam < GKEK.Raw.commHeight U (GKEK.Phase.mk q_a 0) (GKEK.Phase.mk q_b 0))
    (A B : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (r_a r_b : ℝ) (hra : 0 < r_a) (hrb : 0 < r_b)
    (hA_ball : Metric.ball (GKEK.Phase.mk q_a 0) r_a ⊆ A.1)
    (hB_ball : Metric.ball (GKEK.Phase.mk q_b 0) r_b ⊆ B.1)
    (hAwell : A.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_a 0))
    (hBwell : B.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_b 0)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r ∧ r ≤ r₀ →
      Filter.Tendsto (fun ε : ℝ =>
        (∫ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A.1 B.1 x ∂GKEK.gibbs U ε) /
          GKEK.wellMass U q_a r ε) (𝓝[>] 0) (𝓝 1) := by
  classical
  have hd : 0 < d := localWellMass_dim_pos hStanding
  obtain ⟨hKc, r₀, hr₀, hgeo⟩ := localWellMass_geometry hd U q_a q_b hStanding lam hlam
  refine ⟨r₀, hr₀, fun r ⟨hr, hrle⟩ => ?_⟩
  obtain ⟨hDK, δ, hδ, hgap⟩ := hgeo r hr hrle
  have hham : Continuous (GKEK.ham U) :=
    (GKEK.Internal.Standing.hamiltonianSublevels hd U q_a q_b hStanding).1
  have hKm : MeasurableSet (GKEK.well U lam (GKEK.Phase.mk q_a 0)) :=
    (localWellMass_isClosed_well U hham lam _).measurableSet
  have hDm := localWellMass_box_measurable q_a r
  have hT1 := well_mass_asymptotic U hU_lip hU_nonneg hU_confined q_a q_b hStanding γ lam hγ
    hlam A B hAB r_a r_b hra hrb hA_ball hB_ball hAwell hBwell
  have hqa_lt : U q_a < lam := lt_of_le_of_lt (le_max_left _ _) hlam.1
  obtain ⟨L, ε₀, hL, hε₀, hε₀1, hlow⟩ := local_mass_lower_bound U hU_lip q_a lam hqa_lt
  have hfin : ∀ ε : ℝ, ∀ S : Set (GKEK.Phase d), S ⊆ GKEK.well U lam (GKEK.Phase.mk q_a 0) →
      GKEK.gibbs U ε S ≠ ⊤ := by
    intro ε S hS
    have instLocalWellMassGibbsLocFinite := localWellMass_gibbs_locFinite U hham ε
    exact ((measure_mono hS).trans_lt hKc.measure_lt_top).ne
  set vol : ℝ := (volume (Metric.ball (0 : GKEK.Pos d) 1)).toReal with hvol
  have hvol_pos : 0 < vol :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  set κ₀ : ℝ := vol ^ 2 * Real.exp (-L - 1 / 2) with hκdef
  have hκ : 0 < κ₀ := by positivity
  have ha_low : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → κ₀ * ε ^ (3 * (d : ℝ) / 2) * Real.exp (-U q_a / ε) ≤
      (GKEK.gibbs U ε (GKEK.well U lam (GKEK.Phase.mk q_a 0))).toReal := by
    intro ε hε hεle
    have h1 := ENNReal.toReal_mono (hfin ε _ subset_rfl) (hlow ε hε hεle)
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)] at h1
    refine le_trans (le_of_eq ?_) h1
    rw [hκdef, hvol]
    ring
  have hsum : ∀ ε : ℝ, (GKEK.gibbs U ε (GKEK.well U lam (GKEK.Phase.mk q_a 0))).toReal =
      (GKEK.gibbs U ε (localWellMassBox q_a r)).toReal +
        (GKEK.gibbs U ε
          (GKEK.well U lam (GKEK.Phase.mk q_a 0) \ localWellMassBox q_a r)).toReal := by
    intro ε
    have h := measure_inter_add_sdiff (μ := GKEK.gibbs U ε)
      (GKEK.well U lam (GKEK.Phase.mk q_a 0)) hDm
    rw [inter_eq_right.mpr hDK] at h
    rw [← h, ENNReal.toReal_add (hfin ε _ hDK) (hfin ε _ sdiff_subset)]
  have hbox : ∀ ε : ℝ, 0 < ε → (GKEK.gibbs U ε (localWellMassBox q_a r)).toReal =
      (∫ q in Metric.ball q_a r, Real.exp (-U q / ε) ∂volume) *
        ∫ p in Metric.ball (0 : GKEK.Pos d) r, Real.exp (-‖p‖ ^ 2 / (2 * ε)) ∂volume := by
    intro ε hε
    obtain ⟨hfac, -⟩ := well_mass_gaussian_truncation U hU_lip q_a r ε hr hε
    rw [← hfac, setIntegral_const, measureReal_def, smul_eq_mul, mul_one]
  have hgauss := (well_mass_gaussian_truncation U hU_lip q_a r 1 hr one_pos).2
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := eventually_mem_nhdsWithin
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ ε₀ := Ioc_mem_nhdsGT hε₀
  refine localWellMass_combine (c := fun ε => (GKEK.gibbs U ε
      (GKEK.well U lam (GKEK.Phase.mk q_a 0) \ localWellMassBox q_a r)).toReal)
    (I := fun ε => ∫ q in Metric.ball q_a r, Real.exp (-U q / ε) ∂volume)
    (P := fun ε => (2 * Real.pi * ε) ^ ((d : ℝ) / 2)) hT1 ?_
    (hpos.mono fun ε _ => hsum ε) ?_ (hpos.mono fun ε hε => hbox ε hε)
    (Eventually.of_forall fun ε => rfl) ?_ hgauss
  · refine localWellMass_tail_tendsto (volume (GKEK.well U lam (GKEK.Phase.mk q_a 0))).toReal κ₀
      (U q_a) δ (3 * (d : ℝ) / 2) ε₀ _ _ hκ hδ hε₀ (fun ε hε _ => ⟨ENNReal.toReal_nonneg, ?_⟩)
      ha_low
    exact localWellMass_tail_real U hε hKc hKm hDm (U q_a + δ) hgap
  · filter_upwards [hsmall] with ε hε
    have h := Real.rpow_pos_of_pos hε.1 (3 * (d : ℝ) / 2)
    exact lt_of_lt_of_le (by positivity) (ha_low ε hε.1 hε.2)
  · filter_upwards [hpos] with ε hε
    exact Real.rpow_pos_of_pos (by positivity) _

end GKEK.Internal.Wells
