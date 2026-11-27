/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs
public import GeometricKineticEK.Helper.Capacity.CaTerminalEllipsoidLipschitz
public import GeometricKineticEK.Helper.Assembly.EqEkSources
public import GeometricKineticEK.Helper.Assembly.EqEkSourceMass
public import GeometricKineticEK.Helper.Cusp.ShLemCurrentHalfGaussian
public import GeometricKineticEK.Helper.Cusp.ShLemCurrentProjectDivergence
public import GeometricKineticEK.Helper.Cusp.ShLemCurrentLocalizedGaussGreen
public import GeometricKineticEK.Helper.Std.StdGaussGreen
public import GeometricKineticEK.Helper.Std.StdGaussGreen.GaussGreenChartNormalAgreement
public import GeometricKineticEK.Helper.Std.StdGaussGreen.GaussGreenBoundaryIntegrable

/-!
# Capacity equals oriented flux across a finite-area cut (equation (sh:eq:configuration-flux))

For a one-sided `C¹` cut `O` separating the projected terminals with finite weighted boundary area,
the boundary source mass `c_ε` equals the flux of the selected configuration current through `∂O`
and is bounded by `k_ε ∫_{∂O} exp (-U/ε)`. The proof applies the localized Gauss–Green identity with
the expanding cutoffs `ζₙ = ψ (x / (n + 1))`; the volume term vanishes because `j_ε` is integrable
and `‖∇ζₙ‖ ≤ C / (n + 1)`, and the boundary term converges by dominated convergence against the
weighted area. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff Gradient

namespace GKEK.Internal.Cusp

/-! ### Expanding cutoffs -/

section Cutoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The fixed bump equal to one on the unit ball and supported in the ball of radius two. -/
private def cfBump : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The expanding cutoffs `ζₙ x = ψ (x / (n + 1))`. -/
private def cfCut (n : ℕ) (x : E) : ℝ := (cfBump (E := E)) (((n : ℝ) + 1)⁻¹ • x)

private theorem cfScale_ne (n : ℕ) : ((n : ℝ) + 1)⁻¹ ≠ 0 := by positivity

private theorem cfCut_contDiff (n : ℕ) : ContDiff ℝ ∞ (cfCut (E := E) n) :=
  (cfBump (E := E)).contDiff.comp (contDiff_const_smul _)

private theorem cfCut_hasCompactSupport (n : ℕ) : HasCompactSupport (cfCut (E := E) n) :=
  (cfBump (E := E)).hasCompactSupport.comp_homeomorph
    (Homeomorph.smulOfNeZero _ (cfScale_ne n))

private theorem cfCut_nonneg (n : ℕ) (x : E) : 0 ≤ cfCut n x := (cfBump (E := E)).nonneg

private theorem cfCut_le_one (n : ℕ) (x : E) : cfCut n x ≤ 1 := (cfBump (E := E)).le_one

private theorem cfCut_eq_one (n : ℕ) (x : E) (hx : ‖x‖ ≤ (n : ℝ) + 1) : cfCut n x = 1 := by
  apply (cfBump (E := E)).one_of_mem_closedBall
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  calc ((n : ℝ) + 1)⁻¹ * ‖x‖ ≤ ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
    _ = 1 := inv_mul_cancel₀ this.ne'
    _ ≤ _ := le_rfl

private theorem cfCut_eventually_eq_one (x : E) : ∀ᶠ n : ℕ in atTop, cfCut n x = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
  filter_upwards [eventually_ge_atTop N] with n hn
  apply cfCut_eq_one
  have : (N : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- The derivative of the cutoffs is bounded by `C / (n + 1)`, uniformly in `n`. -/
private theorem cfCut_fderiv_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x v : E),
    ‖fderiv ℝ (cfCut n) x v‖ ≤ C * ((n : ℝ) + 1)⁻¹ * ‖v‖ := by
  have hcont : Continuous (fderiv ℝ ((cfBump (E := E)) : E → ℝ)) :=
    ((cfBump (E := E)).contDiff (n := 1)).continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ :=
    ((cfBump (E := E)).hasCompactSupport.fderiv ℝ).exists_bound_of_continuous hcont
  refine ⟨max C 0, le_max_right _ _, fun n x v => ?_⟩
  have hd : HasFDerivAt (cfCut (E := E) n)
      ((fderiv ℝ ((cfBump (E := E)) : E → ℝ) (((n : ℝ) + 1)⁻¹ • x)).comp
        (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E)) x := by
    have h1 : HasFDerivAt ((cfBump (E := E)) : E → ℝ)
        (fderiv ℝ ((cfBump (E := E)) : E → ℝ) (((n : ℝ) + 1)⁻¹ • x))
        (((n : ℝ) + 1)⁻¹ • x) :=
      (((cfBump (E := E)).contDiff (n := 1)).differentiable (by simp) _).hasFDerivAt
    exact h1.comp x ((hasFDerivAt_id x).const_smul (((n : ℝ) + 1)⁻¹))
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply]
  calc ‖fderiv ℝ ((cfBump (E := E)) : E → ℝ) (((n : ℝ) + 1)⁻¹ • x) (((n : ℝ) + 1)⁻¹ • v)‖
      ≤ ‖fderiv ℝ ((cfBump (E := E)) : E → ℝ) (((n : ℝ) + 1)⁻¹ • x)‖ *
        ‖((n : ℝ) + 1)⁻¹ • v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ max C 0 * (((n : ℝ) + 1)⁻¹ * ‖v‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_mul ((hC _).trans (le_max_left _ _)) le_rfl (by positivity)
        (le_max_right _ _)
    _ = max C 0 * ((n : ℝ) + 1)⁻¹ * ‖v‖ := by ring

end Cutoff

/-! ### The cutoff limits -/

section Limit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The boundary term `∫ ζₙ G` converges to `∫ G` for an integrable `G`. -/
private theorem cf_boundary_tendsto (μS : Measure E) (G : E → ℝ) (hG : Integrable G μS) :
    Tendsto (fun n : ℕ => ∫ q, cfCut n q * G q ∂μS) atTop (𝓝 (∫ q, G q ∂μS)) := by
  refine tendsto_integral_of_dominated_convergence (fun q => ‖G q‖) (fun n => ?_) hG.norm
    (fun n => ?_) ?_
  · exact (cfCut_contDiff (E := E) n).continuous.aestronglyMeasurable.mul hG.aestronglyMeasurable
  · filter_upwards with q
    rw [norm_mul]
    calc ‖cfCut n q‖ * ‖G q‖ ≤ 1 * ‖G q‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          rw [Real.norm_eq_abs, abs_of_nonneg (cfCut_nonneg n q)]
          exact cfCut_le_one n q
      _ = _ := one_mul _
  · filter_upwards with q
    exact tendsto_const_nhds.congr' ((cfCut_eventually_eq_one q).mono fun n hn => by simp [hn])

/-- The volume term `∫_O ⟨j, ∇ζₙ⟩` tends to zero for an integrable continuous `j`. -/
private theorem cf_volume_tendsto (O : Set E) {j : E → E} (hj : Continuous j)
    (hjint : Integrable j volume) :
    Tendsto (fun n : ℕ => ∫ q in O, fderiv ℝ (cfCut n) q (j q)) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := cfCut_fderiv_bound (E := E)
  have hb : Integrable (fun q => C * ‖j q‖) (volume.restrict O) :=
    (hjint.norm.const_mul C).restrict
  have hlim := tendsto_integral_of_dominated_convergence (μ := volume.restrict O)
    (F := fun (n : ℕ) q => fderiv ℝ (cfCut n) q (j q)) (f := fun _ => (0 : ℝ))
    (fun q => C * ‖j q‖) (fun n => ?_) hb (fun n => ?_) ?_
  · simpa using hlim
  · exact (((cfCut_contDiff (E := E) n).continuous_fderiv (by simp)).clm_apply
      hj).aestronglyMeasurable
  · filter_upwards with q
    refine (hC n q (j q)).trans ?_
    have : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    calc C * ((n : ℝ) + 1)⁻¹ * ‖j q‖ ≤ C * 1 * ‖j q‖ := by gcongr
      _ = C * ‖j q‖ := by ring
  · filter_upwards with q
    refine squeeze_zero_norm (fun n => (hC n q (j q))) ?_
    have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (C * ‖j q‖)
    simp only [mul_zero] at h0
    refine h0.congr (fun n => ?_)
    ring

/-- Passing to the limit in the cutoff identity. -/
private theorem cf_flux_limit (μS : Measure E) (O : Set E) {j : E → E} (hj : Continuous j)
    (hjint : Integrable j volume) (G : E → ℝ) (hG : Integrable G μS) (m : ℝ)
    (hid : ∀ᶠ n : ℕ in atTop,
      m = ∫ q, cfCut n q * G q ∂μS - ∫ q in O, fderiv ℝ (cfCut n) q (j q)) :
    m = ∫ q, G q ∂μS := by
  have hlim := (cf_boundary_tendsto μS G hG).sub (cf_volume_tendsto O hj hjint)
  have hconst : Tendsto (fun _ : ℕ => m) atTop (𝓝 m) := tendsto_const_nhds
  have := tendsto_nhds_unique (hconst.congr' hid) hlim
  simpa using this

end Limit

/-! ### The outward normal -/

section Normal

variable {d : ℕ}

/-- The linear part of a chart isometry preserves norms. -/
private theorem cfChart_norm (Ψ : Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1)) (v : GKEK.Chart (d - 1)) :
    ‖Ψ.linear.symm v‖ = ‖v‖ :=
  Ψ.linearIsometryEquiv.symm.norm_map v

/-- Any outward normal field in the sense of `CuspOutwardUnitNormal` satisfies the chart formula
for every chart (the normal does not depend on the chart). -/
private theorem cfNormal_chart (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1)
    {O : Set (Pos d)} {ν : Pos d → Pos d} (hν : CuspOutwardUnitNormal O hd ν) :
    ∀ x ∈ frontier O,
      ∀ (Ψ : Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1))
        (h : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (V : Set (Pos d)),
        V ∈ 𝓝 x → ContDiff ℝ 1 h →
        (∀ y ∈ V,
          (y ∈ O ↔ (WithLp.ofLp (Ψ y)).1 < h (WithLp.ofLp (Ψ y)).2) ∧
          (y ∈ frontier O ↔ (WithLp.ofLp (Ψ y)).1 = h (WithLp.ofLp (Ψ y)).2)) →
        ν x = ‖Ψ.linear.symm
            (WithLp.toLp 2 ((1 : ℝ), -gradient h (WithLp.ofLp (Ψ x)).2))‖⁻¹ •
          Ψ.linear.symm (WithLp.toLp 2
            ((1 : ℝ), -gradient h (WithLp.ofLp (Ψ x)).2)) := by
  intro x hx Ψ h V hV hh hchart
  obtain ⟨Ψ₁, h₁, hh₁, V₁, hV₁, hchart₁, hνx⟩ := hν x hx
  have hagree := GKEK.Internal.Std.gaussGreenChartNormalAgreement O x Ψ₁ Ψ h₁ h V₁ V hV₁ hV hh₁
    hh hchart₁ hchart hx
  rw [cfChart_norm, cfChart_norm] at hagree
  rw [hνx, cfChart_norm Ψ]
  exact hagree

/-- An outward normal has unit length on the boundary. -/
private theorem cfNormal_norm (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1)
    {O : Set (Pos d)} {ν : Pos d → Pos d} (hν : CuspOutwardUnitNormal O hd ν)
    {x : Pos d} (hx : x ∈ frontier O) : ‖ν x‖ = 1 := by
  obtain ⟨Ψ, h, hh, V, hV, hchart, hνx⟩ := hν x hx
  have hunit := GKEK.Internal.Std.gaussGreenChartNormal_norm Ψ h x
  unfold GKEK.Internal.Std.gaussGreenChartNormal at hunit
  rw [cfChart_norm] at hunit
  rw [hνx]
  exact hunit

/-- The normal flux density `⟨j, ν⟩` is a.e. strongly measurable on the boundary: its components
are limits of the integrable boundary fluxes of the cutoff fields `ζₙ bᵢ`. -/
private theorem cfBoundary_aesm (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1)
    (O : Set (Pos d)) (hC1 : GKEK.IsC1Domain O hd) {ν : Pos d → Pos d}
    (hν : CuspOutwardUnitNormal O hd ν) {j : Pos d → Pos d} (hj : Continuous j) :
    AEStronglyMeasurable (fun q => inner ℝ (j q) (ν q)) (μHE[d - 1].restrict (frontier O)) := by
  classical
  let b := stdOrthonormalBasis ℝ (Pos d)
  have hcomp : ∀ i, AEStronglyMeasurable (fun q => inner ℝ (b i) (ν q))
      (μHE[d - 1].restrict (frontier O)) := by
    intro i
    have hn : ∀ n : ℕ, AEStronglyMeasurable (fun q => cfCut n q * inner ℝ (b i) (ν q))
        (μHE[d - 1].restrict (frontier O)) := by
      intro n
      have := (GKEK.Internal.Std.gaussGreenBoundaryIntegrable hd O hC1
        (fun x => cfCut n x • b i)
        (((cfCut_contDiff n).smul contDiff_const).of_le (by simp))
        ((cfCut_hasCompactSupport n).smul_right) ν (cfNormal_chart hd hν)).aestronglyMeasurable
      simpa [real_inner_smul_left] using this
    refine aestronglyMeasurable_of_tendsto_ae atTop hn
      (Filter.Eventually.of_forall fun q => ?_)
    exact tendsto_const_nhds.congr' ((cfCut_eventually_eq_one q).mono fun n hn => by simp [hn])
  have hsum : (fun q => inner ℝ (j q) (ν q)) =
      fun q => ∑ i, inner ℝ (j q) (b i) * inner ℝ (b i) (ν q) := by
    funext q
    rw [b.sum_inner_mul_inner]
  rw [hsum]
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ (fun i _ => ?_)
  exact ((hj.inner (continuous_const : Continuous fun _ : Pos d => b i)).aestronglyMeasurable).mul
    (hcomp i)

end Normal

/-! ### Terminals and the source mass -/

section Terminal

variable {d : ℕ}

/-- A tilted ellipsoid contains a phase-space ball around its centre `(q, 0)` (copy of the private
lemma of the half gaussian step in the proof of Lemma (sh:lem:current), also copied in equation
(sh:eq:current-bound)). -/
private theorem cfTiltedEllipsoidBall (q : Pos d) (θ r : ℝ)
    (hθ : 0 < θ) (hr : 0 < r) :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball (Phase.mk q 0) ρ ⊆ GKEK.tiltedEllipsoid q θ r := by
  refine ⟨r / (4 * (1 + θ)), div_pos hr (by positivity), ?_⟩
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hmk : x - Phase.mk q 0 = Phase.mk (x.q - q) x.p := by
    apply (WithLp.linearEquiv 2 ℝ (Pos d × Pos d)).injective
    ext <;> simp [Phase.q, Phase.p, Phase.mk]
  have hnormSq : ‖x - Phase.mk q 0‖ ^ 2 = ‖x.q - q‖ ^ 2 + ‖x.p‖ ^ 2 := by
    rw [hmk, WithLp.prod_norm_sq_eq_of_L2]
    simp [Phase.mk]
  have hqSq : ‖x.q - q‖ ^ 2 ≤ ‖x - Phase.mk q 0‖ ^ 2 := by
    rw [hnormSq]
    exact le_add_of_nonneg_right (sq_nonneg ‖x.p‖)
  have hpSq : ‖x.p‖ ^ 2 ≤ ‖x - Phase.mk q 0‖ ^ 2 := by
    rw [hnormSq]
    exact le_add_of_nonneg_left (sq_nonneg ‖x.q - q‖)
  have hq : ‖x.q - q‖ ≤ ‖x - Phase.mk q 0‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hqSq
  have hp : ‖x.p‖ ≤ ‖x - Phase.mk q 0‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hpSq
  have hpt : ‖x.p + θ • (x.q - q)‖ ≤ (1 + θ) * ‖x - Phase.mk q 0‖ := by
    calc
      ‖x.p + θ • (x.q - q)‖ ≤ ‖x.p‖ + ‖θ • (x.q - q)‖ := norm_add_le _ _
      _ = ‖x.p‖ + θ * ‖x.q - q‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hθ]
      _ ≤ (1 + θ) * ‖x - Phase.mk q 0‖ := by nlinarith
  have hnonneg : 0 ≤ ‖x - Phase.mk q 0‖ := norm_nonneg _
  have hsum : ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2 < r ^ 2 := by
    have hscale' : ‖x - Phase.mk q 0‖ * (4 * (1 + θ)) < r :=
      (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (1 + θ))).mp hx
    have hscale : (4 * (1 + θ)) * ‖x - Phase.mk q 0‖ < r := by nlinarith
    have hdist : ‖x - Phase.mk q 0‖ < r / 4 := by nlinarith
    have hqsmall : ‖x.q - q‖ < r / 4 := lt_of_le_of_lt hq hdist
    have hptsmall : ‖x.p + θ • (x.q - q)‖ < r / 4 := by
      calc
        ‖x.p + θ • (x.q - q)‖ ≤ (1 + θ) * ‖x - Phase.mk q 0‖ := hpt
        _ < r / 4 := by nlinarith
    have hqSq' : ‖x.q - q‖ ^ 2 < (r / 4) ^ 2 :=
      (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mpr hqsmall
    have hptSq' : ‖x.p + θ • (x.q - q)‖ ^ 2 < (r / 4) ^ 2 :=
      (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mpr hptsmall
    nlinarith
  change ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2 ≤ r ^ 2
  exact le_of_lt hsum

/-- Data of a terminal needed to invoke equation (eq:ek-sources): bounded Lipschitz domain closure
and an interior ball around the centre. -/
private theorem cfTerminalData {U : Pos d → ℝ} {lam : ℝ} {q₀ : Pos d}
    {A : Set (Phase d)} (hd : 1 ≤ d) (hA : GKEK.IsTerminal U lam q₀ A) :
    GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure A ∧
      A ⊆ GKEK.well U lam (Phase.mk q₀ 0) ∧
      ∃ r > 0, Metric.ball (Phase.mk q₀ 0) r ⊆ A := by
  obtain ⟨⟨θ, r, hθ, hr, hAeq⟩, hwell⟩ := hA
  refine ⟨?_, hwell, ?_⟩
  · rw [hAeq]
    exact GKEK.Internal.Capacity.tiltedEllipsoidDomainClosure hd q₀ θ r hθ hr
  · obtain ⟨ρ, hρ, hball⟩ := cfTiltedEllipsoidBall q₀ θ r hθ hr
    exact ⟨ρ, hρ, by rw [hAeq]; exact hball⟩


private theorem cf_phase_q_continuous : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
  change Continuous (fun x : GKEK.Phase d => (WithLp.ofLp x).1)
  exact continuous_fst.comp
    (WithLp.prod_continuous_ofLp (p := 2) (α := GKEK.Pos d) (β := GKEK.Pos d))

/-- A terminal that is the closure of a bounded domain is compact. -/
private theorem cf_terminal_compact {A : Set (GKEK.Phase d)}
    (hA : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure A) : IsCompact A := by
  obtain ⟨Ω, ⟨hb, -, -⟩, rfl⟩ := hA
  exact hb.isCompact_closure

/-- The projected boundary source is carried by the projected terminal. -/
private theorem cf_proj_null {A : Set (GKEK.Phase d)} (hAc : IsCompact A)
    (μ : Measure (GKEK.Phase d)) (hsupp : μ (frontier A)ᶜ = 0) :
    (Measure.map GKEK.Phase.q μ) (GKEK.projQ A)ᶜ = 0 := by
  have hqcont := cf_phase_q_continuous (d := d)
  have hKA : IsCompact (GKEK.projQ A) := hAc.image hqcont
  rw [Measure.map_apply hqcont.measurable hKA.isClosed.measurableSet.compl]
  refine measure_mono_null (show GKEK.Phase.q ⁻¹' (GKEK.projQ A)ᶜ ⊆ (frontier A)ᶜ from
    fun x hx hfr => ?_) hsupp
  exact hx ⟨x, hAc.isClosed.frontier_subset hfr, rfl⟩

/-- The projected source mass on the interior side, for large cutoffs, is the boundary mass. -/
private theorem cf_lhs_eventually {A B : Set (GKEK.Phase d)} (hAc : IsCompact A)
    (hBc : IsCompact B) (O : Set (GKEK.Pos d)) (hAO : GKEK.projQ A ⊆ O)
    (hBO : GKEK.projQ B ⊆ (closure O)ᶜ) (μA μB : Measure (GKEK.Phase d))
    (hμAsupp : μA ((frontier A)ᶜ) = 0) (hμBsupp : μB ((frontier B)ᶜ) = 0) :
    ∀ᶠ n : ℕ in atTop,
      (∫ q in O, cfCut n q ∂(Measure.map GKEK.Phase.q μA)) -
          ∫ q in O, cfCut n q ∂(Measure.map GKEK.Phase.q μB) = (μA (frontier A)).toReal := by
  have hqcont := cf_phase_q_continuous (d := d)
  have hKA : IsCompact (GKEK.projQ A) := hAc.image hqcont
  have hKB : IsCompact (GKEK.projQ B) := hBc.image hqcont
  have hαnull := cf_proj_null hAc μA hμAsupp
  have hβnull := cf_proj_null hBc μB hμBsupp
  have hβO : (Measure.map GKEK.Phase.q μB).restrict O = 0 := by
    refine Measure.restrict_eq_zero.2 (measure_mono_null
      (show O ⊆ (GKEK.projQ B)ᶜ from fun y hy hyB => ?_) hβnull)
    exact (hBO hyB) (subset_closure hy)
  have hαO : (Measure.map GKEK.Phase.q μA).restrict O = Measure.map GKEK.Phase.q μA :=
    Measure.restrict_eq_self_of_ae_mem (by
      have : ∀ᵐ y ∂(Measure.map GKEK.Phase.q μA), y ∈ GKEK.projQ A := by
        rw [ae_iff]; exact hαnull
      exact this.mono (fun y hy => hAO hy))
  obtain ⟨R, hR⟩ := hKA.isBounded.subset_closedBall (0 : GKEK.Pos d)
  obtain ⟨N, hN⟩ := exists_nat_ge R
  filter_upwards [eventually_ge_atTop N] with n hn
  have hRn : R ≤ (n : ℝ) + 1 := by
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hone : ∀ᵐ y ∂(Measure.map GKEK.Phase.q μA), cfCut n y = 1 := by
    have : ∀ᵐ y ∂(Measure.map GKEK.Phase.q μA), y ∈ GKEK.projQ A := by
      rw [ae_iff]; exact hαnull
    refine this.mono (fun y hy => cfCut_eq_one n y ?_)
    have := hR hy
    rw [mem_closedBall_zero_iff] at this
    linarith
  have hmass : (Measure.map GKEK.Phase.q μA) univ = μA (frontier A) := by
    rw [Measure.map_apply hqcont.measurable MeasurableSet.univ, preimage_univ,
      ← measure_add_measure_compl (μ := μA) isClosed_frontier.measurableSet, hμAsupp, add_zero]
  rw [hαO, hβO, integral_congr_ae hone]
  simp [integral_const, measureReal_def, hmass]

end Terminal

/-! ### The main theorem -/

section Main

variable {d : ℕ}

/-- The exponential weight is integrable on a cut of finite weighted area. -/
private theorem cf_weight_integrable (U : Pos d → ℝ) (hUcont : Continuous U) {ε : ℝ}
    (S : Set (Pos d)) (hfin : ∫⁻ q in S, ENNReal.ofReal (Real.exp (-U q / ε)) ∂μHE[d - 1] < ⊤) :
    Integrable (fun q => Real.exp (-U q / ε)) (μHE[d - 1].restrict S) := by
  refine ⟨(Real.continuous_exp.comp (hUcont.neg.div_const ε)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun q => (Real.exp_pos _).le)]
  exact hfin

/-- Equation (sh:eq:configuration-flux): for every `ε > 0` the selected forward potential `h` is
continuous with values in `[0, 1]`, the four finite equilibrium measures of equation (eq:ek-sources)
carry the common boundary source mass of equation (eq:ek-source-mass), and for every open one-sided
`C¹` cut `O` separating the projected terminals with finite weighted area there is an outward unit
normal `ν` such that the real boundary source mass `c_ε` equals the flux `∫_{∂O} ⟨j_ε, ν⟩ dσ` of the
configuration current and is at most `k_ε ∫_{∂O} exp (-U/ε) dσ`. -/
theorem cuspConfigurationFluxIdentity {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ) (qa qb : Pos d)
    (hstand : GKEK.Standing U qa qb) (lam γ ε : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (hγ : 0 < γ) (hε : 0 < ε) (A B : Set (Phase d)) (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B) (hAB : Disjoint A B) :
    let h := GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
    let j := (cuspCurrentData U ε h).current
    ∃ μA μB ηA ηB : Measure (Phase d), IsFiniteMeasure μA ∧ IsFiniteMeasure μB ∧
      IsFiniteMeasure ηA ∧ IsFiniteMeasure ηB ∧
      μA ((frontier A)ᶜ) = 0 ∧ μB ((frontier B)ᶜ) = 0 ∧
      ηA ((frontier A)ᶜ) = 0 ∧ ηB ((frontier B)ᶜ) = 0 ∧
      (∀ φ, GKEK.IsPhaseTest φ →
        GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε h φ =
          (∫ x, φ x ∂μA) - ∫ x, φ x ∂μB) ∧
      GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
        (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) ηA ηB ∧
      GKEK.Internal.Assembly.sourceCapacityMass A ηA = μA (frontier A) ∧
      GKEK.Internal.Assembly.sourceCapacityMass A ηA < ⊤ ∧
      Continuous h ∧ (∀ x, 0 ≤ h x ∧ h x ≤ 1) ∧
      ∀ O, IsOpen O → GKEK.IsC1Domain O hd → GKEK.projQ A ⊆ O →
        GKEK.projQ B ⊆ (closure O)ᶜ →
        (∫⁻ q in frontier O, ENNReal.ofReal (Real.exp (-U q / ε)) ∂μHE[d - 1] < ⊤) →
        ∃ ν, CuspOutwardUnitNormal O hd ν ∧
          ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A ηA) =
            ∫ q in frontier O, inner ℝ (j q) (ν q) ∂μHE[d - 1] ∧
          ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A ηA) ≤
            (cuspCurrentData U ε h).prefactor *
              ∫ q in frontier O, Real.exp (-U q / ε) ∂μHE[d - 1] := by
  intro h j
  have hstand' := hstand
  obtain ⟨hUlip, hU0, hUconf, hqab, hminima⟩ := hstand
  have hd1 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with hd0 | hd0
    · subst hd0
      exact absurd (Subsingleton.elim qa qb) hqab
    · exact hd0
  have hqaMin : IsLocalMin U qa := by
    change qa ∈ {q | IsLocalMin U q}
    rw [hminima]
    simp
  have hqbMin : IsLocalMin U qb := by
    change qb ∈ {q | IsLocalMin U q}
    rw [hminima]
    simp
  have hmin : ∀ q, IsLocalMin U q → q = qa ∨ q = qb := by
    intro q hq
    have hq' : q ∈ ({qa, qb} : Set (Pos d)) := by
      rw [← hminima]
      exact hq
    simpa [Set.mem_insert_iff] using hq'
  obtain ⟨hAcl, hAwell, hAball⟩ := cfTerminalData hd1 hA
  obtain ⟨hBcl, hBwell, hBball⟩ := cfTerminalData hd1 hB
  obtain ⟨μA, μB, ηA, ηB, hμAfin, hμBfin, hηAfin, hηBfin, hμAsupp, hμBsupp, hηAsupp, hηBsupp,
    hforward, hsrc, -⟩ :=
    GKEK.Internal.Assembly.ekSources hd1 U qa qb hqaMin hqbMin hqab hmin hUlip hU0 hUconf γ ε
      hγ hε lam hlevel A B hAcl hBcl hAB hAwell hBwell hAball hBball
  have hadjoint := hsrc.2.2.2.2.2.1
  have hmass : GKEK.Internal.Assembly.sourceCapacityMass A ηA = μA (frontier A) :=
    GKEK.Internal.Assembly.sourceMassCommon U qa qb hstand' γ ε hγ hε lam hlevel A B hAcl hBcl
      hAB hAwell hBwell hAball hBball μA μB ηA ηB ⟨hμAfin, hμBfin, hηAfin, hηBfin⟩
      ⟨hμAsupp, hηAsupp, hμBsupp, hηBsupp⟩ hforward hadjoint
  have hhalf := cuspCurrentHalfGaussian U qa qb hstand' lam γ ε hlevel A B hA hB hAB hγ hε
  have hdiv := cuspProjectEquilibriumDivergence U qa qb hstand' lam γ ε hlevel hγ hε A B hA hB
    hAB μA μB hμAfin hμBfin hμAsupp hμBsupp hforward
  have hhcont : Continuous h := hhalf.1
  have hjcont : Continuous j := hhalf.2.2.2.1
  have hjint : Integrable j volume := hhalf.2.2.2.2.1
  have hjbound : ∀ q, ‖j q‖ ≤ (cuspCurrentData U ε h).prefactor * Real.exp (-U q / ε) :=
    hhalf.2.2.2.2.2
  have hmasslt : GKEK.Internal.Assembly.sourceCapacityMass A ηA < ⊤ := by
    rw [hmass]
    exact measure_lt_top _ _
  refine ⟨μA, μB, ηA, ηB, hμAfin, hμBfin, hηAfin, hηBfin, hμAsupp, hμBsupp, hηAsupp, hηBsupp,
    hforward, hsrc, hmass, hmasslt, hhcont, hhalf.2.1, ?_⟩
  intro O hO hC1 hAO hBO hfin
  obtain ⟨ν, hν, hident⟩ := cuspLocalizedGaussGreen hd U qa qb hstand' lam γ ε hlevel.2 hlevel
    hγ hε A B hA hB hAB μA μB hμAfin hμBfin hμAsupp hμBsupp hdiv O hO hC1 hAO hBO
  refine ⟨ν, hν, ?_⟩
  have hAc := cf_terminal_compact hAcl
  have hBc := cf_terminal_compact hBcl
  have hweight := cf_weight_integrable U hUlip.continuous (frontier O) hfin
  have hGaesm := cfBoundary_aesm hd O hC1 hν hjcont
  have hGbound : ∀ q ∈ frontier O, ‖inner ℝ (j q) (ν q)‖ ≤
      (cuspCurrentData U ε h).prefactor * Real.exp (-U q / ε) := by
    intro q hq
    calc ‖inner ℝ (j q) (ν q)‖ ≤ ‖j q‖ * ‖ν q‖ := norm_inner_le_norm _ _
      _ = ‖j q‖ := by rw [cfNormal_norm hd hν hq, mul_one]
      _ ≤ _ := hjbound q
  have hGint : Integrable (fun q => inner ℝ (j q) (ν q)) (μHE[d - 1].restrict (frontier O)) :=
    Integrable.mono' (hweight.const_mul _) hGaesm
      ((ae_restrict_iff' isClosed_frontier.measurableSet).2 (Filter.Eventually.of_forall hGbound))
  have hlhs := cf_lhs_eventually hAc hBc O hAO hBO μA μB hμAsupp hμBsupp
  have hid : ∀ᶠ n : ℕ in atTop, (μA (frontier A)).toReal =
      ∫ q, cfCut n q * inner ℝ (j q) (ν q) ∂(μHE[d - 1].restrict (frontier O)) -
        ∫ q in O, fderiv ℝ (cfCut n) q (j q) := by
    filter_upwards [hlhs] with n hn
    rw [← hn, hident (cfCut n) (cfCut_contDiff n) (cfCut_hasCompactSupport n)]
    congr 2
    funext q
    rw [real_inner_comm, inner_gradient_left]
  have hflux := cf_flux_limit (μHE[d - 1].restrict (frontier O)) O hjcont hjint _ hGint _ hid
  rw [hmass]
  refine ⟨hflux, ?_⟩
  rw [hflux, ← integral_const_mul]
  refine integral_mono_ae hGint (hweight.const_mul _) ?_
  filter_upwards [(ae_restrict_iff' isClosed_frontier.measurableSet).2
    (Filter.Eventually.of_forall hGbound)] with q hq
  exact (le_abs_self _).trans hq

end Main

end GKEK.Internal.Cusp

end
