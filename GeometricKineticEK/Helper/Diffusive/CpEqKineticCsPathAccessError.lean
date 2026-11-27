/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsPathIbp
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsLayers
public import GeometricKineticEK.Helper.Diffusive.CpLemKineticCsAccess
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsModelIntegrals
public import GeometricKineticEK.Helper.Diffusive.ThmEkGeometricCapacityProfileMassLowerBounds
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsNorm
public import GeometricKineticEK.Helper.Diffusive.CgRemNeckReductionDefectTransfer
public import GeometricKineticEK.Helper.Capacity.CaThmEnergy
public import GeometricKineticEK.Helper.Wells.EqPotentialSelectionCapacityIdentification
public import GeometricKineticEK.Helper.Assembly.EqEkSourceMass
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsPathAccessError.CutoffData
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsPathAccessError.WeightBound
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsPathAccessError.ChartLayerL2
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsPathAccessError.WeightedIntegral
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsPathAccessError.Prefactor
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsPathAccessError.CoefficientBound
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsPathAccessError.ScaleDecay

/-! Equation (cp:eq:kinetic-cs-path-access-error). -/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal ContDiff

namespace GKEK.Internal.Diffusive

private theorem kineticCsPathAccessDeltaOverEps {delta : ℝ → ℝ}
    (hδratio : Tendsto (fun ε => delta ε / (ε * Real.log (1 / ε)))
      (𝓝[>] (0 : ℝ)) atTop) :
    Tendsto (fun ε => delta ε / ε) (𝓝[>] (0 : ℝ)) atTop := by
  have hlog : Tendsto (fun ε : ℝ => Real.log (1 / ε)) (𝓝[>] (0 : ℝ)) atTop := by
    have hlog' : Tendsto (fun ε : ℝ => Real.log (ε⁻¹)) (𝓝[>] (0 : ℝ)) atTop :=
      Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
    have heq : (fun ε : ℝ => Real.log (1 / ε)) = fun ε => Real.log (ε⁻¹) := by
      funext ε
      congr 1
      simp [one_div]
    rw [heq]
    exact hlog'
  have hprod := hδratio.atTop_mul_atTop₀ hlog
  apply (tendsto_congr' ?_).mp hprod
  filter_upwards [self_mem_nhdsWithin, hlog.eventually (eventually_gt_atTop 0)]
    with ε hε hεlog
  have hεne : ε ≠ 0 := ne_of_gt hε
  have hlogne : Real.log (1 / ε) ≠ 0 := ne_of_gt hεlog
  field_simp [hεne, hlogne]

private theorem kineticCsPathAccessPolynomialDecay {delta : ℝ → ℝ} {C N b : ℝ}
    (_hC : 0 < C) (hN : 0 ≤ N) (hb : 0 < b)
    (hδratio : Tendsto (fun ε => delta ε / (ε * Real.log (1 / ε)))
      (𝓝[>] (0 : ℝ)) atTop) :
    Tendsto (fun ε => C * ε ^ (-N) * Real.exp (-b * delta ε / (4 * ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hlog : Tendsto (fun ε : ℝ => Real.log (1 / ε)) (𝓝[>] (0 : ℝ)) atTop := by
    have hlog' : Tendsto (fun ε : ℝ => Real.log (ε⁻¹)) (𝓝[>] (0 : ℝ)) atTop :=
      Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
    have heq : (fun ε : ℝ => Real.log (1 / ε)) = fun ε => Real.log (ε⁻¹) := by
      funext ε
      congr 1
      simp [one_div]
    rw [heq]
    exact hlog'
  have hgain : Tendsto
      (fun ε => b * delta ε / (4 * ε) - N * Real.log (1 / ε))
      (𝓝[>] (0 : ℝ)) atTop := by
    rw [tendsto_atTop]
    intro R
    have hratio := hδratio.eventually_ge_atTop (4 * (N + max R 0 + 1) / b)
    have hlogevent := hlog.eventually (eventually_ge_atTop 1)
    filter_upwards [hratio, hlogevent, self_mem_nhdsWithin] with ε hratioε hlogε hε
    have hεpos : 0 < ε := hε
    have hlogpos : 0 < Real.log (1 / ε) := lt_of_lt_of_le zero_lt_one hlogε
    have hratioIdentity : delta ε / (4 * ε) =
        (delta ε / (ε * Real.log (1 / ε))) * Real.log (1 / ε) / 4 := by
      field_simp [ne_of_gt hεpos, ne_of_gt hlogpos]
    have hmul := mul_le_mul_of_nonneg_right hratioε (le_of_lt hlogpos)
    have hratioBound :
        (N + max R 0 + 1) * Real.log (1 / ε) ≤
          b * delta ε / (4 * ε) := by
      calc
        (N + max R 0 + 1) * Real.log (1 / ε) =
            (b / 4) * (4 * (N + max R 0 + 1) / b * Real.log (1 / ε)) := by
              field_simp [ne_of_gt hb]
        _ ≤ (b / 4) *
            (delta ε / (ε * Real.log (1 / ε)) * Real.log (1 / ε)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = b * delta ε / (4 * ε) := by
          have hid : delta ε / (ε * Real.log (1 / ε)) * Real.log (1 / ε) =
              delta ε / ε := by
            field_simp [ne_of_gt hεpos, ne_of_gt hlogpos]
          rw [hid]
          ring
    have hRbound : R ≤ (max R 0 + 1) * Real.log (1 / ε) := by
      have hM : R ≤ max R 0 := le_max_left _ _
      have hlog : 1 ≤ Real.log (1 / ε) := hlogε
      have hmax : 0 ≤ max R 0 := le_max_right _ _
      nlinarith [mul_nonneg hmax (sub_nonneg.mpr hlog)]
    nlinarith [hratioBound, hRbound]
  have harg : Tendsto
      (fun ε => -(b * delta ε / (4 * ε) - N * Real.log (1 / ε)))
      (𝓝[>] (0 : ℝ)) atBot := tendsto_neg_atTop_atBot.comp hgain
  have hexp := Real.tendsto_exp_atBot.comp harg
  have heq : (fun ε : ℝ => C * ε ^ (-N) * Real.exp (-b * delta ε / (4 * ε))) =ᶠ[
      𝓝[>] (0 : ℝ)] fun ε => C * Real.exp (-(b * delta ε / (4 * ε) -
        N * Real.log (1 / ε))) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεpos : 0 < ε := hε
    have hp : ε ^ (-N) = Real.exp (N * Real.log (1 / ε)) := by
      rw [Real.rpow_def_of_pos hεpos]
      congr 1
      rw [one_div, Real.log_inv]
      ring
    calc
      C * ε ^ (-N) * Real.exp (-b * delta ε / (4 * ε)) =
          C * (Real.exp (N * Real.log (1 / ε)) *
            Real.exp (-b * delta ε / (4 * ε))) := by
              rw [hp, ← mul_assoc]
      _ = C * Real.exp (N * Real.log (1 / ε) - b * delta ε / (4 * ε)) := by
        rw [← Real.exp_add]
        congr 2
        ring
      _ = C * Real.exp (-(b * delta ε / (4 * ε) - N * Real.log (1 / ε))) := by
        apply congrArg (fun x : ℝ => C * Real.exp x)
        ring
  have hconst : Tendsto (fun ε : ℝ =>
      C * Real.exp (-(b * delta ε / (4 * ε) - N * Real.log (1 / ε))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hCconst : Tendsto (fun _ : ℝ => C) (𝓝[>] (0 : ℝ)) (𝓝 C) :=
      tendsto_const_nhds
    simpa using hCconst.mul hexp
  exact Filter.Tendsto.congr' heq.symm hconst

private theorem kineticCsPathAccessSqrtAdd {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  by_contra h
  have hlt : Real.sqrt x + Real.sqrt y < Real.sqrt (x + y) := lt_of_not_ge h
  have hsquare := (sq_lt_sq₀ (add_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y))
      (Real.sqrt_nonneg (x + y))).2 hlt
  rw [Real.sq_sqrt (add_nonneg hx hy), add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy] at hsquare
  have hcross : 0 ≤ 2 * Real.sqrt x * Real.sqrt y := by positivity
  nlinarith


private theorem kineticCsPathAccessTerminalBall {d : ℕ} (U : GKEK.Pos d → ℝ) (lam : ℝ)
    (q : GKEK.Pos d) (A : Set (GKEK.Phase d)) (hA : GKEK.IsTerminal U lam q A) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (GKEK.Phase.mk q 0) r ⊆ A := by
  rcases hA.1 with ⟨θ, R, hθ, hR, hAeq⟩
  refine ⟨R / (2 + |θ|), div_pos hR (by positivity), ?_⟩
  intro x hx
  rw [hAeq, GKEK.tiltedEllipsoid]
  have hs : ‖x - GKEK.Phase.mk q 0‖ < R / (2 + |θ|) := by
    simpa [dist_eq_norm] using Metric.mem_ball.mp hx
  have hq : ‖x.q - q‖ ≤ ‖x - GKEK.Phase.mk q 0‖ := by
    have h := WithLp.norm_fst_le (GKEK.Pos d) (x - GKEK.Phase.mk q 0)
    simpa [GKEK.Phase.q, GKEK.Phase.mk] using h
  have hp : ‖x.p‖ ≤ ‖x - GKEK.Phase.mk q 0‖ := by
    have h := WithLp.norm_snd_le (GKEK.Pos d) (x - GKEK.Phase.mk q 0)
    simpa [GKEK.Phase.p, GKEK.Phase.mk] using h
  have hqR : ‖x.q - q‖ < R / (2 + |θ|) := lt_of_le_of_lt hq hs
  have hpR : ‖x.p‖ < R / (2 + |θ|) := lt_of_le_of_lt hp hs
  have hsecond : ‖x.p + θ • (x.q - q)‖ ≤
      (1 + |θ|) * ‖x - GKEK.Phase.mk q 0‖ := by
    calc
      ‖x.p + θ • (x.q - q)‖ ≤ ‖x.p‖ + ‖θ • (x.q - q)‖ := norm_add_le _ _
      _ = ‖x.p‖ + |θ| * ‖x.q - q‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖x - GKEK.Phase.mk q 0‖ + |θ| * ‖x - GKEK.Phase.mk q 0‖ :=
        add_le_add hp (mul_le_mul_of_nonneg_left hq (abs_nonneg θ))
      _ = (1 + |θ|) * ‖x - GKEK.Phase.mk q 0‖ := by ring
  have hsquare : (2 + |θ|) ^ 2 * ‖x - GKEK.Phase.mk q 0‖ ^ 2 < R ^ 2 := by
    have hden : 0 < 2 + |θ| := by positivity
    have hmul : ‖x - GKEK.Phase.mk q 0‖ * (2 + |θ|) < R := (lt_div_iff₀ hden).mp hs
    have hmul' : (2 + |θ|) * ‖x - GKEK.Phase.mk q 0‖ < R := by nlinarith [hmul]
    have hnonneg : 0 ≤ (2 + |θ|) * ‖x - GKEK.Phase.mk q 0‖ := by positivity
    have hRnn : 0 ≤ R := le_of_lt hR
    have := (sq_lt_sq₀ hnonneg hRnn).2 hmul'
    simpa [mul_pow] using this
  have hcoeff : 1 + (1 + |θ|) ^ 2 ≤ (2 + |θ|) ^ 2 := by
    nlinarith [sq_nonneg |θ|, abs_nonneg θ]
  have hq2 : ‖x.q - q‖ ^ 2 ≤ ‖x - GKEK.Phase.mk q 0‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hq
  have hsecond2 : ‖x.p + θ • (x.q - q)‖ ^ 2 ≤
      ((1 + |θ|) * ‖x - GKEK.Phase.mk q 0‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hsecond
  change ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2 ≤ R ^ 2
  apply le_of_lt
  calc
    ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2 ≤
        ‖x - GKEK.Phase.mk q 0‖ ^ 2 +
          ((1 + |θ|) * ‖x - GKEK.Phase.mk q 0‖) ^ 2 := add_le_add hq2 hsecond2
    _ ≤ (2 + |θ|) ^ 2 * ‖x - GKEK.Phase.mk q 0‖ ^ 2 := by
      nlinarith [sq_nonneg (‖x - GKEK.Phase.mk q 0‖), hcoeff]
    _ < R ^ 2 := hsquare

/-- Auxiliary output for equation (cp:eq:kinetic-cs-path-access-error): the energy construction and
uniqueness of the supplied adjoint source give positive source mass, the selected forward
representative's range, and continuity. -/
theorem kineticCsPathAccessSourceMassPos {d : ℕ} (U : GKEK.Pos d → ℝ)
    (γ : ℝ) (hγ : 0 < γ) (qa qb : GKEK.Pos d)
    (hStanding : GKEK.Standing U qa qb) (lam : ℝ)
    (A B : Set (GKEK.Phase d)) (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B) (hAB : Disjoint A B)
    (etaA etaB : ℝ → Measure (GKEK.Phase d))
    (hSource : ∀ ε, 0 < ε → GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
      (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) (etaA ε) (etaB ε))
    (ε : ℝ) (hε : 0 < ε) :
    0 < ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A (etaA ε)) ∧
      (∀ x, 0 ≤ GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x ∧
        GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x ≤ 1) ∧
      Continuous (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) := by
  have hd : 1 ≤ d := by
    by_contra h
    have hd0 : d = 0 := by omega
    subst d
    exact hStanding.ne (Subsingleton.elim _ _)
  have hdpos : 0 < d := by omega
  obtain ⟨c, hc, C, hconf0⟩ := hStanding.coercive
  let C₀ : ℝ := max C 0
  have hconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
    refine ⟨c, hc, C₀, le_max_right _ _, ?_⟩
    intro q
    have hC : C ≤ C₀ := le_max_left _ _
    dsimp [C₀]
    linarith [hconf0 q]
  have hconfWells : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
    rcases hconf with ⟨c, hc, C, hC, hconf⟩
    exact ⟨c, C, hc, hC, hconf⟩
  have hqa_min : IsLocalMin U qa := by
    have hmem : qa ∈ {q | IsLocalMin U q} := by rw [hStanding.minima]; simp
    exact hmem
  have hqb_min : IsLocalMin U qb := by
    have hmem : qb ∈ {q | IsLocalMin U q} := by rw [hStanding.minima]; simp
    exact hmem
  have hminima : ∀ q, IsLocalMin U q → q = qa ∨ q = qb := by
    intro q hq
    have hmem : q ∈ ({qa, qb} : Set (GKEK.Pos d)) := by
      rw [← hStanding.minima]
      exact hq
    simpa using hmem
  obtain ⟨rA, hrA, hAball⟩ := kineticCsPathAccessTerminalBall U lam qa A hA
  obtain ⟨rB, hrB, hBball⟩ := kineticCsPathAccessTerminalBall U lam qb B hB
  obtain ⟨A', B', hAeq, hBeq, hpack⟩ :=
    GKEK.Internal.Capacity.energyTheorem hd U hStanding.lip hStanding.nonneg hconf
      γ ε hγ hε qa qb lam A B hA hB hStanding.ne hAB
  rcases hpack with ⟨hAB', hk, hkStar, h, hStar, μA, μB, ηAgen, ηBgen, G,
    hpoint, hrange, hstationary, hcontinuous, hholder,
    hfiniteA, hfiniteB, hfiniteηA, hfiniteηB,
    hfrontA, hfrontB, hfrontηA, hfrontηB,
    hpairForward, hpairAdjoint,
    hcontA, hcontB, hcontηA, hcontηB,
    hsourceMassEq, hWeakGrad, hGMem, hmassEnergy, hExterior,
    hboundaryA, hboundaryB, hpositive⟩
  have hA_ball : Metric.ball (GKEK.Phase.mk qa 0) rA ⊆ A'.1 := by rw [hAeq]; exact hAball
  have hB_ball : Metric.ball (GKEK.Phase.mk qb 0) rB ⊆ B'.1 := by rw [hBeq]; exact hBball
  have hA_well : A'.1 ⊆ GKEK.well U lam (GKEK.Phase.mk qa 0) := by rw [hAeq]; exact hA.2
  have hB_well : B'.1 ⊆ GKEK.well U lam (GKEK.Phase.mk qb 0) := by rw [hBeq]; exact hB.2
  have hselected := GKEK.Internal.Wells.potentialSelectionCapacityIdentification
    hdpos U hStanding.lip hStanding.nonneg hconfWells qa qb hqa_min hqb_min
    hStanding.ne hminima γ ε lam rA rB hγ hε hrA hrB A' B' hAB' hA_ball hB_ball
    hA_well hB_well .adjoint hkStar hStar
    (fun k => (hstationary k).2) (fun x => (hpoint x).2)
  have hselectedEq : GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B = hStar := by
    funext x
    rw [← hAeq, ← hBeq]
    exact hselected.1 x
  rcases hSource ε hε with
    ⟨hfiniteGivenA, hfiniteGivenB, hfrontGivenA, hfrontGivenB, hzeroOnB, hpairGiven, hunique⟩
  have hpairGen : ∀ φ, GKEK.IsPhaseTest φ →
      GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε
        (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) φ =
        (∫ x, φ x ∂ηAgen) - ∫ x, φ x ∂ηBgen := by
    intro φ hφ
    rw [hselectedEq]
    exact hpairAdjoint φ hφ
  obtain ⟨hEtaAeq, hEtaBeq⟩ := hunique ηAgen ηBgen hfiniteηA hfiniteηB
    hfrontηA hfrontηB hpairGen
  have hmassEq : GKEK.Internal.Assembly.sourceCapacityMass A μA =
      GKEK.Internal.Assembly.sourceCapacityMass A (etaA ε) :=
    hsourceMassEq.trans (congrArg (GKEK.Internal.Assembly.sourceCapacityMass A) hEtaAeq)
  have hmassPos : 0 < ENNReal.toReal
      (GKEK.Internal.Assembly.sourceCapacityMass A (etaA ε)) := by
    rw [← hmassEq]
    exact hpositive
  have hselectedForward := GKEK.Internal.Wells.potentialSelectionCapacityIdentification
    hdpos U hStanding.lip hStanding.nonneg hconfWells qa qb hqa_min hqb_min
    hStanding.ne hminima γ ε lam rA rB hγ hε hrA hrB A' B' hAB' hA_ball hB_ball
    hA_well hB_well .forward hk h
    (fun k => (hstationary k).1) (fun x => (hpoint x).1)
  have hselectedForwardEq : GKEK.Internal.Wells.selectedForwardPotential U γ ε A B = h := by
    funext x
    rw [← hAeq, ← hBeq]
    exact hselectedForward x
  refine ⟨hmassPos, ?_, ?_⟩
  · intro x
    rw [hselectedForwardEq]
    exact ⟨(hrange x).1, (hrange x).2.1⟩
  · rw [hselectedForwardEq]
    exact hcontinuous


private theorem kineticCsPathAccessCutoffClampLipschitz
    (theta : KineticProfileCutoff) :
    ∃ K : ℝ≥0, LipschitzWith K
      (fun t : ℝ => theta.toFun (Set.projIcc (0 : ℝ) 2 (by norm_num) t)) := by
  obtain ⟨K, hK⟩ := ContDiffOn.exists_lipschitzOnWith
    (theta.smooth.mono Set.Icc_subset_Ici_self) (by simp) (convex_Icc (0 : ℝ) 2)
      isCompact_Icc
  refine ⟨K * 1, ?_⟩
  have h1 : LipschitzWith K ((Icc (0 : ℝ) 2).domRestrict theta.toFun) :=
    lipschitzOnWith_iff_restrict.1 hK
  exact h1.comp (LipschitzWith.projIcc (by norm_num))

private theorem kineticCsPathAccessClampEq (theta : KineticProfileCutoff)
    {t : ℝ} (ht : 0 ≤ t) :
    theta.toFun (Set.projIcc (0 : ℝ) 2 (by norm_num) t) = theta.toFun t := by
  by_cases h2 : t ≤ 2
  · rw [Set.projIcc_of_mem _ ⟨ht, h2⟩]
  · rw [Set.projIcc_of_right_le _ (le_of_lt (not_le.1 h2))]
    rw [theta.zero _ le_rfl, theta.zero t (le_of_lt (not_le.1 h2))]

private theorem kineticCsPathAccessCutoffLocallyLipschitz
    (theta : KineticProfileCutoff) {g : ℝ → ℝ} (hg : LocallyLipschitz g)
    (hgnonneg : ∀ s, 0 ≤ g s) {delta : ℝ → ℝ} (hdelta : ∀ ε, 0 < ε → 0 < delta ε) :
    ∀ ε, 0 < ε → LocallyLipschitz (fun s => theta.toFun (g s / delta ε)) := by
  obtain ⟨K, hK⟩ := kineticCsPathAccessCutoffClampLipschitz theta
  intro ε hε
  have hdiv : LocallyLipschitz (fun t : ℝ => t / delta ε) :=
    ContDiff.locallyLipschitz (𝕂 := ℝ) (contDiff_id.div_const (delta ε))
  have hcomp : LocallyLipschitz
      (fun s => theta.toFun (Set.projIcc (0 : ℝ) 2 (by norm_num) (g s / delta ε))) :=
    hK.locallyLipschitz.comp (hdiv.comp hg)
  have heq : (fun s => theta.toFun (Set.projIcc (0 : ℝ) 2 (by norm_num)
      (g s / delta ε))) = fun s => theta.toFun (g s / delta ε) := by
    funext s
    exact kineticCsPathAccessClampEq theta (div_nonneg (hgnonneg s) (le_of_lt (hdelta ε hε)))
  rw [heq] at hcomp
  exact hcomp

private theorem kineticCsPathAccessDerivativeActive
    (theta : KineticProfileCutoff) {g : ℝ → ℝ}
    (hgnonneg : ∀ s, 0 ≤ g s) {delta : ℝ} (hdelta : 0 < delta)
    (s : ℝ) (hactive : deriv (fun t => theta.toFun (g t / delta)) s ≠ 0) :
    delta < g s ∧ g s < 2 * delta := by
  have harg : ∀ t, g t / delta ∈ Set.Ici (0 : ℝ) :=
    fun t => Set.mem_Ici.mpr (div_nonneg (hgnonneg t) hdelta.le)
  have hval : theta.toFun (g s / delta) ∈ Set.Icc (0 : ℝ) 1 :=
    theta.range _ (harg s)
  have hnotlow : ¬ g s ≤ delta := by
    intro hlow
    have hψs : theta.toFun (g s / delta) = 1 :=
      theta.one (g s / delta) ⟨div_nonneg (hgnonneg s) hdelta.le,
        (div_le_one hdelta).2 hlow⟩
    have hmax : IsLocalMax (fun t => theta.toFun (g t / delta)) s := by
      change ∀ᶠ t in 𝓝 s, theta.toFun (g t / delta) ≤ theta.toFun (g s / delta)
      filter_upwards [] with t
      rw [hψs]
      exact (theta.range _ (harg t)).2
    exact hactive hmax.deriv_eq_zero
  have hnotupper : ¬ 2 * delta ≤ g s := by
    intro hupper
    have hψs : theta.toFun (g s / delta) = 0 := by
      apply theta.zero
      exact (le_div_iff₀ hdelta).2 hupper
    have hmin : IsLocalMin (fun t => theta.toFun (g t / delta)) s := by
      change (fun _ : ℝ => theta.toFun (g s / delta)) ≤ᶠ[𝓝 s]
        fun t => theta.toFun (g t / delta)
      filter_upwards [] with t
      rw [hψs]
      exact (theta.range _ (harg t)).1
    exact hactive hmin.deriv_eq_zero
  exact ⟨lt_of_not_ge hnotlow, lt_of_not_ge hnotupper⟩

private theorem kineticCsPathAccessChartMeasurePreserving {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ a Hstar rstar : ℝ) (hγ : 0 < γ)
    (qa qb : GKEK.Pos d) (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY) :
    MeasurePreserving (fun c : GKEK.Chart (2 * d - 1) => z + P c) volume volume := by
  obtain ⟨hn, hnp, hE, ha, hP⟩ := hSaddle.chart
  have hPnorm := GKEK.Internal.Assembly.ekChartNormDet γ hγ n E P a hn hnp hE ha hP
  have hphase : Module.finrank ℝ (GKEK.Phase d) = d + d := by
    calc
      Module.finrank ℝ (GKEK.Phase d) = Module.finrank ℝ (GKEK.Pos d × GKEK.Pos d) :=
        (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).finrank_eq
      _ = d + d := by simp [GKEK.Pos, Module.finrank_prod]
  have hchartDim : Module.finrank ℝ (GKEK.Chart (2 * d - 1)) = 2 * d := by
    calc
      Module.finrank ℝ (GKEK.Chart (2 * d - 1)) =
          Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) :=
        (WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)))).finrank_eq
      _ = 1 + (2 * d - 1) := by simp
      _ = 2 * d := by omega
  have hphaseDim : Module.finrank ℝ (GKEK.Phase d) = 2 * d := by
    rw [hd]
    omega
  have hdim : Module.finrank ℝ (GKEK.Chart (2 * d - 1)) =
      Module.finrank ℝ (GKEK.Phase d) := hchartDim.trans hphaseDim.symm
  have hPMP : MeasurePreserving P volume volume := by
    refine ⟨P.continuous.measurable, ?_⟩
    apply Measure.ext
    intro s hs
    rw [Measure.map_apply P.continuous.measurable hs]
    have hi := P.toLinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume
      (P ⁻¹' s)
    have himage : P.toLinearMap '' (P ⁻¹' s) = s := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        refine ⟨P.symm x, ?_, P.apply_symm_apply x⟩
        change P (P.symm x) ∈ s
        simpa using hx
    rw [himage, hPnorm] at hi
    simp only [ENNReal.ofReal_one, one_mul] at hi
    have hmeasure : Measure.euclideanHausdorffMeasure
        (Module.finrank ℝ (GKEK.Chart (2 * d - 1))) =
          (volume : Measure (GKEK.Phase d)) := by
      rw [hdim, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    rw [hmeasure] at hi
    simpa using hi.symm
  exact (measurePreserving_add_left volume z).comp hPMP

private def kineticCsPathAccessProductHomeomorph {d : ℕ} (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) :
    (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) ≃ₜ GKEK.Phase d :=
  (((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
      (EuclideanSpace ℝ (Fin (2 * d - 1)))).symm.trans P).toHomeomorph).trans
    (Homeomorph.addLeft z)

private theorem kineticCsPathAccessProductMeasurePreserving {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ a Hstar rstar : ℝ) (hγ : 0 < γ)
    (qa qb : GKEK.Pos d) (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY) :
    MeasurePreserving
      (kineticCsPathAccessProductHomeomorph z P) volume volume := by
  have hchart := kineticCsPathAccessChartMeasurePreserving hd U γ a Hstar rstar hγ
    qa qb z n E P IY hSaddle
  have htoLp : MeasurePreserving
      (WithLp.toLp 2 : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) →
        GKEK.Chart (2 * d - 1)) volume volume :=
    WithLp.volume_preserving_toLp ℝ (EuclideanSpace ℝ (Fin (2 * d - 1)))
  change MeasurePreserving (fun p => z + P (WithLp.toLp 2 p)) volume volume
  exact hchart.comp htoLp

private theorem kineticCsPathAccessIntegralPreimage {α β : Type*}
    [MeasureSpace α] [MeasureSpace β] [NormedAddCommGroup β] [NormedSpace ℝ β]
    {Φ : α → β} (hMP : MeasurePreserving Φ volume volume)
    (hEmb : MeasurableEmbedding Φ) (S : Set β) (hS : MeasurableSet S)
    (f : β → ℝ) :
    ∫ x in Φ ⁻¹' S, f (Φ x) = ∫ y in S, f y := by
  have hpre : MeasurableSet (Φ ⁻¹' S) := hEmb.measurable hS
  calc
    ∫ x in Φ ⁻¹' S, f (Φ x) =
        ∫ x, (Φ ⁻¹' S).indicator (fun x => f (Φ x)) x :=
      (integral_indicator hpre).symm
    _ = ∫ x, S.indicator f (Φ x) := by
      congr 1
    _ = ∫ y, S.indicator f y := hMP.integral_comp hEmb _
    _ = ∫ y in S, f y := integral_indicator hS

private theorem kineticCsPathAccessRestrictIndicatorIntegral {α : Type*}
    [MeasurableSpace α] (μ : Measure α) (S T : Set α) (hT : MeasurableSet T)
    (f : α → ℝ) :
    ∫ x, T.indicator f x ∂μ.restrict S = ∫ x in T ∩ S, f x ∂μ := by
  rw [integral_indicator hT, Measure.restrict_restrict hT]

private theorem kineticCsPathAccessProductPointInMinusLayer {d : ℕ}
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    {delta s : ℝ} (hdelta : 0 < delta) (hs : s < 0)
    (y : EuclideanSpace ℝ (Fin (2 * d - 1)))
    (hgs : delta < g s ∧ g s < 2 * delta) (hGy : G y < (1 / 32 : ℝ) * delta) :
    z + P (WithLp.toLp 2 (s, y)) ∈
      GKEK.Internal.Diffusive.kineticCsLayerMinus z P g G delta := by
  rw [(GKEK.Internal.Diffusive.kineticCsLayers z P g G delta hdelta).1]
  refine ⟨WithLp.toLp 2 (s, y), ?_, rfl⟩
  change s < 0 ∧ delta < g s ∧ g s < 2 * delta ∧ G y < (1 / 32 : ℝ) * delta
  exact ⟨hs, hgs.1, hgs.2, hGy⟩

private theorem kineticCsPathAccessProductPointInPlusLayer {d : ℕ}
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    {delta s : ℝ} (hdelta : 0 < delta) (hs : 0 < s)
    (y : EuclideanSpace ℝ (Fin (2 * d - 1)))
    (hgs : delta < g s ∧ g s < 2 * delta) (hGy : G y < (1 / 32 : ℝ) * delta) :
    z + P (WithLp.toLp 2 (s, y)) ∈
      GKEK.Internal.Diffusive.kineticCsLayerPlus z P g G delta := by
  rw [(GKEK.Internal.Diffusive.kineticCsLayers z P g G delta hdelta).2]
  refine ⟨WithLp.toLp 2 (s, y), ?_, rfl⟩
  change 0 < s ∧ delta < g s ∧ g s < 2 * delta ∧ G y < (1 / 32 : ℝ) * delta
  exact ⟨hs, hgs.1, hgs.2, hGy⟩

private theorem kineticCsPathAccessLayerMinusMeasurable {d : ℕ}
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (delta : ℝ) (hdelta : 0 < delta) (hg : Continuous g) (hG : Continuous G) :
    MeasurableSet (GKEK.Internal.Diffusive.kineticCsLayerMinus z P g G delta) := by
  rw [(GKEK.Internal.Diffusive.kineticCsLayers z P g G delta hdelta).1]
  let T : GKEK.Chart (2 * d - 1) ≃ₜ GKEK.Phase d :=
    P.toHomeomorph.trans (Homeomorph.addLeft z)
  have hcoord : Continuous (WithLp.ofLp : GKEK.Chart (2 * d - 1) →
      ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
      (EuclideanSpace ℝ (Fin (2 * d - 1)))).continuous
  have hfirst : Continuous (fun c : GKEK.Chart (2 * d - 1) =>
      (WithLp.ofLp c).1) := continuous_fst.comp hcoord
  have hsecond : Continuous (fun c : GKEK.Chart (2 * d - 1) =>
      (WithLp.ofLp c).2) := continuous_snd.comp hcoord
  have hprofile : Continuous (fun c : GKEK.Chart (2 * d - 1) =>
      g (WithLp.ofLp c).1) := hg.comp hfirst
  have htransverse : Continuous (fun c : GKEK.Chart (2 * d - 1) =>
      G (WithLp.ofLp c).2) := hG.comp hsecond
  have hset : IsOpen {c : GKEK.Chart (2 * d - 1) |
      (WithLp.ofLp c).1 < 0 ∧ delta < g (WithLp.ofLp c).1 ∧
        g (WithLp.ofLp c).1 < 2 * delta ∧
          G (WithLp.ofLp c).2 < (1 / 32 : ℝ) * delta} := by
    have h1 : IsOpen {c : GKEK.Chart (2 * d - 1) | (WithLp.ofLp c).1 < 0} :=
      isOpen_lt hfirst continuous_const
    have h2 : IsOpen {c : GKEK.Chart (2 * d - 1) |
        delta < g (WithLp.ofLp c).1} := isOpen_lt continuous_const hprofile
    have h3 : IsOpen {c : GKEK.Chart (2 * d - 1) |
        g (WithLp.ofLp c).1 < 2 * delta} := isOpen_lt hprofile continuous_const
    have h4 : IsOpen {c : GKEK.Chart (2 * d - 1) |
        G (WithLp.ofLp c).2 < (1 / 32 : ℝ) * delta} :=
      isOpen_lt htransverse continuous_const
    simpa only [Set.ofPred_and] using h1.inter (h2.inter (h3.inter h4))
  exact (T.isOpen_image.mpr hset).measurableSet

private theorem kineticCsPathAccessMinusPreimageBounded {d : ℕ}
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (delta r₀ : ℝ) (hdelta : 0 < delta) (hsmall : 2 * delta < r₀)
    (hgbdd : Bornology.IsBounded {s | g s < r₀})
    (hGBdd : Bornology.IsBounded {y | G y < r₀}) :
    Bornology.IsBounded
      ((kineticCsPathAccessProductHomeomorph z P) ⁻¹'
        GKEK.Internal.Diffusive.kineticCsLayerMinus z P g G delta) := by
  let H := kineticCsPathAccessProductHomeomorph z P
  have hsub : H ⁻¹' GKEK.Internal.Diffusive.kineticCsLayerMinus z P g G delta ⊆
      {p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) |
        g p.1 < r₀ ∧ G p.2 < r₀} := by
    intro p hp
    rw [(GKEK.Internal.Diffusive.kineticCsLayers z P g G delta hdelta).1] at hp
    rcases hp with ⟨c, hc, hEq⟩
    have hphase : z + P (WithLp.toLp 2 p) = z + P c := by
      change z + P c = z + P (WithLp.toLp 2 p) at hEq
      exact hEq.symm
    have hcoord : WithLp.toLp 2 p = c := P.injective (add_left_cancel hphase)
    have hp' : p = WithLp.ofLp c := by
      calc
        p = WithLp.ofLp (WithLp.toLp 2 p) := by simp
        _ = WithLp.ofLp c := congrArg WithLp.ofLp hcoord
    rw [hp']
    have hgc : g (WithLp.ofLp c).1 < r₀ := lt_trans hc.2.2.1 hsmall
    have hGc : G (WithLp.ofLp c).2 < r₀ := by
      have hδr : (1 / 32 : ℝ) * delta < r₀ := by nlinarith [hsmall]
      exact lt_trans hc.2.2.2 hδr
    exact ⟨hgc, hGc⟩
  exact (hgbdd.prod hGBdd).subset hsub

private theorem kineticCsPathAccessLayerPlusMeasurable {d : ℕ}
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (delta : ℝ) (hdelta : 0 < delta) (hg : Continuous g) (hG : Continuous G) :
    MeasurableSet (GKEK.Internal.Diffusive.kineticCsLayerPlus z P g G delta) := by
  rw [(GKEK.Internal.Diffusive.kineticCsLayers z P g G delta hdelta).2]
  let T : GKEK.Chart (2 * d - 1) ≃ₜ GKEK.Phase d :=
    P.toHomeomorph.trans (Homeomorph.addLeft z)
  have hcoord : Continuous (WithLp.ofLp : GKEK.Chart (2 * d - 1) →
      ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
      (EuclideanSpace ℝ (Fin (2 * d - 1)))).continuous
  have hfirst : Continuous (fun c : GKEK.Chart (2 * d - 1) =>
      (WithLp.ofLp c).1) := continuous_fst.comp hcoord
  have hsecond : Continuous (fun c : GKEK.Chart (2 * d - 1) =>
      (WithLp.ofLp c).2) := continuous_snd.comp hcoord
  have hprofile : Continuous (fun c : GKEK.Chart (2 * d - 1) =>
      g (WithLp.ofLp c).1) := hg.comp hfirst
  have htransverse : Continuous (fun c : GKEK.Chart (2 * d - 1) =>
      G (WithLp.ofLp c).2) := hG.comp hsecond
  have hset : IsOpen {c : GKEK.Chart (2 * d - 1) |
      0 < (WithLp.ofLp c).1 ∧ delta < g (WithLp.ofLp c).1 ∧
        g (WithLp.ofLp c).1 < 2 * delta ∧
          G (WithLp.ofLp c).2 < (1 / 32 : ℝ) * delta} := by
    have h1 : IsOpen {c : GKEK.Chart (2 * d - 1) | 0 < (WithLp.ofLp c).1} :=
      isOpen_lt continuous_const hfirst
    have h2 : IsOpen {c : GKEK.Chart (2 * d - 1) |
        delta < g (WithLp.ofLp c).1} := isOpen_lt continuous_const hprofile
    have h3 : IsOpen {c : GKEK.Chart (2 * d - 1) |
        g (WithLp.ofLp c).1 < 2 * delta} := isOpen_lt hprofile continuous_const
    have h4 : IsOpen {c : GKEK.Chart (2 * d - 1) |
        G (WithLp.ofLp c).2 < (1 / 32 : ℝ) * delta} :=
      isOpen_lt htransverse continuous_const
    simpa only [Set.ofPred_and] using h1.inter (h2.inter (h3.inter h4))
  exact (T.isOpen_image.mpr hset).measurableSet

private theorem kineticCsPathAccessPlusPreimageBounded {d : ℕ}
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (delta r₀ : ℝ) (hdelta : 0 < delta) (hsmall : 2 * delta < r₀)
    (hgbdd : Bornology.IsBounded {s | g s < r₀})
    (hGBdd : Bornology.IsBounded {y | G y < r₀}) :
    Bornology.IsBounded
      ((kineticCsPathAccessProductHomeomorph z P) ⁻¹'
        GKEK.Internal.Diffusive.kineticCsLayerPlus z P g G delta) := by
  let H := kineticCsPathAccessProductHomeomorph z P
  have hsub : H ⁻¹' GKEK.Internal.Diffusive.kineticCsLayerPlus z P g G delta ⊆
      {p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) |
        g p.1 < r₀ ∧ G p.2 < r₀} := by
    intro p hp
    rw [(GKEK.Internal.Diffusive.kineticCsLayers z P g G delta hdelta).2] at hp
    rcases hp with ⟨c, hc, hEq⟩
    have hphase : z + P (WithLp.toLp 2 p) = z + P c := by
      change z + P c = z + P (WithLp.toLp 2 p) at hEq
      exact hEq.symm
    have hcoord : WithLp.toLp 2 p = c := P.injective (add_left_cancel hphase)
    have hp' : p = WithLp.ofLp c := by
      calc
        p = WithLp.ofLp (WithLp.toLp 2 p) := by simp
        _ = WithLp.ofLp c := congrArg WithLp.ofLp hcoord
    rw [hp']
    have hgc : g (WithLp.ofLp c).1 < r₀ := lt_trans hc.2.2.1 hsmall
    have hGc : G (WithLp.ofLp c).2 < r₀ := by
      have hδr : (1 / 32 : ℝ) * delta < r₀ := by nlinarith [hsmall]
      exact lt_trans hc.2.2.2 hδr
    exact ⟨hgc, hGc⟩
  exact (hgbdd.prod hGBdd).subset hsub

/-- Reproof of the chart remainder regularity used in the path mass module. This local copy keeps
the imports of this file minimal. -/
private theorem kineticCsPathAccessRemainderLocallyLipschitz {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar : ℝ) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (hg : ConvexOn ℝ Set.univ g) (hG : ConvexOn ℝ Set.univ G) :
    LocallyLipschitz (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
      GKEK.ham U (z + P (WithLp.toLp 2 c)) - (Hstar - g c.1 + G c.2)) := by
  have hqLip : LocallyLipschitz (fun x : GKEK.Phase d => x.q) := by
    let L : GKEK.Phase d →L[ℝ] GKEK.Pos d := WithLp.fstL 2 ℝ _ _
    have hL : LocallyLipschitz (fun x : GKEK.Phase d => L x) :=
      L.lipschitzWith.locallyLipschitz
    simpa [L, GKEK.Phase.q] using hL
  have hpLip : LocallyLipschitz (fun x : GKEK.Phase d => x.p) := by
    let L : GKEK.Phase d →L[ℝ] GKEK.Pos d := WithLp.sndL 2 ℝ _ _
    have hL : LocallyLipschitz (fun x : GKEK.Phase d => L x) :=
      L.lipschitzWith.locallyLipschitz
    simpa [L, GKEK.Phase.p] using hL
  have hnorm : LipschitzWith 1 (fun p : GKEK.Pos d => ‖p‖) :=
    LipschitzWith.of_dist_le_mul fun p q => by
      rw [Real.dist_eq]
      simpa [dist_eq_norm] using abs_norm_sub_norm_le p q
  have hkineticLip : LocallyLipschitz (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) := by
    have hnormLip := hnorm.locallyLipschitz.comp hpLip
    have hsquare : ContDiff ℝ 1 (fun t : ℝ => t ^ 2) := by fun_prop
    have hdivide : ContDiff ℝ 1 (fun t : ℝ => t / 2) := by fun_prop
    simpa [Function.comp_def] using
      hdivide.locallyLipschitz.comp (hsquare.locallyLipschitz.comp hnormLip)
  have hhamLip : LocallyLipschitz (GKEK.ham U) := by
    change LocallyLipschitz (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    exact (hUlip.comp hqLip).add hkineticLip
  have hchartLip : LocallyLipschitz
      (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => z + P (WithLp.toLp 2 c)) := by
    let L : (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) →L[ℝ] GKEK.Phase d :=
      P.toContinuousLinearMap.comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
          (EuclideanSpace ℝ (Fin (2 * d - 1)))).symm.toContinuousLinearMap)
    have hL : LocallyLipschitz (fun c => z + L c) :=
      (LocallyLipschitz.const z).add L.lipschitzWith.locallyLipschitz
    simpa [L, WithLp.prodContinuousLinearEquiv_symm_apply] using hL
  have hfst : LocallyLipschitz
      (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => c.1) := by
    exact (show ContDiff ℝ 1
      (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => c.1) by fun_prop).locallyLipschitz
  have hsnd : LocallyLipschitz
      (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => c.2) := by
    exact (show ContDiff ℝ 1
      (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => c.2) by fun_prop).locallyLipschitz
  exact (hhamLip.comp hchartLip).sub
    ((LocallyLipschitz.const Hstar).sub (hg.locallyLipschitz.comp hfst) |>.add
      (hG.locallyLipschitz.comp hsnd))

private theorem kineticCsPathAccessDerivativeBound
    (theta : KineticProfileCutoff) {g : ℝ → ℝ} (hgconv : ConvexOn ℝ Set.univ g)
    (hgnonneg : ∀ s, 0 ≤ g s) (I : Set ℝ) (hIopen : IsOpen I)
    (hIbounded : Bornology.IsBounded I)
    {delta : ℝ → ℝ} (hdelta : ∀ ε, 0 < ε → 0 < delta ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε, 0 < ε → ∀ s ∈ I,
      |deriv (fun t => theta.toFun (g t / delta ε)) s| ≤ C / delta ε := by
  have hid : LocallyLipschitz (fun t : ℝ => t) := by
    exact (show ContDiff ℝ 1 (fun t : ℝ => t) by fun_prop).locallyLipschitz
  have hgLip : LocallyLipschitz g := hgconv.locallyLipschitz.comp hid
  have hIcompact : IsCompact (closure I) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hIbounded.closure
  obtain ⟨Kg, hKg⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hIcompact
    hgLip.locallyLipschitzOn
  obtain ⟨Ktheta, hKtheta⟩ := kineticCsPathAccessCutoffClampLipschitz theta
  let C : ℝ := (Ktheta : ℝ) * (Kg : ℝ)
  refine ⟨C, mul_nonneg Ktheta.coe_nonneg Kg.coe_nonneg, ?_⟩
  intro ε hε s hs
  have hδ : 0 < delta ε := hdelta ε hε
  let Kquot : ℝ≥0 := Real.toNNReal ((Kg : ℝ) / delta ε)
  have hquot : LipschitzOnWith Kquot (fun t : ℝ => g t / delta ε) (closure I) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht u hu
    have hbase := hKg.dist_le_mul t ht u hu
    calc
      |g t / delta ε - g u / delta ε| = |g t - g u| / delta ε := by
        rw [← sub_div, abs_div, abs_of_pos hδ]
      _ ≤ ((Kg : ℝ) * |t - u|) / delta ε := by
        exact (div_le_div_of_nonneg_right hbase hδ.le)
      _ = ((Kg : ℝ) / delta ε) * |t - u| := by ring
      _ = (Kquot : ℝ) * |t - u| := by
        have hKquot : (Kquot : ℝ) = (Kg : ℝ) / delta ε := by
          exact Real.coe_toNNReal _ (div_nonneg Kg.coe_nonneg hδ.le)
        rw [hKquot]
  have hcomp : LipschitzOnWith (Ktheta * Kquot)
      (fun t : ℝ => theta.toFun
        (Set.projIcc (0 : ℝ) 2 (by norm_num) (g t / delta ε))) (closure I) := by
    exact hKtheta.lipschitzOnWith.comp hquot (fun t ht => Set.mem_univ _)
  have hpsi : LipschitzOnWith (Ktheta * Kquot)
      (fun t : ℝ => theta.toFun (g t / delta ε)) (closure I) := by
    have heq : (fun t : ℝ => theta.toFun
        (Set.projIcc (0 : ℝ) 2 (by norm_num) (g t / delta ε))) =
        fun t => theta.toFun (g t / delta ε) := by
      funext t
      exact kineticCsPathAccessClampEq theta
        (div_nonneg (hgnonneg t) (le_of_lt hδ))
    rw [← heq]
    exact hcomp
  have hnhds : I ∈ 𝓝 s := hIopen.mem_nhds hs
  have hline := hpsi.mono subset_closure
  have hderiv := norm_deriv_le_of_lipschitzOn hnhds hline
  have hconst : (Ktheta * Kquot : ℝ≥0) ≤ C / delta ε := by
    have hcast : (Ktheta * Kquot : ℝ≥0) = C / delta ε := by
      have hKquot : (Kquot : ℝ) = (Kg : ℝ) / delta ε := by
        exact Real.coe_toNNReal _ (div_nonneg Kg.coe_nonneg hδ.le)
      simp [C, Kquot, hKquot]
      ring
    rw [hcast]
  have hderiv' : ‖deriv (fun t => theta.toFun (g t / delta ε)) s‖ ≤ C / delta ε :=
    hderiv.trans hconst
  simpa [Real.norm_eq_abs] using hderiv'

/- The selected-profile definitions unfold to `Classical.choose` chains whose stored bodies
differ from freshly elaborated or theorem-stated chains (auxiliary proofs and `let`/`have`
binders), which makes direct defeq checks between them very slow. These bridges state each
chain once, closed by `dsimp only` after unfolding, so later rewrites compare stored statements
only. -/
private theorem pathAccessRadiusChooseEq {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) :
    selectedSaddleProfileRadius hS = Classical.choose hS.profiles := by
  delta selectedSaddleProfileRadius
  dsimp only

private theorem pathAccessLongChooseEq {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) :
    selectedSaddleLongitudinalProfile hS =
      Classical.choose (Classical.choose_spec hS.profiles) := by
  delta selectedSaddleLongitudinalProfile
  dsimp only

private theorem pathAccessTransChooseEq {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) :
    selectedSaddleTransverseProfile hS =
      Classical.choose (Classical.choose_spec (Classical.choose_spec hS.profiles)) := by
  delta selectedSaddleTransverseProfile
  dsimp only

private theorem pathAccessModulusChooseEq {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) :
    selectedSaddleProfileModulus hS =
      Classical.choose (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec hS.profiles))) := by
  delta selectedSaddleProfileModulus
  dsimp only

/-- The selected remainder bound, stated through the selected-profile definitions. -/
private theorem pathAccessRemainderBound {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin (2 * d - 1)))
    (hgs : selectedSaddleLongitudinalProfile hS s < selectedSaddleProfileRadius hS)
    (hGy : selectedSaddleTransverseProfile hS y < selectedSaddleProfileRadius hS) :
    |selectedSaddleRemainder hS s y| ≤
      selectedSaddleProfileModulus hS (selectedSaddleLongitudinalProfile hS s) +
        selectedSaddleProfileModulus hS (selectedSaddleTransverseProfile hS y) := by
  have h := (selectedSaddleProfileTail12 hS).2.2.1 s y
  rw [pathAccessLongChooseEq hS, pathAccessRadiusChooseEq hS] at hgs
  rw [pathAccessTransChooseEq hS, pathAccessRadiusChooseEq hS] at hGy
  unfold selectedSaddleRemainder
  rw [pathAccessLongChooseEq hS, pathAccessTransChooseEq hS, pathAccessModulusChooseEq hS]
  exact h hgs hGy

/- The dependency-produced access estimate is applied under the target's nested restricted
integrals and dependent chart types. Lean's reduction of these fixed chart expressions exceeds
the standard 400000-heartbeat budget, so this theorem uses a larger local budget. -/
set_option linter.style.haveILetI false in
set_option maxHeartbeats 800000 in
-- The chart estimate reduces nested restricted integrals and dependent chart types.
/-- Equation (cp:eq:kinetic-cs-path-access-error). -/
theorem kineticCsPathAccessError {d : ℕ} (U : GKEK.Pos d → ℝ) (γ a : ℝ) (hγ : 0 < γ)
    (qa qb : GKEK.Pos d) (hStanding : GKEK.Standing U qa qb) (lam : ℝ)
    (hLevel : GKEK.IsLevel U qa qb lam) (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (hAB : Disjoint A B) (etaA etaB : ℝ → Measure (GKEK.Phase d))
    (hSource : ∀ ε, 0 < ε → GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
      (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) (etaA ε) (etaB ε))
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (Hstar rstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY)
    (hTerminalPlacement : Disjoint (A ∪ B)
      (closure ((fun c => z + P c) ''
        ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2)))) ∧
      ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hstar - rstar)
    (rtilde : ℝ) (hScale : 0 < rtilde ∧ 100 * rtilde < rstar)
    (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hIY : I = {s | GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle s <
        4 * rtilde} ∧
      Y = {y | GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle y < rtilde})
    (phi₀ : ℝ → ℝ) (scMinus scPlus : ℝ) (N : Set (GKEK.Phase d))
    (hAccess : GKEK.Internal.Diffusive.AccessGeometry U z P
      (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle)
      (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle)
      rtilde Hstar I Y N A B phi₀ scMinus scPlus)
    (theta : GKEK.Internal.Diffusive.KineticProfileCutoff) (sMinus sPlus : ℝ)
    (hEnds : I = Set.Ioo sMinus sPlus ∧
      GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle sMinus = 4 * rtilde ∧
      GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle sPlus = 4 * rtilde)
    (chi : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (hchi : ContDiff ℝ ∞ chi ∧ HasCompactSupport chi ∧ tsupport chi ⊆ Y ∧
      (∀ y, chi y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ y, GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle y ≤ rtilde / 2 →
        chi y = 1) ∧
      (∀ y, 3 * rtilde / 4 ≤
        GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle y → chi y = 0)) :
    let g := GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle
    let G := GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle
    let R := GKEK.Internal.Diffusive.selectedSaddleRemainder hSaddle
    let delta := GKEK.Internal.Diffusive.selectedSaddleDefectScale hSaddle
    let L := fun ε => ∫ s in I,
      theta.toFun (g s / delta ε) * Real.exp (-g s / ε)
    let K := fun ε => GKEK.Internal.Diffusive.modelCapacity ε a Hstar
      (GKEK.Internal.Diffusive.transverseProfileIntegral G Y ε)
      (GKEK.Internal.Diffusive.profileIntegral g I ε)
    let c := fun ε => ENNReal.toReal
      (GKEK.Internal.Assembly.sourceCapacityMass A (etaA ε))
    let h := fun ε => GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
    let Eε := fun ε => (ε * a * Real.exp (-Hstar / ε) / L ε) *
      ∫ s in I, ∫ y in {y | y ∈ Y ∧ G y < (1 / 32 : ℝ) * delta ε},
        chi y * |deriv (fun t => theta.toFun (g t / delta ε)) s| *
          Real.exp (-(G y + R s y) / ε) *
          |h ε (z + P (WithLp.toLp 2 (s, y))) - (if s < 0 then (1 : ℝ) else 0)|
        ∂volume ∂volume
    ∃ C N' b : ℝ, 0 < C ∧ 0 ≤ N' ∧ 0 < b ∧
      Tendsto (fun ε => C * ε ^ (-N') * Real.exp (-b * delta ε / (4 * ε)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ),
        0 < L ε ∧ 0 < K ε ∧ 0 < c ε ∧
          Eε ε ≤ C * ε ^ (-N') * Real.exp (-b * delta ε / (4 * ε)) *
            Real.sqrt (K ε * c ε)) := by
  classical
  let g := GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle
  let G := GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle
  let R := GKEK.Internal.Diffusive.selectedSaddleRemainder hSaddle
  let omega := GKEK.Internal.Diffusive.selectedSaddleProfileModulus hSaddle
  let delta := GKEK.Internal.Diffusive.selectedSaddleDefectScale hSaddle
  let L := fun ε => ∫ s in I, theta.toFun (g s / delta ε) * Real.exp (-g s / ε)
  let K := fun ε => GKEK.Internal.Diffusive.modelCapacity ε a Hstar
    (GKEK.Internal.Diffusive.transverseProfileIntegral G Y ε)
    (GKEK.Internal.Diffusive.profileIntegral g I ε)
  let c := fun ε => ENNReal.toReal
    (GKEK.Internal.Assembly.sourceCapacityMass A (etaA ε))
  let h := fun ε => GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
  let Eε := fun ε => (ε * a * Real.exp (-Hstar / ε) / L ε) *
    ∫ s in I, ∫ y in {y | y ∈ Y ∧ G y < (1 / 32 : ℝ) * delta ε},
      chi y * |deriv (fun t => theta.toFun (g t / delta ε)) s| *
        Real.exp (-(G y + R s y) / ε) *
        |h ε (z + P (WithLp.toLp 2 (s, y))) - (if s < 0 then (1 : ℝ) else 0)|
      ∂volume ∂volume
  let r₀ := GKEK.Internal.Diffusive.selectedSaddleProfileRadius hSaddle
  obtain ⟨_hr₀, hgconv, hGconv, hgnonneg⟩ :=
    GKEK.Internal.Diffusive.selectedSaddleProfileAssumptions hSaddle
  obtain ⟨hGnonneg, hgzero, hGzero, hgbounded⟩ :=
    GKEK.Internal.Diffusive.selectedSaddleProfileTail4 hSaddle
  obtain ⟨hGBoundedRaw, _, hωmono, hωnonneg⟩ :=
    GKEK.Internal.Diffusive.selectedSaddleProfileTail8 hSaddle
  obtain ⟨hωzero, hωratio, _, _⟩ :=
    GKEK.Internal.Diffusive.selectedSaddleProfileTail12 hSaddle
  obtain ⟨h4rstar, hωbound, _, _⟩ :=
    GKEK.Internal.Diffusive.selectedSaddleProfileTail16 hSaddle
  have hradiusEq : GKEK.Internal.Diffusive.selectedSaddleProfileRadius hSaddle =
      Classical.choose hSaddle.profiles := by
    delta GKEK.Internal.Diffusive.selectedSaddleProfileRadius
    rfl
  have h4rstar' : 4 * rstar < r₀ := by
    change 4 * rstar < GKEK.Internal.Diffusive.selectedSaddleProfileRadius hSaddle
    rw [hradiusEq]
    exact h4rstar
  have hGBounded : Bornology.IsBounded
      {y | G y < GKEK.Internal.Diffusive.selectedSaddleProfileRadius hSaddle} := by
    simpa only [G, GKEK.Internal.Diffusive.selectedSaddleProfileRadius,
      GKEK.Internal.Diffusive.selectedSaddleTransverseProfile] using hGBoundedRaw
  have hδspec := GKEK.Internal.Diffusive.selectedSaddleDefectScale_spec hSaddle
  unfold GKEK.Internal.Diffusive.saddleDefectSpec at hδspec
  rcases hδspec with ⟨hδpos, hδmono, hδlim, hδratio, hδremainder⟩
  have hδpositive : ∀ ε, 0 < ε → 0 < delta ε := fun ε hε => by
    simpa [delta] using hδpos ε hε
  have h4rt : 4 * rtilde < r₀ := by
    calc
      4 * rtilde < 4 * rstar := by nlinarith [hScale.2]
      _ < r₀ := h4rstar'
  have hIeq : I = {s | g s < 4 * rtilde} := by simpa [g] using hIY.1
  have hYeq : Y = {y | G y < rtilde} := by simpa [G] using hIY.2
  have hgcont : Continuous g := continuousOn_univ.mp (hgconv.continuousOn isOpen_univ)
  have hGcont : Continuous G := continuousOn_univ.mp (hGconv.continuousOn isOpen_univ)
  have hIopen : IsOpen I := by rw [hIeq]; exact isOpen_lt hgcont continuous_const
  have hYopen : IsOpen Y := by rw [hYeq]; exact isOpen_lt hGcont continuous_const
  have hIbdd : Bornology.IsBounded I := by
    apply hgbounded.subset
    intro s hs
    rw [hIeq] at hs
    exact lt_trans hs h4rt
  have hYbdd : Bornology.IsBounded Y := by
    apply hGBounded.subset
    intro y hy
    rw [hYeq] at hy
    change G y < GKEK.Internal.Diffusive.selectedSaddleProfileRadius hSaddle
    exact lt_trans hy (lt_trans (by nlinarith [hScale.1]) h4rt)
  have hgChooseEq : g = Classical.choose (Classical.choose_spec hSaddle.profiles) := by
    simp only [g, GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile]
  have hGChooseEq : G = Classical.choose
      (Classical.choose_spec (Classical.choose_spec hSaddle.profiles)) := by
    simp only [G, GKEK.Internal.Diffusive.selectedSaddleTransverseProfile]
  have hOmegaChooseEq := pathAccessModulusChooseEq hSaddle
  have hRboundSelected : ∀ s y, g s < r₀ → G y < r₀ →
      |R s y| ≤ omega (g s) + omega (G y) :=
    fun s y hgs hGy => pathAccessRemainderBound hSaddle s y hgs hGy
  have hωmonoSelected : MonotoneOn omega (Set.Icc (0 : ℝ) r₀) := by
    intro x hx y hy hxy
    have hxRaw : x ∈ Set.Icc (0 : ℝ) (Classical.choose hSaddle.profiles) := by
      change x ∈ Set.Icc (0 : ℝ)
        (GKEK.Internal.Diffusive.selectedSaddleProfileRadius hSaddle) at hx
      simpa only [hradiusEq] using hx
    have hyRaw : y ∈ Set.Icc (0 : ℝ) (Classical.choose hSaddle.profiles) := by
      change y ∈ Set.Icc (0 : ℝ)
        (GKEK.Internal.Diffusive.selectedSaddleProfileRadius hSaddle) at hy
      simpa only [hradiusEq] using hy
    have hraw := hωmono hxRaw hyRaw hxy
    simpa only [← hOmegaChooseEq] using hraw
  let Iε := GKEK.Internal.Diffusive.profileIntegral g I
  let Zε := GKEK.Internal.Diffusive.transverseProfileIntegral G Y
  have hnorm := GKEK.Internal.Diffusive.kineticCsNormMassBounds
    hd U γ a hγ qa qb z n E P I Y Hstar rstar IY hSaddle rtilde hScale hIY
    theta sMinus sPlus
  rcases hnorm with ⟨hnormPos, hLratio⟩
  have hMassLower := GKEK.Internal.Diffusive.profileMassLowerBounds
    (by
      by_contra h
      have hd0 : d = 0 := by omega
      subst d
      exact hStanding.ne (Subsingleton.elim _ _))
    g G r₀ rtilde ⟨hScale.1, h4rt⟩ hgconv hGconv hgnonneg hGnonneg
    hgzero hGzero hgbounded hGBounded
  rcases hMassLower with ⟨cMass, εMass, hcMass, hεMass, hMassLower⟩
  have hSourceMass (ε : ℝ) (hε : 0 < ε) : 0 < c ε := by
    simpa [c] using (kineticCsPathAccessSourceMassPos U γ hγ qa qb hStanding lam
      A B hA hB hAB etaA etaB hSource ε hε).1
  obtain ⟨Cacc, Nacc, bacc, δacc, hCacc, hNacc, hbacc, hδacc, hacc⟩ :=
    GKEK.Internal.Diffusive.kineticCsAccessEstimate U γ hγ qa qb hStanding lam hLevel
      A B hA hB hAB hd z n E P a Hstar rstar IY hSaddle hTerminalPlacement
  obtain ⟨Cderiv, hCderiv, hcutoffData⟩ :=
    kineticCsPathAccessCutoffData theta g hgconv hgnonneg I hIopen hIbdd
  have haPos : 0 < a := by
    rcases hSaddle.chart with ⟨_, hnp, _, ha, _⟩
    rw [ha]
    exact mul_pos hγ (pow_pos (norm_pos_iff.mpr hnp) 2)
  let T := fun ε : ℝ => {y | y ∈ Y ∧ G y < (1 / 32 : ℝ) * delta ε}
  let S := fun ε : ℝ => I ×ˢ T ε
  let H := kineticCsPathAccessProductHomeomorph z P
  have hMP := kineticCsPathAccessProductMeasurePreserving
    hd U γ a Hstar rstar hγ qa qb z n E P IY hSaddle
  have hEmb : MeasurableEmbedding H := H.measurableEmbedding
  have hRlip : LocallyLipschitz
      (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => R c.1 c.2) := by
    have hcore := kineticCsPathAccessRemainderLocallyLipschitz
      U hStanding.lip z P Hstar g G hgconv hGconv
    simpa [R, GKEK.Internal.Diffusive.selectedSaddleRemainder] using hcore
  have hRcont : Continuous
      (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => R c.1 c.2) := hRlip.continuous
  have hIYbounded : Bornology.IsBounded (I ×ˢ Y) := hIbdd.prod hYbdd
  have hIYfinite : volume (I ×ˢ Y) < ⊤ := hIYbounded.measure_lt_top
  have hSmeas (ε : ℝ) (hε : 0 < ε) : MeasurableSet (S ε) := by
    apply MeasurableSet.prod hIopen.measurableSet
    let TT : Set (EuclideanSpace ℝ (Fin (2 * d - 1))) :=
      {y | y ∈ Y ∧ G y < (1 / 32 : ℝ) * delta ε}
    have hTT : IsOpen TT := by
      change IsOpen (Y ∩ G ⁻¹' Set.Iio ((1 / 32 : ℝ) * delta ε))
      exact hYopen.inter (isOpen_Iio.preimage hGcont)
    simpa [S, T, TT] using hTT.measurableSet
  have hSbounded (ε : ℝ) : Bornology.IsBounded (S ε) := by
    apply hIbdd.prod
    exact hYbdd.subset (by
      intro y hy
      exact hy.1)
  have hTsubset (ε : ℝ) : T ε ⊆ Y := by
    intro y hy
    exact hy.1
  have hSsubset (ε : ℝ) : S ε ⊆ I ×ˢ Y := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    exact ⟨hs, hy.1⟩
  have hVolumeS (ε : ℝ) : volume (S ε) ≤ volume (I ×ˢ Y) :=
    measure_mono (hSsubset ε)
  have hForwardData (ε : ℝ) (hε : 0 < ε) :=
    kineticCsPathAccessSourceMassPos U γ hγ qa qb hStanding lam A B hA hB hAB
      etaA etaB hSource ε hε
  have hForwardCont (ε : ℝ) (hε : 0 < ε) : Continuous (h ε) :=
    (hForwardData ε hε).2.2
  have hForwardRange (ε : ℝ) (hε : 0 < ε) (x : GKEK.Phase d) :
      h ε x ∈ Set.Icc (0 : ℝ) 1 := (hForwardData ε hε).2.1 x
  have hωratio' : Tendsto (fun t : ℝ => omega t / t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [← hOmegaChooseEq] using hωratio
  have hWeightBound := kineticCsPathAccessWeightBound g G R omega delta r₀ bacc
    _hr₀ hbacc hgnonneg hGnonneg hωmonoSelected hωratio' hRboundSelected
    hδpositive (by simpa [delta] using hδlim)
  have hScaleDecay := kineticCsPathAccessScaleDecay delta
    (by simpa [delta] using hδratio)
  have hdeltaSmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), delta ε < min δacc rtilde := by
    have h1 := hδlim.eventually (gt_mem_nhds (lt_min hδacc hScale.1))
    filter_upwards [h1] with ε hε
    exact hε
  have hdeltaLower := hScaleDecay.1
  have hεsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 :=
    mem_of_superset (Ioo_mem_nhdsGT one_pos) fun _ hε => hε.2
  have hεMassSmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < εMass :=
    mem_of_superset (Ioo_mem_nhdsGT hεMass) fun _ hε => hε.2
  have hILower : ∀ᶠ ε in 𝓝[>] (0 : ℝ), cMass * ε ≤ Iε ε := by
    filter_upwards [hεMassSmall, self_mem_nhdsWithin] with ε hεM hε
    have hbound := (hMassLower ε hε hεM).1
    simpa [Iε, profileIntegral, hIeq] using hbound
  have hZLower : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      cMass * ε ^ (2 * d - 1) ≤ Zε ε := by
    filter_upwards [hεMassSmall, self_mem_nhdsWithin] with ε hεM hε
    have hbound := (hMassLower ε hε hεM).2
    simpa [Zε, GKEK.Internal.Diffusive.transverseProfileIntegral, hYeq] using hbound
  have hLratioHalf : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (1 / 2 : ℝ) < L ε / Iε ε := by
    have hhalf := hLratio.eventually
      (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
    filter_upwards [hhalf] with ε hε
    simpa [L, Iε, GKEK.Internal.Diffusive.kineticCsProfileTerms,
      GKEK.Internal.Diffusive.profileIntegral] using hε
  have hLLower : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (cMass / 2) * ε ≤ L ε := by
    filter_upwards [hLratioHalf, hILower, self_mem_nhdsWithin] with ε hratio hI hε
    have hεpos : 0 < ε := hε
    have hIpos : 0 < Iε ε := (hnormPos ε hεpos).2.1
    have hscaled : (1 / 2 : ℝ) * Iε ε < L ε := (lt_div_iff₀ hIpos).1 hratio
    linarith only [hI, hscaled]
  have hImeasure : volume I < ⊤ := hIbdd.measure_lt_top
  have hIupper (ε : ℝ) (hε : 0 < ε) : Iε ε ≤ (volume I).toReal := by
    have hExpInt : IntegrableOn (fun s : ℝ => Real.exp (-g s / ε)) I volume := by
      refine Measure.integrableOn_of_bounded (M := 1) (ne_of_lt hImeasure)
        (by fun_prop) ?_
      filter_upwards [ae_restrict_mem hIopen.measurableSet] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      apply Real.exp_le_one_iff.mpr
      have hgn : 0 ≤ g s := by simpa [g] using hgnonneg s
      apply (div_le_iff₀ hε).2
      simpa using (neg_nonpos.mpr hgn)
    have hConstInt : IntegrableOn (fun _ : ℝ => (1 : ℝ)) I volume :=
      integrableOn_const (ne_of_lt hImeasure)
    change (∫ s in I, Real.exp (-g s / ε) ∂volume) ≤ (volume I).toReal
    calc
      ∫ s in I, Real.exp (-g s / ε) ∂volume ≤ ∫ s in I, (1 : ℝ) ∂volume :=
        setIntegral_mono_on hExpInt hConstInt hIopen.measurableSet (by
          intro s hs
          apply Real.exp_le_one_iff.mpr
          have hgn : 0 ≤ g s := by simpa [g] using hgnonneg s
          apply (div_le_iff₀ hε).2
          simpa using (neg_nonpos.mpr hgn))
      _ = (volume I).toReal := by simp [Measure.real_def]
  let N' := Nacc + (d : ℝ) + 2
  have hN' : 0 ≤ N' := by dsimp [N']; positivity
  let Dcoeff := Cderiv * Cacc *
    Real.sqrt (a * ENNReal.toReal (volume (I ×ˢ Y)))
  have hDcoeff : 0 ≤ Dcoeff := by positivity
  obtain ⟨C', hC', hCoefficientBound⟩ :=
    kineticCsPathAccessCoefficientBound d Dcoeff (ENNReal.toReal (volume I))
      cMass Nacc hDcoeff hcMass hNacc
  have hdecay := hScaleDecay.2 C' N' bacc hbacc
  have hChartBound (ε : ℝ) (hε : 0 < ε)
      (hδsmallε : delta ε < min δacc rtilde)
      (hweight : ∀ s y, g s < 2 * delta ε →
        G y < (1 / 32 : ℝ) * delta ε →
          Real.exp (-(G y + R s y) / ε) ≤
            Real.exp (bacc * delta ε / (4 * ε))) (hεle : ε ≤ 1) :
      ∫ s in I, ∫ y in T ε,
        chi y * |deriv (fun t => theta.toFun (g t / delta ε)) s| *
          Real.exp (-(G y + R s y) / ε) *
            |h ε (z + P (WithLp.toLp 2 (s, y))) - (if s < 0 then (1 : ℝ) else 0)|
        ∂volume ∂volume ≤
        Cderiv / delta ε * Real.exp (bacc * delta ε / (4 * ε)) *
          Real.sqrt (ENNReal.toReal (volume (I ×ˢ Y))) *
            (Cacc * delta ε ^ (-Nacc) * ε ^ (-(1 / 2 : ℝ)) *
              Real.exp ((Hstar - bacc * delta ε) / (2 * ε)) * Real.sqrt (c ε)) := by
    let ψ : ℝ → ℝ := fun s => deriv (fun t => theta.toFun (g t / delta ε)) s
    let f : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun p =>
      |h ε (H p) - (if p.1 < 0 then (1 : ℝ) else 0)|
    let w : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun p =>
      Real.exp (-(G p.2 + R p.1 p.2) / ε)
    let W : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun p =>
      if ψ p.1 ≠ 0 then f p else 0
    have hδposε : 0 < delta ε := hδpositive ε hε
    have hcutoff (s : ℝ) (hs : s ∈ I) :
        |ψ s| ≤ Cderiv / delta ε ∧
          (ψ s ≠ 0 → delta ε < g s ∧ g s < 2 * delta ε) := by
      simpa [ψ] using hcutoffData (delta ε) hδposε s hs
    have hTmeas : MeasurableSet (T ε) := by
      change MeasurableSet (Y ∩ G ⁻¹' Set.Iio ((1 / 32 : ℝ) * delta ε))
      exact hYopen.measurableSet.inter
        (isOpen_Iio.preimage hGcont).measurableSet
    have hGb : Bornology.IsBounded
        {y : EuclideanSpace ℝ (Fin (2 * d - 1)) | G y < (1 / 32 : ℝ) * delta ε} := by
      apply hYbdd.subset
      intro y hy
      rw [hYeq]
      have hδ32 : (1 / 32 : ℝ) * delta ε < delta ε := by
        simpa only [one_mul] using
          (mul_lt_mul_of_pos_right
            (show (1 / 32 : ℝ) < 1 by norm_num) hδposε)
      exact hy.trans (hδ32.trans
        (lt_of_lt_of_le hδsmallε (min_le_right δacc rtilde)))
    have hψmeas : Measurable ψ := measurable_deriv _
    have hChartMP : MeasurePreserving
        (fun p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
          z + P (WithLp.toLp 2 p)) volume volume := by
      change MeasurePreserving (kineticCsPathAccessProductHomeomorph z P) volume volume
      exact hMP
    have h2δr₀ : 2 * delta ε < r₀ := by
      have hδrt : delta ε < rtilde := lt_of_lt_of_le hδsmallε (min_le_right _ _)
      calc
        2 * delta ε < 2 * rtilde := mul_lt_mul_of_pos_left hδrt (by norm_num)
        _ < 4 * rtilde := by nlinarith [hScale.1]
        _ < r₀ := h4rt
    have hgbR : Bornology.IsBounded {s : ℝ | g s < r₀} := by
      simpa [g, r₀] using hgbounded
    have hgbSmall : Bornology.IsBounded {s : ℝ | g s < 2 * delta ε} :=
      hgbR.subset (by
        intro s hs
        exact hs.trans h2δr₀)
    have hLayerL2 := kineticCsPathAccessChartLayerL2 z P g G hgcont hGcont hgzero I Y
      hIopen.measurableSet hIYfinite (h ε) (hForwardCont ε hε).measurable
      (hForwardRange ε hε) (delta ε) hδposε hgbSmall hGb ψ hψmeas
      (fun s hs hψ => (hcutoff s hs).2 hψ) hChartMP hYopen.measurableSet
    have hWmem : MemLp W 2 (volume.restrict (I ×ˢ T ε)) := by
      change MemLp W 2 (volume.restrict
        (I ×ˢ {y | y ∈ Y ∧ G y < (1 / 32 : ℝ) * delta ε}))
      simpa [W, f, H, kineticCsPathAccessProductHomeomorph] using hLayerL2.1
    have hWsq : (fun p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => W p ^ 2) =
        fun p => if ψ p.1 = 0 then 0 else
          (h ε (H p) - (if p.1 < 0 then (1 : ℝ) else 0)) ^ 2 := by
      funext p
      by_cases hzero : ψ p.1 = 0 <;> simp [W, f, hzero]
    have hWnorm : Real.sqrt (∫ p in I ×ˢ T ε, W p ^ 2) ≤
        Real.sqrt (∫ x in GKEK.Internal.Diffusive.kineticCsLayerMinus z P g G (delta ε),
          |h ε x - 1| ^ 2) +
        Real.sqrt (∫ x in GKEK.Internal.Diffusive.kineticCsLayerPlus z P g G (delta ε),
          |h ε x| ^ 2) := by
      change Real.sqrt (∫ p in I ×ˢ
        {y | y ∈ Y ∧ G y < (1 / 32 : ℝ) * delta ε}, W p ^ 2) ≤ _
      simpa [W, f, H, kineticCsPathAccessProductHomeomorph, hWsq] using hLayerL2.2
    have hSideMeas : Measurable
        (fun p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
          if p.1 < 0 then (1 : ℝ) else 0) := by
      exact Measurable.piecewise
        (isOpen_lt continuous_fst continuous_const).measurableSet
        measurable_const measurable_const
    have hPotMeas : Measurable
        (fun p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => h ε (H p)) :=
      (hForwardCont ε hε).measurable.comp H.continuous.measurable
    have hfMeas : Measurable f := by
      exact continuous_abs.measurable.comp (hPotMeas.sub hSideMeas)
    have hGpairCont : Continuous
        (fun p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => G p.2) :=
      hGcont.comp continuous_snd
    have hRpairCont : Continuous
        (fun p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => R p.1 p.2) := hRcont
    have hwMeas : Measurable w := by
      exact Real.measurable_exp.comp
        (((hGpairCont.measurable.add hRpairCont.measurable).neg).div_const ε)
    have hχmeas : Measurable (fun y : EuclideanSpace ℝ (Fin (2 * d - 1)) => chi y) :=
      hchi.1.continuous.measurable
    have hχrange : ∀ y, chi y ∈ Set.Icc (0 : ℝ) 1 := hchi.2.2.2.1
    have hf0 : ∀ p, 0 ≤ f p := fun p => abs_nonneg _
    have hderiv : ∀ s ∈ I, |ψ s| ≤ Cderiv / delta ε :=
      fun s hs => (hcutoff s hs).1
    have hwBound (s : ℝ) (hs : s ∈ I)
        (y : EuclideanSpace ℝ (Fin (2 * d - 1))) (hy : y ∈ T ε)
        (hψ : ψ s ≠ 0) : w (s, y) ∈ Set.Icc (0 : ℝ)
          (Real.exp (bacc * delta ε / (4 * ε))) := by
      constructor
      · exact Real.exp_nonneg _
      · exact hweight s y ((hcutoff s hs).2 hψ |>.2) hy.2
    have hWeighted := kineticCsPathAccessWeightedIntegral (m := 2 * d - 1)
      I Y (T ε) hIopen.measurableSet hTmeas
      (fun y hy => hy.1) hIYfinite ψ chi w f hψmeas hχmeas hwMeas hfMeas
      hχrange hf0 (Cderiv / delta ε) (Real.exp (bacc * delta ε / (4 * ε)))
      (div_nonneg hCderiv.le hδposε.le) (Real.exp_nonneg _)
      hderiv hwBound hWmem
    have hWeightedBound :
        ∫ s in I, ∫ y in T ε,
          chi y * |deriv (fun t => theta.toFun (g t / delta ε)) s| *
            Real.exp (-(G y + R s y) / ε) *
              |h ε (z + P (WithLp.toLp 2 (s, y))) -
                (if s < 0 then (1 : ℝ) else 0)|
          ∂volume ∂volume ≤
        Cderiv / delta ε * Real.exp (bacc * delta ε / (4 * ε)) *
          Real.sqrt (ENNReal.toReal (volume (I ×ˢ Y))) *
            Real.sqrt (∫ p in I ×ˢ T ε, W p ^ 2) := by
      simpa [T, ψ, w, f, H, kineticCsPathAccessProductHomeomorph, hWsq] using hWeighted
    have haccBound :
        Real.sqrt (∫ x in GKEK.Internal.Diffusive.kineticCsLayerMinus z P g G (delta ε),
          |h ε x - 1| ^ 2) +
        Real.sqrt (∫ x in GKEK.Internal.Diffusive.kineticCsLayerPlus z P g G (delta ε),
          |h ε x| ^ 2) ≤
          Cacc * delta ε ^ (-Nacc) * ε ^ (-(1 / 2 : ℝ)) *
            Real.exp ((Hstar - bacc * delta ε) / (2 * ε)) * Real.sqrt (c ε) := by
      simpa [c] using hacc etaA etaB hSource (delta ε) ε hδposε
        (le_of_lt (lt_of_lt_of_le hδsmallε (min_le_left δacc rtilde))) hε hεle
    have hfactorNonneg : 0 ≤ Cderiv / delta ε *
        Real.exp (bacc * delta ε / (4 * ε)) *
          Real.sqrt (ENNReal.toReal (volume (I ×ˢ Y))) := by positivity
    calc
      _ ≤ (Cderiv / delta ε) * Real.exp (bacc * delta ε / (4 * ε)) *
          Real.sqrt (ENNReal.toReal (volume (I ×ˢ Y))) *
            Real.sqrt (∫ p in I ×ˢ T ε, W p ^ 2) := by
              exact hWeightedBound
      _ ≤ (Cderiv / delta ε) * Real.exp (bacc * delta ε / (4 * ε)) *
          Real.sqrt (ENNReal.toReal (volume (I ×ˢ Y))) *
            (Real.sqrt (∫ x in GKEK.Internal.Diffusive.kineticCsLayerMinus z P g G
              (delta ε), |h ε x - 1| ^ 2) +
              Real.sqrt (∫ x in GKEK.Internal.Diffusive.kineticCsLayerPlus z P g G
                (delta ε), |h ε x| ^ 2)) :=
        mul_le_mul_of_nonneg_left hWnorm hfactorNonneg
      _ ≤ (Cderiv / delta ε) * Real.exp (bacc * delta ε / (4 * ε)) *
          Real.sqrt (ENNReal.toReal (volume (I ×ˢ Y))) *
            (Cacc * delta ε ^ (-Nacc) * ε ^ (-(1 / 2 : ℝ)) *
              Real.exp ((Hstar - bacc * delta ε) / (2 * ε)) * Real.sqrt (c ε)) :=
        mul_le_mul_of_nonneg_left haccBound hfactorNonneg
  let Q := fun ε =>
    Dcoeff * Real.sqrt (Iε ε / Zε ε) * delta ε ^ (-Nacc) / L ε / delta ε
  have hPrefactor (ε : ℝ) (hε : 0 < ε) (hδ : 0 < delta ε)
      (hL : 0 < L ε) (hI : 0 < Iε ε) (hZ : 0 < Zε ε) :
      (ε * a * Real.exp (-Hstar / ε) / L ε) *
        (Cderiv / delta ε * Real.exp (bacc * delta ε / (4 * ε)) *
          Real.sqrt (ENNReal.toReal (volume (I ×ˢ Y))) *
          (Cacc * delta ε ^ (-Nacc) * ε ^ (-(1 / 2 : ℝ)) *
            Real.exp ((Hstar - bacc * delta ε) / (2 * ε)) * Real.sqrt (c ε))) =
        Q ε * Real.exp (-bacc * delta ε / (4 * ε)) * Real.sqrt (K ε * c ε) := by
    simpa only [Q, Dcoeff, K, Iε, Zε, c] using
      kineticCsPathAccessPrefactor ε (delta ε) (L ε)
      (Iε ε) (Zε ε) a Hstar (c ε)
      (ENNReal.toReal (volume (I ×ˢ Y))) Cderiv Cacc Nacc bacc
      hε hδ hL hI hZ haPos
  have hQbound (ε : ℝ) (hε : 0 < ε) (hεle : ε ≤ 1)
      (hLlow : (cMass / 2) * ε ≤ L ε)
      (hZlo : cMass * ε ^ (2 * d - 1) ≤ Zε ε)
      (hεδ : ε < delta ε) : Q ε ≤ C' * ε ^ (-N') := by
    have hJnonneg : 0 ≤ Iε ε := (hnormPos ε hε).2.1.le
    have hJupper := hIupper ε hε
    have hbound := hCoefficientBound ε (delta ε) (L ε) (Iε ε) (Zε ε)
      hε hεle hεδ.le hJnonneg hJupper hLlow hZlo
    simpa [Q, Dcoeff, N'] using hbound
  refine ⟨C', N', bacc, hC', hN', hbacc, hdecay, ?_⟩
  filter_upwards [hLLower, hILower, hZLower, hdeltaLower, hdeltaSmall,
    hWeightBound, hεsmall, self_mem_nhdsWithin] with ε hLlow hIlo hZlo hεδ hδsmallε
      hweight hεsmallε hε
  have hεpos : 0 < ε := hε
  rcases hnormPos ε hεpos with ⟨hLpos, hIpos, hZpos, hKpos⟩
  have hcpos := hSourceMass ε hεpos
  have hεle : ε ≤ 1 := le_of_lt hεsmallε
  have hchart := hChartBound ε hεpos hδsmallε hweight hεle
  have hδposε : 0 < delta ε := hδpositive ε hεpos
  have hprefactor := hPrefactor ε hεpos hδposε hLpos hIpos hZpos
  have hPrefNonneg : 0 ≤ ε * a * Real.exp (-Hstar / ε) / L ε := by
    apply div_nonneg
    · positivity
    · exact le_of_lt hLpos
  have hERaw : Eε ε ≤
      Q ε * Real.exp (-bacc * delta ε / (4 * ε)) * Real.sqrt (K ε * c ε) := by
    dsimp [Eε, T]
    calc
      _ ≤ (ε * a * Real.exp (-Hstar / ε) / L ε) *
          (Cderiv / delta ε * Real.exp (bacc * delta ε / (4 * ε)) *
            Real.sqrt (ENNReal.toReal (volume (I ×ˢ Y))) *
            (Cacc * delta ε ^ (-Nacc) * ε ^ (-(1 / 2 : ℝ)) *
              Real.exp ((Hstar - bacc * delta ε) / (2 * ε)) * Real.sqrt (c ε))) :=
        mul_le_mul_of_nonneg_left hchart hPrefNonneg
      _ = Q ε * Real.exp (-bacc * delta ε / (4 * ε)) *
          Real.sqrt (K ε * c ε) := hprefactor
  have hqBound := hQbound ε hεpos hεle hLlow hZlo hεδ
  have hEtarget : Eε ε ≤ C' * ε ^ (-N') *
      Real.exp (-bacc * delta ε / (4 * ε)) * Real.sqrt (K ε * c ε) := by
    calc
      Eε ε ≤ Q ε * Real.exp (-bacc * delta ε / (4 * ε)) *
          Real.sqrt (K ε * c ε) := hERaw
      _ = Q ε * (Real.exp (-bacc * delta ε / (4 * ε)) *
          Real.sqrt (K ε * c ε)) := by ring
      _ ≤ (C' * ε ^ (-N')) * (Real.exp (-bacc * delta ε / (4 * ε)) *
          Real.sqrt (K ε * c ε)) :=
        mul_le_mul_of_nonneg_right hqBound
          (mul_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _))
      _ = C' * ε ^ (-N') * Real.exp (-bacc * delta ε / (4 * ε)) *
          Real.sqrt (K ε * c ε) := by ring
  exact ⟨hLpos, hKpos, hcpos, hEtarget⟩

end GKEK.Internal.Diffusive

end
