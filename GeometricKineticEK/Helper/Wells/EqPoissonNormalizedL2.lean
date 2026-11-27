/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqPoissonNormalizedUpper
public import GeometricKineticEK.Helper.Wells.EqPoissonLogOscillation

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Local L² error of the normalized Poisson solution -/

@[expose] public noncomputable section

open MeasureTheory Set Topology
open scoped ENNReal

namespace GKEK.Internal.Wells

private theorem poissonNormalizedL2_logSq_le {C x : ℝ} (hx : 0 < x)
    (hxc : x ≤ C) :
    |x - 1| ^ 2 ≤ (max C 1) ^ 2 * |Real.log x| := by
  let K : ℝ := max C 1
  have hKone : 1 ≤ K := le_max_right C 1
  have hKnonneg : 0 ≤ K := le_trans (by norm_num) hKone
  have hxK : x ≤ K := le_trans hxc (le_max_left C 1)
  by_cases hx1 : x ≤ 1
  · have hlogle : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx
    have hlognonpos : Real.log x ≤ 0 := by linarith
    have hlogabs : |Real.log x| = -Real.log x := abs_of_nonpos hlognonpos
    have hdiffabs : |x - 1| = 1 - x := by
      rw [abs_of_nonpos]
      · ring
      · linarith
    have hdiffle : 1 - x ≤ |Real.log x| := by rw [hlogabs]; linarith
    have hdiffsq : (1 - x) ^ 2 ≤ 1 - x := by nlinarith
    have hKsq : 1 ≤ K ^ 2 := by nlinarith [sq_nonneg (K - 1)]
    rw [hdiffabs]
    calc
      (1 - x) ^ 2 ≤ |Real.log x| := hdiffsq.trans hdiffle
      _ ≤ K ^ 2 * |Real.log x| := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hKsq) (abs_nonneg (Real.log x))]
  · have hxge : 1 ≤ x := le_of_not_ge hx1
    have hlognonneg : 0 ≤ Real.log x := Real.log_nonneg hxge
    have hmul : x - 1 ≤ x * Real.log x :=
      Real.self_sub_one_le_mul_log (le_of_lt hx)
    have hdiffabs : |x - 1| = x - 1 := abs_of_nonneg (sub_nonneg.mpr hxge)
    have hlogabs : |Real.log x| = Real.log x := abs_of_nonneg hlognonneg
    have hdiffleK : x - 1 ≤ K := by linarith
    have hdiffleKL : x - 1 ≤ K * Real.log x := by
      calc
        x - 1 ≤ x * Real.log x := hmul
        _ ≤ K * Real.log x := mul_le_mul_of_nonneg_right hxK hlognonneg
    rw [hdiffabs, hlogabs]
    calc
      (x - 1) ^ 2 ≤ K * (x - 1) := by
        calc
          (x - 1) ^ 2 = (x - 1) * (x - 1) := by ring
          _ ≤ K * (x - 1) :=
            mul_le_mul_of_nonneg_right hdiffleK (sub_nonneg.mpr hxge)
      _ ≤ K * (K * Real.log x) := mul_le_mul_of_nonneg_left hdiffleKL hKnonneg
      _ = K ^ 2 * Real.log x := by ring

/-- **Equation (eq:poisson-normalized-l2)**. The exponential pointwise inequality converts the
logarithmic oscillation estimate to the normalized local L² bound. -/
theorem poisson_normalized_l2 {d : ℕ} (hd : 0 < d) (U : GKEK.Pos d → ℝ) (hU_lip :
    LocallyLipschitz U) (γ : ℝ) (hγ : 0 < γ) (q₀ : GKEK.Pos d) (hU_strict : ∃ r : ℝ, 0
    < r ∧ ∀ q, ‖q - q₀‖ < r → q ≠ q₀ → U q₀ < U q) (D : Set (GKEK.Phase d))
    (hD_open : IsOpen D) (hx₀D : GKEK.Phase.mk q₀ 0 ∈ D) (ϱ : ℝ) (hϱ : 0 < ϱ) (hballD
    : Metric.closedBall (GKEK.Phase.mk q₀ 0) ϱ ⊆ D) (hbarrier : ∀ x ∈ Metric.closedBall
    (GKEK.Phase.mk q₀ 0) ϱ, x ≠ GKEK.Phase.mk q₀ 0 → GKEK.ham U (GKEK.Phase.mk q₀ 0) <
    GKEK.ham U x) (b₁ b₂ b₃ r_q r_p : ℝ) (xQ : GKEK.Phase d) (hlevels : GKEK.ham U
    (GKEK.Phase.mk q₀ 0) < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧ ∀ x, dist x
    (GKEK.Phase.mk q₀ 0) = ϱ → b₃ < GKEK.ham U x) (h_rq : 0 < r_q) (h_rp : 0 < r_p) (Q V :
    Set (GKEK.Phase d)) (hQ : Q = GKEK.Internal.Wells.phaseProductCube xQ r_q r_p) (hQ_open :
    IsOpen Q) (hx₀Q : GKEK.Phase.mk q₀ 0 ∈ Q) (hQsub : closure Q ⊆ {x | GKEK.ham U x <
    b₁}) (hV_open : IsOpen V) (hx₀V : GKEK.Phase.mk q₀ 0 ∈ V) (hVQ : closure V ⊆ Q)
    (hΔ : 0 < b₁ - sSup (Set.image (GKEK.ham U) Q)) (V' : Set (GKEK.Phase d)) (hV'_open :
    IsOpen V') (hV'_bounded : Bornology.IsBounded V') (hVclosure' : closure V ⊆ V') (hV'Q :
    closure V' ⊆ Q) : ∃ C : ℝ, 0 ≤ C ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ T : GKEK.Phase d → ℝ,
    GKEK.IsLocalPoissonSolution D U γ ε T → (∀ᵐ x ∂(volume.restrict D), 0 ≤ T x) →
    ∃ T' : GKEK.Phase d → ℝ, ContinuousOn T' D ∧ (∀ᵐ x ∂(volume.restrict D), T' x =
    T x) ∧ (∀ x ∈ D, 0 ≤ T' x) ∧ ∀ δ : ℝ, 0 < δ →
      let Mδ : ℝ :=
        Real.exp ((volume Q).toReal⁻¹ * ∫ x in Q, Real.log (T' x + δ) ∂volume)
      let fδ : GKEK.Phase d → ℝ := fun x => (T' x + δ) / Mδ
      eLpNorm (fun x => fδ x - 1) 2 (volume.restrict V') ≤
        ENNReal.ofReal (C * Real.exp (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (4 * ε)))) := by
  classical
  let x₀ : GKEK.Phase d := GKEK.Phase.mk q₀ 0
  obtain ⟨rV, hrV, hballQ⟩ := Metric.isOpen_iff.mp hQ_open x₀ hx₀Q
  let Vgeom : Set (GKEK.Phase d) := Metric.ball x₀ (rV / 2)
  have hVgeomOpen : IsOpen Vgeom := Metric.isOpen_ball
  have hx₀Vgeom : x₀ ∈ Vgeom := Metric.mem_ball_self (by positivity)
  have hVgeomQ : closure Vgeom ⊆ Q := by
    intro x hx
    have hxclosed : x ∈ Metric.closedBall x₀ (rV / 2) :=
      Metric.closure_ball_subset_closedBall hx
    exact hballQ (Metric.mem_ball.mpr (lt_of_le_of_lt hxclosed (by linarith)))
  let W := connectedComponentIn {x | GKEK.ham U x < b₃} x₀
  have hgeom := GKEK.Internal.Wells.poisson_flatness_interior_component
    U hU_lip γ hγ q₀ hU_strict ϱ hϱ D hD_open hx₀D hballD hbarrier
    b₁ b₂ b₃ r_q r_p xQ hlevels h_rq h_rp Q Vgeom hQ hQ_open hx₀Q hQsub
    hVgeomOpen hx₀Vgeom hVgeomQ hΔ
  have hQW : closure Q ⊆ W := by simpa [W] using hgeom.1
  have hWball : closure W ⊆ Metric.ball x₀ ϱ := by simpa [W] using hgeom.2.2
  have hclosureQball : closure Q ⊆ Metric.ball x₀ ϱ :=
    hQW.trans (subset_closure.trans hWball)
  have hQ_D : closure Q ⊆ D :=
    hclosureQball.trans (Metric.ball_subset_closedBall.trans hballD)
  have hQcompact : IsCompact (closure Q) := by
    apply (ProperSpace.isCompact_closedBall x₀ ϱ).of_isClosed_subset isClosed_closure
    exact hclosureQball.trans Metric.ball_subset_closedBall
  obtain ⟨Cosc, hCosc, hOsc⟩ :=
    GKEK.Internal.Wells.poisson_log_oscillation
      hd U hU_lip γ hγ q₀ hU_strict D hD_open hx₀D ϱ hϱ hballD hbarrier
      b₁ b₂ b₃ r_q r_p xQ hlevels h_rq h_rp Q hQ hQ_open hx₀Q
      hQcompact hQ_D hQsub hΔ
  obtain ⟨Cupper, hCupper, ε₀, hε₀pos, hε₀le, hUpper⟩ :=
    GKEK.Internal.Wells.poisson_normalized_upper
      hd U hU_lip γ hγ q₀ hU_strict D hD_open hx₀D ϱ hϱ hballD hbarrier
      b₁ b₂ b₃ r_q r_p xQ hlevels h_rq h_rp Q V hQ hQ_open hx₀Q hQsub
      hV_open hx₀V hVQ hΔ V' hV'_open hV'_bounded hVclosure' hV'Q
  let K : ℝ := max Cupper 1
  let C : ℝ := Real.sqrt (K ^ 2 * Cosc)
  refine ⟨C, Real.sqrt_nonneg _, ε₀, hε₀pos, hε₀le, ?_⟩
  intro ε hε hεsmall T hT hTnonneg
  have hεle : ε ≤ 1 := le_trans (le_of_lt hεsmall) hε₀le
  obtain ⟨Tlog, hTlogcont, hTlogae, hTlognonneg, hLogEstimate⟩ :=
    hOsc ε hε hεle T hT hTnonneg
  obtain ⟨Tupper, hTuppercont, hTupperae, hTuppernonneg, hUpperPoint⟩ :=
    hUpper ε hε hεsmall T hT hTnonneg
  have hRepAe : Tupper =ᵐ[volume.restrict D] Tlog := by
    filter_upwards [hTupperae, hTlogae] with x hxu hxl
    exact hxu.trans hxl.symm
  have hRepEq : EqOn Tupper Tlog D :=
    Measure.eqOn_open_of_ae_eq hRepAe hD_open hTuppercont hTlogcont
  refine ⟨Tupper, hTuppercont, hTupperae, ?_, ?_⟩
  · intro x hx
    exact hTuppernonneg x hx
  · intro δ hδ
    let Mup : ℝ := Real.exp ((volume Q).toReal⁻¹ *
      ∫ x in Q, Real.log (Tupper x + δ) ∂volume)
    let Mlog : ℝ := Real.exp ((volume Q).toReal⁻¹ *
      ∫ x in Q, Real.log (Tlog x + δ) ∂volume)
    let F : GKEK.Phase d → ℝ := fun x => (Tupper x + δ) / Mup - 1
    let H : GKEK.Phase d → ℝ := fun x =>
      |Real.log (Tupper x + δ) - Real.log Mup|
    have hlogIntegralEq :
        ∫ x in Q, Real.log (Tupper x + δ) ∂volume =
          ∫ x in Q, Real.log (Tlog x + δ) ∂volume := by
      apply setIntegral_congr_fun hQ_open.measurableSet
      intro x hx
      exact congrArg (fun y : ℝ => Real.log (y + δ))
        (hRepEq (hQ_D (subset_closure hx)))
    have hM : Mup = Mlog := by
      dsimp [Mup, Mlog]
      rw [hlogIntegralEq]
    have hMup : 0 < Mup := by
      dsimp [Mup]
      exact Real.exp_pos _
    have hTupperQ : ContinuousOn Tupper (closure Q) := hTuppercont.mono hQ_D
    have hargCont : ContinuousOn (fun x => Tupper x + δ) (closure Q) :=
      hTupperQ.add continuousOn_const
    have hargNe : ∀ x ∈ closure Q, Tupper x + δ ≠ 0 := by
      intro x hx
      exact ne_of_gt (add_pos_of_nonneg_of_pos
        (hTuppernonneg x (hQ_D hx)) hδ)
    have hlogCont : ContinuousOn (fun x => Real.log (Tupper x + δ)) (closure Q) :=
      hargCont.log hargNe
    have hHcont : ContinuousOn H (closure Q) := by
      dsimp [H]
      exact (hlogCont.sub continuousOn_const).abs
    have hFcont : ContinuousOn F (closure Q) := by
      dsimp [F]
      exact (hargCont.div_const Mup).sub continuousOn_const
    have hF2cont : ContinuousOn (fun x => |F x| ^ 2) (closure Q) :=
      (hFcont.abs).pow 2
    have hKHcont : ContinuousOn (fun x => K ^ 2 * H x) (closure Q) :=
      continuousOn_const.mul hHcont
    have hHIntClosure : IntegrableOn H (closure Q) volume :=
      hHcont.integrableOn_compact hQcompact
    have hHQ : IntegrableOn H Q volume :=
      hHIntClosure.mono_set subset_closure
    have hF2IntClosure : IntegrableOn (fun x => |F x| ^ 2) (closure Q) volume :=
      hF2cont.integrableOn_compact hQcompact
    have hF2IntV : IntegrableOn (fun x => |F x| ^ 2) V' volume :=
      hF2IntClosure.mono_set (fun x hx => subset_closure (hV'Q (subset_closure hx)))
    have hKHIntV : IntegrableOn (fun x => K ^ 2 * H x) V' volume :=
      hKHcont.integrableOn_compact hQcompact |>.mono_set
        (fun x hx => subset_closure (hV'Q (subset_closure hx)))
    have hpoint : ∀ x ∈ V', |F x| ^ 2 ≤ K ^ 2 * H x := by
      intro x hx
      have hxQ : x ∈ Q := hV'Q (subset_closure hx)
      have hxD : x ∈ D := hQ_D (subset_closure hxQ)
      have hnum : 0 < Tupper x + δ :=
        add_pos_of_nonneg_of_pos (hTuppernonneg x hxD) hδ
      have hFpos : 0 < (Tupper x + δ) / Mup := div_pos hnum hMup
      have hFle : (Tupper x + δ) / Mup ≤ Cupper := hUpperPoint δ hδ x hx
      have hscalar := poissonNormalizedL2_logSq_le hFpos hFle
      have hlogf : Real.log ((Tupper x + δ) / Mup) =
          Real.log (Tupper x + δ) - Real.log Mup :=
        Real.log_div hnum.ne' hMup.ne'
      simpa [F, H, K, hlogf] using hscalar
    have hIntBound :
        ∫ x in V', |F x| ^ 2 ∂volume ≤ K ^ 2 * ∫ x in Q, H x ∂volume := by
      calc
        ∫ x in V', |F x| ^ 2 ∂volume ≤ ∫ x in V', K ^ 2 * H x ∂volume :=
          setIntegral_mono_on hF2IntV hKHIntV hV'_open.measurableSet hpoint
        _ = K ^ 2 * ∫ x in V', H x ∂volume := by rw [integral_const_mul]
        _ ≤ K ^ 2 * ∫ x in Q, H x ∂volume := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg K)
          exact setIntegral_mono_set hHQ
            (ae_of_all _ (fun x => abs_nonneg _))
            (ae_of_all _ (fun x hx => hV'Q (subset_closure hx)))
    have hLogToUpper :
        ∫ x in Q, H x ∂volume ≤
          Cosc * Real.exp (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (2 * ε))) := by
      have hEqInt :
          ∫ x in Q, H x ∂volume =
            ∫ x in Q, |Real.log (Tlog x + δ) - Real.log Mlog| ∂volume := by
        apply setIntegral_congr_fun hQ_open.measurableSet
        intro x hx
        dsimp [H]
        rw [hRepEq (hQ_D (subset_closure hx)), hM]
      rw [hEqInt]
      simpa [Mlog] using hLogEstimate δ hδ
    have hC2 : C ^ 2 = K ^ 2 * Cosc := by
      dsimp [C]
      exact Real.sq_sqrt (mul_nonneg (sq_nonneg K) hCosc)
    have hExp :
        Real.exp (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (2 * ε))) =
          Real.exp (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (4 * ε))) ^ 2 := by
      calc
        _ = Real.exp (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (4 * ε)) +
            -((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (4 * ε))) := by
              congr 1
              field_simp [ne_of_gt hε]
              ring
        _ = Real.exp (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (4 * ε))) *
            Real.exp (-((b₁ - sSup (GKEK.ham U '' Q)) / (4 * ε))) := by rw [Real.exp_add]
        _ = _ := by ring
    have hIntFinal :
        ∫ x in V', |F x| ^ 2 ∂volume ≤
          (C * Real.exp (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (4 * ε)))) ^ 2 := by
      calc
        _ ≤ K ^ 2 * ∫ x in Q, H x ∂volume := hIntBound
        _ ≤ K ^ 2 * (Cosc * Real.exp
            (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (2 * ε)))) :=
          mul_le_mul_of_nonneg_left hLogToUpper (sq_nonneg K)
        _ = (C * Real.exp
            (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (4 * ε)))) ^ 2 := by
          calc
            K ^ 2 * (Cosc * Real.exp
                (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (2 * ε)))) =
                (K ^ 2 * Cosc) * Real.exp
                  (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (2 * ε))) := by ring
            _ = C ^ 2 * Real.exp
                (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (2 * ε))) := by rw [← hC2]
            _ = C ^ 2 * Real.exp
                (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (4 * ε))) ^ 2 := by rw [hExp]
            _ = (C * Real.exp
                (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (4 * ε)))) ^ 2 := by ring
    have hFmeas : AEStronglyMeasurable F (volume.restrict V') := by
      have hglobal : Measurable (Q.piecewise F (fun _ => 0)) := by
        apply ContinuousOn.measurable_piecewise
          (hFcont.mono subset_closure) continuousOn_const hQ_open.measurableSet
      have hrestr : AEStronglyMeasurable (Q.piecewise F (fun _ => 0))
          (volume.restrict V') := hglobal.aestronglyMeasurable.restrict
      refine hrestr.congr ?_
      filter_upwards [ae_restrict_mem hV'_open.measurableSet] with x hx
      have hxQ : x ∈ Q := hV'Q (subset_closure hx)
      simp [hxQ]
    have hNormSq :
        eLpNorm F (2 : ℝ≥0∞) (volume.restrict V') ^ 2 =
          ∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ) ∂(volume.restrict V') := by
      have h := MeasureTheory.eLpNorm_nnreal_pow_eq_lintegral (f := F)
        (p := (2 : NNReal)) (by norm_num : (2 : NNReal) ≠ 0) hFmeas
      simpa using h
    have hLintegral :
        ∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ) ∂(volume.restrict V') ≤
          ENNReal.ofReal
            ((C * Real.exp (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) /
              (4 * ε)))) ^ 2) := by
      have hEq :
          ∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ) ∂(volume.restrict V') =
            ENNReal.ofReal (∫ x in V', |F x| ^ 2 ∂volume) := by
        have hpointNorm : ∀ x, ‖F x‖ₑ ^ (2 : ℝ) =
            ENNReal.ofReal (|F x| ^ 2) := by
          intro x
          calc
            ‖F x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (|F x| ^ (2 : ℝ)) := by
              rw [Real.eNorm_eq_ofReal_abs,
                ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (F x))
                  (by norm_num : 0 ≤ (2 : ℝ))]
            _ = ENNReal.ofReal (|F x| ^ 2) := by
              congr 1
              exact Real.rpow_natCast (|F x|) 2
        calc
          (∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ) ∂(volume.restrict V')) =
              ∫⁻ x, ENNReal.ofReal (|F x| ^ 2) ∂(volume.restrict V') := by
                exact lintegral_congr_ae (ae_of_all _ hpointNorm)
          _ = ENNReal.ofReal (∫ x, |F x| ^ 2 ∂(volume.restrict V')) :=
            (ofReal_integral_eq_lintegral_ofReal hF2IntV
              (ae_of_all _ (fun x => sq_nonneg (|F x|)))).symm
      rw [hEq]
      exact ENNReal.ofReal_le_ofReal hIntFinal
    have hnormsq :
        eLpNorm F (2 : ℝ≥0∞) (volume.restrict V') ^ 2 ≤
          (ENNReal.ofReal
            (C * Real.exp (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) /
              (4 * ε))))) ^ 2 := by
      calc
        _ = ∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ) ∂(volume.restrict V') := hNormSq
        _ ≤ _ := by
          rw [← ENNReal.ofReal_pow (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) 2]
          exact hLintegral
    apply (ENNReal.rpow_le_rpow_iff (by norm_num : 0 < (2 : ℝ))).mp
    simpa [ENNReal.rpow_natCast] using hnormsq

end GKEK.Internal.Wells

end
