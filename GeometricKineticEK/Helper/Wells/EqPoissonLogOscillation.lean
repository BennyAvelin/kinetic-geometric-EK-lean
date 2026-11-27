/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqPoissonLogEquation
public import GeometricKineticEK.Helper.Wells.EqPoissonLogLocalEnergy
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessGeometricMean
public import GeometricKineticEK.Helper.Wells.LemPoissonMomentL1
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessInteriorComponent
public import GeometricKineticEK.Helper.Wells.EqPoissonCutoffProperties
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessWeightedLogTest
public import GeometricKineticEK.Helper.Wells.EqPoissonReciprocalIdentity
public import GeometricKineticEK.Helper.Wells.EqPoissonReciprocalBound

/-! # Logarithmic oscillation of a local Poisson solution -/

@[expose] public noncomputable section

open MeasureTheory Set Topology Filter
open scoped ContDiff ENNReal

set_option linter.style.haveILetI false

namespace GKEK.Internal.Wells

private theorem poissonLogOscillation_weakGradientCongr {d : ℕ}
    {D : Set (GKEK.Phase d)} {u : GKEK.Phase d → ℝ}
    {G G' : GKEK.Phase d → GKEK.Pos d}
    (hG : GKEK.HasWeakMomentumGradientOn D u G)
    (hGG' : G =ᵐ[volume.restrict D] G') :
    GKEK.HasWeakMomentumGradientOn D u G' := by
  refine ⟨hG.1, hG.2.1.congr hGG', hG.2.2.1, ?_, ?_⟩
  · intro K hK hKD
    have hGG'K : G =ᵐ[volume.restrict K] G' :=
      hGG'.filter_mono (ae_mono (Measure.restrict_mono_set volume hKD))
    exact (memLp_congr_ae hGG'K).1 (hG.2.2.2.1 K hK hKD)
  · intro φ hφ hφD i
    have hpair : (fun x => G' x i * φ x) =ᵐ[volume.restrict D]
        fun x => G x i * φ x := by
      filter_upwards [hGG'] with x hx
      rw [← hx]
    calc
      ∫ x in D, u x * GKEK.phaseMomentumPartial φ i x ∂volume =
          -∫ x in D, G x i * φ x ∂volume := hG.2.2.2.2 φ hφ hφD i
      _ = -∫ x in D, G' x i * φ x ∂volume := by
        congr 1
        exact integral_congr_ae hpair.symm

private theorem poissonLogOscillation_phaseHamContinuous {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U) :
    Continuous (GKEK.ham U) := by
  change Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
  have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.fst x)
    exact WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)
  have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.snd x)
    exact WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
  exact (hU_lip.continuous.comp hq).add
    (((continuous_norm.comp hp).pow 2).div_const (2 : ℝ))

private theorem poissonLogOscillation_smoothProfile (b₁ b₂ : ℝ) (hb : b₁ < b₂) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧
      (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) ∧
      (∀ t, t ≤ b₁ → θ t = 1) ∧
      (∀ t, b₂ ≤ t → θ t = 0) := by
  let θ : ℝ → ℝ := fun t => 1 - Real.smoothTransition ((t - b₁) / (b₂ - b₁))
  have hden : 0 < b₂ - b₁ := sub_pos.mpr hb
  have harg : ContDiff ℝ ∞ (fun t : ℝ => (t - b₁) / (b₂ - b₁)) := by
    exact (contDiff_id.sub contDiff_const).div_const (b₂ - b₁)
  have hsmooth : ContDiff ℝ ∞ θ := by
    dsimp [θ]
    exact contDiff_const.sub (Real.smoothTransition.contDiff.comp harg)
  refine ⟨θ, hsmooth, ?_, ?_, ?_⟩
  · intro t
    constructor
    · dsimp [θ]
      linarith [Real.smoothTransition.le_one ((t - b₁) / (b₂ - b₁))]
    · dsimp [θ]
      linarith [Real.smoothTransition.nonneg ((t - b₁) / (b₂ - b₁))]
  · intro t ht
    dsimp [θ]
    rw [Real.smoothTransition.zero_of_nonpos]
    · ring
    · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hden.le
  · intro t ht
    dsimp [θ]
    rw [Real.smoothTransition.one_of_one_le]
    · ring
    · rw [one_le_div hden]
      linarith

private theorem poissonLogOscillation_gibbsBoundOnCompact {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U) (ε : ℝ)
    (K : Set (GKEK.Phase d)) (hK : IsCompact K) :
    ∃ c : ℝ≥0∞, c ≠ (⊤ : ℝ≥0∞) ∧
      (GKEK.gibbs U ε).restrict K ≤ c • volume.restrict K := by
  have hρ : Continuous (GKEK.gibbsDensity U ε) := by
    have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.fst x)
      exact WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)
    have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.snd x)
      exact WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
    change Continuous (fun x => Real.exp (-GKEK.ham U x / ε))
    exact Real.continuous_exp.comp
      (((hU_lip.continuous.comp hq).add
        ((continuous_norm.comp hp).pow 2 |>.div_const 2)).neg.div_const ε)
  have hρK : IsCompact ((GKEK.gibbsDensity U ε) '' K) := hK.image_of_continuousOn hρ.continuousOn
  obtain ⟨R, hR⟩ := hρK.isBounded.subset_ball (0 : ℝ)
  let M : ℝ := max R 1
  have hM : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hρbound : ∀ x ∈ K, GKEK.gibbsDensity U ε x ≤ M := by
    intro x hx
    have hxball : GKEK.gibbsDensity U ε x ∈ Metric.ball (0 : ℝ) R := hR ⟨x, hx, rfl⟩
    have hxnorm : ‖GKEK.gibbsDensity U ε x‖ < R := by
      simpa [Metric.mem_ball, dist_eq_norm] using hxball
    have hxabs : |GKEK.gibbsDensity U ε x| < R := by simpa [Real.norm_eq_abs] using hxnorm
    exact (le_abs_self _).trans (le_of_lt hxabs) |>.trans (le_max_left _ _)
  let c : ℝ≥0∞ := ENNReal.ofReal M
  have hc : c ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hKmeas : MeasurableSet K := hK.measurableSet
  have hden : ∀ᵐ x ∂(volume.restrict K),
      ENNReal.ofReal (GKEK.gibbsDensity U ε x) ≤ c := by
    filter_upwards [ae_restrict_mem hKmeas] with x hx
    exact ENNReal.ofReal_le_ofReal (hρbound x hx)
  refine ⟨c, hc, ?_⟩
  change (volume.withDensity (fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x))).restrict K ≤ _
  rw [restrict_withDensity hKmeas]
  calc
    _ ≤ (volume.restrict K).withDensity (fun _ => c) := withDensity_mono hden
    _ = c • volume.restrict K := by rw [withDensity_const]

private theorem poissonLogOscillation_phaseMomentumPartialZeroOutside {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (i : Fin d) (x : GKEK.Phase d)
    (hx : x ∉ tsupport φ) : GKEK.phaseMomentumPartial φ i x = 0 := by
  have hzero : ∀ᶠ y in 𝓝 x, φ y = 0 :=
    notMem_tsupport_iff_eventuallyEq.mp hx
  let pmap : GKEK.Pos d → GKEK.Phase d := fun p => GKEK.Phase.mk x.q p
  have hpcont : Continuous pmap := by
    change Continuous (fun p : GKEK.Pos d => WithLp.toLp 2 (x.q, p))
    exact (WithLp.prod_continuous_toLp 2 (GKEK.Pos d) (GKEK.Pos d)).comp
      (continuous_const.prodMk continuous_id)
  have hpAt : pmap x.p = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp (2 : ℝ≥0∞) x
  have hpTendsto : Tendsto pmap (𝓝 x.p) (𝓝 x) := by
    rw [← hpAt]
    exact hpcont.continuousAt.tendsto
  have hsection : ∀ᶠ p in 𝓝 x.p, φ (pmap p) = 0 := hpTendsto.eventually hzero
  have hnot : x.p ∉ tsupport (fun p => φ (pmap p)) :=
    notMem_tsupport_iff_eventuallyEq.mpr hsection
  change fderiv ℝ (fun p => φ (GKEK.Phase.mk x.q p)) x.p
      (EuclideanSpace.single i 1) = 0
  rw [fderiv_of_notMem_tsupport ℝ hnot]
  simp

private theorem poissonLogOscillation_weakGradientRestrict {d : ℕ}
    {D Q : Set (GKEK.Phase d)} {u : GKEK.Phase d → ℝ}
    {G : GKEK.Phase d → GKEK.Pos d}
    (hD : IsOpen D) (hQ : IsOpen Q) (hQD : Q ⊆ D)
    (hG : GKEK.HasWeakMomentumGradientOn D u G) :
    GKEK.HasWeakMomentumGradientOn Q u G := by
  rcases hG with ⟨_, hGmeas, huLoc, hGLoc, htest⟩
  refine ⟨hQ, hGmeas.mono_measure (Measure.restrict_mono_set volume hQD), ?_, ?_, ?_⟩
  · intro K hK hKQ
    exact huLoc K hK (hKQ.trans hQD)
  · intro K hK hKQ
    exact hGLoc K hK (hKQ.trans hQD)
  · intro φ hφ hφQ i
    have hφD : tsupport φ ⊆ D := hφQ.trans hQD
    have hidentity := htest φ hφ hφD i
    have hleft : ∫ x in D, u x * GKEK.phaseMomentumPartial φ i x ∂volume =
        ∫ x in Q, u x * GKEK.phaseMomentumPartial φ i x ∂volume := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet hQD
      intro x hx
      have hxφ : x ∉ tsupport φ := fun hxφ => hx.2 (hφQ hxφ)
      rw [poissonLogOscillation_phaseMomentumPartialZeroOutside φ i x hxφ]
      simp
    have hright : ∫ x in D, G x i * φ x ∂volume =
        ∫ x in Q, G x i * φ x ∂volume := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet hQD
      intro x hx
      have hxφ : x ∉ tsupport φ := fun hxφ => hx.2 (hφQ hxφ)
      have hφx : φ x = 0 := by
        by_contra hne
        exact hxφ (subset_closure (Function.mem_support.mpr hne))
      rw [hφx]
      simp
    calc
      ∫ x in Q, u x * GKEK.phaseMomentumPartial φ i x ∂volume =
          ∫ x in D, u x * GKEK.phaseMomentumPartial φ i x ∂volume := hleft.symm
      _ = -∫ x in D, G x i * φ x ∂volume := hidentity
      _ = -∫ x in Q, G x i * φ x ∂volume := by rw [hright]

private theorem poissonLogOscillation_equationRestrict {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (D Q : Set (GKEK.Phase d))
    (hD : IsOpen D) (hQ : IsOpen Q) (hQD : Q ⊆ D)
    (u S : GKEK.Phase d → ℝ)
    (hEq : GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε u S) :
    GKEK.WeakNegativeGeneratorEquationOn .forward Q U γ ε u S := by
  rcases hEq with ⟨_, huLoc, hSLoc, htest⟩
  refine ⟨hQ, huLoc.mono_set hQD, hSLoc.mono_set hQD, ?_⟩
  intro φ hφ hφQ
  have hφD : tsupport φ ⊆ D := hφQ.trans hQD
  have hidentity := htest φ hφ hφD
  have hleft : ∫ x in D,
      u x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume =
      ∫ x in Q,
        u x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet hQD
    intro x hx
    have hxφ : x ∉ tsupport φ := fun hxφ => hx.2 (hφQ hxφ)
    have hA : GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x = 0 := by
      by_contra hne
      have hxA : x ∈ Function.support
          (GKEK.phaseLebesgueAdjointFor .forward U γ ε φ) :=
        Function.mem_support.mpr hne
      exact hxφ (GKEK.Internal.Cauchy.phaseLebesgueAdjointFor_support_subset_tsupport
        U γ ε hγ hε .forward φ hφ hxA)
    simp [hA]
  have hright : ∫ x in D, S x * φ x ∂volume =
      ∫ x in Q, S x * φ x ∂volume := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet hQD
    intro x hx
    have hxφ : x ∉ tsupport φ := fun hxφ => hx.2 (hφQ hxφ)
    have hφx : φ x = 0 := by
      by_contra hne
      exact hxφ (subset_closure (Function.mem_support.mpr hne))
    simp [hφx]
  calc
    ∫ x in Q, u x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume =
        ∫ x in D,
          u x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume := hleft.symm
    _ = ∫ x in D, S x * φ x ∂volume := hidentity
    _ = ∫ x in Q, S x * φ x ∂volume := hright

private theorem poissonLogOscillation_eLpNormOneIntegral
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {f : α → E} (hf : Integrable f μ) :
    (eLpNorm f 1 μ).toReal = ∫ x, ‖f x‖ ∂μ := by
  rw [toReal_eLpNorm, lpNorm_one_eq_integral_norm hf.aestronglyMeasurable]

private theorem poissonLogOscillation_eLpNormTwo_eq_sqrt
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal = Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  rw [ENNReal.toReal_ofReal (by positivity)]
  simp [Real.sqrt_eq_rpow]

set_option maxHeartbeats 400000 in
-- The nested cube moment estimate needs a larger elaboration budget.
/-- **Equation (eq:poisson-log-oscillation)**. The logarithm of a nonnegative local Poisson solution
has exponentially small unweighted `L¹` oscillation on the fixed phase cube, uniformly over its
positive regularizations. -/
theorem poisson_log_oscillation {d : ℕ} (hd : 0 < d)
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (γ : ℝ) (hγ : 0 < γ) (q₀ : GKEK.Pos d)
    (hU_strict : ∃ r : ℝ, 0 < r ∧
      ∀ q, ‖q - q₀‖ < r → q ≠ q₀ → U q₀ < U q)
    (D : Set (GKEK.Phase d)) (hD_open : IsOpen D)
    (hx₀D : GKEK.Phase.mk q₀ 0 ∈ D)
    (ϱ : ℝ) (hϱ : 0 < ϱ)
    (hballD : Metric.closedBall (GKEK.Phase.mk q₀ 0) ϱ ⊆ D)
    (hbarrier : ∀ x ∈ Metric.closedBall (GKEK.Phase.mk q₀ 0) ϱ,
      x ≠ GKEK.Phase.mk q₀ 0 →
        GKEK.ham U (GKEK.Phase.mk q₀ 0) < GKEK.ham U x)
    (b₁ b₂ b₃ r_q r_p : ℝ) (xQ : GKEK.Phase d)
    (hlevels : GKEK.ham U (GKEK.Phase.mk q₀ 0) < b₁ ∧
      b₁ < b₂ ∧ b₂ < b₃ ∧
      ∀ x, dist x (GKEK.Phase.mk q₀ 0) = ϱ → b₃ < GKEK.ham U x)
    (h_rq : 0 < r_q) (h_rp : 0 < r_p)
    (Q : Set (GKEK.Phase d))
    (hQ : Q = GKEK.Internal.Wells.phaseProductCube xQ r_q r_p)
    (hQ_open : IsOpen Q) (hx₀Q : GKEK.Phase.mk q₀ 0 ∈ Q)
    (hQcompact : IsCompact (closure Q)) (hQ_D : closure Q ⊆ D)
    (hQbelow : closure Q ⊆ {x | GKEK.ham U x < b₁})
    (hΔ : 0 < b₁ - sSup (Set.image (GKEK.ham U) Q)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ T : GKEK.Phase d → ℝ, GKEK.IsLocalPoissonSolution D U γ ε T →
      (∀ᵐ x ∂(volume.restrict D), 0 ≤ T x) →
      ∃ T' : GKEK.Phase d → ℝ, ContinuousOn T' D ∧
        (∀ᵐ x ∂(volume.restrict D), T' x = T x) ∧
        (∀ x ∈ D, 0 ≤ T' x) ∧
        ∀ δ : ℝ, 0 < δ →
          let ψδ : GKEK.Phase d → ℝ := fun x => Real.log (T' x + δ)
          let Mδ : ℝ := Real.exp ((volume Q).toReal⁻¹ *
            ∫ x in Q, ψδ x ∂volume)
          ∫ x in Q, |ψδ x - Real.log Mδ| ∂volume ≤
            C * Real.exp (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (2 * ε))) := by
  classical
  let x₀ : GKEK.Phase d := GKEK.Phase.mk q₀ 0
  obtain ⟨rV, hrV, hballVQ⟩ := Metric.isOpen_iff.mp hQ_open x₀ hx₀Q
  let V : Set (GKEK.Phase d) := Metric.ball x₀ (rV / 2)
  have hVopen : IsOpen V := Metric.isOpen_ball
  have hx₀V : x₀ ∈ V := Metric.mem_ball_self (by positivity)
  have hVQ : closure V ⊆ Q := by
    intro x hx
    have hxclosed : x ∈ Metric.closedBall x₀ (rV / 2) :=
      Metric.closure_ball_subset_closedBall hx
    exact hballVQ (Metric.mem_ball.mpr (by
      exact lt_of_le_of_lt hxclosed (by linarith)))
  let W : Set (GKEK.Phase d) :=
    connectedComponentIn {x | GKEK.ham U x < b₃} x₀
  have hGeom := GKEK.Internal.Wells.poisson_flatness_interior_component
    U hU_lip γ hγ q₀ hU_strict ϱ hϱ D hD_open hx₀D hballD hbarrier
    b₁ b₂ b₃ r_q r_p xQ hlevels h_rq h_rp Q V hQ hQ_open hx₀Q hQbelow
    hVopen hx₀V hVQ hΔ
  have hQW : closure Q ⊆ W := by simpa [W] using hGeom.1
  have hWfrontier : frontier W ⊆ {x | GKEK.ham U x = b₃} := by
    simpa [W] using hGeom.2.1
  have hWball : closure W ⊆ Metric.ball x₀ ϱ := by
    simpa [W] using hGeom.2.2
  have hhamcont := poissonLogOscillation_phaseHamContinuous U hU_lip
  have hWopen : IsOpen W := by
    have hOopen : IsOpen {x : GKEK.Phase d | GKEK.ham U x < b₃} :=
      isOpen_lt hhamcont continuous_const
    simpa [W] using hOopen.connectedComponentIn
  have hWcompact : IsCompact (closure W) := by
    apply (ProperSpace.isCompact_closedBall x₀ ϱ).of_isClosed_subset
      isClosed_closure
    exact hWball.trans Metric.ball_subset_closedBall
  rcases hlevels with ⟨h₀b₁, hb₁b₂, hb₂b₃, hSphere⟩
  obtain ⟨θ, hθsmooth, hθbounds, hθone, hθzero⟩ :=
    poissonLogOscillation_smoothProfile b₁ b₂ hb₁b₂
  let χ : GKEK.Phase d → ℝ := GKEK.Internal.Wells.poissonCutoff U W θ
  have hcut := GKEK.Internal.Wells.poisson_cutoff_properties
    U hU_lip W hWopen hWcompact b₁ b₂ b₃ hb₁b₂ hb₂b₃ hWfrontier
    θ hθsmooth hθbounds hθone hθzero Q hQbelow hQW
  rcases hcut with ⟨⟨Lχ, hLχ, hχlip⟩, hχfiber, hχderiv, ⟨H, hH, hHae, hPband⟩,
    hχtransport, hcutQ⟩
  have hχbound : ∀ x, ‖χ x‖ ≤ 1 := by
    intro x
    by_cases hx : x ∈ W
    · change ‖GKEK.Internal.Wells.poissonCutoff U W θ x‖ ≤ 1
      rw [GKEK.Internal.Wells.poissonCutoff_of_mem U W θ x hx]
      rw [Real.norm_eq_abs, abs_of_nonneg (hθbounds _).1]
      exact (hθbounds _).2
    · simp [χ, GKEK.Internal.Wells.poissonCutoff_of_not_mem, hx]
  have hχLip : LipschitzWith ⟨Lχ, hLχ⟩ χ :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq]
      exact hχlip x y
  have hχsupportData := GKEK.Internal.Wells.poissonCutoff_compactSupportIn
    U W θ b₂ b₃ hθzero hWopen hWcompact hhamcont hWfrontier hb₂b₃
  have hχcompact : HasCompactSupport χ := by
    change IsCompact (closure (Function.support χ))
    simpa [χ] using hχsupportData.1
  have hχsupportD : tsupport χ ⊆ D := by
    intro x hx
    have hxW : x ∈ W := by simpa [χ] using hχsupportData.2 hx
    exact hballD (Metric.ball_subset_closedBall (hWball (subset_closure hxW)))
  have hχQ : ∀ x ∈ Q, χ x = 1 := by
    intro x hx
    exact hcutQ x hx
  let P₀ : GKEK.Phase d → GKEK.Pos d := fun x =>
    gradient (fun p => χ (GKEK.Phase.mk x.q p)) x.p
  have hP₀band : tsupport P₀ ⊆ W ∩
      {x | b₁ ≤ GKEK.ham U x ∧ GKEK.ham U x ≤ b₂} := by
    simpa [P₀, χ] using hPband
  let K : Set (GKEK.Phase d) :=
    closure W ∩ {x | GKEK.ham U x ∈ Set.Icc b₁ b₂}
  have hKcompact : IsCompact K := by
    apply hWcompact.inter_right
    exact isClosed_Icc.preimage hhamcont
  have hP₀support : tsupport P₀ ⊆ K := by
    intro x hx
    rcases hP₀band hx with ⟨hxW, hxBand⟩
    exact ⟨subset_closure hxW, hxBand⟩
  let P : GKEK.Phase d → GKEK.Pos d := K.indicator P₀
  have hP_eq : P = P₀ := by
    funext x
    by_cases hx : x ∈ K
    · simp [P, hx]
    · have hzero : P₀ x = 0 := by
        by_contra hne
        exact hx (hP₀support (subset_closure (Function.mem_support.mpr hne)))
      simp [P, hx, hzero]
  have hPsupport : tsupport P ⊆ K := by
    apply closure_minimal
    · intro x hx
      simp only [Function.mem_support] at hx
      by_contra hxK
      simp [P, hxK] at hx
    · exact hKcompact.isClosed
  have hPcompact : IsCompact (tsupport P) :=
    hKcompact.of_isClosed_subset (isClosed_tsupport P) hPsupport
  have hPhigh : tsupport P ⊆ {x | b₁ ≤ GKEK.ham U x} := by
    intro x hx
    have hxK := hPsupport hx
    exact hxK.2.1
  have hHaeP : H =ᵐ[volume] P := by
    exact hHae.trans (Filter.Eventually.of_forall fun x => (congrFun hP_eq x).symm)
  have hPweak : GKEK.HasWeakMomentumGradientOn Set.univ χ P := by
    apply poissonLogOscillation_weakGradientCongr hH
    simpa only [Measure.restrict_univ] using hHaeP
  obtain ⟨Lp, hLp, hPbound⟩ := hχderiv 0
  have hPnorm : ∀ x, ‖P x‖ ≤ Lp := by
    intro x
    rw [hP_eq]
    let f : GKEK.Pos d → ℝ := fun p => χ (GKEK.Phase.mk x.q p)
    have hdf : ‖fderiv ℝ f x.p‖ ≤ Lp := by
      rw [← norm_iteratedFDeriv_one]
      exact hPbound x.q x.p
    have hgrad : ‖gradient f x.p‖ = ‖fderiv ℝ f x.p‖ := by
      rw [gradient, (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.norm_map]
    change ‖gradient (fun p => χ (GKEK.Phase.mk x.q p)) x.p‖ ≤ Lp
    rw [hgrad]
    exact hdf
  obtain ⟨C₀, hC₀, hReciprocalBound⟩ :=
    GKEK.Internal.Wells.poisson_reciprocal_bound U hU_lip γ b₁ hγ χ hχcompact
      ⟨Lχ, hLχ, fun x y => by simpa [χ] using hχlip x y⟩ P hPweak hPcompact
      hPhigh ⟨Lp, hLp, hPnorm⟩ D hD_open hχsupportD
  obtain ⟨Cenergy, hCenergy, hLocalEnergy⟩ :=
    GKEK.Internal.Wells.poisson_log_local_energy U hU_lip γ hγ q₀ hU_strict D hD_open
      hx₀D ϱ hϱ hballD hbarrier b₁ b₂ b₃ r_q r_p xQ
      ⟨h₀b₁, hb₁b₂, hb₂b₃, hSphere⟩ h_rq h_rp Q hQ_D hQ
      hQ_open hQbelow hΔ χ hχQ C₀ hC₀
  let Qq : Set (GKEK.Pos d) := ⋂ i : Fin d, {q | |q i - xQ.q i| < r_q}
  have hqcont : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous (WithLp.fst : GKEK.Phase d → GKEK.Pos d)
    exact WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)
  have hqproj : IsCompact (GKEK.Phase.q '' closure Q) := hQcompact.image hqcont
  have hQqproj : Qq ⊆ GKEK.Phase.q '' closure Q := by
    intro q hq
    have hxQ : GKEK.Phase.mk q xQ.p ∈ Q := by
      rw [hQ]
      change (∀ i : Fin d, |(GKEK.Phase.mk q xQ.p).q i - xQ.q i| < r_q) ∧
        ∀ i : Fin d, |(GKEK.Phase.mk q xQ.p).p i - xQ.p i| < r_p
      have hqmk : (GKEK.Phase.mk q xQ.p).q = q := rfl
      have hpmk : (GKEK.Phase.mk q xQ.p).p = xQ.p := rfl
      rw [hqmk, hpmk]
      exact ⟨(by simpa [Qq] using hq), fun i => by simp [h_rp]⟩
    exact ⟨GKEK.Phase.mk q xQ.p, subset_closure hxQ, rfl⟩
  have hUlipOn : LocallyLipschitzOn (Set.univ : Set (GKEK.Pos d)) U := by
    simpa [LocallyLipschitzOn, LocallyLipschitz] using hU_lip
  obtain ⟨rLip, hrLip, hrLipQ⟩ := hqproj.exists_cthickening_subset_open isOpen_univ
    (Set.subset_univ (GKEK.Phase.q '' closure Q))
  let Kq : Set (GKEK.Pos d) := Metric.cthickening rLip (GKEK.Phase.q '' closure Q)
  have hKqcompact : IsCompact Kq := hqproj.cthickening
  obtain ⟨Lforce, hLipForce⟩ :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hKqcompact
      (hUlipOn.mono hrLipQ)
  have hforcePoint : ∀ q ∈ Qq, ‖gradient U q‖ ≤ (Lforce : ℝ) := by
    intro q hq
    have hqProj : q ∈ GKEK.Phase.q '' closure Q := hQqproj hq
    have hqInterior : q ∈ interior Kq := by
      apply Metric.thickening_subset_interior_cthickening
      apply Metric.mem_thickening_iff.mpr
      exact ⟨q, hqProj, by simpa using hrLip⟩
    have hderiv := norm_fderiv_le_of_lipschitzOn ℝ
      (isOpen_interior.mem_nhds hqInterior) (hLipForce.mono interior_subset)
    calc
      ‖gradient U q‖ = ‖fderiv ℝ U q‖ := by
        rw [gradient]
        exact (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.norm_map _
      _ ≤ Lforce := hderiv
  have hforceBound : 0 ≤ (Lforce : ℝ) := Lforce.2
  have hQqOpen : IsOpen Qq := by
    change IsOpen (⋂ i : Fin d, {q : GKEK.Pos d | |q i - xQ.q i| < r_q})
    apply isOpen_iInter_of_finite
    intro i
    let f : GKEK.Pos d → ℝ := fun q => |q i - xQ.q i|
    have hf : Continuous f := continuous_abs.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).sub continuous_const)
    change IsOpen (f ⁻¹' Set.Iio r_q)
    exact isOpen_Iio.preimage hf
  have hforceAE : ∀ᵐ q ∂(volume.restrict Qq), ‖gradient U q‖ ≤ (Lforce : ℝ) := by
    filter_upwards [ae_restrict_mem hQqOpen.measurableSet] with q hq
    exact hforcePoint q hq
  have hforceAE' : ∀ᵐ q ∂(volume.restrict
      {q | ∀ i : Fin d, |q i - xQ.q i| < r_q}),
      ‖gradient U q‖ ≤ (Lforce : ℝ) := by
    have hQqeq : Qq = {q | ∀ i : Fin d, |q i - xQ.q i| < r_q} := by
      ext q
      simp [Qq]
    rw [← hQqeq]
    exact hforceAE
  obtain ⟨CQ, hCQ, hMoment⟩ :=
    GKEK.Internal.Wells.poisson_moment_l1 hd (Lforce : ℝ) γ hforceBound hγ xQ
      r_q r_p h_rq h_rp
  have hMomentU := hMoment U hU_lip hforceAE'
  have hFinalCnonneg : 0 ≤ CQ * (Real.sqrt Cenergy + (1 + γ) * Cenergy) := by
    positivity
  refine ⟨CQ * (Real.sqrt Cenergy + (1 + γ) * Cenergy), hFinalCnonneg, ?_⟩
  intro ε hε hεle T hT hTnonneg
  obtain ⟨T', hT'cont, hT'ae, hT'nonneg, hδdata⟩ :=
    GKEK.Internal.Wells.poisson_log_equation U hU_lip γ ε hγ hε D hD_open T hT hTnonneg
  refine ⟨T', hT'cont, hT'ae, hT'nonneg, ?_⟩
  intro δ hδ
  let ψ : GKEK.Phase d → ℝ := fun x => Real.log (T' x + δ)
  obtain ⟨hψlocalBound, ⟨G, hG, hSloc, hEq⟩⟩ := hδdata δ hδ
  let S : GKEK.Phase d → ℝ := fun x => 1 / (T' x + δ) + γ * ε * ‖G x‖ ^ 2
  have hS : ∀ x ∈ D, S x = 1 / (T' x + δ) + γ * ε * ‖G x‖ ^ 2 := by
    intro x hx
    rfl
  have hidentity := GKEK.Internal.Wells.poisson_reciprocal_identity U hU_lip γ ε hγ hε
    D hD_open T' hT'nonneg δ hδ ψ (by intro x hx; rfl) hψlocalBound G hG S hS hEq
    χ Lχ hLχ (fun x y => by simpa [χ] using hχlip x y) hχcompact hχsupportD hχfiber H
    hH hχtransport
  have hKχ : IsCompact (tsupport χ) := hχcompact.isCompact
  have hKχmeas : MeasurableSet (tsupport χ) := hKχ.measurableSet
  have hKχD : tsupport χ ⊆ D := hχsupportD
  have hSvol : Integrable S (volume.restrict (tsupport χ)) :=
    hSloc.integrableOn_compact_subset hKχD hKχ
  have hGvol : MemLp G 2 (volume.restrict (tsupport χ)) :=
    hG.2.2.2.1 (tsupport χ) hKχ hKχD
  have hGsqVol : Integrable (fun x => ‖G x‖ ^ 2) (volume.restrict (tsupport χ)) :=
    (memLp_two_iff_integrable_sq_norm hGvol.aestronglyMeasurable).mp hGvol
  have hrecipVol : Integrable (fun x => 1 / (T' x + δ))
      (volume.restrict (tsupport χ)) := by
    have hsub := hSvol.sub (hGsqVol.const_mul (γ * ε))
    have hrecipEq : (fun x => S x - (γ * ε) * ‖G x‖ ^ 2) =ᵐ[
        volume.restrict (tsupport χ)] fun x => 1 / (T' x + δ) := by
      filter_upwards [ae_restrict_mem hKχmeas] with x hx
      rw [hS x (hKχD hx)]
      ring
    exact hsub.congr hrecipEq
  have hχsqMeas : AEStronglyMeasurable (fun x => χ x ^ 2)
      (volume.restrict (tsupport χ)) :=
    (hχLip.continuous.pow 2).aestronglyMeasurable.restrict
  have hχsqBound : ∀ᵐ x ∂(volume.restrict (tsupport χ)), ‖χ x ^ 2‖ ≤ 1 := by
    filter_upwards [] with x
    rw [norm_pow]
    nlinarith [hχbound x, norm_nonneg (χ x)]
  have hrecipWeightedVol : Integrable (fun x => χ x ^ 2 / (T' x + δ))
      (volume.restrict (tsupport χ)) := by
    convert hrecipVol.bdd_mul hχsqMeas hχsqBound using 1
    funext x
    ring
  obtain ⟨cGibbs, hcGibbs, hmeasureGibbs⟩ :=
    poissonLogOscillation_gibbsBoundOnCompact U hU_lip ε (tsupport χ) hKχ
  have hrecipWeightedK : Integrable (fun x => χ x ^ 2 / (T' x + δ))
      ((GKEK.gibbs U ε).restrict (tsupport χ)) :=
    hrecipWeightedVol.of_measure_le_smul hcGibbs hmeasureGibbs
  have hrecipWeightedOn : IntegrableOn (fun x => χ x ^ 2 / (T' x + δ))
      (tsupport χ) (GKEK.gibbs U ε) := by
    simpa [IntegrableOn] using hrecipWeightedK
  have hrecipSupport : Function.support (fun x => χ x ^ 2 / (T' x + δ)) ⊆ tsupport χ := by
    intro x hx
    have hχx : χ x ≠ 0 := by
      intro hχx
      apply hx
      simp [hχx]
    exact subset_closure (Function.mem_support.mpr hχx)
  have hrecipGlobal : Integrable (fun x => χ x ^ 2 / (T' x + δ)) (GKEK.gibbs U ε) :=
    (integrableOn_iff_integrable_of_support_subset hrecipSupport).mp hrecipWeightedOn
  have hrecip : IntegrableOn (fun x => χ x ^ 2 / (T' x + δ)) D
      (GKEK.gibbs U ε) := by
    simpa [IntegrableOn] using hrecipGlobal.restrict
  have hχzero : ∀ x ∉ tsupport χ, χ x = 0 := by
    intro x hx
    by_contra hne
    exact hx (subset_closure (Function.mem_support.mpr hne))
  have hχvolMem : MemLp χ (⊤ : ℝ≥0∞) (volume.restrict (tsupport χ)) :=
    hχcompact.memLp_of_bound
      ((hχLip.continuous.aestronglyMeasurable).restrict) 1
      (ae_of_all _ fun x => hχbound x)
  have hχGvol : MemLp (fun x => χ x • G x) 2 (volume.restrict (tsupport χ)) :=
    hχvolMem.smul hGvol
  have hχGweightedK : MemLp (fun x => χ x • G x) 2
      ((GKEK.gibbs U ε).restrict (tsupport χ)) :=
    hχGvol.of_measure_le_smul hcGibbs hmeasureGibbs
  have hχGweightedDK : MemLp (fun x => χ x • G x) 2
      ((GKEK.gibbs U ε).restrict (D ∩ tsupport χ)) :=
    hχGweightedK.mono_measure
      (Measure.restrict_mono_set (μ := GKEK.gibbs U ε) inter_subset_right)
  have hχGindicator : MemLp ((tsupport χ).indicator (fun x => χ x • G x)) 2
      ((GKEK.gibbs U ε).restrict D) := by
    rw [memLp_indicator_iff_restrict hKχmeas.nullMeasurableSet]
    rw [Measure.restrict_restrict hKχmeas, inter_comm]
    exact hχGweightedDK
  have hχGindicatorEq : (fun x => χ x • G x) =
      (tsupport χ).indicator (fun x => χ x • G x) := by
    funext x
    by_cases hx : x ∈ tsupport χ
    · simp [hx]
    · simp [hx, hχzero x hx]
  have hchiG : MemLp (fun x => χ x • G x) 2 ((GKEK.gibbs U ε).restrict D) := by
    exact (memLp_congr_ae (Filter.Eventually.of_forall fun x =>
      congrFun hχGindicatorEq x)).2 hχGindicator
  have hac : GKEK.gibbs U ε ≪ volume := by
    rw [GKEK.gibbs]
    exact withDensity_absolutelyContinuous volume _
  have hHaeP' : H =ᵐ[GKEK.gibbs U ε] P := hHaeP.filter_mono hac.ae_le
  have hidentityP : ∫ x in D, χ x ^ 2 * S x ∂GKEK.gibbs U ε =
      2 * γ * ε * ∫ x in D, χ x * inner ℝ (P x) (G x) ∂GKEK.gibbs U ε := by
    have hcross : (fun x => χ x * inner ℝ (G x) (H x)) =ᵐ[GKEK.gibbs U ε]
        fun x => χ x * inner ℝ (P x) (G x) := by
      filter_upwards [hHaeP'] with x hx
      rw [hx, real_inner_comm]
    have hcrossD := hcross.filter_mono (ae_mono (Measure.restrict_le_self :
      (GKEK.gibbs U ε).restrict D ≤ GKEK.gibbs U ε))
    calc
      _ = 2 * γ * ε * ∫ x in D, χ x * inner ℝ (G x) (H x)
          ∂GKEK.gibbs U ε := hidentity
      _ = 2 * γ * ε * ∫ x in D, χ x * inner ℝ (P x) (G x)
          ∂GKEK.gibbs U ε := by rw [integral_congr_ae hcrossD]
  have hweightedGrad : IntegrableOn (fun x => χ x ^ 2 * ‖G x‖ ^ 2) D
      (GKEK.gibbs U ε) := by
    have hchiGsq := (memLp_two_iff_integrable_sq_norm hchiG.aestronglyMeasurable).mp hchiG
    change Integrable (fun x => χ x ^ 2 * ‖G x‖ ^ 2)
      ((GKEK.gibbs U ε).restrict D)
    convert hchiGsq using 1
    funext x
    simp [norm_smul, mul_pow, sq_abs]
  have hRecipBound := hReciprocalBound ε hε hεle T' hT'nonneg δ hδ G S hrecip
    hchiG hS hidentityP
  have hEnergy := hLocalEnergy ε hε hεle T' hT'nonneg δ hδ G hrecip hweightedGrad
    hRecipBound.2.2
  have hQsubsetD : Q ⊆ D := subset_closure.trans hQ_D
  have hGmeasQ : AEStronglyMeasurable G (volume.restrict Q) :=
    hG.2.1.mono_measure (Measure.restrict_mono_set volume hQsubsetD)
  have hGsqIntQ : Integrable (fun x => ‖G x‖ ^ 2) (volume.restrict Q) := by
    exact hEnergy.1
  have hGmemQ : MemLp G 2 (volume.restrict Q) :=
    (memLp_two_iff_integrable_sq_norm hGmeasQ).2 hGsqIntQ
  have hGweakQ := poissonLogOscillation_weakGradientRestrict
    hD_open hQ_open hQsubsetD hG
  have hEqQ := poissonLogOscillation_equationRestrict U γ ε hγ hε D Q
    hD_open hQ_open hQsubsetD ψ S hEq
  have hSclosure : IntegrableOn S (closure Q) volume :=
    hSloc.integrableOn_compact_subset hQ_D hQcompact
  have hSIntQOn : IntegrableOn S Q volume := hSclosure.mono_set subset_closure
  have hSIntQ : Integrable S (volume.restrict Q) := by
    exact hSIntQOn
  have hSMemQ : MemLp S 1 (volume.restrict Q) := by
    rw [memLp_one_iff_integrable]
    exact hSIntQ
  have hψmemClosure : MemLp ψ 2 (volume.restrict (closure Q)) :=
    hG.2.2.1 (closure Q) hQcompact hQ_D
  have hψmemQ : MemLp ψ 2 (volume.restrict Q) :=
    hψmemClosure.mono_measure (Measure.restrict_mono_set volume subset_closure)
  have hψmemCube : MemLp ψ 2
      (volume.restrict (GKEK.Internal.Wells.phaseProductCube xQ r_q r_p)) := by
    simpa [hQ] using hψmemQ
  have hGmemCube : MemLp G 2
      (volume.restrict (GKEK.Internal.Wells.phaseProductCube xQ r_q r_p)) := by
    simpa [hQ] using hGmemQ
  have hGweakCube : GKEK.HasWeakMomentumGradientOn
      (GKEK.Internal.Wells.phaseProductCube xQ r_q r_p) ψ G := by
    simpa [hQ] using hGweakQ
  have hSMemCube : MemLp S 1
      (volume.restrict (GKEK.Internal.Wells.phaseProductCube xQ r_q r_p)) := by
    simpa [hQ] using hSMemQ
  have hEqCube : GKEK.WeakNegativeGeneratorEquationOn .forward
      (GKEK.Internal.Wells.phaseProductCube xQ r_q r_p) U γ ε ψ S := by
    simpa [hQ] using hEqQ
  have hMomentIneq := hMomentU ε hε hεle ψ S G hψmemCube hGmemCube hGweakCube
    hSMemCube hEqCube
  have hMomentBound :
      (eLpNorm (fun x => ψ x - (volume Q).toReal⁻¹ * ∫ x in Q, ψ x ∂volume)
        1 (volume.restrict Q)).toReal ≤
        CQ * ((eLpNorm G 2 (volume.restrict Q)).toReal +
          (eLpNorm S 1 (volume.restrict Q)).toReal) := by
    simpa only [← hQ] using hMomentIneq
  have hΔeps : 0 < (b₁ - sSup (Set.image (GKEK.ham U) Q)) / ε := div_pos hΔ hε
  have hExpCompare : Real.exp (-(b₁ - sSup (Set.image (GKEK.ham U) Q)) / ε) ≤
      Real.exp (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (2 * ε))) := by
    apply Real.exp_le_exp.mpr
    have hden : ε ≤ 2 * ε := by linarith
    have hdiv := div_le_div_of_nonneg_left hΔ.le hε hden
    rw [neg_div]
    exact neg_le_neg hdiv
  have hExpCompare' : Real.exp (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / ε)) ≤
      Real.exp (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (2 * ε))) := by
    simpa only [neg_div] using hExpCompare
  have hGnormBound : (eLpNorm G 2 (volume.restrict Q)).toReal ≤
      Real.sqrt Cenergy * Real.exp (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (2 * ε))) := by
    rw [poissonLogOscillation_eLpNormTwo_eq_sqrt hGmemQ]
    calc
      Real.sqrt (∫ x in Q, ‖G x‖ ^ 2 ∂volume) ≤
          Real.sqrt (Cenergy * Real.exp
            (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / ε))) :=
        Real.sqrt_le_sqrt hEnergy.2.2.1
      _ = Real.sqrt Cenergy * Real.exp
          (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (2 * ε))) := by
        rw [Real.sqrt_mul hCenergy]
        congr 1
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
        congr 1
        field_simp
  have hSnonnegQ : ∀ x ∈ Q, 0 ≤ S x := by
    intro x hx
    rw [hS x (hQsubsetD hx)]
    have hden : 0 < T' x + δ := by linarith [hT'nonneg x (hQsubsetD hx)]
    positivity
  have hSsplit : ∫ x in Q, S x ∂volume =
      ∫ x in Q, 1 / (T' x + δ) ∂volume +
        γ * ε * ∫ x in Q, ‖G x‖ ^ 2 ∂volume := by
    calc
      ∫ x in Q, S x ∂volume =
          ∫ x in Q, (1 / (T' x + δ) + γ * ε * ‖G x‖ ^ 2) ∂volume := by
            apply setIntegral_congr_fun hQ_open.measurableSet
            intro x hx
            exact hS x (hQsubsetD hx)
      _ = ∫ x in Q, 1 / (T' x + δ) ∂volume +
            γ * ε * ∫ x in Q, ‖G x‖ ^ 2 ∂volume := by
          have hgradScaled : Integrable (fun x => (γ * ε) * ‖G x‖ ^ 2)
              (volume.restrict Q) := hEnergy.1.const_mul (γ * ε)
          change ∫ x, (1 / (T' x + δ) + (γ * ε) * ‖G x‖ ^ 2)
              ∂(volume.restrict Q) = _
          rw [integral_add hEnergy.2.1 hgradScaled, integral_const_mul]
  have hSIntegralBound : ∫ x in Q, S x ∂volume ≤
      Cenergy * ε * (1 + γ) * Real.exp
        (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / ε)) := by
    rw [hSsplit]
    calc
      _ ≤ Cenergy * ε * Real.exp
          (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / ε)) +
          γ * ε * (Cenergy * Real.exp
            (-((b₁ - sSup (GKEK.ham U '' Q)) / ε))) := by
        exact add_le_add hEnergy.2.2.2 (mul_le_mul_of_nonneg_left
          hEnergy.2.2.1 (mul_nonneg hγ.le hε.le))
      _ = Cenergy * ε * (1 + γ) * Real.exp
          (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / ε)) := by ring
  have hSNormEq : (eLpNorm S 1 (volume.restrict Q)).toReal =
      ∫ x in Q, S x ∂volume := by
    have habs : (fun x => ‖S x‖) =ᵐ[volume.restrict Q] S := by
      filter_upwards [ae_restrict_mem hQ_open.measurableSet] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (hSnonnegQ x hx)]
    rw [poissonLogOscillation_eLpNormOneIntegral hSIntQ]
    simpa using integral_congr_ae habs
  have hSNormBound : (eLpNorm S 1 (volume.restrict Q)).toReal ≤
      Cenergy * (1 + γ) * Real.exp
        (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (2 * ε))) := by
    rw [hSNormEq]
    calc
      ∫ x in Q, S x ∂volume ≤ Cenergy * ε * (1 + γ) * Real.exp
          (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / ε)) := hSIntegralBound
      _ ≤ Cenergy * (1 + γ) * Real.exp
          (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (2 * ε))) := by
        calc
          _ ≤ Cenergy * (1 + γ) * Real.exp
              (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / ε)) := by
                apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
                calc
                  Cenergy * ε * (1 + γ) ≤ Cenergy * 1 * (1 + γ) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hεle hCenergy) (by positivity)
                  _ = Cenergy * (1 + γ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hExpCompare' (by positivity)
  have hMomentRhsBound :
      CQ * ((eLpNorm G 2 (volume.restrict Q)).toReal +
        (eLpNorm S 1 (volume.restrict Q)).toReal) ≤
        CQ * (Real.sqrt Cenergy + (1 + γ) * Cenergy) *
          Real.exp (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (2 * ε))) := by
    calc
      _ ≤ CQ * (Real.sqrt Cenergy * Real.exp
          (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (2 * ε))) +
          Cenergy * (1 + γ) * Real.exp
            (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (2 * ε)))) :=
        mul_le_mul_of_nonneg_left (add_le_add hGnormBound hSNormBound) hCQ.le
      _ = _ := by ring
  have hMomentFinal := hMomentBound.trans hMomentRhsBound
  let meanψ : ℝ := (volume Q).toReal⁻¹ * ∫ x in Q, ψ x ∂volume
  have hQvolLt : volume Q < ⊤ :=
    (measure_mono subset_closure).trans_lt hQcompact.measure_lt_top
  letI eqPoissonLogOscillationFiniteCubeMeasure :
      IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hQvolLt.ne
  have hcenterInt : Integrable (fun x => ψ x - meanψ) (volume.restrict Q) := by
    have hψInt : Integrable ψ (volume.restrict Q) :=
      hψmemQ.integrable (by norm_num)
    exact hψInt.sub (integrable_const meanψ)
  have hcenterIntegral :
      (eLpNorm (fun x => ψ x - meanψ) 1 (volume.restrict Q)).toReal =
        ∫ x in Q, |ψ x - meanψ| ∂volume := by
    rw [poissonLogOscillation_eLpNormOneIntegral hcenterInt]
    simp [Real.norm_eq_abs]
  change ∫ x in Q, |ψ x - Real.log (Real.exp
      ((volume Q).toReal⁻¹ * ∫ x in Q, ψ x ∂volume))| ∂volume ≤
    CQ * (Real.sqrt Cenergy + (1 + γ) * Cenergy) *
      Real.exp (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (2 * ε)))
  rw [Real.log_exp]
  calc
    ∫ x in Q, |ψ x - (volume Q).toReal⁻¹ * ∫ x in Q, ψ x ∂volume| ∂volume =
        (eLpNorm (fun x => ψ x - (volume Q).toReal⁻¹ *
          ∫ x in Q, ψ x ∂volume) 1 (volume.restrict Q)).toReal := by
            symm
            exact hcenterIntegral
    _ ≤ CQ * (Real.sqrt Cenergy + (1 + γ) * Cenergy) *
        Real.exp (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (2 * ε))) := by
          exact hMomentFinal

end GKEK.Internal.Wells

end
