/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.ShPropBranchesWeakComparison
public import GeometricKineticEK.Helper.Capacity.CaLemKineticContinuity
public import GeometricKineticEK.Helper.Capacity.CaTerminalEllipsoidLipschitz
public import GeometricKineticEK.Helper.Wells.EqPotentialSelectionCapacityIdentification
public import GeometricKineticEK.Helper.Cusp.ShEqTube
public import GeometricKineticEK.Helper.Cusp.ShEqLongLimit
public import GeometricKineticEK.Helper.Cusp.ShEqTransStart
public import GeometricKineticEK.Helper.Cusp.ShPropBranchesExitFlatness
public import GeometricKineticEK.Helper.Cusp.ShEqCurve
public import GeometricKineticEK.Helper.Cusp.ShEqWidth

/-! # Positive thermal branch: global selector properties and the entrance limit

Support for the positive limit step in the proof of Proposition (sh:prop:branches). -/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace GKEK.Internal.Cusp

/-- A terminal contains a ball around its centre (copied, with the same proof, from the private
`cuspWeakComparisonTerminalBall` of the weak comparison step in the proof of Proposition
(sh:prop:branches)). -/
private theorem cuspPosLimTerminalBall {d : ℕ} (U : Pos d → ℝ) (lam : ℝ)
    (q : Pos d) (A : Set (Phase d)) (hA : GKEK.IsTerminal U lam q A) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (Phase.mk q 0) r ⊆ A := by
  rcases hA.1 with ⟨θ, R, hθ, hR, hAeq⟩
  refine ⟨R / (2 + |θ|), div_pos hR (by positivity), ?_⟩
  intro x hx
  rw [hAeq, GKEK.tiltedEllipsoid]
  have hs : ‖x - Phase.mk q 0‖ < R / (2 + |θ|) := by
    simpa [dist_eq_norm] using Metric.mem_ball.mp hx
  have hq : ‖x.q - q‖ ≤ ‖x - Phase.mk q 0‖ := by
    have h := WithLp.norm_fst_le (Pos d) (x - Phase.mk q 0)
    simpa [GKEK.Phase.q, GKEK.Phase.mk] using h
  have hp : ‖x.p‖ ≤ ‖x - Phase.mk q 0‖ := by
    have h := WithLp.norm_snd_le (Pos d) (x - Phase.mk q 0)
    simpa [GKEK.Phase.p, GKEK.Phase.mk] using h
  have hsecond : ‖x.p + θ • (x.q - q)‖ ≤
      (1 + |θ|) * ‖x - Phase.mk q 0‖ := by
    calc
      ‖x.p + θ • (x.q - q)‖ ≤ ‖x.p‖ + ‖θ • (x.q - q)‖ := norm_add_le _ _
      _ = ‖x.p‖ + |θ| * ‖x.q - q‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖x - Phase.mk q 0‖ + |θ| * ‖x - Phase.mk q 0‖ :=
        add_le_add hp (mul_le_mul_of_nonneg_left hq (abs_nonneg θ))
      _ = (1 + |θ|) * ‖x - Phase.mk q 0‖ := by ring
  have hsquare : (2 + |θ|) ^ 2 * ‖x - Phase.mk q 0‖ ^ 2 < R ^ 2 := by
    have hden : 0 < 2 + |θ| := by positivity
    have hmul : ‖x - Phase.mk q 0‖ * (2 + |θ|) < R := (lt_div_iff₀ hden).mp hs
    have hmul' : (2 + |θ|) * ‖x - Phase.mk q 0‖ < R := by nlinarith [hmul]
    have hnonneg : 0 ≤ (2 + |θ|) * ‖x - Phase.mk q 0‖ := by positivity
    have hRnn : 0 ≤ R := le_of_lt hR
    have := (sq_lt_sq₀ hnonneg hRnn).2 hmul'
    simpa [mul_pow] using this
  have hcoeff : 1 + (1 + |θ|) ^ 2 ≤ (2 + |θ|) ^ 2 := by
    nlinarith [sq_nonneg |θ|, abs_nonneg θ]
  have hq2 : ‖x.q - q‖ ^ 2 ≤ ‖x - Phase.mk q 0‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hq
  have hsecond2 : ‖x.p + θ • (x.q - q)‖ ^ 2 ≤
      ((1 + |θ|) * ‖x - Phase.mk q 0‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hsecond
  change ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2 ≤ R ^ 2
  apply le_of_lt
  calc
    ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2 ≤
        ‖x - Phase.mk q 0‖ ^ 2 +
          ((1 + |θ|) * ‖x - Phase.mk q 0‖) ^ 2 := add_le_add hq2 hsecond2
    _ ≤ (2 + |θ|) ^ 2 * ‖x - Phase.mk q 0‖ ^ 2 := by
      nlinarith [sq_nonneg (‖x - Phase.mk q 0‖), hcoeff]
    _ < R ^ 2 := hsquare

/-- The positive limit step in the proof of Proposition (sh:prop:branches): at every positive
temperature the Wells selector is continuous with values in `[0,1]`. This is the first conjunct of
the target; it follows from `kineticContinuity` for the positive tilted terminals and the Wells
bridge `potentialSelectionCapacityIdentification` in the forward direction. -/
theorem cuspPosLimSelectorContinuousRange {d : ℕ} (hd : 1 ≤ d)
    (U : Pos d → ℝ) (qa qb : Pos d) (hstand : GKEK.Standing U qa qb)
    (lam γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (A B : Set (Phase d)) (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B) (hAB : Disjoint A B) :
    Continuous (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) ∧
      ∀ x, 0 ≤ GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x ∧
        GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x ≤ 1 := by
  classical
  obtain ⟨c, hc, C, hconf0⟩ := hstand.coercive
  let C₀ : ℝ := max C 0
  have hconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
    refine ⟨c, hc, C₀, le_max_right _ _, ?_⟩
    intro q
    have hC : C ≤ C₀ := le_max_left _ _
    dsimp [C₀]
    linarith [hconf0 q]
  have hqa_min : IsLocalMin U qa := by
    have hmem : qa ∈ {q | IsLocalMin U q} := by rw [hstand.minima]; simp
    exact hmem
  have hqb_min : IsLocalMin U qb := by
    have hmem : qb ∈ {q | IsLocalMin U q} := by rw [hstand.minima]; simp
    exact hmem
  have hminima : ∀ q, IsLocalMin U q → q = qa ∨ q = qb := by
    intro q hq
    have hmem : q ∈ ({qa, qb} : Set (Pos d)) := by
      rw [← hstand.minima]
      exact hq
    simpa using hmem
  have hconfWells : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
    refine ⟨c, C₀, hc, le_max_right _ _, ?_⟩
    intro q
    have hC : C ≤ C₀ := le_max_left _ _
    dsimp [C₀]
    linarith [hconf0 q]
  obtain ⟨hkCont, hCont, hpointCont, hstationaryCont,
      hrangeCont, hcontinuousCont, -, -⟩ :=
    GKEK.Internal.Capacity.kineticContinuity hd U hstand.lip hstand.nonneg hconf
      γ ε hγ hε qa qb lam A B hA hB hstand.ne hAB
  have hAcl : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure A := by
    obtain ⟨⟨θ, r, hθ, hr, hAeq⟩, -⟩ := hA
    rw [hAeq]
    exact GKEK.Internal.Capacity.tiltedEllipsoidDomainClosure hd qa θ r hθ hr
  have hBcl : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure B := by
    obtain ⟨⟨θ, r, hθ, hr, hBeq⟩, -⟩ := hB
    rw [hBeq]
    exact GKEK.Internal.Capacity.tiltedEllipsoidDomainClosure hd qb θ r hθ hr
  obtain ⟨rA, hrA, hAball⟩ := cuspPosLimTerminalBall U lam qa A hA
  obtain ⟨rB, hrB, hBball⟩ := cuspPosLimTerminalBall U lam qb B hB
  have hselectedCont := GKEK.Internal.Wells.potentialSelectionCapacityIdentification
    (by omega : 0 < d) U hstand.lip hstand.nonneg hconfWells qa qb hqa_min hqb_min
    hstand.ne hminima γ ε lam rA rB hγ hε hrA hrB ⟨A, hAcl⟩ ⟨B, hBcl⟩ hAB hAball hBball
    hA.2 hB.2 .forward hkCont hCont hstationaryCont hpointCont
  have hEq : GKEK.Internal.Wells.selectedForwardPotential U γ ε A B = hCont :=
    funext hselectedCont
  rw [hEq]
  exact ⟨hcontinuousCont, hrangeCont⟩

/-- The primitive `s ↦ ∫_s^δ j` of an interval-integrable function is continuous on `[0,δ]` (copied,
with the same proof, from `cuspReflPrimitiveContinuousOn` of the reflected limit step in the proof
of Proposition (sh:prop:branches)). -/
private theorem cuspPosLimPrimitiveContinuousOn {j : ℝ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hj : IntervalIntegrable j volume 0 δ) :
    ContinuousOn (fun s : ℝ => ∫ t in s..δ, j t) (Icc 0 δ) := by
  have h := intervalIntegral.continuousOn_primitive_interval' hj
    (show δ ∈ Set.uIcc 0 δ from Set.right_mem_uIcc)
  have h2 := h.neg
  rw [Set.uIcc_of_le hδ] at h2
  refine h2.congr (fun s _ => ?_)
  rw [intervalIntegral.integral_symm δ s]
  rfl

/-- The longitudinal barrier is continuous on the closed slab `0 ≤ q₁ ≤ δ`, including the entrance
`q₁ = 0` (copied, with the same proof, from `cuspLongitudinalBarrierContinuousOn` of the reflected
limit step in the proof of Proposition (sh:prop:branches)). -/
private theorem cuspPosLimLongitudinalContinuousOn {d : ℕ} {a₀ : ℝ} {f fctrl Dctrl : ℝ → ℝ}
    (control : CuspForceControls a₀ fctrl Dctrl) (hf : Continuous f) (hf₀ : ∀ s, 0 ≤ f s)
    {C ε θ K δ : ℝ} (hC : 0 < C) (hε : 0 < ε) (hθ : 0 < θ) (hK : 0 < K) (hδ : 0 < δ)
    (hδa : δ < control.a₁) {Ebar : ℝ → ℝ} (hE : ContinuousOn Ebar (Icc 0 δ)) :
    ContinuousOn (fun z : Chart (d - 1) × Chart (d - 1) =>
      cuspLongitudinalBarrier f control.F control.k C control.C_R control.b ε θ K δ Ebar
        (WithLp.ofLp z.1).1 (WithLp.ofLp z.2).1)
      {z | (WithLp.ofLp z.1).1 ∈ Icc 0 δ} := by
  have hq : Continuous (fun z : Chart (d - 1) × Chart (d - 1) => (WithLp.ofLp z.1).1) :=
    continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 ℝ _).comp continuous_fst)
  have hp : Continuous (fun z : Chart (d - 1) × Chart (d - 1) => (WithLp.ofLp z.2).1) :=
    continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 ℝ _).comp continuous_snd)
  obtain ⟨hjint, -⟩ := cuspLongitudinalCorrectionIntegrable control hC hε hθ hK hδ hδa
    hf.continuousOn (fun t _ => hf₀ t)
  have hprim := cuspPosLimPrimitiveContinuousOn hδ.le hjint
  unfold cuspLongitudinalBarrier
  refine ContinuousOn.add ?_ (hprim.comp hq.continuousOn (fun z hz => hz))
  have hnum : ContinuousOn (fun z : Chart (d - 1) × Chart (d - 1) =>
      ((WithLp.ofLp z.2).1 ^ 2 / 2 - f (WithLp.ofLp z.1).1 - Ebar (WithLp.ofLp z.1).1) ^ 2)
      {z | (WithLp.ofLp z.1).1 ∈ Icc 0 δ} := by
    refine ContinuousOn.pow ?_ 2
    exact (((hp.pow 2).div_const 2).continuousOn.sub (hf.comp hq).continuousOn).sub
      (hE.comp hq.continuousOn (fun z hz => hz))
  refine hnum.div ((continuousOn_const).mul ?_) ?_
  · exact ((continuousOn_const.add (hf.comp hq).continuousOn)).pow 2
  · intro z hz
    have : 0 < ε + f (WithLp.ofLp z.1).1 := add_pos_of_pos_of_nonneg hε (hf₀ _)
    exact mul_ne_zero (pow_ne_zero 2 hθ.ne') (pow_ne_zero 2 this.ne')

/-- The transverse barrier integrand is interval integrable on `[0,δ]` (copied, with the same proof,
from `cuspTransverseIntegrandIntegrable` of the reflected limit step in the proof of Proposition
(sh:prop:branches)). -/
private theorem cuspPosLimTransverseIntegrable {a₀ : ℝ} {f fctrl Dctrl : ℝ → ℝ}
    (control : CuspForceControls a₀ fctrl Dctrl) (hf : Continuous f) (hf₀ : ∀ s, 0 ≤ f s)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδa : δ < control.a₁) :
    IntervalIntegrable (fun t : ℝ => (ε + control.J t ^ 2) /
      (Real.sqrt (ε + f t) * (ε + control.k t))) volume 0 δ := by
  have hsubset : Icc 0 δ ⊆ Ico 0 control.a₁ := fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hδa⟩
  obtain ⟨MJ, hMJ⟩ := control.J_locally_bounded (Icc 0 δ) isCompact_Icc hsubset
  have hkcont : ContinuousOn control.k (Icc 0 δ) :=
    control.k_locally_lipschitz.continuousOn.mono hsubset
  have hk0 : ∀ t ∈ Icc 0 δ, 0 ≤ control.k t := by
    intro t ht
    have hzero : (0 : ℝ) ∈ Ico 0 control.a₁ := ⟨le_rfl, control.a₁_pos⟩
    have := control.k_monotone hzero (hsubset ht) ht.1
    simpa [control.k_zero] using this
  have hJmeas : Measurable (fun t : Icc 0 δ => control.J t) :=
    control.J_measurable.comp (measurable_inclusion hsubset)
  have hfmeas : Measurable (fun t : Icc 0 δ => f t) := (hf.comp continuous_subtype_val).measurable
  have hkmeas : Measurable (fun t : Icc 0 δ => control.k t) :=
    (continuousOn_iff_continuous_domRestrict.mp hkcont).measurable
  have hmeas : Measurable (fun t : Icc 0 δ => (ε + control.J t ^ 2) /
      (Real.sqrt (ε + f t) * (ε + control.k t))) :=
    (measurable_const.add (hJmeas.pow_const 2)).div
      ((Real.continuous_sqrt.measurable.comp (measurable_const.add hfmeas)).mul
        (measurable_const.add hkmeas))
  have hbound : ∀ t ∈ Icc 0 δ, ‖(ε + control.J t ^ 2) /
      (Real.sqrt (ε + f t) * (ε + control.k t))‖ ≤ (ε + MJ ^ 2) / (Real.sqrt ε * ε) := by
    intro t ht
    have hJ0 : 0 ≤ control.J t := control.J_nonneg t (hsubset ht)
    have hJ : control.J t ≤ MJ := hMJ t ht
    have hden : Real.sqrt ε * ε ≤ Real.sqrt (ε + f t) * (ε + control.k t) :=
      mul_le_mul (Real.sqrt_le_sqrt (by linarith [hf₀ t])) (by linarith [hk0 t ht]) hε.le
        (Real.sqrt_nonneg _)
    have hdenpos : 0 < Real.sqrt ε * ε := mul_pos (Real.sqrt_pos.2 hε) hε
    have hnum : ε + control.J t ^ 2 ≤ ε + MJ ^ 2 := by
      have := pow_le_pow_left₀ hJ0 hJ 2
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity)
      (mul_nonneg (Real.sqrt_nonneg _) (by linarith [hk0 t ht])))]
    calc (ε + control.J t ^ 2) / (Real.sqrt (ε + f t) * (ε + control.k t))
        ≤ (ε + control.J t ^ 2) / (Real.sqrt ε * ε) :=
          div_le_div_of_nonneg_left (by positivity) hdenpos hden
      _ ≤ (ε + MJ ^ 2) / (Real.sqrt ε * ε) := div_le_div_of_nonneg_right hnum hdenpos.le
  have hasm : AEStronglyMeasurable (fun t : ℝ => (ε + control.J t ^ 2) /
      (Real.sqrt (ε + f t) * (ε + control.k t))) (volume.restrict (Icc 0 δ)) :=
    (aemeasurable_restrict_of_measurable_subtype measurableSet_Icc hmeas).aestronglyMeasurable
  have hint : IntegrableOn (fun t : ℝ => (ε + control.J t ^ 2) /
      (Real.sqrt (ε + f t) * (ε + control.k t))) (Icc 0 δ) volume :=
    IntegrableOn.of_bound measure_Icc_lt_top hasm _
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht => hbound t ht)
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hδ.le).2 hint

/-- The transverse barrier is continuous on the closed slab `0 ≤ q₁ ≤ δ` (copied, with the same
proof, from `cuspTransverseBarrierContinuousOn` of the reflected limit step in the proof of
Proposition (sh:prop:branches)). -/
private theorem cuspPosLimTransverseContinuousOn {d : ℕ} {a₀ : ℝ} {f fctrl Dctrl : ℝ → ℝ}
    (control : CuspForceControls a₀ fctrl Dctrl) (hf : Continuous f) (hf₀ : ∀ s, 0 ≤ f s)
    {W : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hW : Continuous W) {C ε K δ : ℝ}
    (hε : 0 < ε) (hK : 0 < K) (hδ : 0 < δ) (hδa : δ < control.a₁) :
    ContinuousOn (fun z : Chart (d - 1) × Chart (d - 1) =>
      cuspTransverseBarrier W f control.k control.J ε K δ C
        (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).2)
      {z | (WithLp.ofLp z.1).1 ∈ Icc 0 δ} := by
  have hsubset : Icc 0 δ ⊆ Ico 0 control.a₁ := fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hδa⟩
  have hkcont : ContinuousOn control.k (Icc 0 δ) :=
    control.k_locally_lipschitz.continuousOn.mono hsubset
  have hk0 : ∀ t ∈ Icc 0 δ, 0 ≤ control.k t := by
    intro t ht
    have hzero : (0 : ℝ) ∈ Ico 0 control.a₁ := ⟨le_rfl, control.a₁_pos⟩
    have := control.k_monotone hzero (hsubset ht) ht.1
    simpa [control.k_zero] using this
  have hq : Continuous (fun z : Chart (d - 1) × Chart (d - 1) => (WithLp.ofLp z.1).1) :=
    continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 ℝ _).comp continuous_fst)
  have hy : Continuous (fun z : Chart (d - 1) × Chart (d - 1) => (WithLp.ofLp z.1).2) :=
    continuous_snd.comp ((WithLp.prod_continuous_ofLp 2 ℝ _).comp continuous_fst)
  have hv : Continuous (fun z : Chart (d - 1) × Chart (d - 1) => (WithLp.ofLp z.2).2) :=
    continuous_snd.comp ((WithLp.prod_continuous_ofLp 2 ℝ _).comp continuous_snd)
  have hint := cuspPosLimTransverseIntegrable control hf hf₀ hε hδ hδa
  have hprim := cuspPosLimPrimitiveContinuousOn hδ.le hint
  unfold cuspTransverseBarrier cuspTransverseEnergy
  refine ContinuousOn.add ?_ (continuousOn_const.mul (hprim.comp hq.continuousOn (fun z hz => hz)))
  refine ContinuousOn.div ?_ (continuousOn_const.mul ?_) ?_
  · exact ((hW.comp hy).add (((continuous_norm.comp hv).pow 2).div_const 2)).continuousOn
  · exact continuousOn_const.add (hkcont.comp hq.continuousOn (fun z hz => hz))
  · intro z hz
    have := hk0 _ hz
    exact mul_ne_zero hK.ne' (add_pos_of_pos_of_nonneg hε this).ne'

/-- Limit extraction for the positive limit step in the proof of Proposition (sh:prop:branches): the
order of limits `ε ↓ 0`, then `δ ↓ 0` at fixed `K`, then `K → ∞`. This is the proof of
`cuspBranchLimitExtraction` of the reflected limit step in the proof of Proposition
(sh:prop:branches), copied with the single change that the comparison hypothesis is only required
for `1 < K` (the weak comparison of the positive branch is stated for `K > 1`); the constant `K` is
chosen at least `2`. -/
private theorem cuspPosLimExtraction {a₁ T Cperp : ℝ} (hCperp : 0 < Cperp) (s : ℝ → ℝ)
    (hs : ∀ ε, 0 < ε → 0 ≤ s ε) (Bpar : ℝ → ℝ → ℝ → ℝ)
    (hBpar : ∀ K, 1 ≤ K → CuspOrderedLimitZero a₁ (Bpar K))
    (I : ℝ → ℝ → ℝ) (hI : CuspOrderedLimitZero a₁ I)
    (hcomp : ∀ K, 1 < K → T < K → ∃ δK, 0 < δK ∧ δK ≤ a₁ ∧ ∀ δ ∈ Ioo 0 δK, ∃ εδ, 0 < εδ ∧
      ∃ M : ℝ → ℝ, Tendsto M (nhdsWithin 0 (Ioo 0 εδ)) (nhds 0) ∧
        ∀ ε ∈ Ioo 0 εδ, s ε ≤ max 0 (M ε + Bpar K ε δ + (T / K + Cperp / K * I ε δ))) :
    Tendsto s (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hup : ∀ η : ℝ, 0 < η → ∃ ε₁, 0 < ε₁ ∧ ∀ ε ∈ Ioo 0 ε₁, s ε < η := by
    intro η hη
    let K : ℝ := max (max 2 (T + 1)) (4 * (|T| + 1) / η)
    have hK2 : 2 ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
    have hK1 : 1 < K := by linarith
    have hKT : T < K := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) (le_max_left _ _))
    have hKpos : 0 < K := by linarith
    have hKbig : 4 * (|T| + 1) / η ≤ K := le_max_right _ _
    have hTK : T / K < η / 4 := by
      rw [div_lt_iff₀ hKpos]
      have h1 : 4 * (|T| + 1) ≤ K * η := by
        have := (div_le_iff₀ hη).1 hKbig
        linarith
      nlinarith [le_abs_self T, abs_nonneg T]
    obtain ⟨δK, hδK, hδKa, hδKε⟩ := hcomp K hK1 hKT
    obtain ⟨δB, hδBpos, hδBa, hδB⟩ := hBpar K hK1.le (η / 4) (by positivity)
    obtain ⟨δI, hδIpos, hδIa, hδI⟩ := hI (η * K / (4 * Cperp)) (by positivity)
    let δ : ℝ := min (min δB δI) δK / 2
    have hδpos : 0 < δ := by
      have : 0 < min (min δB δI) δK := lt_min (lt_min hδBpos hδIpos) hδK
      positivity
    have hδlt : δ < min (min δB δI) δK := by
      have : 0 < min (min δB δI) δK := lt_min (lt_min hδBpos hδIpos) hδK
      change min (min δB δI) δK / 2 < _
      linarith
    have hδB' : δ ∈ Ioo 0 δB :=
      ⟨hδpos, lt_of_lt_of_le hδlt (le_trans (min_le_left _ _) (min_le_left _ _))⟩
    have hδI' : δ ∈ Ioo 0 δI :=
      ⟨hδpos, lt_of_lt_of_le hδlt (le_trans (min_le_left _ _) (min_le_right _ _))⟩
    have hδK' : δ ∈ Ioo 0 δK := ⟨hδpos, lt_of_lt_of_le hδlt (min_le_right _ _)⟩
    obtain ⟨εB, hεBpos, hεB⟩ := hδB δ hδB'
    obtain ⟨εI, hεIpos, hεI⟩ := hδI δ hδI'
    obtain ⟨εδ, hεδpos, M, hMlim, hεδ⟩ := hδKε δ hδK'
    have hMev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioo 0 εδ), M ε < η / 4 :=
      hMlim.eventually (Iio_mem_nhds (by positivity))
    obtain ⟨u, hu, hu0, husub⟩ := mem_nhdsWithin.1 hMev
    obtain ⟨εM, hεMpos, hball⟩ := Metric.isOpen_iff.mp hu 0 hu0
    refine ⟨min (min εB εI) (min εδ εM), lt_min (lt_min hεBpos hεIpos) (lt_min hεδpos hεMpos), ?_⟩
    intro ε hε
    have hε0 : 0 < ε := hε.1
    have hεB' : ε ∈ Ioo 0 εB :=
      ⟨hε0, lt_of_lt_of_le hε.2 (le_trans (min_le_left _ _) (min_le_left _ _))⟩
    have hεI' : ε ∈ Ioo 0 εI :=
      ⟨hε0, lt_of_lt_of_le hε.2 (le_trans (min_le_left _ _) (min_le_right _ _))⟩
    have hεδ' : ε ∈ Ioo 0 εδ :=
      ⟨hε0, lt_of_lt_of_le hε.2 (le_trans (min_le_right _ _) (min_le_left _ _))⟩
    have hεM : ε ∈ Metric.ball (0 : ℝ) εM := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε0]
      exact lt_of_lt_of_le hε.2 (le_trans (min_le_right _ _) (min_le_right _ _))
    have hM : M ε < η / 4 := husub ⟨hball hεM, hε0, hεδ'.2⟩
    have hBp := hεB ε hεB'
    have hIp := hεI ε hεI'
    have hIterm : Cperp / K * I ε δ < η / 4 := by
      have h1 : I ε δ < η * K / (4 * Cperp) := hIp
      have h2 : Cperp / K * I ε δ < Cperp / K * (η * K / (4 * Cperp)) :=
        mul_lt_mul_of_pos_left h1 (by positivity)
      have h3 : Cperp / K * (η * K / (4 * Cperp)) = η / 4 := by field_simp
      linarith
    have := hεδ ε hεδ'
    have hη0 : (0 : ℝ) < η := hη
    exact lt_of_le_of_lt this (max_lt hη0 (by linarith))
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact lt_of_lt_of_le ha (hs ε hε)
  · obtain ⟨ε₁, hε₁, h⟩ := hup a ha
    filter_upwards [Ioo_mem_nhdsGT hε₁] with ε hε
    exact h ε hε

/-- A pointwise inequality on a set passes to its closure when both sides are continuous
within the set at the closure point. -/
private theorem cuspPosLimClosureLe {X : Type*} [TopologicalSpace X] {S tube : Set X}
    {g F : X → ℝ} (hg : ContinuousOn g S) (hF : ContinuousOn F S) (htube : tube ⊆ S)
    (hle : ∀ z ∈ tube, g z ≤ F z) {z₀ : X} (hz₀ : z₀ ∈ closure tube) (hzS : z₀ ∈ S) :
    g z₀ ≤ F z₀ :=
  ContinuousWithinAt.closure_le hz₀ ((hg z₀ hzS).mono htube) ((hF z₀ hzS).mono htube) hle

/-- The chart point map is continuous. -/
private theorem cuspPosLimChartPhaseContinuous {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) :
    Continuous (fun z : Chart (d - 1) × Chart (d - 1) =>
      cuspChartPhase Ψ (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2
        (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2) := by
  obtain ⟨e, he, -, -⟩ := cuspWeakComparisonChartEquiv Ψ
  have : (fun z : Chart (d - 1) × Chart (d - 1) =>
      cuspChartPhase Ψ (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2
        (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2) = e := funext fun z => (he z).symm
  rw [this]
  exact e.continuous

private theorem cuspPosLimBranch {d : ℕ} (hd1 : 1 ≤ d)
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1)
    (U : Pos d → ℝ) (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (hstand : GKEK.Standing U qa qb)
    (hsharp : Filter.Tendsto (fun t : ℝ => geo.unstable t / t ^ 2) (nhdsWithin 0 (Ioi 0)) atTop)
    (force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable geo.transverse
      (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y))
    (lam : ℝ) (hlam : lam < geo.height) (hlevel : GKEK.IsLevel U qa qb lam)
    (A B : Set (Phase d)) (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B) (hAB : Disjoint A B) (γ : ℝ) (hγ : 0 < γ)
    (P T : ℝ) (hP : 0 < P) (hT : 0 ≤ T) :
    Tendsto (fun ε => cuspPositiveBranchSup geo.chart
      (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B)
      {y | geo.transverse y < geo.saddleRadius}
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy ε P T)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  obtain ⟨δ₀, c₀, C₀, ε₀, c₂, thetaStar, Ebar, Cparallel, Cperp, hCpar, hCperp, hδ₀, hc₀, hC₀,
    hε₀, hc₂, hthetaStar, h2theta, hall⟩ :=
    cuspTubeWeakComparison hd U qa qb geo hstand hsharp force lam hlam hlevel A B hA hB hAB γ P
      hγ hP
  have hε₀half : ε₀ / 2 ∈ Ioo 0 ε₀ := ⟨by positivity, by linarith⟩
  obtain ⟨-, -, -, hwidth, hcal, hBpar, hI, hK⟩ := hall (ε₀ / 2) hε₀half
  refine cuspPosLimExtraction (a₁ := force.positive.controls.a₁) (T := T) hCperp _ ?_ _ hBpar _ hI
    ?_
  · intro ε hε
    apply Real.sSup_nonneg
    rintro _ ⟨z, -, rfl⟩
    exact (cuspPosLimSelectorContinuousRange hd1 U qa qb hstand lam γ ε hγ hε A B hA hB hAB).2 _
      |>.1
  · intro K hK1 hTK
    obtain ⟨δK, hδK, hδKle, hδ⟩ := hK K hK1
    refine ⟨δK, hδK, hδKle.trans (min_le_right _ _), fun δ hδmem => ?_⟩
    obtain ⟨εδ, Kδ, levelδ, hεδ, hεδf, hKδc, hKδne, hKδd, hKδprops, hlev1, hlev2, hlev3, hlev4,
      hrest⟩ := hδ δ hδmem
    obtain ⟨-, hmain, hMlim⟩ := hrest
    refine ⟨min ε₀ εδ, lt_min hε₀ hεδ,
      fun ε => sSup ((GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) '' Kδ), hMlim, ?_⟩
    intro ε hε
    obtain ⟨hθ, hmain'⟩ := hmain ε hε
    obtain ⟨hexitK, hEbarδ, hentr, hmain''⟩ := hmain'
    obtain ⟨hcont, hrange, -, -, hcpt, hKlt, hrest2⟩ := hmain''
    obtain ⟨-, -, -, -, -, -, -, -, -, -, htube⟩ := hrest2
    have hε0 : 0 < ε := hε.1
    have hKpos : 0 < K := by linarith
    have hδpos : 0 < δ := hδmem.1
    have hδa : δ < force.positive.controls.a₁ :=
      lt_of_lt_of_le hδmem.2 (hδKle.trans (min_le_right _ _))
    have hδδ₀ : δ ≤ δ₀ := (hδmem.2.le.trans (hδKle.trans (min_le_left _ _)))
    have hεε₀ : ε ∈ Ioo 0 ε₀ := ⟨hε0, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
    have hfδ : 0 < geo.unstable δ := lt_of_lt_of_le hεδ hεδf
    have hfcont : Continuous geo.unstable :=
      continuousOn_univ.mp (geo.unstable_convex.continuousOn isOpen_univ)
    have hD : 0 < cuspProfileAction geo.unstable δ :=
      cuspProfileActionPosOfValue hδpos hfcont.continuousOn hfδ
    have hθpos : 0 < thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ := by
      positivity
    have hEcont : ContinuousOn (Ebar ε) (Icc 0 δ) := fun t ht =>
      ((hall ε hεε₀).2.1 t ⟨ht.1, ht.2.trans hδδ₀⟩).continuousAt.continuousWithinAt
    have hWcont : Continuous
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential := by
      have hG : Continuous geo.transverse :=
        continuousOn_univ.mp (geo.transverse_convex.continuousOn isOpen_univ)
      have hcoord : Continuous (fun y : EuclideanSpace ℝ (Fin (d - 1)) =>
          geo.chart.symm (WithLp.toLp 2 ((0 : ℝ), y))) :=
        geo.chart.symm.continuous.comp
          ((WithLp.prod_continuous_toLp 2 ℝ _).comp (continuous_const.prodMk continuous_id))
      have hU : Continuous U := hstand.lip.continuous
      change Continuous (fun y : EuclideanSpace ℝ (Fin (d - 1)) => geo.transverse y +
        (U (geo.chart.symm (WithLp.toLp 2 ((0 : ℝ), y))) -
          (geo.height - geo.unstable 0 + geo.transverse y)))
      exact hG.add ((hU.comp hcoord).sub (continuous_const.add hG))
    have hBparC := cuspPosLimLongitudinalContinuousOn (d := d) force.positive.controls hfcont
      geo.unstable_nonneg (C := Cparallel) (ε := ε)
      (θ := thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) (K := K)
      hCpar hε0 hθpos hKpos hδpos hδa hEcont
    have hBperpC := cuspPosLimTransverseContinuousOn (d := d) force.positive.controls hfcont
      geo.unstable_nonneg hWcont (C := Cperp) (ε := ε) (K := K) hε0 hKpos hδpos hδa
    have hk0 : force.positive.controls.k 0 = 0 := force.positive.controls.k_zero
    apply Real.sSup_le _ (le_max_left _ _)
    rintro _ ⟨⟨y, v⟩, ⟨hy, hQ⟩, rfl⟩
    obtain ⟨z, hzcl, hz1, hz2, hz3, hz4⟩ := hentr T hT hTK y v hy hQ
    have hpt : cuspChartPhase geo.chart 0 y (Real.sqrt ε * P) v =
        cuspChartPhase geo.chart (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2
          (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2 := by
      rw [hz1, hz2, hz3, hz4]
    have hzS : z ∈ {z : Chart (d - 1) × Chart (d - 1) | (WithLp.ofLp z.1).1 ∈ Icc 0 δ} := by
      change (WithLp.ofLp z.1).1 ∈ Icc 0 δ
      rw [hz3]
      exact ⟨le_rfl, hδpos.le⟩
    have htubeS : cuspTube (cuspTransverseWell geo.transverse geo.saddleRadius)
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy geo.unstable
        force.positive.controls.k (Ebar ε) ε
        (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) K δ ⊆
        {z : Chart (d - 1) × Chart (d - 1) | (WithLp.ofLp z.1).1 ∈ Icc 0 δ} := by
      intro w hw
      exact ⟨hw.1.le, hw.2.1.le⟩
    have hgC : ContinuousOn (fun w : Chart (d - 1) × Chart (d - 1) =>
        GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
          (cuspChartPhase geo.chart (WithLp.ofLp w.1).1 (WithLp.ofLp w.1).2
            (WithLp.ofLp w.2).1 (WithLp.ofLp w.2).2))
        {z : Chart (d - 1) × Chart (d - 1) | (WithLp.ofLp z.1).1 ∈ Icc 0 δ} :=
      (hcont.comp (cuspPosLimChartPhaseContinuous geo.chart)).continuousOn
    have hbound := cuspPosLimClosureLe hgC
      ((continuousOn_const.add hBparC).add hBperpC) htubeS htube hzcl hzS
    have hperp : cuspTransverseBarrier
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential
        geo.unstable force.positive.controls.k force.positive.controls.J ε K δ Cperp
        (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).2 ≤
        T / K + Cperp / K * ∫ t in Ioc 0 δ, (ε + force.positive.controls.J t ^ 2) /
          (Real.sqrt (ε + geo.unstable t) * (ε + force.positive.controls.k t)) := by
      unfold cuspTransverseBarrier
      rw [hz3, hz1, hz2, hk0, intervalIntegral.integral_of_le hδpos.le]
      have hQ' : cuspTransverseEnergy
          (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential y v ≤
          T * ε := hQ
      have hden : 0 < K * (ε + 0) := by positivity
      have h1 : cuspTransverseEnergy
          (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential y v /
          (K * (ε + 0)) ≤ T / K := by
        rw [div_le_iff₀ hden]
        have : T / K * (K * (ε + 0)) = T * ε := by field_simp; ring
        rw [this]
        exact hQ'
      linarith
    have hlong : cuspLongitudinalBarrier geo.unstable force.positive.controls.F
        force.positive.controls.k Cparallel force.positive.controls.C_R force.positive.controls.b
        ε (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) K δ (Ebar ε)
        (WithLp.ofLp z.1).1 (WithLp.ofLp z.2).1 =
        cuspLongitudinalBarrier geo.unstable force.positive.controls.F
          force.positive.controls.k Cparallel force.positive.controls.C_R
          force.positive.controls.b ε
          (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) K δ (Ebar ε) 0
          (Real.sqrt ε * P) := by
      rw [hz3, hz4]
    change GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
      (cuspChartPhase geo.chart 0 y (Real.sqrt ε * P) v) ≤ _
    rw [hpt]
    refine hbound.trans (le_max_of_le_right ?_)
    change sSup ((GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) '' Kδ) +
      cuspLongitudinalBarrier geo.unstable force.positive.controls.F
        force.positive.controls.k Cparallel force.positive.controls.C_R force.positive.controls.b
        ε (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) K δ (Ebar ε)
        (WithLp.ofLp z.1).1 (WithLp.ofLp z.2).1 +
      cuspTransverseBarrier
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential
        geo.unstable force.positive.controls.k force.positive.controls.J ε K δ Cperp
        (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).2 ≤ _
    rw [hlong]
    linarith

/-- The positive limit step in the proof of Proposition (sh:prop:branches). At every positive
temperature the Wells selector `h_ε` is continuous with values in `[0,1]`, and for every `P > 0` and
`0 ≤ T < ∞` the supremum of `h_ε(0, q', √ε P, p')` over `(q', p') ∈ Y × ℝ^{d-1}` with `Q ≤ T ε`
tends to zero as `ε ↓ 0`. The first conjunct is `kineticContinuity` transported to the Wells
selector by `potentialSelectionCapacityIdentification`. For the limit, the tube bound of
`cuspTubeWeakComparison` (`h_ε ≤ M_ε + B_∥ + B_⊥` on the tube) is extended to the entrance `q₁ = 0`
by continuity; its entrance values are controlled by equation (sh:eq:long-limit) and the finite
entrance estimate of equation (sh:eq:trans-start) (both packaged in the weak-comparison output), the
exit supremum `M_ε → 0` is exit flatness (also packaged there), and the limits are taken in the
order `ε ↓ 0`, then `δ ↓ 0` at fixed `K > max {1, T}`, then `K → ∞`. -/
theorem cuspPositiveBranchLimit {d : ℕ} (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1)
    (U : Pos d → ℝ) (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (hsharp : CuspSharpProfile geo.unstable) (hstand : GKEK.Standing U qa qb) (lam : ℝ)
    (hlam : lam < geo.height) (A B : Set (Phase d)) (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B) (hlevel : GKEK.IsLevel U qa qb lam)
    (hAB : Disjoint A B) (γ : ℝ) (hγ : 0 < γ)
    (force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable geo.transverse
      (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y)) :
    (∀ ε, 0 < ε → Continuous (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) ∧
      (∀ x, 0 ≤ GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x ∧
        GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x ≤ 1)) ∧
    ∀ P T, 0 < P → 0 ≤ T →
      Filter.Tendsto (fun ε => cuspPositiveBranchSup geo.chart
        (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B)
        {y | geo.transverse y < geo.saddleRadius}
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy ε P T)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hd1 : 1 ≤ d := by
    by_contra h
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos (by omega)
    subst d
    exact hstand.ne (Subsingleton.elim _ _)
  have hsharp' : Filter.Tendsto (fun t : ℝ => geo.unstable t / t ^ 2) (nhdsWithin 0 (Ioi 0))
      atTop := hsharp.mono_left (nhdsWithin_mono 0 fun t ht => ne_of_gt ht)
  refine ⟨fun ε hε => ?_, fun P T hP hT => ?_⟩
  · exact cuspPosLimSelectorContinuousRange hd1 U qa qb hstand lam γ ε hγ hε A B hA hB hAB
  · exact cuspPosLimBranch hd1 hd U qa qb geo hstand hsharp' force lam hlam hlevel A B hA hB hAB
      γ hγ P T hP hT

end GKEK.Internal.Cusp

end
