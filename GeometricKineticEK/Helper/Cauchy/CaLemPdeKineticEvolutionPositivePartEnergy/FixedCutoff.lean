/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCutoffApproximation
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyCutoff
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCutoffBounds
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticDivergenceFiniteWeight
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionPositivePartEnergy.GibbsLeVolume
import TauCeti.Analysis.Calculus.Rademacher

/-!
# Fixed-radius cutoff approximation for the positive-part energy proof
-/

@[expose] public noncomputable section

set_option linter.style.haveILetI false

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Cauchy

private theorem positivePartEnergySmoothedPotentialNonneg {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (ϑ : Pos d → ℝ) (hϑsmooth : ContDiff ℝ ∞ ϑ)
    (hϑcompact : HasCompactSupport ϑ) (hϑnonneg : ∀ q, 0 ≤ ϑ q) :
    ∀ j q, 0 ≤ smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩ q := by
  intro j q
  let a : ℝ := ((j + 1 : ℕ) : ℝ)
  have ha : 0 < a := by positivity
  let k : Pos d → ℝ := fun y => a ^ d * ϑ (a • y)
  have hkcompact : HasCompactSupport k := by
    have hscaled : HasCompactSupport (fun y : Pos d => ϑ (a • y)) :=
      hϑcompact.comp_smul ha.ne'
    change HasCompactSupport k
    have hmul := hscaled.smul_left (f := fun _ : Pos d => a ^ d)
    have heq : k = (fun _ : Pos d => a ^ d) * (fun y => ϑ (a • y)) := by
      funext y
      rfl
    rw [heq]
    exact hmul
  have hkcont : Continuous k := by
    dsimp [k]
    fun_prop
  have hUcont : Continuous U := hLip.continuous
  have hprodcont : Continuous (fun y : Pos d => U (q - y) * k y) := by
    exact (hUcont.comp (continuous_const.sub continuous_id)).mul hkcont
  have hprodint : Integrable (fun y : Pos d => U (q - y) * k y) volume :=
    hprodcont.integrable_of_hasCompactSupport hkcompact.mul_left
  have hconvint : Integrable
      (fun y : Pos d => U (q - y) * a ^ d * ϑ (a • y)) volume := by
    simpa [k, a, smoothedPotential, mul_assoc, smul_eq_mul] using hprodint
  have _hconvint := hconvint
  rw [smoothedPotential]
  apply integral_nonneg
  intro y
  exact mul_nonneg (mul_nonneg (hU0 (q - y)) (by positivity)) (hϑnonneg _)

private theorem positivePartEnergyAdjointSupport {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (ψ : Phase d → ℝ)
    (hψ : IsPhaseTest ψ) (K : Set (Phase d))
    (hψK : tsupport ψ ⊆ K) :
    Function.support (fun x => GKEK.adjOp U γ ε (fun z => ψ z.2) (0, x)) ⊆ K := by
  let P : Phase d → Pos d := fun x => GKEK.gradP (fun z => ψ z.2) (0, x)
  let Q : Phase d → Pos d := fun x => GKEK.gradQ (fun z => ψ z.2) (0, x)
  let D : Phase d → ℝ := fun x => GKEK.lapP (fun z => ψ z.2) (0, x)
  have hdata := kineticCauchyPhaseDifferentialData ψ hψ
  dsimp only at hdata
  rcases hdata with ⟨⟨_, hQraw⟩, ⟨_, hPraw⟩, ⟨_, hDraw⟩⟩
  have hQ : Function.support Q ⊆ tsupport ψ := by simpa only [Q] using hQraw
  have hP : Function.support P ⊆ tsupport ψ := by simpa only [P] using hPraw
  have hD : Function.support D ⊆ tsupport ψ := by simpa only [D] using hDraw
  intro x hx
  by_contra hxK
  have hxnot : x ∉ tsupport ψ := fun h => hxK (hψK h)
  have hQzero : Q x = 0 := by
    by_contra hne
    exact hxnot (hQ (Function.mem_support.mpr hne))
  have hPzero : P x = 0 := by
    by_contra hne
    exact hxnot (hP (Function.mem_support.mpr hne))
  have hDzero : D x = 0 := by
    by_contra hne
    exact hxnot (hD (Function.mem_support.mpr hne))
  have hzero : GKEK.adjOp U γ ε (fun z => ψ z.2) (0, x) = 0 := by
    change -inner ℝ x.p (Q x) +
      inner ℝ (gradient U x.q - γ • x.p) (P x) + γ * ε * D x = 0
    rw [hQzero, hPzero, hDzero]
    simp
  exact hx (by simpa only [Function.mem_support] using hzero)

private theorem positivePartEnergyAdjointMeasurable {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (ψ : Phase d → ℝ)
    (hψ : IsPhaseTest ψ) :
    Measurable (fun x => GKEK.adjOp U γ ε (fun z => ψ z.2) (0, x)) := by
  let P : Phase d → Pos d := fun x => GKEK.gradP (fun z => ψ z.2) (0, x)
  let Q : Phase d → Pos d := fun x => GKEK.gradQ (fun z => ψ z.2) (0, x)
  let D : Phase d → ℝ := fun x => GKEK.lapP (fun z => ψ z.2) (0, x)
  have hdata := kineticCauchyPhaseDifferentialData ψ hψ
  dsimp only at hdata
  rcases hdata with ⟨⟨hQraw, _⟩, ⟨hPraw, _⟩, ⟨hDraw, _⟩⟩
  have hQ : Continuous Q := by simpa only [Q] using hQraw
  have hP : Continuous P := by simpa only [P] using hPraw
  have hD : Continuous D := by simpa only [D] using hDraw
  have hq : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).1)
    exact continuous_fst.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  have hp : Continuous (Phase.p : Phase d → Pos d) := by
    change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).2)
    exact continuous_snd.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  have hgrad : Measurable (fun x : Phase d => gradient U x.q) :=
    (TauCeti.measurable_gradient U).comp hq.measurable
  let F : Phase d → Pos d := fun x => gradient U x.q - γ • x.p
  have hF : Measurable F := by
    dsimp [F]
    have hγp : Continuous (fun x : Phase d => γ • x.p) := by
      change Continuous ((fun _ : Phase d => γ) • (Phase.p : Phase d → Pos d))
      exact continuous_const.smul hp
    exact hgrad.sub hγp.measurable
  change Measurable (fun x => -inner ℝ x.p (Q x) +
    inner ℝ (F x) (P x) + γ * ε * D x)
  fun_prop

/-- The positive part energy step in the proof of Lemma (ca:lem:pde-kinetic-evolution): smooth
fixed-radius cutoffs have a common compact support, their adjoint values are Gibbs integrable, and
they converge to the common limiting operator value in Gibbs `L¹`. -/
theorem positivePartEnergyFixedCutoff {d : ℕ} (hd : 1 ≤ d)
    (U : Pos d → ℝ) (γ ε R : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hR : 1 ≤ R) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (χ₀ : ℝ → ℝ)
    (hχsmooth : ContDiff ℝ ∞ χ₀) (hχmono : Antitone χ₀)
    (hχrange : ∀ r, 0 ≤ r → 0 ≤ χ₀ r ∧ χ₀ r ≤ 1)
    (hχone : ∀ r, r ∈ Icc (0 : ℝ) 1 → χ₀ r = 1)
    (hχzero : ∀ r, 2 ≤ r → χ₀ r = 0) (ϑ : Pos d → ℝ)
    (hϑsmooth : ContDiff ℝ ∞ ϑ) (hϑcompact : HasCompactSupport ϑ)
    (hϑnonneg : ∀ q, 0 ≤ ϑ q) (hϑsymm : ∀ q, ϑ (-q) = ϑ q)
    (hϑmass : ∫ q, ϑ q ∂volume = 1) :
    let χ : ℕ → Phase d → ℝ := fun j =>
      hamiltonianCutoff χ₀ (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R
    let a : ℕ → Phase d → ℝ := fun j x =>
      adjOp U γ ε (fun z => χ j z.2) (0, x)
    let aR := hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R
    (∀ j, IsPhaseTest (χ j) ∧
      (∀ x, 0 ≤ χ j x ∧ χ j x ≤ 1) ∧ Integrable (a j) (gibbs U ε)) ∧
      UniformlyConverges χ (hamiltonianCutoff χ₀ U R) ∧
      Integrable aR (gibbs U ε) ∧
      Tendsto (fun j => ∫ x, |a j x - aR x| ∂gibbs U ε) atTop (𝓝 0) := by
  let χ : ℕ → Phase d → ℝ := fun j =>
    hamiltonianCutoff χ₀ (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R
  let a : ℕ → Phase d → ℝ := fun j x => adjOp U γ ε (fun z => χ j z.2) (0, x)
  let aR : Phase d → ℝ := hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R
  let μ : Measure (Phase d) := gibbs U ε
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hUjnonneg : ∀ j q, 0 ≤ smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩ q :=
    positivePartEnergySmoothedPotentialNonneg U hLip hU0 ϑ hϑsmooth hϑcompact hϑnonneg
  have hApprox := kineticCutoffApproximation hd U γ ε hγ hε hLip hU0 hConf χ₀
    hχsmooth hχmono hχrange hχone hχzero ϑ hϑsmooth hϑcompact
    hϑnonneg hϑsymm hϑmass R hRpos
  dsimp only at hApprox
  rcases hApprox with ⟨_, _, _, hApproxTests, _, hχuniform, _, _, _, _, _, _, _⟩
  have hTests : ∀ j, IsPhaseTest (χ j) := fun j => (hApproxTests j).2
  have hBounds := kineticCauchyCutoffOperatorBound hd U γ ε R hγ hε hRpos
    hLip hU0 hConf χ₀ hχsmooth hχmono hχrange hχone hχzero
    ϑ hϑsmooth hϑcompact hϑnonneg hϑsymm hϑmass
  rcases hBounds with ⟨K, hK, _, hCutSupport, C, hC, hOpBound⟩
  have hMass := kineticDivergenceFiniteWeight hd U ε hε hLip hU0 hConf
  have hμfinite : μ Set.univ < ⊤ := by
    simpa [μ, gibbsTotalMass] using hMass.1
  letI instCauchyPositivePartEnergyFixedCutoffFiniteGibbs : IsFiniteMeasure μ :=
    ⟨hμfinite⟩
  have hGibbsLeVolume : μ ≤ volume := by
    simpa [μ] using positivePartEnergyGibbsLeVolume U ε hε hLip hU0
  have hχrange' (j : ℕ) (x : Phase d) : 0 ≤ χ j x ∧ χ j x ≤ 1 := by
    have hham : 0 ≤ ham (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) x := by
      rw [ham]
      exact add_nonneg (hUjnonneg j x.q) (by positivity)
    have harg : 0 ≤ ham (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) x / R :=
      div_nonneg hham hRpos.le
    simpa [χ, hamiltonianCutoff] using
      hχrange (ham (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) x / R) harg
  have hAdjMeasurable (j : ℕ) : Measurable (a j) := by
    exact positivePartEnergyAdjointMeasurable U γ ε (χ j) (hTests j)
  have hAdjSupport (j : ℕ) : Function.support (a j) ⊆ K := by
    simpa [a] using positivePartEnergyAdjointSupport U γ ε (χ j) (hTests j) K
      (hCutSupport j)
  have hAdjBound (j : ℕ) (x : Phase d) : ‖a j x‖ ≤ C := by
    by_cases hx : x ∈ K
    · have hsum := hOpBound j x hx
      have hadj : |a j x| ≤ C := by
        have hgen : 0 ≤ |generator U γ ε (fun z => χ j z.2) (0, x)| := abs_nonneg _
        change |adjOp U γ ε (fun z => χ j z.2) (0, x)| ≤ C
        linarith
      simpa only [Real.norm_eq_abs] using hadj
    · have hzero : a j x = 0 := by
        by_contra hne
        exact hx (hAdjSupport j (Function.mem_support.mpr hne))
      simp [hzero, hC]
  have hAdjIntegrable (j : ℕ) : Integrable (a j) μ :=
    Integrable.of_bound (hAdjMeasurable j).aestronglyMeasurable C
      (ae_of_all μ (hAdjBound j))
  obtain ⟨C₀, hC₀, hCutBounds⟩ := kineticCutoffBounds hd γ ε hγ hε χ₀
    hχsmooth hχmono hχrange hχone hχzero
  obtain ⟨_, hRpoint, _, _⟩ := hCutBounds U hLip hU0 hConf R hR
  have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).1)
    exact continuous_fst.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  have hpcont : Continuous (Phase.p : Phase d → Pos d) := by
    change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).2)
    exact continuous_snd.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  have hhamcont : Continuous (ham U) := by
    have hUcont : Continuous U := hLip.continuous
    change Continuous (fun x : Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    exact (hUcont.comp hqcont).add ((continuous_norm.comp hpcont).pow 2 |>.div_const 2)
  have hχderiv : Continuous (deriv χ₀) :=
    hχsmooth.continuous_deriv (n := ∞) (by norm_num)
  have hχderiv' : ContDiff ℝ ∞ (deriv χ₀) :=
    (contDiff_infty_iff_deriv.mp hχsmooth).2
  have hχderivderiv : Continuous (deriv (deriv χ₀)) :=
    hχderiv'.continuous_deriv (n := ∞) (by norm_num)
  have haRcontinuous : Continuous aR := by
    have harg : Continuous (fun x : Phase d => ham U x / R) := hhamcont.div_const R
    have hχarg : Continuous (fun x : Phase d => deriv χ₀ (ham U x / R)) :=
      hχderiv.comp harg
    have hχderivderivarg : Continuous
        (fun x : Phase d => deriv (deriv χ₀) (ham U x / R)) := hχderivderiv.comp harg
    have hpsq : Continuous (fun x : Phase d => ‖x.p‖ ^ 2) :=
      (continuous_norm.comp hpcont).pow 2
    have hfirst : Continuous (fun x : Phase d =>
        γ * deriv χ₀ (ham U x / R) * ((d : ℝ) * ε - ‖x.p‖ ^ 2) / R) := by
      exact ((continuous_const.mul hχarg).mul (continuous_const.sub hpsq)).div_const R
    have hsecond : Continuous (fun x : Phase d =>
        γ * ε * deriv (deriv χ₀) (ham U x / R) * ‖x.p‖ ^ 2 / R ^ 2) := by
      exact ((continuous_const.mul hχderivderivarg).mul hpsq).div_const (R ^ 2)
    change Continuous (fun x : Phase d =>
      γ * deriv χ₀ (ham U x / R) * ((d : ℝ) * ε - ‖x.p‖ ^ 2) / R +
        γ * ε * deriv (deriv χ₀) (ham U x / R) * ‖x.p‖ ^ 2 / R ^ 2)
    exact hfirst.add hsecond
  have haRbound (x : Phase d) : ‖aR x‖ ≤ C₀ := by
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ {x | R ≤ ham U x ∧ ham U x ≤ 2 * R}
    · simpa [aR, Set.indicator_of_mem hx] using hRpoint x
    · have hxzero : |aR x| ≤ 0 := by
        simpa [aR, Set.indicator_of_notMem hx] using hRpoint x
      have habs : |aR x| = 0 := le_antisymm hxzero (abs_nonneg _)
      rw [habs]
      exact hC₀
  have haRintegrable : Integrable aR μ :=
    Integrable.of_bound haRcontinuous.measurable.aestronglyMeasurable C₀
      (ae_of_all μ haRbound)
  have hStrongL2 := kineticCauchyCutoffStrongL2 hd U γ ε R hγ hε hRpos
    hLip hU0 hConf χ₀ hχsmooth hχmono hχrange hχone hχzero
    ϑ hϑsmooth hϑcompact hϑnonneg hϑsymm hϑmass
  have hL2volume : Tendsto (fun j => eLpNorm (fun x => a j x - aR x) 2 volume)
      atTop (𝓝 0) := by
    apply tendsto_order.2
    constructor
    · intro b hb
      exact False.elim (not_lt_of_ge bot_le hb)
    · intro η hη
      obtain ⟨N, hN⟩ := hStrongL2 η hη
      filter_upwards [eventually_ge_atTop N] with j hj
      simpa [a, χ, aR] using (hN j hj).2
  have hL2gibbs : Tendsto (fun j => eLpNorm (fun x => a j x - aR x) 2 μ)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL2volume
      (Filter.Eventually.of_forall fun _ => bot_le)
    filter_upwards [] with j
    exact eLpNorm_mono_measure _ hGibbsLeVolume
  have hDiffMeasurable (j : ℕ) : AEStronglyMeasurable (fun x => a j x - aR x) μ := by
    exact ((hAdjMeasurable j).sub haRcontinuous.measurable).aestronglyMeasurable
  let c : ℝ≥0∞ := μ Set.univ ^ (1 / (2 : ℝ≥0∞).toReal)
  have hc : c ≠ ⊤ := by
    dsimp [c]
    exact ne_of_lt (ENNReal.rpow_lt_top_of_nonneg (by positivity) hμfinite.ne)
  have hL1bound (j : ℕ) :
      eLpNorm (fun x => a j x - aR x) 1 μ ≤
        eLpNorm (fun x => a j x - aR x) 2 μ * c := by
    have hcompare := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (f := fun x => a j x - aR x) (p := (1 : ℝ≥0∞)) (q := (2 : ℝ≥0∞))
      (by norm_num) (hDiffMeasurable j)
    calc
      eLpNorm (fun x => a j x - aR x) 1 μ ≤
          eLpNorm (fun x => a j x - aR x) 2 μ *
            μ Set.univ ^ (1 / (2 : ℝ≥0∞).toReal) := by
              norm_num [ENNReal.toReal_ofNat] at hcompare ⊢
              exact hcompare
      _ = eLpNorm (fun x => a j x - aR x) 2 μ * c := by simp only [c]
  have hscaled : Tendsto
      (fun j => eLpNorm (fun x => a j x - aR x) 2 μ * c) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ≥0∞ => x * c) 0 :=
      ENNReal.continuousAt_mul_const (a := c) (b := 0) (Or.inl hc)
    have h := hcont.tendsto.comp hL2gibbs
    simpa [Function.comp_def, c] using h
  have hL1gibbs : Tendsto (fun j => eLpNorm (fun x => a j x - aR x) 1 μ)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscaled
      (Filter.Eventually.of_forall fun _ => bot_le)
      (Filter.Eventually.of_forall hL1bound)
  have hDiffIntegrable (j : ℕ) : Integrable (fun x => a j x - aR x) μ :=
    (hAdjIntegrable j).sub haRintegrable
  have hRealL1 : Tendsto
      (fun j => (eLpNorm (fun x => a j x - aR x) 1 μ).toReal) atTop (𝓝 0) := by
    exact (ENNReal.continuousAt_toReal (by simp)).tendsto.comp hL1gibbs
  have hIntegralEq (j : ℕ) :
      (eLpNorm (fun x => a j x - aR x) 1 μ).toReal =
        ∫ x, |a j x - aR x| ∂μ := by
    rw [toReal_eLpNorm, lpNorm_one_eq_integral_norm (hDiffIntegrable j).aestronglyMeasurable]
    simp only [Real.norm_eq_abs]
  have hIntegralLimit : Tendsto (fun j => ∫ x, |a j x - aR x| ∂μ) atTop (𝓝 0) :=
    hRealL1.congr' (Filter.Eventually.of_forall hIntegralEq)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    refine ⟨hTests j, hχrange' j, ?_⟩
    simpa [a, μ] using hAdjIntegrable j
  · simpa [χ] using hχuniform
  · simpa [μ] using haRintegrable
  · simpa [μ] using hIntegralLimit

end GKEK.Internal.Cauchy

end
