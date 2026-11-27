/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.Defs
public import GeometricKineticEK.Helper.Assembly.EncTerminalDisjointness
public import GeometricKineticEK.Helper.Assembly.EqEkPenaltyTruncatedPoisson
public import GeometricKineticEK.Helper.Capacity.CaLemKineticSoftTerminalBoundariesNull
public import GeometricKineticEK.Helper.Capacity.CaTerminalEllipsoidLipschitz
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticDivergenceFiniteWeight
public import GeometricKineticEK.Helper.Wells.ItemCauchyDuality
public import GeometricKineticEK.Helper.Wells.ItemCauchyPenalty
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.IsPenalizedSolution

/-! # Stationary duality for the finite-penalty occupation potential

The stationary duality step in the proof of Proposition (prop:ek-penalty-finite-time): the
stationary pairing of the truncated Poisson equation for `u_{k,T}` with the finite-penalty adjoint
equation for `h*_{k,ε}`, followed by cancellation of the penalty terms on `B`. -/

@[expose] public section

open GKEK Set MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

namespace GKEK.Internal.Assembly

/-! ### Pure measure-theoretic algebra -/

/-- A bounded measurable real function is integrable for a finite measure. -/
private theorem integrable_of_bounded {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs] using hC x)

/-- The cancellation step: the stationary pairing, rewritten with the closed terminals instead of
the interior ones, gives the displayed identity after cancelling the common penalty term on `B` (the
stationary duality step in the proof of Proposition (prop:ek-penalty-finite-time)). -/
private theorem duality_algebra {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (A B iA iB : Set α) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hdisj : Disjoint iA iB)
    (hAi : A.indicator (fun _ => (1 : ℝ)) =ᵐ[μ] iA.indicator (fun _ => 1))
    (hBi : B.indicator (fun _ => (1 : ℝ)) =ᵐ[μ] iB.indicator (fun _ => 1))
    (k T C : ℝ) (hk : 0 < k) (h u wT : α → ℝ)
    (hh : Measurable h) (hh0 : ∀ x, 0 ≤ h x) (hh1 : ∀ x, h x ≤ 1)
    (hu : Measurable u) (hu0 : ∀ x, 0 ≤ u x) (huT : ∀ x, u x ≤ T)
    (hwm : Measurable wT) (hwC : ∀ x, |wT x| ≤ C)
    (hdual : ∫ x, (Bᶜ.indicator (fun _ => (1 : ℝ)) x - wT x -
        B.indicator (fun _ => k * u x) x) * h x ∂μ =
      ∫ x, u x * (k * A.indicator (fun _ => (1 : ℝ)) x -
        (k * (iA ∪ iB).indicator (fun _ => (1 : ℝ)) x) * h x) ∂μ) :
    ∫ x, h x * (Bᶜ.indicator (fun _ => (1 : ℝ)) x - wT x) ∂μ =
      ∫ x, u x ∂(μ.withDensity fun x =>
        ENNReal.ofReal (k * A.indicator (fun _ => (1 : ℝ)) x * (1 - h x))) := by
  have hind : ∀ (S : Set α), MeasurableSet S →
      Measurable (S.indicator (fun _ => (1 : ℝ))) := fun S hS =>
    measurable_const.indicator hS
  have hind1 : ∀ (S : Set α) (x : α), |S.indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by
    intro S x
    by_cases hx : x ∈ S <;> simp [hx]
  have hBc : MeasurableSet Bᶜ := hB.compl
  -- the three integrands
  set G : α → ℝ := fun x => B.indicator (fun _ => k * u x) x * h x with hG
  set F1 : α → ℝ := fun x => h x * (Bᶜ.indicator (fun _ => (1 : ℝ)) x - wT x) with hF1
  set P : α → ℝ := fun x => k * A.indicator (fun _ => (1 : ℝ)) x * (1 - h x) * u x with hP
  have hGm : Measurable G := by
    have : Measurable fun x => B.indicator (fun _ => k * u x) x :=
      (hu.const_mul k).indicator hB
    exact this.mul hh
  have hGint : Integrable G μ := by
    refine integrable_of_bounded hGm (k * |T|) fun x => ?_
    simp only [hG, abs_mul]
    have h1 : |B.indicator (fun _ => k * u x) x| ≤ k * |T| := by
      by_cases hx : x ∈ B
      · simp only [hx, Set.indicator_of_mem, abs_mul, abs_of_pos hk, abs_of_nonneg (hu0 x)]
        exact mul_le_mul_of_nonneg_left ((huT x).trans (le_abs_self T)) hk.le
      · simp only [hx, Set.indicator_of_notMem, abs_zero, not_false_eq_true]
        positivity
    have h2 : |h x| ≤ 1 := by rw [abs_of_nonneg (hh0 x)]; exact hh1 x
    calc |B.indicator (fun _ => k * u x) x| * |h x| ≤ (k * |T|) * 1 :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = k * |T| := by ring
  have hF1m : Measurable F1 :=
    hh.mul ((hind Bᶜ hBc).sub hwm)
  have hF1int : Integrable F1 μ := by
    refine integrable_of_bounded hF1m (1 + C) fun x => ?_
    simp only [hF1, abs_mul]
    have h2 : |h x| ≤ 1 := by rw [abs_of_nonneg (hh0 x)]; exact hh1 x
    have h3 : |Bᶜ.indicator (fun _ => (1 : ℝ)) x - wT x| ≤ 1 + C :=
      (abs_sub _ _).trans (add_le_add (hind1 _ x) (hwC x))
    calc |h x| * |Bᶜ.indicator (fun _ => (1 : ℝ)) x - wT x| ≤ 1 * (1 + C) :=
          mul_le_mul h2 h3 (abs_nonneg _) zero_le_one
      _ = 1 + C := one_mul _
  have hPm : Measurable P :=
    (((hind A hA).const_mul k).mul (measurable_const.sub hh)).mul hu
  have hPint : Integrable P μ := by
    refine integrable_of_bounded hPm (k * |T|) fun x => ?_
    simp only [hP, abs_mul]
    have h1 : |k| = k := abs_of_pos hk
    have h2 : |1 - h x| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (hh1 x))]; linarith [hh0 x]
    have h3 : |u x| ≤ |T| := by
      rw [abs_of_nonneg (hu0 x)]; exact (huT x).trans (le_abs_self T)
    calc |k| * |A.indicator (fun _ => (1 : ℝ)) x| * |1 - h x| * |u x|
        ≤ k * 1 * 1 * |T| := by
          rw [h1]
          gcongr
          · exact hind1 A x
        _ = k * |T| := by ring
  -- the left side of the duality
  have hL : ∫ x, (Bᶜ.indicator (fun _ => (1 : ℝ)) x - wT x -
        B.indicator (fun _ => k * u x) x) * h x ∂μ = ∫ x, F1 x ∂μ - ∫ x, G x ∂μ := by
    rw [← integral_sub hF1int hGint]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hF1, hG]
    ring
  -- the right side of the duality
  have hR : ∫ x, u x * (k * A.indicator (fun _ => (1 : ℝ)) x -
        (k * (iA ∪ iB).indicator (fun _ => (1 : ℝ)) x) * h x) ∂μ =
      ∫ x, P x ∂μ - ∫ x, G x ∂μ := by
    rw [← integral_sub hPint hGint]
    refine integral_congr_ae ?_
    filter_upwards [hAi, hBi] with x hxA hxB
    have hU : (iA ∪ iB).indicator (fun _ => (1 : ℝ)) x =
        iA.indicator (fun _ => (1 : ℝ)) x + iB.indicator (fun _ => (1 : ℝ)) x := by
      rw [Set.indicator_union_of_disjoint hdisj]
    have hBk : B.indicator (fun _ => k * u x) x = k * u x * B.indicator (fun _ => (1 : ℝ)) x := by
      by_cases hx : x ∈ B <;> simp [hx]
    simp only [hP, hG, hU, hBk, ← hxA, ← hxB]
    ring
  -- the withDensity integral
  have hdens : ∫ x, u x ∂(μ.withDensity fun x =>
        ENNReal.ofReal (k * A.indicator (fun _ => (1 : ℝ)) x * (1 - h x))) = ∫ x, P x ∂μ := by
    have hf : Measurable fun x => ENNReal.ofReal
        (k * A.indicator (fun _ => (1 : ℝ)) x * (1 - h x)) :=
      ENNReal.measurable_ofReal.comp (((hind A hA).const_mul k).mul (measurable_const.sub hh))
    rw [integral_withDensity_eq_integral_toReal_smul hf
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hnn : 0 ≤ k * A.indicator (fun _ => (1 : ℝ)) x * (1 - h x) := by
      have : 0 ≤ A.indicator (fun _ => (1 : ℝ)) x := by
        by_cases hx : x ∈ A <;> simp [hx]
      have := sub_nonneg.mpr (hh1 x)
      positivity
    simp only [hP, smul_eq_mul, ENNReal.toReal_ofReal hnn]
  rw [hdens]
  rw [hL, hR] at hdual
  linarith

/-! ### Hypotheses of the stationary duality -/

/-- Finite Gibbs mass under the standing assumptions (the finite weight step in the proof of
equation (ca:eq:kinetic-divergence)). -/
private theorem standing_finiteMeasure {d : ℕ} (U : Pos d → ℝ) (qa qb : Pos d)
    (hU : Standing U qa qb) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    IsFiniteMeasure (gibbs U ε) := by
  obtain ⟨c, hc, C, hC⟩ := hU.coercive
  have hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U :=
    ⟨c, max C 0, hc, le_max_right _ _, fun q =>
      (sub_le_sub_left (le_max_left C 0) _).trans (hC q)⟩
  exact ⟨(GKEK.Internal.Cauchy.kineticDivergenceFiniteWeight hd U ε hε hU.lip hU.nonneg
    hConf).1⟩

/-- A terminal contains a ball centred at its centre `(q, 0)`. -/
private theorem terminal_ball {d : ℕ} {U : Pos d → ℝ} {lam : ℝ} {q : Pos d}
    {A : Set (Phase d)} (hA : IsTerminal U lam q A) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (Phase.mk q 0) r ⊆ A := by
  obtain ⟨θ, r, hθ, hr, rfl⟩ := hA.1
  have hq : Continuous (Phase.q : Phase d → Pos d) :=
    continuous_fst.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
  have hp : Continuous (Phase.p : Phase d → Pos d) :=
    continuous_snd.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
  have hq' : Continuous (fun x : Phase d => x.q - q) := hq.sub continuous_const
  have hp' : Continuous (fun x : Phase d => x.p + θ • (x.q - q)) :=
    hp.add ((continuous_const : Continuous fun _ : Phase d => θ).smul hq')
  have henergy : Continuous (fun x : Phase d =>
      ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2) :=
    ((continuous_norm.comp hq').pow 2).add ((continuous_norm.comp hp').pow 2)
  have hopen : IsOpen {x : Phase d |
      ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2 < r ^ 2} :=
    isOpen_lt henergy continuous_const
  have hmem : Phase.mk q 0 ∈ {x : Phase d |
      ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2 < r ^ 2} := by
    change ‖(Phase.mk q 0).q - q‖ ^ 2 + ‖(Phase.mk q 0).p + θ • ((Phase.mk q 0).q - q)‖ ^ 2 <
      r ^ 2
    simp only [Phase.mk, Phase.q, Phase.p, sub_self, norm_zero, smul_zero,
      add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hopen _ hmem
  refine ⟨ρ, hρ, fun x hx => ?_⟩
  have hlt := hball hx
  change ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2 < r ^ 2 at hlt
  change ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2 ≤ r ^ 2
  exact hlt.le

/-- A bounded measurable real function is essentially bounded on the whole space. -/
private theorem essBounded_of_bounded {d : ℕ} {f : Phase d → ℝ} (hf : Measurable f) (C : ℝ)
    (hC : ∀ x, |f x| ≤ C) : GKEK.EssentiallyBoundedOn volume Set.univ f :=
  memLp_top_of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs] using hC x)

/-- The occupation potential of a measurable solution is measurable. -/
private theorem killedTimeIntegral_measurable {d : ℕ} (w : ℝ → Phase d → ℝ)
    (hw : Measurable (Function.uncurry w)) (T : ℝ) (hT : 0 ≤ T) :
    Measurable (killedTimeIntegral w T) := by
  have h : killedTimeIntegral w T = fun x => ∫ t in Ioc (0 : ℝ) T, w t x := by
    funext x
    exact intervalIntegral.integral_of_le hT
  rw [h]
  exact (hw.stronglyMeasurable.integral_prod_left (μ := volume.restrict (Ioc (0 : ℝ) T))).measurable

/-- The stationary duality step in the proof of Proposition (prop:ek-penalty-finite-time). For the
fixed-noise penalized solution `w_{k,ε}`, the stationary duality pairing of the truncated Poisson
equation `-ℒ_ε u_{k,T} + k 1_B u_{k,T} = 1_{Bᶜ} - w_{k,ε}(T)` with the finite-penalty adjoint
equation `-ℒ_ε^* h*_{k,ε} = k 1_A (1 - h*_{k,ε}) - k 1_B h*_{k,ε}` gives, after keeping the common
penalty term on `B`, the displayed identity with the literal penalty measure `η_{A,k,ε}`.

Proof: the bounded range and the adjoint equation come from item (item:cauchy-penalty) (with
terminals closed bounded Lipschitz domains by the Lipschitz-domain property of terminal ellipsoids,
disjoint by the disjointness of terminals admissible at a common level); the forward equation and
range of `u_{k,T}` from equation (eq:ek-penalty-truncated-poisson); both are paired by item
(item:cauchy-duality). The interior indicators in the adjoint source are replaced by the closed
terminals Gibbs-a.e. by the terminal boundaries null step in the proof of Lemma
(ca:lem:kinetic-soft), the penalty measure is unfolded through the Gibbs `withDensity` formula, and
the finite `B` terms cancel. -/
theorem penaltyFiniteTimeStationaryDuality {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (lam : ℝ)
    (hlevel : GKEK.IsLevel U qa qb lam) (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B) (k T : ℝ)
    (hk : 0 < k) (hT : 0 < T) (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : GKEK.IsPenalizedSolution U γ ε B k (w ε k)) :
    let hStar := GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k A B
    let u := GKEK.Internal.Assembly.killedTimeIntegral (w ε k) T
    ∫ x, hStar x * ((Bᶜ).indicator (fun _ => 1) x - w ε k T x) ∂GKEK.gibbs U ε -
        k * ∫ x in B, hStar x * u x ∂GKEK.gibbs U ε =
      ∫ x, u x ∂GKEK.Internal.Assembly.killedPenaltyMeasure U ε k A hStar -
        k * ∫ x in B, hStar x * u x ∂GKEK.gibbs U ε := by
  intro hStar u
  have hd : 1 ≤ d := Nat.pos_of_ne_zero (by
    intro hd
    subst d
    exact hU.ne (Subsingleton.elim qa qb))
  obtain ⟨c, hc, C₀, hC₀⟩ := hU.coercive
  have hConf : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q :=
    ⟨c, max C₀ 0, hc, le_max_right _ 0,
      fun q => (sub_le_sub_left (le_max_left C₀ 0) _).trans (hC₀ q)⟩
  have : IsFiniteMeasure (gibbs U ε) := standing_finiteMeasure U qa qb hU hd ε hε
  -- terminals: closedness, disjointness, Lipschitz-domain closures, centred balls
  obtain ⟨-, hBclosed, -, hAprops⟩ := terminalDisjointness U qa qb hU lam hlevel B hB
  obtain ⟨hAclosed, hABdisj, -⟩ := hAprops A hA
  have hAdom : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure A := by
    obtain ⟨θ, r, hθ, hr, hAeq⟩ := hA.1
    rw [hAeq]
    exact GKEK.Internal.Capacity.tiltedEllipsoidDomainClosure hd qa θ r hθ hr
  have hBdom : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure B := by
    obtain ⟨θ, r, hθ, hr, hBeq⟩ := hB.1
    rw [hBeq]
    exact GKEK.Internal.Capacity.tiltedEllipsoidDomainClosure hd qb θ r hθ hr
  obtain ⟨ra, hra, hAball⟩ := terminal_ball hA
  obtain ⟨rb, hrb, hBball⟩ := terminal_ball hB
  have hqa_min : IsLocalMin U qa := by
    have : qa ∈ {q | IsLocalMin U q} := by rw [hU.minima]; simp
    exact this
  have hqb_min : IsLocalMin U qb := by
    have : qb ∈ {q | IsLocalMin U q} := by rw [hU.minima]; simp
    exact this
  have hminima : ∀ q, IsLocalMin U q → q = qa ∨ q = qb := fun q hq => by
    have : q ∈ {q | IsLocalMin U q} := hq
    rw [hU.minima] at this
    simpa using this
  -- the finite-penalty adjoint potential
  obtain ⟨hPenRange, -, hPenGrad, -, -⟩ :=
    GKEK.Internal.Wells.cauchy_penalty_selected_equilibria (Nat.pos_of_ne_zero (by omega)) U
      hU.lip hU.nonneg hConf qa qb hqa_min hqb_min hU.ne hminima γ ε lam ra rb hγ hε hra hrb
      ⟨A, hAdom⟩ ⟨B, hBdom⟩ hABdisj hAball hBball hA.2 hB.2
  obtain ⟨hStarCont, hStarRange⟩ := hPenRange ⟨k, hk⟩
  obtain ⟨Gs, hGs, hGsL2, hGsEq⟩ := hPenGrad ⟨k, hk⟩
  -- the truncated Poisson equation for `u`
  obtain ⟨hurange, hugrad, hugradL2, huEq⟩ :=
    penaltyTruncatedPoisson U qa qb hU γ hγ lam hlevel B hB ε hε w k hk T hT hw
  -- the closed terminals replace the interior ones Gibbs-almost everywhere
  have hConf₂ : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q :=
    ⟨c, hc, max C₀ 0, le_max_right _ 0,
      fun q => (sub_le_sub_left (le_max_left C₀ 0) _).trans (hC₀ q)⟩
  obtain ⟨-, -, -, -, -, -, hAnull, hBnull⟩ :=
    GKEK.Internal.Capacity.kineticSoftTerminalBoundariesNull hd U hU.lip hU.nonneg hConf₂ γ ε
      hγ hε A B hAdom hBdom
  -- measurability and bounds
  have hAm : MeasurableSet A := hAclosed.measurableSet
  have hBm : MeasurableSet B := hBclosed.measurableSet
  have hiAB : Disjoint (interior A) (interior B) :=
    hABdisj.mono interior_subset interior_subset
  have hStarm : Measurable hStar := hStarCont.measurable
  obtain ⟨Cw, hCw⟩ := hw.bdd
  have hwC : ∀ x, |w ε k T x| ≤ Cw := fun x => hCw T hT.le x
  have hwm : Measurable (w ε k T) := hw.meas.of_uncurry_left
  have hum : Measurable u := killedTimeIntegral_measurable (w ε k) hw.meas T hT.le
  have hu0 : ∀ x, 0 ≤ u x := fun x => (hurange x).1
  have huT : ∀ x, u x ≤ T := fun x => (hurange x).2
  have hh0 : ∀ x, 0 ≤ hStar x := fun x => (hStarRange x).1
  have hh1 : ∀ x, hStar x ≤ 1 := fun x => (hStarRange x).2
  have hind : ∀ S : Set (Phase d), MeasurableSet S →
      Measurable (S.indicator (fun _ => (1 : ℝ))) := fun S hS => measurable_const.indicator hS
  have hind1 : ∀ (S : Set (Phase d)) (x : Phase d), |S.indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by
    intro S x
    by_cases hx : x ∈ S <;> simp [hx]
  have hu_b : GKEK.EssentiallyBoundedOn volume Set.univ u :=
    essBounded_of_bounded hum T fun x => by
      rw [abs_of_nonneg (hu0 x)]; exact huT x
  have hw_b : GKEK.EssentiallyBoundedOn volume Set.univ hStar :=
    essBounded_of_bounded hStarm 1 fun x => by
      rw [abs_of_nonneg (hh0 x)]; exact hh1 x
  have hr_b : GKEK.EssentiallyBoundedOn volume Set.univ (fun x =>
      Bᶜ.indicator (fun _ => (1 : ℝ)) x - w ε k T x -
        B.indicator (fun _ => k * u x) x) := by
    refine essBounded_of_bounded (((hind Bᶜ hBm.compl).sub hwm).sub
      ((hum.const_mul k).indicator hBm)) (1 + Cw + k * |T|) fun x => ?_
    have h1 : |B.indicator (fun _ => k * u x) x| ≤ k * |T| := by
      by_cases hx : x ∈ B
      · simp only [hx, Set.indicator_of_mem, abs_mul, abs_of_pos hk, abs_of_nonneg (hu0 x)]
        exact mul_le_mul_of_nonneg_left ((huT x).trans (le_abs_self T)) hk.le
      · simp only [hx, Set.indicator_of_notMem, abs_zero, not_false_eq_true]
        positivity
    calc _ ≤ |Bᶜ.indicator (fun _ => (1 : ℝ)) x - w ε k T x| +
            |B.indicator (fun _ => k * u x) x| := abs_sub _ _
      _ ≤ (1 + Cw) + k * |T| :=
          add_le_add ((abs_sub _ _).trans (add_le_add (hind1 _ x) (hwC x))) h1
  have hrstar_b : GKEK.EssentiallyBoundedOn volume Set.univ (fun x =>
      k * A.indicator (fun _ => (1 : ℝ)) x -
        (k * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x) * hStar x) := by
    have hint : MeasurableSet (interior A ∪ interior B) :=
      isOpen_interior.measurableSet.union isOpen_interior.measurableSet
    refine essBounded_of_bounded (((hind A hAm).const_mul k).sub
      (((hind _ hint).const_mul k).mul hStarm)) (2 * k) fun x => ?_
    have h1 : |k * A.indicator (fun _ => (1 : ℝ)) x| ≤ k := by
      rw [abs_mul, abs_of_pos hk]
      exact mul_le_of_le_one_right hk.le (hind1 A x)
    have h2 : |(k * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x) * hStar x| ≤ k := by
      rw [abs_mul, abs_mul, abs_of_pos hk, abs_of_nonneg (hh0 x)]
      have := hind1 (interior A ∪ interior B) x
      have h3 := hh1 x
      have h4 := abs_nonneg ((interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x)
      calc k * |(interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x| * hStar x
          ≤ k * 1 * 1 := by
            have := hh0 x
            gcongr
        _ = k := by ring
    calc _ ≤ |k * A.indicator (fun _ => (1 : ℝ)) x| +
            |(k * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x) * hStar x| :=
          abs_sub _ _
      _ ≤ 2 * k := by linarith
  -- stationary duality of the two weak equations
  have hdual := GKEK.Internal.Wells.stationary_cauchy_duality hd U hU.lip hU.nonneg hConf₂ γ ε
    hγ hε u hStar _ _ hu_b hw_b hr_b hrstar_b ⟨_, hugrad, hugradL2⟩ ⟨Gs, hGs, hGsL2⟩ huEq hGsEq
  have halg := duality_algebra (gibbs U ε) A B (interior A) (interior B) hAm hBm hiAB hAnull
    hBnull k T Cw hk hStar u (w ε k T) hStarm hh0 hh1 hum hu0 huT hwm hwC hdual
  have hpen : ∫ x, u x ∂killedPenaltyMeasure U ε k A hStar =
      ∫ x, hStar x * (Bᶜ.indicator (fun _ => (1 : ℝ)) x - w ε k T x) ∂gibbs U ε := halg.symm
  rw [hpen]

end GKEK.Internal.Assembly
