/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.Defs
public import GeometricKineticEK.Helper.Assembly.EncTerminalDisjointness
public import GeometricKineticEK.Helper.Assembly.EqEkSources
public import GeometricKineticEK.Helper.Assembly.PropEkPenaltyFiniteTime
public import GeometricKineticEK.Helper.Assembly.PropEkPenaltyLimitTimeIntegralConvergence
public import GeometricKineticEK.Helper.Assembly.PropEkPenaltyLimitFixedTimeStrongConvergence
public import GeometricKineticEK.Helper.Capacity.CaTerminalEllipsoidLipschitz
public import GeometricKineticEK.Helper.Capacity.CaLemKineticSoft
public import GeometricKineticEK.Helper.Capacity.CaLemKineticWeakCapacity
public import GeometricKineticEK.Helper.Wells.EqPotentialSelectionCapacityIdentification
public import GeometricKineticEK.Helper.Wells.ItemCauchyPenalty
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.TietzeExtension

/-! # Selected finite-time duality through the penalty limit -/

@[expose] public section

open GKEK Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Assembly

private theorem selectedFiniteTimeCompactDomainClosure {d : ℕ} {A : Set (GKEK.Phase d)}
    (hA : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure A) : IsCompact A := by
  obtain ⟨Ω, hΩ, rfl⟩ := hA
  exact hΩ.1.isCompact_closure

private theorem selectedFiniteTimeBallInTiltedEllipsoid {d : ℕ}
    (q : GKEK.Pos d) (θ r : ℝ) (hr : 0 < r) :
    ∃ ρ > 0, Metric.ball (GKEK.Phase.mk q 0) ρ ⊆ GKEK.tiltedEllipsoid q θ r := by
  let x₀ : GKEK.Phase d := GKEK.Phase.mk q 0
  let F : GKEK.Phase d → ℝ := fun x =>
    ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2
  have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => (WithLp.ofLp x).1)
    exact continuous_fst.comp
      (WithLp.prod_continuous_ofLp (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d))
  have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => (WithLp.ofLp x).2)
    exact continuous_snd.comp
      (WithLp.prod_continuous_ofLp (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d))
  have hdelta : Continuous (fun x : GKEK.Phase d => x.q - q) := hq.sub continuous_const
  have htilt : Continuous (fun x : GKEK.Phase d => x.p + θ • (x.q - q)) :=
    hp.add (hdelta.const_smul θ)
  have hF : Continuous F := by
    dsimp [F]
    exact ((continuous_norm.comp hdelta).pow 2).add ((continuous_norm.comp htilt).pow 2)
  have hopen : IsOpen {x | F x < r ^ 2} := isOpen_lt hF continuous_const
  have hx₀ : x₀ ∈ {x | F x < r ^ 2} := by
    change F x₀ < r ^ 2
    simpa [F, x₀, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using
      (sq_pos_of_pos hr)
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hopen x₀ hx₀
  refine ⟨ρ, hρ, ?_⟩
  intro x hx
  rw [GKEK.tiltedEllipsoid]
  have hFx : F x < r ^ 2 := hball hx
  exact hFx.le

private theorem selectedFiniteTimeIcc_eq_killedTimeIntegral
    {d : ℕ} (g : ℝ → GKEK.Phase d → ℝ) {T : ℝ} (hT : 0 < T) :
    (fun x => ∫ t in Set.Icc (0 : ℝ) T, g t x) =
      GKEK.Internal.Assembly.killedTimeIntegral g T := by
  funext x
  rw [GKEK.Internal.Assembly.killedTimeIntegral, intervalIntegral.integral_of_le hT.le,
    integral_Icc_eq_integral_Ioc]

private theorem selectedFiniteTimeRateIntegralMeasurable {d : ℕ}
    {U : GKEK.Pos d → ℝ} {γ ε k : ℝ} {B : Set (GKEK.Phase d)}
    {g : ℝ → GKEK.Phase d → ℝ}
    (hg : GKEK.IsPenalizedSolution U γ ε B k g) {T : ℝ} (hT : 0 < T) :
    Measurable (GKEK.Internal.Assembly.killedTimeIntegral g T) := by
  have hEq : GKEK.Internal.Assembly.killedTimeIntegral g T =
      fun x => ∫ t in Ioc (0 : ℝ) T, g t x := by
    funext x
    exact intervalIntegral.integral_of_le hT.le
  rw [hEq]
  have hmeas : StronglyMeasurable
      (Function.uncurry fun (x : GKEK.Phase d) (t : ℝ) => g t x) :=
    (hg.meas.comp measurable_swap).stronglyMeasurable
  exact (hmeas.integral_prod_right (ν := volume.restrict (Ioc (0 : ℝ) T))).measurable

private theorem selectedFiniteTimeIntegralL2Bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (f : α → ℝ)
    (hf : MemLp f (2 : ℝ≥0∞) μ) :
    |∫ x, f x ∂μ| ≤
      (∫ x, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (μ.real Set.univ) ^ (1 / 2 : ℝ) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hf' : MemLp f (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hf
  have hHolder :
      ∫ x, ‖f x‖ * (1 : ℝ) ∂μ ≤
        (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
          (∫ x, (1 : ℝ) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    apply integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    · exact ae_of_all _ fun _ => norm_nonneg _
    · exact ae_of_all _ fun _ => zero_le_one
    · exact hf'.norm
    · exact memLp_const (1 : ℝ)
  have hnorm :
      (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) =
        (∫ x, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
    congr 2
    funext x
    simp [Real.norm_eq_abs, sq_abs]
  have hone : ∫ x, (1 : ℝ) ^ (2 : ℝ) ∂μ = μ.real Set.univ := by
    simp
  calc
    |∫ x, f x ∂μ| = ‖∫ x, f x ∂μ‖ := by rw [Real.norm_eq_abs]
    _ = ‖∫ x, f x * 1 ∂μ‖ := by simp only [mul_one]
    _ ≤ ∫ x, ‖f x * 1‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ x, ‖f x‖ * (1 : ℝ) ∂μ := by congr 1; funext x; simp
    _ ≤ _ := hHolder
    _ = _ := by rw [hnorm, hone]

private theorem selectedFiniteTimeL1TendstoOfSquare {ι α : Type*}
    [MeasurableSpace α] {l : Filter ι} {μ : Measure α} [IsFiniteMeasure μ]
    (f : ι → α → ℝ) (hmem : ∀ i, MemLp (f i) (2 : ℝ≥0∞) μ)
    (hsq : Tendsto (fun i => ∫ x, (f i x) ^ 2 ∂μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, |f i x| ∂μ) l (𝓝 0) := by
  have hroot : Tendsto (fun i => (∫ x, (f i x) ^ 2 ∂μ) ^ (1 / 2 : ℝ)) l (𝓝 0) := by
    have hpow := (Real.continuousAt_rpow_const (0 : ℝ) (1 / 2 : ℝ)
      (Or.inr (by norm_num : 0 ≤ (1 / 2 : ℝ)))).tendsto.comp hsq
    change Tendsto (fun i => (∫ x, (f i x) ^ 2 ∂μ) ^ (1 / 2 : ℝ)) l
      (𝓝 ((0 : ℝ) ^ (1 / 2 : ℝ))) at hpow
    simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using hpow
  let R : ι → ℝ := fun i =>
    (∫ x, (f i x) ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (μ.real Set.univ) ^ (1 / 2 : ℝ)
  have hR : Tendsto R l (𝓝 0) := by
    simpa [R] using hroot.mul_const ((μ.real Set.univ) ^ (1 / 2 : ℝ))
  have hnonneg (i : ι) : 0 ≤ ∫ x, |f i x| ∂μ :=
    integral_nonneg fun _ => abs_nonneg _
  have hbound (i : ι) : (∫ x, |f i x| ∂μ) ≤ R i := by
    have h := selectedFiniteTimeIntegralL2Bound (μ := μ) (f := fun x => |f i x|)
      (hmem i).abs
    have hnorm : ∫ x, (|f i x|) ^ 2 ∂μ = ∫ x, (f i x) ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp [sq_abs]
    rw [abs_of_nonneg (hnonneg i)] at h
    simpa [R, hnorm] using h
  exact squeeze_zero hnonneg hbound hR

private theorem selectedFiniteTimeHardPotentialMemLp {d : ℕ}
    (μ : Measure (GKEK.Phase d)) [IsFiniteMeasure μ]
    (hk : {r : ℝ // 0 < r} → {f : C(GKEK.Phase d, ℝ) //
      ∀ x, 0 ≤ f x ∧ f x ≤ 1}) (hStar : GKEK.Phase d → ℝ)
    (hpoint : ∀ x, Tendsto (fun k => (hk k).1 x) atTop (𝓝 (hStar x)))
    (hRange : ∀ x, 0 ≤ hStar x ∧ hStar x ≤ 1) :
    MemLp hStar (2 : ℝ≥0∞) μ := by
  let seq : ℕ → {r : ℝ // 0 < r} := fun n => ⟨(n : ℝ) + 1, by positivity⟩
  have hseq : Tendsto seq atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b => ⟨⌈b.1⌉₊, fun n hn => ?_⟩
    change b.1 ≤ (n : ℝ) + 1
    have hceil : b.1 ≤ (⌈b.1⌉₊ : ℝ) := Nat.le_ceil _
    have hn' : (⌈b.1⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hmeas : Measurable hStar :=
    measurable_of_tendsto_metrizable (fun n => (hk (seq n)).1.continuous.measurable)
      (tendsto_pi_nhds.mpr fun x => (hpoint x).comp hseq)
  exact MemLp.of_bound hmeas.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hRange x).1]
      exact (hRange x).2)

private theorem selectedFiniteTimeWithDensityCompl {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : Set α) (hS : MeasurableSet S)
    (f : α → ℝ≥0∞) (hf : ∀ x, x ∉ S → f x = 0) :
    μ.withDensity f Sᶜ = 0 := by
  rw [withDensity_apply _ hS.compl]
  calc
    ∫⁻ x in Sᶜ, f x ∂μ = ∫⁻ _ in Sᶜ, 0 ∂μ :=
      setLIntegral_congr_fun hS.compl (fun x hx => hf x hx)
    _ = 0 := lintegral_zero

set_option maxHeartbeats 400000 in
-- The nested weak-capacity package and its dependent output exceed the default heartbeat cap.
private theorem selectedFiniteTimeCapacityPackage {d : ℕ}
    (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (A B : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) :
    ∃ (hk hkStar : {r : ℝ // 0 < r} →
        {f : C(GKEK.Phase d, ℝ) // ∀ x, 0 ≤ f x ∧ f x ≤ 1})
      (hStar : GKEK.Phase d → ℝ),
      (∀ k, GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε (hkStar k).1
        (fun x => k.1 * A.1.indicator (fun _ => (1 : ℝ)) x -
          k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x *
            (hkStar k).1 x)) ∧
      (∀ x, Tendsto (fun k => (hkStar k).1 x) atTop (𝓝 (hStar x))) ∧
      Tendsto (fun k => ∫ x, ((hkStar k).1 x - hStar x) ^ 2 ∂GKEK.gibbs U ε)
        atTop (𝓝 0) ∧
      (∀ x, 0 ≤ hStar x ∧ hStar x ≤ 1) ∧
      ∃ ηAc ηBc : Measure (GKEK.Phase d),
        IsFiniteMeasure ηAc ∧ IsFiniteMeasure ηBc ∧
        ηAc (frontier A.1)ᶜ = 0 ∧ ηBc (frontier B.1)ᶜ = 0 ∧
        (∀ f : GKEK.Phase d → ℝ, Continuous f → Tendsto
          (fun k => ∫ x, f x ∂(GKEK.Internal.Capacity.kineticSoftMeasures
            hd U hUlip hU0 hUconf γ hγ ε hε A B hAB k (hk k) (hkStar k)).2.2.1)
          atTop (𝓝 (∫ x, f x ∂ηAc))) ∧
        (∀ φ, GKEK.IsPhaseC2Test φ →
          GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε hStar φ =
            (∫ x, φ x ∂ηAc) - ∫ x, φ x ∂ηBc) ∧
        ∃ Cmass : ℝ, 0 ≤ Cmass ∧ ∀ k,
          (GKEK.Internal.Capacity.kineticSoftMeasures
            hd U hUlip hU0 hUconf γ hγ ε hε A B hAB k (hk k) (hkStar k)).2.2.1
              Set.univ ≤ ENNReal.ofReal Cmass := by
  classical
  obtain ⟨hk, hkStar, Gk, GStarK, hstat, -, -, -, -, -, hMassBound,
    ⟨u, uStar, -, -, -, ⟨h, hStar, ARef, BRef, -, -, hkRef, hRef, uRef,
      -, -, -, -, -, -, -, hpoint, -, hL2Star, hStarRange, -, -, -, -, hBstar, -,
    ⟨μA, μB, ηAc, ηBc, hfinμA, hfinμB, hfinηAc, hfinηBc,
        -, -, -, -, -, -, hcontηA, -, hμAfr, hμBfr, hηAfr, hηBfr,
        -, hadj, -, -, -, -⟩⟩⟩⟩ :=
    GKEK.Internal.Capacity.kineticWeakCapacity hd U hUlip hU0 hUconf γ ε hγ hε A B hAB
  obtain ⟨Cmass, hCmass, hmass⟩ := hMassBound
  refine ⟨hk, hkStar, hStar, (fun k => (hstat k).2), (fun x => (hpoint x).2),
    hL2Star, (fun x => ⟨(hStarRange x).2.2.1, (hStarRange x).2.2.2⟩), ?_⟩
  exact ⟨ηAc, ηBc, hfinηAc, hfinηBc, hηAfr, hηBfr, hcontηA, hadj,
    Cmass, hCmass, fun k => (hmass k).2.2.1⟩

/-- Equation (eq:ek-selected-finite-time): pass the finite-rate occupation identity to the selected
killed evolution and the boundary source measures. -/
theorem selectedFiniteTime {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) :
    ∃ ηA ηB : Measure (GKEK.Phase d),
      GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
        (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) ηA ηB ∧
      ∀ T, 0 < T →
        let wε : ℝ → GKEK.Phase d → ℝ := fun t x =>
          ⨅ k : {k : ℝ // 0 < k}, w ε k.1 t x
        let uT := fun x => ∫ t in Set.Icc (0 : ℝ) T, wε t x
        ContinuousOn uT Bᶜ ∧ (∀ x ∉ B, 0 ≤ uT x ∧ uT x ≤ T) ∧
          ∫ x in frontier A, uT x ∂ηA =
            ∫ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B x *
              (1 - wε T x) ∂GKEK.gibbs U ε := by
  classical
  have hd : 0 < d := by
    by_contra hnot
    have hd0 : d = 0 := by omega
    subst d
    exact hU.ne (Subsingleton.elim _ _)
  have hd1 : 1 ≤ d := Nat.succ_le_iff.mpr hd
  have hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
    obtain ⟨c, hc, C, hC⟩ := hU.coercive
    exact ⟨c, hc, max C 0, le_max_right _ _, fun q => by
      linarith [hC q, le_max_left C 0]⟩
  have hUconfId : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
    obtain ⟨c, hc, C, hC0, hC⟩ := hUconf
    exact ⟨c, C, hc, hC0, hC⟩
  have hqaMin : IsLocalMin U qa := by
    have hmem : qa ∈ ({qa, qb} : Set (GKEK.Pos d)) := by simp
    rw [← hU.minima] at hmem
    simpa using hmem
  have hqbMin : IsLocalMin U qb := by
    have hmem : qb ∈ ({qa, qb} : Set (GKEK.Pos d)) := by simp
    rw [← hU.minima] at hmem
    simpa using hmem
  have hminima : ∀ q, IsLocalMin U q → q = qa ∨ q = qb := by
    intro q hq
    have hmem : q ∈ ({qa, qb} : Set (GKEK.Pos d)) := by
      rw [← hU.minima]
      exact hq
    simpa using hmem
  rcases hA.1 with ⟨θA, rA, hθA, hrA, hAeq⟩
  rcases hB.1 with ⟨θB, rB, hθB, hrB, hBeq⟩
  have hAclosure : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure A := by
    rw [hAeq]
    exact GKEK.Internal.Capacity.tiltedEllipsoidDomainClosure hd1 qa θA rA hθA hrA
  have hBclosure : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure B := by
    rw [hBeq]
    exact GKEK.Internal.Capacity.tiltedEllipsoidDomainClosure hd1 qb θB rB hθB hrB
  let AD : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D} := ⟨A, hAclosure⟩
  let BD : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D} := ⟨B, hBclosure⟩
  have hterm := GKEK.Internal.Assembly.terminalDisjointness U qa qb hU lam hlevel B hB
  have hAB : Disjoint A B := by
    exact (hterm.2.2.2 A hA).2.1
  have hAball : ∃ ρ > 0, Metric.ball (GKEK.Phase.mk qa 0) ρ ⊆ A := by
    obtain ⟨ρ, hρ, hball⟩ := selectedFiniteTimeBallInTiltedEllipsoid qa θA rA hrA
    exact ⟨ρ, hρ, fun x hx => by rw [hAeq]; exact hball hx⟩
  have hBball : ∃ ρ > 0, Metric.ball (GKEK.Phase.mk qb 0) ρ ⊆ B := by
    obtain ⟨ρ, hρ, hball⟩ := selectedFiniteTimeBallInTiltedEllipsoid qb θB rB hrB
    exact ⟨ρ, hρ, fun x hx => by rw [hBeq]; exact hball hx⟩
  obtain ⟨rA', hrA', hAball'⟩ := hAball
  obtain ⟨rB', hrB', hBball'⟩ := hBball
  have hsrc := GKEK.Internal.Assembly.ekSources hd U qa qb hqaMin hqbMin hU.ne hminima
    hU.lip hU.nonneg hU.coercive γ ε hγ hε lam hlevel A B hAclosure hBclosure hAB
    hA.2 hB.2 ⟨rA', hrA', hAball'⟩ ⟨rB', hrB', hBball'⟩
  obtain ⟨μA, μB, ηA, ηB, hfinμA, hfinμB, hfinηA, hfinηB,
    hμAfr, hμBfr, hηAfr, hηBfr, hfwd, hsource, hsourceUnique⟩ := hsrc
  have hcap := selectedFiniteTimeCapacityPackage hd1 U hU.lip hU.nonneg hUconf
    γ ε hγ hε AD BD hAB
  obtain ⟨hk, hkStar, hStar, hstat, hpoint, hL2Star, hStarRange,
    ⟨ηAc, ηBc, hfinηAc, hfinηBc, hηAcfr, hηBcfr, hcontηAc, hadjCap,
      Cmass, hCmass, hmass⟩⟩ := hcap
  have hselData := GKEK.Internal.Wells.potentialSelectionCapacityIdentification hd U
    hU.lip hU.nonneg hUconfId qa qb hqaMin hqbMin hU.ne hminima γ ε lam rA' rB' hγ hε
    hrA' hrB' AD BD hAB hAball' hBball' hA.2 hB.2
    .adjoint hkStar hStar hstat hpoint
  have hsel : GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B = hStar :=
    funext hselData.1
  have hpen : ∀ k : {r : ℝ // 0 < r}, ∀ x,
      GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k.1 A B x = (hkStar k).1 x :=
    hselData.2
  have hcapPair : ∀ φ, GKEK.IsPhaseTest φ →
      GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε
          (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) φ =
        (∫ x, φ x ∂ηAc) - ∫ x, φ x ∂ηBc := by
    intro φ hφ
    rw [hsel]
    exact hadjCap φ ⟨hφ.1.of_le (WithTop.coe_le_coe.mpr le_top), hφ.2⟩
  have hηEq := hsourceUnique ηAc ηBc hfinηAc hfinηBc hηAcfr hηBcfr hcapPair
  have hηAcEq : ηAc = ηA := hηEq.1
  have hηBcEq : ηBc = ηB := hηEq.2
  refine ⟨ηA, ηB, hsource, ?_⟩
  intro T hT
  dsimp only
  let wε : ℝ → GKEK.Phase d → ℝ := fun t x =>
    GKEK.Internal.Assembly.selectedKilledEvolution w ε t x
  let uT : GKEK.Phase d → ℝ := fun x => ∫ t in Icc (0 : ℝ) T, wε t x
  have hlim := GKEK.Internal.Assembly.penaltyLimitTimeIntegralConvergence U qa qb hU γ ε
    hγ hε lam hlevel B hB w hw T hT
  have hIccEq := selectedFiniteTimeIcc_eq_killedTimeIntegral wε hT
  have hTcont : ContinuousOn uT Bᶜ := by
    change ContinuousOn (fun x => ∫ t in Icc (0 : ℝ) T, wε t x) Bᶜ
    rw [hIccEq]
    exact hlim.2.2.1
  have hTbounds : ∀ x ∉ B, 0 ≤ uT x ∧ uT x ≤ T := by
    intro x hx
    change 0 ≤ (∫ t in Icc (0 : ℝ) T, wε t x) ∧
      (∫ t in Icc (0 : ℝ) T, wε t x) ≤ T
    rw [congrFun hIccEq x]
    exact hlim.2.1 x
  refine ⟨hTcont, hTbounds, ?_⟩
  have hAcompact : IsCompact A := selectedFiniteTimeCompactDomainClosure hAclosure
  have hAclosed : IsClosed A := hAcompact.isClosed
  have hfrontA : frontier A ⊆ A :=
    frontier_subset_closure.trans hAclosed.closure_eq.le
  have hAsubB : A ⊆ Bᶜ := by
    intro x hxA hxB
    exact (Set.disjoint_left.mp hAB) hxA hxB
  have hcontOnA : ContinuousOn uT A := hTcont.mono hAsubB
  let fA : C(A, ℝ) := ⟨A.domRestrict uT, hcontOnA.domRestrict⟩
  have hfArange : ∀ x : A, fA x ∈ Set.Icc (0 : ℝ) T := by
    intro x
    change 0 ≤ uT x.1 ∧ uT x.1 ≤ T
    exact hTbounds x.1 (hAsubB x.2)
  obtain ⟨F, hFRange, hFrest⟩ :=
    fA.exists_restrict_eq_forall_mem_of_closed hfArange
      ⟨0, ⟨le_rfl, hT.le⟩⟩ hAclosed
  have hFOnA : ∀ x ∈ A, F x = uT x := by
    intro x hx
    have hEval := congrArg (fun g : C(A, ℝ) => g ⟨x, hx⟩) hFrest
    simpa [fA] using hEval
  let ηk : {r : ℝ // 0 < r} → Measure (GKEK.Phase d) := fun k =>
    (GKEK.Internal.Capacity.kineticSoftMeasures hd1 U hU.lip hU.nonneg hUconf
      γ hγ ε hε AD BD hAB k (hk k) (hkStar k)).2.2.1
  have hηkEq (k : {r : ℝ // 0 < r}) :
      ηk k = GKEK.Internal.Assembly.killedPenaltyMeasure U ε k.1 A
        (GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k.1 A B) := by
    ext s hs
    simp [ηk, GKEK.Internal.Capacity.kineticSoftMeasures,
      GKEK.Internal.Assembly.killedPenaltyMeasure, AD, BD, hpen k]
  have hηkCarrier (k : {r : ℝ // 0 < r}) : ηk k Aᶜ = 0 := by
    rw [hηkEq k, GKEK.Internal.Assembly.killedPenaltyMeasure]
    exact selectedFiniteTimeWithDensityCompl (GKEK.gibbs U ε) A hAclosed.measurableSet
      (fun x => ENNReal.ofReal (k.1 * A.indicator (fun _ => (1 : ℝ)) x *
        (1 - GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k.1 A B x)))
      (fun x hx => by simp [Set.indicator_of_notMem hx])
  have hηAcCarrier : ηAc Aᶜ = 0 := by
    apply measure_mono_null
      (s := Aᶜ) (t := (frontier A)ᶜ) (μ := ηAc)
      (by intro x hxA hxfront; exact hxA (hfrontA hxfront))
    exact hηAcfr
  have hGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) :=
    GKEK.Internal.Cauchy.kineticCauchyEnergyGibbsFinite U ε hε hU.lip hUconfId
  let instSelectedFiniteTimeGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) := hGibbsFinite
  have hStarMem : MemLp hStar (2 : ℝ≥0∞) (GKEK.gibbs U ε) :=
    selectedFiniteTimeHardPotentialMemLp (GKEK.gibbs U ε) hkStar hStar hpoint hStarRange
  have hweakF : Tendsto (fun k => ∫ x, F x ∂ηk k) atTop (𝓝 (∫ x, F x ∂ηA)) := by
    have h := hcontηAc F F.continuous
    simpa only [ηk, hηAcEq] using h
  have hLhsConv : Tendsto
      (fun k => ∫ x, GKEK.Internal.Assembly.killedTimeIntegral (w ε k.1) T x ∂ηk k)
      atTop (𝓝 (∫ x, F x ∂ηA)) := by
    have hDiffConv : Tendsto
        (fun k => ∫ x,
          (GKEK.Internal.Assembly.killedTimeIntegral (w ε k.1) T x - F x) ∂ηk k)
        atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro δ hδ
      let δ' : ℝ := δ / (Cmass + 1)
      have hδ' : 0 < δ' := by dsimp [δ']; positivity
      filter_upwards
        [hlim.2.2.2.1 δ' hδ' A hAcompact hAsubB] with k hloc
      have hMass : ηk k Set.univ ≤ ENNReal.ofReal Cmass := by
        simpa only [ηk] using hmass k
      have hMassTop : ηk k Set.univ < ⊤ := lt_of_le_of_lt hMass ENNReal.ofReal_lt_top
      have hFinite : IsFiniteMeasure (ηk k) := ⟨hMassTop⟩
      let instSelectedFiniteTimeEtaFinite : IsFiniteMeasure (ηk k) := hFinite
      have hUkMeas : Measurable (GKEK.Internal.Assembly.killedTimeIntegral
          (w ε k.1) T) := selectedFiniteTimeRateIntegralMeasurable
            (hw k.1 k.2) hT
      have hUkBounds : ∀ x,
          0 ≤ GKEK.Internal.Assembly.killedTimeIntegral (w ε k.1) T x ∧
          GKEK.Internal.Assembly.killedTimeIntegral (w ε k.1) T x ≤ T := by
        have hfinite := GKEK.Internal.Assembly.penaltyFiniteTimeProposition U qa qb hU
          γ ε hγ hε lam hlevel A B hA hB k.1 T k.2 hT w (hw k.1 k.2)
        dsimp only at hfinite
        exact hfinite.1
      have hUkInt : Integrable
          (GKEK.Internal.Assembly.killedTimeIntegral (w ε k.1) T) (ηk k) := by
        apply Integrable.of_bound hUkMeas.aestronglyMeasurable T
        filter_upwards [] with x
        rw [Real.norm_eq_abs, abs_of_nonneg (hUkBounds x).1]
        exact (hUkBounds x).2
      have hFInt : Integrable F (ηk k) := by
        apply Integrable.of_bound F.continuous.measurable.aestronglyMeasurable T
        filter_upwards [] with x
        rw [Real.norm_eq_abs, abs_of_nonneg (hFRange x).1]
        exact (hFRange x).2
      have hDiffInt : Integrable
          (fun x => GKEK.Internal.Assembly.killedTimeIntegral (w ε k.1) T x - F x)
          (ηk k) := hUkInt.sub hFInt
      have hEtaAe : ∀ᵐ x ∂ηk k, x ∈ A := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hηkCarrier k)] with x hx
        simpa using hx
      have hLocalAe : ∀ᵐ x ∂ηk k,
          |GKEK.Internal.Assembly.killedTimeIntegral (w ε k.1) T x - F x| ≤ δ' := by
        filter_upwards [hEtaAe] with x hxA
        have h := hloc x hxA
        have hFtoInf : F x = GKEK.Internal.Assembly.killedTimeIntegral
            (fun t y => ⨅ r : {r : ℝ // 0 < r}, w ε r.1 t y) T x := by
          rw [hFOnA x hxA]
          simpa [uT, wε, GKEK.Internal.Assembly.selectedKilledEvolution] using
            congrFun hIccEq x
        rw [hFtoInf]
        exact le_of_lt h
      have hAbsInt : Integrable
          (fun x => |GKEK.Internal.Assembly.killedTimeIntegral (w ε k.1) T x - F x|)
          (ηk k) := hDiffInt.abs
      have hConstInt : Integrable (fun _ : GKEK.Phase d => δ') (ηk k) := integrable_const _
      have hAbsBound :
          |∫ x, (GKEK.Internal.Assembly.killedTimeIntegral (w ε k.1) T x - F x) ∂ηk k|
            ≤ δ' * Cmass := by
        calc
          _ ≤ ∫ x,
              |GKEK.Internal.Assembly.killedTimeIntegral (w ε k.1) T x - F x| ∂ηk k :=
                abs_integral_le_integral_abs
          _ ≤ ∫ x, δ' ∂ηk k := integral_mono_ae hAbsInt hConstInt hLocalAe
          _ = δ' * (ηk k).real Set.univ := by simp [mul_comm]
          _ ≤ δ' * Cmass := mul_le_mul_of_nonneg_left
                (by
                  have hMassReal : (ηk k).real Set.univ ≤ Cmass := by
                    change (ηk k Set.univ).toReal ≤ Cmass
                    calc
                      _ ≤ (ENNReal.ofReal Cmass).toReal :=
                        ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hMass
                      _ = Cmass := ENNReal.toReal_ofReal hCmass
                  exact hMassReal) hδ'.le
      rw [Real.dist_eq, sub_zero]
      calc
        _ ≤ δ' * Cmass := hAbsBound
        _ < δ := by
          calc
            δ' * Cmass < δ' * (Cmass + 1) :=
              mul_lt_mul_of_pos_left (by linarith [hCmass]) hδ'
            _ = δ := by dsimp [δ']; field_simp
    have hIdentity (k : {r : ℝ // 0 < r}) :
        ∫ x, GKEK.Internal.Assembly.killedTimeIntegral (w ε k.1) T x ∂ηk k =
          (∫ x, F x ∂ηk k) +
            ∫ x, (GKEK.Internal.Assembly.killedTimeIntegral (w ε k.1) T x - F x) ∂ηk k := by
      have hMass : ηk k Set.univ ≤ ENNReal.ofReal Cmass := by
        simpa only [ηk] using hmass k
      have hFinite : IsFiniteMeasure (ηk k) :=
        ⟨lt_of_le_of_lt hMass ENNReal.ofReal_lt_top⟩
      let instSelectedFiniteTimeEtaFinite : IsFiniteMeasure (ηk k) := hFinite
      have hUkMeas : Measurable (GKEK.Internal.Assembly.killedTimeIntegral
          (w ε k.1) T) := selectedFiniteTimeRateIntegralMeasurable
            (hw k.1 k.2) hT
      have hfinite := GKEK.Internal.Assembly.penaltyFiniteTimeProposition U qa qb hU
        γ ε hγ hε lam hlevel A B hA hB k.1 T k.2 hT w (hw k.1 k.2)
      dsimp only at hfinite
      have hUkBounds := hfinite.1
      have hUkInt : Integrable
          (GKEK.Internal.Assembly.killedTimeIntegral (w ε k.1) T) (ηk k) := by
        apply Integrable.of_bound hUkMeas.aestronglyMeasurable T
        filter_upwards [] with x
        rw [Real.norm_eq_abs, abs_of_nonneg (hUkBounds x).1]
        exact (hUkBounds x).2
      have hFInt : Integrable F (ηk k) := by
        apply Integrable.of_bound F.continuous.measurable.aestronglyMeasurable T
        filter_upwards [] with x
        rw [Real.norm_eq_abs, abs_of_nonneg (hFRange x).1]
        exact (hFRange x).2
      rw [integral_sub hUkInt hFInt]
      ring
    simpa using (hweakF.add hDiffConv).congr'
      (Filter.Eventually.of_forall fun k => (hIdentity k).symm)
  let IB : GKEK.Phase d → ℝ := Bᶜ.indicator (fun _ => (1 : ℝ))
  let rK : {r : ℝ // 0 < r} → ℝ := fun k =>
    ∫ x, (hkStar k).1 x * (IB x - w ε k.1 T x) ∂GKEK.gibbs U ε
  obtain ⟨v, hvMem, hvEq, hvL2, hvRange⟩ :=
    GKEK.Internal.Assembly.penaltyLimitFixedTimeStrongConvergence U qa qb hU γ ε
      hγ hε lam hlevel B hB w hw T hT
  have hfiniteDual (k : {r : ℝ // 0 < r}) :
      ∫ x, GKEK.Internal.Assembly.killedTimeIntegral (w ε k.1) T x ∂ηk k = rK k := by
    have hfinite := GKEK.Internal.Assembly.penaltyFiniteTimeProposition U qa qb hU
      γ ε hγ hε lam hlevel A B hA hB k.1 T k.2 hT w (hw k.1 k.2)
    dsimp only at hfinite
    have hdual := hfinite.2.2.2.2
    calc
      _ = ∫ x, GKEK.Internal.Assembly.killedTimeIntegral (w ε k.1) T x ∂
          GKEK.Internal.Assembly.killedPenaltyMeasure U ε k.1 A
            (GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k.1 A B) := by
        rw [hηkEq k]
      _ = ∫ x, GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k.1 A B x *
            (IB x - w ε k.1 T x) ∂GKEK.gibbs U ε := hdual
      _ = rK k := by
        apply integral_congr_ae
        filter_upwards [] with x
        have hpenx : GKEK.Internal.Wells.penalizedAdjointPotential
            U γ ε k.1 A B x = (hkStar k).1 x := by
          simpa using hpen k x
        rw [hpenx]
  have hBae : ∀ᵐ x ∂GKEK.gibbs U ε, x ∈ B → hStar x = 0 := by
    filter_upwards [hsource.2.2.2.2.1] with x hx hxB
    rw [← hsel]
    exact hx hxB
  have hStarFamMem (k : {r : ℝ // 0 < r}) :
      MemLp (fun x => (hkStar k).1 x) (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
    apply MemLp.of_bound ((hkStar k).1.continuous.measurable.aestronglyMeasurable) 1
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg ((hkStar k).2 x).1]
    exact ((hkStar k).2 x).2
  have hDeltaStarMem (k : {r : ℝ // 0 < r}) :
      MemLp (fun x => (hkStar k).1 x - hStar x) (2 : ℝ≥0∞) (GKEK.gibbs U ε) :=
    (hStarFamMem k).sub hStarMem
  have hL1Star := selectedFiniteTimeL1TendstoOfSquare
    (fun k x => (hkStar k).1 x - hStar x) hDeltaStarMem hL2Star
  have hWmem (k : {r : ℝ // 0 < r}) :
      MemLp (fun x => w ε k.1 T x) (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
    have hmeas : Measurable (fun x => w ε k.1 T x) :=
      (hw k.1 k.2).meas.comp (measurable_const.prodMk measurable_id)
    obtain ⟨C, hC⟩ := (hw k.1 k.2).bdd
    have hCnonneg : 0 ≤ C :=
      le_trans (abs_nonneg _) (hC 0 (by norm_num) (0 : GKEK.Phase d))
    have hWmem : MemLp (fun x => w ε k.1 T x) (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
      apply MemLp.of_bound hmeas.aestronglyMeasurable C
      filter_upwards [] with x
      rw [Real.norm_eq_abs]
      exact hC T hT.le x
    exact hWmem
  have hDeltaTimeMem (k : {r : ℝ // 0 < r}) :
      MemLp (fun x => w ε k.1 T x - v x) (2 : ℝ≥0∞) (GKEK.gibbs U ε) :=
    (hWmem k).sub hvMem
  have hL1Time := selectedFiniteTimeL1TendstoOfSquare
    (fun (k : {r : ℝ // 0 < r}) x => w ε k.1 T x - v x)
    hDeltaTimeMem hvL2
  have hIBMeas : Measurable IB := by
    dsimp [IB]
    exact measurable_const.indicator hterm.2.1.measurableSet.compl
  have hIBrange (x : GKEK.Phase d) : IB x ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases hx : x ∈ B <;> simp [IB, hx]
  have hIBMem : MemLp IB (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
    apply MemLp.of_bound hIBMeas.aestronglyMeasurable 1
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hIBrange x).1]
    exact (hIBrange x).2
  have hOneMem : MemLp (fun _ : GKEK.Phase d => (1 : ℝ)) (2 : ℝ≥0∞)
      (GKEK.gibbs U ε) := memLp_const 1
  have hIvMem : MemLp (fun x => IB x - v x) (2 : ℝ≥0∞)
      (GKEK.gibbs U ε) := hIBMem.sub hvMem
  have hImOneMem : MemLp (fun x => IB x - 1) (2 : ℝ≥0∞)
      (GKEK.gibbs U ε) := hIBMem.sub hOneMem
  have hvIBrange : ∀ᵐ x ∂GKEK.gibbs U ε, |IB x - v x| ≤ 1 := by
    filter_upwards [hvRange] with x hx
    by_cases hBx : x ∈ B
    · have hI : IB x = 0 := by simp [IB, hBx]
      simpa [hI, abs_of_nonneg hx.1] using hx.2
    · have hI : IB x = 1 := by simp [IB, hBx]
      rw [hI, abs_le]
      constructor <;> linarith
  let rlim : ℝ := ∫ x, hStar x * (IB x - v x) ∂GKEK.gibbs U ε
  have hbaseInt : Integrable (fun x => hStar x * (IB x - v x))
      (GKEK.gibbs U ε) := hStarMem.integrable_mul hIvMem
  have hresidInt : Integrable (fun x => hStar x * (IB x - 1))
      (GKEK.gibbs U ε) := hStarMem.integrable_mul hImOneMem
  have hresidZero : ∫ x, hStar x * (IB x - 1) ∂GKEK.gibbs U ε = 0 := by
    have hzero : (fun x => hStar x * (IB x - 1)) =ᵐ[GKEK.gibbs U ε] 0 := by
      filter_upwards [hBae] with x hx
      by_cases hBx : x ∈ B
      · have hstar := hx hBx
        simp [IB, hBx, hstar]
      · simp [IB, hBx]
    calc
      _ = ∫ _ : GKEK.Phase d, (0 : ℝ) ∂GKEK.gibbs U ε := integral_congr_ae hzero
      _ = 0 := by simp
  have hAlphaInt (k : {r : ℝ // 0 < r}) :
      Integrable (fun x => ((hkStar k).1 x - hStar x) * (IB x - v x))
        (GKEK.gibbs U ε) := (hDeltaStarMem k).integrable_mul hIvMem
  have hBetaInt (k : {r : ℝ // 0 < r}) :
      Integrable (fun x => (hkStar k).1 x * (v x - w ε k.1 T x))
        (GKEK.gibbs U ε) := (hStarFamMem k).integrable_mul (hvMem.sub (hWmem k))
  have hAlphaBound (k : {r : ℝ // 0 < r}) :
      ∫ x, |((hkStar k).1 x - hStar x) * (IB x - v x)| ∂GKEK.gibbs U ε ≤
        ∫ x, |(hkStar k).1 x - hStar x| ∂GKEK.gibbs U ε := by
    apply integral_mono_ae (hAlphaInt k).abs
      ((hDeltaStarMem k).abs.integrable (by norm_num))
    filter_upwards [hvIBrange] with x hx
    calc
      |((hkStar k).1 x - hStar x) * (IB x - v x)| =
          |(hkStar k).1 x - hStar x| * |IB x - v x| := abs_mul _ _
      _ ≤ |(hkStar k).1 x - hStar x| * 1 :=
        mul_le_mul_of_nonneg_left hx (abs_nonneg _)
      _ = |(hkStar k).1 x - hStar x| := mul_one _
  have hBetaBound (k : {r : ℝ // 0 < r}) :
      ∫ x, |(hkStar k).1 x * (v x - w ε k.1 T x)| ∂GKEK.gibbs U ε ≤
        ∫ x, |v x - w ε k.1 T x| ∂GKEK.gibbs U ε := by
    have hRevMem : MemLp (fun x => v x - w ε k.1 T x) (2 : ℝ≥0∞)
        (GKEK.gibbs U ε) := hvMem.sub (hWmem k)
    have hRevInt : Integrable (fun x => |v x - w ε k.1 T x|)
        (GKEK.gibbs U ε) := hRevMem.abs.integrable (by norm_num)
    apply integral_mono_ae (hBetaInt k).abs hRevInt
    filter_upwards [] with x
    have hhk : |(hkStar k).1 x| ≤ 1 := by
      rw [abs_of_nonneg ((hkStar k).2 x).1]
      exact ((hkStar k).2 x).2
    calc
      |(hkStar k).1 x * (v x - w ε k.1 T x)| =
          |(hkStar k).1 x| * |v x - w ε k.1 T x| := abs_mul _ _
      _ ≤ 1 * |v x - w ε k.1 T x| :=
        mul_le_mul_of_nonneg_right hhk (abs_nonneg _)
      _ = |v x - w ε k.1 T x| := one_mul _
  have hRdistBound (k : {r : ℝ // 0 < r}) :
      dist (rK k) rlim ≤
        (∫ x, |(hkStar k).1 x - hStar x| ∂GKEK.gibbs U ε) +
          (∫ x, |v x - w ε k.1 T x| ∂GKEK.gibbs U ε) := by
    let α : GKEK.Phase d → ℝ := fun x =>
      ((hkStar k).1 x - hStar x) * (IB x - v x)
    let β : GKEK.Phase d → ℝ := fun x =>
      (hkStar k).1 x * (v x - w ε k.1 T x)
    have hAlg : (fun x => (hkStar k).1 x * (IB x - w ε k.1 T x)) =ᵐ[
        GKEK.gibbs U ε] (fun x =>
          (hStar x * (IB x - v x) + α x) + (β x + hStar x * (IB x - 1))) := by
      filter_upwards [hBae] with x hx
      have hres : hStar x * (IB x - 1) = 0 := by
        by_cases hBx : x ∈ B
        · simp [IB, hBx, hx hBx]
        · simp [IB, hBx]
      simp only [α, β, hres]
      ring
    have halphaInt : Integrable α (GKEK.gibbs U ε) := by simpa [α] using hAlphaInt k
    have hbetaInt : Integrable β (GKEK.gibbs U ε) := by simpa [β] using hBetaInt k
    have hRidentity : rK k = rlim + ∫ x, α x ∂GKEK.gibbs U ε +
        ∫ x, β x ∂GKEK.gibbs U ε := by
      calc
        _ = ∫ x, (hStar x * (IB x - v x) + α x) +
              (β x + hStar x * (IB x - 1)) ∂GKEK.gibbs U ε := by
          apply integral_congr_ae hAlg
        _ = (∫ x, hStar x * (IB x - v x) ∂GKEK.gibbs U ε +
              ∫ x, α x ∂GKEK.gibbs U ε) +
              (∫ x, β x ∂GKEK.gibbs U ε +
                ∫ x, hStar x * (IB x - 1) ∂GKEK.gibbs U ε) := by
          calc
            _ = (∫ x, (hStar x * (IB x - v x) + α x) ∂GKEK.gibbs U ε) +
                (∫ x, (β x + hStar x * (IB x - 1)) ∂GKEK.gibbs U ε) :=
              integral_add (hbaseInt.add halphaInt) (hbetaInt.add hresidInt)
            _ = _ := by
              rw [integral_add hbaseInt halphaInt, integral_add hbetaInt hresidInt]
        _ = _ := by simp [rlim, hresidZero, add_assoc]
    rw [hRidentity, Real.dist_eq]
    have hAlphaIntBound :
        |∫ x, α x ∂GKEK.gibbs U ε| ≤
          ∫ x, |(hkStar k).1 x - hStar x| ∂GKEK.gibbs U ε := by
      calc
        _ ≤ ∫ x, |α x| ∂GKEK.gibbs U ε := abs_integral_le_integral_abs
        _ ≤ _ := by simpa [α] using hAlphaBound k
    have hBetaIntBound :
        |∫ x, β x ∂GKEK.gibbs U ε| ≤
          ∫ x, |v x - w ε k.1 T x| ∂GKEK.gibbs U ε := by
      calc
        _ ≤ ∫ x, |β x| ∂GKEK.gibbs U ε := abs_integral_le_integral_abs
        _ ≤ _ := by simpa [β] using hBetaBound k
    have hinside :
        (rlim + ∫ x, α x ∂GKEK.gibbs U ε + ∫ x, β x ∂GKEK.gibbs U ε) - rlim =
          (∫ x, α x ∂GKEK.gibbs U ε) + (∫ x, β x ∂GKEK.gibbs U ε) := by ring
    rw [hinside]
    exact abs_add_le _ _ |>.trans (add_le_add hAlphaIntBound hBetaIntBound)
  have hL1Time' : Tendsto (fun (k : {r : ℝ // 0 < r}) =>
      ∫ x, |v x - w ε k.1 T x| ∂GKEK.gibbs U ε) atTop (𝓝 0) := by
    simpa [abs_sub_comm] using hL1Time
  have hsumL1 : Tendsto (fun k =>
      (∫ x, |(hkStar k).1 x - hStar x| ∂GKEK.gibbs U ε) +
      (∫ x, |v x - w ε k.1 T x| ∂GKEK.gibbs U ε)) atTop (𝓝 0) := by
    simpa using hL1Star.add hL1Time'
  have hdistR : Tendsto (fun k => dist (rK k) rlim) atTop (𝓝 0) :=
    squeeze_zero (fun k => dist_nonneg) hRdistBound hsumL1
  have hRconv : Tendsto rK atTop (𝓝 rlim) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [Metric.tendsto_nhds.mp hdistR δ hδ] with k hk
    simpa [Real.dist_eq, sub_zero,
      abs_of_nonneg (dist_nonneg : 0 ≤ dist (rK k) rlim)] using hk
  have hleftRconv : Tendsto rK atTop (𝓝 (∫ x, F x ∂ηA)) :=
    hLhsConv.congr' (Filter.Eventually.of_forall hfiniteDual)
  have hlimitIdentity : (∫ x, F x ∂ηA) = rlim :=
    tendsto_nhds_unique hleftRconv hRconv
  have hηAFrontAe : ∀ᵐ x ∂ηA, x ∈ frontier A := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hηAfr] with x hx
    exact not_not.mp hx
  have hηARestrict : ηA.restrict (frontier A) = ηA :=
    Measure.restrict_eq_self_of_ae_mem hηAFrontAe
  have hBoundary :
      ∫ x in frontier A, uT x ∂ηA = ∫ x, F x ∂ηA := by
    calc
      _ = ∫ x in frontier A, F x ∂ηA := by
        apply setIntegral_congr_ae isClosed_frontier.measurableSet
        filter_upwards [] with x hx
        exact (hFOnA x (hfrontA hx)).symm
      _ = ∫ x, F x ∂ηA := by
        rw [hηARestrict]
  have hRlimEq : rlim =
      ∫ x, hStar x * (1 - wε T x) ∂GKEK.gibbs U ε := by
    apply integral_congr_ae
    filter_upwards [hBae, hvEq] with x hxB hv
    have hv' : v x = wε T x := by simpa [wε] using hv
    by_cases hx : x ∈ B
    · have hstar0 := hxB hx
      simp [IB, hx, hstar0]
    · simp [IB, hx, hv']
  have hTargetRlim : rlim =
      ∫ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B x *
        (1 - wε T x) ∂GKEK.gibbs U ε := by
    simpa only [hsel] using hRlimEq
  calc
    _ = ∫ x, F x ∂ηA := hBoundary
    _ = rlim := hlimitIdentity
    _ = ∫ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B x *
          (1 - wε T x) ∂GKEK.gibbs U ε := hTargetRlim

end GKEK.Internal.Assembly

end
