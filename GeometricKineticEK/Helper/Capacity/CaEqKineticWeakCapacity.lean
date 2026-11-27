/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs
public import GeometricKineticEK.Helper.Assembly.Defs

import GeometricKineticEK.Helper.Cauchy.CaEqKineticDivergenceFiniteWeight
import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.PhaseOperatorBounds

/-! # Weak capacity pairings and mass equality

Equation (ca:eq:kinetic-weak-capacity). The two limiting signed Gibbs equations are obtained from
the finite-rate equations by strong `L²(gibbs)` convergence of the potentials (left side) and weak
convergence of the actual soft measures against phase tests (right side). The common frontier mass
is derived from the equality of the finite-rate `A`-masses and the weak limits against a boundary
lifting, and the lifting pairings follow by evaluating the limiting equations at the lifting. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GKEK.Internal.Capacity

/-! ### Copied helpers

The lemmas `kwcp_pairingBound`, `kwcp_tendsto_pairing_zero`, `kwcp_operatorMemLp`,
`kwcp_pairingTendsto` and `kwcp_withDensity_compl` are copied, with the prefix changed, from the
private lemmas of the same names (prefix `kwcms_`) in
`GeometricKineticEK/Helper/Capacity/CaLemKineticWeakCapacityMeasureSubsequences.lean` (same
repository, same licence). -/

/-- Elementary Cauchy–Schwarz-type bound: `|∫ a G| ≤ (t/2) ∫ a² + (1/(2t)) ∫ G²`. -/
private theorem kwcp_pairingBound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (a G : α → ℝ) (ha : MemLp a 2 μ) (hG : MemLp G 2 μ) (t : ℝ) (ht : 0 < t) :
    |∫ x, a x * G x ∂μ| ≤ t / 2 * ∫ x, a x ^ 2 ∂μ + 1 / (2 * t) * ∫ x, G x ^ 2 ∂μ := by
  have haInt : Integrable (fun x => a x ^ 2) μ := ha.integrable_sq
  have hGInt : Integrable (fun x => G x ^ 2) μ := hG.integrable_sq
  have hprod : Integrable (fun x => a x * G x) μ := ha.integrable_mul hG
  have hmajor : Integrable (fun x => t / 2 * a x ^ 2 + 1 / (2 * t) * G x ^ 2) μ :=
    (haInt.const_mul _).add (hGInt.const_mul _)
  have hpoint : ∀ x, ‖a x * G x‖ ≤ t / 2 * a x ^ 2 + 1 / (2 * t) * G x ^ 2 := by
    intro x
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : 0 ≤ (t * |a x| - |G x|) ^ 2 := sq_nonneg _
    have h2 : (|a x|) ^ 2 = a x ^ 2 := sq_abs _
    have h3 : (|G x|) ^ 2 = G x ^ 2 := sq_abs _
    have h4 : |a x| * |G x| ≤ t / 2 * |a x| ^ 2 + 1 / (2 * t) * |G x| ^ 2 := by
      have : 2 * t * (|a x| * |G x|) ≤ t * (t * |a x| ^ 2) + |G x| ^ 2 := by nlinarith
      rw [show t / 2 * |a x| ^ 2 + 1 / (2 * t) * |G x| ^ 2 =
        (t * (t * |a x| ^ 2) + |G x| ^ 2) / (2 * t) by field_simp]
      rw [le_div_iff₀ (by positivity)]
      linarith
    rw [h2, h3] at h4
    exact h4
  calc
    |∫ x, a x * G x ∂μ| = ‖∫ x, a x * G x ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖a x * G x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (t / 2 * a x ^ 2 + 1 / (2 * t) * G x ^ 2) ∂μ :=
        integral_mono hprod.norm hmajor hpoint
    _ = t / 2 * ∫ x, a x ^ 2 ∂μ + 1 / (2 * t) * ∫ x, G x ^ 2 ∂μ := by
        rw [integral_add (haInt.const_mul _) (hGInt.const_mul _), integral_const_mul,
          integral_const_mul]

/-- If `a n → 0` in `L²(μ)` (as `∫ (a n)² → 0`) and `G ∈ L²(μ)`, then `∫ a n G → 0`. -/
private theorem kwcp_tendsto_pairing_zero {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (a : ℕ → α → ℝ) (G : α → ℝ) (ha : ∀ n, MemLp (a n) 2 μ) (hG : MemLp G 2 μ)
    (hlim : Tendsto (fun n => ∫ x, a n x ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, a n x * G x ∂μ) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let M : ℝ := ∫ x, G x ^ 2 ∂μ
  have hM : 0 ≤ M := integral_nonneg fun x => sq_nonneg _
  let t : ℝ := 4 * (M + 1) / δ
  have ht : 0 < t := by positivity
  have hsmall : ∀ᶠ n in atTop, ∫ x, a n x ^ 2 ∂μ < δ / (2 * t) := by
    have hpos : 0 < δ / (2 * t) := by positivity
    exact (Metric.tendsto_nhds.mp hlim) _ hpos |>.mono fun n hn => by
      have hnn : 0 ≤ ∫ x, a n x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
      simpa [Real.dist_eq, abs_of_nonneg hnn] using hn
  filter_upwards [hsmall] with n hn
  have hb := kwcp_pairingBound μ (a n) G (ha n) hG t ht
  rw [Real.dist_eq, sub_zero]
  have h1 : t / 2 * ∫ x, a n x ^ 2 ∂μ < δ / 4 := by
    calc
      t / 2 * ∫ x, a n x ^ 2 ∂μ < t / 2 * (δ / (2 * t)) :=
        mul_lt_mul_of_pos_left hn (by positivity)
      _ = δ / 4 := by field_simp; ring
  have h2 : 1 / (2 * t) * M < δ / 4 := by
    have : 1 / (2 * t) * M = δ * M / (8 * (M + 1)) := by
      simp only [t]; field_simp; ring
    rw [this, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- The Gibbs-weighted test operator of a phase test lies in `L²(gibbs)`. -/
private theorem kwcp_operatorMemLp {d : ℕ} (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) [IsFiniteMeasure (GKEK.gibbs U ε)]
    (direction : GKEK.KineticOperatorDirection) (φ : GKEK.Phase d → ℝ)
    (hφ : GKEK.IsPhaseTest φ) :
    MemLp (fun x => -GKEK.gibbsAdjointTestOperator direction U γ ε (fun z => φ z.2) (0, x))
      (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
  have hULip : LocallyLipschitzOn
      (GKEK.Phase.q '' (Set.univ : Set (GKEK.Phase d))) U :=
    hUlip.locallyLipschitzOn.mono (Set.subset_univ _)
  have hOpData :=
    GKEK.Internal.Cauchy.weightedTestsEquivalencePhaseOperatorData
      U γ ε hγ hε Set.univ isOpen_univ hULip direction φ hφ (Set.subset_univ _)
  obtain ⟨hGmeas, -, hGsupp, -, C, hC, hbound⟩ := hOpData
  have hKmeas : MeasurableSet (tsupport φ) := hφ.2.isCompact.measurableSet
  have hvol : ∀ᵐ x ∂(volume : Measure (GKEK.Phase d)),
      ‖-GKEK.gibbsAdjointTestOperator direction U γ ε (fun z => φ z.2) (0, x)‖ ≤ C := by
    have h1 := (ae_restrict_iff' hKmeas).mp (hbound.mono fun x hx => hx.1)
    filter_upwards [h1] with x hx
    by_cases hxK : x ∈ tsupport φ
    · exact hx hxK
    · have hzero : -GKEK.gibbsAdjointTestOperator direction U γ ε
          (fun z => φ z.2) (0, x) = 0 := by
        by_contra hne
        exact hxK (hGsupp (subset_tsupport _ (Function.mem_support.mpr hne)))
      rw [hzero, norm_zero]; exact hC
  have hGibbs : GKEK.gibbs U ε ≪ volume := by
    rw [GKEK.gibbs]
    exact withDensity_absolutelyContinuous volume _
  exact MemLp.of_bound hGmeas.aestronglyMeasurable C (hGibbs.ae_le hvol)

/-- Strong `L²(gibbs)` convergence passes the Gibbs-weighted pairing against a phase test to the
limit. -/
private theorem kwcp_pairingTendsto {d : ℕ} (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) [IsFiniteMeasure (GKEK.gibbs U ε)]
    (direction : GKEK.KineticOperatorDirection) (un : ℕ → GKEK.Phase d → ℝ)
    (h : GKEK.Phase d → ℝ) (hun : ∀ n, MemLp (un n) (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (hh : MemLp h (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (hL2 : Tendsto (fun n => ∫ x, (un n x - h x) ^ 2 ∂GKEK.gibbs U ε) atTop (𝓝 0))
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    Tendsto (fun n => GKEK.GibbsWeightedPhaseTestPairing direction Set.univ U γ ε (un n) φ)
      atTop (𝓝 (GKEK.GibbsWeightedPhaseTestPairing direction Set.univ U γ ε h φ)) := by
  let G : GKEK.Phase d → ℝ := fun x =>
    -GKEK.gibbsAdjointTestOperator direction U γ ε (fun z => φ z.2) (0, x)
  have hG : MemLp G (2 : ℝ≥0∞) (GKEK.gibbs U ε) :=
    kwcp_operatorMemLp U hUlip γ ε hγ hε direction φ hφ
  have hdiff : ∀ n, MemLp (fun x => un n x - h x) (2 : ℝ≥0∞) (GKEK.gibbs U ε) :=
    fun n => (hun n).sub hh
  have hzero := kwcp_tendsto_pairing_zero (GKEK.gibbs U ε) (fun n x => un n x - h x) G hdiff
    hG hL2
  have hpair : ∀ u : GKEK.Phase d → ℝ,
      GKEK.GibbsWeightedPhaseTestPairing direction Set.univ U γ ε u φ =
        ∫ x, u x * G x ∂GKEK.gibbs U ε := by
    intro u
    simp [GKEK.GibbsWeightedPhaseTestPairing, G]
  have hsub : ∀ n, GKEK.GibbsWeightedPhaseTestPairing direction Set.univ U γ ε (un n) φ -
      GKEK.GibbsWeightedPhaseTestPairing direction Set.univ U γ ε h φ =
        ∫ x, (un n x - h x) * G x ∂GKEK.gibbs U ε := by
    intro n
    have h1 : Integrable (fun x => un n x * G x) (GKEK.gibbs U ε) := (hun n).integrable_mul hG
    have h2 : Integrable (fun x => h x * G x) (GKEK.gibbs U ε) := hh.integrable_mul hG
    rw [hpair, hpair, ← integral_sub h1 h2]
    congr 1
    funext x
    ring
  have : Tendsto (fun n => GKEK.GibbsWeightedPhaseTestPairing direction Set.univ U γ ε (un n) φ -
      GKEK.GibbsWeightedPhaseTestPairing direction Set.univ U γ ε h φ) atTop (𝓝 0) :=
    hzero.congr fun n => (hsub n).symm
  simpa using this.add_const (GKEK.GibbsWeightedPhaseTestPairing direction Set.univ U γ ε h φ)

/-- A density supported in `S` gives a measure carried by `S`. -/
private theorem kwcp_withDensity_compl {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (S : Set α) (hS : MeasurableSet S) (f : α → ℝ≥0∞) (hf : ∀ x, x ∉ S → f x = 0) :
    μ.withDensity f Sᶜ = 0 := by
  rw [withDensity_apply _ hS.compl]
  calc
    ∫⁻ x in Sᶜ, f x ∂μ = ∫⁻ _ in Sᶜ, 0 ∂μ :=
      setLIntegral_congr_fun hS.compl (fun x hx => hf x hx)
    _ = 0 := lintegral_zero


/-- A pointwise limit of `[0,1]`-valued continuous functions lies in `L²` of a finite measure. -/
private theorem kwcp_memLp_limit {d : ℕ} (μ : Measure (GKEK.Phase d)) [IsFiniteMeasure μ]
    (un : ℕ → C(GKEK.Phase d, ℝ)) (hb : ∀ n x, 0 ≤ un n x ∧ un n x ≤ 1)
    (h : GKEK.Phase d → ℝ) (hpoint : ∀ x, Tendsto (fun n => un n x) atTop (𝓝 (h x))) :
    MemLp h (2 : ℝ≥0∞) μ := by
  have hmeas : Measurable h :=
    measurable_of_tendsto_metrizable (fun n => (un n).continuous.measurable)
      (tendsto_pi_nhds.mpr hpoint)
  refine MemLp.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
  have h0 : 0 ≤ h x := ge_of_tendsto' (hpoint x) fun n => (hb n x).1
  have h1 : h x ≤ 1 := le_of_tendsto' (hpoint x) fun n => (hb n x).2
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact h1

/-- A `[0,1]`-valued continuous function lies in `L²` of a finite measure. -/
private theorem kwcp_memLp_unit {d : ℕ} (μ : Measure (GKEK.Phase d)) [IsFiniteMeasure μ]
    (f : C(GKEK.Phase d, ℝ)) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : MemLp f (2 : ℝ≥0∞) μ :=
  kwcp_memLp_limit μ (fun _ => f) (fun _ => hb) f (fun _ => tendsto_const_nhds)

/-- The finite-rate signed equations pass to the limit: strong `L²(gibbs)` convergence of the
potentials and weak convergence of the measures give the limiting signed identity. -/
private theorem kwcp_signed_limit {d : ℕ} (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) [IsFiniteMeasure (GKEK.gibbs U ε)]
    (direction : GKEK.KineticOperatorDirection)
    (un : ℕ → {f : C(GKEK.Phase d, ℝ) // ∀ x, 0 ≤ f x ∧ f x ≤ 1}) (h : GKEK.Phase d → ℝ)
    (hpoint : ∀ x, Tendsto (fun n => (un n).1 x) atTop (𝓝 (h x)))
    (hL2 : Tendsto (fun n => ∫ x, ((un n).1 x - h x) ^ 2 ∂GKEK.gibbs U ε) atTop (𝓝 0))
    (νA νB : ℕ → Measure (GKEK.Phase d)) (νA' νB' : Measure (GKEK.Phase d))
    (hrate : ∀ n φ, GKEK.IsPhaseTest φ →
      GKEK.GibbsWeightedPhaseTestPairing direction Set.univ U γ ε (un n).1 φ =
        ∫ x, φ x ∂νA n - ∫ x, φ x ∂νB n)
    (hweak : ∀ φ, GKEK.IsPhaseTest φ →
      Tendsto (fun n => ∫ x, φ x ∂νA n) atTop (𝓝 (∫ x, φ x ∂νA')) ∧
        Tendsto (fun n => ∫ x, φ x ∂νB n) atTop (𝓝 (∫ x, φ x ∂νB')))
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    GKEK.GibbsWeightedPhaseTestPairing direction Set.univ U γ ε h φ =
      ∫ x, φ x ∂νA' - ∫ x, φ x ∂νB' := by
  have hmem : MemLp h (2 : ℝ≥0∞) (GKEK.gibbs U ε) :=
    kwcp_memLp_limit _ (fun n => (un n).1) (fun n => (un n).2) h hpoint
  have hL : Tendsto (fun n => GKEK.GibbsWeightedPhaseTestPairing direction Set.univ U γ ε
      (un n).1 φ) atTop
      (𝓝 (GKEK.GibbsWeightedPhaseTestPairing direction Set.univ U γ ε h φ)) :=
    kwcp_pairingTendsto U hUlip γ ε hγ hε direction (fun n => (un n).1) h
      (fun n => kwcp_memLp_unit _ (un n).1 (un n).2) hmem hL2 φ hφ
  have hR := (hweak φ hφ).1.sub (hweak φ hφ).2
  exact tendsto_nhds_unique (hL.congr fun n => hrate n φ hφ) hR

/-- Integral of a function equal to `1` on a full-measure set. -/
private theorem kwcp_integral_one {d : ℕ} (ν : Measure (GKEK.Phase d)) [IsFiniteMeasure ν]
    (S : Set (GKEK.Phase d)) (hS : ν Sᶜ = 0) (f : GKEK.Phase d → ℝ) (hf : ∀ x ∈ S, f x = 1) :
    ∫ x, f x ∂ν = (ν S).toReal := by
  have hae : f =ᵐ[ν] fun _ => (1 : ℝ) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hS] with x hx
    exact hf x (by simpa using hx)
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one, measureReal_def,
    measure_congr (ae_eq_univ.mpr hS)]

/-- Integral of a function vanishing on a full-measure set. -/
private theorem kwcp_integral_zero {d : ℕ} (ν : Measure (GKEK.Phase d))
    (S : Set (GKEK.Phase d)) (hS : ν Sᶜ = 0) (f : GKEK.Phase d → ℝ) (hf : ∀ x ∈ S, f x = 0) :
    ∫ x, f x ∂ν = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hS] with x hx
  exact hf x (by simpa using hx)

/-- The closure of a bounded Lipschitz domain is closed. -/
private theorem kwcp_isClosed {d : ℕ}
    (D : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D}) : IsClosed D.1 := by
  obtain ⟨Ω, -, hD⟩ := D.2
  rw [hD]
  exact isClosed_closure

/-- Finite Gibbs mass, from the quadratic confinement. -/
private theorem kwcp_gibbs_finite {d : ℕ} (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (ε : ℝ) (hε : 0 < ε) : IsFiniteMeasure (GKEK.gibbs U ε) := by
  obtain ⟨c, hc, Cc, hCc, hconf⟩ := hUconf
  have hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U := ⟨c, Cc, hc, hCc, hconf⟩
  have hMass := (GKEK.Internal.Cauchy.kineticDivergenceFiniteWeight
    hd U ε hε hUlip hU0 hConf).1
  refine ⟨?_⟩
  simpa [GKEK.gibbsTotalMass] using hMass

/-- Equation (ca:eq:kinetic-weak-capacity): the limits of the actual finite-rate soft measures
satisfy both signed Gibbs equations for the limit potentials `h`, `hStar` against phase tests, the
frontier masses of `μA` and `ηA` agree, and, for a boundary lifting `f`, that common mass is the
forward pairing of `h` and the adjoint pairing of `hStar` against `f`. -/
theorem kineticWeakCapacityPairings {d : ℕ} (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hUlip :
    LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q) (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ q, c *
    ‖q‖ ^ 2 - C ≤ U q) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (A B : {D : Set (GKEK.Phase d) //
    GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D}) (hAB : Disjoint A.1 B.1) (k : ℕ →
    {r : ℝ // 0 < r}) (hkinf : Tendsto (fun n => (k n).1) atTop atTop) (hₙ hStarₙ : ℕ → {f :
    C(GKEK.Phase d, ℝ) // ∀ x, 0 ≤ f x ∧ f x ≤ 1}) (h hStar : GKEK.Phase d → ℝ) (hpoint : ∀ x,
    Tendsto (fun n => (hₙ n).1 x) atTop (𝓝 (h x)) ∧ Tendsto (fun n => (hStarₙ n).1 x) atTop (𝓝
    (hStar x))) (hL2 : Tendsto (fun n => ∫ x, ((hₙ n).1 x - h x) ^ 2 ∂GKEK.gibbs U ε) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x, ((hStarₙ n).1 x - hStar x) ^ 2 ∂GKEK.gibbs U ε) atTop (𝓝 0)) (μAₙ μBₙ ηAₙ
    ηBₙ : ℕ → Measure (GKEK.Phase d)) (hdensity : ∀ n, μAₙ n =
    (GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB (k n) (hₙ
    n) (hStarₙ n)).1 ∧ μBₙ n = (GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ
    hγ ε hε A B hAB (k n) (hₙ n) (hStarₙ n)).2.1 ∧ ηAₙ n =
    (GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB (k n) (hₙ
    n) (hStarₙ n)).2.2.1 ∧ ηBₙ n = (GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0
    hUconf γ hγ ε hε A B hAB (k n) (hₙ n) (hStarₙ n)).2.2.2) (hfiniteRateEq : ∀ n, (∀ φ,
    GKEK.IsPhaseTest φ → GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε (hₙ n).1 φ = ∫
    x, φ x ∂μAₙ n - ∫ x, φ x ∂μBₙ n) ∧ (∀ φ, GKEK.IsPhaseTest φ →
    GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε (hStarₙ n).1 φ = ∫ x, φ x ∂ηAₙ n -
    ∫ x, φ x ∂ηBₙ n)) (hfiniteMass : ∀ n, IsFiniteMeasure (μAₙ n) ∧ IsFiniteMeasure (μBₙ n) ∧
    IsFiniteMeasure (ηAₙ n) ∧ IsFiniteMeasure (ηBₙ n) ∧ μAₙ n A.1 = ηAₙ n A.1) (μA μB ηA ηB :
    Measure (GKEK.Phase d)) (hfinite : IsFiniteMeasure μA ∧ IsFiniteMeasure μB ∧ IsFiniteMeasure
    ηA ∧ IsFiniteMeasure ηB) (hsupport : μA (frontier A.1)ᶜ = 0 ∧ μB (frontier B.1)ᶜ = 0 ∧ ηA
    (frontier A.1)ᶜ = 0 ∧ ηB (frontier B.1)ᶜ = 0) (hweak : ∀ φ, GKEK.IsPhaseTest φ → Tendsto (fun
    n => ∫ x, φ x ∂μAₙ n) atTop (𝓝 (∫ x, φ x ∂μA)) ∧ Tendsto (fun n => ∫ x, φ x ∂μBₙ n) atTop (𝓝
    (∫ x, φ x ∂μB)) ∧ Tendsto (fun n => ∫ x, φ x ∂ηAₙ n) atTop (𝓝 (∫ x, φ x ∂ηA)) ∧ Tendsto (fun n
    => ∫ x, φ x ∂ηBₙ n) atTop (𝓝 (∫ x, φ x ∂ηB))) (f : GKEK.Phase d → ℝ) (hf :
    GKEK.Internal.Capacity.IsKineticBoundaryLifting A.1 B.1 f) :
    (∀ φ, GKEK.IsPhaseTest φ → GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε h φ = ∫
      x, φ x ∂μA - ∫ x, φ x ∂μB) ∧ (∀ φ, GKEK.IsPhaseTest φ →
      GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε hStar φ = ∫ x, φ x ∂ηA - ∫ x,
      φ x ∂ηB) ∧ GKEK.Internal.Assembly.sourceCapacityMass A.1 μA =
      GKEK.Internal.Assembly.sourceCapacityMass A.1 ηA ∧ ENNReal.toReal
      (GKEK.Internal.Assembly.sourceCapacityMass A.1 μA) = GKEK.GibbsWeightedPhaseTestPairing
      .forward Set.univ U γ ε h f ∧ ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass
      A.1 ηA) = GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε hStar f := by
  classical
  have _hkinfUnused := hkinf
  have hfinG : IsFiniteMeasure (GKEK.gibbs U ε) := kwcp_gibbs_finite hd U hUlip hU0 hUconf ε hε
  obtain ⟨hfμA, hfμB, hfηA, hfηB⟩ := hfinite
  obtain ⟨hsμA, hsμB, hsηA, hsηB⟩ := hsupport
  have hAcl := kwcp_isClosed A
  have hBcl := kwcp_isClosed B
  -- the explicit density form of the finite-rate measures
  have hmuA : ∀ n, μAₙ n = (GKEK.gibbs U ε).withDensity (fun x => ENNReal.ofReal
      ((k n).1 * A.1.indicator (fun _ => (1 : ℝ)) x * (1 - (hₙ n).1 x))) := by
    intro n; rw [(hdensity n).1]; rfl
  have hetaA : ∀ n, ηAₙ n = (GKEK.gibbs U ε).withDensity (fun x => ENNReal.ofReal
      ((k n).1 * A.1.indicator (fun _ => (1 : ℝ)) x * (1 - (hStarₙ n).1 x))) := by
    intro n; rw [(hdensity n).2.2.1]; rfl
  have hzeroOff : ∀ (S : Set (GKEK.Phase d)) (a : ℝ) (v : ℝ) x, x ∉ S →
      ENNReal.ofReal (a * S.indicator (fun _ => (1 : ℝ)) x * v) = 0 := by
    intro S a v x hx
    simp [Set.indicator_of_notMem hx]
  have hcarryA : ∀ n, μAₙ n A.1ᶜ = 0 := fun n => by
    rw [hmuA n]; exact kwcp_withDensity_compl _ _ hAcl.measurableSet _
      (fun x hx => hzeroOff A.1 _ _ x hx)
  have hcarryηA : ∀ n, ηAₙ n A.1ᶜ = 0 := fun n => by
    rw [hetaA n]; exact kwcp_withDensity_compl _ _ hAcl.measurableSet _
      (fun x hx => hzeroOff A.1 _ _ x hx)
  -- the signed equations in the limit
  have hforward : ∀ φ, GKEK.IsPhaseTest φ →
      GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε h φ =
        ∫ x, φ x ∂μA - ∫ x, φ x ∂μB := fun φ hφ =>
    kwcp_signed_limit U hUlip γ ε hγ hε .forward hₙ h (fun x => (hpoint x).1) hL2.1 μAₙ μBₙ μA μB
      (fun n ψ hψ => (hfiniteRateEq n).1 ψ hψ) (fun ψ hψ => ⟨(hweak ψ hψ).1, (hweak ψ hψ).2.1⟩)
      φ hφ
  have hadjoint : ∀ φ, GKEK.IsPhaseTest φ →
      GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε hStar φ =
        ∫ x, φ x ∂ηA - ∫ x, φ x ∂ηB := fun φ hφ =>
    kwcp_signed_limit U hUlip γ ε hγ hε .adjoint hStarₙ hStar (fun x => (hpoint x).2) hL2.2 ηAₙ
      ηBₙ ηA ηB (fun n ψ hψ => (hfiniteRateEq n).2 ψ hψ)
      (fun ψ hψ => ⟨(hweak ψ hψ).2.2.1, (hweak ψ hψ).2.2.2⟩) φ hφ
  -- the boundary lifting
  obtain ⟨hfφ, OA, OB, -, -, hAOA, hBOB, -, hfA, hfB⟩ := hf
  have hfrA : frontier A.1 ⊆ A.1 := hAcl.frontier_subset
  have hfrB : frontier B.1 ⊆ B.1 := hBcl.frontier_subset
  have hμAf : ∫ x, f x ∂μA = (μA (frontier A.1)).toReal :=
    kwcp_integral_one μA _ hsμA f fun x hx => hfA x (hAOA (hfrA hx))
  have hηAf : ∫ x, f x ∂ηA = (ηA (frontier A.1)).toReal :=
    kwcp_integral_one ηA _ hsηA f fun x hx => hfA x (hAOA (hfrA hx))
  have hμBf : ∫ x, f x ∂μB = 0 :=
    kwcp_integral_zero μB _ hsμB f fun x hx => hfB x (hBOB (hfrB hx))
  have hηBf : ∫ x, f x ∂ηB = 0 :=
    kwcp_integral_zero ηB _ hsηB f fun x hx => hfB x (hBOB (hfrB hx))
  -- the common mass, from the finite-rate equality on `A`
  have hrateMass : ∀ n, ∫ x, f x ∂μAₙ n = ∫ x, f x ∂ηAₙ n := by
    intro n
    obtain ⟨hμn, -, hηn, -, hmass⟩ := hfiniteMass n
    rw [kwcp_integral_one (μAₙ n) A.1 (hcarryA n) f fun x hx => hfA x (hAOA hx),
      kwcp_integral_one (ηAₙ n) A.1 (hcarryηA n) f fun x hx => hfA x (hAOA hx), hmass]
  have hlimMass : ∫ x, f x ∂μA = ∫ x, f x ∂ηA :=
    tendsto_nhds_unique (((hweak f hfφ).1).congr fun n => hrateMass n) (hweak f hfφ).2.2.1
  have hmassEq : (μA (frontier A.1)).toReal = (ηA (frontier A.1)).toReal := by
    rw [← hμAf, ← hηAf, hlimMass]
  refine ⟨hforward, hadjoint, ?_, ?_, ?_⟩
  · exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hmassEq
  · rw [hforward f hfφ, hμAf, hμBf, sub_zero]; rfl
  · rw [hadjoint f hfφ, hηAf, hηBf, sub_zero]; rfl

end GKEK.Internal.Capacity
