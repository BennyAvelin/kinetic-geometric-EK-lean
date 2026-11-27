/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsConvergence
public import GeometricKineticEK.Helper.Cauchy.CaEqPdeK1CoreEnergyWeightIdentities
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.PhaseTestTransfer
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.ParabolicTestTransfer
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.StripResidualLimits
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import TauCeti.Analysis.Calculus.Rademacher

/-!
# Weighted and ordinary test formulations
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Convolution

namespace GKEK.Internal.Cauchy

/-- A fixed smooth, nonnegative, even configuration mollifier with unit mass and support in the unit
ball, for item (item:weighted-tests-equivalence). -/
theorem weightedTestsEquivalenceKernel {d : ℕ} :
    ∃ ϑ : GKEK.Pos d → ℝ,
      ContDiff ℝ ∞ ϑ ∧ HasCompactSupport ϑ ∧ (∀ q, 0 ≤ ϑ q) ∧
      (∀ q, ϑ (-q) = ϑ q) ∧ tsupport ϑ ⊆ Metric.closedBall 0 1 ∧
      (∫ q, ϑ q ∂volume) = 1 := by
  let b : ContDiffBump (0 : GKEK.Pos d) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let ϑ : GKEK.Pos d → ℝ := b.normed volume
  have hts : tsupport ϑ = Metric.closedBall (0 : GKEK.Pos d) 1 := by
    rw [show ϑ = b.normed volume by rfl]
    rw [ContDiffBump.tsupport_normed_eq]
  refine ⟨ϑ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ContDiffBump.contDiff_normed b
  · exact (ContDiffBump.hasCompactSupport_normed b)
  · intro q
    exact ContDiffBump.nonneg_normed b q
  · intro q
    exact ContDiffBump.normed_neg b q
  · rw [hts]
  · exact ContDiffBump.integral_normed b

/-- The fixed mollifier selected for item (item:weighted-tests-equivalence). Its specification is
the public `weightedTestsEquivalenceKernel` witness. -/
noncomputable def weightedTestsEquivalenceMollifier {d : ℕ} :
    GKEK.Pos d → ℝ := Classical.choose (weightedTestsEquivalenceKernel (d := d))

/-- The fixed mollifier satisfies the support, symmetry, positivity, smoothness, and unit-mass
conditions in the item (item:weighted-tests-equivalence). -/
theorem weightedTestsEquivalenceMollifier_spec {d : ℕ} :
    ContDiff ℝ ∞ (weightedTestsEquivalenceMollifier (d := d)) ∧
      HasCompactSupport (weightedTestsEquivalenceMollifier (d := d)) ∧
      (∀ q, 0 ≤ weightedTestsEquivalenceMollifier (d := d) q) ∧
      (∀ q, weightedTestsEquivalenceMollifier (d := d) (-q) =
        weightedTestsEquivalenceMollifier (d := d) q) ∧
      tsupport (weightedTestsEquivalenceMollifier (d := d)) ⊆ Metric.closedBall 0 1 ∧
      (∫ q, weightedTestsEquivalenceMollifier (d := d) q ∂volume) = 1 :=
  Classical.choose_spec (weightedTestsEquivalenceKernel (d := d))

private theorem weightedTestsEquivalenceEventualSmooth {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (D : Set (GKEK.Phase d))
    (hD : IsOpen D) (hLip : LocallyLipschitzOn (GKEK.Phase.q '' D) U)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (hφsupport : tsupport φ ⊆ D)
    (sign : GKEK.GibbsTestSign) :
    ∃ N : ℕ, ∀ j ≥ N,
      GKEK.IsPhaseTest
        (GKEK.GibbsWeightedPhaseTest
          (smoothedPotential (weightedTestsEquivalenceMollifier (d := d)) U
            ⟨j + 1, Nat.succ_pos j⟩) ε sign φ) := by
  classical
  let ϑ := weightedTestsEquivalenceMollifier (d := d)
  have hϑ := weightedTestsEquivalenceMollifier_spec (d := d)
  let Kq : Set (GKEK.Pos d) := GKEK.Phase.q '' tsupport φ
  have hKq : IsCompact Kq := by
    exact hφ.2.image (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d))
  have hKqD : Kq ⊆ GKEK.Phase.q '' D := by
    rintro q ⟨x, hx, rfl⟩
    exact ⟨x, hφsupport hx, rfl⟩
  obtain ⟨δ, hδ, N, W, L, hWsmooth, hWapprox, hWgrad⟩ :=
    weightedTestsLocalSmoothPotential U D hD hLip Kq hKq hKqD ϑ hϑ
  refine ⟨N, ?_⟩
  intro j hj
  let Uj : GKEK.Pos d → ℝ := smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
  let Wj : GKEK.Pos d → ℝ := W j
  let ψj : GKEK.Phase d → ℝ := fun x =>
    φ x * Real.exp (sign.exponent * GKEK.ham Wj x / ε)
  have hUjEq : ∀ x ∈ Kq, Uj x = Wj x := by
    intro x hx
    have hthick : x ∈ Metric.thickening (δ / 2) Kq := by
      apply (Metric.mem_thickening_iff_exists_edist_lt Kq x).2
      exact ⟨x, hx, by simp [hδ]⟩
    simpa [Uj, Wj] using hWapprox j hj x hthick
  have hWq : ContDiff ℝ ∞ (fun x : GKEK.Phase d => Wj x.q) := by
    exact (hWsmooth j).comp WithLp.contDiff_ofLp.fst
  have hpcoord : ContDiff ℝ ∞ (fun x : GKEK.Phase d => x.p) :=
    WithLp.contDiff_ofLp.snd
  have hp : ContDiff ℝ ∞ (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) := by
    exact (hpcoord.norm_sq ℝ).div_const 2
  have hham : ContDiff ℝ ∞ (fun x : GKEK.Phase d => GKEK.ham Wj x) := by
    change ContDiff ℝ ∞ (fun x : GKEK.Phase d => Wj x.q + ‖x.p‖ ^ 2 / 2)
    exact hWq.add hp
  have hψj : ContDiff ℝ ∞ ψj := by
    have harg : ContDiff ℝ ∞
        (fun x : GKEK.Phase d => sign.exponent * GKEK.ham Wj x / ε) :=
      (hham.const_smul sign.exponent).div_const ε
    exact hφ.1.mul (Real.contDiff_exp.comp harg)
  have hEq : GKEK.GibbsWeightedPhaseTest Uj ε sign φ = ψj := by
    funext x
    by_cases hφx : φ x = 0
    · simp [GKEK.GibbsWeightedPhaseTest, ψj, hφx]
    · have hx : x ∈ tsupport φ := subset_tsupport φ hφx
      have hxq : x.q ∈ Kq := ⟨x, hx, rfl⟩
      have hpot : Uj x.q = Wj x.q := hUjEq x.q hxq
      simp [GKEK.GibbsWeightedPhaseTest, ψj, Uj, Wj, GKEK.ham, hpot]
  have hφC2 : GKEK.IsPhaseC2Test φ :=
    ⟨hφ.1.of_le (by norm_num), hφ.2⟩
  have hsupport := weightedTestsCompactSupport Uj ε hε sign φ hφC2
  refine ⟨?_, hsupport.1⟩
  rw [hEq]
  exact hψj

private theorem weightedTestsEquivalencePhaseApproximation {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (D : Set (GKEK.Phase d))
    (hD : IsOpen D) (hLip : LocallyLipschitzOn (GKEK.Phase.q '' D) U)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ)
    (hφsupport : tsupport φ ⊆ D) (sign : GKEK.GibbsTestSign) :
    ∃ v : ℕ → GKEK.Phase d → ℝ,
      (∀ j, GKEK.IsPhaseTest (v j)) ∧
      (∀ j, tsupport (v j) ⊆ tsupport φ) ∧
      UniformlyConverges v (fun x => φ x *
        Real.exp (sign.exponent * GKEK.ham U x / ε)) := by
  classical
  let ϑ := weightedTestsEquivalenceMollifier (d := d)
  have hϑ := weightedTestsEquivalenceMollifier_spec (d := d)
  have hφC2 : GKEK.IsPhaseC2Test φ :=
    ⟨hφ.1.of_le (by norm_num), hφ.2⟩
  obtain ⟨Nsmooth, hsmooth⟩ := weightedTestsEquivalenceEventualSmooth
    U ε hε D hD hLip φ hφ hφsupport sign
  have hconv := weightedTestsUniformConvergence
    U ε hε D hD hLip ϑ hϑ φ hφC2 hφsupport sign
  let v : ℕ → GKEK.Phase d → ℝ := fun j =>
    GKEK.GibbsWeightedPhaseTest
      (smoothedPotential ϑ U ⟨j + Nsmooth + 1, Nat.succ_pos (j + Nsmooth)⟩)
      ε sign φ
  refine ⟨v, ?_, ?_, ?_⟩
  · intro j
    have hj : Nsmooth ≤ j + Nsmooth := by omega
    simpa [v] using hsmooth (j + Nsmooth) hj
  · intro j
    simpa [v] using (weightedTestsCompactSupport
      (smoothedPotential ϑ U ⟨j + Nsmooth + 1, Nat.succ_pos (j + Nsmooth)⟩)
      ε hε sign φ hφC2).2
  · intro η hη
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (hconv η hη)
    filter_upwards [Filter.eventually_ge_atTop M] with j hj
    intro x
    exact hM (j + Nsmooth) (by omega) x

private theorem weightedTestsEquivalenceEventualSmoothSpacetime {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (_hε : 0 < ε)
    (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D)
    (hLip : LocallyLipschitzOn (GKEK.Phase.q '' (Prod.snd '' D)) U)
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hψsupport : tsupport ψ ⊆ D) (sign : GKEK.GibbsTestSign) :
    ∃ N : ℕ, ∀ j ≥ N,
      GKEK.IsSmoothCompactTimePhaseTest
        (GKEK.GibbsWeightedTest
          (smoothedPotential (weightedTestsEquivalenceMollifier (d := d)) U
            ⟨j + 1, Nat.succ_pos j⟩) ε sign ψ) := by
  classical
  let ϑ := weightedTestsEquivalenceMollifier (d := d)
  have hϑ := weightedTestsEquivalenceMollifier_spec (d := d)
  let D₀ : Set (GKEK.Phase d) := Prod.snd '' D
  have hD₀ : IsOpen D₀ := by
    exact isOpenMap_snd D hD
  have hLip₀ : LocallyLipschitzOn (GKEK.Phase.q '' D₀) U := by
    simpa [D₀] using hLip
  let f : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => z.2.q
  let Kq : Set (GKEK.Pos d) := f '' tsupport ψ
  have hKq : IsCompact Kq := by
    have hf : Continuous f := by
      have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) :=
        WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)
      exact hq.comp continuous_snd
    exact hψ.2.image hf
  have hKqD : Kq ⊆ GKEK.Phase.q '' D₀ := by
    rintro q ⟨z, hz, rfl⟩
    exact ⟨z.2, ⟨z, hψsupport hz, rfl⟩, rfl⟩
  obtain ⟨δ, hδ, N, W, L, hWsmooth, hWapprox, hWgrad⟩ :=
    weightedTestsLocalSmoothPotential U D₀ hD₀ hLip₀ Kq hKq hKqD ϑ hϑ
  refine ⟨N, ?_⟩
  intro j hj
  let Uj : GKEK.Pos d → ℝ := smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
  let Wj : GKEK.Pos d → ℝ := W j
  let ψj : ℝ × GKEK.Phase d → ℝ := fun z =>
    ψ z * Real.exp (sign.exponent * GKEK.ham Wj z.2 / ε)
  have hUjEq : ∀ x ∈ Kq, Uj x = Wj x := by
    intro x hx
    have hthick : x ∈ Metric.thickening (δ / 2) Kq := by
      apply (Metric.mem_thickening_iff_exists_edist_lt Kq x).2
      exact ⟨x, hx, by simp [hδ]⟩
    simpa [Uj, Wj] using hWapprox j hj x hthick
  have hWq : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => Wj z.2.q) := by
    exact (hWsmooth j).comp
      (WithLp.contDiff_ofLp.fst.comp contDiff_snd)
  have hpcoord : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.p) :=
    WithLp.contDiff_ofLp.snd.comp contDiff_snd
  have hp : ContDiff ℝ ∞
      (fun z : ℝ × GKEK.Phase d => ‖z.2.p‖ ^ 2 / 2) :=
    (hpcoord.norm_sq ℝ).div_const 2
  have hham : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => GKEK.ham Wj z.2) := by
    change ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => Wj z.2.q + ‖z.2.p‖ ^ 2 / 2)
    exact hWq.add hp
  have hψj : ContDiff ℝ ∞ ψj := by
    have harg : ContDiff ℝ ∞
        (fun z : ℝ × GKEK.Phase d => sign.exponent * GKEK.ham Wj z.2 / ε) :=
      (hham.const_smul sign.exponent).div_const ε
    exact hψ.1.mul (Real.contDiff_exp.comp harg)
  have hEq : GKEK.GibbsWeightedTest Uj ε sign ψ = ψj := by
    funext z
    by_cases hψz : ψ z = 0
    · simp [GKEK.GibbsWeightedTest, ψj, hψz]
    · have hz : z ∈ tsupport ψ := subset_tsupport ψ hψz
      have hzq : z.2.q ∈ Kq := ⟨z, hz, rfl⟩
      have hpot : Uj z.2.q = Wj z.2.q := hUjEq z.2.q hzq
      simp [GKEK.GibbsWeightedTest, ψj, Uj, Wj, GKEK.ham, hpot]
  have hsupport : Function.support (GKEK.GibbsWeightedTest Uj ε sign ψ) ⊆
      Function.support ψ := by
    intro z hz
    by_contra hψz
    have hzero : ψ z = 0 := by
      by_contra hn
      exact hψz (Function.mem_support.mpr hn)
    exact hz (by simp [GKEK.GibbsWeightedTest, hzero])
  have htsupport : tsupport (GKEK.GibbsWeightedTest Uj ε sign ψ) ⊆ tsupport ψ := by
    change closure (Function.support (GKEK.GibbsWeightedTest Uj ε sign ψ)) ⊆
      closure (Function.support ψ)
    exact closure_mono hsupport
  have hcompact : HasCompactSupport (GKEK.GibbsWeightedTest Uj ε sign ψ) :=
    HasCompactSupport.of_support_subset_isCompact hψ.2
      (hsupport.trans (subset_tsupport ψ))
  change GKEK.IsTest (GKEK.GibbsWeightedTest Uj ε sign ψ)
  refine ⟨?_, hcompact⟩
  rw [hEq]
  exact hψj

private theorem weightedTestsEquivalencePreservesFiniteStripTest {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε)
    (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D)
    (hLip : LocallyLipschitzOn (GKEK.Phase.q '' (Prod.snd '' D)) U)
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : GKEK.IsFiniteStripCauchyTest T ψ)
    (hψD : tsupport ψ ⊆ D) (sign : GKEK.GibbsTestSign) :
    ∃ N : ℕ, ∀ j ≥ N,
      GKEK.IsFiniteStripCauchyTest T
        (GKEK.GibbsWeightedTest
          (smoothedPotential (weightedTestsEquivalenceMollifier (d := d)) U
            ⟨j + 1, Nat.succ_pos j⟩) ε sign ψ) := by
  obtain ⟨N, hN⟩ := weightedTestsEquivalenceEventualSmoothSpacetime
    U ε hε D hD hLip ψ hψ.1 hψD sign
  refine ⟨N, ?_⟩
  intro j hj
  have htest := hN j hj
  let w := GKEK.GibbsWeightedTest
    (smoothedPotential (weightedTestsEquivalenceMollifier (d := d)) U
      ⟨j + 1, Nat.succ_pos j⟩) ε sign ψ
  have hsupport : Function.support w ⊆ Function.support ψ := by
    intro z hz
    by_contra hψz
    have hzero : ψ z = 0 := by
      by_contra hn
      exact hψz (Function.mem_support.mpr hn)
    exact hz (by simp [w, GKEK.GibbsWeightedTest, hzero])
  have hsub : tsupport w ⊆ tsupport ψ := by
    change closure (Function.support w) ⊆ closure (Function.support ψ)
    exact closure_mono hsupport
  refine ⟨htest, ?_⟩
  exact hψ.2.mono_left hsub

private theorem weightedTestsEquivalencePreservesNonnegativeSpacetimeTest
    {d : ℕ} (Uj : GKEK.Pos d → ℝ) (ε : ℝ) (sign : GKEK.GibbsTestSign)
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ∀ z, 0 ≤ ψ z) :
    ∀ z, 0 ≤ GKEK.GibbsWeightedTest Uj ε sign ψ z := by
  intro z
  unfold GKEK.GibbsWeightedTest
  exact mul_nonneg (hψ z) (le_of_lt (Real.exp_pos _))

private theorem weightedTestsEquivalencePreservesNonnegativePhaseTest {d : ℕ}
    (Uj : GKEK.Pos d → ℝ) (ε : ℝ) (sign : GKEK.GibbsTestSign)
    (φ : GKEK.Phase d → ℝ) (hφ : ∀ x, 0 ≤ φ x) :
    ∀ x, 0 ≤ GKEK.GibbsWeightedPhaseTest Uj ε sign φ x := by
  intro x
  unfold GKEK.GibbsWeightedPhaseTest
  exact mul_nonneg (hφ x) (le_of_lt (Real.exp_pos _))

set_option linter.style.haveILetI false in
private theorem weightedTestsEquivalenceIntegralTendstoOnCompact
    {α : Type*} [MeasurableSpace α] [TopologicalSpace α] [T2Space α]
      [OpensMeasurableSpace α]
    (μ : Measure α) (K : Set α) (hK : IsCompact K) (hμK : μ K < ⊤)
    (f : ℕ → α → ℝ) (g : α → ℝ)
    (hf : ∀ n, Continuous (f n)) (hg : Continuous g)
    (hfsupport : ∀ n, tsupport (f n) ⊆ K) (hgsupport : tsupport g ⊆ K)
    (hconv : UniformlyConverges f g) :
    Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  classical
  let μK := μ.restrict K
  have hKmeas : MeasurableSet K := hK.measurableSet
  letI instWeightedTestsEquivalenceFiniteMeasure : IsFiniteMeasure μK :=
    ⟨by simpa [μK] using hμK⟩
  have hrestrict : Tendsto
      (fun n => ∫ x, f n x ∂μK) atTop (𝓝 (∫ x, g x ∂μK)) := by
    have hmeas : ∀ n, AEStronglyMeasurable (f n) μK :=
      fun n => (hf n).aestronglyMeasurable
    have hgBound : ∃ B : ℝ, ∀ x ∈ K, |g x| ≤ B :=
      hK.exists_bound_of_continuousOn hg.continuousOn
    obtain ⟨B, hB⟩ := hgBound
    let C : ℝ := |B| + 1
    have hCnonneg : 0 ≤ C := by dsimp [C]; positivity
    have hbound : ∃ C' : ℝ, ∀ᶠ n in atTop,
        ∀ᵐ x ∂μK, ‖f n x‖ ≤ C' := by
      refine ⟨C, ?_⟩
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hconv 1 (by norm_num))
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      filter_upwards [ae_restrict_mem hKmeas] with x hxK
      have hdiff := hN n hn x
      have hgx : |g x| ≤ B := hB x hxK
      dsimp [C]
      change |f n x| ≤ |B| + 1
      calc
        |f n x| = |(f n x - g x) + g x| := by congr 1; ring
        _ ≤ |f n x - g x| + |g x| := abs_add_le _ _
        _ ≤ |B| + 1 := by
          have hdiff' : |f n x - g x| ≤ 1 := hdiff.le
          have hgx' : |g x| ≤ |B| := hgx.trans (le_abs_self B)
          calc
            |f n x - g x| + |g x| ≤ 1 + |B| := add_le_add hdiff' hgx'
            _ = |B| + 1 := by ring
    have hlimit : ∀ᵐ x ∂μK, Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
      filter_upwards [] with x
      dsimp [UniformlyConverges] at hconv
      apply Metric.tendsto_nhds.mpr
      intro η hη
      filter_upwards [hconv η hη] with n hn
      simpa [Real.dist_eq] using hn x
    exact tendsto_integral_filter_of_norm_le_const
      (Filter.Eventually.of_forall hmeas) hbound hlimit
  have hfull (F : α → ℝ) (hF : tsupport F ⊆ K) :
      ∫ x, F x ∂μ = ∫ x, F x ∂μK := by
    have hFindicator : K.indicator F = F := by
      funext x
      by_cases hx : x ∈ K
      · simp [hx]
      · have hFx : F x = 0 := by
          by_contra hn
          exact hx (hF (subset_tsupport F (Function.mem_support.mpr hn)))
        simp [hx, hFx]
    calc
      ∫ x, F x ∂μ = ∫ x, K.indicator F x ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun x => (congrFun hFindicator x).symm)
      _ = ∫ x in K, F x ∂μ := integral_indicator hKmeas
      _ = ∫ x, F x ∂μK := rfl
  have hfullf : (fun n => ∫ x, f n x ∂μK) =ᶠ[atTop]
      fun n => ∫ x, f n x ∂μ := by
    filter_upwards [] with n
    exact (hfull (f n) (hfsupport n)).symm
  have hfullg : ∫ x, g x ∂μ = ∫ x, g x ∂μK := hfull g hgsupport
  rw [hfullg]
  exact hrestrict.congr' hfullf

private theorem weightedTestsEquivalenceIntegralTendstoAgainstIntegrable
    {α : Type*} [MeasurableSpace α] [TopologicalSpace α] [T2Space α]
      [OpensMeasurableSpace α]
    (μ : Measure α) (K : Set α) (hK : IsCompact K) (u : α → ℝ)
    (hu : Integrable u (μ.restrict K)) (f : ℕ → α → ℝ) (g : α → ℝ)
    (hf : ∀ n, Continuous (f n)) (hg : Continuous g)
    (hconv : UniformlyConverges f g) :
    Tendsto (fun n => ∫ x, u x * f n x ∂(μ.restrict K)) atTop
      (𝓝 (∫ x, u x * g x ∂(μ.restrict K))) := by
  classical
  let μK := μ.restrict K
  have hKmeas : MeasurableSet K := hK.measurableSet
  have hgBound : ∃ B : ℝ, ∀ x ∈ K, |g x| ≤ B :=
    hK.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨B, hB⟩ := hgBound
  let C : ℝ := |B| + 1
  have hCnonneg : 0 ≤ C := by dsimp [C]; positivity
  have hbound : ∀ᶠ n in atTop, ∀ᵐ x ∂μK, ‖f n x‖ ≤ C := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hconv 1 (by norm_num))
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    filter_upwards [ae_restrict_mem hKmeas] with x hx
    have hdiff := hN n hn x
    have hgx : |g x| ≤ B := hB x hx
    dsimp [C]
    change |f n x| ≤ |B| + 1
    calc
      |f n x| = |(f n x - g x) + g x| := by congr 1; ring
      _ ≤ |f n x - g x| + |g x| := abs_add_le _ _
      _ ≤ |B| + 1 := by
        have hdiff' : |f n x - g x| ≤ 1 := hdiff.le
        have hgx' : |g x| ≤ |B| := hgx.trans (le_abs_self B)
        calc
          |f n x - g x| + |g x| ≤ 1 + |B| := add_le_add hdiff' hgx'
          _ = |B| + 1 := by ring
  have hprodMeas : ∀ n, AEStronglyMeasurable (fun x => u x * f n x) μK := by
    intro n
    obtain ⟨Bn, hBn⟩ := hK.exists_bound_of_continuousOn (hf n).continuousOn
    have hfnBound : ∀ᵐ x ∂μK, ‖f n x‖ ≤ |Bn| := by
      filter_upwards [ae_restrict_mem hKmeas] with x hx
      exact (hBn x hx).trans (le_abs_self Bn)
    have hfn : AEStronglyMeasurable (f n) μK := (hf n).aestronglyMeasurable
    exact (hu.mul_bdd hfn hfnBound).aestronglyMeasurable
  have hprodBound : ∀ᶠ n in atTop, ∀ᵐ x ∂μK,
      ‖u x * f n x‖ ≤ C * ‖u x‖ := by
    filter_upwards [hbound] with n hn
    filter_upwards [hn] with x hx
    calc
      ‖u x * f n x‖ = ‖u x‖ * ‖f n x‖ := norm_mul _ _
      _ ≤ ‖u x‖ * C := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      _ = C * ‖u x‖ := by ring
  have hpoint : ∀ᵐ x ∂μK,
      Tendsto (fun n => u x * f n x) atTop (𝓝 (u x * g x)) := by
    filter_upwards [] with x
    apply Metric.tendsto_nhds.mpr
    intro η hη
    have hden : 0 < |u x| + 1 := by positivity
    filter_upwards [hconv (η / (|u x| + 1)) (by positivity)] with n hn
    have hdist : |u x * f n x - u x * g x| =
        |u x| * |f n x - g x| := by rw [← abs_mul]; congr 1; ring
    have hprod : |u x * f n x - u x * g x| < η := by
      rw [hdist]
      calc
      |u x| * |f n x - g x| ≤ |u x| * (η / (|u x| + 1)) :=
        mul_le_mul_of_nonneg_left (hn x).le (abs_nonneg _)
      _ < η := by
        have hdiv : |u x| * (η / (|u x| + 1)) =
            (|u x| * η) / (|u x| + 1) := by ring
        rw [hdiv]
        apply (div_lt_iff₀ hden).2
        have ha : 0 ≤ |u x| := abs_nonneg _
        nlinarith
    simpa [Real.dist_eq] using hprod
  have hboundInt : Integrable (fun x => C * ‖u x‖) μK := hu.norm.const_mul C
  exact tendsto_integral_filter_of_dominated_convergence
    (fun x => C * ‖u x‖) (Filter.Eventually.of_forall hprodMeas)
    hprodBound hboundInt hpoint

private theorem weightedTestsEquivalenceIntegralSubsequenceDCT
    {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (u : α → ℝ) (hu : Integrable u μ)
    (f : ℕ → α → ℝ) (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (C : ℝ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ C)
    (ns : ℕ → ℕ)
    (hpoint : ∀ᵐ x ∂μ, Tendsto (fun n => f (ns n) x) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, u x * f (ns n) x ∂μ) atTop (𝓝 0) := by
  have hmeas : ∀ n, AEStronglyMeasurable (fun x => u x * f (ns n) x) μ := by
    intro n
    exact hu.aestronglyMeasurable.mul (hf (ns n))
  have hbound' : ∀ᶠ n in atTop, ∀ᵐ x ∂μ,
      ‖u x * f (ns n) x‖ ≤ C * ‖u x‖ := by
    filter_upwards [] with n
    filter_upwards [hbound (ns n)] with x hx
    calc
      ‖u x * f (ns n) x‖ = ‖u x‖ * ‖f (ns n) x‖ := norm_mul _ _
      _ ≤ ‖u x‖ * C := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      _ = C * ‖u x‖ := by ring
  have hmajorant : Integrable (fun x => C * ‖u x‖) μ := hu.norm.const_mul C
  have hpoint' : ∀ᵐ x ∂μ,
      Tendsto (fun n => u x * f (ns n) x) atTop (𝓝 (u x * 0)) := by
    filter_upwards [hpoint] with x hx
    exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => u x) atTop (𝓝 (u x))).mul hx
  simpa using tendsto_integral_filter_of_dominated_convergence
    (fun x => C * ‖u x‖) (Filter.Eventually.of_forall hmeas)
    hbound' hmajorant hpoint'

private theorem weightedTestsEquivalenceIntegralTendstoOfSubsequences
    {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (u : α → ℝ) (hu : Integrable u μ)
    (f : ℕ → α → ℝ) (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (C : ℝ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ C)
    (hsub : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop →
      ∃ ms : ℕ → ℕ, Tendsto ms atTop atTop ∧
        ∀ᵐ x ∂μ, Tendsto (fun n => f (ns (ms n)) x) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, u x * f n x ∂μ) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, _hms, hpoint⟩ := hsub ns hns
  refine ⟨ms, ?_⟩
  have hDCT := weightedTestsEquivalenceIntegralSubsequenceDCT μ u hu f hf C hbound
    (fun n => ns (ms n)) hpoint
  simpa [Function.comp_def] using hDCT

private theorem weightedTestsEquivalenceLpSubsequenceAe
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [EDist E]
    (μ : Measure α) (p : ℝ≥0∞) (hp : p ≠ 0)
    (f : ℕ → α → E) (g : α → E)
    (hconv : Tendsto
      (fun n => eLpNorm (fun x => f n x - g x) p μ)
      atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => f (ns n) x) atTop (𝓝 (g x)) := by
  exact (tendstoInMeasure_of_tendsto_eLpNorm hp hconv).exists_seq_tendsto_ae

set_option linter.style.haveILetI false in
private theorem weightedTestsEquivalenceSignedRadonPairingTendsto
    {α : Type*} [MeasurableSpace α] [TopologicalSpace α] [T2Space α]
      [OpensMeasurableSpace α] {D : Set α}
    (σ : GKEK.SignedRadonMeasureOn D) (K : Set α) (hK : IsCompact K)
    (hKD : K ⊆ D) (f : ℕ → α → ℝ) (g : α → ℝ)
    (hf : ∀ n, Continuous (f n)) (hg : Continuous g)
    (hfsupport : ∀ n, tsupport (f n) ⊆ K) (hgsupport : tsupport g ⊆ K)
    (hconv : UniformlyConverges f g) :
    Tendsto (fun n => GKEK.signedRadonPairing σ (f n)) atTop
      (𝓝 (GKEK.signedRadonPairing σ g)) := by
  classical
  let embed : K → {x // x ∈ D} := fun x => ⟨x.1, hKD x.2⟩
  have hembed : Continuous embed :=
    (continuous_subtype_val : Continuous (fun x : K => x.1)).subtype_mk
      (fun x => hKD x.2)
  let Kσ : Set {x // x ∈ D} := Set.range embed
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hKσ : IsCompact Kσ := by
    simpa [Kσ] using (isCompact_univ.image hembed)
  have hKσval (x : {x // x ∈ D}) : x ∈ Kσ ↔ x.1 ∈ K := by
    constructor
    · rintro ⟨y, rfl⟩
      exact y.2
    · intro hx
      refine ⟨⟨x.1, hx⟩, ?_⟩
      apply Subtype.ext
      rfl
  have hpFinite : σ.positive Kσ < ⊤ :=
    σ.positive_regular.toIsFiniteMeasureOnCompacts.lt_top_of_isCompact hKσ
  have hnFinite : σ.negative Kσ < ⊤ :=
    σ.negative_regular.toIsFiniteMeasureOnCompacts.lt_top_of_isCompact hKσ
  let fσ : ℕ → {x // x ∈ D} → ℝ := fun n x => f n x.1
  let gσ : {x // x ∈ D} → ℝ := fun x => g x.1
  have hfσ (n : ℕ) : Continuous (fσ n) := (hf n).comp continuous_subtype_val
  have hgσ : Continuous gσ := hg.comp continuous_subtype_val
  have hfsupportσ (n : ℕ) : tsupport (fσ n) ⊆ Kσ := by
    apply closure_minimal
    · intro x hx
      have hx0 : f n x.1 ≠ 0 := by
        simpa [fσ] using Function.mem_support.mp hx
      exact (hKσval x).2
        (hfsupport n (subset_tsupport (f n) (Function.mem_support.mpr hx0)))
    · exact hKσ.isClosed
  have hgsupportσ : tsupport gσ ⊆ Kσ := by
    apply closure_minimal
    · intro x hx
      have hx0 : g x.1 ≠ 0 := by
        simpa [gσ] using Function.mem_support.mp hx
      exact (hKσval x).2
        (hgsupport (subset_tsupport g (Function.mem_support.mpr hx0)))
    · exact hKσ.isClosed
  have hconvσ : UniformlyConverges fσ gσ := by
    intro δ hδ
    exact (hconv δ hδ).mono fun n hn x => hn x.1
  have hp := weightedTestsEquivalenceIntegralTendstoOnCompact
    σ.positive Kσ hKσ hpFinite fσ gσ hfσ hgσ hfsupportσ hgsupportσ hconvσ
  have hn := weightedTestsEquivalenceIntegralTendstoOnCompact
    σ.negative Kσ hKσ hnFinite fσ gσ hfσ hgσ hfsupportσ hgsupportσ hconvσ
  simpa [GKEK.signedRadonPairing, fσ, gσ] using hp.sub hn

private theorem weightedTestsEquivalencePhaseSourceLimit {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (D : Set (GKEK.Phase d))
    (hD : IsOpen D) (hLip : LocallyLipschitzOn (GKEK.Phase.q '' D) U)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ)
    (hφsupport : tsupport φ ⊆ D) (σ : GKEK.SignedRadonMeasureOn D)
    (sign : GKEK.GibbsTestSign) :
    ∃ v : ℕ → GKEK.Phase d → ℝ,
      (∀ j, GKEK.IsPhaseTest (v j)) ∧
      (∀ j, tsupport (v j) ⊆ tsupport φ) ∧
      UniformlyConverges v (fun x => φ x *
        Real.exp (sign.exponent * GKEK.ham U x / ε)) ∧
      Tendsto (fun j => GKEK.signedRadonPairing σ (v j)) atTop
        (𝓝 (GKEK.signedRadonPairing σ (fun x => φ x *
          Real.exp (sign.exponent * GKEK.ham U x / ε)))) := by
  obtain ⟨v, hv, hvsupport, hconv⟩ := weightedTestsEquivalencePhaseApproximation
    U ε hε D hD hLip φ hφ hφsupport sign
  let g : GKEK.Phase d → ℝ := fun x =>
    φ x * Real.exp (sign.exponent * GKEK.ham U x / ε)
  have htu : TendstoUniformly v g atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro η hη
    simpa [g, Real.dist_eq, abs_sub_comm] using hconv η hη
  have hg : Continuous g := by
    apply htu.continuous
    exact Filter.Frequently.of_forall fun (j : ℕ) => (hv j).1.continuous
  have hgsupport : tsupport g ⊆ tsupport φ := by
    change closure (Function.support g) ⊆ closure (Function.support φ)
    apply closure_mono
    intro x hx
    by_contra hφx
    have hzero : φ x = 0 := by
      by_contra hn
      exact hφx (Function.mem_support.mpr hn)
    have hgzero : g x = 0 := by simp [g, hzero]
    exact (Function.mem_support.mp hx) hgzero
  have hsource := weightedTestsEquivalenceSignedRadonPairingTendsto
    σ (tsupport φ) hφ.2 hφsupport v g
    (fun (j : ℕ) => (hv j).1.continuous) hg hvsupport hgsupport hconv
  exact ⟨v, hv, hvsupport, hconv, by simpa [g] using hsource⟩

private theorem weightedTestsEquivalencePhaseOrdinarySourceLimit {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (D : Set (GKEK.Phase d))
    (hD : IsOpen D) (hLip : LocallyLipschitzOn (GKEK.Phase.q '' D) U)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ)
    (hφsupport : tsupport φ ⊆ D) (σ : GKEK.SignedRadonMeasureOn D) :
    ∃ v : ℕ → GKEK.Phase d → ℝ,
      (∀ j, GKEK.IsPhaseTest (v j)) ∧
      (∀ j, tsupport (v j) ⊆ tsupport φ) ∧
      Tendsto (fun j => GKEK.signedRadonPairing σ
        (fun x => v j x / GKEK.gibbsDensity U ε x)) atTop
        (𝓝 (GKEK.signedRadonPairing σ φ)) := by
  classical
  obtain ⟨v, hv, hvsupport, hconv, _hweightedSource⟩ :=
    weightedTestsEquivalencePhaseSourceLimit U ε hε D hD hLip φ hφ hφsupport σ
      .negativeExponent
  let Kq : Set (GKEK.Pos d) := GKEK.Phase.q '' tsupport φ
  have hKq : IsCompact Kq :=
    hφ.2.image (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d))
  have hKqD : Kq ⊆ GKEK.Phase.q '' D := by
    rintro q ⟨x, hx, rfl⟩
    exact ⟨x, hφsupport hx, rfl⟩
  have hΩ : IsOpen (GKEK.Phase.q '' D) :=
    weightedTestsConfigurationProjectionOpen D hD
  obtain ⟨δ, hδ, hQΩ⟩ := hKq.exists_cthickening_subset_open hΩ hKqD
  let Q : Set (GKEK.Pos d) := Metric.cthickening δ Kq
  have hQcompact : IsCompact Q := hKq.cthickening
  have hQQ : Q ⊆ GKEK.Phase.q '' D := by
    dsimp [Q]
    exact hQΩ
  obtain ⟨W, L, hWlip, hWUQ, _hlocal⟩ :=
    weightedTests_localizePotential U (GKEK.Phase.q '' D) Q hΩ hQcompact hQQ
      hLip (weightedTestsEquivalenceMollifier (d := d))
      (weightedTestsEquivalenceMollifier_spec (d := d)).1.continuous
      (weightedTestsEquivalenceMollifier_spec (d := d)).2.2.2.2.1
  let ρW : GKEK.Phase d → ℝ := GKEK.gibbsDensity W ε
  let f : ℕ → GKEK.Phase d → ℝ := fun j x => v j x / ρW x
  have hρWpos (x : GKEK.Phase d) : 0 < ρW x := by
    simp [ρW, GKEK.gibbsDensity, Real.exp_pos]
  have hρWcont : Continuous (fun x : GKEK.Phase d => ρW x) := by
    have hWcont : Continuous W := hWlip.continuous
    have hqcont : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) :=
      WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)
    have hpcont : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
      WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
    have hham : Continuous (fun x : GKEK.Phase d => W x.q + ‖x.p‖ ^ 2 / 2) :=
      (hWcont.comp hqcont).add (((continuous_norm.comp hpcont).pow 2).div_const 2)
    change Continuous (fun x : GKEK.Phase d =>
      Real.exp (-(W x.q + ‖x.p‖ ^ 2 / 2) / ε))
    exact Real.continuous_exp.comp ((hham.neg.div_const ε))
  have hfcont (j : ℕ) : Continuous (f j) := by
    have hvcont : Continuous (v j) := (hv j).1.continuous
    change Continuous (fun x : GKEK.Phase d => v j x / ρW x)
    exact hvcont.div hρWcont (fun x => (hρWpos x).ne')
  have hρWinvBound : ∃ B : ℝ, ∀ x ∈ tsupport φ, ‖(ρW x)⁻¹‖ ≤ B := by
    have hinvcont : Continuous (fun x => (ρW x)⁻¹) := by
      exact hρWcont.inv₀ (fun x => (hρWpos x).ne')
    obtain ⟨B, hB⟩ := hφ.2.exists_bound_of_continuousOn hinvcont.continuousOn
    refine ⟨B, ?_⟩
    intro x hx
    exact hB x hx
  obtain ⟨B, hB⟩ := hρWinvBound
  let C : ℝ := |B| + 1
  have hCpos : 0 < C := by dsimp [C]; positivity
  have hboundInv (x : GKEK.Phase d) (hx : x ∈ tsupport φ) :
      ‖(ρW x)⁻¹‖ ≤ C := by
    dsimp [C]
    calc
      ‖(ρW x)⁻¹‖ ≤ B := hB x hx
      _ ≤ |B| := le_abs_self B
      _ ≤ |B| + 1 := by linarith
  have hconvF : UniformlyConverges f φ := by
    intro η hη
    let η₀ : ℝ := η / C
    have hη₀ : 0 < η₀ := by dsimp [η₀]; positivity
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hconv η₀ hη₀)
    filter_upwards [Filter.eventually_ge_atTop N] with j hj x
    by_cases hx : x ∈ tsupport φ
    · have hρeq : GKEK.gibbsDensity U ε x = ρW x := by
        have hxq : x.q ∈ Kq := ⟨x, hx, rfl⟩
        have hxQ : x.q ∈ Q := Metric.self_subset_cthickening (δ := δ) Kq hxq
        have hUeq : U x.q = W x.q := hWUQ hxQ
        simp [ρW, GKEK.gibbsDensity, GKEK.ham, hUeq]
      have hdiff :
          |v j x - φ x * Real.exp
              (GKEK.GibbsTestSign.negativeExponent.exponent *
                GKEK.ham U x / ε)| < η₀ := by
        simpa using hN j hj x
      have hlimitValue :
          φ x * Real.exp
              (GKEK.GibbsTestSign.negativeExponent.exponent *
                GKEK.ham U x / ε) =
            φ x * GKEK.gibbsDensity U ε x := by
        simp [GKEK.gibbsDensity, GKEK.GibbsTestSign.exponent, GKEK.ham]
      rw [hlimitValue] at hdiff
      have hInvnorm : 0 < ‖(ρW x)⁻¹‖ :=
        norm_pos_iff.mpr (inv_ne_zero (ne_of_gt (hρWpos x)))
      have hmul :
          |(v j x - φ x * GKEK.gibbsDensity U ε x) * (ρW x)⁻¹| < η := by
          calc
            |(v j x - φ x * GKEK.gibbsDensity U ε x) * (ρW x)⁻¹|
                = |v j x - φ x * GKEK.gibbsDensity U ε x| * ‖(ρW x)⁻¹‖ := by
                    rw [abs_mul, Real.norm_eq_abs]
            _ < η₀ * ‖(ρW x)⁻¹‖ :=
                mul_lt_mul_of_pos_right hdiff hInvnorm
            _ ≤ η₀ * C := mul_le_mul_of_nonneg_left
                (hboundInv x hx) (le_of_lt hη₀)
            _ = η := by dsimp [η₀]; field_simp
      have hEq : f j x - φ x =
          (v j x - φ x * GKEK.gibbsDensity U ε x) * (ρW x)⁻¹ := by
        dsimp [f]
        rw [hρeq]
        field_simp [ne_of_gt (hρWpos x)]
      simpa [Real.norm_eq_abs, hEq] using hmul
    · have hvzero : v j x = 0 := by
        by_contra hne
        exact hx (hvsupport j (subset_tsupport (v j) (Function.mem_support.mpr hne)))
      have hφzero : φ x = 0 := by
        by_contra hne
        exact hx (subset_tsupport φ (Function.mem_support.mpr hne))
      simp [f, hvzero, hφzero, hη]
  have hfSupport (j : ℕ) : tsupport (f j) ⊆ tsupport φ := by
    change closure (Function.support (f j)) ⊆ tsupport φ
    apply closure_minimal
    · intro x hx
      have hvx : v j x ≠ 0 := by
        simpa [f, hρWpos x |>.ne'] using Function.mem_support.mp hx
      exact hvsupport j (subset_tsupport (v j) (Function.mem_support.mpr hvx))
    · exact hφ.2.isClosed
  have hρeqSource (j : ℕ) :
      GKEK.signedRadonPairing σ (fun x => v j x / GKEK.gibbsDensity U ε x) =
        GKEK.signedRadonPairing σ (f j) := by
    unfold GKEK.signedRadonPairing
    congr 1 <;> apply integral_congr_ae
    · filter_upwards with x
      by_cases hx : x.1 ∈ tsupport φ
      · have hxq : x.1.q ∈ Kq := ⟨x.1, hx, rfl⟩
        have hxQ : x.1.q ∈ Q := Metric.self_subset_cthickening (δ := δ) Kq hxq
        have hUeq : U x.1.q = W x.1.q := hWUQ hxQ
        simp [f, ρW, GKEK.gibbsDensity, GKEK.ham, hUeq]
      · have hvzero : v j x.1 = 0 := by
          by_contra hne
          exact hx (hvsupport j (subset_tsupport (v j) (Function.mem_support.mpr hne)))
        simp [f, hvzero]
    · filter_upwards with x
      by_cases hx : x.1 ∈ tsupport φ
      · have hxq : x.1.q ∈ Kq := ⟨x.1, hx, rfl⟩
        have hxQ : x.1.q ∈ Q := Metric.self_subset_cthickening (δ := δ) Kq hxq
        have hUeq : U x.1.q = W x.1.q := hWUQ hxQ
        simp [f, ρW, GKEK.gibbsDensity, GKEK.ham, hUeq]
      · have hvzero : v j x.1 = 0 := by
          by_contra hne
          exact hx (hvsupport j (subset_tsupport (v j) (Function.mem_support.mpr hne)))
        simp [f, hvzero]
  have hlimit := weightedTestsEquivalenceSignedRadonPairingTendsto σ
    (tsupport φ) hφ.2 hφsupport f φ hfcont hφ.1.continuous hfSupport
    (subset_rfl : tsupport φ ⊆ tsupport φ) hconvF
  refine ⟨v, hv, hvsupport, ?_⟩
  simpa only [hρeqSource] using hlimit

private theorem weightedTestsEquivalenceSpacetimeSourceLimit {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D)
    (hLip : LocallyLipschitzOn
      (GKEK.Phase.q '' (Prod.snd '' D)) U)
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hψsupport : tsupport ψ ⊆ D) (σ : GKEK.SignedRadonMeasureOn D)
    (sign : GKEK.GibbsTestSign) :
    ∃ v : ℕ → ℝ × GKEK.Phase d → ℝ,
      (∀ j, GKEK.IsSmoothCompactTimePhaseTest (v j)) ∧
      (∀ j, tsupport (v j) ⊆ tsupport ψ) ∧
      UniformlyConverges v (fun z => ψ z *
        Real.exp (sign.exponent * GKEK.ham U z.2 / ε)) ∧
      Tendsto (fun j => GKEK.signedRadonPairing σ (v j)) atTop
        (𝓝 (GKEK.signedRadonPairing σ (fun z => ψ z *
          Real.exp (sign.exponent * GKEK.ham U z.2 / ε)))) := by
  classical
  let K : Set (ℝ × GKEK.Phase d) := tsupport ψ
  let D₀ : Set (GKEK.Phase d) := Prod.snd '' D
  let Kphase : Set (GKEK.Phase d) := Prod.snd '' K
  let Kq : Set (GKEK.Pos d) := GKEK.Phase.q '' Kphase
  have hD₀ : IsOpen D₀ := isOpenMap_snd D hD
  have hLip₀ : LocallyLipschitzOn (GKEK.Phase.q '' D₀) U := by
    simpa [D₀] using hLip
  have hKphase : IsCompact Kphase := by
    exact hψ.2.image continuous_snd
  have hqcont : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) :=
    WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)
  have hKq : IsCompact Kq := hKphase.image hqcont
  have hKqD : Kq ⊆ GKEK.Phase.q '' D₀ := by
    rintro q ⟨x, hx, rfl⟩
    rcases hx with ⟨z, hz, rfl⟩
    exact ⟨z.2, ⟨z, hψsupport hz, rfl⟩, rfl⟩
  have hΩ : IsOpen (GKEK.Phase.q '' D₀) :=
    weightedTestsConfigurationProjectionOpen D₀ hD₀
  obtain ⟨δ, hδ, hQΩ⟩ := hKq.exists_cthickening_subset_open hΩ hKqD
  let Q : Set (GKEK.Pos d) := Metric.cthickening δ Kq
  have hQcompact : IsCompact Q := hKq.cthickening
  have hQQ : Q ⊆ GKEK.Phase.q '' D₀ := by
    dsimp [Q]
    exact hQΩ
  obtain ⟨W, L, hWlip, hWUQ, _hlocal⟩ :=
    weightedTests_localizePotential U (GKEK.Phase.q '' D₀) Q hΩ hQcompact hQQ
      hLip₀ (weightedTestsEquivalenceMollifier (d := d))
      (weightedTestsEquivalenceMollifier_spec (d := d)).1.continuous
      (weightedTestsEquivalenceMollifier_spec (d := d)).2.2.2.2.1
  let Uj : ℕ → GKEK.Pos d → ℝ := fun j =>
    smoothedPotential (weightedTestsEquivalenceMollifier (d := d)) U
      ⟨j + 1, Nat.succ_pos j⟩
  let g : ℝ × GKEK.Phase d → ℝ := fun z =>
    ψ z * Real.exp (sign.exponent * GKEK.ham W z.2 / ε)
  have hgcont : Continuous g := by
    have hWcont : Continuous W := hWlip.continuous
    have hpcont : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
      WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
    have hham : Continuous (fun z : ℝ × GKEK.Phase d =>
        W z.2.q + ‖z.2.p‖ ^ 2 / 2) :=
      (hWcont.comp (hqcont.comp continuous_snd)).add
        (((continuous_norm.comp (hpcont.comp continuous_snd)).pow 2).div_const 2)
    have harg : Continuous (fun z : ℝ × GKEK.Phase d =>
        sign.exponent * (W z.2.q + ‖z.2.p‖ ^ 2 / 2) / ε) :=
      (hham.const_mul sign.exponent).div_const ε
    change Continuous (fun z : ℝ × GKEK.Phase d =>
      ψ z * Real.exp (sign.exponent * GKEK.ham W z.2 / ε))
    exact hψ.1.continuous.mul (Real.continuous_exp.comp harg)
  have hK : IsCompact K := by
    dsimp [K]
    exact hψ.2
  have hψsupportK : tsupport ψ ⊆ K := subset_rfl
  have hKsupport : ∀ j, tsupport
      (fun z => GKEK.GibbsWeightedTest (Uj j) ε sign ψ z) ⊆ K := by
    intro j
    change closure (Function.support
      (fun z => GKEK.GibbsWeightedTest (Uj j) ε sign ψ z)) ⊆ K
    apply closure_minimal
    · intro z hz
      have hψz : ψ z ≠ 0 := by
        by_contra heq
        have : (fun z => GKEK.GibbsWeightedTest (Uj j) ε sign ψ z) z = 0 := by
          simp [GKEK.GibbsWeightedTest, heq]
        exact (Function.mem_support.mp hz) this
      exact subset_tsupport ψ (Function.mem_support.mpr hψz)
    · exact hψ.2.isClosed
  have hUapprox := weightedTestsSmoothedPotential_uniformOn U D₀ hD₀ hLip₀
    Kq hKq hKqD (weightedTestsEquivalenceMollifier (d := d))
    ⟨(weightedTestsEquivalenceMollifier_spec (d := d)).1,
      (weightedTestsEquivalenceMollifier_spec (d := d)).2.1,
      (weightedTestsEquivalenceMollifier_spec (d := d)).2.2.1,
      (weightedTestsEquivalenceMollifier_spec (d := d)).2.2.2.1,
      (weightedTestsEquivalenceMollifier_spec (d := d)).2.2.2.2.2⟩
  have hUevent : ∀ η : ℝ, 0 < η → ∀ᶠ j : ℕ in atTop,
      ∀ q ∈ Kq, |Uj j q - U q| < η := by
    intro η hη
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hUapprox η hη] with j hj
    intro q hq
    have hdist := hj q hq
    simpa [Uj, dist_eq_norm, Real.norm_eq_abs, abs_sub_comm] using hdist
  have hUeqK (z : ℝ × GKEK.Phase d) (hz : z ∈ K) :
      U z.2.q = W z.2.q := by
    have hq : z.2.q ∈ Kq := ⟨z.2, ⟨z, hz, rfl⟩, rfl⟩
    have hQ : z.2.q ∈ Q := Metric.self_subset_cthickening (δ := δ) Kq hq
    exact hWUQ hQ
  have hgbound : ∃ B : ℝ, ∀ z ∈ K, ‖g z‖ ≤ B :=
    hK.exists_bound_of_continuousOn hgcont.continuousOn
  obtain ⟨B, hB⟩ := hgbound
  have hconvU : UniformlyConverges
      (fun j z => GKEK.GibbsWeightedTest (Uj j) ε sign ψ z) g := by
    intro η hη
    let C : ℝ := |B| + 1
    let ν : ℝ := η / C
    have hν : 0 < ν := by dsimp [ν, C]; positivity
    have hCpos : 0 < C := by dsimp [C]; positivity
    obtain ⟨δexp, hδexp, hExpNear⟩ :=
      (Metric.continuousAt_iff.mp
        (Real.continuous_exp.continuousAt (x := 0))) ν hν
    let c : ℝ := sign.exponent / ε
    let δU : ℝ := δexp / (|c| + 1)
    have hδU : 0 < δU := by dsimp [δU]; positivity
    filter_upwards [hUevent δU hδU] with j hj z
    by_cases hz : z ∈ K
    · have hq : z.2.q ∈ Kq := ⟨z.2, ⟨z, hz, rfl⟩, rfl⟩
      have hUerr := hj z.2.q hq
      have harg :
          |c * (Uj j z.2.q - U z.2.q)| < δexp := by
        calc
          |c * (Uj j z.2.q - U z.2.q)| = |c| * |Uj j z.2.q - U z.2.q| := abs_mul _ _
          _ ≤ |c| * δU := mul_le_mul_of_nonneg_left hUerr.le (abs_nonneg c)
          _ < δexp := by
            dsimp [δU]
            calc
              |c| * (δexp / (|c| + 1)) =
                  δexp * (|c| / (|c| + 1)) := by ring
              _ < δexp := by
                have hfrac : |c| / (|c| + 1) < 1 := by
                  apply (div_lt_one (by positivity)).2
                  nlinarith [abs_nonneg c]
                nlinarith [hδexp, hfrac]
      have hnear : dist
          (c * (Uj j z.2.q - U z.2.q)) 0 < δexp := by
        simpa [dist_eq_norm, Real.norm_eq_abs, abs_sub_comm] using harg
      have hexpNear := hExpNear hnear
      have hexpDiff :
          |Real.exp (c * (Uj j z.2.q - U z.2.q)) - 1| < ν := by
        simpa [dist_eq_norm, Real.norm_eq_abs, Real.exp_zero, abs_sub_comm] using hexpNear
      have hargEq :
          sign.exponent * GKEK.ham (Uj j) z.2 / ε =
            sign.exponent * GKEK.ham W z.2 / ε +
              c * (Uj j z.2.q - U z.2.q) := by
        rw [GKEK.ham, GKEK.ham]
        rw [hUeqK z hz]
        dsimp [c]
        ring
      have hfactor :
          Real.exp (sign.exponent * GKEK.ham (Uj j) z.2 / ε) -
              Real.exp (sign.exponent * GKEK.ham W z.2 / ε) =
            Real.exp (sign.exponent * GKEK.ham W z.2 / ε) *
              (Real.exp (c * (Uj j z.2.q - U z.2.q)) - 1) := by
        rw [hargEq, Real.exp_add]
        ring
      have hfinal :
          |ψ z * Real.exp (sign.exponent * GKEK.ham (Uj j) z.2 / ε) - g z| < η := by
        have hbound : |g z| ≤ C := by
          calc
            |g z| = ‖g z‖ := (Real.norm_eq_abs _).symm
            _ ≤ B := hB z hz
            _ ≤ |B| + 1 := by linarith [le_abs_self B]
        calc
          |ψ z * Real.exp (sign.exponent * GKEK.ham (Uj j) z.2 / ε) - g z|
              = |ψ z * (Real.exp (sign.exponent * GKEK.ham (Uj j) z.2 / ε) -
                  Real.exp (sign.exponent * GKEK.ham W z.2 / ε))| := by
                    simp [g, ← mul_sub]
          _ = |g z| * |Real.exp (c * (Uj j z.2.q - U z.2.q)) - 1| := by
                rw [hfactor, abs_mul, abs_mul]
                simp [g, mul_assoc]
          _ < C * ν := by
              calc
                |g z| * |Real.exp (c * (Uj j z.2.q - U z.2.q)) - 1|
                    ≤ C * |Real.exp (c * (Uj j z.2.q - U z.2.q)) - 1| :=
                      mul_le_mul_of_nonneg_right hbound (abs_nonneg _)
                _ < C * ν := mul_lt_mul_of_pos_left hexpDiff hCpos
          _ = η := by dsimp [ν]; field_simp
      simpa [GKEK.GibbsWeightedTest] using hfinal
    · have hψzero : ψ z = 0 := by
        by_contra hne
        exact hz (subset_tsupport ψ (Function.mem_support.mpr hne))
      have hvzero : GKEK.GibbsWeightedTest (Uj j) ε sign ψ z = 0 := by
        simp [GKEK.GibbsWeightedTest, hψzero]
      have hgzero : g z = 0 := by simp [g, hψzero]
      simp [hvzero, hgzero, hη]
  obtain ⟨N, hN⟩ := weightedTestsEquivalenceEventualSmoothSpacetime
    U ε hε D hD hLip ψ hψ hψsupport sign
  let v : ℕ → ℝ × GKEK.Phase d → ℝ := fun j z =>
    GKEK.GibbsWeightedTest (Uj (j + N)) ε sign ψ z
  have hv (j : ℕ) : GKEK.IsSmoothCompactTimePhaseTest (v j) := by
    simpa [v, Uj] using hN (j + N) (by omega)
  have hvsupport (j : ℕ) : tsupport (v j) ⊆ K := by
    simpa [v, Uj] using hKsupport (j + N)
  have hshift : UniformlyConverges v g := by
    intro η hη
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (hconvU η hη)
    filter_upwards [Filter.eventually_ge_atTop M] with j hj z
    exact hM (j + N) (by omega) z
  have hlimit := weightedTestsEquivalenceSignedRadonPairingTendsto
    σ K hψ.2 hψsupport v g (fun j => (hv j).1.continuous) hgcont
      hvsupport (by
        change closure (Function.support g) ⊆ K
        apply closure_minimal
        · intro z hz
          by_contra hψz
          have hψ0 : ψ z = 0 := by
            by_contra hne
            exact hψz (subset_tsupport ψ (Function.mem_support.mpr hne))
          exact (Function.mem_support.mp hz) (by simp [g, hψ0])
        · exact hψ.2.isClosed) hshift
  have hEqg : g = fun z => ψ z *
      Real.exp (sign.exponent * GKEK.ham U z.2 / ε) := by
    funext z
    by_cases hz : z ∈ K
    · have hham : GKEK.ham W z.2 = GKEK.ham U z.2 := by
        simp [GKEK.ham, hUeqK z hz]
      simp [g, hham]
    · have hψzero : ψ z = 0 := by
        by_contra hne
        exact hz (subset_tsupport ψ (Function.mem_support.mpr hne))
      simp [g, hψzero]
  refine ⟨v, hv, ?_, ?_, ?_⟩
  · intro j
    exact hvsupport j
  · simpa only [hEqg] using hshift
  · simpa only [hEqg] using hlimit

private theorem weightedTestsEquivalenceLapPAsMomentumSum {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ 2 ψ)
    (t : ℝ) (x : GKEK.Phase d) :
    GKEK.lapP ψ (t, x) =
      ∑ i : Fin d,
        GKEK.phaseMomentumPartial
          (GKEK.phaseMomentumPartial (fun y => ψ (t, y)) i) i x := by
  classical
  let f : GKEK.Pos d → ℝ := fun p => ψ (t, GKEK.Phase.mk x.q p)
  let L : GKEK.Pos d →ₗ[ℝ] GKEK.Phase d :=
    (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).symm.toLinearMap.comp
      (LinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))
  let F : GKEK.Pos d → GKEK.Phase d := fun p => GKEK.Phase.mk x.q p
  have hmap (p : GKEK.Pos d) : F p = L p + F 0 := by
    change WithLp.toLp 2 (x.q, p) =
      WithLp.toLp 2 (0, p) + WithLp.toLp 2 (x.q, 0)
    rw [← WithLp.toLp_add]
    congr 1
    ext <;> simp
  let A : GKEK.Pos d →ᵃ[ℝ] GKEK.Phase d := AffineMap.mk' F L 0 (by
    intro p
    simpa [F] using hmap p)
  have hAc : ContDiff ℝ ∞ (A : GKEK.Pos d → GKEK.Phase d) :=
    (⟨A, A.continuous_of_finiteDimensional⟩ :
      GKEK.Pos d →ᴬ[ℝ] GKEK.Phase d).contDiff
  have hf : ContDiff ℝ 2 f := by
    have hcomp : ContDiff ℝ 2 (fun p : GKEK.Pos d => ψ (t, A p)) :=
      hψ.comp (contDiff_const.prodMk (hAc.of_le (by norm_num)))
    simpa [f, A, F] using hcomp
  change Laplacian.laplacian f x.p = _
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp only [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply]
  apply Finset.sum_congr rfl
  intro i hi
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x.p := by
    have hf' : ContDiffAt ℝ 1 (fderiv ℝ f) x.p :=
      hf.contDiffAt.fderiv_right (by norm_num)
    exact hf'.differentiableAt (by norm_num)
  have hcoord : fderiv ℝ (fun p => fderiv ℝ f p e) x.p e =
      fderiv ℝ (fderiv ℝ f) x.p e e := by
    have h := fderiv_clm_apply hdf (differentiableAt_const e)
    simpa using congrArg (fun F : GKEK.Pos d →L[ℝ] ℝ => F e) h
  simpa [GKEK.phaseMomentumPartial, f, e, GKEK.Phase.q,
    GKEK.Phase.p, GKEK.Phase.mk] using hcoord.symm

private theorem weightedTestsEquivalenceLapPAsMomentumSumAtSlice {d : ℕ}
    (ψ : GKEK.Phase d → ℝ) (x : GKEK.Phase d)
    (hψ : ContDiff ℝ 2 (fun p => ψ (GKEK.Phase.mk x.q p))) :
    GKEK.lapP (fun z => ψ z.2) (0, x) =
      ∑ i : Fin d,
        GKEK.phaseMomentumPartial
          (GKEK.phaseMomentumPartial ψ i) i x := by
  classical
  let f : GKEK.Pos d → ℝ := fun p => ψ (GKEK.Phase.mk x.q p)
  have hf : ContDiff ℝ 2 f := by simpa [f] using hψ
  change Laplacian.laplacian f x.p = _
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp only [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply]
  apply Finset.sum_congr rfl
  intro i hi
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x.p := by
    have hf' : ContDiffAt ℝ 1 (fderiv ℝ f) x.p :=
      hf.contDiffAt.fderiv_right (by norm_num)
    exact hf'.differentiableAt (by norm_num)
  have hcoord : fderiv ℝ (fun p => fderiv ℝ f p e) x.p e =
      fderiv ℝ (fderiv ℝ f) x.p e e := by
    have h := fderiv_clm_apply hdf (differentiableAt_const e)
    simpa using congrArg (fun F : GKEK.Pos d →L[ℝ] ℝ => F e) h
  simpa [GKEK.phaseMomentumPartial, f, e, GKEK.Phase.q,
    GKEK.Phase.p, GKEK.Phase.mk] using hcoord.symm

private def weightedTestsEquivalenceMomentumDirection {d : ℕ} (i : Fin d) :
    GKEK.Phase d :=
  GKEK.Phase.mk 0 (EuclideanSpace.single i 1)

private theorem weightedTestsEquivalencePhaseMomentumPartialEqFDeriv {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : ContDiff ℝ 1 φ) (i : Fin d)
    (x : GKEK.Phase d) :
    GKEK.phaseMomentumPartial φ i x =
      fderiv ℝ φ x (weightedTestsEquivalenceMomentumDirection i) := by
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  let f : GKEK.Pos d → GKEK.Phase d := fun p => GKEK.Phase.mk x.q p
  let L : GKEK.Pos d →ₗ[ℝ] GKEK.Phase d :=
    (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).symm.toLinearMap.comp
      (LinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))
  have hmap (p : GKEK.Pos d) : f p = L p + f 0 := by
    change WithLp.toLp 2 (x.q, p) =
      WithLp.toLp 2 (0, p) + WithLp.toLp 2 (x.q, 0)
    rw [← WithLp.toLp_add]
    congr 1
    ext <;> simp
  let A : GKEK.Pos d →ᵃ[ℝ] GKEK.Phase d := AffineMap.mk' f L 0 (by
    intro p
    simpa [f] using hmap p)
  have hAc : ContDiff ℝ 1 (A : GKEK.Pos d → GKEK.Phase d) :=
    (⟨A, A.continuous_of_finiteDimensional⟩ :
      GKEK.Pos d →ᴬ[ℝ] GKEK.Phase d).contDiff
  let pslice : GKEK.Pos d → ℝ := fun p => φ (GKEK.Phase.mk x.q p)
  have hslice : ContDiff ℝ 1 pslice := by
    simpa [Function.comp_def, A, f, pslice] using hφ.comp hAc
  have hpd : DifferentiableAt ℝ pslice x.p :=
    (hslice.differentiable (by norm_num)).differentiableAt
  have hphase : DifferentiableAt ℝ φ x :=
    (hφ.differentiable (by norm_num)).differentiableAt
  have hcoord : HasDerivAt (fun t : ℝ => pslice (x.p + t • e))
      (fderiv ℝ pslice x.p e) 0 := by
    have hline : HasDerivAt (fun t : ℝ => x.p + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.p
    have hpd0 : HasFDerivAt pslice (fderiv ℝ pslice x.p)
        (x.p + (0 : ℝ) • e) := by simpa using hpd.hasFDerivAt
    simpa [Function.comp_def] using hpd0.comp_hasDerivAt 0 hline
  have hphaseLine : HasDerivAt
      (fun t : ℝ => φ (x + t • weightedTestsEquivalenceMomentumDirection i))
      (fderiv ℝ φ x (weightedTestsEquivalenceMomentumDirection i)) 0 :=
    hphase.hasFDerivAt.hasLineDerivAt (weightedTestsEquivalenceMomentumDirection i)
  have hphaseCoord (t : ℝ) :
      GKEK.Phase.mk x.q (x.p + t • e) =
        x + t • weightedTestsEquivalenceMomentumDirection i := by
    apply WithLp.ofLp_injective (p := (2 : ℝ≥0∞))
    apply Prod.ext <;>
      simp [weightedTestsEquivalenceMomentumDirection, GKEK.Phase.mk,
        GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hfun : (fun t : ℝ => pslice (x.p + t • e)) =
      (fun t => φ (x + t • weightedTestsEquivalenceMomentumDirection i)) := by
    funext t
    exact congrArg φ (hphaseCoord t)
  have hline : GKEK.phaseMomentumPartial φ i x =
      lineDeriv ℝ φ x (weightedTestsEquivalenceMomentumDirection i) := by
    rw [GKEK.phaseMomentumPartial]
    change fderiv ℝ pslice x.p e =
      lineDeriv ℝ φ x (weightedTestsEquivalenceMomentumDirection i)
    rw [lineDeriv, ← hfun]
    exact hcoord.deriv.symm
  rw [hline]
  exact hphase.lineDeriv_eq_fderiv

private theorem weightedTestsEquivalencePhaseMomentumPartialContDiff {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    ContDiff ℝ ∞ (GKEK.phaseMomentumPartial φ i) := by
  have hF : ContDiff ℝ ∞
      (fun y : GKEK.Phase d × GKEK.Phase d => fderiv ℝ φ y.1 y.2) :=
    hφ.contDiff_fderiv_apply (m := ∞) (by norm_num)
  have hmap : ContDiff ℝ ∞ (fun x : GKEK.Phase d =>
      (x, weightedTestsEquivalenceMomentumDirection i)) := by fun_prop
  have hright : ContDiff ℝ ∞ (fun x : GKEK.Phase d =>
      fderiv ℝ φ x (weightedTestsEquivalenceMomentumDirection i)) := by
    simpa [Function.comp_def] using hF.comp hmap
  have heq : GKEK.phaseMomentumPartial φ i = fun x =>
      fderiv ℝ φ x (weightedTestsEquivalenceMomentumDirection i) := by
    funext x
    exact weightedTestsEquivalencePhaseMomentumPartialEqFDeriv φ
      (hφ.of_le (by norm_num)) i x
  rw [heq]
  exact hright

private theorem weightedTestsEquivalenceLapPWeightedTestFormula {d : ℕ}
    (W : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (sign : GKEK.GibbsTestSign) (φ : GKEK.Phase d → ℝ)
    (hφ : GKEK.IsPhaseTest φ) (x : GKEK.Phase d) :
    GKEK.lapP
      (fun z => GKEK.GibbsWeightedPhaseTest W ε sign φ z.2) (0, x) =
      ∑ i : Fin d,
        Real.exp (sign.exponent * GKEK.ham W x / ε) *
          (GKEK.phaseMomentumPartial
              (GKEK.phaseMomentumPartial φ i) i x +
            2 * (sign.exponent / ε) *
                GKEK.phaseMomentumPartial φ i x * x.p i +
            (sign.exponent / ε) * φ x +
            (sign.exponent / ε) ^ 2 * φ x * (x.p i) ^ 2) := by
  classical
  let c : ℝ := sign.exponent / ε
  have hφC2 : GKEK.IsPhaseC2Test φ :=
    ⟨hφ.1.of_le (by norm_num), hφ.2⟩
  have hphaseSmooth : ∀ i : Fin d,
      ContDiff ℝ ∞ (GKEK.phaseMomentumPartial φ i) :=
    fun i => weightedTestsEquivalencePhaseMomentumPartialContDiff φ hφ.1 i
  have hαData (i : Fin d) :
      ∃ αi : GKEK.Phase d → ℝ,
        GKEK.IsPhaseC2Test αi ∧
        (∀ y, αi y = GKEK.phaseMomentumPartial φ i y +
          φ y * (c * y.p i)) := by
    let αi : GKEK.Phase d → ℝ := fun y =>
      GKEK.phaseMomentumPartial φ i y + φ y * (c * y.p i)
    have hpcoord : ContDiff ℝ ∞ (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
      change ContDiff ℝ ∞ (fun y : GKEK.Phase d => (WithLp.ofLp y).2)
      exact ((ContinuousLinearMap.snd ℝ (GKEK.Pos d) (GKEK.Pos d)).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).toContinuousLinearMap).contDiff
    have hp : ContDiff ℝ ∞ (fun y : GKEK.Phase d => y.p i) := by
      change ContDiff ℝ ∞ (fun y : GKEK.Phase d => (EuclideanSpace.proj i) y.p)
      exact (EuclideanSpace.proj i).contDiff.comp hpcoord
    have hαi : ContDiff ℝ ∞ αi := by
      dsimp [αi]
      exact (hphaseSmooth i).add (hφ.1.mul (hp.const_smul c))
    have hαiSupport : Function.support αi ⊆ tsupport φ := by
      intro y hy
      by_contra hyS
      have hφzero : φ y = 0 := by
        by_contra hne
        exact hyS (subset_tsupport φ (Function.mem_support.mpr hne))
      have hpartialzero : GKEK.phaseMomentumPartial φ i y = 0 := by
        rw [weightedTestsEquivalencePhaseMomentumPartialEqFDeriv φ
          (hφ.1.of_le (by norm_num)) i y]
        simp [fderiv_of_notMem_tsupport ℝ hyS]
      exact (Function.mem_support.mp hy) (by simp [αi, hφzero, hpartialzero])
    have hcompact : HasCompactSupport αi :=
      HasCompactSupport.of_support_subset_isCompact hφ.2 hαiSupport
    refine ⟨αi, ⟨hαi.of_le (by norm_num), hcompact⟩, ?_⟩
    intro y
    rfl
  have hslice : ContDiff ℝ 2
      (fun p : GKEK.Pos d =>
        GKEK.GibbsWeightedPhaseTest W ε sign φ (GKEK.Phase.mk x.q p)) := by
    have hmk : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) := by
      change ContDiff ℝ ∞
        ((WithLp.prodContinuousLinearEquiv 2 ℝ
          (GKEK.Pos d) (GKEK.Pos d)).symm ∘ fun p => (x.q, p))
      exact ((WithLp.prodContinuousLinearEquiv 2 ℝ
        (GKEK.Pos d) (GKEK.Pos d)).symm.contDiff).comp
          (contDiff_const.prodMk contDiff_id)
    have hφslice : ContDiff ℝ ∞ (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) :=
      hφ.1.comp hmk
    have hinner : ContDiff ℝ ∞ (fun p : GKEK.Pos d => inner ℝ p p) := by
      exact contDiff_inner.comp (contDiff_id.prodMk contDiff_id)
    have hkin : ContDiff ℝ ∞ (fun p : GKEK.Pos d => ‖p‖ ^ 2 / 2) := by
      simpa [real_inner_self_eq_norm_sq] using hinner.div_const (2 : ℝ)
    have hham : ContDiff ℝ ∞
        (fun p : GKEK.Pos d => GKEK.ham W (GKEK.Phase.mk x.q p)) := by
      change ContDiff ℝ ∞ (fun p => W x.q + ‖p‖ ^ 2 / 2)
      exact contDiff_const.add hkin
    have hweight : ContDiff ℝ ∞ (fun p : GKEK.Pos d =>
        Real.exp (sign.exponent *
          GKEK.ham W (GKEK.Phase.mk x.q p) / ε)) := by
      exact Real.contDiff_exp.comp
        ((hham.const_smul sign.exponent).div_const ε)
    have hprod := hφslice.mul hweight
    simpa only [GKEK.GibbsWeightedPhaseTest] using hprod.of_le (by norm_num)
  have hlap := weightedTestsEquivalenceLapPAsMomentumSumAtSlice
    (fun y => GKEK.GibbsWeightedPhaseTest W ε sign φ y) x hslice
  rw [hlap]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨αi, hαi, hαieq⟩ := hαData i
  have hfirstfun : GKEK.phaseMomentumPartial
      (GKEK.GibbsWeightedPhaseTest W ε sign φ) i =
        GKEK.GibbsWeightedPhaseTest W ε sign αi := by
    funext y
    rw [weightedTestsMomentumFormula W ε hε sign φ hφC2 i y]
    simp only [GKEK.GibbsWeightedPhaseTest]
    rw [hαieq y]
  rw [hfirstfun]
  rw [weightedTestsMomentumFormula W ε hε sign αi hαi i x]
  -- The product rule for the momentum coordinate gives the second derivative term.
  have hderiv :
      GKEK.phaseMomentumPartial αi i x =
        GKEK.phaseMomentumPartial
            (GKEK.phaseMomentumPartial φ i) i x +
          c * (GKEK.phaseMomentumPartial φ i x * x.p i + φ x) := by
    let a : GKEK.Phase d → ℝ := GKEK.phaseMomentumPartial φ i
    let b : GKEK.Phase d → ℝ := fun y => c * φ y
    let P : GKEK.Phase d → ℝ := fun y => y.p i
    have ha : DifferentiableAt ℝ a x :=
      (hphaseSmooth i).differentiable (by norm_num) x
    have hφdiff : DifferentiableAt ℝ φ x :=
      (hφ.1.differentiable (by norm_num)).differentiableAt
    have hb : DifferentiableAt ℝ b x := hφdiff.const_mul c
    have hPcont : ContDiff ℝ ∞ P := by
      dsimp [P]
      have hpcoord : ContDiff ℝ ∞ (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
        change ContDiff ℝ ∞ (fun y : GKEK.Phase d => (WithLp.ofLp y).2)
        exact ((ContinuousLinearMap.snd ℝ (GKEK.Pos d) (GKEK.Pos d)).comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).toContinuousLinearMap).contDiff
      change ContDiff ℝ ∞ (fun y : GKEK.Phase d => (EuclideanSpace.proj i) y.p)
      exact (EuclideanSpace.proj i).contDiff.comp hpcoord
    have hP : DifferentiableAt ℝ P x :=
      (hPcont.differentiable (by norm_num)).differentiableAt
    have hsum : αi = fun y => a y + b y * P y := by
      funext y
      rw [hαieq y]
      dsimp [a, b, P]
      ring
    have hderiv' : fderiv ℝ αi x =
        fderiv ℝ a x + fderiv ℝ (b * P) x := by
      rw [hsum]
      exact fderiv_fun_add ha (hb.mul hP)
    have hprod : fderiv ℝ (fun y => b y * P y) x =
        b x • fderiv ℝ P x + P x • fderiv ℝ b x :=
      fderiv_fun_mul hb hP
    have hbpEq : (b * P) = (fun y => b y * P y) := rfl
    have hcoord : fderiv ℝ P x
        (weightedTestsEquivalenceMomentumDirection i) = 1 := by
      let v := weightedTestsEquivalenceMomentumDirection i
      have hline : HasDerivAt (fun t : ℝ => P (x + t • v))
          (fderiv ℝ P x v) 0 := hP.hasFDerivAt.hasLineDerivAt v
      have hlineEq : (fun t : ℝ => P (x + t • v)) =
          (fun t : ℝ => x.p i + t) := by
        funext t
        simp [P, v, weightedTestsEquivalenceMomentumDirection,
          GKEK.Phase.p, GKEK.Phase.mk]
      have hlineOne : HasDerivAt (fun t : ℝ => x.p i + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (x.p i)
      have hUnique := hline.unique (hlineEq ▸ hlineOne)
      simpa [hlineEq] using hUnique
    have hαi1 : ContDiff ℝ 1 αi := hαi.1.of_le (by norm_num)
    have ha1 : ContDiff ℝ 1 a := (hphaseSmooth i).of_le (by norm_num)
    have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by norm_num)
    have hbf : fderiv ℝ b x = c • fderiv ℝ φ x := by
      simpa [b] using fderiv_const_mul hφdiff c
    rw [weightedTestsEquivalencePhaseMomentumPartialEqFDeriv αi hαi1 i x,
        weightedTestsEquivalencePhaseMomentumPartialEqFDeriv a ha1 i x]
    rw [hderiv', hbpEq, hprod]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [weightedTestsEquivalencePhaseMomentumPartialEqFDeriv φ hφ1 i x]
    rw [hcoord, hbf]
    dsimp [b, P]
    simp only [smul_apply]
    ring_nf
  rw [hderiv, hαieq x]
  dsimp [c]
  ring

private theorem weightedTestsEquivalenceLapPWeightedTestInnerFormula {d : ℕ}
    (W : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (sign : GKEK.GibbsTestSign) (φ : GKEK.Phase d → ℝ)
    (hφ : GKEK.IsPhaseTest φ) (x : GKEK.Phase d) :
    GKEK.lapP
        (fun z => GKEK.GibbsWeightedPhaseTest W ε sign φ z.2) (0, x) =
      Real.exp (sign.exponent * GKEK.ham W x / ε) *
        (GKEK.lapP (fun z => φ z.2) (0, x) +
          2 * (sign.exponent / ε) *
            inner ℝ x.p (GKEK.gradP (fun z => φ z.2) (0, x)) +
          (sign.exponent / ε) * (d : ℝ) * φ x +
          (sign.exponent / ε) ^ 2 * φ x * ‖x.p‖ ^ 2) := by
  classical
  let c : ℝ := sign.exponent / ε
  have hraw := weightedTestsEquivalenceLapPWeightedTestFormula W ε hε sign φ hφ x
  have hmk : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) := by
    change ContDiff ℝ ∞
      ((WithLp.prodContinuousLinearEquiv 2 ℝ
        (GKEK.Pos d) (GKEK.Pos d)).symm ∘ fun p => (x.q, p))
    exact ((WithLp.prodContinuousLinearEquiv 2 ℝ
      (GKEK.Pos d) (GKEK.Pos d)).symm.contDiff).comp
        (contDiff_const.prodMk contDiff_id)
  have hφslice : ContDiff ℝ ∞ (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) :=
    hφ.1.comp hmk
  have hlap := weightedTestsEquivalenceLapPAsMomentumSumAtSlice
    φ x (hφslice.of_le (by norm_num))
  have hinner : inner ℝ x.p (GKEK.gradP (fun z => φ z.2) (0, x)) =
      ∑ i : Fin d, x.p i * GKEK.phaseMomentumPartial φ i x := by
    simp only [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i hi
    have hcomponent : GKEK.gradP (fun z => φ z.2) (0, x) i =
        GKEK.phaseMomentumPartial φ i x := by
      change (gradient (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p) i = _
      rw [GKEK.phaseMomentumPartial]
      calc
        (gradient (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p) i =
            inner ℝ (gradient (fun p : GKEK.Pos d =>
              φ (GKEK.Phase.mk x.q p)) x.p) (EuclideanSpace.single i 1) := by
                rw [EuclideanSpace.inner_single_right]
                simp
        _ = fderiv ℝ (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p
              (EuclideanSpace.single i 1) := inner_gradient_left
    rw [hcomponent, Real.inner_apply]
  have hnorm : ‖x.p‖ ^ 2 = ∑ i : Fin d, (x.p i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Real.inner_apply]
    ring
  have hB : 2 * c * (∑ i : Fin d,
      x.p i * GKEK.phaseMomentumPartial φ i x) =
      ∑ i : Fin d, GKEK.phaseMomentumPartial φ i x *
        (2 * (c * x.p i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [c]
    ring
  have hD : c ^ 2 * φ x * (∑ i : Fin d, (x.p i) ^ 2) =
      ∑ i : Fin d, φ x * (c ^ 2 * (x.p i) ^ 2) := by
    calc
      c ^ 2 * φ x * (∑ i : Fin d, (x.p i) ^ 2) =
          (c ^ 2 * φ x) * (∑ i : Fin d, (x.p i) ^ 2) := by ring
      _ = ∑ i : Fin d, (c ^ 2 * φ x) * (x.p i) ^ 2 := by rw [Finset.mul_sum]
      _ = ∑ i : Fin d, φ x * (c ^ 2 * (x.p i) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
  have hconst : c * (d : ℝ) * φ x = ∑ i : Fin d, φ x * c := by
    simp [Finset.sum_const]
    ring
  have hBsum : (∑ i : Fin d,
      2 * c * GKEK.phaseMomentumPartial φ i x * x.p i) =
      ∑ i : Fin d, GKEK.phaseMomentumPartial φ i x * (2 * (c * x.p i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hCsum : (∑ i : Fin d, c * φ x) = ∑ i : Fin d, φ x * c := by
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hDsum : (∑ i : Fin d, c ^ 2 * φ x * (x.p i) ^ 2) =
      ∑ i : Fin d, φ x * (c ^ 2 * (x.p i) ^ 2) := by
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hraw, hlap]
  rw [hinner, hnorm]
  rw [hB, hD, hconst]
  rw [← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_add_distrib]
  rw [hBsum, hCsum, hDsum]

private theorem weightedTestsEquivalenceGradPWeightedTestFormula {d : ℕ}
    (W : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hW : ContDiff ℝ ∞ W)
    (sign : GKEK.GibbsTestSign) (φ : GKEK.Phase d → ℝ)
    (hφ : GKEK.IsPhaseTest φ) (x : GKEK.Phase d) :
    GKEK.gradP (fun z => GKEK.GibbsWeightedPhaseTest W ε sign φ z.2) (0, x) =
      Real.exp (sign.exponent * GKEK.ham W x / ε) •
        (GKEK.gradP (fun z => φ z.2) (0, x) +
          (sign.exponent / ε * φ x) • x.p) := by
  ext i
  have hpartial (ψ : GKEK.Phase d → ℝ) (hψ : ContDiff ℝ 1 ψ) :
      GKEK.gradP (fun z => ψ z.2) (0, x) i =
        GKEK.phaseMomentumPartial ψ i x := by
    change (gradient (fun p : GKEK.Pos d => ψ (GKEK.Phase.mk x.q p)) x.p) i = _
    rw [GKEK.phaseMomentumPartial]
    calc
      (gradient (fun p : GKEK.Pos d => ψ (GKEK.Phase.mk x.q p)) x.p) i =
          inner ℝ (gradient (fun p : GKEK.Pos d => ψ (GKEK.Phase.mk x.q p)) x.p)
            (EuclideanSpace.single i 1) := by
              rw [EuclideanSpace.inner_single_right]
              simp
      _ = fderiv ℝ (fun p : GKEK.Pos d => ψ (GKEK.Phase.mk x.q p)) x.p
            (EuclideanSpace.single i 1) := inner_gradient_left
  have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by norm_num)
  have hweighted1 : ContDiff ℝ 1
      (GKEK.GibbsWeightedPhaseTest W ε sign φ) := by
    have hWq : ContDiff ℝ ∞ (fun y : GKEK.Phase d => W y.q) :=
      hW.comp WithLp.contDiff_ofLp.fst
    have hpcoord : ContDiff ℝ ∞ (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
      WithLp.contDiff_ofLp.snd
    have hinner : ContDiff ℝ ∞ (fun y : GKEK.Phase d => inner ℝ y.p y.p) :=
      contDiff_inner.comp (hpcoord.prodMk hpcoord)
    have hp : ContDiff ℝ ∞ (fun y : GKEK.Phase d => ‖y.p‖ ^ 2 / 2) := by
      simpa [real_inner_self_eq_norm_sq] using hinner.div_const (2 : ℝ)
    have hham : ContDiff ℝ ∞ (fun y : GKEK.Phase d => GKEK.ham W y) := by
      change ContDiff ℝ ∞ (fun y : GKEK.Phase d => W y.q + ‖y.p‖ ^ 2 / 2)
      exact hWq.add hp
    have harg : ContDiff ℝ ∞
        (fun y : GKEK.Phase d => sign.exponent * GKEK.ham W y / ε) :=
      (hham.const_smul sign.exponent).div_const ε
    exact (hφ.1.mul (Real.contDiff_exp.comp harg)).of_le (by norm_num)
  have hweighted := weightedTestsMomentumFormula W ε hε sign φ
    ⟨hφ.1.of_le (by norm_num), hφ.2⟩ i x
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  rw [hpartial _ hweighted1, hpartial _ hφ1, hweighted]
  ring

private theorem weightedTestsEquivalenceGibbsOperatorPositiveFormula {d : ℕ}
    (U W : GKEK.Pos d → ℝ) (γ ε : ℝ) (hε : 0 < ε)
    (hW : ContDiff ℝ ∞ W) (direction : GKEK.KineticOperatorDirection)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (x : GKEK.Phase d) :
    GKEK.gibbsDensity U ε x *
        GKEK.gibbsAdjointTestOperator direction U γ ε
          (fun z => GKEK.GibbsWeightedPhaseTest W ε .positiveExponent φ z.2) (0, x) =
      GKEK.gibbsDensity U ε x * Real.exp (GKEK.ham W x / ε) *
        (GKEK.phaseLebesgueAdjointFor direction U γ ε φ x +
          (match direction with
          | .forward => -1
          | .adjoint => 1) * (φ x / ε) *
            inner ℝ x.p (gradient W x.q - gradient U x.q)) := by
  have hWdiff : DifferentiableAt ℝ W x.q :=
    (hW.differentiable (by norm_num)).differentiableAt
  have hq := GKEK.Internal.Cauchy.gradQ_gibbsWeightedPhaseTest W ε hε
    .positiveExponent φ (hφ.1.of_le (by norm_num)) x hWdiff
  have hp := weightedTestsEquivalenceGradPWeightedTestFormula W ε hε hW
    .positiveExponent φ hφ x
  have hlap := weightedTestsEquivalenceLapPWeightedTestInnerFormula W ε hε
    .positiveExponent φ hφ x
  simp only [GKEK.GibbsWeightedPhaseTest] at hq hp hlap
  cases direction with
  | forward =>
      dsimp [GKEK.gibbsAdjointTestOperator, GKEK.adjOp,
        GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
        GKEK.spatialLebesgueAdjoint, GKEK.GibbsWeightedPhaseTest]
      rw [hq, hp, hlap]
      simp only [GKEK.gibbsDensity, GKEK.ham, GibbsTestSign.exponent,
        inner_add_right, inner_sub_right, inner_add_left, inner_sub_left,
        real_inner_smul_right, real_inner_smul_left]
      field_simp [ne_of_gt hε]
      simp only [real_inner_comm, real_inner_self_eq_norm_sq]
      ring
  | adjoint =>
      dsimp [GKEK.gibbsAdjointTestOperator, GKEK.generator,
        GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
        GKEK.spatialLebesgueAdjointOfAdjOp, GKEK.GibbsWeightedPhaseTest]
      rw [hq, hp, hlap]
      simp only [GKEK.gibbsDensity, GKEK.ham, GibbsTestSign.exponent,
        inner_add_right, inner_sub_right, inner_add_left, inner_sub_left,
        real_inner_smul_right, real_inner_smul_left]
      field_simp [ne_of_gt hε]
      simp only [real_inner_comm, real_inner_self_eq_norm_sq]
      ring

private theorem weightedTestsEquivalenceOrdinaryOperatorNegativeFormula {d : ℕ}
    (U W : GKEK.Pos d → ℝ) (γ ε : ℝ) (hε : 0 < ε)
    (hW : ContDiff ℝ ∞ W) (direction : GKEK.KineticOperatorDirection)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (x : GKEK.Phase d) :
    GKEK.phaseLebesgueAdjointFor direction U γ ε
        (GKEK.GibbsWeightedPhaseTest W ε .negativeExponent φ) x =
      Real.exp (-GKEK.ham W x / ε) *
        (GKEK.gibbsAdjointTestOperator direction U γ ε (fun z => φ z.2) (0, x) +
          (match direction with
          | .forward => 1
          | .adjoint => -1) * (φ x / ε) *
            inner ℝ x.p (gradient W x.q - gradient U x.q)) := by
  have hWdiff : DifferentiableAt ℝ W x.q :=
    (hW.differentiable (by norm_num)).differentiableAt
  have hq := GKEK.Internal.Cauchy.gradQ_gibbsWeightedPhaseTest W ε hε
    .negativeExponent φ (hφ.1.of_le (by norm_num)) x hWdiff
  have hp := weightedTestsEquivalenceGradPWeightedTestFormula W ε hε hW
    .negativeExponent φ hφ x
  have hlap := weightedTestsEquivalenceLapPWeightedTestInnerFormula W ε hε
    .negativeExponent φ hφ x
  simp only [GKEK.GibbsWeightedPhaseTest] at hq hp hlap
  cases direction with
  | forward =>
      dsimp [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
        GKEK.spatialLebesgueAdjoint, GKEK.GibbsWeightedPhaseTest,
        GKEK.gibbsAdjointTestOperator, GKEK.adjOp]
      rw [hq, hp, hlap]
      simp only [GKEK.ham, GibbsTestSign.exponent,
        inner_add_right, inner_sub_right, inner_add_left, inner_sub_left,
        real_inner_smul_right, real_inner_smul_left]
      field_simp [ne_of_gt hε]
      simp only [real_inner_comm, real_inner_self_eq_norm_sq]
      ring

  | adjoint =>
      dsimp [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
        GKEK.spatialLebesgueAdjointOfAdjOp, GKEK.GibbsWeightedPhaseTest,
        GKEK.gibbsAdjointTestOperator, GKEK.generator]
      rw [hq, hp, hlap]
      simp only [GKEK.ham, GibbsTestSign.exponent,
        inner_add_right, inner_sub_right, inner_add_left, inner_sub_left,
        real_inner_smul_right, real_inner_smul_left]
      field_simp [ne_of_gt hε]
      simp only [real_inner_comm, real_inner_self_eq_norm_sq]
      ring

private theorem weightedTestsEquivalenceGibbsIntegralOnCompact {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (D : Set (GKEK.Phase d))
    (hD : IsOpen D) (hLip : LocallyLipschitzOn (GKEK.Phase.q '' D) U)
    (K : Set (GKEK.Phase d)) (hK : IsCompact K) (hKD : K ⊆ D)
    (f : GKEK.Phase d → ℝ) :
    (∫ x in K, f x ∂GKEK.gibbs U ε) =
      ∫ x in K, GKEK.gibbsDensity U ε x * f x ∂volume := by
  classical
  let ϑ := weightedTestsEquivalenceMollifier (d := d)
  have hϑ := weightedTestsEquivalenceMollifier_spec (d := d)
  let Kq : Set (GKEK.Pos d) := GKEK.Phase.q '' K
  have hKq : IsCompact Kq :=
    hK.image (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d))
  have hKqD : Kq ⊆ GKEK.Phase.q '' D := by
    rintro q ⟨x, hx, rfl⟩
    exact ⟨x, hKD hx, rfl⟩
  have hΩ : IsOpen (GKEK.Phase.q '' D) :=
    weightedTestsConfigurationProjectionOpen D hD
  obtain ⟨δ, hδ, hQΩ⟩ := hKq.exists_cthickening_subset_open hΩ hKqD
  let Q : Set (GKEK.Pos d) := Metric.cthickening δ Kq
  have hQcompact : IsCompact Q := by
    dsimp [Q]
    exact hKq.cthickening
  have hQQ : Q ⊆ GKEK.Phase.q '' D := by
    dsimp [Q]
    exact hQΩ
  obtain ⟨W, L, hWlip, hUWQ, _hlocal⟩ :=
    weightedTests_localizePotential U (GKEK.Phase.q '' D) Q hΩ hQcompact hQQ
      hLip ϑ hϑ.1.continuous hϑ.2.2.2.2.1
  have hρeq (x : GKEK.Phase d) (hx : x ∈ K) :
      GKEK.gibbsDensity U ε x = GKEK.gibbsDensity W ε x := by
    have hxq : x.q ∈ Q := by
      dsimp [Q]
      exact Metric.self_subset_cthickening (δ := δ) Kq ⟨x, hx, rfl⟩
    have hUeq : U x.q = W x.q := hUWQ hxq
    simp [GKEK.gibbsDensity, GKEK.ham, hUeq]
  have hWcont : Continuous W := hWlip.continuous
  have hqcont : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) :=
    WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)
  have hpcont : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
    WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
  have hham : Continuous (fun x : GKEK.Phase d => W x.q + ‖x.p‖ ^ 2 / 2) :=
    (hWcont.comp hqcont).add (((continuous_norm.comp hpcont).pow 2).div_const 2)
  have hρW : Continuous (fun x : GKEK.Phase d =>
      GKEK.gibbsDensity W ε x) := by
    change Continuous (fun x : GKEK.Phase d =>
      Real.exp (-(W x.q + ‖x.p‖ ^ 2 / 2) / ε))
    exact Real.continuous_exp.comp (hham.neg.div_const ε)
  have hρWmeas : Measurable (fun x : GKEK.Phase d =>
      ENNReal.ofReal (GKEK.gibbsDensity W ε x)) :=
    hρW.measurable.ennreal_ofReal
  have hρeqAE : (fun x : GKEK.Phase d =>
      ENNReal.ofReal (GKEK.gibbsDensity U ε x)) =ᵐ[volume.restrict K]
      (fun x => ENNReal.ofReal (GKEK.gibbsDensity W ε x)) := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    rw [hρeq x hx]
  have hρUmeas : AEMeasurable (fun x : GKEK.Phase d =>
      ENNReal.ofReal (GKEK.gibbsDensity U ε x)) (volume.restrict K) :=
    (aemeasurable_congr hρeqAE).2 hρWmeas.aemeasurable
  rw [GKEK.gibbs]
  change (∫ x in K, f x ∂volume.withDensity
      (fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x))) = _
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hρUmeas
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)
    f hK.measurableSet]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  have hρpos : 0 < GKEK.gibbsDensity U ε x := by
    simp [GKEK.gibbsDensity, Real.exp_pos]
  change (ENNReal.ofReal (GKEK.gibbsDensity U ε x)).toReal * f x = _
  rw [ENNReal.toReal_ofReal (le_of_lt hρpos)]

private theorem weightedTestsEquivalencePhaseMomentumPartialZeroOutside {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : ContDiff ℝ 1 φ) (i : Fin d)
    (x : GKEK.Phase d) (hx : x ∉ tsupport φ) :
    GKEK.phaseMomentumPartial φ i x = 0 := by
  rw [weightedTestsEquivalencePhaseMomentumPartialEqFDeriv φ hφ i x]
  rw [fderiv_of_notMem_tsupport ℝ hx]
  simp

private theorem weightedTestsEquivalencePhaseMomentumPartialSupport {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : ContDiff ℝ 1 φ) (i : Fin d) :
    tsupport (GKEK.phaseMomentumPartial φ i) ⊆ tsupport φ := by
  change closure (Function.support (GKEK.phaseMomentumPartial φ i)) ⊆ tsupport φ
  apply closure_minimal _ (isClosed_tsupport (f := φ))
  intro x hx
  by_contra hnot
  have hz := weightedTestsEquivalencePhaseMomentumPartialZeroOutside φ hφ i x hnot
  have hne : GKEK.phaseMomentumPartial φ i x ≠ 0 := by
    simpa [Function.mem_support] using hx
  exact hne hz

private theorem weightedTestsEquivalenceGradQZeroOutside {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (x : GKEK.Phase d) (hx : x ∉ tsupport φ) :
    GKEK.gradQ (fun z => φ z.2) (0, x) = 0 := by
  let f : GKEK.Pos d → ℝ := fun q => φ (GKEK.Phase.mk q x.p)
  have hmap : ContDiff ℝ ∞ (fun q : GKEK.Pos d => GKEK.Phase.mk q x.p) := by
    change ContDiff ℝ ∞ (fun q => WithLp.toLp 2 (q, x.p))
    exact WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const)
  have hslice : x.q ∉ tsupport f := by
    intro hq
    have hpull : x.q ∈ (fun q : GKEK.Pos d => GKEK.Phase.mk q x.p) ⁻¹' tsupport φ :=
      tsupport_comp_subset_preimage φ hmap.continuous hq
    have hmk : GKEK.Phase.mk x.q x.p = x := by
      apply WithLp.ofLp_injective
      rfl
    exact hx (by simpa [f, hmk] using hpull)
  have hfd : fderiv ℝ f x.q = 0 := fderiv_of_notMem_tsupport ℝ hslice
  change gradient f x.q = 0
  simp [gradient, hfd]

private theorem weightedTestsEquivalenceGradPZeroOutside {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : ContDiff ℝ 1 φ)
    (x : GKEK.Phase d) (hx : x ∉ tsupport φ) :
    GKEK.gradP (fun z => φ z.2) (0, x) = 0 := by
  ext i
  have hpartial : GKEK.gradP (fun z => φ z.2) (0, x) i =
      GKEK.phaseMomentumPartial φ i x := by
    change (gradient (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p) i = _
    rw [GKEK.phaseMomentumPartial]
    calc
      (gradient (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p) i =
          inner ℝ (gradient (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p)
            (EuclideanSpace.single i 1) := by
              rw [EuclideanSpace.inner_single_right]
              simp
      _ = fderiv ℝ (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p
            (EuclideanSpace.single i 1) := inner_gradient_left
  rw [hpartial]
  exact weightedTestsEquivalencePhaseMomentumPartialZeroOutside φ hφ i x hx

private theorem weightedTestsEquivalenceLapPZeroOutside {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ)
    (x : GKEK.Phase d) (hx : x ∉ tsupport φ) :
    GKEK.lapP (fun z => φ z.2) (0, x) = 0 := by
  have hslice : ContDiff ℝ 2 (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) := by
    have hmap : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) := by
      change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (x.q, p))
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
    exact hφ.1.comp hmap |>.of_le (by norm_num)
  rw [weightedTestsEquivalenceLapPAsMomentumSumAtSlice φ x hslice]
  apply Finset.sum_eq_zero
  intro i hi
  have hpartSmooth : ContDiff ℝ 1 (GKEK.phaseMomentumPartial φ i) :=
    (weightedTestsEquivalencePhaseMomentumPartialContDiff φ hφ.1 i).of_le (by norm_num)
  have hpartSupport := weightedTestsEquivalencePhaseMomentumPartialSupport φ
    (hφ.1.of_le (by norm_num)) i
  have hxpart : x ∉ tsupport (GKEK.phaseMomentumPartial φ i) := by
    intro hmem
    exact hx (hpartSupport hmem)
  exact weightedTestsEquivalencePhaseMomentumPartialZeroOutside
    (GKEK.phaseMomentumPartial φ i) hpartSmooth i x hxpart

private theorem weightedTestsEquivalencePhaseLebesgueAdjointZeroOutside {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (direction : GKEK.KineticOperatorDirection)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ)
    (x : GKEK.Phase d) (hx : x ∉ tsupport φ) :
    GKEK.phaseLebesgueAdjointFor direction U γ ε φ x = 0 := by
  have hφ0 : φ x = 0 := by
    by_contra hne
    exact hx (subset_tsupport φ (Function.mem_support.mpr hne))
  cases direction <;>
    simp [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
      GKEK.spatialLebesgueAdjoint, GKEK.spatialLebesgueAdjointOfAdjOp,
      weightedTestsEquivalenceGradQZeroOutside φ x hx,
      weightedTestsEquivalenceGradPZeroOutside φ (hφ.1.of_le (by norm_num)) x hx,
      weightedTestsEquivalenceLapPZeroOutside φ hφ x hx, hφ0]

private theorem weightedTestsEquivalencePhaseLebesgueAdjointSupport {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (direction : GKEK.KineticOperatorDirection)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    tsupport (GKEK.phaseLebesgueAdjointFor direction U γ ε φ) ⊆ tsupport φ := by
  change closure (Function.support
    (GKEK.phaseLebesgueAdjointFor direction U γ ε φ)) ⊆ tsupport φ
  apply closure_minimal _ (isClosed_tsupport (f := φ))
  intro x hx
  by_contra hnot
  have hz := weightedTestsEquivalencePhaseLebesgueAdjointZeroOutside
    U γ ε direction φ hφ x hnot
  have hne : GKEK.phaseLebesgueAdjointFor direction U γ ε φ x ≠ 0 := by
    simpa [Function.mem_support] using hx
  exact hne hz

private theorem weightedTestsEquivalenceGibbsOperatorZeroOutside {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (direction : GKEK.KineticOperatorDirection)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ)
    (x : GKEK.Phase d) (hx : x ∉ tsupport φ) :
    GKEK.gibbsAdjointTestOperator direction U γ ε
      (fun z => φ z.2) (0, x) = 0 := by
  cases direction <;>
    simp [GKEK.gibbsAdjointTestOperator, GKEK.adjOp, GKEK.generator,
      weightedTestsEquivalenceGradQZeroOutside φ x hx,
      weightedTestsEquivalenceGradPZeroOutside φ (hφ.1.of_le (by norm_num)) x hx,
      weightedTestsEquivalenceLapPZeroOutside φ hφ x hx]

private theorem weightedTestsEquivalenceGibbsOperatorSupport {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (direction : GKEK.KineticOperatorDirection)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    tsupport (fun x => GKEK.gibbsAdjointTestOperator direction U γ ε
      (fun z => φ z.2) (0, x)) ⊆ tsupport φ := by
  change closure (Function.support fun x => GKEK.gibbsAdjointTestOperator
    direction U γ ε (fun z => φ z.2) (0, x)) ⊆ tsupport φ
  apply closure_minimal _ (isClosed_tsupport (f := φ))
  intro x hx
  by_contra hnot
  have hz := weightedTestsEquivalenceGibbsOperatorZeroOutside
    U γ ε direction φ hφ x hnot
  have hne : GKEK.gibbsAdjointTestOperator direction U γ ε
      (fun z => φ z.2) (0, x) ≠ 0 := by
    simpa [Function.mem_support] using hx
  exact hne hz

private theorem weightedTestsEquivalenceNegSupportSubset {E : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [Neg E] [Zero E]
    (f : E → ℝ) : tsupport (fun x => -f x) ⊆ tsupport f := by
  change closure (Function.support (fun x => -f x)) ⊆ tsupport f
  apply closure_minimal _ (isClosed_tsupport (f := f))
  intro x hx
  have hne : f x ≠ 0 := by
    simpa [Function.mem_support] using hx
  exact subset_tsupport f (Function.mem_support.mpr hne)

private theorem weightedTestsEquivalenceOrdinaryPhasePairingCompact {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (D : Set (GKEK.Phase d))
    (hD : IsOpen D) (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (u φ : GKEK.Phase d → ℝ)
    (hφ : GKEK.IsPhaseTest φ) (hφsupport : tsupport φ ⊆ D) :
    GKEK.OrdinaryPhaseTestPairing direction D U γ ε u φ =
      ∫ x in tsupport φ,
        u x * (-GKEK.phaseLebesgueAdjointFor direction U γ ε φ x) ∂volume := by
  unfold GKEK.OrdinaryPhaseTestPairing
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    hD.measurableSet hφsupport
  intro x hx
  have hxnot : x ∉ tsupport φ := hx.2
  have hop := weightedTestsEquivalencePhaseLebesgueAdjointZeroOutside
    U γ ε direction φ hφ x hxnot
  simp [hop]

private theorem weightedTestsEquivalenceGibbsPhasePairingDensity {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (D : Set (GKEK.Phase d))
    (hD : IsOpen D) (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (hLip : LocallyLipschitzOn (GKEK.Phase.q '' D) U)
    (u φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ)
    (hφsupport : tsupport φ ⊆ D) :
    GKEK.GibbsWeightedPhaseTestPairing direction D U γ ε u φ =
      ∫ x in tsupport φ, GKEK.gibbsDensity U ε x *
        (u x * (-GKEK.gibbsAdjointTestOperator direction U γ ε
          (fun z => φ z.2) (0, x))) ∂volume := by
  unfold GKEK.GibbsWeightedPhaseTestPairing
  have hOpSupport := weightedTestsEquivalenceGibbsOperatorSupport
    U γ ε direction φ hφ
  have hneg := weightedTestsEquivalenceNegSupportSubset
    (fun x => GKEK.gibbsAdjointTestOperator direction U γ ε (fun z => φ z.2) (0, x))
  have hprod : tsupport (fun x => u x *
      (-GKEK.gibbsAdjointTestOperator direction U γ ε
        (fun z => φ z.2) (0, x))) ⊆ tsupport φ :=
    (tsupport_mul_subset_right (f := u) (g := fun x =>
      -GKEK.gibbsAdjointTestOperator direction U γ ε (fun z => φ z.2) (0, x))).trans
        (hneg.trans hOpSupport)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet hφsupport]
  · exact weightedTestsEquivalenceGibbsIntegralOnCompact U ε D hD hLip
      (tsupport φ) hφ.2 hφsupport
      (fun x => u x * (-GKEK.gibbsAdjointTestOperator direction U γ ε
        (fun z => φ z.2) (0, x)))
  · intro x hx
    have hnot : x ∉ Function.support (fun x => u x *
        (-GKEK.gibbsAdjointTestOperator direction U γ ε
          (fun z => φ z.2) (0, x))) := by
      intro hmem
      exact hx.2 (hprod (subset_tsupport _ hmem))
    exact Function.notMem_support.mp hnot

private theorem weightedTestsEquivalencePhaseGradientData {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (D : Set (GKEK.Phase d))
    (hD : IsOpen D) (hLip : LocallyLipschitzOn (GKEK.Phase.q '' D) U)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseC2Test φ)
    (hφsupport : tsupport φ ⊆ D) (sign : GKEK.GibbsTestSign) :
    ∃ G : GKEK.Phase d → GKEK.Pos d,
      GKEK.Internal.Cauchy.HasWeakPositionGradientOn D
        (fun x => φ x * Real.exp (sign.exponent * GKEK.ham U x / ε)) G ∧
      ∀ r : ℝ≥0∞, 1 ≤ r → r < ⊤ →
        Tendsto
          (fun j : ℕ => eLpNorm
            (fun x => GKEK.gradQ
              (fun z => GKEK.GibbsWeightedPhaseTest
                (smoothedPotential (weightedTestsEquivalenceMollifier (d := d)) U
                  ⟨j + 1, Nat.succ_pos j⟩) ε sign φ z.2)
              (0, x) - G x)
            r (volume.restrict (tsupport φ))) atTop (𝓝 0) := by
  have hK : IsCompact (tsupport φ) := hφ.2
  have hKD : tsupport φ ⊆ D := hφsupport
  obtain ⟨N, hreg, hval, hfirst, hsecond, hLpFirst, hLpSecond, hbound, hposition⟩ :=
    weightedTestsConvergence U ε hε D hD (tsupport φ) hK hKD hLip
      (weightedTestsEquivalenceMollifier (d := d))
      (weightedTestsEquivalenceMollifier_spec (d := d)) φ hφ hφsupport sign
  exact hposition

private theorem weightedTestsEquivalencePhaseGradientAeSubsequence {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (D : Set (GKEK.Phase d))
    (hD : IsOpen D) (hLip : LocallyLipschitzOn (GKEK.Phase.q '' D) U)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseC2Test φ)
    (hφsupport : tsupport φ ⊆ D) (sign : GKEK.GibbsTestSign) :
    ∃ G : GKEK.Phase d → GKEK.Pos d, ∃ C : ℝ, ∃ N : ℕ, ∃ ns : ℕ → ℕ,
      0 ≤ C ∧ StrictMono ns ∧
      (∀ j ≥ N, ∀ x ∈ tsupport φ,
        ‖GKEK.gradQ
          (fun z => GKEK.GibbsWeightedPhaseTest
            (smoothedPotential (weightedTestsEquivalenceMollifier (d := d)) U
              ⟨j + 1, Nat.succ_pos j⟩) ε sign φ z.2)
          (0, x)‖ ≤ C) ∧
      ∀ᵐ x ∂(volume.restrict (tsupport φ)),
        Tendsto
          (fun n => GKEK.gradQ
            (fun z => GKEK.GibbsWeightedPhaseTest
              (smoothedPotential (weightedTestsEquivalenceMollifier (d := d)) U
                ⟨ns n + 1, Nat.succ_pos (ns n)⟩) ε sign φ z.2)
            (0, x)) atTop (𝓝 (G x)) := by
  obtain ⟨N, hreg, hconv, hfirst, hsecond, hLpFirst, hLpSecond, hbound, hposition⟩ :=
    weightedTestsConvergence U ε hε D hD (tsupport φ) hφ.2 hφsupport hLip
      (weightedTestsEquivalenceMollifier (d := d))
      (weightedTestsEquivalenceMollifier_spec (d := d)) φ hφ hφsupport sign
  rcases hbound with ⟨C, hC, hCbound⟩
  rcases hposition with ⟨G, hGweak, hGLp⟩
  have hLp := hGLp (2 : ℝ≥0∞) (by norm_num) (by norm_num)
  let f : ℕ → GKEK.Phase d → GKEK.Pos d := fun j x =>
    GKEK.gradQ
      (fun z => GKEK.GibbsWeightedPhaseTest
        (smoothedPotential (weightedTestsEquivalenceMollifier (d := d)) U
          ⟨j + 1, Nat.succ_pos j⟩) ε sign φ z.2)
      (0, x)
  obtain ⟨ns, hns, hae⟩ := weightedTestsEquivalenceLpSubsequenceAe
    (μ := volume.restrict (tsupport φ)) (p := (2 : ℝ≥0∞)) (by norm_num)
    f G (by simpa [f] using hLp)
  refine ⟨G, C, N, ns, hC, hns, ?_, ?_⟩
  · intro j hj x hx
    exact hCbound j hj x hx
  · simpa [f] using hae

private theorem weightedTestsEquivalenceGradientsAgreeOnCompactAe {d : ℕ}
    (U W : GKEK.Pos d → ℝ) (Ω Q : Set (GKEK.Pos d))
    (hΩ : IsOpen Ω) (hQΩ : Q ⊆ Ω)
    (hU : LocallyLipschitzOn Ω U) {L : NNReal} (hW : LipschitzWith L W)
    (hUW : EqOn U W Q) (S : Set (GKEK.Phase d)) (hS : IsCompact S)
    (hQnhds : ∀ x ∈ S, Q ∈ 𝓝 x.q)
    (hSq : ∀ x ∈ S, x.q ∈ Q) :
    ∀ᵐ x ∂(volume.restrict S), gradient U x.q = gradient W x.q := by
  classical
  have hUdiff : ∀ᵐ q ∂volume, q ∈ Ω → DifferentiableAt ℝ U q :=
    hU.ae_differentiableAt_of_mem hΩ
  have hWdiff' : ∀ᵐ q ∂volume, q ∈ (Set.univ : Set (GKEK.Pos d)) →
      DifferentiableAt ℝ W q :=
    hW.locallyLipschitz.locallyLipschitzOn.ae_differentiableAt_of_mem isOpen_univ
  have hWdiff : ∀ᵐ q ∂volume, DifferentiableAt ℝ W q := by
    filter_upwards [hWdiff'] with q hq
    exact hq (Set.mem_univ q)
  let e : GKEK.Phase d ≃ₜ GKEK.Pos d × GKEK.Pos d :=
    (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).trans
      (Homeomorph.prodComm (GKEK.Pos d) (GKEK.Pos d))
  have he (x : GKEK.Phase d) : e x = (x.p, x.q) := rfl
  have hePres : MeasurePreserving e volume (volume.prod volume) := by
    change MeasurePreserving
      (fun x : GKEK.Phase d => ((WithLp.ofLp x).2, (WithLp.ofLp x).1))
      volume (volume.prod volume)
    exact MeasureTheory.Measure.measurePreserving_swap.comp
      (WithLp.volume_preserving_ofLp (GKEK.Pos d) (GKEK.Pos d))
  let P : GKEK.Pos d × GKEK.Pos d → Prop := fun z =>
    (z.2 ∈ Ω → DifferentiableAt ℝ U z.2) ∧ DifferentiableAt ℝ W z.2
  have hPmeas : MeasurableSet {z : GKEK.Pos d × GKEK.Pos d | P z} := by
    have hUmeasSet : {q : GKEK.Pos d |
        q ∈ Ω → DifferentiableAt ℝ U q} =
        Ωᶜ ∪ {q : GKEK.Pos d | DifferentiableAt ℝ U q} := by
      ext q
      by_cases hq : q ∈ Ω <;> simp [hq]
    have hUmeas : MeasurableSet {q : GKEK.Pos d |
        q ∈ Ω → DifferentiableAt ℝ U q} := by
      rw [hUmeasSet]
      exact hΩ.measurableSet.compl.union (measurableSet_of_differentiableAt ℝ U)
    have hWmeas : MeasurableSet {q : GKEK.Pos d | DifferentiableAt ℝ W q} :=
      measurableSet_of_differentiableAt ℝ W
    change MeasurableSet
      ((Prod.snd : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d) ⁻¹'
          {q : GKEK.Pos d | q ∈ Ω → DifferentiableAt ℝ U q} ∩
        (Prod.snd : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d) ⁻¹'
          {q : GKEK.Pos d | DifferentiableAt ℝ W q})
    exact (hUmeas.preimage measurable_snd).inter (hWmeas.preimage measurable_snd)
  have hPae : ∀ᵐ z : GKEK.Pos d × GKEK.Pos d ∂(volume.prod volume), P z := by
    rw [Measure.ae_prod_iff_ae_ae hPmeas]
    filter_upwards [] with p
    filter_upwards [hUdiff, hWdiff] with q hUq hWq
    exact ⟨hUq, hWq⟩
  have hphase : ∀ᵐ x : GKEK.Phase d ∂volume,
      (x.q ∈ Ω → DifferentiableAt ℝ U x.q) ∧ DifferentiableAt ℝ W x.q := by
    have hcomp := hePres.quasiMeasurePreserving.ae hPae
    filter_upwards [hcomp] with x hx
    simpa [P, he] using hx
  have hphaseS : ∀ᵐ x ∂(volume.restrict S),
      (x.q ∈ Ω → DifferentiableAt ℝ U x.q) ∧ DifferentiableAt ℝ W x.q :=
    (ae_restrict_iff' hS.measurableSet).2 (hphase.mono fun x hx _ => hx)
  filter_upwards [hphaseS, ae_restrict_mem hS.measurableSet] with x hx hxS
  have hUqx : DifferentiableAt ℝ U x.q := hx.1 (hQΩ (hSq x hxS))
  have hWqx : DifferentiableAt ℝ W x.q := hx.2
  have hEqNhd : U =ᶠ[𝓝 x.q] W := by
    filter_upwards [hQnhds x hxS] with q hq
    exact hUW hq
  have hFDeriv : fderiv ℝ U x.q = fderiv ℝ W x.q :=
    ((hWqx.hasFDerivAt.congr_of_eventuallyEq hEqNhd).unique
      hUqx.hasFDerivAt).symm
  rw [gradient, gradient, hFDeriv]

/-- For item (item:weighted-tests-equivalence), configuration mollification gradients converge in
every finite local `L^r` norm to the a.e. gradient of the locally Lipschitz potential on compact
phase-space sets. -/
theorem weightedTestsEquivalencePotentialGradientLp {d : ℕ}
    (U : GKEK.Pos d → ℝ) (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (hLip : LocallyLipschitzOn (GKEK.Phase.q '' D) U)
    (r : ℝ≥0∞) (hr : 1 ≤ r) (hrTop : r < ⊤)
    (S : Set (GKEK.Phase d)) (hS : IsCompact S) (hSD : S ⊆ D) :
    Tendsto
      (fun j : ℕ => eLpNorm
        (fun x => gradient
          (smoothedPotential (weightedTestsEquivalenceMollifier (d := d)) U
            ⟨j + 1, Nat.succ_pos j⟩) x.q - gradient U x.q)
        r (volume.restrict S)) atTop (𝓝 0) := by
  classical
  let ϑ := weightedTestsEquivalenceMollifier (d := d)
  have hϑ := weightedTestsEquivalenceMollifier_spec (d := d)
  let Kq : Set (GKEK.Pos d) := GKEK.Phase.q '' S
  have hKq : IsCompact Kq := by
    exact hS.image (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d))
  have hKqΩ : Kq ⊆ GKEK.Phase.q '' D := by
    rintro q ⟨x, hx, rfl⟩
    exact ⟨x, hSD hx, rfl⟩
  have hΩ : IsOpen (GKEK.Phase.q '' D) :=
    weightedTestsConfigurationProjectionOpen D hD
  obtain ⟨δ, hδ, hQΩ⟩ := hKq.exists_cthickening_subset_open hΩ hKqΩ
  let Q : Set (GKEK.Pos d) := Metric.cthickening δ Kq
  have hQcompact : IsCompact Q := by
    dsimp [Q]
    exact hKq.cthickening
  have hQQ : Q ⊆ GKEK.Phase.q '' D := by
    dsimp [Q]
    exact hQΩ
  obtain ⟨W, L, hWlip, hWUQ, hlocalEvent⟩ :=
    weightedTests_localizePotential U (GKEK.Phase.q '' D) Q hΩ hQcompact hQQ
      hLip ϑ hϑ.1.continuous hϑ.2.2.2.2.1
  have hWU : LocallyLipschitzOn (GKEK.Phase.q '' D) W := by
    exact hWlip.locallyLipschitz.locallyLipschitzOn
  have hQnhds : ∀ q ∈ Kq, Q ∈ 𝓝 q := by
    intro q hq
    have hball : Metric.ball q δ ⊆ Q := by
      intro y hy
      have hdist : dist y q ≤ δ := hy.le
      exact Metric.mem_cthickening_of_dist_le y q δ Kq hq hdist
    exact Filter.mem_of_superset (Metric.ball_mem_nhds q hδ) hball
  have hgradUeqW : ∀ᵐ x ∂(volume.restrict S),
      gradient U x.q = gradient W x.q :=
    weightedTestsEquivalenceGradientsAgreeOnCompactAe U W (GKEK.Phase.q '' D) Q
      hΩ hQQ hLip hWlip hWUQ S hS
      (by intro x hx; exact hQnhds x.q ⟨x, hx, rfl⟩)
      (by intro x hx; exact Metric.self_subset_cthickening (δ := δ) Kq ⟨x, hx, rfl⟩)
  let Wj : ℕ → GKEK.Pos d → ℝ := fun j => smoothedPotential ϑ W
    ⟨j + 1, Nat.succ_pos j⟩
  have hWjDiff : ∀ j q, DifferentiableAt ℝ (Wj j) q := by
    intro j q
    let A : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
    let ηj : GKEK.Pos d → ℝ := fun y =>
      ((j : ℝ) + 1) ^ d * ϑ (((j : ℝ) + 1) • y)
    have hdata : ContDiff ℝ ∞ ηj ∧ HasCompactSupport ηj ∧
        (∀ y, 0 ≤ ηj y) ∧ (∫ y, ηj y ∂volume) = 1 ∧
          tsupport ηj ⊆ Metric.closedBall 0 (((j : ℝ) + 1)⁻¹) := by
      simpa [ηj] using weightedTestsConvergenceKernel ϑ
        ⟨hϑ.1, hϑ.2.1, hϑ.2.2.1, hϑ.2.2.2.1,
          hϑ.2.2.2.2.1, hϑ.2.2.2.2.2⟩ j
    have hconv := hasGradientAt_lipschitzPotential_convolution W hWlip
      ηj hdata.1 hdata.2.1 q
    have hEq : (fun x : GKEK.Pos d => ∫ y, ηj y * W (x - y) ∂volume) = Wj j := by
      funext x
      simp [ηj, Wj, smoothedPotential, mul_comm, mul_left_comm, mul_assoc]
    have hgrad : HasGradientAt (Wj j)
        (∫ y, ηj y • gradient W (q - y) ∂volume) q := by
      simpa only [hEq] using hconv
    exact hgrad.differentiableAt
  let η : ℕ → GKEK.Pos d → ℝ := fun j y =>
    ((j : ℝ) + 1) ^ d * ϑ (((j : ℝ) + 1) • y)
  let a : ℕ → ℝ := fun j => ((j : ℝ) + 1)⁻¹
  have hkernel (j : ℕ) : ContDiff ℝ ∞ (η j) ∧ HasCompactSupport (η j) ∧
      (∀ y, 0 ≤ η j y) ∧ (∫ y, η j y ∂volume) = 1 ∧
        tsupport (η j) ⊆ Metric.closedBall 0 (a j) := by
    simpa [η, a] using weightedTestsConvergenceKernel ϑ
      ⟨hϑ.1, hϑ.2.1, hϑ.2.2.1, hϑ.2.2.2.1,
        hϑ.2.2.2.2.1, hϑ.2.2.2.2.2⟩ j
  have hηsmooth : ∀ j, ContDiff ℝ ∞ (η j) := fun j => (hkernel j).1
  have hηnonneg : ∀ j y, 0 ≤ η j y := fun j => (hkernel j).2.2.1
  have hηmass : ∀ j, (∫ y, η j y ∂volume) = 1 := fun j => (hkernel j).2.2.2.1
  have hηsupport : ∀ j, tsupport (η j) ⊆ Metric.closedBall 0 (a j) :=
    fun j => (hkernel j).2.2.2.2
  have hapos : ∀ j, 0 < a j := by
    intro j
    dsimp [a]
    positivity
  have ha : Tendsto a atTop (𝓝 0) := by
    have hbase : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop := by
      exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    simpa [a, Function.comp_def] using tendsto_inv_atTop_zero.comp hbase
  have hgradBound (q : GKEK.Pos d) : ‖gradient W q‖ ≤ (L : ℝ) := by
    calc
      ‖gradient W q‖ = ‖fderiv ℝ W q‖ := by
        rw [gradient]
        exact (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.norm_map _
      _ ≤ L := norm_fderiv_le_of_lipschitz ℝ hWlip
  have hgradPotential (j : ℕ) (q : GKEK.Pos d) :
      gradient (Wj j) q = ∫ y, η j y • gradient W (q - y) ∂volume := by
    have hconv := hasGradientAt_lipschitzPotential_convolution W hWlip
      (η j) (hηsmooth j) (hkernel j).2.1 q
    have hfun : (fun x : GKEK.Pos d => ∫ y, η j y * W (x - y) ∂volume) = Wj j := by
      funext x
      simp [Wj, η, smoothedPotential, mul_comm, mul_left_comm, mul_assoc]
    have hgrad : HasGradientAt (Wj j)
        (∫ y, η j y • gradient W (q - y) ∂volume) q := by
      simpa only [hfun] using hconv
    have hderiv : fderiv ℝ (Wj j) q =
        (InnerProductSpace.toDual ℝ (GKEK.Pos d))
          (∫ y, η j y • gradient W (q - y) ∂volume) :=
      hgrad.hasFDerivAt.fderiv
    calc
      gradient (Wj j) q = (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm
          (fderiv ℝ (Wj j) q) := rfl
      _ = (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm
          ((InnerProductSpace.toDual ℝ (GKEK.Pos d))
            (∫ y, η j y • gradient W (q - y) ∂volume)) := by rw [hderiv]
      _ = ∫ y, η j y • gradient W (q - y) ∂volume := by simp
  have hgradLp : Tendsto
      (fun j : ℕ => eLpNorm
        (fun x : GKEK.Phase d => gradient (Wj j) x.q - gradient W x.q)
        r (volume.restrict S)) atTop (𝓝 0) := by
    have hconv := configurationConvolution_tendsto_phase_eLpNorm
      S hS (gradient W) (TauCeti.measurable_gradient W) (L : ℝ) hgradBound
      η a hηsmooth hηnonneg hηmass hηsupport hapos ha r hr hrTop
    have heq : (fun j : ℕ => eLpNorm
        (fun x : GKEK.Phase d => gradient (Wj j) x.q - gradient W x.q)
        r (volume.restrict S)) =ᶠ[atTop]
      (fun j : ℕ => eLpNorm
        (fun x : GKEK.Phase d =>
          (∫ y, η j y • gradient W (x.q - y) ∂volume) - gradient W x.q)
        r (volume.restrict S)) := by
      filter_upwards [] with j
      congr 1
      funext x
      rw [hgradPotential]
    exact hconv.congr' heq.symm
  obtain ⟨Nlocal, hlocal⟩ := Filter.eventually_atTop.1 hlocalEvent
  have hgradEq : ∀ᶠ j : ℕ in atTop, ∀ x ∈ S,
      gradient
        (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) x.q =
      gradient (Wj j) x.q := by
    filter_upwards [Filter.eventually_ge_atTop Nlocal] with j hj x hxS
    have hxq : x.q ∈ Kq := ⟨x, hxS, rfl⟩
    have hxQ : x.q ∈ Q := by
      dsimp [Q]
      exact Metric.self_subset_cthickening (δ := δ) Kq hxq
    have hpot : smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩ =ᶠ[𝓝 x.q] Wj j := by
      filter_upwards [hQnhds x.q hxq] with q hq
      exact hlocal j hj hq
    have hWderiv := hWjDiff j x.q
    have hUHas : HasFDerivAt
        (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩)
        (fderiv ℝ (Wj j) x.q) x.q :=
      hWderiv.hasFDerivAt.congr_of_eventuallyEq hpot
    have hFDeriv : fderiv ℝ
        (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) x.q =
        fderiv ℝ (Wj j) x.q := by
      rw [hUHas.fderiv]
    rw [gradient, gradient, hFDeriv]
  have hLp : Tendsto
      (fun j : ℕ => eLpNorm
        (fun x : GKEK.Phase d =>
          gradient (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) x.q -
            gradient U x.q)
        r (volume.restrict S)) atTop (𝓝 0) := by
    have heq : (fun j : ℕ => eLpNorm
        (fun x : GKEK.Phase d =>
          gradient (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) x.q -
            gradient U x.q)
        r (volume.restrict S)) =ᶠ[atTop]
      (fun j : ℕ => eLpNorm
        (fun x : GKEK.Phase d =>
          gradient (Wj j) x.q - gradient W x.q)
        r (volume.restrict S)) := by
      filter_upwards [hgradEq] with j hj
      apply eLpNorm_congr_ae
      filter_upwards [hgradUeqW, ae_restrict_mem hS.measurableSet] with x hgrad hxS
      rw [hj x hxS, hgrad]
    exact hgradLp.congr' heq.symm
  exact hLp

private theorem weightedTestsEquivalencePotentialGradientAeSubsequence {d : ℕ}
    (U : GKEK.Pos d → ℝ) (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (hLip : LocallyLipschitzOn (GKEK.Phase.q '' D) U)
    (S : Set (GKEK.Phase d)) (hS : IsCompact S) (hSD : S ⊆ D) :
    ∃ N : ℕ, ∃ C : ℝ, ∃ ns : ℕ → ℕ,
      0 ≤ C ∧ StrictMono ns ∧ (∀ n, N ≤ ns n) ∧
      (∀ n x, x ∈ S →
        ‖gradient
          (smoothedPotential (weightedTestsEquivalenceMollifier (d := d)) U
            ⟨ns n + 1, Nat.succ_pos (ns n)⟩) x.q‖ ≤ C) ∧
      ∀ᵐ x ∂(volume.restrict S),
        Tendsto
          (fun n => gradient
            (smoothedPotential (weightedTestsEquivalenceMollifier (d := d)) U
              ⟨ns n + 1, Nat.succ_pos (ns n)⟩) x.q)
          atTop (𝓝 (gradient U x.q)) := by
  classical
  let ϑ := weightedTestsEquivalenceMollifier (d := d)
  have hϑ := weightedTestsEquivalenceMollifier_spec (d := d)
  let Kq : Set (GKEK.Pos d) := GKEK.Phase.q '' S
  have hKq : IsCompact Kq :=
    hS.image (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d))
  have hKqD : Kq ⊆ GKEK.Phase.q '' D := by
    rintro q ⟨x, hx, rfl⟩
    exact ⟨x, hSD hx, rfl⟩
  obtain ⟨δ, hδ, N, W, L, hWsmooth, hWapprox, hWgrad⟩ :=
    weightedTestsLocalSmoothPotential U D hD hLip Kq hKq hKqD ϑ hϑ
  let f : ℕ → GKEK.Phase d → GKEK.Pos d := fun j x => gradient
    (smoothedPotential (weightedTestsEquivalenceMollifier (d := d)) U
      ⟨j + 1, Nat.succ_pos j⟩) x.q
  let g : GKEK.Phase d → GKEK.Pos d := fun x => gradient U x.q
  have hLp := weightedTestsEquivalencePotentialGradientLp U D hD hLip
    (1 : ℝ≥0∞) (by norm_num) (by norm_num) S hS hSD
  obtain ⟨ns, hns, hae⟩ := weightedTestsEquivalenceLpSubsequenceAe
    (μ := volume.restrict S) (p := (1 : ℝ≥0∞)) (by norm_num) f g
    (by simpa [f, g] using hLp)
  let ns' : ℕ → ℕ := fun n => ns (n + N)
  have hns' : StrictMono ns' := by
    intro a b hab
    apply hns
    exact Nat.add_lt_add_right hab N
  have hae' : ∀ᵐ x ∂(volume.restrict S),
      Tendsto
        (fun n => gradient
          (smoothedPotential ϑ U ⟨ns' n + 1, Nat.succ_pos (ns' n)⟩) x.q)
        atTop (𝓝 (gradient U x.q)) := by
    filter_upwards [hae] with x hx
    have ht := hx.comp (tendsto_add_atTop_nat N)
    simpa [f, g, ns', Function.comp_def, Nat.add_assoc] using ht
  refine ⟨N, (L : ℝ), ns', L.property, hns', ?_, ?_, hae'⟩
  · intro n
    dsimp [ns']
    have h₁ : N ≤ n + N := by omega
    have h₂ : n + N ≤ ns (n + N) := by
      simpa using hns.id_le (n + N)
    exact h₁.trans h₂
  · intro n x hx
    have hxq : x.q ∈ Kq := ⟨x, hx, rfl⟩
    have hthick : x.q ∈ Metric.thickening (δ / 2) Kq :=
      Metric.self_subset_thickening (half_pos hδ) Kq hxq
    have hj : N ≤ ns' n := by
      dsimp [ns']
      have h₁ : N ≤ n + N := by omega
      have h₂ : n + N ≤ ns (n + N) := by
        simpa using hns.id_le (n + N)
      exact h₁.trans h₂
    have hpot : smoothedPotential ϑ U ⟨ns' n + 1, Nat.succ_pos (ns' n)⟩ =ᶠ[𝓝 x.q]
        W (ns' n) := by
      filter_upwards [Metric.isOpen_thickening.mem_nhds hthick] with q hq
      exact hWapprox (ns' n) hj q hq
    have hWdiff : DifferentiableAt ℝ (W (ns' n)) x.q :=
      (hWsmooth (ns' n)).differentiable (by norm_num) x.q
    have hUhas : HasFDerivAt
        (smoothedPotential ϑ U ⟨ns' n + 1, Nat.succ_pos (ns' n)⟩)
        (fderiv ℝ (W (ns' n)) x.q) x.q :=
      hWdiff.hasFDerivAt.congr_of_eventuallyEq hpot
    have hgrad : gradient
        (smoothedPotential ϑ U ⟨ns' n + 1, Nat.succ_pos (ns' n)⟩) x.q =
        gradient (W (ns' n)) x.q := by
      rw [gradient, gradient, hUhas.fderiv]
    calc
      _ = ‖gradient (W (ns' n)) x.q‖ := by rw [hgrad]
      _ ≤ (L : ℝ) := hWgrad (ns' n) x.q

private theorem weightedTestsEquivalenceLipschitzKernelApprox
    {d : ℕ} (W : GKEK.Pos d → ℝ) (L : NNReal) (a : ℝ)
    (hW : LipschitzWith L W) (η : GKEK.Pos d → ℝ)
    (hηc : Continuous η) (hηK : HasCompactSupport η)
    (hηnonneg : ∀ y, 0 ≤ η y) (hηmass : (∫ y, η y ∂volume) = 1)
    (hηsupport : tsupport η ⊆ Metric.closedBall 0 a)
    (x : GKEK.Pos d) :
    |(∫ y, η y * W (x - y) ∂volume) - W x| ≤ (L : ℝ) * a := by
  have hWi : Continuous W := hW.continuous
  have hsub : Continuous (fun y : GKEK.Pos d => W (x - y) - W x) := by
    fun_prop
  have hfcont : Continuous (fun y : GKEK.Pos d => η y * (W (x - y) - W x)) :=
    hηc.mul hsub
  have hfsupport : HasCompactSupport
      (fun y : GKEK.Pos d => η y * (W (x - y) - W x)) :=
    HasCompactSupport.mul_right (f := η) (f' := fun y => W (x - y) - W x) hηK
  have hfi : Integrable
      (fun y : GKEK.Pos d => η y * (W (x - y) - W x)) volume :=
    hfcont.integrable_of_hasCompactSupport hfsupport
  have hηi : Integrable η volume := hηc.integrable_of_hasCompactSupport hηK
  have hWshift : Continuous (fun y : GKEK.Pos d => W (x - y)) := by
    exact hWi.comp (continuous_const.sub continuous_id)
  have hconv : Integrable (fun y : GKEK.Pos d => η y * W (x - y)) volume := by
    exact (hηc.mul hWshift).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right (f := η) (f' := fun y => W (x - y)) hηK)
  have hconst : Integrable (fun y : GKEK.Pos d => η y * W x) volume := hηi.mul_const _
  have hintEq : (∫ y, η y * (W (x - y) - W x) ∂volume) =
      ∫ y, (η y * W (x - y) - η y * W x) ∂volume := by
    apply integral_congr_ae
    filter_upwards [] with y
    ring
  have hdiff : (∫ y, η y * W (x - y) ∂volume) - W x =
      ∫ y, η y * (W (x - y) - W x) ∂volume := by
    rw [hintEq, integral_sub hconv hconst, integral_mul_const, hηmass]
    ring
  rw [hdiff]
  have hnorm : ‖∫ y, η y * (W (x - y) - W x) ∂volume‖ ≤
      ∫ y, ‖η y * (W (x - y) - W x)‖ ∂volume :=
    norm_integral_le_integral_norm _
  have hmajor : Integrable (fun y : GKEK.Pos d => η y * ((L : ℝ) * a)) volume :=
    hηi.mul_const _
  have hpoint (y : GKEK.Pos d) :
      ‖η y * (W (x - y) - W x)‖ ≤ η y * ((L : ℝ) * a) := by
    by_cases hy : η y = 0
    · simp [hy]
    have hyts : y ∈ tsupport η := subset_tsupport η (Function.mem_support.mpr hy)
    have hya : ‖y‖ ≤ a := by
      have hball := hηsupport hyts
      simpa [Metric.mem_closedBall, dist_eq_norm] using hball
    have hdiffW : ‖W (x - y) - W x‖ ≤ L * ‖y‖ := by
      simpa [dist_eq_norm, norm_sub_rev] using hW.dist_le_mul (x - y) x
    calc
      ‖η y * (W (x - y) - W x)‖ = η y * ‖W (x - y) - W x‖ := by
        rw [norm_mul, Real.norm_of_nonneg (hηnonneg y)]
      _ ≤ η y * ((L : ℝ) * ‖y‖) := mul_le_mul_of_nonneg_left hdiffW (hηnonneg y)
      _ ≤ η y * ((L : ℝ) * a) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hya L.property) (hηnonneg y)
  have hinterm :
      (∫ y, ‖η y * (W (x - y) - W x)‖ ∂volume) ≤
      ∫ y, η y * ((L : ℝ) * a) ∂volume :=
    integral_mono (hfi.norm) hmajor hpoint
  have hright : (∫ y, η y * ((L : ℝ) * a) ∂volume) = (L : ℝ) * a := by
    rw [integral_mul_const, hηmass]
    ring
  calc
    |∫ y, η y * (W (x - y) - W x) ∂volume| =
        ‖∫ y, η y * (W (x - y) - W x) ∂volume‖ :=
          (Real.norm_eq_abs _).symm
    _ ≤ ∫ y, ‖η y * (W (x - y) - W x)‖ ∂volume := hnorm
    _ ≤ ∫ y, η y * ((L : ℝ) * a) ∂volume := hinterm
    _ = (L : ℝ) * a := hright

private theorem weightedTestsEquivalencePotentialUniformOnCompact {d : ℕ}
    (U : GKEK.Pos d → ℝ) (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (hLip : LocallyLipschitzOn (GKEK.Phase.q '' D) U)
    (S : Set (GKEK.Phase d)) (hS : IsCompact S) (hSD : S ⊆ D) :
    ∀ η > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ x ∈ S,
      |smoothedPotential (weightedTestsEquivalenceMollifier (d := d)) U
          ⟨j + 1, Nat.succ_pos j⟩ x.q - U x.q| < η := by
  classical
  let ϑ := weightedTestsEquivalenceMollifier (d := d)
  have hϑ := weightedTestsEquivalenceMollifier_spec (d := d)
  let Kq : Set (GKEK.Pos d) := GKEK.Phase.q '' S
  have hKq : IsCompact Kq :=
    hS.image (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d))
  have hKqΩ : Kq ⊆ GKEK.Phase.q '' D := by
    rintro q ⟨x, hx, rfl⟩
    exact ⟨x, hSD hx, rfl⟩
  have hΩ : IsOpen (GKEK.Phase.q '' D) :=
    weightedTestsConfigurationProjectionOpen D hD
  obtain ⟨δ, hδ, hQΩ⟩ := hKq.exists_cthickening_subset_open hΩ hKqΩ
  let Q : Set (GKEK.Pos d) := Metric.cthickening δ Kq
  have hQcompact : IsCompact Q := by
    dsimp [Q]
    exact hKq.cthickening
  have hQQ : Q ⊆ GKEK.Phase.q '' D := by
    dsimp [Q]
    exact hQΩ
  obtain ⟨W, L, hWlip, hUWQ, hlocalEvent⟩ :=
    weightedTests_localizePotential U (GKEK.Phase.q '' D) Q hΩ hQcompact hQQ
      hLip ϑ hϑ.1.continuous hϑ.2.2.2.2.1
  obtain ⟨Nlocal, hlocal⟩ := Filter.eventually_atTop.1 hlocalEvent
  let ηj : ℕ → GKEK.Pos d → ℝ := fun j y =>
    ((j : ℝ) + 1) ^ d * ϑ (((j : ℝ) + 1) • y)
  let radius : ℕ → ℝ := fun j => ((j : ℝ) + 1)⁻¹
  have hkernel (j : ℕ) : ContDiff ℝ ∞ (ηj j) ∧ HasCompactSupport (ηj j) ∧
      (∀ y, 0 ≤ ηj j y) ∧ (∫ y, ηj j y ∂volume) = 1 ∧
        tsupport (ηj j) ⊆ Metric.closedBall 0 (radius j) := by
    simpa [ηj, radius] using weightedTestsConvergenceKernel ϑ
      ⟨hϑ.1, hϑ.2.1, hϑ.2.2.1, hϑ.2.2.2.1,
        hϑ.2.2.2.2.1, hϑ.2.2.2.2.2⟩ j
  have hbase : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop := by
    exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hradius : Tendsto radius atTop (𝓝 0) := by
    simpa [radius, Function.comp_def] using tendsto_inv_atTop_zero.comp hbase
  intro η hη
  have herror : Tendsto (fun j : ℕ => (L : ℝ) * radius j) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (L : ℝ))).mul hradius
  have hsmall : ∀ᶠ j : ℕ in atTop, (L : ℝ) * radius j < η :=
    herror.eventually (Iio_mem_nhds hη)
  obtain ⟨Nsmall, hNsmall⟩ := Filter.eventually_atTop.1 hsmall
  refine ⟨max Nlocal Nsmall, ?_⟩
  intro j hj x hx
  have hjlocal : Nlocal ≤ j := le_trans (le_max_left _ _) hj
  have hjsmall : Nsmall ≤ j := le_trans (le_max_right _ _) hj
  have hxq : x.q ∈ Kq := ⟨x, hx, rfl⟩
  have hxQ : x.q ∈ Q := by
    dsimp [Q]
    exact Metric.self_subset_cthickening (δ := δ) Kq hxq
  have hUjEq := hlocal j hjlocal hxQ
  have hUeq := hUWQ hxQ
  have happrox := weightedTestsEquivalenceLipschitzKernelApprox W L (radius j)
    hWlip (ηj j) (hkernel j).1.continuous (hkernel j).2.1
    (hkernel j).2.2.1 (hkernel j).2.2.2.1 (hkernel j).2.2.2.2
    x.q
  have hWint : smoothedPotential ϑ W ⟨j + 1, Nat.succ_pos j⟩ x.q =
      ∫ y, ηj j y * W (x.q - y) ∂volume := by
    simp [smoothedPotential, ηj, mul_comm, mul_left_comm, mul_assoc]
  calc
    |smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩ x.q - U x.q| =
        |smoothedPotential ϑ W ⟨j + 1, Nat.succ_pos j⟩ x.q - W x.q| := by
          rw [hUjEq, hUeq]
    _ = |(∫ y, ηj j y * W (x.q - y) ∂volume) - W x.q| := by rw [hWint]
    _ ≤ (L : ℝ) * radius j := happrox
    _ < η := hNsmall j hjsmall

private theorem weightedTestsEquivalencePotentialGradientAeSubsubsequence {d : ℕ}
    (U : GKEK.Pos d → ℝ) (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (hLip : LocallyLipschitzOn (GKEK.Phase.q '' D) U)
    (S : Set (GKEK.Phase d)) (hS : IsCompact S) (hSD : S ⊆ D)
    (ns : ℕ → ℕ) (hns : Tendsto ns atTop atTop) :
    ∃ ms : ℕ → ℕ, StrictMono ms ∧ Tendsto ms atTop atTop ∧
      ∀ᵐ x ∂(volume.restrict S),
        Tendsto
          (fun m => gradient
            (smoothedPotential (weightedTestsEquivalenceMollifier (d := d)) U
              ⟨ns (ms m) + 1, Nat.succ_pos (ns (ms m))⟩) x.q)
          atTop (𝓝 (gradient U x.q)) := by
  let f : ℕ → GKEK.Phase d → GKEK.Pos d := fun j x => gradient
    (smoothedPotential (weightedTestsEquivalenceMollifier (d := d)) U
      ⟨ns j + 1, Nat.succ_pos (ns j)⟩) x.q
  let g : GKEK.Phase d → GKEK.Pos d := fun x => gradient U x.q
  have hLp := weightedTestsEquivalencePotentialGradientLp U D hD hLip
    (1 : ℝ≥0∞) (by norm_num) (by norm_num) S hS hSD
  have hLpComp : Tendsto
      (fun j => eLpNorm (fun x => f j x - g x) (1 : ℝ≥0∞)
        (volume.restrict S)) atTop (𝓝 0) := by
    simpa [f, g, Function.comp_def] using hLp.comp hns
  obtain ⟨ms, hms, hae⟩ := weightedTestsEquivalenceLpSubsequenceAe
    (μ := volume.restrict S) (p := (1 : ℝ≥0∞)) (by norm_num) f g hLpComp
  refine ⟨ms, hms, hms.tendsto_atTop, ?_⟩
  simpa [f, g] using hae

private theorem weightedTestsEquivalencePotentialGradientBoundOnCompact {d : ℕ}
    (U : GKEK.Pos d → ℝ) (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (hLip : LocallyLipschitzOn (GKEK.Phase.q '' D) U)
    (S : Set (GKEK.Phase d)) (hS : IsCompact S) (hSD : S ⊆ D) :
    ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≥ N, ∀ x ∈ S,
      ‖gradient
        (smoothedPotential (weightedTestsEquivalenceMollifier (d := d)) U
          ⟨j + 1, Nat.succ_pos j⟩) x.q‖ ≤ C := by
  classical
  let ϑ := weightedTestsEquivalenceMollifier (d := d)
  have hϑ := weightedTestsEquivalenceMollifier_spec (d := d)
  let Kq : Set (GKEK.Pos d) := GKEK.Phase.q '' S
  have hKq : IsCompact Kq :=
    hS.image (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d))
  have hKqD : Kq ⊆ GKEK.Phase.q '' D := by
    rintro q ⟨x, hx, rfl⟩
    exact ⟨x, hSD hx, rfl⟩
  obtain ⟨δ, hδ, N, W, L, hWsmooth, hWapprox, hWgrad⟩ :=
    weightedTestsLocalSmoothPotential U D hD hLip Kq hKq hKqD ϑ hϑ
  refine ⟨N, (L : ℝ), L.property, ?_⟩
  intro j hj x hx
  have hxq : x.q ∈ Kq := ⟨x, hx, rfl⟩
  have hthick : x.q ∈ Metric.thickening (δ / 2) Kq :=
    Metric.self_subset_thickening (half_pos hδ) Kq hxq
  have hpot : smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩ =ᶠ[𝓝 x.q] W j := by
    filter_upwards [Metric.isOpen_thickening.mem_nhds hthick] with q hq
    exact hWapprox j hj q hq
  have hWdiff : DifferentiableAt ℝ (W j) x.q :=
    (hWsmooth j).differentiable (by norm_num) x.q
  have hUhas : HasFDerivAt
      (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩)
      (fderiv ℝ (W j) x.q) x.q :=
    hWdiff.hasFDerivAt.congr_of_eventuallyEq hpot
  have hgrad : gradient (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) x.q =
      gradient (W j) x.q := by
    rw [gradient, gradient, hUhas.fderiv]
  calc
    ‖gradient (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) x.q‖ =
        ‖gradient (W j) x.q‖ := by rw [hgrad]
    _ ≤ (L : ℝ) := hWgrad j x.q

private theorem weightedTestsEquivalenceGibbsCoefficientPositive {d : ℕ}
    (U W : GKEK.Pos d → ℝ) (ε : ℝ) (x : GKEK.Phase d) :
    GKEK.gibbsDensity U ε x * Real.exp (GKEK.ham W x / ε) =
      Real.exp ((W x.q - U x.q) / ε) := by
  rw [GKEK.gibbsDensity, ← Real.exp_add]
  congr 1
  simp [GKEK.ham]
  ring

private theorem weightedTestsEquivalenceGibbsCoefficientNegative {d : ℕ}
    (U W : GKEK.Pos d → ℝ) (ε : ℝ) (x : GKEK.Phase d) :
    Real.exp (-GKEK.ham W x / ε) = GKEK.gibbsDensity U ε x *
      Real.exp (-(W x.q - U x.q) / ε) := by
  rw [GKEK.gibbsDensity, ← Real.exp_add]
  congr 1
  simp [GKEK.ham]
  ring

private theorem weightedTestsEquivalenceGradientRepresentativeOnCompact {d : ℕ}
    (U : GKEK.Pos d → ℝ) (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (hLip : LocallyLipschitzOn (GKEK.Phase.q '' D) U)
    (S : Set (GKEK.Phase d)) (hS : IsCompact S) (hSD : S ⊆ D) :
    ∃ W : GKEK.Pos d → ℝ, ∃ L : NNReal, LipschitzWith L W ∧
      ∀ᵐ x ∂(volume.restrict S), gradient U x.q = gradient W x.q := by
  classical
  let ϑ := weightedTestsEquivalenceMollifier (d := d)
  have hϑ := weightedTestsEquivalenceMollifier_spec (d := d)
  let Kq : Set (GKEK.Pos d) := GKEK.Phase.q '' S
  have hKq : IsCompact Kq :=
    hS.image (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d))
  have hKqΩ : Kq ⊆ GKEK.Phase.q '' D := by
    rintro q ⟨x, hx, rfl⟩
    exact ⟨x, hSD hx, rfl⟩
  have hΩ : IsOpen (GKEK.Phase.q '' D) :=
    weightedTestsConfigurationProjectionOpen D hD
  obtain ⟨δ, hδ, hQΩ⟩ := hKq.exists_cthickening_subset_open hΩ hKqΩ
  let Q : Set (GKEK.Pos d) := Metric.cthickening δ Kq
  have hQcompact : IsCompact Q := by
    dsimp [Q]
    exact hKq.cthickening
  have hQQ : Q ⊆ GKEK.Phase.q '' D := by
    dsimp [Q]
    exact hQΩ
  obtain ⟨W, L, hWlip, hUWQ, _hlocal⟩ :=
    weightedTests_localizePotential U (GKEK.Phase.q '' D) Q hΩ hQcompact hQQ
      hLip ϑ hϑ.1.continuous hϑ.2.2.2.2.1
  have hQnhds : ∀ q ∈ Kq, Q ∈ 𝓝 q := by
    intro q hq
    have hball : Metric.ball q δ ⊆ Q := by
      intro y hy
      have hdist : dist y q ≤ δ := hy.le
      exact Metric.mem_cthickening_of_dist_le y q δ Kq hq hdist
    exact Filter.mem_of_superset (Metric.ball_mem_nhds q hδ) hball
  have hgradEq := weightedTestsEquivalenceGradientsAgreeOnCompactAe U W
    (GKEK.Phase.q '' D) Q hΩ hQQ hLip hWlip hUWQ S hS
    (by intro x hx; exact hQnhds x.q ⟨x, hx, rfl⟩)
    (by intro x hx; exact Metric.self_subset_cthickening (δ := δ) Kq ⟨x, hx, rfl⟩)
  exact ⟨W, L, hWlip, hgradEq⟩

private theorem weightedTestsEquivalencePotentialGradientBoundedAeSubsubsequence
    {d : ℕ} (U : GKEK.Pos d → ℝ) (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (hLip : LocallyLipschitzOn (GKEK.Phase.q '' D) U)
    (S : Set (GKEK.Phase d)) (hS : IsCompact S) (hSD : S ⊆ D)
    (ns : ℕ → ℕ) (hns : Tendsto ns atTop atTop) :
    ∃ N : ℕ, ∃ C : ℝ, ∃ ms : ℕ → ℕ,
      0 ≤ C ∧ StrictMono ms ∧ Tendsto ms atTop atTop ∧
      (∀ n, N ≤ ns (ms n)) ∧
      (∀ n x, x ∈ S →
        ‖gradient
          (smoothedPotential (weightedTestsEquivalenceMollifier (d := d)) U
            ⟨ns (ms n) + 1, Nat.succ_pos (ns (ms n))⟩) x.q‖ ≤ C) ∧
      ∀ᵐ x ∂(volume.restrict S),
        Tendsto
          (fun n => gradient
            (smoothedPotential (weightedTestsEquivalenceMollifier (d := d)) U
              ⟨ns (ms n) + 1, Nat.succ_pos (ns (ms n))⟩) x.q)
          atTop (𝓝 (gradient U x.q)) := by
  obtain ⟨N, C, hC, hbound⟩ :=
    weightedTestsEquivalencePotentialGradientBoundOnCompact U D hD hLip S hS hSD
  obtain ⟨ms₀, hms₀, hms₀top, hae⟩ :=
    weightedTestsEquivalencePotentialGradientAeSubsubsequence
      U D hD hLip S hS hSD ns hns
  have hindices : Tendsto (fun n => ns (ms₀ n)) atTop atTop := hns.comp hms₀top
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
    (hindices.eventually (eventually_ge_atTop N))
  let ms : ℕ → ℕ := fun n => ms₀ (n + M)
  have hms : StrictMono ms := by
    intro a b hab
    exact hms₀ (Nat.add_lt_add_right hab M)
  have hmsTop : Tendsto ms atTop atTop := by
    exact hms.tendsto_atTop
  have hindexBound : ∀ n, N ≤ ns (ms n) := by
    intro n
    exact hM (n + M) (by omega)
  have hgradBound : ∀ n x, x ∈ S →
      ‖gradient
        (smoothedPotential (weightedTestsEquivalenceMollifier (d := d)) U
          ⟨ns (ms n) + 1, Nat.succ_pos (ns (ms n))⟩) x.q‖ ≤ C := by
    intro n x hx
    exact hbound (ns (ms n)) (hindexBound n) x hx
  have hae' : ∀ᵐ x ∂(volume.restrict S),
      Tendsto
        (fun n => gradient
          (smoothedPotential (weightedTestsEquivalenceMollifier (d := d)) U
            ⟨ns (ms n) + 1, Nat.succ_pos (ns (ms n))⟩) x.q)
        atTop (𝓝 (gradient U x.q)) := by
    filter_upwards [hae] with x hx
    exact hx.comp (tendsto_add_atTop_nat M)
  exact ⟨N, C, ms, hC, hms, hmsTop, hindexBound, hgradBound, hae'⟩

private def weightedTestsEquivalencePositionDirection {d : ℕ} (i : Fin d) :
    GKEK.Phase d := GKEK.Phase.mk (EuclideanSpace.single i 1) 0

private theorem weightedTestsEquivalenceGradQCoordEqFDeriv {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : ContDiff ℝ 1 φ) (i : Fin d)
    (x : GKEK.Phase d) :
    GKEK.gradQ (fun z => φ z.2) (0, x) i =
      fderiv ℝ φ x (weightedTestsEquivalencePositionDirection i) := by
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  let qslice : GKEK.Pos d → ℝ := fun q => φ (GKEK.Phase.mk q x.p)
  have hslice : ContDiff ℝ 1 qslice := by
    let L : GKEK.Pos d →ₗ[ℝ] GKEK.Phase d :=
      (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).symm.toLinearMap.comp
        (LinearMap.inl ℝ (GKEK.Pos d) (GKEK.Pos d))
    let f : GKEK.Pos d → GKEK.Phase d := fun q => GKEK.Phase.mk q x.p
    have hmap (q : GKEK.Pos d) : f q = L q + f 0 := by
      change WithLp.toLp 2 (q, x.p) =
        WithLp.toLp 2 (q, 0) + WithLp.toLp 2 (0, x.p)
      rw [← WithLp.toLp_add]
      congr 1
      ext <;> simp
    let A : GKEK.Pos d →ᵃ[ℝ] GKEK.Phase d := AffineMap.mk' f L 0 (by
      intro q
      simpa using hmap q)
    have hAc : ContDiff ℝ 1 (A : GKEK.Pos d → GKEK.Phase d) :=
      (⟨A, A.continuous_of_finiteDimensional⟩ :
        GKEK.Pos d →ᴬ[ℝ] GKEK.Phase d).contDiff
    simpa [Function.comp_def, A, f, qslice] using hφ.comp hAc
  have hsliceDiff : DifferentiableAt ℝ qslice x.q :=
    (hslice.differentiable (by norm_num)).differentiableAt
  have hφDiff : DifferentiableAt ℝ φ x :=
    (hφ.differentiable (by norm_num)).differentiableAt
  have hcoord : HasDerivAt (fun t : ℝ => qslice (x.q + t • e))
      (fderiv ℝ qslice x.q e) 0 := by
    have hline : HasDerivAt (fun t : ℝ => x.q + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.q
    have hq0 : HasFDerivAt qslice (fderiv ℝ qslice x.q)
        (x.q + (0 : ℝ) • e) := by simpa using hsliceDiff.hasFDerivAt
    simpa [Function.comp_def] using hq0.comp_hasDerivAt 0 hline
  have hphaseLine : HasDerivAt
      (fun t : ℝ => φ (x + t • weightedTestsEquivalencePositionDirection i))
      (fderiv ℝ φ x (weightedTestsEquivalencePositionDirection i)) 0 :=
    hφDiff.hasFDerivAt.hasLineDerivAt (weightedTestsEquivalencePositionDirection i)
  have hphaseCoord (t : ℝ) :
      GKEK.Phase.mk (x.q + t • e) x.p =
        x + t • weightedTestsEquivalencePositionDirection i := by
    apply WithLp.ofLp_injective
    apply Prod.ext <;>
      simp [weightedTestsEquivalencePositionDirection, GKEK.Phase.mk,
        GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hfun : (fun t : ℝ => qslice (x.q + t • e)) =
      (fun t => φ (x + t • weightedTestsEquivalencePositionDirection i)) := by
    funext t
    exact congrArg φ (hphaseCoord t)
  change gradient qslice x.q i =
    fderiv ℝ φ x (weightedTestsEquivalencePositionDirection i)
  rw [show gradient qslice x.q i = fderiv ℝ qslice x.q e by
    calc
      gradient qslice x.q i = inner ℝ (gradient qslice x.q) e := by
        rw [EuclideanSpace.inner_single_right]
        simp
      _ = fderiv ℝ qslice x.q e := inner_gradient_left]
  calc
    fderiv ℝ qslice x.q e = deriv (fun t : ℝ => qslice (x.q + t • e)) 0 :=
      hcoord.deriv.symm
    _ = deriv (fun t : ℝ => φ (x + t • weightedTestsEquivalencePositionDirection i)) 0 := by
      rw [hfun]
    _ = fderiv ℝ φ x (weightedTestsEquivalencePositionDirection i) := hphaseLine.deriv

private theorem weightedTestsEquivalenceGradQContinuous {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    Continuous (fun x : GKEK.Phase d =>
      GKEK.gradQ (fun z => φ z.2) (0, x)) := by
  have hcoord (i : Fin d) : Continuous (fun x : GKEK.Phase d =>
      GKEK.gradQ (fun z => φ z.2) (0, x) i) := by
    let v := weightedTestsEquivalencePositionDirection i
    have hF : ContDiff ℝ 0 (fun y : GKEK.Phase d × GKEK.Phase d =>
        fderiv ℝ φ y.1 y.2) := hφ.1.contDiff_fderiv_apply (m := 0) (by norm_num)
    have hmap : ContDiff ℝ 0 (fun x : GKEK.Phase d => (x, v)) := by fun_prop
    have hcomp : ContDiff ℝ 0
        (fun x : GKEK.Phase d => fderiv ℝ φ x v) := by
      simpa [Function.comp_def] using hF.comp hmap
    have hEq := weightedTestsEquivalenceGradQCoordEqFDeriv φ
      (hφ.1.of_le (by norm_num)) i
    simpa [v, hEq] using hcomp.continuous
  change Continuous (fun x : GKEK.Phase d =>
    WithLp.toLp (2 : ℝ≥0∞) (fun i : Fin d =>
      GKEK.gradQ (fun z => φ z.2) (0, x) i))
  exact (PiLp.continuous_toLp (p := (2 : ℝ≥0∞))
    (β := fun _ : Fin d => ℝ)).comp (continuous_pi hcoord)

private theorem weightedTestsEquivalenceGradPContinuous {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    Continuous (fun x : GKEK.Phase d =>
      GKEK.gradP (fun z => φ z.2) (0, x)) := by
  have hcoord (i : Fin d) : Continuous (fun x : GKEK.Phase d =>
      GKEK.gradP (fun z => φ z.2) (0, x) i) := by
    have hpart := weightedTestsEquivalencePhaseMomentumPartialContDiff φ hφ.1 i
    have heq : (fun x : GKEK.Phase d =>
        GKEK.gradP (fun z => φ z.2) (0, x) i) =
        GKEK.phaseMomentumPartial φ i := by
      funext x
      change (gradient (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p) i = _
      rw [GKEK.phaseMomentumPartial]
      calc
        (gradient (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p) i =
            inner ℝ (gradient (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p)
              (EuclideanSpace.single i 1) := by
                rw [EuclideanSpace.inner_single_right]
                simp
        _ = fderiv ℝ (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p
              (EuclideanSpace.single i 1) := inner_gradient_left
    rw [heq]
    exact hpart.continuous
  change Continuous (fun x : GKEK.Phase d =>
    WithLp.toLp (2 : ℝ≥0∞) (fun i : Fin d =>
      GKEK.gradP (fun z => φ z.2) (0, x) i))
  exact (PiLp.continuous_toLp (p := (2 : ℝ≥0∞))
    (β := fun _ : Fin d => ℝ)).comp (continuous_pi hcoord)

private theorem weightedTestsEquivalenceLapPContinuous {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    Continuous (fun x : GKEK.Phase d =>
      GKEK.lapP (fun z => φ z.2) (0, x)) := by
  have hpartial (i : Fin d) : GKEK.IsPhaseTest (GKEK.phaseMomentumPartial φ i) := by
    refine ⟨weightedTestsEquivalencePhaseMomentumPartialContDiff φ hφ.1 i, ?_⟩
    exact hφ.2.of_isClosed_subset (isClosed_tsupport _)
      (weightedTestsEquivalencePhaseMomentumPartialSupport φ (hφ.1.of_le (by norm_num)) i)
  have hsum : Continuous (fun x : GKEK.Phase d =>
      ∑ i : Fin d,
        GKEK.phaseMomentumPartial
          (GKEK.phaseMomentumPartial φ i) i x) := by
    apply continuous_finsetSum
    intro i hi
    exact weightedTestsEquivalencePhaseMomentumPartialContDiff
      (GKEK.phaseMomentumPartial φ i) (hpartial i).1 i |>.continuous
  have hEq : (fun x : GKEK.Phase d =>
      GKEK.lapP (fun z => φ z.2) (0, x)) =
      fun x => ∑ i : Fin d,
        GKEK.phaseMomentumPartial
          (GKEK.phaseMomentumPartial φ i) i x := by
    funext x
    exact weightedTestsEquivalenceLapPAsMomentumSum (fun z => φ z.2)
      ((hφ.1.comp contDiff_snd).of_le (by norm_num)) 0 x
  rw [hEq]
  exact hsum

private theorem weightedTestsEquivalenceContinuousNormBoundOnCompact
    {E F : Type*} [PseudoMetricSpace E] [NormedAddCommGroup F]
    (K : Set E) (hK : IsCompact K) (f : E → F) (hf : Continuous f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (continuous_norm.comp hf).continuousOn
  refine ⟨|B|, abs_nonneg B, ?_⟩
  intro x hx
  have h := hB x hx
  simpa [abs_of_nonneg (norm_nonneg (f x))] using h.trans (le_abs_self B)

private theorem weightedTestsEquivalenceAbsSumFour
    (a b c e : ℝ) :
    |a + b + c + e| ≤ |a| + |b| + |c| + |e| := by
  have h1 := abs_add_le a b
  have h2 := abs_add_le (a + b) c
  have h3 := abs_add_le (a + b + c) e
  nlinarith [h1, h2, h3]

private theorem weightedTestsEquivalenceOrdinaryOperatorBoundOnCompact {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (hLip : LocallyLipschitzOn (GKEK.Phase.q '' D) U)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ)
    (S : Set (GKEK.Phase d)) (hS : IsCompact S) (hSD : S ⊆ D)
    (direction : GKEK.KineticOperatorDirection) :
    ∃ C : ℝ, 0 ≤ C ∧
      Measurable (GKEK.phaseLebesgueAdjointFor direction U γ ε φ) ∧
      ∀ᵐ x ∂(volume.restrict S),
        |GKEK.phaseLebesgueAdjointFor direction U γ ε φ x| ≤ C := by
  obtain ⟨W, L, hWlip, hgradEq⟩ :=
    weightedTestsEquivalenceGradientRepresentativeOnCompact U D hD hLip S hS hSD
  have hgradW (q : GKEK.Pos d) : ‖gradient W q‖ ≤ (L : ℝ) := by
    calc
      ‖gradient W q‖ = ‖fderiv ℝ W q‖ := by
        rw [gradient]
        exact (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.norm_map _
      _ ≤ L := norm_fderiv_le_of_lipschitz ℝ hWlip
  have hgradU : ∀ᵐ x ∂(volume.restrict S), ‖gradient U x.q‖ ≤ (L : ℝ) := by
    filter_upwards [hgradEq] with x hx
    rw [hx]
    exact hgradW x.q
  have hqcont := weightedTestsEquivalenceGradQContinuous φ hφ
  have hgradPcont := weightedTestsEquivalenceGradPContinuous φ hφ
  have hlapcont := weightedTestsEquivalenceLapPContinuous φ hφ
  have hpcont : Continuous (fun x : GKEK.Phase d => x.p) :=
    WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
  obtain ⟨Bp, hBp, hBpbound⟩ := weightedTestsEquivalenceContinuousNormBoundOnCompact
    S hS GKEK.Phase.p hpcont
  obtain ⟨Bq, hBq, hBqbound⟩ := weightedTestsEquivalenceContinuousNormBoundOnCompact
    S hS (fun x => GKEK.gradQ (fun z => φ z.2) (0, x)) hqcont
  obtain ⟨Bg, hBg, hBgbound⟩ := weightedTestsEquivalenceContinuousNormBoundOnCompact
    S hS (fun x => GKEK.gradP (fun z => φ z.2) (0, x)) hgradPcont
  obtain ⟨Bφ, hBφ, hBφbound⟩ := weightedTestsEquivalenceContinuousNormBoundOnCompact
    S hS φ hφ.1.continuous
  obtain ⟨BΔ, hBΔ, hBΔbound⟩ := weightedTestsEquivalenceContinuousNormBoundOnCompact
    S hS (fun x => GKEK.lapP (fun z => φ z.2) (0, x)) hlapcont
  let C := Bp * Bq + ((L : ℝ) + γ * Bp) * Bg +
    γ * (d : ℝ) * Bφ + γ * ε * BΔ
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hmeasGrad : Measurable (fun x : GKEK.Phase d => gradient U x.q) := by
    exact (TauCeti.measurable_gradient U).comp
      (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).measurable
  have hOmeas : Measurable (GKEK.phaseLebesgueAdjointFor direction U γ ε φ) := by
    have hpmeas : Measurable (fun x : GKEK.Phase d => x.p) := hpcont.measurable
    have hqmeas : Measurable (fun x : GKEK.Phase d =>
        GKEK.gradQ (fun z => φ z.2) (0, x)) := hqcont.measurable
    have hgmeas : Measurable (fun x : GKEK.Phase d =>
        GKEK.gradP (fun z => φ z.2) (0, x)) := hgradPcont.measurable
    have hφmeas : Measurable φ := hφ.1.continuous.measurable
    have hΔmeas : Measurable (fun x : GKEK.Phase d =>
        GKEK.lapP (fun z => φ z.2) (0, x)) := hlapcont.measurable
    unfold GKEK.phaseLebesgueAdjointFor GKEK.spatialLebesgueAdjointFor
    cases direction <;> dsimp [GKEK.spatialLebesgueAdjoint,
      GKEK.spatialLebesgueAdjointOfAdjOp] <;> measurability
  refine ⟨C, hC, hOmeas, ?_⟩
  filter_upwards [hgradU, ae_restrict_mem hS.measurableSet] with x hgradUbound hxS
  have hp := hBpbound x hxS
  have hq := hBqbound x hxS
  have hg := hBgbound x hxS
  have hφx : |φ x| ≤ Bφ := by
    simpa [Real.norm_eq_abs] using hBφbound x hxS
  have hΔ := hBΔbound x hxS
  have hpInner : |inner ℝ x.p
      (GKEK.gradQ (fun z => φ z.2) (0, x))| ≤ Bp * Bq := by
    calc
      |inner ℝ x.p (GKEK.gradQ (fun z => φ z.2) (0, x))| ≤
          ‖x.p‖ * ‖GKEK.gradQ (fun z => φ z.2) (0, x)‖ := abs_real_inner_le_norm _ _
      _ ≤ Bp * Bq := by gcongr
  have hdrift : ‖gradient U x.q + γ • x.p‖ ≤ (L : ℝ) + γ * Bp := by
    calc
      ‖gradient U x.q + γ • x.p‖ ≤ ‖gradient U x.q‖ + ‖γ • x.p‖ := norm_add_le _ _
      _ = ‖gradient U x.q‖ + γ * ‖x.p‖ := by rw [norm_smul, Real.norm_of_nonneg hγ.le]
      _ ≤ (L : ℝ) + γ * Bp := add_le_add hgradUbound (mul_le_mul_of_nonneg_left hp hγ.le)
  have hdrift' : ‖gradient U x.q - γ • x.p‖ ≤ (L : ℝ) + γ * Bp := by
    calc
      ‖gradient U x.q - γ • x.p‖ ≤ ‖gradient U x.q‖ + ‖γ • x.p‖ := norm_sub_le _ _
      _ = ‖gradient U x.q‖ + γ * ‖x.p‖ := by rw [norm_smul, Real.norm_of_nonneg hγ.le]
      _ ≤ (L : ℝ) + γ * Bp := add_le_add hgradUbound (mul_le_mul_of_nonneg_left hp hγ.le)
  have hforce : |inner ℝ (gradient U x.q + γ • x.p)
      (GKEK.gradP (fun z => φ z.2) (0, x))| ≤ ((L : ℝ) + γ * Bp) * Bg :=
    calc
      |inner ℝ (gradient U x.q + γ • x.p)
          (GKEK.gradP (fun z => φ z.2) (0, x))| ≤
          ‖gradient U x.q + γ • x.p‖ *
            ‖GKEK.gradP (fun z => φ z.2) (0, x)‖ := abs_real_inner_le_norm _ _
      _ ≤ ((L : ℝ) + γ * Bp) * Bg := by gcongr
  have hforce' : |inner ℝ (gradient U x.q - γ • x.p)
      (GKEK.gradP (fun z => φ z.2) (0, x))| ≤ ((L : ℝ) + γ * Bp) * Bg :=
    calc
      |inner ℝ (gradient U x.q - γ • x.p)
          (GKEK.gradP (fun z => φ z.2) (0, x))| ≤
          ‖gradient U x.q - γ • x.p‖ *
            ‖GKEK.gradP (fun z => φ z.2) (0, x)‖ := abs_real_inner_le_norm _ _
      _ ≤ ((L : ℝ) + γ * Bp) * Bg := by gcongr
  have hγdφ : |γ * (d : ℝ) * φ x| ≤ γ * (d : ℝ) * Bφ := by
    calc
      |γ * (d : ℝ) * φ x| = (γ * (d : ℝ)) * |φ x| := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg hγ.le (Nat.cast_nonneg d))]
      _ ≤ γ * (d : ℝ) * Bφ := by gcongr
  have hγεΔ : |γ * ε * GKEK.lapP (fun z => φ z.2) (0, x)| ≤
      γ * ε * BΔ := by
    calc
      |γ * ε * GKEK.lapP (fun z => φ z.2) (0, x)| =
          (γ * ε) * |GKEK.lapP (fun z => φ z.2) (0, x)| := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg hγ.le hε.le)]
      _ ≤ γ * ε * BΔ := by
        have hΔ' : |GKEK.lapP (fun z => φ z.2) (0, x)| ≤ BΔ := by
          simpa [Real.norm_eq_abs] using hΔ
        gcongr
  cases direction with
  | forward =>
      simp only [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
        GKEK.spatialLebesgueAdjoint]
      calc
        |-inner ℝ x.p (GKEK.gradQ (fun z => φ z.2) (0, x)) +
            inner ℝ (gradient U x.q + γ • x.p)
              (GKEK.gradP (fun z => φ z.2) (0, x)) + γ * (d : ℝ) * φ x +
              γ * ε * GKEK.lapP (fun z => φ z.2) (0, x)| ≤
            |inner ℝ x.p (GKEK.gradQ (fun z => φ z.2) (0, x))| +
              |inner ℝ (gradient U x.q + γ • x.p)
                (GKEK.gradP (fun z => φ z.2) (0, x))| +
              |γ * (d : ℝ) * φ x| +
              |γ * ε * GKEK.lapP (fun z => φ z.2) (0, x)| := by
                simpa [abs_neg, add_assoc] using
                  weightedTestsEquivalenceAbsSumFour
                    (-inner ℝ x.p (GKEK.gradQ (fun z => φ z.2) (0, x)))
                    (inner ℝ (gradient U x.q + γ • x.p)
                      (GKEK.gradP (fun z => φ z.2) (0, x)))
                    (γ * (d : ℝ) * φ x)
                    (γ * ε * GKEK.lapP (fun z => φ z.2) (0, x))
        _ ≤ Bp * Bq + ((L : ℝ) + γ * Bp) * Bg +
              γ * (d : ℝ) * Bφ + γ * ε * BΔ := by
                nlinarith [hpInner, hforce, hγdφ, hγεΔ]
        _ = C := rfl
  | adjoint =>
      simp only [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
        GKEK.spatialLebesgueAdjointOfAdjOp]
      calc
        |inner ℝ x.p (GKEK.gradQ (fun z => φ z.2) (0, x)) +
            -inner ℝ (gradient U x.q - γ • x.p)
              (GKEK.gradP (fun z => φ z.2) (0, x)) + γ * (d : ℝ) * φ x +
            γ * ε * GKEK.lapP (fun z => φ z.2) (0, x)| ≤
            |inner ℝ x.p (GKEK.gradQ (fun z => φ z.2) (0, x))| +
              |inner ℝ (gradient U x.q - γ • x.p)
                (GKEK.gradP (fun z => φ z.2) (0, x))| +
              |γ * (d : ℝ) * φ x| +
              |γ * ε * GKEK.lapP (fun z => φ z.2) (0, x)| := by
                simpa [abs_neg, add_assoc] using
                  weightedTestsEquivalenceAbsSumFour
                    (inner ℝ x.p (GKEK.gradQ (fun z => φ z.2) (0, x)))
                    (-inner ℝ (gradient U x.q - γ • x.p)
                      (GKEK.gradP (fun z => φ z.2) (0, x)))
                    (γ * (d : ℝ) * φ x)
                    (γ * ε * GKEK.lapP (fun z => φ z.2) (0, x))
        _ ≤ Bp * Bq + ((L : ℝ) + γ * Bp) * Bg +
              γ * (d : ℝ) * Bφ + γ * ε * BΔ := by
                nlinarith [hpInner, hforce', hγdφ, hγεΔ]
        _ = C := rfl

private theorem weightedTestsEquivalenceEqOfLimits {a b : ℕ → ℝ} {A B : ℝ}
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (hab : ∀ n, a n = b n) : A = B := by
  have hb' : Tendsto a atTop (𝓝 B) :=
    hb.congr' (Filter.Eventually.of_forall fun n => (hab n).symm)
  exact tendsto_nhds_unique ha hb'

private theorem weightedTestsEquivalenceLeOfLimits {a b : ℕ → ℝ} {A B : ℝ}
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (hab : ∀ n, a n ≤ b n) : A ≤ B := by
  by_contra hnot
  have hBA : B < A := lt_of_not_ge hnot
  let η : ℝ := (A - B) / 3
  have hη : 0 < η := by dsimp [η]; linarith
  have hleft := (tendsto_order.mp ha).1 (A - η) (by linarith)
  have hright := (tendsto_order.mp hb).2 (B + η) (by linarith)
  obtain ⟨n, hn⟩ := (hleft.and hright).exists
  have hpoint := hab n
  dsimp [η] at hn
  rcases hn with ⟨hleft, hright⟩
  linarith

private theorem weightedTestsEquivalenceCauchy {d : ℕ} (U : Pos d → ℝ)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) :
    ∀ T : ℝ, 0 < T → LocallyLipschitz U →
      ∀ (direction : GKEK.KineticOperatorDirection) (f : Phase d → ℝ)
        (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
        (u : ℝ → Phase d → ℝ),
      LocallyIntegrableOn f Set.univ (GKEK.gibbs U ε) →
      LocallyIntegrableOn g (Icc 0 T ×ˢ Set.univ)
        (volume.prod (GKEK.gibbs U ε)) →
      LocallyIntegrableOn (fun z => κ z.2 * u z.1 z.2)
        (Icc 0 T ×ˢ Set.univ) (volume.prod (GKEK.gibbs U ε)) →
      LocallyIntegrableOn (Function.uncurry u) (Icc 0 T ×ˢ Set.univ)
        (volume.prod (GKEK.gibbs U ε)) →
      (GKEK.KineticCauchyWeakForm direction U γ ε T f g κ u ↔
        GKEK.OrdinaryKineticCauchyWeakForm direction U γ ε T f g κ u) := by
  intro T hT hLip direction f g κ u hf hg hκu hu
  let W : (ℝ × Phase d → ℝ) → ℝ := fun η =>
    (∫ t in Ioo 0 T, ∫ x, u t x *
      (-dT η (t,x) - gibbsAdjointTestOperator direction U γ ε η (t,x) +
        κ x * η (t,x)) ∂(gibbs U ε) ∂volume) -
      ((∫ t in Ioo 0 T, ∫ x, g (t,x) * η (t,x)
          ∂(gibbs U ε) ∂volume) +
        ∫ x, f x * η (0,x) ∂(gibbs U ε))
  let O : (ℝ × Phase d → ℝ) → ℝ := fun η =>
    (∫ t in Ioo 0 T, ∫ x, u t x *
      (-dT η (t,x) - spacetimeLebesgueAdjointFor direction U γ ε η (t,x) +
        κ x * η (t,x)) ∂volume ∂volume) -
      ((∫ t in Ioo 0 T, ∫ x, g (t,x) * η (t,x) ∂volume ∂volume) +
        ∫ x, f x * η (0,x) ∂volume)
  constructor
  · intro hW ψ hψ
    obtain ⟨vPlus, vMinus, htests, hWplus, _hOminus⟩ :=
      weightedTestsEquivalenceStripResidualLimits U γ ε T hγ hε hT hLip
        direction f g κ u hf hg hκu hu ψ hψ
    have hzero (j : ℕ) : W (vPlus j) = 0 := by
      have heq := hW (vPlus j) (htests j).1
      dsimp [W]
      linarith
    have hzeroLim : Tendsto (fun j => W (vPlus j)) atTop (𝓝 0) :=
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr'
        (Filter.Eventually.of_forall fun j => (hzero j).symm)
    have hOzero := tendsto_nhds_unique hWplus hzeroLim
    dsimp [O] at hOzero
    linarith
  · intro hO ψ hψ
    obtain ⟨vPlus, vMinus, htests, _hWplus, hOminus⟩ :=
      weightedTestsEquivalenceStripResidualLimits U γ ε T hγ hε hT hLip
        direction f g κ u hf hg hκu hu ψ hψ
    have hzero (j : ℕ) : O (vMinus j) = 0 := by
      have heq := hO (vMinus j) (htests j).2
      dsimp [O]
      linarith
    have hzeroLim : Tendsto (fun j => O (vMinus j)) atTop (𝓝 0) :=
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr'
        (Filter.Eventually.of_forall fun j => (hzero j).symm)
    have hWzero := tendsto_nhds_unique hOminus hzeroLim
    linarith

/-- The full weighted/ordinary distribution and finite-strip equivalence (item
(item:weighted-tests-equivalence)). -/
theorem weightedTestsEquivalence {d : ℕ} (U : Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) :
    (∀ (direction : GKEK.KineticOperatorDirection) (D : Set (Phase d)),
      IsOpen D → LocallyLipschitzOn (Phase.q '' D) U →
      ∀ u : Phase d → ℝ, LocallyIntegrableOn u D volume →
      ∀ σ : GKEK.SignedRadonMeasureOn D,
        (GKEK.GibbsWeightedDistributionEquationOn direction D U γ ε u σ ↔
          GKEK.OrdinaryDistributionEquationOn direction D U γ ε u σ) ∧
        (∀ kind, GKEK.GibbsWeightedDistributionInequalityOn
            kind direction D U γ ε u σ ↔
          GKEK.OrdinaryDistributionInequalityOn kind direction D U γ ε u σ)) ∧
    (∀ (direction : GKEK.KineticOperatorDirection) (D : Set (ℝ × Phase d)),
      IsOpen D → LocallyLipschitzOn (Phase.q '' Prod.snd '' D) U →
      ∀ u : ℝ × Phase d → ℝ, LocallyIntegrableOn u D (volume.prod volume) →
      ∀ σ : GKEK.SignedRadonMeasureOn D,
        (GKEK.GibbsWeightedParabolicDistributionEquationOn
            direction D U γ ε u σ ↔
          GKEK.OrdinaryParabolicDistributionEquationOn direction D U γ ε u σ) ∧
        (∀ kind, GKEK.GibbsWeightedParabolicDistributionInequalityOn
            kind direction D U γ ε u σ ↔
          GKEK.OrdinaryParabolicDistributionInequalityOn
            kind direction D U γ ε u σ)) ∧
    (∀ T : ℝ, 0 < T → LocallyLipschitz U →
      ∀ (direction : GKEK.KineticOperatorDirection) (f : Phase d → ℝ)
        (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
        (u : ℝ → Phase d → ℝ),
      LocallyIntegrableOn f Set.univ (GKEK.gibbs U ε) →
      LocallyIntegrableOn g (Icc 0 T ×ˢ Set.univ)
        (volume.prod (GKEK.gibbs U ε)) →
      LocallyIntegrableOn (fun z => κ z.2 * u z.1 z.2)
        (Icc 0 T ×ˢ Set.univ) (volume.prod (GKEK.gibbs U ε)) →
      LocallyIntegrableOn (Function.uncurry u) (Icc 0 T ×ˢ Set.univ)
        (volume.prod (GKEK.gibbs U ε)) →
      (GKEK.KineticCauchyWeakForm direction U γ ε T f g κ u ↔
        GKEK.OrdinaryKineticCauchyWeakForm direction U γ ε T f g κ u)) ∧
    (∀ T : ℝ, 0 < T → LocallyLipschitz U →
      ∀ f r u, LocallyIntegrableOn f Set.univ (GKEK.gibbs U ε) →
      LocallyIntegrableOn r (Icc 0 T ×ˢ Set.univ)
        (volume.prod (GKEK.gibbs U ε)) →
      LocallyIntegrableOn (Function.uncurry u) (Icc 0 T ×ˢ Set.univ)
        (volume.prod (GKEK.gibbs U ε)) →
      (GKEK.LionsWeakFormR U γ ε T f r u ↔
        GKEK.OrdinaryLionsWeakFormR U γ ε T f r u)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro direction D hD hLip u hu σ
    constructor
    · constructor
      · rintro ⟨_, _, hW⟩
        refine ⟨hD, hu, ?_⟩
        intro φ hφ hφD
        obtain ⟨vPlus, vMinus, htests, hWplus, hSplus, _hOminus, _hRminus⟩ :=
          weightedTestsEquivalencePhaseTestTransfer U γ ε hγ hε D hD hLip
            direction u hu σ φ hφ hφD
        have hsame (j : ℕ) :
            GKEK.GibbsWeightedPhaseTestPairing direction D U γ ε u (vPlus j) =
              GKEK.signedRadonPairing σ (vPlus j) :=
          hW (vPlus j) (htests j).1 ((htests j).2.2.1)
        exact weightedTestsEquivalenceEqOfLimits hWplus hSplus hsame
      · rintro ⟨_, _, hO⟩
        refine ⟨hD, hu, ?_⟩
        intro φ hφ hφD
        obtain ⟨vPlus, vMinus, htests, _hWplus, _hSplus, hOminus, hRminus⟩ :=
          weightedTestsEquivalencePhaseTestTransfer U γ ε hγ hε D hD hLip
            direction u hu σ φ hφ hφD
        have hsame (j : ℕ) :
            GKEK.OrdinaryPhaseTestPairing direction D U γ ε u (vMinus j) =
              GKEK.OrdinaryPhaseSourcePairing σ U ε (vMinus j) :=
          hO (vMinus j) (htests j).2.1 ((htests j).2.2.2.1)
        exact weightedTestsEquivalenceEqOfLimits hOminus hRminus hsame
    · intro kind
      cases kind with
      | subsolution =>
          constructor
          · rintro ⟨_, _, hW⟩
            refine ⟨hD, hu, ?_⟩
            intro φ hφ hφD hφnonneg
            obtain ⟨vPlus, vMinus, htests, hWplus, hSplus, _hOminus, _hRminus⟩ :=
              weightedTestsEquivalencePhaseTestTransfer U γ ε hγ hε D hD hLip
                direction u hu σ φ hφ hφD
            apply weightedTestsEquivalenceLeOfLimits hWplus hSplus
            intro j
            exact hW (vPlus j) (htests j).1 (htests j).2.2.1
              ((htests j).2.2.2.2 hφnonneg).1
          · rintro ⟨_, _, hO⟩
            refine ⟨hD, hu, ?_⟩
            intro φ hφ hφD hφnonneg
            obtain ⟨vPlus, vMinus, htests, _hWplus, _hSplus, hOminus, hRminus⟩ :=
              weightedTestsEquivalencePhaseTestTransfer U γ ε hγ hε D hD hLip
                direction u hu σ φ hφ hφD
            apply weightedTestsEquivalenceLeOfLimits hOminus hRminus
            intro j
            exact hO (vMinus j) (htests j).2.1 (htests j).2.2.2.1
              ((htests j).2.2.2.2 hφnonneg).2
      | supersolution =>
          constructor
          · rintro ⟨_, _, hW⟩
            refine ⟨hD, hu, ?_⟩
            intro φ hφ hφD hφnonneg
            obtain ⟨vPlus, vMinus, htests, hWplus, hSplus, _hOminus, _hRminus⟩ :=
              weightedTestsEquivalencePhaseTestTransfer U γ ε hγ hε D hD hLip
                direction u hu σ φ hφ hφD
            apply weightedTestsEquivalenceLeOfLimits hSplus hWplus
            intro j
            exact hW (vPlus j) (htests j).1 (htests j).2.2.1
              ((htests j).2.2.2.2 hφnonneg).1
          · rintro ⟨_, _, hO⟩
            refine ⟨hD, hu, ?_⟩
            intro φ hφ hφD hφnonneg
            obtain ⟨vPlus, vMinus, htests, _hWplus, _hSplus, hOminus, hRminus⟩ :=
              weightedTestsEquivalencePhaseTestTransfer U γ ε hγ hε D hD hLip
                direction u hu σ φ hφ hφD
            apply weightedTestsEquivalenceLeOfLimits hRminus hOminus
            intro j
            exact hO (vMinus j) (htests j).2.1 (htests j).2.2.2.1
              ((htests j).2.2.2.2 hφnonneg).2
  · intro direction D hD hLip u hu σ
    constructor
    · constructor
      · rintro ⟨_, _, hW⟩
        refine ⟨hD, hu, ?_⟩
        intro φ hφ hφD
        obtain ⟨vPlus, vMinus, htests, hWplus, hSplus, _hOminus, _hRminus⟩ :=
          weightedTestsEquivalenceParabolicTestTransfer U γ ε hγ hε D hD hLip
            direction u hu σ φ hφ hφD
        have hsame (j : ℕ) :
            GKEK.GibbsWeightedParabolicTestPairing direction D U γ ε u (vPlus j) =
              GKEK.signedRadonPairing σ (vPlus j) :=
          hW (vPlus j) (htests j).1 (htests j).2.2.1
        exact weightedTestsEquivalenceEqOfLimits hWplus hSplus hsame
      · rintro ⟨_, _, hO⟩
        refine ⟨hD, hu, ?_⟩
        intro φ hφ hφD
        obtain ⟨vPlus, vMinus, htests, _hWplus, _hSplus, hOminus, hRminus⟩ :=
          weightedTestsEquivalenceParabolicTestTransfer U γ ε hγ hε D hD hLip
            direction u hu σ φ hφ hφD
        have hsame (j : ℕ) :
            GKEK.OrdinaryParabolicTestPairing direction D U γ ε u (vMinus j) =
              GKEK.OrdinaryParabolicSourcePairing σ U ε (vMinus j) :=
          hO (vMinus j) (htests j).2.1 (htests j).2.2.2.1
        exact weightedTestsEquivalenceEqOfLimits hOminus hRminus hsame
    · intro kind
      cases kind with
      | subsolution =>
          constructor
          · rintro ⟨_, _, hW⟩
            refine ⟨hD, hu, ?_⟩
            intro φ hφ hφD hφnonneg
            obtain ⟨vPlus, vMinus, htests, hWplus, hSplus, _hOminus, _hRminus⟩ :=
              weightedTestsEquivalenceParabolicTestTransfer U γ ε hγ hε D hD hLip
                direction u hu σ φ hφ hφD
            apply weightedTestsEquivalenceLeOfLimits hWplus hSplus
            intro j
            exact hW (vPlus j) (htests j).1 (htests j).2.2.1
              ((htests j).2.2.2.2 hφnonneg).1
          · rintro ⟨_, _, hO⟩
            refine ⟨hD, hu, ?_⟩
            intro φ hφ hφD hφnonneg
            obtain ⟨vPlus, vMinus, htests, _hWplus, _hSplus, hOminus, hRminus⟩ :=
              weightedTestsEquivalenceParabolicTestTransfer U γ ε hγ hε D hD hLip
                direction u hu σ φ hφ hφD
            apply weightedTestsEquivalenceLeOfLimits hOminus hRminus
            intro j
            exact hO (vMinus j) (htests j).2.1 (htests j).2.2.2.1
              ((htests j).2.2.2.2 hφnonneg).2
      | supersolution =>
          constructor
          · rintro ⟨_, _, hW⟩
            refine ⟨hD, hu, ?_⟩
            intro φ hφ hφD hφnonneg
            obtain ⟨vPlus, vMinus, htests, hWplus, hSplus, _hOminus, _hRminus⟩ :=
              weightedTestsEquivalenceParabolicTestTransfer U γ ε hγ hε D hD hLip
                direction u hu σ φ hφ hφD
            apply weightedTestsEquivalenceLeOfLimits hSplus hWplus
            intro j
            exact hW (vPlus j) (htests j).1 (htests j).2.2.1
              ((htests j).2.2.2.2 hφnonneg).1
          · rintro ⟨_, _, hO⟩
            refine ⟨hD, hu, ?_⟩
            intro φ hφ hφD hφnonneg
            obtain ⟨vPlus, vMinus, htests, _hWplus, _hSplus, hOminus, hRminus⟩ :=
              weightedTestsEquivalenceParabolicTestTransfer U γ ε hγ hε D hD hLip
                direction u hu σ φ hφ hφD
            apply weightedTestsEquivalenceLeOfLimits hRminus hOminus
            intro j
            exact hO (vMinus j) (htests j).2.1 (htests j).2.2.2.1
              ((htests j).2.2.2.2 hφnonneg).2
  · exact weightedTestsEquivalenceCauchy U γ ε hγ hε
  · intro T hT hLip f r u hf hr hu
    have hzeroConst : LocallyIntegrableOn
        (fun _ : ℝ × Phase d => (0 : ℝ))
        (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))
        (volume.prod (GKEK.gibbs U ε)) := locallyIntegrableOn_zero
    have hκu : LocallyIntegrableOn
        (fun z : ℝ × Phase d => (0 : ℝ) * u z.1 z.2)
        (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))
        (volume.prod (GKEK.gibbs U ε)) := by simpa using hzeroConst
    have hmain := weightedTestsEquivalenceCauchy U γ ε hγ hε
    simpa [GKEK.LionsWeakFormR, GKEK.OrdinaryLionsWeakFormR] using
      (hmain T hT hLip .forward f r (fun _ => 0) u hf hr hκu hu)

end GKEK.Internal.Cauchy

end
