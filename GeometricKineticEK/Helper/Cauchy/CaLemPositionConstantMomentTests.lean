/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
public import GeometricKineticEK.Helper.Cauchy.CaLemPositionConstantMomentumIndependence

/-!
# Momentum tests for position constancy

This file constructs the fixed smooth momentum test and records its first-moment identities for the
moment tests step in the proof of Lemma (ca:lem:position-constant). -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Convolution ENNReal Laplacian

namespace GKEK.Internal.Cauchy

variable {d : ℕ}

private noncomputable def positionConstantMomentBump (x : Pos d) (r : ℝ) (hr : 0 < r) :
    ContDiffBump x :=
  ⟨r / 2, r, by positivity, by linarith⟩

private theorem positionConstantMomentBump_support_subset (V : Set (Pos d))
    (x : Pos d) (r : ℝ) (hr : 0 < r)
    (hball : Metric.ball x r ⊆ V) :
    Metric.closedBall x (r / 2) ⊆ V := by
  intro y hy
  have hy' := Metric.mem_closedBall.mp hy
  apply hball
  exact Metric.mem_ball.mpr (calc
    dist y x = dist x y := dist_comm _ _
    _ ≤ r / 2 := by simpa [dist_comm] using hy'
    _ < r := by linarith)

private theorem positionConstantMomentTest_exists (V : Set (Pos d))
    (hVopen : IsOpen V) (hVnonempty : V.Nonempty) :
    ∃ η : Pos d → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      (∀ q, 0 ≤ η q) ∧ tsupport η ⊆ V ∧ ∫ q, η q ∂volume = 1 := by
  obtain ⟨x, hx⟩ := hVnonempty
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hVopen x hx
  let b := positionConstantMomentBump x (r / 2) (by positivity)
  let η : Pos d → ℝ := b.normed volume
  refine ⟨η, ?_, ?_, ?_, ?_, ?_⟩
  · exact b.contDiff_normed
  · exact b.hasCompactSupport_normed
  · intro q
    exact b.nonneg_normed q
  · rw [show η = b.normed volume from rfl, b.tsupport_normed_eq]
    simpa [b, positionConstantMomentBump] using
      positionConstantMomentBump_support_subset V x r hr hball
  · exact b.integral_normed

private theorem positionConstantMoment_eta_moment (η : Pos d → ℝ)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηmass : ∫ q, η q ∂volume = 1) (i j : Fin d) :
    ∫ q, q j * (-deriv (fun t : ℝ => η (q + t • EuclideanSpace.single i 1)) 0)
      ∂volume = if i = j then 1 else 0 := by
  let e : Pos d := EuclideanSpace.single i 1
  have hpath (q : Pos d) :
      HasDerivAt (fun t : ℝ => η (q + t • e)) (fderiv ℝ η q e) 0 := by
    have hline : HasDerivAt (fun t : ℝ => q + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add q
    have hout : HasFDerivAt η (fderiv ℝ η q) q :=
      (hη.differentiable (by norm_num) q).hasFDerivAt
    have hout' : HasFDerivAt η (fderiv ℝ η q) (q + (0 : ℝ) • e) := by
      simpa only [zero_smul, add_zero] using hout
    simpa [Function.comp_def] using
      (HasFDerivAt.comp (f := fun t : ℝ => q + t • e) (g := η) 0
        (hg := hout') (hf := hline.hasFDerivAt)).hasDerivAt
  have hderiv (q : Pos d) :
      deriv (fun t : ℝ => η (q + t • EuclideanSpace.single i 1)) 0 =
        fderiv ℝ η q (EuclideanSpace.single i 1) := by
    simpa [e] using (hpath q).deriv
  have hcoord (q : Pos d) :
      fderiv ℝ (fun q : Pos d => q j) q (EuclideanSpace.single i 1) = if i = j then 1 else 0 := by
    have hproj := PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := (2 : ℝ≥0∞))
      (E := fun _ : Fin d => ℝ) q j
    rw [hproj.fderiv]
    simp [EuclideanSpace.single, PiLp.proj_apply, PiLp.single_apply, eq_comm]
  have hηderivCont : Continuous (fun q : Pos d => fderiv ℝ η q e) :=
    (hη.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hcoordinateCont : Continuous (fun q : Pos d => q j) :=
    (EuclideanSpace.proj j).continuous
  have h₁ : Integrable (fun q : Pos d =>
      fderiv ℝ (fun q : Pos d => q j) q (EuclideanSpace.single i 1) * η q) volume := by
    have heq : (fun q : Pos d =>
        fderiv ℝ (fun q : Pos d => q j) q (EuclideanSpace.single i 1) * η q) =
        fun q => (if i = j then 1 else 0) * η q := by
      funext q
      rw [hcoord q]
    rw [heq]
    exact (hη.continuous.integrable_of_hasCompactSupport hηc).const_mul _
  have h₂ : Integrable (fun q : Pos d =>
      q j * fderiv ℝ η q (EuclideanSpace.single i 1)) volume := by
    exact (hcoordinateCont.mul hηderivCont).integrable_of_hasCompactSupport
      (hηc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)).mul_left
  have h₃ : Integrable (fun q : Pos d => q j * η q) volume :=
    (hcoordinateCont.mul hη.continuous).integrable_of_hasCompactSupport hηc.mul_left
  have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun q : Pos d => q j) (g := η) (v := EuclideanSpace.single i 1)
    (μ := volume) h₁ h₂ h₃ (by intro q hq; fun_prop) (by
      intro q hq
      exact (hη.differentiable (by norm_num) q))
  have hleft :
      ∫ q, q j * (-deriv (fun t : ℝ => η (q + t • EuclideanSpace.single i 1)) 0)
        ∂volume = ∫ q,
          fderiv ℝ (fun q : Pos d => q j) q (EuclideanSpace.single i 1) * η q ∂volume := by
    calc
      _ = -(∫ q, q j * fderiv ℝ η q (EuclideanSpace.single i 1) ∂volume) := by
        rw [← integral_neg]
        congr 1
        funext q
        rw [hderiv q]
        ring
      _ = ∫ q, fderiv ℝ (fun q : Pos d => q j) q
            (EuclideanSpace.single i 1) * η q ∂volume := by
        rw [hparts]
        ring
  rw [hleft]
  have hrewrite :
      (fun q : Pos d => fderiv ℝ (fun q : Pos d => q j) q
        (EuclideanSpace.single i 1) * η q) =
        fun q => (if i = j then 1 else 0) * η q := by
    funext q
    rw [hcoord q]
  rw [integral_congr_ae (Eventually.of_forall fun q => congrFun hrewrite q)]
  by_cases hij : i = j <;> simp [hij, hηmass]

private theorem positionConstant_path_deriv (ψ : Pos d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (q : Pos d) (i : Fin d) :
    deriv (fun t : ℝ => ψ (q + t • EuclideanSpace.single i 1)) 0 =
      fderiv ℝ ψ q (EuclideanSpace.single i 1) := by
  let e : Pos d := EuclideanSpace.single i 1
  have hline : HasDerivAt (fun t : ℝ => q + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add q
  have hout : HasFDerivAt ψ (fderiv ℝ ψ q) q :=
    (hψ.differentiable (by norm_num) q).hasFDerivAt
  have hout' : HasFDerivAt ψ (fderiv ℝ ψ q) (q + (0 : ℝ) • e) := by
    simpa only [zero_smul, add_zero] using hout
  simpa [e, Function.comp_def] using
    (HasFDerivAt.comp (f := fun t : ℝ => q + t • e) (g := ψ) 0
      (hg := hout') (hf := hline.hasFDerivAt)).hasDerivAt.deriv

private def positionConstantMollificationBump (n : ℕ) : ContDiffBump (0 : Pos d) :=
  ⟨1 / ((n : ℝ) + 1), 2 / ((n : ℝ) + 1), by positivity, by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    rw [div_lt_div_iff_of_pos_right hn]
    norm_num⟩

private theorem positionConstantMollificationBump_rOut_tendsto :
    Tendsto (fun n : ℕ => (positionConstantMollificationBump (d := d) n).rOut)
      atTop (𝓝 0) := by
  have hden : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hinv := tendsto_inv_atTop_zero.comp hden
  have hmul := hinv.const_mul 2
  simpa [positionConstantMollificationBump, div_eq_mul_inv, mul_comm] using hmul

private theorem positionConstantMollificationBump_ratio :
    ∀ᶠ n : ℕ in atTop,
      (positionConstantMollificationBump (d := d) n).rOut ≤
        2 * (positionConstantMollificationBump (d := d) n).rIn := by
  filter_upwards with n
  change 2 / ((n : ℝ) + 1) ≤ 2 * (1 / ((n : ℝ) + 1))
  simp [div_eq_mul_inv]

private def positionConstantMollification (φ : ContDiffBump (0 : Pos d))
    (a : Pos d → ℝ) : Pos d → ℝ :=
  a ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume

private theorem positionConstantMollification_contDiff (φ : ContDiffBump (0 : Pos d))
    (a : Pos d → ℝ) (ha : LocallyIntegrable a volume) :
    ContDiff ℝ ∞ (positionConstantMollification φ a) := by
  unfold positionConstantMollification
  exact φ.hasCompactSupport_normed.contDiff_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ) ha
    φ.contDiff_normed

private theorem positionConstantMollification_deriv_zero
    (a : Pos d → ℝ) (ha : LocallyIntegrable a volume)
    (hderiv : ∀ i : Fin d, ∀ ψ : Pos d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ q, a q * deriv (fun t : ℝ => ψ (q + t • EuclideanSpace.single i 1)) 0
        ∂volume = 0)
    (φ : ContDiffBump (0 : Pos d)) (x : Pos d) (i : Fin d) :
    fderiv ℝ (positionConstantMollification φ a) x (EuclideanSpace.single i 1) = 0 := by
  let k : Pos d → ℝ := φ.normed volume
  have hk : ContDiff ℝ ∞ k := φ.contDiff_normed
  have hk1 : ContDiff ℝ 1 k := hk.of_le (by norm_num)
  have hkc : HasCompactSupport k := φ.hasCompactSupport_normed
  let ψ : Pos d → ℝ := fun y => k (x - y)
  have hψ : ContDiff ℝ ∞ ψ := hk.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport ψ := hkc.comp_homeomorph (Homeomorph.subLeft x)
  have hzero := hderiv i ψ hψ hψc
  have hψderiv (y : Pos d) :
      fderiv ℝ ψ y (EuclideanSpace.single i 1) =
        -fderiv ℝ k (x - y) (EuclideanSpace.single i 1) := by
    have hline : HasFDerivAt (fun y : Pos d => x - y)
        (-ContinuousLinearMap.id ℝ (Pos d)) y := by
      simpa using (hasFDerivAt_id y).const_sub x
    have houter : HasFDerivAt k (fderiv ℝ k (x - y)) (x - y) :=
      (hk.differentiable (by norm_num) (x - y)).hasFDerivAt
    have hcomp := houter.comp y hline
    have hcomp' : HasFDerivAt ψ
        ((fderiv ℝ k (x - y)).comp (-ContinuousLinearMap.id ℝ (Pos d))) y := by
      simpa only [ψ, Function.comp_def] using hcomp
    rw [hcomp'.fderiv]
    simp only [ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, map_neg]
  have hzeroNeg : ∫ y, -(a y *
      fderiv ℝ k (x - y) (EuclideanSpace.single i 1)) ∂volume = 0 := by
    calc
      _ = ∫ y, a y *
          deriv (fun t : ℝ => ψ (y + t • EuclideanSpace.single i 1)) 0 ∂volume := by
            apply integral_congr_ae
            filter_upwards with y
            rw [positionConstant_path_deriv ψ hψ y i, hψderiv y]
            ring
      _ = 0 := hzero
  have hzero' : ∫ y, a y *
      fderiv ℝ k (x - y) (EuclideanSpace.single i 1) ∂volume = 0 := by
    have hneg : -(∫ y, a y *
        fderiv ℝ k (x - y) (EuclideanSpace.single i 1) ∂volume) = 0 := by
      rw [← integral_neg]
      exact hzeroNeg
    linarith
  have hder := hkc.hasFDerivAt_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ) ha hk1 x
  rw [positionConstantMollification, hder.fderiv]
  rw [convolution_precompR_apply (L := ContinuousLinearMap.lsmul ℝ ℝ) ha (hkc.fderiv ℝ)
    (hk.continuous_fderiv (by norm_num)) x (EuclideanSpace.single i 1)]
  exact hzero'

private theorem positionConstantMollification_const
    (a : Pos d → ℝ) (ha : LocallyIntegrable a volume)
    (hderiv : ∀ i : Fin d, ∀ ψ : Pos d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ q, a q * deriv (fun t : ℝ => ψ (q + t • EuclideanSpace.single i 1)) 0
        ∂volume = 0)
    (φ : ContDiffBump (0 : Pos d)) :
    ∃ c : ℝ, ∀ q, positionConstantMollification φ a q = c := by
  let M := positionConstantMollification φ a
  have hM : ContDiff ℝ ∞ M := positionConstantMollification_contDiff φ a ha
  have hFderiv (q : Pos d) : fderiv ℝ M q = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    have hcoord (i : Fin d) :
        fderiv ℝ M q (EuclideanSpace.single i 1) = 0 := by
      exact positionConstantMollification_deriv_zero a ha hderiv φ q i
    have hv : v = ∑ i : Fin d, v i • EuclideanSpace.single i 1 := by
      ext j
      simp [Pi.single_apply]
    rw [hv]
    simp only [map_sum, map_smul, hcoord, smul_zero, zero_apply, Finset.sum_const_zero]
  have hconst (q : Pos d) :=
    is_const_of_fderiv_eq_zero (hM.differentiable (by norm_num)) hFderiv q 0
  exact ⟨M 0, fun q => hconst q⟩

private theorem positionConstant_testDeriv_ae_const (a : Pos d → ℝ)
    (ha : LocallyIntegrableOn a Set.univ volume)
    (hderiv : ∀ i : Fin d, ∀ ψ : Pos d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ q, a q * deriv (fun t : ℝ => ψ (q + t • EuclideanSpace.single i 1)) 0
        ∂volume = 0) :
    ∃ c : ℝ, a =ᵐ[volume] fun _ => c := by
  let φ : ℕ → ContDiffBump (0 : Pos d) := positionConstantMollificationBump
  have hae : ∀ᵐ q ∂volume,
      Tendsto (fun n : ℕ => positionConstantMollification (φ n) a q)
        atTop (𝓝 (a q)) := by
    have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (φ := φ) positionConstantMollificationBump_rOut_tendsto
      positionConstantMollificationBump_ratio (locallyIntegrableOn_univ.mp ha)
    have hflip : (ContinuousLinearMap.lsmul ℝ ℝ).flip =
        ContinuousLinearMap.lsmul ℝ ℝ := by
      ext
      simp [ContinuousLinearMap.lsmul_apply]
    filter_upwards [h] with q hq
    have hconv (n : ℕ) :
        (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] a =
        positionConstantMollification (φ n) a := by
      change (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] a =
        a ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (φ n).normed volume
      exact convolution_symm (L := ContinuousLinearMap.lsmul ℝ ℝ)
        (f := (φ n).normed volume)
        (f' := a) hflip
    have hq' := hq.congr' (Eventually.of_forall fun n => congrFun (hconv n) q)
    simpa [φ] using hq'
  have hballPos : volume (Metric.ball (0 : Pos d) 1) ≠ 0 := by
    exact (Metric.isOpen_ball.measure_pos volume ⟨0, by simp⟩).ne'
  obtain ⟨q₀, hq₀ball, hq₀lim⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    hballPos (ae_restrict_of_ae hae)
  let c : ℕ → ℝ := fun n => Classical.choose
    (positionConstantMollification_const a (locallyIntegrableOn_univ.mp ha) hderiv (φ n))
  have hc (n : ℕ) (q : Pos d) : positionConstantMollification (φ n) a q = c n :=
    Classical.choose_spec
      (positionConstantMollification_const a (locallyIntegrableOn_univ.mp ha) hderiv (φ n)) q
  have hq₀eq : (fun n : ℕ => positionConstantMollification (φ n) a q₀) = c := by
    funext n
    exact hc n q₀
  have hclim : Tendsto c atTop (𝓝 (a q₀)) := by
    rw [← hq₀eq]
    exact hq₀lim
  refine ⟨a q₀, ?_⟩
  filter_upwards [hae] with q hq
  have hqeq : (fun n : ℕ => positionConstantMollification (φ n) a q) = c := by
    funext n
    exact hc n q
  have hclim' : Tendsto c atTop (𝓝 (a q)) := by
    rw [← hqeq]
    exact hq
  have : a q₀ = a q := tendsto_nhds_unique hclim hclim'
  simp [this]

private theorem positionConstant_gradient_bounded_on_compact (U : Pos d → ℝ)
    (hLip : LocallyLipschitz U) (K : Set (Pos d)) (hK : IsCompact K) :
    ∃ C : ℝ, ∀ q ∈ K, ‖gradient U q‖ ≤ C := by
  classical
  let L : Pos d → NNReal := fun x => Classical.choose (hLip x)
  let T : Pos d → Set (Pos d) := fun x => Classical.choose (Classical.choose_spec (hLip x))
  have hT (x : Pos d) : T x ∈ 𝓝 x :=
    (Classical.choose_spec (Classical.choose_spec (hLip x))).1
  have hLipT (x : Pos d) : LipschitzOnWith (L x) U (T x) :=
    (Classical.choose_spec (Classical.choose_spec (hLip x))).2
  let r : Pos d → ℝ := fun x => Classical.choose (Metric.mem_nhds_iff.mp (hT x))
  have hr (x : Pos d) : 0 < r x :=
    (Classical.choose_spec (Metric.mem_nhds_iff.mp (hT x))).1
  have hball (x : Pos d) : Metric.ball x (r x) ⊆ T x :=
    (Classical.choose_spec (Metric.mem_nhds_iff.mp (hT x))).2
  have hbound (x y : Pos d) (hy : y ∈ Metric.ball x (r x)) :
      ‖gradient U y‖ ≤ (L x : ℝ) := by
    rw [TauCeti.norm_gradient_eq_norm_fderiv]
    exact norm_fderiv_le_of_lipschitzOn ℝ (Metric.isOpen_ball.mem_nhds hy)
      ((hLipT x).mono (hball x))
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover
    (fun x : Pos d => Metric.ball x (r x)) (fun _ => Metric.isOpen_ball) (by
      intro q hq
      exact Set.mem_iUnion.mpr ⟨q, Metric.mem_ball_self (hr q)⟩)
  refine ⟨∑ x ∈ S, (L x : ℝ), fun q hq => ?_⟩
  rcases Set.mem_iUnion₂.mp (hS hq) with ⟨x, hxS, hqx⟩
  calc
    ‖gradient U q‖ ≤ (L x : ℝ) := hbound x q hqx
    _ ≤ ∑ x ∈ S, (L x : ℝ) := by
      exact Finset.single_le_sum (fun y hy => NNReal.coe_nonneg _) hxS

private theorem positionConstant_integrable_a_mul_test (a : Pos d → ℝ)
    (ha : LocallyIntegrableOn a Set.univ volume) (ψ : Pos d → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun q => a q * ψ q) volume := by
  simpa [smul_eq_mul] using
    (locallyIntegrableOn_univ.mp ha).integrable_smul_right_of_hasCompactSupport
      hψ.continuous hψc

private theorem positionConstant_integrable_a_test_gradient (U : Pos d → ℝ)
    (hLip : LocallyLipschitz U) (a : Pos d → ℝ)
    (ha : LocallyIntegrableOn a Set.univ volume) (ψ : Pos d → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun q => (a q * ψ q) • gradient U q) volume := by
  let K : Set (Pos d) := tsupport ψ
  have hK : IsCompact K := hψc.isCompact
  obtain ⟨C, hC⟩ := positionConstant_gradient_bounded_on_compact U hLip K hK
  have haψ : Integrable (fun q => a q * ψ q) volume :=
    positionConstant_integrable_a_mul_test a ha ψ hψ hψc
  have haψK : Integrable (fun q => a q * ψ q) (volume.restrict K) := haψ.restrict
  have hgradMeas : AEStronglyMeasurable (gradient U) (volume.restrict K) :=
    (TauCeti.measurable_gradient U).aestronglyMeasurable
  have hgradBound : ∀ᵐ q ∂(volume.restrict K), ‖gradient U q‖ ≤ C := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with q hq
    exact hC q hq
  have hprodK : Integrable (fun q => (a q * ψ q) • gradient U q) (volume.restrict K) :=
    haψK.smul_bdd C hgradMeas hgradBound
  have hind : Integrable (K.indicator (fun q => (a q * ψ q) • gradient U q)) volume :=
    (integrable_indicator_iff hK.measurableSet).2 hprodK
  have heq : K.indicator (fun q => (a q * ψ q) • gradient U q) =
      fun q => (a q * ψ q) • gradient U q := by
    funext q
    by_cases hq : q ∈ K
    · simp [Set.indicator, hq]
    · have hψq : ψ q = 0 := image_eq_zero_of_notMem_tsupport hq
      simp [Set.indicator, hq, hψq]
  rw [← heq]
  exact hind

/-- The moment tests step in the proof of Lemma (ca:lem:position-constant): one fixed nonnegative
smooth unit-mass momentum test supported in `V`, whose negative coordinate derivatives have the
required first moments. -/
theorem positionConstantMomentTestWitness (V : Set (Pos d)) (hVopen : IsOpen V)
    (hVnonempty : V.Nonempty) :
    ∃ η : Pos d → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      (∀ q, 0 ≤ η q) ∧ tsupport η ⊆ V ∧ ∫ q, η q ∂volume = 1 ∧
      (∀ i j : Fin d,
        ∫ q, q j * (-deriv (fun t : ℝ => η (q + t • EuclideanSpace.single i 1)) 0)
          ∂volume = if i = j then 1 else 0) := by
  obtain ⟨η, hη, hηc, hη0, hηV, hηmass⟩ :=
    positionConstantMomentTest_exists V hVopen hVnonempty
  refine ⟨η, hη, hηc, hη0, hηV, hηmass, ?_⟩
  intro i j
  exact positionConstantMoment_eta_moment η hη hηc hηmass i j

private def positionConstantProductTest (ψ ξ : Pos d → ℝ) : Phase d → ℝ :=
  fun x => ψ x.q * ξ x.p

private theorem positionConstantProductTest_smooth (ψ ξ : Pos d → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hξ : ContDiff ℝ ∞ ξ) :
    ContDiff ℝ ∞ (positionConstantProductTest ψ ξ) := by
  have hq : ContDiff ℝ ∞ (fun x : Phase d => x.q) := by
    change ContDiff ℝ ∞ (fun x : Phase d => (WithLp.ofLp x).1)
    exact contDiff_fst.comp (WithLp.contDiff_ofLp (𝕜 := ℝ))
  have hp : ContDiff ℝ ∞ (fun x : Phase d => x.p) := by
    change ContDiff ℝ ∞ (fun x : Phase d => (WithLp.ofLp x).2)
    exact contDiff_snd.comp (WithLp.contDiff_ofLp (𝕜 := ℝ))
  change ContDiff ℝ ∞ (fun x : Phase d => ψ x.q * ξ x.p)
  exact (hψ.comp hq).mul (hξ.comp hp)

private theorem positionConstantProductTest_hasCompactSupport (ψ ξ : Pos d → ℝ)
    (hψ : HasCompactSupport ψ) (hξ : HasCompactSupport ξ) :
    HasCompactSupport (positionConstantProductTest ψ ξ) := by
  let e : Phase d ≃L[ℝ] Pos d × Pos d := WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
  let K : Set (Pos d × Pos d) := tsupport ψ ×ˢ tsupport ξ
  let L : Set (Phase d) := e.symm '' K
  have hK : IsCompact K := hψ.isCompact.prod hξ.isCompact
  have hL : IsCompact L := hK.image e.symm.continuous
  have hsupport : Function.support (positionConstantProductTest ψ ξ) ⊆ L := by
    intro x hx
    have hne : positionConstantProductTest ψ ξ x ≠ 0 := by simpa using hx
    have hψx : ψ x.q ≠ 0 := by
      intro hz
      apply hne
      simp [positionConstantProductTest, hz]
    have hξx : ξ x.p ≠ 0 := by
      intro hz
      apply hne
      simp [positionConstantProductTest, hz]
    refine ⟨(x.q, x.p), ?_, ?_⟩
    · exact ⟨subset_closure hψx, subset_closure hξx⟩
    · change e.symm (e x) = x
      exact e.symm_apply_apply x
  have htsupport : tsupport (positionConstantProductTest ψ ξ) ⊆ L :=
    closure_minimal hsupport hL.isClosed
  exact IsCompact.of_isClosed_subset hL (isClosed_tsupport _) htsupport

private theorem positionConstantProductTest_support_momentum_subset (V : Set (Pos d))
    (ψ ξ : Pos d → ℝ)
    (hψ : HasCompactSupport ψ) (hξ : HasCompactSupport ξ)
    (hξV : tsupport ξ ⊆ V) :
    tsupport (positionConstantProductTest ψ ξ) ⊆ {x : Phase d | x.p ∈ V} := by
  let e : Phase d ≃L[ℝ] Pos d × Pos d := WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
  let K : Set (Pos d × Pos d) := tsupport ψ ×ˢ tsupport ξ
  let L : Set (Phase d) := e.symm '' K
  have hsupp : tsupport (positionConstantProductTest ψ ξ) ⊆ L := by
    have hK : IsCompact K := hψ.isCompact.prod hξ.isCompact
    have hL : IsCompact L := hK.image e.symm.continuous
    have hsupport : Function.support (positionConstantProductTest ψ ξ) ⊆ L := by
      intro x hx
      have hne : positionConstantProductTest ψ ξ x ≠ 0 := by simpa using hx
      have hψx : ψ x.q ≠ 0 := by
        intro hz
        apply hne
        simp [positionConstantProductTest, hz]
      have hξx : ξ x.p ≠ 0 := by
        intro hz
        apply hne
        simp [positionConstantProductTest, hz]
      refine ⟨(x.q, x.p), ?_, ?_⟩
      · exact ⟨subset_closure hψx, subset_closure hξx⟩
      · change e.symm (e x) = x
        exact e.symm_apply_apply x
    exact closure_minimal hsupport hL.isClosed
  intro x hx
  rcases hsupp hx with ⟨y, hyK, hy⟩
  have hp : y.2 = x.p := by
    simpa [GKEK.Phase.p, e] using congrArg GKEK.Phase.p hy
  exact hξV (by simpa [hp] using hyK.2)

private def positionConstantMomentKernel (η : Pos d → ℝ) (i : Fin d) : Pos d → ℝ :=
  fun p => -fderiv ℝ η p (EuclideanSpace.single i 1)

private theorem positionConstantMomentKernel_smooth (η : Pos d → ℝ)
    (hη : ContDiff ℝ ∞ η) (i : Fin d) :
    ContDiff ℝ ∞ (positionConstantMomentKernel η i) := by
  let e : Pos d := EuclideanSpace.single i 1
  have hpair : ContDiff ℝ ∞ (fun p : Pos d => (p, e)) :=
    contDiff_id.prodMk contDiff_const
  have hderiv : ContDiff ℝ ∞ (fun z : Pos d × Pos d => fderiv ℝ η z.1 z.2) := by
    exact hη.contDiff_fderiv_apply (by simp)
  have hcomp := hderiv.comp hpair
  change ContDiff ℝ ∞ (fun p : Pos d => -fderiv ℝ η p (EuclideanSpace.single i 1))
  simpa [e] using hcomp.neg

private theorem positionConstantMomentKernel_compactSupport (η : Pos d → ℝ)
    (hηc : HasCompactSupport η) (i : Fin d) :
    HasCompactSupport (positionConstantMomentKernel η i) := by
  let e : Pos d := EuclideanSpace.single i 1
  have hs := hηc.fderiv_apply (𝕜 := ℝ) e
  change HasCompactSupport (fun p : Pos d => -((fderiv ℝ η p) (EuclideanSpace.single i 1)))
  have hfun : (fun p : Pos d => -((fderiv ℝ η p) e)) =
      -(fun p : Pos d => (fderiv ℝ η p) e) := by
    funext p
    simp
  rw [hfun]
  exact hs.neg

private theorem positionConstantMomentKernel_tsupport_subset (η : Pos d → ℝ)
    (i : Fin d) :
    tsupport (positionConstantMomentKernel η i) ⊆ tsupport η := by
  let e : Pos d := EuclideanSpace.single i 1
  change tsupport (fun p : Pos d => -fderiv ℝ η p (EuclideanSpace.single i 1)) ⊆ tsupport η
  simpa [e] using (tsupport_fderiv_apply_subset ℝ e :
    tsupport (fun p : Pos d => fderiv ℝ η p e) ⊆ tsupport η)

private theorem positionConstantMomentKernel_moment (η : Pos d → ℝ)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηmass : ∫ q, η q ∂volume = 1) (i j : Fin d) :
    ∫ q, q j * positionConstantMomentKernel η i q ∂volume = if i = j then 1 else 0 := by
  have h := positionConstantMoment_eta_moment η hη hηc hηmass i j
  have hderiv (q : Pos d) :
      deriv (fun t : ℝ => η (q + t • EuclideanSpace.single i 1)) 0 =
        fderiv ℝ η q (EuclideanSpace.single i 1) := by
    have hpath : HasDerivAt (fun t : ℝ => η (q + t • EuclideanSpace.single i 1))
        (fderiv ℝ η q (EuclideanSpace.single i 1)) 0 := by
      have hline : HasDerivAt (fun t : ℝ => q + t • EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i 1)).const_add q
      have hout : HasFDerivAt η (fderiv ℝ η q) q :=
        (hη.differentiable (by norm_num) q).hasFDerivAt
      have hout' : HasFDerivAt η (fderiv ℝ η q) (q + (0 : ℝ) • EuclideanSpace.single i 1) := by
        simpa only [zero_smul, add_zero] using hout
      simpa [Function.comp_def] using
        (HasFDerivAt.comp (f := fun t : ℝ => q + t • EuclideanSpace.single i 1)
          (g := η) 0 (hg := hout') (hf := hline.hasFDerivAt)).hasDerivAt
    exact hpath.deriv
  have hfun : (fun q : Pos d => q j * positionConstantMomentKernel η i q) =
      fun q => q j * (-deriv (fun t : ℝ => η (q + t • EuclideanSpace.single i 1)) 0) := by
    funext q
    simp [positionConstantMomentKernel, hderiv q]
  rw [hfun]
  exact h

private theorem positionConstantProductTest_gradQ (ψ ξ : Pos d → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (x : Phase d) :
    GKEK.gradQ (fun z => positionConstantProductTest ψ ξ z.2) (0, x) =
      ξ x.p • gradient ψ x.q := by
  change gradient (fun q : Pos d => ψ q * ξ x.p) x.q = ξ x.p • gradient ψ x.q
  rw [gradient, gradient, fderiv_mul_const (hψ.differentiable (by norm_num) x.q)]
  simp [map_smul]

private theorem positionConstantProductTest_gradP (ψ ξ : Pos d → ℝ)
    (hξ : ContDiff ℝ ∞ ξ) (x : Phase d) :
    GKEK.gradP (fun z => positionConstantProductTest ψ ξ z.2) (0, x) =
      ψ x.q • gradient ξ x.p := by
  change gradient (fun p : Pos d => ψ x.q * ξ p) x.p = ψ x.q • gradient ξ x.p
  rw [gradient, gradient, fderiv_const_mul (hξ.differentiable (by norm_num) x.p)]
  simp [map_smul]

private theorem positionConstantProductTest_lapP (ψ ξ : Pos d → ℝ)
    (hξ : ContDiff ℝ ∞ ξ) (x : Phase d) :
    GKEK.lapP (fun z => positionConstantProductTest ψ ξ z.2) (0, x) =
      ψ x.q * Δ ξ x.p := by
  change Δ (ψ x.q • ξ) x.p = ψ x.q * Δ ξ x.p
  have hξ2 : ContDiffAt ℝ 2 ξ x.p := (hξ.contDiffAt (x := x.p)).of_le (by norm_num)
  exact InnerProductSpace.laplacian_smul (ψ x.q) hξ2

private theorem positionConstant_gradient_coord (f : Pos d → ℝ)
    (_hf : ContDiff ℝ ∞ f) (x : Pos d) (j : Fin d) :
    gradient f x j = fderiv ℝ f x (EuclideanSpace.single j 1) := by
  calc
    gradient f x j = inner ℝ (gradient f x) (EuclideanSpace.single j 1) := by
      rw [EuclideanSpace.inner_single_right]
      simp
    _ = fderiv ℝ f x (EuclideanSpace.single j 1) :=
      inner_gradient_left (f := f) (x := x)
        (y := EuclideanSpace.single j (1 : ℝ))

private theorem positionConstant_gradient_hasCompactSupport (f : Pos d → ℝ)
    (_hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    HasCompactSupport (gradient f) := by
  have hsupport : Function.support (gradient f) ⊆ tsupport f := by
    intro x hx
    have hx' : gradient f x ≠ 0 := by simpa [Function.mem_support] using hx
    by_contra hxt
    have hfd := fderiv_of_notMem_tsupport ℝ hxt
    rw [gradient, hfd] at hx'
    simp at hx'
  have htsupport : tsupport (gradient f) ⊆ tsupport f :=
    closure_minimal hsupport hfc.isCompact.isClosed
  exact IsCompact.of_isClosed_subset hfc.isCompact (isClosed_tsupport _) htsupport

private theorem positionConstant_integrable_a_testGradient (a : Pos d → ℝ)
    (ha : LocallyIntegrableOn a Set.univ volume) (ψ : Pos d → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun q => a q • gradient ψ q) volume := by
  exact (locallyIntegrableOn_univ.mp ha).integrable_smul_right_of_hasCompactSupport
    (hψ.continuous_gradient (by norm_num))
    (positionConstant_gradient_hasCompactSupport ψ hψ hψc)

private theorem positionConstantMomentKernel_mean (η : Pos d → ℝ)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (i : Fin d) :
    ∫ p, positionConstantMomentKernel η i p ∂volume = 0 := by
  let e : Pos d := EuclideanSpace.single i 1
  have hzero := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
    (E := Pos d) (μ := volume)
    (hη.of_le (by norm_num)) hηc e
  change ∫ p, -fderiv ℝ η p e ∂volume = 0
  rw [integral_neg, hzero, neg_zero]

private theorem positionConstantMomentKernel_gradient_mean (η : Pos d → ℝ)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (i : Fin d) :
    ∫ p, gradient (positionConstantMomentKernel η i) p ∂volume = 0 := by
  let ξ := positionConstantMomentKernel η i
  have hξ : ContDiff ℝ ∞ ξ := positionConstantMomentKernel_smooth η hη i
  have hξc : HasCompactSupport ξ := positionConstantMomentKernel_compactSupport η hηc i
  have hξgradc : HasCompactSupport (gradient ξ) :=
    positionConstant_gradient_hasCompactSupport ξ hξ hξc
  have hξgradInt : Integrable (fun p => gradient ξ p) volume :=
    (hξ.continuous_gradient (by norm_num)).integrable_of_hasCompactSupport hξgradc
  ext j
  change (EuclideanSpace.proj j) (∫ p, gradient ξ p ∂volume) = 0
  rw [← ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj j) hξgradInt]
  calc
    ∫ p, (EuclideanSpace.proj j) (gradient ξ p) ∂volume =
        ∫ p, fderiv ℝ ξ p (EuclideanSpace.single j 1) ∂volume := by
      apply integral_congr_ae
      filter_upwards with p
      change gradient ξ p j = _
      exact positionConstant_gradient_coord ξ hξ p j
    _ = 0 := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
      (E := Pos d) (μ := volume)
      (hξ.of_le (by norm_num)) hξc (EuclideanSpace.single j 1)

private theorem positionConstant_integral_phase_mul {f g : Pos d → ℝ} :
    ∫ x : Phase d, f x.q * g x.p ∂volume =
      (∫ q, f q ∂volume) * ∫ p, g p ∂volume := by
  let toPhase : Pos d × Pos d → Phase d := fun z => Phase.mk z.1 z.2
  have hmp : MeasurePreserving toPhase (volume.prod volume) (volume : Measure (Phase d)) := by
    change MeasurePreserving (WithLp.toLp 2) (volume : Measure (Pos d × Pos d)) volume
    simpa only [← Measure.volume_eq_prod] using
      (WithLp.volume_preserving_toLp (Pos d) (Pos d))
  have hemb : MeasurableEmbedding toPhase := by
    change MeasurableEmbedding (WithLp.toLp 2)
    exact (MeasurableEquiv.toLp 2 (Pos d × Pos d)).measurableEmbedding
  calc
    ∫ x : Phase d, f x.q * g x.p ∂volume =
        ∫ z : Pos d × Pos d, f z.1 * g z.2 ∂(volume.prod volume) := by
      symm
      simpa [toPhase, Phase.q, Phase.p, Phase.mk] using
        hmp.integral_comp hemb (fun x : Phase d => f x.q * g x.p)
    _ = (∫ q, f q ∂volume) * ∫ p, g p ∂volume := integral_prod_mul f g

private theorem positionConstant_integrable_phase_mul {f g : Pos d → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    Integrable (fun x : Phase d => f x.q * g x.p) volume := by
  let toPhase : Pos d × Pos d → Phase d := fun z => Phase.mk z.1 z.2
  have hmp : MeasurePreserving toPhase (volume.prod volume) (volume : Measure (Phase d)) := by
    change MeasurePreserving (WithLp.toLp 2) (volume : Measure (Pos d × Pos d)) volume
    simpa only [← Measure.volume_eq_prod] using
      (WithLp.volume_preserving_toLp (Pos d) (Pos d))
  have hemb : MeasurableEmbedding toPhase := by
    change MeasurableEmbedding (WithLp.toLp 2)
    exact (MeasurableEquiv.toLp 2 (Pos d × Pos d)).measurableEmbedding
  have hprod : Integrable (fun z : Pos d × Pos d => f z.1 * g z.2)
      (volume.prod volume) := hf.mul_prod hg
  have hcompEq : ((fun x : Phase d => f x.q * g x.p) ∘ toPhase) =
      fun z : Pos d × Pos d => f z.1 * g z.2 := by
    funext z
    simp [toPhase, Phase.q, Phase.p, Phase.mk]
  have hcomp : Integrable
      ((fun x : Phase d => f x.q * g x.p) ∘ toPhase) (volume.prod volume) := by
    rw [hcompEq]
    exact hprod
  exact (hmp.integrable_comp_emb hemb).mp hcomp

private theorem positionConstant_integrable_phase_inner {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (B : E →L[ℝ] F →L[ℝ] ℝ) {f : Pos d → E} {g : Pos d → F}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    Integrable (fun x : Phase d => B (f x.q) (g x.p)) volume := by
  let toPhase : Pos d × Pos d → Phase d := fun z => Phase.mk z.1 z.2
  have hmp : MeasurePreserving toPhase (volume.prod volume) (volume : Measure (Phase d)) := by
    change MeasurePreserving (WithLp.toLp 2) (volume : Measure (Pos d × Pos d)) volume
    simpa only [← Measure.volume_eq_prod] using
      (WithLp.volume_preserving_toLp (Pos d) (Pos d))
  have hemb : MeasurableEmbedding toPhase := by
    change MeasurableEmbedding (WithLp.toLp 2)
    exact (MeasurableEquiv.toLp 2 (Pos d × Pos d)).measurableEmbedding
  have hprod : Integrable (fun z : Pos d × Pos d => B (f z.1) (g z.2))
      (volume.prod volume) := hf.op_fst_snd (by fun_prop) ⟨‖B‖, B.le_opNorm₂⟩ hg
  have hcompEq : ((fun x : Phase d => B (f x.q) (g x.p)) ∘ toPhase) =
      fun z : Pos d × Pos d => B (f z.1) (g z.2) := by
    funext z
    simp [toPhase, Phase.q, Phase.p, Phase.mk]
  have hcomp : Integrable
      ((fun x : Phase d => B (f x.q) (g x.p)) ∘ toPhase) (volume.prod volume) := by
    rw [hcompEq]
    exact hprod
  exact (hmp.integrable_comp_emb hemb).mp hcomp

private theorem positionConstantMomentKernel_id_integrable (η : Pos d → ℝ)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (i : Fin d) :
    Integrable (fun p : Pos d => positionConstantMomentKernel η i p • p) volume := by
  let ξ := positionConstantMomentKernel η i
  have hξ : ContDiff ℝ ∞ ξ := positionConstantMomentKernel_smooth η hη i
  have hξc : HasCompactSupport ξ := positionConstantMomentKernel_compactSupport η hηc i
  have hsupp : Function.support (fun p : Pos d => ξ p • p) ⊆ tsupport ξ := by
    intro p hp
    have hξp : ξ p ≠ 0 := by
      intro h
      apply hp
      simp [h]
    exact subset_closure hξp
  have htsupp : tsupport (fun p : Pos d => ξ p • p) ⊆ tsupport ξ :=
    closure_minimal hsupp hξc.isCompact.isClosed
  have hfc : HasCompactSupport (fun p : Pos d => ξ p • p) :=
    IsCompact.of_isClosed_subset hξc.isCompact (isClosed_tsupport _) htsupp
  exact (hξ.continuous.smul continuous_id).integrable_of_hasCompactSupport hfc

private theorem positionConstantMomentKernel_inner_id_gradient_integrable
    (η : Pos d → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (i : Fin d) :
    Integrable (fun p : Pos d => inner ℝ p
      (gradient (positionConstantMomentKernel η i) p)) volume := by
  let ξ := positionConstantMomentKernel η i
  have hξ : ContDiff ℝ ∞ ξ := positionConstantMomentKernel_smooth η hη i
  have hξc : HasCompactSupport ξ := positionConstantMomentKernel_compactSupport η hηc i
  have hξgradc : HasCompactSupport (gradient ξ) :=
    positionConstant_gradient_hasCompactSupport ξ hξ hξc
  have hξgradcont : Continuous (gradient ξ) := hξ.continuous_gradient (by norm_num)
  have hsupp : Function.support (fun p : Pos d => inner ℝ p (gradient ξ p)) ⊆
      tsupport (gradient ξ) := by
    intro p hp
    have hgrad : gradient ξ p ≠ 0 := by
      intro h
      apply hp
      simp [h]
    exact subset_closure hgrad
  have htsupp : tsupport (fun p : Pos d => inner ℝ p (gradient ξ p)) ⊆
      tsupport (gradient ξ) := closure_minimal hsupp hξgradc.isCompact.isClosed
  have hfc : HasCompactSupport (fun p : Pos d => inner ℝ p (gradient ξ p)) :=
    IsCompact.of_isClosed_subset hξgradc.isCompact (isClosed_tsupport _) htsupp
  have hcont : Continuous (fun p : Pos d => inner ℝ p (gradient ξ p)) := by fun_prop
  exact hcont.integrable_of_hasCompactSupport hfc

private theorem positionConstantMomentKernel_laplacian_integrable
    (η : Pos d → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (i : Fin d) :
    Integrable (fun p : Pos d => Δ (positionConstantMomentKernel η i) p) volume := by
  let ξ := positionConstantMomentKernel η i
  have hξ : ContDiff ℝ ∞ ξ := positionConstantMomentKernel_smooth η hη i
  have hξc : HasCompactSupport ξ := positionConstantMomentKernel_compactSupport η hηc i
  exact (hξ.of_le (by norm_num)).continuous_laplacian.integrable_of_hasCompactSupport
    hξc.laplacian

private theorem positionConstantMomentKernel_firstMomentVector_early (η : Pos d → ℝ)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηmass : ∫ p, η p ∂volume = 1) (i : Fin d) :
    ∫ p, positionConstantMomentKernel η i p • p ∂volume =
      EuclideanSpace.single i 1 := by
  let ξ := positionConstantMomentKernel η i
  have hξ : ContDiff ℝ ∞ ξ := positionConstantMomentKernel_smooth η hη i
  have hξc : HasCompactSupport ξ := positionConstantMomentKernel_compactSupport η hηc i
  have hsupp : Function.support (fun p : Pos d => ξ p • p) ⊆ tsupport ξ := by
    intro p hp
    have hξp : ξ p ≠ 0 := by
      intro h
      apply hp
      simp [h]
    exact subset_closure hξp
  have htsupp : tsupport (fun p : Pos d => ξ p • p) ⊆ tsupport ξ :=
    closure_minimal hsupp hξc.isCompact.isClosed
  have hξpc : HasCompactSupport (fun p : Pos d => ξ p • p) :=
    IsCompact.of_isClosed_subset hξc.isCompact (isClosed_tsupport _) htsupp
  have hξpInt : Integrable (fun p : Pos d => ξ p • p) volume := by
    exact (hξ.continuous.smul continuous_id).integrable_of_hasCompactSupport hξpc
  ext j
  change (EuclideanSpace.proj j) (∫ p, ξ p • p ∂volume) =
    (EuclideanSpace.proj j) (EuclideanSpace.single i 1)
  rw [← ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj j) hξpInt]
  have hmoment := positionConstantMomentKernel_moment η hη hηc hηmass i j
  calc
    ∫ p, (EuclideanSpace.proj j) (ξ p • p) ∂volume =
        ∫ p, p j * ξ p ∂volume := by
      apply integral_congr_ae
      filter_upwards with p
      simp [EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul, mul_comm]
    _ = if i = j then 1 else 0 := hmoment
    _ = (EuclideanSpace.proj j) (EuclideanSpace.single i 1) := by
      simp [EuclideanSpace.proj, PiLp.proj_apply, EuclideanSpace.single,
        PiLp.single_apply, eq_comm]

private theorem positionConstant_integral_phase_inner_early {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (B : E →L[ℝ] F →L[ℝ] ℝ) {f : Pos d → E} {g : Pos d → F}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    ∫ x : Phase d, B (f x.q) (g x.p) ∂volume =
      B (∫ q, f q ∂volume) (∫ p, g p ∂volume) := by
  let toPhase : Pos d × Pos d → Phase d := fun z => Phase.mk z.1 z.2
  have hmp : MeasurePreserving toPhase (volume.prod volume) (volume : Measure (Phase d)) := by
    change MeasurePreserving (WithLp.toLp 2) (volume : Measure (Pos d × Pos d)) volume
    simpa only [← Measure.volume_eq_prod] using
      (WithLp.volume_preserving_toLp (Pos d) (Pos d))
  have hemb : MeasurableEmbedding toPhase := by
    change MeasurableEmbedding (WithLp.toLp 2)
    exact (MeasurableEquiv.toLp 2 (Pos d × Pos d)).measurableEmbedding
  calc
    ∫ x : Phase d, B (f x.q) (g x.p) ∂volume =
        ∫ z : Pos d × Pos d, B (f z.1) (g z.2) ∂(volume.prod volume) := by
      symm
      simpa [toPhase, Phase.q, Phase.p, Phase.mk] using
        hmp.integral_comp hemb (fun x : Phase d => B (f x.q) (g x.p))
    _ = B (∫ q, f q ∂volume) (∫ p, g p ∂volume) := integral_prod_bilin B hf hg


private theorem positionConstant_integral_phase_inner {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (B : E →L[ℝ] F →L[ℝ] ℝ) {f : Pos d → E} {g : Pos d → F}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    ∫ x : Phase d, B (f x.q) (g x.p) ∂volume =
      B (∫ q, f q ∂volume) (∫ p, g p ∂volume) := by
  let toPhase : Pos d × Pos d → Phase d := fun z => Phase.mk z.1 z.2
  have hmp : MeasurePreserving toPhase (volume.prod volume) (volume : Measure (Phase d)) := by
    change MeasurePreserving (WithLp.toLp 2) (volume : Measure (Pos d × Pos d)) volume
    simpa only [← Measure.volume_eq_prod] using
      (WithLp.volume_preserving_toLp (Pos d) (Pos d))
  have hemb : MeasurableEmbedding toPhase := by
    change MeasurableEmbedding (WithLp.toLp 2)
    exact (MeasurableEquiv.toLp 2 (Pos d × Pos d)).measurableEmbedding
  calc
    ∫ x : Phase d, B (f x.q) (g x.p) ∂volume =
        ∫ z : Pos d × Pos d, B (f z.1) (g z.2) ∂(volume.prod volume) := by
      symm
      simpa [toPhase, Phase.q, Phase.p, Phase.mk] using
        hmp.integral_comp hemb (fun x : Phase d => B (f x.q) (g x.p))
    _ = B (∫ q, f q ∂volume) (∫ p, g p ∂volume) := integral_prod_bilin B hf hg

private theorem positionConstantMomentKernel_firstMomentVector (η : Pos d → ℝ)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηmass : ∫ p, η p ∂volume = 1) (i : Fin d) :
    ∫ p, positionConstantMomentKernel η i p • p ∂volume =
      EuclideanSpace.single i 1 := by
  let ξ := positionConstantMomentKernel η i
  have hξ : ContDiff ℝ ∞ ξ := positionConstantMomentKernel_smooth η hη i
  have hξc : HasCompactSupport ξ := positionConstantMomentKernel_compactSupport η hηc i
  have hsupp : Function.support (fun p : Pos d => ξ p • p) ⊆ tsupport ξ := by
    intro p hp
    have hξp : ξ p ≠ 0 := by
      intro h
      apply hp
      simp [h]
    exact subset_closure hξp
  have htsupp : tsupport (fun p : Pos d => ξ p • p) ⊆ tsupport ξ :=
    closure_minimal hsupp hξc.isCompact.isClosed
  have hξpc : HasCompactSupport (fun p : Pos d => ξ p • p) :=
    IsCompact.of_isClosed_subset hξc.isCompact (isClosed_tsupport _) htsupp
  have hξpInt : Integrable (fun p : Pos d => ξ p • p) volume := by
    exact (hξ.continuous.smul continuous_id).integrable_of_hasCompactSupport hξpc
  ext j
  change (EuclideanSpace.proj j) (∫ p, ξ p • p ∂volume) =
    (EuclideanSpace.proj j) (EuclideanSpace.single i 1)
  rw [← ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj j) hξpInt]
  have hmoment := positionConstantMomentKernel_moment η hη hηc hηmass i j
  calc
    ∫ p, (EuclideanSpace.proj j) (ξ p • p) ∂volume =
        ∫ p, p j * ξ p ∂volume := by
      apply integral_congr_ae
      filter_upwards with p
      simp [EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul, mul_comm]
    _ = if i = j then 1 else 0 := hmoment
    _ = (EuclideanSpace.proj j) (EuclideanSpace.single i 1) := by
      simp [EuclideanSpace.proj, PiLp.proj_apply, EuclideanSpace.single,
        PiLp.single_apply, eq_comm]

private theorem positionConstant_inner_gradient_left_eq_fderiv (f : Pos d → ℝ)
    (x v : Pos d) : inner ℝ (gradient f x) v = fderiv ℝ f x v :=
  inner_gradient_left (f := f) (x := x) (y := v)

private theorem positionConstant_inner_gradient_right_eq_fderiv (f : Pos d → ℝ)
    (x v : Pos d) : inner ℝ v (gradient f x) = fderiv ℝ f x v := by
  rw [real_inner_comm]
  exact positionConstant_inner_gradient_left_eq_fderiv f x v

private theorem positionConstant_integral_laplacian_zero (f : Pos d → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∫ x, Δ f x ∂volume = 0 := by
  have hf₂ : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hd := hf₂.fderiv_right (m := 1) (by norm_num)
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hi (i : Fin d) : Integrable
      (fun x => fderiv ℝ (fun y => fderiv ℝ f y (b i)) x (b i)) volume := by
    exact (((hd.clm_apply contDiff_const).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport
        ((hfc.fderiv_apply (𝕜 := ℝ) (b i)).fderiv_apply (𝕜 := ℝ) (b i))
  simp_rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
    (hd.differentiable one_ne_zero _)]
  rw [integral_finsetSum _ fun i _ => hi i]
  apply Finset.sum_eq_zero
  intro i _
  exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
    (E := Pos d) (μ := volume) (hd.clm_apply contDiff_const)
    (hfc.fderiv_apply (𝕜 := ℝ) (b i)) (b i)

private theorem positionConstantMomentKernel_inner_momentum_gradient_mean
    (η : Pos d → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (i : Fin d) :
    ∫ p, inner ℝ p (gradient (positionConstantMomentKernel η i) p) ∂volume = 0 := by
  let ξ := positionConstantMomentKernel η i
  have hξ : ContDiff ℝ ∞ ξ := positionConstantMomentKernel_smooth η hη i
  have hξc : HasCompactSupport ξ := positionConstantMomentKernel_compactSupport η hηc i
  have hξmean := positionConstantMomentKernel_mean η hη hηc i
  have hcoord (j : Fin d) (p : Pos d) :
      fderiv ℝ (fun x : Pos d => x j) p (EuclideanSpace.single j 1) = 1 := by
    have hp := PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := (2 : ℝ≥0∞))
      (E := fun _ : Fin d => ℝ) p j
    rw [hp.fderiv]
    simp [EuclideanSpace.single, PiLp.proj_apply]
  have hinner (p : Pos d) :
      inner ℝ p (gradient ξ p) =
        ∑ j : Fin d, p j * fderiv ℝ ξ p (EuclideanSpace.single j 1) := by
    have hp : p = ∑ j : Fin d, p j • EuclideanSpace.single j 1 := by
      ext j
      simp [EuclideanSpace.single, Pi.single_apply]
    calc
      inner ℝ p (gradient ξ p) = inner ℝ (gradient ξ p) p := real_inner_comm _ _
      _ = fderiv ℝ ξ p p := inner_gradient_left (f := ξ) (x := p) (y := p)
      _ = ∑ j : Fin d, p j * fderiv ℝ ξ p (EuclideanSpace.single j 1) := by
        rw [congrArg (fderiv ℝ ξ p) hp]
        simp only [map_sum, map_smul, smul_eq_mul]
  have htermInt (j : Fin d) : Integrable
      (fun p : Pos d => p j * fderiv ℝ ξ p (EuclideanSpace.single j 1)) volume := by
    have hcont : Continuous (fun p : Pos d =>
        p j * fderiv ℝ ξ p (EuclideanSpace.single j 1)) :=
      (EuclideanSpace.proj j).continuous.mul
        ((hξ.continuous_fderiv (by norm_num)).clm_apply continuous_const)
    exact hcont.integrable_of_hasCompactSupport
        ((hξc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j 1)).mul_left)
  have hterm (j : Fin d) :
      ∫ p, p j * fderiv ℝ ξ p (EuclideanSpace.single j 1) ∂volume =
        -(∫ p, ξ p ∂volume) := by
    have h₁ : Integrable (fun p : Pos d =>
        fderiv ℝ (fun x : Pos d => x j) p (EuclideanSpace.single j 1) * ξ p) volume := by
      simpa [hcoord j] using (hξ.continuous.integrable_of_hasCompactSupport hξc)
    have h₂ : Integrable (fun p : Pos d =>
        p j * fderiv ℝ ξ p (EuclideanSpace.single j 1)) volume := htermInt j
    have h₃ : Integrable (fun p : Pos d => p j * ξ p) volume := by
      have hcont : Continuous (fun p : Pos d => p j * ξ p) :=
        (EuclideanSpace.proj j).continuous.mul hξ.continuous
      exact hcont.integrable_of_hasCompactSupport hξc.mul_left
    have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := fun p : Pos d => p j) (g := ξ)
      (v := EuclideanSpace.single j 1) (μ := volume) h₁ h₂ h₃
      (by intro p hp; fun_prop) (by intro p hp; exact hξ.differentiable (by norm_num) p)
    simpa [hcoord j] using hparts
  calc
    ∫ p, inner ℝ p (gradient ξ p) ∂volume =
        ∑ j : Fin d, ∫ p, p j * fderiv ℝ ξ p (EuclideanSpace.single j 1) ∂volume := by
      rw [show (fun p : Pos d => inner ℝ p (gradient ξ p)) =
        fun p => ∑ j : Fin d, p j * fderiv ℝ ξ p (EuclideanSpace.single j 1) by
          funext p
          exact hinner p]
      rw [integral_finsetSum _ fun j _ => htermInt j]
    _ = ∑ _j : Fin d, -(∫ p, ξ p ∂volume) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact hterm j
    _ = 0 := by
      have hmean : ∫ p, ξ p ∂volume = 0 := by simpa [ξ] using hξmean
      simp [hmean]

private theorem positionConstant_testDeriv_of_stationary
    (V : Set (Pos d))
    (U : Pos d → ℝ) (γ ε : ℝ)
    (hLip : LocallyLipschitz U) (a : Pos d → ℝ)
    (ha : LocallyIntegrableOn a Set.univ volume)
    (direction : GKEK.KineticOperatorDirection)
    (hstat : GKEK.WeakNegativeGeneratorEquationOn direction
      {x : Phase d | x.p ∈ V} U γ ε (fun x => a x.q) (fun _ => 0))
    (η : Pos d → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηV : tsupport η ⊆ V) (hηmass : ∫ q, η q ∂volume = 1) :
    ∀ i : Fin d, ∀ ψ : Pos d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ q, a q * deriv (fun t : ℝ => ψ (q + t • EuclideanSpace.single i 1)) 0
        ∂volume = 0 := by
  intro i ψ hψ hψc
  let ξ := positionConstantMomentKernel η i
  let T : Phase d → ℝ := fun x =>
    inner ℝ (a x.q • gradient ψ x.q) (ξ x.p • x.p)
  let P : Phase d → ℝ := fun x =>
    inner ℝ (gradient ξ x.p) ((a x.q * ψ x.q) • gradient U x.q)
  let F : Phase d → ℝ := fun x =>
    (a x.q * ψ x.q) * inner ℝ x.p (gradient ξ x.p)
  let D : Phase d → ℝ := fun x => (a x.q * ψ x.q) * ξ x.p
  let L : Phase d → ℝ := fun x => (a x.q * ψ x.q) * Δ ξ x.p
  have hξ : ContDiff ℝ ∞ ξ := positionConstantMomentKernel_smooth η hη i
  have hξc : HasCompactSupport ξ := positionConstantMomentKernel_compactSupport η hηc i
  have hξV : tsupport ξ ⊆ V :=
    (positionConstantMomentKernel_tsupport_subset η i).trans hηV
  have hξgradc : HasCompactSupport (gradient ξ) :=
    positionConstant_gradient_hasCompactSupport ξ hξ hξc
  have hξgradInt : Integrable (fun p : Pos d => gradient ξ p) volume :=
    (hξ.continuous_gradient (by norm_num)).integrable_of_hasCompactSupport hξgradc
  have hξInt : Integrable ξ volume := hξ.continuous.integrable_of_hasCompactSupport hξc
  have hξlapInt : Integrable (fun p : Pos d => Δ ξ p) volume :=
    positionConstantMomentKernel_laplacian_integrable η hη hηc i
  have hξpInt : Integrable (fun p : Pos d => ξ p • p) volume :=
    positionConstantMomentKernel_id_integrable η hη hηc i
  have hξfricInt : Integrable (fun p : Pos d => inner ℝ p (gradient ξ p)) volume :=
    positionConstantMomentKernel_inner_id_gradient_integrable η hη hηc i
  have haGradψ : Integrable (fun q : Pos d => a q • gradient ψ q) volume :=
    positionConstant_integrable_a_testGradient a ha ψ hψ hψc
  have haψGradU : Integrable (fun q : Pos d => (a q * ψ q) • gradient U q) volume :=
    positionConstant_integrable_a_test_gradient U hLip a ha ψ hψ hψc
  have haψ : Integrable (fun q : Pos d => a q * ψ q) volume :=
    positionConstant_integrable_a_mul_test a ha ψ hψ hψc
  have hIT : Integrable T volume := by
    exact positionConstant_integrable_phase_inner (innerSL ℝ) haGradψ hξpInt
  have hIPbase : Integrable (fun x : Phase d =>
      inner ℝ ((a x.q * ψ x.q) • gradient U x.q) (gradient ξ x.p)) volume :=
    positionConstant_integrable_phase_inner (innerSL ℝ) haψGradU hξgradInt
  have hIP : Integrable P volume := by
    change Integrable (fun x : Phase d =>
      inner ℝ (gradient ξ x.p) ((a x.q * ψ x.q) • gradient U x.q)) volume
    apply hIPbase.congr
    filter_upwards with x
    exact real_inner_comm _ _
  have hIF : Integrable F volume :=
    positionConstant_integrable_phase_mul haψ hξfricInt
  have hID : Integrable D volume := positionConstant_integrable_phase_mul haψ hξInt
  have hIL : Integrable L volume := positionConstant_integrable_phase_mul haψ hξlapInt
  have hpoint (x : Phase d) :
      a x.q * (-GKEK.phaseLebesgueAdjointFor direction U γ ε
        (positionConstantProductTest ψ ξ) x) =
        if direction = .forward then
          T x - P x - γ • F x - (γ * (d : ℝ)) • D x - (γ * ε) • L x
        else -T x + P x - γ • F x - (γ * (d : ℝ)) • D x - (γ * ε) • L x := by
    have hsymm : fderiv ℝ U x.q (gradient ξ x.p) =
        fderiv ℝ ξ x.p (gradient U x.q) := by
      calc
        fderiv ℝ U x.q (gradient ξ x.p) =
            inner ℝ (gradient U x.q) (gradient ξ x.p) :=
          (inner_gradient_left (f := U) (x := x.q) (y := gradient ξ x.p)).symm
        _ = inner ℝ (gradient ξ x.p) (gradient U x.q) := real_inner_comm _ _
        _ = fderiv ℝ ξ x.p (gradient U x.q) :=
          inner_gradient_left (f := ξ) (x := x.p) (y := gradient U x.q)
    have htransport : inner ℝ x.p (ξ x.p • gradient ψ x.q) =
        ξ x.p * fderiv ℝ ψ x.q x.p := by
      rw [real_inner_smul_right, real_inner_comm, inner_gradient_left]
    by_cases hForward : direction = .forward
    · subst direction
      simp only [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
        GKEK.spatialLebesgueAdjoint]
      rw [positionConstantProductTest_gradQ ψ ξ hψ x,
        positionConstantProductTest_gradP ψ ξ hξ x,
        positionConstantProductTest_lapP ψ ξ hξ x]
      simp [T, P, F, D, L, positionConstantProductTest,
        inner_add_left, real_inner_smul_right, real_inner_comm]
      rw [hsymm]
      ring
    · have hAdj : direction = .adjoint := by cases direction <;> simp_all
      subst direction
      simp only [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
        GKEK.spatialLebesgueAdjointOfAdjOp]
      rw [positionConstantProductTest_gradQ ψ ξ hψ x,
        positionConstantProductTest_gradP ψ ξ hξ x,
        positionConstantProductTest_lapP ψ ξ hξ x]
      simp [T, P, F, D, L, positionConstantProductTest,
        real_inner_smul_left, real_inner_comm]
      rw [htransport]
      ring
  have hfirst := positionConstantMomentKernel_firstMomentVector_early η hη hηc hηmass i
  have hT : ∫ x, T x ∂volume =
      ∫ q, a q * deriv (fun t : ℝ => ψ (q + t • EuclideanSpace.single i 1)) 0
        ∂volume := by
    have hcoord : (∫ q, a q • gradient ψ q ∂volume) i =
        ∫ q, a q * fderiv ℝ ψ q (EuclideanSpace.single i 1) ∂volume := by
      calc
        (∫ q, a q • gradient ψ q ∂volume) i =
            (EuclideanSpace.proj i) (∫ q, a q • gradient ψ q ∂volume) := by rfl
        _ = ∫ q, (EuclideanSpace.proj i) (a q • gradient ψ q) ∂volume :=
          (ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i) haGradψ).symm
        _ = ∫ q, a q * fderiv ℝ ψ q (EuclideanSpace.single i 1) ∂volume := by
          apply integral_congr_ae
          filter_upwards with q
          change (a q • gradient ψ q) i = _
          simp only [PiLp.smul_apply, smul_eq_mul]
          rw [positionConstant_gradient_coord ψ hψ q i]
    have hTfun : T = fun x : Phase d =>
        innerSL ℝ (a x.q • gradient ψ x.q) (ξ x.p • x.p) := by
      funext x
      simp only [T, innerSL_apply_apply]
    calc
      ∫ x, T x ∂volume = inner ℝ
          (∫ q, a q • gradient ψ q ∂volume)
          (∫ p, ξ p • p ∂volume) := by
        rw [hTfun]
        rw [← innerSL_apply_apply]
        exact positionConstant_integral_phase_inner_early (innerSL ℝ) haGradψ hξpInt
      _ = (∫ q, a q • gradient ψ q ∂volume) i := by
        rw [hfirst]
        simp [EuclideanSpace.inner_single_right]
      _ = ∫ q, a q * fderiv ℝ ψ q (EuclideanSpace.single i 1) ∂volume := hcoord
      _ = ∫ q, a q * deriv
          (fun t : ℝ => ψ (q + t • EuclideanSpace.single i 1)) 0 ∂volume := by
        apply integral_congr_ae
        filter_upwards with q
        rw [positionConstant_path_deriv ψ hψ q i]
  have hPzero : ∫ x, P x ∂volume = 0 := by
    have hPfun : P = fun x : Phase d => innerSL ℝ
        ((a x.q * ψ x.q) • gradient U x.q) (gradient ξ x.p) := by
      funext x
      change inner ℝ (gradient ξ x.p) ((a x.q * ψ x.q) • gradient U x.q) = _
      rw [innerSL_apply_apply, real_inner_comm]
    have hPint : ∫ x, P x ∂volume = inner ℝ
        (∫ q, (a q * ψ q) • gradient U q ∂volume)
        (∫ p, gradient ξ p ∂volume) := by
      calc
        ∫ x : Phase d, P x ∂volume = ∫ x : Phase d, innerSL ℝ
            ((a x.q * ψ x.q) • gradient U x.q) (gradient ξ x.p) ∂volume := by
          rw [hPfun]
        _ = inner ℝ (∫ q, (a q * ψ q) • gradient U q ∂volume)
            (∫ p, gradient ξ p ∂volume) := by
          rw [← innerSL_apply_apply]
          exact positionConstant_integral_phase_inner_early (innerSL ℝ) haψGradU hξgradInt
    rw [hPint]
    rw [positionConstantMomentKernel_gradient_mean η hη hηc i]
    simp
  have hFzero : ∫ x, F x ∂volume = 0 := by
    rw [show ∫ x, F x ∂volume =
      (∫ q, a q * ψ q ∂volume) * ∫ p, inner ℝ p (gradient ξ p) ∂volume by
        simpa [F] using positionConstant_integral_phase_mul
          (f := fun q => a q * ψ q) (g := fun p => inner ℝ p (gradient ξ p))]
    rw [positionConstantMomentKernel_inner_momentum_gradient_mean η hη hηc i]
    simp
  have hDzero : ∫ x, D x ∂volume = 0 := by
    rw [show ∫ x, D x ∂volume =
      (∫ q, a q * ψ q ∂volume) * ∫ p, ξ p ∂volume by
        simpa [D] using positionConstant_integral_phase_mul
          (f := fun q => a q * ψ q) (g := fun p => ξ p)]
    rw [positionConstantMomentKernel_mean η hη hηc i]
    simp
  have hLzero : ∫ x, L x ∂volume = 0 := by
    rw [show ∫ x, L x ∂volume =
      (∫ q, a q * ψ q ∂volume) * ∫ p, Δ ξ p ∂volume by
        simpa [L] using positionConstant_integral_phase_mul
          (f := fun q => a q * ψ q) (g := fun p => Δ ξ p)]
    rw [positionConstant_integral_laplacian_zero ξ hξ hξc]
    simp
  let Z : Phase d → ℝ := fun x =>
    γ • F x + ((γ * (d : ℝ)) • D x + (γ * ε) • L x)
  have hscaledF : Integrable (fun x : Phase d => γ • F x) volume := hIF.smul γ
  have hscaledD : Integrable (fun x : Phase d => (γ * (d : ℝ)) • D x) volume :=
    hID.smul (γ * (d : ℝ))
  have hscaledL : Integrable (fun x : Phase d => (γ * ε) • L x) volume :=
    hIL.smul (γ * ε)
  have hZInt : Integrable Z volume := by
    change Integrable ((fun x => γ • F x) +
      ((fun x => (γ * (d : ℝ)) • D x) + (fun x => (γ * ε) • L x))) volume
    exact hscaledF.add (hscaledD.add hscaledL)
  have hZzero : ∫ x, Z x ∂volume = 0 := by
    calc
      ∫ x, Z x ∂volume =
          ∫ x, γ • F x + ((γ * (d : ℝ)) • D x + (γ * ε) • L x) ∂volume := rfl
      _ = (∫ x, γ • F x ∂volume) +
          ∫ x, (γ * (d : ℝ)) • D x + (γ * ε) • L x ∂volume :=
        integral_add hscaledF (hscaledD.add hscaledL)
      _ = (∫ x, γ • F x ∂volume) +
          ((∫ x, (γ * (d : ℝ)) • D x ∂volume) +
            ∫ x, (γ * ε) • L x ∂volume) := by
        rw [integral_add hscaledD hscaledL]
      _ = 0 := by
        rw [hIF.integral_smul γ, hID.integral_smul (γ * (d : ℝ)),
          hIL.integral_smul (γ * ε), hFzero, hDzero, hLzero]
        simp
  have hformulaForward (hForward : direction = .forward) : ∫ x, a x.q *
      (-GKEK.phaseLebesgueAdjointFor .forward U γ ε
        (positionConstantProductTest ψ ξ) x) ∂volume =
      ∫ q, a q * deriv
        (fun t : ℝ => ψ (q + t • EuclideanSpace.single i 1)) 0 ∂volume := by
    have hEqFun : (fun x : Phase d => a x.q *
        (-GKEK.phaseLebesgueAdjointFor .forward U γ ε
          (positionConstantProductTest ψ ξ) x)) = fun x => T x - P x - Z x := by
      funext x
      calc
        _ = if direction = .forward then
            T x - P x - γ • F x - (γ * (d : ℝ)) • D x - (γ * ε) • L x
          else -T x + P x - γ • F x - (γ * (d : ℝ)) • D x - (γ * ε) • L x := by
            have hx := hpoint x
            rw [hForward] at hx
            simpa [hForward] using hx
        _ = T x - P x - Z x := by
          simp [hForward, Z, smul_eq_mul]
          ring
    calc
      ∫ x, a x.q * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε
          (positionConstantProductTest ψ ξ) x) ∂volume =
          (∫ x, T x ∂volume - ∫ x, P x ∂volume) - ∫ x, Z x ∂volume := by
        calc
          _ = ∫ x, T x - P x - Z x ∂volume := by rw [hEqFun]
          _ = (∫ x, T x - P x ∂volume) - ∫ x, Z x ∂volume := by
            exact integral_sub (hIT.sub hIP) hZInt
          _ = (∫ x, T x ∂volume - ∫ x, P x ∂volume) - ∫ x, Z x ∂volume := by
            rw [integral_sub hIT hIP]
      _ = ∫ q, a q * deriv
          (fun t : ℝ => ψ (q + t • EuclideanSpace.single i 1)) 0 ∂volume := by
        rw [hT, hPzero, hZzero]
        simp
  have hformulaAdjoint (hAdj : direction = .adjoint) : ∫ x, a x.q *
      (-GKEK.phaseLebesgueAdjointFor .adjoint U γ ε
        (positionConstantProductTest ψ ξ) x) ∂volume =
      -(∫ q, a q * deriv
        (fun t : ℝ => ψ (q + t • EuclideanSpace.single i 1)) 0 ∂volume) := by
    have hEqFun : (fun x : Phase d => a x.q *
        (-GKEK.phaseLebesgueAdjointFor .adjoint U γ ε
          (positionConstantProductTest ψ ξ) x)) = fun x => -T x + P x - Z x := by
      funext x
      calc
        _ = if direction = .forward then
            T x - P x - γ • F x - (γ * (d : ℝ)) • D x - (γ * ε) • L x
          else -T x + P x - γ • F x - (γ * (d : ℝ)) • D x - (γ * ε) • L x := by
            have hx := hpoint x
            rw [hAdj] at hx
            simpa [hAdj] using hx
        _ = -T x + P x - Z x := by
          simp [hAdj, Z, smul_eq_mul]
          ring
    calc
      ∫ x, a x.q * (-GKEK.phaseLebesgueAdjointFor .adjoint U γ ε
          (positionConstantProductTest ψ ξ) x) ∂volume =
          (∫ x, P x ∂volume - ∫ x, T x ∂volume) - ∫ x, Z x ∂volume := by
        calc
          _ = ∫ x, P x - T x - Z x ∂volume := by
            calc
              ∫ x, a x.q * (-GKEK.phaseLebesgueAdjointFor .adjoint U γ ε
                  (positionConstantProductTest ψ ξ) x) ∂volume =
                  ∫ x, -T x + P x - Z x ∂volume := by rw [hEqFun]
              _ = ∫ x, P x - T x - Z x ∂volume := by
                congr 1
                funext x
                ring
          _ = (∫ x, P x - T x ∂volume) - ∫ x, Z x ∂volume := by
            exact integral_sub (hIP.sub hIT) hZInt
          _ = (∫ x, P x ∂volume - ∫ x, T x ∂volume) - ∫ x, Z x ∂volume := by
            rw [integral_sub hIP hIT]
      _ = -(∫ q, a q * deriv
          (fun t : ℝ => ψ (q + t • EuclideanSpace.single i 1)) 0 ∂volume) := by
        rw [hPzero, hT, hZzero]
        simp
  have hformula : ∫ x, a x.q *
      (-GKEK.phaseLebesgueAdjointFor direction U γ ε
        (positionConstantProductTest ψ ξ) x) ∂volume =
      if direction = .forward then ∫ q, a q * deriv
          (fun t : ℝ => ψ (q + t • EuclideanSpace.single i 1)) 0 ∂volume
      else -(∫ q, a q * deriv
          (fun t : ℝ => ψ (q + t • EuclideanSpace.single i 1)) 0 ∂volume) := by
    by_cases hForward : direction = .forward
    · simpa [hForward] using hformulaForward hForward
    · have hAdj : direction = .adjoint := by cases direction <;> simp_all
      simpa [hAdj] using hformulaAdjoint hAdj
  have htest : GKEK.IsPhaseTest (positionConstantProductTest ψ ξ) :=
    ⟨positionConstantProductTest_smooth ψ ξ hψ hξ,
      positionConstantProductTest_hasCompactSupport ψ ξ hψc hξc⟩
  have hsupport : tsupport (positionConstantProductTest ψ ξ) ⊆
      {x : Phase d | x.p ∈ V} :=
    positionConstantProductTest_support_momentum_subset V ψ ξ hψc hξc hξV
  obtain ⟨_, _, _, hweak⟩ := hstat
  have hsetzero : ∫ x in {x : Phase d | x.p ∈ V},
      a x.q * (-GKEK.phaseLebesgueAdjointFor direction U γ ε
        (positionConstantProductTest ψ ξ) x) ∂volume = 0 := by
    have h := hweak (positionConstantProductTest ψ ξ) htest hsupport
    simpa [positionConstantProductTest] using h
  have hzeroOutside (x : Phase d) (hx : x ∉ {x : Phase d | x.p ∈ V}) :
      a x.q * (-GKEK.phaseLebesgueAdjointFor direction U γ ε
        (positionConstantProductTest ψ ξ) x) = 0 := by
    have hnot : x.p ∉ tsupport ξ := by
      intro hp
      exact hx (hξV hp)
    have hξ0 : ξ x.p = 0 := image_eq_zero_of_notMem_tsupport hnot
    have hgrad0 : gradient ξ x.p = 0 := by
      rw [gradient, fderiv_of_notMem_tsupport ℝ hnot]
      simp
    have hlap0 : Δ ξ x.p = 0 := image_eq_zero_of_notMem_tsupport
      (fun hlap => hnot (TauCeti.tsupport_laplacian_subset ξ hlap))
    have hT0 : T x = 0 := by
      dsimp [T]
      rw [hξ0]
      simp
    have hP0 : P x = 0 := by
      dsimp [P]
      rw [hgrad0]
      simp
    have hF0 : F x = 0 := by dsimp [F]; rw [hgrad0]; simp
    have hD0 : D x = 0 := by dsimp [D]; rw [hξ0]; simp
    have hL0 : L x = 0 := by dsimp [L]; rw [hlap0]; simp
    rw [hpoint x]
    by_cases hForward : direction = .forward
    · simp [hForward, hT0, hP0, hF0, hD0, hL0]
    · simp [hForward, hT0, hP0, hF0, hD0, hL0]
  have hfullzero : ∫ x,
      a x.q * (-GKEK.phaseLebesgueAdjointFor direction U γ ε
        (positionConstantProductTest ψ ξ) x) ∂volume = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzeroOutside]
    exact hsetzero
  by_cases hForward : direction = .forward
  · rw [hForward] at hfullzero
    rw [hformulaForward hForward] at hfullzero
    exact hfullzero
  · have hAdj : direction = .adjoint := by cases direction <;> simp_all
    rw [hAdj] at hfullzero
    rw [hformulaAdjoint hAdj] at hfullzero
    exact neg_eq_zero.mp hfullzero

/-- The moment tests step in the proof of Lemma (ca:lem:position-constant): the momentum tests
recover every position derivative identity and force the stationary density `a(q)` to be constant
almost everywhere. -/
theorem positionConstantMomentTests {d : ℕ}
    (V : Set (Pos d)) (hVopen : IsOpen V) (hVnonempty : V.Nonempty)
    (U : Pos d → ℝ) (γ ε : ℝ) (_hγ : 0 < γ) (_hε : 0 < ε)
    (hLip : LocallyLipschitz U) (a : Pos d → ℝ)
    (ha : LocallyIntegrableOn a Set.univ volume)
    (direction : GKEK.KineticOperatorDirection)
    (hstat : GKEK.WeakNegativeGeneratorEquationOn direction
      {x : Phase d | x.p ∈ V} U γ ε (fun x => a x.q) (fun _ => 0)) :
    ∃ η : Pos d → ℝ,
      ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      (∀ q, 0 ≤ η q) ∧ tsupport η ⊆ V ∧ ∫ q, η q ∂volume = 1 ∧
      (∀ i j : Fin d,
        ∫ q, q j * (-deriv (fun t : ℝ => η (q + t • EuclideanSpace.single i 1)) 0)
          ∂volume = if i = j then 1 else 0) ∧
      (∀ i : Fin d, ∀ ψ : Pos d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∫ q, a q * deriv (fun t : ℝ => ψ (q + t • EuclideanSpace.single i 1)) 0
          ∂volume = 0) ∧
      ∃ c : ℝ, a =ᵐ[volume] fun _ => c := by
  obtain ⟨η, hη, hηc, hη0, hηV, hηmass, hηmom⟩ :=
    positionConstantMomentTestWitness V hVopen hVnonempty
  have hderiv := positionConstant_testDeriv_of_stationary
    V U γ ε hLip a ha direction hstat η hη hηc hηV hηmass
  obtain ⟨c, hconst⟩ := positionConstant_testDeriv_ae_const a ha hderiv
  exact ⟨η, hη, hηc, hη0, hηV, hηmass, hηmom, hderiv, c, hconst⟩


end GKEK.Internal.Cauchy

end
