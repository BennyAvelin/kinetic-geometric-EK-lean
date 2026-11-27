/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.BcThmBogKernelBounds
public import GeometricKineticEK.Helper.Wells.BcThmBogTruncatedGradient
public import GeometricKineticEK.Helper.Wells.BcThmBogSmoothTruncations
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Smooth-data limit for the Bogovskii field
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set Topology
open scoped ContDiff ENNReal InnerProductSpace

-- Keep local typeclass instances explicitly named.
set_option linter.style.haveILetI false

namespace GKEK.Internal.Wells

private def bcBogSmoothTheta {d : ℕ} (psi : GKEK.Pos d → ℝ) : GKEK.Pos d → ℝ :=
  fun x => ((2 : ℝ) ^ d)⁻¹ * psi ((2 : ℝ)⁻¹ • x)

private theorem bcBogSmoothTheta_properties {d : ℕ}
    (psi : GKEK.Pos d → ℝ) (hψ_smooth : ContDiff ℝ ∞ psi)
    (hψ_compact : HasCompactSupport psi)
    (hψ_support : tsupport psi ⊆ Metric.ball (0 : GKEK.Pos d) (1 / 2))
    (hψ_unit : ∫ x, psi x ∂volume = 1) :
    ContDiff ℝ ∞ (bcBogSmoothTheta psi) ∧
    HasCompactSupport (bcBogSmoothTheta psi) ∧
    tsupport (bcBogSmoothTheta psi) ⊆ Metric.ball 0 1 ∧
    ∫ x, bcBogSmoothTheta psi x ∂volume = 1 ∧
    GKEK.Internal.Wells.bogovskiiUnitProfile (bcBogSmoothTheta psi) = psi := by
  let θ := bcBogSmoothTheta psi
  let c : ℝ := (2 : ℝ)⁻¹
  have hc : c ≠ 0 := by norm_num [c]
  have hcpos : 0 < c := by norm_num [c]
  have hsmooth : ContDiff ℝ ∞ θ := by
    change ContDiff ℝ ∞ (fun x => ((2 : ℝ) ^ d)⁻¹ * psi ((2 : ℝ)⁻¹ • x))
    fun_prop
  have hcompact : HasCompactSupport θ := by
    change HasCompactSupport (fun x => ((2 : ℝ) ^ d)⁻¹ * psi (c • x))
    exact (hψ_compact.comp_smul hc).mul_left
  have hsupport : tsupport θ ⊆ Metric.ball (0 : GKEK.Pos d) 1 := by
    intro x hx
    let e : GKEK.Pos d ≃ₜ GKEK.Pos d := Homeomorph.smulOfNeZero c hc
    have hxψ : e x ∈ tsupport psi := by
      have himage : e '' tsupport θ ⊆ tsupport psi := by
        change e '' closure (Function.support θ) ⊆ closure (Function.support psi)
        rw [e.image_closure]
        apply closure_minimal
        · rintro y ⟨z, hz, rfl⟩
          have hne : psi (c • z) ≠ 0 := by
            intro hzero
            apply hz
            simp [θ, bcBogSmoothTheta, c, hzero]
          exact (subset_tsupport psi) hne
        · exact isClosed_closure
      exact himage ⟨x, hx, rfl⟩
    have hball := hψ_support hxψ
    rw [Metric.mem_ball, dist_zero_right] at hball ⊢
    change ‖c • x‖ < 1 / 2 at hball
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcpos] at hball
    nlinarith [hball]
  have hmap : Measure.map (fun x : GKEK.Pos d => c • x) volume =
      ENNReal.ofReal (abs (c ^ Module.finrank ℝ (GKEK.Pos d))⁻¹) • volume :=
    MeasureTheory.Measure.map_addHaar_smul volume hc
  have hchange :
      ∫ x : GKEK.Pos d, psi (c • x) ∂volume =
        ∫ x : GKEK.Pos d, psi x ∂Measure.map (fun x : GKEK.Pos d => c • x) volume := by
    symm
    exact MeasureTheory.integral_map (measurable_const_smul c).aemeasurable
      (hψ_smooth.continuous.measurable.aestronglyMeasurable)
  have hdim : Module.finrank ℝ (GKEK.Pos d) = d := by
    simp [GKEK.Pos]
  have hfactor :
      (ENNReal.ofReal (abs (c ^ Module.finrank ℝ (GKEK.Pos d))⁻¹)).toReal = (2 : ℝ) ^ d := by
    rw [hdim]
    simp [c]
  have hmass : ∫ x, θ x ∂volume = 1 := by
    have hscaled : ∫ x, psi (c • x) ∂volume = (2 : ℝ) ^ d := by
      calc
        _ = ∫ x, psi x ∂Measure.map (fun x : GKEK.Pos d => c • x) volume := hchange
        _ = (ENNReal.ofReal (abs (c ^ Module.finrank ℝ (GKEK.Pos d))⁻¹)).toReal *
            ∫ x, psi x ∂volume := by
          rw [hmap, MeasureTheory.integral_smul_measure]
          simp only [smul_eq_mul]
        _ = (2 : ℝ) ^ d := by rw [hfactor, hψ_unit]; ring
    calc
      ∫ x, θ x ∂volume = ((2 : ℝ) ^ d)⁻¹ * ∫ x, psi (c • x) ∂volume := by
        simp [θ, bcBogSmoothTheta, c, integral_const_mul]
      _ = 1 := by rw [hscaled]; field_simp
  have hprofile : GKEK.Internal.Wells.bogovskiiUnitProfile θ = psi := by
    funext x
    simp [GKEK.Internal.Wells.bogovskiiUnitProfile, θ, bcBogSmoothTheta,
      smul_smul]
  exact ⟨hsmooth, hcompact, hsupport, hmass, hprofile⟩

private theorem bcBogSmoothDataLimit_coord_le_norm {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) (i : ι) : |v i| ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq]
  apply (Real.le_sqrt (abs_nonneg _) (Finset.sum_nonneg fun k _ => sq_nonneg ‖v k‖)).2
  have hcoord : ‖v i‖ ^ 2 ≤ ∑ k : ι, ‖v k‖ ^ 2 :=
    Finset.single_le_sum (s := Finset.univ) (fun k hk => sq_nonneg ‖v k‖) (Finset.mem_univ i)
  simpa [Real.norm_eq_abs, sq_abs] using hcoord

private theorem bcBogSmoothDataLimit_pair_tendsto_integral_mul
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : ℕ → α → ℝ) (fLim g : α → ℝ)
    (hf : ∀ n, MemLp (f n) (2 : ℝ≥0∞) μ) (hfLim : MemLp fLim (2 : ℝ≥0∞) μ)
    (hg : MemLp g (2 : ℝ≥0∞) μ)
    (hconv : Tendsto (fun n => eLpNorm (f n - fLim) (2 : ℝ≥0∞) μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x * g x ∂μ) atTop (𝓝 (∫ x, fLim x * g x ∂μ)) := by
  letI bcBogSmoothDataLimitScalarLpInner : InnerProductSpace ℝ (Lp ℝ 2 μ) :=
    MeasureTheory.L2.innerProductSpace (α := α) (E := ℝ) (μ := μ)
  let u : ℕ → Lp ℝ (2 : ℝ≥0∞) μ := fun n => (hf n).toLp (f n)
  let uLim : Lp ℝ (2 : ℝ≥0∞) μ := hfLim.toLp fLim
  have hu : Tendsto u atTop (𝓝 uLim) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf fLim hfLim).2 hconv
  have hpair : Tendsto (fun n => (u n, hg.toLp g)) atTop (𝓝 (uLim, hg.toLp g)) := by
    simpa only [nhds_prod_eq] using hu.prodMk (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => hg.toLp g) atTop (𝓝 (hg.toLp g)))
  have hinner : Tendsto (fun n => ⟪u n, hg.toLp g⟫_ℝ) atTop
      (𝓝 ⟪uLim, hg.toLp g⟫_ℝ) :=
    (continuous_inner.tendsto (uLim, hg.toLp g)).comp hpair
  have hterm (n : ℕ) : ⟪u n, hg.toLp g⟫_ℝ = ∫ x, f n x * g x ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hf n).coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    simp [u, hfx, hgx, mul_comm]
  have htermLim : ⟪uLim, hg.toLp g⟫_ℝ = ∫ x, fLim x * g x ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hfLim.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    simp [uLim, hfx, hgx, mul_comm]
  simpa only [hterm, htermLim] using hinner

private theorem bcBogSmoothDataLimit_tsupport_finset_sum {d : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → GKEK.Pos d → ℝ) :
    tsupport (fun x => ∑ k ∈ s, f k x) ⊆ ⋃ k ∈ s, tsupport (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hsum : (fun x => ∑ k ∈ insert a s, f k x) =
          fun x => f a x + ∑ k ∈ s, f k x := by
        funext x
        simp [ha]
      rw [hsum]
      calc
        tsupport (fun x => f a x + ∑ k ∈ s, f k x) ⊆
            tsupport (f a) ∪ tsupport (fun x => ∑ k ∈ s, f k x) := tsupport_add ..
        _ ⊆ tsupport (f a) ∪ ⋃ k ∈ s, tsupport (f k) :=
          Set.union_subset_union subset_rfl ih
        _ = ⋃ k ∈ insert a s, tsupport (f k) := by simp

-- Weak compactness and Mazur convexification produce nested finite sums in this proof.
set_option maxHeartbeats 400000 in
/-- Proves the smooth data limit step in the proof of the Bogovskii right inverse on a cube. The
cutoff gradients have one weak limit, which supplies the global weak derivative and the explicit
smooth compactly supported approximation required by `HasH01Closure`. -/
theorem bc_bog_smooth_data_limit {d : ℕ} (hd : 0 < d)
    (psi : GKEK.Pos d → ℝ) (hψ_smooth : ContDiff ℝ ∞ psi)
    (hψ_compact : HasCompactSupport psi)
    (hψ_support : tsupport psi ⊆ Metric.ball (0 : GKEK.Pos d) (1 / 2))
    (hψ_unit : ∫ x, psi x ∂volume = 1)
    (f : GKEK.Pos d → ℝ) (hf_smooth : ContDiff ℝ ∞ f)
    (hf_compact : HasCompactSupport f)
    (hf_support : tsupport f ⊆ {x : GKEK.Pos d | ∀ i : Fin d, |x i| < 1 / 2})
    (hmean : ∫ x in {x : GKEK.Pos d | ∀ i : Fin d, |x i| < 1 / 2}, f x ∂volume = 0) :
    let Q₁ : Set (GKEK.Pos d) := {x | ∀ i : Fin d, |x i| < 1 / 2}
    let C2 := GKEK.Internal.Wells.bogovskiiC2 psi
    let u := GKEK.Internal.Wells.bogovskiiField Q₁ psi hψ_smooth hψ_compact f
    ∃ DW : Fin d → Fin d → GKEK.Pos d → ℝ,
      (∀ i j, MemLp (DW i j) 2 volume) ∧
      (∀ i j phi, ContDiff ℝ ∞ phi → HasCompactSupport phi →
        ∫ x, (u x i) * fderiv ℝ phi x (EuclideanSpace.single j 1) ∂volume =
          -∫ x, DW i j x * phi x ∂volume) ∧
      HasH01Closure Q₁ u DW ∧
      eLpNorm (fun x => Real.sqrt (∑ i, ∑ j, (DW i j x) ^ 2)) 2 volume ≤
        ENNReal.ofReal C2 * eLpNorm f 2 volume := by
  classical
  let Q₁ : Set (GKEK.Pos d) := {x | ∀ i : Fin d, |x i| < 1 / 2}
  let C2 : ℝ := GKEK.Internal.Wells.bogovskiiC2 psi
  let theta : GKEK.Pos d → ℝ := bcBogSmoothTheta psi
  let u : GKEK.Pos d → GKEK.Pos d :=
    GKEK.Internal.Wells.bogovskiiField Q₁ psi hψ_smooth hψ_compact f
  obtain ⟨hθ_smooth, hθ_compact, hθ_support, hθ_unit, hθ_profile⟩ :=
    bcBogSmoothTheta_properties psi hψ_smooth hψ_compact hψ_support hψ_unit
  have hf_mem : MemLp f 2 volume :=
    hf_smooth.continuous.memLp_of_hasCompactSupport hf_compact
  have hfQ_mem : MemLp f 2 (volume.restrict Q₁) :=
    hf_mem.mono_measure (Measure.restrict_le_self)
  let ε : ℕ → ℝ := fun n => ((n : ℝ) + 3)⁻¹
  have hε_pos (n : ℕ) : 0 < ε n := by
    dsimp [ε]
    positivity
  have hε_half (n : ℕ) : ε n < 1 / 2 := by
    dsimp [ε]
    have hn : 2 < (n : ℝ) + 3 := by
      have hnc : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hpos : (0 : ℝ) < (n : ℝ) + 3 := by linarith
    field_simp
    linarith
  have hden : Tendsto (fun n : ℕ => (n : ℝ) + 3) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop b)] with n hn
    linarith
  have hε_zero : Tendsto ε atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => ((n : ℝ) + 3)⁻¹) atTop (𝓝 0)
    exact tendsto_inv_atTop_zero.comp hden
  let uε : ℕ → GKEK.Pos d → GKEK.Pos d := fun n x =>
    ∫ y in Q₁, f y • (if x = y then 0 else
      ∫ t in Set.Icc (ε n) 1,
        (psi (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (x-y)) ∂volume) ∂volume
  have htrunc (n : ℕ) :=
    bc_bog_smooth_truncations hd (ε n) (hε_pos n) (hε_half n)
      (Set.Icc (ε n) 1) Set.ordConnected_Icc measurableSet_Icc (by intro t ht; exact ht)
      psi psi f hψ_smooth hψ_compact hψ_support hf_smooth hf_compact
      hψ_smooth hψ_compact hψ_support hf_support
  have htrunc_data (n : ℕ) :
      ContDiff ℝ ∞ (uε n) ∧ HasCompactSupport (uε n) ∧ tsupport (uε n) ⊆ Q₁ := by
    have h := (htrunc n).2.2.2.2 0 ⟨0, by omega⟩
    rcases h with ⟨_, hs, hc, hsup, _⟩
    constructor
    · exact hs
    constructor
    · exact hc
    · exact hsup
  have hgrad_bound (n : ℕ) :
      eLpNorm (fun x => Real.sqrt (∑ k : Fin d, ∑ j : Fin d,
        (fderiv ℝ (fun z => uε n z k) x (EuclideanSpace.single j 1)) ^ 2)) 2 volume ≤
        ENNReal.ofReal C2 * eLpNorm f 2 volume := by
    have h := bc_bog_truncated_gradient hd theta hθ_smooth hθ_compact hθ_support
      hθ_unit f hf_smooth hf_compact hf_support hmean (ε n) (hε_pos n) (hε_half n)
    simpa [theta, uε, Q₁, C2, hθ_profile, GKEK.Internal.Wells.bogovskiiC2] using h.2
  let T := EuclideanSpace ℝ (Fin d × Fin d)
  let A : ℕ → GKEK.Pos d → T := fun n x =>
    WithLp.toLp 2 (fun ij =>
      fderiv ℝ (fun z => uε n z ij.1) x (EuclideanSpace.single ij.2 1))
  have hcoord_smooth (n : ℕ) (i : Fin d) :
      ContDiff ℝ ∞ (fun x : GKEK.Pos d => uε n x i) := by
    exact ContDiff.continuousLinearMap_comp (EuclideanSpace.proj i) (htrunc_data n).1
  have hAcoord_cont (n : ℕ) (ij : Fin d × Fin d) :
      Continuous (fun x => fderiv ℝ (fun z => uε n z ij.1) x
        (EuclideanSpace.single ij.2 1)) := by
    exact ((hcoord_smooth n ij.1).continuous_fderiv (by simp)).clm_apply continuous_const
  have hA_cont (n : ℕ) : Continuous (A n) := by
    change Continuous (fun x => WithLp.toLp 2 (fun ij : Fin d × Fin d =>
      fderiv ℝ (fun z => uε n z ij.1) x (EuclideanSpace.single ij.2 1)))
    have hPi : Continuous (fun x : GKEK.Pos d => fun ij : Fin d × Fin d =>
        fderiv ℝ (fun z => uε n z ij.1) x (EuclideanSpace.single ij.2 1)) := by
      apply continuous_pi
      exact hAcoord_cont n
    exact Continuous.comp (PiLp.continuous_toLp (2 : ℝ≥0∞)
      (β := fun _ : Fin d × Fin d => ℝ)) hPi
  have hA_norm (n : ℕ) (x : GKEK.Pos d) :
      ‖A n x‖ = Real.sqrt (∑ i : Fin d, ∑ j : Fin d,
        (fderiv ℝ (fun z => uε n z i) x (EuclideanSpace.single j 1)) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [A, Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs]
  have hA_bound (n : ℕ) : eLpNorm (fun x => ‖A n x‖) 2 volume ≤
      ENNReal.ofReal C2 * eLpNorm f 2 volume := by
    calc
      eLpNorm (fun x => ‖A n x‖) 2 volume =
          eLpNorm (fun x => Real.sqrt (∑ i : Fin d, ∑ j : Fin d,
            (fderiv ℝ (fun z => uε n z i) x (EuclideanSpace.single j 1)) ^ 2)) 2 volume := by
          apply eLpNorm_congr_ae
          exact Filter.Eventually.of_forall (hA_norm n)
      _ ≤ ENNReal.ofReal C2 * eLpNorm f 2 volume := hgrad_bound n
  have hA_bound_vec (n : ℕ) : eLpNorm (A n) 2 volume ≤
      ENNReal.ofReal C2 * eLpNorm f 2 volume := by
    rw [← eLpNorm_norm (A n) (hA_cont n).aestronglyMeasurable]
    exact hA_bound n
  have hRfinite : ENNReal.ofReal C2 * eLpNorm f 2 volume < (∞ : ℝ≥0∞) :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_mem.eLpNorm_lt_top
  have hA_mem (n : ℕ) : MemLp (A n) 2 volume := by
    rw [memLp_iff, ← eLpNorm_norm (A n) (hA_cont n).aestronglyMeasurable]
    exact lt_of_le_of_lt (hA_bound n) hRfinite
  let H := MeasureTheory.Lp (α := GKEK.Pos d) T 2 (volume : Measure (GKEK.Pos d))
  let Dseq : ℕ → H := fun n => (hA_mem n).toLp (A n)
  have hDseq_norm (n : ℕ) :
      ‖Dseq n‖ ≤ (ENNReal.ofReal C2 * eLpNorm f 2 volume).toReal := by
    change ‖(hA_mem n).toLp (A n)‖ ≤ _
    rw [MeasureTheory.Lp.norm_toLp]
    exact ENNReal.toReal_mono hRfinite.ne (hA_bound_vec n)
  let CK : ℝ :=
    (volume (Metric.ball (0 : GKEK.Pos d) 1)).toReal *
      (d : ℝ) ^ ((d : ℝ) / 2 + 1 / 2) *
      sSup (Set.range (fun x => ‖psi x‖))
  have hQ : Q₁ = {x : GKEK.Pos d | ∀ i : Fin d,
      |x i - (0 : GKEK.Pos d) i| < (1 : ℝ) / 2} := by
    ext x
    simp [Q₁]
  have hprofile_eq : psi = fun x : GKEK.Pos d =>
      (1 / (1 : ℝ)) ^ d * psi ((1 / (1 : ℝ)) • (x - 0)) := by
    funext x
    simp
  have hkernel_parts (n : ℕ) :
      MemLp u 2 volume ∧ MemLp (uε n) 2 volume ∧
        eLpNorm (fun x => u x - uε n x) 2 volume ≤
          ENNReal.ofReal (ε n * CK) * eLpNorm f 2 (volume.restrict Q₁) := by
    have h := bc_bog_kernel_bounds hd (0 : GKEK.Pos d) 1 (by norm_num) Q₁ hQ
      psi psi hψ_smooth hψ_compact hψ_support hψ_unit hprofile_eq
      hψ_smooth hψ_compact hψ_support f hfQ_mem (ε n) (hε_pos n) (by
        exact lt_trans (hε_half n) (by norm_num))
    rcases h with ⟨_, _, _, _, _, _, _, _, _, _, humem, huεmem, _, _, hdiff, _, _, _⟩
    exact ⟨humem, huεmem, by simpa [CK, u, uε, Q₁] using hdiff⟩
  letI bcBogSmoothDataLimitInnerProductSpace : InnerProductSpace ℝ H :=
    MeasureTheory.L2.innerProductSpace (α := GKEK.Pos d) (E := T)
      (μ := (volume : Measure (GKEK.Pos d)))
  letI bcBogSmoothDataLimitUniformConvexSpace : UniformConvexSpace H :=
    InnerProductSpace.toUniformConvexSpace
  have hsurj : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hweakCompact : IsCompact
      ((toWeakSpace ℝ H) ''
        Metric.closedBall 0 ((ENNReal.ofReal C2 * eLpNorm f 2 volume).toReal)) :=
    TauCeti.isCompact_toWeakSpace_closedBall hsurj 0 _
  have hweakSeq : IsSeqCompact
      ((toWeakSpace ℝ H) ''
        Metric.closedBall 0 ((ENNReal.ofReal C2 * eLpNorm f 2 volume).toReal)) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact hweakCompact
  have hDseq_mem (n : ℕ) :
      toWeakSpace ℝ H (Dseq n) ∈
        (toWeakSpace ℝ H) ''
          Metric.closedBall 0 ((ENNReal.ofReal C2 * eLpNorm f 2 volume).toReal) := by
    refine ⟨Dseq n, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hDseq_norm n
  obtain ⟨z, hz, φ, hφ, hweak⟩ := hweakSeq.subseq_of_frequently_in
    ((Filter.Eventually.of_forall hDseq_mem).frequently)
  rcases hz with ⟨Dlim, hDlim_ball, hzeq⟩
  have hDlim_weak : Tendsto (fun n => toWeakSpace ℝ H
      (Dseq (φ n))) atTop
      (𝓝 (toWeakSpace ℝ H Dlim)) := by
    have hseqfun : ((fun n => toWeakSpace ℝ H (Dseq n)) ∘ φ) =
        fun n => toWeakSpace ℝ H (Dseq (φ n)) := by
      funext n
      rfl
    rw [hseqfun] at hweak
    simpa only [hzeq] using hweak
  have hDlim_norm : ‖Dlim‖ ≤ (ENNReal.ofReal C2 * eLpNorm f 2 volume).toReal := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hDlim_ball
  let DW : Fin d → Fin d → GKEK.Pos d → ℝ := fun i j x =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d × Fin d => ℝ) (i, j)) (Dlim x)
  have hDlim_mem : MemLp (fun x : GKEK.Pos d => Dlim x) 2 volume :=
    MeasureTheory.Lp.memLp Dlim
  have hDW_mem (i j : Fin d) : MemLp (DW i j) 2 volume := by
    let L : T →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d × Fin d => ℝ) (i, j)
    change MemLp (fun x => L (Dlim x)) 2 volume
    exact hDlim_mem.continuousLinearMap_comp L
  let FQ : ℝ≥0∞ := eLpNorm f 2 (volume.restrict Q₁)
  have hFQfinite : FQ < (⊤ : ℝ≥0∞) := hfQ_mem.eLpNorm_lt_top
  have hε_subseq : Tendsto (fun n => ε (φ n)) atTop (𝓝 0) :=
    hε_zero.comp hφ.tendsto_atTop
  have hkernel_rhs : Tendsto
      (fun n => ENNReal.ofReal (ε (φ n) * CK) * FQ) atTop (𝓝 0) := by
    have hreal : Tendsto (fun n => ε (φ n) * CK) atTop (𝓝 0) := by
      simpa using hε_subseq.mul_const CK
    have hofReal : Tendsto (fun n => ENNReal.ofReal (ε (φ n) * CK)) atTop
        (𝓝 (0 : ℝ≥0∞)) := by
      simpa using ENNReal.tendsto_ofReal hreal
    have hmul := (ENNReal.continuous_mul_const (a := FQ) (ne_of_lt hFQfinite)).tendsto 0
    convert hmul.comp hofReal using 1 <;> simp [Function.comp_def]
  have hfield_err_tendsto : Tendsto
      (fun n => eLpNorm (fun x => uε (φ n) x - u x) 2 volume) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hkernel_rhs
    · intro n
      exact bot_le
    · intro n
      have h := (hkernel_parts (φ n)).2.2
      have hneg : eLpNorm (fun x => uε (φ n) x - u x) 2 volume =
          eLpNorm (fun x => u x - uε (φ n) x) 2 volume := by
        rw [show (fun x => uε (φ n) x - u x) = -(fun x => u x - uε (φ n) x) by
          funext x; ext k; simp]
        exact eLpNorm_neg _ _ _
      change eLpNorm (fun x => uε (φ n) x - u x) 2 volume ≤ _
      rw [hneg]
      simpa [FQ] using h
  have hfield_coord_err_tendsto (i : Fin d) : Tendsto
      (fun n => eLpNorm (fun x => uε (φ n) x i - u x i) 2 volume) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfield_err_tendsto
    · intro n
      exact bot_le
    · intro n
      let L : GKEK.Pos d →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i
      have hmeas : AEStronglyMeasurable
          (fun x => uε (φ n) x i - u x i) volume := by
        exact (((hkernel_parts (φ n)).2.1.continuousLinearMap_comp L).sub
          ((hkernel_parts (φ n)).1.continuousLinearMap_comp L)).aestronglyMeasurable
      have hvmeas : AEStronglyMeasurable (fun x => uε (φ n) x - u x) volume :=
        (((hkernel_parts (φ n)).2.1.sub (hkernel_parts (φ n)).1).aestronglyMeasurable)
      calc
        _ ≤ eLpNorm (fun x => ‖uε (φ n) x - u x‖) 2 volume := by
          apply eLpNorm_mono_ae_real hmeas
          filter_upwards with x
          rw [Real.norm_eq_abs]
          exact bcBogSmoothDataLimit_coord_le_norm (uε (φ n) x - u x) i
        _ = eLpNorm (fun x => uε (φ n) x - u x) 2 volume :=
          eLpNorm_norm _ hvmeas
  refine ⟨DW, hDW_mem, ?_, ?_, ?_⟩
  · intro i j phi hphi_smooth hphi_compact
    let e : GKEK.Pos d := EuclideanSpace.single j 1
    let dphi : GKEK.Pos d → ℝ := fun x => fderiv ℝ phi x e
    have hphi_mem : MemLp phi 2 volume :=
      hphi_smooth.continuous.memLp_of_hasCompactSupport hphi_compact
    have hdphi_compact : HasCompactSupport dphi := hphi_compact.fderiv_apply ℝ e
    have hdphi_cont : Continuous dphi := by
      change Continuous (fun x => fderiv ℝ phi x e)
      exact (hphi_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdphi_mem : MemLp dphi 2 volume := hdphi_cont.memLp_of_hasCompactSupport hdphi_compact
    have hleft_tendsto : Tendsto
        (fun n => ∫ x, uε (φ n) x i * dphi x ∂volume) atTop
        (𝓝 (∫ x, u x i * dphi x ∂volume)) :=
      bcBogSmoothDataLimit_pair_tendsto_integral_mul
        (fun n x => uε (φ n) x i) (fun x => u x i) dphi
        (fun n => ((hkernel_parts (φ n)).2.1.continuousLinearMap_comp
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i)))
        ((hkernel_parts (φ 0)).1.continuousLinearMap_comp
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i))
        hdphi_mem (hfield_coord_err_tendsto i)
    let eij : T := EuclideanSpace.single (i, j) 1
    let g : GKEK.Pos d → T := fun x => phi x • eij
    let Lspan : ℝ →L[ℝ] T := ContinuousLinearMap.toSpanSingleton ℝ eij
    have hg_mem : MemLp g 2 volume := by
      change MemLp (fun x => Lspan (phi x)) 2 volume
      exact hphi_mem.continuousLinearMap_comp Lspan
    let gLp : H := hg_mem.toLp g
    have hdual_eval :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hDlim_weak)
        (InnerProductSpace.toDual ℝ H gLp)
    have hseq_pair (n : ℕ) :
        (InnerProductSpace.toDual ℝ H gLp) (Dseq (φ n)) =
          ∫ x, fderiv ℝ (fun z => uε (φ n) z i) x e * phi x ∂volume := by
      rw [InnerProductSpace.toDual_apply_apply, MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(hA_mem (φ n)).coeFn_toLp, hg_mem.coeFn_toLp] with x hAx hgx
      rw [hgx, hAx]
      dsimp [g, eij]
      rw [show phi x • EuclideanSpace.single (i, j) 1 =
        EuclideanSpace.single (i, j) (phi x) by ext k; simp]
      rw [EuclideanSpace.inner_single_left]
      simp [A, e, mul_comm]
    have hlim_pair :
        (InnerProductSpace.toDual ℝ H gLp) Dlim = ∫ x, DW i j x * phi x ∂volume := by
      rw [InnerProductSpace.toDual_apply_apply, MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hg_mem.coeFn_toLp] with x hgx
      rw [hgx]
      dsimp [g, eij]
      rw [show phi x • EuclideanSpace.single (i, j) 1 =
        EuclideanSpace.single (i, j) (phi x) by ext k; simp]
      rw [EuclideanSpace.inner_single_left]
      simp [DW, PiLp.proj_apply, mul_comm]
    have hgrad_tendsto : Tendsto
        (fun n => ∫ x, fderiv ℝ (fun z => uε (φ n) z i) x e * phi x ∂volume) atTop
        (𝓝 (∫ x, DW i j x * phi x ∂volume)) := by
      have heq : (fun n => ∫ x, fderiv ℝ (fun z => uε (φ n) z i) x e * phi x ∂volume) =
          fun n => (InnerProductSpace.toDual ℝ H gLp) (Dseq (φ n)) := by
        funext n
        exact (hseq_pair n).symm
      rw [← heq] at hdual_eval
      simpa only [hlim_pair] using hdual_eval
    have hibp (n : ℕ) :
        ∫ x, uε (φ n) x i * dphi x ∂volume =
          -∫ x, fderiv ℝ (fun z => uε (φ n) z i) x e * phi x ∂volume := by
      let v : GKEK.Pos d → ℝ := fun x => uε (φ n) x i
      have hv_smooth : ContDiff ℝ ∞ v :=
        ContDiff.continuousLinearMap_comp (EuclideanSpace.proj i) (htrunc_data (φ n)).1
      have hv_compact : HasCompactSupport v :=
        by
          change HasCompactSupport (fun x => (EuclideanSpace.proj i) (uε (φ n) x))
          exact (htrunc_data (φ n)).2.1.comp_left (by simp)
      have hDInt : Integrable (fun x => fderiv ℝ v x e * phi x) volume := by
        have hc : Continuous (fun x => fderiv ℝ v x e) := by
          exact (hv_smooth.continuous_fderiv (by simp)).clm_apply
            (continuous_const : Continuous fun _ : GKEK.Pos d => e)
        exact (hc.mul hphi_smooth.continuous).integrable_of_hasCompactSupport
          ((hv_compact.fderiv_apply ℝ e).mul_right)
      have hvDphiInt : Integrable (fun x => v x * dphi x) volume := by
        exact (hv_smooth.continuous.mul hdphi_cont).integrable_of_hasCompactSupport
          (hv_compact.mul_right)
      have hvphiInt : Integrable (fun x => v x * phi x) volume := by
        exact (hv_smooth.continuous.mul hphi_smooth.continuous).integrable_of_hasCompactSupport
          (hv_compact.mul_right)
      exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hDInt hvDphiInt hvphiInt
        (fun x _ => hv_smooth.differentiable (by simp) x)
        (fun x _ => hphi_smooth.differentiable (by simp) x)
    have hright_neg : Tendsto
        (fun n => -∫ x, fderiv ℝ (fun z => uε (φ n) z i) x e * phi x ∂volume) atTop
        (𝓝 (-∫ x, DW i j x * phi x ∂volume)) := hgrad_tendsto.neg
    have hleft_as_neg : Tendsto
        (fun n => ∫ x, uε (φ n) x i * dphi x ∂volume) atTop
        (𝓝 (-∫ x, DW i j x * phi x ∂volume)) := by
      have heq : (fun n => ∫ x, uε (φ n) x i * dphi x ∂volume) =
          fun n => -∫ x, fderiv ℝ (fun z => uε (φ n) z i) x e * phi x ∂volume := by
        funext n
        exact hibp n
      simpa only [heq] using hright_neg
    have hidentity := tendsto_nhds_unique hleft_tendsto hleft_as_neg
    simpa [u, Q₁, dphi, e] using hidentity
  · obtain ⟨s, w, hw, hsum, hB_tendsto⟩ :=
      TauCeti.exists_tendsto_sum_smul_of_tendsto_weak
        (u := fun n => Dseq (φ n)) hDlim_weak
    let Bseq : ℕ → H := fun n => ∑ k ∈ s n, w n k • Dseq (φ (n + k))
    have hBseq_tendsto : Tendsto Bseq atTop (𝓝 Dlim) := by
      simpa only [Bseq] using hB_tendsto
    let smoothApprox : ℕ → Fin d → GKEK.Pos d → ℝ := fun n i x =>
      ∑ k ∈ s n, w n k * (uε (φ (n + k)) x i)
    have hcoord_compact (m : ℕ) (i : Fin d) :
        HasCompactSupport (fun x => uε m x i) := by
      change HasCompactSupport (fun x => (EuclideanSpace.proj i) (uε m x))
      exact (htrunc_data m).2.1.comp_left (by simp)
    have hsum_compact (n : ℕ) (i : Fin d) :
        HasCompactSupport (fun x => ∑ k ∈ s n,
          w n k * (uε (φ (n + k)) x i)) := by
      classical
      induction s n using Finset.induction_on with
      | empty =>
          change HasCompactSupport (0 : GKEK.Pos d → ℝ)
          exact HasCompactSupport.zero
      | @insert k ss hk ih =>
          have heq : (fun x => ∑ l ∈ insert k ss,
              w n l * (uε (φ (n + l)) x i)) =
              fun x => w n k * (uε (φ (n + k)) x i) +
                ∑ l ∈ ss, w n l * (uε (φ (n + l)) x i) := by
            funext x
            simp [hk]
          rw [heq]
          apply HasCompactSupport.add
          · change HasCompactSupport (fun x => w n k * uε (φ (n + k)) x i)
            exact (hcoord_compact (φ (n + k)) i).mul_left
          · exact ih
    have hterm_tsupport (n k : ℕ) (hk : k ∈ s n) (i : Fin d) :
        tsupport (fun x => w n k * (uε (φ (n + k)) x i)) ⊆ Q₁ := by
      have hcoord_tsupport : tsupport (fun x => uε (φ (n + k)) x i) ⊆ Q₁ := by
        calc
          tsupport (fun x => uε (φ (n + k)) x i) ⊆ tsupport (uε (φ (n + k))) := by
            change tsupport ((EuclideanSpace.proj i) ∘ uε (φ (n + k))) ⊆ _
            exact tsupport_comp_subset (by simp) _
          _ ⊆ Q₁ := (htrunc_data (φ (n + k))).2.2
      change tsupport (fun x => (fun _ : GKEK.Pos d => w n k) x •
        (uε (φ (n + k)) x i)) ⊆ Q₁
      exact (tsupport_smul_subset_right _ _).trans hcoord_tsupport
    have hsmoothApprox_data (n : ℕ) (i : Fin d) :
        ContDiff ℝ ∞ (smoothApprox n i) ∧ HasCompactSupport (smoothApprox n i) ∧
          tsupport (smoothApprox n i) ⊆ Q₁ := by
      constructor
      · change ContDiff ℝ ∞ (fun x => ∑ k ∈ s n,
          w n k * (uε (φ (n + k)) x i))
        apply ContDiff.sum
        intro k hk
        exact (contDiff_const.mul (hcoord_smooth (φ (n + k)) i))
      constructor
      · change HasCompactSupport (fun x => ∑ k ∈ s n,
          w n k * (uε (φ (n + k)) x i))
        exact hsum_compact n i
      · calc
          tsupport (smoothApprox n i) ⊆
              ⋃ k ∈ s n, tsupport (fun x => w n k * (uε (φ (n + k)) x i)) := by
                simpa [smoothApprox] using
                  (bcBogSmoothDataLimit_tsupport_finset_sum (s n)
                    (fun k x => w n k * (uε (φ (n + k)) x i)))
          _ ⊆ Q₁ := by
            apply Set.iUnion₂_subset
            intro k hk
            exact hterm_tsupport n k hk i
    refine ⟨smoothApprox, ?_, ?_, ?_⟩
    · intro n i
      exact hsmoothApprox_data n i
    · intro i
      have hvalue_eq (n : ℕ) :
          (fun x => smoothApprox n i x - u x i) =
            fun x => ∑ k ∈ s n, w n k * (uε (φ (n + k)) x i - u x i) := by
        funext x
        calc
          smoothApprox n i x - u x i =
              (∑ k ∈ s n, w n k * (uε (φ (n + k)) x i)) -
                (∑ k ∈ s n, w n k) * u x i := by
                  simp [smoothApprox, hsum n]
          _ = ∑ k ∈ s n,
              (w n k * uε (φ (n + k)) x i - w n k * u x i) := by
                rw [Finset.sum_mul, Finset.sum_sub_distrib]
          _ = ∑ k ∈ s n, w n k * (uε (φ (n + k)) x i - u x i) := by
                apply Finset.sum_congr rfl
                intro k hk
                ring
      have hcoefsum (n : ℕ) :
          (∑ k ∈ s n, ENNReal.ofReal (w n k)) = 1 := by
        rw [← ENNReal.ofReal_sum_of_nonneg (s := s n) (f := fun k => w n k)
          (fun k hk => hw n k hk)]
        rw [hsum n]
        simp
      have hvalue_tendsto : Tendsto
          (fun n => eLpNorm (fun x => smoothApprox n i x - u x i) 2
            (volume.restrict Q₁)) atTop (𝓝 0) := by
        apply tendsto_order.2
        constructor
        · intro a ha
          filter_upwards with n
          exact lt_of_lt_of_le ha bot_le
        · intro a ha
          obtain ⟨b, hbpos, hba⟩ := exists_between ha
          have hev : ∀ᶠ m in atTop,
              eLpNorm (fun x => uε (φ m) x i - u x i) 2 volume < b :=
            (hfield_coord_err_tendsto i).eventually (Iio_mem_nhds hbpos)
          obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
          filter_upwards [eventually_ge_atTop N] with n hn
          have hsmall (k : ℕ) (hk : k ∈ s n) :
              eLpNorm (fun x => uε (φ (n + k)) x i - u x i) 2
                  (volume.restrict Q₁) < b := by
            apply lt_of_le_of_lt (eLpNorm_mono_measure _ Measure.restrict_le_self)
            exact hN (n + k) (by omega)
          have hsum_le :
              eLpNorm (fun x => smoothApprox n i x - u x i) 2
                  (volume.restrict Q₁) ≤ b := by
            rw [hvalue_eq n]
            have hsum_fun :
                (fun x => ∑ k ∈ s n,
                  w n k * (uε (φ (n + k)) x i - u x i)) =
                  ∑ k ∈ s n, (fun x =>
                    w n k * (uε (φ (n + k)) x i - u x i)) := by
              funext x
              simp
            rw [hsum_fun]
            calc
              eLpNorm (∑ k ∈ s n, (fun x =>
                  w n k * (uε (φ (n + k)) x i - u x i))) 2
                    (volume.restrict Q₁) ≤
                  ∑ k ∈ s n, eLpNorm
                    (fun x => w n k * (uε (φ (n + k)) x i - u x i)) 2
                      (volume.restrict Q₁) :=
                        eLpNorm_sum_le (p := (2 : ℝ≥0∞)) (by norm_num)
              _ ≤ ∑ k ∈ s n, ENNReal.ofReal (w n k) * b := by
                  apply Finset.sum_le_sum
                  intro k hk
                  have hsmul : (fun x => w n k *
                      (uε (φ (n + k)) x i - u x i)) =
                      w n k • (fun x => uε (φ (n + k)) x i - u x i) := by
                    funext x
                    simp
                  rw [hsmul, eLpNorm_const_smul]
                  have hnormw : ‖w n k‖ₑ = ENNReal.ofReal (w n k) :=
                    Real.eNorm_of_nonneg (hw n k hk)
                  rw [hnormw]
                  gcongr
                  exact (hsmall k hk).le
              _ = b := by rw [← Finset.sum_mul, hcoefsum n, one_mul]
          exact lt_of_le_of_lt hsum_le hba
      exact hvalue_tendsto
    · intro i j
      let ej : GKEK.Pos d := EuclideanSpace.single j 1
      let L : T →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d × Fin d => ℝ) (i, j)
      let CL : H →L[ℝ] MeasureTheory.Lp ℝ 2 volume := L.compLpL 2 volume
      have hB_rep (n : ℕ) : (fun x => Bseq n x) =ᵐ[volume]
          fun x => ∑ k ∈ s n, w n k • A (φ (n + k)) x := by
        have hsum₁a : (Bseq n : MeasureTheory.Lp T 2 volume) =ᵐ[volume]
            ∑ k ∈ s n, (w n k • Dseq (φ (n + k)) :
              MeasureTheory.Lp T 2 volume) := by
          change (∑ k ∈ s n, w n k • Dseq (φ (n + k)) :
            MeasureTheory.Lp T 2 volume) =ᵐ[volume] _
          exact MeasureTheory.Lp.coeFn_finsetSum (s n)
            (fun k => w n k • Dseq (φ (n + k)))
        have hsum₁b : (∑ k ∈ s n, (fun x =>
            (w n k • Dseq (φ (n + k)) : MeasureTheory.Lp T 2 volume) x)) =ᵐ[volume]
            ∑ k ∈ s n, (fun x =>
              w n k • (Dseq (φ (n + k)) : MeasureTheory.Lp T 2 volume) x) := by
          apply eventuallyEq_sum
          intro k hk
          exact MeasureTheory.Lp.coeFn_smul (w n k) (Dseq (φ (n + k)))
        have hsum₂ : (∑ k ∈ s n,
            (fun x => w n k • (Dseq (φ (n + k)) : MeasureTheory.Lp T 2 volume) x)) =ᵐ[volume]
            ∑ k ∈ s n, (fun x => w n k • A (φ (n + k)) x) := by
          apply eventuallyEq_sum
          intro k hk
          filter_upwards [(hA_mem (φ (n + k))).coeFn_toLp] with x hx
          rw [show (Dseq (φ (n + k)) : MeasureTheory.Lp T 2 volume) x =
            A (φ (n + k)) x by simpa [Dseq] using hx]
        have hsum := hsum₁a.trans (hsum₁b.trans hsum₂)
        filter_upwards [hsum] with x hx
        simpa using hx
      have hderiv_formula (n : ℕ) (x : GKEK.Pos d) :
          fderiv ℝ (smoothApprox n i) x ej =
            ∑ k ∈ s n, w n k *
              fderiv ℝ (fun z => uε (φ (n + k)) z i) x ej := by
        change fderiv ℝ (fun y => ∑ k ∈ s n,
          w n k * (uε (φ (n + k)) y i)) x ej = _
        have hsum_fun :
            (fun y => ∑ k ∈ s n,
              w n k * (uε (φ (n + k)) y i)) =
              ∑ k ∈ s n, (fun y =>
                w n k * (uε (φ (n + k)) y i)) := by
          funext y
          simp
        rw [hsum_fun]
        have hdiff (k : ℕ) (hk : k ∈ s n) :
            DifferentiableAt ℝ (fun y => w n k * (uε (φ (n + k)) y i)) x := by
          exact ((hcoord_smooth (φ (n + k)) i).differentiable (by simp) x).const_mul _
        rw [fderiv_sum hdiff]
        simp only [sum_apply]
        apply Finset.sum_congr rfl
        intro k hk
        have hterm : (fun y => w n k * (uε (φ (n + k)) y i)) =
            w n k • (fun y => uε (φ (n + k)) y i) := by
          funext y
          simp
        rw [hterm, fderiv_const_smul
          ((hcoord_smooth (φ (n + k)) i).differentiable (by simp) x) (w n k)]
        simp
      have hderiv_rep (n : ℕ) :
          (fun x => fderiv ℝ (smoothApprox n i) x ej) =ᵐ[volume]
            fun x => L (Bseq n x) := by
        filter_upwards [hB_rep n] with x hx
        rw [hx, hderiv_formula]
        simp only [map_sum, map_smul]
        apply Finset.sum_congr rfl
        intro k hk
        change w n k *
            (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d × Fin d => ℝ) (i, j))
              (WithLp.toLp 2 (fun ij =>
                (fderiv ℝ (fun z => (uε (φ (n + k)) z).ofLp ij.1) x)
                  (EuclideanSpace.single ij.2 1))) = _
        rfl
      have hderiv_mem (n : ℕ) :
          MemLp (fun x => fderiv ℝ (smoothApprox n i) x ej) 2 volume := by
        have hcont : Continuous (fun x => fderiv ℝ (smoothApprox n i) x ej) := by
          exact ((hsmoothApprox_data n i).1.continuous_fderiv (by simp)).clm_apply
            (continuous_const : Continuous fun _ : GKEK.Pos d => ej)
        have hcompact : HasCompactSupport (fun x => fderiv ℝ (smoothApprox n i) x ej) :=
          (hsmoothApprox_data n i).2.1.fderiv_apply ℝ ej
        exact hcont.memLp_of_hasCompactSupport hcompact
      let coordLp (n : ℕ) : MeasureTheory.Lp ℝ 2 volume :=
        (hderiv_mem n).toLp (fun x => fderiv ℝ (smoothApprox n i) x ej)
      let limLp : MeasureTheory.Lp ℝ 2 volume := (hDW_mem i j).toLp (DW i j)
      have hcoord_seq_eq (n : ℕ) : coordLp n = CL (Bseq n) := by
        apply MeasureTheory.Lp.ext
        filter_upwards [(hderiv_mem n).coeFn_toLp, hderiv_rep n,
          L.coeFn_compLp (Bseq n)] with x hderiv hrep hcomp
        calc
          coordLp n x = fderiv ℝ (smoothApprox n i) x ej := hderiv
          _ = L (Bseq n x) := hrep
          _ = CL (Bseq n) x := hcomp.symm
      have hcoord_lim_eq : limLp = CL Dlim := by
        apply MeasureTheory.Lp.ext
        filter_upwards [(hDW_mem i j).coeFn_toLp, L.coeFn_compLp Dlim] with x hDW hcomp
        calc
          limLp x = DW i j x := hDW
          _ = L (Dlim x) := by
            change (Dlim x).ofLp (i, j) =
              (PiLp.proj 2 (fun _ : Fin d × Fin d => ℝ) (i, j)) (Dlim x)
            rfl
          _ = CL Dlim x := hcomp.symm
      have hcoord_tendsto : Tendsto (fun n => coordLp n) atTop (𝓝 limLp) := by
        have hCL := (CL.continuous.tendsto Dlim).comp hBseq_tendsto
        have hseq : (fun n => coordLp n) = fun n => CL (Bseq n) := by
          funext n
          exact hcoord_seq_eq n
        have hseq_tendsto : Tendsto (fun n => coordLp n) atTop
            (𝓝 (CL Dlim)) := by
          change Tendsto (fun n => CL (Bseq n)) atTop (𝓝 (CL Dlim)) at hCL
          have hCL' : Tendsto (fun n => CL (Bseq n)) atTop (𝓝 (CL Dlim)) := hCL
          rw [hseq]
          exact hCL'
        simpa only [hcoord_lim_eq] using hseq_tendsto
      have hcoord_eLpNorm : Tendsto
          (fun n => eLpNorm
            (fun x => fderiv ℝ (smoothApprox n i) x ej - DW i j x) 2 volume)
          atTop (𝓝 0) := by
        have hLp :=
          (MeasureTheory.Lp.tendsto_Lp_iff_tendsto_eLpNorm' coordLp limLp).1 hcoord_tendsto
        have heq (n : ℕ) :
            eLpNorm ((coordLp n) - limLp) 2 volume =
              eLpNorm (fun x => fderiv ℝ (smoothApprox n i) x ej - DW i j x) 2 volume := by
          apply eLpNorm_congr_ae
          filter_upwards [MeasureTheory.Lp.coeFn_sub (coordLp n) limLp,
            (hderiv_mem n).coeFn_toLp, (hDW_mem i j).coeFn_toLp] with x hsub hderiv hDW
          have hderiv' : coordLp n x = fderiv ℝ (smoothApprox n i) x ej := by
            simpa [coordLp] using hderiv
          have hDW' : limLp x = DW i j x := by
            simpa [limLp] using hDW
          rw [hsub]
          change coordLp n x - limLp x = _
          rw [hderiv', hDW']
        have hfun : (fun n => eLpNorm ((coordLp n) - limLp) 2 volume) =
            fun n => eLpNorm
              (fun x => fderiv ℝ (smoothApprox n i) x ej - DW i j x) 2 volume := by
          funext n
          exact heq n
        have hfun' : (fun n => eLpNorm
            (fun x => (coordLp n : MeasureTheory.Lp ℝ 2 volume) x - limLp x)
              2 volume) =
            fun n => eLpNorm
              (fun x => fderiv ℝ (smoothApprox n i) x ej - DW i j x) 2 volume := by
          funext n
          apply eLpNorm_congr_ae
          filter_upwards [(hderiv_mem n).coeFn_toLp,
            (hDW_mem i j).coeFn_toLp] with x hderiv hDW
          rw [hderiv, hDW]
        change Tendsto (fun n => eLpNorm
          (fun x => (coordLp n : MeasureTheory.Lp ℝ 2 volume) x - limLp x)
            2 volume) atTop (𝓝 0) at hLp
        change Tendsto (fun n => eLpNorm
          (fun x => (coordLp n : MeasureTheory.Lp ℝ 2 volume) x - limLp x)
            2 volume) atTop (𝓝 0) at hLp
        rw [hfun'] at hLp
        exact hLp
      have hderiv_restrict : Tendsto
          (fun n => eLpNorm
            (fun x => fderiv ℝ (smoothApprox n i) x ej - DW i j x) 2
            (volume.restrict Q₁)) atTop (𝓝 0) := by
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcoord_eLpNorm
        · intro n
          exact bot_le
        · intro n
          exact eLpNorm_mono_measure _ Measure.restrict_le_self
      exact hderiv_restrict
  · have hDlim_eLp_bound :
        eLpNorm (fun x : GKEK.Pos d => Dlim x) 2 volume ≤
          ENNReal.ofReal C2 * eLpNorm f 2 volume := by
      have hnorm : ‖Dlim‖ = (eLpNorm (fun x : GKEK.Pos d => Dlim x) 2 volume).toReal := by
        rw [MeasureTheory.Lp.norm_def]
      have hreal : (eLpNorm (fun x : GKEK.Pos d => Dlim x) 2 volume).toReal ≤
          (ENNReal.ofReal C2 * eLpNorm f 2 volume).toReal := by
        rw [← hnorm]
        exact hDlim_norm
      exact (ENNReal.toReal_le_toReal hDlim_mem.eLpNorm_ne_top hRfinite.ne).1 hreal
    have hfrobenius_eq :
        (fun x => Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (DW i j x) ^ 2)) =
          fun x => ‖Dlim x‖ := by
      funext x
      rw [EuclideanSpace.norm_eq]
      simp [DW, Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs]
    calc
      eLpNorm (fun x => Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (DW i j x) ^ 2)) 2 volume =
          eLpNorm (fun x => ‖Dlim x‖) 2 volume := by rw [hfrobenius_eq]
      _ = eLpNorm (fun x : GKEK.Pos d => Dlim x) 2 volume :=
          eLpNorm_norm _ hDlim_mem.aestronglyMeasurable
      _ ≤ ENNReal.ofReal C2 * eLpNorm f 2 volume := hDlim_eLp_bound

end GKEK.Internal.Wells
