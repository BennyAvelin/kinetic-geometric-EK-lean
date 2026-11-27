/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqPoissonTensorBounds
public import TauCeti.MeasureTheory.Function.Lp.Iterated

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Negative norm estimate for the local position moment

The fixed momentum moment has a bounded distributional position derivative in the dual of `H₀¹`, the
negative norm step in the proof of Lemma (lem:local-moment). -/

@[expose] public noncomputable section

open ENNReal Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal NNReal

namespace GKEK.Internal.Wells

private theorem localMomentNegNormCompactPositionCubeClosure {d : ℕ} (c : GKEK.Pos d)
    (r : ℝ) : IsCompact (closure {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r}) := by
  let ePos : GKEK.Pos d ≃ₜ (Fin d → ℝ) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  let K : Set (Fin d → ℝ) :=
    {q | ∀ i : Fin d, q i ∈ Set.Icc (c i - r) (c i + r)}
  have hK : IsCompact K := by
    simpa [K, Set.mem_Icc] using
      (isCompact_pi_infinite fun i : Fin d =>
        (isCompact_Icc : IsCompact (Set.Icc (c i - r) (c i + r))))
  have hKpos : IsCompact (ePos ⁻¹' K) := ePos.isCompact_preimage.mpr hK
  have hcube : {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r} ⊆ ePos ⁻¹' K := by
    intro q hq
    change ∀ i : Fin d, (ePos q) i ∈ Set.Icc (c i - r) (c i + r)
    intro i
    have hi := abs_lt.mp (hq i)
    simpa [ePos] using
      (show c i - r ≤ q i ∧ q i ≤ c i + r by constructor <;> linarith)
  have hclosure :
      closure {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r} ⊆ ePos ⁻¹' K :=
    closure_minimal hcube hKpos.isClosed
  exact hKpos.of_isClosed_subset isClosed_closure hclosure

private theorem localMomentNegNormFiniteMeasurePhaseProductCube {d : ℕ}
    (x₀ : GKEK.Phase d) (r_q r_p : ℝ) :
    IsFiniteMeasure (volume.restrict (phaseProductCube x₀ r_q r_p)) := by
  let ePhase : GKEK.Phase d ≃ₜ (GKEK.Pos d × GKEK.Pos d) :=
    WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)
  let K : Set (GKEK.Phase d) := ePhase ⁻¹' (closure
    {q : GKEK.Pos d | ∀ i : Fin d, |q i - x₀.q i| < r_q} ×ˢ closure
    {p : GKEK.Pos d | ∀ i : Fin d, |p i - x₀.p i| < r_p})
  have hK : IsCompact K := by
    apply ePhase.isCompact_preimage.mpr
    exact (localMomentNegNormCompactPositionCubeClosure x₀.q r_q).prod
      (localMomentNegNormCompactPositionCubeClosure x₀.p r_p)
  have hD : phaseProductCube x₀ r_q r_p ⊆ K := by
    intro x hx
    change (x.q, x.p) ∈ closure _ ×ˢ closure _
    rcases (mem_phaseProductCube x₀ x r_q r_p).mp hx with ⟨hq, hp⟩
    exact ⟨subset_closure hq, subset_closure hp⟩
  apply isFiniteMeasure_restrict.mpr
  apply ne_of_lt
  exact lt_of_le_of_lt (measure_mono hD) hK.measure_lt_top

private theorem localMomentNegNormPhaseProductCubeMeasurePreserving {d : ℕ}
    (x₀ : GKEK.Phase d) (r_q r_p : ℝ) :
    MeasurePreserving
      (fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2)
      ((volume.restrict {q : GKEK.Pos d | ∀ i : Fin d, |q i - x₀.q i| < r_q}).prod
        (volume.restrict {p : GKEK.Pos d | ∀ i : Fin d, |p i - x₀.p i| < r_p}))
      (volume.restrict (phaseProductCube x₀ r_q r_p)) := by
  let Qq : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - x₀.q i| < r_q}
  let Qp : Set (GKEK.Pos d) := {p | ∀ i : Fin d, |p i - x₀.p i| < r_p}
  let f : GKEK.Pos d × GKEK.Pos d → GKEK.Phase d := fun y =>
    GKEK.Phase.mk y.1 y.2
  have hf : MeasurePreserving f (volume : Measure (GKEK.Pos d × GKEK.Pos d)) volume := by
    simpa [f, GKEK.Phase.mk] using
      (WithLp.volume_preserving_toLp (GKEK.Pos d) (GKEK.Pos d))
  have hpre : f ⁻¹' phaseProductCube x₀ r_q r_p = Qq ×ˢ Qp := by
    ext y
    simp [f, Qq, Qp, phaseProductCube, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hQq : MeasurableSet Qq := by simp only [Qq]; measurability
  have hQp : MeasurableSet Qp := by simp only [Qp]; measurability
  have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => (WithLp.ofLp x).1)
    fun_prop
  have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => (WithLp.ofLp x).2)
    fun_prop
  have hD : MeasurableSet (phaseProductCube x₀ r_q r_p) := by
    change MeasurableSet {x : GKEK.Phase d | x.q ∈ Qq ∧ x.p ∈ Qp}
    exact (hQq.preimage hq.measurable).inter (hQp.preimage hp.measurable)
  have hrestrict := hf.restrict_preimage hD
  have hprod : (volume.restrict Qq).prod (volume.restrict Qp) =
      (volume : Measure (GKEK.Pos d × GKEK.Pos d)).restrict (Qq ×ˢ Qp) :=
    Measure.prod_restrict Qq Qp
  simpa only [hpre, ← hprod] using hrestrict

private theorem localMomentNegNormIndicatorEqSelf {α : Type*} [TopologicalSpace α]
    {Q : Set α} {f : α → ℝ} (h : tsupport f ⊆ Q) : Q.indicator f = f := by
  funext x
  by_cases hx : x ∈ Q
  · simp [hx]
  · have hfx : f x = 0 := by
      by_contra hne
      exact hx (h (subset_tsupport f (Function.mem_support.mpr hne)))
    simp [hx, hfx]

private theorem localMomentNegNormL2Holder {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f (2 : ℝ≥0∞) μ) (hg : MemLp g (2 : ℝ≥0∞) μ) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤
      (eLpNorm f (2 : ℝ≥0∞) μ).toReal * (eLpNorm g (2 : ℝ≥0∞) μ).toReal := by
  have hf' : MemLp f (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hf
  have hg' : MemLp g (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hg
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf' hg'
  have hfLp : lpNorm f (2 : ℝ≥0∞) μ =
      (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (p := (2 : ℝ≥0∞))
      (μ := μ) (by norm_num) (by norm_num) hf.aestronglyMeasurable]
    norm_num
  have hgLp : lpNorm g (2 : ℝ≥0∞) μ =
      (∫ x, ‖g x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (p := (2 : ℝ≥0∞))
      (μ := μ) (by norm_num) (by norm_num) hg.aestronglyMeasurable]
    norm_num
  calc
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ lpNorm f (2 : ℝ≥0∞) μ * lpNorm g (2 : ℝ≥0∞) μ := by
      rw [hfLp, hgLp]
      exact h
    _ = (eLpNorm f (2 : ℝ≥0∞) μ).toReal * (eLpNorm g (2 : ℝ≥0∞) μ).toReal := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]

local instance instWellsLemLocalMomentNegativeNormHolderTripleTwoTwoOne :
    HolderTriple (2 : ℝ≥0∞) 2 1 := by
  simpa using (ENNReal.HolderTriple.of_le (p := (2 : ℝ≥0∞))
    (q := (1 : ℝ≥0∞)) (by norm_num))

private theorem localMomentNegNormAbsIntegralMul_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f (2 : ℝ≥0∞) μ) (hg : MemLp g (2 : ℝ≥0∞) μ) :
    |∫ x, f x * g x ∂μ| ≤
      (eLpNorm f (2 : ℝ≥0∞) μ).toReal * (eLpNorm g (2 : ℝ≥0∞) μ).toReal := by
  calc
    |∫ x, f x * g x ∂μ| = ‖∫ x, f x * g x ∂μ‖ := by rw [Real.norm_eq_abs]
    _ ≤ ∫ x, ‖f x * g x‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by
      congr 1
      funext x
      rw [norm_mul]
    _ ≤ _ := localMomentNegNormL2Holder hf hg

private theorem localMomentNegNormENormIntegralMul_le {β : Type*} [MeasurableSpace β]
    {ν : Measure β} {f g : β → ℝ}
    (hf : MemLp f (2 : ℝ≥0∞) ν) (hg : MemLp g (2 : ℝ≥0∞) ν) :
    ‖∫ x, f x * g x ∂ν‖ₑ ≤ eLpNorm f 2 ν * eLpNorm g 2 ν := by
  have hmul : MemLp (fun x => f x * g x) 1 ν := hf.mul hg
  have hmul_integrable : Integrable (fun x => f x * g x) ν :=
    memLp_one_iff_integrable.mp hmul
  calc
    ‖∫ x, f x * g x ∂ν‖ₑ ≤ ∫⁻ x, ‖f x * g x‖ₑ ∂ν := eNorm_integral_le_lintegral_eNorm _
    _ = eLpNorm (fun x => f x * g x) 1 ν :=
      (eLpNorm_one_eq_lintegral_eNorm hmul_integrable.aestronglyMeasurable).symm
    _ ≤ (1 : ℝ≥0∞) * eLpNorm f 2 ν * eLpNorm g 2 ν := by
      exact eLpNorm_le_eLpNorm_mul_eLpNorm (fun x y : ℝ => x * y) 1 continuous_mul
        hf.aestronglyMeasurable hg.aestronglyMeasurable
        (Eventually.of_forall fun _ => by simp)
    _ = eLpNorm f 2 ν * eLpNorm g 2 ν := by simp

private theorem localMomentNegNormTendstoIntegralMul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ} {gN : ℕ → α → ℝ}
    (hf : MemLp f (2 : ℝ≥0∞) μ) (hg : MemLp g (2 : ℝ≥0∞) μ)
    (hgm : ∀ n, MemLp (gN n) (2 : ℝ≥0∞) μ)
    (hconv : Tendsto (fun n => eLpNorm (fun x => gN n x - g x) (2 : ℝ≥0∞) μ)
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f x * gN n x ∂μ) atTop (𝓝 (∫ x, f x * g x ∂μ)) := by
  have htoReal : Tendsto
      (fun n => (eLpNorm (gN n - g) (2 : ℝ≥0∞) μ).toReal) atTop (𝓝 0) := by
    change Tendsto (ENNReal.toReal ∘ fun n => eLpNorm (gN n - g) (2 : ℝ≥0∞) μ)
      atTop (𝓝 (ENNReal.toReal 0))
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv
  have hproduct : Tendsto
      (fun n => (eLpNorm f (2 : ℝ≥0∞) μ).toReal *
        (eLpNorm (gN n - g) (2 : ℝ≥0∞) μ).toReal) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul htoReal)
  have hdiffIntegrable (n : ℕ) : Integrable (fun x => f x * (gN n x - g x)) μ := by
    exact memLp_one_iff_integrable.mp (hf.mul ((hgm n).sub hg))
  have hdiffIntegral (n : ℕ) :
      (∫ x, f x * gN n x ∂μ) - (∫ x, f x * g x ∂μ) =
        ∫ x, f x * (gN n x - g x) ∂μ := by
    calc
      _ = ∫ x, (f x * gN n x - f x * g x) ∂μ :=
        (integral_sub (memLp_one_iff_integrable.mp (hf.mul (hgm n)))
          (memLp_one_iff_integrable.mp (hf.mul hg))).symm
      _ = _ := by
        congr 1
        funext x
        ring
  have hdist (n : ℕ) :
      dist (∫ x, f x * gN n x ∂μ) (∫ x, f x * g x ∂μ) ≤
        (eLpNorm f (2 : ℝ≥0∞) μ).toReal *
          (eLpNorm (gN n - g) (2 : ℝ≥0∞) μ).toReal := by
    rw [Real.dist_eq, hdiffIntegral n]
    calc
      |∫ x, f x * (gN n x - g x) ∂μ| =
          ‖∫ x, f x * (gN n x - g x) ∂μ‖ := by rw [Real.norm_eq_abs]
      _ ≤ ∫ x, ‖f x * (gN n x - g x)‖ ∂μ := norm_integral_le_integral_norm _
      _ = ∫ x, ‖f x‖ * ‖gN n x - g x‖ ∂μ := by
        congr 1
        funext x
        rw [norm_mul]
      _ ≤ _ := localMomentNegNormL2Holder hf ((hgm n).sub hg)
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [hproduct.eventually (Iio_mem_nhds hε)] with n hn
  exact (hdist n).trans_lt hn

private theorem localMomentNegNormTendstoFinsetSum {ι : Type*}
    {s : Finset ι} {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have htail : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i)) :=
        fun i hi => hf i (by simp [hi])
      have hsum := (hf a (by simp [ha])).add (ih htail)
      convert hsum using 1 <;> simp [Finset.sum_insert, ha]

private theorem localMomentNegNormMemLpFinsetSum {ι α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x => ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have htail : ∀ i ∈ s, MemLp (f i) p μ := fun i hi => hf i (by simp [hi])
      have hhead : MemLp (f a) p μ := hf a (by simp [ha])
      have hsum : MemLp (fun x => ∑ i ∈ s, f i x) p μ := ih htail
      have heq : (fun x => ∑ i ∈ insert a s, f i x) =
          fun x => f a x + ∑ i ∈ s, f i x := by
        funext x
        simp [Finset.sum_insert, ha]
      rw [heq]
      exact hhead.add hsum

private theorem localMomentNegNormMemLpIntegralMulProdRight
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν]
    {f : α × β → ℝ} {ζ : β → ℝ}
    (hf : MemLp f 2 (μ.prod ν)) (hζ : MemLp ζ 2 ν) :
    MemLp (fun q => ∫ p, f (q, p) * ζ p ∂ν) 2 μ := by
  let sectionNorm : α → ℝ≥0∞ := fun q => eLpNorm (fun p => f (q, p)) 2 ν
  let moment : α → ℝ := fun q => ∫ p, f (q, p) * ζ p ∂ν
  have hprod : AEStronglyMeasurable (fun z : α × β => f z * ζ z.2) (μ.prod ν) :=
    hf.aestronglyMeasurable.mul hζ.aestronglyMeasurable.comp_snd
  have hmoment : AEStronglyMeasurable moment μ := hprod.integral_prod_right'
  have hsectionNorm : AEStronglyMeasurable sectionNorm μ :=
    hf.aestronglyMeasurable.eLpNorm_prod_right
  have hsectionNormLp : MemLp sectionNorm 2 μ := by
    rw [memLp_iff]
    change eLpNorm (fun q => eLpNorm (fun p => f (q, p)) 2 ν) 2 μ < ⊤
    rw [← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hf.aestronglyMeasurable]
    exact hf
  have hmajorantLp : MemLp (fun q => sectionNorm q * eLpNorm ζ 2 ν) 2 μ := by
    rw [memLp_iff]
    have hfun : (fun q => sectionNorm q * eLpNorm ζ 2 ν) =
        fun q => eLpNorm ζ 2 ν * sectionNorm q := by
      funext q
      exact mul_comm _ _
    rw [hfun, eLpNorm_const_mul_ennreal hsectionNorm]
    exact ENNReal.mul_lt_top hζ.eLpNorm_lt_top hsectionNormLp.eLpNorm_lt_top
  have hsection : ∀ᵐ q ∂μ, MemLp (fun p => f (q, p)) 2 ν := hf.ae_memLp_prod_right
  have hbound : ∀ᵐ q ∂μ,
      ‖moment q‖ₑ ≤ sectionNorm q * eLpNorm ζ 2 ν := by
    filter_upwards [hsection] with q hq
    exact localMomentNegNormENormIntegralMul_le hq hζ
  exact hmajorantLp.of_le_eNorm hmoment hbound

private noncomputable def localMomentNegNormBump {d : ℕ}
    (x₀ : GKEK.Phase d) (r_p : ℝ) (hrp : 0 < r_p) : ContDiffBump x₀.p :=
  ⟨r_p / 4, r_p / 2, by positivity, by linarith⟩

private theorem localMomentNegNormBumpSupport {d : ℕ}
    (x₀ : GKEK.Phase d) (r_p : ℝ) (hrp : 0 < r_p) :
    tsupport ((localMomentNegNormBump x₀ r_p hrp).normed volume) ⊆
      {p : GKEK.Pos d | ∀ i : Fin d, |p i - x₀.p i| < r_p} := by
  rw [(localMomentNegNormBump x₀ r_p hrp).tsupport_normed_eq]
  intro p hp
  have hdist := Metric.mem_closedBall.mp hp
  have hdist' : dist p x₀.p ≤ r_p / 2 := by
    simpa [localMomentNegNormBump] using hdist
  intro i
  have hcoord : |p i - x₀.p i| ≤ dist p x₀.p := by
    have h := PiLp.norm_apply_le (p - x₀.p) i
    have h' : ‖p i - x₀.p i‖ ≤ ‖p - x₀.p‖ := by simpa using h
    simpa [Real.norm_eq_abs, dist_eq_norm] using h'
  exact lt_of_le_of_lt (hcoord.trans hdist') (by linarith)

set_option linter.style.longLine false in
set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option maxHeartbeats 400000 in
-- The frozen target has deeply nested `let` binders, and its first elaboration exceeded 200000.
/-- The dual `H^{-1}` bound for the fixed momentum average, the negative norm step in the proof of
Lemma (lem:local-moment). -/
theorem local_moment_negative_norm {d : ℕ} (hd : 0 < d) (γ : ℝ) (hγ : 0 < γ)
    (x₀ : GKEK.Phase d) (r_q r_p : ℝ) (hrq : 0 < r_q) (hrp : 0 < r_p)
    (Ubound : ℝ) (hUbound : 0 ≤ Ubound) :
    let Qq : Set (GKEK.Pos d) :=
      {q | ∀ i : Fin d, |q i - x₀.q i| < r_q}
    let Qp : Set (GKEK.Pos d) :=
      {p | ∀ i : Fin d, |p i - x₀.p i| < r_p}
    let Q : Set (GKEK.Phase d) := phaseProductCube x₀ r_q r_p
    ∃ ζ : GKEK.Pos d → ℝ, ContDiff ℝ ∞ ζ ∧ tsupport ζ ⊆ Qp ∧
      ∫ p, ζ p ∂volume = 1 ∧ ∃ C_Q : ℝ, 0 ≤ C_Q ∧
        ∀ (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
          (hUgrad : ∀ᵐ q ∂(volume.restrict Qq), ‖gradient U q‖ ≤ Ubound)
          (ε : ℝ) (hε : 0 < ε) (hε_le : ε ≤ 1)
          (u : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d)
          (hu : MemLp u 2 (volume.restrict Q))
          (hG : MemLp G 2 (volume.restrict Q) ∧ HasWeakMomentumGradientOn Q u G)
          (r : GKEK.Phase d → ℝ) (hr : MemLp r 2 (volume.restrict Q))
          (heq : WeakNegativeGeneratorEquationOn .forward Q U γ ε u r),
          let a : GKEK.Pos d → ℝ := fun q =>
            ∫ p in Qp, u (GKEK.Phase.mk q p) * ζ p ∂volume
          ∀ (φ : GKEK.Pos d → GKEK.Pos d)
            (Dφ : Fin d → Fin d → GKEK.Pos d → ℝ), HasH01Closure Qq φ Dφ →
            |∑ j : Fin d, ∫ q in Qq, a q * Dφ j j q ∂volume| ≤
              C_Q * ((eLpNorm G 2 (volume.restrict Q)).toReal +
                (eLpNorm r 2 (volume.restrict Q)).toReal) *
                (eLpNorm (fun q => Real.sqrt
                  ((∑ i : Fin d, (φ q i) ^ 2) +
                    ∑ i : Fin d, ∑ j : Fin d, (Dφ i j q) ^ 2))
                  2 (volume.restrict Qq)).toReal := by
  classical
  dsimp
  let Qq : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - x₀.q i| < r_q}
  let Qp : Set (GKEK.Pos d) := {p | ∀ i : Fin d, |p i - x₀.p i| < r_p}
  let Q : Set (GKEK.Phase d) := phaseProductCube x₀ r_q r_p
  let μq : Measure (GKEK.Pos d) := volume.restrict Qq
  let μp : Measure (GKEK.Pos d) := volume.restrict Qp
  let μQ : Measure (GKEK.Phase d) := volume.restrict Q
  haveI localMomentNegNormFinitePhase : IsFiniteMeasure μQ := by
    dsimp [μQ, Q]
    exact localMomentNegNormFiniteMeasurePhaseProductCube x₀ r_q r_p
  let ζ : GKEK.Pos d → ℝ := (localMomentNegNormBump x₀ r_p hrp).normed volume
  have hζ_smooth : ContDiff ℝ ∞ ζ := by
    exact (localMomentNegNormBump x₀ r_p hrp).contDiff_normed
  have hζ_support : tsupport ζ ⊆ Qp := by
    simpa [ζ, Qp] using localMomentNegNormBumpSupport x₀ r_p hrp
  have hζ_unit : ∫ p, ζ p ∂volume = 1 := by
    exact (localMomentNegNormBump x₀ r_p hrp).integral_normed
  obtain ⟨C_Q, hC_Q, hTensor⟩ :=
    poisson_tensor_bounds hd γ hγ x₀ r_q r_p hrq hrp ζ hζ_smooth hζ_support hζ_unit
      Ubound hUbound
  refine ⟨ζ, hζ_smooth, hζ_support, hζ_unit, C_Q, hC_Q, ?_⟩
  intro U hU_lip hUgrad ε hε hε_le u G hu hG r hr heq
  let a : GKEK.Pos d → ℝ := fun q =>
    ∫ p in Qp, u (GKEK.Phase.mk q p) * ζ p ∂volume
  let μprod : Measure (GKEK.Pos d × GKEK.Pos d) := μq.prod μp
  let ζj : Fin d → GKEK.Pos d → ℝ := fun j p =>
    -fderiv ℝ ζ p (EuclideanSpace.single j 1)
  let z : GKEK.Phase d → ℝ := fun x => u x - a x.q
  let M : Fin d → Fin d → GKEK.Pos d → ℝ := fun i j q =>
    ∫ p in Qp, p i * ζj j p * z (GKEK.Phase.mk q p) ∂volume
  let N : Fin d → GKEK.Pos d → ℝ := fun j q =>
    ∫ p in Qp,
      inner ℝ (ζj j p • (gradient U q + γ • p) +
        (γ * ε) • gradient (ζj j) p) (G (GKEK.Phase.mk q p)) ∂volume
  let S : Fin d → GKEK.Pos d → ℝ := fun j q =>
    ∫ p in Qp, r (GKEK.Phase.mk q p) * ζj j p ∂volume
  change ∀ (φ : GKEK.Pos d → GKEK.Pos d)
      (Dφ : Fin d → Fin d → GKEK.Pos d → ℝ), HasH01Closure Qq φ Dφ →
      |∑ j : Fin d, ∫ q in Qq, a q * Dφ j j q ∂volume| ≤
        C_Q * ((eLpNorm G 2 μQ).toReal + (eLpNorm r 2 μQ).toReal) *
          (eLpNorm (fun q => Real.sqrt
            ((∑ i : Fin d, (φ q i) ^ 2) +
              ∑ i : Fin d, ∑ j : Fin d, (Dφ i j q) ^ 2))
            2 μq).toReal
  intro φ Dφ hH01
  rcases hH01 with ⟨ψ, hψ, hψW, hψD⟩
  have hr_one : MemLp r 1 μQ := hr.mono_exponent (by norm_num)
  have hTensor' := hTensor U hU_lip hUgrad ε hε hε_le u G hu hG r hr_one heq
  dsimp [Qq, Qp, Q, μq, μQ, a, ζj, z, M, N, S] at hTensor'
  rcases hTensor' with ⟨hMN, hS1, hS2⟩
  have hS2' := hS2 hr
  clear hS1 hS2
  have hgradU_meas : AEStronglyMeasurable (gradient U) μq := by
    exact (TauCeti.measurable_gradient U).aestronglyMeasurable
  have hgradU_top : MemLp (gradient U) (⊤ : ℝ≥0∞) μq :=
    memLp_top_of_bound hgradU_meas Ubound hUgrad
  have hζcompact : HasCompactSupport ζ := by
    change IsCompact (tsupport ζ)
    apply (localMomentNegNormCompactPositionCubeClosure x₀.p r_p).of_isClosed_subset
      (isClosed_tsupport ζ)
    exact hζ_support.trans subset_closure
  have hζvolume : MemLp ζ 2 volume :=
    hζ_smooth.continuous.memLp_of_hasCompactSupport hζcompact
  have hζmem : MemLp ζ 2 μp := hζvolume.mono_measure Measure.restrict_le_self
  have hμpfinite : μp Set.univ < ⊤ := by
    simpa [μp] using
      (measure_mono (show Qp ⊆ closure Qp from subset_closure)).trans_lt
        (localMomentNegNormCompactPositionCubeClosure x₀.p r_p).measure_lt_top
  letI instWellsLemLocalMomentNegativeNormFiniteMomentumCube : IsFiniteMeasure μp :=
    ⟨hμpfinite⟩
  let f : GKEK.Pos d × GKEK.Pos d → ℝ := fun y =>
    u (GKEK.Phase.mk y.1 y.2)
  have hmeasureForward : MeasurePreserving
      (fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2) μprod μQ := by
    simpa [μprod, μq, μp, μQ, Q, Qq, Qp] using
      localMomentNegNormPhaseProductCubeMeasurePreserving x₀ r_q r_p
  have hUprod : MemLp f 2 μprod := by
    convert hu.comp_measurePreserving hmeasureForward using 1
    rfl
  have ha : MemLp a 2 μq := by
    simpa [a, f, μq, μp, μprod] using
      localMomentNegNormMemLpIntegralMulProdRight (f := f) (ζ := ζ) hUprod hζmem
  have hIdentity := local_moment_identity U hU_lip γ ε hγ hε hε_le x₀ r_q r_p
    hrq hrp hgradU_top u G hu hG r hr_one heq ζ hζ_smooth hζ_support hζ_unit
  have hψmem (n : ℕ) (i : Fin d) : MemLp (ψ n i) 2 μq := by
    exact ((hψ n i).1.continuous.memLp_of_hasCompactSupport (hψ n i).2.1).mono_measure
      Measure.restrict_le_self
  have hψdSmooth (n : ℕ) (i j : Fin d) :
      ContDiff ℝ ∞ (fun q => fderiv ℝ (ψ n i) q (EuclideanSpace.single j 1)) := by
    have hfd : ContDiff ℝ ∞ (fderiv ℝ (ψ n i)) :=
      (contDiff_infty_iff_fderiv.mp (hψ n i).1).2
    exact hfd.clm_apply contDiff_const
  have hψdCompact (n : ℕ) (i j : Fin d) :
      HasCompactSupport (fun q => fderiv ℝ (ψ n i) q (EuclideanSpace.single j 1)) :=
    HasCompactSupport.fderiv_apply ℝ (hψ n i).2.1 (EuclideanSpace.single j 1)
  have hψdmem (n : ℕ) (i j : Fin d) :
      MemLp (fun q => fderiv ℝ (ψ n i) q (EuclideanSpace.single j 1)) 2 μq := by
    exact ((hψdSmooth n i j).continuous.memLp_of_hasCompactSupport
      (hψdCompact n i j)).mono_measure Measure.restrict_le_self
  have hφmem (i : Fin d) : MemLp (fun q => φ q i) 2 μq := by
    obtain ⟨n, hn⟩ := (hψW i).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1)) |>.exists
    have hdiff : MemLp (fun q => ψ n i q - φ q i) 2 μq :=
      memLp_iff.mpr (lt_trans hn (by norm_num : (1 : ℝ≥0∞) < ⊤))
    have heq : (fun q => φ q i) = fun q => ψ n i q - (ψ n i q - φ q i) := by
      funext q
      ring
    rw [heq]
    exact (hψmem n i).sub hdiff
  have hDmem (i j : Fin d) : MemLp (Dφ i j) 2 μq := by
    obtain ⟨n, hn⟩ := (hψD i j).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1)) |>.exists
    have hdiff : MemLp
        (fun q => fderiv ℝ (ψ n i) q (EuclideanSpace.single j 1) - Dφ i j q)
        2 μq := memLp_iff.mpr (lt_trans hn (by norm_num : (1 : ℝ≥0∞) < ⊤))
    have heq : Dφ i j = fun q =>
        fderiv ℝ (ψ n i) q (EuclideanSpace.single j 1) -
          (fderiv ℝ (ψ n i) q (EuclideanSpace.single j 1) - Dφ i j q) := by
      funext q
      ring
    rw [heq]
    exact (hψdmem n i j).sub hdiff
  let testNorm : GKEK.Pos d → ℝ := fun q => Real.sqrt
    ((∑ i : Fin d, (φ q i) ^ 2) +
      ∑ i : Fin d, ∑ j : Fin d, (Dφ i j q) ^ 2)
  let testAbsSum : GKEK.Pos d → ℝ := fun q =>
    (∑ i : Fin d, |φ q i|) + ∑ i : Fin d, ∑ j : Fin d, |Dφ i j q|
  have hφabs (i : Fin d) : MemLp (fun q => |φ q i|) 2 μq := by
    simpa only [Real.norm_eq_abs] using (hφmem i).norm
  have hDabs (i j : Fin d) : MemLp (fun q => |Dφ i j q|) 2 μq := by
    simpa only [Real.norm_eq_abs] using (hDmem i j).norm
  have htestAbsW : MemLp (fun q => ∑ i : Fin d, |φ q i|) 2 μq := by
    simpa using localMomentNegNormMemLpFinsetSum Finset.univ
      (fun i q => |φ q i|) (by intro i hi; exact hφabs i)
  have htestAbsDrow (i : Fin d) :
      MemLp (fun q => ∑ j : Fin d, |Dφ i j q|) 2 μq := by
    simpa using localMomentNegNormMemLpFinsetSum Finset.univ
      (fun j q => |Dφ i j q|) (by intro j hj; exact hDabs i j)
  have htestAbsD : MemLp (fun q => ∑ i : Fin d, ∑ j : Fin d, |Dφ i j q|) 2 μq := by
    simpa using localMomentNegNormMemLpFinsetSum Finset.univ
      (fun i q => ∑ j : Fin d, |Dφ i j q|) (by intro i hi; exact htestAbsDrow i)
  have htestAbs : MemLp testAbsSum 2 μq := by
    change MemLp (fun q =>
      (∑ i : Fin d, |φ q i|) + ∑ i : Fin d, ∑ j : Fin d, |Dφ i j q|) 2 μq
    exact htestAbsW.add htestAbsD
  have htestNormMeas : AEStronglyMeasurable testNorm μq := by
    have hφsquare : AEStronglyMeasurable
        (fun q => ∑ i : Fin d, (φ q i) ^ 2) μq := by
      have heq : (fun q => ∑ i : Fin d, (φ q i) ^ 2) =
          ∑ i : Fin d, fun q => (φ q i) ^ 2 := by
        funext q
        rw [Finset.sum_apply]
      rw [heq]
      apply Finset.aestronglyMeasurable_sum Finset.univ
      intro i hi
      exact ((hφmem i).aestronglyMeasurable.aemeasurable.pow_const 2).aestronglyMeasurable
    have hDrow (i : Fin d) : AEStronglyMeasurable
        (fun q => ∑ j : Fin d, (Dφ i j q) ^ 2) μq := by
      have heq : (fun q => ∑ j : Fin d, (Dφ i j q) ^ 2) =
          ∑ j : Fin d, fun q => (Dφ i j q) ^ 2 := by
        funext q
        rw [Finset.sum_apply]
      rw [heq]
      apply Finset.aestronglyMeasurable_sum Finset.univ
      intro j hj
      exact ((hDmem i j).aestronglyMeasurable.aemeasurable.pow_const 2).aestronglyMeasurable
    have hDsquare : AEStronglyMeasurable
        (fun q => ∑ i : Fin d, ∑ j : Fin d, (Dφ i j q) ^ 2) μq := by
      have heq : (fun q => ∑ i : Fin d, ∑ j : Fin d, (Dφ i j q) ^ 2) =
          ∑ i : Fin d, fun q => ∑ j : Fin d, (Dφ i j q) ^ 2 := by
        funext q
        rw [Finset.sum_apply]
      rw [heq]
      apply Finset.aestronglyMeasurable_sum Finset.univ
      intro i hi
      exact hDrow i
    exact Real.continuous_sqrt.comp_aestronglyMeasurable (hφsquare.add hDsquare)
  have hφsq (q : GKEK.Pos d) (i : Fin d) :
      (φ q i) ^ 2 ≤ (∑ i : Fin d, (φ q i) ^ 2) :=
    Finset.single_le_sum (fun i _ => sq_nonneg (φ q i)) (Finset.mem_univ i)
  have hDsqrow (q : GKEK.Pos d) (i j : Fin d) :
      (Dφ i j q) ^ 2 ≤ ∑ j : Fin d, (Dφ i j q) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (Dφ i j q)) (Finset.mem_univ j)
  have hDsq (q : GKEK.Pos d) (i j : Fin d) :
      (Dφ i j q) ^ 2 ≤ ∑ i : Fin d, ∑ j : Fin d, (Dφ i j q) ^ 2 := by
    calc
      (Dφ i j q) ^ 2 ≤ ∑ j : Fin d, (Dφ i j q) ^ 2 := hDsqrow q i j
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, (Dφ i j q) ^ 2 := by
        exact Finset.single_le_sum
          (s := Finset.univ)
          (f := fun k : Fin d => ∑ j : Fin d, (Dφ k j q) ^ 2)
          (a := i)
          (fun k hk => Finset.sum_nonneg fun j hj => sq_nonneg (Dφ k j q))
          (Finset.mem_univ i)
  have htestAbsMajorant (q : GKEK.Pos d) : testNorm q ≤ testAbsSum q := by
    have hA : (∑ i : Fin d, (φ q i) ^ 2) ≤ (∑ i : Fin d, |φ q i|) ^ 2 := by
      simpa only [sq_abs] using
        (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
          (f := fun i => |φ q i|) (fun i _ => abs_nonneg _))
    have hrow (i : Fin d) :
        (∑ j : Fin d, (Dφ i j q) ^ 2) ≤ (∑ j : Fin d, |Dφ i j q|) ^ 2 := by
      simpa only [sq_abs] using
        (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
          (f := fun j => |Dφ i j q|) (fun j _ => abs_nonneg _))
    have hB : (∑ i : Fin d, ∑ j : Fin d, (Dφ i j q) ^ 2) ≤
        (∑ i : Fin d, ∑ j : Fin d, |Dφ i j q|) ^ 2 := by
      calc
        _ ≤ ∑ i : Fin d, (∑ j : Fin d, |Dφ i j q|) ^ 2 :=
          Finset.sum_le_sum fun i _ => hrow i
        _ ≤ _ := by
          simpa only [sq_abs] using
            (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
              (f := fun i => ∑ j : Fin d, |Dφ i j q|)
              (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _))
    have hA0 : 0 ≤ ∑ i : Fin d, |φ q i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    have hB0 : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, |Dφ i j q| :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    rw [Real.sqrt_le_iff]
    constructor
    · exact add_nonneg hA0 hB0
    · change (∑ i : Fin d, (φ q i) ^ 2) +
        ∑ i : Fin d, ∑ j : Fin d, (Dφ i j q) ^ 2 ≤
        ((∑ i : Fin d, |φ q i|) + ∑ i : Fin d, ∑ j : Fin d, |Dφ i j q|) ^ 2
      nlinarith [hA, hB, mul_nonneg hA0 hB0]
  have htestNorm : MemLp testNorm 2 μq := by
    have hmajorant (q : GKEK.Pos d) : ‖testNorm q‖ ≤ testAbsSum q := by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact htestAbsMajorant q
    rw [memLp_iff]
    exact lt_of_le_of_lt
      (eLpNorm_mono_ae_real htestNormMeas (Filter.Eventually.of_forall hmajorant))
      htestAbs.eLpNorm_lt_top
  have hφnorm_le (i : Fin d) : eLpNorm (fun q => φ q i) 2 μq ≤
      eLpNorm testNorm 2 μq := by
    apply eLpNorm_mono_ae_real (hφmem i).aestronglyMeasurable
    filter_upwards with q
    have hle : |φ q i| ≤ testNorm q := Real.abs_le_sqrt (by
      exact (hφsq q i).trans (le_add_of_nonneg_right
        (Finset.sum_nonneg fun i _ =>
          Finset.sum_nonneg fun j _ => sq_nonneg (Dφ i j q))))
    have hnorm : ‖φ q i‖ ≤ testNorm q := by
      rw [Real.norm_eq_abs]
      exact hle
    exact hnorm
  have hDnorm_le (i j : Fin d) : eLpNorm (Dφ i j) 2 μq ≤
      eLpNorm testNorm 2 μq := by
    apply eLpNorm_mono_ae_real (hDmem i j).aestronglyMeasurable
    filter_upwards with q
    have hle : |Dφ i j q| ≤ testNorm q := Real.abs_le_sqrt (by
      exact (hDsq q i j).trans (le_add_of_nonneg_left
        (Finset.sum_nonneg fun i _ => sq_nonneg (φ q i))))
    have hnorm : ‖Dφ i j q‖ ≤ testNorm q := by
      rw [Real.norm_eq_abs]
      exact hle
    exact hnorm
  change (∑ j : Fin d, ∑ i : Fin d, eLpNorm (M i j) 2 μq) +
      ∑ j : Fin d, eLpNorm (N j) 2 μq ≤
    ENNReal.ofReal C_Q * eLpNorm G 2 μQ at hMN
  change ∑ j : Fin d, eLpNorm (S j) 2 μq ≤
    ENNReal.ofReal C_Q * eLpNorm r 2 μQ at hS2'
  have hMNrhs_lt : ENNReal.ofReal C_Q * eLpNorm G 2 μQ < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG.1.eLpNorm_lt_top
  have hSrhs_lt : ENNReal.ofReal C_Q * eLpNorm r 2 μQ < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hr.eLpNorm_lt_top
  have hMfinite (i j : Fin d) : eLpNorm (M i j) 2 μq < ⊤ := by
    have hinner : eLpNorm (M i j) 2 μq ≤ ∑ i' : Fin d, eLpNorm (M i' j) 2 μq :=
      Finset.single_le_sum (s := Finset.univ) (f := fun i' => eLpNorm (M i' j) 2 μq)
        (fun i' hi => by positivity) (Finset.mem_univ i)
    have houter : (∑ i' : Fin d, eLpNorm (M i' j) 2 μq) ≤
        ∑ j' : Fin d, ∑ i' : Fin d, eLpNorm (M i' j') 2 μq :=
      Finset.single_le_sum (s := Finset.univ)
        (f := fun j' => ∑ i' : Fin d, eLpNorm (M i' j') 2 μq)
        (fun j' hj => Finset.sum_nonneg fun i' hi => by positivity)
        (Finset.mem_univ j)
    have hle : eLpNorm (M i j) 2 μq ≤
        (∑ j' : Fin d, ∑ i' : Fin d, eLpNorm (M i' j') 2 μq) +
          ∑ j' : Fin d, eLpNorm (N j') 2 μq := by
      exact (hinner.trans houter).trans (le_add_of_nonneg_right (by positivity))
    exact lt_of_le_of_lt (hle.trans hMN) hMNrhs_lt
  have hNfinite (j : Fin d) : eLpNorm (N j) 2 μq < ⊤ := by
    have hsingle : eLpNorm (N j) 2 μq ≤ ∑ j' : Fin d, eLpNorm (N j') 2 μq :=
      Finset.single_le_sum (s := Finset.univ) (f := fun j' => eLpNorm (N j') 2 μq)
        (fun j' hj => by positivity) (Finset.mem_univ j)
    have hle : eLpNorm (N j) 2 μq ≤
        (∑ j' : Fin d, ∑ i' : Fin d, eLpNorm (M i' j') 2 μq) +
          ∑ j' : Fin d, eLpNorm (N j') 2 μq :=
      hsingle.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun j' hj =>
        Finset.sum_nonneg fun i' hi => by positivity))
    exact lt_of_le_of_lt (hle.trans hMN) hMNrhs_lt
  have hSfinite (j : Fin d) : eLpNorm (S j) 2 μq < ⊤ := by
    have hsingle : eLpNorm (S j) 2 μq ≤ ∑ j' : Fin d, eLpNorm (S j') 2 μq :=
      Finset.single_le_sum (s := Finset.univ) (f := fun j' => eLpNorm (S j') 2 μq)
        (fun j' hj => by positivity) (Finset.mem_univ j)
    exact lt_of_le_of_lt (hsingle.trans hS2') hSrhs_lt
  have hMmem (i j : Fin d) : MemLp (M i j) 2 μq := memLp_iff.mpr (hMfinite i j)
  have hNmem (j : Fin d) : MemLp (N j) 2 μq := memLp_iff.mpr (hNfinite j)
  have hSmem (j : Fin d) : MemLp (S j) 2 μq := memLp_iff.mpr (hSfinite j)
  have hMsum_lt : (∑ j : Fin d, ∑ i : Fin d, eLpNorm (M i j) 2 μq) < ⊤ := by
    apply ENNReal.sum_lt_top.mpr
    intro j hj
    apply ENNReal.sum_lt_top.mpr
    intro i hi
    exact hMfinite i j
  have hNsum_lt : (∑ j : Fin d, eLpNorm (N j) 2 μq) < ⊤ := by
    apply ENNReal.sum_lt_top.mpr
    intro j hj
    exact hNfinite j
  have hSsum_lt : (∑ j : Fin d, eLpNorm (S j) 2 μq) < ⊤ := by
    apply ENNReal.sum_lt_top.mpr
    intro j hj
    exact hSfinite j
  have hMsum_toReal :
      (∑ j : Fin d, ∑ i : Fin d, eLpNorm (M i j) 2 μq).toReal =
        ∑ j : Fin d, ∑ i : Fin d, (eLpNorm (M i j) 2 μq).toReal := by
    calc
      _ = ∑ j : Fin d, (∑ i : Fin d, eLpNorm (M i j) 2 μq).toReal :=
        ENNReal.toReal_sum (s := Finset.univ)
          (f := fun j => ∑ i : Fin d, eLpNorm (M i j) 2 μq)
          (fun j hj => (ENNReal.sum_lt_top.mpr (by
            intro i hi
            exact hMfinite i j)).ne)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j hj
        exact ENNReal.toReal_sum (s := Finset.univ)
          (f := fun i => eLpNorm (M i j) 2 μq)
          (fun i hi => (hMfinite i j).ne)
  have hNsum_toReal :
      (∑ j : Fin d, eLpNorm (N j) 2 μq).toReal =
        ∑ j : Fin d, (eLpNorm (N j) 2 μq).toReal :=
    ENNReal.toReal_sum (s := Finset.univ) (f := fun j => eLpNorm (N j) 2 μq)
      (fun j hj => (hNfinite j).ne)
  have hSsum_toReal :
      (∑ j : Fin d, eLpNorm (S j) 2 μq).toReal =
        ∑ j : Fin d, (eLpNorm (S j) 2 μq).toReal :=
    ENNReal.toReal_sum (s := Finset.univ) (f := fun j => eLpNorm (S j) 2 μq)
      (fun j hj => (hSfinite j).ne)
  have hMNreal :
      (∑ j : Fin d, ∑ i : Fin d, (eLpNorm (M i j) 2 μq).toReal) +
        ∑ j : Fin d, (eLpNorm (N j) 2 μq).toReal ≤
      C_Q * (eLpNorm G 2 μQ).toReal := by
    calc
      _ = ((∑ j : Fin d, ∑ i : Fin d, eLpNorm (M i j) 2 μq) +
          ∑ j : Fin d, eLpNorm (N j) 2 μq).toReal := by
            rw [ENNReal.toReal_add hMsum_lt.ne hNsum_lt.ne, hMsum_toReal, hNsum_toReal]
      _ ≤ (ENNReal.ofReal C_Q * eLpNorm G 2 μQ).toReal :=
        ENNReal.toReal_mono hMNrhs_lt.ne hMN
      _ = C_Q * (eLpNorm G 2 μQ).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_Q]
  have hSreal :
      (∑ j : Fin d, (eLpNorm (S j) 2 μq).toReal) ≤
        C_Q * (eLpNorm r 2 μQ).toReal := by
    calc
      _ = (∑ j : Fin d, eLpNorm (S j) 2 μq).toReal := hSsum_toReal.symm
      _ ≤ (ENNReal.ofReal C_Q * eLpNorm r 2 μQ).toReal :=
        ENNReal.toReal_mono hSrhs_lt.ne hS2'
      _ = C_Q * (eLpNorm r 2 μQ).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_Q]

  have hIdn (n : ℕ) (j : Fin d) :
      -∫ q in Qq, a q * fderiv ℝ (ψ n j) q (EuclideanSpace.single j 1) ∂volume =
        (∑ i : Fin d, ∫ q in Qq,
          M i j q * fderiv ℝ (ψ n j) q (EuclideanSpace.single i 1) ∂volume) +
          ∫ q in Qq, N j q * ψ n j q ∂volume -
            ∫ q in Qq, S j q * ψ n j q ∂volume := by
    simpa [Qq, Qp, a, z, ζj, M, N, S] using
      hIdentity j (ψ n j) (hψ n j).1 (hψ n j).2.1 (hψ n j).2.2
  have hLconv (j : Fin d) :
      Tendsto (fun n => ∫ q in Qq,
        a q * fderiv ℝ (ψ n j) q (EuclideanSpace.single j 1) ∂volume)
        atTop (𝓝 (∫ q in Qq, a q * Dφ j j q ∂volume)) := by
    simpa [μq] using localMomentNegNormTendstoIntegralMul ha (hDmem j j)
      (fun n => hψdmem n j j) (by simpa [μq] using hψD j j)
  have hMconv (i j : Fin d) :
      Tendsto (fun n => ∫ q in Qq,
        M i j q * fderiv ℝ (ψ n j) q (EuclideanSpace.single i 1) ∂volume)
        atTop (𝓝 (∫ q in Qq, M i j q * Dφ j i q ∂volume)) := by
    simpa [μq] using localMomentNegNormTendstoIntegralMul (hMmem i j) (hDmem j i)
      (fun n => hψdmem n j i) (by simpa [μq] using hψD j i)
  have hNconv (j : Fin d) :
      Tendsto (fun n => ∫ q in Qq, N j q * ψ n j q ∂volume)
        atTop (𝓝 (∫ q in Qq, N j q * (φ q).ofLp j ∂volume)) := by
    simpa [μq] using localMomentNegNormTendstoIntegralMul (hNmem j) (hφmem j)
      (fun n => hψmem n j) (by simpa [μq] using hψW j)
  have hSconv (j : Fin d) :
      Tendsto (fun n => ∫ q in Qq, S j q * ψ n j q ∂volume)
        atTop (𝓝 (∫ q in Qq, S j q * (φ q).ofLp j ∂volume)) := by
    simpa [μq] using localMomentNegNormTendstoIntegralMul (hSmem j) (hφmem j)
      (fun n => hψmem n j) (by simpa [μq] using hψW j)
  have hMsumConv (j : Fin d) :
      Tendsto (fun n => ∑ i : Fin d, ∫ q in Qq,
        M i j q * fderiv ℝ (ψ n j) q (EuclideanSpace.single i 1) ∂volume)
        atTop (𝓝 (∑ i : Fin d, ∫ q in Qq, M i j q * Dφ j i q ∂volume)) := by
    simpa using localMomentNegNormTendstoFinsetSum (s := Finset.univ)
      (f := fun i n => ∫ q in Qq,
        M i j q * fderiv ℝ (ψ n j) q (EuclideanSpace.single i 1) ∂volume)
      (g := fun i => ∫ q in Qq, M i j q * Dφ j i q ∂volume)
      (fun i hi => hMconv i j)
  have hEqLimit (j : Fin d) :
      -∫ q in Qq, a q * Dφ j j q ∂volume =
        (∑ i : Fin d, ∫ q in Qq, M i j q * Dφ j i q ∂volume) +
          ∫ q in Qq, N j q * φ q j ∂volume -
            ∫ q in Qq, S j q * φ q j ∂volume := by
    let lhs : ℕ → ℝ := fun n =>
      -∫ q in Qq, a q * fderiv ℝ (ψ n j) q (EuclideanSpace.single j 1) ∂volume
    let rhs : ℕ → ℝ := fun n =>
      (∑ i : Fin d, ∫ q in Qq,
        M i j q * fderiv ℝ (ψ n j) q (EuclideanSpace.single i 1) ∂volume) +
        ∫ q in Qq, N j q * ψ n j q ∂volume -
          ∫ q in Qq, S j q * ψ n j q ∂volume
    have hlhs : Tendsto lhs atTop
        (𝓝 (-∫ q in Qq, a q * Dφ j j q ∂volume)) := by
      simpa [lhs] using (hLconv j).neg
    have hrhs : Tendsto rhs atTop
        (𝓝 ((∑ i : Fin d, ∫ q in Qq, M i j q * Dφ j i q ∂volume) +
          ∫ q in Qq, N j q * φ q j ∂volume -
            ∫ q in Qq, S j q * φ q j ∂volume)) := by
      simpa [rhs, sub_eq_add_neg, add_assoc] using
        (hMsumConv j).add ((hNconv j).sub (hSconv j))
    have hEq (n : ℕ) : lhs n = rhs n := hIdn n j
    have hlhs' : Tendsto rhs atTop
        (𝓝 (-∫ q in Qq, a q * Dφ j j q ∂volume)) :=
      hlhs.congr' (Filter.Eventually.of_forall fun n => hEq n)
    exact tendsto_nhds_unique hlhs' hrhs

  let testNormReal : ℝ := (eLpNorm testNorm 2 μq).toReal
  have htestNormReal_nonneg : 0 ≤ testNormReal := by
    exact ENNReal.toReal_nonneg
  have hDreal (i j : Fin d) : (eLpNorm (Dφ i j) 2 μq).toReal ≤ testNormReal :=
    ENNReal.toReal_mono (ne_of_lt htestNorm.eLpNorm_lt_top) (hDnorm_le i j)
  have hφreal (i : Fin d) : (eLpNorm (fun q => (φ q).ofLp i) 2 μq).toReal ≤
      testNormReal := ENNReal.toReal_mono (ne_of_lt htestNorm.eLpNorm_lt_top) (hφnorm_le i)
  have hMterm (i j : Fin d) :
      |∫ q in Qq, M i j q * Dφ j i q ∂volume| ≤
        (eLpNorm (M i j) 2 μq).toReal * testNormReal := by
    calc
      _ ≤ (eLpNorm (M i j) 2 μq).toReal * (eLpNorm (Dφ j i) 2 μq).toReal := by
        simpa [μq] using localMomentNegNormAbsIntegralMul_le (hMmem i j) (hDmem j i)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hDreal j i) (ENNReal.toReal_nonneg)
  have hNterm (j : Fin d) :
      |∫ q in Qq, N j q * (φ q).ofLp j ∂volume| ≤
        (eLpNorm (N j) 2 μq).toReal * testNormReal := by
    calc
      _ ≤ (eLpNorm (N j) 2 μq).toReal *
          (eLpNorm (fun q => (φ q).ofLp j) 2 μq).toReal := by
        simpa [μq] using localMomentNegNormAbsIntegralMul_le (hNmem j) (hφmem j)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hφreal j) (ENNReal.toReal_nonneg)
  have hSterm (j : Fin d) :
      |∫ q in Qq, S j q * (φ q).ofLp j ∂volume| ≤
        (eLpNorm (S j) 2 μq).toReal * testNormReal := by
    calc
      _ ≤ (eLpNorm (S j) 2 μq).toReal *
          (eLpNorm (fun q => (φ q).ofLp j) 2 μq).toReal := by
        simpa [μq] using localMomentNegNormAbsIntegralMul_le (hSmem j) (hφmem j)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hφreal j) (ENNReal.toReal_nonneg)
  have hMcomponent (j : Fin d) :
      |∑ i : Fin d, ∫ q in Qq, M i j q * Dφ j i q ∂volume| ≤
        (∑ i : Fin d, (eLpNorm (M i j) 2 μq).toReal) * testNormReal := by
    calc
      _ ≤ ∑ i : Fin d, |∫ q in Qq, M i j q * Dφ j i q ∂volume| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d, (eLpNorm (M i j) 2 μq).toReal * testNormReal :=
        Finset.sum_le_sum fun i hi => hMterm i j
      _ = _ := by rw [Finset.sum_mul]
  have hEquationComponent (j : Fin d) :
      |∫ q in Qq, a q * Dφ j j q ∂volume| ≤
        ((∑ i : Fin d, (eLpNorm (M i j) 2 μq).toReal) +
          (eLpNorm (N j) 2 μq).toReal + (eLpNorm (S j) 2 μq).toReal) * testNormReal := by
    let m : ℝ := ∑ i : Fin d, (eLpNorm (M i j) 2 μq).toReal
    let n : ℝ := (eLpNorm (N j) 2 μq).toReal
    let s : ℝ := (eLpNorm (S j) 2 μq).toReal
    have htri :
        |∫ q in Qq, a q * Dφ j j q ∂volume| ≤
          |∑ i : Fin d, ∫ q in Qq, M i j q * Dφ j i q ∂volume| +
            |∫ q in Qq, N j q * (φ q).ofLp j ∂volume| +
              |∫ q in Qq, S j q * (φ q).ofLp j ∂volume| := by
      calc
        _ = |-∫ q in Qq, a q * Dφ j j q ∂volume| := by rw [abs_neg]
        _ = |(∑ i : Fin d, ∫ q in Qq, M i j q * Dφ j i q ∂volume) +
              ∫ q in Qq, N j q * (φ q).ofLp j ∂volume -
                ∫ q in Qq, S j q * (φ q).ofLp j ∂volume| := by rw [hEqLimit j]
        _ ≤ _ := by
          calc
            _ ≤ |(∑ i : Fin d, ∫ q in Qq, M i j q * Dφ j i q ∂volume) +
                ∫ q in Qq, N j q * (φ q).ofLp j ∂volume| +
                  |∫ q in Qq, S j q * (φ q).ofLp j ∂volume| := abs_sub _ _
            _ ≤ _ := by
              have habs :
                  |(∑ i : Fin d, ∫ q in Qq, M i j q * Dφ j i q ∂volume) +
                    ∫ q in Qq, N j q * (φ q).ofLp j ∂volume| ≤
                    |∑ i : Fin d, ∫ q in Qq, M i j q * Dφ j i q ∂volume| +
                      |∫ q in Qq, N j q * (φ q).ofLp j ∂volume| := abs_add_le _ _
              calc
                _ ≤ (|∑ i : Fin d, ∫ q in Qq, M i j q * Dφ j i q ∂volume| +
                    |∫ q in Qq, N j q * (φ q).ofLp j ∂volume|) +
                    |∫ q in Qq, S j q * (φ q).ofLp j ∂volume| :=
                      add_le_add_left habs _
                _ = _ := by ring
    change |∫ q in Qq, a q * Dφ j j q ∂volume| ≤ (m + n + s) * testNormReal
    calc
      _ ≤ _ := htri.trans (by
        dsimp [m, n, s]
        exact add_le_add (add_le_add (hMcomponent j) (hNterm j)) (hSterm j))
      _ = _ := by ring
  have htotal :
      |∑ j : Fin d, ∫ q in Qq, a q * Dφ j j q ∂volume| ≤
        ((∑ j : Fin d, ∑ i : Fin d, (eLpNorm (M i j) 2 μq).toReal) +
          ∑ j : Fin d, (eLpNorm (N j) 2 μq).toReal +
            ∑ j : Fin d, (eLpNorm (S j) 2 μq).toReal) * testNormReal := by
    calc
      _ ≤ ∑ j : Fin d, |∫ q in Qq, a q * Dφ j j q ∂volume| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin d,
          ((∑ i : Fin d, (eLpNorm (M i j) 2 μq).toReal) +
            (eLpNorm (N j) 2 μq).toReal + (eLpNorm (S j) 2 μq).toReal) * testNormReal :=
        Finset.sum_le_sum fun j hj => hEquationComponent j
      _ = _ := by
        rw [← Finset.sum_mul]
        congr 1
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hcoefficient :
      (∑ j : Fin d, ∑ i : Fin d, (eLpNorm (M i j) 2 μq).toReal) +
        ∑ j : Fin d, (eLpNorm (N j) 2 μq).toReal +
          ∑ j : Fin d, (eLpNorm (S j) 2 μq).toReal ≤
        C_Q * ((eLpNorm G 2 μQ).toReal + (eLpNorm r 2 μQ).toReal) := by
    calc
      _ ≤ C_Q * (eLpNorm G 2 μQ).toReal + C_Q * (eLpNorm r 2 μQ).toReal :=
        add_le_add hMNreal hSreal
      _ = _ := by ring
  calc
    _ ≤ ((∑ j : Fin d, ∑ i : Fin d, (eLpNorm (M i j) 2 μq).toReal) +
        ∑ j : Fin d, (eLpNorm (N j) 2 μq).toReal +
          ∑ j : Fin d, (eLpNorm (S j) 2 μq).toReal) * testNormReal := htotal
    _ ≤ C_Q * ((eLpNorm G 2 μQ).toReal + (eLpNorm r 2 μQ).toReal) * testNormReal :=
      mul_le_mul_of_nonneg_right hcoefficient htestNormReal_nonneg

end GKEK.Internal.Wells
