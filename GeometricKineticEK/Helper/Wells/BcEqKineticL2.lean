/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqLocalMomentIdentity
public import GeometricKineticEK.Helper.Wells.BcEqZ
public import GeometricKineticEK.Helper.Wells.BcEqMomentNCoefficientBounds
public import GeometricKineticEK.Helper.Wells.BcPropNecas
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Kinetic product cube L² estimate
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal
set_option linter.style.haveILetI false

namespace GKEK.Internal.Wells

local instance instWellsBcEqKineticL2HolderTwoTwoOne :
    ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 :=
  ⟨by simpa using ENNReal.inv_two_add_inv_two⟩

local instance instWellsBcEqKineticL2HolderTopTopTop :
    ENNReal.HolderTriple (⊤ : ℝ≥0∞) ⊤ ⊤ := ⟨by simp⟩

local instance instWellsBcEqKineticL2HolderTwoTopTwo :
    ENNReal.HolderTriple (2 : ℝ≥0∞) ⊤ 2 := ⟨by simp⟩

local instance instWellsBcEqKineticL2HolderTopTwoTwo :
    ENNReal.HolderTriple (⊤ : ℝ≥0∞) 2 2 := ⟨by simp⟩

private theorem kineticL2_eNormIntegralMul {β : Type*} [MeasurableSpace β]
    {ν : Measure β} {f g : β → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    ‖∫ x, f x * g x ∂ν‖ₑ ≤ eLpNorm f 2 ν * eLpNorm g 2 ν := by
  have hmul : MemLp (fun x => f x * g x) 1 ν := hf.mul hg
  have hmulInt : Integrable (fun x => f x * g x) ν := memLp_one_iff_integrable.mp hmul
  calc
    ‖∫ x, f x * g x ∂ν‖ₑ ≤ ∫⁻ x, ‖f x * g x‖ₑ ∂ν := eNorm_integral_le_lintegral_eNorm _
    _ = eLpNorm (fun x => f x * g x) 1 ν :=
      (eLpNorm_one_eq_lintegral_eNorm hmulInt.aestronglyMeasurable).symm
    _ ≤ (1 : ℝ≥0∞) * eLpNorm f 2 ν * eLpNorm g 2 ν := by
      exact eLpNorm_le_eLpNorm_mul_eLpNorm (fun x y : ℝ => x * y) 1 continuous_mul
        hf.aestronglyMeasurable hg.aestronglyMeasurable (ae_of_all _ fun _ => by simp)
    _ = eLpNorm f 2 ν * eLpNorm g 2 ν := by simp

private theorem kineticL2_weightedAverageMemLp {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [SFinite ν] {F : α × β → ℝ} {ψ : β → ℝ}
    (hF : MemLp F 2 (μ.prod ν)) (hψ : MemLp ψ 2 ν) :
    MemLp (fun q => ∫ p, F (q, p) * ψ p ∂ν) 2 μ := by
  let sectionNorm : α → ℝ≥0∞ := fun q => eLpNorm (fun p => F (q, p)) 2 ν
  let moment : α → ℝ := fun q => ∫ p, F (q, p) * ψ p ∂ν
  have hprod : AEStronglyMeasurable (fun z : α × β => F z * ψ z.2) (μ.prod ν) :=
    hF.aestronglyMeasurable.mul hψ.aestronglyMeasurable.comp_snd
  have hmoment : AEStronglyMeasurable moment μ := hprod.integral_prod_right'
  have hsectionNorm : AEStronglyMeasurable sectionNorm μ :=
    hF.aestronglyMeasurable.eLpNorm_prod_right
  have hsectionNormLp : MemLp sectionNorm 2 μ := by
    rw [memLp_iff]
    change eLpNorm (fun q => eLpNorm (fun p => F (q, p)) 2 ν) 2 μ < ⊤
    rw [← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hF.aestronglyMeasurable]
    exact hF.eLpNorm_lt_top
  have hmajorantLp : MemLp (fun q => sectionNorm q * eLpNorm ψ 2 ν) 2 μ := by
    rw [memLp_iff]
    have hfun : (fun q => sectionNorm q * eLpNorm ψ 2 ν) =
        fun q => eLpNorm ψ 2 ν * sectionNorm q := by
      funext q
      exact mul_comm _ _
    rw [hfun, eLpNorm_const_mul_ennreal hsectionNorm]
    exact ENNReal.mul_lt_top hψ.eLpNorm_lt_top hsectionNormLp.eLpNorm_lt_top
  have hsection : ∀ᵐ q ∂μ, MemLp (fun p => F (q, p)) 2 ν := hF.ae_memLp_prod_right
  have hbound : ∀ᵐ q ∂μ, ‖moment q‖ₑ ≤ sectionNorm q * eLpNorm ψ 2 ν := by
    filter_upwards [hsection] with q hq
    exact kineticL2_eNormIntegralMul hq hψ
  exact hmajorantLp.of_le_eNorm hmoment hbound

private theorem kineticL2_memLp_limit {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (g : ℕ → α → ℝ)
    (hg : ∀ n, MemLp (g n) 2 μ)
    (hconv : Tendsto (fun n => eLpNorm (g n - f) 2 μ) atTop (𝓝 0)) :
    MemLp f 2 μ := by
  have hsmall : ∀ᶠ n in atTop, eLpNorm (g n - f) 2 μ < 1 :=
    hconv.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
  obtain ⟨n, hn⟩ := hsmall.exists
  have hdiff : MemLp (g n - f) 2 μ := by
    rw [memLp_iff]
    exact lt_trans hn (by norm_num)
  have hresult := (hg n).sub hdiff
  have heq : f = g n - (g n - f) := by
    funext x
    simp
  rw [heq]
  exact hresult

private theorem kineticL2_pairing_tendsto {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f : ℕ → α → ℝ) (fLim g : α → ℝ)
    (hf : ∀ n, MemLp (f n) 2 μ) (hfLim : MemLp fLim 2 μ) (hg : MemLp g 2 μ)
    (hconv : Tendsto (fun n => eLpNorm (f n - fLim) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x * g x ∂μ) atTop
      (𝓝 (∫ x, fLim x * g x ∂μ)) := by
  letI instWellsBcEqKineticL2PairFact : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI instWellsBcEqKineticL2PairInner : InnerProductSpace ℝ (Lp ℝ 2 μ) :=
    MeasureTheory.L2.innerProductSpace (α := α) (E := ℝ) (μ := μ)
  let u : ℕ → Lp ℝ 2 μ := fun n => (hf n).toLp (f n)
  let uLim : Lp ℝ 2 μ := hfLim.toLp fLim
  have hu : Tendsto u atTop (𝓝 uLim) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf fLim hfLim).2 hconv
  have hpair : Tendsto (fun n => (u n, hg.toLp g)) atTop
      (𝓝 (uLim, hg.toLp g)) := by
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

private theorem kineticL2_tendsto_finset_sum {ι β : Type*} [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) (f : ι → ℕ → β)
    (g : ι → β) (h : ∀ i ∈ s, Tendsto (fun n => f i n) atTop (𝓝 (g i))) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : β)) atTop (𝓝 0))
  | @insert a s ha ih =>
    have htail : ∀ i ∈ s, Tendsto (fun n => f i n) atTop (𝓝 (g i)) := by
      intro i hi
      exact h i (by simp [hi])
    simpa [Finset.sum_insert, ha] using
      (h a (by simp [ha])).add (ih htail)

private theorem kineticL2_integrable_finset_sum {ι α : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have htail : ∀ i ∈ s, Integrable (f i) μ := fun i hi => hf i (by simp [hi])
    have hadd := (hf a (by simp [ha])).add (ih htail)
    convert hadd using 1
    ext x
    simp [Finset.sum_insert, ha]

private theorem kineticL2_integral_finset_sum {ι α : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have htail : ∀ i ∈ s, Integrable (f i) μ := fun i hi => hf i (by simp [hi])
    calc
      ∫ x, (∑ i ∈ insert a s, f i x) ∂μ =
          ∫ x, (f a x + ∑ i ∈ s, f i x) ∂μ := by
        congr 1
        ext x
        simp [Finset.sum_insert, ha]
      _ = (∫ x, f a x ∂μ) + ∫ x, (∑ i ∈ s, f i x) ∂μ :=
        integral_add (hf a (by simp [ha])) (kineticL2_integrable_finset_sum s f htail)
      _ = (∫ x, f a x ∂μ) + ∑ i ∈ s, ∫ x, f i x ∂μ := by rw [ih htail]
      _ = ∑ i ∈ insert a s, ∫ x, f i x ∂μ := by simp [Finset.sum_insert, ha]

private theorem kineticL2_eLpNorm_two_toReal_sq {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hpow := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num)
    hf.aestronglyMeasurable
  have hpow' : eLpNorm f 2 μ ^ (2 : ℝ) =
      ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
    convert hpow using 1 <;> norm_num
  have hlin : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ := by
    apply lintegral_congr
    intro x
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    simp
  have hENN : eLpNorm f 2 μ ^ (2 : ℝ) =
      ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
    rw [hpow', hlin]
    exact (ofReal_integral_eq_lintegral_ofReal hf.norm.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _)).symm
  have h := congrArg ENNReal.toReal hENN
  rw [← ENNReal.toReal_rpow] at h
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae
    (Eventually.of_forall fun x => sq_nonneg (‖f x‖)))] at h
  simpa using h

private theorem kineticL2_cubeVolume {d : ℕ} (c : GKEK.Pos d) (L : ℝ)
    (hL : 0 < L) :
    volume {x : GKEK.Pos d | ∀ i : Fin d, |x i - c i| < L / 2} =
      ENNReal.ofReal (L ^ d) := by
  let B : Set (Fin d → ℝ) := Set.pi Set.univ
    (fun i => Set.Ioo (c i - L / 2) (c i + L / 2))
  have hMP : MeasurePreserving (fun x : GKEK.Pos d => x.ofLp) volume volume :=
    PiLp.volume_preserving_ofLp (Fin d)
  have hpre : (fun x : GKEK.Pos d => x.ofLp) ⁻¹' B =
      {x | ∀ i : Fin d, |x i - c i| < L / 2} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, B, Set.mem_pi,
      Set.mem_univ, true_implies]
    exact forall_congr' fun i => by
      simp only [Set.mem_Ioo]
      rw [abs_sub_lt_iff]
      constructor <;> intro h <;> constructor <;> linarith
  have hBmeas : MeasurableSet B :=
    MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ioo
  calc
    volume {x : GKEK.Pos d | ∀ i : Fin d, |x i - c i| < L / 2} = volume B := by
      simpa [hpre] using hMP.measure_preimage hBmeas.nullMeasurableSet
    _ = ∏ i : Fin d, ENNReal.ofReal ((c i + L / 2) - (c i - L / 2)) := by
      simpa [B] using (Real.volume_pi_Ioo (a := fun i : Fin d => c i - L / 2)
        (b := fun i : Fin d => c i + L / 2))
    _ = ENNReal.ofReal (L ^ d) := by
      simp_rw [show ∀ i : Fin d, (c i + L / 2) - (c i - L / 2) = L by
        intro i; ring]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact (ENNReal.ofReal_pow hL.le d).symm

private theorem kineticL2_integral_affine {d : ℕ} (c : GKEK.Pos d) {α : ℝ}
    (hα : 0 < α) (f : GKEK.Pos d → ℝ) :
    ∫ x, f (α • (x - c)) ∂volume = (α ^ d)⁻¹ * ∫ x, f x ∂volume := by
  have hshift (g : GKEK.Pos d → ℝ) :
      ∫ x, g (x - c) ∂volume = ∫ x, g x ∂volume := by
    let G : GKEK.Pos d → ℝ := g
    have h := (measurePreserving_add_left volume (-c)).integral_comp
      (Homeomorph.addLeft (-c)).measurableEmbedding G
    simpa [G, sub_eq_add_neg, add_comm] using h
  calc
    ∫ x, f (α • (x - c)) ∂volume = ∫ x, f (α • x) ∂volume :=
      hshift (fun x => f (α • x))
    _ = |(α ^ Module.finrank ℝ (GKEK.Pos d))⁻¹| • ∫ x, f x ∂volume :=
      Measure.integral_comp_smul volume f α
    _ = (α ^ d)⁻¹ * ∫ x, f x ∂volume := by
      simp [finrank_euclideanSpace, abs_of_pos hα, smul_eq_mul]

private theorem kineticL2_positionCubeClosureCompact {d : ℕ} (c : GKEK.Pos d)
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

private theorem kineticL2_phaseProductCubeFinite {d : ℕ} (x₀ : GKEK.Phase d)
    (rq rp : ℝ) : IsFiniteMeasure (volume.restrict (phaseProductCube x₀ rq rp)) := by
  let ePhase : GKEK.Phase d ≃ₜ (GKEK.Pos d × GKEK.Pos d) :=
    WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)
  let K : Set (GKEK.Phase d) := ePhase ⁻¹' (closure
    {q : GKEK.Pos d | ∀ i : Fin d, |q i - x₀.q i| < rq} ×ˢ closure
    {p : GKEK.Pos d | ∀ i : Fin d, |p i - x₀.p i| < rp})
  have hK : IsCompact K := by
    apply ePhase.isCompact_preimage.mpr
    exact (kineticL2_positionCubeClosureCompact x₀.q rq).prod
      (kineticL2_positionCubeClosureCompact x₀.p rp)
  have hD : phaseProductCube x₀ rq rp ⊆ K := by
    intro x hx
    change (x.q, x.p) ∈ closure _ ×ˢ closure _
    rcases (mem_phaseProductCube x₀ x rq rp).mp hx with ⟨hq, hp⟩
    exact ⟨subset_closure hq, subset_closure hp⟩
  apply isFiniteMeasure_restrict.mpr
  apply ne_of_lt
  exact lt_of_le_of_lt (measure_mono hD) hK.measure_lt_top

private theorem kineticL2_phaseToPairMeasurePreserving {d : ℕ} (x₀ : GKEK.Phase d)
    (rq rp : ℝ) :
    MeasurePreserving (fun x : GKEK.Phase d => (x.q, x.p))
      (volume.restrict (phaseProductCube x₀ rq rp))
      ((volume.restrict {q : GKEK.Pos d | ∀ i : Fin d, |q i - x₀.q i| < rq}).prod
        (volume.restrict {p : GKEK.Pos d | ∀ i : Fin d, |p i - x₀.p i| < rp})) := by
  let Qq : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - x₀.q i| < rq}
  let Qp : Set (GKEK.Pos d) := {p | ∀ i : Fin d, |p i - x₀.p i| < rp}
  let D : Set (GKEK.Phase d) := phaseProductCube x₀ rq rp
  have hMP : MeasurePreserving (fun x : GKEK.Phase d => (x.q, x.p))
      (volume : Measure (GKEK.Phase d)) (volume : Measure (GKEK.Pos d × GKEK.Pos d)) := by
    change MeasurePreserving (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      WithLp.ofLp x) volume volume
    exact WithLp.volume_preserving_ofLp (GKEK.Pos d) (GKEK.Pos d)
  have hQq : MeasurableSet Qq := by dsimp [Qq]; measurability
  have hQp : MeasurableSet Qp := by dsimp [Qp]; measurability
  have hD : MeasurableSet D := by
    change MeasurableSet {x : GKEK.Phase d | x.q ∈ Qq ∧ x.p ∈ Qp}
    have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
        (WithLp.ofLp x).1)
      fun_prop
    have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
        (WithLp.ofLp x).2)
      fun_prop
    exact (hQq.preimage hq.measurable).inter (hQp.preimage hp.measurable)
  have hpre : (fun x : GKEK.Phase d => (x.q, x.p)) ⁻¹' (Qq ×ˢ Qp) = D := by
    ext x
    simp [Qq, Qp, D, phaseProductCube]
  have hrestrict := hMP.restrict_preimage (s := Qq ×ˢ Qp) (MeasurableSet.prod hQq hQp)
  have hprod : (volume.restrict Qq).prod (volume.restrict Qp) =
      (volume : Measure (GKEK.Pos d × GKEK.Pos d)).restrict (Qq ×ˢ Qp) :=
    Measure.prod_restrict Qq Qp
  rw [hpre] at hrestrict
  simpa only [← hprod, Qq, Qp, D] using hrestrict

private theorem kineticL2_phasePairMeasurePreserving {d : ℕ} (x₀ : GKEK.Phase d)
    (rq rp : ℝ) :
    MeasurePreserving (fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2)
      ((volume.restrict {q : GKEK.Pos d | ∀ i : Fin d, |q i - x₀.q i| < rq}).prod
        (volume.restrict {p : GKEK.Pos d | ∀ i : Fin d, |p i - x₀.p i| < rp}))
      (volume.restrict (phaseProductCube x₀ rq rp)) := by
  let Qq : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - x₀.q i| < rq}
  let Qp : Set (GKEK.Pos d) := {p | ∀ i : Fin d, |p i - x₀.p i| < rp}
  let f : GKEK.Pos d × GKEK.Pos d → GKEK.Phase d := fun y =>
    GKEK.Phase.mk y.1 y.2
  have hf : MeasurePreserving f (volume : Measure (GKEK.Pos d × GKEK.Pos d)) volume := by
    simpa [f, GKEK.Phase.mk] using
      (WithLp.volume_preserving_toLp (GKEK.Pos d) (GKEK.Pos d))
  have hpre : f ⁻¹' phaseProductCube x₀ rq rp = Qq ×ˢ Qp := by
    ext y
    simp [f, Qq, Qp, phaseProductCube, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hQq : MeasurableSet Qq := by dsimp [Qq]; measurability
  have hQp : MeasurableSet Qp := by dsimp [Qp]; measurability
  have hD : MeasurableSet (phaseProductCube x₀ rq rp) := by
    have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
        (WithLp.ofLp x).1)
      fun_prop
    have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
        (WithLp.ofLp x).2)
      fun_prop
    change MeasurableSet {x : GKEK.Phase d | x.q ∈ Qq ∧ x.p ∈ Qp}
    exact (hQq.preimage hq.measurable).inter (hQp.preimage hp.measurable)
  have hrestrict := hf.restrict_preimage hD
  have hprod : (volume.restrict Qq).prod (volume.restrict Qp) =
      (volume : Measure (GKEK.Pos d × GKEK.Pos d)).restrict (Qq ×ˢ Qp) :=
    Measure.prod_restrict Qq Qp
  simpa only [hpre, ← hprod, Qq, Qp] using hrestrict

private theorem kineticL2_innerMemLp {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure α}
    {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    {f g : α → E} (hf : MemLp f p μ) (hg : MemLp g q μ) :
    MemLp (fun x => inner ℝ (f x) (g x)) r μ := by
  have hnorm : MemLp (fun x => ‖f x‖ * ‖g x‖) r μ := hf.norm.mul hg.norm
  apply hnorm.of_le (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
  filter_upwards with x
  simpa only [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using
      (abs_real_inner_le_norm (f x) (g x))

private theorem kineticL2_gradientMemLpTop {d : ℕ}
    (φ : GKEK.Pos d → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    MemLp (gradient φ) (⊤ : ℝ≥0∞) volume := by
  let E : GKEK.Pos d ≃ₗᵢ⋆[ℝ] StrongDual ℝ (GKEK.Pos d) :=
    InnerProductSpace.toDual ℝ (GKEK.Pos d)
  have hgrad_eq : gradient φ = fun x => E.symm (fderiv ℝ φ x) := by
    funext x
    apply E.injective
    simp [E]
  have hfd : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by norm_num)
  have hgrad : Continuous (gradient φ) := by
    rw [hgrad_eq]
    exact E.symm.continuous.comp hfd
  have hfdc : HasCompactSupport (fderiv ℝ φ) := hφc.fderiv (𝕜 := ℝ)
  have hgradc : HasCompactSupport (gradient φ) := by
    rw [hgrad_eq]
    exact hfdc.comp_left (by simp)
  exact hgrad.memLp_of_hasCompactSupport hgradc

private theorem kineticL2_normProductIntegral {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f g : α → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤
      (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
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
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ lpNorm f 2 μ * lpNorm g 2 μ := by
      rw [hfLp, hgLp]
      exact h
    _ = (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]

private theorem kineticL2_innerPairingAbsBound {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure α}
    {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ x, inner ℝ (f x) (g x) ∂μ‖ ≤
      (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have hprod : Integrable (fun x => ‖f x‖ * ‖g x‖) μ := by
    exact memLp_one_iff_integrable.mp (hf.norm.mul hg.norm)
  have hinner : Integrable (fun x => inner ℝ (f x) (g x)) μ := by
    exact memLp_one_iff_integrable.mp (kineticL2_innerMemLp hf hg)
  calc
    ‖∫ x, inner ℝ (f x) (g x) ∂μ‖ ≤ ∫ x, ‖inner ℝ (f x) (g x)‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by
      apply integral_mono_ae hinner.norm hprod
      filter_upwards with x
      simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (f x) (g x)
    _ ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal :=
      kineticL2_normProductIntegral hf hg

set_option linter.style.longLine false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 400000 in
-- The product-space MemLp construction and cube Nečas estimate exceed the default 200000 heartbeats.
/-- Lift the cube Nečas estimate to the kinetic product, the kinetic lift of the Nečas bound on a
cube. -/
theorem bc_kinetic_l2 {d : ℕ} (hd : 0 < d) (θ : GKEK.Pos d → ℝ) (hθsmooth : ContDiff ℝ ∞ θ) (hθcompact : HasCompactSupport θ) (hθsupport : tsupport θ ⊆ Metric.ball 0 1) (hθunit : ∫ x, θ x ∂volume = 1) (ζstar : GKEK.Pos d → ℝ) (hζsmooth : ContDiff ℝ ∞ ζstar) (hζsupport : tsupport ζstar ⊆ {p : GKEK.Pos d | ∀ i : Fin d, |p i| < 1 / 2}) (hζunit : ∫ p, ζstar p ∂volume = 1) : let ψ := GKEK.Internal.Wells.bogovskiiUnitProfile θ; let A := GKEK.Internal.Wells.bogovskiiA ψ; let C₂ := GKEK.Internal.Wells.bogovskiiC2 ψ; ∀ (γ ε ℓq ℓp : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hεle : ε ≤ 1) (hℓq : 0 < ℓq) (hℓp : 0 < ℓp) (x₀ : GKEK.Phase d), ∀ (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U) (hUgrad : GKEK.EssentiallyBoundedVectorOn volume {q | ∀ i : Fin d, |q i - x₀.q i| < ℓq} (gradient U)) (u : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d) (hu : MemLp u 2 (volume.restrict (GKEK.Internal.Wells.phaseProductCube x₀ ℓq ℓp))) (hG : MemLp G 2 (volume.restrict (GKEK.Internal.Wells.phaseProductCube x₀ ℓq ℓp))) (hSob : GKEK.HasWeakMomentumGradientOn (GKEK.Internal.Wells.phaseProductCube x₀ ℓq ℓp) u G) (r : GKEK.Phase d → ℝ) (hr : MemLp r 2 (volume.restrict (GKEK.Internal.Wells.phaseProductCube x₀ ℓq ℓp))) (hEq : GKEK.WeakNegativeGeneratorEquationOn .forward (GKEK.Internal.Wells.phaseProductCube x₀ ℓq ℓp) U γ ε u r), let Qq : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - x₀.q i| < ℓq}; let Qp : Set (GKEK.Pos d) := {p | ∀ i : Fin d, |p i - x₀.p i| < ℓp}; let ζ : GKEK.Pos d → ℝ := fun p => (1 / (2 * ℓp)) ^ d * ζstar ((1 / (2 * ℓp)) • (p - x₀.p)); let a : GKEK.Pos d → ℝ := fun q => ∫ p in Qp, u (GKEK.Phase.mk q p) * ζ p ∂volume; let z : GKEK.Phase d → ℝ := fun x => u x - a x.q; let ζj : Fin d → GKEK.Pos d → ℝ := fun j p => -fderiv ℝ ζ p (EuclideanSpace.single j 1); let M : Fin d → Fin d → GKEK.Pos d → ℝ := fun i j q => ∫ p in Qp, p i * ζj j p * z (GKEK.Phase.mk q p) ∂volume; let N : Fin d → GKEK.Pos d → ℝ := fun j q => ∫ p in Qp, inner ℝ ((ζj j p • (gradient U q + γ • p)) + ((γ * ε) • gradient (ζj j) p)) (G (GKEK.Phase.mk q p)) ∂volume; let S : Fin d → GKEK.Pos d → ℝ := fun j q => ∫ p in Qp, r (GKEK.Phase.mk q p) * ζj j p ∂volume; ∃ c₀ : ℝ, c₀ = (volume Qq).toReal⁻¹ * ∫ q in Qq, a q ∂volume ∧ (eLpNorm (fun x => u x - c₀) 2 (volume.restrict (GKEK.Internal.Wells.phaseProductCube x₀ ℓq ℓp))).toReal ≤ (eLpNorm z 2 (volume.restrict (GKEK.Internal.Wells.phaseProductCube x₀ ℓq ℓp))).toReal + (2 * ℓp) ^ ((d : ℝ) / 2) * Real.sqrt (C₂ ^ 2 + (A * (2 * ℓq)) ^ 2) * ((eLpNorm (fun q => Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (M i j q)^2)) 2 (volume.restrict Qq)).toReal + (eLpNorm (fun q => Real.sqrt (∑ j : Fin d, (N j q)^2)) 2 (volume.restrict Qq)).toReal + (eLpNorm (fun q => Real.sqrt (∑ j : Fin d, (S j q)^2)) 2 (volume.restrict Qq)).toReal) := by
  classical
  intro ψ A C₂ γ ε ℓq ℓp hγ hε hεle hℓq hℓp x₀ U hU_lip hUgrad
    u G hu hG hSob r hr hEq Qq Qp ζ a z ζj M N S
  let D : Set (GKEK.Phase d) := phaseProductCube x₀ ℓq ℓp
  let μq : Measure (GKEK.Pos d) := volume.restrict Qq
  let μp : Measure (GKEK.Pos d) := volume.restrict Qp
  let μprod : Measure (GKEK.Pos d × GKEK.Pos d) := μq.prod μp
  let μD : Measure (GKEK.Phase d) := volume.restrict D
  have hQqCube : Qq = {q | ∀ i : Fin d, |q i - x₀.q i| < (2 * ℓq) / 2} := by
    ext q
    simp [Qq]
  have hQpCube : Qp = {p | ∀ i : Fin d, |p i - x₀.p i| < (2 * ℓp) / 2} := by
    ext p
    simp [Qp]
  have hqData := bc_moment_cube_data x₀.q (2 * ℓq) (by positivity)
  have hpData := bc_moment_cube_data x₀.p (2 * ℓp) (by positivity)
  have hQqOpen : IsOpen Qq := by simpa [hQqCube] using hqData.1
  have hQpOpen : IsOpen Qp := by simpa [hQpCube] using hpData.1
  have hQqMeas : MeasurableSet Qq := hQqOpen.measurableSet
  have hQpMeas : MeasurableSet Qp := hQpOpen.measurableSet
  letI instWellsBcEqKineticL2QFinite : IsFiniteMeasure μq := by
    simpa [μq, hQqCube] using hqData.2.2.1
  letI instWellsBcEqKineticL2PFinite : IsFiniteMeasure μp := by
    simpa [μp, hQpCube] using hpData.2.2.1
  letI instWellsBcEqKineticL2PhaseFinite : IsFiniteMeasure μD := by
    dsimp [μD, D]
    exact kineticL2_phaseProductCubeFinite x₀ ℓq ℓp
  have hPairMP := kineticL2_phasePairMeasurePreserving x₀ ℓq ℓp
  have hCoordMP := kineticL2_phaseToPairMeasurePreserving x₀ ℓq ℓp
  have hD_eq : D = phaseProductCube x₀ ℓq ℓp := rfl
  have hζsmoothScaled : ContDiff ℝ ∞ ζ := by
    dsimp [ζ]
    fun_prop
  have hα : 0 < (1 / (2 * ℓp) : ℝ) := by positivity
  have hζsupportScaled : tsupport ζ ⊆ Qp := by
    have hpre : Function.support ζ ⊆
        (fun p : GKEK.Pos d => (1 / (2 * ℓp)) • (p - x₀.p)) ⁻¹' tsupport ζstar := by
      intro p hp
      have hstar : ζstar ((1 / (2 * ℓp)) • (p - x₀.p)) ≠ 0 := by
        change (1 / (2 * ℓp)) ^ d *
          ζstar ((1 / (2 * ℓp)) • (p - x₀.p)) ≠ 0 at hp
        exact (mul_ne_zero_iff.mp hp).2
      exact subset_tsupport ζstar hstar
    have hclosed : IsClosed
        ((fun p : GKEK.Pos d => (1 / (2 * ℓp)) • (p - x₀.p)) ⁻¹' tsupport ζstar) :=
      (isClosed_tsupport ζstar).preimage (by fun_prop)
    have hts : tsupport ζ ⊆
        (fun p : GKEK.Pos d => (1 / (2 * ℓp)) • (p - x₀.p)) ⁻¹' tsupport ζstar := by
      change closure (Function.support ζ) ⊆ _
      exact closure_minimal hpre hclosed
    intro p hp
    have hpstar := hζsupport (hts hp)
    intro i
    have hcoord : ((1 / (2 * ℓp)) • (p - x₀.p)) i =
        (1 / (2 * ℓp)) * (p i - x₀.p i) := by simp
    have hi := hpstar i
    rw [hcoord, abs_mul, abs_of_pos hα] at hi
    have hpos : 0 < 2 * ℓp := by positivity
    have hmul := mul_lt_mul_of_pos_left hi hpos
    have hfactor : (2 * ℓp) * (1 / (2 * ℓp)) = 1 := by field_simp
    calc
      |p i - x₀.p i| = (2 * ℓp) * ((1 / (2 * ℓp)) * |p i - x₀.p i|) := by
        rw [← mul_assoc, hfactor, one_mul]
      _ < (2 * ℓp) * (1 / 2) := hmul
      _ = ℓp := by ring
  have hζcompact : HasCompactSupport ζ := by
    change IsCompact (tsupport ζ)
    have hcompact : IsCompact (closure Qp) := by
      simpa [Qp, hQpCube] using hpData.2.1
    exact hcompact.of_isClosed_subset (isClosed_tsupport ζ)
      (hζsupportScaled.trans subset_closure)
  have hζunitScaled : ∫ p, ζ p ∂volume = 1 := by
    have hscale := kineticL2_integral_affine x₀.p hα ζstar
    calc
      ∫ p, ζ p ∂volume = (1 / (2 * ℓp)) ^ d *
          ∫ p, ζstar ((1 / (2 * ℓp)) • (p - x₀.p)) ∂volume := by
            rw [integral_const_mul]
      _ = (1 / (2 * ℓp)) ^ d *
          ((1 / (2 * ℓp)) ^ d)⁻¹ * ∫ p, ζstar p ∂volume := by
            rw [hscale]
            ring
      _ = 1 := by
        rw [hζunit]
        rw [mul_one, mul_inv_cancel₀ (pow_ne_zero d (ne_of_gt hα))]
  have hζMemVolume : MemLp ζ 2 volume :=
    hζsmoothScaled.continuous.memLp_of_hasCompactSupport hζcompact
  have hζMem : MemLp ζ 2 μp := hζMemVolume.mono_measure Measure.restrict_le_self
  have hUgradQ : MemLp (gradient U) (⊤ : ℝ≥0∞) μq := by
    simpa [GKEK.EssentiallyBoundedVectorOn, μq] using hUgrad
  let up : GKEK.Pos d × GKEK.Pos d → ℝ := fun y => u (GKEK.Phase.mk y.1 y.2)
  have hup : MemLp up 2 μprod := by
    change MemLp (u ∘ (fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2)) 2 μprod
    exact hu.comp_measurePreserving hPairMP
  have hA0 : MemLp (fun q => ∫ p, up (q, p) * ζ p ∂μp) 2 μq :=
    kineticL2_weightedAverageMemLp hup hζMem
  have hA : MemLp a 2 μq := by
    have hfun : (fun q => ∫ p, up (q, p) * ζ p ∂μp) = a := by
      funext q
      simp [a, up, μp]
    simpa only [hfun] using hA0
  have haProd : MemLp (fun y : GKEK.Pos d × GKEK.Pos d => a y.1) 2 μprod :=
    hA.comp_fst μp
  have haPhase : MemLp (fun x : GKEK.Phase d => a x.q) 2 μD := by
    have h := haProd.comp_measurePreserving hCoordMP
    simpa [μD, D, μprod, μq, μp, Function.comp_def,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using h
  have hzPhase : MemLp z 2 μD := by
    dsimp [z, μD, D]
    exact hu.sub haPhase
  have hzPair : MemLp (fun y : GKEK.Pos d × GKEK.Pos d =>
      u (GKEK.Phase.mk y.1 y.2) - a y.1) 2 μprod := by
    change MemLp (up - fun y : GKEK.Pos d × GKEK.Pos d => a y.1) 2 μprod
    exact hup.sub haProd
  have hrOne : MemLp r 1 μD := hr.mono_exponent (by norm_num)
  have hζjSmooth (j : Fin d) : ContDiff ℝ ∞ (ζj j) := by
    dsimp [ζj]
    have hfd : ContDiff ℝ ∞ (fderiv ℝ ζ) :=
      (contDiff_infty_iff_fderiv.mp hζsmoothScaled).2
    exact (hfd.clm_apply contDiff_const).neg
  have hζjSupport (j : Fin d) : tsupport (ζj j) ⊆ Qp := by
    simpa [ζj] using
      (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single j (1 : ℝ))).trans
        hζsupportScaled
  have hQpClosureCompact : IsCompact (closure Qp) := by
    simpa [Qp, hQpCube] using hpData.2.1
  have hζjCompact (j : Fin d) : HasCompactSupport (ζj j) := by
    change IsCompact (tsupport (ζj j))
    exact hQpClosureCompact.of_isClosed_subset (isClosed_tsupport _)
      ((hζjSupport j).trans subset_closure)
  have hζjTop (j : Fin d) : MemLp (ζj j) (⊤ : ℝ≥0∞) μp := by
    have h : MemLp (ζj j) (⊤ : ℝ≥0∞) volume :=
      (hζjSmooth j).continuous.memLp_of_hasCompactSupport (hζjCompact j)
    exact h.mono_measure Measure.restrict_le_self
  have hGradζjTop (j : Fin d) :
      MemLp (gradient (ζj j)) (⊤ : ℝ≥0∞) μp := by
    have h := kineticL2_gradientMemLpTop (ζj j) (hζjSmooth j) (hζjCompact j)
    exact h.mono_measure Measure.restrict_le_self
  have hPnonneg : 0 ≤ sSup (Set.image (fun p : GKEK.Pos d => ‖p‖) Qp) := by
    simpa [Qp, hQpCube] using hpData.2.2.2.1
  have hPbound : ∀ p ∈ Qp,
      ‖p‖ ≤ sSup (Set.image (fun p : GKEK.Pos d => ‖p‖) Qp) := by
    simpa [Qp, hQpCube] using hpData.2.2.2.2
  have hpidTop : MemLp (fun p : GKEK.Pos d => p) (⊤ : ℝ≥0∞) μp := by
    have hconst : MemLp (fun _ : GKEK.Pos d =>
        sSup (Set.image (fun p : GKEK.Pos d => ‖p‖) Qp)) (⊤ : ℝ≥0∞) μp :=
      memLp_const _
    apply hconst.of_le (continuous_id.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem hQpMeas] with p hp
    have hp' := hPbound p hp
    simpa [Real.norm_eq_abs, abs_of_nonneg hPnonneg] using hp'
  have hGradUProd : MemLp (fun y : GKEK.Pos d × GKEK.Pos d => gradient U y.1)
      (⊤ : ℝ≥0∞) μprod := hUgradQ.comp_fst μp
  have hPProd : MemLp (fun y : GKEK.Pos d × GKEK.Pos d => y.2)
      (⊤ : ℝ≥0∞) μprod := hpidTop.comp_snd μq
  have hGPair : MemLp (fun y : GKEK.Pos d × GKEK.Pos d =>
      G (GKEK.Phase.mk y.1 y.2)) 2 μprod := by
    change MemLp (G ∘ (fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2)) 2 μprod
    exact hG.comp_measurePreserving hPairMP
  have hrPair : MemLp (fun y : GKEK.Pos d × GKEK.Pos d =>
      r (GKEK.Phase.mk y.1 y.2)) 2 μprod := by
    change MemLp (r ∘ (fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2)) 2 μprod
    exact hr.comp_measurePreserving hPairMP
  have hOneP : MemLp (fun _ : GKEK.Pos d => (1 : ℝ)) 2 μp := memLp_const 1
  have hMcoord (i j : Fin d) : MemLp (M i j) 2 μq := by
    have hpiTop : MemLp (fun p : GKEK.Pos d => p i) (⊤ : ℝ≥0∞) μp := by
      change MemLp (fun p => EuclideanSpace.proj (𝕜 := ℝ) i p) (⊤ : ℝ≥0∞) μp
      exact hpidTop.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
    have hψTop : MemLp (fun p : GKEK.Pos d => p i * ζj j p)
        (⊤ : ℝ≥0∞) μp := by
      have h := hpiTop.mul (hζjTop j) (r := (⊤ : ℝ≥0∞))
      have heq : (fun p : GKEK.Pos d => p i) * (ζj j) =
          fun p => p i * ζj j p := by
        funext p
        rfl
      simpa only [heq] using h
    have hψTwo : MemLp (fun p : GKEK.Pos d => p i * ζj j p) 2 μp :=
      hψTop.mono_exponent (by norm_num)
    have hM0 := kineticL2_weightedAverageMemLp hzPair hψTwo
    have hfun : (fun q => ∫ p,
        (u (GKEK.Phase.mk q p) - a q) * (p i * ζj j p) ∂μp) = M i j := by
      funext q
      change ∫ p, (u (GKEK.Phase.mk q p) - a q) * (p i * ζj j p) ∂μp =
        ∫ p, (p i * ζj j p) * (u (GKEK.Phase.mk q p) - a q) ∂μp
      apply integral_congr_ae
      filter_upwards with p
      ring
    simpa only [hfun] using hM0
  have hNcoord (j : Fin d) : MemLp (N j) 2 μq := by
    let B : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d := fun y =>
      ζj j y.2 • (gradient U y.1 + γ • y.2) +
        (γ * ε) • gradient (ζj j) y.2
    have hζjProd : MemLp (fun y : GKEK.Pos d × GKEK.Pos d => ζj j y.2)
        (⊤ : ℝ≥0∞) μprod := (hζjTop j).comp_snd μq
    have hGradζjProd : MemLp (fun y : GKEK.Pos d × GKEK.Pos d =>
        gradient (ζj j) y.2) (⊤ : ℝ≥0∞) μprod := (hGradζjTop j).comp_snd μq
    have hV : MemLp (fun y : GKEK.Pos d × GKEK.Pos d =>
        gradient U y.1 + γ • y.2) (⊤ : ℝ≥0∞) μprod :=
      hGradUProd.add (hPProd.const_smul γ)
    have hB : MemLp B (⊤ : ℝ≥0∞) μprod := by
      dsimp [B]
      exact (hζjProd.smul hV).add (hGradζjProd.const_smul (γ * ε))
    have hF : MemLp (fun y : GKEK.Pos d × GKEK.Pos d =>
        inner ℝ (B y) (G (GKEK.Phase.mk y.1 y.2)) ) 2 μprod :=
      kineticL2_innerMemLp hB hGPair
    have hN0 : MemLp (fun q => ∫ p,
        inner ℝ (B (q, p)) (G (GKEK.Phase.mk q p)) * (1 : ℝ) ∂μp) 2 μq :=
      kineticL2_weightedAverageMemLp hF hOneP
    have hfun : (fun q => ∫ p,
        inner ℝ (B (q, p)) (G (GKEK.Phase.mk q p)) * (1 : ℝ) ∂μp) = N j := by
      funext q
      simp [N, B, μp]
    simpa only [hfun] using hN0
  have hScoord (j : Fin d) : MemLp (S j) 2 μq := by
    have hF : MemLp (fun y : GKEK.Pos d × GKEK.Pos d =>
        r (GKEK.Phase.mk y.1 y.2) * ζj j y.2) 2 μprod := by
      have h := hrPair.mul ((hζjTop j).comp_snd μq) (r := (2 : ℝ≥0∞))
      have heq : (fun y : GKEK.Pos d × GKEK.Pos d => r (GKEK.Phase.mk y.1 y.2)) *
          (fun y : GKEK.Pos d × GKEK.Pos d => ζj j y.2) =
          fun y => r (GKEK.Phase.mk y.1 y.2) * ζj j y.2 := by
        funext y
        rfl
      simpa only [heq] using h
    have hS0 : MemLp (fun q => ∫ p,
        (r (GKEK.Phase.mk q p) * ζj j p) * (1 : ℝ) ∂μp) 2 μq :=
      kineticL2_weightedAverageMemLp hF hOneP
    have hfun : (fun q => ∫ p,
        (r (GKEK.Phase.mk q p) * ζj j p) * (1 : ℝ) ∂μp) = S j := by
      funext q
      simp [S, μp]
    simpa only [hfun] using hS0
  have hLocal := local_moment_identity U hU_lip γ ε hγ hε hεle x₀ ℓq ℓp
    hℓq hℓp hUgrad u G hu ⟨hG, hSob⟩ r hrOne hEq ζ hζsmoothScaled
    hζsupportScaled hζunitScaled
  let Mvec : GKEK.Pos d → EuclideanSpace ℝ (Fin d × Fin d) := fun q =>
    WithLp.toLp 2 (fun ji : Fin d × Fin d => M ji.1 ji.2 q)
  let Nvec : GKEK.Pos d → GKEK.Pos d := fun q =>
    WithLp.toLp 2 (fun j : Fin d => N j q)
  let Svec : GKEK.Pos d → GKEK.Pos d := fun q =>
    WithLp.toLp 2 (fun j : Fin d => S j q)
  have hMvec : MemLp Mvec 2 μq := by
    rw [memLp_piLp_iff]
    intro ji
    simpa [Mvec] using hMcoord ji.1 ji.2
  have hNvec : MemLp Nvec 2 μq := by
    rw [memLp_piLp_iff]
    intro j
    simpa [Nvec] using hNcoord j
  have hSvec : MemLp Svec 2 μq := by
    rw [memLp_piLp_iff]
    intro j
    simpa [Svec] using hScoord j
  have hMvecNorm (q : GKEK.Pos d) :
      ‖Mvec q‖ = Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (M i j q) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [Mvec, Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type]
  have hNvecNorm (q : GKEK.Pos d) :
      ‖Nvec q‖ = Real.sqrt (∑ j : Fin d, (N j q) ^ 2) := by
    simp [EuclideanSpace.norm_eq, Nvec, Real.norm_eq_abs, sq_abs]
  have hSvecNorm (q : GKEK.Pos d) :
      ‖Svec q‖ = Real.sqrt (∑ j : Fin d, (S j q) ^ 2) := by
    simp [EuclideanSpace.norm_eq, Svec, Real.norm_eq_abs, sq_abs]
  have hMnorm : eLpNorm (fun q => ‖Mvec q‖) 2 μq =
      eLpNorm (fun q => Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (M i j q) ^ 2)) 2 μq := by
    apply eLpNorm_congr_ae
    exact ae_of_all μq hMvecNorm
  have hNnorm : eLpNorm (fun q => ‖Nvec q‖) 2 μq =
      eLpNorm (fun q => Real.sqrt (∑ j : Fin d, (N j q) ^ 2)) 2 μq := by
    apply eLpNorm_congr_ae
    exact ae_of_all μq hNvecNorm
  have hSnorm : eLpNorm (fun q => ‖Svec q‖) 2 μq =
      eLpNorm (fun q => Real.sqrt (∑ j : Fin d, (S j q) ^ 2)) 2 μq := by
    apply eLpNorm_congr_ae
    exact ae_of_all μq hSvecNorm

  let mVal : ℝ := (eLpNorm (fun q => ‖Mvec q‖) 2 μq).toReal
  let nVal : ℝ := (eLpNorm (fun q => ‖Nvec q‖) 2 μq).toReal
  let sVal : ℝ := (eLpNorm (fun q => ‖Svec q‖) 2 μq).toReal
  let coeffSum : ℝ := mVal + nVal + sVal
  have hmVal_nonneg : 0 ≤ mVal := by positivity
  have hnVal_nonneg : 0 ≤ nVal := by positivity
  have hsVal_nonneg : 0 ≤ sVal := by positivity
  have hcoeff_nonneg : 0 ≤ coeffSum := by dsimp [coeffSum]; positivity

  have hPairEstimate (W : GKEK.Pos d → GKEK.Pos d)
      (DW : Fin d → Fin d → GKEK.Pos d → ℝ)
      (hClosure : HasH01Closure Qq W DW) :
      |∫ q in Qq, a q * (∑ i : Fin d, DW i i q) ∂volume| ≤
        mVal * (eLpNorm (fun q => Real.sqrt
          (∑ i : Fin d, ∑ j : Fin d, (DW i j q) ^ 2)) 2 μq).toReal +
        (nVal + sVal) * (eLpNorm (fun q => ‖W q‖) 2 μq).toReal := by
    classical
    rcases hClosure with ⟨χ, hχprops, hχW, hχDW⟩
    let DWvec : GKEK.Pos d → EuclideanSpace ℝ (Fin d × Fin d) := fun q =>
      WithLp.toLp 2 (fun ji : Fin d × Fin d => DW ji.2 ji.1 q)
    have hWcoord (i : Fin d) : MemLp (fun q => W q i) 2 μq := by
      have hmem := kineticL2_memLp_limit (fun n q => χ n i q)
        (fun n => ((hχprops n i).1.continuous.memLp_of_hasCompactSupport
          (hχprops n i).2.1).mono_measure Measure.restrict_le_self) (hχW i)
      simpa using hmem
    have hDWcoord (i j : Fin d) : MemLp (DW i j) 2 μq := by
      have hmem := kineticL2_memLp_limit
        (fun n q => fderiv ℝ (χ n i) q (EuclideanSpace.single j 1))
        (fun n => (((((contDiff_succ_iff_fderiv_apply (f := χ n i) (n := ∞)).mp
          (hχprops n i).1).2.2 _).continuous.memLp_of_hasCompactSupport
            ((hχprops n i).2.1.fderiv_apply ℝ (EuclideanSpace.single j 1))).mono_measure
              Measure.restrict_le_self)) (hχDW i j)
      exact hmem
    have hWmem : MemLp W 2 μq := by
      rw [memLp_piLp_iff]
      intro i
      exact hWcoord i
    have hDWvecMem : MemLp DWvec 2 μq := by
      rw [memLp_piLp_iff]
      intro ji
      simpa [DWvec] using hDWcoord ji.2 ji.1
    have hDWvecNorm (q : GKEK.Pos d) :
        ‖DWvec q‖ = Real.sqrt
          (∑ i : Fin d, ∑ j : Fin d, (DW i j q) ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      simp only [DWvec, Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
    have hDWnorm : eLpNorm (fun q => ‖DWvec q‖) 2 μq =
        eLpNorm (fun q => Real.sqrt
          (∑ i : Fin d, ∑ j : Fin d, (DW i j q) ^ 2)) 2 μq := by
      apply eLpNorm_congr_ae
      exact ae_of_all μq hDWvecNorm
    let dχ : ℕ → Fin d → Fin d → GKEK.Pos d → ℝ := fun n i j q =>
      fderiv ℝ (χ n i) q (EuclideanSpace.single j 1)
    have hdχmem (n : ℕ) (i j : Fin d) : MemLp (dχ n i j) 2 μq := by
      dsimp [dχ]
      exact (((((contDiff_succ_iff_fderiv_apply (f := χ n i) (n := ∞)).mp
        (hχprops n i).1).2.2 _).continuous.memLp_of_hasCompactSupport
          ((hχprops n i).2.1.fderiv_apply ℝ (EuclideanSpace.single j 1))).mono_measure
            Measure.restrict_le_self)
    have hdχconv (i j : Fin d) :
        Tendsto (fun n => eLpNorm (dχ n i j - DW i j) 2 μq) atTop (𝓝 0) := by
      change Tendsto (fun n => eLpNorm (fun q => dχ n i j q - DW i j q)
        2 μq) atTop (𝓝 0)
      simpa [dχ, μq] using hχDW i j
    have hχmem (n : ℕ) (i : Fin d) : MemLp (χ n i) 2 μq :=
      ((hχprops n i).1.continuous.memLp_of_hasCompactSupport
        (hχprops n i).2.1).mono_measure Measure.restrict_le_self
    have hχconv (i : Fin d) :
        Tendsto (fun n => eLpNorm (fun q => χ n i q - W q i) 2 μq) atTop (𝓝 0) := by
      simpa [μq] using hχW i
    have hLocalTest (n : ℕ) (j : Fin d) :
        -(∫ q, a q * dχ n j j q ∂μq) =
          (∑ i : Fin d, ∫ q, M i j q * dχ n j i q ∂μq) +
            ∫ q, N j q * χ n j q ∂μq - ∫ q, S j q * χ n j q ∂μq := by
      have h := hLocal j (χ n j) (hχprops n j).1 (hχprops n j).2.1
        (hχprops n j).2.2
      simpa [a, z, ζj, M, N, S, dχ, μq] using h
    have hLeftConv (j : Fin d) :
        Tendsto (fun n => -(∫ q, a q * dχ n j j q ∂μq)) atTop
          (𝓝 (-(∫ q, a q * DW j j q ∂μq))) := by
      have hconv := kineticL2_pairing_tendsto
        (fun n q => dχ n j j q) (DW j j) a (hdχmem · j j) (hDWcoord j j) hA
        (hdχconv j j)
      have hcomm (n : ℕ) :
          (∫ q, a q * dχ n j j q ∂μq) =
            ∫ q, dχ n j j q * a q ∂μq := by
        apply integral_congr_ae
        filter_upwards with q
        ring
      have hcommLim :
          (∫ q, a q * DW j j q ∂μq) = ∫ q, DW j j q * a q ∂μq := by
        apply integral_congr_ae
        filter_upwards with q
        ring
      have hconv' := hconv.neg
      convert hconv' using 1 <;> simp only [hcomm, hcommLim]
    have hMConv (i j : Fin d) :
        Tendsto (fun n => ∫ q, M i j q * dχ n j i q ∂μq) atTop
          (𝓝 (∫ q, M i j q * DW j i q ∂μq)) := by
      have hconv := kineticL2_pairing_tendsto
        (fun n q => dχ n j i q) (DW j i) (M i j) (hdχmem · j i)
        (hDWcoord j i) (hMcoord i j) (hdχconv j i)
      have hcomm (n : ℕ) :
          (∫ q, M i j q * dχ n j i q ∂μq) =
            ∫ q, dχ n j i q * M i j q ∂μq := by
        apply integral_congr_ae
        filter_upwards with q
        ring
      have hcommLim :
          (∫ q, M i j q * DW j i q ∂μq) = ∫ q, DW j i q * M i j q ∂μq := by
        apply integral_congr_ae
        filter_upwards with q
        ring
      convert hconv using 1 <;> simp only [hcomm, hcommLim]
    have hNConv (j : Fin d) :
        Tendsto (fun n => ∫ q, N j q * χ n j q ∂μq) atTop
          (𝓝 (∫ q, N j q * W q j ∂μq)) := by
      have hconv := kineticL2_pairing_tendsto
        (fun n q => χ n j q) (fun q => W q j) (N j) (hχmem · j)
        (hWcoord j) (hNcoord j) (hχconv j)
      have hcomm (n : ℕ) :
          (∫ q, N j q * χ n j q ∂μq) = ∫ q, χ n j q * N j q ∂μq := by
        apply integral_congr_ae
        filter_upwards with q
        ring
      have hcommLim :
          (∫ q, N j q * W q j ∂μq) = ∫ q, W q j * N j q ∂μq := by
        apply integral_congr_ae
        filter_upwards with q
        ring
      convert hconv using 1 <;> simp only [hcomm, hcommLim]
    have hSConv (j : Fin d) :
        Tendsto (fun n => ∫ q, S j q * χ n j q ∂μq) atTop
          (𝓝 (∫ q, S j q * W q j ∂μq)) := by
      have hconv := kineticL2_pairing_tendsto
        (fun n q => χ n j q) (fun q => W q j) (S j) (hχmem · j)
        (hWcoord j) (hScoord j) (hχconv j)
      have hcomm (n : ℕ) :
          (∫ q, S j q * χ n j q ∂μq) = ∫ q, χ n j q * S j q ∂μq := by
        apply integral_congr_ae
        filter_upwards with q
        ring
      have hcommLim :
          (∫ q, S j q * W q j ∂μq) = ∫ q, W q j * S j q ∂μq := by
        apply integral_congr_ae
        filter_upwards with q
        ring
      convert hconv using 1 <;> simp only [hcomm, hcommLim]
    have hRightConv (j : Fin d) :
        Tendsto (fun n =>
          (∑ i : Fin d, ∫ q, M i j q * dχ n j i q ∂μq) +
            ∫ q, N j q * χ n j q ∂μq - ∫ q, S j q * χ n j q ∂μq) atTop
          (𝓝 ((∑ i : Fin d, ∫ q, M i j q * DW j i q ∂μq) +
            ∫ q, N j q * W q j ∂μq - ∫ q, S j q * W q j ∂μq)) := by
      have hsum := kineticL2_tendsto_finset_sum Finset.univ
        (fun i n => ∫ q, M i j q * dχ n j i q ∂μq)
        (fun i => ∫ q, M i j q * DW j i q ∂μq) (by
          intro i hi
          exact hMConv i j)
      exact (hsum.add (hNConv j)).sub (hSConv j)
    have hEqConv (j : Fin d) : Tendsto (fun n =>
        (∑ i : Fin d, ∫ q, M i j q * dχ n j i q ∂μq) +
          ∫ q, N j q * χ n j q ∂μq - ∫ q, S j q * χ n j q ∂μq) atTop
        (𝓝 (-(∫ q, a q * DW j j q ∂μq))) := by
      have hEqSeq : (fun n =>
          (∑ i : Fin d, ∫ q, M i j q * dχ n j i q ∂μq) +
            ∫ q, N j q * χ n j q ∂μq - ∫ q, S j q * χ n j q ∂μq) =
          fun n => -(∫ q, a q * dχ n j j q ∂μq) := by
        funext n
        exact (hLocalTest n j).symm
      rw [hEqSeq]
      exact hLeftConv j
    have hComponent (j : Fin d) :
        -(∫ q, a q * DW j j q ∂μq) =
          (∑ i : Fin d, ∫ q, M i j q * DW j i q ∂μq) +
            ∫ q, N j q * W q j ∂μq - ∫ q, S j q * W q j ∂μq :=
      tendsto_nhds_unique (hEqConv j) (hRightConv j)
    have hTraceIntegrable (j : Fin d) :
        Integrable (fun q => a q * DW j j q) μq :=
      memLp_one_iff_integrable.mp ((hA.mul (hDWcoord j j)))
    have hMIntegrable (i j : Fin d) :
        Integrable (fun q => M i j q * DW j i q) μq :=
      memLp_one_iff_integrable.mp ((hMcoord i j).mul (hDWcoord j i))
    have hNIntegrable (j : Fin d) :
        Integrable (fun q => N j q * W q j) μq :=
      memLp_one_iff_integrable.mp ((hNcoord j).mul (hWcoord j))
    have hSIntegrable (j : Fin d) :
        Integrable (fun q => S j q * W q j) μq :=
      memLp_one_iff_integrable.mp ((hScoord j).mul (hWcoord j))
    have hMVecPairInt : Integrable (fun q => inner ℝ (Mvec q) (DWvec q)) μq :=
      memLp_one_iff_integrable.mp (kineticL2_innerMemLp hMvec hDWvecMem)
    have hNVecPairInt : Integrable (fun q => inner ℝ (Nvec q) (W q)) μq :=
      memLp_one_iff_integrable.mp (kineticL2_innerMemLp hNvec hWmem)
    have hSVecPairInt : Integrable (fun q => inner ℝ (Svec q) (W q)) μq :=
      memLp_one_iff_integrable.mp (kineticL2_innerMemLp hSvec hWmem)
    have hIdentity :
        -(∫ q, a q * (∑ i : Fin d, DW i i q) ∂μq) =
          (∫ q, inner ℝ (Mvec q) (DWvec q) ∂μq) +
            ∫ q, inner ℝ (Nvec q) (W q) ∂μq -
              ∫ q, inner ℝ (Svec q) (W q) ∂μq := by
      have hTraceSum := kineticL2_integral_finset_sum Finset.univ
        (fun i q => a q * DW i i q) (by
          intro i hi
          exact hTraceIntegrable i)
      have hMSum := kineticL2_integral_finset_sum Finset.univ
        (fun (ji : Fin d × Fin d) q => M ji.1 ji.2 q * DW ji.2 ji.1 q) (by
          intro ji hji
          exact hMIntegrable ji.1 ji.2)
      have hNSum := kineticL2_integral_finset_sum Finset.univ
        (fun j q => N j q * W q j) (by
          intro j hj
          exact hNIntegrable j)
      have hSSum := kineticL2_integral_finset_sum Finset.univ
        (fun j q => S j q * W q j) (by
          intro j hj
          exact hSIntegrable j)
      have hMInner :
          (∫ q, inner ℝ (Mvec q) (DWvec q) ∂μq) =
            ∑ ji : Fin d × Fin d, ∫ q, M ji.1 ji.2 q * DW ji.2 ji.1 q ∂μq := by
        rw [← hMSum]
        apply integral_congr_ae
        filter_upwards with q
        simp only [Mvec, DWvec, PiLp.inner_apply, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        rw [Real.inner_apply]
      have hNInner :
          (∫ q, inner ℝ (Nvec q) (W q) ∂μq) =
            ∑ j : Fin d, ∫ q, N j q * W q j ∂μq := by
        rw [← hNSum]
        congr 1
        funext q
        simp only [Nvec, PiLp.inner_apply]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Real.inner_apply]
      have hSInner :
          (∫ q, inner ℝ (Svec q) (W q) ∂μq) =
            ∑ j : Fin d, ∫ q, S j q * W q j ∂μq := by
        rw [← hSSum]
        congr 1
        funext q
        simp only [Svec, PiLp.inner_apply]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Real.inner_apply]
      have hTraceProd :
          (∫ q, a q * (∑ i : Fin d, DW i i q) ∂μq) =
            ∑ i : Fin d, ∫ q, a q * DW i i q ∂μq := by
        calc
          _ = ∫ q, ∑ i : Fin d, a q * DW i i q ∂μq := by
            apply integral_congr_ae
            filter_upwards with q
            rw [Finset.mul_sum]
          _ = _ := hTraceSum
      rw [hTraceProd, hMInner, hNInner, hSInner]
      have hsum :
          (∑ j : Fin d, -(∫ q, a q * DW j j q ∂μq)) =
            ∑ j : Fin d,
              ((∑ i : Fin d, ∫ q, M i j q * DW j i q ∂μq) +
                ∫ q, N j q * W q j ∂μq - ∫ q, S j q * W q j ∂μq) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hComponent j
      have hswap : (∑ ji : Fin d × Fin d,
          ∫ q, M ji.1 ji.2 q * DW ji.2 ji.1 q ∂μq) =
          ∑ j : Fin d, ∑ i : Fin d,
            ∫ q, M i j q * DW j i q ∂μq := by
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
      rw [hswap]
      simpa [Finset.sum_add_distrib, Finset.sum_sub_distrib] using hsum
    have hMbound := kineticL2_innerPairingAbsBound hMvec hDWvecMem
    have hNbound := kineticL2_innerPairingAbsBound hNvec hWmem
    have hSbound := kineticL2_innerPairingAbsBound hSvec hWmem
    have hMbound' : ‖∫ q, inner ℝ (Mvec q) (DWvec q) ∂μq‖ ≤
        mVal * (eLpNorm (fun q => ‖DWvec q‖) 2 μq).toReal := by
      simpa only [mVal, ← eLpNorm_norm Mvec hMvec.aestronglyMeasurable,
        ← eLpNorm_norm DWvec hDWvecMem.aestronglyMeasurable] using hMbound
    have hNbound' : ‖∫ q, inner ℝ (Nvec q) (W q) ∂μq‖ ≤
        nVal * (eLpNorm (fun q => ‖W q‖) 2 μq).toReal := by
      simpa only [nVal, ← eLpNorm_norm Nvec hNvec.aestronglyMeasurable,
        ← eLpNorm_norm W hWmem.aestronglyMeasurable] using hNbound
    have hSbound' : ‖∫ q, inner ℝ (Svec q) (W q) ∂μq‖ ≤
        sVal * (eLpNorm (fun q => ‖W q‖) 2 μq).toReal := by
      simpa only [sVal, ← eLpNorm_norm Svec hSvec.aestronglyMeasurable,
        ← eLpNorm_norm W hWmem.aestronglyMeasurable] using hSbound
    let fM : GKEK.Pos d → ℝ := fun q => inner ℝ (Mvec q) (DWvec q)
    let fN : GKEK.Pos d → ℝ := fun q => inner ℝ (Nvec q) (W q)
    let fS : GKEK.Pos d → ℝ := fun q => inner ℝ (Svec q) (W q)
    have hComboInt :
        (∫ q, (fM q + fN q - fS q) ∂μq) =
          (∫ q, inner ℝ (Mvec q) (DWvec q) ∂μq) +
            ∫ q, inner ℝ (Nvec q) (W q) ∂μq -
              ∫ q, inner ℝ (Svec q) (W q) ∂μq := by
      calc
        _ = (∫ q, (fM q + fN q) ∂μq) - ∫ q, fS q ∂μq :=
          integral_sub (hMVecPairInt.add hNVecPairInt) hSVecPairInt
        _ = _ := by
          rw [integral_add hMVecPairInt hNVecPairInt]
    have hEstimate :
        ‖∫ q, (inner ℝ (Mvec q) (DWvec q) +
          inner ℝ (Nvec q) (W q) - inner ℝ (Svec q) (W q)) ∂μq‖ ≤
          mVal * (eLpNorm (fun q => ‖DWvec q‖) 2 μq).toReal +
            (nVal + sVal) * (eLpNorm (fun q => ‖W q‖) 2 μq).toReal := by
      calc
        _ ≤ ‖∫ q, inner ℝ (Mvec q) (DWvec q) ∂μq‖ +
            ‖∫ q, inner ℝ (Nvec q) (W q) ∂μq‖ +
              ‖∫ q, inner ℝ (Svec q) (W q) ∂μq‖ := by
          rw [hComboInt]
          calc
            ‖(∫ q, inner ℝ (Mvec q) (DWvec q) ∂μq) +
              (∫ q, inner ℝ (Nvec q) (W q) ∂μq) -
                (∫ q, inner ℝ (Svec q) (W q) ∂μq)‖ ≤
                ‖(∫ q, inner ℝ (Mvec q) (DWvec q) ∂μq) +
                  (∫ q, inner ℝ (Nvec q) (W q) ∂μq)‖ +
                  ‖∫ q, inner ℝ (Svec q) (W q) ∂μq‖ := norm_sub_le _ _
            _ ≤ _ := by
              have h := norm_add_le
                (∫ q, inner ℝ (Mvec q) (DWvec q) ∂μq)
                (∫ q, inner ℝ (Nvec q) (W q) ∂μq)
              calc
                _ ≤ (‖∫ q, inner ℝ (Mvec q) (DWvec q) ∂μq‖ +
                    ‖∫ q, inner ℝ (Nvec q) (W q) ∂μq‖) +
                      ‖∫ q, inner ℝ (Svec q) (W q) ∂μq‖ :=
                  by linarith [h]
                _ = _ := by ring
        _ ≤ mVal * (eLpNorm (fun q => ‖DWvec q‖) 2 μq).toReal +
            nVal * (eLpNorm (fun q => ‖W q‖) 2 μq).toReal +
              sVal * (eLpNorm (fun q => ‖W q‖) 2 μq).toReal := by
          exact add_le_add (add_le_add hMbound' hNbound') hSbound'
        _ = _ := by ring
    have hAbs : |∫ q, a q * (∑ i : Fin d, DW i i q) ∂μq| =
        ‖∫ q, (inner ℝ (Mvec q) (DWvec q) +
          inner ℝ (Nvec q) (W q) - inner ℝ (Svec q) (W q)) ∂μq‖ := by
      rw [Real.norm_eq_abs]
      have hJ : (∫ q, (inner ℝ (Mvec q) (DWvec q) +
          inner ℝ (Nvec q) (W q) - inner ℝ (Svec q) (W q)) ∂μq) =
          -(∫ q, a q * (∑ i : Fin d, DW i i q) ∂μq) := by
        rw [hComboInt]
        linarith [hIdentity]
      calc
        _ = |-(∫ q, (inner ℝ (Mvec q) (DWvec q) +
            inner ℝ (Nvec q) (W q) - inner ℝ (Svec q) (W q)) ∂μq)| :=
          congrArg abs (by linarith [hJ])
        _ = _ := by rw [abs_neg]
    rw [show (∫ q in Qq, a q * (∑ i : Fin d, DW i i q) ∂volume) =
      ∫ q, a q * (∑ i : Fin d, DW i i q) ∂μq by rfl]
    rw [hAbs]
    rw [← hDWnorm]
    exact hEstimate

  have hFull (W : GKEK.Pos d → GKEK.Pos d)
      (DW : Fin d → Fin d → GKEK.Pos d → ℝ)
      (hClosure : HasH01Closure Qq W DW) :
      coeffSum * Real.sqrt ((eLpNorm (fun q => ‖W q‖) 2 μq).toReal ^ 2 +
        (eLpNorm (fun q => Real.sqrt
          (∑ i : Fin d, ∑ j : Fin d, (DW i j q) ^ 2)) 2 μq).toReal ^ 2) ≥
        |∫ q in Qq, a q * (∑ i : Fin d, DW i i q) ∂volume| := by
    have hWnonneg : 0 ≤ (eLpNorm (fun q => ‖W q‖) 2 μq).toReal := by positivity
    have hDWnonneg : 0 ≤ (eLpNorm (fun q => Real.sqrt
        (∑ i : Fin d, ∑ j : Fin d, (DW i j q) ^ 2)) 2 μq).toReal := by positivity
    have hWle : (eLpNorm (fun q => ‖W q‖) 2 μq).toReal ≤
        Real.sqrt ((eLpNorm (fun q => ‖W q‖) 2 μq).toReal ^ 2 +
          (eLpNorm (fun q => Real.sqrt
            (∑ i : Fin d, ∑ j : Fin d, (DW i j q) ^ 2)) 2 μq).toReal ^ 2) := by
      apply (Real.le_sqrt hWnonneg (by positivity)).2
      nlinarith [sq_nonneg ((eLpNorm (fun q => Real.sqrt
        (∑ i : Fin d, ∑ j : Fin d, (DW i j q) ^ 2)) 2 μq).toReal)]
    have hDWle : (eLpNorm (fun q => Real.sqrt
        (∑ i : Fin d, ∑ j : Fin d, (DW i j q) ^ 2)) 2 μq).toReal ≤
        Real.sqrt ((eLpNorm (fun q => ‖W q‖) 2 μq).toReal ^ 2 +
          (eLpNorm (fun q => Real.sqrt
            (∑ i : Fin d, ∑ j : Fin d, (DW i j q) ^ 2)) 2 μq).toReal ^ 2) := by
      apply (Real.le_sqrt hDWnonneg (by positivity)).2
      nlinarith [sq_nonneg ((eLpNorm (fun q => ‖W q‖) 2 μq).toReal)]
    have hest := hPairEstimate W DW hClosure
    dsimp [coeffSum] at *
    calc
      (mVal + nVal + sVal) * Real.sqrt _ ≥
          mVal * (eLpNorm (fun q => Real.sqrt
            (∑ i : Fin d, ∑ j : Fin d, (DW i j q) ^ 2)) 2 μq).toReal +
            (nVal + sVal) * (eLpNorm (fun q => ‖W q‖) 2 μq).toReal := by
        calc
          (mVal + nVal + sVal) * Real.sqrt _ =
              mVal * Real.sqrt _ + (nVal + sVal) * Real.sqrt _ := by ring
          _ ≥ mVal * (eLpNorm (fun q => Real.sqrt
                (∑ i : Fin d, ∑ j : Fin d, (DW i j q) ^ 2)) 2 μq).toReal +
              (nVal + sVal) * (eLpNorm (fun q => ‖W q‖) 2 μq).toReal :=
            add_le_add
              (mul_le_mul_of_nonneg_left hDWle hmVal_nonneg)
              (mul_le_mul_of_nonneg_left hWle
                (add_nonneg hnVal_nonneg hsVal_nonneg))
      _ ≥ |∫ q in Qq, a q * (∑ i : Fin d, DW i i q) ∂volume| := hest

  have hGrad (W : GKEK.Pos d → GKEK.Pos d)
      (DW : Fin d → Fin d → GKEK.Pos d → ℝ)
      (hClosure : HasH01Closure Qq W DW) :
      (mVal + (2 * ℓq) * (nVal + sVal)) *
        (eLpNorm (fun q => Real.sqrt
          (∑ i : Fin d, ∑ j : Fin d, (DW i j q) ^ 2)) 2 μq).toReal ≥
        |∫ q in Qq, a q * (∑ i : Fin d, DW i i q) ∂volume| := by
    have hP := bc_zero_trace_poincare hd x₀.q (2 * ℓq) (by positivity)
      Qq hQqCube W DW hClosure
    have hEstimate := hPairEstimate W DW hClosure
    have hWmem : MemLp W 2 μq := by
      rcases hClosure with ⟨χ, hχprops, hχW, hχDW⟩
      rw [memLp_piLp_iff]
      intro i
      exact kineticL2_memLp_limit (fun n q => χ n i q)
        (fun n => ((hχprops n i).1.continuous.memLp_of_hasCompactSupport
          (hχprops n i).2.1).mono_measure Measure.restrict_le_self) (hχW i)
    have hDWmem : MemLp (fun q => Real.sqrt
        (∑ i : Fin d, ∑ j : Fin d, (DW i j q) ^ 2)) 2 μq := by
      let V : GKEK.Pos d → EuclideanSpace ℝ (Fin d × Fin d) := fun q =>
        WithLp.toLp 2 (fun ji : Fin d × Fin d => DW ji.1 ji.2 q)
      have hV : MemLp V 2 μq := by
        rcases hClosure with ⟨χ, hχprops, hχW, hχDW⟩
        rw [memLp_piLp_iff]
        intro ji
        have hmem := kineticL2_memLp_limit
          (fun n q => fderiv ℝ (χ n ji.1) q (EuclideanSpace.single ji.2 1))
          (fun n => (((((contDiff_succ_iff_fderiv_apply (f := χ n ji.1) (n := ∞)).mp
            (hχprops n ji.1).1).2.2 _).continuous.memLp_of_hasCompactSupport
              ((hχprops n ji.1).2.1.fderiv_apply ℝ (EuclideanSpace.single ji.2 1))).mono_measure
                Measure.restrict_le_self)) (hχDW ji.1 ji.2)
        simpa [V] using hmem
      have hnorm (q : GKEK.Pos d) : ‖V q‖ = Real.sqrt
          (∑ i : Fin d, ∑ j : Fin d, (DW i j q) ^ 2) := by
        simp [V, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs,
          Fintype.sum_prod_type]
      have hfun : (fun q => ‖V q‖) = fun q => Real.sqrt
          (∑ i : Fin d, ∑ j : Fin d, (DW i j q) ^ 2) := funext hnorm
      rw [← hfun]
      exact hV.norm
    have hPReal : (eLpNorm (fun q => ‖W q‖) 2 μq).toReal ≤
        (2 * ℓq) * (eLpNorm (fun q => Real.sqrt
          (∑ i : Fin d, ∑ j : Fin d, (DW i j q) ^ 2)) 2 μq).toReal := by
      have hP' := hP
      rw [← eLpNorm_norm W hWmem.aestronglyMeasurable] at hP'
      have hRhsTop : ENNReal.ofReal (2 * ℓq) *
          eLpNorm (fun q => Real.sqrt
            (∑ i : Fin d, ∑ j : Fin d, (DW i j q) ^ 2)) 2 μq < ⊤ := by
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDWmem.eLpNorm_lt_top
      have h := ENNReal.toReal_mono (ne_of_lt hRhsTop) hP'
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
      exact h
    have hmNorm : 0 ≤ (eLpNorm (fun q => Real.sqrt
        (∑ i : Fin d, ∑ j : Fin d, (DW i j q) ^ 2)) 2 μq).toReal := by positivity
    have hcoeff : 0 ≤ mVal + (2 * ℓq) * (nVal + sVal) := by positivity
    calc
      (mVal + (2 * ℓq) * (nVal + sVal)) *
          (eLpNorm (fun q => Real.sqrt
            (∑ i : Fin d, ∑ j : Fin d, (DW i j q) ^ 2)) 2 μq).toReal ≥
          mVal * (eLpNorm (fun q => Real.sqrt
            (∑ i : Fin d, ∑ j : Fin d, (DW i j q) ^ 2)) 2 μq).toReal +
            (nVal + sVal) * (eLpNorm (fun q => ‖W q‖) 2 μq).toReal := by
        have hmul := mul_le_mul_of_nonneg_left hPReal
          (add_nonneg hnVal_nonneg hsVal_nonneg)
        nlinarith
      _ ≥ |∫ q in Qq, a q * (∑ i : Fin d, DW i i q) ∂volume| := hEstimate

  let gradCoeff : ℝ := mVal + (2 * ℓq) * (nVal + sVal)
  have hgradCoeff_nonneg : 0 ≤ gradCoeff := by
    dsimp [gradCoeff]
    positivity
  have hAForNecas : MemLp a 2
      (volume.restrict {q : GKEK.Pos d | ∀ i : Fin d,
        |q i - x₀.q i| < (2 * ℓq) / 2}) := by
    simpa [μq, hQqCube] using hA
  have hNecas := bc_necas_inequality (n := d) (by omega) θ hθsmooth hθcompact
    hθsupport hθunit x₀.q (2 * ℓq) (by positivity) a hAForNecas coeffSum gradCoeff
    hcoeff_nonneg hgradCoeff_nonneg
    (fun W DW hClosure => by
      have hClosure' : HasH01Closure Qq W DW := by
        simpa [hQqCube] using hClosure
      simpa [μq, hQqCube, gradCoeff] using hFull W DW hClosure')
    (fun W DW hClosure => by
      have hClosure' : HasH01Closure Qq W DW := by
        simpa [hQqCube] using hClosure
      simpa [μq, hQqCube, gradCoeff] using hGrad W DW hClosure')
  let c₀ : ℝ := (volume Qq).toReal⁻¹ * ∫ q in Qq, a q ∂volume
  have hNecasPos : (eLpNorm (fun q => a q - c₀) 2 μq).toReal ≤
      Real.sqrt (C₂ ^ 2 + (A * (2 * ℓq)) ^ 2) * coeffSum := by
    simpa [c₀, μq, hQqCube, coeffSum] using hNecas.1

  let f : GKEK.Pos d → ℝ := fun q => a q - c₀
  have hF : MemLp f 2 μq := by
    dsimp [f, c₀]
    exact hA.sub (memLp_const _)
  have hFProd : MemLp (fun y : GKEK.Pos d × GKEK.Pos d => f y.1) 2 μprod :=
    hF.comp_fst μp
  have hLift : MemLp (fun x : GKEK.Phase d => f x.q) 2 μD := by
    change MemLp (f ∘ (fun x : GKEK.Phase d => x.q)) 2 μD
    have h := hFProd.comp_measurePreserving hCoordMP
    simpa [μD, D, μprod, μq, μp, Function.comp_def,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using h
  have hLiftNormMP : eLpNorm (fun x : GKEK.Phase d => f x.q) 2 μD =
      eLpNorm (fun y : GKEK.Pos d × GKEK.Pos d => f y.1) 2 μprod := by
    exact eLpNorm_comp_measurePreserving hFProd.aestronglyMeasurable hCoordMP
  have hSide : 0 < 2 * ℓp := by positivity
  have hVolumeP := kineticL2_cubeVolume x₀.p (2 * ℓp) hSide
  have hVolumePReal : μp.real Set.univ = (2 * ℓp) ^ d := by
    change (volume.restrict Qp).real Set.univ = (2 * ℓp) ^ d
    rw [Measure.real_def, Measure.restrict_apply_univ, hQpCube, hVolumeP]
    exact ENNReal.toReal_ofReal (by positivity)
  have hProdIntegral :
      ∫ y : GKEK.Pos d × GKEK.Pos d, ‖f y.1‖ ^ 2 ∂μprod =
        (2 * ℓp) ^ d * ∫ q, ‖f q‖ ^ 2 ∂μq := by
    have h := integral_fun_fst (μ := μq) (ν := μp)
      (fun q : GKEK.Pos d => ‖f q‖ ^ 2)
    simpa [μprod, hVolumePReal, smul_eq_mul] using h
  have hLiftNormSq : (eLpNorm (fun x : GKEK.Phase d => f x.q) 2 μD).toReal ^ 2 =
      (2 * ℓp) ^ d * (eLpNorm f 2 μq).toReal ^ 2 := by
    rw [hLiftNormMP]
    rw [kineticL2_eLpNorm_two_toReal_sq hFProd, hProdIntegral,
      kineticL2_eLpNorm_two_toReal_sq hF]
  have hrootPow : Real.sqrt ((2 * ℓp) ^ d) = (2 * ℓp) ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow]
    rw [show (d : ℝ) / 2 = (d : ℝ) * (1 / 2 : ℝ) by ring]
    exact (Real.rpow_natCast_mul (by positivity : 0 ≤ 2 * ℓp) d (1 / 2 : ℝ)).symm
  have hLiftNormBound : (eLpNorm (fun x : GKEK.Phase d => f x.q) 2 μD).toReal ≤
      (2 * ℓp) ^ ((d : ℝ) / 2) * (eLpNorm f 2 μq).toReal := by
    have hLeftNonneg : 0 ≤ (eLpNorm (fun x : GKEK.Phase d => f x.q) 2 μD).toReal := by
      positivity
    have hRightNonneg : 0 ≤ (eLpNorm f 2 μq).toReal := by positivity
    have hRootNonneg : 0 ≤ Real.sqrt ((2 * ℓp) ^ d) := Real.sqrt_nonneg _
    have hEq : (eLpNorm (fun x : GKEK.Phase d => f x.q) 2 μD).toReal =
        Real.sqrt ((2 * ℓp) ^ d) * (eLpNorm f 2 μq).toReal := by
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (2 * ℓp) ^ d)]
      nlinarith [hLiftNormSq]
    rw [hEq, hrootPow]

  have hDecomp : (fun x : GKEK.Phase d => u x - c₀) =
      z + (fun x => f x.q) := by
    funext x
    simp [z, f]
  have hTriangle := eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (μ := μD) (f := z) (g := fun x : GKEK.Phase d => f x.q)
  rw [← hDecomp] at hTriangle
  have hTriangleTop : eLpNorm z 2 μD +
      eLpNorm (fun x : GKEK.Phase d => f x.q) 2 μD < ⊤ := by
    rw [ENNReal.add_lt_top]
    exact ⟨hzPhase.eLpNorm_lt_top, hLift.eLpNorm_lt_top⟩
  have hTriangleReal := ENNReal.toReal_mono (ne_of_lt hTriangleTop) hTriangle
  rw [ENNReal.toReal_add hzPhase.eLpNorm_ne_top hLift.eLpNorm_ne_top] at hTriangleReal
  have hcoeffEq : coeffSum =
      (eLpNorm (fun q => Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (M i j q) ^ 2))
        2 μq).toReal +
      (eLpNorm (fun q => Real.sqrt (∑ j : Fin d, (N j q) ^ 2)) 2 μq).toReal +
      (eLpNorm (fun q => Real.sqrt (∑ j : Fin d, (S j q) ^ 2)) 2 μq).toReal := by
    simp [coeffSum, mVal, nVal, sVal, hMnorm, hNnorm, hSnorm]
  have hLiftNecas : (eLpNorm (fun x : GKEK.Phase d => f x.q) 2 μD).toReal ≤
      (2 * ℓp) ^ ((d : ℝ) / 2) *
        (Real.sqrt (C₂ ^ 2 + (A * (2 * ℓq)) ^ 2) * coeffSum) := by
    exact hLiftNormBound.trans (mul_le_mul_of_nonneg_left hNecasPos
      (by positivity : 0 ≤ (2 * ℓp) ^ ((d : ℝ) / 2)))
  refine ⟨c₀, ?_, ?_⟩
  · rfl
  · calc
      (eLpNorm (fun x => u x - c₀) 2 μD).toReal ≤
          (eLpNorm z 2 μD).toReal +
            (eLpNorm (fun x : GKEK.Phase d => f x.q) 2 μD).toReal := hTriangleReal
      _ ≤ (eLpNorm z 2 μD).toReal +
          (2 * ℓp) ^ ((d : ℝ) / 2) *
            (Real.sqrt (C₂ ^ 2 + (A * (2 * ℓq)) ^ 2) * coeffSum) := by
        exact add_le_add le_rfl hLiftNecas
      _ = (eLpNorm z 2 μD).toReal +
          (2 * ℓp) ^ ((d : ℝ) / 2) *
            Real.sqrt (C₂ ^ 2 + (A * (2 * ℓq)) ^ 2) *
            ((eLpNorm (fun q => Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (M i j q) ^ 2))
                2 μq).toReal +
              (eLpNorm (fun q => Real.sqrt (∑ j : Fin d, (N j q) ^ 2)) 2 μq).toReal +
              (eLpNorm (fun q => Real.sqrt (∑ j : Fin d, (S j q) ^ 2)) 2 μq).toReal) := by
        rw [hcoeffEq]
        ring

end GKEK.Internal.Wells

end
