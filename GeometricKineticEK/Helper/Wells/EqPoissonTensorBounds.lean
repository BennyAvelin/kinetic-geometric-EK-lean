/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqLocalMomentIdentity
public import GeometricKineticEK.Helper.Wells.EqLocalMomentVelocity
public import GeometricKineticEK.Helper.Wells.EqLocalMomentVelocity.IntegralMulL2
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.MeasureTheory.Function.Lp.Iterated
public import TauCeti.Data.ENNReal.Holder

/-!
# Bounds for the local Poisson moment tensors

The fixed momentum test functions define bounded averaging maps from the product cube into the
position cube. Their operator bounds, together with the velocity estimate, give the integrability
bounds in equation (eq:poisson-tensor-bounds). -/

@[expose] public noncomputable section

open ENNReal MeasureTheory Set
open scoped ContDiff ENNReal NNReal

namespace GKEK.Internal.Wells

local instance instWellsEqPoissonTensorHolderTripleOneTop :
    HolderTriple (1 : ℝ≥0∞) ⊤ 1 := by
  let h : HolderTriple (⊤ : ℝ≥0∞) 1 1 := by
    simpa using (ENNReal.HolderTriple.of_le (p := (⊤ : ℝ≥0∞))
      (q := (1 : ℝ≥0∞)) (by simp))
  exact h.symm

local instance instWellsEqPoissonTensorHolderTripleTwoTwoOne :
    HolderTriple (2 : ℝ≥0∞) 2 1 := by
  simpa using (ENNReal.HolderTriple.of_le (p := (2 : ℝ≥0∞))
    (q := (1 : ℝ≥0∞)) (by norm_num))

local instance instWellsEqPoissonTensorHolderTripleTopTwoTwo :
    HolderTriple (⊤ : ℝ≥0∞) 2 2 := by
  simpa using (ENNReal.HolderTriple.of_le (p := (⊤ : ℝ≥0∞))
    (q := (2 : ℝ≥0∞)) (by simp))

private theorem poissonTensor_compactPositionCubeClosure {d : ℕ} (c : GKEK.Pos d)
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

private theorem poissonTensor_integral_eq_of_tsupport_subset {E : Type*}
    [MeasurableSpace E] [TopologicalSpace E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} {f : E → ℝ} {μ : Measure E}
    (hs : MeasurableSet s) (hfi : Integrable f μ) (hfs : tsupport f ⊆ s) :
    ∫ x in s, f x ∂μ = ∫ x, f x ∂μ := by
  have hzero : ∫ x in sᶜ, f x ∂μ = 0 := by
    rw [← integral_indicator hs.compl]
    apply integral_eq_zero_of_ae
    filter_upwards with x
    by_cases hx : x ∈ sᶜ
    · have hfx : f x = 0 := by
        by_contra hne
        exact hx (hfs (subset_closure hne))
      simp [hx, hfx]
    · simp [hx]
  calc
    ∫ x in s, f x ∂μ = (∫ x in s, f x ∂μ) + 0 := by simp
    _ = ∫ x, f x ∂μ := by rw [← hzero]; exact integral_add_compl hs hfi

private theorem poissonTensor_phaseProductCube_measurePreserving {d : ℕ}
    (x₀ : GKEK.Phase d) (r_q r_p : ℝ) :
    MeasurePreserving
      (fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2)
      ((volume.restrict {q : GKEK.Pos d | ∀ i : Fin d, |q i - x₀.q i| < r_q}).prod
        (volume.restrict {p : GKEK.Pos d | ∀ i : Fin d, |p i - x₀.p i| < r_p}))
      (volume.restrict (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p)) := by
  let Qq : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - x₀.q i| < r_q}
  let Qp : Set (GKEK.Pos d) := {p | ∀ i : Fin d, |p i - x₀.p i| < r_p}
  let f : GKEK.Pos d × GKEK.Pos d → GKEK.Phase d := fun y =>
    GKEK.Phase.mk y.1 y.2
  have hf : MeasurePreserving f (volume : Measure (GKEK.Pos d × GKEK.Pos d)) volume := by
    simpa [f, GKEK.Phase.mk] using
      (WithLp.volume_preserving_toLp (GKEK.Pos d) (GKEK.Pos d))
  have hpre : f ⁻¹' GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p = Qq ×ˢ Qp := by
    ext y
    simp [f, Qq, Qp, GKEK.Internal.Wells.phaseProductCube, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p]
  have hQq : MeasurableSet Qq := by dsimp [Qq]; measurability
  have hQp : MeasurableSet Qp := by dsimp [Qp]; measurability
  have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp x).1)
    fun_prop
  have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp x).2)
    fun_prop
  have hD : MeasurableSet (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p) := by
    change MeasurableSet {x : GKEK.Phase d | x.q ∈ Qq ∧ x.p ∈ Qp}
    exact (hQq.preimage hq.measurable).inter (hQp.preimage hp.measurable)
  have hrestrict := hf.restrict_preimage hD
  have hprod : (volume.restrict Qq).prod (volume.restrict Qp) =
      (volume : Measure (GKEK.Pos d × GKEK.Pos d)).restrict (Qq ×ˢ Qp) :=
    Measure.prod_restrict Qq Qp
  simpa only [hpre, ← hprod] using hrestrict

private theorem poissonTensor_eNorm_integral_mul_le_one_top {β : Type*}
    [MeasurableSpace β] {ν : Measure β} {f ψ : β → ℝ}
    (hf : MemLp f 1 ν) (hψ : MemLp ψ (⊤ : ℝ≥0∞) ν) :
    ‖∫ x, f x * ψ x ∂ν‖ₑ ≤ eLpNorm f 1 ν * eLpNorm ψ (⊤ : ℝ≥0∞) ν := by
  have hmul : MemLp (f * ψ) 1 ν := hf.mul hψ
  have hmulInt : Integrable (f * ψ) ν :=
    memLp_one_iff_integrable.mp hmul
  calc
    ‖∫ x, f x * ψ x ∂ν‖ₑ ≤ ∫⁻ x, ‖f x * ψ x‖ₑ ∂ν :=
      eNorm_integral_le_lintegral_eNorm _
    _ = eLpNorm (fun x => f x * ψ x) 1 ν :=
      (eLpNorm_one_eq_lintegral_eNorm hmulInt.aestronglyMeasurable).symm
    _ ≤ (1 : ℝ≥0∞) * eLpNorm f 1 ν * eLpNorm ψ (⊤ : ℝ≥0∞) ν := by
      exact eLpNorm_le_eLpNorm_mul_eLpNorm (fun x y : ℝ => x * y) 1 continuous_mul
        hf.aestronglyMeasurable hψ.aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ => by simp)
    _ = _ := by simp

private theorem poissonTensor_weightedMomentL2 {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [SFinite ν] {F : α × β → ℝ} {ψ : β → ℝ}
    (hF : MemLp F 2 (μ.prod ν)) (hψ : MemLp ψ 2 ν) :
    MemLp (fun q => ∫ p, F (q, p) * ψ p ∂ν) 2 μ ∧
      eLpNorm (fun q => ∫ p, F (q, p) * ψ p ∂ν) 2 μ ≤
        eLpNorm F 2 (μ.prod ν) * eLpNorm ψ 2 ν := by
  let sectionNorm : α → ℝ≥0∞ := fun q => eLpNorm (fun p => F (q, p)) 2 ν
  let moment : α → ℝ := fun q => ∫ p, F (q, p) * ψ p ∂ν
  have hprod : AEStronglyMeasurable (fun z : α × β => F z * ψ z.2) (μ.prod ν) :=
    hF.aestronglyMeasurable.mul hψ.aestronglyMeasurable.comp_snd
  have hmoment : AEStronglyMeasurable moment μ := hprod.integral_prod_right'
  have hsectionNorm : AEStronglyMeasurable sectionNorm μ :=
    hF.aestronglyMeasurable.eLpNorm_prod_right
  have hsectionNormLp : MemLp sectionNorm 2 μ := by
    rw [memLp_iff]
    change eLpNorm (fun q => eLpNorm (fun p => F (q, p)) 2 ν) 2 μ < (⊤ : ℝ≥0∞)
    rw [← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hF.aestronglyMeasurable]
    exact hF
  have hmajorantLp : MemLp (fun q => sectionNorm q * eLpNorm ψ 2 ν) 2 μ := by
    rw [memLp_iff]
    have hfun : (fun q => sectionNorm q * eLpNorm ψ 2 ν) =
        fun q => eLpNorm ψ 2 ν * sectionNorm q := by
      funext q
      exact mul_comm _ _
    rw [hfun, eLpNorm_const_mul_ennreal hsectionNorm]
    exact ENNReal.mul_lt_top hψ.eLpNorm_lt_top hsectionNormLp.eLpNorm_lt_top
  have hsection : ∀ᵐ q ∂μ, MemLp (fun p => F (q, p)) 2 ν :=
    hF.ae_memLp_prod_right
  have hbound : ∀ᵐ q ∂μ,
      ‖moment q‖ₑ ≤ sectionNorm q * eLpNorm ψ 2 ν := by
    filter_upwards [hsection] with q hq
    exact GKEK.Internal.Wells.eNorm_integral_mul_le_eLpNorm_two hq hψ
  have hmomentLp : MemLp moment 2 μ := hmajorantLp.of_le_eNorm hmoment hbound
  have hnorm : eLpNorm moment 2 μ ≤
      eLpNorm (fun q => sectionNorm q * eLpNorm ψ 2 ν) 2 μ :=
    eLpNorm_mono_eNorm_ae hmoment hbound
  refine ⟨?_, ?_⟩
  · exact hmomentLp
  · calc
      eLpNorm moment 2 μ ≤ eLpNorm (fun q => sectionNorm q * eLpNorm ψ 2 ν) 2 μ := hnorm
      _ = eLpNorm ψ 2 ν * eLpNorm sectionNorm 2 μ := by
        rw [show (fun q => sectionNorm q * eLpNorm ψ 2 ν) =
          fun q => eLpNorm ψ 2 ν * sectionNorm q from by funext q; exact mul_comm _ _]
        rw [eLpNorm_const_mul_ennreal hsectionNorm]
      _ = eLpNorm F 2 (μ.prod ν) * eLpNorm ψ 2 ν := by
        rw [← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hF.aestronglyMeasurable]
        ring

private theorem poissonTensor_weightedMomentL1 {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [SFinite ν] {F : α × β → ℝ} {ψ : β → ℝ}
    (hF : MemLp F 1 (μ.prod ν)) (hψ : MemLp ψ (⊤ : ℝ≥0∞) ν) :
    MemLp (fun q => ∫ p, F (q, p) * ψ p ∂ν) 1 μ ∧
      eLpNorm (fun q => ∫ p, F (q, p) * ψ p ∂ν) 1 μ ≤
        eLpNorm F 1 (μ.prod ν) * eLpNorm ψ (⊤ : ℝ≥0∞) ν := by
  let sectionNorm : α → ℝ≥0∞ := fun q => eLpNorm (fun p => F (q, p)) 1 ν
  let moment : α → ℝ := fun q => ∫ p, F (q, p) * ψ p ∂ν
  have hprod : AEStronglyMeasurable (fun z : α × β => F z * ψ z.2) (μ.prod ν) :=
    hF.aestronglyMeasurable.mul hψ.aestronglyMeasurable.comp_snd
  have hmoment : AEStronglyMeasurable moment μ := hprod.integral_prod_right'
  have hsectionNorm : AEStronglyMeasurable sectionNorm μ :=
    hF.aestronglyMeasurable.eLpNorm_prod_right
  have hsectionNormLp : MemLp sectionNorm 1 μ := by
    rw [memLp_iff]
    change eLpNorm (fun q => eLpNorm (fun p => F (q, p)) 1 ν) 1 μ < (⊤ : ℝ≥0∞)
    rw [← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hF.aestronglyMeasurable]
    exact hF
  have hmajorantLp : MemLp (fun q => sectionNorm q * eLpNorm ψ (⊤ : ℝ≥0∞) ν) 1 μ := by
    rw [memLp_iff]
    have hfun : (fun q => sectionNorm q * eLpNorm ψ (⊤ : ℝ≥0∞) ν) =
        fun q => eLpNorm ψ (⊤ : ℝ≥0∞) ν * sectionNorm q := by
      funext q
      exact mul_comm _ _
    rw [hfun, eLpNorm_const_mul_ennreal hsectionNorm]
    exact ENNReal.mul_lt_top hψ.eLpNorm_lt_top hsectionNormLp.eLpNorm_lt_top
  have hsection : ∀ᵐ q ∂μ, MemLp (fun p => F (q, p)) 1 ν :=
    hF.ae_memLp_prod_right
  have hbound : ∀ᵐ q ∂μ,
      ‖moment q‖ₑ ≤ sectionNorm q * eLpNorm ψ (⊤ : ℝ≥0∞) ν := by
    filter_upwards [hsection] with q hq
    exact poissonTensor_eNorm_integral_mul_le_one_top hq hψ
  have hmomentLp : MemLp moment 1 μ := hmajorantLp.of_le_eNorm hmoment hbound
  have hnorm : eLpNorm moment 1 μ ≤
      eLpNorm (fun q => sectionNorm q * eLpNorm ψ (⊤ : ℝ≥0∞) ν) 1 μ :=
    eLpNorm_mono_eNorm_ae hmoment hbound
  refine ⟨?_, ?_⟩
  · exact hmomentLp
  · calc
      eLpNorm moment 1 μ ≤ eLpNorm (fun q => sectionNorm q * eLpNorm ψ (⊤ : ℝ≥0∞) ν) 1 μ := hnorm
      _ = eLpNorm ψ (⊤ : ℝ≥0∞) ν * eLpNorm sectionNorm 1 μ := by
        rw [show (fun q => sectionNorm q * eLpNorm ψ (⊤ : ℝ≥0∞) ν) =
          fun q => eLpNorm ψ (⊤ : ℝ≥0∞) ν * sectionNorm q from by funext q; exact mul_comm _ _]
        rw [eLpNorm_const_mul_ennreal hsectionNorm]
      _ = eLpNorm F 1 (μ.prod ν) * eLpNorm ψ (⊤ : ℝ≥0∞) ν := by
        rw [← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hF.aestronglyMeasurable]
        ring

private theorem poissonTensor_memLp_coord {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {d : ℕ} {p : ℝ≥0∞} {G : α → GKEK.Pos d}
    (hG : MemLp G p μ) (i : Fin d) : MemLp (fun x => G x i) p μ := by
  have hcoord : AEStronglyMeasurable (fun x => G x i) μ := by
    exact (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d => ℝ) i).continuous
      |>.comp_aestronglyMeasurable hG.aestronglyMeasurable
  apply hG.norm.of_le_mul (c := 1) hcoord
  filter_upwards with x
  simpa using PiLp.norm_apply_le (G x) i

private theorem poissonTensor_partial_eq_gradient_coord {d : ℕ} (f : GKEK.Pos d → ℝ)
    (x : GKEK.Pos d) (i : Fin d) :
    fderiv ℝ f x (EuclideanSpace.single i 1) = gradient f x i := by
  calc
    fderiv ℝ f x (EuclideanSpace.single i 1) =
        inner ℝ (gradient f x) (EuclideanSpace.single i (1 : ℝ)) :=
      (inner_gradient_left (f := f) (x := x)
        (y := EuclideanSpace.single i (1 : ℝ))).symm
    _ = gradient f x i := by
      rw [EuclideanSpace.inner_single_right]
      simp

private theorem poissonTensor_inner_pos_eq_sum {d : ℕ} (v w : GKEK.Pos d) :
    inner ℝ v w = ∑ i : Fin d, v i * w i := by
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

set_option linter.unusedVariables false
set_option linter.style.longLine false

/-- The uniform integrability estimates for the moment tensors, equation (eq:poisson-tensor-bounds).
-/
theorem poisson_tensor_bounds {d : ℕ} (hd : 0 < d) (γ : ℝ) (hγ : 0 < γ) (x₀ : GKEK.Phase d) (r_q r_p : ℝ) (hrq : 0 < r_q) (hrp : 0 < r_p) (ζ : GKEK.Pos d → ℝ) (hζ_smooth : ContDiff ℝ ∞ ζ) (hζ_support : tsupport ζ ⊆ {p : GKEK.Pos d | ∀ i : Fin d, |p i - x₀.p i| < r_p}) (hζ_unit : ∫ p, ζ p ∂volume = 1) (Ubound : ℝ) (hUbound : 0 ≤ Ubound) : let Qq : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - x₀.q i| < r_q}; let Qp : Set (GKEK.Pos d) := {p | ∀ i : Fin d, |p i - x₀.p i| < r_p}; ∃ C_Q : ℝ, 0 ≤ C_Q ∧ ∀ (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U) (hUgrad : ∀ᵐ q ∂(volume.restrict Qq), ‖gradient U q‖ ≤ Ubound) (ε : ℝ) (hε : 0 < ε) (hε_le : ε ≤ 1) (u : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d) (hu : MemLp u (2 : ℝ≥0∞) (volume.restrict (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p))) (hG : MemLp G (2 : ℝ≥0∞) (volume.restrict (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p)) ∧ GKEK.HasWeakMomentumGradientOn (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p) u G) (r : GKEK.Phase d → ℝ) (hr : MemLp r 1 (volume.restrict (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p))) (heq : GKEK.WeakNegativeGeneratorEquationOn .forward (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p) U γ ε u r), let ζj : Fin d → GKEK.Pos d → ℝ := fun j p => -fderiv ℝ ζ p (EuclideanSpace.single j 1); let a : GKEK.Pos d → ℝ := fun q => ∫ p in Qp, u (GKEK.Phase.mk q p) * ζ p ∂volume; let z : GKEK.Phase d → ℝ := fun x => u x - a x.q; let M : Fin d → Fin d → GKEK.Pos d → ℝ := fun i j q => ∫ p in Qp, p i * ζj j p * z (GKEK.Phase.mk q p) ∂volume; let N : Fin d → GKEK.Pos d → ℝ := fun j q => ∫ p in Qp, inner ℝ (ζj j p • (gradient U q + γ • p) + (γ * ε) • gradient (ζj j) p) (G (GKEK.Phase.mk q p)) ∂volume; let S : Fin d → GKEK.Pos d → ℝ := fun j q => ∫ p in Qp, r (GKEK.Phase.mk q p) * ζj j p ∂volume; (∑ j : Fin d, ∑ i : Fin d, eLpNorm (M i j) 2 (volume.restrict Qq)) + ∑ j : Fin d, eLpNorm (N j) 2 (volume.restrict Qq) ≤ ENNReal.ofReal C_Q * eLpNorm G 2 (volume.restrict (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p)) ∧ ∑ j : Fin d, eLpNorm (S j) 1 (volume.restrict Qq) ≤ ENNReal.ofReal C_Q * eLpNorm r 1 (volume.restrict (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p)) ∧ (MemLp r 2 (volume.restrict (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p)) → ∑ j : Fin d, eLpNorm (S j) 2 (volume.restrict Qq) ≤ ENNReal.ofReal C_Q * eLpNorm r 2 (volume.restrict (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p))) := by
  classical
  dsimp
  let Qq : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - x₀.q i| < r_q}
  let Qp : Set (GKEK.Pos d) := {p | ∀ i : Fin d, |p i - x₀.p i| < r_p}
  let Q : Set (GKEK.Phase d) := GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p
  let μq : Measure (GKEK.Pos d) := volume.restrict Qq
  let μp : Measure (GKEK.Pos d) := volume.restrict Qp
  let μQ : Measure (GKEK.Phase d) := volume.restrict Q
  let μprod : Measure (GKEK.Pos d × GKEK.Pos d) := μq.prod μp
  have hQq_meas : MeasurableSet Qq := by dsimp [Qq]; measurability
  have hQp_meas : MeasurableSet Qp := by dsimp [Qp]; measurability
  have hMP : MeasurePreserving
      (fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2) μprod μQ := by
    simpa [μprod, μq, μp, Qq, Qp, μQ, Q] using
      poissonTensor_phaseProductCube_measurePreserving x₀ r_q r_p
  let ζj : Fin d → GKEK.Pos d → ℝ := fun j p =>
    -fderiv ℝ ζ p (EuclideanSpace.single j 1)
  have hζ_compact : HasCompactSupport ζ := by
    change IsCompact (tsupport ζ)
    apply (poissonTensor_compactPositionCubeClosure x₀.p r_p).of_isClosed_subset
      (isClosed_tsupport _)
    exact hζ_support.trans subset_closure
  have hζ_integrable : Integrable ζ volume :=
    hζ_smooth.continuous.integrable_of_hasCompactSupport hζ_compact
  have hζ_unit_local : ∫ p in Qp, ζ p ∂volume = 1 := by
    rw [poissonTensor_integral_eq_of_tsupport_subset hQp_meas hζ_integrable
      (by simpa [Qp] using hζ_support)]
    exact hζ_unit
  obtain ⟨Cvel, hCvel, hvelocity⟩ :=
    GKEK.Internal.Wells.local_moment_velocity x₀ r_q r_p hrq hrp ζ hζ_smooth
      (by simpa [Qp] using hζ_support) hζ_unit_local
  have hζj_smooth (j : Fin d) : ContDiff ℝ ∞ (ζj j) := by
    dsimp [ζj]
    have hfd : ContDiff ℝ ∞ (fderiv ℝ ζ) :=
      (contDiff_infty_iff_fderiv.mp hζ_smooth).2
    exact (hfd.clm_apply contDiff_const).neg
  have hζj_support (j : Fin d) : tsupport (ζj j) ⊆ Qp := by
    simpa [ζj, Qp] using
      (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single j (1 : ℝ))).trans hζ_support
  have hζj_compact (j : Fin d) : HasCompactSupport (ζj j) := by
    change IsCompact (tsupport (ζj j))
    apply (poissonTensor_compactPositionCubeClosure x₀.p r_p).of_isClosed_subset
      (isClosed_tsupport _)
    exact (hζj_support j).trans subset_closure
  have hζj_top (j : Fin d) : MemLp (ζj j) (⊤ : ℝ≥0∞) μp := by
    simpa [μp, Qp] using
      (hζj_smooth j).continuous.memLp_of_hasCompactSupport (hζj_compact j)
  have hζj_two (j : Fin d) : MemLp (ζj j) 2 μp := by
    simpa [μp, Qp] using
      (hζj_smooth j).continuous.memLp_of_hasCompactSupport (p := 2) (hζj_compact j)
  let wM : Fin d → Fin d → GKEK.Pos d → ℝ := fun i j p => p i * ζj j p
  have hwM_smooth (i j : Fin d) : ContDiff ℝ ∞ (wM i j) := by
    have hp : ContDiff ℝ ∞ (fun p : GKEK.Pos d => p i) := by fun_prop
    simpa [wM] using hp.mul (hζj_smooth j)
  have hwM_support (i j : Fin d) : tsupport (wM i j) ⊆ Qp := by
    exact tsupport_mul_subset_right.trans (hζj_support j)
  have hwM_compact (i j : Fin d) : HasCompactSupport (wM i j) := by
    change IsCompact (tsupport (wM i j))
    apply (poissonTensor_compactPositionCubeClosure x₀.p r_p).of_isClosed_subset
      (isClosed_tsupport _)
    exact (hwM_support i j).trans subset_closure
  have hwM_two (i j : Fin d) : MemLp (wM i j) 2 μp := by
    simpa [μp, Qp] using
      (hwM_smooth i j).continuous.memLp_of_hasCompactSupport (p := 2) (hwM_compact i j)
  let wD : Fin d → Fin d → GKEK.Pos d → ℝ := fun j i p => gradient (ζj j) p i
  have hwD_smooth (j i : Fin d) : ContDiff ℝ ∞ (wD j i) := by
    have hfd : ContDiff ℝ ∞ (fderiv ℝ (ζj j)) :=
      (contDiff_infty_iff_fderiv.mp (hζj_smooth j)).2
    have hpartial := hfd.clm_apply
      (contDiff_const : ContDiff ℝ ∞
        (fun _ : GKEK.Pos d => EuclideanSpace.single i (1 : ℝ)))
    simpa [wD, poissonTensor_partial_eq_gradient_coord] using hpartial
  have hwD_support (j i : Fin d) : tsupport (wD j i) ⊆ Qp := by
    simpa [wD, poissonTensor_partial_eq_gradient_coord] using
      (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i (1 : ℝ))).trans
        (hζj_support j)
  have hwD_compact (j i : Fin d) : HasCompactSupport (wD j i) := by
    change IsCompact (tsupport (wD j i))
    apply (poissonTensor_compactPositionCubeClosure x₀.p r_p).of_isClosed_subset
      (isClosed_tsupport _)
    exact (hwD_support j i).trans subset_closure
  have hwD_two (j i : Fin d) : MemLp (wD j i) 2 μp := by
    simpa [μp, Qp] using
      (hwD_smooth j i).continuous.memLp_of_hasCompactSupport (p := 2) (hwD_compact j i)
  let CM : ℝ≥0∞ := ∑ j : Fin d, ∑ i : Fin d,
    ENNReal.ofReal Cvel * eLpNorm (wM i j) 2 μp
  let CN : ℝ≥0∞ := ∑ j : Fin d, ∑ i : Fin d,
    (ENNReal.ofReal Ubound * eLpNorm (ζj j) 2 μp +
      ENNReal.ofReal γ * eLpNorm (wM i j) 2 μp +
      ENNReal.ofReal γ * eLpNorm (wD j i) 2 μp)
  let CS1 : ℝ≥0∞ := ∑ j : Fin d, eLpNorm (ζj j) (⊤ : ℝ≥0∞) μp
  let CS2 : ℝ≥0∞ := ∑ j : Fin d, eLpNorm (ζj j) 2 μp
  let Ctotal : ℝ≥0∞ := CM + CN + CS1 + CS2
  have hCM_lt : CM < ⊤ := by
    dsimp [CM]
    apply ENNReal.sum_lt_top.mpr
    intro j hj
    apply ENNReal.sum_lt_top.mpr
    intro i hi
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hwM_two i j).eLpNorm_lt_top
  have hCN_lt : CN < ⊤ := by
    dsimp [CN]
    apply ENNReal.sum_lt_top.mpr
    intro j hj
    apply ENNReal.sum_lt_top.mpr
    intro i hi
    apply ENNReal.add_lt_top.mpr
    constructor
    · apply ENNReal.add_lt_top.mpr
      constructor
      · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hζj_two j).eLpNorm_lt_top
      · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hwM_two i j).eLpNorm_lt_top
    · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hwD_two j i).eLpNorm_lt_top
  have hCS1_lt : CS1 < ⊤ := by
    dsimp [CS1]
    apply ENNReal.sum_lt_top.mpr
    intro j hj
    exact (hζj_top j).eLpNorm_lt_top
  have hCS2_lt : CS2 < ⊤ := by
    dsimp [CS2]
    apply ENNReal.sum_lt_top.mpr
    intro j hj
    exact (hζj_two j).eLpNorm_lt_top
  have hCtotal_lt : Ctotal < ⊤ := by
    dsimp [Ctotal]
    exact ENNReal.add_lt_top.mpr ⟨
      ENNReal.add_lt_top.mpr ⟨
        ENNReal.add_lt_top.mpr ⟨hCM_lt, hCN_lt⟩, hCS1_lt⟩, hCS2_lt⟩
  let C_Q : ℝ := Ctotal.toReal
  have hC_Q_nonneg : 0 ≤ C_Q := ENNReal.toReal_nonneg
  have hC_Q_eq : ENNReal.ofReal C_Q = Ctotal := ENNReal.ofReal_toReal hCtotal_lt.ne
  refine ⟨C_Q, hC_Q_nonneg, ?_⟩
  intro U hU_lip hUgrad ε hε hε_le u G hu hG r hr heq
  let a : GKEK.Pos d → ℝ := fun q => ∫ p in Qp, u (GKEK.Phase.mk q p) * ζ p ∂volume
  let z : GKEK.Phase d → ℝ := fun x => u x - a x.q
  let M : Fin d → Fin d → GKEK.Pos d → ℝ := fun i j q =>
    ∫ p in Qp, p i * ζj j p * z (GKEK.Phase.mk q p) ∂volume
  let N : Fin d → GKEK.Pos d → ℝ := fun j q =>
    ∫ p in Qp, inner ℝ
      (ζj j p • (gradient U q + γ • p) + (γ * ε) • gradient (ζj j) p)
      (G (GKEK.Phase.mk q p)) ∂volume
  let S : Fin d → GKEK.Pos d → ℝ := fun j q =>
    ∫ p in Qp, r (GKEK.Phase.mk q p) * ζj j p ∂volume
  have hgradU_asm : AEStronglyMeasurable (gradient U) μq :=
    (TauCeti.measurable_gradient U).aestronglyMeasurable
  have hgradU_top : MemLp (gradient U) (⊤ : ℝ≥0∞) μq :=
    memLp_top_of_bound hgradU_asm Ubound hUgrad
  have _hidentity := GKEK.Internal.Wells.local_moment_identity U hU_lip γ ε hγ hε hε_le
    x₀ r_q r_p hrq hrp hgradU_top u G hu hG r hr heq ζ hζ_smooth hζ_support hζ_unit
  have hvelocityU := hvelocity u G hG.2 hu hG.1
  rcases hvelocityU with ⟨_ha, hz_bound⟩
  have hz_mem : MemLp z 2 μQ := by
    rw [memLp_iff]
    apply lt_of_le_of_lt hz_bound
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG.1.eLpNorm_lt_top
  have hz_prod : MemLp (fun y : GKEK.Pos d × GKEK.Pos d =>
      z (GKEK.Phase.mk y.1 y.2)) 2 μprod := by
    simpa [Function.comp_def, μprod, μq, μp, μQ, Q] using
      hz_mem.comp_measurePreserving hMP
  have hzprod_norm : eLpNorm (fun y : GKEK.Pos d × GKEK.Pos d =>
      z (GKEK.Phase.mk y.1 y.2)) 2 μprod = eLpNorm z 2 μQ := by
    simpa [Function.comp_def, μprod, μq, μp, μQ, Q] using
      eLpNorm_comp_measurePreserving hz_mem.aestronglyMeasurable hMP
  have hGprod : MemLp (fun y : GKEK.Pos d × GKEK.Pos d =>
      G (GKEK.Phase.mk y.1 y.2)) 2 μprod := by
    simpa [Function.comp_def, μprod, μq, μp, μQ, Q] using
      hG.1.comp_measurePreserving hMP
  have hGprod_norm : eLpNorm (fun y : GKEK.Pos d × GKEK.Pos d =>
      G (GKEK.Phase.mk y.1 y.2)) 2 μprod = eLpNorm G 2 μQ := by
    simpa [Function.comp_def, μprod, μq, μp, μQ, Q] using
      eLpNorm_comp_measurePreserving hG.1.aestronglyMeasurable hMP
  have hGcoord_prod (i : Fin d) : MemLp
      (fun y : GKEK.Pos d × GKEK.Pos d => G (GKEK.Phase.mk y.1 y.2) i) 2 μprod :=
    poissonTensor_memLp_coord hGprod i
  have hGcoord_norm (i : Fin d) :
      eLpNorm (fun y : GKEK.Pos d × GKEK.Pos d => G (GKEK.Phase.mk y.1 y.2) i)
        2 μprod ≤ eLpNorm G 2 μQ := by
    calc
      eLpNorm (fun y : GKEK.Pos d × GKEK.Pos d => G (GKEK.Phase.mk y.1 y.2) i)
          2 μprod ≤ eLpNorm (fun y : GKEK.Pos d × GKEK.Pos d =>
            G (GKEK.Phase.mk y.1 y.2)) 2 μprod := by
              apply eLpNorm_mono_ae (hGcoord_prod i).aestronglyMeasurable
              exact Filter.Eventually.of_forall fun y => by
                exact PiLp.norm_apply_le (G (GKEK.Phase.mk y.1 y.2)) i
      _ = eLpNorm G 2 μQ := hGprod_norm
  have hM_mem (i j : Fin d) : MemLp (M i j) 2 μq := by
    have h := poissonTensor_weightedMomentL2 hz_prod (hwM_two i j)
    have heq : M i j = fun q => ∫ p,
        z (GKEK.Phase.mk q p) * wM i j p ∂μp := by
      funext q
      apply integral_congr_ae
      filter_upwards with p
      simp [wM]
      ring
    exact heq ▸ h.1
  have hM_bound (i j : Fin d) :
      eLpNorm (M i j) 2 μq ≤
        ENNReal.ofReal Cvel * eLpNorm G 2 μQ * eLpNorm (wM i j) 2 μp := by
    have h := poissonTensor_weightedMomentL2 hz_prod (hwM_two i j)
    have heq : M i j = fun q => ∫ p,
        z (GKEK.Phase.mk q p) * wM i j p ∂μp := by
      funext q
      apply integral_congr_ae
      filter_upwards with p
      simp [wM]
      ring
    calc
      eLpNorm (M i j) 2 μq =
          eLpNorm (fun q => ∫ p,
            z (GKEK.Phase.mk q p) * wM i j p ∂μp) 2 μq := by rw [heq]
      _ ≤ eLpNorm (fun y : GKEK.Pos d × GKEK.Pos d =>
          z (GKEK.Phase.mk y.1 y.2)) 2 μprod * eLpNorm (wM i j) 2 μp := h.2
      _ ≤ ENNReal.ofReal Cvel * eLpNorm G 2 μQ * eLpNorm (wM i j) 2 μp := by
        rw [hzprod_norm]
        gcongr
  have hrprod_one : MemLp (fun y : GKEK.Pos d × GKEK.Pos d =>
      r (GKEK.Phase.mk y.1 y.2)) 1 μprod := by
    simpa [Function.comp_def, μprod, μq, μp, μQ, Q] using
      hr.comp_measurePreserving hMP
  have hrnorm_one : eLpNorm (fun y : GKEK.Pos d × GKEK.Pos d =>
      r (GKEK.Phase.mk y.1 y.2)) 1 μprod = eLpNorm r 1 μQ :=
    eLpNorm_comp_measurePreserving hr.aestronglyMeasurable hMP
  have hS_one (j : Fin d) : MemLp (S j) 1 μq ∧
      eLpNorm (S j) 1 μq ≤ eLpNorm r 1 μQ * eLpNorm (ζj j) (⊤ : ℝ≥0∞) μp := by
    have h := poissonTensor_weightedMomentL1 hrprod_one (hζj_top j)
    have heq : S j = fun q => ∫ p,
        r (GKEK.Phase.mk q p) * ζj j p ∂μp := by
      funext q
      rfl
    constructor
    · exact heq ▸ h.1
    · calc
        eLpNorm (S j) 1 μq =
            eLpNorm (fun q => ∫ p,
              r (GKEK.Phase.mk q p) * ζj j p ∂μp) 1 μq := by rw [heq]
        _ ≤ eLpNorm (fun y : GKEK.Pos d × GKEK.Pos d =>
            r (GKEK.Phase.mk y.1 y.2)) 1 μprod *
              eLpNorm (ζj j) (⊤ : ℝ≥0∞) μp := h.2
        _ = eLpNorm r 1 μQ * eLpNorm (ζj j) (⊤ : ℝ≥0∞) μp := by
          rw [hrnorm_one]
  have hr_two_prod (hr₂ : MemLp r 2 μQ) : MemLp
      (fun y : GKEK.Pos d × GKEK.Pos d => r (GKEK.Phase.mk y.1 y.2)) 2 μprod := by
    simpa [Function.comp_def, μprod, μq, μp, μQ, Q] using
      hr₂.comp_measurePreserving hMP
  have hrnorm_two (hr₂ : MemLp r 2 μQ) : eLpNorm
      (fun y : GKEK.Pos d × GKEK.Pos d => r (GKEK.Phase.mk y.1 y.2)) 2 μprod =
        eLpNorm r 2 μQ :=
    eLpNorm_comp_measurePreserving hr₂.aestronglyMeasurable hMP
  have hS_two (hr₂ : MemLp r 2 μQ) (j : Fin d) : MemLp (S j) 2 μq ∧
      eLpNorm (S j) 2 μq ≤ eLpNorm r 2 μQ * eLpNorm (ζj j) 2 μp := by
    have h := poissonTensor_weightedMomentL2 (hr_two_prod hr₂) (hζj_two j)
    have heq : S j = fun q => ∫ p,
        r (GKEK.Phase.mk q p) * ζj j p ∂μp := by
      funext q
      rfl
    constructor
    · exact heq ▸ h.1
    · calc
        eLpNorm (S j) 2 μq =
            eLpNorm (fun q => ∫ p,
              r (GKEK.Phase.mk q p) * ζj j p ∂μp) 2 μq := by rw [heq]
        _ ≤ eLpNorm (fun y : GKEK.Pos d × GKEK.Pos d =>
            r (GKEK.Phase.mk y.1 y.2)) 2 μprod * eLpNorm (ζj j) 2 μp := h.2
        _ = eLpNorm r 2 μQ * eLpNorm (ζj j) 2 μp := by
          rw [hrnorm_two hr₂]
  let T0 : Fin d → Fin d → GKEK.Pos d → ℝ := fun j i q =>
    ∫ p, G (GKEK.Phase.mk q p) i * ζj j p ∂μp
  let T1 : Fin d → Fin d → GKEK.Pos d → ℝ := fun j i q =>
    ∫ p, G (GKEK.Phase.mk q p) i * wM i j p ∂μp
  let T2 : Fin d → Fin d → GKEK.Pos d → ℝ := fun j i q =>
    ∫ p, G (GKEK.Phase.mk q p) i * wD j i p ∂μp
  have hT0 (j i : Fin d) : MemLp (T0 j i) 2 μq ∧
      eLpNorm (T0 j i) 2 μq ≤ eLpNorm G 2 μQ * eLpNorm (ζj j) 2 μp := by
    have h := poissonTensor_weightedMomentL2 (hGcoord_prod i) (hζj_two j)
    have heq : T0 j i = fun q => ∫ p,
        G (GKEK.Phase.mk q p) i * ζj j p ∂μp := rfl
    constructor
    · exact heq ▸ h.1
    · calc
        eLpNorm (T0 j i) 2 μq =
            eLpNorm (fun q => ∫ p,
              G (GKEK.Phase.mk q p) i * ζj j p ∂μp) 2 μq := by rw [heq]
        _ ≤ eLpNorm (fun y : GKEK.Pos d × GKEK.Pos d =>
            G (GKEK.Phase.mk y.1 y.2) i) 2 μprod * eLpNorm (ζj j) 2 μp := h.2
        _ ≤ eLpNorm G 2 μQ * eLpNorm (ζj j) 2 μp := by gcongr; exact hGcoord_norm i
  have hT1 (j i : Fin d) : MemLp (T1 j i) 2 μq ∧
      eLpNorm (T1 j i) 2 μq ≤ eLpNorm G 2 μQ * eLpNorm (wM i j) 2 μp := by
    have h := poissonTensor_weightedMomentL2 (hGcoord_prod i) (hwM_two i j)
    have heq : T1 j i = fun q => ∫ p,
        G (GKEK.Phase.mk q p) i * wM i j p ∂μp := rfl
    constructor
    · exact heq ▸ h.1
    · calc
        eLpNorm (T1 j i) 2 μq =
            eLpNorm (fun q => ∫ p,
              G (GKEK.Phase.mk q p) i * wM i j p ∂μp) 2 μq := by rw [heq]
        _ ≤ eLpNorm (fun y : GKEK.Pos d × GKEK.Pos d =>
            G (GKEK.Phase.mk y.1 y.2) i) 2 μprod * eLpNorm (wM i j) 2 μp := h.2
        _ ≤ eLpNorm G 2 μQ * eLpNorm (wM i j) 2 μp := by gcongr; exact hGcoord_norm i
  have hT2 (j i : Fin d) : MemLp (T2 j i) 2 μq ∧
      eLpNorm (T2 j i) 2 μq ≤ eLpNorm G 2 μQ * eLpNorm (wD j i) 2 μp := by
    have h := poissonTensor_weightedMomentL2 (hGcoord_prod i) (hwD_two j i)
    have heq : T2 j i = fun q => ∫ p,
        G (GKEK.Phase.mk q p) i * wD j i p ∂μp := rfl
    constructor
    · exact heq ▸ h.1
    · calc
        eLpNorm (T2 j i) 2 μq =
            eLpNorm (fun q => ∫ p,
              G (GKEK.Phase.mk q p) i * wD j i p ∂μp) 2 μq := by rw [heq]
        _ ≤ eLpNorm (fun y : GKEK.Pos d × GKEK.Pos d =>
            G (GKEK.Phase.mk y.1 y.2) i) 2 μprod * eLpNorm (wD j i) 2 μp := h.2
        _ ≤ eLpNorm G 2 μQ * eLpNorm (wD j i) 2 μp := by gcongr; exact hGcoord_norm i
  have hgradUi_mem (i : Fin d) : MemLp (fun q : GKEK.Pos d => gradient U q i)
      (⊤ : ℝ≥0∞) μq := poissonTensor_memLp_coord hgradU_top i
  have hgradUi_bound (i : Fin d) : ∀ᵐ q ∂μq,
      ‖gradient U q i‖ ≤ Ubound := by
    filter_upwards [hUgrad] with q hq
    exact (PiLp.norm_apply_le (gradient U q) i).trans hq
  have hgradUi_norm (i : Fin d) :
      eLpNorm (fun q : GKEK.Pos d => gradient U q i) (⊤ : ℝ≥0∞) μq ≤
        ENNReal.ofReal Ubound := by
    rw [eLpNorm_exponent_top (hgradUi_mem i).aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound (hgradUi_bound i)
  let nTerm : Fin d → Fin d → GKEK.Pos d → ℝ := fun j i q =>
    gradient U q i * T0 j i q + (γ * T1 j i q + (γ * ε) * T2 j i q)
  let nTerm0 : Fin d → Fin d → GKEK.Pos d → ℝ := fun j i q =>
    gradient U q i * T0 j i q
  let nTerm1 : Fin d → Fin d → GKEK.Pos d → ℝ := fun j i q => γ * T1 j i q
  let nTerm2 : Fin d → Fin d → GKEK.Pos d → ℝ := fun j i q => (γ * ε) * T2 j i q
  have hnTerm_mem (j i : Fin d) : MemLp (nTerm j i) 2 μq := by
    have h0 : MemLp (nTerm0 j i) 2 μq :=
      (hgradUi_mem i).mul (hT0 j i).1
    have h1 : MemLp (fun q => γ * T1 j i q) 2 μq := (hT1 j i).1.const_mul γ
    have h2 : MemLp (fun q => (γ * ε) * T2 j i q) 2 μq :=
      (hT2 j i).1.const_mul (γ * ε)
    have hfun : nTerm j i = nTerm0 j i + (nTerm1 j i + nTerm2 j i) := by
      funext q
      simp [nTerm, nTerm0, nTerm1, nTerm2]
    rw [hfun]
    exact h0.add (h1.add h2)
  have hgamma_norm : ENNReal.ofReal |γ| = ENNReal.ofReal γ := by
    rw [abs_of_nonneg hγ.le]
  have hgammaEps_le : ENNReal.ofReal (γ * ε) ≤ ENNReal.ofReal γ := by
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_of_le_one_right hγ.le hε_le
  have hnTerm_bound (j i : Fin d) :
      eLpNorm (nTerm j i) 2 μq ≤ eLpNorm G 2 μQ *
        (ENNReal.ofReal Ubound * eLpNorm (ζj j) 2 μp +
          ENNReal.ofReal γ * eLpNorm (wM i j) 2 μp +
          ENNReal.ofReal γ * eLpNorm (wD j i) 2 μp) := by
    have h0 : eLpNorm (fun q => gradient U q i * T0 j i q) 2 μq ≤
        eLpNorm (fun q => gradient U q i) (⊤ : ℝ≥0∞) μq *
          eLpNorm (T0 j i) 2 μq := by
      simpa using eLpNorm_le_eLpNorm_mul_eLpNorm (p := ⊤) (q := 2) (r := 2)
        (· * ·) 1 continuous_mul (hgradUi_mem i).aestronglyMeasurable
        (hT0 j i).1.aestronglyMeasurable (by
          filter_upwards with q
          simp)
    have h1 : eLpNorm (fun q => γ * T1 j i q) 2 μq =
        ENNReal.ofReal γ * eLpNorm (T1 j i) 2 μq := by
      have hfun : (fun q => γ * T1 j i q) = γ • T1 j i := by
        funext q
        exact (smul_eq_mul γ (T1 j i q)).symm
      rw [hfun, eLpNorm_const_smul, Real.eNorm_eq_ofReal hγ.le]
    have h2 : eLpNorm (fun q => (γ * ε) * T2 j i q) 2 μq =
        ENNReal.ofReal (γ * ε) * eLpNorm (T2 j i) 2 μq := by
      have hfun : (fun q => (γ * ε) * T2 j i q) = (γ * ε) • T2 j i := by
        funext q
        exact (smul_eq_mul (γ * ε) (T2 j i q)).symm
      rw [hfun, eLpNorm_const_smul,
        Real.eNorm_eq_ofReal (mul_nonneg hγ.le hε.le)]
    have h0' : eLpNorm (nTerm0 j i) 2 μq ≤
        ENNReal.ofReal Ubound * (eLpNorm G 2 μQ * eLpNorm (ζj j) 2 μp) := by
      calc
        eLpNorm (nTerm0 j i) 2 μq ≤
            eLpNorm (fun q => gradient U q i) (⊤ : ℝ≥0∞) μq *
              eLpNorm (T0 j i) 2 μq := h0
        _ ≤ ENNReal.ofReal Ubound * (eLpNorm G 2 μQ * eLpNorm (ζj j) 2 μp) := by
          gcongr
          · exact hgradUi_norm i
          · exact (hT0 j i).2
    have h1' : eLpNorm (nTerm1 j i) 2 μq ≤
        ENNReal.ofReal γ * (eLpNorm G 2 μQ * eLpNorm (wM i j) 2 μp) := by
      calc
        eLpNorm (nTerm1 j i) 2 μq =
            ENNReal.ofReal γ * eLpNorm (T1 j i) 2 μq := by simpa [nTerm1] using h1
        _ ≤ ENNReal.ofReal γ * (eLpNorm G 2 μQ * eLpNorm (wM i j) 2 μp) := by
          gcongr
          exact (hT1 j i).2
    have h2' : eLpNorm (nTerm2 j i) 2 μq ≤
        ENNReal.ofReal γ * (eLpNorm G 2 μQ * eLpNorm (wD j i) 2 μp) := by
      calc
        eLpNorm (nTerm2 j i) 2 μq =
            ENNReal.ofReal (γ * ε) * eLpNorm (T2 j i) 2 μq := by simpa [nTerm2] using h2
        _ ≤ ENNReal.ofReal γ * (eLpNorm G 2 μQ * eLpNorm (wD j i) 2 μp) := by
          exact mul_le_mul hgammaEps_le ((hT2 j i).2)
            (by positivity) (by positivity)
    have htri : eLpNorm (nTerm j i) 2 μq ≤
        eLpNorm (nTerm0 j i) 2 μq +
          (eLpNorm (nTerm1 j i) 2 μq + eLpNorm (nTerm2 j i) 2 μq) := by
      rw [show nTerm j i = nTerm0 j i + (nTerm1 j i + nTerm2 j i) by
        funext q; simp [nTerm, nTerm0, nTerm1, nTerm2]]
      calc
        eLpNorm (nTerm0 j i + (nTerm1 j i + nTerm2 j i)) 2 μq ≤
            eLpNorm (nTerm0 j i) 2 μq + eLpNorm (nTerm1 j i + nTerm2 j i) 2 μq :=
              eLpNorm_add_le (f := nTerm0 j i) (g := nTerm1 j i + nTerm2 j i)
                (p := (2 : ℝ≥0∞)) (by norm_num)
        _ ≤ _ := by
          gcongr
          exact eLpNorm_add_le (f := nTerm1 j i) (g := nTerm2 j i)
            (p := (2 : ℝ≥0∞)) (by norm_num)
    calc
      eLpNorm (nTerm j i) 2 μq ≤
          eLpNorm (fun q => gradient U q i * T0 j i q) 2 μq +
            eLpNorm (fun q => γ * T1 j i q) 2 μq +
            eLpNorm (fun q => (γ * ε) * T2 j i q) 2 μq := by
              simpa [nTerm0, nTerm1, nTerm2, add_assoc] using htri
      _ ≤ ENNReal.ofReal Ubound * (eLpNorm G 2 μQ * eLpNorm (ζj j) 2 μp) +
            ENNReal.ofReal γ * (eLpNorm G 2 μQ * eLpNorm (wM i j) 2 μp) +
            ENNReal.ofReal γ * (eLpNorm G 2 μQ * eLpNorm (wD j i) 2 μp) := by
              gcongr
      _ = eLpNorm G 2 μQ *
          (ENNReal.ofReal Ubound * eLpNorm (ζj j) 2 μp +
            ENNReal.ofReal γ * eLpNorm (wM i j) 2 μp +
            ENNReal.ofReal γ * eLpNorm (wD j i) 2 μp) := by ring
  have hN_rep (j : Fin d) : N j =ᵐ[μq] fun q => ∑ i : Fin d, nTerm j i q := by
    filter_upwards [hGprod.ae_memLp_prod_right] with q hGq
    have hGqi (i : Fin d) : MemLp (fun p : GKEK.Pos d => G (GKEK.Phase.mk q p) i)
        2 μp := poissonTensor_memLp_coord hGq i
    have hA (i : Fin d) : Integrable
        (fun p : GKEK.Pos d => G (GKEK.Phase.mk q p) i * ζj j p) μp :=
      memLp_one_iff_integrable.mp ((hGqi i).mul (hζj_two j))
    have hB (i : Fin d) : Integrable
        (fun p : GKEK.Pos d => G (GKEK.Phase.mk q p) i * wM i j p) μp :=
      memLp_one_iff_integrable.mp ((hGqi i).mul (hwM_two i j))
    have hC (i : Fin d) : Integrable
        (fun p : GKEK.Pos d => G (GKEK.Phase.mk q p) i * wD j i p) μp :=
      memLp_one_iff_integrable.mp ((hGqi i).mul (hwD_two j i))
    let term : Fin d → GKEK.Pos d → ℝ := fun i p =>
      gradient U q i * (G (GKEK.Phase.mk q p) i * ζj j p) +
        (γ * (G (GKEK.Phase.mk q p) i * wM i j p) +
        (γ * ε) * (G (GKEK.Phase.mk q p) i * wD j i p))
    have hterm_int (i : Fin d) : Integrable (term i) μp := by
      have h0 : Integrable (fun p => gradient U q i *
          (G (GKEK.Phase.mk q p) i * ζj j p)) μp := by
        simpa [mul_comm] using (hA i).const_mul (gradient U q i)
      have h1 : Integrable (fun p => γ *
          (G (GKEK.Phase.mk q p) i * wM i j p)) μp := (hB i).const_mul γ
      have h2 : Integrable (fun p => (γ * ε) *
          (G (GKEK.Phase.mk q p) i * wD j i p)) μp := (hC i).const_mul (γ * ε)
      change Integrable (fun p =>
        gradient U q i * (G (GKEK.Phase.mk q p) i * ζj j p) +
          (γ * (G (GKEK.Phase.mk q p) i * wM i j p) +
            (γ * ε) * (G (GKEK.Phase.mk q p) i * wD j i p))) μp
      exact h0.add (h1.add h2)
    have hpoint (p : GKEK.Pos d) :
        inner ℝ (ζj j p • (gradient U q + γ • p) +
          (γ * ε) • gradient (ζj j) p) (G (GKEK.Phase.mk q p)) =
          ∑ i : Fin d, term i p := by
      rw [poissonTensor_inner_pos_eq_sum]
      apply Finset.sum_congr rfl
      intro i hi
      simp [term, wM, wD]
      ring
    have hterm_integral (i : Fin d) :
        ∫ p, term i p ∂μp = nTerm j i q := by
      have h0 : Integrable (fun p => gradient U q i *
          (G (GKEK.Phase.mk q p) i * ζj j p)) μp := by
        simpa [mul_comm] using (hA i).const_mul (gradient U q i)
      have h1 : Integrable (fun p => γ *
          (G (GKEK.Phase.mk q p) i * wM i j p)) μp := (hB i).const_mul γ
      have h2 : Integrable (fun p => (γ * ε) *
          (G (GKEK.Phase.mk q p) i * wD j i p)) μp := (hC i).const_mul (γ * ε)
      let f0 : GKEK.Pos d → ℝ := fun p =>
        gradient U q i * (G (GKEK.Phase.mk q p) i * ζj j p)
      let f1 : GKEK.Pos d → ℝ := fun p =>
        γ * (G (GKEK.Phase.mk q p) i * wM i j p)
      let f2 : GKEK.Pos d → ℝ := fun p =>
        (γ * ε) * (G (GKEK.Phase.mk q p) i * wD j i p)
      have htermfun : term i = f0 + (f1 + f2) := by
        funext p
        simp [term, f0, f1, f2]
      have hsplit0 : ∫ p, f0 p + (f1 p + f2 p) ∂μp =
          (∫ p, f0 p ∂μp) + ∫ p, (f1 p + f2 p) ∂μp :=
        integral_add h0 (h1.add h2)
      have hsplit1 : ∫ p, f1 p + f2 p ∂μp =
          (∫ p, f1 p ∂μp) + ∫ p, f2 p ∂μp := integral_add h1 h2
      calc
        ∫ p, term i p ∂μp = ∫ p, f0 p + (f1 p + f2 p) ∂μp := by
          apply integral_congr_ae
          filter_upwards with p
          simp [term, f0, f1, f2]
        _ = (∫ p, f0 p ∂μp) +
            ((∫ p, f1 p ∂μp) + ∫ p, f2 p ∂μp) := by
              calc
                ∫ p, (f0 + (f1 + f2)) p ∂μp =
                    (∫ p, f0 p ∂μp) + ∫ p, (f1 p + f2 p) ∂μp := by
                      exact hsplit0
                _ = _ := by rw [hsplit1]
        _ = nTerm j i q := by
          simp only [f0, f1, f2, nTerm, T0, T1, T2, integral_const_mul]
    calc
      N j q = ∫ p, ∑ i : Fin d, term i p ∂μp := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall hpoint
      _ = ∑ i : Fin d, ∫ p, term i p ∂μp := by
        simpa using (integral_finsetSum Finset.univ (fun i hi => hterm_int i))
      _ = ∑ i : Fin d, nTerm j i q := by
        exact Finset.sum_congr rfl (fun i hi => hterm_integral i)
  have hN_mem (j : Fin d) : MemLp (N j) 2 μq := by
    have hsum : MemLp (fun q : GKEK.Pos d => ∑ i : Fin d, nTerm j i q) 2 μq :=
      memLp_finsetSum Finset.univ (fun i hi => hnTerm_mem j i)
    exact (memLp_congr_ae (hN_rep j)).2 hsum
  have hN_bound (j : Fin d) : eLpNorm (N j) 2 μq ≤
      eLpNorm G 2 μQ * ∑ i : Fin d,
        (ENNReal.ofReal Ubound * eLpNorm (ζj j) 2 μp +
          ENNReal.ofReal γ * eLpNorm (wM i j) 2 μp +
          ENNReal.ofReal γ * eLpNorm (wD j i) 2 μp) := by
    calc
      eLpNorm (N j) 2 μq =
          eLpNorm (fun q : GKEK.Pos d => ∑ i : Fin d, nTerm j i q) 2 μq :=
            eLpNorm_congr_ae (hN_rep j)
      _ ≤ ∑ i : Fin d, eLpNorm (nTerm j i) 2 μq := by
        have hsum_fun : (fun q : GKEK.Pos d => ∑ i : Fin d, nTerm j i q) =
            ∑ i : Fin d, nTerm j i := by
          funext q
          simp
        have hsum_norm : eLpNorm (∑ i : Fin d, nTerm j i) 2 μq ≤
            ∑ i : Fin d, eLpNorm (nTerm j i) 2 μq := by
          simpa using (eLpNorm_sum_le (s := Finset.univ)
            (f := fun i => nTerm j i) (p := (2 : ℝ≥0∞)) (by norm_num))
        rw [hsum_fun]
        exact hsum_norm
      _ ≤ ∑ i : Fin d, eLpNorm G 2 μQ *
          (ENNReal.ofReal Ubound * eLpNorm (ζj j) 2 μp +
            ENNReal.ofReal γ * eLpNorm (wM i j) 2 μp +
            ENNReal.ofReal γ * eLpNorm (wD j i) 2 μp) :=
              Finset.sum_le_sum fun i hi => hnTerm_bound j i
      _ = eLpNorm G 2 μQ * ∑ i : Fin d,
          (ENNReal.ofReal Ubound * eLpNorm (ζj j) 2 μp +
            ENNReal.ofReal γ * eLpNorm (wM i j) 2 μp +
            ENNReal.ofReal γ * eLpNorm (wD j i) 2 μp) := by
              rw [Finset.mul_sum]
  have hM_total : ∑ j : Fin d, ∑ i : Fin d, eLpNorm (M i j) 2 μq ≤
      eLpNorm G 2 μQ * CM := by
    calc
      _ ≤ ∑ j : Fin d, ∑ i : Fin d,
          eLpNorm G 2 μQ * (ENNReal.ofReal Cvel * eLpNorm (wM i j) 2 μp) := by
            apply Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun i hi => ?_
            calc
              eLpNorm (M i j) 2 μq ≤
                  ENNReal.ofReal Cvel * eLpNorm G 2 μQ * eLpNorm (wM i j) 2 μp :=
                    hM_bound i j
              _ = eLpNorm G 2 μQ *
                  (ENNReal.ofReal Cvel * eLpNorm (wM i j) 2 μp) := by ring
      _ = eLpNorm G 2 μQ * CM := by
        dsimp [CM]
        calc
          ∑ j : Fin d, ∑ i : Fin d,
              eLpNorm G 2 μQ * (ENNReal.ofReal Cvel * eLpNorm (wM i j) 2 μp) =
              ∑ j : Fin d, eLpNorm G 2 μQ *
                ∑ i : Fin d, ENNReal.ofReal Cvel * eLpNorm (wM i j) 2 μp := by
                  apply Finset.sum_congr rfl
                  intro j hj
                  exact (Finset.mul_sum Finset.univ
                    (fun i : Fin d => ENNReal.ofReal Cvel * eLpNorm (wM i j) 2 μp)
                    (eLpNorm G 2 μQ)).symm
          _ = eLpNorm G 2 μQ *
              ∑ j : Fin d, ∑ i : Fin d,
                ENNReal.ofReal Cvel * eLpNorm (wM i j) 2 μp :=
                  (Finset.mul_sum Finset.univ
                    (fun j : Fin d => ∑ i : Fin d,
                      ENNReal.ofReal Cvel * eLpNorm (wM i j) 2 μp)
                    (eLpNorm G 2 μQ)).symm
  have hN_total : ∑ j : Fin d, eLpNorm (N j) 2 μq ≤
      eLpNorm G 2 μQ * CN := by
    calc
      _ ≤ ∑ j : Fin d, eLpNorm G 2 μQ * ∑ i : Fin d,
          (ENNReal.ofReal Ubound * eLpNorm (ζj j) 2 μp +
            ENNReal.ofReal γ * eLpNorm (wM i j) 2 μp +
            ENNReal.ofReal γ * eLpNorm (wD j i) 2 μp) :=
              Finset.sum_le_sum fun j hj => hN_bound j
      _ = eLpNorm G 2 μQ * CN := by
        dsimp [CN]
        exact (Finset.mul_sum Finset.univ
          (fun j : Fin d => ∑ i : Fin d,
            (ENNReal.ofReal Ubound * eLpNorm (ζj j) 2 μp +
              ENNReal.ofReal γ * eLpNorm (wM i j) 2 μp +
              ENNReal.ofReal γ * eLpNorm (wD j i) 2 μp))
          (eLpNorm G 2 μQ)).symm
  have hS1_total : ∑ j : Fin d, eLpNorm (S j) 1 μq ≤
      eLpNorm r 1 μQ * CS1 := by
    calc
      _ ≤ ∑ j : Fin d, eLpNorm r 1 μQ * eLpNorm (ζj j) (⊤ : ℝ≥0∞) μp :=
        Finset.sum_le_sum fun j hj => (hS_one j).2
      _ = eLpNorm r 1 μQ * CS1 := by
        dsimp [CS1]
        exact (Finset.mul_sum Finset.univ
          (fun j : Fin d => eLpNorm (ζj j) (⊤ : ℝ≥0∞) μp)
          (eLpNorm r 1 μQ)).symm
  have hCS1_le : CS1 ≤ Ctotal := by
    dsimp [Ctotal]
    rw [show CM + CN + CS1 + CS2 = CS1 + (CM + CN + CS2) by ring]
    exact le_add_of_nonneg_right (by positivity)
  have hCS2_le : CS2 ≤ Ctotal := by
    dsimp [Ctotal]
    rw [show CM + CN + CS1 + CS2 = CS2 + (CM + CN + CS1) by ring]
    exact le_add_of_nonneg_right (by positivity)
  have hCM_CN_le : CM + CN ≤ Ctotal := by
    dsimp [Ctotal]
    exact le_add_right (le_add_right (le_refl (CM + CN)))
  have hMN_total :
      (∑ j : Fin d, ∑ i : Fin d, eLpNorm (M i j) 2 μq) +
        ∑ j : Fin d, eLpNorm (N j) 2 μq ≤
          ENNReal.ofReal C_Q * eLpNorm G 2 μQ := by
    calc
      _ ≤ eLpNorm G 2 μQ * CM + eLpNorm G 2 μQ * CN := add_le_add hM_total hN_total
      _ = eLpNorm G 2 μQ * (CM + CN) := by rw [mul_add]
      _ ≤ eLpNorm G 2 μQ * Ctotal := by gcongr
      _ = ENNReal.ofReal C_Q * eLpNorm G 2 μQ := by rw [hC_Q_eq]; ring
  have hS2_total (hr₂ : MemLp r 2 μQ) :
      ∑ j : Fin d, eLpNorm (S j) 2 μq ≤ eLpNorm r 2 μQ * CS2 := by
    calc
      _ ≤ ∑ j : Fin d, eLpNorm r 2 μQ * eLpNorm (ζj j) 2 μp :=
        Finset.sum_le_sum fun j hj => (hS_two hr₂ j).2
      _ = eLpNorm r 2 μQ * CS2 := by
        dsimp [CS2]
        rw [← Finset.mul_sum]
  have hS2_final (hr₂ : MemLp r 2 μQ) :
      ∑ j : Fin d, eLpNorm (S j) 2 μq ≤ ENNReal.ofReal C_Q * eLpNorm r 2 μQ := by
    calc
      _ ≤ eLpNorm r 2 μQ * CS2 := hS2_total hr₂
      _ ≤ eLpNorm r 2 μQ * Ctotal := by gcongr
      _ = ENNReal.ofReal C_Q * eLpNorm r 2 μQ := by rw [hC_Q_eq]; ring
  refine ⟨hMN_total, ?_⟩
  constructor
  · calc
      _ ≤ eLpNorm r 1 μQ * CS1 := hS1_total
      _ ≤ eLpNorm r 1 μQ * Ctotal := by gcongr
      _ = ENNReal.ofReal C_Q * eLpNorm r 1 μQ := by rw [hC_Q_eq]; ring
  · intro hr₂
    exact hS2_final hr₂


end GKEK.Internal.Wells

end
