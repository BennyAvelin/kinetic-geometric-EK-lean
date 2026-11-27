/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Helper.Wells.BcEqZCubePoincareScaling
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.Data.ENNReal.Holder

/-!
# Momentum fluctuation estimate

The weighted momentum average differs from the ordinary cube mean by a controlled L² term (the
momentum fluctuation bound with its side-length factor). -/

@[expose] public noncomputable section

open ENNReal Filter MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal ContDiff

set_option linter.style.haveILetI false

namespace GKEK.Internal.Wells

local instance instBcEqZHolderTripleTwoTwoOne : HolderTriple (2 : ℝ≥0∞) 2 1 :=
  ⟨by simpa using ENNReal.inv_two_add_inv_two⟩

private theorem bcZ_eNorm_integral_mul_le_eLpNorm_two {β : Type*} [MeasurableSpace β]
    {ν : Measure β} {f ψ : β → ℝ} (hf : MemLp f 2 ν) (hψ : MemLp ψ 2 ν) :
    ‖∫ x, f x * ψ x ∂ν‖ₑ ≤ eLpNorm f 2 ν * eLpNorm ψ 2 ν := by
  have hmul : MemLp (fun x => f x * ψ x) 1 ν := hf.mul hψ
  have hmulInt : Integrable (fun x => f x * ψ x) ν := memLp_one_iff_integrable.mp hmul
  calc
    ‖∫ x, f x * ψ x ∂ν‖ₑ ≤ ∫⁻ x, ‖f x * ψ x‖ₑ ∂ν := eNorm_integral_le_lintegral_eNorm _
    _ = eLpNorm (fun x => f x * ψ x) 1 ν :=
      (eLpNorm_one_eq_lintegral_eNorm hmulInt.aestronglyMeasurable).symm
    _ ≤ (1 : ℝ≥0∞) * eLpNorm f 2 ν * eLpNorm ψ 2 ν := by
      exact eLpNorm_le_eLpNorm_mul_eLpNorm (fun x y : ℝ => x * y) 1 continuous_mul
        hf.aestronglyMeasurable hψ.aestronglyMeasurable
        (Eventually.of_forall fun _ => by simp)
    _ = eLpNorm f 2 ν * eLpNorm ψ 2 ν := by simp

private theorem bcZ_weightedMomentL2 {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {F : α × β → ℝ} {ψ : β → ℝ}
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
    change eLpNorm (fun q => eLpNorm (fun p => F (q, p)) 2 ν) 2 μ < ⊤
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
    exact bcZ_eNorm_integral_mul_le_eLpNorm_two hq hψ
  have hmomentLp : MemLp moment 2 μ := hmajorantLp.of_le_eNorm hmoment hbound
  refine ⟨hmomentLp, ?_⟩
  calc
    eLpNorm moment 2 μ ≤ eLpNorm (fun q => sectionNorm q * eLpNorm ψ 2 ν) 2 μ :=
      eLpNorm_mono_eNorm_ae hmoment hbound
    _ = eLpNorm ψ 2 ν * eLpNorm sectionNorm 2 μ := by
      rw [show (fun q => sectionNorm q * eLpNorm ψ 2 ν) =
        fun q => eLpNorm ψ 2 ν * sectionNorm q from by funext q; exact mul_comm _ _]
      rw [eLpNorm_const_mul_ennreal hsectionNorm]
    _ = eLpNorm F 2 (μ.prod ν) * eLpNorm ψ 2 ν := by
      rw [← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hF.aestronglyMeasurable]
      ring

private theorem bcZ_eLpNorm_prod_bound {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] {μ : Measure α} {ν : Measure β} [SFinite ν]
    {F : α × β → ℝ} {H : α × β → E}
    (hF : MemLp F 2 (μ.prod ν)) (hH : MemLp H 2 (μ.prod ν))
    (C : ℝ≥0∞)
    (hbound : ∀ᵐ q ∂μ,
      eLpNorm (fun p => F (q, p)) 2 ν ≤ C * eLpNorm (fun p => H (q, p)) 2 ν) :
    eLpNorm F 2 (μ.prod ν) ≤ C * eLpNorm H 2 (μ.prod ν) := by
  let nF : α → ℝ≥0∞ := fun q => eLpNorm (fun p => F (q, p)) 2 ν
  let nH : α → ℝ≥0∞ := fun q => eLpNorm (fun p => H (q, p)) 2 ν
  have hnF : AEStronglyMeasurable nF μ := hF.aestronglyMeasurable.eLpNorm_prod_right
  have hnH : AEStronglyMeasurable nH μ := hH.aestronglyMeasurable.eLpNorm_prod_right
  calc
    eLpNorm F 2 (μ.prod ν) = eLpNorm nF 2 μ :=
      TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hF.aestronglyMeasurable
    _ ≤ eLpNorm (fun q => C * nH q) 2 μ := by
      exact eLpNorm_mono_eNorm_ae hnF hbound
    _ = C * eLpNorm nH 2 μ := eLpNorm_const_mul_ennreal hnH
    _ = C * eLpNorm H 2 (μ.prod ν) := by
      rw [← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hH.aestronglyMeasurable]

private theorem bcZ_cube_bounded {d : ℕ} (c : GKEK.Pos d) (L : ℝ) (_hL : 0 < L)
    (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < L / 2}) : Bornology.IsBounded Q := by
  let ePos : GKEK.Pos d ≃ₜ (Fin d → ℝ) := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  let B : Set (Fin d → ℝ) :=
    {x | ∀ i : Fin d, x i ∈ Set.Icc (c i - L / 2) (c i + L / 2)}
  have hB : IsCompact B := by
    simpa [B, Set.mem_Icc] using
      (isCompact_pi_infinite fun i : Fin d =>
        (isCompact_Icc : IsCompact (Set.Icc (c i - L / 2) (c i + L / 2))))
  have hBpos : IsCompact (ePos ⁻¹' B) := ePos.isCompact_preimage.mpr hB
  have hQB : Q ⊆ ePos ⁻¹' B := by
    rw [hQ]
    intro x hx
    change ∀ i : Fin d, x.ofLp i ∈ Set.Icc (c i - L / 2) (c i + L / 2)
    intro i
    have hi := hx i
    rw [abs_sub_lt_iff] at hi
    exact ⟨by linarith, by linarith⟩
  exact hBpos.isBounded.subset hQB

private theorem bcZ_cube_volume {d : ℕ} (c : GKEK.Pos d) (L : ℝ) (hL : 0 < L)
    (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < L / 2}) :
    volume Q = ENNReal.ofReal (L ^ d) := by
  rw [hQ]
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
      constructor
      · rintro ⟨h₁, h₂⟩
        constructor <;> linarith
      · rintro ⟨h₁, h₂⟩
        constructor <;> linarith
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

private theorem bcZ_isCompact_of_closed_bounded {d : ℕ} {s : Set (GKEK.Pos d)}
    (hs : IsClosed s) (hb : Bornology.IsBounded s) : IsCompact s := by
  letI instBcEqZProperPosition : ProperSpace (GKEK.Pos d) :=
    FiniteDimensional.proper_rclike ℝ (GKEK.Pos d)
  exact Metric.isCompact_of_isClosed_isBounded hs hb

private theorem bcZ_integral_eq_integral_of_tsupport_subset {E : Type*}
    [MeasurableSpace E] [TopologicalSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {f : E → ℝ} {μ : Measure E} (hs : MeasurableSet s)
    (hfi : Integrable f μ) (hfs : tsupport f ⊆ s) :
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

private def bcZUnitCube (d : ℕ) : Set (GKEK.Pos d) :=
  {x | ∀ i : Fin d, |x i| < (1 : ℝ) / 2}

private theorem bcZ_unitCube_open (d : ℕ) : IsOpen (bcZUnitCube d) := by
  classical
  rw [show bcZUnitCube d = ⋂ i : Fin d,
      (fun x : GKEK.Pos d => x i) ⁻¹' Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) by
    ext x
    simp [bcZUnitCube, abs_lt]]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (by fun_prop)

private theorem bcZ_affine_cube_image {d : ℕ} (c : GKEK.Pos d) (L : ℝ) (hL : 0 < L) :
    (fun x : GKEK.Pos d => L • x + c) '' bcZUnitCube d =
      {p | ∀ i : Fin d, |p i - c i| < L / 2} := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    have hi := hx i
    have hcoord : (L • x + c) i - c i = L * x i := by simp
    rw [hcoord, abs_mul, abs_of_pos hL]
    nlinarith [mul_lt_mul_of_pos_left hi hL]
  · intro hp
    refine ⟨L⁻¹ • (p - c), ?_, ?_⟩
    · intro i
      have hi := hp i
      have hmul := mul_lt_mul_of_pos_left hi (inv_pos.mpr hL)
      have hcoord : (L⁻¹ • (p - c)) i = L⁻¹ * (p i - c i) := by simp
      rw [hcoord, abs_mul, abs_of_pos (inv_pos.mpr hL)]
      calc
        L⁻¹ * |p i - c i| < L⁻¹ * (L / 2) := hmul
        _ = 1 / 2 := by field_simp [ne_of_gt hL]
    · ext i
      simp [smul_smul, mul_inv_cancel₀ (ne_of_gt hL), sub_add_cancel]

private theorem bcZ_affine_cube_substitution {d : ℕ} (c : GKEK.Pos d) (L : ℝ)
    (hL : 0 < L) (g : GKEK.Pos d → ℝ) :
    ∫ p in {p | ∀ i : Fin d, |p i - c i| < L / 2}, g p ∂volume =
      L ^ d * ∫ x in bcZUnitCube d, g (L • x + c) ∂volume := by
  let f : GKEK.Pos d → GKEK.Pos d := fun x => L • x + c
  let D : GKEK.Pos d → GKEK.Pos d →L[ℝ] GKEK.Pos d :=
    fun _ => L • ContinuousLinearMap.id ℝ (GKEK.Pos d)
  have hD (x : GKEK.Pos d) : HasFDerivAt f (D x) x := by
    simpa [f, D] using (hasFDerivAt_id x).const_smul L |>.add_const c
  have hinj : Set.InjOn f (bcZUnitCube d) := by
    intro x hx y hy hxy
    have hxy' := congrArg (fun z : GKEK.Pos d => L⁻¹ • (z - c)) hxy
    simpa [f, smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt hL)] using hxy'
  have hdet0 : |(L • ContinuousLinearMap.id ℝ (GKEK.Pos d)).det| = L ^ d := by
    change |LinearMap.det ((L • ContinuousLinearMap.id ℝ (GKEK.Pos d)).toLinearMap)| = L ^ d
    rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, finrank_euclideanSpace]
    rw [show (ContinuousLinearMap.id ℝ (GKEK.Pos d)).toLinearMap = LinearMap.id from rfl,
      LinearMap.det_id, mul_one, Fintype.card_fin, abs_of_pos (pow_pos hL d)]
  have hdet (x : GKEK.Pos d) : |(D x).det| = L ^ d := by simpa [D] using hdet0
  rw [show {p : GKEK.Pos d | ∀ i : Fin d, |p i - c i| < L / 2} =
      f '' bcZUnitCube d from (bcZ_affine_cube_image c L hL).symm]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume
    (bcZ_unitCube_open d).measurableSet (fun x hx => (hD x).hasFDerivWithinAt) hinj g]
  simp_rw [hdet, smul_eq_mul]
  rw [integral_const_mul]

set_option linter.style.haveILetI false in
/-- The L² momentum fluctuation about a fixed smooth unit-integral bump is controlled by the
momentum gradient, with the momentum side length displayed (the momentum fluctuation bound with its
side-length factor). -/
theorem bc_momentum_fluctuation {d : ℕ} (hd : 0 < d) (c_q c_p : GKEK.Pos d)
    (ℓ_q ℓ_p : ℝ) (hℓq : 0 < ℓ_q) (hℓp : 0 < ℓ_p)
    (Qq Qp : Set (GKEK.Pos d))
    (hQq : Qq = {q | ∀ i : Fin d, |q i - c_q i| < ℓ_q / 2})
    (hQp : Qp = {p | ∀ i : Fin d, |p i - c_p i| < ℓ_p / 2})
    (hQq_open : IsOpen Qq) (hQp_open : IsOpen Qp)
    (u : GKEK.Pos d × GKEK.Pos d → ℝ) (G : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d)
    (hu : MemLp u (2 : ℝ≥0∞) (volume.restrict (Qq ×ˢ Qp)))
    (hG : MemLp G (2 : ℝ≥0∞) (volume.restrict (Qq ×ˢ Qp)))
    (hweak : ∀ j : Fin d,
      TauCeti.HasWeakLineDerivOn volume ⟨Qq ×ˢ Qp, hQq_open.prod hQp_open⟩ u
        (fun z => inner ℝ (G z) (EuclideanSpace.single j 1))
        ((0 : GKEK.Pos d), EuclideanSpace.single j 1))
    (ζstar : GKEK.Pos d → ℝ) (hζstar_smooth : ContDiff ℝ ∞ ζstar)
    (hζstar_support : tsupport ζstar ⊆
      {p : GKEK.Pos d | ∀ i : Fin d, |p i| < 1 / 2})
    (hζstar_unit : ∫ p, ζstar p ∂volume = 1) :
    let ζ : GKEK.Pos d → ℝ := fun p =>
      (1 / ℓ_p) ^ d * ζstar ((1 / ℓ_p) • (p - c_p))
    let a : GKEK.Pos d → ℝ := fun q => ∫ p in Qp, u (q, p) * ζ p ∂volume
    let z : GKEK.Pos d × GKEK.Pos d → ℝ := fun x => u x - a x.1
    MemLp a (2 : ℝ≥0∞) (volume.restrict Qq) ∧
      eLpNorm z 2 (volume.restrict (Qq ×ˢ Qp)) ≤
        ENNReal.ofReal (Real.sqrt (d : ℝ)) * (1 + eLpNorm ζstar 2 volume) *
          ENNReal.ofReal ℓ_p * eLpNorm G 2 (volume.restrict (Qq ×ˢ Qp)) := by
  classical
  let μq : Measure (GKEK.Pos d) := volume.restrict Qq
  let μp : Measure (GKEK.Pos d) := volume.restrict Qp
  let μprod : Measure (GKEK.Pos d × GKEK.Pos d) := μq.prod μp
  let Qstar : Set (GKEK.Pos d) := bcZUnitCube d
  let ζ : GKEK.Pos d → ℝ := fun p =>
    (1 / ℓ_p) ^ d * ζstar ((1 / ℓ_p) • (p - c_p))
  let a : GKEK.Pos d → ℝ := fun q => ∫ p in Qp, u (q, p) * ζ p ∂volume
  let b : GKEK.Pos d → ℝ := fun q =>
    (∫ p in Qp, u (q, p) ∂volume) / ℓ_p ^ d
  let ψ : GKEK.Pos d → ℝ := fun _ => (ℓ_p ^ d)⁻¹
  let F : GKEK.Pos d × GKEK.Pos d → ℝ := fun x => u x - b x.1
  let z : GKEK.Pos d × GKEK.Pos d → ℝ := fun x => u x - a x.1
  have hQqBounded : Bornology.IsBounded Qq := bcZ_cube_bounded c_q ℓ_q hℓq Qq hQq
  have hQpBounded : Bornology.IsBounded Qp := bcZ_cube_bounded c_p ℓ_p hℓp Qp hQp
  have hQstarBounded : Bornology.IsBounded Qstar := by
    apply bcZ_cube_bounded (0 : GKEK.Pos d) 1 (by norm_num) Qstar
    ext x
    simp [Qstar, bcZUnitCube]
  have hQpVolume : volume Qp = ENNReal.ofReal (ℓ_p ^ d) :=
    bcZ_cube_volume c_p ℓ_p hℓp Qp hQp
  have hQstarOpen : IsOpen Qstar := bcZ_unitCube_open d
  have hQstarMeas : MeasurableSet Qstar := hQstarOpen.measurableSet
  have hQpMeas : MeasurableSet Qp := hQp_open.measurableSet
  have hQstarClosureCompact : IsCompact (closure Qstar) :=
    bcZ_isCompact_of_closed_bounded isClosed_closure hQstarBounded.closure
  have hζstarSupportCube : tsupport ζstar ⊆ Qstar := by
    simpa [Qstar, bcZUnitCube] using hζstar_support
  have hζstarSupportCompact : HasCompactSupport ζstar := by
    change IsCompact (tsupport ζstar)
    apply hQstarClosureCompact.of_isClosed_subset (isClosed_tsupport ζstar)
    intro p hp
    exact subset_closure (hζstarSupportCube hp)
  have hζstarMem : MemLp ζstar 2 volume :=
    hζstar_smooth.continuous.memLp_of_hasCompactSupport hζstarSupportCompact
  have hζstarInt : Integrable ζstar volume :=
    hζstar_smooth.continuous.integrable_of_hasCompactSupport hζstarSupportCompact
  have hζSmooth : ContDiff ℝ ∞ ζ := by
    dsimp [ζ]
    fun_prop
  have hζsupport : Function.support ζ ⊆ Qp := by
    intro p hp
    change ζ p ≠ 0 at hp
    have harg : ζstar ((1 / ℓ_p) • (p - c_p)) ≠ 0 := by
      intro hz
      apply hp
      change (1 / ℓ_p) ^ d * ζstar ((1 / ℓ_p) • (p - c_p)) = 0
      rw [hz, mul_zero]
    have hstrict := hζstar_support (subset_tsupport ζstar harg)
    rw [hQp]
    intro i
    have hcoord : ((1 / ℓ_p) • (p - c_p)) i = ℓ_p⁻¹ * (p i - c_p i) := by
      simp [one_div]
    have hi := hstrict i
    rw [hcoord, abs_mul, abs_of_pos (inv_pos.mpr hℓp)] at hi
    have hmul := mul_lt_mul_of_pos_left hi hℓp
    have hinv : ℓ_p * ℓ_p⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hℓp)
    have hbound : |p i - c_p i| < ℓ_p / 2 := by
      calc
        |p i - c_p i| = ℓ_p * (ℓ_p⁻¹ * |p i - c_p i|) := by
          rw [← mul_assoc, hinv, one_mul]
        _ < ℓ_p * (1 / 2) := hmul
        _ = ℓ_p / 2 := by ring
    exact hbound
  have hζSupportCompact : HasCompactSupport ζ := by
    change IsCompact (tsupport ζ)
    have hsubset : tsupport ζ ⊆ closure Qp := by
      apply closure_minimal ?_ isClosed_closure
      intro p hp
      exact subset_closure (hζsupport hp)
    exact bcZ_isCompact_of_closed_bounded (isClosed_tsupport ζ)
      (hQpBounded.closure.subset hsubset)
  have hζMemVolume : MemLp ζ 2 volume :=
    hζSmooth.continuous.memLp_of_hasCompactSupport hζSupportCompact
  have hζMem : MemLp ζ 2 μp := hζMemVolume.mono_measure Measure.restrict_le_self
  have hζInt : Integrable ζ volume :=
    hζSmooth.continuous.integrable_of_hasCompactSupport hζSupportCompact
  have hunitChange := bcZ_affine_cube_substitution c_p ℓ_p hℓp ζ
  have hunitChange' : ∫ p in Qp, ζ p ∂volume =
      ℓ_p ^ d * ∫ x in Qstar, ζ (ℓ_p • x + c_p) ∂volume := by
    rw [hQp]
    simpa [Qstar] using hunitChange
  have hprofileChange : ∫ x in Qstar, ζ (ℓ_p • x + c_p) ∂volume =
      (1 / ℓ_p) ^ d * ∫ x in Qstar, ζstar x ∂volume := by
    calc
      ∫ x in Qstar, ζ (ℓ_p • x + c_p) ∂volume =
          ∫ x in Qstar, (1 / ℓ_p) ^ d * ζstar x ∂volume := by
            have hpoint (x : GKEK.Pos d) :
                ζ (ℓ_p • x + c_p) = (1 / ℓ_p) ^ d * ζstar x := by
              simp [ζ, smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt hℓp)]
            exact setIntegral_congr_ae hQstarMeas
              (Eventually.of_forall fun x hx => hpoint x)
      _ = _ := integral_const_mul _ _
  have hζunit : ∫ p in Qp, ζ p ∂volume = 1 := by
    calc
      ∫ p in Qp, ζ p ∂volume = ℓ_p ^ d * ∫ x in Qstar, ζ (ℓ_p • x + c_p) ∂volume :=
        hunitChange'
      _ = ℓ_p ^ d * ((1 / ℓ_p) ^ d * ∫ x in Qstar, ζstar x ∂volume) := by rw [hprofileChange]
      _ = 1 := by
        rw [bcZ_integral_eq_integral_of_tsupport_subset hQstarMeas hζstarInt
          hζstarSupportCube, hζstar_unit]
        rw [one_div_pow]
        simp [one_div, mul_inv_cancel₀ (pow_ne_zero d (ne_of_gt hℓp))]
  have hμpFinite : IsFiniteMeasure μp := by
    apply (isFiniteMeasure_restrict).2
    exact hQpBounded.measure_lt_top.ne
  letI instBcEqZFiniteMomentumCube : IsFiniteMeasure μp := hμpFinite
  letI instBcEqZSFiniteMomentumCube : SFinite μp := inferInstance
  have hψMem : MemLp ψ 2 μp := by
    simpa [ψ] using (memLp_const ((ℓ_p ^ d)⁻¹) (μ := μp))
  have hμprod : μprod = volume.restrict (Qq ×ˢ Qp) := by
    simp only [μprod, μq, μp, Measure.prod_restrict, ← Measure.volume_eq_prod]
  have huProd : MemLp u 2 μprod := by simpa [hμprod] using hu
  have hGProd : MemLp G 2 μprod := by simpa [hμprod] using hG
  have haResult := bcZ_weightedMomentL2 huProd hζMem
  have ha : MemLp a 2 μq := by simpa [a, μp] using haResult.1
  have hbResult := bcZ_weightedMomentL2 huProd hψMem
  have hb : MemLp b 2 μq := by
    have hmoment : (fun q => ∫ p, u (q, p) * ψ p ∂μp) = b := by
      funext q
      simp [b, ψ, μp, integral_mul_const, div_eq_mul_inv]
    rw [← hmoment]
    exact hbResult.1
  have hbProd : MemLp (fun x : GKEK.Pos d × GKEK.Pos d => b x.1) 2 μprod :=
    hb.comp_fst μp
  have hFMem : MemLp F 2 μprod := by
    change MemLp (u - fun x : GKEK.Pos d × GKEK.Pos d => b x.1) 2 μprod
    exact huProd.sub hbProd
  have hSlices := bc_z_sobolev_slices_prod Qq Qp hQq_open hQp_open
    hQqBounded hQpBounded u G hu hG hweak
  have hSliceBound : ∀ᵐ q ∂μq,
      eLpNorm (fun p => F (q, p)) 2 μp ≤
        ENNReal.ofReal (Real.sqrt (d : ℝ) * ℓ_p) *
          eLpNorm (fun p => G (q, p)) 2 μp := by
    filter_upwards [hSlices] with q hq
    rcases hq with ⟨huq, hGq, hweakq⟩
    have hcube := bc_z_cube_poincare_scaling hd c_p ℓ_p hℓp Qp hQp hQp_open
      (fun p => u (q, p)) (fun p => G (q, p)) huq hGq hweakq
    specialize hcube (⟨0, hd⟩ : Fin d)
    rcases hcube with ⟨_, hmean⟩
    simpa [F, b] using hmean
  have hFbound := bcZ_eLpNorm_prod_bound (F := F) (H := G) hFMem hGProd
    (ENNReal.ofReal (Real.sqrt (d : ℝ) * ℓ_p)) hSliceBound
  let cDiff : GKEK.Pos d → ℝ := fun q => ∫ p, F (q, p) * ζ p ∂μp
  let H : GKEK.Pos d × GKEK.Pos d → ℝ := fun x => cDiff x.1
  have hcDiffResult := bcZ_weightedMomentL2 (F := F) hFMem hζMem
  have hcDiffMem : MemLp cDiff 2 μq := by
    simpa [cDiff] using hcDiffResult.1
  have hcDiffBound : eLpNorm cDiff 2 μq ≤ eLpNorm F 2 μprod * eLpNorm ζ 2 μp := by
    simpa [cDiff, μprod] using hcDiffResult.2
  have hHMem : MemLp H 2 μprod := hcDiffMem.comp_fst μp
  have hμpUniv : μp Set.univ = ENNReal.ofReal (ℓ_p ^ d) := by
    simpa [μp] using hQpVolume
  have hμpNe : μp ≠ 0 := by
    intro hzero
    have hmass : μp Set.univ = 0 := by rw [hzero]; simp
    rw [hμpUniv] at hmass
    have hmassPos : 0 < ENNReal.ofReal (ℓ_p ^ d) :=
      ENNReal.ofReal_pos.mpr (pow_pos hℓp d)
    exact (ne_of_gt hmassPos) hmass
  let oneNorm : ℝ≥0∞ := eLpNorm (fun _ : GKEK.Pos d => (1 : ℝ)) 2 μp
  have honeNormMeasure : oneNorm = μp Set.univ ^ (1 / 2 : ℝ) := by
    dsimp [oneNorm]
    rw [eLpNorm_const (1 : ℝ) (by norm_num) hμpNe]
    norm_num
  have honeNormForm : oneNorm = ENNReal.ofReal (Real.sqrt (ℓ_p ^ d)) := by
    rw [honeNormMeasure, hμpUniv,
      ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hℓp.le d) (by norm_num : 0 ≤ (1 / 2 : ℝ)),
      Real.sqrt_eq_rpow]
  have hstarSqInt : Integrable (fun p => ζstar p ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using hζstarMem.integrable_sq
  have hstarSqSupport : tsupport (fun p => ζstar p ^ 2) ⊆ Qstar := by
    have hfun : Function.support (fun p => ζstar p ^ 2) ⊆ tsupport ζstar := by
      intro p hp
      apply subset_tsupport ζstar
      change ζstar p ≠ 0
      intro hp0
      apply hp
      simp [hp0]
    exact (closure_minimal hfun (isClosed_tsupport ζstar)).trans hζstarSupportCube
  have hstarSqCube : ∫ p in Qstar, ζstar p ^ 2 ∂volume =
      ∫ p, ζstar p ^ 2 ∂volume := by
    exact bcZ_integral_eq_integral_of_tsupport_subset hQstarMeas hstarSqInt hstarSqSupport
  let Iζ : ℝ := ∫ p, ζ p ^ 2 ∂μp
  let Istar : ℝ := ∫ p, ζstar p ^ 2 ∂volume
  have hunitChangeSq : ∫ p in Qp, ζ p ^ 2 ∂volume =
      ℓ_p ^ d * ∫ x in Qstar, ζ (ℓ_p • x + c_p) ^ 2 ∂volume := by
    rw [hQp]
    simpa [Qstar] using bcZ_affine_cube_substitution c_p ℓ_p hℓp (fun p => ζ p ^ 2)
  have hprofileEval : ∀ x, ζ (ℓ_p • x + c_p) = (1 / ℓ_p) ^ d * ζstar x := by
    intro x
    simp [ζ, smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt hℓp)]
  have hprofileSqEval : ∫ x in Qstar, ζ (ℓ_p • x + c_p) ^ 2 ∂volume =
      ((1 / ℓ_p) ^ d) ^ 2 * Istar := by
    calc
      _ = ∫ x in Qstar, ((1 / ℓ_p) ^ d) ^ 2 * ζstar x ^ 2 ∂volume := by
        apply setIntegral_congr_ae hQstarMeas
        filter_upwards with x hx
        rw [hprofileEval]
        ring
      _ = ((1 / ℓ_p) ^ d) ^ 2 * ∫ x in Qstar, ζstar x ^ 2 ∂volume :=
        integral_const_mul _ _
      _ = _ := by rw [hstarSqCube]
  have hIζCube : Iζ = ∫ p in Qp, ζ p ^ 2 ∂volume := by
    simp [Iζ, μp]
  have hscale : ℓ_p ^ d * ((1 / ℓ_p) ^ d) ^ 2 = (ℓ_p ^ d)⁻¹ := by
    rw [one_div_pow]
    field_simp [pow_ne_zero d (ne_of_gt hℓp)]
  have hIrel : ℓ_p ^ d * Iζ = Istar := by
    calc
      ℓ_p ^ d * Iζ = ℓ_p ^ d *
          (ℓ_p ^ d * ((1 / ℓ_p) ^ d) ^ 2 * Istar) := by
            rw [hIζCube, hunitChangeSq, hprofileSqEval]
            ring
      _ = (ℓ_p ^ d * ((1 / ℓ_p) ^ d) ^ 2) * ℓ_p ^ d * Istar := by ring
      _ = (ℓ_p ^ d)⁻¹ * ℓ_p ^ d * Istar := by rw [hscale]
      _ = Istar := by rw [inv_mul_cancel₀ (pow_ne_zero d (ne_of_gt hℓp)), one_mul]
  have hIζNonneg : 0 ≤ Iζ := by
    apply integral_nonneg_of_ae
    exact Filter.Eventually.of_forall fun p => sq_nonneg (ζ p)
  have hIstarNonneg : 0 ≤ Istar := by
    apply integral_nonneg_of_ae
    exact Filter.Eventually.of_forall fun p => sq_nonneg (ζstar p)
  have hζNormForm : eLpNorm ζ 2 μp = ENNReal.ofReal (Real.sqrt Iζ) := by
    rw [hζMem.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top]
    congr 1
    norm_num [Iζ, Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs]
  have hstarNormForm : eLpNorm ζstar 2 volume = ENNReal.ofReal (Real.sqrt Istar) := by
    rw [hζstarMem.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top]
    congr 1
    norm_num [Istar, Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs]
  have hprofileNorm : eLpNorm ζstar 2 volume = eLpNorm ζ 2 μp * oneNorm := by
    rw [hstarNormForm, hζNormForm, honeNormForm]
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg Iζ)]
    congr 1
    calc
      Real.sqrt Istar = Real.sqrt ((ℓ_p ^ d) * Iζ) := congrArg Real.sqrt hIrel.symm
      _ = Real.sqrt (ℓ_p ^ d) * Real.sqrt Iζ := Real.sqrt_mul (pow_nonneg hℓp.le d) Iζ
      _ = Real.sqrt Iζ * Real.sqrt (ℓ_p ^ d) := mul_comm _ _
  have honeNormMeasure' : oneNorm = μp Set.univ ^ (1 / ENNReal.toReal (2 : ℝ≥0∞)) := by
    rw [honeNormMeasure]
    norm_num
  have hsectionNorm (q : GKEK.Pos d) :
      eLpNorm (fun _ : GKEK.Pos d => cDiff q) 2 μp = ‖cDiff q‖ₑ * oneNorm := by
    rw [eLpNorm_const (cDiff q) (by norm_num) hμpNe]
    rw [← honeNormMeasure']
  have hHNorm : eLpNorm H 2 μprod = eLpNorm cDiff 2 μq * oneNorm := by
    rw [TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hHMem.aestronglyMeasurable]
    calc
      eLpNorm (fun q => eLpNorm (fun p => H (q, p)) 2 μp) 2 μq =
          eLpNorm (fun q => ‖cDiff q‖ₑ * oneNorm) 2 μq := by
            apply eLpNorm_congr_ae
            exact Filter.Eventually.of_forall fun q => hsectionNorm q
      _ = oneNorm * eLpNorm (fun q => ‖cDiff q‖ₑ) 2 μq := by
        rw [show (fun q => ‖cDiff q‖ₑ * oneNorm) =
          fun q => oneNorm * ‖cDiff q‖ₑ from by funext q; exact mul_comm _ _]
        exact eLpNorm_const_mul_ennreal
          (hcDiffMem.aestronglyMeasurable.eNorm.aestronglyMeasurable)
      _ = oneNorm * eLpNorm cDiff 2 μq := by
        rw [eLpNorm_eNorm cDiff hcDiffMem.aestronglyMeasurable]
      _ = _ := by ac_rfl
  have hHbound : eLpNorm H 2 μprod ≤ eLpNorm F 2 μprod * eLpNorm ζstar 2 volume := by
    rw [hHNorm, hprofileNorm]
    calc
      eLpNorm cDiff 2 μq * oneNorm ≤
          (eLpNorm F 2 μprod * eLpNorm ζ 2 μp) * oneNorm := by gcongr
      _ = eLpNorm F 2 μprod * (eLpNorm ζ 2 μp * oneNorm) := by ac_rfl
  have hζunitμ : ∫ p, ζ p ∂μp = 1 := by simpa [μp] using hζunit
  have huSections := huProd.ae_memLp_prod_right
  have hFSections := hFMem.ae_memLp_prod_right
  have hcDiffAE : ∀ᵐ q ∂μq, cDiff q = a q - b q := by
    filter_upwards [huSections, hFSections] with q huq hFq
    have hζIntP : Integrable ζ μp := hζMem.integrable (by norm_num)
    have huζMem : MemLp (fun p => u (q, p) * ζ p) 1 μp := by
      change MemLp ((fun p => u (q, p)) * ζ) 1 μp
      exact huq.mul hζMem
    have huζInt : Integrable (fun p => u (q, p) * ζ p) μp :=
      memLp_one_iff_integrable.mp huζMem
    have hbζInt : Integrable (fun p => b q * ζ p) μp := hζIntP.const_mul (b q)
    calc
      cDiff q = ∫ p, u (q, p) * ζ p - b q * ζ p ∂μp := by
        apply integral_congr_ae
        filter_upwards with p
        simp [F]
        ring
      _ = (∫ p, u (q, p) * ζ p ∂μp) - ∫ p, b q * ζ p ∂μp :=
        integral_sub huζInt hbζInt
      _ = a q - b q := by
        rw [show (∫ p, u (q, p) * ζ p ∂μp) = a q by simp [a, μp], integral_const_mul,
          hζunitμ]
        simp
  have hcDiffAEProd : ∀ᵐ x ∂μprod, cDiff x.1 = a x.1 - b x.1 := by
    have hcDiffScaled : ∀ᵐ q ∂(μp Set.univ • μq), cDiff q = a q - b q :=
      Measure.ae_smul_measure hcDiffAE (μp Set.univ)
    have hmap := Measure.tendsto_ae_map
      (μ := μprod) (f := Prod.fst) measurable_fst.aemeasurable
    have hcDiffMap : ∀ᵐ q ∂μprod.map Prod.fst, cDiff q = a q - b q := by
      simpa only [μprod, Measure.map_fst_prod] using hcDiffScaled
    exact hmap.eventually hcDiffMap
  have hzAE : z =ᵐ[μprod] fun x => F x - H x := by
    filter_upwards [hcDiffAEProd] with x hx
    dsimp [z, F, H]
    rw [hx]
    ring
  have hfinalProd : eLpNorm z 2 μprod ≤
      ENNReal.ofReal (Real.sqrt (d : ℝ)) * (1 + eLpNorm ζstar 2 volume) *
        ENNReal.ofReal ℓ_p * eLpNorm G 2 μprod := by
    calc
      eLpNorm z 2 μprod = eLpNorm (fun x => F x - H x) 2 μprod :=
        eLpNorm_congr_ae hzAE
      _ ≤ eLpNorm F 2 μprod + eLpNorm H 2 μprod := eLpNorm_sub_le (by norm_num)
      _ ≤ eLpNorm F 2 μprod + eLpNorm F 2 μprod * eLpNorm ζstar 2 volume :=
        add_le_add le_rfl hHbound
      _ = (1 + eLpNorm ζstar 2 volume) * eLpNorm F 2 μprod := by
        rw [add_mul, one_mul]
        ac_rfl
      _ ≤ (1 + eLpNorm ζstar 2 volume) *
          (ENNReal.ofReal (Real.sqrt (d : ℝ) * ℓ_p) * eLpNorm G 2 μprod) := by
            gcongr
      _ = ENNReal.ofReal (Real.sqrt (d : ℝ)) * (1 + eLpNorm ζstar 2 volume) *
          ENNReal.ofReal ℓ_p * eLpNorm G 2 μprod := by
            rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
            ac_rfl
  refine ⟨ha, ?_⟩
  simpa only [hμprod] using hfinalProd

end GKEK.Internal.Wells
