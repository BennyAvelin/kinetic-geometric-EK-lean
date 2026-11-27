/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqLocalMomentVelocity
public import GeometricKineticEK.Helper.Wells.LemPoissonMomentL1CenteredSign
public import GeometricKineticEK.Helper.Wells.LemPoissonMomentL1DivergenceSolver
public import GeometricKineticEK.Helper.Wells.LemPoissonMomentL1PairDivergence
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Local kinetic Poincaré estimate with L¹ source

Lemma (lem:poisson-moment-l1), sourced. -/

@[expose] public noncomputable section

open MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace

namespace GKEK.Internal.Wells

private def poissonMomentL1PositionBump {d : ℕ} : ContDiffBump (0 : GKEK.Pos d) :=
  ⟨(1 / 4 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num⟩

private def poissonMomentL1MomentumBump {d : ℕ} : ContDiffBump (0 : GKEK.Pos d) :=
  ⟨(1 / 8 : ℝ), (1 / 4 : ℝ), by norm_num, by norm_num⟩

private def poissonMomentL1PositionProfile (d : ℕ) : GKEK.Pos d → ℝ :=
  poissonMomentL1PositionBump (d := d) |>.normed (volume : Measure (GKEK.Pos d))

private def poissonMomentL1MomentumProfile (d : ℕ) : GKEK.Pos d → ℝ :=
  poissonMomentL1MomentumBump (d := d) |>.normed (volume : Measure (GKEK.Pos d))

private theorem poissonMomentL1PositionProfile_properties {d : ℕ} :
    ContDiff ℝ ∞ (poissonMomentL1PositionProfile d) ∧
    HasCompactSupport (poissonMomentL1PositionProfile d) ∧
    tsupport (poissonMomentL1PositionProfile d) ⊆ Metric.ball (0 : GKEK.Pos d) 1 ∧
    ∫ x, poissonMomentL1PositionProfile d x ∂volume = 1 := by
  let b := poissonMomentL1PositionBump (d := d)
  refine ⟨b.contDiff_normed, b.hasCompactSupport_normed, ?_, b.integral_normed⟩
  change tsupport (b.normed volume) ⊆ Metric.ball 0 1
  rw [b.tsupport_normed_eq]
  exact Metric.closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1)

private theorem poissonMomentL1MomentumProfile_properties {d : ℕ} :
    ContDiff ℝ ∞ (poissonMomentL1MomentumProfile d) ∧
    tsupport (poissonMomentL1MomentumProfile d) ⊆
      {p : GKEK.Pos d | ∀ i : Fin d, |p i| < 1 / 2} ∧
    ∫ p, poissonMomentL1MomentumProfile d p ∂volume = 1 := by
  let b := poissonMomentL1MomentumBump (d := d)
  refine ⟨b.contDiff_normed, ?_, b.integral_normed⟩
  change tsupport (b.normed volume) ⊆ _
  rw [b.tsupport_normed_eq]
  intro p hp i
  have hnorm : ‖p‖ ≤ (1 / 4 : ℝ) := by
    simpa [dist_eq_norm, b, poissonMomentL1MomentumBump] using
      (Metric.mem_closedBall.mp hp)
  have hcoord : |p i| ≤ ‖p‖ := by
    have h := PiLp.norm_apply_le p i
    simpa only [Real.norm_eq_abs] using h
  exact lt_of_le_of_lt (hcoord.trans hnorm) (by norm_num)

private theorem poissonMomentL1CubeVolume {d : ℕ} (c : GKEK.Pos d) (L : ℝ)
    (hL : 0 < L) :
    volume {x : GKEK.Pos d | ∀ i : Fin d, |x i - c i| < L / 2} =
      ENNReal.ofReal (L ^ d) := by
  classical
  let A : Set (Fin d → ℝ) :=
    Set.pi Set.univ (fun i => Set.Ioo (c i - L / 2) (c i + L / 2))
  let f : GKEK.Pos d → Fin d → ℝ := fun x => x
  have hA : MeasurableSet A := by
    change MeasurableSet (Set.pi Set.univ (fun i => Set.Ioo (c i - L / 2) (c i + L / 2)))
    exact (measurableSet_pi Set.countable_univ).2
      (Or.inl fun _ _ => measurableSet_Ioo)
  have hset :
      {x : GKEK.Pos d | ∀ i : Fin d, |x i - c i| < L / 2} = f ⁻¹' A := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, A, f, Set.mem_pi, Set.mem_univ,
      Set.mem_Ioo]
    constructor
    · intro hx i _
      have hi := abs_lt.mp (hx i)
      constructor <;> linarith
    · intro hx i
      have hi := hx i (by trivial)
      rw [abs_lt]
      constructor <;> linarith
  have hmp : MeasurePreserving f volume volume := by
    simpa [f] using (PiLp.volume_preserving_ofLp (ι := Fin d))
  have hvolA : volume A = ENNReal.ofReal (L ^ d) := by
    change volume (Set.pi Set.univ (fun i => Set.Ioo (c i - L / 2) (c i + L / 2))) = _
    rw [Real.volume_pi_Ioo]
    have hwidth : ∀ i : Fin d, (c i + L / 2) - (c i - L / 2) = L := by
      intro i
      ring
    simp_rw [hwidth]
    simp [Finset.prod_const, ENNReal.ofReal_pow hL.le]
  calc
    volume {x : GKEK.Pos d | ∀ i : Fin d, |x i - c i| < L / 2} = volume (f ⁻¹' A) := by
      rw [hset]
    _ = (volume.map f) A := (Measure.map_apply hmp.measurable hA).symm
    _ = volume A := congrArg (fun μ : Measure (Fin d → ℝ) => μ A) hmp.map_eq
    _ = ENNReal.ofReal (L ^ d) := hvolA

private theorem poissonMomentL1ScaledMomentumProfileProperties {d : ℕ}
    (c : GKEK.Pos d) (r : ℝ) (hr : 0 < r) (ζstar : GKEK.Pos d → ℝ)
    (hsm : ContDiff ℝ ∞ ζstar)
    (hsupp : tsupport ζstar ⊆
      {p : GKEK.Pos d | ∀ i : Fin d, |p i| < 1 / 2})
    (hunit : ∫ p, ζstar p ∂volume = 1) :
    let ζ : GKEK.Pos d → ℝ :=
      fun p => (1 / (2 * r)) ^ d * ζstar ((1 / (2 * r)) • (p - c))
    ContDiff ℝ ∞ ζ ∧
      tsupport ζ ⊆ {p : GKEK.Pos d | ∀ i : Fin d, |p i - c i| < r} ∧
      ∫ p, ζ p ∂volume = 1 := by
  dsimp
  constructor
  · fun_prop
  constructor
  · let s : ℝ := 1 / (2 * r)
    have hs : 0 < s := by dsimp [s]; positivity
    have hcomp : tsupport (fun p : GKEK.Pos d => ζstar (s • (p - c))) ⊆
        (fun p => s • (p - c)) ⁻¹' tsupport ζstar :=
      tsupport_comp_subset_preimage ζstar (by fun_prop)
    have hraw : tsupport (fun p : GKEK.Pos d => ζstar (s • (p - c))) ⊆
        {p : GKEK.Pos d | ∀ i, |p i - c i| < r} := by
      intro p hp
      have hv := hsupp (hcomp hp)
      simp only [Set.mem_ofPred_eq] at hv ⊢
      intro i
      have hcoord := hv i
      simp only [PiLp.smul_apply, smul_eq_mul] at hcoord
      rw [abs_mul, abs_of_pos hs] at hcoord
      have hsrel : (1 : ℝ) / 2 = s * r := by
        dsimp [s]
        field_simp
      rw [hsrel] at hcoord
      have hmul := mul_lt_mul_of_pos_left hcoord (inv_pos.mpr hs)
      simpa [mul_assoc, hs.ne'] using hmul
    have hsmul : tsupport (fun p : GKEK.Pos d =>
        s ^ d • ζstar (s • (p - c))) ⊆
        tsupport (fun p : GKEK.Pos d => ζstar (s • (p - c))) :=
      tsupport_smul_subset_right _ _
    simpa [s, smul_eq_mul] using hsmul.trans hraw
  · let s : ℝ := 1 / (2 * r)
    have hs : 0 < s := by dsimp [s]; positivity
    let f : GKEK.Pos d → ℝ := fun x => ζstar (x - s • c)
    have htrans : ∫ x, f x ∂volume = ∫ x, ζstar x ∂volume := by
      dsimp [f]
      calc
        ∫ x, ζstar (x - s • c) ∂volume =
            ∫ x, ζstar (-s • c + x) ∂volume := by
              congr 1
              funext x
              congr 1
              simp [sub_eq_add_neg, add_comm]
        _ = ∫ x, ζstar x ∂volume := integral_add_left_eq_self _ _
    have hscale := MeasureTheory.Measure.integral_comp_smul volume f s
    have hscale' : ∫ x, f (s • x) ∂volume =
        (s ^ d)⁻¹ * ∫ x, f x ∂volume := by
      simpa [f, abs_of_pos hs] using hscale
    change (∫ p, s ^ d * ζstar (s • (p - c)) ∂volume) = 1
    calc
      ∫ p, s ^ d * ζstar (s • (p - c)) ∂volume =
          s ^ d * ∫ p, ζstar (s • (p - c)) ∂volume := by
            rw [integral_const_mul]
      _ = s ^ d * ∫ p, f (s • p) ∂volume := by
        congr 2
        funext p
        simp [f, smul_sub]
      _ = s ^ d * ((s ^ d)⁻¹ * ∫ x, f x ∂volume) := by rw [hscale']
      _ = 1 := by rw [htrans, hunit]; field_simp [ne_of_gt hs]

private theorem poissonMomentL1CompactPositionCubeClosure {d : ℕ}
    (c : GKEK.Pos d) (r : ℝ) :
    IsCompact (closure {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r}) := by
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

private theorem poissonMomentL1FinitePositionCube {d : ℕ} (c : GKEK.Pos d)
    (r : ℝ) : IsFiniteMeasure
      (volume.restrict {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r}) := by
  apply isFiniteMeasure_restrict.mpr
  apply ne_of_lt
  refine lt_of_le_of_lt (measure_mono ?_)
    (poissonMomentL1CompactPositionCubeClosure c r).measure_lt_top
  exact subset_closure

private theorem poissonMomentL1IntegralOfTsupportSubset {d : ℕ}
    {Q : Set (GKEK.Pos d)} {f : GKEK.Pos d → ℝ}
    (hsupp : tsupport f ⊆ Q) :
    ∫ x in Q, f x ∂volume = ∫ x, f x ∂volume := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hnot : x ∉ tsupport f := fun h => hx (hsupp h)
  have hzero : f x = 0 := by
    by_contra h
    exact hnot (subset_tsupport f (Function.mem_support.2 h))
  exact hzero

private theorem poissonMomentL1RecenterIntegral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) (hf : Integrable f μ)
    (hμ : 0 < (μ Set.univ).toReal) :
    ∫ x, |f x - (μ Set.univ).toReal⁻¹ * ∫ x, f x ∂μ| ∂μ ≤
      2 * ∫ x, |f x| ∂μ := by
  let c : ℝ := (μ Set.univ).toReal⁻¹ * ∫ x, f x ∂μ
  have hfc : Integrable (fun x => f x - c) μ := hf.sub (integrable_const c)
  have hconst : Integrable (fun _ : α => |c|) μ := integrable_const _
  have hpoint : ∀ᵐ x ∂μ, |f x - c| ≤ |f x| + |c| :=
    ae_of_all μ fun x => by
      have h := abs_sub_le (f x) (0 : ℝ) c
      simpa using h
  have hmain :
      ∫ x, |f x - c| ∂μ ≤ ∫ x, |f x| ∂μ + |c| * (μ Set.univ).toReal := by
    calc
      ∫ x, |f x - c| ∂μ ≤ ∫ x, (|f x| + |c|) ∂μ :=
        integral_mono_ae hfc.norm (hf.norm.add hconst) hpoint
      _ = ∫ x, |f x| ∂μ + |c| * (μ Set.univ).toReal := by
        calc
          ∫ x, (|f x| + |c|) ∂μ =
              (∫ x, |f x| ∂μ) + ∫ x, |c| ∂μ := integral_add hf.norm hconst
          _ = ∫ x, |f x| ∂μ + |c| * (μ Set.univ).toReal := by
            simp [Measure.real, mul_comm]
  have hmul : |c| * (μ Set.univ).toReal = |∫ x, f x ∂μ| := by
    dsimp [c]
    rw [abs_mul, abs_inv, abs_of_pos hμ]
    field_simp
  have hint : |∫ x, f x ∂μ| ≤ ∫ x, |f x| ∂μ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
  dsimp [c] at hmain ⊢
  rw [hmul] at hmain
  linarith

private theorem poissonMomentL1_eLpNormOne_eq_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : Integrable f μ) :
    (eLpNorm f 1 μ).toReal = ∫ x, |f x| ∂μ := by
  rw [toReal_eLpNorm, lpNorm_one_eq_integral_norm hf.aestronglyMeasurable]
  simp only [Real.norm_eq_abs]


private theorem poissonMomentL1PhaseCubeProductMeasurePreserving {d : ℕ}
    (x₀ : GKEK.Phase d) (r_q r_p : ℝ) :
    MeasurePreserving (fun x : GKEK.Phase d => (x.q, x.p))
      (volume.restrict (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p))
      ((volume.restrict {q : GKEK.Pos d | ∀ i : Fin d, |q i - x₀.q i| < r_q}).prod
        (volume.restrict {p : GKEK.Pos d | ∀ i : Fin d, |p i - x₀.p i| < r_p})) := by
  let Qq : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - x₀.q i| < r_q}
  let Qp : Set (GKEK.Pos d) := {p | ∀ i : Fin d, |p i - x₀.p i| < r_p}
  let g : GKEK.Phase d → GKEK.Pos d × GKEK.Pos d := fun x => (x.q, x.p)
  have hg : MeasurePreserving g (volume : Measure (GKEK.Phase d))
      (volume : Measure (GKEK.Pos d × GKEK.Pos d)) := by
    change MeasurePreserving (WithLp.ofLp : WithLp 2 (GKEK.Pos d × GKEK.Pos d) →
      GKEK.Pos d × GKEK.Pos d) volume volume
    exact WithLp.volume_preserving_ofLp (GKEK.Pos d) (GKEK.Pos d)
  have hpre : g ⁻¹' (Qq ×ˢ Qp) = GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p := by
    ext x
    simp [g, Qq, Qp, GKEK.Internal.Wells.phaseProductCube]
  have hQq : MeasurableSet Qq := by simp only [Qq]; measurability
  have hQp : MeasurableSet Qp := by simp only [Qp]; measurability
  have hrestrict := hg.restrict_preimage (hQq.prod hQp)
  have hprod : (volume.restrict Qq).prod (volume.restrict Qp) =
      (volume : Measure (GKEK.Pos d × GKEK.Pos d)).restrict (Qq ×ˢ Qp) :=
    Measure.prod_restrict Qq Qp
  simpa only [g, hpre, ← hprod] using hrestrict

private theorem poissonMomentL1QLiftNorm {d : ℕ} (x₀ : GKEK.Phase d)
    (r_q r_p : ℝ) (w : GKEK.Pos d → ℝ)
    (hw : MemLp w 1 (volume.restrict
      {q : GKEK.Pos d | ∀ i : Fin d, |q i - x₀.q i| < r_q}))
    (hμp : volume {p : GKEK.Pos d | ∀ i : Fin d, |p i - x₀.p i| < r_p} < ⊤) :
    MemLp (fun x : GKEK.Phase d => w x.q) 1
        (volume.restrict (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p)) ∧
      (eLpNorm (fun x : GKEK.Phase d => w x.q) 1
        (volume.restrict (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p))).toReal =
        (volume {p : GKEK.Pos d | ∀ i : Fin d, |p i - x₀.p i| < r_p}).toReal *
          (eLpNorm w 1 (volume.restrict
            {q : GKEK.Pos d | ∀ i : Fin d, |q i - x₀.q i| < r_q})).toReal := by
  let Qq : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - x₀.q i| < r_q}
  let Qp : Set (GKEK.Pos d) := {p | ∀ i : Fin d, |p i - x₀.p i| < r_p}
  let μq : Measure (GKEK.Pos d) := volume.restrict Qq
  let μp : Measure (GKEK.Pos d) := volume.restrict Qp
  let μQ : Measure (GKEK.Phase d) :=
    volume.restrict (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p)
  let f : GKEK.Pos d × GKEK.Pos d → ℝ := fun y => w y.1
  let g : GKEK.Phase d → GKEK.Pos d × GKEK.Pos d := fun x => (x.q, x.p)
  have hμp' : μp Set.univ < ⊤ := by
    simpa [μp, Qp, Measure.restrict_apply_univ] using hμp
  have hfst : QuasiMeasurePreserving Prod.fst (μq.prod μp) μq := by
    refine ⟨measurable_fst.aemeasurable, ?_⟩
    rw [Measure.map_fst_prod]
    exact Measure.smul_absolutelyContinuous
  have hmeas : AEStronglyMeasurable f (μq.prod μp) := by
    change AEStronglyMeasurable (w ∘ Prod.fst) (μq.prod μp)
    exact hw.aestronglyMeasurable.comp_quasiMeasurePreserving hfst
  have hMP : MeasurePreserving g μQ (μq.prod μp) := by
    simpa [g, μq, μp, μQ, Qq, Qp] using
      poissonMomentL1PhaseCubeProductMeasurePreserving x₀ r_q r_p
  have hprod : eLpNorm (fun x : GKEK.Phase d => w x.q) 1 μQ =
      μp Set.univ * eLpNorm w 1 μq := by
    calc
      eLpNorm (fun x : GKEK.Phase d => w x.q) 1 μQ = eLpNorm (f ∘ g) 1 μQ := by
        rfl
      _ = eLpNorm f 1 (μq.prod μp) := eLpNorm_comp_measurePreserving hmeas hMP
      _ = eLpNorm (fun q => eLpNorm (fun p : GKEK.Pos d => f (q, p)) 1 μp) 1 μq :=
        TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hmeas
      _ = μp Set.univ * eLpNorm w 1 μq := by
        have hsections :
            (fun q => eLpNorm (fun p : GKEK.Pos d => f (q, p)) 1 μp) =
              fun q => μp Set.univ * ‖w q‖ₑ := by
          funext q
          change eLpNorm (fun _ : GKEK.Pos d => w q) 1 μp = _
          rw [eLpNorm_const' (w q) (by norm_num : (1 : ℝ≥0∞) ≠ 0)
            (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)]
          simpa using mul_comm (‖w q‖ₑ) (μp Set.univ)
        rw [hsections, eLpNorm_const_mul_ennreal
          (hw.aestronglyMeasurable.eNorm.aestronglyMeasurable), eLpNorm_eNorm w
            hw.aestronglyMeasurable]
  have hmem : MemLp (fun x : GKEK.Phase d => w x.q) 1 μQ := by
    rw [memLp_iff, hprod]
    exact ENNReal.mul_lt_top hμp' hw.eLpNorm_lt_top
  constructor
  · exact hmem
  · have hreal := congrArg ENNReal.toReal hprod
    rw [ENNReal.toReal_mul] at hreal
    simpa [μp, Qp, μq, Qq, Measure.restrict_apply_univ] using hreal

set_option maxHeartbeats 400000 in
-- The pair divergence theorem has a deeply nested dependent interface; allow the Lean
-- elaborator extra heartbeats while applying that interface and specializing its witnesses.
set_option linter.style.longLine false in
set_option linter.style.haveILetI false in
/-- The local kinetic Poincaré estimate with an integrable. Lemma (lem:poisson-moment-l1), sourced.
The fixed product-cube geometry, friction, and force bound determine one positive constant uniformly
over the locally Lipschitz potential, penalty, weak solution, gradient. -/
theorem poisson_moment_l1 {d : ℕ} (hd : 0 < d) (forceBound γ : ℝ)
    (hforceBound : 0 ≤ forceBound) (hγ : 0 < γ) (x₀ : GKEK.Phase d)
    (r_q r_p : ℝ) (hrq : 0 < r_q) (hrp : 0 < r_p) :
    ∃ C_Q : ℝ, 0 < C_Q ∧
      ∀ (U : GKEK.Pos d → ℝ), LocallyLipschitz U →
      (∀ᵐ q ∂(volume.restrict
        {q | ∀ i : Fin d, |q i - x₀.q i| < r_q}), ‖gradient U q‖ ≤ forceBound) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (u r : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d),
      MemLp u 2 (volume.restrict (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p)) →
      MemLp G 2 (volume.restrict (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p)) →
      GKEK.HasWeakMomentumGradientOn
        (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p) u G →
      MemLp r 1 (volume.restrict (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p)) →
      GKEK.WeakNegativeGeneratorEquationOn .forward
        (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p) U γ ε u r →
      (eLpNorm (fun x => u x -
        (volume (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p)).toReal⁻¹ *
          ∫ y in GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p, u y ∂volume)
        1 (volume.restrict (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p))).toReal ≤
        C_Q * ((eLpNorm G 2
          (volume.restrict (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p))).toReal +
          (eLpNorm r 1
            (volume.restrict (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p))).toReal) := by
  classical
  let Qq : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - x₀.q i| < r_q}
  let Qp : Set (GKEK.Pos d) := {p | ∀ i : Fin d, |p i - x₀.p i| < r_p}
  let Q : Set (GKEK.Phase d) := GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p
  let μq : Measure (GKEK.Pos d) := volume.restrict Qq
  let μp : Measure (GKEK.Pos d) := volume.restrict Qp
  let μQ : Measure (GKEK.Phase d) := volume.restrict Q
  have hQqVol : volume Qq = ENNReal.ofReal ((2 * r_q) ^ d) := by
    have h := poissonMomentL1CubeVolume x₀.q (2 * r_q) (by positivity)
    have hhalf : (2 * r_q) / 2 = r_q := by ring
    simpa [Qq, hhalf] using h
  have hQpVol : volume Qp = ENNReal.ofReal ((2 * r_p) ^ d) := by
    have h := poissonMomentL1CubeVolume x₀.p (2 * r_p) (by positivity)
    have hhalf : (2 * r_p) / 2 = r_p := by ring
    simpa [Qp, hhalf] using h
  have hQqFinite : volume Qq < ⊤ := by rw [hQqVol]; exact ENNReal.ofReal_lt_top
  have hQpFinite : volume Qp < ⊤ := by rw [hQpVol]; exact ENNReal.ofReal_lt_top
  have hQqPos : 0 < volume Qq := by
    rw [hQqVol]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hQpPos : 0 < volume Qp := by
    rw [hQpVol]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hμqFinite : μq Set.univ < ⊤ := by
    simpa [μq, Measure.restrict_apply_univ] using hQqFinite
  have hμpFinite : μp Set.univ < ⊤ := by
    simpa [μp, Measure.restrict_apply_univ] using hQpFinite
  have hμqPos : 0 < μq Set.univ := by
    simpa [μq, Measure.restrict_apply_univ] using hQqPos
  have hμpPos : 0 < μp Set.univ := by
    simpa [μp, Measure.restrict_apply_univ] using hQpPos
  letI instPoissonMomentL1FinitePositionCube : IsFiniteMeasure μq := ⟨hμqFinite⟩
  letI instPoissonMomentL1FiniteMomentumCube : IsFiniteMeasure μp := ⟨hμpFinite⟩
  have hPhaseMP := poissonMomentL1PhaseCubeProductMeasurePreserving x₀ r_q r_p
  have hQMeasure : μQ Set.univ = μq Set.univ * μp Set.univ := by
    have hmap := congrArg (fun ν : Measure (GKEK.Pos d × GKEK.Pos d) => ν Set.univ)
      hPhaseMP.map_eq
    rw [Measure.map_apply hPhaseMP.measurable MeasurableSet.univ] at hmap
    rw [← Set.univ_prod_univ, Measure.prod_prod] at hmap
    simpa [μQ, μq, μp, Measure.restrict_apply_univ] using hmap
  have hμQFinite : μQ Set.univ < ⊤ := by
    rw [hQMeasure]
    exact ENNReal.mul_lt_top hμqFinite hμpFinite
  have hμQPos : 0 < μQ Set.univ := by
    rw [hQMeasure]
    exact ENNReal.mul_pos (ne_of_gt hμqPos) (ne_of_gt hμpPos)
  letI instPoissonMomentL1FinitePhaseCube : IsFiniteMeasure μQ := ⟨hμQFinite⟩
  have hμQRealPos : 0 < (μQ Set.univ).toReal :=
    ENNReal.toReal_pos (ne_of_gt hμQPos) (ne_of_lt hμQFinite)
  let θ : GKEK.Pos d → ℝ := poissonMomentL1PositionProfile d
  rcases poissonMomentL1PositionProfile_properties (d := d) with
    ⟨hθsmooth, hθcompact, hθsupport, hθunit⟩
  let ζstar : GKEK.Pos d → ℝ := poissonMomentL1MomentumProfile d
  rcases poissonMomentL1MomentumProfile_properties (d := d) with
    ⟨hζstarSmooth, hζstarSupport, hζstarUnit⟩
  let ζ : GKEK.Pos d → ℝ :=
    fun p => (1 / (2 * r_p)) ^ d * ζstar ((1 / (2 * r_p)) • (p - x₀.p))
  have hζprops := poissonMomentL1ScaledMomentumProfileProperties x₀.p r_p hrp ζstar
    hζstarSmooth hζstarSupport hζstarUnit
  rcases hζprops with ⟨hζsmooth, hζsupport', hζunit⟩
  have hζsupport : tsupport ζ ⊆ Qp := by
    simpa [ζ, Qp] using hζsupport'
  have hζcompact : HasCompactSupport ζ := by
    change IsCompact (tsupport ζ)
    apply (poissonMomentL1CompactPositionCubeClosure x₀.p r_p).of_isClosed_subset
      (isClosed_tsupport ζ)
    exact hζsupport.trans subset_closure
  have hζintegrable : Integrable ζ volume :=
    hζsmooth.continuous.integrable_of_hasCompactSupport hζcompact
  have hζunitLocal : ∫ p in Qp, ζ p ∂volume = 1 := by
    calc
      ∫ p in Qp, ζ p ∂volume = ∫ p, ζ p ∂volume :=
        poissonMomentL1IntegralOfTsupportSubset (Q := Qp) hζsupport
      _ = 1 := by simpa [ζ] using hζunit
  obtain ⟨Cvel, hCvel, hvelocity⟩ :=
    GKEK.Internal.Wells.local_moment_velocity x₀ r_q r_p hrq hrp ζ hζsmooth
      (by simpa [Qp] using hζsupport) hζunitLocal
  obtain ⟨Cpair, hCpair, hpair⟩ :=
    GKEK.Internal.Wells.poisson_moment_l1_pair_divergence hd θ hθsmooth hθcompact
      hθsupport hθunit ζstar hζstarSmooth hζstarSupport hζstarUnit
      forceBound γ hforceBound hγ x₀ r_q r_p hrq hrp
  let Vp : ℝ := (μp Set.univ).toReal
  let VQhalf : ℝ := (μQ Set.univ ^ (1 / 2 : ℝ)).toReal
  let C_Q : ℝ := 1 + 2 * (VQhalf * Cvel + Vp * Cpair)
  have hVp : 0 ≤ Vp := by dsimp [Vp]; exact ENNReal.toReal_nonneg
  have hVQhalf : 0 ≤ VQhalf := by dsimp [VQhalf]; exact ENNReal.toReal_nonneg
  have hC_Q : 0 < C_Q := by
    dsimp [C_Q]
    positivity
  refine ⟨C_Q, hC_Q, ?_⟩
  intro U hUlip hUgrad ε hε hεle u r G hu hG hSob hr heq
  let a : GKEK.Pos d → ℝ := fun q => ∫ p in Qp, u (GKEK.Phase.mk q p) * ζ p ∂volume
  let m : ℝ := (volume Qq).toReal⁻¹ * ∫ q in Qq, a q ∂volume
  let s : GKEK.Pos d → ℝ := fun q =>
    if a q - m < 0 then -1 else if a q - m = 0 then 0 else 1
  let g : GKEK.Pos d → ℝ := fun q =>
    s q - (volume Qq).toReal⁻¹ * ∫ q in Qq, s q ∂volume
  let z : GKEK.Phase d → ℝ := fun x => u x - a x.q
  have hPairData := hpair U hUlip hUgrad ε hε hεle u r G hu hG hSob hr heq
  dsimp only at hPairData
  rcases hPairData with ⟨ha, _, _, _, hForW⟩
  let c₀ : ℝ := (∫ q in Qq, a q ∂volume) / (2 * r_q) ^ d
  let sign₀ : GKEK.Pos d → ℝ := fun q =>
    if 0 < a q - c₀ then 1 else if a q - c₀ < 0 then -1 else 0
  let h₀ : GKEK.Pos d → ℝ := fun q =>
    sign₀ q - (∫ q in Qq, sign₀ q ∂volume) / (2 * r_q) ^ d
  have hQqCube : Qq = {q : GKEK.Pos d | ∀ i : Fin d, |q i - x₀.q i| < (2 * r_q) / 2} := by
    ext q
    simp [Qq]
  have hQqVolumeReal : (volume Qq).toReal = (2 * r_q) ^ d := by
    rw [hQqVol, ENNReal.toReal_ofReal]
    positivity
  have hmC₀ : m = c₀ := by
    dsimp [m, c₀]
    rw [hQqVolumeReal]
    field_simp
  have hsignData := GKEK.Internal.Wells.poisson_moment_centered_sign
    x₀.q (2 * r_q) (by positivity) Qq hQqCube a ha
  have hSignFacts :
      (∫ q in Qq, h₀ q ∂volume = 0) ∧ (∀ q, |h₀ q| ≤ 2) ∧
        ∫ q in Qq, a q * h₀ q ∂volume = ∫ q in Qq, |a q - c₀| ∂volume := by
    simpa [h₀, sign₀, c₀] using hsignData
  have hsigma : ∀ q, s q = sign₀ q := by
    intro q
    by_cases hneg : a q - c₀ < 0
    · have hlt : a q < c₀ := sub_lt_zero.mp hneg
      have hnotgt : ¬ c₀ < a q := not_lt_of_ge (le_of_lt hlt)
      simp [s, sign₀, hmC₀, hlt, hnotgt]
    · by_cases hzero : a q - c₀ = 0
      · have heq : a q = c₀ := sub_eq_zero.mp hzero
        simp [s, sign₀, hmC₀, heq]
      · have hpos : 0 < a q - c₀ := lt_of_le_of_ne (le_of_not_gt hneg) (Ne.symm hzero)
        have hgt : c₀ < a q := sub_pos.mp hpos
        have hnotlt : ¬ a q < c₀ := not_lt_of_ge (le_of_lt hgt)
        simp [s, sign₀, hmC₀, hzero, hgt, hnotlt]
  have hQqMeas : MeasurableSet Qq := by
    let A : Set (Fin d → ℝ) :=
      Set.pi Set.univ (fun i => Set.Ioo (x₀.q i - r_q) (x₀.q i + r_q))
    let f : GKEK.Pos d → Fin d → ℝ := fun x => x
    have hA : MeasurableSet A := by
      change MeasurableSet (Set.pi Set.univ
        (fun i => Set.Ioo (x₀.q i - r_q) (x₀.q i + r_q)))
      exact (measurableSet_pi Set.countable_univ).2
        (Or.inl fun _ _ => measurableSet_Ioo)
    have hset : Qq = f ⁻¹' A := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, A, f, Qq, Set.mem_pi,
        Set.mem_univ, Set.mem_Ioo]
      constructor
      · intro hq i _
        have hi := abs_lt.mp (hq i)
        constructor <;> linarith
      · intro hq i
        have hi := hq i (by trivial)
        rw [abs_lt]
        constructor <;> linarith
    have hmp : MeasurePreserving f volume volume := by
      simpa [f] using (PiLp.volume_preserving_ofLp (ι := Fin d))
    rw [hset]
    exact hmp.measurable hA
  have hsignIntegral : ∫ q in Qq, s q ∂volume = ∫ q in Qq, sign₀ q ∂volume := by
    apply setIntegral_congr_fun hQqMeas
    exact fun q _ => hsigma q
  have hsg : ∀ q, g q = h₀ q := by
    intro q
    change s q - (volume Qq).toReal⁻¹ * ∫ y in Qq, s y ∂volume =
      sign₀ q - (∫ y in Qq, sign₀ y ∂volume) / (2 * r_q) ^ d
    rw [hsigma q, hsignIntegral, hQqVolumeReal]
    ring
  have hmeanG : ∫ q in Qq, g q ∂volume = 0 := by
    calc
      ∫ q in Qq, g q ∂volume = ∫ q in Qq, h₀ q ∂volume := by
        apply setIntegral_congr_fun hQqMeas
        exact fun q _ => hsg q
      _ = 0 := hSignFacts.1
  have hboundG : ∀ᵐ q ∂μq, |g q| ≤ 2 := by
    filter_upwards [] with q
    rw [hsg q]
    exact hSignFacts.2.1 q
  let signScalar : ℝ → ℝ := fun t => if c₀ < t then 1 else if t < c₀ then -1 else 0
  have hsignScalarMeasurable : Measurable signScalar := by
    dsimp [signScalar]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
        measurable_const)
  have hsignScalarEq : sign₀ = fun q => signScalar (a q) := by
    funext q
    simp [sign₀, signScalar, sub_pos]
  have hsignAEMeasurable : AEMeasurable sign₀ μq := by
    rw [hsignScalarEq]
    exact hsignScalarMeasurable.comp_aemeasurable
      ha.aestronglyMeasurable.aemeasurable
  have hh₀AEMeasurable : AEMeasurable h₀ μq := by
    dsimp [h₀]
    exact hsignAEMeasurable.sub_const _
  have hh₀AEStronglyMeasurable : AEStronglyMeasurable h₀ μq :=
    hh₀AEMeasurable.aestronglyMeasurable
  have hgAEStronglyMeasurable : AEStronglyMeasurable g μq := by
    refine hh₀AEStronglyMeasurable.congr ?_
    exact ae_of_all μq fun q => (hsg q).symm
  have hgTop : MemLp g (⊤ : ℝ≥0∞) μq := memLp_top_of_bound hgAEStronglyMeasurable 2 hboundG
  have hLq : 0 < 2 * r_q := by positivity
  have hdivQ : Qq = {q : GKEK.Pos d | ∀ i : Fin d, |q i - x₀.q i| < (2 * r_q) / 2} := hQqCube
  obtain ⟨W, DW, hW01, hWtop, hWdiv, hWsupport, hWbound, hWbound2⟩ :=
    GKEK.Internal.Wells.poisson_moment_l1_divergence_solver hd θ hθsmooth hθcompact
      hθsupport hθunit x₀.q (2 * r_q) hLq Qq hdivQ g hgTop hmeanG hboundG
  have hWbound' := hWbound
  rw [eLpNorm_norm W hWtop.aestronglyMeasurable] at hWbound'
  have hMomentResult := hForW W DW hW01 hWdiv hWsupport hWtop hWbound' hWbound2
  rcases hMomentResult with
    ⟨Wm, hWm, hWmL2, hDWm, hWboundApprox, hWae, hsignPair, hpairIdentity, hpairEstimate⟩
  have hw1 : MemLp (fun q => a q - m) 1 μq := by
    have ha1 : MemLp a 1 μq := ha.mono_exponent (by norm_num)
    have hm1 : MemLp (fun _ : GKEK.Pos d => m) 1 μq := memLp_const m
    change MemLp (a - fun _ : GKEK.Pos d => m) 1 μq
    exact ha1.sub hm1
  have hLift := poissonMomentL1QLiftNorm x₀ r_q r_p (fun q => a q - m) hw1 hQpFinite
  have hz2bound : eLpNorm z 2 μQ ≤ ENNReal.ofReal Cvel * eLpNorm G 2 μQ := by
    simpa [z, a, Qp, μQ] using (hvelocity u G hSob hu hG).2
  have hz2mem : MemLp z 2 μQ := by
    rw [memLp_iff]
    exact lt_of_le_of_lt hz2bound
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG.eLpNorm_lt_top)
  have hz1 : MemLp z 1 μQ := hz2mem.mono_exponent (by norm_num)
  have hzInt : Integrable z μQ := memLp_one_iff_integrable.mp hz1
  have hu1 : MemLp u 1 μQ := hu.mono_exponent (by norm_num)
  have huInt : Integrable u μQ := memLp_one_iff_integrable.mp hu1
  have hm1Q : MemLp (fun _ : GKEK.Phase d => m) 1 μQ := memLp_const m
  have huMinusM : MemLp (fun x => u x - m) 1 μQ := by
    change MemLp (u - fun _ : GKEK.Phase d => m) 1 μQ
    exact hu1.sub hm1Q
  have huMinusMInt : Integrable (fun x => u x - m) μQ :=
    memLp_one_iff_integrable.mp huMinusM
  have hLiftInt : Integrable (fun x : GKEK.Phase d => a x.q - m) μQ :=
    memLp_one_iff_integrable.mp hLift.1
  let cfull : ℝ := (μQ Set.univ).toReal⁻¹ * ∫ x, u x ∂μQ
  have hmeanShift :
      (μQ Set.univ).toReal⁻¹ * ∫ x, (u x - m) ∂μQ = cfull - m := by
    dsimp [cfull]
    rw [integral_sub huInt (integrable_const m), integral_const]
    simp only [smul_eq_mul, Measure.real]
    field_simp [ne_of_gt hμQRealPos]
  have hcenterIntegral := poissonMomentL1RecenterIntegral μQ (fun x => u x - m)
    huMinusMInt hμQRealPos
  have hcenterFinal :
      ∫ x, |u x - cfull| ∂μQ ≤ 2 * ∫ x, |u x - m| ∂μQ := by
    have hpoint : ∀ x : GKEK.Phase d,
        |(u x - m) - ((μQ Set.univ).toReal⁻¹ *
          ∫ y, (u y - m) ∂μQ)| = |u x - cfull| := by
      intro x
      rw [hmeanShift]
      congr 1
      ring
    calc
      ∫ x, |u x - cfull| ∂μQ =
          ∫ x, |(u x - m) - ((μQ Set.univ).toReal⁻¹ *
            ∫ y, (u y - m) ∂μQ)| ∂μQ := by
        apply integral_congr_ae
        exact ae_of_all μQ fun x => (hpoint x).symm
      _ ≤ 2 * ∫ x, |u x - m| ∂μQ := hcenterIntegral
  have hdecompPoint : ∀ x, |u x - m| ≤ |z x| + |a x.q - m| := by
    intro x
    have hident : u x - m = z x + (a x.q - m) := by
      dsimp [z]
      ring
    rw [hident]
    exact abs_add_le _ _
  have hdecompIntegral :
      ∫ x, |u x - m| ∂μQ ≤
        ∫ x, |z x| ∂μQ + ∫ x, |a x.q - m| ∂μQ := by
    calc
      ∫ x, |u x - m| ∂μQ ≤ ∫ x, (|z x| + |a x.q - m|) ∂μQ :=
        integral_mono_ae huMinusMInt.norm (hzInt.norm.add hLiftInt.norm)
          (ae_of_all μQ fun x => hdecompPoint x)
      _ = ∫ x, |z x| ∂μQ + ∫ x, |a x.q - m| ∂μQ :=
        integral_add hzInt.norm hLiftInt.norm
  have hZCompare := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (p := (1 : ℝ≥0∞)) (q := (2 : ℝ≥0∞)) (by norm_num) hz1.aestronglyMeasurable
  have hZCompare' : eLpNorm z 1 μQ ≤ eLpNorm z 2 μQ * μQ Set.univ ^ (1 / 2 : ℝ) := by
    have htemp := hZCompare
    norm_num [ENNReal.toReal_ofNat] at htemp
    simpa using htemp
  have hμQhalfFinite : μQ Set.univ ^ (1 / 2 : ℝ) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt hμQFinite)
  have hZcompareRightFinite :
      eLpNorm z 2 μQ * μQ Set.univ ^ (1 / 2 : ℝ) < ⊤ :=
    ENNReal.mul_lt_top hz2mem.eLpNorm_lt_top hμQhalfFinite
  have hZ1bound : (eLpNorm z 1 μQ).toReal ≤ VQhalf * Cvel * (eLpNorm G 2 μQ).toReal := by
    calc
      (eLpNorm z 1 μQ).toReal ≤
          (eLpNorm z 2 μQ * μQ Set.univ ^ (1 / 2 : ℝ)).toReal :=
        ENNReal.toReal_mono (ne_of_lt hZcompareRightFinite) hZCompare'
      _ = (eLpNorm z 2 μQ).toReal * VQhalf := by
        rw [ENNReal.toReal_mul]
      _ ≤ (Cvel * (eLpNorm G 2 μQ).toReal) * VQhalf := by
        have hGscaledFinite : ENNReal.ofReal Cvel * eLpNorm G 2 μQ < ⊤ :=
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG.eLpNorm_lt_top
        have hZtoReal := ENNReal.toReal_mono (ne_of_lt hGscaledFinite) hz2bound
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCvel] at hZtoReal
        exact mul_le_mul_of_nonneg_right hZtoReal hVQhalf
      _ = VQhalf * Cvel * (eLpNorm G 2 μQ).toReal := by ring
  have hLiftBound :
      (eLpNorm (fun x : GKEK.Phase d => a x.q - m) 1 μQ).toReal ≤
        Vp * Cpair * ((eLpNorm G 2 μQ).toReal + (eLpNorm r 1 μQ).toReal) := by
    rw [hLift.2]
    have hpEstimate :
        (eLpNorm (fun q => a q - m) 1 (volume.restrict Qq)).toReal ≤
          Cpair * ((eLpNorm G 2 μQ).toReal + (eLpNorm r 1 μQ).toReal) := by
      change (eLpNorm (fun q => a q - m) 1 (volume.restrict Qq)).toReal ≤
        Cpair * ((eLpNorm G 2 μQ).toReal + (eLpNorm r 1 μQ).toReal) at hpairEstimate
      exact hpairEstimate
    have hVp' : Vp = (volume Qp).toReal := by
      change ((volume.restrict Qp) Set.univ).toReal = (volume Qp).toReal
      rw [Measure.restrict_apply_univ]
    rw [← hVp']
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hpEstimate hVp
  have hcenterLp :
      (eLpNorm (fun x : GKEK.Phase d => u x - cfull) 1 μQ).toReal ≤
        2 * (eLpNorm (fun x => u x - m) 1 μQ).toReal := by
    change (eLpNorm (u - fun _ : GKEK.Phase d => cfull) 1 μQ).toReal ≤
      2 * (eLpNorm (u - fun _ : GKEK.Phase d => m) 1 μQ).toReal
    have hcenterMem : MemLp (fun x : GKEK.Phase d => u x - cfull) 1 μQ := by
      change MemLp (u - fun _ : GKEK.Phase d => cfull) 1 μQ
      exact hu1.sub (memLp_const cfull)
    have hcenterInt : Integrable (fun x : GKEK.Phase d => u x - cfull) μQ :=
      memLp_one_iff_integrable.mp hcenterMem
    have hcenterInt' : Integrable (u - fun _ : GKEK.Phase d => cfull) μQ := by
      change Integrable (fun x : GKEK.Phase d => u x - cfull) μQ
      exact hcenterInt
    have huMinusMInt' : Integrable (u - fun _ : GKEK.Phase d => m) μQ := by
      change Integrable (fun x : GKEK.Phase d => u x - m) μQ
      exact huMinusMInt
    rw [poissonMomentL1_eLpNormOne_eq_integral hcenterInt',
      poissonMomentL1_eLpNormOne_eq_integral huMinusMInt']
    exact hcenterFinal
  have hdecompLp :
      (eLpNorm (fun x => u x - m) 1 μQ).toReal ≤
        (eLpNorm z 1 μQ).toReal +
          (eLpNorm (fun x : GKEK.Phase d => a x.q - m) 1 μQ).toReal := by
    rw [poissonMomentL1_eLpNormOne_eq_integral huMinusMInt,
      poissonMomentL1_eLpNormOne_eq_integral hzInt,
      poissonMomentL1_eLpNormOne_eq_integral hLiftInt]
    exact hdecompIntegral
  have hGnonneg : 0 ≤ (eLpNorm G 2 μQ).toReal := ENNReal.toReal_nonneg
  have hrnonneg : 0 ≤ (eLpNorm r 1 μQ).toReal := ENNReal.toReal_nonneg
  have hfinal :
      (eLpNorm (fun x : GKEK.Phase d => u x - cfull) 1 μQ).toReal ≤
        C_Q * ((eLpNorm G 2 μQ).toReal + (eLpNorm r 1 μQ).toReal) := by
    dsimp [C_Q]
    have hbound :
        (eLpNorm (fun x : GKEK.Phase d => u x - cfull) 1 μQ).toReal ≤
          2 * (VQhalf * Cvel * (eLpNorm G 2 μQ).toReal +
            Vp * Cpair * ((eLpNorm G 2 μQ).toReal + (eLpNorm r 1 μQ).toReal)) :=
      hcenterLp.trans (mul_le_mul_of_nonneg_left
        (hdecompLp.trans (add_le_add hZ1bound hLiftBound)) (by norm_num))
    have hcoeff1 : 0 ≤ VQhalf * Cvel := mul_nonneg hVQhalf hCvel
    have hcoeff2 : 0 ≤ Vp * Cpair := mul_nonneg hVp (le_of_lt hCpair)
    nlinarith [mul_nonneg hcoeff1 hrnonneg]
  have hmeanTarget :
      cfull = (volume Q).toReal⁻¹ * ∫ y in Q, u y ∂volume := by
    simp [cfull, μQ, Q]
  simpa [hmeanTarget, Q, μQ] using hfinal


end GKEK.Internal.Wells
