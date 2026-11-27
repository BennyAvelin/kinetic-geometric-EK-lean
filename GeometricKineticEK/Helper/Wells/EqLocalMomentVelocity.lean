/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs
public import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.MeasureTheory.Function.Lp.Iterated
import GeometricKineticEK.Helper.Wells.EqLocalMomentVelocity.IntegralMulL2
import GeometricKineticEK.Helper.Wells.EqLocalMomentVelocity.WeightedProductMomentL2
import GeometricKineticEK.Helper.Wells.EqLocalMomentVelocity.WeightedPoincareWirtingerL2
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Bases

/-!
# Local moment velocity estimate

Local measure and section lemmas for equation (eq:local-moment-velocity). -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace GKEK.Internal.Wells

local instance instEqLocalMomentVelocityFactTwoLe : Fact (1 ≤ (2 : ℝ≥0∞)) :=
  ⟨by norm_num⟩
local instance instEqLocalMomentVelocityFactTwoNeTop : Fact ((2 : ℝ≥0∞) ≠ ⊤) :=
  ⟨by norm_num⟩

private theorem phaseProductCube_measurePreserving {d : ℕ} (x₀ : GKEK.Phase d)
    (r_q r_p : ℝ) :
    MeasurePreserving (fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2)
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
  have hQq : MeasurableSet Qq := by
    simp only [Qq]
    measurability
  have hQp : MeasurableSet Qp := by
    simp only [Qp]
    measurability
  have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp x).1)
    fun_prop
  have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp x).2)
    fun_prop
  have hD : MeasurableSet (phaseProductCube x₀ r_q r_p) := by
    change MeasurableSet {x : GKEK.Phase d | x.q ∈ Qq ∧ x.p ∈ Qp}
    exact (hQq.preimage hq.measurable).inter (hQp.preimage hp.measurable)
  have hrestrict := hf.restrict_preimage hD
  have hprod : (volume.restrict Qq).prod (volume.restrict Qp) =
      (volume : Measure (GKEK.Pos d × GKEK.Pos d)).restrict (Qq ×ˢ Qp) := by
    exact Measure.prod_restrict Qq Qp
  simpa only [hpre, ← hprod] using hrestrict

private theorem phaseCube_product_measurePreserving {d : ℕ} (x₀ : GKEK.Phase d)
    (r_q r_p : ℝ) :
    MeasurePreserving (fun x : GKEK.Phase d => (x.q, x.p))
      (volume.restrict (phaseProductCube x₀ r_q r_p))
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
  have hpre : g ⁻¹' (Qq ×ˢ Qp) = phaseProductCube x₀ r_q r_p := by
    ext x
    simp [g, Qq, Qp, phaseProductCube]
  have hQq : MeasurableSet Qq := by simp only [Qq]; measurability
  have hQp : MeasurableSet Qp := by simp only [Qp]; measurability
  have hrestrict := hg.restrict_preimage (hQq.prod hQp)
  have hprod : (volume.restrict Qq).prod (volume.restrict Qp) =
      (volume : Measure (GKEK.Pos d × GKEK.Pos d)).restrict (Qq ×ˢ Qp) :=
    Measure.prod_restrict Qq Qp
  simpa only [g, hpre, ← hprod] using hrestrict

private theorem memLp_phaseCube_sections {d : ℕ} (x₀ : GKEK.Phase d)
    (r_q r_p : ℝ) (f : GKEK.Phase d → ℝ)
    (hf : MemLp f 2 (volume.restrict (phaseProductCube x₀ r_q r_p))) :
    ∀ᵐ q ∂(volume.restrict {q : GKEK.Pos d | ∀ i : Fin d,
        |q i - x₀.q i| < r_q}),
      MemLp (fun p : GKEK.Pos d => f (GKEK.Phase.mk q p)) 2
        (volume.restrict {p : GKEK.Pos d | ∀ i : Fin d,
          |p i - x₀.p i| < r_p}) := by
  let Qq : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - x₀.q i| < r_q}
  let Qp : Set (GKEK.Pos d) := {p | ∀ i : Fin d, |p i - x₀.p i| < r_p}
  let μq : Measure (GKEK.Pos d) := volume.restrict Qq
  let μp : Measure (GKEK.Pos d) := volume.restrict Qp
  let g : GKEK.Pos d × GKEK.Pos d → ℝ := fun y => f (GKEK.Phase.mk y.1 y.2)
  have hprod : MemLp g 2 (μq.prod μp) := by
    exact hf.comp_measurePreserving (phaseProductCube_measurePreserving x₀ r_q r_p)
  have hmeas : AEStronglyMeasurable g (μq.prod μp) := hprod.aestronglyMeasurable
  have hsection_meas : ∀ᵐ q ∂μq, AEStronglyMeasurable (fun p => g (q, p)) μp :=
    hmeas.prodMk_left
  have hsq : Integrable (fun y => g y ^ 2) (μq.prod μp) := hprod.integrable_sq
  have hsection_sq : ∀ᵐ q ∂μq, Integrable (fun p => g (q, p) ^ 2) μp :=
    hsq.prod_right_ae
  filter_upwards [hsection_meas, hsection_sq] with q hmq hsq
  have hmem := (memLp_two_iff_integrable_sq hmq).2 hsq
  simpa only [g, μp, Qp] using hmem

private theorem memLp_phaseCube_vector_sections {d : ℕ} (x₀ : GKEK.Phase d)
    (r_q r_p : ℝ) (f : GKEK.Phase d → GKEK.Pos d)
    (hf : MemLp f 2 (volume.restrict (phaseProductCube x₀ r_q r_p))) :
    ∀ᵐ q ∂(volume.restrict {q : GKEK.Pos d | ∀ i : Fin d,
        |q i - x₀.q i| < r_q}),
      MemLp (fun p : GKEK.Pos d => f (GKEK.Phase.mk q p)) 2
        (volume.restrict {p : GKEK.Pos d | ∀ i : Fin d,
          |p i - x₀.p i| < r_p}) := by
  let Qq : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - x₀.q i| < r_q}
  let Qp : Set (GKEK.Pos d) := {p | ∀ i : Fin d, |p i - x₀.p i| < r_p}
  let μq : Measure (GKEK.Pos d) := volume.restrict Qq
  let μp : Measure (GKEK.Pos d) := volume.restrict Qp
  let g : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d := fun y => f (GKEK.Phase.mk y.1 y.2)
  have hprod : MemLp g 2 (μq.prod μp) := by
    exact hf.comp_measurePreserving (phaseProductCube_measurePreserving x₀ r_q r_p)
  have hmeas : AEStronglyMeasurable g (μq.prod μp) := hprod.aestronglyMeasurable
  have hsection_meas : ∀ᵐ q ∂μq, AEStronglyMeasurable (fun p => g (q, p)) μp :=
    hmeas.prodMk_left
  have hsq : Integrable (fun y => ‖g y‖ ^ 2) (μq.prod μp) :=
    (memLp_two_iff_integrable_sq_norm hmeas).1 hprod
  have hsection_sq : ∀ᵐ q ∂μq, Integrable (fun p => ‖g (q, p)‖ ^ 2) μp :=
    hsq.prod_right_ae
  filter_upwards [hsection_meas, hsection_sq] with q hmq hsq
  have hmem := (memLp_two_iff_integrable_sq_norm hmq).2 hsq
  simpa only [g, μp, Qp] using hmem

/-- The coordinate cube is open, for the slice construction in equation (eq:local-moment-velocity).
-/
theorem positionCube_isOpen {d : ℕ} (c : GKEK.Pos d) (r : ℝ) :
    IsOpen {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r} := by
  have hcoord (i : Fin d) : Continuous (fun q : GKEK.Pos d => q i) := by
    change Continuous (fun q : PiLp 2 (fun _ : Fin d => ℝ) => q.ofLp i)
    exact PiLp.continuous_apply 2 _ i
  have hi (i : Fin d) : IsOpen {q : GKEK.Pos d | |q i - c i| < r} :=
    isOpen_lt (continuous_abs.comp ((hcoord i).sub continuous_const)) continuous_const
  have hset : {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r} =
      ⋂ i : Fin d, {q : GKEK.Pos d | |q i - c i| < r} := by
    ext q
    simp
  rw [hset]
  exact isOpen_iInter_of_finite hi

private theorem phaseCube_isOpen {d : ℕ} (x₀ : GKEK.Phase d) (r_q r_p : ℝ) :
    IsOpen (phaseProductCube x₀ r_q r_p) := by
  have hqcont (i : Fin d) : Continuous (fun x : GKEK.Phase d => x.q i) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      ((WithLp.ofLp x).1 : GKEK.Pos d) i)
    exact (PiLp.continuous_apply 2 _ i).comp
      (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d))
  have hpcont (i : Fin d) : Continuous (fun x : GKEK.Phase d => x.p i) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      ((WithLp.ofLp x).2 : GKEK.Pos d) i)
    exact (PiLp.continuous_apply 2 _ i).comp
      (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d))
  have hq (i : Fin d) : IsOpen {x : GKEK.Phase d | |x.q i - x₀.q i| < r_q} :=
    isOpen_lt (continuous_abs.comp ((hqcont i).sub continuous_const)) continuous_const
  have hp (i : Fin d) : IsOpen {x : GKEK.Phase d | |x.p i - x₀.p i| < r_p} :=
    isOpen_lt (continuous_abs.comp ((hpcont i).sub continuous_const)) continuous_const
  have hset : phaseProductCube x₀ r_q r_p =
      (⋂ i : Fin d, {x : GKEK.Phase d | |x.q i - x₀.q i| < r_q}) ∩
      (⋂ i : Fin d, {x : GKEK.Phase d | |x.p i - x₀.p i| < r_p}) := by
    ext x
    simp [phaseProductCube]
  rw [hset]
  exact (isOpen_iInter_of_finite hq).inter (isOpen_iInter_of_finite hp)

/-- The open coordinate cube used for momentum slices in equation (eq:local-moment-velocity). -/
def positionCubeOpens {d : ℕ} (c : GKEK.Pos d) (r : ℝ) : TopologicalSpace.Opens (GKEK.Pos d) :=
  ⟨{q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r}, positionCube_isOpen c r⟩

private theorem compactPositionCubeClosure {d : ℕ} (c : GKEK.Pos d) (r : ℝ) :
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

private theorem positionCube_convex {d : ℕ} (c : GKEK.Pos d) (r : ℝ) :
    Convex ℝ {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r} := by
  have hcoord (i : Fin d) :
      Convex ℝ {q : GKEK.Pos d | |q i - c i| < r} := by
    let I : Set ℝ := Set.Ioo (c i - r) (c i + r)
    have hI : Convex ℝ I := convex_Ioo _ _
    have heq : {q : GKEK.Pos d | |q i - c i| < r} =
        (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' I := by
      ext q
      simp only [I, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioo]
      simp only [EuclideanSpace.proj, PiLp.proj_apply]
      rw [abs_lt]
      constructor <;> intro h <;> constructor <;> linarith
    rw [heq]
    exact hI.linear_preimage _
  rw [show {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r} =
      ⋂ i : Fin d, {q : GKEK.Pos d | |q i - c i| < r} by ext q; simp]
  exact convex_iInter hcoord

private theorem positionCube_measure_pos {d : ℕ} (c : GKEK.Pos d) (r : ℝ)
    (hr : 0 < r) :
    0 < volume {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r} := by
  apply (positionCube_isOpen c r).measure_pos (μ := volume)
  exact ⟨c, fun i => by simpa using hr⟩

private theorem positionCube_isBounded {d : ℕ} (c : GKEK.Pos d) (r : ℝ) :
    Bornology.IsBounded {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r} := by
  exact (compactPositionCubeClosure c r).isBounded.subset subset_closure

private theorem integral_eq_integral_of_tsupport_subset {E : Type*}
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

private theorem weakMomentumTensorTest {d : ℕ} (x₀ : GKEK.Phase d)
    (r_q r_p : ℝ) (u : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d)
    (hweak : GKEK.HasWeakMomentumGradientOn (phaseProductCube x₀ r_q r_p) u G)
    (χ η : GKEK.Pos d → ℝ) (hχ_smooth : ContDiff ℝ ∞ χ)
    (hχ_compact : HasCompactSupport χ)
    (hχ_support : tsupport χ ⊆
      {q : GKEK.Pos d | ∀ k : Fin d, |q k - x₀.q k| < r_q})
    (hη_smooth : ContDiff ℝ ∞ η) (hη_compact : HasCompactSupport η)
    (hη_support : tsupport η ⊆
      {p : GKEK.Pos d | ∀ k : Fin d, |p k - x₀.p k| < r_p}) (i : Fin d) :
    ∫ x in phaseProductCube x₀ r_q r_p,
        u x * χ x.q * fderiv ℝ η x.p (EuclideanSpace.single i 1) ∂volume =
      -∫ x in phaseProductCube x₀ r_q r_p,
        G x i * χ x.q * η x.p ∂volume := by
  classical
  let ψ : GKEK.Phase d → ℝ := fun x => χ x.q * η x.p
  have hψ_smooth : ContDiff ℝ ∞ ψ := by
    have hq_smooth : ContDiff ℝ ∞ (fun x : GKEK.Phase d => x.q) := by
      change ContDiff ℝ ∞ (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d))
      exact (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).contDiff
    have hp_smooth : ContDiff ℝ ∞ (fun x : GKEK.Phase d => x.p) := by
      change ContDiff ℝ ∞ (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d))
      exact (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).contDiff
    have hχq : ContDiff ℝ ∞ (fun x : GKEK.Phase d => χ x.q) := by
      change ContDiff ℝ ∞ (χ ∘ fun x : GKEK.Phase d => x.q)
      exact hχ_smooth.comp hq_smooth
    have hηp : ContDiff ℝ ∞ (fun x : GKEK.Phase d => η x.p) := by
      change ContDiff ℝ ∞ (η ∘ fun x : GKEK.Phase d => x.p)
      exact hη_smooth.comp hp_smooth
    exact hχq.mul hηp
  have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
    change Continuous (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d))
    exact (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous
  have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
    change Continuous (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d))
    exact (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous
  let ePhase : GKEK.Phase d ≃ₜ (GKEK.Pos d × GKEK.Pos d) :=
    WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)
  have hK : IsCompact (ePhase ⁻¹' (tsupport χ ×ˢ tsupport η)) := by
    apply ePhase.isCompact_preimage.mpr
    exact hχ_compact.prod hη_compact
  have hψ_support : tsupport ψ ⊆ ePhase ⁻¹' (tsupport χ ×ˢ tsupport η) := by
    apply closure_minimal ?_ hK.isClosed
    intro x hx
    change ψ x ≠ 0 at hx
    change (x.q, x.p) ∈ tsupport χ ×ˢ tsupport η
    constructor
    · apply subset_closure
      change χ x.q ≠ 0
      intro hxχ
      apply hx
      simp [ψ, hxχ]
    · apply subset_closure
      change η x.p ≠ 0
      intro hxη
      apply hx
      simp [ψ, hxη]
  have hψ_compact : HasCompactSupport ψ := by
    change IsCompact (tsupport ψ)
    exact hK.of_isClosed_subset (isClosed_tsupport _) hψ_support
  have hψ_cube : tsupport ψ ⊆ phaseProductCube x₀ r_q r_p := by
    intro x hx
    have hx' := hψ_support hx
    change (x.q, x.p) ∈ tsupport χ ×ˢ tsupport η at hx'
    apply (mem_phaseProductCube x₀ x r_q r_p).2
    constructor
    · intro k
      exact hχ_support (show x.q ∈ tsupport χ from hx'.1) k
    · intro k
      exact hη_support (show x.p ∈ tsupport η from hx'.2) k
  have hpartial : ∀ x : GKEK.Phase d,
      GKEK.phaseMomentumPartial ψ i x =
        χ x.q * fderiv ℝ η x.p (EuclideanSpace.single i 1) := by
    intro x
    have hηdiff : DifferentiableAt ℝ η x.p := hη_smooth.differentiable (by simp) x.p
    change fderiv ℝ (fun p : GKEK.Pos d => χ x.q * η p) x.p
        (EuclideanSpace.single i 1) = _
    rw [fderiv_const_mul hηdiff (χ x.q)]
    simp
  have hDmeas : MeasurableSet (phaseProductCube x₀ r_q r_p) :=
    hweak.1.measurableSet
  rcases hweak with ⟨_, _, _, _, hIBP⟩
  have hIBP' := hIBP ψ ⟨hψ_smooth, hψ_compact⟩ hψ_cube i
  calc
    ∫ x in phaseProductCube x₀ r_q r_p,
        u x * χ x.q * fderiv ℝ η x.p (EuclideanSpace.single i 1) ∂volume =
      ∫ x in phaseProductCube x₀ r_q r_p, u x * GKEK.phaseMomentumPartial ψ i x ∂volume := by
        apply setIntegral_congr_ae
        · exact hDmeas
        · filter_upwards with x
          intro hx
          rw [hpartial]
          ring
    _ = -∫ x in phaseProductCube x₀ r_q r_p, G x i * ψ x ∂volume := hIBP'
    _ = -∫ x in phaseProductCube x₀ r_q r_p,
        G x i * χ x.q * η x.p ∂volume := by
        congr 1
        apply setIntegral_congr_ae
        · exact hDmeas
        · filter_upwards with x
          intro hx
          simp [ψ]
          ring

set_option linter.style.haveILetI false in
private theorem weakMomentumSectionTest {d : ℕ} (x₀ : GKEK.Phase d)
    (r_q r_p : ℝ) (u : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d)
    (hweak : GKEK.HasWeakMomentumGradientOn (phaseProductCube x₀ r_q r_p) u G)
    (hu : MemLp u 2 (volume.restrict (phaseProductCube x₀ r_q r_p)))
    (hG : MemLp G 2 (volume.restrict (phaseProductCube x₀ r_q r_p)))
    (χ : GKEK.Pos d → ℝ) (hχ_smooth : ContDiff ℝ ∞ χ)
    (hχ_compact : HasCompactSupport χ)
    (hχ_support : tsupport χ ⊆
      {q : GKEK.Pos d | ∀ k : Fin d, |q k - x₀.q k| < r_q})
    (ψ : GKEK.Pos d → ℝ) (hψ_smooth : ContDiff ℝ ∞ ψ)
    (hψ_compact : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆
      {p : GKEK.Pos d | ∀ k : Fin d, |p k - x₀.p k| < r_p}) (i : Fin d) :
    (∫ q in {q : GKEK.Pos d | ∀ k : Fin d, |q k - x₀.q k| < r_q},
      χ q * ∫ p in {p : GKEK.Pos d | ∀ k : Fin d, |p k - x₀.p k| < r_p},
        u (GKEK.Phase.mk q p) * fderiv ℝ ψ p (EuclideanSpace.single i 1) +
          G (GKEK.Phase.mk q p) i * ψ p ∂volume ∂volume = 0) ∧
      Integrable (fun q => ∫ p in {p : GKEK.Pos d | ∀ k : Fin d,
        |p k - x₀.p k| < r_p},
          u (GKEK.Phase.mk q p) * fderiv ℝ ψ p (EuclideanSpace.single i 1) +
            G (GKEK.Phase.mk q p) i * ψ p ∂volume)
        (volume.restrict {q : GKEK.Pos d | ∀ k : Fin d, |q k - x₀.q k| < r_q}) := by
  classical
  let Qq : Set (GKEK.Pos d) := {q | ∀ k : Fin d, |q k - x₀.q k| < r_q}
  let Qp : Set (GKEK.Pos d) := {p | ∀ k : Fin d, |p k - x₀.p k| < r_p}
  let μq : Measure (GKEK.Pos d) := volume.restrict Qq
  let μp : Measure (GKEK.Pos d) := volume.restrict Qp
  let μprod : Measure (GKEK.Pos d × GKEK.Pos d) := μq.prod μp
  have hq_finite : μq Set.univ < (⊤ : ℝ≥0∞) := by
    change (volume.restrict Qq) Set.univ < (⊤ : ℝ≥0∞)
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (show Qq ⊆ closure Qq from subset_closure)).trans_lt
      (compactPositionCubeClosure x₀.q r_q).measure_lt_top
  have hp_finite : μp Set.univ < (⊤ : ℝ≥0∞) := by
    change (volume.restrict Qp) Set.univ < (⊤ : ℝ≥0∞)
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (show Qp ⊆ closure Qp from subset_closure)).trans_lt
      (compactPositionCubeClosure x₀.p r_p).measure_lt_top
  letI instEqLocalMomentVelocityPositionFinite : IsFiniteMeasure μq := ⟨hq_finite⟩
  letI instEqLocalMomentVelocityMomentumFinite : IsFiniteMeasure μp := ⟨hp_finite⟩
  letI instEqLocalMomentVelocityProductFinite : IsFiniteMeasure μprod := by
    infer_instance
  let fU : GKEK.Pos d × GKEK.Pos d → ℝ := fun y => u (GKEK.Phase.mk y.1 y.2)
  let fG : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d := fun y => G (GKEK.Phase.mk y.1 y.2)
  have hMP := phaseProductCube_measurePreserving x₀ r_q r_p
  have hUprod : MemLp fU 2 μprod := by
    exact hu.comp_measurePreserving hMP
  have hGprod : MemLp fG 2 μprod := by
    exact hG.comp_measurePreserving hMP
  have hUintegrable : Integrable fU μprod := by
    apply memLp_one_iff_integrable.mp
    exact hUprod.mono_exponent (by norm_num)
  let coordL : GKEK.Pos d →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  have hGiAesm : AEStronglyMeasurable (fun y => fG y i) μprod := by
    have hcoord : Continuous (fun x : GKEK.Pos d => x i) :=
      PiLp.continuous_apply 2 _ i
    exact (hcoord.comp_aestronglyMeasurable hGprod.aestronglyMeasurable)
  have hGimem : MemLp (fun y => fG y i) 2 μprod := by
    exact hGprod.of_le_mul hGiAesm (Filter.Eventually.of_forall fun y => by
      change ‖coordL (fG y)‖ ≤ ‖coordL‖ * ‖fG y‖
      exact coordL.le_opNorm _)
  have hGiIntegrable : Integrable (fun y => fG y i) μprod := by
    apply memLp_one_iff_integrable.mp
    exact hGimem.mono_exponent (by norm_num)
  have hχcont : Continuous χ := hχ_smooth.continuous
  have hψcont : Continuous ψ := hψ_smooth.continuous
  let dψ : GKEK.Pos d → ℝ := fun p => fderiv ℝ ψ p (EuclideanSpace.single i 1)
  have hdψ_smooth : ContDiff ℝ ∞ dψ := by
    have hfd : ContDiff ℝ ∞ (fderiv ℝ ψ) :=
      (contDiff_infty_iff_fderiv.mp hψ_smooth).2
    exact hfd.clm_apply contDiff_const
  have hdψcont : Continuous dψ := hdψ_smooth.continuous
  have hχbdd0 : ∃ C : ℝ, ∀ x, ‖χ x‖ ≤ C :=
    hχcont.bounded_above_of_compact_support hχ_compact
  have hψbdd0 : ∃ C : ℝ, ∀ x, ‖ψ x‖ ≤ C :=
    hψcont.bounded_above_of_compact_support hψ_compact
  have hdψbdd0 : ∃ C : ℝ, ∀ x, ‖dψ x‖ ≤ C :=
    hdψcont.bounded_above_of_compact_support
      (hψ_compact.fderiv_apply ℝ (EuclideanSpace.single i 1))
  obtain ⟨Cχ, hCχ⟩ := hχbdd0
  obtain ⟨Cψ, hCψ⟩ := hψbdd0
  obtain ⟨Cdψ, hCdψ⟩ := hdψbdd0
  let Bχ : ℝ := max Cχ 0
  let Bψ : ℝ := max Cψ 0
  let Bdψ : ℝ := max Cdψ 0
  have hBχ : 0 ≤ Bχ := le_max_right _ _
  have hBψ : 0 ≤ Bψ := le_max_right _ _
  have hBdψ : 0 ≤ Bdψ := le_max_right _ _
  have hχbound (x : GKEK.Pos d) : ‖χ x‖ ≤ Bχ := (hCχ x).trans (le_max_left _ _)
  have hψbound (x : GKEK.Pos d) : ‖ψ x‖ ≤ Bψ := (hCψ x).trans (le_max_left _ _)
  have hdψbound (x : GKEK.Pos d) : ‖dψ x‖ ≤ Bdψ := (hCdψ x).trans (le_max_left _ _)
  let A : GKEK.Pos d × GKEK.Pos d → ℝ := fun y => fU y * dψ y.2
  let B : GKEK.Pos d × GKEK.Pos d → ℝ := fun y => fG y i * ψ y.2
  have hA : Integrable A μprod := by
    apply hUintegrable.mul_bdd
    · exact (hdψcont.comp continuous_snd).aestronglyMeasurable
    · filter_upwards with y
      change ‖dψ y.2‖ ≤ Bdψ
      exact hdψbound y.2
  have hB : Integrable B μprod := by
    apply hGiIntegrable.mul_bdd
    · exact (hψcont.comp continuous_snd).aestronglyMeasurable
    · filter_upwards with y
      change ‖ψ y.2‖ ≤ Bψ
      exact hψbound y.2
  let F1 : GKEK.Pos d × GKEK.Pos d → ℝ := fun y => χ y.1 * A y
  let F2 : GKEK.Pos d × GKEK.Pos d → ℝ := fun y => χ y.1 * B y
  have hF1 : Integrable F1 μprod := by
    have hmul := hA.mul_bdd (hχcont.comp continuous_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => hχbound y.1)
    exact hmul.congr (Filter.Eventually.of_forall fun y => by simp [F1, mul_comm])
  have hF2 : Integrable F2 μprod := by
    have hmul := hB.mul_bdd (hχcont.comp continuous_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => hχbound y.1)
    exact hmul.congr (Filter.Eventually.of_forall fun y => by simp [F2, mul_comm])
  have hTensor := weakMomentumTensorTest x₀ r_q r_p u G hweak χ ψ
    hχ_smooth hχ_compact (by simpa [Qq] using hχ_support)
    hψ_smooth hψ_compact (by simpa [Qp] using hψ_support) i
  let ePhase : GKEK.Phase d ≃ₜ (GKEK.Pos d × GKEK.Pos d) :=
    WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)
  have hEmbed : MeasurableEmbedding ePhase.symm := ePhase.symm.measurableEmbedding
  let g1 : GKEK.Phase d → ℝ := fun x => u x * χ x.q * dψ x.p
  let g2 : GKEK.Phase d → ℝ := fun x => G x i * χ x.q * ψ x.p
  have hF1eq : ∫ y, F1 y ∂μprod = ∫ x in phaseProductCube x₀ r_q r_p, g1 x ∂volume := by
    calc
      ∫ y, F1 y ∂μprod = ∫ y, g1 (GKEK.Phase.mk y.1 y.2) ∂μprod := by
        apply integral_congr_ae
        filter_upwards with y
        simp [F1, A, fU, g1, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
        ring
      _ = ∫ x, g1 x ∂(volume.restrict (phaseProductCube x₀ r_q r_p)) := by
        simpa [μprod] using hMP.integral_comp hEmbed g1
  have hF2eq : ∫ y, F2 y ∂μprod = ∫ x in phaseProductCube x₀ r_q r_p, g2 x ∂volume := by
    calc
      ∫ y, F2 y ∂μprod = ∫ y, g2 (GKEK.Phase.mk y.1 y.2) ∂μprod := by
        apply integral_congr_ae
        filter_upwards with y
        simp [F2, B, fG, g2, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
        ring
      _ = ∫ x, g2 x ∂(volume.restrict (phaseProductCube x₀ r_q r_p)) := by
        simpa [μprod] using hMP.integral_comp hEmbed g2
  have hsum0 : ∫ y, F1 y + F2 y ∂μprod = 0 := by
    calc
      ∫ y, F1 y + F2 y ∂μprod =
          (∫ x in phaseProductCube x₀ r_q r_p, g1 x ∂volume) +
            (∫ x in phaseProductCube x₀ r_q r_p, g2 x ∂volume) := by
          rw [integral_add hF1 hF2, hF1eq, hF2eq]
      _ = 0 := by rw [hTensor]; ring
  have hsumFubini : ∫ q, ∫ p, F1 (q, p) + F2 (q, p) ∂μp ∂μq = 0 := by
    calc
      ∫ q, ∫ p, F1 (q, p) + F2 (q, p) ∂μp ∂μq =
          ∫ y, F1 y + F2 y ∂μprod := (integral_prod _ (hF1.add hF2)).symm
      _ = 0 := hsum0
  have hAsec : ∀ᵐ q ∂μq, Integrable (fun p => A (q, p)) μp := hA.prod_right_ae
  have hBsec : ∀ᵐ q ∂μq, Integrable (fun p => B (q, p)) μp := hB.prod_right_ae
  have hsectionEq : ∀ᵐ q ∂μq,
      (∫ p, F1 (q, p) + F2 (q, p) ∂μp) =
        χ q * ∫ p, A (q, p) + B (q, p) ∂μp := by
    filter_upwards [hAsec, hBsec] with q hAq hBq
    have hF1q : Integrable (fun p => F1 (q, p)) μp := by
      simpa [F1, mul_comm] using hAq.mul_const (χ q)
    have hF2q : Integrable (fun p => F2 (q, p)) μp := by
      simpa [F2, mul_comm] using hBq.mul_const (χ q)
    calc
      ∫ p, F1 (q, p) + F2 (q, p) ∂μp =
          (∫ p, χ q * A (q, p) ∂μp) + (∫ p, χ q * B (q, p) ∂μp) := by
            rw [integral_add hF1q hF2q]
      _ = χ q * (∫ p, A (q, p) + B (q, p) ∂μp) := by
            rw [integral_const_mul, integral_const_mul, integral_add hAq hBq]
            ring
  have hsectionEq' :
      ∫ q in Qq, χ q * ∫ p in Qp,
        u (GKEK.Phase.mk q p) * dψ p + G (GKEK.Phase.mk q p) i * ψ p ∂volume ∂volume = 0 := by
    have hcongr : ∫ q, ∫ p, F1 (q, p) + F2 (q, p) ∂μp ∂μq =
        ∫ q, χ q * ∫ p, A (q, p) + B (q, p) ∂μp ∂μq := by
      apply integral_congr_ae
      filter_upwards [hsectionEq] with q hq
      exact hq
    rw [hcongr] at hsumFubini
    simpa [μq, μp, A, B, fU, fG, dψ, Qq, Qp] using hsumFubini
  refine ⟨?_, ?_⟩
  · simpa [Qq, Qp] using hsectionEq'
  · have hR := (hA.add hB).integral_prod_left
    simpa [μq, μp, A, B, fU, fG, dψ, Qq, Qp] using hR

private def momentumTestDerivative {d : ℕ} (Qp : TopologicalSpace.Opens (GKEK.Pos d)) (i : Fin d)
    (ψ : TestFunction Qp ℝ ⊤) : GKEK.Pos d → ℝ :=
  fun p => fderiv ℝ ψ p (EuclideanSpace.single i 1)

private theorem memLp_momentumTestDerivative {d : ℕ}
    (Qp : TopologicalSpace.Opens (GKEK.Pos d)) (i : Fin d)
    (ψ : TestFunction Qp ℝ ⊤) :
    MemLp (momentumTestDerivative Qp i ψ) 2 (volume.restrict (Qp : Set (GKEK.Pos d))) := by
  have hfd : ContDiff ℝ ∞ (fderiv ℝ ψ) :=
    (contDiff_infty_iff_fderiv.mp ψ.contDiff).2
  have hcont : Continuous (momentumTestDerivative Qp i ψ) := by
    exact (hfd.clm_apply contDiff_const).continuous
  have hcpt : HasCompactSupport (momentumTestDerivative Qp i ψ) :=
    ψ.hasCompactSupport.fderiv_apply ℝ (EuclideanSpace.single i 1)
  exact hcont.memLp_of_hasCompactSupport hcpt

private def momentumTestJet {d : ℕ} (Qp : TopologicalSpace.Opens (GKEK.Pos d))
    (i : Fin d) (ψ : TestFunction Qp ℝ ⊤) :
    Lp ℝ (2 : ℝ≥0∞) (volume.restrict (Qp : Set (GKEK.Pos d))) ×
      Lp ℝ (2 : ℝ≥0∞) (volume.restrict (Qp : Set (GKEK.Pos d))) :=
  (TauCeti.testFunctionLp 2 ψ,
    (memLp_momentumTestDerivative Qp i ψ).toLp (momentumTestDerivative Qp i ψ))

private theorem momentumTestJet_apply_ae {d : ℕ}
    (Qp : TopologicalSpace.Opens (GKEK.Pos d)) (i : Fin d)
    (ψ : TestFunction Qp ℝ ⊤) :
    ∀ᵐ p ∂(volume.restrict (Qp : Set (GKEK.Pos d))),
      (momentumTestJet Qp i ψ).1 p = ψ p ∧
        (momentumTestJet Qp i ψ).2 p = momentumTestDerivative Qp i ψ p := by
  filter_upwards [TauCeti.testFunctionLp_apply_ae 2 ψ,
    (memLp_momentumTestDerivative Qp i ψ).coeFn_toLp] with p hp hdp
  exact ⟨hp, hdp⟩

set_option linter.style.haveILetI false in
private theorem weakMomentumSectionResidual_ae {d : ℕ} (x₀ : GKEK.Phase d)
    (r_q r_p : ℝ) (u : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d)
    (hweak : GKEK.HasWeakMomentumGradientOn (phaseProductCube x₀ r_q r_p) u G)
    (hu : MemLp u 2 (volume.restrict (phaseProductCube x₀ r_q r_p)))
    (hG : MemLp G 2 (volume.restrict (phaseProductCube x₀ r_q r_p)))
    (ψ : GKEK.Pos d → ℝ) (hψ_smooth : ContDiff ℝ ∞ ψ)
    (hψ_compact : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆
      {p : GKEK.Pos d | ∀ k : Fin d, |p k - x₀.p k| < r_p}) (i : Fin d) :
    ∀ᵐ q ∂(volume.restrict
      {q : GKEK.Pos d | ∀ k : Fin d, |q k - x₀.q k| < r_q}),
      ∫ p in {p : GKEK.Pos d | ∀ k : Fin d, |p k - x₀.p k| < r_p},
        u (GKEK.Phase.mk q p) * fderiv ℝ ψ p (EuclideanSpace.single i 1) +
          G (GKEK.Phase.mk q p) i * ψ p ∂volume = 0 := by
  classical
  let Qq : Set (GKEK.Pos d) := {q | ∀ k : Fin d, |q k - x₀.q k| < r_q}
  let Qp : Set (GKEK.Pos d) := {p | ∀ k : Fin d, |p k - x₀.p k| < r_p}
  let μq : Measure (GKEK.Pos d) := volume.restrict Qq
  let μp : Measure (GKEK.Pos d) := volume.restrict Qp
  let R : GKEK.Pos d → ℝ := fun q =>
    ∫ p in Qp, u (GKEK.Phase.mk q p) * fderiv ℝ ψ p (EuclideanSpace.single i 1) +
      G (GKEK.Phase.mk q p) i * ψ p ∂volume
  let χ0 : GKEK.Pos d → ℝ := fun _ => 0
  have hχ0smooth : ContDiff ℝ ∞ χ0 := by fun_prop
  have hχ0compact : HasCompactSupport χ0 := by simp [HasCompactSupport, χ0]
  have hχ0support : tsupport χ0 ⊆ Qq := by simp [χ0]
  have htest0 := weakMomentumSectionTest x₀ r_q r_p u G hweak hu hG χ0
    hχ0smooth hχ0compact (by simpa [Qq] using hχ0support) ψ hψ_smooth hψ_compact
    (by simpa [Qp] using hψ_support) i
  have hRint : Integrable R μq := by
    simpa [R, Qp, μq] using htest0.2
  have hRloc : LocallyIntegrableOn R Qq volume := by
    intro q hq
    refine ⟨Qq, self_mem_nhdsWithin, ?_⟩
    change Integrable R (volume.restrict Qq)
    exact hRint
  have hzero := (positionCube_isOpen x₀.q r_q).ae_eq_zero_of_integral_contDiff_smul_eq_zero
    hRloc (fun χ hχsmooth hχcompact hχsupport => by
      have htest := weakMomentumSectionTest x₀ r_q r_p u G hweak hu hG χ
        hχsmooth hχcompact (by simpa [Qq] using hχsupport) ψ hψ_smooth hψ_compact
        (by simpa [Qp] using hψ_support) i
      have hχbound0 : ∃ C : ℝ, ∀ q, ‖χ q‖ ≤ C :=
        hχsmooth.continuous.bounded_above_of_compact_support hχcompact
      obtain ⟨Cχ, hCχ⟩ := hχbound0
      let Bχ : ℝ := max Cχ 0
      have hBχ : 0 ≤ Bχ := le_max_right _ _
      have hχbound (q : GKEK.Pos d) : ‖χ q‖ ≤ Bχ :=
        (hCχ q).trans (le_max_left _ _)
      have hpairμq : Integrable (fun q => R q * χ q) μq := by
        exact hRint.mul_bdd
          (hχsmooth.continuous.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
          (Filter.Eventually.of_forall hχbound)
      have hpair : Integrable (fun q => χ q * R q) volume := by
        have hsupp : Function.support (fun q => χ q * R q) ⊆ Qq := by
          intro q hq
          have hqχ : q ∈ Function.support χ := Function.support_mul_subset_left χ R hq
          exact hχsupport (subset_tsupport χ hqχ)
        have hpairOn : IntegrableOn (fun q => χ q * R q) Qq volume := by
          change Integrable (fun q => χ q * R q) (volume.restrict Qq)
          simpa [μq, mul_comm] using hpairμq
        exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hpairOn
      have hsetint := integral_eq_integral_of_tsupport_subset
        (positionCube_isOpen x₀.q r_q).measurableSet hpair
        (tsupport_mul_subset_left.trans hχsupport)
      have htestint : ∫ q, χ q * R q ∂μq = 0 := by
        simpa [R, μq, Qq, Qp] using htest.1
      simpa [R, smul_eq_mul] using hsetint.symm.trans htestint)
  have hqmeas : MeasurableSet Qq := (positionCube_isOpen x₀.q r_q).measurableSet
  have hzero_restrict : ∀ᵐ q ∂μq, R q = 0 := by
    rw [ae_restrict_iff' hqmeas]
    exact hzero
  simpa [R, μq, Qq, Qp] using hzero_restrict

set_option linter.style.haveILetI false in
private theorem exists_dense_momentumTestJet {d : ℕ}
    (Qp : TopologicalSpace.Opens (GKEK.Pos d)) (i : Fin d) :
    ∃ seq : ℕ → Set.range (momentumTestJet Qp i), DenseRange seq := by
  classical
  let H :=
    (Lp ℝ (2 : ℝ≥0∞) (volume.restrict (Qp : Set (GKEK.Pos d)))) ×
      Lp ℝ (2 : ℝ≥0∞) (volume.restrict (Qp : Set (GKEK.Pos d)))
  have hLpSecondCountable :
      SecondCountableTopology (Lp ℝ (2 : ℝ≥0∞)
        (volume.restrict (Qp : Set (GKEK.Pos d)))) := by
    infer_instance
  letI instEqLocalMomentVelocityScalarLpSecondCountable :
      SecondCountableTopology (Lp ℝ (2 : ℝ≥0∞)
        (volume.restrict (Qp : Set (GKEK.Pos d)))) := hLpSecondCountable
  letI instEqLocalMomentVelocityJetSecondCountable : SecondCountableTopology H := by
    infer_instance
  letI instEqLocalMomentVelocityRangeSecondCountable :
      SecondCountableTopology (Set.range (momentumTestJet Qp i)) := by
    infer_instance
  letI instEqLocalMomentVelocityRangeSeparable :
      TopologicalSpace.SeparableSpace (Set.range (momentumTestJet Qp i)) := by
    infer_instance
  have hne : Nonempty (Set.range (momentumTestJet Qp i)) :=
    ⟨momentumTestJet Qp i 0, ⟨0, rfl⟩⟩
  exact TopologicalSpace.exists_dense_seq (Set.range (momentumTestJet Qp i))

set_option maxHeartbeats 400000 in -- The countable test-jet argument nests Fubini, distributional uniqueness, and Lp continuity.
set_option linter.style.haveILetI false in
/-- For equation (eq:local-moment-velocity), the distributional momentum gradient restricts to a
W¹,² function on almost every momentum slice. -/
theorem local_moment_velocity_sectionW1p {d : ℕ} (x₀ : GKEK.Phase d)
    (r_q r_p : ℝ) (u : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d)
    (hweak : GKEK.HasWeakMomentumGradientOn (phaseProductCube x₀ r_q r_p) u G)
    (hu : MemLp u 2 (volume.restrict (phaseProductCube x₀ r_q r_p)))
    (hG : MemLp G 2 (volume.restrict (phaseProductCube x₀ r_q r_p))) :
    ∀ᵐ q ∂(volume.restrict
      {q : GKEK.Pos d | ∀ k : Fin d, |q k - x₀.q k| < r_q}),
      ∃ w : TauCeti.W1p volume (positionCubeOpens x₀.p r_p) 2,
        TauCeti.W1p.value w =ᵐ[volume.restrict
          {p : GKEK.Pos d | ∀ k : Fin d, |p k - x₀.p k| < r_p}]
          (fun p => u (GKEK.Phase.mk q p)) ∧
        TauCeti.W1p.gradient w =ᵐ[volume.restrict
          {p : GKEK.Pos d | ∀ k : Fin d, |p k - x₀.p k| < r_p}]
          (fun p => G (GKEK.Phase.mk q p)) := by
  classical
  let Qq : Set (GKEK.Pos d) := {q | ∀ k : Fin d, |q k - x₀.q k| < r_q}
  let Qp : Set (GKEK.Pos d) := {p | ∀ k : Fin d, |p k - x₀.p k| < r_p}
  let QqOpen := positionCubeOpens x₀.q r_q
  let QpOpen := positionCubeOpens x₀.p r_p
  let μq : Measure (GKEK.Pos d) := volume.restrict Qq
  let μp : Measure (GKEK.Pos d) := volume.restrict (QpOpen : Set (GKEK.Pos d))
  have huSections := memLp_phaseCube_sections x₀ r_q r_p u hu
  have hGSections := memLp_phaseCube_vector_sections x₀ r_q r_p G hG
  let denseSeq (i : Fin d) : ℕ → Set.range (momentumTestJet QpOpen i) :=
    Classical.choose (exists_dense_momentumTestJet QpOpen i)
  have hdense (i : Fin d) : DenseRange (denseSeq i) :=
    Classical.choose_spec (exists_dense_momentumTestJet QpOpen i)
  let denseTest (i : Fin d) (n : ℕ) : TestFunction QpOpen ℝ ⊤ :=
    Classical.choose (denseSeq i n).property
  have hdenseTest (i : Fin d) (n : ℕ) :
      momentumTestJet QpOpen i (denseTest i n) = (denseSeq i n).val :=
    Classical.choose_spec (denseSeq i n).property
  have hresAE (i : Fin d) (n : ℕ) : ∀ᵐ q ∂μq,
      ∫ p in Qp,
        u (GKEK.Phase.mk q p) *
            fderiv ℝ (denseTest i n) p (EuclideanSpace.single i 1) +
          G (GKEK.Phase.mk q p) i * denseTest i n p ∂volume = 0 := by
    simpa [μq, Qq, Qp, QpOpen] using
      weakMomentumSectionResidual_ae x₀ r_q r_p u G hweak hu hG (denseTest i n)
        (denseTest i n).contDiff (denseTest i n).hasCompactSupport
        (denseTest i n).tsupport_subset i
  have hresAll : ∀ᵐ q ∂μq, ∀ (i : Fin d) (n : ℕ),
      ∫ p in Qp,
        u (GKEK.Phase.mk q p) *
            fderiv ℝ (denseTest i n) p (EuclideanSpace.single i 1) +
          G (GKEK.Phase.mk q p) i * denseTest i n p ∂volume = 0 := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    exact fun n => hresAE i n
  filter_upwards [huSections, hGSections, hresAll] with q huq hGq hres
  let uSec : GKEK.Pos d → ℝ := fun p => u (GKEK.Phase.mk q p)
  let Gsec : GKEK.Pos d → GKEK.Pos d := fun p => G (GKEK.Phase.mk q p)
  have hpfinite : μp Set.univ < (⊤ : ℝ≥0∞) := by
    change (volume.restrict Qp) Set.univ < (⊤ : ℝ≥0∞)
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (show Qp ⊆ closure Qp from subset_closure)).trans_lt
      (compactPositionCubeClosure x₀.p r_p).measure_lt_top
  letI instEqLocalMomentVelocitySliceFinite : IsFiniteMeasure μp := ⟨hpfinite⟩
  have huqLp : MemLp uSec 2 μp := by
    simpa [μp, QpOpen, positionCubeOpens, Qp, uSec] using huq
  have hGqLp : MemLp Gsec 2 μp := by
    simpa [μp, QpOpen, positionCubeOpens, Qp, Gsec] using hGq
  have huInt : Integrable uSec μp := by
    apply memLp_one_iff_integrable.mp
    exact huqLp.mono_exponent (by norm_num)
  let coordL (i : Fin d) : GKEK.Pos d →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  have hGcoord (i : Fin d) : MemLp (fun p => Gsec p i) 2 μp := by
    apply hGqLp.of_le_mul (c := ‖coordL i‖)
    · exact ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable
        hGqLp.aestronglyMeasurable)
    · filter_upwards with p
      change ‖coordL i (Gsec p)‖ ≤ ‖coordL i‖ * ‖Gsec p‖
      exact (coordL i).le_opNorm _
  have hGcoordInt (i : Fin d) : Integrable (fun p => Gsec p i) μp := by
    apply memLp_one_iff_integrable.mp
    exact (hGcoord i).mono_exponent (by norm_num)
  let uLp : Lp ℝ (2 : ℝ≥0∞) μp := huqLp.toLp uSec
  let gLp (i : Fin d) : Lp ℝ (2 : ℝ≥0∞) μp := (hGcoord i).toLp (fun p => Gsec p i)
  let H := (Lp ℝ (2 : ℝ≥0∞) μp) × (Lp ℝ (2 : ℝ≥0∞) μp)
  let pairing (i : Fin d) : H →L[ℝ] ℝ :=
    ((innerSL ℝ (gLp i)).comp (ContinuousLinearMap.fst ℝ _ _)) +
      ((innerSL ℝ uLp).comp (ContinuousLinearMap.snd ℝ _ _))
  have hpairFormula (i : Fin d) (ψ : TestFunction QpOpen ℝ ⊤) :
      pairing i (momentumTestJet QpOpen i ψ) =
        ∫ p in Qp,
          uSec p * fderiv ℝ ψ p (EuclideanSpace.single i 1) + Gsec p i * ψ p ∂volume := by
    have hsumIntegrable :
        Integrable (fun p => (momentumTestJet QpOpen i ψ).1 p * gLp i p) μp ∧
          Integrable (fun p => (momentumTestJet QpOpen i ψ).2 p * uLp p) μp := by
      exact ⟨by
          simpa [μp, mul_comm] using
            (MeasureTheory.L2.integrable_inner (𝕜 := ℝ)
              (gLp i) ((momentumTestJet QpOpen i ψ).1)),
        by
          simpa [μp, mul_comm] using
            (MeasureTheory.L2.integrable_inner (𝕜 := ℝ)
              uLp ((momentumTestJet QpOpen i ψ).2))⟩
    calc
      pairing i (momentumTestJet QpOpen i ψ) =
      inner ℝ (gLp i) (momentumTestJet QpOpen i ψ).1 +
            inner ℝ uLp (momentumTestJet QpOpen i ψ).2 := by
          change inner ℝ (gLp i) _ + inner ℝ uLp _ = _
          rfl
      _ = ∫ p, gLp i p * (momentumTestJet QpOpen i ψ).1 p +
            uLp p * (momentumTestJet QpOpen i ψ).2 p ∂μp := by
          rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
          simp_rw [RCLike.inner_apply, conj_trivial]
          rw [← integral_add hsumIntegrable.1 hsumIntegrable.2]
          apply integral_congr_ae
          filter_upwards with p
          ring
      _ = ∫ p in Qp,
            uSec p * fderiv ℝ ψ p (EuclideanSpace.single i 1) +
              Gsec p i * ψ p ∂volume := by
          apply integral_congr_ae
          filter_upwards [huqLp.coeFn_toLp, (hGcoord i).coeFn_toLp,
            momentumTestJet_apply_ae QpOpen i ψ] with p hpU hpG hpTest
          rw [hpU, hpG, hpTest.1, hpTest.2]
          simp only [uSec, momentumTestDerivative]
          ring
  have hpairSeqZero (i : Fin d) (n : ℕ) :
      pairing i ((denseSeq i n).val) = 0 := by
    rw [← hdenseTest i n, hpairFormula]
    exact hres i n
  have hpairRangeZero (i : Fin d) :
      (fun y : Set.range (momentumTestJet QpOpen i) => pairing i y.1) = fun _ => 0 := by
    have hcont : Continuous (fun y : Set.range (momentumTestJet QpOpen i) => pairing i y.1) :=
      (pairing i).continuous.comp continuous_subtype_val
    apply (hdense i).equalizer hcont continuous_const
    funext n
    exact hpairSeqZero i n
  have hpairTestZero (i : Fin d) (ψ : TestFunction QpOpen ℝ ⊤) :
      pairing i (momentumTestJet QpOpen i ψ) = 0 := by
    let y : Set.range (momentumTestJet QpOpen i) :=
      ⟨momentumTestJet QpOpen i ψ, ⟨ψ, rfl⟩⟩
    have hy := congrFun (hpairRangeZero i) y
    exact hy
  have htestIdentity (i : Fin d) (ψ : TestFunction QpOpen ℝ ⊤) :
      ∫ p in Qp,
        uSec p * fderiv ℝ ψ p (EuclideanSpace.single i 1) + Gsec p i * ψ p ∂volume = 0 := by
    rw [← hpairFormula i ψ]
    exact hpairTestZero i ψ
  have huLoc : LocallyIntegrableOn uSec Qp volume := by
    have hOn : IntegrableOn uSec Qp volume := by
      change Integrable uSec (volume.restrict Qp)
      simpa [μp, QpOpen, positionCubeOpens] using huInt
    exact hOn.locallyIntegrableOn
  have hGcoordLoc (i : Fin d) : LocallyIntegrableOn (fun p => Gsec p i) Qp volume := by
    have hOn : IntegrableOn (fun p => Gsec p i) Qp volume := by
      change Integrable (fun p => Gsec p i) (volume.restrict Qp)
      simpa [μp, QpOpen, positionCubeOpens] using hGcoordInt i
    exact hOn.locallyIntegrableOn
  have huLocOpen : LocallyIntegrableOn uSec (QpOpen : Set (GKEK.Pos d)) volume := by
    simpa [QpOpen, positionCubeOpens] using huLoc
  have hGcoordLocOpen (i : Fin d) :
      LocallyIntegrableOn (fun p => Gsec p i) (QpOpen : Set (GKEK.Pos d)) volume := by
    simpa [QpOpen, positionCubeOpens] using hGcoordLoc i
  have hLine (i : Fin d) :
      TauCeti.HasWeakLineDerivOn volume QpOpen uSec (fun p => Gsec p i)
        (EuclideanSpace.single i 1) := by
    refine (TauCeti.hasWeakLineDerivOn_iff huLocOpen (hGcoordLocOpen i)).2 ?_
    intro φ hφ hφcompact hφsupport
    let ψ : TestFunction QpOpen ℝ ⊤ := ⟨φ, hφ, hφcompact, hφsupport⟩
    have hidentity := htestIdentity i ψ
    have hψcont : Continuous φ := hφ.continuous
    have hdψcont : Continuous (fun p => fderiv ℝ φ p (EuclideanSpace.single i 1)) := by
      have hfd : ContDiff ℝ ∞ (fderiv ℝ φ) := (contDiff_infty_iff_fderiv.mp hφ).2
      exact (hfd.clm_apply contDiff_const).continuous
    have hψbound : ∃ C : ℝ, ∀ p, ‖φ p‖ ≤ C :=
      hψcont.bounded_above_of_compact_support hφcompact
    have hdψbound : ∃ C : ℝ, ∀ p,
        ‖fderiv ℝ φ p (EuclideanSpace.single i 1)‖ ≤ C :=
      hdψcont.bounded_above_of_compact_support
        (hφcompact.fderiv_apply ℝ (EuclideanSpace.single i 1))
    obtain ⟨Cψ, hCψ⟩ := hψbound
    obtain ⟨Cdψ, hCdψ⟩ := hdψbound
    let Bψ : ℝ := max Cψ 0
    let Bdψ : ℝ := max Cdψ 0
    have hBψ : 0 ≤ Bψ := le_max_right Cψ (0 : ℝ)
    have hBdψ : 0 ≤ Bdψ := le_max_right Cdψ (0 : ℝ)
    have hAμp : Integrable (fun p => uSec p * fderiv ℝ φ p (EuclideanSpace.single i 1)) μp := by
      exact huInt.mul_bdd
        (hdψcont.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
        (Filter.Eventually.of_forall fun p =>
          (hCdψ p).trans (le_max_left Cdψ (0 : ℝ)))
    have hBμp : Integrable (fun p => Gsec p i * φ p) μp := by
      exact (hGcoordInt i).mul_bdd
        (hψcont.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
        (Filter.Eventually.of_forall fun p =>
          (hCψ p).trans (le_max_left Cψ (0 : ℝ)))
    have hsuppA : Function.support
        (fun p => uSec p * fderiv ℝ φ p (EuclideanSpace.single i 1)) ⊆ Qp := by
      intro p hp
      have hdp : p ∈ Function.support (fun p => fderiv ℝ φ p (EuclideanSpace.single i 1)) :=
        Function.support_mul_subset_right _ _ hp
      exact hφsupport (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)
        (subset_tsupport _ hdp))
    have hsuppB : Function.support (fun p => Gsec p i * φ p) ⊆ Qp := by
      intro p hp
      exact hφsupport (subset_tsupport _ (Function.support_mul_subset_right _ _ hp))
    have hA : Integrable (fun p => uSec p * fderiv ℝ φ p (EuclideanSpace.single i 1)) volume :=
      (integrableOn_iff_integrable_of_support_subset hsuppA).mp (by
        change Integrable (fun p => uSec p * fderiv ℝ φ p (EuclideanSpace.single i 1))
          (volume.restrict Qp)
        exact hAμp)
    have hB : Integrable (fun p => Gsec p i * φ p) volume :=
      (integrableOn_iff_integrable_of_support_subset hsuppB).mp (by
        change Integrable (fun p => Gsec p i * φ p) (volume.restrict Qp)
        exact hBμp)
    have hAsupp : tsupport
        (fun p => uSec p * fderiv ℝ φ p (EuclideanSpace.single i 1)) ⊆ Qp :=
      (tsupport_mul_subset_right.trans
        (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1))).trans hφsupport
    have hBsupp : tsupport (fun p => Gsec p i * φ p) ⊆ Qp :=
      tsupport_mul_subset_right.trans hφsupport
    have hAset := integral_eq_integral_of_tsupport_subset QpOpen.isOpen.measurableSet hA hAsupp
    have hBset := integral_eq_integral_of_tsupport_subset QpOpen.isOpen.measurableSet hB hBsupp
    have hidentity' :
        ∫ p in Qp,
          uSec p * fderiv ℝ φ p (EuclideanSpace.single i 1) + Gsec p i * φ p ∂volume = 0 := by
      simpa [ψ] using hidentity
    have hsum0 :
        (∫ p, uSec p * fderiv ℝ φ p (EuclideanSpace.single i 1) ∂volume) +
          ∫ p, Gsec p i * φ p ∂volume = 0 := by
      rw [← hAset, ← hBset, ← integral_add hAμp hBμp]
      simpa [μp, QpOpen, positionCubeOpens, Qp] using hidentity'
    have hparts :
        ∫ p, uSec p * fderiv ℝ φ p (EuclideanSpace.single i 1) ∂volume =
          -∫ p, Gsec p i * φ p ∂volume := by linarith
    have hline : ∀ p, lineDeriv ℝ φ p (EuclideanSpace.single i 1) =
        fderiv ℝ φ p (EuclideanSpace.single i 1) := by
      intro p
      exact ((hφ.differentiable (by simp)) p).lineDeriv_eq_fderiv
    calc
      ∫ p, lineDeriv ℝ φ p (EuclideanSpace.single i 1) • uSec p ∂volume =
          ∫ p, uSec p * fderiv ℝ φ p (EuclideanSpace.single i 1) ∂volume := by
            apply integral_congr_ae
            filter_upwards with p
            rw [hline p, smul_eq_mul]
            ring
      _ = -∫ p, φ p * Gsec p i ∂volume := by
            rw [hparts]
            congr 1
            apply integral_congr_ae
            filter_upwards with p
            ring
  let b : Module.Basis (Fin d) ℝ (GKEK.Pos d) :=
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let D : GKEK.Pos d → GKEK.Pos d →L[ℝ] ℝ :=
    fun p => InnerProductSpace.toDual ℝ (GKEK.Pos d) (Gsec p)
  have hD : MemLp D 2 μp := by
    apply hGqLp.of_le_mul (c := 1)
    · exact (InnerProductSpace.toDual ℝ (GKEK.Pos d)).continuous.comp_aestronglyMeasurable
        hGq.aestronglyMeasurable
    · filter_upwards with p
      simp [D]
  have hF : TauCeti.HasWeakFDerivOn volume QpOpen uSec D := by
    apply b.hasWeakFDerivOn_of_forall huLoc
    intro i
    have hdirection : ∀ p, D p (b i) = Gsec p i := by
      intro p
      simp [D, b, InnerProductSpace.toDual_apply_apply,
        EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
    simpa [b, EuclideanSpace.basisFun_apply] using
      (hLine i).congr_ae_deriv (ae_of_all _ fun p => (hdirection p).symm)
  obtain ⟨w, hwvalue, hwgradient⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn huqLp hD hF
  refine ⟨w, hwvalue, ?_⟩
  filter_upwards [hwgradient] with p hp
  simpa [D] using hp

set_option linter.style.haveILetI false in
/-- Equation (eq:local-moment-velocity). -/
theorem local_moment_velocity {d : ℕ} (x₀ : GKEK.Phase d)
    (r_q r_p : ℝ) (_hrq : 0 < r_q) (_hrp : 0 < r_p) (ζ : GKEK.Pos d → ℝ)
    (hζ_smooth : ContDiff ℝ ∞ ζ)
    (hζ_support : tsupport ζ ⊆
      {p : GKEK.Pos d | ∀ i : Fin d, |p i - x₀.p i| < r_p})
    (hζ_integral :
      ∫ p in {p : GKEK.Pos d | ∀ i : Fin d, |p i - x₀.p i| < r_p},
        ζ p ∂volume = 1) :
    ∃ C_Q : ℝ, 0 ≤ C_Q ∧ ∀ u : GKEK.Phase d → ℝ,
      ∀ G : GKEK.Phase d → GKEK.Pos d,
        GKEK.HasWeakMomentumGradientOn
          (phaseProductCube x₀ r_q r_p) u G →
        MemLp u 2 (volume.restrict (phaseProductCube x₀ r_q r_p)) →
        MemLp G 2 (volume.restrict (phaseProductCube x₀ r_q r_p)) →
        let a : GKEK.Pos d → ℝ := fun q =>
          ∫ p in {p : GKEK.Pos d | ∀ i : Fin d, |p i - x₀.p i| < r_p},
            u (GKEK.Phase.mk q p) * ζ p ∂volume
        let z : GKEK.Phase d → ℝ := fun x => u x - a x.q
        MemLp a 2
            (volume.restrict
              {q : GKEK.Pos d | ∀ i : Fin d, |q i - x₀.q i| < r_q}) ∧
          eLpNorm z 2 (volume.restrict (phaseProductCube x₀ r_q r_p)) ≤
            ENNReal.ofReal C_Q *
              eLpNorm G 2 (volume.restrict (phaseProductCube x₀ r_q r_p)) := by
  classical
  let Qq : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - x₀.q i| < r_q}
  let Qp : Set (GKEK.Pos d) := {p | ∀ i : Fin d, |p i - x₀.p i| < r_p}
  let μq : Measure (GKEK.Pos d) := volume.restrict Qq
  let μp : Measure (GKEK.Pos d) := volume.restrict Qp
  let μprod : Measure (GKEK.Pos d × GKEK.Pos d) := μq.prod μp
  let μphase : Measure (GKEK.Phase d) := volume.restrict (phaseProductCube x₀ r_q r_p)
  have hζcompact : HasCompactSupport ζ := by
    change IsCompact (tsupport ζ)
    apply (compactPositionCubeClosure x₀.p r_p).of_isClosed_subset (isClosed_tsupport ζ)
    exact hζ_support.trans subset_closure
  have hζvolume : MemLp ζ 2 volume :=
    hζ_smooth.continuous.memLp_of_hasCompactSupport hζcompact
  have hζmem : MemLp ζ 2 μp := by
    exact hζvolume.mono_measure Measure.restrict_le_self
  have hconv : Convex ℝ Qp := by
    exact positionCube_convex x₀.p r_p
  have hbounded : Bornology.IsBounded Qp := by
    exact positionCube_isBounded x₀.p r_p
  have hζunit : ∫ p in (positionCubeOpens x₀.p r_p : Set (GKEK.Pos d)),
      ζ p ∂volume = 1 := by
    simpa [positionCubeOpens, Qp] using hζ_integral
  obtain ⟨C_Q, hC_Q, hweighted⟩ :=
    exists_weighted_poincare_wirtinger_l2 (positionCubeOpens x₀.p r_p)
      hconv hbounded ζ (by simpa [μp, Qp, positionCubeOpens] using hζmem) hζunit
  refine ⟨C_Q, hC_Q, ?_⟩
  intro u G hweak hu hG
  let f : GKEK.Pos d × GKEK.Pos d → ℝ := fun y =>
    u (GKEK.Phase.mk y.1 y.2)
  let a : GKEK.Pos d → ℝ := fun q => ∫ p, f (q, p) * ζ p ∂μp
  let z : GKEK.Phase d → ℝ := fun x => u x - a x.q
  change MemLp a 2 μq ∧ eLpNorm z 2 μphase ≤
    ENNReal.ofReal C_Q * eLpNorm G 2 μphase
  have hmeasureForward : MeasurePreserving
      (fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2) μprod μphase := by
    simpa [μprod, μphase, μq, μp, Qq, Qp] using
      phaseProductCube_measurePreserving x₀ r_q r_p
  have hmeasureBackward : MeasurePreserving (fun x : GKEK.Phase d => (x.q, x.p))
      μphase μprod := by
    simpa [μprod, μphase, μq, μp, Qq, Qp] using
      phaseCube_product_measurePreserving x₀ r_q r_p
  have hμpfinite : μp Set.univ < (⊤ : ℝ≥0∞) := by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (show Qp ⊆ closure Qp from subset_closure)).trans_lt
      (compactPositionCubeClosure x₀.p r_p).measure_lt_top
  letI instEqLocalMomentVelocityFiniteMomentumCube : IsFiniteMeasure μp := ⟨hμpfinite⟩
  have hUprod : MemLp f 2 μprod := by
    convert hu.comp_measurePreserving hmeasureForward using 1
    rfl
  have hGprod : MemLp (fun y : GKEK.Pos d × GKEK.Pos d =>
      G (GKEK.Phase.mk y.1 y.2)) 2 μprod := by
    convert hG.comp_measurePreserving hmeasureForward using 1
    rfl
  have ha : MemLp a 2 μq := by
    simpa [a, f, μq, μp, μprod, Qq, Qp] using
      memLp_integral_mul_prod_right (f := f) (ζ := ζ) hUprod hζmem
  have haProd : MemLp (fun y : GKEK.Pos d × GKEK.Pos d => a y.1) 2 μprod :=
    ha.comp_fst μp
  have haPhase : MemLp (fun x : GKEK.Phase d => a x.q) 2 μphase := by
    convert haProd.comp_measurePreserving hmeasureBackward using 1
    rfl
  have hzPhase : MemLp z 2 μphase := by
    change MemLp (u - fun x : GKEK.Phase d => a x.q) 2 μphase
    exact hu.sub haPhase
  have hzProd : MemLp (fun y : GKEK.Pos d × GKEK.Pos d => f y - a y.1) 2 μprod := by
    exact hUprod.sub haProd
  have hzNormMap : eLpNorm z 2 μphase =
      eLpNorm (fun y : GKEK.Pos d × GKEK.Pos d => z (GKEK.Phase.mk y.1 y.2)) 2 μprod := by
    change eLpNorm z 2 μphase =
      eLpNorm (z ∘ fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2) 2 μprod
    exact (eLpNorm_comp_measurePreserving hzPhase.aestronglyMeasurable hmeasureForward).symm
  have hzComp : (fun y : GKEK.Pos d × GKEK.Pos d => z (GKEK.Phase.mk y.1 y.2)) =
      fun y => f y - a y.1 := by
    funext y
    simp [z, a, f, μp, Qp, GKEK.Phase.mk, GKEK.Phase.q]
  have hGNormMap : eLpNorm G 2 μphase =
      eLpNorm (fun y : GKEK.Pos d × GKEK.Pos d => G (GKEK.Phase.mk y.1 y.2)) 2 μprod := by
    change eLpNorm G 2 μphase =
      eLpNorm (G ∘ fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2) 2 μprod
    exact (eLpNorm_comp_measurePreserving hG.aestronglyMeasurable hmeasureForward).symm
  let sectionZNorm : GKEK.Pos d → ℝ≥0∞ := fun q =>
    eLpNorm (fun p => f (q, p) - a q) 2 μp
  let sectionGNorm : GKEK.Pos d → ℝ≥0∞ := fun q =>
    eLpNorm (fun p => G (GKEK.Phase.mk q p)) 2 μp
  have hW1pSections := local_moment_velocity_sectionW1p x₀ r_q r_p u G hweak hu hG
  have hslice : ∀ᵐ q ∂μq,
      sectionZNorm q ≤ ENNReal.ofReal C_Q * sectionGNorm q := by
    filter_upwards [hW1pSections] with q hq
    obtain ⟨w, hwvalue, hwgradient⟩ := hq
    have hvalueWeighted :
        ∫ p in Qp, TauCeti.W1p.value w p * ζ p ∂volume = a q := by
      apply integral_congr_ae
      filter_upwards [hwvalue] with p hp
      simp only [f, hp]
    have hleft : (fun p => f (q, p) - a q) =ᵐ[μp]
        (fun p => TauCeti.W1p.value w p -
          ∫ y in Qp, TauCeti.W1p.value w y * ζ y ∂volume) := by
      filter_upwards [hwvalue] with p hp
      simp only [f, hp, hvalueWeighted]
    have hright : (fun p => (TauCeti.W1p.gradient w) p) =ᵐ[μp]
        (fun p => G (GKEK.Phase.mk q p)) := by
      exact hwgradient
    calc
      sectionZNorm q = eLpNorm (fun p => TauCeti.W1p.value w p -
          ∫ y in Qp, TauCeti.W1p.value w y * ζ y ∂volume) 2 μp := by
        exact eLpNorm_congr_ae hleft
      _ ≤ ENNReal.ofReal C_Q * eLpNorm
          (TauCeti.W1p.gradient w : GKEK.Pos d → GKEK.Pos d) 2 μp := hweighted w
      _ = ENNReal.ofReal C_Q * sectionGNorm q := by
        congr 1
        exact eLpNorm_congr_ae hright
  have hsectionZMeas : AEStronglyMeasurable sectionZNorm μq :=
    hzProd.aestronglyMeasurable.eLpNorm_prod_right
  have hsectionGMeas : AEStronglyMeasurable sectionGNorm μq :=
    hGprod.aestronglyMeasurable.eLpNorm_prod_right
  have hiterZ : eLpNorm (fun y : GKEK.Pos d × GKEK.Pos d => f y - a y.1) 2 μprod =
      eLpNorm sectionZNorm 2 μq := by
    simpa [sectionZNorm, hzComp] using
      (TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm
        (f := fun y : GKEK.Pos d × GKEK.Pos d => f y - a y.1)
        hzProd.aestronglyMeasurable :
          eLpNorm (fun y : GKEK.Pos d × GKEK.Pos d => f y - a y.1) 2 μprod =
            eLpNorm (fun q => eLpNorm (fun p => f (q, p) - a q) 2 μp) 2 μq)
  have hiterG : eLpNorm (fun y : GKEK.Pos d × GKEK.Pos d =>
      G (GKEK.Phase.mk y.1 y.2)) 2 μprod = eLpNorm sectionGNorm 2 μq := by
    simpa [sectionGNorm] using
      (TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm
        (f := fun y : GKEK.Pos d × GKEK.Pos d => G (GKEK.Phase.mk y.1 y.2))
        hGprod.aestronglyMeasurable :
          eLpNorm (fun y : GKEK.Pos d × GKEK.Pos d =>
            G (GKEK.Phase.mk y.1 y.2)) 2 μprod =
              eLpNorm (fun q => eLpNorm (fun p => G (GKEK.Phase.mk q p)) 2 μp) 2 μq)
  have hprodEstimate : eLpNorm (fun y : GKEK.Pos d × GKEK.Pos d => f y - a y.1)
      2 μprod ≤ ENNReal.ofReal C_Q *
        eLpNorm (fun y : GKEK.Pos d × GKEK.Pos d => G (GKEK.Phase.mk y.1 y.2)) 2 μprod := by
    calc
      eLpNorm (fun y : GKEK.Pos d × GKEK.Pos d => f y - a y.1) 2 μprod =
          eLpNorm sectionZNorm 2 μq := hiterZ
      _ ≤ eLpNorm (fun q => ENNReal.ofReal C_Q * sectionGNorm q) 2 μq :=
        eLpNorm_mono_eNorm_ae hsectionZMeas hslice
      _ = ENNReal.ofReal C_Q * eLpNorm sectionGNorm 2 μq :=
        eLpNorm_const_mul_ennreal hsectionGMeas
      _ = ENNReal.ofReal C_Q * eLpNorm
          (fun y : GKEK.Pos d × GKEK.Pos d => G (GKEK.Phase.mk y.1 y.2)) 2 μprod := by
        rw [← hiterG]
  refine ⟨ha, ?_⟩
  rw [hzNormMap, hzComp, hGNormMap]
  exact hprodEstimate

end GKEK.Internal.Wells

