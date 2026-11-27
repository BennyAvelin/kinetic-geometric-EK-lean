/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqLocalMomentTest

/-!
# Local position moment identity

The position derivative of the fixed momentum moment is expressed through the velocity moment,
drift, and source terms (equation (eq:local-moment-identity)). -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal NNReal

namespace GKEK.Internal.Wells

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

private theorem isFiniteMeasure_restrict_positionCube {d : ℕ} (c : GKEK.Pos d)
    (r : ℝ) : IsFiniteMeasure
      (volume.restrict {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r}) := by
  apply isFiniteMeasure_restrict.mpr
  apply ne_of_lt
  refine lt_of_le_of_lt (measure_mono ?_) (compactPositionCubeClosure c r).measure_lt_top
  exact subset_closure

private theorem isFiniteMeasure_restrict_phaseProductCube {d : ℕ}
    (x₀ : GKEK.Phase d) (r_q r_p : ℝ) :
    IsFiniteMeasure (volume.restrict (phaseProductCube x₀ r_q r_p)) := by
  let ePhase : GKEK.Phase d ≃ₜ (GKEK.Pos d × GKEK.Pos d) :=
    WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)
  let K : Set (GKEK.Phase d) := ePhase ⁻¹' (closure
    {q : GKEK.Pos d | ∀ i : Fin d, |q i - x₀.q i| < r_q} ×ˢ closure
    {p : GKEK.Pos d | ∀ i : Fin d, |p i - x₀.p i| < r_p})
  have hK : IsCompact K := by
    apply ePhase.isCompact_preimage.mpr
    exact (compactPositionCubeClosure x₀.q r_q).prod
      (compactPositionCubeClosure x₀.p r_p)
  have hD : phaseProductCube x₀ r_q r_p ⊆ K := by
    intro x hx
    change (x.q, x.p) ∈ closure _ ×ˢ closure _
    rcases (mem_phaseProductCube x₀ x r_q r_p).mp hx with ⟨hq, hp⟩
    exact ⟨subset_closure hq, subset_closure hp⟩
  apply isFiniteMeasure_restrict.mpr
  apply ne_of_lt
  exact lt_of_le_of_lt (measure_mono hD) hK.measure_lt_top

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
    simp [f, Qq, Qp, phaseProductCube, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p]
  have hQq : MeasurableSet Qq := by
    dsimp [Qq]
    measurability
  have hQp : MeasurableSet Qp := by
    dsimp [Qp]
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
      (volume : Measure (GKEK.Pos d × GKEK.Pos d)).restrict (Qq ×ˢ Qp) :=
    Measure.prod_restrict Qq Qp
  simpa only [hpre, ← hprod] using hrestrict

private theorem phaseProductCube_measurableEmbedding {d : ℕ} :
    MeasurableEmbedding
      (fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2) := by
  let ePhase : GKEK.Phase d ≃ₜ (GKEK.Pos d × GKEK.Pos d) :=
    WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)
  change MeasurableEmbedding (fun y => ePhase.symm y)
  exact ePhase.symm.measurableEmbedding

set_option linter.style.haveILetI false in
private theorem memLp_phaseCube_mul_top {d : ℕ} (x₀ : GKEK.Phase d)
    (r_q r_p : ℝ) (f : GKEK.Pos d → ℝ) (g : GKEK.Pos d → ℝ)
    (hf : MemLp f (⊤ : ℝ≥0∞)
      (volume.restrict {q : GKEK.Pos d | ∀ i : Fin d, |q i - x₀.q i| < r_q}))
    (hg : MemLp g (⊤ : ℝ≥0∞)
      (volume.restrict {p : GKEK.Pos d | ∀ i : Fin d, |p i - x₀.p i| < r_p})) :
    MemLp (fun x : GKEK.Phase d => f x.q * g x.p) (⊤ : ℝ≥0∞)
      (volume.restrict (phaseProductCube x₀ r_q r_p)) := by
  classical
  let Qq : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - x₀.q i| < r_q}
  let Qp : Set (GKEK.Pos d) := {p | ∀ i : Fin d, |p i - x₀.p i| < r_p}
  let μq : Measure (GKEK.Pos d) := volume.restrict Qq
  let μp : Measure (GKEK.Pos d) := volume.restrict Qp
  let μprod : Measure (GKEK.Pos d × GKEK.Pos d) := μq.prod μp
  haveI localEqLocalMomentIdentityTopQFinite : IsFiniteMeasure μq := by
    dsimp [μq, Qq]
    exact isFiniteMeasure_restrict_positionCube x₀.q r_q
  haveI localEqLocalMomentIdentityTopPFinite : IsFiniteMeasure μp := by
    dsimp [μp, Qp]
    exact isFiniteMeasure_restrict_positionCube x₀.p r_p
  have hMP : MeasurePreserving
      (fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2) μprod
      (volume.restrict (phaseProductCube x₀ r_q r_p)) := by
    simpa [μq, μp, Qq, Qp] using phaseProductCube_measurePreserving x₀ r_q r_p
  have hmul : MemLp (fun y : GKEK.Pos d × GKEK.Pos d => f y.1 * g y.2)
      (⊤ : ℝ≥0∞) μprod := by
    have hq := hf.comp_fst μp
    have hp := hg.comp_snd μq
    have hm := hq.mul hp (r := (⊤ : ℝ≥0∞))
    have heq : (fun y : GKEK.Pos d × GKEK.Pos d => f y.1) *
        (fun y => g y.2) = (fun y => f y.1 * g y.2) := by
      funext y
      rfl
    rw [heq] at hm
    exact hm
  have hmap : MemLp (fun x : GKEK.Phase d => f x.q * g x.p) (⊤ : ℝ≥0∞)
      (Measure.map (fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2) μprod) := by
    apply (phaseProductCube_measurableEmbedding (d := d)).memLp_map_measure_iff
      (g := fun x : GKEK.Phase d => f x.q * g x.p) (p := (⊤ : ℝ≥0∞)) |>.2
    simpa [Function.comp_def, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hmul
  rw [hMP.map_eq] at hmap
  exact hmap

set_option linter.style.haveILetI false in
private theorem memLp_phaseCube_qL1_mul_pTop {d : ℕ} (x₀ : GKEK.Phase d)
    (r_q r_p : ℝ) (f : GKEK.Pos d → ℝ) (g : GKEK.Pos d → ℝ)
    (hf : MemLp f (1 : ℝ≥0∞)
      (volume.restrict {q : GKEK.Pos d | ∀ i : Fin d, |q i - x₀.q i| < r_q}))
    (hg : MemLp g (⊤ : ℝ≥0∞)
      (volume.restrict {p : GKEK.Pos d | ∀ i : Fin d, |p i - x₀.p i| < r_p})) :
    MemLp (fun x : GKEK.Phase d => f x.q * g x.p) (1 : ℝ≥0∞)
      (volume.restrict (phaseProductCube x₀ r_q r_p)) := by
  classical
  let Qq : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - x₀.q i| < r_q}
  let Qp : Set (GKEK.Pos d) := {p | ∀ i : Fin d, |p i - x₀.p i| < r_p}
  let μq : Measure (GKEK.Pos d) := volume.restrict Qq
  let μp : Measure (GKEK.Pos d) := volume.restrict Qp
  let μprod : Measure (GKEK.Pos d × GKEK.Pos d) := μq.prod μp
  haveI localEqLocalMomentIdentityL1QFinite : IsFiniteMeasure μq := by
    dsimp [μq, Qq]
    exact isFiniteMeasure_restrict_positionCube x₀.q r_q
  haveI localEqLocalMomentIdentityL1PFinite : IsFiniteMeasure μp := by
    dsimp [μp, Qp]
    exact isFiniteMeasure_restrict_positionCube x₀.p r_p
  have hMP : MeasurePreserving
      (fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2) μprod
      (volume.restrict (phaseProductCube x₀ r_q r_p)) := by
    simpa [μq, μp, Qq, Qp] using phaseProductCube_measurePreserving x₀ r_q r_p
  have hmul : MemLp (fun y : GKEK.Pos d × GKEK.Pos d => f y.1 * g y.2)
      (1 : ℝ≥0∞) μprod := by
    have hq := hf.comp_fst μp
    have hp := hg.comp_snd μq
    have hm := hq.mul hp (r := (1 : ℝ≥0∞))
    have heq : (fun y : GKEK.Pos d × GKEK.Pos d => f y.1) *
        (fun y => g y.2) = (fun y => f y.1 * g y.2) := by
      funext y
      rfl
    rw [heq] at hm
    exact hm
  have hmap : MemLp (fun x : GKEK.Phase d => f x.q * g x.p) (1 : ℝ≥0∞)
      (Measure.map (fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2) μprod) := by
    apply (phaseProductCube_measurableEmbedding (d := d)).memLp_map_measure_iff
      (g := fun x : GKEK.Phase d => f x.q * g x.p) (p := (1 : ℝ≥0∞)) |>.2
    simpa [Function.comp_def, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hmul
  rw [hMP.map_eq] at hmap
  exact hmap

private theorem integral_phaseCube_eq_iterated {d : ℕ} (x₀ : GKEK.Phase d)
    (r_q r_p : ℝ) (f : GKEK.Phase d → ℝ)
    (hf : Integrable f (volume.restrict (phaseProductCube x₀ r_q r_p))) :
    ∫ x in phaseProductCube x₀ r_q r_p, f x ∂volume =
      ∫ q in {q : GKEK.Pos d | ∀ i : Fin d, |q i - x₀.q i| < r_q},
        ∫ p in {p : GKEK.Pos d | ∀ i : Fin d, |p i - x₀.p i| < r_p},
          f (GKEK.Phase.mk q p) ∂volume ∂volume := by
  classical
  let Qq : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - x₀.q i| < r_q}
  let Qp : Set (GKEK.Pos d) := {p | ∀ i : Fin d, |p i - x₀.p i| < r_p}
  let μq : Measure (GKEK.Pos d) := volume.restrict Qq
  let μp : Measure (GKEK.Pos d) := volume.restrict Qp
  let μprod : Measure (GKEK.Pos d × GKEK.Pos d) := μq.prod μp
  have hMP : MeasurePreserving
      (fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2) μprod
      (volume.restrict (phaseProductCube x₀ r_q r_p)) := by
    simpa [μq, μp, Qq, Qp] using phaseProductCube_measurePreserving x₀ r_q r_p
  have hprod : Integrable (fun y : GKEK.Pos d × GKEK.Pos d =>
      f (GKEK.Phase.mk y.1 y.2)) μprod := by
    apply memLp_one_iff_integrable.mp
    have hmem : MemLp f (1 : ℝ≥0∞)
        (volume.restrict (phaseProductCube x₀ r_q r_p)) :=
      memLp_one_iff_integrable.mpr hf
    exact hmem.comp_measurePreserving hMP
  have hFubini := integral_prod
    (fun y : GKEK.Pos d × GKEK.Pos d => f (GKEK.Phase.mk y.1 y.2)) hprod
  have hTrans := hMP.integral_comp (phaseProductCube_measurableEmbedding (d := d)) f
  calc
    ∫ x in phaseProductCube x₀ r_q r_p, f x ∂volume =
        ∫ y : GKEK.Pos d × GKEK.Pos d,
          f (GKEK.Phase.mk y.1 y.2) ∂μprod := hTrans.symm
    _ = ∫ q in Qq, ∫ p in Qp, f (GKEK.Phase.mk q p) ∂volume ∂volume := by
      simpa [μq, μp, μprod, Qq, Qp] using hFubini

private theorem partial_eq_gradient_coord {d : ℕ} (f : GKEK.Pos d → ℝ)
    (x : GKEK.Pos d) (i : Fin d) :
    fderiv ℝ f x (EuclideanSpace.single i 1) = gradient f x i := by
  calc
    fderiv ℝ f x (EuclideanSpace.single i 1) =
        inner ℝ (gradient f x) (EuclideanSpace.single i 1) :=
      (inner_gradient_left (f := f) (x := x)
        (y := EuclideanSpace.single i (1 : ℝ))).symm
    _ = gradient f x i := by
      rw [EuclideanSpace.inner_single_right]
      simp

private theorem inner_pos_eq_sum {d : ℕ} (v w : GKEK.Pos d) :
    inner ℝ v w = ∑ i : Fin d, v i * w i := by
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

set_option linter.unnecessarySimpa false in
private theorem memLp_finset_sum {ι α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x => ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (memLp_const (μ := μ) (p := p) (0 : ℝ))
  | @insert a s ha ih =>
      have htail : ∀ i ∈ s, MemLp (f i) p μ := fun i hi => hf i (by simp [hi])
      have hhead := hf a (by simp [ha])
      convert hhead.add (ih htail) using 1
      ext x
      simp [Finset.sum_insert, ha]

private theorem integrable_finset_sum {ι α : Type*} [MeasurableSpace α]
    {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have htail : ∀ i ∈ s, Integrable (f i) μ := fun i hi => hf i (by simp [hi])
      have hhead := hf a (by simp [ha])
      have hadd := hhead.add (ih htail)
      convert hadd using 1
      ext x
      simp [Finset.sum_insert, ha]

private theorem integral_finset_sum {ι α : Type*} [MeasurableSpace α]
    {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ)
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
              funext x
              simp [Finset.sum_insert, ha]
        _ = (∫ x, f a x ∂μ) + ∫ x, (∑ i ∈ s, f i x) ∂μ :=
          integral_add (hf a (by simp [ha])) (integrable_finset_sum s f htail)
        _ = (∫ x, f a x ∂μ) + ∑ i ∈ s, ∫ x, f i x ∂μ := by rw [ih htail]
        _ = ∑ i ∈ insert a s, ∫ x, f i x ∂μ := by simp [Finset.sum_insert, ha]

/- The public target is stated exactly as the Wells target table. -/
set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
/-- The moment decomposition of the position derivative, equation (eq:local-moment-identity). -/
theorem local_moment_identity {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hε_le : ε ≤ 1) (x₀ : GKEK.Phase d) (r_q r_p : ℝ)
    (hrq : 0 < r_q) (hrp : 0 < r_p)
    (hUgrad : GKEK.EssentiallyBoundedVectorOn volume
      {q : GKEK.Pos d | ∀ i : Fin d, |q i - x₀.q i| < r_q} (gradient U))
    (u : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d)
    (hu : MemLp u (2 : ℝ≥0∞)
      (volume.restrict (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p)))
    (hG : MemLp G (2 : ℝ≥0∞)
      (volume.restrict (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p)) ∧
      GKEK.HasWeakMomentumGradientOn
        (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p) u G)
    (r : GKEK.Phase d → ℝ)
    (hr : MemLp r 1
      (volume.restrict (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p)))
    (heq : GKEK.WeakNegativeGeneratorEquationOn .forward
      (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p) U γ ε u r)
    (ζ : GKEK.Pos d → ℝ) (hζ_smooth : ContDiff ℝ ∞ ζ)
    (hζ_support : tsupport ζ ⊆
      {p : GKEK.Pos d | ∀ i : Fin d, |p i - x₀.p i| < r_p})
    (hζ_unit : ∫ p, ζ p ∂volume = 1) :
    let Qq : Set (GKEK.Pos d) :=
      {q | ∀ i : Fin d, |q i - x₀.q i| < r_q}
    let Qp : Set (GKEK.Pos d) :=
      {p | ∀ i : Fin d, |p i - x₀.p i| < r_p}
    let a : GKEK.Pos d → ℝ := fun q =>
      ∫ p in Qp, u (GKEK.Phase.mk q p) * ζ p ∂volume
    let z : GKEK.Phase d → ℝ := fun x => u x - a x.q
    let ζj : Fin d → GKEK.Pos d → ℝ := fun j p =>
      -fderiv ℝ ζ p (EuclideanSpace.single j 1)
    let M : Fin d → Fin d → GKEK.Pos d → ℝ := fun i j q =>
      ∫ p in Qp, p i * ζj j p * z (GKEK.Phase.mk q p) ∂volume
    let N : Fin d → GKEK.Pos d → ℝ := fun j q =>
      ∫ p in Qp,
        inner ℝ (ζj j p • (gradient U q + γ • p) +
          (γ * ε) • gradient (ζj j) p)
          (G (GKEK.Phase.mk q p)) ∂volume
    let S : Fin d → GKEK.Pos d → ℝ := fun j q =>
      ∫ p in Qp, r (GKEK.Phase.mk q p) * ζj j p ∂volume
    ∀ j : Fin d, ∀ φ : GKEK.Pos d → ℝ, ContDiff ℝ ∞ φ →
      HasCompactSupport φ → tsupport φ ⊆ Qq →
      -∫ q in Qq, a q * fderiv ℝ φ q (EuclideanSpace.single j 1) ∂volume =
        (∑ i : Fin d, ∫ q in Qq,
          M i j q * fderiv ℝ φ q (EuclideanSpace.single i 1) ∂volume) +
        ∫ q in Qq, N j q * φ q ∂volume - ∫ q in Qq, S j q * φ q ∂volume := by
  classical
  dsimp
  intro j φ hφ_smooth hφ_compact hφ_support
  let Qq : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - x₀.q i| < r_q}
  let Qp : Set (GKEK.Pos d) := {p | ∀ i : Fin d, |p i - x₀.p i| < r_p}
  let D : Set (GKEK.Phase d) := GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p
  let μq : Measure (GKEK.Pos d) := volume.restrict Qq
  let μp : Measure (GKEK.Pos d) := volume.restrict Qp
  let μD : Measure (GKEK.Phase d) := volume.restrict D
  let a : GKEK.Pos d → ℝ := fun q =>
    ∫ p in Qp, u (GKEK.Phase.mk q p) * ζ p ∂volume
  let z : GKEK.Phase d → ℝ := fun x => u x - a x.q
  let η : GKEK.Pos d → ℝ := fun p =>
    -fderiv ℝ ζ p (EuclideanSpace.single j 1)
  let ηi : Fin d → GKEK.Pos d → ℝ := fun i p =>
    fderiv ℝ η p (EuclideanSpace.single i 1)
  let φi : Fin d → GKEK.Pos d → ℝ := fun i q =>
    fderiv ℝ φ q (EuclideanSpace.single i 1)
  let θ : Fin d → GKEK.Pos d → ℝ := fun i p => p i * η p
  let M : Fin d → Fin d → GKEK.Pos d → ℝ := fun i j q =>
    ∫ p in Qp, p i * η p * z (GKEK.Phase.mk q p) ∂volume
  let N : GKEK.Pos d → ℝ := fun q =>
    ∫ p in Qp,
      inner ℝ (η p • (gradient U q + γ • p) + (γ * ε) • gradient η p)
        (G (GKEK.Phase.mk q p)) ∂volume
  let S : GKEK.Pos d → ℝ := fun q =>
    ∫ p in Qp, r (GKEK.Phase.mk q p) * η p ∂volume
  change -∫ q in Qq, a q * φi j q ∂volume =
    (∑ i : Fin d, ∫ q in Qq, M i j q * φi i q ∂volume) +
      ∫ q in Qq, N q * φ q ∂volume - ∫ q in Qq, S q * φ q ∂volume
  have hQq_meas : MeasurableSet Qq := by dsimp [Qq]; measurability
  have hQp_meas : MeasurableSet Qp := by dsimp [Qp]; measurability
  haveI localEqLocalMomentIdentityPhaseFinite : IsFiniteMeasure μD := by
    dsimp [μD, D]
    exact isFiniteMeasure_restrict_phaseProductCube x₀ r_q r_p
  haveI localEqLocalMomentIdentityQFinite : IsFiniteMeasure μq := by
    dsimp [μq, Qq]
    exact isFiniteMeasure_restrict_positionCube x₀.q r_q
  haveI localEqLocalMomentIdentityPFinite : IsFiniteMeasure μp := by
    dsimp [μp, Qp]
    exact isFiniteMeasure_restrict_positionCube x₀.p r_p
  have hζ_compact : HasCompactSupport ζ := by
    change IsCompact (tsupport ζ)
    apply (compactPositionCubeClosure x₀.p r_p).of_isClosed_subset
      (isClosed_tsupport _)
    exact hζ_support.trans subset_closure
  have hη_smooth : ContDiff ℝ ∞ η := by
    dsimp [η]
    have hfd : ContDiff ℝ ∞ (fderiv ℝ ζ) :=
      (contDiff_infty_iff_fderiv.mp hζ_smooth).2
    have happly : ContDiff ℝ ∞
        (fun p : GKEK.Pos d => fderiv ℝ ζ p (EuclideanSpace.single j (1 : ℝ))) :=
      hfd.clm_apply contDiff_const
    exact happly.neg
  have hη_support : tsupport η ⊆ Qp := by
    simpa [η] using (tsupport_fderiv_apply_subset ℝ
      (EuclideanSpace.single j (1 : ℝ))).trans hζ_support
  have hη_compact : HasCompactSupport η := by
    change IsCompact (tsupport η)
    apply (compactPositionCubeClosure x₀.p r_p).of_isClosed_subset
      (isClosed_tsupport _)
    exact hη_support.trans subset_closure
  have hη_top : MemLp η (⊤ : ℝ≥0∞) μp := by
    simpa [η, μp, Qp] using hη_smooth.continuous.memLp_of_hasCompactSupport hη_compact
  have hζ_top : MemLp ζ (⊤ : ℝ≥0∞) μp := by
    simpa [μp, Qp] using hζ_smooth.continuous.memLp_of_hasCompactSupport hζ_compact
  have hθ_smooth (i : Fin d) : ContDiff ℝ ∞ (θ i) := by
    have hcoord : ContDiff ℝ ∞ (fun p : GKEK.Pos d => p i) := by fun_prop
    simpa [θ] using hcoord.mul hη_smooth
  have hθ_support (i : Fin d) : tsupport (θ i) ⊆ Qp := by
    exact tsupport_mul_subset_right.trans hη_support
  have hθ_compact (i : Fin d) : HasCompactSupport (θ i) := by
    change IsCompact (tsupport (θ i))
    apply (compactPositionCubeClosure x₀.p r_p).of_isClosed_subset
      (isClosed_tsupport _)
    exact (hθ_support i).trans subset_closure
  have hθ_top (i : Fin d) : MemLp (θ i) (⊤ : ℝ≥0∞) μp := by
    simpa [θ, μp, Qp] using (hθ_smooth i).continuous.memLp_of_hasCompactSupport
      (hθ_compact i)
  have hηi_smooth (i : Fin d) : ContDiff ℝ ∞ (ηi i) := by
    dsimp [ηi]
    exact (contDiff_infty_iff_fderiv.mp hη_smooth).2.clm_apply contDiff_const
  have hηi_support (i : Fin d) : tsupport (ηi i) ⊆ Qp := by
    exact (tsupport_fderiv_apply_subset ℝ
      (EuclideanSpace.single i (1 : ℝ))).trans hη_support
  have hηi_compact (i : Fin d) : HasCompactSupport (ηi i) := by
    change IsCompact (tsupport (ηi i))
    apply (compactPositionCubeClosure x₀.p r_p).of_isClosed_subset
      (isClosed_tsupport _)
    exact (hηi_support i).trans subset_closure
  have hηi_top (i : Fin d) : MemLp (ηi i) (⊤ : ℝ≥0∞) μp := by
    simpa [ηi, μp, Qp] using (hηi_smooth i).continuous.memLp_of_hasCompactSupport
      (hηi_compact i)
  have hφ_top : MemLp φ (⊤ : ℝ≥0∞) μq := by
    simpa [μq, Qq] using hφ_smooth.continuous.memLp_of_hasCompactSupport hφ_compact
  have hφi_smooth (i : Fin d) : ContDiff ℝ ∞ (φi i) := by
    dsimp [φi]
    exact (contDiff_infty_iff_fderiv.mp hφ_smooth).2.clm_apply contDiff_const
  have hφi_support (i : Fin d) : tsupport (φi i) ⊆ tsupport φ := by
    exact tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i (1 : ℝ))
  have hφi_compact (i : Fin d) : HasCompactSupport (φi i) := by
    change IsCompact (tsupport (φi i))
    exact hφ_compact.of_isClosed_subset (isClosed_tsupport _)
      (hφi_support i)
  have hφi_top (i : Fin d) : MemLp (φi i) (⊤ : ℝ≥0∞) μq := by
    simpa [φi, μq, Qq] using (hφi_smooth i).continuous.memLp_of_hasCompactSupport
      (hφi_compact i)
  have hgradU_top : MemLp (gradient U) (⊤ : ℝ≥0∞) μq := by
    simpa [μq, Qq, GKEK.EssentiallyBoundedVectorOn] using hUgrad
  have hgradUi_top (i : Fin d) :
      MemLp (fun q : GKEK.Pos d => gradient U q i) (⊤ : ℝ≥0∞) μq := by
    have hUi_ae : AEStronglyMeasurable
        (fun q : GKEK.Pos d => gradient U q i) μq := by
      exact (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d => ℝ) i).continuous
        |>.comp_aestronglyMeasurable hgradU_top.aestronglyMeasurable
    apply hgradU_top.norm.of_le_mul (c := 1) hUi_ae
    filter_upwards with q
    simpa using PiLp.norm_apply_le (gradient U q) i
  have huζ_top : MemLp (fun x : GKEK.Phase d => u x * ζ x.p)
      (2 : ℝ≥0∞) μD := by
    have hζphase := memLp_phaseCube_mul_top x₀ r_q r_p (fun _ => (1 : ℝ)) ζ
      (by simpa [μq, Qq] using (memLp_const (μ := μq) (p := (⊤ : ℝ≥0∞)) (1 : ℝ)))
      (by simpa [μp, Qp] using hζ_top)
    have hm := hu.mul hζphase (r := (2 : ℝ≥0∞))
    have heq : u * (fun x : GKEK.Phase d => (1 : ℝ) * ζ x.p) =
        (fun x => u x * ζ x.p) := by funext x; simp
    simpa only [heq] using hm
  have huζ_int : Integrable (fun x : GKEK.Phase d => u x * ζ x.p) μD := by
    exact huζ_top.integrable (by norm_num)
  have hMP : MeasurePreserving
      (fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2)
      (μq.prod μp) μD := by
    simpa [μq, μp, μD, D, Qq, Qp] using
      phaseProductCube_measurePreserving x₀ r_q r_p
  have huζ_prod : Integrable
      (fun y : GKEK.Pos d × GKEK.Pos d =>
        u (GKEK.Phase.mk y.1 y.2) * ζ y.2) (μq.prod μp) := by
    apply memLp_one_iff_integrable.mp
    have hmem : MemLp (fun x : GKEK.Phase d => u x * ζ x.p)
        (1 : ℝ≥0∞) μD := memLp_one_iff_integrable.mpr huζ_int
    have hcomp := hmem.comp_measurePreserving hMP
    simpa [Function.comp_def, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hcomp
  have ha_int : Integrable a μq := by
    have h := huζ_prod.integral_prod_left
    simpa [a, μq, μp, Qp, GKEK.Phase.mk] using h
  have ha_one : MemLp a (1 : ℝ≥0∞) μq := memLp_one_iff_integrable.mpr ha_int
  have hφgradUi_top (i : Fin d) :
      MemLp (fun q : GKEK.Pos d => φ q * gradient U q i) (⊤ : ℝ≥0∞) μq := by
    have hm := hφ_top.mul (hgradUi_top i) (r := (⊤ : ℝ≥0∞))
    have heq : φ * (fun q : GKEK.Pos d => gradient U q i) =
        (fun q => φ q * gradient U q i) := by funext q; rfl
    rw [heq] at hm
    exact hm
  have hUterm_top (i : Fin d) :
      MemLp (fun x : GKEK.Phase d =>
        (φ x.q * gradient U x.q i) * η x.p) (⊤ : ℝ≥0∞) μD := by
    exact memLp_phaseCube_mul_top x₀ r_q r_p
      (fun q => φ q * gradient U q i) η
      (by simpa [μq, Qq] using hφgradUi_top i)
      (by simpa [μp, Qp] using hη_top)
  have hφtheta_top (i : Fin d) :
      MemLp (fun x : GKEK.Phase d => φ x.q * θ i x.p) (⊤ : ℝ≥0∞) μD := by
    exact memLp_phaseCube_mul_top x₀ r_q r_p φ (θ i)
      (by simpa [μq, Qq] using hφ_top)
      (by simpa [μp, Qp] using hθ_top i)
  have hφηi_top (i : Fin d) :
      MemLp (fun x : GKEK.Phase d => φ x.q * ηi i x.p) (⊤ : ℝ≥0∞) μD := by
    exact memLp_phaseCube_mul_top x₀ r_q r_p φ (ηi i)
      (by simpa [μq, Qq] using hφ_top)
      (by simpa [μp, Qp] using hηi_top i)
  have hWφ_top (i : Fin d) :
      MemLp (fun x : GKEK.Phase d => φ x.q *
        (η x.p * (gradient U x.q i + γ * x.p i) +
          (γ * ε) * gradient η x.p i)) (⊤ : ℝ≥0∞) μD := by
    have hscaledθ := (hφtheta_top i).const_mul γ
    have hscaledηi := (hφηi_top i).const_mul (γ * ε)
    have hadd := hUterm_top i |>.add hscaledθ |>.add hscaledηi
    have hpoint :
        (fun x : GKEK.Phase d =>
          (φ x.q * gradient U x.q i) * η x.p +
            γ * (φ x.q * θ i x.p) +
            (γ * ε) * (φ x.q * ηi i x.p)) =
        (fun x => φ x.q *
          (η x.p * (gradient U x.q i + γ * x.p i) +
            (γ * ε) * gradient η x.p i)) := by
      funext x
      simp [θ, ηi, partial_eq_gradient_coord]
      ring_nf
    exact hpoint ▸ hadd
  have hGcoord_two (i : Fin d) :
      MemLp (fun x : GKEK.Phase d => G x i) (2 : ℝ≥0∞) μD := by
    have hGmem := hG.1
    have hae : AEStronglyMeasurable
        (fun x : GKEK.Phase d => G x i) μD := by
      exact (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d => ℝ) i).continuous
        |>.comp_aestronglyMeasurable hGmem.aestronglyMeasurable
    apply hGmem.norm.of_le_mul (c := 1) hae
    filter_upwards with x
    simpa using PiLp.norm_apply_le (G x) i
  have hN_two : MemLp (fun x : GKEK.Phase d => φ x.q *
      inner ℝ (η x.p • (gradient U x.q + γ • x.p) +
        (γ * ε) • gradient η x.p) (G x)) (2 : ℝ≥0∞) μD := by
    have hterms : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        MemLp (fun x : GKEK.Phase d => φ x.q *
          (η x.p * (gradient U x.q i + γ * x.p i) +
            (γ * ε) * gradient η x.p i) * G x i) (2 : ℝ≥0∞) μD := by
      intro (i : Fin d) hi
      have hm := (hWφ_top i).mul (hGcoord_two i) (r := (2 : ℝ≥0∞))
      have heq : (fun x : GKEK.Phase d =>
          φ x.q * (η x.p * (gradient U x.q i + γ * x.p i) +
            (γ * ε) * gradient η x.p i)) * (fun x => G x i) =
          (fun x => φ x.q *
            (η x.p * (gradient U x.q i + γ * x.p i) +
              (γ * ε) * gradient η x.p i) * G x i) := by
        funext x
        rfl
      rw [heq] at hm
      exact hm
    have hsum := memLp_finset_sum (Finset.univ : Finset (Fin d))
      (fun (i : Fin d) (x : GKEK.Phase d) => φ x.q *
        (η x.p * (gradient U x.q i + γ * x.p i) +
          (γ * ε) * gradient η x.p i) * G x i) hterms
    have heq :
        (fun x : GKEK.Phase d => φ x.q *
          inner ℝ (η x.p • (gradient U x.q + γ • x.p) +
            (γ * ε) • gradient η x.p) (G x)) =
        (fun x => ∑ i : Fin d, φ x.q *
          (η x.p * (gradient U x.q i + γ * x.p i) +
            (γ * ε) * gradient η x.p i) * G x i) := by
      funext x
      rw [inner_pos_eq_sum]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring_nf
    rw [heq]
    exact hsum
  have hN_int : Integrable (fun x : GKEK.Phase d => φ x.q *
      inner ℝ (η x.p • (gradient U x.q + γ • x.p) +
        (γ * ε) • gradient η x.p) (G x)) μD :=
    hN_two.integrable (by norm_num)
  have hScoef_top : MemLp (fun x : GKEK.Phase d => φ x.q * η x.p)
      (⊤ : ℝ≥0∞) μD :=
    memLp_phaseCube_mul_top x₀ r_q r_p φ η
      (by simpa [μq, Qq] using hφ_top)
      (by simpa [μp, Qp] using hη_top)
  have hS_one : MemLp (fun x : GKEK.Phase d => r x * φ x.q * η x.p)
      (1 : ℝ≥0∞) μD := by
    have hm := hr.mul hScoef_top (r := (1 : ℝ≥0∞))
    have heq : r * (fun x : GKEK.Phase d => φ x.q * η x.p) =
        (fun x => r x * φ x.q * η x.p) := by
      funext x
      simp only [Pi.mul_apply]
      ring_nf
    rw [heq] at hm
    exact hm
  have hS_int : Integrable (fun x : GKEK.Phase d => r x * φ x.q * η x.p) μD :=
    memLp_one_iff_integrable.mp hS_one
  have hlefti_coeff_top (i : Fin d) :
      MemLp (fun x : GKEK.Phase d => θ i x.p * φi i x.q)
        (⊤ : ℝ≥0∞) μD := by
    have hm := memLp_phaseCube_mul_top x₀ r_q r_p (φi i) (θ i)
      (by simpa [μq, Qq] using hφi_top i)
      (by simpa [μp, Qp] using hθ_top i)
    have heq : (fun x : GKEK.Phase d => φi i x.q * θ i x.p) =
        (fun x => θ i x.p * φi i x.q) := by funext x; ring_nf
    rw [heq] at hm
    exact hm
  have hlefti_two (i : Fin d) :
      MemLp (fun x : GKEK.Phase d => u x * θ i x.p * φi i x.q)
        (2 : ℝ≥0∞) μD := by
    have hm := hu.mul (hlefti_coeff_top i) (r := (2 : ℝ≥0∞))
    have heq : u * (fun x : GKEK.Phase d => θ i x.p * φi i x.q) =
        (fun x => u x * θ i x.p * φi i x.q) := by
      funext x
      simp only [Pi.mul_apply]
      ring_nf
    rw [heq] at hm
    exact hm
  have hlefti_int (i : Fin d) :
      Integrable (fun x : GKEK.Phase d => u x * θ i x.p * φi i x.q) μD :=
    (hlefti_two i).integrable (by norm_num)
  have hleft_two : MemLp (fun x : GKEK.Phase d =>
      u x * η x.p * inner ℝ x.p (gradient φ x.q)) (2 : ℝ≥0∞) μD := by
    have hterms : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        MemLp (fun x : GKEK.Phase d => u x * θ i x.p * φi i x.q)
          (2 : ℝ≥0∞) μD := by
      intro (i : Fin d) hi
      exact hlefti_two i
    have hsum := memLp_finset_sum (Finset.univ : Finset (Fin d))
      (fun (i : Fin d) (x : GKEK.Phase d) => u x * θ i x.p * φi i x.q) hterms
    have heq :
        (fun x : GKEK.Phase d => u x * η x.p * inner ℝ x.p (gradient φ x.q)) =
        (fun x => ∑ i : Fin d, u x * θ i x.p * φi i x.q) := by
      funext x
      rw [inner_pos_eq_sum]
      simp [θ, φi, partial_eq_gradient_coord, Finset.mul_sum]
      ring_nf
    rw [heq]
    exact hsum
  have hleft_int : Integrable (fun x : GKEK.Phase d =>
      u x * η x.p * inner ℝ x.p (gradient φ x.q)) μD :=
    hleft_two.integrable (by norm_num)
  have htest := local_moment_test U hU_lip γ ε hγ hε hε_le x₀ r_q r_p hrq hrp
    hUgrad u G hu hG r hr heq ζ hζ_smooth hζ_support hζ_unit j φ hφ_smooth
    (by simpa [Qq] using hφ_support)
  have htest_eq :
      -∫ x in D, u x * η x.p * inner ℝ x.p (gradient φ x.q) ∂volume =
        ∫ x in D, φ x.q * inner ℝ
          (η x.p • (gradient U x.q + γ • x.p) +
            (γ * ε) • gradient η x.p) (G x) ∂volume -
          ∫ x in D, r x * φ x.q * η x.p ∂volume := by
    simpa [η, D] using htest.2.2
  have hmoment (i : Fin d) :
      ∫ p in Qp, p i * η p ∂volume = if i = j then 1 else 0 := by
    simpa [η, Qp] using htest.2.1 i
  have haφ_one (i : Fin d) :
      MemLp (fun q : GKEK.Pos d => a q * φi i q) (1 : ℝ≥0∞) μq := by
    have hm := ha_one.mul (hφi_top i) (r := (1 : ℝ≥0∞))
    have heq : a * φi i = (fun q => a q * φi i q) := by
      funext q
      rfl
    rw [heq] at hm
    exact hm
  have haCoeff_one (i : Fin d) :
      MemLp (fun x : GKEK.Phase d =>
        (a x.q * φi i x.q) * θ i x.p) (1 : ℝ≥0∞) μD := by
    exact memLp_phaseCube_qL1_mul_pTop x₀ r_q r_p
      (fun q => a q * φi i q) (θ i)
      (by simpa [μq, Qq] using haφ_one i)
      (by simpa [μp, Qp] using hθ_top i)
  have haTerm_int (i : Fin d) :
      Integrable (fun x : GKEK.Phase d => a x.q * θ i x.p * φi i x.q) μD := by
    have hm := memLp_one_iff_integrable.mp (haCoeff_one i)
    have heq : (fun x : GKEK.Phase d => (a x.q * φi i x.q) * θ i x.p) =
        (fun x => a x.q * θ i x.p * φi i x.q) := by
      funext x
      ring_nf
    rw [heq] at hm
    exact hm
  have hzTerm_int (i : Fin d) :
      Integrable (fun x : GKEK.Phase d => z x * θ i x.p * φi i x.q) μD := by
    have hsub := (hlefti_int i).sub (haTerm_int i)
    have heq :
        (fun x : GKEK.Phase d => u x * θ i x.p * φi i x.q -
          a x.q * θ i x.p * φi i x.q) =
        (fun x => z x * θ i x.p * φi i x.q) := by
      funext x
      simp [z]
      ring_nf
    have hsub' : Integrable
        (fun x : GKEK.Phase d => u x * θ i x.p * φi i x.q -
          a x.q * θ i x.p * φi i x.q) μD := by
      convert hsub using 1
    rw [heq] at hsub'
    exact hsub'
  have hMiter (i : Fin d) :
      ∫ x in D, z x * θ i x.p * φi i x.q ∂volume =
        ∫ q in Qq, M i j q * φi i q ∂volume := by
    rw [integral_phaseCube_eq_iterated x₀ r_q r_p _ (hzTerm_int i)]
    congr 1
    funext q
    change (∫ p in Qp, z (GKEK.Phase.mk q p) * θ i p * φi i q ∂volume) =
      (∫ p in Qp, p i * η p * z (GKEK.Phase.mk q p) ∂volume) * φi i q
    calc
      (∫ p in Qp, z (GKEK.Phase.mk q p) * θ i p * φi i q ∂volume) =
          ∫ p in Qp, φi i q * (p i * η p * z (GKEK.Phase.mk q p)) ∂volume := by
            apply integral_congr_ae
            filter_upwards with p
            simp only [θ]
            ring_nf
      _ = φi i q *
            ∫ p in Qp, p i * η p * z (GKEK.Phase.mk q p) ∂volume :=
          integral_const_mul _ _
      _ = _ := by ring_nf
  have hAiter (i : Fin d) :
      ∫ x in D, a x.q * θ i x.p * φi i x.q ∂volume =
        ∫ q in Qq, a q * φi i q * (if i = j then 1 else 0) ∂volume := by
    rw [integral_phaseCube_eq_iterated x₀ r_q r_p _ (haTerm_int i)]
    congr 1
    funext q
    change (∫ p in Qp, a q * θ i p * φi i q ∂volume) =
      a q * φi i q * (if i = j then 1 else 0)
    calc
      (∫ p in Qp, a q * θ i p * φi i q ∂volume) =
          ∫ p in Qp, (a q * φi i q) * (p i * η p) ∂volume := by
            apply integral_congr_ae
            filter_upwards with p
            simp only [θ]
            ring_nf
      _ = (a q * φi i q) *
            ∫ p in Qp, p i * η p ∂volume := integral_const_mul _ _
      _ = _ := by rw [hmoment i]
  have hleftSplit (i : Fin d) :
      ∫ x in D, u x * θ i x.p * φi i x.q ∂volume =
        (∫ q in Qq, M i j q * φi i q ∂volume) +
          ∫ q in Qq, a q * φi i q * (if i = j then 1 else 0) ∂volume := by
    calc
      ∫ x in D, u x * θ i x.p * φi i x.q ∂volume =
          ∫ x, (z x * θ i x.p * φi i x.q +
            a x.q * θ i x.p * φi i x.q) ∂μD := by
              apply integral_congr_ae
              filter_upwards with x
              simp [z]
              ring_nf
      _ = (∫ x, z x * θ i x.p * φi i x.q ∂μD) +
            ∫ x, a x.q * θ i x.p * φi i x.q ∂μD :=
          integral_add (hzTerm_int i) (haTerm_int i)
      _ = (∫ x in D, z x * θ i x.p * φi i x.q ∂volume) +
            ∫ x in D, a x.q * θ i x.p * φi i x.q ∂volume := by rfl
      _ = _ := by rw [hMiter i, hAiter i]
  have hleftSum :
      ∫ x in D, u x * η x.p * inner ℝ x.p (gradient φ x.q) ∂volume =
        ∑ i : Fin d, ∫ x in D, u x * θ i x.p * φi i x.q ∂volume := by
    calc
      ∫ x in D, u x * η x.p * inner ℝ x.p (gradient φ x.q) ∂volume =
          ∫ x, (∑ i : Fin d, u x * θ i x.p * φi i x.q) ∂μD := by
            apply integral_congr_ae
            filter_upwards with x
            rw [inner_pos_eq_sum]
            simp [θ, φi, partial_eq_gradient_coord, Finset.mul_sum]
            ring_nf
      _ = ∑ i : Fin d, ∫ x in D, u x * θ i x.p * φi i x.q ∂volume := by
            simpa [μD, D] using
              (integral_finset_sum (Finset.univ : Finset (Fin d))
                (fun (i : Fin d) (x : GKEK.Phase d) =>
                  u x * θ i x.p * φi i x.q)
                (by intro i hi; exact hlefti_int i))
  have hleftAll :
      ∫ x in D, u x * η x.p * inner ℝ x.p (gradient φ x.q) ∂volume =
        (∑ i : Fin d, ∫ q in Qq, M i j q * φi i q ∂volume) +
          ∫ q in Qq, a q * φi j q ∂volume := by
    rw [hleftSum]
    calc
      (∑ i : Fin d, ∫ x in D, u x * θ i x.p * φi i x.q ∂volume) =
          ∑ i : Fin d,
            ((∫ q in Qq, M i j q * φi i q ∂volume) +
              ∫ q in Qq, a q * φi i q * (if i = j then 1 else 0) ∂volume) := by
                apply Finset.sum_congr rfl
                intro i hi
                exact hleftSplit i
      _ = (∑ i : Fin d, ∫ q in Qq, M i j q * φi i q ∂volume) +
            ∫ q in Qq, a q * φi j q ∂volume := by
              rw [Finset.sum_add_distrib]
              congr 1
              classical
              rw [Finset.sum_eq_single j]
              · simp
              · intro i hi hne
                simp [hne]
              · simp
  have hNiter :
      ∫ x in D, φ x.q * inner ℝ
        (η x.p • (gradient U x.q + γ • x.p) +
          (γ * ε) • gradient η x.p) (G x) ∂volume =
        ∫ q in Qq, N q * φ q ∂volume := by
    rw [integral_phaseCube_eq_iterated x₀ r_q r_p _ hN_int]
    congr 1
    funext q
    change (∫ p in Qp, φ q * inner ℝ
      (η p • (gradient U q + γ • p) + (γ * ε) • gradient η p)
      (G (GKEK.Phase.mk q p)) ∂volume) = N q * φ q
    calc
      _ = φ q * (∫ p in Qp, inner ℝ
          (η p • (gradient U q + γ • p) + (γ * ε) • gradient η p)
          (G (GKEK.Phase.mk q p)) ∂volume) := integral_const_mul _ _
      _ = _ := by simp [N, mul_comm]
  have hSiter :
      ∫ x in D, r x * φ x.q * η x.p ∂volume =
        ∫ q in Qq, S q * φ q ∂volume := by
    rw [integral_phaseCube_eq_iterated x₀ r_q r_p _ hS_int]
    congr 1
    funext q
    change (∫ p in Qp, r (GKEK.Phase.mk q p) * φ q * η p ∂volume) =
      S q * φ q
    calc
      (∫ p in Qp, r (GKEK.Phase.mk q p) * φ q * η p ∂volume) =
          ∫ p in Qp, φ q * (r (GKEK.Phase.mk q p) * η p) ∂volume := by
            apply integral_congr_ae
            filter_upwards with p
            ring_nf
      _ = φ q * (∫ p in Qp, r (GKEK.Phase.mk q p) * η p ∂volume) :=
            integral_const_mul _ _
      _ = _ := by simp [S, mul_comm]
  rw [hleftAll, hNiter, hSiter] at htest_eq
  linarith




end GKEK.Internal.Wells

end
