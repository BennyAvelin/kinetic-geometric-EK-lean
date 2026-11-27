/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CpLemKineticCsAccessAnchoredMomentumPoincare
public import GeometricKineticEK.Helper.Wells.Defs
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.DiffusiveSaddle
public import GeometricKineticEK.Frozen.Defs.Chart

/-! # Chain propagation of the anchored estimate along overlapping cubes -/

@[expose] public section

open MeasureTheory Set Topology
open scoped ENNReal

namespace GKEK.Internal.Diffusive

/-! ### Cube geometry

The position-cube lemmas below follow `weightedControlPositionCubeClosureCompact` and
`kineticCsFiniteChainsPositionVolume` (same repository, private there). -/

private theorem chainPropPositionOpen {d : ℕ} (c : GKEK.Pos d) (r : ℝ) :
    IsOpen {x : GKEK.Pos d | ∀ i : Fin d, |x i - c i| < r} := by
  have hcoord (i : Fin d) : Continuous (fun x : GKEK.Pos d => x i) := by
    change Continuous (fun x : PiLp 2 (fun _ : Fin d => ℝ) => x.ofLp i)
    exact PiLp.continuous_apply 2 _ i
  have hi (i : Fin d) : IsOpen {x : GKEK.Pos d | |x i - c i| < r} :=
    isOpen_lt (continuous_abs.comp ((hcoord i).sub continuous_const)) continuous_const
  rw [show {x : GKEK.Pos d | ∀ i : Fin d, |x i - c i| < r} =
      ⋂ i : Fin d, {x : GKEK.Pos d | |x i - c i| < r} by ext x; simp]
  exact isOpen_iInter_of_finite hi

private theorem chainPropCubeOpen {d : ℕ} (c : GKEK.Phase d) (rq rp : ℝ) :
    IsOpen (GKEK.Internal.Wells.phaseProductCube c rq rp) := by
  change IsOpen {x : GKEK.Phase d |
    (∀ i : Fin d, |x.q i - c.q i| < rq) ∧ ∀ i : Fin d, |x.p i - c.p i| < rp}
  have hq : Continuous (fun x : GKEK.Phase d => x.q) :=
    WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)
  have hp : Continuous (fun x : GKEK.Phase d => x.p) :=
    WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
  exact ((chainPropPositionOpen c.q rq).preimage hq).inter
    ((chainPropPositionOpen c.p rp).preimage hp)

private theorem chainPropPositionClosureCompact {d : ℕ} (c : GKEK.Pos d) (r : ℝ) :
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
    simpa [ePos] using (show c i - r ≤ q i ∧ q i ≤ c i + r by constructor <;> linarith)
  have hclosure : closure {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r} ⊆ ePos ⁻¹' K :=
    closure_minimal hcube hKpos.isClosed
  exact hKpos.of_isClosed_subset isClosed_closure hclosure

/-- The closure of a phase product of two sets with compact closures is compact. -/
private theorem chainPropProductClosureCompact {d : ℕ} (S T : Set (GKEK.Pos d))
    (hS : IsCompact (closure S)) (hT : IsCompact (closure T)) :
    IsCompact (closure {x : GKEK.Phase d | x.q ∈ S ∧ x.p ∈ T}) := by
  let ePhase : GKEK.Phase d ≃ₜ (GKEK.Pos d × GKEK.Pos d) :=
    WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)
  let K : Set (GKEK.Phase d) := ePhase ⁻¹' (closure S ×ˢ closure T)
  have hK : IsCompact K := ePhase.isCompact_preimage.mpr (hS.prod hT)
  have hsubset : {x : GKEK.Phase d | x.q ∈ S ∧ x.p ∈ T} ⊆ K := by
    intro x hx
    exact ⟨subset_closure hx.1, subset_closure hx.2⟩
  exact hK.of_isClosed_subset isClosed_closure (closure_minimal hsubset hK.isClosed)

private theorem chainPropCubeClosureCompact {d : ℕ} (c : GKEK.Phase d) (rq rp : ℝ) :
    IsCompact (closure (GKEK.Internal.Wells.phaseProductCube c rq rp)) := by
  have h := chainPropProductClosureCompact
    {q : GKEK.Pos d | ∀ i : Fin d, |q i - c.q i| < rq}
    {p : GKEK.Pos d | ∀ i : Fin d, |p i - c.p i| < rp}
    (chainPropPositionClosureCompact c.q rq) (chainPropPositionClosureCompact c.p rp)
  have hsub : GKEK.Internal.Wells.phaseProductCube c rq rp ⊆
      {x : GKEK.Phase d | x.q ∈ {q : GKEK.Pos d | ∀ i : Fin d, |q i - c.q i| < rq} ∧
        x.p ∈ {p : GKEK.Pos d | ∀ i : Fin d, |p i - c.p i| < rp}} := fun x hx => hx
  exact h.of_isClosed_subset isClosed_closure (closure_mono hsub)

private theorem chainPropPositionVolume {d : ℕ} (c : GKEK.Pos d) (r : ℝ) :
    volume {x : GKEK.Pos d | ∀ i : Fin d, |x i - c i| < r} =
      ENNReal.ofReal (2 * r) ^ d := by
  let B : Set (Fin d → ℝ) := Set.pi Set.univ
    (fun i => Set.Ioo (c i - r) (c i + r))
  have hMP : MeasurePreserving (fun x : GKEK.Pos d => x.ofLp) volume volume :=
    PiLp.volume_preserving_ofLp (Fin d)
  have hpre : (fun x : GKEK.Pos d => x.ofLp) ⁻¹' B =
      {x : GKEK.Pos d | ∀ i : Fin d, |x i - c i| < r} := by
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
    volume {x : GKEK.Pos d | ∀ i : Fin d, |x i - c i| < r} = volume B := by
      simpa [hpre] using hMP.measure_preimage hBmeas.nullMeasurableSet
    _ = ∏ i : Fin d, ENNReal.ofReal ((c i + r) - (c i - r)) := by
      simpa [B] using (Real.volume_pi_Ioo (a := fun i : Fin d => c i - r)
        (b := fun i : Fin d => c i + r))
    _ = ENNReal.ofReal (2 * r) ^ d := by
      simp_rw [show ∀ i : Fin d, (c i + r) - (c i - r) = 2 * r by
        intro i
        ring]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem chainPropCubeVolume {d : ℕ} (c : GKEK.Phase d) (rq rp : ℝ) :
    volume (GKEK.Internal.Wells.phaseProductCube c rq rp) =
      ENNReal.ofReal (2 * rq) ^ d * ENNReal.ofReal (2 * rp) ^ d := by
  let Qq : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - c.q i| < rq}
  let Qp : Set (GKEK.Pos d) := {p | ∀ i : Fin d, |p i - c.p i| < rp}
  let f : GKEK.Pos d × GKEK.Pos d → GKEK.Phase d := fun x => GKEK.Phase.mk x.1 x.2
  have hf : MeasurePreserving f (volume : Measure (GKEK.Pos d × GKEK.Pos d)) volume := by
    simpa [f, GKEK.Phase.mk] using
      (WithLp.volume_preserving_toLp (GKEK.Pos d) (GKEK.Pos d))
  have hpre : f ⁻¹' GKEK.Internal.Wells.phaseProductCube c rq rp = Qq ×ˢ Qp := by
    ext x
    simp [f, Qq, Qp, GKEK.Internal.Wells.phaseProductCube,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hcubeMeas : MeasurableSet (GKEK.Internal.Wells.phaseProductCube c rq rp) :=
    (chainPropCubeOpen c rq rp).measurableSet
  calc
    volume (GKEK.Internal.Wells.phaseProductCube c rq rp) = volume (Qq ×ˢ Qp) := by
      simpa [hpre] using (hf.measure_preimage hcubeMeas.nullMeasurableSet).symm
    _ = volume Qq * volume Qp := Measure.prod_prod Qq Qp
    _ = ENNReal.ofReal (2 * rq) ^ d * ENNReal.ofReal (2 * rp) ^ d := by
      rw [chainPropPositionVolume c.q rq, chainPropPositionVolume c.p rp]

/-! ### Squared-norm estimates for means

The Pythagoras identity follows `kineticCsLocalPoincareAverageMinimizes` (same repository,
private there). -/

private theorem chainPropPythagoras {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (f : α → ℝ) (hf : MemLp f (2 : ℝ≥0∞) μ) (c : ℝ) :
    ∫ x, |f x - c| ^ 2 ∂μ =
      ∫ x, |f x - ⨍ y, f y ∂μ| ^ 2 ∂μ + μ.real univ * (⨍ y, f y ∂μ - c) ^ 2 := by
  let m : ℝ := ⨍ y, f y ∂μ
  let v : α → ℝ := fun x => f x - m
  have hv : MemLp v 2 μ := hf.sub (memLp_const m)
  have hvInt : Integrable v μ := hv.integrable (by norm_num)
  have hvSq : Integrable (fun x => v x ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using hv.integrable_sq
  have hcross : Integrable (fun x => (2 * (m - c)) * v x) μ :=
    hvInt.const_mul (2 * (m - c))
  have hconst : Integrable (fun _ : α => (m - c) ^ 2) μ := integrable_const _
  have hmean : ∫ x, v x ∂μ = 0 := by
    dsimp [v, m]
    exact integral_sub_average μ f
  have hexpand :
      ∫ x, |f x - c| ^ 2 ∂μ =
        (∫ x, v x ^ 2 ∂μ) + (∫ x, (2 * (m - c)) * v x ∂μ) +
          ∫ x, (m - c) ^ 2 ∂μ := by
    calc
      ∫ x, |f x - c| ^ 2 ∂μ =
          ∫ x, (v x ^ 2 + ((2 * (m - c)) * v x + (m - c) ^ 2)) ∂μ := by
            apply integral_congr_ae
            filter_upwards with x
            rw [sq_abs]
            dsimp [v]
            ring
      _ = (∫ x, v x ^ 2 ∂μ) + ∫ x, (2 * (m - c)) * v x + (m - c) ^ 2 ∂μ :=
            integral_add hvSq (hcross.add hconst)
      _ = (∫ x, v x ^ 2 ∂μ) + (∫ x, (2 * (m - c)) * v x ∂μ) +
          ∫ x, (m - c) ^ 2 ∂μ := by
            rw [integral_add hcross hconst]
            ring
  have hcrosszero : ∫ x, (2 * (m - c)) * v x ∂μ = 0 := by
    rw [integral_const_mul, hmean, mul_zero]
  rw [hexpand, hcrosszero, integral_const, smul_eq_mul]
  simp only [v, m, sq_abs]
  ring

/-- A cube mean is controlled by the squared deviation from any constant. -/
private theorem chainPropMeanSq {d : ℕ} {Q : Set (GKEK.Phase d)} (f : GKEK.Phase d → ℝ)
    (hfin : volume Q ≠ ⊤) (hf : MemLp f (2 : ℝ≥0∞) (volume.restrict Q)) (a : ℝ) :
    (volume Q).toReal * (⨍ x in Q, f x ∂volume - a) ^ 2 ≤ ∫ x in Q, |f x - a| ^ 2 ∂volume := by
  have : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hfin
  have h := chainPropPythagoras f hf a
  have hreal : (volume.restrict Q).real univ = (volume Q).toReal := by
    simp [Measure.real]
  rw [hreal] at h
  have hnn : 0 ≤ ∫ x in Q, |f x - ⨍ y in Q, f y ∂volume| ^ 2 ∂volume :=
    integral_nonneg fun _ => sq_nonneg _
  linarith

private theorem chainPropIntegrableSq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : MemLp f (2 : ℝ≥0∞) μ) (c : ℝ) :
    Integrable (fun x => |f x - c| ^ 2) μ := by
  have h := (hf.sub (memLp_const c)).integrable_sq
  simpa [Real.norm_eq_abs] using h

/-- Two cube means are close when the overlap is large: squared form. -/
private theorem chainPropMeanDifference {d : ℕ} {Q₁ Q₂ : Set (GKEK.Phase d)}
    (f : GKEK.Phase d → ℝ) (m₁ m₂ : ℝ)
    (hQ₁ : volume Q₁ ≠ ⊤) (hQ₂ : volume Q₂ ≠ ⊤)
    (hf₁ : MemLp f (2 : ℝ≥0∞) (volume.restrict Q₁))
    (hf₂ : MemLp f (2 : ℝ≥0∞) (volume.restrict Q₂)) :
    (volume (Q₁ ∩ Q₂)).toReal * (m₁ - m₂) ^ 2 ≤
      2 * ∫ x in Q₁, |f x - m₁| ^ 2 ∂volume + 2 * ∫ x in Q₂, |f x - m₂| ^ 2 ∂volume := by
  have hO₁ : volume (Q₁ ∩ Q₂) ≠ ⊤ :=
    ne_top_of_le_ne_top hQ₁ (measure_mono inter_subset_left)
  have : IsFiniteMeasure (volume.restrict Q₁) := isFiniteMeasure_restrict.mpr hQ₁
  have : IsFiniteMeasure (volume.restrict Q₂) := isFiniteMeasure_restrict.mpr hQ₂
  have : IsFiniteMeasure (volume.restrict (Q₁ ∩ Q₂)) := isFiniteMeasure_restrict.mpr hO₁
  have hmono₁ : ∫ x in Q₁ ∩ Q₂, |f x - m₁| ^ 2 ∂volume ≤ ∫ x in Q₁, |f x - m₁| ^ 2 ∂volume := by
    exact setIntegral_mono_set (chainPropIntegrableSq hf₁ m₁)
      (Filter.Eventually.of_forall fun x => sq_nonneg _)
      (Filter.Eventually.of_forall inter_subset_left)
  have hmono₂ : ∫ x in Q₁ ∩ Q₂, |f x - m₂| ^ 2 ∂volume ≤ ∫ x in Q₂, |f x - m₂| ^ 2 ∂volume := by
    exact setIntegral_mono_set (chainPropIntegrableSq hf₂ m₂)
      (Filter.Eventually.of_forall fun x => sq_nonneg _)
      (Filter.Eventually.of_forall inter_subset_right)
  have hf₁' : MemLp f (2 : ℝ≥0∞) (volume.restrict (Q₁ ∩ Q₂)) :=
    hf₁.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  have hf₂' : MemLp f (2 : ℝ≥0∞) (volume.restrict (Q₁ ∩ Q₂)) :=
    hf₂.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
  have hi₁ := chainPropIntegrableSq hf₁' m₁
  have hi₂ := chainPropIntegrableSq hf₂' m₂
  have hpt : ∀ x, (m₁ - m₂) ^ 2 ≤ 2 * |f x - m₁| ^ 2 + 2 * |f x - m₂| ^ 2 := by
    intro x
    rw [sq_abs, sq_abs]
    nlinarith [sq_nonneg (2 * f x - m₁ - m₂)]
  have hint : ∫ x in Q₁ ∩ Q₂, (m₁ - m₂) ^ 2 ∂volume ≤
      ∫ x in Q₁ ∩ Q₂, (2 * |f x - m₁| ^ 2 + 2 * |f x - m₂| ^ 2) ∂volume := by
    exact integral_mono (integrable_const _) ((hi₁.const_mul 2).add (hi₂.const_mul 2)) hpt
  rw [integral_add (hi₁.const_mul 2) (hi₂.const_mul 2), integral_const_mul,
    integral_const_mul, setIntegral_const] at hint
  simp only [Measure.real, smul_eq_mul] at hint
  linarith

/-! ### Telescoping along a chain -/

private theorem chainPropTelescope {X : Type*} (m : X → ℝ) (B : ℝ) {n : ℕ}
    (chain : Fin (n + 1) → X)
    (hstep : ∀ i : Fin n, |m (chain i.castSucc) - m (chain i.succ)| ≤ B) :
    ∀ (k : ℕ) (hk : k < n + 1), |m (chain ⟨k, hk⟩) - m (chain 0)| ≤ k * B := by
  intro k
  induction k with
  | zero =>
    intro hk
    have h0 : (⟨0, hk⟩ : Fin (n + 1)) = 0 := rfl
    simp [h0]
  | succ k ih =>
    intro hk
    have hk' : k < n := Nat.lt_of_succ_lt_succ hk
    have hprev := ih (Nat.lt_of_succ_lt hk)
    have hs := hstep ⟨k, hk'⟩
    have hsucc : (⟨k, hk'⟩ : Fin n).succ = ⟨k + 1, hk⟩ := rfl
    have hcast : (⟨k, hk'⟩ : Fin n).castSucc = ⟨k, Nat.lt_of_succ_lt hk⟩ := rfl
    rw [hsucc, hcast] at hs
    calc |m (chain ⟨k + 1, hk⟩) - m (chain 0)|
        = |(m (chain ⟨k + 1, hk⟩) - m (chain ⟨k, Nat.lt_of_succ_lt hk⟩)) +
            (m (chain ⟨k, Nat.lt_of_succ_lt hk⟩) - m (chain 0))| := by ring_nf
      _ ≤ |m (chain ⟨k + 1, hk⟩) - m (chain ⟨k, Nat.lt_of_succ_lt hk⟩)| +
            |m (chain ⟨k, Nat.lt_of_succ_lt hk⟩) - m (chain 0)| := abs_add_le _ _
      _ ≤ B + k * B := by
          rw [abs_sub_comm] at hs
          exact add_le_add hs hprev
      _ = ((k + 1 : ℕ) : ℝ) * B := by push_cast; ring

/-! ### The per-cube estimate along a chain -/

/-- The enlarged cube attached to a chain datum `(center, rq, rp)`. -/
private abbrev chainPropCube {d : ℕ} (c : GKEK.Phase d × ℝ × ℝ) : Set (GKEK.Phase d) :=
  GKEK.Internal.Wells.phaseProductCube c.1 (2 * c.2.1) (2 * c.2.2)

private theorem chainPropCubeFinite {d : ℕ} (c : GKEK.Phase d × ℝ × ℝ) :
    volume (chainPropCube c) ≠ ⊤ := by
  rw [chainPropCube, chainPropCubeVolume]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

/-- Step bound: two cubes with a large overlap have close means. -/
private theorem chainPropStep {d : ℕ} (f : GKEK.Phase d → ℝ)
    (c₁ c₂ : GKEK.Phase d × ℝ × ℝ) (m₁ m₂ s u K : ℝ) (hs : 0 < s) (hu : 0 < u)
    (hf₁ : MemLp f (2 : ℝ≥0∞) (volume.restrict (chainPropCube c₁)))
    (hf₂ : MemLp f (2 : ℝ≥0∞) (volume.restrict (chainPropCube c₂)))
    (he₁ : ∫ x in chainPropCube c₁, |f x - m₁| ^ 2 ∂volume ≤ K ^ 2)
    (he₂ : ∫ x in chainPropCube c₂, |f x - m₂| ^ 2 ∂volume ≤ K ^ 2) (hK : 0 ≤ K)
    (hO : (s * u) ^ 2 ≤ (volume (chainPropCube c₁ ∩ chainPropCube c₂)).toReal) :
    s * u * |m₁ - m₂| ≤ 2 * K := by
  have hmd := chainPropMeanDifference f m₁ m₂ (chainPropCubeFinite c₁)
    (chainPropCubeFinite c₂) hf₁ hf₂
  have hsq : (s * u * |m₁ - m₂|) ^ 2 ≤ (2 * K) ^ 2 := by
    calc (s * u * |m₁ - m₂|) ^ 2 = (s * u) ^ 2 * (m₁ - m₂) ^ 2 := by rw [mul_pow, sq_abs]
      _ ≤ (volume (chainPropCube c₁ ∩ chainPropCube c₂)).toReal * (m₁ - m₂) ^ 2 :=
          mul_le_mul_of_nonneg_right hO (sq_nonneg _)
      _ ≤ _ := hmd
      _ ≤ (2 * K) ^ 2 := by nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq

/-- Anchor bound: the mean over the first cube is close to the anchor constant. -/
private theorem chainPropAnchor {d : ℕ} (f : GKEK.Phase d → ℝ) (c₀ : GKEK.Phase d × ℝ × ℝ)
    (a α u K : ℝ) (hα : 0 < α) (hu : 0 < u) (hK : 0 ≤ K)
    (hf : MemLp f (2 : ℝ≥0∞) (volume.restrict (chainPropCube c₀)))
    (hV : (α * u) ^ 2 ≤ (volume (chainPropCube c₀)).toReal)
    (hA : ∫ x in chainPropCube c₀, |f x - a| ^ 2 ∂volume ≤ K ^ 2) :
    α * u * |(⨍ x in chainPropCube c₀, f x ∂volume) - a| ≤ K := by
  have hms := chainPropMeanSq f (chainPropCubeFinite c₀) hf a
  have hsq : (α * u * |(⨍ x in chainPropCube c₀, f x ∂volume) - a|) ^ 2 ≤ K ^ 2 := by
    calc (α * u * |(⨍ x in chainPropCube c₀, f x ∂volume) - a|) ^ 2
        = (α * u) ^ 2 * ((⨍ x in chainPropCube c₀, f x ∂volume) - a) ^ 2 := by
          rw [mul_pow, sq_abs]
      _ ≤ (volume (chainPropCube c₀)).toReal * ((⨍ x in chainPropCube c₀, f x ∂volume) - a) ^ 2 :=
          mul_le_mul_of_nonneg_right hV (sq_nonneg _)
      _ ≤ _ := hms
      _ ≤ K ^ 2 := hA
  exact (pow_le_pow_iff_left₀ (by positivity) hK two_ne_zero).mp hsq

/-- Splitting the deviation from a constant `a` at a cube mean `m`. -/
private theorem chainPropShift {d : ℕ} (f : GKEK.Phase d → ℝ) (c : GKEK.Phase d × ℝ × ℝ)
    (m a : ℝ) (hf : MemLp f (2 : ℝ≥0∞) (volume.restrict (chainPropCube c))) :
    ∫ x in chainPropCube c, |f x - a| ^ 2 ∂volume ≤
      2 * ∫ x in chainPropCube c, |f x - m| ^ 2 ∂volume +
        2 * ((volume (chainPropCube c)).toReal * (m - a) ^ 2) := by
  have : IsFiniteMeasure (volume.restrict (chainPropCube c)) :=
    isFiniteMeasure_restrict.mpr (chainPropCubeFinite c)
  have hi₁ := chainPropIntegrableSq hf a
  have hi₂ := chainPropIntegrableSq hf m
  have hpt : ∀ x, |f x - a| ^ 2 ≤ 2 * |f x - m| ^ 2 + 2 * (m - a) ^ 2 := by
    intro x
    rw [sq_abs, sq_abs]
    nlinarith [sq_nonneg (f x - m - (m - a))]
  have hint : ∫ x in chainPropCube c, |f x - a| ^ 2 ∂volume ≤
      ∫ x in chainPropCube c, (2 * |f x - m| ^ 2 + 2 * (m - a) ^ 2) ∂volume :=
    integral_mono hi₁ ((hi₂.const_mul 2).add (integrable_const (2 * (m - a) ^ 2))) hpt
  rw [integral_add (hi₂.const_mul 2) (integrable_const _), integral_const_mul,
    integral_const] at hint
  simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul] at hint
  linarith

/-- The per-cube estimate: every cube of the family inherits the anchored bound along its
chain, with a constant independent of the cube, of `f` and of `E`. -/
private theorem chainPropCore {d : ℕ} (f : GKEK.Phase d → ℝ) (a : ℝ)
    (Cs : Finset (GKEK.Phase d × ℝ × ℝ)) (c₀ : GKEK.Phase d × ℝ × ℝ) (hc₀ : c₀ ∈ Cs)
    (C0 CA s α β u w E : ℝ) (hC0 : 0 < C0) (hCA : 0 ≤ CA) (hs : 0 < s) (hα : 0 < α)
    (hβ : 0 < β) (hu : 0 < u) (hu1 : u ≤ 1) (hw : 1 ≤ w) (hE : 0 ≤ E)
    (hL2 : ∀ c ∈ Cs, MemLp f (2 : ℝ≥0∞) (volume.restrict (chainPropCube c)))
    (hVol : ∀ c ∈ Cs, (α * u) ^ 2 ≤ (volume (chainPropCube c)).toReal ∧
      (volume (chainPropCube c)).toReal ≤ (β * u) ^ 2)
    (hLoc : ∀ c ∈ Cs, ∫ x in chainPropCube c,
      |f x - ⨍ y in chainPropCube c, f y ∂volume| ^ 2 ∂volume ≤ (C0 * w * E) ^ 2)
    (hAnchor : ∫ x in chainPropCube c₀, |f x - a| ^ 2 ∂volume ≤ (CA * E) ^ 2)
    (hChain : ∀ c ∈ Cs, ∃ n : ℕ, (n : ℝ) ≤ C0 / u ^ 2 ∧
      ∃ chain : Fin (n + 1) → GKEK.Phase d × ℝ × ℝ,
        chain 0 = c₀ ∧ chain ⟨n, Nat.lt_succ_self n⟩ = c ∧
        ∀ i : Fin n, chain i.castSucc ∈ Cs ∧ chain i.succ ∈ Cs ∧
          (s * u) ^ 2 ≤ (volume (chainPropCube (chain i.castSucc) ∩
            chainPropCube (chain i.succ))).toReal) :
    ∀ c ∈ Cs, ∫ x in chainPropCube c, |f x - a| ^ 2 ∂volume ≤
      2 * (C0 ^ 2 + β ^ 2 * (2 * C0 ^ 2 / s + CA / α) ^ 2) * (w * E / u ^ 2) ^ 2 := by
  intro c hc
  obtain ⟨m, hm⟩ : ∃ m : GKEK.Phase d × ℝ × ℝ → ℝ,
      ∀ c, m c = ⨍ x in chainPropCube c, f x ∂volume := ⟨_, fun _ => rfl⟩
  have hloc : ∀ c ∈ Cs, ∫ x in chainPropCube c, |f x - m c| ^ 2 ∂volume ≤ (C0 * w * E) ^ 2 := by
    intro c hc
    rw [hm]
    exact hLoc c hc
  have hK : 0 ≤ C0 * w * E := by positivity
  -- the mean along the chain
  obtain ⟨n, hn, chain, h0, hlast, hlinks⟩ := hChain c hc
  have hB : ∀ i : Fin n,
      |m (chain i.castSucc) - m (chain i.succ)| ≤ 2 * (C0 * w * E) / (s * u) := by
    intro i
    obtain ⟨h₁, h₂, hO⟩ := hlinks i
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact chainPropStep f _ _ _ _ s u _ hs hu (hL2 _ h₁) (hL2 _ h₂) (hloc _ h₁) (hloc _ h₂) hK hO
  have htel := chainPropTelescope m _ chain hB n (Nat.lt_succ_self n)
  rw [hlast, h0] at htel
  have hBnn : 0 ≤ 2 * (C0 * w * E) / (s * u) := by positivity
  have hdiffc : |m c - m c₀| ≤ (2 * C0 ^ 2 / s) * (w * E / u ^ 3) := by
    refine htel.trans ?_
    calc (n : ℝ) * (2 * (C0 * w * E) / (s * u))
        ≤ (C0 / u ^ 2) * (2 * (C0 * w * E) / (s * u)) :=
          mul_le_mul_of_nonneg_right hn hBnn
      _ = (2 * C0 ^ 2 / s) * (w * E / u ^ 3) := by field_simp
  -- the anchor
  have hanch : α * u * |m c₀ - a| ≤ CA * E := by
    rw [hm]
    exact chainPropAnchor f c₀ a α u _ hα hu (by positivity) (hL2 c₀ hc₀)
      (hVol c₀ hc₀).1 hAnchor
  set T : ℝ := w * E / u ^ 2 with hT
  have hTnn : 0 ≤ T := by positivity
  have hwE : w * E ≤ T := by
    rw [hT, le_div_iff₀ (by positivity)]
    have : u ^ 2 ≤ 1 := pow_le_one₀ hu.le hu1
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ w) hE]
  have hanch' : |m c₀ - a| ≤ (CA / α) * (T / u) := by
    have h1 : |m c₀ - a| ≤ CA * E / (α * u) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    refine h1.trans ?_
    have : CA * E / (α * u) = (CA / α) * (E / u) := by field_simp
    rw [this]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_div_iff₀ hu hu]
    nlinarith [mul_nonneg hE hu.le]
  have hmain : |m c - a| ≤ (2 * C0 ^ 2 / s + CA / α) * (T / u) := by
    have h1 : (2 * C0 ^ 2 / s) * (w * E / u ^ 3) = (2 * C0 ^ 2 / s) * (T / u) := by
      rw [hT]; field_simp
    calc |m c - a| ≤ |m c - m c₀| + |m c₀ - a| := abs_sub_le _ _ _
      _ ≤ (2 * C0 ^ 2 / s) * (T / u) + (CA / α) * (T / u) := by
          rw [← h1]; exact add_le_add hdiffc hanch'
      _ = (2 * C0 ^ 2 / s + CA / α) * (T / u) := by ring
  -- the cube
  obtain ⟨hV1, hV2⟩ := hVol c hc
  have hshift := chainPropShift f c (m c) a (hL2 c hc)
  have hmsq : (m c - a) ^ 2 ≤ ((2 * C0 ^ 2 / s + CA / α) * (T / u)) ^ 2 := by
    rw [← sq_abs (m c - a)]
    exact pow_le_pow_left₀ (abs_nonneg _) hmain 2
  have hprod : (volume (chainPropCube c)).toReal * (m c - a) ^ 2 ≤
      β ^ 2 * (2 * C0 ^ 2 / s + CA / α) ^ 2 * T ^ 2 := by
    calc (volume (chainPropCube c)).toReal * (m c - a) ^ 2
        ≤ (β * u) ^ 2 * ((2 * C0 ^ 2 / s + CA / α) * (T / u)) ^ 2 :=
          mul_le_mul hV2 hmsq (sq_nonneg _) (by positivity)
      _ = β ^ 2 * (2 * C0 ^ 2 / s + CA / α) ^ 2 * T ^ 2 := by field_simp
  have he : ∫ x in chainPropCube c, |f x - m c| ^ 2 ∂volume ≤ C0 ^ 2 * T ^ 2 := by
    refine (hloc c hc).trans ?_
    have : (w * E) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) hwE 2
    calc (C0 * w * E) ^ 2 = C0 ^ 2 * (w * E) ^ 2 := by ring
      _ ≤ C0 ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_left this (sq_nonneg _)
  calc ∫ x in chainPropCube c, |f x - a| ^ 2 ∂volume
      ≤ 2 * ∫ x in chainPropCube c, |f x - m c| ^ 2 ∂volume +
        2 * ((volume (chainPropCube c)).toReal * (m c - a) ^ 2) := hshift
    _ ≤ 2 * (C0 ^ 2 * T ^ 2) + 2 * (β ^ 2 * (2 * C0 ^ 2 / s + CA / α) ^ 2 * T ^ 2) := by
        linarith
    _ = 2 * (C0 ^ 2 + β ^ 2 * (2 * C0 ^ 2 / s + CA / α) ^ 2) * (w * E / u ^ 2) ^ 2 := by
        rw [hT]; ring

/-! ### Sums over covers and local integrability -/

private theorem chainPropCoverSum {d : ℕ} (g : GKEK.Phase d → ℝ) (hg : ∀ x, 0 ≤ g x)
    (Cs : Finset (GKEK.Phase d × ℝ × ℝ)) (S : Set (GKEK.Phase d))
    (hS : ∀ x ∈ S, ∃ c ∈ Cs, x ∈ chainPropCube c)
    (hint : ∀ c ∈ Cs, IntegrableOn g (chainPropCube c) volume) :
    ∫ x in S, g x ∂volume ≤ ∑ c ∈ Cs, ∫ x in chainPropCube c, g x ∂volume := by
  classical
  have hmeas : ∀ c : GKEK.Phase d × ℝ × ℝ, MeasurableSet (chainPropCube c) :=
    fun c => (chainPropCubeOpen _ _ _).measurableSet
  let W : Set (GKEK.Phase d) := ⋃ c ∈ Cs, chainPropCube c
  have hWmeas : MeasurableSet W := Finset.measurableSet_biUnion Cs fun c _ => hmeas c
  have hWint : IntegrableOn g W volume := integrableOn_finset_iUnion.mpr hint
  have hSW : S ⊆ W := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := hS x hx
    exact Set.mem_biUnion hc hxc
  have hind : ∀ c ∈ Cs, Integrable ((chainPropCube c).indicator g) volume :=
    fun c hc => (integrable_indicator_iff (hmeas c)).mpr (hint c hc)
  calc ∫ x in S, g x ∂volume ≤ ∫ x in W, g x ∂volume :=
        setIntegral_mono_set hWint (Filter.Eventually.of_forall hg)
          (Filter.Eventually.of_forall hSW)
    _ = ∫ x, W.indicator g x ∂volume := (integral_indicator hWmeas).symm
    _ ≤ ∫ x, ∑ c ∈ Cs, (chainPropCube c).indicator g x ∂volume := by
        refine integral_mono ((integrable_indicator_iff hWmeas).mpr hWint)
          (integrable_finsetSum _ hind) fun x => ?_
        by_cases hx : x ∈ W
        · obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp hx
          rw [Set.indicator_of_mem hx]
          calc g x = (chainPropCube c).indicator g x := (Set.indicator_of_mem hxc g).symm
            _ ≤ ∑ c ∈ Cs, (chainPropCube c).indicator g x :=
                Finset.single_le_sum (f := fun c => (chainPropCube c).indicator g x)
                  (fun c _ => Set.indicator_nonneg (fun y _ => hg y) x) hc
        · rw [Set.indicator_of_notMem hx]
          exact Finset.sum_nonneg fun c _ => Set.indicator_nonneg (fun y _ => hg y) x
    _ = ∑ c ∈ Cs, ∫ x, (chainPropCube c).indicator g x ∂volume := integral_finsetSum _ hind
    _ = ∑ c ∈ Cs, ∫ x in chainPropCube c, g x ∂volume := by
        refine Finset.sum_congr rfl fun c _ => ?_
        exact integral_indicator (hmeas c)

/-- Local `L²` membership gives `L²` membership on a set with compact closure. -/
private theorem chainPropMemLpOfCompact {d : ℕ} {β : Type*} [NormedAddCommGroup β]
    [NormedSpace ℝ β] {u : GKEK.Phase d → β}
    (hu : GKEK.LocallyMemLpOn volume (Set.univ : Set (GKEK.Phase d)) u)
    {S : Set (GKEK.Phase d)} (hS : IsCompact (closure S)) :
    MemLp u (2 : ℝ≥0∞) (volume.restrict S) :=
  (hu _ hS (Set.subset_univ _)).mono_measure
    (Measure.restrict_mono subset_closure le_rfl)

/-- The phase point `(x.q, x.p)` is `x`. -/
private theorem chainPropMkSelf {d : ℕ} (x : GKEK.Phase d) : GKEK.Phase.mk x.q x.p = x := by
  apply (WithLp.ext_iff 2).mpr
  exact Prod.ext rfl rfl

/-- The momentum derivative of a test vanishes off the topological support. -/
private theorem chainPropPartialZero {d : ℕ} {φ : GKEK.Phase d → ℝ} {x : GKEK.Phase d}
    (hx : x ∉ tsupport φ) (i : Fin d) : GKEK.phaseMomentumPartial φ i x = 0 := by
  have hev : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  have hcont : Continuous (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) :=
    (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).symm.continuous.comp
      (Continuous.prodMk continuous_const continuous_id)
  have hat : ContinuousAt (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) x.p := hcont.continuousAt
  have hmk : GKEK.Phase.mk x.q x.p = x := chainPropMkSelf x
  have hev2 : ∀ᶠ y in 𝓝 (GKEK.Phase.mk x.q x.p), φ y = 0 := by
    rw [hmk]
    exact hev
  have hev' : (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) =ᶠ[𝓝 x.p] 0 := by
    have := Filter.Tendsto.eventually hat hev2
    filter_upwards [this] with p hp
    exact hp
  unfold GKEK.phaseMomentumPartial
  rw [hev'.fderiv_eq]
  simp

/-- A global weak momentum gradient restricts to every open set. -/
private theorem chainPropWeakGradientRestrict {d : ℕ} {u : GKEK.Phase d → ℝ}
    {G : GKEK.Phase d → GKEK.Pos d}
    (h : GKEK.HasWeakMomentumGradientOn (Set.univ : Set (GKEK.Phase d)) u G)
    {D : Set (GKEK.Phase d)} (hD : IsOpen D) : GKEK.HasWeakMomentumGradientOn D u G := by
  obtain ⟨-, hGm, hu, hG, hweak⟩ := h
  refine ⟨hD, hGm.mono_measure (Measure.restrict_mono (Set.subset_univ D) le_rfl),
    fun K hK _ => hu K hK (Set.subset_univ K), fun K hK _ => hG K hK (Set.subset_univ K), ?_⟩
  intro φ hφ hsupp i
  have hid := hweak φ hφ (Set.subset_univ _) i
  have hvanish : ∀ x, x ∉ D → φ x = 0 ∧ GKEK.phaseMomentumPartial φ i x = 0 := by
    intro x hx
    have hxs : x ∉ tsupport φ := fun hmem => hx (hsupp hmem)
    exact ⟨image_eq_zero_of_notMem_tsupport hxs, chainPropPartialZero hxs i⟩
  have h₁ : ∀ x, x ∉ D → u x * GKEK.phaseMomentumPartial φ i x = 0 := fun x hx => by
    simp [(hvanish x hx).2]
  have h₂ : ∀ x, x ∉ D → (G x).ofLp i * φ x = 0 := fun x hx => by
    simp [(hvanish x hx).1]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h₁,
    setIntegral_eq_integral_of_forall_compl_eq_zero h₂]
  rw [Measure.restrict_univ] at hid
  exact hid

/-! ### Scales -/

private theorem chainPropCubeVolumeBounds {d : ℕ} (c : GKEK.Phase d × ℝ × ℝ)
    (cside Cside δ : ℝ) (hcs : 0 < cside) (hδ : 0 < δ)
    (h1 : cside * δ ≤ c.2.1) (h2 : c.2.1 ≤ Cside * δ) (h3 : cside * δ ≤ c.2.2)
    (h4 : c.2.2 ≤ Cside * δ) :
    ((4 * cside) ^ d * δ ^ d) ^ 2 ≤ (volume (chainPropCube c)).toReal ∧
      (volume (chainPropCube c)).toReal ≤ ((4 * Cside) ^ d * δ ^ d) ^ 2 := by
  have hq : 0 ≤ 2 * (2 * c.2.1) := by nlinarith [mul_pos hcs hδ]
  have hp : 0 ≤ 2 * (2 * c.2.2) := by nlinarith [mul_pos hcs hδ]
  have hV : (volume (chainPropCube c)).toReal =
      (2 * (2 * c.2.1)) ^ d * (2 * (2 * c.2.2)) ^ d := by
    rw [chainPropCube, chainPropCubeVolume, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hq, ENNReal.toReal_ofReal hp]
  rw [hV]
  have hlo : (4 * cside) ^ d * δ ^ d = (4 * cside * δ) ^ d := (mul_pow _ _ _).symm
  have hhi : (4 * Cside) ^ d * δ ^ d = (4 * Cside * δ) ^ d := (mul_pow _ _ _).symm
  have hpos : 0 ≤ 4 * cside * δ := by positivity
  have hq1 : 4 * cside * δ ≤ 2 * (2 * c.2.1) := by linarith
  have hq2 : 2 * (2 * c.2.1) ≤ 4 * Cside * δ := by linarith
  have hp1 : 4 * cside * δ ≤ 2 * (2 * c.2.2) := by linarith
  have hp2 : 2 * (2 * c.2.2) ≤ 4 * Cside * δ := by linarith
  rw [hlo, hhi, sq, sq]
  constructor
  · exact mul_le_mul (pow_le_pow_left₀ hpos hq1 d) (pow_le_pow_left₀ hpos hp1 d)
      (pow_nonneg hpos d) (pow_nonneg hq d)
  · exact mul_le_mul (pow_le_pow_left₀ hq hq2 d) (pow_le_pow_left₀ hp hp2 d)
      (pow_nonneg hp d) (pow_nonneg (hq.trans hq2) d)

private theorem chainPropPowIdentities {δ : ℝ} (hδ : 0 < δ) (N0 : ℝ) (d : ℕ) :
    δ ^ (-(N0 + 3 * (d : ℝ))) = δ ^ (-N0) / (δ ^ d) ^ 3 ∧
      δ ^ (2 * (d : ℝ)) = (δ ^ d) ^ 2 ∧ δ ^ (-(2 * (d : ℝ))) = 1 / (δ ^ d) ^ 2 := by
  have h3 : δ ^ (3 * (d : ℝ)) = (δ ^ d) ^ 3 := by
    rw [show 3 * (d : ℝ) = ((3 * d : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      pow_mul']
  have h2 : δ ^ (2 * (d : ℝ)) = (δ ^ d) ^ 2 := by
    rw [show 2 * (d : ℝ) = ((2 * d : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      pow_mul']
  refine ⟨?_, h2, ?_⟩
  · rw [neg_add, Real.rpow_add hδ, Real.rpow_neg hδ.le (3 * (d : ℝ)), h3, div_eq_mul_inv]
  · rw [Real.rpow_neg hδ.le, h2, one_div]

/-! ### One side of the layer -/

/-- The constant of the side estimate; it depends only on the fixed scales. -/
private noncomputable def chainPropConst (d : ℕ) (C0 cside Cside cO CA : ℝ) : ℝ :=
  Real.sqrt (C0 * (2 * (C0 ^ 2 + ((4 * Cside) ^ d) ^ 2 *
    (2 * C0 ^ 2 / Real.sqrt cO + CA / (4 * cside) ^ d) ^ 2)))

private theorem chainPropConst_pos {d : ℕ} {C0 cside Cside cO CA : ℝ} (hC0 : 0 < C0) :
    0 < chainPropConst d C0 cside Cside cO CA := by
  unfold chainPropConst
  apply Real.sqrt_pos.mpr
  positivity

/-- The side estimate: the layer deviation from the constant `a` is controlled by the
unweighted momentum-gradient energy `E`. -/
private theorem chainPropSide {d : ℕ} (f : GKEK.Phase d → ℝ) (grad : GKEK.Phase d → GKEK.Pos d)
    (a : ℝ) (Cs : Finset (GKEK.Phase d × ℝ × ℝ)) (c₀ : GKEK.Phase d × ℝ × ℝ) (hc₀ : c₀ ∈ Cs)
    (layer : Set (GKEK.Phase d)) (C0 N0 cside Cside cO CA δ E : ℝ) (hC0 : 0 < C0)
    (hN0 : 0 ≤ N0) (hcs : 0 < cside) (hcO : 0 < cO) (hCA : 0 ≤ CA) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hE : 0 ≤ E) (hβ : 0 < Cside)
    (hCard : (Cs.card : ℝ) ≤ C0 * δ ^ (-(2 * (d : ℝ))))
    (hComparable : ∀ c ∈ Cs, cside * δ ≤ c.2.1 ∧ c.2.1 ≤ Cside * δ ∧
      cside * δ ≤ c.2.2 ∧ c.2.2 ≤ Cside * δ)
    (hCover : ∀ x ∈ layer, ∃ c ∈ Cs, x ∈ chainPropCube c)
    (hL2 : ∀ c ∈ Cs, MemLp f (2 : ℝ≥0∞) (volume.restrict (chainPropCube c)))
    (hGradE : ∀ c ∈ Cs, ∫ x in chainPropCube c, ‖grad x‖ ^ 2 ∂volume ≤ E ^ 2)
    (hPoincare : ∀ c ∈ Cs, Real.sqrt (∫ x in chainPropCube c,
        |f x - ⨍ y in chainPropCube c, f y ∂volume| ^ 2 ∂volume) ≤
      C0 * δ ^ (-N0) * Real.sqrt (∫ x in chainPropCube c, ‖grad x‖ ^ 2 ∂volume))
    (hAnchor : ∫ x in chainPropCube c₀, |f x - a| ^ 2 ∂volume ≤ (CA * E) ^ 2)
    (hChain : ∀ c ∈ Cs, ∃ nchain : ℕ, (nchain : ℝ) ≤ C0 * δ ^ (-(2 * (d : ℝ))) ∧
      ∃ chain : Fin (nchain + 1) → GKEK.Phase d × ℝ × ℝ,
        chain 0 = c₀ ∧ chain ⟨nchain, Nat.lt_succ_self nchain⟩ = c ∧
        ∀ i : Fin nchain, chain i.castSucc ∈ Cs ∧ chain i.succ ∈ Cs ∧
          ENNReal.ofReal (cO * δ ^ (2 * (d : ℝ))) ≤ volume (chainPropCube (chain i.castSucc) ∩
            chainPropCube (chain i.succ))) :
    Real.sqrt (∫ x in layer, |f x - a| ^ 2 ∂volume) ≤
      chainPropConst d C0 cside Cside cO CA * δ ^ (-(N0 + 3 * (d : ℝ))) * E := by
  obtain ⟨hp3, hp2, hp1⟩ := chainPropPowIdentities hδ N0 d
  have hu : 0 < δ ^ d := pow_pos hδ d
  have hu1 : δ ^ d ≤ 1 := pow_le_one₀ hδ.le hδ1
  have hw : 1 ≤ δ ^ (-N0) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
  have hs : 0 < Real.sqrt cO := Real.sqrt_pos.mpr hcO
  have hα : 0 < (4 * cside) ^ d := by positivity
  have hβ' : 0 < (4 * Cside) ^ d := by positivity
  set u : ℝ := δ ^ d with hu_def
  set w : ℝ := δ ^ (-N0) with hw_def
  have hcard' : (Cs.card : ℝ) ≤ C0 / u ^ 2 := by
    have := hCard
    rw [hp1] at this
    simpa [div_eq_mul_inv, mul_comm] using this
  have hVol : ∀ c ∈ Cs, ((4 * cside) ^ d * u) ^ 2 ≤ (volume (chainPropCube c)).toReal ∧
      (volume (chainPropCube c)).toReal ≤ ((4 * Cside) ^ d * u) ^ 2 := fun c hc => by
    obtain ⟨h1, h2, h3, h4⟩ := hComparable c hc
    exact chainPropCubeVolumeBounds c cside Cside δ hcs hδ h1 h2 h3 h4
  have hLoc : ∀ c ∈ Cs, ∫ x in chainPropCube c,
      |f x - ⨍ y in chainPropCube c, f y ∂volume| ^ 2 ∂volume ≤ (C0 * w * E) ^ 2 := by
    intro c hc
    have hI₁ : 0 ≤ ∫ x in chainPropCube c,
        |f x - ⨍ y in chainPropCube c, f y ∂volume| ^ 2 ∂volume :=
      integral_nonneg fun _ => sq_nonneg _
    have hI₂ : 0 ≤ ∫ x in chainPropCube c, ‖grad x‖ ^ 2 ∂volume :=
      integral_nonneg fun _ => sq_nonneg _
    have h1 := hPoincare c hc
    have h2 : (C0 * w * Real.sqrt (∫ x in chainPropCube c, ‖grad x‖ ^ 2 ∂volume)) ^ 2 ≤
        (C0 * w * E) ^ 2 := by
      calc (C0 * w * Real.sqrt (∫ x in chainPropCube c, ‖grad x‖ ^ 2 ∂volume)) ^ 2
          = (C0 * w) ^ 2 * (Real.sqrt (∫ x in chainPropCube c, ‖grad x‖ ^ 2 ∂volume)) ^ 2 := by
            ring
        _ = (C0 * w) ^ 2 * ∫ x in chainPropCube c, ‖grad x‖ ^ 2 ∂volume := by
            rw [Real.sq_sqrt hI₂]
        _ ≤ (C0 * w) ^ 2 * E ^ 2 := mul_le_mul_of_nonneg_left (hGradE c hc) (sq_nonneg _)
        _ = (C0 * w * E) ^ 2 := by ring
    calc _ = (Real.sqrt (∫ x in chainPropCube c,
            |f x - ⨍ y in chainPropCube c, f y ∂volume| ^ 2 ∂volume)) ^ 2 :=
          (Real.sq_sqrt hI₁).symm
      _ ≤ (C0 * w * Real.sqrt (∫ x in chainPropCube c, ‖grad x‖ ^ 2 ∂volume)) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      _ ≤ _ := h2
  have hChain' : ∀ c ∈ Cs, ∃ n : ℕ, (n : ℝ) ≤ C0 / u ^ 2 ∧
      ∃ chain : Fin (n + 1) → GKEK.Phase d × ℝ × ℝ,
        chain 0 = c₀ ∧ chain ⟨n, Nat.lt_succ_self n⟩ = c ∧
        ∀ i : Fin n, chain i.castSucc ∈ Cs ∧ chain i.succ ∈ Cs ∧
          (Real.sqrt cO * u) ^ 2 ≤ (volume (chainPropCube (chain i.castSucc) ∩
            chainPropCube (chain i.succ))).toReal := by
    intro c hc
    obtain ⟨n, hn, chain, h0, hlast, hlinks⟩ := hChain c hc
    refine ⟨n, ?_, chain, h0, hlast, fun i => ?_⟩
    · rw [hp1] at hn
      simpa [div_eq_mul_inv, mul_comm] using hn
    · obtain ⟨h₁, h₂, hO⟩ := hlinks i
      refine ⟨h₁, h₂, ?_⟩
      have hfin : volume (chainPropCube (chain i.castSucc) ∩
          chainPropCube (chain i.succ)) ≠ ⊤ :=
        ne_top_of_le_ne_top (chainPropCubeFinite _) (measure_mono inter_subset_left)
      have := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hO
      rw [hp2] at this
      rw [mul_pow, Real.sq_sqrt hcO.le]
      exact this
  have hcore := chainPropCore f a Cs c₀ hc₀ C0 CA (Real.sqrt cO) ((4 * cside) ^ d)
    ((4 * Cside) ^ d) u w E hC0 hCA hs hα hβ' hu hu1 hw hE hL2 hVol hLoc hAnchor hChain'
  set Lsq : ℝ := 2 * (C0 ^ 2 + ((4 * Cside) ^ d) ^ 2 *
    (2 * C0 ^ 2 / Real.sqrt cO + CA / (4 * cside) ^ d) ^ 2) with hLsq
  have hLsqpos : 0 < Lsq := by positivity
  set T : ℝ := w * E / u ^ 2 with hT
  have hTnn : 0 ≤ T := by positivity
  have hint : ∀ c ∈ Cs, IntegrableOn (fun x => |f x - a| ^ 2) (chainPropCube c) volume := by
    intro c hc
    have : IsFiniteMeasure (volume.restrict (chainPropCube c)) :=
      isFiniteMeasure_restrict.mpr (chainPropCubeFinite c)
    exact chainPropIntegrableSq (hL2 c hc) a
  have hsum := chainPropCoverSum (fun x => |f x - a| ^ 2) (fun x => sq_nonneg _) Cs layer
    hCover hint
  have hbound : ∫ x in layer, |f x - a| ^ 2 ∂volume ≤
      (Real.sqrt (C0 * Lsq) * (T / u)) ^ 2 := by
    calc ∫ x in layer, |f x - a| ^ 2 ∂volume
        ≤ ∑ c ∈ Cs, ∫ x in chainPropCube c, |f x - a| ^ 2 ∂volume := hsum
      _ ≤ ∑ c ∈ Cs, Lsq * T ^ 2 :=
          Finset.sum_le_sum fun c hc => by
            have := hcore c hc
            rw [hLsq, hT]
            exact this
      _ = Cs.card * (Lsq * T ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ C0 / u ^ 2 * (Lsq * T ^ 2) :=
          mul_le_mul_of_nonneg_right hcard' (by positivity)
      _ = (Real.sqrt (C0 * Lsq) * (T / u)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), div_pow, hT]
          field_simp
  have hfinal : Real.sqrt (∫ x in layer, |f x - a| ^ 2 ∂volume) ≤
      Real.sqrt (C0 * Lsq) * (T / u) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hbound⟩
  have hexp : T / u = δ ^ (-(N0 + 3 * (d : ℝ))) * E := by
    rw [hp3, hT]
    field_simp
  rw [hexp] at hfinal
  unfold chainPropConst
  linarith

/-- Transfer of the anchored estimate to a sub-cube, in squared form. -/
private theorem chainPropAnchorSq {d : ℕ} (f : GKEK.Phase d → ℝ) (grad : GKEK.Phase d → GKEK.Pos d)
    (S T : Set (GKEK.Phase d)) (a CM E : ℝ) (hTS : T ⊆ S)
    (hfin : volume S ≠ ⊤) (hf : MemLp f (2 : ℝ≥0∞) (volume.restrict S))
    (hgradS : ∫ x in S, ‖grad x‖ ^ 2 ∂volume ≤ E ^ 2)
    (hAnchor : Real.sqrt (∫ x in S, |f x - a| ^ 2 ∂volume) ≤
      CM * Real.sqrt (∫ x in S, ‖grad x‖ ^ 2 ∂volume)) :
    ∫ x in T, |f x - a| ^ 2 ∂volume ≤ (CM * E) ^ 2 := by
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hfin
  have hI₁ : 0 ≤ ∫ x in S, |f x - a| ^ 2 ∂volume := integral_nonneg fun _ => sq_nonneg _
  have hI₂ : 0 ≤ ∫ x in S, ‖grad x‖ ^ 2 ∂volume := integral_nonneg fun _ => sq_nonneg _
  have hmono : ∫ x in T, |f x - a| ^ 2 ∂volume ≤ ∫ x in S, |f x - a| ^ 2 ∂volume :=
    setIntegral_mono_set (chainPropIntegrableSq hf a)
      (Filter.Eventually.of_forall fun x => sq_nonneg _)
      (Filter.Eventually.of_forall fun x hx => hTS hx)
  calc ∫ x in T, |f x - a| ^ 2 ∂volume ≤ ∫ x in S, |f x - a| ^ 2 ∂volume := hmono
    _ = (Real.sqrt (∫ x in S, |f x - a| ^ 2 ∂volume)) ^ 2 := (Real.sq_sqrt hI₁).symm
    _ ≤ (CM * Real.sqrt (∫ x in S, ‖grad x‖ ^ 2 ∂volume)) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hAnchor 2
    _ = CM ^ 2 * ∫ x in S, ‖grad x‖ ^ 2 ∂volume := by rw [mul_pow, Real.sq_sqrt hI₂]
    _ ≤ CM ^ 2 * E ^ 2 := mul_le_mul_of_nonneg_left hgradS (sq_nonneg _)
    _ = (CM * E) ^ 2 := by ring

set_option linter.unusedVariables false in
set_option linter.style.whitespace false in
/-- The chain propagation step in the proof of Lemma (cp:lem:kinetic-cs-access) (Step 3 of the proof
of Lemma (cp:lem:kinetic-cs-access)). With the geometric data fixed, the left and right layer
deviations are bounded by `Cprop * δ ^ (-(N0 + 3 * d))` times the unweighted momentum-gradient norm
on the union of the enlarged cubes and the anchor products. -/
theorem kineticCsChainPropagation {d : ℕ} (U : GKEK.Pos d → ℝ) (γ : ℝ) (hγ : 0<γ) (qa qb :
    GKEK.Pos d) (hStanding : GKEK.Standing U qa qb) (lam : ℝ) (hLevel : GKEK.IsLevel U qa qb
    lam) (A B : Set (GKEK.Phase d)) (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U
    lam qb B) (hAB : Disjoint A B) (z n : GKEK.Phase d) (E : EuclideanSpace ℝ (Fin (2*d-1))
    →ₗᵢ[ℝ] GKEK.Phase d) (P : GKEK.Chart (2*d-1) ≃L[ℝ] GKEK.Phase d) (a rstar Hstar : ℝ) (IY :
    Set ℝ × Set (EuclideanSpace ℝ (Fin (2*d-1)))) (hd : Module.finrank ℝ (GKEK.Phase
    d)=(2*d-1)+1) (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY) (C0 N0
    b cside Cside cOverlap : ℝ) (hScale : 0<C0 ∧ 0≤N0 ∧ 0<b ∧ 0<cside ∧ 0<Cside ∧ cside≤Cside ∧
    0<cOverlap) (OqMinus OqPlus OpMinus OpPlus OintMinus OintPlus OextMinus OextPlus : Set
    (GKEK.Pos d)) (hAnchorOpen : IsOpen OqMinus ∧ IsOpen OqPlus ∧ IsOpen OpMinus ∧ IsOpen OpPlus
    ∧ IsOpen OintMinus ∧ IsOpen OintPlus ∧ Bornology.IsBounded OqMinus ∧ Bornology.IsBounded
    OqPlus ∧ Bornology.IsBounded OpMinus ∧ Bornology.IsBounded OpPlus ∧ Convex ℝ OpMinus ∧
    Convex ℝ OpPlus ∧ OintMinus⊆OpMinus ∧ OextMinus⊆OpMinus ∧ OintPlus⊆OpPlus ∧ OextPlus⊆OpPlus)
    (hAnchorVolume : 0<volume OqMinus ∧ 0<volume OqPlus ∧ 0<volume OintMinus ∧ 0<volume OintPlus
    ∧ 0<volume OextMinus ∧ 0<volume OextPlus) (hAnchorInterior : (∀ q∈OqMinus, ∀ p∈OintMinus,
    GKEK.Phase.mk q p∈interior A) ∧ (∀ q∈OqPlus, ∀ p∈OintPlus, GKEK.Phase.mk q p∈interior B)) :
    ∃ Cprop : ℝ, 0<Cprop ∧ ∀ (δ ε : ℝ) (hδ : 0<δ) (hδone : δ≤1) (hε : 0<ε) (hεone : ε≤1) (Cminus
    Cplus : Finset (GKEK.Phase d × ℝ × ℝ)) (cminus cplus : GKEK.Phase d × ℝ × ℝ) (hAnchored :
    cminus∈Cminus ∧ cplus∈Cplus ∧ cminus.1.q∈OqMinus ∧ cminus.1.p∈OextMinus ∧ cplus.1.q∈OqPlus ∧
    cplus.1.p∈OextPlus) (hCard : ((Cminus.card+Cplus.card:ℕ):ℝ)≤C0*δ^(-(2*(d:ℝ)))) (hComparable
    : (∀ c∈Cminus, cside*δ≤c.2.1 ∧ c.2.1≤Cside*δ ∧ cside*δ≤c.2.2 ∧ c.2.2≤Cside*δ) ∧ (∀ c∈Cplus,
    cside*δ≤c.2.1 ∧ c.2.1≤Cside*δ ∧ cside*δ≤c.2.2 ∧ c.2.2≤Cside*δ)) (hCover : (∀
    x∈GKEK.Internal.Diffusive.kineticCsLayerMinus z P
    (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle)
    (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) δ, ∃ c∈Cminus,
    x∈GKEK.Internal.Wells.phaseProductCube c.1 (2*c.2.1) (2*c.2.2)) ∧ (∀
    x∈GKEK.Internal.Diffusive.kineticCsLayerPlus z P
    (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle)
    (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) δ, ∃ c∈Cplus,
    x∈GKEK.Internal.Wells.phaseProductCube c.1 (2*c.2.1) (2*c.2.2))) (hAnchorCubes : (∀
    x∈GKEK.Internal.Wells.phaseProductCube cminus.1 (2*cminus.2.1) (2*cminus.2.2), x.q∈OqMinus ∧
    x.p∈OextMinus) ∧ (∀ x∈GKEK.Internal.Wells.phaseProductCube cplus.1 (2*cplus.2.1)
    (2*cplus.2.2), x.q∈OqPlus ∧ x.p∈OextPlus)) (hLow : ((∀ c∈Cminus, Disjoint
    (GKEK.Internal.Wells.phaseProductCube c.1 (2*c.2.1) (2*c.2.2)) (A∪B) ∧ ∀
    x∈GKEK.Internal.Wells.phaseProductCube c.1 (2*c.2.1) (2*c.2.2), GKEK.ham U x≤Hstar-b*δ) ∧ (∀
    c∈Cplus, Disjoint (GKEK.Internal.Wells.phaseProductCube c.1 (2*c.2.1) (2*c.2.2)) (A∪B) ∧ ∀
    x∈GKEK.Internal.Wells.phaseProductCube c.1 (2*c.2.1) (2*c.2.2), GKEK.ham U x≤Hstar-b*δ)) ∧
    (∀ q∈OqMinus, ∀ p∈OextMinus, GKEK.Phase.mk q p∉A∪B ∧ GKEK.ham U (GKEK.Phase.mk q
    p)≤Hstar-b*δ) ∧ (∀ q∈OqPlus, ∀ p∈OextPlus, GKEK.Phase.mk q p∉A∪B ∧ GKEK.ham U (GKEK.Phase.mk
    q p)≤Hstar-b*δ) ∧ (∀ q∈OqMinus, ∀ p∈OpMinus, GKEK.ham U (GKEK.Phase.mk q p)≤Hstar-b*δ) ∧ (∀
    q∈OqPlus, ∀ p∈OpPlus, GKEK.ham U (GKEK.Phase.mk q p)≤Hstar-b*δ)) (hChainMinus : ∀ c∈Cminus,
    ∃ nchain : ℕ, nchain≤C0*δ^(-(2*(d:ℝ))) ∧ ∃ chain : Fin (nchain+1)→GKEK.Phase d×ℝ×ℝ, chain
    0=cminus ∧ chain ⟨nchain,Nat.lt_succ_self nchain⟩=c ∧ ∀ i : Fin nchain, (chain
    i.castSucc)∈Cminus ∧ (chain i.succ)∈Cminus ∧ ENNReal.ofReal (cOverlap*δ^(2*(d:ℝ)))≤volume
    ((GKEK.Internal.Wells.phaseProductCube (chain i.castSucc).1 (2*(chain i.castSucc).2.1)
    (2*(chain i.castSucc).2.2))∩(GKEK.Internal.Wells.phaseProductCube (chain i.succ).1 (2*(chain
    i.succ).2.1) (2*(chain i.succ).2.2)))) (hChainPlus : ∀ c∈Cplus, ∃ nchain : ℕ,
    nchain≤C0*δ^(-(2*(d:ℝ))) ∧ ∃ chain : Fin (nchain+1)→GKEK.Phase d×ℝ×ℝ, chain 0=cplus ∧ chain
    ⟨nchain,Nat.lt_succ_self nchain⟩=c ∧ ∀ i : Fin nchain, (chain i.castSucc)∈Cplus ∧ (chain
    i.succ)∈Cplus ∧ ENNReal.ofReal (cOverlap*δ^(2*(d:ℝ)))≤volume
    ((GKEK.Internal.Wells.phaseProductCube (chain i.castSucc).1 (2*(chain i.castSucc).2.1)
    (2*(chain i.castSucc).2.2))∩(GKEK.Internal.Wells.phaseProductCube (chain i.succ).1 (2*(chain
    i.succ).2.1) (2*(chain i.succ).2.2)))) (grad : GKEK.Phase d → GKEK.Pos d) (hGrad :
    GKEK.HasWeakMomentumGradientOn Set.univ (GKEK.Internal.Wells.selectedForwardPotential U γ ε
    A B) grad ∧ MemLp grad (2:ℝ≥0∞) (GKEK.gibbs U ε)) (hOne : ∀ᵐ x ∂volume.restrict {x |
    x.q∈OqMinus ∧ x.p∈OintMinus}, GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x=1)
    (hZero : ∀ᵐ x ∂volume.restrict {x | x.q∈OqPlus ∧ x.p∈OintPlus},
    GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x=0) (hPoincare : (∀ c∈Cminus,
    let Q := GKEK.Internal.Wells.phaseProductCube c.1 (2*c.2.1) (2*c.2.2); Real.sqrt (∫ x in Q,
    |GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x - (⨍ y in Q,
    GKEK.Internal.Wells.selectedForwardPotential U γ ε A B y ∂volume)|^2 ∂volume) ≤
    C0*δ^(-N0)*Real.sqrt (∫ x in Q, ‖grad x‖^2 ∂volume)) ∧ (∀ c∈Cplus,
    let Q := GKEK.Internal.Wells.phaseProductCube c.1 (2*c.2.1) (2*c.2.2); Real.sqrt (∫ x in Q,
    |GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x - (⨍ y in Q,
    GKEK.Internal.Wells.selectedForwardPotential U γ ε A B y ∂volume)|^2 ∂volume) ≤
    C0*δ^(-N0)*Real.sqrt (∫ x in Q, ‖grad x‖^2 ∂volume))), Real.sqrt (∫ x in
    GKEK.Internal.Diffusive.kineticCsLayerMinus z P
    (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle)
    (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) δ,
    |GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x-1|^2 ∂volume)+Real.sqrt (∫ x in
    GKEK.Internal.Diffusive.kineticCsLayerPlus z P
    (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle)
    (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) δ,
    |GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x|^2
    ∂volume)≤Cprop*δ^(-(N0+3*(d:ℝ)))*Real.sqrt (∫ x in {x | (∃ c, c∈(Cminus : Set (GKEK.Phase d
    × ℝ × ℝ)) ∧ x∈GKEK.Internal.Wells.phaseProductCube c.1 (2*c.2.1) (2*c.2.2)) ∨ (∃ c, c∈(Cplus
    : Set (GKEK.Phase d × ℝ × ℝ)) ∧ x∈GKEK.Internal.Wells.phaseProductCube c.1 (2*c.2.1)
    (2*c.2.2)) ∨ (x.q∈OqMinus ∧ x.p∈OpMinus) ∨ (x.q∈OqPlus ∧ x.p∈OpPlus)}, ‖grad x‖^2 ∂volume)
:= by
  classical
  obtain ⟨hC0, hN0, hb, hcs, hCs, hcC, hcO⟩ := hScale
  obtain ⟨hOqMo, hOqPo, hOpMo, hOpPo, hOiMo, hOiPo, hOqMb, hOqPb, hOpMb, hOpPb, hOpMc, hOpPc,
    hOiM, hOeM, hOiP, hOeP⟩ := hAnchorOpen
  obtain ⟨hvqM, hvqP, hviM, hviP, hveM, hveP⟩ := hAnchorVolume
  obtain ⟨CMinus, CPlus, hCMinus, hCPlus, hAnch⟩ := kineticCsAnchoredMomentumPoincare
    OqMinus OqPlus OpMinus OpPlus OintMinus OintPlus
    ⟨hOqMo, hOqPo, hOpMo, hOpPo, hOiMo, hOiPo⟩ ⟨hOpMc, hOpPc⟩ ⟨hOqMb, hOqPb, hOpMb, hOpPb⟩
    ⟨hOiM, hOiP⟩ ⟨hvqM, hvqP, hviM, hviP⟩
  obtain ⟨CA, hCAdef⟩ : ∃ CA : ℝ, CA = max CMinus CPlus := ⟨_, rfl⟩
  have hCAM : CMinus ≤ CA := hCAdef ▸ le_max_left _ _
  have hCAP : CPlus ≤ CA := hCAdef ▸ le_max_right _ _
  have hCApos : 0 ≤ CA := hCMinus.le.trans hCAM
  refine ⟨2 * chainPropConst d C0 cside Cside cOverlap CA,
    mul_pos two_pos (chainPropConst_pos hC0), ?_⟩
  intro δ ε hδ hδone hε hεone Cminus Cplus cminus cplus hAnchored hCard hComparable hCover
    hAnchorCubes hLow hChainMinus hChainPlus grad hGrad hOne hZero hPoincare
  set h := GKEK.Internal.Wells.selectedForwardPotential U γ ε A B with hh
  obtain ⟨hweak, -⟩ := hGrad
  obtain ⟨hcminus, hcplus, -⟩ := hAnchored
  have hhL2 := hweak.2.2.1
  have hgL2 := hweak.2.2.2.1
  -- anchor products
  have hq : Continuous (fun x : GKEK.Phase d => x.q) :=
    WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)
  have hp : Continuous (fun x : GKEK.Phase d => x.p) :=
    WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
  have hAMopen : IsOpen {x : GKEK.Phase d | x.q ∈ OqMinus ∧ x.p ∈ OpMinus} :=
    (hOqMo.preimage hq).inter (hOpMo.preimage hp)
  have hAPopen : IsOpen {x : GKEK.Phase d | x.q ∈ OqPlus ∧ x.p ∈ OpPlus} :=
    (hOqPo.preimage hq).inter (hOpPo.preimage hp)
  have hAMcomp := chainPropProductClosureCompact OqMinus OpMinus hOqMb.isCompact_closure
    hOpMb.isCompact_closure
  have hAPcomp := chainPropProductClosureCompact OqPlus OpPlus hOqPb.isCompact_closure
    hOpPb.isCompact_closure
  have hAMfin : volume {x : GKEK.Phase d | x.q ∈ OqMinus ∧ x.p ∈ OpMinus} ≠ ⊤ :=
    ne_top_of_le_ne_top hAMcomp.measure_lt_top.ne (measure_mono subset_closure)
  have hAPfin : volume {x : GKEK.Phase d | x.q ∈ OqPlus ∧ x.p ∈ OpPlus} ≠ ⊤ :=
    ne_top_of_le_ne_top hAPcomp.measure_lt_top.ne (measure_mono subset_closure)
  have hhM := chainPropMemLpOfCompact hhL2 hAMcomp
  have hhP := chainPropMemLpOfCompact hhL2 hAPcomp
  have hgM := chainPropMemLpOfCompact hgL2 hAMcomp
  have hgP := chainPropMemLpOfCompact hgL2 hAPcomp
  have hAnchored := hAnch _ grad _ grad
    ⟨chainPropWeakGradientRestrict hweak hAMopen, chainPropWeakGradientRestrict hweak hAPopen⟩
    ⟨hhM, hgM, hhP, hgP⟩ hOne hZero
  obtain ⟨hAM, hAP⟩ := hAnchored
  -- the union and its energy
  obtain ⟨Uδ, hUδ⟩ : ∃ Uδ : Set (GKEK.Phase d), Uδ = {x | (∃ c, c ∈ (Cminus : Set
      (GKEK.Phase d × ℝ × ℝ)) ∧ x ∈ chainPropCube c) ∨ (∃ c, c ∈ (Cplus : Set
      (GKEK.Phase d × ℝ × ℝ)) ∧ x ∈ chainPropCube c) ∨ (x.q ∈ OqMinus ∧ x.p ∈ OpMinus) ∨
      (x.q ∈ OqPlus ∧ x.p ∈ OpPlus)} := ⟨_, rfl⟩
  have hgcube : ∀ c : GKEK.Phase d × ℝ × ℝ,
      IntegrableOn (fun x => ‖grad x‖ ^ 2) (chainPropCube c) volume := fun c =>
    (memLp_two_iff_integrable_sq_norm
      (chainPropMemLpOfCompact hgL2 (chainPropCubeClosureCompact _ _ _)).aestronglyMeasurable).mp
      (chainPropMemLpOfCompact hgL2 (chainPropCubeClosureCompact _ _ _))
  have hgUδ : IntegrableOn (fun x => ‖grad x‖ ^ 2) Uδ volume := by
    have hW : IntegrableOn (fun x => ‖grad x‖ ^ 2)
        (((⋃ c ∈ Cminus, chainPropCube c) ∪ (⋃ c ∈ Cplus, chainPropCube c)) ∪
          {x : GKEK.Phase d | x.q ∈ OqMinus ∧ x.p ∈ OpMinus} ∪
          {x : GKEK.Phase d | x.q ∈ OqPlus ∧ x.p ∈ OpPlus}) volume := by
      refine (((integrableOn_finset_iUnion.mpr fun c _ => hgcube c).union
        (integrableOn_finset_iUnion.mpr fun c _ => hgcube c)).union ?_).union ?_
      · exact (memLp_two_iff_integrable_sq_norm hgM.aestronglyMeasurable).mp hgM
      · exact (memLp_two_iff_integrable_sq_norm hgP.aestronglyMeasurable).mp hgP
    refine hW.mono_set ?_
    intro x hx
    rw [hUδ] at hx
    rcases hx with ⟨c, hc, hxc⟩ | ⟨c, hc, hxc⟩ | hM | hP
    · exact Or.inl (Or.inl (Or.inl (Set.mem_biUnion hc hxc)))
    · exact Or.inl (Or.inl (Or.inr (Set.mem_biUnion hc hxc)))
    · exact Or.inl (Or.inr hM)
    · exact Or.inr hP
  have hgmono : ∀ S : Set (GKEK.Phase d), S ⊆ Uδ →
      ∫ x in S, ‖grad x‖ ^ 2 ∂volume ≤ ∫ x in Uδ, ‖grad x‖ ^ 2 ∂volume := fun S hS =>
    setIntegral_mono_set hgUδ (Filter.Eventually.of_forall fun x => sq_nonneg _)
      (Filter.Eventually.of_forall fun x hx => hS hx)
  have hEq : 0 ≤ ∫ x in Uδ, ‖grad x‖ ^ 2 ∂volume := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨Eg, hEgdef⟩ : ∃ Eg : ℝ, Eg = Real.sqrt (∫ x in Uδ, ‖grad x‖ ^ 2 ∂volume) := ⟨_, rfl⟩
  have hEg0 : 0 ≤ Eg := hEgdef ▸ Real.sqrt_nonneg _
  have hEg2 : Eg ^ 2 = ∫ x in Uδ, ‖grad x‖ ^ 2 ∂volume := by
    rw [hEgdef, Real.sq_sqrt hEq]
  have hgradE : ∀ S : Set (GKEK.Phase d), S ⊆ Uδ → ∫ x in S, ‖grad x‖ ^ 2 ∂volume ≤ Eg ^ 2 :=
    fun S hS => hEg2 ▸ hgmono S hS
  have hcubeMinus : ∀ c ∈ Cminus, chainPropCube c ⊆ Uδ := fun c hc x hx => by
    rw [hUδ]
    exact Or.inl ⟨c, Finset.mem_coe.mpr hc, hx⟩
  have hcubePlus : ∀ c ∈ Cplus, chainPropCube c ⊆ Uδ := fun c hc x hx => by
    rw [hUδ]
    exact Or.inr (Or.inl ⟨c, Finset.mem_coe.mpr hc, hx⟩)
  have hAMsub : {x : GKEK.Phase d | x.q ∈ OqMinus ∧ x.p ∈ OpMinus} ⊆ Uδ := fun x hx => by
    rw [hUδ]
    exact Or.inr (Or.inr (Or.inl hx))
  have hAPsub : {x : GKEK.Phase d | x.q ∈ OqPlus ∧ x.p ∈ OpPlus} ⊆ Uδ := fun x hx => by
    rw [hUδ]
    exact Or.inr (Or.inr (Or.inr hx))
  -- anchor squares
  have hanchM : ∫ x in chainPropCube cminus, |h x - 1| ^ 2 ∂volume ≤ (CA * Eg) ^ 2 := by
    have := chainPropAnchorSq h grad {x | x.q ∈ OqMinus ∧ x.p ∈ OpMinus}
      (chainPropCube cminus) 1 CMinus Eg (fun x hx => ⟨(hAnchorCubes.1 x hx).1,
        hOeM (hAnchorCubes.1 x hx).2⟩) hAMfin hhM (hgradE _ hAMsub) hAM
    exact this.trans (pow_le_pow_left₀ (mul_nonneg hCMinus.le hEg0)
      (mul_le_mul_of_nonneg_right hCAM hEg0) 2)
  have hanchP : ∫ x in chainPropCube cplus, |h x - 0| ^ 2 ∂volume ≤ (CA * Eg) ^ 2 := by
    have := chainPropAnchorSq h grad {x | x.q ∈ OqPlus ∧ x.p ∈ OpPlus}
      (chainPropCube cplus) 0 CPlus Eg (fun x hx => ⟨(hAnchorCubes.2 x hx).1,
        hOeP (hAnchorCubes.2 x hx).2⟩) hAPfin hhP (hgradE _ hAPsub)
      (by simpa only [sub_zero] using hAP)
    exact this.trans (pow_le_pow_left₀ (mul_nonneg hCPlus.le hEg0)
      (mul_le_mul_of_nonneg_right hCAP hEg0) 2)
  -- the two sides
  have hcardM : (Cminus.card : ℝ) ≤ C0 * δ ^ (-(2 * (d : ℝ))) :=
    le_trans (by exact_mod_cast Nat.le_add_right _ _) hCard
  have hcardP : (Cplus.card : ℝ) ≤ C0 * δ ^ (-(2 * (d : ℝ))) :=
    le_trans (by exact_mod_cast Nat.le_add_left _ _) hCard
  have hsideM := chainPropSide h grad 1 Cminus cminus hcminus _ C0 N0 cside Cside cOverlap CA δ
    Eg hC0 hN0 hcs hcO hCApos hδ hδone hEg0 hCs hcardM hComparable.1 hCover.1
    (fun c _ => chainPropMemLpOfCompact hhL2 (chainPropCubeClosureCompact _ _ _))
    (fun c hc => hgradE _ (hcubeMinus c hc)) (fun c hc => hPoincare.1 c hc) hanchM
    hChainMinus
  have hsideP := chainPropSide h grad 0 Cplus cplus hcplus _ C0 N0 cside Cside cOverlap CA δ
    Eg hC0 hN0 hcs hcO hCApos hδ hδone hEg0 hCs hcardP hComparable.2 hCover.2
    (fun c _ => chainPropMemLpOfCompact hhL2 (chainPropCubeClosureCompact _ _ _))
    (fun c hc => hgradE _ (hcubePlus c hc)) (fun c hc => hPoincare.2 c hc) hanchP
    hChainPlus
  simp only [sub_zero] at hsideP
  have hfinal : Real.sqrt (∫ x in kineticCsLayerMinus z P
        (selectedSaddleLongitudinalProfile hSaddle) (selectedSaddleTransverseProfile hSaddle) δ,
        |h x - 1| ^ 2 ∂volume) +
      Real.sqrt (∫ x in kineticCsLayerPlus z P
        (selectedSaddleLongitudinalProfile hSaddle) (selectedSaddleTransverseProfile hSaddle) δ,
        |h x| ^ 2 ∂volume) ≤
      2 * chainPropConst d C0 cside Cside cOverlap CA * δ ^ (-(N0 + 3 * (d : ℝ))) *
        Real.sqrt (∫ x in Uδ, ‖grad x‖ ^ 2 ∂volume) := by
    rw [← hEgdef]
    linarith
  rw [hUδ] at hfinal
  exact hfinal

end GKEK.Internal.Diffusive
