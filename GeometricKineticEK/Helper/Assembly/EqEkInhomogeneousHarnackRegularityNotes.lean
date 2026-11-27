/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrSecInterfaceAveragingHarnackPair

/-! # Strong Harnack pair of the regularity notes for the stationary extension

The regularity notes step in the proof of equation (eq:ek-inhomogeneous-harnack) (the manuscript,
equation (eq:ek-inhomogeneous-harnack)), with proof input the rescaled strong Harnack pair for the
stationary averaging solution (the application of the kinetic regularity estimates to the
manuscript, paragraph Proposition (lem:ek-averaging)).

For a compact `K` inside an open set `D`, a continuous nonnegative function `f` on `D` solving the
cylinder equations at the translated later centers satisfies the pointwise Harnack inequality
`sup_{Q_ℓ⁻} f ≤ C (inf_{Q_ℓ⁺} f + ℓ²)`, including the later top-time slice, and the later top box of
radii `cℓ` and `cℓ³` lies in the later comparison cylinder.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Assembly

/-! ### Geometry of the translated cylinders -/

private theorem hrnMkQ {d : ℕ} (a b : GKEK.Pos d) : (GKEK.Phase.mk a b).q = a := rfl

private theorem hrnMkP {d : ℕ} (a b : GKEK.Pos d) : (GKEK.Phase.mk a b).p = b := rfl

private theorem hrnMkEta {d : ℕ} (x : GKEK.Phase d) : GKEK.Phase.mk x.q x.p = x := by
  apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
  apply Prod.ext <;> simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.equiv_apply]

/-- A smaller cylinder with the same center lies in a larger one. -/
private theorem hrnCylinderMono {d : ℕ} {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R)
    (w : ℝ × GKEK.Phase d) :
    GKEK.kineticCylinder (d := d) r hr w ⊆ GKEK.kineticCylinder (d := d) R hR w := by
  intro x hx
  simp only [GKEK.kineticCylinder, Set.mem_ofPred_eq] at hx ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have hr2 : r ^ 2 ≤ R ^ 2 := by gcongr
  have hr3 : r ^ 3 ≤ R ^ 3 := by gcongr
  exact ⟨by linarith, h2, lt_of_lt_of_le h3 hr3, lt_of_lt_of_le h4 hrR⟩

/-- The half-closed cylinder of radius `ℓ` at the later center of scale `ℓ` lies in the open
cylinder of a larger radius `R` at the later center of scale `R`, with the same base point. -/
private theorem hrnCylinderSubOpen {d : ℕ} {ℓ R : ℝ} (hℓ : 0 < ℓ) (hR : 0 < R) (hℓR : ℓ < R)
    (z : ℝ × GKEK.Phase d) :
    GKEK.kineticCylinder (d := d) ℓ hℓ
        (z.1 + (19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2,
          GKEK.Phase.mk (z.2.q + ((19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2) • z.2.p) z.2.p) ⊆
      GKEK.kineticOpenCylinder (d := d) R hR
        (z.1 + (19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * R ^ 2,
          GKEK.Phase.mk (z.2.q + ((19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * R ^ 2) • z.2.p) z.2.p) := by
  intro x hx
  simp only [GKEK.kineticCylinder, GKEK.kineticOpenCylinder, hrnMkQ, hrnMkP,
    Set.mem_ofPred_eq] at hx ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have hvec : ∀ s : ℝ, x.2.q - (z.2.q + s • z.2.p) - (x.1 - (z.1 + s)) • z.2.p =
      x.2.q - z.2.q - (x.1 - z.1) • z.2.p := fun s => by module
  rw [hvec] at h3 ⊢
  have hr2 : ℓ ^ 2 < R ^ 2 := by gcongr
  have hr3 : ℓ ^ 3 ≤ R ^ 3 := by gcongr
  refine ⟨by nlinarith, by nlinarith, lt_of_lt_of_le h3 hr3, lt_trans h4 hℓR⟩

/-- The earlier comparison cylinder lies in the ambient cylinder. -/
private theorem hrnMinusSubAmbient {d : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (z : ℝ × GKEK.Phase d) :
    GKEK.kineticCylinder (d := d) ((1 / 20 : ℝ) * ℓ / 4) (by positivity) z ⊆
      GKEK.kineticCylinder (d := d) ℓ hℓ
        (z.1 + (19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2,
          GKEK.Phase.mk (z.2.q + ((19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2) • z.2.p) z.2.p) := by
  intro x hx
  simp only [GKEK.kineticCylinder, hrnMkQ, hrnMkP, Set.mem_ofPred_eq] at hx ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have hvec : ∀ s : ℝ, x.2.q - (z.2.q + s • z.2.p) - (x.1 - (z.1 + s)) • z.2.p =
      x.2.q - z.2.q - (x.1 - z.1) • z.2.p := fun s => by module
  rw [hvec]
  have hr : (1 / 20 : ℝ) * ℓ / 4 ≤ ℓ := by linarith
  have hr3 : ((1 / 20 : ℝ) * ℓ / 4) ^ 3 ≤ ℓ ^ 3 := by gcongr
  have hr2 : ((1 / 20 : ℝ) * ℓ / 4) ^ 2 = ℓ ^ 2 / 6400 := by ring
  have hℓ2 : 0 < ℓ ^ 2 := by positivity
  refine ⟨by linarith, by linarith, lt_of_lt_of_le h3 hr3, lt_of_lt_of_le h4 hr⟩

/-- The later top box of radii `cℓ` and `cℓ³` lies in the later comparison cylinder. -/
private theorem hrnTopBox {d : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (z : ℝ × GKEK.Phase d)
    (x : GKEK.Phase d) (hp : ‖x.p - z.2.p‖ < ((1 / 20 : ℝ) / 4) ^ 3 * ℓ)
    (hq : ‖x.q - (z.2.q + ((19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2) • z.2.p)‖ <
      ((1 / 20 : ℝ) / 4) ^ 3 * ℓ ^ 3) :
    (z.1 + (19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2, x) ∈
      GKEK.kineticCylinder (d := d) ((1 / 20 : ℝ) * ℓ / 4) (by positivity)
        (z.1 + (19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2,
          GKEK.Phase.mk (z.2.q + ((19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2) • z.2.p) z.2.p) := by
  simp only [GKEK.kineticCylinder, hrnMkQ, hrnMkP, Set.mem_ofPred_eq, sub_self, zero_smul,
    sub_zero]
  have hr : 0 < (1 / 20 : ℝ) * ℓ / 4 := by positivity
  have hr2 : 0 < ((1 / 20 : ℝ) * ℓ / 4) ^ 2 := by positivity
  refine ⟨by linarith, le_rfl, ?_, ?_⟩
  · calc ‖x.q - (z.2.q + ((19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2) • z.2.p)‖
        < ((1 / 20 : ℝ) / 4) ^ 3 * ℓ ^ 3 := hq
      _ = ((1 / 20 : ℝ) * ℓ / 4) ^ 3 := by ring
  · calc ‖x.p - z.2.p‖ < ((1 / 20 : ℝ) / 4) ^ 3 * ℓ := hp
      _ ≤ (1 / 20 : ℝ) * ℓ / 4 := by nlinarith

/-! ### From the cylinder equation to the global-coefficient weak solution -/

private theorem hrnCoordContinuous {d : ℕ} :
    Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) ∧
      Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
  constructor
  · change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.fst z.2)
    fun_prop
  · change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.snd z.2)
    fun_prop

private theorem hrnOpenCylinderIsOpen {d : ℕ} (r : ℝ) (hr : 0 < r) (w : ℝ × GKEK.Phase d) :
    IsOpen (GKEK.kineticOpenCylinder (d := d) r hr w) := by
  obtain ⟨hq, hp⟩ := hrnCoordContinuous (d := d)
  have hshear : Continuous (fun z : ℝ × GKEK.Phase d => (z.1 - w.1) • w.2.p) :=
    (continuous_fst.sub continuous_const).smul continuous_const
  have hqexpr : Continuous (fun z : ℝ × GKEK.Phase d =>
      z.2.q - w.2.q - (z.1 - w.1) • w.2.p) :=
    (hq.sub continuous_const).sub hshear
  have hpexpr : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p - w.2.p) :=
    hp.sub continuous_const
  simp only [GKEK.kineticOpenCylinder, Set.ofPred_and]
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt (continuous_norm.comp hqexpr) continuous_const).inter
        (isOpen_lt (continuous_norm.comp hpexpr) continuous_const)))

private theorem hrnCylinderMeasurable {d : ℕ} (r : ℝ) (hr : 0 < r) (w : ℝ × GKEK.Phase d) :
    MeasurableSet (GKEK.kineticCylinder (d := d) r hr w) :=
  (GKEK.Internal.Regularity.ivlCylinderVolumeBounds r hr w).1

private theorem hrnOpenSubClosed {d : ℕ} (r : ℝ) (hr : 0 < r) (w : ℝ × GKEK.Phase d) :
    GKEK.kineticOpenCylinder (d := d) r hr w ⊆ GKEK.kineticCylinder (d := d) r hr w := by
  intro z hz
  simp only [GKEK.kineticOpenCylinder, GKEK.kineticCylinder, Set.mem_ofPred_eq] at hz ⊢
  exact ⟨hz.1, hz.2.1.le, hz.2.2.1, hz.2.2.2⟩

/-- The diffusion matrix `γε · id` is symmetric with ellipticity constants `γε ≤ max (γε) M`, and
the measurable extensions `B'`, `S'` by zero have the bounds of the coefficient class. -/
private theorem hrnCoefficientClass {d : ℕ} (lam M : ℝ) (hlam : 0 < lam)
    (Q : Set (ℝ × GKEK.Phase d))
    (B' : ℝ × GKEK.Phase d → GKEK.Pos d) (S' : ℝ × GKEK.Phase d → ℝ)
    (hB'm : Measurable B') (hS'm : Measurable S')
    (hB'b : ∀ᵐ z ∂volume, z ∈ Q → ‖B' z‖ ≤ M) (hB'0 : ∀ z, z ∉ Q → B' z = 0)
    (hS'b : ∀ᵐ z ∂volume, 0 ≤ S' z ∧ S' z ≤ 1) (hM : 0 ≤ M) :
    GKEK.Internal.Regularity.CoefficientClass lam (max lam M)
      (fun _ => lam • ContinuousLinearMap.id ℝ (GKEK.Pos d)) B' S' := by
  have hΛ : 0 ≤ max lam M := hM.trans (le_max_right _ _)
  have hnorm : ∀ᵐ z ∂volume, ‖B' z‖ ≤ max lam M := by
    filter_upwards [hB'b] with z hz
    by_cases hzQ : z ∈ Q
    · exact (hz hzQ).trans (le_max_right _ _)
    · rw [hB'0 z hzQ, norm_zero]
      exact hΛ
  have hstruct : ∀ᵐ z ∂volume,
      (∀ ξ η, inner ℝ ((lam • ContinuousLinearMap.id ℝ (GKEK.Pos d)) ξ) η =
        inner ℝ ξ ((lam • ContinuousLinearMap.id ℝ (GKEK.Pos d)) η)) ∧
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ ((lam • ContinuousLinearMap.id ℝ (GKEK.Pos d)) ξ) ξ ∧
        inner ℝ ((lam • ContinuousLinearMap.id ℝ (GKEK.Pos d)) ξ) ξ ≤ max lam M * ‖ξ‖ ^ 2) ∧
      ‖B' z‖ ≤ max lam M := by
    filter_upwards [hnorm] with z hz
    refine ⟨fun ξ η => ?_, fun ξ => ?_, hz⟩
    · simp [real_inner_smul_left, real_inner_smul_right]
    · have hsq : 0 ≤ ‖ξ‖ ^ 2 := sq_nonneg _
      refine ⟨by simp [real_inner_smul_left], ?_⟩
      have := mul_le_mul_of_nonneg_right (le_max_left lam M) hsq
      simpa [real_inner_smul_left] using this
  have hS'ess : GKEK.EssentiallyBoundedOn volume Set.univ S' := by
    rw [GKEK.EssentiallyBoundedOn, Measure.restrict_univ]
    refine memLp_top_of_bound hS'm.aestronglyMeasurable 1 ?_
    filter_upwards [hS'b] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg hz.1]
    exact hz.2
  exact ⟨hlam, le_max_left _ _, measurable_const, hB'm, hS'm, hstruct, hS'ess⟩

/-- Replacing the drift and source by measurable representatives, extended by zero off the
cylinder, turns the cylinder equation into a weak solution of the global-coefficient class. -/
private theorem hrnBridge {d : ℕ} (γ ε M : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hM : 0 ≤ M)
    (R : ℝ) (hR : 0 < R) (w : ℝ × GKEK.Phase d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ)
    (hBM : ∀ᵐ y ∂volume.restrict (GKEK.kineticCylinder (d := d) R hR w), ‖B y‖ ≤ M)
    (hS : ∀ z ∈ GKEK.kineticCylinder (d := d) R hR w, 0 ≤ S z ∧ S z ≤ 1)
    (hsol : GKEK.IsKineticCylinderLocalWeakSolution R hR w γ ε B S f) :
    ∃ (B' : ℝ × GKEK.Phase d → GKEK.Pos d) (S' : ℝ × GKEK.Phase d → ℝ),
      GKEK.Internal.Regularity.CoefficientClass (γ * ε) (max (γ * ε) M)
        (fun _ => (γ * ε) • ContinuousLinearMap.id ℝ (GKEK.Pos d)) B' S' ∧
      (∀ᵐ z ∂volume.restrict (GKEK.kineticOpenCylinder (d := d) R hR w),
        0 ≤ S' z ∧ S' z ≤ 1) ∧
      GKEK.IsWeakSolution (GKEK.kineticOpenCylinder (d := d) R hR w)
        (fun _ => (γ * ε) • ContinuousLinearMap.id ℝ (GKEK.Pos d)) B' S' f := by
  classical
  obtain ⟨G, ⟨hGrad, hint1, hint2, heq⟩, hfEss, hG2, hBEss, hSEss⟩ := hsol
  set Q := GKEK.kineticCylinder (d := d) R hR w with hQdef
  set U := GKEK.kineticOpenCylinder (d := d) R hR w with hUdef
  have hQm : MeasurableSet Q := hrnCylinderMeasurable R hR w
  have hUQ : U ⊆ Q := hrnOpenSubClosed R hR w
  have hBae : AEStronglyMeasurable B (volume.restrict Q) := hBEss.aestronglyMeasurable
  have hSae : AEStronglyMeasurable S (volume.restrict Q) := hSEss.aestronglyMeasurable
  set B' : ℝ × GKEK.Phase d → GKEK.Pos d := Q.indicator (hBae.mk B) with hB'def
  set S' : ℝ × GKEK.Phase d → ℝ := Q.indicator (hSae.mk S) with hS'def
  have hB'm : Measurable B' := hBae.stronglyMeasurable_mk.measurable.indicator hQm
  have hS'm : Measurable S' := hSae.stronglyMeasurable_mk.measurable.indicator hQm
  have hB'ae : B' =ᵐ[volume.restrict Q] B := by
    filter_upwards [hBae.ae_eq_mk, ae_restrict_mem hQm] with z hz hzQ
    rw [hB'def, Set.indicator_of_mem hzQ, ← hz]
  have hS'ae : S' =ᵐ[volume.restrict Q] S := by
    filter_upwards [hSae.ae_eq_mk, ae_restrict_mem hQm] with z hz hzQ
    rw [hS'def, Set.indicator_of_mem hzQ, ← hz]
  have hB'0 : ∀ z, z ∉ Q → B' z = 0 := fun z hz => Set.indicator_of_notMem hz _
  have hB'b : ∀ᵐ z ∂volume, z ∈ Q → ‖B' z‖ ≤ M := by
    refine (ae_restrict_iff' hQm).1 ?_
    filter_upwards [hBM, hB'ae] with z hz1 hz2
    rw [hz2]
    exact hz1
  have hS'b : ∀ᵐ z ∂volume, 0 ≤ S' z ∧ S' z ≤ 1 := by
    have h1 : ∀ᵐ z ∂volume, z ∈ Q → S' z = S z := (ae_restrict_iff' hQm).1 hS'ae
    filter_upwards [h1] with z hz
    by_cases hzQ : z ∈ Q
    · rw [hz hzQ]
      exact hS z hzQ
    · rw [hS'def, Set.indicator_of_notMem hzQ]
      exact ⟨le_rfl, zero_le_one⟩
  have hcoef := hrnCoefficientClass (γ * ε) M (mul_pos hγ hε) Q B' S' hB'm hS'm hB'b hB'0
    hS'b hM
  refine ⟨B', S', hcoef, ae_restrict_of_ae hS'b, ?_⟩
  have hB'U : ∀ᵐ z ∂volume.restrict U, B' z = B z :=
    ae_restrict_of_ae_restrict_of_subset hUQ hB'ae
  have hS'U : ∀ᵐ z ∂volume.restrict U, S' z = S z :=
    ae_restrict_of_ae_restrict_of_subset hUQ hS'ae
  have key : ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ U →
      -∫ z in U, f z * GKEK.kineticTransport φ z ∂volume =
        -∫ z in U, inner ℝ (((γ * ε) • ContinuousLinearMap.id ℝ (GKEK.Pos d)) (G z))
            (GKEK.gradP φ z) ∂volume
          + ∫ z in U, (inner ℝ (B' z) (G z) + S' z) * φ z ∂volume := by
    intro φ hφ hsupp
    rw [heq φ hφ hsupp]
    have h1 : ∫ z in U, (inner ℝ (B' z) (G z) + S' z) * φ z ∂volume =
        ∫ z in U, (inner ℝ (B z) (G z) + S z) * φ z ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hB'U, hS'U] with z hz1 hz2
      rw [hz1, hz2]
    have h2 : ∫ z in U, inner ℝ (((γ * ε) • ContinuousLinearMap.id ℝ (GKEK.Pos d)) (G z))
          (GKEK.gradP φ z) ∂volume = γ * ε * ∫ z in U, inner ℝ (G z) (GKEK.gradP φ z) ∂volume := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp [real_inner_smul_left]
    rw [h1, h2]
    ring
  refine ⟨⟨G, hGrad, fun φ hφ hsupp _ => (key φ hφ hsupp).le⟩,
    ⟨G, hGrad, fun φ hφ hsupp _ => (key φ hφ hsupp).ge⟩⟩

/-- A cylinder equation gives the cylinder `H` hypothesis: the solution is essentially bounded and
the weak momentum gradient is square integrable on the finite-volume cylinder. -/
private theorem hrnCylinderH {d : ℕ} (γ ε : ℝ) (r : ℝ) (hr : 0 < r) (w : ℝ × GKEK.Phase d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ)
    (hsol : GKEK.IsKineticCylinderLocalWeakSolution r hr w γ ε B S f) :
    GKEK.IsKineticCylinderH r hr w f := by
  obtain ⟨G, ⟨hGrad, -, -, -⟩, hfEss, hG2, -, -⟩ := hsol
  have hfin : volume (GKEK.kineticCylinder (d := d) r hr w) < ⊤ :=
    (GKEK.Internal.Regularity.ivlCylinderVolumeBounds r hr w).2.2
  have hQfin : IsFiniteMeasure (volume.restrict (GKEK.kineticCylinder (d := d) r hr w)) :=
    isFiniteMeasure_restrict.2 hfin.ne
  have hfTop : MemLp f ⊤ (volume.restrict (GKEK.kineticCylinder r hr w)) := hfEss
  exact ⟨G, hfTop.mono_exponent (by norm_num), hG2, hGrad⟩

/-- The regularity notes step in the proof of equation (eq:ek-inhomogeneous-harnack) (the
manuscript, equation (eq:ek-inhomogeneous-harnack); proof input the rescaled strong Harnack pair for
the stationary averaging solution). On a compact set `K` of an open set `D`, with `r₀ = 1/20`,
`τ₀ = (19/8) r₀²`, ambient cylinders of radius `ℓ` centered at the translated later center
`(t + τ₀ℓ², q + τ₀ℓ² p, p)` and comparison windows of radius `r₀ℓ/4`, every nonnegative function
continuous on `D` that solves the cylinder equations with drift bounded by `M` and source in `[0,1]`
satisfies the pointwise Harnack inequality `f x ≤ C (f y + ℓ²)` between the earlier and later
comparison cylinders and at every point of the later top-time slice of the later comparison
cylinder. The constants are independent of the source, and the later top box of radii `cℓ` and `cℓ³`
lies in the later comparison cylinder. -/
theorem harnackRegularityNotes {d : ℕ} (hd : 0 < d) (γ ε ellD : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hellD : 0 < ellD) (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D) (K : Set (ℝ × GKEK.Phase d))
    (hK : IsCompact K) (hKD : K ⊆ D) (B : ℝ × GKEK.Phase d → GKEK.Pos d) (M : ℝ) (hM : 0 ≤ M)
    (hcover : ∀ z ∈ K, ∀ ℓ (hℓ : 0 < ℓ), ℓ ≤ ellD →
      GKEK.kineticCylinder (ℓ) hℓ (z.1 + (19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2,
        GKEK.Phase.mk (z.2.q + ((19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2) • z.2.p) z.2.p) ⊆ D)
    (hBbound : ∀ z ∈ K, ∀ ℓ (hℓ : 0 < ℓ), ℓ ≤ ellD →
      ∀ᵐ y ∂(volume.restrict (GKEK.kineticCylinder (ℓ) hℓ
        (z.1 + (19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2,
          GKEK.Phase.mk (z.2.q + ((19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2) • z.2.p) z.2.p))),
        ‖B y‖ ≤ M) :
    ∃ C c ell₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ell₀ ∧ ell₀ ≤ ellD ∧ c ≤ ((1 / 20 : ℝ) / 4) ^ 3 ∧
      ∀ S : ℝ × GKEK.Phase d → ℝ, (∀ z ∈ D, 0 ≤ S z ∧ S z ≤ 1) →
      ∀ f : ℝ × GKEK.Phase d → ℝ, ContinuousOn f D → (∀ z ∈ D, 0 ≤ f z) →
      (∀ z ∈ K, ∀ ℓ, (hℓ : 0 < ℓ) → (hℓD : ℓ ≤ ellD) →
        GKEK.IsKineticCylinderLocalWeakSolution (ℓ) hℓ
          (z.1 + (19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2,
            GKEK.Phase.mk (z.2.q + ((19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2) • z.2.p) z.2.p)
          γ ε B S f) →
      ∀ z ∈ K, ∀ ℓ (hℓ : 0 < ℓ), ℓ < ell₀ →
        (∀ x ∈ GKEK.kineticCylinder ((1 / 20 : ℝ) * ℓ / 4) (by positivity) z,
          ∀ y ∈ GKEK.kineticCylinder ((1 / 20 : ℝ) * ℓ / 4) (by positivity)
            (z.1 + (19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2,
              GKEK.Phase.mk (z.2.q + ((19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2) • z.2.p) z.2.p),
          f x ≤ C * (f y + ℓ ^ 2)) ∧
        (∀ x ∈ GKEK.kineticCylinder ((1 / 20 : ℝ) * ℓ / 4) (by positivity) z,
          ∀ yTop : GKEK.Phase d,
          (z.1 + (19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2, yTop) ∈
            GKEK.kineticCylinder ((1 / 20 : ℝ) * ℓ / 4) (by positivity)
              (z.1 + (19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2,
                GKEK.Phase.mk (z.2.q + ((19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2) • z.2.p)
                  z.2.p) →
          f x ≤ C * (f (z.1 + (19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2, yTop) + ℓ ^ 2)) ∧
        (∀ x : GKEK.Phase d, ‖x.p - z.2.p‖ < c * ℓ →
          ‖x.q - (z.2.q + ((19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2) • z.2.p)‖ < c * ℓ ^ 3 →
          (z.1 + (19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2, x) ∈
            GKEK.kineticCylinder ((1 / 20 : ℝ) * ℓ / 4) (by positivity)
              (z.1 + (19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2,
                GKEK.Phase.mk (z.2.q + ((19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2) • z.2.p)
                  z.2.p)) := by
  classical
  have _hSetup : IsOpen D ∧ IsCompact K ∧ K ⊆ D := ⟨hD, hK, hKD⟩
  have hγε : 0 < γ * ε := mul_pos hγ hε
  obtain ⟨C, hC, hpair⟩ := GKEK.Internal.Regularity.averagingHarnackPair hd (γ * ε)
    (max (γ * ε) M) hγε (le_max_left _ _)
  have hR : 0 < min ellD 1 := lt_min hellD one_pos
  refine ⟨C, ((1 / 20 : ℝ) / 4) ^ 3, min ellD 1, hC, by positivity, hR, min_le_left _ _, le_rfl,
    ?_⟩
  intro S hS f hfc hf0 hsol z hz ℓ hℓ hℓlt
  have hℓ1 : ℓ ≤ 1 := hℓlt.le.trans (min_le_right _ _)
  have hℓD : ℓ ≤ ellD := hℓlt.le.trans (min_le_left _ _)
  have hRD : min ellD 1 ≤ ellD := min_le_left _ _
  set R := min ellD 1 with hRdef
  set zR : ℝ × GKEK.Phase d := (z.1 + (19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * R ^ 2,
    GKEK.Phase.mk (z.2.q + ((19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * R ^ 2) • z.2.p) z.2.p) with hzR
  have hQRD : GKEK.kineticCylinder (d := d) R hR zR ⊆ D := hcover z hz R hR hRD
  obtain ⟨B', S', hcoef, hS'01, hweak⟩ := hrnBridge γ ε M hγ hε hM R hR zR B S f
    (hBbound z hz R hR hRD) (fun y hy => hS y (hQRD hy)) (hsol z hz R hR hRD)
  have hH := hrnCylinderH γ ε ℓ hℓ _ B S f (hsol z hz ℓ hℓ hℓD)
  set zp : ℝ × GKEK.Phase d := (z.1 + (19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2,
    GKEK.Phase.mk (z.2.q + ((19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2) • z.2.p) z.2.p) with hzp
  have hQU : GKEK.kineticCylinder (d := d) ℓ hℓ zp ⊆ GKEK.kineticOpenCylinder (d := d) R hR zR :=
    hrnCylinderSubOpen hℓ hR hℓlt z
  have hUD : GKEK.kineticOpenCylinder (d := d) R hR zR ⊆ D :=
    (hrnOpenSubClosed R hR zR).trans hQRD
  have hUopen : IsOpen (GKEK.kineticOpenCylinder (d := d) R hR zR) :=
    hrnOpenCylinderIsOpen R hR zR
  have hf0U : ∀ᵐ x ∂volume.restrict (GKEK.kineticOpenCylinder (d := d) R hR zR), 0 ≤ f x :=
    ae_restrict_of_forall_mem hUopen.measurableSet fun x hx => hf0 x (hUD hx)
  have hzeta : ((z.1, GKEK.Phase.mk z.2.q z.2.p) : ℝ × GKEK.Phase d) = z :=
    Prod.ext rfl (hrnMkEta z.2)
  have hQℓD : GKEK.kineticCylinder (d := d) ℓ hℓ zp ⊆ D := hcover z hz ℓ hℓ hℓD
  have hpair' := hpair ℓ hℓ hℓ1 z.1 z.2.q z.2.p (GKEK.kineticOpenCylinder (d := d) R hR zR)
  dsimp only at hpair'
  have hminus : GKEK.kineticCylinder (d := d) ((1 / 20 : ℝ) * ℓ / 4) (by positivity)
      ((z.1, GKEK.Phase.mk z.2.q z.2.p) : ℝ × GKEK.Phase d) ⊆
        GKEK.kineticCylinder (d := d) ℓ hℓ zp := by
    rw [hzeta]
    exact hrnMinusSubAmbient hℓ z
  have hplus : GKEK.kineticCylinder (d := d) ((1 / 20 : ℝ) * ℓ / 4) (by positivity) zp ⊆
      GKEK.kineticCylinder (d := d) ℓ hℓ zp :=
    hrnCylinderMono (by positivity) hℓ (by linarith) zp
  obtain ⟨-, hpt, -⟩ := hpair' hQU hminus hplus
    (fun _ => (γ * ε) • ContinuousLinearMap.id ℝ (GKEK.Pos d)) B' S' f hcoef hweak hH hS'01 hf0U f
    (hfc.mono hQℓD) (Filter.Eventually.of_forall fun _ => rfl)
  rw [hzeta] at hpt
  refine ⟨hpt, fun x hx yTop hy => hpt x hx _ hy, fun x hp hq => hrnTopBox hℓ z x hp hq⟩

end GKEK.Internal.Assembly

end
