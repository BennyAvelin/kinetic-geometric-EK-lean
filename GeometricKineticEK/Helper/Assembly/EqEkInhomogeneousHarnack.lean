/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrSecInterfaceAveragingHarnackPair
public import GeometricKineticEK.Helper.Regularity.KrSecInterfaceAveragingHolder

/-! # Inhomogeneous Harnack estimate for the stationary extension

Equation (eq:ek-inhomogeneous-harnack), proved from the strict-pair Hölder estimate used for
averaging and the rescaled strong Harnack pair for the stationary averaging solution (the
application of the kinetic regularity estimates to the manuscript).

A nonnegative weak solution `f` of the cylinder equations has one continuous representative
`fCont` on the union `D₀` of the earlier-scale cylinders, built by gluing the local Hölder
representatives; the pair estimate then gives `sup_{Q_ℓ⁻} fCont ≤ C (inf_{Q_ℓ⁺} fCont + ℓ²)` and
places the later top box of radii `cℓ`, `cℓ³` inside the later comparison cylinder.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Assembly

/-! ### Gluing continuous representatives -/

/-- Local continuous representatives on open sets glue to one continuous representative on the
union: on overlaps they agree everywhere (open sets have positive measure), and the
almost-everywhere statement passes through a countable subcover. -/
private theorem ihnGlue {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure]
    {ι : Type*} (W : ι → Set X)
    (hW : ∀ i, IsOpen (W i)) (g : ι → X → ℝ) (hg : ∀ i, ContinuousOn (g i) (W i))
    (f : X → ℝ) (hae : ∀ i, ∀ᵐ w ∂μ.restrict (W i), g i w = f w) :
    ∃ F : X → ℝ, ContinuousOn F (⋃ i, W i) ∧ ∀ᵐ w ∂μ.restrict (⋃ i, W i), F w = f w := by
  classical
  let F : X → ℝ := fun w => if h : ∃ i, w ∈ W i then g h.choose w else 0
  have hF : ∀ i, ∀ w ∈ W i, F w = g i w := by
    intro i w hw
    have h : ∃ i, w ∈ W i := ⟨i, hw⟩
    have hFw : F w = g h.choose w := by simp [F, h]
    rw [hFw]
    have hj := h.choose_spec
    have hov : ∀ᵐ x ∂μ.restrict (W h.choose ∩ W i), g h.choose x = g i x := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left (hae h.choose),
        ae_restrict_of_ae_restrict_of_subset inter_subset_right (hae i)] with x h1 h2
      rw [h1, h2]
    exact Measure.eqOn_open_of_ae_eq hov ((hW _).inter (hW i))
      ((hg _).mono inter_subset_left) ((hg i).mono inter_subset_right) ⟨hj, hw⟩
  refine ⟨F, ?_, ?_⟩
  · intro w hw
    obtain ⟨i, hi⟩ := mem_iUnion.1 hw
    have hnhds : F =ᶠ[𝓝 w] g i :=
      Filter.eventuallyEq_of_mem ((hW i).mem_nhds hi) (fun x hx => hF i x hx)
    exact ((hg i).continuousAt ((hW i).mem_nhds hi)).congr hnhds.symm |>.continuousWithinAt
  · obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable W hW
    rw [← hTU, ae_restrict_biUnion_iff _ hT]
    intro i _
    filter_upwards [hae i, ae_restrict_mem (hW i).measurableSet] with x h1 h2
    rw [hF i x h2, h1]

/-! ### Geometry of the translated cylinders and the cylinder bridge -/

private theorem ihnMkQ {d : ℕ} (a b : GKEK.Pos d) : (GKEK.Phase.mk a b).q = a := rfl

private theorem ihnMkP {d : ℕ} (a b : GKEK.Pos d) : (GKEK.Phase.mk a b).p = b := rfl

private theorem ihnMkEta {d : ℕ} (x : GKEK.Phase d) : GKEK.Phase.mk x.q x.p = x := by
  apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
  apply Prod.ext <;> simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.equiv_apply]

/-- A smaller cylinder with the same center lies in a larger one. -/
private theorem ihnCylinderMono {d : ℕ} {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R)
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
private theorem ihnCylinderSubOpen {d : ℕ} {ℓ R : ℝ} (hℓ : 0 < ℓ) (hR : 0 < R) (hℓR : ℓ < R)
    (z : ℝ × GKEK.Phase d) :
    GKEK.kineticCylinder (d := d) ℓ hℓ
        (z.1 + (19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2,
          GKEK.Phase.mk (z.2.q + ((19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2) • z.2.p) z.2.p) ⊆
      GKEK.kineticOpenCylinder (d := d) R hR
        (z.1 + (19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * R ^ 2,
          GKEK.Phase.mk (z.2.q + ((19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * R ^ 2) • z.2.p) z.2.p) := by
  intro x hx
  simp only [GKEK.kineticCylinder, GKEK.kineticOpenCylinder, ihnMkQ, ihnMkP,
    Set.mem_ofPred_eq] at hx ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have hvec : ∀ s : ℝ, x.2.q - (z.2.q + s • z.2.p) - (x.1 - (z.1 + s)) • z.2.p =
      x.2.q - z.2.q - (x.1 - z.1) • z.2.p := fun s => by module
  rw [hvec] at h3 ⊢
  have hr2 : ℓ ^ 2 < R ^ 2 := by gcongr
  have hr3 : ℓ ^ 3 ≤ R ^ 3 := by gcongr
  refine ⟨by nlinarith, by nlinarith, lt_of_lt_of_le h3 hr3, lt_trans h4 hℓR⟩

/-- A half-closed cylinder of radius `ℓ` at its later center lies in the open cylinder of the
intermediate radius `(ℓ + R) / 2` at the later center of the larger scale `R`, same base point. -/
private theorem ihnCylinderSubIntermediate {d : ℕ} {ℓ R : ℝ} (hℓ : 0 < ℓ) (hℓR : ℓ < R)
    (hr : 0 < (ℓ + R) / 2) (z : ℝ × GKEK.Phase d) :
    GKEK.kineticCylinder (d := d) ℓ hℓ
        (z.1 + (19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2,
          GKEK.Phase.mk (z.2.q + ((19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2) • z.2.p) z.2.p) ⊆
      GKEK.kineticOpenCylinder (d := d) ((ℓ + R) / 2) hr
        (z.1 + (19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * R ^ 2,
          GKEK.Phase.mk (z.2.q + ((19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * R ^ 2) • z.2.p) z.2.p) := by
  intro x hx
  simp only [GKEK.kineticCylinder, GKEK.kineticOpenCylinder, ihnMkQ, ihnMkP,
    Set.mem_ofPred_eq] at hx ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have hvec : ∀ s : ℝ, x.2.q - (z.2.q + s • z.2.p) - (x.1 - (z.1 + s)) • z.2.p =
      x.2.q - z.2.q - (x.1 - z.1) • z.2.p := fun s => by module
  rw [hvec] at h3 ⊢
  have hR : 0 < R := by linarith
  have hr3 : ℓ ^ 3 ≤ ((ℓ + R) / 2) ^ 3 := by gcongr; linarith
  have hfac : 0 ≤ (R - ℓ) * ((1 / 4 - (19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2) * R +
      (3 / 4 - (19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2) * ℓ) :=
    mul_nonneg (by linarith) (by positivity)
  have hτ : (19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2 < (19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * R ^ 2 := by
    have : ℓ ^ 2 < R ^ 2 := by gcongr
    nlinarith
  refine ⟨by nlinarith, by linarith, lt_of_lt_of_le h3 hr3, by linarith⟩

/-- The earlier comparison cylinder lies in the ambient cylinder. -/
private theorem ihnMinusSubAmbient {d : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (z : ℝ × GKEK.Phase d) :
    GKEK.kineticCylinder (d := d) ((1 / 20 : ℝ) * ℓ / 4) (by positivity) z ⊆
      GKEK.kineticCylinder (d := d) ℓ hℓ
        (z.1 + (19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2,
          GKEK.Phase.mk (z.2.q + ((19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2) • z.2.p) z.2.p) := by
  intro x hx
  simp only [GKEK.kineticCylinder, ihnMkQ, ihnMkP, Set.mem_ofPred_eq] at hx ⊢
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
private theorem ihnTopBox {d : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (z : ℝ × GKEK.Phase d)
    (x : GKEK.Phase d) (hp : ‖x.p - z.2.p‖ < ((1 / 20 : ℝ) / 4) ^ 3 * ℓ)
    (hq : ‖x.q - (z.2.q + ((19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2) • z.2.p)‖ <
      ((1 / 20 : ℝ) / 4) ^ 3 * ℓ ^ 3) :
    (z.1 + (19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2, x) ∈
      GKEK.kineticCylinder (d := d) ((1 / 20 : ℝ) * ℓ / 4) (by positivity)
        (z.1 + (19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2,
          GKEK.Phase.mk (z.2.q + ((19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2) • z.2.p) z.2.p) := by
  simp only [GKEK.kineticCylinder, ihnMkQ, ihnMkP, Set.mem_ofPred_eq, sub_self, zero_smul,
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

private theorem ihnCoordContinuous {d : ℕ} :
    Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) ∧
      Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
  constructor
  · change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.fst z.2)
    fun_prop
  · change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.snd z.2)
    fun_prop

private theorem ihnOpenCylinderIsOpen {d : ℕ} (r : ℝ) (hr : 0 < r) (w : ℝ × GKEK.Phase d) :
    IsOpen (GKEK.kineticOpenCylinder (d := d) r hr w) := by
  obtain ⟨hq, hp⟩ := ihnCoordContinuous (d := d)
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

private theorem ihnCylinderMeasurable {d : ℕ} (r : ℝ) (hr : 0 < r) (w : ℝ × GKEK.Phase d) :
    MeasurableSet (GKEK.kineticCylinder (d := d) r hr w) :=
  (GKEK.Internal.Regularity.ivlCylinderVolumeBounds r hr w).1

private theorem ihnOpenSubClosed {d : ℕ} (r : ℝ) (hr : 0 < r) (w : ℝ × GKEK.Phase d) :
    GKEK.kineticOpenCylinder (d := d) r hr w ⊆ GKEK.kineticCylinder (d := d) r hr w := by
  intro z hz
  simp only [GKEK.kineticOpenCylinder, GKEK.kineticCylinder, Set.mem_ofPred_eq] at hz ⊢
  exact ⟨hz.1, hz.2.1.le, hz.2.2.1, hz.2.2.2⟩

/-- The diffusion matrix `γε · id` is symmetric with ellipticity constants `γε ≤ max (γε) M`, and
the measurable extensions `B'`, `S'` by zero have the bounds of the coefficient class. -/
private theorem ihnCoefficientClass {d : ℕ} (lam M : ℝ) (hlam : 0 < lam)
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
private theorem ihnBridge {d : ℕ} (γ ε M : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hM : 0 ≤ M)
    (R : ℝ) (hR : 0 < R) (w : ℝ × GKEK.Phase d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ)
    (hBM : ∀ᵐ y ∂volume.restrict (GKEK.kineticCylinder (d := d) R hR w), ‖B y‖ ≤ M)
    (hS : ∀ z ∈ GKEK.kineticCylinder (d := d) R hR w, 0 ≤ S z ∧ S z ≤ 1)
    (hsol : GKEK.IsKineticCylinderLocalWeakSolution R hR w γ ε B S f) :
    ∃ (B' : ℝ × GKEK.Phase d → GKEK.Pos d) (S' : ℝ × GKEK.Phase d → ℝ),
      GKEK.Internal.Regularity.CoefficientClass (γ * ε) (max (γ * ε) M)
        (fun _ => (γ * ε) • ContinuousLinearMap.id ℝ (GKEK.Pos d)) B' S' ∧
      (∀ᵐ z ∂volume, 0 ≤ S' z ∧ S' z ≤ 1) ∧
      GKEK.IsWeakSolution (GKEK.kineticOpenCylinder (d := d) R hR w)
        (fun _ => (γ * ε) • ContinuousLinearMap.id ℝ (GKEK.Pos d)) B' S' f := by
  classical
  obtain ⟨G, ⟨hGrad, hint1, hint2, heq⟩, hfEss, hG2, hBEss, hSEss⟩ := hsol
  set Q := GKEK.kineticCylinder (d := d) R hR w with hQdef
  set U := GKEK.kineticOpenCylinder (d := d) R hR w with hUdef
  have hQm : MeasurableSet Q := ihnCylinderMeasurable R hR w
  have hUQ : U ⊆ Q := ihnOpenSubClosed R hR w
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
  have hcoef := ihnCoefficientClass (γ * ε) M (mul_pos hγ hε) Q B' S' hB'm hS'm hB'b hB'0
    hS'b hM
  refine ⟨B', S', hcoef, hS'b, ?_⟩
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
private theorem ihnCylinderH {d : ℕ} (γ ε : ℝ) (r : ℝ) (hr : 0 < r) (w : ℝ × GKEK.Phase d)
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

/-- The coefficient class is monotone in the upper bound. -/
private theorem ihnCoefficientClassMono {d : ℕ} {lam Λ Λ' : ℝ}
    {A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d} {B : ℝ × GKEK.Phase d → GKEK.Pos d}
    {S : ℝ × GKEK.Phase d → ℝ} (h : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (hΛ : Λ ≤ Λ') : GKEK.Internal.Regularity.CoefficientClass lam Λ' A B S := by
  obtain ⟨h0, h1, hAm, hBm, hSm, hst, hSess⟩ := h
  refine ⟨h0, h1.trans hΛ, hAm, hBm, hSm, ?_, hSess⟩
  filter_upwards [hst] with z hz
  obtain ⟨hsym, hell, hB⟩ := hz
  refine ⟨hsym, fun ξ => ⟨(hell ξ).1, (hell ξ).2.trans ?_⟩, hB.trans hΛ⟩
  exact mul_le_mul_of_nonneg_right hΛ (sq_nonneg _)

/-! ### The continuous representative -/

/-- The later center of scale `ℓ` over the base point `z`: time `t + τ₀ ℓ²`, position
`q + τ₀ ℓ² p`, momentum `p`, with `τ₀ = (19/8)(1/20)²`. -/
private noncomputable def ihnCenter {d : ℕ} (z : ℝ × GKEK.Phase d) (ℓ : ℝ) : ℝ × GKEK.Phase d :=
  (z.1 + (19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2,
    GKEK.Phase.mk (z.2.q + ((19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2) • z.2.p) z.2.p)

/-- Index set of the open covering cylinders: a base point of `K` and an inner radius `r < R`. -/
private abbrev IhnIdx (d : ℕ) (K : Set (ℝ × GKEK.Phase d)) (R : ℝ) : Type :=
  {p : (ℝ × GKEK.Phase d) × ℝ // p.1 ∈ K ∧ 0 < p.2 ∧ p.2 < R}

/-- The open cylinder of inner radius `r` at the scale-`R` center over the base point. -/
private noncomputable def ihnW {d : ℕ} (K : Set (ℝ × GKEK.Phase d)) (R : ℝ) (i : IhnIdx d K R) :
    Set (ℝ × GKEK.Phase d) :=
  GKEK.kineticOpenCylinder (d := d) i.1.2 i.2.2.1 (ihnCenter i.1.1 R)

private theorem ihnW_isOpen {d : ℕ} (K : Set (ℝ × GKEK.Phase d)) (R : ℝ) (i : IhnIdx d K R) :
    IsOpen (ihnW K R i) :=
  ihnOpenCylinderIsOpen _ _ _

/-- Each `ihnW` cylinder carries a continuous representative of `f`, by the Hölder estimate in the
strictly larger cylinder of radius `R`. -/
private theorem ihnLocalRepresentative {d : ℕ} (hd : 0 < d) (γ ε M : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hM : 0 ≤ M) (R : ℝ) (hR : 0 < R) (K : Set (ℝ × GKEK.Phase d))
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ)
    (hBM : ∀ z ∈ K, ∀ᵐ y ∂volume.restrict
      (GKEK.kineticCylinder (d := d) R hR (ihnCenter z R)), ‖B y‖ ≤ M)
    (hS : ∀ z ∈ K, ∀ y ∈ GKEK.kineticCylinder (d := d) R hR (ihnCenter z R),
      0 ≤ S y ∧ S y ≤ 1)
    (hsol : ∀ z ∈ K, GKEK.IsKineticCylinderLocalWeakSolution R hR (ihnCenter z R) γ ε B S f)
    (i : IhnIdx d K R) :
    ∃ g : ℝ × GKEK.Phase d → ℝ, ContinuousOn g (ihnW K R i) ∧
      ∀ᵐ w ∂volume.restrict (ihnW K R i), g w = f w := by
  obtain ⟨⟨z, r⟩, hzK, hr, hrR⟩ := i
  obtain ⟨B', S', hcoef, hS'b, hweak⟩ := ihnBridge γ ε M hγ hε hM R hR (ihnCenter z R) B S f
    (hBM z hzK) (hS z hzK) (hsol z hzK)
  have hH := ihnCylinderH γ ε R hR (ihnCenter z R) B S f (hsol z hzK)
  obtain ⟨α, C, -, -, hHold⟩ := GKEK.Internal.Regularity.averagingHolder hd (γ * ε)
    (max (max (γ * ε) M) 1) r R hr hrR
  have hSΛ : ∀ᵐ y ∂volume.restrict (GKEK.kineticCylinder (d := d) R hR (ihnCenter z R)),
      |S' y| ≤ max (max (γ * ε) M) 1 := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hS'b] with y hy
    rw [abs_of_nonneg hy.1]
    exact hy.2.trans (le_max_right _ _)
  obtain ⟨g, hgc, hgae, -⟩ := hHold (ihnCenter z R) _ B' S' f
    (ihnCoefficientClassMono hcoef (le_max_left _ _)) hweak hH hSΛ
  have hsub : ihnW K R ⟨(z, r), hzK, hr, hrR⟩ ⊆
      GKEK.kineticCylinder (d := d) r hr (ihnCenter z R) :=
    ihnOpenSubClosed r hr _
  exact ⟨g, hgc.mono hsub, ae_restrict_of_ae_restrict_of_subset hsub hgae⟩

/-- One continuous representative of `f` on the union of the open covering cylinders. -/
private theorem ihnRepresentative {d : ℕ} (hd : 0 < d) (γ ε M : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hM : 0 ≤ M) (R : ℝ) (hR : 0 < R) (K : Set (ℝ × GKEK.Phase d))
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ)
    (hBM : ∀ z ∈ K, ∀ᵐ y ∂volume.restrict
      (GKEK.kineticCylinder (d := d) R hR (ihnCenter z R)), ‖B y‖ ≤ M)
    (hS : ∀ z ∈ K, ∀ y ∈ GKEK.kineticCylinder (d := d) R hR (ihnCenter z R),
      0 ≤ S y ∧ S y ≤ 1)
    (hsol : ∀ z ∈ K, GKEK.IsKineticCylinderLocalWeakSolution R hR (ihnCenter z R) γ ε B S f) :
    ∃ F : ℝ × GKEK.Phase d → ℝ, ContinuousOn F (⋃ i, ihnW K R i) ∧
      ∀ᵐ w ∂volume.restrict (⋃ i, ihnW K R i), F w = f w := by
  choose g hgc hgae using ihnLocalRepresentative hd γ ε M hγ hε hM R hR K B S f hBM hS hsol
  exact ihnGlue (ihnW K R) (ihnW_isOpen K R) g hgc f hgae

/-- Equation (eq:ek-inhomogeneous-harnack) (proof inputs the strict-pair Hölder estimate used for
averaging and the rescaled strong Harnack pair for the stationary averaging solution). On a compact
set `K` of an open set `D`, with `r₀ = 1/20`, `τ₀ = (19/8) r₀²`, ambient cylinders of radius `ℓ`
centered at the translated later center `(t + τ₀ℓ², q + τ₀ℓ² p, p)`, and comparison windows of
radius `r₀ℓ/4`, every almost-everywhere nonnegative solution `f` of the cylinder equations with
drift bounded by `M` and source in `[0,1]` has one continuous representative `fCont` on the union
`D₀` of the cylinders of scale `< ell₀`. This representative satisfies the pointwise Harnack
inequality `fCont x ≤ C (fCont y + ℓ²)` between the earlier and later comparison cylinders, and the
later top box of radii `cℓ` and `cℓ³` lies in the later comparison cylinder. The constants are
independent of the source and of `f`. -/
theorem inhomogeneousHarnack {d : ℕ} (hd : 0 < d) (γ ε ellD : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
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
      ∀ f : ℝ × GKEK.Phase d → ℝ,
      (∀ z ∈ K, ∀ ℓ, (hℓ : 0 < ℓ) → (hℓD : ℓ ≤ ellD) →
        GKEK.IsKineticCylinderLocalWeakSolution (ℓ) hℓ
          (z.1 + (19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2,
            GKEK.Phase.mk (z.2.q + ((19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2) • z.2.p) z.2.p)
          γ ε B S f) →
      (∀ᵐ z ∂(volume.restrict D), 0 ≤ f z) →
      ∃ fCont : ℝ × GKEK.Phase d → ℝ,
        let D₀ : Set (ℝ × GKEK.Phase d) := ⋃ z ∈ K, ⋃ ℓ : {ℓ : ℝ // 0 < ℓ ∧ ℓ < ell₀},
          GKEK.kineticCylinder ℓ.1 ℓ.2.1
            (z.1 + (19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ.1 ^ 2,
              GKEK.Phase.mk (z.2.q + ((19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ.1 ^ 2) • z.2.p) z.2.p)
        ContinuousOn fCont D₀ ∧ (∀ᵐ z ∂(volume.restrict D₀), fCont z = f z) ∧
        ∀ z ∈ K, ∀ ℓ, (hℓ : 0 < ℓ) → ℓ < ell₀ →
          (∀ x ∈ GKEK.kineticCylinder ((1 / 20 : ℝ) * ℓ / 4) (by positivity) z,
            ∀ y ∈ GKEK.kineticCylinder ((1 / 20 : ℝ) * ℓ / 4) (by positivity)
              (z.1 + (19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2,
                GKEK.Phase.mk (z.2.q + ((19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2) • z.2.p) z.2.p),
            fCont x ≤ C * (fCont y + ℓ ^ 2)) ∧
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
  intro S hS f hsol hf0
  have hRD : min ellD 1 ≤ ellD := min_le_left _ _
  set R := min ellD 1 with hRdef
  obtain ⟨F, hFc, hFae⟩ := ihnRepresentative hd γ ε M hγ hε hM R hR K B S f
    (fun z hz => hBbound z hz R hR hRD) (fun z hz y hy => hS y (hcover z hz R hR hRD hy))
    (fun z hz => hsol z hz R hR hRD)
  refine ⟨F, ?_⟩
  intro D₀
  have hD₀V : D₀ ⊆ ⋃ i, ihnW K R i := by
    intro x hx
    simp only [D₀, mem_iUnion] at hx
    obtain ⟨z, hz, ⟨ℓ, hℓ0, hℓR⟩, hxℓ⟩ := hx
    have hr : 0 < (ℓ + R) / 2 := by linarith
    exact mem_iUnion.2 ⟨⟨(z, (ℓ + R) / 2), hz, hr, by linarith⟩,
      ihnCylinderSubIntermediate hℓ0 hℓR hr z hxℓ⟩
  refine ⟨hFc.mono hD₀V, ae_restrict_of_ae_restrict_of_subset hD₀V hFae, ?_⟩
  intro z hz ℓ hℓ hℓlt
  have hℓ1 : ℓ ≤ 1 := hℓlt.le.trans (min_le_right _ _)
  have hℓD : ℓ ≤ ellD := hℓlt.le.trans hRD
  set zR : ℝ × GKEK.Phase d := ihnCenter z R with hzR
  have hQRD : GKEK.kineticCylinder (d := d) R hR zR ⊆ D := hcover z hz R hR hRD
  obtain ⟨B', S', hcoef, hS'01, hweak⟩ := ihnBridge γ ε M hγ hε hM R hR zR B S f
    (hBbound z hz R hR hRD) (fun y hy => hS y (hQRD hy)) (hsol z hz R hR hRD)
  have hH := ihnCylinderH γ ε ℓ hℓ _ B S f (hsol z hz ℓ hℓ hℓD)
  set zp : ℝ × GKEK.Phase d := ihnCenter z ℓ with hzp
  have hQU : GKEK.kineticCylinder (d := d) ℓ hℓ zp ⊆ GKEK.kineticOpenCylinder (d := d) R hR zR :=
    ihnCylinderSubOpen hℓ hR hℓlt z
  have hUD : GKEK.kineticOpenCylinder (d := d) R hR zR ⊆ D :=
    (ihnOpenSubClosed R hR zR).trans hQRD
  have hf0U : ∀ᵐ x ∂volume.restrict (GKEK.kineticOpenCylinder (d := d) R hR zR), 0 ≤ f x :=
    ae_restrict_of_ae_restrict_of_subset hUD hf0
  have hzeta : ((z.1, GKEK.Phase.mk z.2.q z.2.p) : ℝ × GKEK.Phase d) = z :=
    Prod.ext rfl (ihnMkEta z.2)
  have hQD0 : GKEK.kineticCylinder (d := d) ℓ hℓ zp ⊆ D₀ := fun x hx =>
    mem_iUnion₂.2 ⟨z, hz, mem_iUnion.2 ⟨⟨ℓ, hℓ, hℓlt⟩, hx⟩⟩
  have hpair' := hpair ℓ hℓ hℓ1 z.1 z.2.q z.2.p (GKEK.kineticOpenCylinder (d := d) R hR zR)
  dsimp only at hpair'
  have hminus : GKEK.kineticCylinder (d := d) ((1 / 20 : ℝ) * ℓ / 4) (by positivity)
      ((z.1, GKEK.Phase.mk z.2.q z.2.p) : ℝ × GKEK.Phase d) ⊆
        GKEK.kineticCylinder (d := d) ℓ hℓ zp := by
    rw [hzeta]
    exact ihnMinusSubAmbient hℓ z
  have hplus : GKEK.kineticCylinder (d := d) ((1 / 20 : ℝ) * ℓ / 4) (by positivity) zp ⊆
      GKEK.kineticCylinder (d := d) ℓ hℓ zp :=
    ihnCylinderMono (by positivity) hℓ (by linarith) zp
  obtain ⟨-, hpt, -⟩ := hpair' hQU hminus hplus
    (fun _ => (γ * ε) • ContinuousLinearMap.id ℝ (GKEK.Pos d)) B' S' f hcoef hweak hH
    (ae_restrict_of_ae hS'01) hf0U F (hFc.mono (hQD0.trans hD₀V))
    (ae_restrict_of_ae_restrict_of_subset (hQD0.trans hD₀V) hFae)
  rw [hzeta] at hpt
  exact ⟨hpt, fun x hp hq => ihnTopBox hℓ z x hp hq⟩

end GKEK.Internal.Assembly

end
