/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrThmBBoundedness
public import GeometricKineticEK.Helper.Regularity.KrSecSettingPullback
public import GeometricKineticEK.Helper.Regularity.KrLemOsc
public import GeometricKineticEK.Helper.Regularity.KrThmBInitialCylinderInclusions

/-! # Intrinsic oscillation iteration -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace GKEK.Internal.Regularity

private def intrinsicUpperBounds {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) : Set ℝ :=
  {b | ∀ᵐ x ∂μ, f x ≤ b}

private def intrinsicLowerBounds {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) : Set ℝ :=
  {a | ∀ᵐ x ∂μ, a ≤ f x}

private noncomputable def intrinsicCylinderOscillation {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) : ℝ :=
  sInf (intrinsicUpperBounds (volume.restrict
    (GKEK.kineticCylinder (d := d) r hr z₀)) f) -
    sSup (intrinsicLowerBounds (volume.restrict
    (GKEK.kineticCylinder (d := d) r hr z₀)) f)

private theorem intrinsicCylinderSubsetRadius {d : ℕ} {r R : ℝ}
    (hr : 0 < r) (hR : r ≤ R) (z₀ : ℝ × GKEK.Phase d) :
    GKEK.kineticCylinder r hr z₀ ⊆
      GKEK.kineticCylinder R (lt_of_lt_of_le hr hR) z₀ := by
  intro z hz
  have hz' : z₀.1 - r ^ 2 < z.1 ∧ z.1 ≤ z₀.1 ∧
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < r ^ 3 ∧
      ‖z.2.p - z₀.2.p‖ < r := by
    simpa [GKEK.kineticCylinder] using hz
  rcases hz' with ⟨ht, htop, hq, hp⟩
  have hr2 : r ^ 2 ≤ R ^ 2 := by gcongr
  have hr3 : r ^ 3 ≤ R ^ 3 := by gcongr
  have hgoal : z₀.1 - R ^ 2 < z.1 ∧ z.1 ≤ z₀.1 ∧
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < R ^ 3 ∧
      ‖z.2.p - z₀.2.p‖ < R :=
    ⟨by nlinarith, htop, lt_of_lt_of_le hq hr3, lt_of_lt_of_le hp hR⟩
  simpa [GKEK.kineticCylinder] using hgoal

private theorem intrinsicOpenCylinderSubsetRadius {d : ℕ} {r R : ℝ}
    (hr : 0 < r) (hR : r ≤ R) (z₀ : ℝ × GKEK.Phase d) :
    GKEK.kineticOpenCylinder r hr z₀ ⊆
      GKEK.kineticOpenCylinder R (lt_of_lt_of_le hr hR) z₀ := by
  intro z hz
  have hz' : z₀.1 - r ^ 2 < z.1 ∧ z.1 < z₀.1 ∧
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < r ^ 3 ∧
      ‖z.2.p - z₀.2.p‖ < r := by
    simpa [GKEK.kineticOpenCylinder] using hz
  rcases hz' with ⟨ht, htop, hq, hp⟩
  have hr2 : r ^ 2 ≤ R ^ 2 := by gcongr
  have hr3 : r ^ 3 ≤ R ^ 3 := by gcongr
  have hgoal : z₀.1 - R ^ 2 < z.1 ∧ z.1 < z₀.1 ∧
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < R ^ 3 ∧
      ‖z.2.p - z₀.2.p‖ < R :=
    ⟨by nlinarith, htop, lt_of_lt_of_le hq hr3, lt_of_lt_of_le hp hR⟩
  simpa [GKEK.kineticOpenCylinder] using hgoal

private theorem intrinsicOpenCylinderIsOpen {d : ℕ} {r : ℝ}
    (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    IsOpen (GKEK.kineticOpenCylinder r hr z₀) := by
  have hbottom : IsOpen {z : ℝ × GKEK.Phase d | z₀.1 - r ^ 2 < z.1} :=
    isOpen_lt continuous_const continuous_fst
  have htop : IsOpen {z : ℝ × GKEK.Phase d | z.1 < z₀.1} :=
    isOpen_lt continuous_fst continuous_const
  have hqcoord : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Continuous (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      WithLp.fst z.2)
    exact (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hpcoord : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      WithLp.snd z.2)
    exact (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hqcont : Continuous (fun z : ℝ × GKEK.Phase d =>
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖) := by
    exact continuous_norm.comp
      (hqcoord.sub continuous_const |>.sub ((continuous_fst.sub continuous_const).smul
        continuous_const))
  have hq : IsOpen {z : ℝ × GKEK.Phase d |
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < r ^ 3} :=
    isOpen_lt hqcont continuous_const
  have hpcont : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.p - z₀.2.p‖) := by
    exact continuous_norm.comp (hpcoord.sub continuous_const)
  have hp : IsOpen {z : ℝ × GKEK.Phase d | ‖z.2.p - z₀.2.p‖ < r} :=
    isOpen_lt hpcont continuous_const
  convert hbottom.inter (htop.inter (hq.inter hp)) using 1
  ext z
  simp [GKEK.kineticOpenCylinder]

private theorem intrinsicOpenSubsetClosed {d : ℕ} {r : ℝ}
    (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    GKEK.kineticOpenCylinder r hr z₀ ⊆ GKEK.kineticCylinder r hr z₀ := by
  intro z hz
  have hz' : z₀.1 - r ^ 2 < z.1 ∧ z.1 < z₀.1 ∧
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < r ^ 3 ∧
      ‖z.2.p - z₀.2.p‖ < r := by
    simpa [GKEK.kineticOpenCylinder] using hz
  rcases hz' with ⟨ht, htop, hq, hp⟩
  have hgoal : z₀.1 - r ^ 2 < z.1 ∧ z.1 ≤ z₀.1 ∧
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < r ^ 3 ∧
      ‖z.2.p - z₀.2.p‖ < r := ⟨ht, htop.le, hq, hp⟩
  simpa [GKEK.kineticCylinder] using hgoal

private theorem intrinsicKineticCylinderVolumePos {d : ℕ} {r : ℝ}
    (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    0 < volume (GKEK.kineticCylinder (d := d) r hr z₀) := by
  let tmid := z₀.1 - r ^ 2 / 2
  let zmid := (tmid, GKEK.Phase.mk
    (z₀.2.q + (tmid - z₀.1) • z₀.2.p) z₀.2.p)
  have hmid : zmid ∈ GKEK.kineticOpenCylinder r hr z₀ := by
    simp only [zmid, tmid, GKEK.kineticOpenCylinder, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_fst, WithLp.ofLp_snd,
      WithLp.toLp_fst, WithLp.toLp_snd,
      Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith [sq_pos_of_pos hr]
    · nlinarith [sq_pos_of_pos hr]
    · have hcancel :
          WithLp.fst z₀.2 + (z₀.1 - r ^ 2 / 2 - z₀.1) • WithLp.snd z₀.2 -
            WithLp.fst z₀.2 -
              (z₀.1 - r ^ 2 / 2 - z₀.1) • WithLp.snd z₀.2 = 0 := by
        module
      rw [hcancel]
      simpa using (show 0 < r ^ 3 by positivity)
    · simp [hr]
  have hopen : IsOpen (GKEK.kineticOpenCylinder r hr z₀) :=
    intrinsicOpenCylinderIsOpen hr z₀
  have hpos : 0 < volume (GKEK.kineticOpenCylinder r hr z₀) :=
    hopen.measure_pos volume ⟨zmid, hmid⟩
  exact lt_of_lt_of_le hpos (measure_mono (intrinsicOpenSubsetClosed hr z₀))

private theorem intrinsicIntegralEqOfSupportSubset {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {U V : Set α} (hVU : V ⊆ U)
    (hU : MeasurableSet U) (hV : MeasurableSet V)
    (f : α → ℝ) (hfsupp : Function.support f ⊆ V) :
    ∫ x in U, f x ∂μ = ∫ x in V, f x ∂μ := by
  rw [← integral_indicator hU, ← integral_indicator hV]
  congr 1
  funext x
  by_cases hx : x ∈ V
  · simp [hx, hVU hx]
  · have hfx : f x = 0 := by
      by_contra hne
      exact hx (hfsupp (Function.mem_support.2 hne))
    simp [hx, hfx]

private theorem intrinsicGradPComponent {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d) :
    GKEK.gradP φ z i = GKEK.spacetimeMomentumPartial φ i z := by
  unfold GKEK.gradP GKEK.spacetimeMomentumPartial
  calc
    (gradient (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p) i =
        inner ℝ (gradient (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p)
          (EuclideanSpace.single i 1) := by
            rw [EuclideanSpace.inner_single_right]
            simp
    _ = fderiv ℝ (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p))
        z.2.p (EuclideanSpace.single i 1) := inner_gradient_left

private theorem intrinsicWeakGradientRestrict {d : ℕ}
    {U V : Set (ℝ × GKEK.Phase d)} (hVU : V ⊆ U) (hV : IsOpen V)
    {f : ℝ × GKEK.Phase d → ℝ} {G : ℝ × GKEK.Phase d → GKEK.Pos d}
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn U f G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn V f G := by
  refine ⟨hV, hG.2.1.mono_measure (Measure.restrict_mono_set volume hVU), ?_, ?_, ?_⟩
  · intro K hK hKV
    exact hG.2.2.1 K hK (hKV.trans hVU)
  · intro K hK hKV
    exact hG.2.2.2.1 K hK (hKV.trans hVU)
  · intro φ hφ hφV i
    have htest := GKEK.Internal.Regularity.kinetic_test_derivative_supports hφ.1
    let T := fun z => GKEK.spacetimeMomentumPartial φ i z
    have hTsupp : Function.support (fun z => f z * T z) ⊆ V := by
      apply Function.support_subset_iff'.2
      intro z hzV
      have hgradZero : GKEK.gradP φ z = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hz
        exact hzV (hφV (htest.2.2 hz))
      have hTzero : T z = 0 := by
        dsimp [T]
        rw [← intrinsicGradPComponent]
        simp [hgradZero]
      simp [hTzero]
    have hRsupp : Function.support (fun z => G z i * φ z) ⊆ V := by
      apply Function.support_subset_iff'.2
      intro z hzV
      have hφzero : φ z = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hz
        exact hzV (hφV hz)
      simp [hφzero]
    rw [← intrinsicIntegralEqOfSupportSubset hVU hG.1.measurableSet hV.measurableSet _ hTsupp,
      ← intrinsicIntegralEqOfSupportSubset hVU hG.1.measurableSet hV.measurableSet _ hRsupp]
    exact hG.2.2.2.2 φ hφ (hφV.trans hVU) i

private theorem intrinsicWeakSubsolutionRestrict {d : ℕ}
    {U V : Set (ℝ × GKEK.Phase d)} (hVU : V ⊆ U) (hV : IsOpen V)
    {A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d}
    {B : ℝ × GKEK.Phase d → GKEK.Pos d} {S f : ℝ × GKEK.Phase d → ℝ}
    (hsub : GKEK.IsWeakSubsolution U A B S f) :
    GKEK.IsWeakSubsolution V A B S f := by
  rcases hsub with ⟨G, hG, hineq⟩
  refine ⟨G, intrinsicWeakGradientRestrict hVU hV hG, ?_⟩
  intro φ hφ hφV hφnonneg
  have htest := GKEK.Internal.Regularity.kinetic_test_derivative_supports hφ.1
  have htransport : Function.support (fun z => f z * GKEK.kineticTransport φ z) ⊆ V := by
    apply Function.support_subset_iff'.2
    intro z hzV
    have hzero : GKEK.kineticTransport φ z = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hz
      exact hzV (hφV (htest.1.2 hz))
    simp [hzero]
  have hdiffusion : Function.support (fun z => inner ℝ (A z (G z)) (GKEK.gradP φ z)) ⊆ V := by
    apply Function.support_subset_iff'.2
    intro z hzV
    have hzero : GKEK.gradP φ z = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hz
      exact hzV (hφV (htest.2.2 hz))
    simp [hzero]
  have hsource : Function.support (fun z => (inner ℝ (B z) (G z) + S z) * φ z) ⊆ V := by
    apply Function.support_subset_iff'.2
    intro z hzV
    have hzero : φ z = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hz
      exact hzV (hφV hz)
    simp [hzero]
  rw [← intrinsicIntegralEqOfSupportSubset hVU hG.1.measurableSet hV.measurableSet _ htransport,
    ← intrinsicIntegralEqOfSupportSubset hVU hG.1.measurableSet hV.measurableSet _ hdiffusion,
    ← intrinsicIntegralEqOfSupportSubset hVU hG.1.measurableSet hV.measurableSet _ hsource]
  exact hineq φ hφ (hφV.trans hVU) hφnonneg

private theorem intrinsicWeakSupersolutionRestrict {d : ℕ}
    {U V : Set (ℝ × GKEK.Phase d)} (hVU : V ⊆ U) (hV : IsOpen V)
    {A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d}
    {B : ℝ × GKEK.Phase d → GKEK.Pos d} {S f : ℝ × GKEK.Phase d → ℝ}
    (hsuper : GKEK.IsWeakSupersolution U A B S f) :
    GKEK.IsWeakSupersolution V A B S f := by
  rcases hsuper with ⟨G, hG, hineq⟩
  refine ⟨G, intrinsicWeakGradientRestrict hVU hV hG, ?_⟩
  intro φ hφ hφV hφnonneg
  have htest := GKEK.Internal.Regularity.kinetic_test_derivative_supports hφ.1
  have htransport : Function.support (fun z => f z * GKEK.kineticTransport φ z) ⊆ V := by
    apply Function.support_subset_iff'.2
    intro z hzV
    have hzero : GKEK.kineticTransport φ z = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hz
      exact hzV (hφV (htest.1.2 hz))
    simp [hzero]
  have hdiffusion : Function.support (fun z => inner ℝ (A z (G z)) (GKEK.gradP φ z)) ⊆ V := by
    apply Function.support_subset_iff'.2
    intro z hzV
    have hzero : GKEK.gradP φ z = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hz
      exact hzV (hφV (htest.2.2 hz))
    simp [hzero]
  have hsource : Function.support (fun z => (inner ℝ (B z) (G z) + S z) * φ z) ⊆ V := by
    apply Function.support_subset_iff'.2
    intro z hzV
    have hzero : φ z = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hz
      exact hzV (hφV hz)
    simp [hzero]
  rw [← intrinsicIntegralEqOfSupportSubset hVU hG.1.measurableSet hV.measurableSet _ htransport,
    ← intrinsicIntegralEqOfSupportSubset hVU hG.1.measurableSet hV.measurableSet _ hdiffusion,
    ← intrinsicIntegralEqOfSupportSubset hVU hG.1.measurableSet hV.measurableSet _ hsource]
  exact hineq φ hφ (hφV.trans hVU) hφnonneg

private theorem intrinsicWeakSolutionRestrict {d : ℕ}
    {U V : Set (ℝ × GKEK.Phase d)} (hVU : V ⊆ U) (hV : IsOpen V)
    {A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d}
    {B : ℝ × GKEK.Phase d → GKEK.Pos d} {S f : ℝ × GKEK.Phase d → ℝ}
    (hf : GKEK.IsWeakSolution U A B S f) :
    GKEK.IsWeakSolution V A B S f := by
  exact ⟨intrinsicWeakSubsolutionRestrict hVU hV hf.1,
    intrinsicWeakSupersolutionRestrict hVU hV hf.2⟩

private theorem intrinsicKineticCylinderHRestrict {d : ℕ} {r R : ℝ}
    {hr : 0 < r} {hR : 0 < R} {z₀ : ℝ × GKEK.Phase d}
    {f : ℝ × GKEK.Phase d → ℝ}
    (hclosed : GKEK.kineticCylinder r hr z₀ ⊆
      GKEK.kineticCylinder R hR (0, GKEK.Phase.mk 0 0))
    (hopen : GKEK.kineticOpenCylinder r hr z₀ ⊆
      GKEK.kineticOpenCylinder R hR (0, GKEK.Phase.mk 0 0))
    (hH : GKEK.IsKineticCylinderH R hR (0, GKEK.Phase.mk 0 0) f) :
    GKEK.IsKineticCylinderH r hr z₀ f := by
  rcases hH with ⟨G, hf, hG, hweak⟩
  refine ⟨G, hf.mono_measure (Measure.restrict_mono_set volume hclosed),
    hG.mono_measure (Measure.restrict_mono_set volume hclosed),
    intrinsicWeakGradientRestrict hopen (intrinsicOpenCylinderIsOpen hr z₀) hweak⟩

-- Keep the frozen target's `hM_f` let alias although its result does not consume that name.
set_option linter.unusedVariables false in
set_option linter.style.longLine false in
/-- The intrinsic oscillation iteration. The intrinsic rescaling iteration gives the oscillation
decay at every backward kinetic cylinder. -/
theorem intrinsicOscillationDecay {d : ℕ} (hd : 0 < d) (lam Λ : ℝ) : let hD := GKEK.Internal.Regularity.measureToPointwiseTheorem (d := d) hd lam Λ;
  let hDspec :=
      Classical.choose_spec hD;
  let hDδ :=
      hDspec.2 (1 / 2) (by norm_num) (by norm_num);
  let μ : ℝ :=
      Classical.choose hDδ;
  let q : ℝ :=
      1 - μ / 2;
  let β : ℝ :=
      Real.log q / Real.log (1 / 40);
  let K : ℝ :=
      4 / μ;
  let hInit := GKEK.Internal.Regularity.holderInitialBound (d := d) hd lam Λ;
  let Cinit : ℝ :=
      Classical.choose hInit;
  let hInitSpec :=
      Classical.choose_spec hInit; 0 < μ ∧
    μ < 1 ∧
    0 < q ∧
    q < 1 ∧
    0 < β ∧
    β ≤ 1 ∧
    K = 4 / μ ∧
    ∀ (A : ℝ × GKEK.Phase d →
    GKEK.Pos d →L[ℝ] GKEK.Pos d) (B : ℝ × GKEK.Phase d →
    GKEK.Pos d) (S f : ℝ × GKEK.Phase d →
    ℝ), (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S) →
    (hf : GKEK.IsWeakSolution
      (GKEK.kineticOpenCylinder 2 (by norm_num) (0, GKEK.Phase.mk 0 0)) A B S f) →
    (hH : GKEK.IsKineticCylinderH 2 (by norm_num) (0, GKEK.Phase.mk 0 0) f) →
    let hInitialData :=
      hInitSpec.2 A B S f hcoef hf hH;
  let M_f : ℝ :=
      Classical.choose hInitialData;
  let hM_f :=
      Classical.choose_spec hInitialData;
  let Q₁ : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0);
  let Q₂ : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder (d := d) 2 (by norm_num)
      (0, GKEK.Phase.mk 0 0);
  let sourceNorm : ℝ :=
      (eLpNorm S ⊤ (volume.restrict Q₂)).toReal;
  let A₀ : ℝ :=
      max (2 * M_f) (K * sourceNorm); 0 ≤ M_f ∧
    (∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder (d := d) (3 / 2) (by norm_num) (0, GKEK.Phase.mk 0 0)),
      |f z| ≤ M_f) ∧
    M_f ≤ Cinit * ((eLpNorm f 2 (volume.restrict Q₂)).toReal + sourceNorm) ∧
    ∀ z₀, z₀ ∈ Q₁ →
    ∀ j : ℕ, let ρ : ℝ :=
      (1 / 2 : ℝ) * (1 / 40 : ℝ) ^ j;
  let Qj : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder (d := d) ρ (by positivity) z₀;
  Qj ⊆ GKEK.kineticCylinder (d := d) (3 / 2) (by norm_num)
    (0, GKEK.Phase.mk 0 0) ∧
    ∃ a b : ℝ, (∀ᵐ y ∂volume.restrict Qj, a ≤ f y ∧
    f y ≤ b) ∧
    sInf {a : ℝ | ∀ᵐ y ∂volume.restrict Qj, f y ≤ a} -
      sSup {a : ℝ | ∀ᵐ y ∂volume.restrict Qj, a ≤ f y} ≤ A₀ * (2 * ρ) ^ β := by
  classical
  let hD := GKEK.Internal.Regularity.measureToPointwiseTheorem (d := d) hd lam Λ
  let hDspec := Classical.choose_spec hD
  let hDδ := hDspec.2 (1 / 2) (by norm_num) (by norm_num)
  let μ : ℝ := Classical.choose hDδ
  let μstep := Classical.choose
      ((Classical.choose_spec
        (GKEK.Internal.Regularity.measureToPointwiseTheorem (d := d) hd lam Λ)).2
          (1 / 2) (by norm_num) (by norm_num))
  have hμTargetSpec := Classical.choose_spec hDδ
  have hμposTarget : 0 < μ := hμTargetSpec.1
  have hμltTarget : μ < 1 := hμTargetSpec.2.1
  let q : ℝ := 1 - μ / 2
  let β : ℝ := Real.log q / Real.log (1 / 40)
  let K : ℝ := 4 / μ
  let hInit := GKEK.Internal.Regularity.holderInitialBound (d := d) hd lam Λ
  let Cinit : ℝ := Classical.choose hInit
  let hInitSpec := Classical.choose_spec hInit
  have hdecrease := GKEK.Internal.Regularity.decreaseOfOscillation
    (d := d) hd lam Λ
  rcases hdecrease with ⟨_, _, hKstep, hqstep, _, hstep⟩
  have hqpos : 0 < q := by dsimp only [q]; linarith only [hμltTarget]
  have hqlt : q < 1 := by dsimp only [q]; linarith only [hμposTarget]
  have hlogq : Real.log q < 0 := Real.log_neg hqpos hqlt
  have hlogden : Real.log (1 / 40 : ℝ) < 0 :=
    Real.log_neg (by norm_num) (by norm_num)
  have hqden : (1 / 40 : ℝ) < q := by dsimp only [q]; linarith only [hμltTarget]
  have hlogcmp : Real.log (1 / 40 : ℝ) < Real.log q :=
    Real.log_lt_log (by norm_num) hqden
  have hβpos : 0 < β := by
    dsimp [β]
    exact div_pos_of_neg_of_neg hlogq hlogden
  have hβle : β ≤ 1 := by
    dsimp [β]
    exact (div_le_iff_of_neg hlogden).2 (by simpa only [one_mul] using hlogcmp.le)
  refine ⟨hμposTarget, hμltTarget, hqpos, hqlt, hβpos, hβle, rfl, ?_⟩
  intro A B S f hcoef hf hH
  let hInitialData := hInitSpec.2 A B S f hcoef hf hH
  let M_f : ℝ := Classical.choose hInitialData
  let hM_f := Classical.choose_spec hInitialData
  let Q₁ : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0)
  let Q₂ : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 2 (by norm_num) (0, GKEK.Phase.mk 0 0)
  let sourceNorm : ℝ := (eLpNorm S ⊤ (volume.restrict Q₂)).toReal
  let A₀ : ℝ := max (2 * M_f) (K * sourceNorm)
  refine ⟨hM_f.1, hM_f.2.1, hM_f.2.2.1, ?_⟩
  intro z₀ hz₀ j
  let ρ : ℝ := (1 / 2 : ℝ) * (1 / 40 : ℝ) ^ j
  let Qj : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) ρ (by positivity) z₀
  have hinc := GKEK.Internal.Regularity.initialCylinderInclusions z₀ hz₀
  have hpow40 : (1 / 40 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hρpos : 0 < ρ := by dsimp [ρ]; positivity
  have hρhalf : ρ ≤ 1 / 2 := by dsimp [ρ]; linarith only [hpow40]
  have hQjhalf : Qj ⊆ GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num) z₀ := by
    exact intrinsicCylinderSubsetRadius hρpos hρhalf z₀
  have hQj32 : Qj ⊆ GKEK.kineticCylinder (d := d) (3 / 2) (by norm_num)
      (0, GKEK.Phase.mk 0 0) := hQjhalf.trans hinc.2
  constructor
  · exact hQj32
  · refine ⟨-M_f, M_f, ?_⟩
    constructor
    · have hbound : ∀ᵐ y ∂volume.restrict Qj, |f y| ≤ M_f :=
        ae_restrict_of_ae_restrict_of_subset hQj32 hM_f.2.1
      filter_upwards [hbound] with y hy
      exact abs_le.mp hy
    · let ρseq : ℕ → ℝ := fun n => (1 / 2 : ℝ) * (1 / 40 : ℝ) ^ n
      let Qseq : ℕ → Set (ℝ × GKEK.Phase d) := fun n =>
        GKEK.kineticCylinder (d := d) (ρseq n) (by positivity) z₀
      have hρseqpos (n : ℕ) : 0 < ρseq n := by
        dsimp [ρseq]
        positivity
      have hρseqle (n : ℕ) : ρseq n ≤ 1 / 2 := by
        dsimp [ρseq]
        have hp : (1 / 40 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        calc
          (1 / 2 : ℝ) * (1 / 40 : ℝ) ^ n ≤ (1 / 2 : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hp (by norm_num)
          _ = 1 / 2 := by ring
      have hQseq32 (n : ℕ) : Qseq n ⊆
          GKEK.kineticCylinder (d := d) (3 / 2) (by norm_num)
            (0, GKEK.Phase.mk 0 0) := by
        exact (intrinsicCylinderSubsetRadius (hρseqpos n) (hρseqle n) z₀).trans hinc.2
      have hboundSeq (n : ℕ) : ∀ᵐ y ∂volume.restrict (Qseq n), |f y| ≤ M_f :=
        ae_restrict_of_ae_restrict_of_subset (hQseq32 n) hM_f.2.1
      have hoscBound (n : ℕ) :
          intrinsicCylinderOscillation f (ρseq n) (hρseqpos n) z₀ ≤ 2 * M_f := by
        let μn : Measure (ℝ × GKEK.Phase d) := volume.restrict (Qseq n)
        have hUpper : ∀ᵐ y ∂μn, f y ≤ M_f := by
          change ∀ᵐ y ∂volume.restrict (Qseq n), f y ≤ M_f
          exact (hboundSeq n).mono fun y hy => (abs_le.mp hy).2
        have hLower : ∀ᵐ y ∂μn, -M_f ≤ f y := by
          change ∀ᵐ y ∂volume.restrict (Qseq n), -M_f ≤ f y
          exact (hboundSeq n).mono fun y hy => (abs_le.mp hy).1
        have hvolpos : 0 < μn Set.univ := by
          simpa [μn] using intrinsicKineticCylinderVolumePos (hρseqpos n) z₀
        have hUpperMem : M_f ∈ intrinsicUpperBounds μn f := by
          change ∀ᵐ y ∂μn, f y ≤ M_f
          exact hUpper
        have hLowerMem : -M_f ∈ intrinsicLowerBounds μn f := by
          change ∀ᵐ y ∂μn, -M_f ≤ f y
          exact hLower
        have hUpperBdd : BddBelow (intrinsicUpperBounds μn f) := by
          refine ⟨-M_f, ?_⟩
          intro b hb
          change ∀ᵐ y ∂μn, f y ≤ b at hb
          by_contra hnot
          have hlt : b < -M_f := lt_of_not_ge hnot
          have hfalse : ∀ᵐ y ∂μn, False := by
            filter_upwards [hLower, hb] with y hyLower hyUpper
            exact (not_le_of_gt hlt (hyLower.trans hyUpper)).elim
          have hzero := ae_iff.mp hfalse
          have hzero' : μn Set.univ = 0 := by simpa using hzero
          exact (ne_of_gt hvolpos) hzero'
        have hLowerBdd : BddAbove (intrinsicLowerBounds μn f) := by
          refine ⟨M_f, ?_⟩
          intro a ha
          change ∀ᵐ y ∂μn, a ≤ f y at ha
          by_contra hnot
          have hlt : M_f < a := lt_of_not_ge hnot
          have hfalse : ∀ᵐ y ∂μn, False := by
            filter_upwards [ha, hUpper] with y hyLower hyUpper
            exact (not_le_of_gt hlt (hyLower.trans hyUpper)).elim
          have hzero := ae_iff.mp hfalse
          have hzero' : μn Set.univ = 0 := by simpa using hzero
          exact (ne_of_gt hvolpos) hzero'
        have hInf : sInf (intrinsicUpperBounds μn f) ≤ M_f :=
          csInf_le hUpperBdd hUpperMem
        have hSup : -M_f ≤ sSup (intrinsicLowerBounds μn f) :=
          le_csSup hLowerBdd hLowerMem
        dsimp [intrinsicCylinderOscillation]
        linarith only [hInf, hSup]
      have hQjEq : Qj = Qseq j := by rfl
      have hρEq : ρ = ρseq j := by rfl
      have hA0nonneg : 0 ≤ A₀ := by
        exact le_trans (mul_nonneg (by norm_num) hM_f.1) (le_max_left _ _)
      by_cases hA0zero : A₀ = 0
      · have hMfzero : M_f = 0 := by
          have hfirst : 2 * M_f ≤ 0 := by
            have hmaxle : max (2 * M_f) (K * sourceNorm) ≤ 0 := by
              simpa [A₀] using hA0zero.le
            exact (max_le_iff.mp hmaxle).1
          have hMfnonneg : 0 ≤ M_f := by simpa [M_f] using hM_f.1
          linarith only [hfirst, hMfnonneg]
        have hoscZero :
            intrinsicCylinderOscillation f (ρseq j) (hρseqpos j) z₀ ≤ 0 := by
          have h := hoscBound j
          simpa [hMfzero] using h
        change intrinsicCylinderOscillation f ρ (by positivity) z₀ ≤ A₀ * (2 * ρ) ^ β
        simpa [hA0zero, hρEq] using hoscZero
      · have hA0pos : 0 < A₀ := lt_of_le_of_ne hA0nonneg (Ne.symm hA0zero)
        change intrinsicCylinderOscillation f ρ (by positivity) z₀ ≤ A₀ * (2 * ρ) ^ β
        have hIteration (n : ℕ) :
            intrinsicCylinderOscillation f (ρseq n) (hρseqpos n) z₀ ≤ q ^ n * A₀ := by
          induction n with
          | zero =>
              have hosc := hoscBound 0
              have hstart : 2 * M_f ≤ A₀ := le_max_left _ _
              simpa using hosc.trans hstart
          | succ n ih =>
              let r := 2 * ρseq n
              have hrpos : 0 < r := by dsimp [r]; positivity
              have hre : r = (1 / 40 : ℝ) ^ n := by
                dsimp [r, ρseq]
                ring
              have hrle : r ≤ 1 := by rw [hre]; exact pow_le_one₀ (by norm_num) (by norm_num)
              have hclosed : GKEK.kineticCylinder (d := d) r hrpos z₀ ⊆ Q₂ := by
                exact (intrinsicCylinderSubsetRadius hrpos hrle z₀).trans hinc.1
              have hcenterTime : z₀.1 ≤ 0 := by
                have hz₀' : -1 < z₀.1 ∧ z₀.1 ≤ 0 ∧
                    ‖z₀.2.q‖ < 1 ^ 3 ∧ ‖z₀.2.p‖ < 1 := by
                  simpa [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
                    GKEK.Phase.mk] using hz₀
                exact hz₀'.2.1
              have hopen : GKEK.kineticOpenCylinder (d := d) r hrpos z₀ ⊆
                  GKEK.kineticOpenCylinder (d := d) 2 (by norm_num)
                    (0, GKEK.Phase.mk 0 0) := by
                intro z hz
                have hzclosed : z ∈ GKEK.kineticCylinder (d := d) r hrpos z₀ :=
                  intrinsicOpenSubsetClosed hrpos z₀ hz
                have hz₂ := hclosed hzclosed
                have hz₂' : -2 ^ 2 < z.1 ∧ z.1 ≤ 0 ∧
                    ‖z.2.q‖ < 2 ^ 3 ∧ ‖z.2.p‖ < 2 := by
                  change z ∈ GKEK.kineticCylinder (d := d) 2 (by norm_num)
                    (0, GKEK.Phase.mk 0 0) at hz₂
                  simpa [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
                    GKEK.Phase.mk] using hz₂
                have hzt : z.1 < 0 := by
                  have hzopen : z.1 < z₀.1 := by
                    have hz' : z₀.1 - r ^ 2 < z.1 ∧ z.1 < z₀.1 ∧
                        ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < r ^ 3 ∧
                        ‖z.2.p - z₀.2.p‖ < r := by
                      simpa [GKEK.kineticOpenCylinder] using hz
                    exact hz'.2.1
                  exact hzopen.trans_le hcenterTime
                have hzOpen₂ : -2 ^ 2 < z.1 ∧ z.1 < 0 ∧
                    ‖z.2.q‖ < 2 ^ 3 ∧ ‖z.2.p‖ < 2 :=
                  ⟨hz₂'.1, hzt, hz₂'.2.2.1, hz₂'.2.2.2⟩
                simpa [GKEK.kineticOpenCylinder, GKEK.Phase.q, GKEK.Phase.p,
                  GKEK.Phase.mk] using hzOpen₂
              have hfLocal := intrinsicWeakSolutionRestrict hopen
                (intrinsicOpenCylinderIsOpen hrpos z₀) hf
              have hHLocal := intrinsicKineticCylinderHRestrict hclosed hopen hH
              let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
                GKEK.kolmogorovMul z₀ (GKEK.kineticDilation r hrpos z)
              let Aρ : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d :=
                fun z => A (Φ z)
              let Bρ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => r • B (Φ z)
              let Sρ : ℝ × GKEK.Phase d → ℝ := fun z => r ^ 2 * S (Φ z)
              let fρ : ℝ × GKEK.Phase d → ℝ := fun z => f (Φ z)
              rcases GKEK.Internal.Regularity.kineticPullback lam Λ r hrpos z₀
                  A B S f hcoef hHLocal with
                ⟨_, _, hcoefρ, _, _, hsolutionρ, hHρ, _, _, _, _, _, hSNormρ,
                  _, htransfer⟩
              have hLambdaNonneg : 0 ≤ Λ := le_trans hcoef.1.le hcoef.2.1
              have hrΛ : r * Λ ≤ Λ :=
                (mul_le_mul_of_nonneg_right hrle hLambdaNonneg).trans_eq (one_mul Λ)
              have hmax : max Λ (r * Λ) = Λ := max_eq_left hrΛ
              have hcoefρ' : CoefficientClass lam Λ Aρ Bρ Sρ := by
                simpa [Aρ, Bρ, Sρ, Φ, hmax] using hcoefρ
              have hfρ : GKEK.IsWeakSolution
                  (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
                    (0, GKEK.Phase.mk 0 0)) Aρ Bρ Sρ fρ := by
                simpa [Aρ, Bρ, Sρ, fρ, Φ] using hsolutionρ.mp hfLocal
              have hhalfEq : ρseq n / r = 1 / 2 := by
                dsimp [r]
                field_simp [ne_of_gt (hρseqpos n)]
              have hnextScale : ρseq (n + 1) = r / 80 := by
                calc
                  ρseq (n + 1) = ρseq n / 40 := by
                    dsimp [ρseq]
                    rw [pow_succ]
                    ring
                  _ = r / 80 := by dsimp [r]; ring
              have hnextLe : ρseq (n + 1) ≤ r := by
                rw [hnextScale]
                have hrnonneg : 0 ≤ r := hrpos.le
                linarith only [hrnonneg]
              have hsmallLe : ρseq n ≤ r := by
                change ρseq n ≤ 2 * ρseq n
                linarith only [hρseqpos n]
              have hHalfTransfer := htransfer (ρseq n) (hρseqpos n) hsmallLe
              rcases hHalfTransfer with
                ⟨_, _, _, _, _, _, _, hBoundsHalf⟩
              have hUpperHalf : ∀ b : ℝ,
                  ((∀ᵐ z ∂volume.restrict (Qseq n), f z ≤ b) ↔
                    (∀ᵐ z ∂volume.restrict
                      (GKEK.kineticCylinder (d := d) (ρseq n / r)
                        (by positivity) (0, GKEK.Phase.mk 0 0)), fρ z ≤ b)) :=
                fun b => (hBoundsHalf b).1
              have hLowerHalf : ∀ a : ℝ,
                  ((∀ᵐ z ∂volume.restrict (Qseq n), a ≤ f z) ↔
                    (∀ᵐ z ∂volume.restrict
                      (GKEK.kineticCylinder (d := d) (ρseq n / r)
                        (by positivity) (0, GKEK.Phase.mk 0 0)), a ≤ fρ z)) := by
                intro a
                exact (hBoundsHalf 0).2 a
              have hUpperHalfEq : intrinsicUpperBounds
                  (volume.restrict (Qseq n)) f = intrinsicUpperBounds
                  (volume.restrict (GKEK.kineticCylinder (d := d) (1 / 2)
                    (by norm_num) (0, GKEK.Phase.mk 0 0))) fρ := by
                ext b
                change (∀ᵐ z ∂volume.restrict (Qseq n), f z ≤ b) ↔
                  ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (d := d) (1 / 2)
                    (by norm_num) (0, GKEK.Phase.mk 0 0)), fρ z ≤ b
                simpa only [hhalfEq] using hUpperHalf b
              have hLowerHalfEq : intrinsicLowerBounds
                  (volume.restrict (Qseq n)) f = intrinsicLowerBounds
                  (volume.restrict (GKEK.kineticCylinder (d := d) (1 / 2)
                    (by norm_num) (0, GKEK.Phase.mk 0 0))) fρ := by
                ext a
                change (∀ᵐ z ∂volume.restrict (Qseq n), a ≤ f z) ↔
                  ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (d := d) (1 / 2)
                    (by norm_num) (0, GKEK.Phase.mk 0 0)), a ≤ fρ z
                simpa only [hhalfEq] using hLowerHalf a
              have hoscHalf : intrinsicCylinderOscillation f (ρseq n)
                  (hρseqpos n) z₀ = intrinsicCylinderOscillation fρ (1 / 2)
                    (by norm_num) (0, GKEK.Phase.mk 0 0) := by
                dsimp [intrinsicCylinderOscillation]
                rw [hUpperHalfEq, hLowerHalfEq]
              have hNextTransfer := htransfer (ρseq (n + 1))
                (hρseqpos (n + 1)) hnextLe
              rcases hNextTransfer with
                ⟨_, _, _, _, _, _, _, hBoundsNext⟩
              have hUpperNext : ∀ b : ℝ,
                  ((∀ᵐ z ∂volume.restrict (Qseq (n + 1)), f z ≤ b) ↔
                    (∀ᵐ z ∂volume.restrict
                      (GKEK.kineticCylinder (d := d) (ρseq (n + 1) / r)
                        (by positivity) (0, GKEK.Phase.mk 0 0)), fρ z ≤ b)) :=
                fun b => (hBoundsNext b).1
              have hLowerNext : ∀ a : ℝ,
                  ((∀ᵐ z ∂volume.restrict (Qseq (n + 1)), a ≤ f z) ↔
                    (∀ᵐ z ∂volume.restrict
                      (GKEK.kineticCylinder (d := d) (ρseq (n + 1) / r)
                        (by positivity) (0, GKEK.Phase.mk 0 0)), a ≤ fρ z)) := by
                intro a
                exact (hBoundsNext 0).2 a
              have hnextRatio : ρseq (n + 1) / r = 1 / 80 := by
                rw [hnextScale]
                field_simp
              have hUpperNextEq : intrinsicUpperBounds
                  (volume.restrict (Qseq (n + 1))) f = intrinsicUpperBounds
                  (volume.restrict (GKEK.kineticCylinder (d := d) (1 / 80)
                    (by norm_num) (0, GKEK.Phase.mk 0 0))) fρ := by
                ext b
                change (∀ᵐ z ∂volume.restrict (Qseq (n + 1)), f z ≤ b) ↔
                  ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (d := d) (1 / 80)
                    (by norm_num) (0, GKEK.Phase.mk 0 0)), fρ z ≤ b
                simpa only [hnextRatio] using hUpperNext b
              have hLowerNextEq : intrinsicLowerBounds
                  (volume.restrict (Qseq (n + 1))) f = intrinsicLowerBounds
                  (volume.restrict (GKEK.kineticCylinder (d := d) (1 / 80)
                    (by norm_num) (0, GKEK.Phase.mk 0 0))) fρ := by
                ext a
                change (∀ᵐ z ∂volume.restrict (Qseq (n + 1)), a ≤ f z) ↔
                  ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (d := d) (1 / 80)
                    (by norm_num) (0, GKEK.Phase.mk 0 0)), a ≤ fρ z
                simpa only [hnextRatio] using hLowerNext a
              have hoscNext : intrinsicCylinderOscillation fρ (1 / 80)
                  (by norm_num) (0, GKEK.Phase.mk 0 0) =
                    intrinsicCylinderOscillation f (ρseq (n + 1))
                      (hρseqpos (n + 1)) z₀ := by
                dsimp [intrinsicCylinderOscillation]
                rw [hUpperNextEq, hLowerNextEq]
              have hSglobal : MemLp S ⊤ volume := by
                have hcoef' := hcoef
                change 0 < lam ∧ lam ≤ Λ ∧ Measurable A ∧ Measurable B ∧
                  Measurable S ∧ _ ∧ EssentiallyBoundedOn volume Set.univ S at hcoef'
                have hbound := hcoef'.2.2.2.2.2.2
                change MemLp S ⊤ (volume.restrict Set.univ) at hbound
                simpa using hbound
              have hS2 : MemLp S ⊤ (volume.restrict Q₂) := hSglobal.restrict Q₂
              have hS2finite : eLpNorm S ⊤ (volume.restrict Q₂) ≠ ⊤ :=
                hS2.eLpNorm_ne_top
              have hnormLocal :
                  (eLpNorm S ⊤ (volume.restrict
                    (GKEK.kineticCylinder (d := d) r hrpos z₀))).toReal ≤ sourceNorm := by
                apply ENNReal.toReal_mono hS2finite
                exact eLpNorm_mono_measure S (Measure.restrict_mono_set volume hclosed)
              have hSscaled : (eLpNorm Sρ ⊤
                  (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
                    (0, GKEK.Phase.mk 0 0)))).toReal ≤ r ^ 2 * sourceNorm := by
                rw [hSNormρ]
                exact mul_le_mul_of_nonneg_left hnormLocal (sq_nonneg r)
              have hhalfq : 1 / 2 ≤ q := by dsimp [q]; linarith only [hμltTarget]
              have hscalePow : r ^ 2 ≤ q ^ n := by
                rw [hre]
                calc
                  ((1 / 40 : ℝ) ^ n) ^ 2 = ((1 / 40 : ℝ) ^ 2) ^ n := by
                    calc
                      ((1 / 40 : ℝ) ^ n) ^ 2 = (1 / 40 : ℝ) ^ (n * 2) := by
                        rw [pow_mul]
                      _ = (1 / 40 : ℝ) ^ (2 * n) := by congr 1; omega
                      _ = ((1 / 40 : ℝ) ^ 2) ^ n := by rw [pow_mul]
                  _ ≤ (1 / 2 : ℝ) ^ n :=
                    pow_le_pow_left₀ (by norm_num) (by norm_num) n
                  _ ≤ q ^ n := pow_le_pow_left₀ (by norm_num) hhalfq n
              have hKpos : 0 < K := by dsimp [K]; positivity
              have hsourceNonneg : 0 ≤ sourceNorm := by
                dsimp [sourceNorm]
                positivity
              have hKsource : 0 ≤ K * sourceNorm := mul_nonneg hKpos.le hsourceNonneg
              have hsourceBound : K * (eLpNorm Sρ ⊤
                  (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
                    (0, GKEK.Phase.mk 0 0)))).toReal ≤ q ^ n * A₀ := by
                calc
                  K * (eLpNorm Sρ ⊤
                      (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
                        (0, GKEK.Phase.mk 0 0)))).toReal ≤ K * (r ^ 2 * sourceNorm) :=
                    mul_le_mul_of_nonneg_left hSscaled hKpos.le
                  _ = r ^ 2 * (K * sourceNorm) := by ring
                  _ ≤ q ^ n * (K * sourceNorm) :=
                    mul_le_mul_of_nonneg_right hscalePow hKsource
                  _ ≤ q ^ n * A₀ :=
                    mul_le_mul_of_nonneg_left (le_max_right _ _) (pow_nonneg hqpos.le n)
              have hmaxInput : max
                  (intrinsicCylinderOscillation fρ (1 / 2) (by norm_num)
                    (0, GKEK.Phase.mk 0 0))
                  (K * (eLpNorm Sρ ⊤
                    (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
                      (0, GKEK.Phase.mk 0 0)))).toReal) ≤ q ^ n * A₀ := by
                rw [← hoscHalf]
                exact max_le ih hsourceBound
              have hAoscPos : 0 < q ^ n * A₀ := mul_pos (pow_pos hqpos n) hA0pos
              have hstepResult := hstep Aρ Bρ Sρ fρ hcoefρ' hfρ hHρ
              rcases hstepResult with ⟨_, _, _, _, hcontract⟩
              have hoscInput :
                  sInf (intrinsicUpperBounds (volume.restrict
                    (GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num)
                      (0, GKEK.Phase.mk 0 0))) fρ) -
                  sSup (intrinsicLowerBounds (volume.restrict
                    (GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num)
                      (0, GKEK.Phase.mk 0 0))) fρ) ≤ q ^ n * A₀ := by
                have hoscInput' := (max_le_iff.mp hmaxInput).1
                simpa [intrinsicCylinderOscillation] using hoscInput'
              have hcontracted := hcontract.2 (q ^ n * A₀) hAoscPos (by
                apply max_le
                · exact hoscInput
                · change (4 / μstep) * (eLpNorm Sρ ⊤
                    (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
                      (0, GKEK.Phase.mk 0 0)))).toReal ≤ q ^ n * A₀
                  have hKsame : K = 4 / μstep := by
                    dsimp [K]
                  rw [← hKsame]
                  exact hsourceBound)
              change intrinsicCylinderOscillation fρ (1 / 80) (by norm_num)
                (0, GKEK.Phase.mk 0 0) ≤ _ at hcontracted
              rw [hoscNext] at hcontracted
              have hqStepTarget : 1 - μstep / 2 = q := by
                dsimp [q]
              rw [hqStepTarget] at hcontracted
              rw [pow_succ]
              calc
                intrinsicCylinderOscillation f (ρseq (n + 1))
                    (hρseqpos (n + 1)) z₀ ≤ q * (q ^ n * A₀) := hcontracted
                _ = q ^ n * q * A₀ := by ring
        have hpowEq : (2 * ρ) ^ β = q ^ j := by
          have hbase : 2 * ρ = (1 / 40 : ℝ) ^ j := by
            dsimp [ρ]
            ring
          rw [hbase, Real.rpow_def_of_pos (by positivity), Real.log_pow]
          have hden : Real.log (1 / 40 : ℝ) ≠ 0 := ne_of_lt hlogden
          have hexp : (j : ℝ) * Real.log (1 / 40 : ℝ) * β =
              (j : ℝ) * Real.log q := by
            dsimp [β]
            field_simp
          rw [hexp]
          calc
            Real.exp ((j : ℝ) * Real.log q) = (Real.exp (Real.log q)) ^ j := by
              rw [← Real.exp_nat_mul]
            _ = q ^ j := by rw [Real.exp_log hqpos]
        calc
          intrinsicCylinderOscillation f ρ (by positivity) z₀ =
              intrinsicCylinderOscillation f (ρseq j) (hρseqpos j) z₀ := by
                rfl
          _ ≤ q ^ j * A₀ := hIteration j
          _ = A₀ * (2 * ρ) ^ β := by rw [hpowEq]; ring

end Regularity

end Internal

end GKEK
