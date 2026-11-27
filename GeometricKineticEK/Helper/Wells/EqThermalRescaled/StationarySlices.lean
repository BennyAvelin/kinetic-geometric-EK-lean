/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.WeakSolutions
public import GeometricKineticEK.Helper.Wells.EqThermalRescaled.StationaryTime
public import TauCeti.Analysis.Calculus.Gradient

/-!
# Fubini identities for stationary thermal tests
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal NNReal

set_option linter.style.haveILetI false

namespace GKEK.Internal.Wells

private theorem thermalStationary_gradientBound {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU : LocallyLipschitz U) (K : Set (GKEK.Pos d)) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖gradient U x‖ ≤ C := by
  classical
  have hcover : ∀ i : K, ∃ c : ℝ≥0, ∃ V : Set (GKEK.Pos d), IsOpen V ∧
      i.1 ∈ V ∧ LipschitzOnWith c U V := by
    intro i
    obtain ⟨c, t, ht, hLip⟩ := hU i.1
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ht
    exact ⟨c, Metric.ball i.1 r, Metric.isOpen_ball, Metric.mem_ball_self hr,
      hLip.mono hball⟩
  choose c V hVopen hxV hLip using hcover
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hVopen (by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
  let C : ℝ := ∑ i ∈ s, (c i).val
  refine ⟨C, ?_, ?_⟩
  · exact Finset.sum_nonneg fun i _ => (c i).2
  · intro x hx
    have hxcover : x ∈ ⋃ y ∈ s, V y := hs hx
    simp only [mem_iUnion, mem_iUnion] at hxcover
    obtain ⟨y, hy, hxy⟩ := hxcover
    have hgrad : ‖gradient U x‖ ≤ (c y : ℝ) := by
      rw [TauCeti.norm_gradient_eq_norm_fderiv]
      exact norm_fderiv_le_of_lipschitzOn ℝ ((hVopen y).mem_nhds hxy) (hLip y)
    have hle : (c y : ℝ) ≤ C := by
      dsimp [C]
      exact Finset.single_le_sum (fun z hz => (c z).2) hy
    exact hgrad.trans hle

private theorem thermalStationary_norm_add_four (a b c e : ℝ) :
    ‖a + b + c + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖e‖ := by
  calc
    ‖a + b + c + e‖ ≤ ‖a + b + c‖ + ‖e‖ := norm_add_le _ _
    _ ≤ (‖a + b‖ + ‖c‖) + ‖e‖ := by gcongr; exact norm_add_le _ _
    _ ≤ (‖a‖ + ‖b‖ + ‖c‖) + ‖e‖ := by gcongr; exact norm_add_le _ _
    _ = ‖a‖ + ‖b‖ + ‖c‖ + ‖e‖ := by ring

private theorem thermalStationary_spacetimeAdjointMemLp {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU : LocallyLipschitz U) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε)
    (direction : GKEK.KineticOperatorDirection) (ψ : ℝ × GKEK.Phase d → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (S : Set (ℝ × GKEK.Phase d)) (hS : IsCompact S) :
    MemLp (GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ)
      ⊤ (volume.restrict S) := by
  classical
  let qproj : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => z.2.q
  let pproj : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => z.2.p
  have hqproj : Continuous qproj := by
    change Continuous (fun z : ℝ × GKEK.Phase d =>
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d) z.2).1)
    fun_prop
  have hpproj : Continuous pproj := by
    change Continuous (fun z : ℝ × GKEK.Phase d =>
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d) z.2).2)
    fun_prop
  let Kq : Set (GKEK.Pos d) := qproj '' S
  have hKq : IsCompact Kq := hS.image hqproj
  obtain ⟨Cforce, hCforce, hforce⟩ := thermalStationary_gradientBound U hU Kq hKq
  have hderivs := GKEK.Internal.Wells.thermal_test_derivatives ψ hψ
  obtain ⟨Cp0, hp0⟩ := hS.exists_bound_of_continuousOn hpproj.continuousOn
  obtain ⟨Cq0, hq0⟩ := hS.exists_bound_of_continuousOn
    hderivs.2.1.1.continuous.continuousOn
  obtain ⟨Cgp0, hgp0⟩ := hS.exists_bound_of_continuousOn
    hderivs.2.2.1.1.continuous.continuousOn
  obtain ⟨Cψ0, hψ0⟩ := hS.exists_bound_of_continuousOn hψ.continuous.continuousOn
  obtain ⟨Clap0, hlap0⟩ := hS.exists_bound_of_continuousOn
    hderivs.2.2.2.1.continuousOn
  let Cp : ℝ := max Cp0 0
  let Cq : ℝ := max Cq0 0
  let Cgp : ℝ := max Cgp0 0
  let Cψ : ℝ := max Cψ0 0
  let Clap : ℝ := max Clap0 0
  have hCp : 0 ≤ Cp := le_max_right _ _
  have hCq : 0 ≤ Cq := le_max_right _ _
  have hCgp : 0 ≤ Cgp := le_max_right _ _
  have hCψ : 0 ≤ Cψ := le_max_right _ _
  have hClap : 0 ≤ Clap := le_max_right _ _
  have hpBound : ∀ z ∈ S, ‖pproj z‖ ≤ Cp := by
    intro z hz
    exact (hp0 z hz).trans (le_max_left _ _)
  have hforceBound : ∀ z ∈ S, ‖gradient U (qproj z)‖ ≤ Cforce := by
    intro z hz
    exact hforce (qproj z) ⟨z, hz, rfl⟩
  have hqBound : ∀ z ∈ S, ‖GKEK.gradQ ψ z‖ ≤ Cq := by
    intro z hz
    exact (hq0 z hz).trans (le_max_left _ _)
  have hgpBound : ∀ z ∈ S, ‖GKEK.gradP ψ z‖ ≤ Cgp := by
    intro z hz
    exact (hgp0 z hz).trans (le_max_left _ _)
  have hψBound : ∀ z ∈ S, ‖ψ z‖ ≤ Cψ := by
    intro z hz
    exact (hψ0 z hz).trans (le_max_left _ _)
  have hlapBound : ∀ z ∈ S, ‖GKEK.lapP ψ z‖ ≤ Clap := by
    intro z hz
    exact (hlap0 z hz).trans (le_max_left _ _)
  let C : ℝ := Cp * Cq + (Cforce + |γ| * Cp) * Cgp +
    |γ| * (d : ℝ) * Cψ + |γ| * |ε| * Clap
  have hbound : ∀ z ∈ S,
      ‖GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ z‖ ≤ C := by
    intro z hz
    have hp := hpBound z hz
    have hq := hqBound z hz
    have hgp := hgpBound z hz
    have hforce' := hforceBound z hz
    have hψ' := hψBound z hz
    have hlap := hlapBound z hz
    have hfirst : ‖inner ℝ (pproj z) (GKEK.gradQ ψ z)‖ ≤ Cp * Cq := by
      calc
        ‖inner ℝ (pproj z) (GKEK.gradQ ψ z)‖ ≤
            ‖pproj z‖ * ‖GKEK.gradQ ψ z‖ := by
              rw [Real.norm_eq_abs]
              exact abs_real_inner_le_norm _ _
        _ ≤ Cp * Cq := mul_le_mul hp hq (norm_nonneg _) hCp
    have hforcePlus :
        ‖gradient U (qproj z) + γ • pproj z‖ ≤ Cforce + |γ| * Cp := by
      calc
        ‖gradient U (qproj z) + γ • pproj z‖ ≤
            ‖gradient U (qproj z)‖ + ‖γ • pproj z‖ := norm_add_le _ _
        _ = ‖gradient U (qproj z)‖ + |γ| * ‖pproj z‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hγ]
        _ ≤ Cforce + |γ| * Cp := by gcongr
    have hforceMinus :
        ‖gradient U (qproj z) - γ • pproj z‖ ≤ Cforce + |γ| * Cp := by
      calc
        ‖gradient U (qproj z) - γ • pproj z‖ ≤
            ‖gradient U (qproj z)‖ + ‖γ • pproj z‖ := norm_sub_le _ _
        _ = ‖gradient U (qproj z)‖ + |γ| * ‖pproj z‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hγ]
        _ ≤ Cforce + |γ| * Cp := by gcongr
    have hsecondPlus :
        ‖inner ℝ (gradient U (qproj z) + γ • pproj z) (GKEK.gradP ψ z)‖ ≤
          (Cforce + |γ| * Cp) * Cgp := by
      calc
        ‖inner ℝ (gradient U (qproj z) + γ • pproj z) (GKEK.gradP ψ z)‖ ≤
            ‖gradient U (qproj z) + γ • pproj z‖ * ‖GKEK.gradP ψ z‖ := by
              rw [Real.norm_eq_abs]
              exact abs_real_inner_le_norm _ _
        _ ≤ (Cforce + |γ| * Cp) * Cgp :=
          mul_le_mul hforcePlus hgp (norm_nonneg _) (by positivity)
    have hsecondMinus :
        ‖inner ℝ (gradient U (qproj z) - γ • pproj z) (GKEK.gradP ψ z)‖ ≤
          (Cforce + |γ| * Cp) * Cgp := by
      calc
        ‖inner ℝ (gradient U (qproj z) - γ • pproj z) (GKEK.gradP ψ z)‖ ≤
            ‖gradient U (qproj z) - γ • pproj z‖ * ‖GKEK.gradP ψ z‖ := by
              rw [Real.norm_eq_abs]
              exact abs_real_inner_le_norm _ _
        _ ≤ (Cforce + |γ| * Cp) * Cgp :=
          mul_le_mul hforceMinus hgp (norm_nonneg _) (by positivity)
    have hscalar : ‖γ * (d : ℝ) * ψ z‖ ≤ |γ| * (d : ℝ) * Cψ := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos hγ, abs_of_nonneg (show 0 ≤ (d : ℝ) by positivity)]
      exact mul_le_mul_of_nonneg_left hψ' (by positivity)
    have hlaplacian : ‖γ * ε * GKEK.lapP ψ z‖ ≤ |γ| * |ε| * Clap := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hγ, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left hlap (by positivity)
    have htermsForward :
        ‖-inner ℝ (pproj z) (GKEK.gradQ ψ z) +
          inner ℝ (gradient U (qproj z) + γ • pproj z) (GKEK.gradP ψ z) +
          γ * (d : ℝ) * ψ z + γ * ε * GKEK.lapP ψ z‖ ≤ C := by
      calc
        _ ≤ ‖inner ℝ (pproj z) (GKEK.gradQ ψ z)‖ +
            ‖inner ℝ (gradient U (qproj z) + γ • pproj z) (GKEK.gradP ψ z)‖ +
            ‖γ * (d : ℝ) * ψ z‖ + ‖γ * ε * GKEK.lapP ψ z‖ := by
          simpa only [norm_neg] using thermalStationary_norm_add_four
            (-(inner ℝ (pproj z) (GKEK.gradQ ψ z)))
            (inner ℝ (gradient U (qproj z) + γ • pproj z) (GKEK.gradP ψ z))
            (γ * (d : ℝ) * ψ z) (γ * ε * GKEK.lapP ψ z)
        _ ≤ C := by
          dsimp [C]
          simpa only [Real.norm_eq_abs, add_assoc] using
            add_le_add (add_le_add hfirst hsecondPlus)
              (add_le_add hscalar hlaplacian)
    have htermsAdjoint :
        ‖inner ℝ (pproj z) (GKEK.gradQ ψ z) -
          inner ℝ (gradient U (qproj z) - γ • pproj z) (GKEK.gradP ψ z) +
          γ * (d : ℝ) * ψ z + γ * ε * GKEK.lapP ψ z‖ ≤ C := by
      calc
        _ ≤ ‖inner ℝ (pproj z) (GKEK.gradQ ψ z)‖ +
            ‖inner ℝ (gradient U (qproj z) - γ • pproj z) (GKEK.gradP ψ z)‖ +
            ‖γ * (d : ℝ) * ψ z‖ + ‖γ * ε * GKEK.lapP ψ z‖ :=
          by
            simpa only [sub_eq_add_neg, norm_neg] using
              thermalStationary_norm_add_four
                (inner ℝ (pproj z) (GKEK.gradQ ψ z))
                (-(inner ℝ (gradient U (qproj z) - γ • pproj z) (GKEK.gradP ψ z)))
                (γ * (d : ℝ) * ψ z) (γ * ε * GKEK.lapP ψ z)
        _ ≤ C := by
          dsimp [C]
          simpa only [Real.norm_eq_abs, add_assoc] using
            add_le_add (add_le_add hfirst hsecondMinus)
              (add_le_add hscalar hlaplacian)
    cases direction with
    | forward =>
        simpa only [GKEK.spacetimeLebesgueAdjointFor] using htermsForward
    | adjoint =>
        simpa only [GKEK.spacetimeLebesgueAdjointFor] using htermsAdjoint
  have hforceMeas :
      Measurable (fun z : ℝ × GKEK.Phase d => gradient U z.2.q) := by
    exact (TauCeti.measurable_gradient U).comp hqproj.measurable
  have hpMeas : Measurable (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    simpa [pproj] using hpproj.measurable
  have hψMeas : Measurable ψ := hψ.continuous.measurable
  have hderivMeas := GKEK.Internal.Wells.thermal_test_derivatives ψ hψ
  have hgradQMeas : Measurable (GKEK.gradQ ψ) :=
    hderivMeas.2.1.1.continuous.measurable
  have hgradPMeas : Measurable (GKEK.gradP ψ) :=
    hderivMeas.2.2.1.1.continuous.measurable
  have hlapMeas : Measurable (GKEK.lapP ψ) := hderivMeas.2.2.2.1.measurable
  have hmeas : Measurable
      (GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ) := by
    cases direction with
    | forward =>
        change Measurable (fun z : ℝ × GKEK.Phase d =>
          -inner ℝ z.2.p (GKEK.gradQ ψ z) +
            inner ℝ (gradient U z.2.q + γ • z.2.p) (GKEK.gradP ψ z) +
            γ * (d : ℝ) * ψ z + γ * ε * GKEK.lapP ψ z)
        fun_prop
    | adjoint =>
        change Measurable (fun z : ℝ × GKEK.Phase d =>
          inner ℝ z.2.p (GKEK.gradQ ψ z) -
            inner ℝ (gradient U z.2.q - γ • z.2.p) (GKEK.gradP ψ z) +
            γ * (d : ℝ) * ψ z + γ * ε * GKEK.lapP ψ z)
        fun_prop
  have hstrong : AEStronglyMeasurable
      (GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ)
      (volume.restrict S) := hmeas.aestronglyMeasurable
  letI instThermalStationaryAdjointFinite : IsFiniteMeasure (volume.restrict S) := by
    refine ⟨?_⟩
    simpa using hS.measure_lt_top
  have hboundAE : ∀ᵐ z ∂(volume.restrict S),
      ‖GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ z‖ ≤ C := by
    filter_upwards [ae_restrict_mem hS.measurableSet] with z hz
    exact hbound z hz
  exact MeasureTheory.memLp_top_of_bound hstrong C hboundAE

private theorem thermalStationary_sliceAdjoint {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (γ ε t : ℝ) (ψ : ℝ × GKEK.Phase d → ℝ) (x : GKEK.Phase d) :
    GKEK.phaseLebesgueAdjointFor direction U γ ε (fun y => ψ (t, y)) x =
      GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ (t, x) := by
  cases direction <;> rfl

/-- **A step in the proof of equation (eq:thermal-rescaled).** Smooth compactly supported
time--phase tests have smooth compactly supported phase slices, and their stationary pairings
disintegrate into the corresponding time slices. -/
theorem thermal_stationary_test_slices {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (hU : LocallyLipschitz U) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (w g : GKEK.Phase d → ℝ) (hw : GKEK.LocallyMemLpOn volume D w)
    (hg : GKEK.LocallyEssentiallyBoundedOn volume D g)
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hψD : tsupport ψ ⊆ (Set.univ : Set ℝ) ×ˢ D) :
    let lhs : ℝ → ℝ := fun t =>
      ∫ x in D, w x * (-GKEK.phaseLebesgueAdjointFor direction U γ ε
        (fun y => ψ (t, y)) x) ∂volume
    let rhs : ℝ → ℝ := fun t => ∫ x in D, g x * ψ (t, x) ∂volume
    (∀ t, GKEK.IsPhaseTest (fun x => ψ (t, x)) ∧
      tsupport (fun x => ψ (t, x)) ⊆ D) ∧
    Integrable lhs ∧ Integrable rhs ∧
    (∫ z in (Set.univ : Set ℝ) ×ˢ D,
      w z.2 * (-GKEK.dT ψ z - GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ z)
        ∂(volume.prod volume)) = (∫ t, lhs t) ∧
    (∫ z in (Set.univ : Set ℝ) ×ˢ D, g z.2 * ψ z ∂(volume.prod volume)) =
      (∫ t, rhs t) := by
  classical
  let T : Set ℝ := Prod.fst '' tsupport ψ
  let P : Set (GKEK.Phase d) := Prod.snd '' tsupport ψ
  let S : Set (ℝ × GKEK.Phase d) := T ×ˢ P
  let E : Set (ℝ × GKEK.Phase d) := (Set.univ : Set ℝ) ×ˢ D
  let μT : Measure ℝ := volume.restrict T
  let μP : Measure (GKEK.Phase d) := volume.restrict P
  let μTP : Measure (ℝ × GKEK.Phase d) := μT.prod μP
  have hμTP_eq : μTP = (volume.prod volume).restrict S := by
    dsimp [μTP, μT, μP, S]
    rw [Measure.prod_restrict]
  let fOp : ℝ × GKEK.Phase d → ℝ := fun z =>
    w z.2 * (-GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ z)
  let fDt : ℝ × GKEK.Phase d → ℝ := fun z => w z.2 * (-GKEK.dT ψ z)
  let fMain : ℝ × GKEK.Phase d → ℝ := fun z =>
    w z.2 * (-GKEK.dT ψ z - GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ z)
  let fSource : ℝ × GKEK.Phase d → ℝ := fun z => g z.2 * ψ z
  let lhs : ℝ → ℝ := fun t =>
    ∫ x in D, w x * (-GKEK.phaseLebesgueAdjointFor direction U γ ε
      (fun y => ψ (t, y)) x) ∂volume
  let rhs : ℝ → ℝ := fun t => ∫ x in D, g x * ψ (t, x) ∂volume
  have hψcompact : IsCompact (tsupport ψ) := hψ.2
  have hTcompact : IsCompact T := hψcompact.image continuous_fst
  have hPcompact : IsCompact P := hψcompact.image continuous_snd
  have hPD : P ⊆ D := by
    rintro x ⟨z, hz, rfl⟩
    exact (hψD hz).2
  have hScompact : IsCompact S := hTcompact.prod hPcompact
  have hSE : S ⊆ E := by
    rintro z ⟨_, hx⟩
    exact ⟨Set.mem_univ _, hPD hx⟩
  letI instThermalStationarySlicesFiniteT : IsFiniteMeasure μT := by
    refine ⟨?_⟩
    simpa [μT] using hTcompact.measure_lt_top
  letI instThermalStationarySlicesFiniteP : IsFiniteMeasure μP := by
    refine ⟨?_⟩
    simpa [μP] using hPcompact.measure_lt_top
  letI instThermalStationarySlicesFiniteTP : IsFiniteMeasure μTP := by
    infer_instance
  have hderivs := GKEK.Internal.Wells.thermal_test_derivatives ψ hψ.1
  have hsliceSmooth (t : ℝ) : ContDiff ℝ ∞ (fun x : GKEK.Phase d => ψ (t, x)) := by
    apply hψ.1.comp
    fun_prop
  have hsliceSupport (t : ℝ) :
      tsupport (fun x : GKEK.Phase d => ψ (t, x)) ⊆ P := by
    intro x hx
    have htx : (t, x) ∈ tsupport ψ :=
      tsupport_comp_subset_preimage (f := fun x : GKEK.Phase d => (t, x)) ψ
        (by fun_prop) hx
    exact ⟨(t, x), htx, rfl⟩
  have hsliceTest (t : ℝ) :
      GKEK.IsPhaseTest (fun x : GKEK.Phase d => ψ (t, x)) := by
    constructor
    · exact hsliceSmooth t
    · change IsCompact (tsupport (fun x : GKEK.Phase d => ψ (t, x)))
      exact IsCompact.of_isClosed_subset hPcompact (isClosed_tsupport _)
        (hsliceSupport t)
  have hzeroOperator : ∀ z, z ∉ tsupport ψ →
      GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ z = 0 := by
    intro z hz
    have hψz : ψ z = 0 := by
      by_contra hne
      exact hz (subset_tsupport ψ (Function.mem_support.mpr hne))
    have hqz : GKEK.gradQ ψ z = 0 := by
      by_contra hne
      exact hz (hderivs.2.1.2
        (subset_tsupport _ (Function.mem_support.mpr hne)))
    have hpz : GKEK.gradP ψ z = 0 := by
      by_contra hne
      exact hz (hderivs.2.2.1.2
        (subset_tsupport _ (Function.mem_support.mpr hne)))
    have hlapz : GKEK.lapP ψ z = 0 := by
      by_contra hne
      exact hz (hderivs.2.2.2.2
        (subset_tsupport _ (Function.mem_support.mpr hne)))
    cases direction <;>
      simp [GKEK.spacetimeLebesgueAdjointFor, hψz, hqz, hpz, hlapz]
  have hzeroOperatorOutsideS : ∀ z, z ∉ S → fOp z = 0 := by
    intro z hz
    have hzψ : z ∉ tsupport ψ := by
      intro hzψ
      apply hz
      exact ⟨⟨z, hzψ, rfl⟩, ⟨z, hzψ, rfl⟩⟩
    simp [fOp, hzeroOperator z hzψ]
  have hzeroOperatorOutsideE : ∀ z, z ∉ E → fOp z = 0 := by
    intro z hz
    have hzψ : z ∉ tsupport ψ := fun hzψ => hz (hψD hzψ)
    simp [fOp, hzeroOperator z hzψ]
  have hzeroSourceOutsideS : ∀ z, z ∉ S → fSource z = 0 := by
    intro z hz
    have hzψ : z ∉ tsupport ψ := by
      intro hzψ
      apply hz
      exact ⟨⟨z, hzψ, rfl⟩, ⟨z, hzψ, rfl⟩⟩
    have hψz : ψ z = 0 := by
      by_contra hne
      exact hzψ (subset_tsupport ψ (Function.mem_support.mpr hne))
    simp [fSource, hψz]
  have hzeroSourceOutsideE : ∀ z, z ∉ E → fSource z = 0 := by
    intro z hz
    have hzψ : z ∉ tsupport ψ := fun hzψ => hz (hψD hzψ)
    have hψz : ψ z = 0 := by
      by_contra hne
      exact hzψ (subset_tsupport ψ (Function.mem_support.mpr hne))
    simp [fSource, hψz]
  have hzeroSpatialOutsideP : ∀ t x, x ∉ P →
      GKEK.phaseLebesgueAdjointFor direction U γ ε
        (fun y => ψ (t, y)) x = 0 := by
    intro t x hx
    have htx : (t, x) ∉ tsupport ψ := by
      intro htx
      exact hx ⟨(t, x), htx, rfl⟩
    rw [thermalStationary_sliceAdjoint]
    exact hzeroOperator (t, x) htx
  have hzeroSpatialOutsideD : ∀ t x, x ∉ D →
      w x * (-GKEK.phaseLebesgueAdjointFor direction U γ ε
        (fun y => ψ (t, y)) x) = 0 := by
    intro t x hx
    have hxP : x ∉ P := fun hxP => hx (hPD hxP)
    simp [hzeroSpatialOutsideP t x hxP]
  have hsliceAdjointIntegral (t : ℝ) :
      lhs t = ∫ x, fOp (t, x) ∂μP := by
    calc
      lhs t = ∫ x in D, w x * (-GKEK.phaseLebesgueAdjointFor direction U γ ε
          (fun y => ψ (t, y)) x) ∂volume := rfl
      _ = ∫ x, w x * (-GKEK.phaseLebesgueAdjointFor direction U γ ε
          (fun y => ψ (t, y)) x) ∂volume :=
        setIntegral_eq_integral_of_forall_compl_eq_zero (hzeroSpatialOutsideD t)
      _ = ∫ x in P, w x * (-GKEK.phaseLebesgueAdjointFor direction U γ ε
          (fun y => ψ (t, y)) x) ∂volume := by
        symm
        exact setIntegral_eq_integral_of_forall_compl_eq_zero (by
          intro x hx
          simp [hzeroSpatialOutsideP t x hx])
      _ = ∫ x, fOp (t, x) ∂μP := by
        change ∫ x, w x * (-GKEK.phaseLebesgueAdjointFor direction U γ ε
          (fun y => ψ (t, y)) x) ∂(volume.restrict P) =
          ∫ x, w x * (-GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ (t, x))
            ∂(volume.restrict P)
        congr 1
  have hsliceSourceIntegral (t : ℝ) :
      rhs t = ∫ x, fSource (t, x) ∂μP := by
    have hzeroOutsideD : ∀ x, x ∉ D → g x * ψ (t, x) = 0 := by
      intro x hx
      have hxP : x ∉ P := fun hxP => hx (hPD hxP)
      have htx : (t, x) ∉ tsupport ψ := fun htx => hxP ⟨(t, x), htx, rfl⟩
      have hψz : ψ (t, x) = 0 := by
        by_contra hne
        exact htx (subset_tsupport ψ (Function.mem_support.mpr hne))
      simp [hψz]
    have hzeroOutsideP : ∀ x, x ∉ P → g x * ψ (t, x) = 0 := by
      intro x hx
      have htx : (t, x) ∉ tsupport ψ := fun htx => hx ⟨(t, x), htx, rfl⟩
      have hψz : ψ (t, x) = 0 := by
        by_contra hne
        exact htx (subset_tsupport ψ (Function.mem_support.mpr hne))
      simp [hψz]
    calc
      rhs t = ∫ x in D, g x * ψ (t, x) ∂volume := rfl
      _ = ∫ x, g x * ψ (t, x) ∂volume :=
        setIntegral_eq_integral_of_forall_compl_eq_zero hzeroOutsideD
      _ = ∫ x in P, g x * ψ (t, x) ∂volume := by
        symm
        exact setIntegral_eq_integral_of_forall_compl_eq_zero hzeroOutsideP
      _ = ∫ x, fSource (t, x) ∂μP := by
        change ∫ x, g x * ψ (t, x) ∂(volume.restrict P) =
          ∫ x, g x * ψ (t, x) ∂(volume.restrict P)
        rfl
  have hzeroLhsOutsideT : ∀ t, t ∉ T → lhs t = 0 := by
    intro t ht
    have hzero x : GKEK.phaseLebesgueAdjointFor direction U γ ε
        (fun y => ψ (t, y)) x = 0 := by
      rw [thermalStationary_sliceAdjoint]
      apply hzeroOperator
      intro htx
      exact ht ⟨(t, x), htx, rfl⟩
    simp [lhs, hzero]
  have hzeroRhsOutsideT : ∀ t, t ∉ T → rhs t = 0 := by
    intro t ht
    have hψzero (x : GKEK.Phase d) : ψ (t, x) = 0 := by
      by_contra hne
      apply ht
      exact ⟨(t, x), subset_tsupport ψ (Function.mem_support.mpr hne), rfl⟩
    simp [rhs, hψzero]
  have hOpTop := thermalStationary_spacetimeAdjointMemLp U hU γ ε hγ hε direction
    ψ hψ.1 S hScompact
  have hOpTopTP : MemLp (GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ)
      ⊤ μTP := by
    change MemLp (GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ)
      ⊤ ((volume.restrict T).prod (volume.restrict P))
    rw [Measure.prod_restrict]
    exact hOpTop
  have hwP : MemLp w (2 : ℝ≥0∞) μP := hw P hPcompact hPD
  have hwTP : MemLp (fun z : ℝ × GKEK.Phase d => w z.2)
      (2 : ℝ≥0∞) μTP := hwP.comp_snd μT
  have hFopLp : MemLp fOp (2 : ℝ≥0∞) μTP := by
    change MemLp (fun z => w z.2 *
      (-GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ z))
      (2 : ℝ≥0∞) μTP
    exact hwTP.mul hOpTopTP.neg
  have hFopInt : Integrable fOp μTP := by
    exact hFopLp.integrable (by norm_num)
  have hgP : MemLp g ⊤ μP := by
    simpa [GKEK.EssentiallyBoundedOn] using hg P hPcompact hPD
  have hgTP : MemLp (fun z : ℝ × GKEK.Phase d => g z.2) ⊤ μTP :=
    hgP.comp_snd μT
  obtain ⟨Cψ0, hψ0⟩ := hScompact.exists_bound_of_continuousOn
    hψ.1.continuous.continuousOn
  let Cψ : ℝ := max Cψ0 0
  have hψBound : ∀ z ∈ S, ‖ψ z‖ ≤ Cψ := by
    intro z hz
    exact (hψ0 z hz).trans (le_max_left _ _)
  have hψBoundAE : ∀ᵐ z ∂μTP, ‖ψ z‖ ≤ Cψ := by
    change ∀ᵐ z ∂((volume.restrict T).prod (volume.restrict P)), ‖ψ z‖ ≤ Cψ
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem hScompact.measurableSet] with z hz
    exact hψBound z hz
  have hψBoundAES : ∀ᵐ z ∂((volume.prod volume).restrict S), ‖ψ z‖ ≤ Cψ := by
    rw [← hμTP_eq]
    exact hψBoundAE
  have hψTopTP : MemLp ψ ⊤ μTP := by
    rw [hμTP_eq]
    exact MeasureTheory.memLp_top_of_bound
      hψ.1.continuous.measurable.aestronglyMeasurable Cψ hψBoundAES
  have hFSourceLp : MemLp fSource ⊤ μTP := by
    change MemLp (fun z => g z.2 * ψ z) ⊤ μTP
    exact hgTP.mul hψTopTP
  have hFSourceInt : Integrable fSource μTP := by
    exact hFSourceLp.integrable (by norm_num)
  have hOpOnS : IntegrableOn fOp S (volume.prod volume) := by
    change Integrable fOp ((volume.prod volume).restrict S)
    rw [← Measure.prod_restrict]
    exact hFopInt
  have hOpFull : Integrable fOp (volume.prod volume) :=
    hOpOnS.integrable_of_forall_notMem_eq_zero hzeroOperatorOutsideS
  have hSourceOnS : IntegrableOn fSource S (volume.prod volume) := by
    change Integrable fSource ((volume.prod volume).restrict S)
    rw [← Measure.prod_restrict]
    exact hFSourceInt
  have hSourceFull : Integrable fSource (volume.prod volume) :=
    hSourceOnS.integrable_of_forall_notMem_eq_zero hzeroSourceOutsideS
  have hLhsT : Integrable lhs μT := by
    convert hFopInt.integral_prod_left using 1
    funext t
    exact hsliceAdjointIntegral t
  have hLhsOnT : IntegrableOn lhs T volume := by
    exact hLhsT
  have hLhs : Integrable lhs volume :=
    hLhsOnT.integrable_of_forall_notMem_eq_zero hzeroLhsOutsideT
  have hRhsT : Integrable rhs μT := by
    convert hFSourceInt.integral_prod_left using 1
    funext t
    exact hsliceSourceIntegral t
  have hRhsOnT : IntegrableOn rhs T volume := by
    exact hRhsT
  have hRhs : Integrable rhs volume :=
    hRhsOnT.integrable_of_forall_notMem_eq_zero hzeroRhsOutsideT
  have hLhsIntegral : (∫ t, lhs t ∂volume) = ∫ z, fOp z ∂μTP := by
    calc
      (∫ t, lhs t ∂volume) = ∫ t, lhs t ∂μT := by
        calc
          _ = ∫ t in T, lhs t ∂volume := by
            symm
            exact setIntegral_eq_integral_of_forall_compl_eq_zero hzeroLhsOutsideT
          _ = _ := rfl
      _ = ∫ t, ∫ x, fOp (t, x) ∂μP ∂μT := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall hsliceAdjointIntegral
      _ = ∫ z, fOp z ∂μTP := (integral_prod fOp hFopInt).symm
  have hRhsIntegral : (∫ t, rhs t ∂volume) = ∫ z, fSource z ∂μTP := by
    calc
      (∫ t, rhs t ∂volume) = ∫ t, rhs t ∂μT := by
        calc
          _ = ∫ t in T, rhs t ∂volume := by
            symm
            exact setIntegral_eq_integral_of_forall_compl_eq_zero hzeroRhsOutsideT
          _ = _ := rfl
      _ = ∫ t, ∫ x, fSource (t, x) ∂μP ∂μT := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall hsliceSourceIntegral
      _ = ∫ z, fSource z ∂μTP := (integral_prod fSource hFSourceInt).symm
  have hOpSetProduct : (∫ z in S, fOp z ∂(volume.prod volume)) =
      (∫ z, fOp z ∂μTP) := by
    rw [← Measure.prod_restrict]
  have hSourceSetProduct : (∫ z in S, fSource z ∂(volume.prod volume)) =
      (∫ z, fSource z ∂μTP) := by
    rw [← Measure.prod_restrict]
  have hOpEProduct : (∫ z in E, fOp z ∂(volume.prod volume)) =
      (∫ z, fOp z ∂μTP) := by
    calc
      (∫ z in E, fOp z ∂(volume.prod volume)) =
          ∫ z, fOp z ∂(volume.prod volume) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero hzeroOperatorOutsideE
      _ = ∫ z in S, fOp z ∂(volume.prod volume) := by
        symm
        exact setIntegral_eq_integral_of_forall_compl_eq_zero hzeroOperatorOutsideS
      _ = ∫ z, fOp z ∂μTP := hOpSetProduct
  have hSourceEProduct : (∫ z in E, fSource z ∂(volume.prod volume)) =
      (∫ z, fSource z ∂μTP) := by
    calc
      (∫ z in E, fSource z ∂(volume.prod volume)) =
          ∫ z, fSource z ∂(volume.prod volume) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero hzeroSourceOutsideE
      _ = ∫ z in S, fSource z ∂(volume.prod volume) := by
        symm
        exact setIntegral_eq_integral_of_forall_compl_eq_zero hzeroSourceOutsideS
      _ = ∫ z, fSource z ∂μTP := hSourceSetProduct
  have hTime := GKEK.Internal.Wells.thermal_stationary_test_time
    D hD w hw ψ hψ hψD
  have hDtNegInt : (∫ z in E, fDt z ∂(volume.prod volume)) = 0 := by
    calc
      (∫ z in E, fDt z ∂(volume.prod volume)) =
          ∫ z in E, -(w z.2 * GKEK.dT ψ z) ∂(volume.prod volume) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (by intro z; simp [fDt, mul_neg])
      _ = -∫ z in E, w z.2 * GKEK.dT ψ z ∂(volume.prod volume) := by
        rw [integral_neg]
      _ = 0 := by rw [hTime.2]; simp
  have hDtNegIntable : IntegrableOn fDt E (volume.prod volume) := by
    simpa [fDt, mul_neg] using hTime.1.neg
  have hMainSplit : (∫ z in E, fMain z ∂(volume.prod volume)) =
      (∫ z in E, fDt z ∂(volume.prod volume)) +
        (∫ z in E, fOp z ∂(volume.prod volume)) := by
    have hEq : fMain = fun z => fDt z + fOp z := by
      funext z
      simp [fMain, fDt, fOp]
      ring
    rw [hEq, integral_add hDtNegIntable hOpFull.integrableOn]
  have hMainProduct : (∫ z in E, fMain z ∂(volume.prod volume)) =
      (∫ z, fOp z ∂μTP) := by
    rw [hMainSplit, hDtNegInt, hOpEProduct]
    ring
  refine ⟨?_, hLhs, hRhs, ?_, hSourceEProduct.trans hRhsIntegral.symm⟩
  · intro t
    exact ⟨hsliceTest t, (hsliceSupport t).trans hPD⟩
  · exact hMainProduct.trans hLhsIntegral.symm

end GKEK.Internal.Wells

end
