/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.WeakSolutions
public import GeometricKineticEK.Frozen.Defs.projQ
import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution.CompactForceBound
import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution.StationaryCompactFubini
import GeometricKineticEK.Helper.Wells.EqThermalRescaled.TestDerivatives
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Ordinary parabolic pairings for stationary functions
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace GKEK.Internal.Cauchy

private theorem cauchyStationary_norm_add_four (a b c e : ℝ) :
    ‖a + b + c + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖e‖ := by
  calc
    ‖a + b + c + e‖ ≤ ‖a + b + c‖ + ‖e‖ := norm_add_le _ _
    _ ≤ (‖a + b‖ + ‖c‖) + ‖e‖ := by
      gcongr
      exact norm_add_le _ _
    _ ≤ (‖a‖ + ‖b‖ + ‖c‖) + ‖e‖ := by
      gcongr
      exact norm_add_le _ _
    _ = ‖a‖ + ‖b‖ + ‖c‖ + ‖e‖ := by ring

private theorem cauchyStationary_sliceAdjoint {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : Pos d → ℝ)
    (γ ε t : ℝ) (ψ : ℝ × Phase d → ℝ) (x : Phase d) :
    GKEK.phaseLebesgueAdjointFor direction U γ ε (fun y => ψ (t, y)) x =
      GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ (t, x) := by
  cases direction <;> rfl

/-- The operator substitution step in the proof of Lemma (ca:lem:kinetic-local-estimates);
stationary ordinary parabolic pairings disintegrate into their phase pairings and source slices. -/
theorem ordinaryParabolicPairing_stationary_eq_integral_slices {d : ℕ}
    {I : Set ℝ} {D : Set (Phase d)} (hD : IsOpen D)
    (direction : GKEK.KineticOperatorDirection) (U : Pos d → ℝ)
    (hLip : LocallyLipschitzOn (GKEK.projQ D) U) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (w r : Phase d → ℝ)
    (hw : LocallyIntegrableOn w D volume) (hr : LocallyIntegrableOn r D volume)
    (ψ : ℝ × Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hψD : tsupport ψ ⊆ I ×ˢ D) :
    (∀ t : ℝ, GKEK.IsPhaseTest (fun x => ψ (t, x)) ∧
      tsupport (fun x => ψ (t, x)) ⊆ D) ∧
    IntegrableOn
      (fun t => GKEK.OrdinaryPhaseTestPairing direction D U γ ε w
        (fun x => ψ (t, x))) I volume ∧
    IntegrableOn (fun t => ∫ x in D, r x * ψ (t, x) ∂volume) I volume ∧
    GKEK.OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε
      (fun z => w z.2) ψ =
      (∫ t in I, GKEK.OrdinaryPhaseTestPairing direction D U γ ε w
        (fun x => ψ (t, x)) ∂volume) ∧
    (∫ z in I ×ˢ D, r z.2 * ψ z ∂(volume.prod volume)) =
      ∫ t in I, (∫ x in D, r x * ψ (t, x) ∂volume) ∂volume := by
  classical
  let K : Set (ℝ × Phase d) := tsupport ψ
  let T : Set ℝ := Prod.fst '' K
  let P : Set (Phase d) := Prod.snd '' K
  let qproj : ℝ × Phase d → Pos d := fun z => z.2.q
  let pproj : ℝ × Phase d → Pos d := fun z => z.2.p
  let aOp : ℝ × Phase d → ℝ := fun z =>
    -GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ z
  let aDt : ℝ × Phase d → ℝ := fun z => -GKEK.dT ψ z
  let fOp : ℝ × Phase d → ℝ := fun z => w z.2 * aOp z
  let fDt : ℝ × Phase d → ℝ := fun z => w z.2 * aDt z
  -- Compact support geometry and admissibility of the time slices.
  have hK : IsCompact K := hψ.2
  have hTcompact : IsCompact T := hK.image continuous_fst
  have hPcompact : IsCompact P := hK.image continuous_snd
  have hPD : P ⊆ D := by
    rintro x ⟨z, hz, rfl⟩
    exact (hψD hz).2
  have hKD : K ⊆ I ×ˢ D := hψD
  -- Each smooth slice is compactly supported in the spatial domain.
  have hslice (t : ℝ) :
      GKEK.IsPhaseTest (fun x => ψ (t, x)) ∧
        tsupport (fun x => ψ (t, x)) ⊆ D := by
    have hsliceSmooth : ContDiff ℝ ∞ (fun x : Phase d => ψ (t, x)) := by
      exact hψ.1.comp (by fun_prop)
    have hsliceSupport : tsupport (fun x : Phase d => ψ (t, x)) ⊆ P := by
      intro x hx
      have htx : (t, x) ∈ K :=
        tsupport_comp_subset_preimage (f := fun x : Phase d => (t, x)) ψ
          (by fun_prop) hx
      exact ⟨(t, x), htx, rfl⟩
    constructor
    · constructor
      · exact hsliceSmooth
      · change IsCompact (tsupport (fun x : Phase d => ψ (t, x)))
        exact IsCompact.of_isClosed_subset hPcompact (isClosed_tsupport _) hsliceSupport
    · intro x hx
      have htx : (t, x) ∈ K :=
        tsupport_comp_subset_preimage (f := fun x : Phase d => (t, x)) ψ
          (by fun_prop) hx
      exact (hψD htx).2
  -- The frozen derivatives vanish away from the test support.
  have hderivs := GKEK.Internal.Wells.thermal_test_derivatives ψ hψ.1
  have hzeroψ (z : ℝ × Phase d) (hz : z ∉ K) : ψ z = 0 := by
    by_contra hne
    exact hz (subset_tsupport ψ (Function.mem_support.mpr hne))
  have hzeroD (z : ℝ × Phase d) (hz : z ∉ K) : GKEK.dT ψ z = 0 := by
    by_contra hne
    exact hz (hderivs.1.2 (subset_tsupport _ (Function.mem_support.mpr hne)))
  have hzeroOp (z : ℝ × Phase d) (hz : z ∉ K) : aOp z = 0 := by
    have hψz := hzeroψ z hz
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
      simp [aOp, GKEK.spacetimeLebesgueAdjointFor, hψz, hqz, hpz, hlapz]
  -- The local Lipschitz guard bounds the force on the projected compact support.
  have hqcont : Continuous qproj := by
    change Continuous (fun z : ℝ × Phase d => (WithLp.homeomorphProd
      (2 : ℝ≥0∞) (Pos d) (Pos d) z.2).1)
    fun_prop
  have hpcont : Continuous pproj := by
    change Continuous (fun z : ℝ × Phase d => (WithLp.homeomorphProd
      (2 : ℝ≥0∞) (Pos d) (Pos d) z.2).2)
    fun_prop
  let Kq : Set (Pos d) := qproj '' K
  have hKq : IsCompact Kq := hK.image hqcont
  have hqOpen : IsOpenMap (Phase.q : Phase d → Pos d) := by
    change IsOpenMap
      (Prod.fst ∘ (WithLp.homeomorphProd (2 : ℝ≥0∞) (Pos d) (Pos d)))
    exact IsOpenMap.comp isOpenMap_fst
      (WithLp.homeomorphProd (2 : ℝ≥0∞) (Pos d) (Pos d)).isOpenMap
  have hprojOpen : IsOpen (GKEK.projQ D) := by
    dsimp [GKEK.projQ]
    exact hqOpen D hD
  have hKqD : Kq ⊆ GKEK.projQ D := by
    rintro q ⟨z, hz, rfl⟩
    exact ⟨z.2, (hKD hz).2, rfl⟩
  obtain ⟨CforceNN, hforce⟩ :=
    GKEK.Internal.Cauchy.exists_norm_gradient_le_on_compact U
      (GKEK.projQ D) Kq hprojOpen hKq hKqD hLip
  let Cforce : ℝ := CforceNN
  have hCforce : 0 ≤ Cforce := CforceNN.2
  have hforceBound : ∀ z ∈ K, ‖gradient U z.2.q‖ ≤ Cforce := by
    intro z hz
    exact hforce z.2.q ⟨z, hz, rfl⟩
  -- Compactness bounds the remaining smooth factors in the adjoint operator.
  obtain ⟨Cp0, hp0⟩ := hK.exists_bound_of_continuousOn hpcont.continuousOn
  obtain ⟨Cq0, hq0⟩ := hK.exists_bound_of_continuousOn
    hderivs.2.1.1.continuous.continuousOn
  obtain ⟨Cgp0, hgp0⟩ := hK.exists_bound_of_continuousOn
    hderivs.2.2.1.1.continuous.continuousOn
  obtain ⟨Cψ0, hψ0⟩ := hK.exists_bound_of_continuousOn
    hψ.1.continuous.continuousOn
  obtain ⟨Clap0, hlap0⟩ := hK.exists_bound_of_continuousOn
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
  have hpBound : ∀ z ∈ K, ‖pproj z‖ ≤ Cp := by
    intro z hz
    exact (hp0 z hz).trans (le_max_left _ _)
  have hqBound : ∀ z ∈ K, ‖GKEK.gradQ ψ z‖ ≤ Cq := by
    intro z hz
    exact (hq0 z hz).trans (le_max_left _ _)
  have hgpBound : ∀ z ∈ K, ‖GKEK.gradP ψ z‖ ≤ Cgp := by
    intro z hz
    exact (hgp0 z hz).trans (le_max_left _ _)
  have hψBound : ∀ z ∈ K, ‖ψ z‖ ≤ Cψ := by
    intro z hz
    exact (hψ0 z hz).trans (le_max_left _ _)
  have hlapBound : ∀ z ∈ K, ‖GKEK.lapP ψ z‖ ≤ Clap := by
    intro z hz
    exact (hlap0 z hz).trans (le_max_left _ _)
  -- A uniform bound makes the locally integrable stationary factor usable in Fubini.
  let COp : ℝ := Cp * Cq + (Cforce + |γ| * Cp) * Cgp +
    |γ| * (d : ℝ) * Cψ + |γ| * |ε| * Clap
  have hCOp : 0 ≤ COp := by positivity
  have hOpBound : ∀ z ∈ K, ‖aOp z‖ ≤ COp := by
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
        ‖gradient U z.2.q + γ • pproj z‖ ≤ Cforce + |γ| * Cp := by
      calc
        ‖gradient U z.2.q + γ • pproj z‖ ≤
            ‖gradient U z.2.q‖ + ‖γ • pproj z‖ := norm_add_le _ _
        _ = ‖gradient U z.2.q‖ + |γ| * ‖pproj z‖ := by
          rw [norm_smul, Real.norm_eq_abs]
        _ ≤ Cforce + |γ| * Cp := by
          gcongr
    have hforceMinus :
        ‖gradient U z.2.q - γ • pproj z‖ ≤ Cforce + |γ| * Cp := by
      calc
        ‖gradient U z.2.q - γ • pproj z‖ ≤
            ‖gradient U z.2.q‖ + ‖γ • pproj z‖ := norm_sub_le _ _
        _ = ‖gradient U z.2.q‖ + |γ| * ‖pproj z‖ := by
          rw [norm_smul, Real.norm_eq_abs]
        _ ≤ Cforce + |γ| * Cp := by
          gcongr
    have hsecondPlus :
        ‖inner ℝ (gradient U z.2.q + γ • pproj z) (GKEK.gradP ψ z)‖ ≤
          (Cforce + |γ| * Cp) * Cgp := by
      calc
        ‖inner ℝ (gradient U z.2.q + γ • pproj z) (GKEK.gradP ψ z)‖ ≤
            ‖gradient U z.2.q + γ • pproj z‖ * ‖GKEK.gradP ψ z‖ := by
          rw [Real.norm_eq_abs]
          exact abs_real_inner_le_norm _ _
        _ ≤ (Cforce + |γ| * Cp) * Cgp :=
          mul_le_mul hforcePlus hgp (norm_nonneg _) (by positivity)
    have hsecondMinus :
        ‖inner ℝ (gradient U z.2.q - γ • pproj z) (GKEK.gradP ψ z)‖ ≤
          (Cforce + |γ| * Cp) * Cgp := by
      calc
        ‖inner ℝ (gradient U z.2.q - γ • pproj z) (GKEK.gradP ψ z)‖ ≤
            ‖gradient U z.2.q - γ • pproj z‖ * ‖GKEK.gradP ψ z‖ := by
          rw [Real.norm_eq_abs]
          exact abs_real_inner_le_norm _ _
        _ ≤ (Cforce + |γ| * Cp) * Cgp :=
          mul_le_mul hforceMinus hgp (norm_nonneg _) (by positivity)
    have hscalar : ‖γ * (d : ℝ) * ψ z‖ ≤ |γ| * (d : ℝ) * Cψ := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hγ,
        abs_of_nonneg (show 0 ≤ (d : ℝ) by positivity)]
      exact mul_le_mul_of_nonneg_left hψ' (by positivity)
    have hlaplacian : ‖γ * ε * GKEK.lapP ψ z‖ ≤ |γ| * |ε| * Clap := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hγ, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left hlap (by positivity)
    have htermsForward :
        ‖-inner ℝ (pproj z) (GKEK.gradQ ψ z) +
          inner ℝ (gradient U z.2.q + γ • pproj z) (GKEK.gradP ψ z) +
          γ * (d : ℝ) * ψ z + γ * ε * GKEK.lapP ψ z‖ ≤ COp := by
      calc
        _ ≤ ‖inner ℝ (pproj z) (GKEK.gradQ ψ z)‖ +
            ‖inner ℝ (gradient U z.2.q + γ • pproj z) (GKEK.gradP ψ z)‖ +
            ‖γ * (d : ℝ) * ψ z‖ + ‖γ * ε * GKEK.lapP ψ z‖ := by
          simpa only [norm_neg] using cauchyStationary_norm_add_four
            (-(inner ℝ (pproj z) (GKEK.gradQ ψ z)))
            (inner ℝ (gradient U z.2.q + γ • pproj z) (GKEK.gradP ψ z))
            (γ * (d : ℝ) * ψ z) (γ * ε * GKEK.lapP ψ z)
        _ ≤ COp := by
          dsimp [COp]
          simpa only [Real.norm_eq_abs, add_assoc] using
            add_le_add (add_le_add hfirst hsecondPlus)
              (add_le_add hscalar hlaplacian)
    have htermsAdjoint :
        ‖inner ℝ (pproj z) (GKEK.gradQ ψ z) -
          inner ℝ (gradient U z.2.q - γ • pproj z) (GKEK.gradP ψ z) +
          γ * (d : ℝ) * ψ z + γ * ε * GKEK.lapP ψ z‖ ≤ COp := by
      calc
        _ ≤ ‖inner ℝ (pproj z) (GKEK.gradQ ψ z)‖ +
            ‖inner ℝ (gradient U z.2.q - γ • pproj z) (GKEK.gradP ψ z)‖ +
            ‖γ * (d : ℝ) * ψ z‖ + ‖γ * ε * GKEK.lapP ψ z‖ := by
          simpa only [sub_eq_add_neg, norm_neg] using
            cauchyStationary_norm_add_four
              (inner ℝ (pproj z) (GKEK.gradQ ψ z))
              (-(inner ℝ (gradient U z.2.q - γ • pproj z) (GKEK.gradP ψ z)))
              (γ * (d : ℝ) * ψ z) (γ * ε * GKEK.lapP ψ z)
        _ ≤ COp := by
          dsimp [COp]
          simpa only [Real.norm_eq_abs, add_assoc] using
            add_le_add (add_le_add hfirst hsecondMinus)
              (add_le_add hscalar hlaplacian)
    cases direction with
    | forward =>
        rw [norm_neg]
        simpa [pproj, GKEK.spacetimeLebesgueAdjointFor] using htermsForward
    | adjoint =>
        rw [norm_neg]
        simpa [pproj, GKEK.spacetimeLebesgueAdjointFor] using htermsAdjoint
  -- All multipliers are measurable, bounded, and supported in the compact test support.
  have hforceMeas : Measurable (fun z : ℝ × Phase d => gradient U z.2.q) := by
    exact (TauCeti.measurable_gradient U).comp hqcont.measurable
  have hψMeas : Measurable ψ := hψ.1.continuous.measurable
  have hpMeas : Measurable (fun z : ℝ × Phase d => z.2.p) := by
    change Measurable pproj
    exact hpcont.measurable
  have hgradQMeas : Measurable (GKEK.gradQ ψ) :=
    hderivs.2.1.1.continuous.measurable
  have hgradPMeas : Measurable (GKEK.gradP ψ) :=
    hderivs.2.2.1.1.continuous.measurable
  have hlapMeas : Measurable (GKEK.lapP ψ) := hderivs.2.2.2.1.measurable
  have hOpMeas : Measurable aOp := by
    cases direction with
    | forward =>
        change Measurable (fun z : ℝ × Phase d =>
          -(-inner ℝ z.2.p (GKEK.gradQ ψ z) +
            inner ℝ (gradient U z.2.q + γ • z.2.p) (GKEK.gradP ψ z) +
            γ * (d : ℝ) * ψ z + γ * ε * GKEK.lapP ψ z))
        fun_prop
    | adjoint =>
        change Measurable (fun z : ℝ × Phase d =>
          -(inner ℝ z.2.p (GKEK.gradQ ψ z) -
            inner ℝ (gradient U z.2.q - γ • z.2.p) (GKEK.gradP ψ z) +
            γ * (d : ℝ) * ψ z + γ * ε * GKEK.lapP ψ z))
        fun_prop
  have hDtMeas : Measurable aDt := by
    exact hderivs.1.1.continuous.measurable.neg
  obtain ⟨Cdt0, hdt0⟩ := hK.exists_bound_of_continuousOn
    hderivs.1.1.continuous.continuousOn
  let Cdt : ℝ := max Cdt0 0
  have hdtBound : ∀ z ∈ K, ‖aDt z‖ ≤ Cdt := by
    intro z hz
    calc
      ‖aDt z‖ = ‖GKEK.dT ψ z‖ := by simp [aDt]
      _ ≤ Cdt0 := hdt0 z hz
      _ ≤ Cdt := le_max_left _ _
  obtain ⟨Cψ0Bound, hψ0Bound⟩ := hK.exists_bound_of_continuousOn
    hψ.1.continuous.continuousOn
  let CψBound : ℝ := max Cψ0Bound 0
  have hψBoundK : ∀ z ∈ K, ‖ψ z‖ ≤ CψBound := by
    intro z hz
    exact (hψ0Bound z hz).trans (le_max_left _ _)
  have hψZero : ∀ z ∉ K, ψ z = 0 := hzeroψ
  have hdtZero : ∀ z ∉ K, aDt z = 0 := by
    intro z hz
    simp [aDt, hzeroD z hz]
  have hOpFub := stationary_mul_setIntegral_eq_integral_slices
    (I := I) (D := D) w hw aOp hOpMeas K hK hKD hzeroOp
    ⟨COp, hOpBound⟩
  have hDtFub := stationary_mul_setIntegral_eq_integral_slices
    (I := I) (D := D) w hw aDt hDtMeas K hK hKD hdtZero
    ⟨Cdt, hdtBound⟩
  have hSourceFub := stationary_mul_setIntegral_eq_integral_slices
    (I := I) (D := D) r hr ψ hψMeas K hK hKD hψZero
    ⟨CψBound, hψBoundK⟩
  -- The space--time and phase operators agree on every time slice.
  have hpairSlice (t : ℝ) :
      GKEK.OrdinaryPhaseTestPairing direction D U γ ε w
        (fun x => ψ (t, x)) =
      ∫ x in D, w x * aOp (t, x) ∂volume := by
    unfold GKEK.OrdinaryPhaseTestPairing aOp
    apply setIntegral_congr_fun hD.measurableSet
    intro x hx
    simpa only [GKEK.phaseLebesgueAdjointFor] using
      congrArg (fun v : ℝ => w x * -v)
        (cauchyStationary_sliceAdjoint direction U γ ε t ψ x)
  -- Fubini yields integrability of the phase pairing over the time interval.
  have hpairInt :
      IntegrableOn
        (fun t => GKEK.OrdinaryPhaseTestPairing direction D U γ ε w
          (fun x => ψ (t, x))) I volume := by
    apply hOpFub.2.1.congr
    exact Filter.Eventually.of_forall fun t => (hpairSlice t).symm
  -- Integrating the time derivative of a compactly supported slice gives zero.
  have hdtOutsideI (x : Phase d) :
      ∀ t ∉ I, GKEK.dT ψ (t, x) = 0 := by
    intro t ht
    by_contra hne
    have htk : (t, x) ∈ K :=
      hderivs.1.2 (subset_tsupport _ (Function.mem_support.mpr hne))
    exact ht (hKD htk).1
  have hdtFullIntegral (x : Phase d) :
      (∫ t, GKEK.dT ψ (t, x) ∂volume) = 0 := by
    let ψx : ℝ → ℝ := fun t => ψ (t, x)
    have hψxSmooth : ContDiff ℝ 1 ψx := by
      have hψxSmoothInf : ContDiff ℝ ∞ (fun t : ℝ => ψ (t, x)) :=
        hψ.1.comp (contDiff_id.prodMk contDiff_const)
      simpa [ψx] using hψxSmoothInf.of_le (by norm_num)
    have hψxSupport : tsupport ψx ⊆ T := by
      intro t ht
      have htx : (t, x) ∈ K :=
        tsupport_comp_subset_preimage (f := fun t : ℝ => (t, x)) ψ
          (by fun_prop) ht
      exact ⟨(t, x), htx, rfl⟩
    have hψxCompact : HasCompactSupport ψx := by
      change IsCompact (tsupport ψx)
      exact IsCompact.of_isClosed_subset hTcompact (isClosed_tsupport _) hψxSupport
    have hzero := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
      (E := ℝ) (μ := volume) hψxSmooth hψxCompact (1 : ℝ)
    calc
      (∫ t, GKEK.dT ψ (t, x) ∂volume) =
          ∫ t, fderiv ℝ ψx t (1 : ℝ) ∂volume := by
        apply integral_congr_ae
        filter_upwards with t
        change deriv ψx t = fderiv ℝ ψx t (1 : ℝ)
        exact (fderiv_apply_one_eq_deriv (f := ψx) (x := t)).symm
      _ = 0 := hzero
  have hdtSliceIntegral (x : Phase d) :
      (∫ t, GKEK.dT ψ (t, x) ∂(volume.restrict I)) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (hdtOutsideI x)]
    exact hdtFullIntegral x
  have hdtInnerZero (x : Phase d) :
      (∫ t, fDt (t, x) ∂(volume.restrict I)) = 0 := by
    change (∫ t, w x * (-GKEK.dT ψ (t, x)) ∂(volume.restrict I)) = 0
    rw [integral_const_mul, integral_neg, hdtSliceIntegral x]
    simp
  have hDtProd : Integrable fDt ((volume.restrict I).prod (volume.restrict D)) := by
    rw [Measure.prod_restrict]
    exact hDtFub.1
  have hDtIntegralZero :
      (∫ z in I ×ˢ D, fDt z ∂(volume.prod volume)) = 0 := by
    calc
      (∫ z in I ×ˢ D, fDt z ∂(volume.prod volume)) =
          ∫ z, fDt z ∂((volume.restrict I).prod (volume.restrict D)) := by
        rw [← Measure.prod_restrict]
      _ = ∫ x, (∫ t, fDt (t, x) ∂(volume.restrict I))
            ∂(volume.restrict D) := integral_prod_symm fDt hDtProd
      _ = 0 := by
        apply integral_eq_zero_of_ae
        exact Filter.Eventually.of_forall hdtInnerZero
  -- The operator part of the parabolic pairing is the integral of its phase slices.
  have hpairIntegral :
      (∫ z in I ×ˢ D, fOp z ∂(volume.prod volume)) =
        ∫ t in I,
          GKEK.OrdinaryPhaseTestPairing direction D U γ ε w
            (fun x => ψ (t, x)) ∂volume := by
    calc
      (∫ z in I ×ˢ D, fOp z ∂(volume.prod volume)) =
          ∫ t in I, (∫ x in D, w x * aOp (t, x) ∂volume) ∂volume := hOpFub.2.2
      _ = ∫ t in I,
            GKEK.OrdinaryPhaseTestPairing direction D U γ ε w
              (fun x => ψ (t, x)) ∂volume := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun t => (hpairSlice t).symm
  -- Split the parabolic integrand into its time and spatial parts.
  have hmainSplit :
      (fun z : ℝ × Phase d =>
        w z.2 * (-GKEK.dT ψ z -
          GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ z)) =
      fun z => fDt z + fOp z := by
    funext z
    simp [fDt, fOp, aDt, aOp]
    ring
  refine ⟨hslice, hpairInt, hSourceFub.2.1, ?_, hSourceFub.2.2⟩
  unfold GKEK.OrdinaryParabolicTestPairing
  rw [hmainSplit, integral_add hDtFub.1 hOpFub.1, hDtIntegralZero, zero_add]
  exact hpairIntegral

end GKEK.Internal.Cauchy

end
