/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.ParabolicOperatorBounds
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyGradientOnCompact
public import GeometricKineticEK.Helper.Wells.EqThermalRescaled.TestDerivatives

/-!
# Compact data for parabolic Lebesgue test operators
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Laplacian ENNReal

namespace GKEK.Internal.Cauchy

private theorem cauchyParabolicTestNormAddFour {a b c e A B C D : ℝ}
    (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) (hc : ‖c‖ ≤ C) (he : ‖e‖ ≤ D) :
    ‖a + b + c + e‖ ≤ A + B + C + D := by
  have h1 : ‖a + b + c + e‖ ≤ ‖a + b + c‖ + ‖e‖ := norm_add_le _ _
  have h2 : ‖a + b + c‖ ≤ ‖a + b‖ + ‖c‖ := norm_add_le _ _
  have h3 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le _ _
  linarith

private theorem cauchyParabolicTestNormAddFive {a b c e f A B C D E : ℝ}
    (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) (hc : ‖c‖ ≤ C)
    (he : ‖e‖ ≤ D) (hf : ‖f‖ ≤ E) :
    ‖a + b + c + e + f‖ ≤ A + B + C + D + E := by
  have h1 : ‖a + b + c + e + f‖ ≤ ‖a + b + c + e‖ + ‖f‖ := norm_add_le _ _
  have h2 : ‖a + b + c + e‖ ≤ ‖a + b + c‖ + ‖e‖ := norm_add_le _ _
  have h3 : ‖a + b + c‖ ≤ ‖a + b‖ + ‖c‖ := norm_add_le _ _
  have h4 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le _ _
  linarith

private theorem cauchyParabolicTestSupportOfZeroOutside {α : Type*}
    [TopologicalSpace α] [T2Space α] {β : Type*} [Zero β]
    (f : α → β) (K : Set α) (hK : IsClosed K)
    (hzero : ∀ x, x ∉ K → f x = 0) : tsupport f ⊆ K := by
  change closure (Function.support f) ⊆ K
  apply closure_minimal
  · intro x hx
    by_contra hnot
    have hfx := hzero x hnot
    have hne : f x ≠ 0 := by simpa [Function.mem_support] using hx
    exact hne hfx
  · exact hK

/-- A step in the proof of equation (ca:eq:kinetic-mollified-equation); for a smooth compactly
supported test whose support lies in the configuration domain, the Lebesgue spatial operator and the
full negative parabolic test operator are strongly measurable, supported in the test support, and
bounded everywhere. -/
theorem parabolicLebesgueTestOperators_compactData {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (direction : GKEK.KineticOperatorDirection) (D : Set (Phase d)) (hD : IsOpen D)
    (hLip : LocallyLipschitzOn (GKEK.projQ D) U)
    (a : ℝ × Phase d → ℝ) (ha : GKEK.IsSmoothCompactTimePhaseTest a)
    (haD : tsupport a ⊆ Set.univ ×ˢ D) :
    let S := GKEK.spacetimeLebesgueAdjointFor direction U γ ε a
    let P : ℝ × Phase d → ℝ := fun z => -GKEK.dT a z - S z
    StronglyMeasurable S ∧ StronglyMeasurable P ∧
      tsupport S ⊆ tsupport a ∧ tsupport P ⊆ tsupport a ∧
      ∃ B : ℝ, ∀ z, ‖S z‖ ≤ B ∧ ‖P z‖ ≤ B := by
  classical
  let K : Set (ℝ × Phase d) := tsupport a
  let S : ℝ × Phase d → ℝ := GKEK.spacetimeLebesgueAdjointFor direction U γ ε a
  let P : ℝ × Phase d → ℝ := fun z => -GKEK.dT a z - S z
  have hK : IsCompact K := ha.2
  have hderiv := GKEK.Internal.Wells.thermal_test_derivatives a ha.1
  have hdTcont : Continuous (GKEK.dT a) := hderiv.1.1.continuous
  have hgradQcont : Continuous (GKEK.gradQ a) := hderiv.2.1.1.continuous
  have hgradPcont : Continuous (GKEK.gradP a) := hderiv.2.2.1.1.continuous
  have hlapPcont : Continuous (GKEK.lapP a) := hderiv.2.2.2.1
  have hacont : Continuous a := ha.1.continuous
  have hpcont : Continuous (fun z : ℝ × Phase d => z.2.p) := by
    have hp : Continuous (Phase.p : Phase d → Pos d) := by
      change Continuous (fun x : Phase d => (WithLp.ofLp x).2)
      exact continuous_snd.comp
        (WithLp.prod_continuous_ofLp (2 : ℝ≥0∞) (Pos d) (Pos d))
    exact hp.comp continuous_snd
  have hprojectionOpen : IsOpen (GKEK.projQ D) := by
    have hmap : IsOpenMap (Phase.q : Phase d → Pos d) := by
      change IsOpenMap ((Prod.fst : Pos d × Pos d → Pos d) ∘ WithLp.ofLp)
      exact isOpenMap_fst.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).isOpenMap
    exact hmap D hD
  have hprojEq : Phase.q '' Prod.snd ''
      ((Set.univ : Set ℝ) ×ˢ D) = GKEK.projQ D := by
    ext q
    simp [GKEK.projQ]
  have hLip' : LocallyLipschitzOn (Phase.q '' Prod.snd ''
      ((Set.univ : Set ℝ) ×ˢ D)) U := by
    rw [hprojEq]
    exact hLip
  have hoperatorData := weightedTestsEquivalenceParabolicOperatorData U γ ε hγ hε
    (Set.univ ×ˢ D) (isOpen_univ.prod hD) hLip' direction a ha (by
      simpa using haD)
  have hPsupport : tsupport P ⊆ K := by
    simpa [P, K] using hoperatorData.2.2.2.1
  have hSmeas : Measurable S := by
    have hPmeas : Measurable P := by
      simpa [P] using hoperatorData.2.1
    have heq : S = fun z => -GKEK.dT a z - P z := by
      funext z
      simp [P]
    rw [heq]
    exact hdTcont.measurable.neg.sub hPmeas
  have hPmeas : Measurable P := by
    simpa [P] using hoperatorData.2.1
  have hSzero : ∀ z, z ∉ K → S z = 0 := by
    intro z hz
    have hPzero : P z = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hzP
      exact hz (hPsupport hzP)
    have hdTzero : GKEK.dT a z = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hzT
      exact hz (hderiv.1.2 hzT)
    have heq : S z = -GKEK.dT a z - P z := by
      simp [P]
    rw [heq, hdTzero, hPzero]
    ring
  have hSsupport : tsupport S ⊆ K :=
    cauchyParabolicTestSupportOfZeroOutside S K (isClosed_tsupport (f := a)) hSzero
  have hKq : IsCompact (GKEK.projQ (Prod.snd '' K)) := by
    have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
      change Continuous (fun x : Phase d => (WithLp.ofLp x).1)
      exact continuous_fst.comp
        (WithLp.prod_continuous_ofLp (2 : ℝ≥0∞) (Pos d) (Pos d))
    change IsCompact (Phase.q '' (Prod.snd '' K))
    exact (hK.image continuous_snd).image hqcont
  have hKqD : GKEK.projQ (Prod.snd '' K) ⊆ GKEK.projQ D := by
    change Phase.q '' (Prod.snd '' K) ⊆ Phase.q '' D
    rintro q ⟨x, ⟨z, hz, hxz⟩, rfl⟩
    subst x
    exact ⟨z.2, (haD hz).2, rfl⟩
  obtain ⟨_, M, hM, hforceBound⟩ :=
    GKEK.Internal.Cauchy.forceEnergyGradientOnCompact U (GKEK.projQ D)
      hprojectionOpen hLip (GKEK.projQ (Prod.snd '' K)) hKq hKqD
  obtain ⟨Bdt₀, hBdt₀⟩ := hK.exists_bound_of_continuousOn hdTcont.continuousOn
  obtain ⟨Bq₀, hBq₀⟩ := hK.exists_bound_of_continuousOn hgradQcont.continuousOn
  obtain ⟨Bpgrad₀, hBpgrad₀⟩ := hK.exists_bound_of_continuousOn hgradPcont.continuousOn
  obtain ⟨Blap₀, hBlap₀⟩ := hK.exists_bound_of_continuousOn hlapPcont.continuousOn
  obtain ⟨Ba₀, hBa₀⟩ := hK.exists_bound_of_continuousOn hacont.continuousOn
  obtain ⟨Bp₀, hBp₀⟩ := hK.exists_bound_of_continuousOn hpcont.continuousOn
  let Bdt : ℝ := max Bdt₀ 0
  let Bq : ℝ := max Bq₀ 0
  let Bpgrad : ℝ := max Bpgrad₀ 0
  let Blap : ℝ := max Blap₀ 0
  let Ba : ℝ := max Ba₀ 0
  let Bp : ℝ := max Bp₀ 0
  have hBdt : 0 ≤ Bdt := le_max_right _ _
  have hBq : 0 ≤ Bq := le_max_right _ _
  have hBpgrad : 0 ≤ Bpgrad := le_max_right _ _
  have hBlap : 0 ≤ Blap := le_max_right _ _
  have hBa : 0 ≤ Ba := le_max_right _ _
  have hBp : 0 ≤ Bp := le_max_right _ _
  have hdtBound : ∀ z ∈ K, ‖GKEK.dT a z‖ ≤ Bdt := by
    intro z hz
    exact (hBdt₀ z hz).trans (le_max_left _ _)
  have hqBound : ∀ z ∈ K, ‖GKEK.gradQ a z‖ ≤ Bq := by
    intro z hz
    exact (hBq₀ z hz).trans (le_max_left _ _)
  have hpgradBound : ∀ z ∈ K, ‖GKEK.gradP a z‖ ≤ Bpgrad := by
    intro z hz
    exact (hBpgrad₀ z hz).trans (le_max_left _ _)
  have hlapBound : ∀ z ∈ K, ‖GKEK.lapP a z‖ ≤ Blap := by
    intro z hz
    exact (hBlap₀ z hz).trans (le_max_left _ _)
  have haBound : ∀ z ∈ K, ‖a z‖ ≤ Ba := by
    intro z hz
    exact (hBa₀ z hz).trans (le_max_left _ _)
  have hpBound : ∀ z ∈ K, ‖z.2.p‖ ≤ Bp := by
    intro z hz
    exact (hBp₀ z hz).trans (le_max_left _ _)
  let Bforce : ℝ := M + |γ| * Bp
  have hBforce : 0 ≤ Bforce := by dsimp [Bforce]; positivity
  let C : ℝ := Bdt + Bp * Bq + Bforce * Bpgrad + |γ * ε| * Blap +
    |γ * (d : ℝ)| * Ba
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hSbound : ∀ z ∈ K, ‖S z‖ ≤ C := by
    intro z hz
    have hforce : ‖gradient U z.2.q‖ ≤ M := by
      apply hforceBound
      exact ⟨z.2, ⟨z, hz, rfl⟩, rfl⟩
    have hpz := hpBound z hz
    have hqz := hqBound z hz
    have hpgz := hpgradBound z hz
    have hlz := hlapBound z hz
    have haz := haBound z hz
    have htransport : ‖inner ℝ z.2.p (GKEK.gradQ a z)‖ ≤ Bp * Bq := by
      calc
        ‖inner ℝ z.2.p (GKEK.gradQ a z)‖ ≤ ‖z.2.p‖ * ‖GKEK.gradQ a z‖ :=
          norm_inner_le_norm _ _
        _ ≤ Bp * Bq := mul_le_mul hpz hqz (norm_nonneg _) hBp
    have hforcePlusNorm : ‖gradient U z.2.q + γ • z.2.p‖ ≤ Bforce := by
      calc
        ‖gradient U z.2.q + γ • z.2.p‖ ≤
            ‖gradient U z.2.q‖ + ‖γ • z.2.p‖ := norm_add_le _ _
        _ = ‖gradient U z.2.q‖ + |γ| * ‖z.2.p‖ := by
          rw [norm_smul, Real.norm_eq_abs]
        _ ≤ M + |γ| * Bp :=
          add_le_add hforce (mul_le_mul_of_nonneg_left hpz (abs_nonneg γ))
        _ = Bforce := rfl
    have hforceMinusNorm : ‖gradient U z.2.q - γ • z.2.p‖ ≤ Bforce := by
      calc
        ‖gradient U z.2.q - γ • z.2.p‖ ≤
            ‖gradient U z.2.q‖ + ‖γ • z.2.p‖ := norm_sub_le _ _
        _ = ‖gradient U z.2.q‖ + |γ| * ‖z.2.p‖ := by
          rw [norm_smul, Real.norm_eq_abs]
        _ ≤ M + |γ| * Bp :=
          add_le_add hforce (mul_le_mul_of_nonneg_left hpz (abs_nonneg γ))
        _ = Bforce := rfl
    have hforcePlus : ‖inner ℝ (gradient U z.2.q + γ • z.2.p)
        (GKEK.gradP a z)‖ ≤ Bforce * Bpgrad := by
      calc
        _ ≤ ‖gradient U z.2.q + γ • z.2.p‖ * ‖GKEK.gradP a z‖ :=
          norm_inner_le_norm _ _
        _ ≤ Bforce * Bpgrad :=
          mul_le_mul hforcePlusNorm hpgz (norm_nonneg _) hBforce
    have hforceMinus : ‖inner ℝ (gradient U z.2.q - γ • z.2.p)
        (GKEK.gradP a z)‖ ≤ Bforce * Bpgrad := by
      calc
        _ ≤ ‖gradient U z.2.q - γ • z.2.p‖ * ‖GKEK.gradP a z‖ :=
          norm_inner_le_norm _ _
        _ ≤ Bforce * Bpgrad :=
          mul_le_mul hforceMinusNorm hpgz (norm_nonneg _) hBforce
    have hdiff : ‖γ * ε * GKEK.lapP a z‖ ≤ |γ * ε| * Blap := by
      calc
        ‖γ * ε * GKEK.lapP a z‖ = |γ * ε| * ‖GKEK.lapP a z‖ := by
          rw [norm_mul, Real.norm_eq_abs]
        _ ≤ |γ * ε| * Blap := mul_le_mul_of_nonneg_left hlz (abs_nonneg _)
    have hzero : ‖γ * (d : ℝ) * a z‖ ≤ |γ * (d : ℝ)| * Ba := by
      calc
        ‖γ * (d : ℝ) * a z‖ = |γ * (d : ℝ)| * ‖a z‖ := by
          rw [norm_mul, Real.norm_eq_abs]
        _ ≤ |γ * (d : ℝ)| * Ba := mul_le_mul_of_nonneg_left haz (abs_nonneg _)
    cases direction with
    | forward =>
        have heq : S z = -inner ℝ z.2.p (GKEK.gradQ a z) +
            inner ℝ (gradient U z.2.q + γ • z.2.p) (GKEK.gradP a z) +
            γ * ε * GKEK.lapP a z + γ * (d : ℝ) * a z := by
          simp [S, GKEK.spacetimeLebesgueAdjointFor]
          ring
        rw [heq]
        calc
          ‖-inner ℝ z.2.p (GKEK.gradQ a z) +
              inner ℝ (gradient U z.2.q + γ • z.2.p) (GKEK.gradP a z) +
              γ * ε * GKEK.lapP a z + γ * (d : ℝ) * a z‖ ≤
              Bp * Bq + Bforce * Bpgrad + |γ * ε| * Blap +
                |γ * (d : ℝ)| * Ba :=
            cauchyParabolicTestNormAddFour (by simpa using htransport)
              hforcePlus hdiff hzero
          _ ≤ C := by dsimp [C, Bforce]; linarith
    | adjoint =>
        have heq : S z = inner ℝ z.2.p (GKEK.gradQ a z) -
            inner ℝ (gradient U z.2.q - γ • z.2.p) (GKEK.gradP a z) +
            γ * ε * GKEK.lapP a z + γ * (d : ℝ) * a z := by
          simp [S, GKEK.spacetimeLebesgueAdjointFor]
          ring
        rw [heq]
        calc
          ‖inner ℝ z.2.p (GKEK.gradQ a z) -
              inner ℝ (gradient U z.2.q - γ • z.2.p) (GKEK.gradP a z) +
              γ * ε * GKEK.lapP a z + γ * (d : ℝ) * a z‖ ≤
              Bp * Bq + Bforce * Bpgrad + |γ * ε| * Blap +
                |γ * (d : ℝ)| * Ba :=
            cauchyParabolicTestNormAddFour htransport (by simpa using hforceMinus)
              hdiff hzero
          _ ≤ C := by dsimp [C, Bforce]; linarith
  have hPbound : ∀ z ∈ K, ‖P z‖ ≤ C := by
    intro z hz
    have hforce : ‖gradient U z.2.q‖ ≤ M := by
      apply hforceBound
      exact ⟨z.2, ⟨z, hz, rfl⟩, rfl⟩
    have hpz := hpBound z hz
    have hqz := hqBound z hz
    have hpgz := hpgradBound z hz
    have hlz := hlapBound z hz
    have haz := haBound z hz
    have hdtz := hdtBound z hz
    have htransport : ‖inner ℝ z.2.p (GKEK.gradQ a z)‖ ≤ Bp * Bq := by
      calc
        ‖inner ℝ z.2.p (GKEK.gradQ a z)‖ ≤ ‖z.2.p‖ * ‖GKEK.gradQ a z‖ :=
          norm_inner_le_norm _ _
        _ ≤ Bp * Bq := mul_le_mul hpz hqz (norm_nonneg _) hBp
    have hforcePlusNorm : ‖gradient U z.2.q + γ • z.2.p‖ ≤ Bforce := by
      calc
        ‖gradient U z.2.q + γ • z.2.p‖ ≤
            ‖gradient U z.2.q‖ + ‖γ • z.2.p‖ := norm_add_le _ _
        _ = ‖gradient U z.2.q‖ + |γ| * ‖z.2.p‖ := by
          rw [norm_smul, Real.norm_eq_abs]
        _ ≤ M + |γ| * Bp :=
          add_le_add hforce (mul_le_mul_of_nonneg_left hpz (abs_nonneg γ))
        _ = Bforce := rfl
    have hforceMinusNorm : ‖gradient U z.2.q - γ • z.2.p‖ ≤ Bforce := by
      calc
        ‖gradient U z.2.q - γ • z.2.p‖ ≤
            ‖gradient U z.2.q‖ + ‖γ • z.2.p‖ := norm_sub_le _ _
        _ = ‖gradient U z.2.q‖ + |γ| * ‖z.2.p‖ := by
          rw [norm_smul, Real.norm_eq_abs]
        _ ≤ M + |γ| * Bp :=
          add_le_add hforce (mul_le_mul_of_nonneg_left hpz (abs_nonneg γ))
        _ = Bforce := rfl
    have hforcePlus : ‖inner ℝ (gradient U z.2.q + γ • z.2.p)
        (GKEK.gradP a z)‖ ≤ Bforce * Bpgrad := by
      calc
        _ ≤ ‖gradient U z.2.q + γ • z.2.p‖ * ‖GKEK.gradP a z‖ :=
          norm_inner_le_norm _ _
        _ ≤ Bforce * Bpgrad :=
          mul_le_mul hforcePlusNorm hpgz (norm_nonneg _) hBforce
    have hforceMinus : ‖inner ℝ (gradient U z.2.q - γ • z.2.p)
        (GKEK.gradP a z)‖ ≤ Bforce * Bpgrad := by
      calc
        _ ≤ ‖gradient U z.2.q - γ • z.2.p‖ * ‖GKEK.gradP a z‖ :=
          norm_inner_le_norm _ _
        _ ≤ Bforce * Bpgrad :=
          mul_le_mul hforceMinusNorm hpgz (norm_nonneg _) hBforce
    have hdiff : ‖γ * ε * GKEK.lapP a z‖ ≤ |γ * ε| * Blap := by
      calc
        ‖γ * ε * GKEK.lapP a z‖ = |γ * ε| * ‖GKEK.lapP a z‖ := by
          rw [norm_mul, Real.norm_eq_abs]
        _ ≤ |γ * ε| * Blap := mul_le_mul_of_nonneg_left hlz (abs_nonneg _)
    have hzero : ‖γ * (d : ℝ) * a z‖ ≤ |γ * (d : ℝ)| * Ba := by
      calc
        ‖γ * (d : ℝ) * a z‖ = |γ * (d : ℝ)| * ‖a z‖ := by
          rw [norm_mul, Real.norm_eq_abs]
        _ ≤ |γ * (d : ℝ)| * Ba := mul_le_mul_of_nonneg_left haz (abs_nonneg _)
    have hdt : ‖-GKEK.dT a z‖ ≤ Bdt := by simpa using hdtz
    cases direction with
    | forward =>
        have heq : P z = -GKEK.dT a z + inner ℝ z.2.p (GKEK.gradQ a z) -
            inner ℝ (gradient U z.2.q + γ • z.2.p) (GKEK.gradP a z) -
            γ * ε * GKEK.lapP a z - γ * (d : ℝ) * a z := by
          simp [P, S, GKEK.spacetimeLebesgueAdjointFor]
          ring
        rw [heq]
        calc
          ‖-GKEK.dT a z + inner ℝ z.2.p (GKEK.gradQ a z) -
              inner ℝ (gradient U z.2.q + γ • z.2.p) (GKEK.gradP a z) -
              γ * ε * GKEK.lapP a z - γ * (d : ℝ) * a z‖ ≤
              Bdt + Bp * Bq + Bforce * Bpgrad + |γ * ε| * Blap +
                |γ * (d : ℝ)| * Ba :=
            cauchyParabolicTestNormAddFive hdt htransport (by simpa using hforcePlus)
              (by simpa using hdiff) (by simpa using hzero)
          _ ≤ C := by dsimp [C, Bforce]; linarith
    | adjoint =>
        have heq : P z = -GKEK.dT a z - inner ℝ z.2.p (GKEK.gradQ a z) +
            inner ℝ (gradient U z.2.q - γ • z.2.p) (GKEK.gradP a z) -
            γ * ε * GKEK.lapP a z - γ * (d : ℝ) * a z := by
          simp [P, S, GKEK.spacetimeLebesgueAdjointFor]
          ring
        rw [heq]
        calc
          ‖-GKEK.dT a z - inner ℝ z.2.p (GKEK.gradQ a z) +
              inner ℝ (gradient U z.2.q - γ • z.2.p) (GKEK.gradP a z) -
              γ * ε * GKEK.lapP a z - γ * (d : ℝ) * a z‖ ≤
              Bdt + Bp * Bq + Bforce * Bpgrad + |γ * ε| * Blap +
                |γ * (d : ℝ)| * Ba :=
            cauchyParabolicTestNormAddFive hdt (by simpa using htransport)
              (by simpa using hforceMinus) (by simpa using hdiff) (by simpa using hzero)
          _ ≤ C := by dsimp [C, Bforce]; linarith
  have hSstrong : StronglyMeasurable S := hSmeas.stronglyMeasurable
  have hPstrong : StronglyMeasurable P := hPmeas.stronglyMeasurable
  refine ⟨hSstrong, hPstrong, ?_, ?_, ?_⟩
  · simpa [K] using hSsupport
  · simpa [K] using hPsupport
  · refine ⟨C, ?_⟩
    intro z
    by_cases hz : z ∈ K
    · exact ⟨hSbound z hz, hPbound z hz⟩
    · have hSz := hSzero z hz
      have hPz : P z = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hzP
        exact hz (hPsupport hzP)
      constructor
      · have hnorm : ‖S z‖ ≤ C := by simpa [hSz] using hC
        exact hnorm
      · have hnorm : ‖P z‖ ≤ C := by simpa [hPz] using hC
        exact hnorm

end GKEK.Internal.Cauchy

end
