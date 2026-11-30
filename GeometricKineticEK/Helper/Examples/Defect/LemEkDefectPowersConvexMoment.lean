/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.DiffProfiles
public import GeometricKineticEK.Helper.Diffusive.CgLemConvexScaling
public import GeometricKineticEK.Helper.Examples.Defect.LemEkDefectPowersGibbsDomain
public import GeometricKineticEK.Helper.Examples.Defect.LemEkDefectPowersTransverseMomentIntegrability
public import GeometricKineticEK.Helper.Examples.Std.StdRealPowerExponentialEnvelope

/-! # Convex Gibbs moment estimate -/

@[expose] public noncomputable section

namespace GKEK.Internal.Examples.Defect

open MeasureTheory

set_option linter.unusedVariables false in
/-- The convex moment step in the proof of Lemma (lem:ek-defect-powers). -/
theorem convex_moment (ν θ : ℝ) (hν : 0 ≤ ν) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {d : ℕ}, ∃ C' : ℝ, 0 ≤ C' ∧
      ∀ (U : Pos d → ℝ) (z : Phase d)
        (P : Chart (2 * d - 1) ≃L[ℝ] Phase d) (Hs rs r₀ : ℝ)
        (I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
        (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
        (ω : ℝ → ℝ) (hprof : GKEK.DiffProfiles U z P Hs rs I r₀ g G ω),
        ∀ ε : ℝ, 0 < ε →
          (∫ y in I.2, G y ^ ν * Real.exp (-(1 - θ) * G y / ε)) /
              (∫ y in I.2, Real.exp (-G y / ε)) ≤
            C * ε ^ ν * ((∫ y in I.2, Real.exp (-(1 - θ) * G y / (2 * ε))) /
              (∫ y in I.2, Real.exp (-G y / ε))) ∧
          C * ε ^ ν * ((∫ y in I.2, Real.exp (-(1 - θ) * G y / (2 * ε))) /
              (∫ y in I.2, Real.exp (-G y / ε))) ≤ C' * ε ^ ν ∧
          ((∫ y in I.2, Real.exp (-(1 - θ) * G y / (2 * ε))) /
              (∫ y in I.2, Real.exp (-G y / ε))) ≤ (2 / (1 - θ)) ^ (2 * d - 1) := by
  let b : ℝ := 1 - θ
  have hb : 0 < b := by
    dsimp [b]
    linarith
  obtain ⟨C, hCpos, hEnvelope⟩ :=
    GKEK.Internal.Examples.Std.realPowerExponentialEnvelope hν hb
  have hCnonneg : 0 ≤ C := le_of_lt hCpos
  refine ⟨C, hCnonneg, ?_⟩
  intro d
  let c : ℝ := b / 2
  let q : ℝ := 2 / b
  let n : ℕ := 2 * d - 1
  let C' : ℝ := C * q ^ n
  have hcpos : 0 < c := by
    dsimp [c]
    exact half_pos hb
  have hc_le : c ≤ 1 := by
    dsimp [c, b]
    linarith
  have hqpos : 0 < q := by
    dsimp [q]
    exact div_pos (by norm_num) hb
  have hc_inv : c⁻¹ = q := by
    dsimp [c, q]
    field_simp [ne_of_gt hb]
  have hC'nonneg : 0 ≤ C' := by
    dsimp [C']
    exact mul_nonneg hCnonneg (pow_nonneg hqpos.le n)
  refine ⟨C', hC'nonneg, ?_⟩
  intro U z P Hs rs r₀ I g G ω hprof ε hε
  have hprof' := hprof
  rcases hprof with ⟨_, _, hGconvex, _, hGnonneg, _, hGzero, _, _, _⟩
  have hdomain := GKEK.Internal.Examples.Defect.gibbs_domain U z P Hs rs r₀ I g G ω hprof'
  rcases hdomain with
    ⟨_, _, _, _, hI₂open, hI₂bounded, hI₂convex, hI₂zero, _, _, hGibbs⟩
  rcases hGibbs ε hε with ⟨hZpos, hZint⟩
  have hGconvexI : ConvexOn ℝ I.2 G :=
    hGconvex.subset (Set.subset_univ I.2) hI₂convex
  have hGnonnegI : ∀ y ∈ I.2, 0 ≤ G y := fun y _ => hGnonneg y
  let Z : ℝ := ∫ y in I.2, Real.exp (-G y / ε)
  let T : ℝ := ∫ y in I.2, Real.exp (-b * G y / (2 * ε))
  let α : ℝ := C * ε ^ ν
  have hleftInt : IntegrableOn
      (fun y => G y ^ ν * Real.exp (-b * G y / ε)) I.2 :=
    GKEK.Internal.Examples.Defect.transverse_moment_integrability
      U z P Hs rs r₀ I g G ω hprof' ν b ε hν hb hε
  have hrightIntZero : IntegrableOn
      (fun y => G y ^ (0 : ℝ) * Real.exp (-(b / 2) * G y / ε)) I.2 :=
    GKEK.Internal.Examples.Defect.transverse_moment_integrability
      U z P Hs rs r₀ I g G ω hprof' 0 (b / 2) ε (by norm_num) hcpos hε
  have hrightInt : IntegrableOn
      (fun y => Real.exp (-b * G y / (2 * ε))) I.2 := by
    exact hrightIntZero.congr_fun (fun y _ => by
      simp only [Real.rpow_zero, one_mul]
      congr 1
      ring) hI₂open.measurableSet
  have hαnonneg : 0 ≤ α := by
    dsimp [α]
    exact mul_nonneg hCnonneg (Real.rpow_nonneg hε.le ν)
  have hpoint : ∀ y,
      G y ^ ν * Real.exp (-b * G y / ε) ≤
        α * Real.exp (-b * G y / (2 * ε)) := by
    intro y
    have hu : 0 ≤ G y / ε := div_nonneg (hGnonneg y) hε.le
    have hEnvY := hEnvelope (G y / ε) hu
    have hExpLeft : -b * (G y / ε) = -b * G y / ε := by ring
    have hExpRight : -b * G y / ε / 2 = -b * G y / (2 * ε) := by ring
    rw [hExpLeft, hExpRight] at hEnvY
    have hmul : ε * (G y / ε) = G y := by
      field_simp [ne_of_gt hε]
    have hmulPow : (ε * (G y / ε)) ^ ν = G y ^ ν :=
      congrArg (fun x : ℝ => x ^ ν) hmul
    have hpower : G y ^ ν = ε ^ ν * (G y / ε) ^ ν := by
      calc
        G y ^ ν = (ε * (G y / ε)) ^ ν := hmulPow.symm
        _ = ε ^ ν * (G y / ε) ^ ν :=
          Real.mul_rpow hε.le (div_nonneg (hGnonneg y) hε.le)
    calc
      G y ^ ν * Real.exp (-b * G y / ε) =
          ε ^ ν * ((G y / ε) ^ ν * Real.exp (-b * G y / ε)) := by
            rw [hpower]
            ring
      _ ≤ ε ^ ν * (C * Real.exp (-b * G y / (2 * ε))) :=
        mul_le_mul_of_nonneg_left hEnvY (Real.rpow_nonneg hε.le ν)
      _ = α * Real.exp (-b * G y / (2 * ε)) := by
        dsimp [α]
        ring
  have hscaledInt : IntegrableOn
      (fun y => α * Real.exp (-b * G y / (2 * ε))) I.2 :=
    hrightInt.const_mul α
  have hIntegral :
      (∫ y in I.2, G y ^ ν * Real.exp (-b * G y / ε)) ≤
        α * (∫ y in I.2, Real.exp (-b * G y / (2 * ε))) := by
    calc
      (∫ y in I.2, G y ^ ν * Real.exp (-b * G y / ε)) ≤
          ∫ y in I.2, α * Real.exp (-b * G y / (2 * ε)) :=
        integral_mono_ae hleftInt hscaledInt (ae_of_all _ hpoint)
      _ = α * (∫ y in I.2, Real.exp (-b * G y / (2 * ε))) := by
        rw [integral_const_mul]
  have hfirstRatio :
      (∫ y in I.2, G y ^ ν * Real.exp (-b * G y / ε)) / Z ≤
        C * ε ^ ν * (T / Z) := by
    calc
      (∫ y in I.2, G y ^ ν * Real.exp (-b * G y / ε)) / Z ≤
          (α * T) / Z :=
        div_le_div_of_nonneg_right hIntegral hZpos.le
      _ = C * ε ^ ν * (T / Z) := by
        dsimp [α]
        ring
  have hscale := GKEK.Internal.Diffusive.convexScaling I.2 hI₂open hI₂convex
    hI₂zero G hGconvexI hGnonnegI hGzero ε hε hZpos
  have hscaleUpper := (hscale.1 c hcpos hc_le).2
  have hscaleUpper' :
      (∫ y in I.2, Real.exp (-c * G y / ε)) ≤ c⁻¹ ^ n * Z := by
    change (∫ y in I.2, Real.exp (-c * G y / ε)) ≤
      c⁻¹ ^ (2 * d - 1) * Z
    simpa only [Z, neg_one_mul] using hscaleUpper
  have hT_eq : T = ∫ y in I.2, Real.exp (-c * G y / ε) := by
    apply integral_congr_ae
    filter_upwards [] with y
    congr 1
    dsimp [T, c, b]
    ring
  have hratio : T / Z ≤ q ^ n := by
    rw [hT_eq]
    calc
      (∫ y in I.2, Real.exp (-c * G y / ε)) / Z ≤
          (q ^ n * Z) / Z := by
        apply div_le_div_of_nonneg_right _ hZpos.le
        calc
          (∫ y in I.2, Real.exp (-c * G y / ε)) ≤ c⁻¹ ^ n * Z := hscaleUpper'
          _ = q ^ n * Z := by rw [hc_inv]
      _ = q ^ n := by
        exact mul_div_cancel_right₀ (q ^ n) (ne_of_gt hZpos)
  have hsecondRatio : C * ε ^ ν * (T / Z) ≤ C' * ε ^ ν := by
    calc
      C * ε ^ ν * (T / Z) = α * (T / Z) := by rfl
      _ ≤ α * q ^ n := mul_le_mul_of_nonneg_left hratio hαnonneg
      _ = C' * ε ^ ν := by
        dsimp [C', α]
        ring
  constructor
  · simpa only [b, Z, T, α] using hfirstRatio
  constructor
  · simpa only [b, Z, T] using hsecondRatio
  · simpa only [b, Z, T, q, n] using hratio

end GKEK.Internal.Examples.Defect

end
