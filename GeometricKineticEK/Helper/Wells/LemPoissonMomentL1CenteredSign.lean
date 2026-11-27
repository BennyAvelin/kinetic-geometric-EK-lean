/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs

/-!
# Centered sign test for the local Poisson moment estimate
-/

@[expose] public noncomputable section

namespace GKEK.Internal.Wells

open MeasureTheory Set
open scoped ENNReal

private theorem poisson_centered_cube_volume {d : ℕ} (c : GKEK.Pos d) (L : ℝ)
    (hL : 0 < L) :
    volume {x : GKEK.Pos d | ∀ i : Fin d, |x i - c i| < L / 2} =
      ENNReal.ofReal (L ^ d) := by
  classical
  let A : Set (Fin d → ℝ) :=
    Set.pi Set.univ (fun i => Set.Ioo (c i - L / 2) (c i + L / 2))
  let f : GKEK.Pos d → Fin d → ℝ := fun x => x
  have hA : MeasurableSet A := by
    change MeasurableSet (Set.pi Set.univ (fun i => Set.Ioo (c i - L / 2) (c i + L / 2)))
    exact (measurableSet_pi Set.countable_univ).2
      (Or.inl fun _ _ => measurableSet_Ioo)
  have hset :
      {x : GKEK.Pos d | ∀ i : Fin d, |x i - c i| < L / 2} = f ⁻¹' A := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, A, f, Set.mem_pi, Set.mem_univ,
      Set.mem_Ioo]
    constructor
    · intro hx i _
      have hi := abs_lt.mp (hx i)
      constructor <;> linarith
    · intro hx i
      have hi := hx i (by trivial)
      rw [abs_lt]
      constructor <;> linarith
  have hmp : MeasurePreserving f volume volume := by
    simpa [f] using (PiLp.volume_preserving_ofLp (ι := Fin d))
  have hvolA : volume A = ENNReal.ofReal (L ^ d) := by
    change volume (Set.pi Set.univ (fun i => Set.Ioo (c i - L / 2) (c i + L / 2))) = _
    rw [Real.volume_pi_Ioo]
    have hwidth : ∀ i : Fin d, (c i + L / 2) - (c i - L / 2) = L := by
      intro i
      ring
    simp_rw [hwidth]
    simp [Finset.prod_const, ENNReal.ofReal_pow hL.le]
  calc
    volume {x : GKEK.Pos d | ∀ i : Fin d, |x i - c i| < L / 2} =
        volume (f ⁻¹' A) := by rw [hset]
    _ = (volume.map f) A := (Measure.map_apply hmp.measurable hA).symm
    _ = volume A := congrArg (fun μ : Measure (Fin d → ℝ) => μ A) hmp.map_eq
    _ = ENNReal.ofReal (L ^ d) := hvolA

/-- For the centered sign step in the proof of Lemma (lem:poisson-moment-l1), the centered sign has
zero mean, is bounded by two, and pairs with `a` as the L¹ oscillation about its cube average. -/
theorem poisson_moment_centered_sign {d : ℕ} (c : GKEK.Pos d) (L : ℝ) (hL : 0 < L)
    (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < L / 2})
    (a : GKEK.Pos d → ℝ) (ha : MemLp a 2 (volume.restrict Q)) :
    let c₀ : ℝ := (∫ x in Q, a x ∂volume) / L ^ d
    let h : GKEK.Pos d → ℝ := fun x =>
      (if 0 < a x - c₀ then 1 else if a x - c₀ < 0 then -1 else 0) -
        (∫ x in Q, (if 0 < a x - c₀ then 1 else if a x - c₀ < 0 then -1 else 0) ∂volume) /
          L ^ d
    (∫ x in Q, h x ∂volume = 0) ∧ (∀ x, |h x| ≤ 2) ∧
      ∫ x in Q, a x * h x ∂volume = ∫ x in Q, |a x - c₀| ∂volume := by
  classical
  dsimp only
  let c0 : ℝ := (∫ x in Q, a x ∂volume) / L ^ d
  let sig : ℝ → ℝ := fun y => if 0 < y then 1 else if y < 0 then -1 else 0
  let s : GKEK.Pos d → ℝ := fun x => sig (a x - c0)
  let m : ℝ := (∫ x in Q, s x ∂volume) / L ^ d
  let h : GKEK.Pos d → ℝ := fun x => s x - m
  change (∫ x in Q, h x ∂volume = 0) ∧ (∀ x, |h x| ≤ 2) ∧
    ∫ x in Q, a x * h x ∂volume = ∫ x in Q, |a x - c0| ∂volume
  let μ : Measure (GKEK.Pos d) := volume.restrict Q
  have hvol : volume Q = ENNReal.ofReal (L ^ d) := by
    rw [hQ]
    exact poisson_centered_cube_volume c L hL
  have hμmass : μ.real Set.univ = L ^ d := by
    change (μ Set.univ).toReal = L ^ d
    rw [show μ Set.univ = ENNReal.ofReal (L ^ d) by simp [μ, hvol]]
    exact ENNReal.toReal_ofReal (by positivity)
  have hLp : 0 < L ^ d := pow_pos hL _
  have hLne : L ^ d ≠ 0 := hLp.ne'
  have hμfinite : μ Set.univ < (⊤ : ℝ≥0∞) := by
    rw [show μ Set.univ = ENNReal.ofReal (L ^ d) by simp [μ, hvol]]
    exact ENNReal.ofReal_lt_top
  set_option linter.style.haveILetI false in
    letI instPoissonCenteredSignFinite : IsFiniteMeasure μ := ⟨hμfinite⟩
  have ha1 : Integrable a μ :=
    memLp_one_iff_integrable.mp (ha.mono_exponent (by norm_num))
  have hsigMeas : Measurable sig := by
    dsimp [sig]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
        measurable_const)
  have hsAEM : AEStronglyMeasurable s μ := by
    dsimp [s]
    exact hsigMeas.aestronglyMeasurable.comp_aemeasurable
      (ha.aestronglyMeasurable.sub aestronglyMeasurable_const).aemeasurable
  have hsBound : ∀ x, |s x| ≤ 1 := by
    intro x
    dsimp [s, sig]
    split_ifs <;> norm_num
  have hsInt : Integrable s μ :=
    Integrable.of_bound hsAEM 1 (Filter.Eventually.of_forall fun x => hsBound x)
  have hmassInt : (∫ _ : GKEK.Pos d, (1 : ℝ) ∂μ) = L ^ d := by
    rw [integral_const]
    simp [hμmass]
  have hsignInt : (∫ x, s x ∂μ) = m * L ^ d := by
    change (∫ x in Q, s x ∂volume) = m * L ^ d
    dsimp [m]
    field_simp [hLne]
  have hmean : (∫ x, h x ∂μ) = 0 := by
    calc
      (∫ x, h x ∂μ) = (∫ x, s x ∂μ) - m * L ^ d := by
        rw [show h = (fun x => s x - m) from rfl, integral_sub hsInt (integrable_const m)]
        simp [integral_const, hμmass, mul_comm]
      _ = 0 := by rw [hsignInt]; ring
  have hmBound : |m| ≤ 1 := by
    have hnorm := norm_integral_le_integral_norm (μ := μ) s
    have hnorm' : |∫ x, s x ∂μ| ≤ ∫ x, |s x| ∂μ := by
      simpa [Real.norm_eq_abs] using hnorm
    have hnormle : (∫ x, |s x| ∂μ) ≤ L ^ d := by
      calc
        (∫ x, |s x| ∂μ) ≤ ∫ _ : GKEK.Pos d, (1 : ℝ) ∂μ :=
          integral_mono_ae hsInt.norm (integrable_const 1) <| Filter.Eventually.of_forall fun x =>
            hsBound x
        _ = L ^ d := hmassInt
    calc
      |m| = |∫ x, s x ∂μ| / L ^ d := by
        dsimp [m]
        rw [show (∫ x in Q, s x ∂volume) = ∫ x, s x ∂μ by rfl]
        rw [abs_div, abs_of_pos hLp]
      _ ≤ (L ^ d) / L ^ d := div_le_div_of_nonneg_right (hnorm'.trans hnormle) hLp.le
      _ = 1 := div_self hLne
  have hhBound : ∀ x, |h x| ≤ 2 := by
    intro x
    calc
      |h x| = |s x - m| := rfl
      _ ≤ |s x| + |m| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (hsBound x) hmBound
      _ = 2 := by norm_num
  have haSub : Integrable (fun x => a x - c0) μ := ha1.sub (integrable_const c0)
  have hasProd : Integrable (fun x => a x * s x) μ := ha1.mul_bdd hsAEM (by
    filter_upwards with x
    simpa only [Real.norm_eq_abs] using hsBound x)
  have hcross : m * (∫ x, a x ∂μ) = c0 * (∫ x, s x ∂μ) := by
    dsimp [m, c0]
    field_simp [hLne]
    ring
  have hsignMul (x : GKEK.Pos d) : (a x - c0) * s x = |a x - c0| := by
    dsimp [s, sig]
    by_cases hp : 0 < a x - c0
    · simp [hp, abs_of_pos hp]
    · by_cases hn : a x - c0 < 0
      · simp [hp, hn, abs_of_neg hn]
      · have hz : a x - c0 = 0 := by linarith
        simp [hz]
  have hpair : (∫ x, a x * h x ∂μ) = ∫ x, |a x - c0| ∂μ := by
    calc
      (∫ x, a x * h x ∂μ) = ∫ x, (a x * s x - a x * m) ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        simp only [h]
        ring
      _ = (∫ x, a x * s x ∂μ) - (∫ x, a x * m ∂μ) :=
        integral_sub hasProd (ha1.mul_const m)
      _ = (∫ x, a x * s x ∂μ) - m * (∫ x, a x ∂μ) := by
        rw [integral_mul_const]
        ring
      _ = (∫ x, a x * s x ∂μ) - c0 * (∫ x, s x ∂μ) := by
        rw [hcross]
      _ = ∫ x, (a x * s x - c0 * s x) ∂μ := by
        rw [← integral_const_mul c0 s, ← integral_sub hasProd (hsInt.const_mul c0)]
      _ = ∫ x, ((a x - c0) * s x) ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        ring
      _ = ∫ x, |a x - c0| ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall hsignMul
  constructor
  · simpa only [μ] using hmean
  constructor
  · exact hhBound
  · simpa only [μ] using hpair

end GKEK.Internal.Wells

end
