/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrThmCParameters
public import GeometricKineticEK.Helper.Regularity.KrSecCoverCenteredCylinders

/-! # Induction margins for the weak Harnack iteration -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Regularity

private theorem cMarginCoveringCoordinates {d : ℕ} (s : ℝ) (hs : 0 < s)
    (z y : ℝ × GKEK.Phase d)
    (hy : y ∈ coveringCylinder s hs z) :
    z.1 - 2 * s ^ 2 < y.1 ∧ y.1 ≤ z.1 + 2 * s ^ 2 ∧
      ‖y.2.q - z.2.q - (y.1 - z.1) • z.2.p‖ < 8 * s ^ 3 ∧
      ‖y.2.p - z.2.p‖ < 2 * s := by
  change y ∈ GKEK.kineticCylinder (d := d) (2 * s) (by positivity)
    (GKEK.kolmogorovMul z (2 * s ^ 2, GKEK.Phase.mk 0 0)) at hy
  simp only [GKEK.kineticCylinder, Set.mem_ofPred_eq, GKEK.kolmogorovMul,
    GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk, WithLp.ofLp_fst, WithLp.ofLp_snd,
    WithLp.ofLp_toLp] at hy
  rcases hy with ⟨htlo, hthi, hq, hp⟩
  have hqEq :
      WithLp.fst y.2 - (WithLp.fst z.2 + 0 + (2 * s ^ 2) • WithLp.snd z.2) -
          (y.1 - (z.1 + 2 * s ^ 2)) • (WithLp.snd z.2 + 0) =
        WithLp.fst y.2 - WithLp.fst z.2 - (y.1 - z.1) • WithLp.snd z.2 := by
    module
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show z.1 + 2 * s ^ 2 - (2 * s) ^ 2 = z.1 - 2 * s ^ 2 by ring] at htlo
    exact htlo
  · exact hthi
  · rw [hqEq, show (2 * s) ^ 3 = 8 * s ^ 3 by ring] at hq
    change ‖y.2.ofLp.1 - z.2.ofLp.1 -
      (y.1 - z.1) • z.2.ofLp.2‖ < 8 * s ^ 3
    exact hq
  · change ‖y.2.ofLp.2 - z.2.ofLp.2‖ < 2 * s
    simpa only [WithLp.snd, add_zero] using hp

private theorem cMarginCylinderVolume {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z : ℝ × GKEK.Phase d) :
    volume (GKEK.kineticCylinder r hr z) =
      ENNReal.ofReal (r ^ (4 * d + 2)) *
        volume (GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)) :=
  (GKEK.Internal.Regularity.cylinders r hr z).2.2.2

private theorem cMarginCoveringVolume {d : ℕ} (s : ℝ) (hs : 0 < s)
    (z : ℝ × GKEK.Phase d) :
    volume (coveringCylinder s hs z) =
      ENNReal.ofReal ((2 * s) ^ (4 * d + 2)) *
        volume (GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)) := by
  exact cMarginCylinderVolume (d := d) (2 * s) (by positivity)
    (GKEK.kolmogorovMul z (2 * s ^ 2, GKEK.Phase.mk 0 0))

private theorem cMarginPowMono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (m : ℕ) : x ^ m ≤ y ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ, pow_succ]
      have hy : 0 ≤ y := le_trans hx hxy
      calc
        x ^ m * x ≤ y ^ m * x := mul_le_mul_of_nonneg_right ih hx
        _ ≤ y ^ m * y := mul_le_mul_of_nonneg_left hxy (pow_nonneg hy m)

private theorem cMarginDeltaPositive (n : ℕ) :
    0 < 1 / ((60 * 210 : ℝ) ^ n) := by
  exact div_pos one_pos (pow_pos (by norm_num : (0 : ℝ) < 60 * 210) n)

set_option maxHeartbeats 400000 in
-- The dimension-dependent volume scaling and negative natural `Real.rpow` cancellation are
-- checked together under the nested induction sets, which exceeds the default heartbeat cap.
/-- The margin step in the proof of the weak and strong kinetic Harnack inequalities. A covering
cylinder centered in the next induction cylinder stays inside the previous one; the induction
measure estimate also bounds its critical-set density at radii at least `a/15`. -/
theorem weakHarnackInductionMargin {d : ℕ} (M : ℝ) (hM : 2 ≤ M)
    (h : ℝ × GKEK.Phase d → ℝ) (k : ℕ) (hk : 1 ≤ k)
    (hInd : volume ({z | z ∈ GKEK.kineticCylinder (d := d)
        (1 / 20 / 2 + (1 / 20) / (2 * (7 : ℝ) ^ (k - 1))) (by positivity)
        (-5 / 2 * (1 / 20 : ℝ) ^ 2 +
          (1 / 20 / 2 + (1 / 20) / (2 * (7 : ℝ) ^ (k - 1))) ^ 2 / 2,
          GKEK.Phase.mk 0 0) ∧ M ^ k ≤ h z}) ≤
      ENNReal.ofReal ((1 / ((60 * 210 : ℝ) ^ (4 * d + 2))) *
        Real.rpow 210 (-(((4 * d + 2) * k : ℕ) : ℝ))) *
        volume (GKEK.kineticCylinder (d := d)
          (1 / 20 / 2 + (1 / 20) / (2 * (7 : ℝ) ^ (k - 1))) (by positivity)
          (-5 / 2 * (1 / 20 : ℝ) ^ 2 +
            (1 / 20 / 2 + (1 / 20) / (2 * (7 : ℝ) ^ (k - 1))) ^ 2 / 2,
            GKEK.Phase.mk 0 0))) :
    let n : ℕ := 4 * d + 2
    let r₀ : ℝ := 1 / 20
    let α : ℕ → ℝ := fun j => r₀ / (2 * (7 : ℝ) ^ (j - 1))
    let Q : ℕ → Set (ℝ × GKEK.Phase d) := fun j =>
      GKEK.kineticCylinder (r₀ / 2 + α j) (by positivity)
        (-5 / 2 * r₀ ^ 2 + (r₀ / 2 + α j) ^ 2 / 2, GKEK.Phase.mk 0 0)
    let Aₖ : ℕ → Set (ℝ × GKEK.Phase d) := fun j =>
      {z | z ∈ Q j ∧ M ^ j ≤ h z}
    let δ₀ : ℝ := 1 / ((60 * 210 : ℝ) ^ n)
    let a : ℝ := α (k + 1)
    ∀ z, z ∈ Q (k + 1) → ∀ s : ℝ, (hs : 0 < s) → s ≤ a →
      coveringCylinder (d := d) s hs z ⊆ Q k ∧
        (a / 15 ≤ s →
          volume (Aₖ (k + 1) ∩ coveringCylinder (d := d) s hs z) ≤
            ENNReal.ofReal δ₀ *
              volume (coveringCylinder (d := d) s hs z)) := by
  classical
  dsimp only
  let n : ℕ := 4 * d + 2
  let r₀ : ℝ := 1 / 20
  let α : ℕ → ℝ := fun j => r₀ / (2 * (7 : ℝ) ^ (j - 1))
  let Q : ℕ → Set (ℝ × GKEK.Phase d) := fun j =>
    GKEK.kineticCylinder (r₀ / 2 + α j) (by positivity)
      (-5 / 2 * r₀ ^ 2 + (r₀ / 2 + α j) ^ 2 / 2, GKEK.Phase.mk 0 0)
  let Aₖ : ℕ → Set (ℝ × GKEK.Phase d) := fun j =>
    {z | z ∈ Q j ∧ M ^ j ≤ h z}
  let δ₀ : ℝ := 1 / ((60 * 210 : ℝ) ^ n)
  let a : ℝ := α (k + 1)
  change ∀ z, z ∈ Q (k + 1) → ∀ s : ℝ, (hs : 0 < s) → s ≤ a →
    coveringCylinder (d := d) s hs z ⊆ Q k ∧
      (a / 15 ≤ s →
        volume (Aₖ (k + 1) ∩ coveringCylinder (d := d) s hs z) ≤
          ENNReal.ofReal δ₀ * volume (coveringCylinder (d := d) s hs z))
  let b : ℝ := r₀ / 2 + α k
  let c : ℝ := r₀ / 2 + a
  have hr₀ : 0 < r₀ := by norm_num [r₀]
  have ha : 0 < a := by
    dsimp [a, α, r₀]
    positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hαratio : α k = 7 * a := by
    dsimp [a, α]
    have hpow : (7 : ℝ) ^ (k - 1) * 7 = (7 : ℝ) ^ k := by
      calc
        (7 : ℝ) ^ (k - 1) * 7 = (7 : ℝ) ^ (k - 1 + 1) := by rw [pow_succ]
        _ = (7 : ℝ) ^ k := by rw [Nat.sub_add_cancel hk]
    rw [← hpow]
    field_simp
  have hαsmall : α k ≤ r₀ / 2 := by
    dsimp [α]
    have hpow : 1 ≤ (7 : ℝ) ^ (k - 1) := one_le_pow₀ (by norm_num)
    have hden : 0 < 2 * (7 : ℝ) ^ (k - 1) := by positivity
    rw [div_le_iff₀ hden]
    nlinarith [hr₀]
  have hble : b ≤ r₀ := by
    dsimp [b]
    linarith [hαsmall]
  have haformula : 2 * (7 : ℝ) ^ k * a = r₀ := by
    dsimp [a, α, r₀]
    field_simp
  have hscale : b ≤ (210 : ℝ) ^ k * (2 * a / 15) := by
    have hscale0eq : r₀ = (15 : ℝ) * (7 : ℝ) ^ k * (2 * a / 15) := by
      calc
        r₀ = 2 * (7 : ℝ) ^ k * a := haformula.symm
        _ = 15 * (7 : ℝ) ^ k * (2 * a / 15) := by ring
    have hscale0 : r₀ ≤ (15 : ℝ) * (7 : ℝ) ^ k * (2 * a / 15) := hscale0eq.le
    have h157 : (15 : ℝ) * (7 : ℝ) ^ k ≤ (210 : ℝ) ^ k := by
      have h30 : (30 : ℝ) ≤ (30 : ℝ) ^ k := by
        simpa only [pow_one] using
          (pow_le_pow_right₀ (by norm_num : 1 ≤ (30 : ℝ)) hk)
      calc
        15 * (7 : ℝ) ^ k ≤ 30 ^ k * 7 ^ k := by
          gcongr
          exact le_trans (by norm_num : (15 : ℝ) ≤ 30) h30
        _ = (210 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    calc
      b ≤ r₀ := hble
      _ ≤ 15 * 7 ^ k * (2 * a / 15) := hscale0
      _ ≤ (210 : ℝ) ^ k * (2 * a / 15) :=
        mul_le_mul_of_nonneg_right h157 (by positivity)
  have hαkplus : b = c + 6 * a := by
    dsimp [b, c]
    rw [hαratio]
    ring
  have hQmember {z : ℝ × GKEK.Phase d} (hz : z ∈ Q (k + 1)) :
      z ∈ GKEK.kineticCylinder (d := d) c hc
        (-5 / 2 * r₀ ^ 2 + c ^ 2 / 2, GKEK.Phase.mk 0 0) := by
    simpa [Q, c, a] using hz
  have hCoverSubset {z : ℝ × GKEK.Phase d} (hz : z ∈ Q (k + 1))
      {s : ℝ} (hs : 0 < s) (hsa : s ≤ a) :
      coveringCylinder s hs z ⊆ Q k := by
    intro y hy
    have hz' := hQmember hz
    simp only [GKEK.kineticCylinder, Set.mem_ofPred_eq, GKEK.Phase.q,
      GKEK.Phase.p, GKEK.Phase.mk, WithLp.ofLp_fst, WithLp.ofLp_snd,
      WithLp.ofLp_toLp] at hz'
    rcases hz' with ⟨hztlo, hzthi, hzq, hzp⟩
    have hzq' : ‖z.2.q‖ < c ^ 3 := by
      simpa only [GKEK.Phase.q, WithLp.fst, smul_zero, sub_zero] using hzq
    have hzp' : ‖z.2.p‖ < c := by
      simpa only [GKEK.Phase.p, WithLp.snd, sub_zero] using hzp
    have hy' := cMarginCoveringCoordinates s hs z y hy
    rcases hy' with ⟨hytlo, hythi, hyq, hyp⟩
    have htimeAbs : |y.1 - z.1| ≤ 2 * a ^ 2 := by
      apply abs_le.mpr
      constructor <;> nlinarith [sq_nonneg (a - s), hsa]
    have hsq : s ^ 2 ≤ a ^ 2 := by nlinarith [sq_nonneg (a - s), hs, hsa]
    have htimeLower :
        -5 / 2 * r₀ ^ 2 + b ^ 2 / 2 - b ^ 2 < y.1 := by
      have hlowmargin :
          -5 / 2 * r₀ ^ 2 + b ^ 2 / 2 - b ^ 2 ≤
            (-5 / 2 * r₀ ^ 2 + c ^ 2 / 2 - c ^ 2) - 2 * a ^ 2 := by
        rw [hαkplus]
        have hprod : 0 ≤ a * c := mul_nonneg ha.le hc.le
        nlinarith only [sq_nonneg a, hprod]
      have hbetween :
          -5 / 2 * r₀ ^ 2 + c ^ 2 / 2 - c ^ 2 - 2 * a ^ 2 < z.1 - 2 * s ^ 2 := by
        calc
          -5 / 2 * r₀ ^ 2 + c ^ 2 / 2 - c ^ 2 - 2 * a ^ 2 < z.1 - 2 * a ^ 2 := by
            linarith [hztlo]
          _ ≤ z.1 - 2 * s ^ 2 := by nlinarith only [hsq]
      exact lt_trans (lt_of_le_of_lt hlowmargin hbetween) hytlo
    have htimeUpper :
        y.1 ≤ -5 / 2 * r₀ ^ 2 + b ^ 2 / 2 := by
      have hupmargin :
          -5 / 2 * r₀ ^ 2 + c ^ 2 / 2 + 2 * a ^ 2 ≤
            -5 / 2 * r₀ ^ 2 + b ^ 2 / 2 := by
        rw [hαkplus]
        have hprod : 0 ≤ a * c := mul_nonneg ha.le hc.le
        nlinarith only [sq_nonneg a, hprod]
      have hcenterUpper : z.1 + 2 * s ^ 2 ≤
          -5 / 2 * r₀ ^ 2 + c ^ 2 / 2 + 2 * a ^ 2 := by
        calc
          z.1 + 2 * s ^ 2 ≤ -5 / 2 * r₀ ^ 2 + c ^ 2 / 2 + 2 * s ^ 2 := by
            linarith [hzthi]
          _ ≤ -5 / 2 * r₀ ^ 2 + c ^ 2 / 2 + 2 * a ^ 2 := by
            nlinarith only [hsq]
      exact le_trans (le_trans hythi hcenterUpper) hupmargin
    have hpbound : ‖y.2.p‖ < b := by
      have hsum : ‖y.2.p‖ ≤ ‖y.2.p - z.2.p‖ + ‖z.2.p‖ := by
        calc
          ‖y.2.p‖ = ‖(y.2.p - z.2.p) + z.2.p‖ :=
            congrArg norm (sub_add_cancel y.2.p z.2.p).symm
          _ ≤ ‖y.2.p - z.2.p‖ + ‖z.2.p‖ := norm_add_le _ _
      calc
        ‖y.2.p‖ ≤ ‖y.2.p - z.2.p‖ + ‖z.2.p‖ := hsum
        _ < 2 * a + c := by
          have hdiff : ‖y.2.p - z.2.p‖ < 2 * a :=
            lt_of_lt_of_le hyp (by nlinarith [hsa])
          exact add_lt_add hdiff hzp'
        _ < b := by rw [hαkplus]; linarith [ha]
    have hqbound : ‖y.2.q‖ < b ^ 3 := by
      have hscube : s ^ 3 ≤ a ^ 3 := by
        calc
          s ^ 3 = s ^ 2 * s := by ring
          _ ≤ a ^ 2 * s := mul_le_mul_of_nonneg_right hsq hs.le
          _ ≤ a ^ 2 * a := mul_le_mul_of_nonneg_left hsa (sq_nonneg a)
          _ = a ^ 3 := by ring
      have hqsum :
          ‖y.2.q‖ ≤
            ‖y.2.q - z.2.q - (y.1 - z.1) • z.2.p‖ +
              ‖(y.1 - z.1) • z.2.p‖ + ‖z.2.q‖ := by
        calc
          ‖y.2.q‖ = ‖(y.2.q - z.2.q - (y.1 - z.1) • z.2.p) +
              (y.1 - z.1) • z.2.p + z.2.q‖ := by
            have hid :
                (y.2.q - z.2.q - (y.1 - z.1) • z.2.p) +
                    (y.1 - z.1) • z.2.p + z.2.q = y.2.q := by
              rw [sub_add_cancel, sub_add_cancel]
            exact (congrArg norm hid).symm
          _ ≤ ‖y.2.q - z.2.q - (y.1 - z.1) • z.2.p‖ +
              ‖(y.1 - z.1) • z.2.p‖ + ‖z.2.q‖ := by
            calc
              _ ≤ ‖(y.2.q - z.2.q - (y.1 - z.1) • z.2.p) +
                  (y.1 - z.1) • z.2.p‖ + ‖z.2.q‖ := norm_add_le _ _
              _ ≤ _ := by
                exact add_le_add_left (norm_add_le _ _) _
      have hsmul : ‖(y.1 - z.1) • z.2.p‖ ≤ 2 * a ^ 2 * c := by
        rw [norm_smul, Real.norm_eq_abs]
        calc
          |y.1 - z.1| * ‖z.2.p‖ ≤ (2 * a ^ 2) * ‖z.2.p‖ :=
            mul_le_mul_of_nonneg_right htimeAbs (norm_nonneg _)
          _ ≤ (2 * a ^ 2) * c := mul_le_mul_of_nonneg_left hzp'.le (by positivity)
      have hsumlt :
          ‖y.2.q - z.2.q - (y.1 - z.1) • z.2.p‖ +
              ‖(y.1 - z.1) • z.2.p‖ + ‖z.2.q‖ <
            8 * a ^ 3 + 2 * a ^ 2 * c + c ^ 3 := by
        have hres :
            ‖y.2.q - z.2.q - (y.1 - z.1) • z.2.p‖ < 8 * a ^ 3 :=
          lt_of_lt_of_le hyq (by nlinarith only [hscube])
        have hfirst :
            ‖y.2.q - z.2.q - (y.1 - z.1) • z.2.p‖ +
                ‖(y.1 - z.1) • z.2.p‖ < 8 * a ^ 3 + 2 * a ^ 2 * c :=
          add_lt_add_of_lt_of_le hres hsmul
        exact add_lt_add hfirst hzq'
      calc
        ‖y.2.q‖ ≤
            ‖y.2.q - z.2.q - (y.1 - z.1) • z.2.p‖ +
              ‖(y.1 - z.1) • z.2.p‖ + ‖z.2.q‖ := hqsum
        _ < b ^ 3 := by
          rw [hαkplus]
          have h₁ : 0 ≤ a * c ^ 2 := mul_nonneg ha.le (sq_nonneg c)
          have h₂ : 0 ≤ a ^ 2 * c := mul_nonneg (sq_nonneg a) hc.le
          have h₃ : 0 < a ^ 3 := by positivity
          have hmargin : 8 * a ^ 3 + 2 * a ^ 2 * c + c ^ 3 < (c + 6 * a) ^ 3 := by
            rw [show (c + 6 * a) ^ 3 =
              (8 * a ^ 3 + 2 * a ^ 2 * c + c ^ 3) +
                (18 * a * c ^ 2 + 106 * a ^ 2 * c + 208 * a ^ 3) by ring]
            have hrest : 0 < 18 * a * c ^ 2 + 106 * a ^ 2 * c + 208 * a ^ 3 := by
              positivity
            linarith
          exact hsumlt.trans hmargin
    change y ∈ GKEK.kineticCylinder (d := d) b hb
      (-5 / 2 * r₀ ^ 2 + b ^ 2 / 2, GKEK.Phase.mk 0 0)
    simp only [GKEK.kineticCylinder, Set.mem_ofPred_eq, GKEK.Phase.q,
      GKEK.Phase.p, GKEK.Phase.mk, WithLp.ofLp_toLp]
    refine ⟨htimeLower, htimeUpper, ?_, ?_⟩
    · simpa only [GKEK.Phase.q, smul_zero, sub_zero] using hqbound
    · simpa only [GKEK.Phase.p, sub_zero] using hpbound
  have hDensity {z : ℝ × GKEK.Phase d} (hz : z ∈ Q (k + 1))
      {s : ℝ} (hs : 0 < s) (hsa : s ≤ a) (has : a / 15 ≤ s) :
      volume (Aₖ (k + 1) ∩ coveringCylinder s hs z) ≤
        ENNReal.ofReal δ₀ * volume (coveringCylinder s hs z) := by
    let C : Set (ℝ × GKEK.Phase d) := coveringCylinder s hs z
    have hAtoInd : Aₖ (k + 1) ∩ C ⊆
        {y | y ∈ Q k ∧ M ^ k ≤ h y} := by
      intro y hy
      rcases hy with ⟨hyA, hyC⟩
      change y ∈ Q (k + 1) ∧ M ^ (k + 1) ≤ h y at hyA
      refine ⟨(hCoverSubset hz hs hsa) hyC, ?_⟩
      have hMk : M ^ k ≤ M ^ (k + 1) := by
        rw [pow_succ]
        have h1M : 1 ≤ M := by linarith
        calc
          M ^ k = M ^ k * 1 := by ring
          _ ≤ M ^ k * M := mul_le_mul_of_nonneg_left h1M (pow_nonneg (by linarith) k)
      exact le_trans hMk hyA.2
    have hInd' : volume {y | y ∈ Q k ∧ M ^ k ≤ h y} ≤
        ENNReal.ofReal (δ₀ *
          Real.rpow 210 (-(((n * k : ℕ) : ℝ)))) * volume (Q k) := by
      simpa [n, r₀, α, Q, δ₀] using hInd
    have hmarginScale : b ≤ (210 : ℝ) ^ k * (2 * s) := by
      calc
        b ≤ (210 : ℝ) ^ k * (2 * a / 15) := hscale
        _ ≤ (210 : ℝ) ^ k * (2 * s) := by
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hcoeff :
        δ₀ * Real.rpow 210 (-(((n * k : ℕ) : ℝ))) * b ^ n ≤
          δ₀ * (2 * s) ^ n := by
      have hpowcancel :
          Real.rpow 210 (-(((n * k : ℕ) : ℝ))) * ((210 : ℝ) ^ k) ^ n = 1 := by
        have hneg : Real.rpow 210 (-(((n * k : ℕ) : ℝ))) =
            (Real.rpow 210 ((n * k : ℕ) : ℝ))⁻¹ :=
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 210) _
        have hnat : Real.rpow 210 ((n * k : ℕ) : ℝ) = (210 : ℝ) ^ (n * k) :=
          Real.rpow_natCast 210 (n * k)
        have hpow : ((210 : ℝ) ^ k) ^ n = (210 : ℝ) ^ (n * k) := by
          calc
            ((210 : ℝ) ^ k) ^ n = (210 : ℝ) ^ (k * n) := by rw [pow_mul]
            _ = (210 : ℝ) ^ (n * k) := by rw [Nat.mul_comm]
        rw [hneg, hnat, hpow]
        exact inv_mul_cancel₀ (pow_ne_zero _ (by norm_num : (210 : ℝ) ≠ 0))
      have hrad : b ^ n ≤ ((210 : ℝ) ^ k * (2 * s)) ^ n :=
        cMarginPowMono hb.le hmarginScale n
      have hδpos : 0 < δ₀ := by simpa only [δ₀] using cMarginDeltaPositive n
      have hrpowpos : 0 < Real.rpow 210 (-(((n * k : ℕ) : ℝ))) :=
        Real.rpow_pos_of_pos (by norm_num) _
      have hfactorNonneg :
          0 ≤ δ₀ * Real.rpow 210 (-(((n * k : ℕ) : ℝ))) :=
        mul_nonneg hδpos.le hrpowpos.le
      calc
        δ₀ * Real.rpow 210 (-(((n * k : ℕ) : ℝ))) * b ^ n ≤
            δ₀ * Real.rpow 210 (-(((n * k : ℕ) : ℝ))) *
              ((210 : ℝ) ^ k * (2 * s)) ^ n := by
                exact mul_le_mul_of_nonneg_left hrad hfactorNonneg
        _ = δ₀ * (Real.rpow 210 (-(((n * k : ℕ) : ℝ))) *
              ((210 : ℝ) ^ k) ^ n) * (2 * s) ^ n := by
                rw [mul_pow]
                ring
        _ = δ₀ * (2 * s) ^ n := by rw [hpowcancel]; ring
    have hQvol : volume (Q k) = ENNReal.ofReal (b ^ n) *
        volume (GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)) := by
      simpa [Q, b, n] using
        cMarginCylinderVolume (d := d) b hb
          (-5 / 2 * r₀ ^ 2 + b ^ 2 / 2, GKEK.Phase.mk 0 0)
    have hCvol : volume C = ENNReal.ofReal ((2 * s) ^ n) *
        volume (GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)) := by
      change volume (coveringCylinder s hs z) =
        ENNReal.ofReal ((2 * s) ^ (4 * d + 2)) *
          volume (GKEK.kineticCylinder (d := d) 1 (by norm_num)
            (0, GKEK.Phase.mk 0 0))
      exact cMarginCoveringVolume (d := d) s hs z
    have hδdensity : 0 < δ₀ := by
      simpa only [δ₀] using cMarginDeltaPositive n
    have hrpowdensity : 0 < Real.rpow 210 (-(((n * k : ℕ) : ℝ))) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hfactorDensity :
        0 ≤ δ₀ * Real.rpow 210 (-(((n * k : ℕ) : ℝ))) :=
      mul_nonneg hδdensity.le hrpowdensity.le
    calc
      volume (Aₖ (k + 1) ∩ C) ≤
          volume {y | y ∈ Q k ∧ M ^ k ≤ h y} := measure_mono hAtoInd
      _ ≤ ENNReal.ofReal (δ₀ *
            Real.rpow 210 (-(((n * k : ℕ) : ℝ)))) * volume (Q k) := hInd'
      _ = ENNReal.ofReal (δ₀ *
            Real.rpow 210 (-(((n * k : ℕ) : ℝ)))) *
              ENNReal.ofReal (b ^ n) *
                volume (GKEK.kineticCylinder (d := d) 1 (by norm_num)
                  (0, GKEK.Phase.mk 0 0)) := by
          rw [hQvol, ← mul_assoc]
      _ = ENNReal.ofReal (δ₀ *
            Real.rpow 210 (-(((n * k : ℕ) : ℝ))) * b ^ n) *
              volume (GKEK.kineticCylinder (d := d) 1 (by norm_num)
                (0, GKEK.Phase.mk 0 0)) := by
          rw [← ENNReal.ofReal_mul hfactorDensity]
      _ ≤ ENNReal.ofReal (δ₀ * (2 * s) ^ n) *
            volume (GKEK.kineticCylinder (d := d) 1 (by norm_num)
              (0, GKEK.Phase.mk 0 0)) := by
          gcongr
      _ = ENNReal.ofReal δ₀ * volume C := by
          rw [ENNReal.ofReal_mul hδdensity.le, hCvol]
          exact mul_assoc _ _ _
  intro z hz s hs hsa
  refine ⟨hCoverSubset hz hs hsa, ?_⟩
  intro has
  exact hDensity hz hs hsa has

end GKEK.Internal.Regularity

end
