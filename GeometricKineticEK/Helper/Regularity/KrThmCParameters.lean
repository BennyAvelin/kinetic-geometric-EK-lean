/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrThmD
public import GeometricKineticEK.Helper.Regularity.KrSecSettingCylinders

/-! # Structural parameters for the weak Harnack iteration -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Regularity

private theorem cParametersCenteredCylinderMono {d : ℕ} (r₀ s r : ℝ)
    (hs : 0 < s) (hr : 0 < r) (hsr : s ≤ r) :
    GKEK.kineticCylinder (d := d) s hs
      (-5 / 2 * r₀ ^ 2 + s ^ 2 / 2, GKEK.Phase.mk 0 0) ⊆
    GKEK.kineticCylinder (d := d) r hr
      (-5 / 2 * r₀ ^ 2 + r ^ 2 / 2, GKEK.Phase.mk 0 0) := by
  have hsq : s ^ 2 ≤ r ^ 2 := by
    have hsum : 0 ≤ r + s := (add_pos hr hs).le
    have hprod : 0 ≤ (r - s) * (r + s) :=
      mul_nonneg (sub_nonneg.mpr hsr) hsum
    nlinarith
  have hcube : s ^ 3 ≤ r ^ 3 := by
    have hs0 : 0 ≤ s := hs.le
    have hr0 : 0 ≤ r := hr.le
    calc
      s ^ 3 = s ^ 2 * s := by ring
      _ ≤ r ^ 2 * s := mul_le_mul_of_nonneg_right hsq hs0
      _ ≤ r ^ 2 * r := mul_le_mul_of_nonneg_left hsr (sq_nonneg r)
      _ = r ^ 3 := by ring
  intro z hz
  have hz' :
      (-5 / 2 * r₀ ^ 2 + s ^ 2 / 2) - s ^ 2 < z.1 ∧
        z.1 ≤ -5 / 2 * r₀ ^ 2 + s ^ 2 / 2 ∧
        ‖z.2.q‖ < s ^ 3 ∧ ‖z.2.p‖ < s := by
    simpa [GKEK.kineticCylinder, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hz
  have hlow :
      (-5 / 2 * r₀ ^ 2 + r ^ 2 / 2) - r ^ 2 ≤
        (-5 / 2 * r₀ ^ 2 + s ^ 2 / 2) - s ^ 2 := by
    nlinarith [hsq]
  have hhigh :
      -5 / 2 * r₀ ^ 2 + s ^ 2 / 2 ≤ -5 / 2 * r₀ ^ 2 + r ^ 2 / 2 := by
    nlinarith [hsq]
  rcases hz' with ⟨htlo, hthi, hq, hp⟩
  have hz'' :
      (-5 / 2 * r₀ ^ 2 + r ^ 2 / 2) - r ^ 2 < z.1 ∧
        z.1 ≤ -5 / 2 * r₀ ^ 2 + r ^ 2 / 2 ∧
        ‖z.2.q‖ < r ^ 3 ∧ ‖z.2.p‖ < r := by
    exact ⟨lt_of_le_of_lt hlow htlo, le_trans hthi hhigh,
      lt_of_lt_of_le hq hcube, lt_of_lt_of_le hp hsr⟩
  simpa [GKEK.kineticCylinder, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hz''

private theorem cParametersVolumeBound {d : ℕ} (r₀ s r : ℝ)
    (hs : 0 < s) (hr : 0 < r) (hrs : r ≤ 2 * s) :
    volume (GKEK.kineticCylinder (d := d) r hr
      (-5 / 2 * r₀ ^ 2 + r ^ 2 / 2, GKEK.Phase.mk 0 0)) ≤
      (2 : ℝ≥0∞) ^ (4 * d + 2) *
        volume (GKEK.kineticCylinder (d := d) s hs
          (-5 / 2 * r₀ ^ 2 + s ^ 2 / 2, GKEK.Phase.mk 0 0)) := by
  let zR : ℝ × GKEK.Phase d :=
    (-5 / 2 * r₀ ^ 2 + r ^ 2 / 2, GKEK.Phase.mk 0 0)
  let zS : ℝ × GKEK.Phase d :=
    (-5 / 2 * r₀ ^ 2 + s ^ 2 / 2, GKEK.Phase.mk 0 0)
  have hvolR := (GKEK.Internal.Regularity.cylinders r hr zR).2.2.2
  have hvolS := (GKEK.Internal.Regularity.cylinders s hs zS).2.2.2
  have hpow : r ^ (4 * d + 2) ≤ (2 * s) ^ (4 * d + 2) := by
    gcongr
  have hcoeff :
      ENNReal.ofReal (r ^ (4 * d + 2)) ≤
        (2 : ℝ≥0∞) ^ (4 * d + 2) * ENNReal.ofReal (s ^ (4 * d + 2)) := by
    calc
      ENNReal.ofReal (r ^ (4 * d + 2)) ≤ ENNReal.ofReal ((2 * s) ^ (4 * d + 2)) :=
        ENNReal.ofReal_le_ofReal hpow
      _ = (2 : ℝ≥0∞) ^ (4 * d + 2) * ENNReal.ofReal (s ^ (4 * d + 2)) := by
        rw [mul_pow, ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ (4 * d + 2)),
          ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
  calc
    volume (GKEK.kineticCylinder r hr zR) =
        ENNReal.ofReal (r ^ (4 * d + 2)) *
          volume (GKEK.kineticCylinder (d := d) 1 (by norm_num)
            (0, GKEK.Phase.mk 0 0)) := hvolR
    _ ≤ ((2 : ℝ≥0∞) ^ (4 * d + 2) * ENNReal.ofReal (s ^ (4 * d + 2))) *
          volume (GKEK.kineticCylinder (d := d) 1 (by norm_num)
            (0, GKEK.Phase.mk 0 0)) := by gcongr
    _ = (2 : ℝ≥0∞) ^ (4 * d + 2) *
          volume (GKEK.kineticCylinder s hs zS) := by rw [hvolS]; ac_rfl

/-! The exact target carries the unused local alias `hμ`, which is also useful notation when reading
the target's `Classical.choose_spec`. -/
set_option linter.unusedVariables false in
/-- The parameters step in the proof of the weak and strong kinetic Harnack inequalities. The
selected threshold uses the actual witnesses from Theorem D at the prescribed structural value of
`δ`; the remaining claims are the fixed-cylinder nesting and volume comparison. -/
theorem weakHarnackParameters {d : ℕ} (hd : 0 < d) (lam Λ : ℝ) :
    let hD := GKEK.Internal.Regularity.measureToPointwiseTheorem (d := d) hd lam Λ
    let CD : ℝ := Classical.choose hD
    let hDspec := Classical.choose_spec hD
    let n : ℕ := 4 * d + 2
    let δ₀ : ℝ := 1 / ((60 * 210 : ℝ) ^ n)
    let δ : ℝ := δ₀ / (210 : ℝ) ^ n
    let hδ : 0 < δ := (by positivity)
    let hδ1 : δ < 1 := by
      have hn : 0 < n := by
        dsimp [n]
        omega
      have ha : (1 : ℝ) < (60 * 210 : ℝ) ^ n :=
        one_lt_pow₀ (by norm_num) (by exact hn.ne')
      have hb : (1 : ℝ) < (210 : ℝ) ^ n :=
        one_lt_pow₀ (by norm_num) (by exact hn.ne')
      have hδ0 : δ₀ < 1 := (div_lt_one (by positivity)).2 ha
      have hδ0den : δ₀ < (210 : ℝ) ^ n := lt_trans hδ0 hb
      dsimp [δ]
      exact (div_lt_one (by positivity)).2 hδ0den
    let hDδ := hDspec.2 δ hδ hδ1
    let μ : ℝ := Classical.choose hDδ
    let hμ := Classical.choose_spec hDδ
    let C : ℝ := CD * max 1 (δ * Real.log (2 / δ)) + Real.log 2
    ∃ M : ℝ,
      0 < C ∧ 0 < μ ∧ μ < 1 ∧
      Real.log (1 / μ) ≤ C * Real.rpow δ (-(8 * (d : ℝ) + 15)) * Real.log (2 / δ) ∧
      2 ≤ M ∧ 1 / μ < M ∧
      Real.log M ≤ C * Real.rpow δ (-(8 * (d : ℝ) + 16)) ∧
      let r₀ : ℝ := 1 / 20
      let α : ℕ → ℝ := fun k => r₀ / (2 * (7 : ℝ) ^ (k - 1))
      let Q : ℕ → Set (ℝ × GKEK.Phase d) := fun k =>
        GKEK.kineticCylinder (r₀ / 2 + α k) (by positivity)
          (-5 / 2 * r₀ ^ 2 + (r₀ / 2 + α k) ^ 2 / 2, GKEK.Phase.mk 0 0)
      Q 1 = GKEK.kineticCylinder r₀ (by norm_num)
          (-2 * r₀ ^ 2, GKEK.Phase.mk 0 0) ∧
      ∀ k : ℕ, 1 ≤ k →
        GKEK.kineticCylinder (r₀ / 2) (by positivity)
          (-19 / 8 * r₀ ^ 2, GKEK.Phase.mk 0 0) ⊆ Q (k + 1) ∧
        Q (k + 1) ⊆ Q k ∧
        volume (Q k) ≤ (2 : ℝ≥0∞) ^ n * volume (Q (k + 1)) := by
  let hD := GKEK.Internal.Regularity.measureToPointwiseTheorem (d := d) hd lam Λ
  let CD : ℝ := Classical.choose hD
  let hDspec := Classical.choose_spec hD
  let n : ℕ := 4 * d + 2
  let δ₀ : ℝ := 1 / ((60 * 210 : ℝ) ^ n)
  let δ : ℝ := δ₀ / (210 : ℝ) ^ n
  have hn : 0 < n := by dsimp [n]; omega
  have hδ : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    have ha : (1 : ℝ) < (60 * 210 : ℝ) ^ n := one_lt_pow₀ (by norm_num) hn.ne'
    have hb : (1 : ℝ) < (210 : ℝ) ^ n := one_lt_pow₀ (by norm_num) hn.ne'
    have hδ₀ : δ₀ < 1 := (div_lt_one (by positivity)).2 ha
    have hδ₀den : δ₀ < (210 : ℝ) ^ n := lt_trans hδ₀ hb
    dsimp [δ]
    exact (div_lt_one (by positivity)).2 hδ₀den
  let hDδ := hDspec.2 δ hδ hδ1
  let μ : ℝ := Classical.choose hDδ
  let hμ := Classical.choose_spec hDδ
  let C : ℝ := CD * max 1 (δ * Real.log (2 / δ)) + Real.log 2
  have hCD : 0 < CD := hDspec.1
  have hμpos : 0 < μ := hμ.1
  have hμlt : μ < 1 := hμ.2.1
  have hμlog := hμ.2.2.1
  have hC : 0 < C := by
    dsimp [C]
    have hmax : 0 < max 1 (δ * Real.log (2 / δ)) := by positivity
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hp : 0 < 8 * (d : ℝ) + 15 := by positivity
  have hp' : 0 < 8 * (d : ℝ) + 16 := by positivity
  have hpowShift :
      Real.rpow δ (-(8 * (d : ℝ) + 15)) =
        δ * Real.rpow δ (-(8 * (d : ℝ) + 16)) := by
    have hexp : -(8 * (d : ℝ) + 15) = 1 + (-(8 * (d : ℝ) + 16)) := by ring
    have hq : 1 < 8 * (d : ℝ) + 16 := by
      have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    calc
      Real.rpow δ (-(8 * (d : ℝ) + 15)) =
          Real.rpow δ (-(8 * (d : ℝ) + 16) + 1) := by
        rw [hexp]
        congr 1
        ring
      _ = Real.rpow δ (-(8 * (d : ℝ) + 16)) * δ :=
        Real.rpow_add_one' hδ.le (by linarith [hq])
      _ = δ * Real.rpow δ (-(8 * (d : ℝ) + 16)) := by ring
  have hlogFactor :
      CD * Real.rpow δ (-(8 * (d : ℝ) + 15)) * Real.log (2 / δ) ≤
        CD * max 1 (δ * Real.log (2 / δ)) *
          Real.rpow δ (-(8 * (d : ℝ) + 16)) := by
    rw [hpowShift]
    have hmax : δ * Real.log (2 / δ) ≤ max 1 (δ * Real.log (2 / δ)) :=
      le_max_right _ _
    calc
      CD * (δ * Real.rpow δ (-(8 * (d : ℝ) + 16))) * Real.log (2 / δ) =
          CD * (δ * Real.log (2 / δ)) *
            Real.rpow δ (-(8 * (d : ℝ) + 16)) := by ring
      _ ≤ CD * max 1 (δ * Real.log (2 / δ)) *
            Real.rpow δ (-(8 * (d : ℝ) + 16)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmax hCD.le)
          (Real.rpow_pos_of_pos hδ _).le
  have hpowOne : 1 ≤ Real.rpow δ (-(8 * (d : ℝ) + 16)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ (le_of_lt hδ1) (by linarith)
  have hlogTwo :
      Real.log 2 ≤ Real.log 2 * Real.rpow δ (-(8 * (d : ℝ) + 16)) := by
    have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    calc
      Real.log 2 = Real.log 2 * 1 := (mul_one _).symm
      _ ≤ Real.log 2 * Real.rpow δ (-(8 * (d : ℝ) + 16)) :=
        mul_le_mul_of_nonneg_left hpowOne hlog2
  have hlogM : Real.log (2 / μ) = Real.log 2 + Real.log (1 / μ) := by
    rw [show 2 / μ = 2 * (1 / μ) by ring,
      Real.log_mul (by norm_num) (by positivity)]
  have hlogArg : 1 < 2 / δ := by
    rw [lt_div_iff₀ hδ]
    nlinarith [hδ1]
  have hlogPos : 0 < Real.log (2 / δ) := Real.log_pos hlogArg
  have hCDle : CD ≤ C := by
    dsimp [C]
    calc
      CD = CD * 1 := (mul_one _).symm
      _ ≤ CD * max 1 (δ * Real.log (2 / δ)) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) hCD.le
      _ ≤ CD * max 1 (δ * Real.log (2 / δ)) + Real.log 2 := by
        exact le_add_of_nonneg_right (Real.log_pos (by norm_num)).le
  have hμbound :
      Real.log (1 / μ) ≤ C * Real.rpow δ (-(8 * (d : ℝ) + 15)) *
        Real.log (2 / δ) := by
    calc
      Real.log (1 / μ) ≤
          CD * Real.rpow δ (-(8 * (d : ℝ) + 15)) * Real.log (2 / δ) := hμlog
      _ ≤ C * Real.rpow δ (-(8 * (d : ℝ) + 15)) * Real.log (2 / δ) := by
        apply mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCDle (Real.rpow_pos_of_pos hδ _).le)
          hlogPos.le
  refine ⟨2 / μ, hC, hμpos, hμlt, ?_, ?_, ?_, ?_, ?_⟩
  · exact hμbound
  · exact (le_div_iff₀ hμpos).2 (by nlinarith [hμlt])
  · rw [div_lt_div_iff₀ hμpos hμpos]
    nlinarith [hμpos]
  · calc
      Real.log (2 / μ) = Real.log 2 + Real.log (1 / μ) := hlogM
      _ ≤ Real.log 2 +
            CD * Real.rpow δ (-(8 * (d : ℝ) + 15)) * Real.log (2 / δ) :=
        add_le_add (le_refl _) hμlog
      _ ≤ Real.log 2 * Real.rpow δ (-(8 * (d : ℝ) + 16)) +
            CD * max 1 (δ * Real.log (2 / δ)) *
              Real.rpow δ (-(8 * (d : ℝ) + 16)) :=
        add_le_add hlogTwo hlogFactor
      _ = C * Real.rpow δ (-(8 * (d : ℝ) + 16)) := by
        dsimp [C]
        ring
  · let r₀ : ℝ := 1 / 20
    let α : ℕ → ℝ := fun k => r₀ / (2 * (7 : ℝ) ^ (k - 1))
    let Q : ℕ → Set (ℝ × GKEK.Phase d) := fun k =>
      GKEK.kineticCylinder (r₀ / 2 + α k) (by positivity)
        (-5 / 2 * r₀ ^ 2 + (r₀ / 2 + α k) ^ 2 / 2, GKEK.Phase.mk 0 0)
    have hr₀ : 0 < r₀ := by norm_num [r₀]
    have hQoneRadius : r₀ / 2 + α 1 = r₀ := by
      dsimp [α]
      norm_num
    refine ⟨?_, ?_⟩
    · ext z
      simp only [GKEK.kineticCylinder]
      rw [hQoneRadius]
      norm_num [r₀]
    · intro k hk
      let a : ℝ := r₀ / 2 + α (k + 1)
      let b : ℝ := r₀ / 2 + α k
      have hαpos : 0 < α k := by
        dsimp [α]
        positivity
      have hαbound : α k ≤ r₀ / 2 := by
        dsimp [α]
        have hpow : 1 ≤ (7 : ℝ) ^ (k - 1) := one_le_pow₀ (by norm_num)
        apply (div_le_iff₀ (by positivity :
          0 < 2 * (7 : ℝ) ^ (k - 1))).2
        nlinarith [hr₀, hpow]
      have hratio : α k = 7 * α (k + 1) := by
        dsimp [α]
        have hkpow : (7 : ℝ) ^ k = (7 : ℝ) ^ (k - 1) * 7 := by
          calc
            (7 : ℝ) ^ k = (7 : ℝ) ^ (k - 1 + 1) :=
              congrArg (fun m : ℕ => (7 : ℝ) ^ m) (Nat.sub_add_cancel hk).symm
            _ = (7 : ℝ) ^ (k - 1) * 7 := pow_succ _ _
        rw [hkpow]
        field_simp
      have hαnextpos : 0 < α (k + 1) := by
        dsimp [α]
        positivity
      have hαnextle : α (k + 1) ≤ α k := by
        rw [hratio]
        nlinarith only [hαnextpos]
      have hαnextSmall : α (k + 1) ≤ r₀ / 14 := by
        have hscaled : 7 * α (k + 1) ≤ r₀ / 2 := by
          rw [← hratio]
          exact hαbound
        nlinarith only [hscaled]
      have haPos : 0 < a := by
        dsimp [a]
        exact add_pos (half_pos hr₀) hαnextpos
      have hbPos : 0 < b := by
        dsimp [b]
        exact add_pos (half_pos hr₀) hαpos
      have haLower : r₀ / 2 ≤ a := by
        dsimp [a]
        exact le_add_of_nonneg_right hαnextpos.le
      have hba : a ≤ b := by
        dsimp [a, b]
        nlinarith only [hαnextle]
      have hvolumeRadius : b ≤ 2 * a := by
        dsimp [a, b]
        nlinarith only [hr₀, hαnextSmall, hratio]
      have hEarlier :
          GKEK.kineticCylinder (r₀ / 2) (by positivity)
            (-19 / 8 * r₀ ^ 2, GKEK.Phase.mk 0 0) ⊆ Q (k + 1) := by
        have hcenter :
            -19 / 8 * r₀ ^ 2 = -5 / 2 * r₀ ^ 2 + (r₀ / 2) ^ 2 / 2 := by ring
        have hmono := cParametersCenteredCylinderMono (d := d) r₀ (r₀ / 2) a
          (by positivity) haPos haLower
        simpa [Q, a, hcenter] using hmono
      have hNested : Q (k + 1) ⊆ Q k := by
        have hmono := cParametersCenteredCylinderMono (d := d) r₀ a b haPos hbPos hba
        simpa [Q, a, b] using hmono
      have hVolume : volume (Q k) ≤ (2 : ℝ≥0∞) ^ n * volume (Q (k + 1)) := by
        have hvolume := cParametersVolumeBound (d := d) r₀ a b haPos hbPos hvolumeRadius
        simpa [Q, a, b, n] using hvolume
      exact ⟨hEarlier, hNested, hVolume⟩

end GKEK.Internal.Regularity

end
