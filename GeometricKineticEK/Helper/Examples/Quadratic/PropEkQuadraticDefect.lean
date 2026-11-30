/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Thm.defect_of_powers
public import GeometricKineticEK.Helper.Examples.Defect.LemEkDefectPowersGibbsDomain
public import GeometricKineticEK.Helper.Examples.Quadratic.PropEkQuadraticProfiles
public import GeometricKineticEK.Helper.Examples.Quadratic.PropEkQuadraticRemainderBounds

/-!
# Quadratic saddle defect condition
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix NNReal

namespace GKEK.Internal.Examples.Quadratic

private theorem quadraticDefectPowerMeanThreeHalves (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) ^ (3 / 2 : ℝ) ≤ 2 * (u ^ (3 / 2 : ℝ) + v ^ (3 / 2 : ℝ)) := by
  let u' : ℝ≥0 := ⟨u, hu⟩
  let v' : ℝ≥0 := ⟨v, hv⟩
  have h := NNReal.rpow_add_le_mul_rpow_add_rpow u' v'
    (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have hcast : (u + v) ^ (3 / 2 : ℝ) ≤
      (2 : ℝ) ^ (1 / 2 : ℝ) * (u ^ (3 / 2 : ℝ) + v ^ (3 / 2 : ℝ)) := by
    have h' := NNReal.coe_le_coe.mpr h
    have h'' : (u + v) ^ (3 / 2 : ℝ) ≤
        (2 : ℝ) ^ ((3 / 2 : ℝ) - 1) * (u ^ (3 / 2 : ℝ) + v ^ (3 / 2 : ℝ)) := by
      change (u + v) ^ (3 / 2 : ℝ) ≤
        (2 : ℝ) ^ ((3 / 2 : ℝ) - 1) * (u ^ (3 / 2 : ℝ) + v ^ (3 / 2 : ℝ)) at h'
      exact h'
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at h''
    exact h''
  have hsqrt : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
    have hs : Real.sqrt 2 ≤ 2 := by
      apply Real.sqrt_le_iff.mpr
      constructor <;> norm_num
    simpa [Real.sqrt_eq_rpow] using hs
  have hsum : 0 ≤ u ^ (3 / 2 : ℝ) + v ^ (3 / 2 : ℝ) := by
    positivity
  exact hcast.trans (mul_le_mul_of_nonneg_right hsqrt hsum)

/-- The defect step in the proof of Proposition (prop:ek-quadratic): a fixed small quadratic bridge
satisfies the lower remainder and derivative-power hypotheses, hence the defect condition with scale
`ε^(3/4)`. -/
theorem propEkQuadraticDefect
    {d : ℕ} (hd : 0 < d) (U : GKEK.Pos d → ℝ) (γ : ℝ) (hγ : 0 < γ)
    (qs : GKEK.Pos d) (Hs : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (lam1 : ℝ)
    (e : GKEK.Pos d) (hA : GKEK.MorseIndexOne A lam1 e)
    (hExp : GKEK.QuadSaddleExpansion U qs Hs A)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (hChart : GKEK.DiffChart γ (GKEK.qsNormal γ lam1 e) E P
      (GKEK.qsDiff γ lam1))
    (ϑ : ℝ) (hϑ₀ : 0 < ϑ) (hϑ₁ : ϑ < 1) :
    let μ := GKEK.qsRate γ lam1
    let a := GKEK.qsDiff γ lam1
    let z : GKEK.Phase d := GKEK.Phase.mk qs 0
    let g : ℝ → ℝ := fun s => μ / (2 * a) * s ^ 2
    let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
      fun y => (1 / 2) * GKEK.hamHessForm A (E y)
    let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y =>
      GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
    ∃ C rₛ₀ : ℝ, 0 ≤ C ∧ 0 < rₛ₀ ∧ ∀ rs ∈ Ioc 0 rₛ₀,
      (∀ s y, g s < 4 * rs → G y < rs →
        R s y ≥ -ϑ * G y - C * g s ^ (3 / 2 : ℝ)) ∧
      GKEK.DiffDefect U z P Hs
        ({s | g s < 4 * rs}, {y | G y < rs}) g G (fun ε => ε ^ (3 / 4 : ℝ)) := by
  classical
  let μ : ℝ := GKEK.qsRate γ lam1
  let a : ℝ := GKEK.qsDiff γ lam1
  let z : GKEK.Phase d := GKEK.Phase.mk qs 0
  let g : ℝ → ℝ := fun s => μ / (2 * a) * s ^ 2
  let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
    fun y => (1 / 2) * GKEK.hamHessForm A (E y)
  let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y =>
    GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
  change ∃ C rₛ₀ : ℝ, 0 ≤ C ∧ 0 < rₛ₀ ∧ ∀ rs ∈ Ioc 0 rₛ₀,
    (∀ s y, g s < 4 * rs → G y < rs →
      R s y ≥ -ϑ * G y - C * g s ^ (3 / 2 : ℝ)) ∧
    GKEK.DiffDefect U z P Hs
      ({s | g s < 4 * rs}, {y | G y < rs}) g G (fun ε => ε ^ (3 / 4 : ℝ))
  have hμ : 0 < μ := by
    have hlam : 0 < lam1 := hA.2.1
    unfold μ GKEK.qsRate
    have hroot : γ < Real.sqrt (γ ^ 2 + 4 * lam1) := by
      apply Real.lt_sqrt_of_sq_lt
      have hfour : 0 < 4 * lam1 := mul_pos (by norm_num) hlam
      nlinarith only [hfour, hγ]
    linarith
  have hnormal : (GKEK.qsNormal γ lam1 e).p ≠ 0 := hChart.2.1
  have haEq : a = γ * ‖(GKEK.qsNormal γ lam1 e).p‖ ^ 2 := hChart.2.2.2.1
  have ha : 0 < a := by
    rw [haEq]
    exact mul_pos hγ (sq_pos_of_pos (norm_pos_iff.mpr hnormal))
  have hc : 0 < μ / (2 * a) := div_pos hμ (mul_pos (by norm_num) ha)
  obtain ⟨rRem, C₀, hrRem, hC₀, hRemainder⟩ :=
    propEkQuadraticRemainderBounds hd U γ hγ qs Hs A lam1 e hA hExp E P hChart
  obtain ⟨rProf, Cprof, rsProf, hrProf, hCprof, hrsProf, h4rsProf, hProfiles⟩ :=
    propEkQuadraticProfiles hd U γ hγ qs Hs A lam1 e hA hExp E P hChart
  let C : ℝ := max (2 * C₀) Cprof
  have hC : 0 ≤ C := le_trans hCprof (le_max_right _ _)
  have hCscale : 2 * C₀ ≤ C := le_max_left _ _
  have hC₀C : C₀ ≤ C := le_trans (by linarith [hC₀]) hCscale
  have hCden : 0 < C + 1 := by linarith
  let absorbRadius : ℝ := (ϑ / (C + 1)) ^ 2
  let rs₀ : ℝ := min rsProf (min (rRem / 8) absorbRadius)
  have hrs₀ : 0 < rs₀ := by
    dsimp [rs₀, absorbRadius]
    refine lt_min hrsProf (lt_min ?_ ?_)
    · exact div_pos hrRem (by norm_num)
    · exact sq_pos_of_pos (div_pos hϑ₀ hCden)
  have hAbsorb : ∀ y, 0 ≤ G y → G y < absorbRadius →
      C * G y ^ (3 / 2 : ℝ) ≤ ϑ * G y := by
    intro y hGy hGylt
    let K : ℝ := ϑ / (C + 1)
    have hK : 0 ≤ K := le_of_lt (div_pos hϑ₀ hCden)
    have hGlt : G y < K ^ 2 := by simpa [K, absorbRadius] using hGylt
    have hGroot : G y ^ (1 / 2 : ℝ) ≤ K := by
      have hsqrt : Real.sqrt (G y) ≤ K :=
        Real.sqrt_le_iff.mpr ⟨hK, le_of_lt hGlt⟩
      rw [Real.sqrt_eq_rpow] at hsqrt
      exact hsqrt
    have hGpow : G y ^ (3 / 2 : ℝ) ≤ G y * (ϑ / (C + 1)) := by
      by_cases hGzero : G y = 0
      · simp [hGzero, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
      · have hGpos : 0 < G y := lt_of_le_of_ne hGy (Ne.symm hGzero)
        have hEq : G y ^ (3 / 2 : ℝ) = G y * G y ^ (1 / 2 : ℝ) := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
            Real.rpow_add hGpos 1 (1 / 2 : ℝ)]
          rw [Real.rpow_one]
        rw [hEq]
        exact mul_le_mul_of_nonneg_left hGroot hGy
    have hCmul : C * (ϑ / (C + 1)) ≤ ϑ := by
      have hratio : C / (C + 1) ≤ 1 := by
        apply (div_le_iff₀ hCden).2
        linarith
      calc
        C * (ϑ / (C + 1)) = ϑ * (C / (C + 1)) := by
          field_simp [ne_of_gt hCden]
        _ ≤ ϑ := mul_le_of_le_one_right hϑ₀.le hratio
    calc
      C * G y ^ (3 / 2 : ℝ) ≤ C * (G y * (ϑ / (C + 1))) :=
        mul_le_mul_of_nonneg_left hGpow hC
      _ = (C * (ϑ / (C + 1))) * G y := by ring
      _ ≤ ϑ * G y := mul_le_mul_of_nonneg_right hCmul hGy
  refine ⟨C, rs₀, hC, hrs₀, ?_⟩
  intro rs hrs
  have hrsleProf : rs ≤ rsProf := le_trans hrs.2 (min_le_left _ _)
  have hrsleRem : rs ≤ rRem / 8 := le_trans hrs.2 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hrsleAbsorb : rs ≤ absorbRadius :=
    le_trans hrs.2 (le_trans (min_le_right _ _) (min_le_right _ _))
  have h4rsRem : 4 * rs < rRem := by
    have := hrsleRem
    nlinarith only [hrRem, this]
  have hrsRem : rs < rRem := by
    have := hrsleRem
    nlinarith only [hrRem, this]
  have hprof : GKEK.DiffProfiles U z P Hs rs
      ({s | g s < 4 * rs}, {y | G y < rs}) rProf g G
      (fun t => Cprof * t ^ (3 / 2 : ℝ)) :=
    hProfiles rs ⟨hrs.1, hrsleProf⟩
  have hGnonneg' : ∀ y, 0 ≤ G y := by
    intro y
    have hprof' := hprof
    unfold GKEK.DiffProfiles at hprof'
    exact hprof'.2.2.2.2.1 y
  have hgNonneg : ∀ s, 0 ≤ g s := by
    intro s
    dsimp [g]
    positivity
  have hRpoint : ∀ p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)),
      p ∈ ({s | g s < 4 * rs} ×ˢ {y | G y < rs}) →
      -ϑ * G p.2 - C * g p.1 ^ (3 / 2 : ℝ) ≤ R p.1 p.2 ∧
        |deriv (fun s => R s p.2) p.1| ≤
          C * (|p.1| ^ (2 : ℝ) * G p.2 ^ (0 : ℝ) +
            |p.1| ^ (0 : ℝ) * G p.2 ^ (1 : ℝ)) := by
    intro p hp
    rcases hp with ⟨hgs, hGy⟩
    have hgsRem : g p.1 < rRem := lt_trans hgs h4rsRem
    have hGyRem : G p.2 < rRem := lt_trans hGy hrsRem
    have hrem := hRemainder p.1 p.2 hgsRem hGyRem
    have hpow := quadraticDefectPowerMeanThreeHalves (g p.1) (G p.2)
      (hgNonneg p.1)
      (hGnonneg' p.2)
    have hvalue : R p.1 p.2 ≥
        -C * (g p.1) ^ (3 / 2 : ℝ) - C * (G p.2) ^ (3 / 2 : ℝ) := by
      have hsplit := quadraticDefectPowerMeanThreeHalves (g p.1) (G p.2)
        (hgNonneg p.1)
        (hGnonneg' p.2)
      have hsum : 0 ≤ (g p.1) ^ (3 / 2 : ℝ) + (G p.2) ^ (3 / 2 : ℝ) :=
        add_nonneg (Real.rpow_nonneg (hgNonneg p.1) _)
          (Real.rpow_nonneg (hGnonneg' p.2) _)
      have hbound' : C₀ * (g p.1 + G p.2) ^ (3 / 2 : ℝ) ≤
          C * ((g p.1) ^ (3 / 2 : ℝ) + (G p.2) ^ (3 / 2 : ℝ)) := by
        calc
          _ ≤ C₀ * (2 * ((g p.1) ^ (3 / 2 : ℝ) + (G p.2) ^ (3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hsplit hC₀
          _ = (2 * C₀) * ((g p.1) ^ (3 / 2 : ℝ) + (G p.2) ^ (3 / 2 : ℝ)) := by ring
          _ ≤ C * ((g p.1) ^ (3 / 2 : ℝ) + (G p.2) ^ (3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hCscale hsum
      calc
        R p.1 p.2 ≥ -|R p.1 p.2| := neg_abs_le _
        _ ≥ -C₀ * (g p.1 + G p.2) ^ (3 / 2 : ℝ) := by
          simpa only [neg_mul] using (neg_le_neg hrem.1)
        _ ≥ -C * ((g p.1) ^ (3 / 2 : ℝ) + (G p.2) ^ (3 / 2 : ℝ)) := by
          linarith only [hbound']
        _ = -C * (g p.1) ^ (3 / 2 : ℝ) - C * (G p.2) ^ (3 / 2 : ℝ) := by ring
    have hGyAbsorb : G p.2 < absorbRadius := lt_of_lt_of_le hGy hrsleAbsorb
    have hAbsorb' := hAbsorb p.2 (hGnonneg' p.2) hGyAbsorb
    have hderivBase : |deriv (fun s => R s p.2) p.1| ≤
        C * (p.1 ^ 2 + G p.2) := by
      have hderiv := hrem.2
      have hnonneg : 0 ≤ p.1 ^ 2 + G p.2 := add_nonneg (sq_nonneg _) (hGnonneg' _)
      calc
        _ ≤ C₀ * (p.1 ^ 2 + G p.2) := hderiv
        _ ≤ C * (p.1 ^ 2 + G p.2) := by
          exact mul_le_mul_of_nonneg_right hC₀C hnonneg
    have hpowSum :
        |p.1| ^ (2 : ℝ) * G p.2 ^ (0 : ℝ) +
          |p.1| ^ (0 : ℝ) * G p.2 ^ (1 : ℝ) = p.1 ^ 2 + G p.2 := by
      simp [sq_abs]
    constructor
    · linarith only [hvalue, hAbsorb']
    · rw [hpowSum]
      exact hderivBase
  have hR : let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y =>
      GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
      ; ∀ᵐ p ∂(volume.restrict ({s | g s < 4 * rs} ×ˢ {y | G y < rs})),
        -ϑ * G p.2 - C * g p.1 ^ (3 / 2 : ℝ) ≤ R p.1 p.2 ∧
          |deriv (fun s => R s p.2) p.1| ≤
            C * (|p.1| ^ (2 : ℝ) * G p.2 ^ (0 : ℝ) +
              |p.1| ^ (0 : ℝ) * G p.2 ^ (1 : ℝ)) := by
    dsimp only
    have hdomain := GKEK.Internal.Examples.Defect.gibbs_domain U z P Hs rs rProf
      ({s | g s < 4 * rs}, {y | G y < rs}) g G
      (fun t => Cprof * t ^ (3 / 2 : ℝ)) hprof
    have hmeas : MeasurableSet ({s | g s < 4 * rs} ×ˢ {y | G y < rs}) := by
      apply MeasurableSet.prod
      · exact hdomain.1.measurableSet
      · exact hdomain.2.2.2.2.1.measurableSet
    filter_upwards [MeasureTheory.ae_restrict_mem hmeas] with p hp
    exact hRpoint p hp
  let r : Fin 2 → ℝ := ![2, 0]
  let ν : Fin 2 → ℝ := ![0, 1]
  have hr : ∀ j : Fin 2, 0 ≤ r j := by
    intro j
    fin_cases j <;> norm_num [r]
  have hν : ∀ j : Fin 2, 0 ≤ ν j := by
    intro j
    fin_cases j <;> norm_num [ν]
  have hσj : ∀ j : Fin 2,
      1 < (3 / 4 : ℝ) * (r j + 1) / 2 + ν j := by
    intro j
    fin_cases j <;> norm_num [r, ν]
  have hIcc : ∀ rs, 0 < rs → ∃ h : ℝ, 0 < h ∧
      Set.Icc (-h) h ⊆ {s | g s < 4 * rs} ∧
      ∀ s, |s| ≤ h → μ / (2 * a) * |s| ^ (2 : ℝ) ≤ g s := by
    intro rs hrs
    let h : ℝ := Real.sqrt (rs / (μ / (2 * a)))
    have hh : 0 < h := by
      dsimp [h]
      exact Real.sqrt_pos.2 (div_pos hrs hc)
    have hsquare : h ^ 2 = rs / (μ / (2 * a)) := by
      dsimp [h]
      exact Real.sq_sqrt (div_nonneg (le_of_lt hrs) hc.le)
    refine ⟨h, hh, ?_, ?_⟩
    · intro s hs
      have hsabs : |s| ≤ h := abs_le.mpr ⟨hs.1, hs.2⟩
      have hsq : |s| ^ 2 ≤ h ^ 2 := by
        nlinarith only [abs_nonneg s, hsabs, sq_nonneg (h - |s|)]
      have hprofile : g s ≤ rs := by
        dsimp [g]
        calc
          μ / (2 * a) * s ^ 2 = μ / (2 * a) * |s| ^ 2 := by rw [sq_abs]
          _ ≤ μ / (2 * a) * h ^ 2 := mul_le_mul_of_nonneg_left hsq hc.le
          _ = rs := by rw [hsquare]; field_simp [ne_of_gt hc]
      have hstrict : rs < 4 * rs := by nlinarith only [hrs]
      exact lt_of_le_of_lt hprofile hstrict
    · intro s hs
      have hpow : |s| ^ (2 : ℝ) = s ^ 2 := by
        rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq_abs]
      rw [hpow]
  have ⟨h, hh, hhI, hgpow⟩ := hIcc rs hrs.1
  have hR' : let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y =>
      GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
      ; ∀ᵐ p ∂(volume.restrict ({s | g s < 4 * rs} ×ˢ {y | G y < rs})),
        -ϑ * G p.2 - C * g p.1 ^ (3 / 2 : ℝ) ≤ R p.1 p.2 ∧
          |deriv (fun s => R s p.2) p.1| ≤ C * ∑ j : Fin 2,
            |p.1| ^ r j * G p.2 ^ ν j := by
    dsimp only [R]
    filter_upwards [hR] with p hp
    refine ⟨hp.1, ?_⟩
    have hsum : ∑ j : Fin 2, |p.1| ^ r j * G p.2 ^ ν j =
        |p.1| ^ (2 : ℝ) * G p.2 ^ (0 : ℝ) +
          |p.1| ^ (0 : ℝ) * G p.2 ^ (1 : ℝ) := by
      rw [Fin.sum_univ_two]
      simp [r, ν]
    rw [hsum]
    exact hp.2
  have hdefect := GKEK.defect_of_powers U z P Hs rs rProf
    ({s | g s < 4 * rs}, {y | G y < rs}) g G
    (fun t => Cprof * t ^ (3 / 2 : ℝ)) hprof
    (2 : ℝ) (μ / (2 * a)) h (by norm_num) hc hh hhI hgpow
    C ϑ (3 / 2 : ℝ) (le_of_lt hϑ₀) hϑ₁ (by norm_num)
    2 r ν hr hν hR' (3 / 4 : ℝ) (by norm_num) (by norm_num)
    (by norm_num) hσj
  refine ⟨?_, hdefect⟩
  intro s y hgs hGy
  have hgsRem : g s < rRem := lt_trans hgs h4rsRem
  have hGyRem : G y < rRem := lt_trans hGy hrsRem
  have hrem := hRemainder s y hgsRem hGyRem
  have hpow := quadraticDefectPowerMeanThreeHalves (g s) (G y) (hgNonneg s) (hGnonneg' y)
  have hvalue : R s y ≥ -C * g s ^ (3 / 2 : ℝ) - C * G y ^ (3 / 2 : ℝ) := by
    have hsum : 0 ≤ g s ^ (3 / 2 : ℝ) + G y ^ (3 / 2 : ℝ) :=
      add_nonneg (Real.rpow_nonneg (hgNonneg s) _)
        (Real.rpow_nonneg (hGnonneg' y) _)
    have hbound' : C₀ * (g s + G y) ^ (3 / 2 : ℝ) ≤
        C * (g s ^ (3 / 2 : ℝ) + G y ^ (3 / 2 : ℝ)) := by
      calc
        _ ≤ C₀ * (2 * (g s ^ (3 / 2 : ℝ) + G y ^ (3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow hC₀
        _ = (2 * C₀) * (g s ^ (3 / 2 : ℝ) + G y ^ (3 / 2 : ℝ)) := by ring
        _ ≤ C * (g s ^ (3 / 2 : ℝ) + G y ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hCscale hsum
    calc
      R s y ≥ -|R s y| := neg_abs_le _
      _ ≥ -C₀ * (g s + G y) ^ (3 / 2 : ℝ) := by
        simpa only [neg_mul] using (neg_le_neg hrem.1)
      _ ≥ -C * (g s ^ (3 / 2 : ℝ) + G y ^ (3 / 2 : ℝ)) := by
        linarith only [hbound']
      _ = -C * g s ^ (3 / 2 : ℝ) - C * G y ^ (3 / 2 : ℝ) := by ring
  have hAbsorb' := hAbsorb y (hGnonneg' y) (lt_of_lt_of_le hGy hrsleAbsorb)
  linarith only [hvalue, hAbsorb']
end GKEK.Internal.Examples.Quadratic

end
