/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.Phase_mk
public import GeometricKineticEK.Frozen.Defs.Chart
public import GeometricKineticEK.Frozen.Defs.ham
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Frozen.Defs.IsPenalizedSolution
public import GeometricKineticEK.Frozen.Defs.hitTime
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Frozen.Defs.capDiff
public import GeometricKineticEK.Frozen.Defs.QuadMin
public import GeometricKineticEK.Frozen.Defs.DiffChart
public import GeometricKineticEK.Frozen.Defs.DiffProfiles
public import GeometricKineticEK.Frozen.Defs.DiffGlobal
public import GeometricKineticEK.Frozen.Defs.DiffDefect
public import GeometricKineticEK.Frozen.Defs.DiffPlacement
public import GeometricKineticEK.Frozen.Defs.qsRate
public import GeometricKineticEK.Frozen.Defs.qsNormal
public import GeometricKineticEK.Frozen.Defs.qsDiff
public import GeometricKineticEK.Frozen.Defs.hamHessForm
public import GeometricKineticEK.Frozen.Defs.MorseIndexOne
public import GeometricKineticEK.Frozen.Defs.QuadSaddleExpansion

import GeometricKineticEK.Helper.Examples.Quadratic.PropEkQuadraticRemainderBounds
import GeometricKineticEK.Helper.Examples.Quadratic.PropEkQuadraticProfiles
import GeometricKineticEK.Helper.Examples.Quadratic.PropEkQuadraticDefect
import GeometricKineticEK.Helper.Examples.Quadratic.PropEkQuadraticCapacity
import GeometricKineticEK.Helper.Examples.Quadratic.PropEkQuadraticTime
import GeometricKineticEK.Helper.Examples.Quadratic.PropEkQuadraticUniformTime
import GeometricKineticEK.Helper.Examples.Quadratic.PropEkQuadraticRemainderJet
import GeometricKineticEK.Helper.Examples.Quadratic.PropEkQuadraticCommonNeighborhood

/-!
# Provider for the frozen anchor `GKEK.ek_quadratic_saddle`

The provider proves `GKEK.Internal.ek_quadratic_saddle` with the type of the frozen anchor
`GeometricKineticEK/Frozen/Thm/ek_quadratic_saddle.lean`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics GKEK
open scoped ENNReal NNReal Laplacian
open GKEK.Raw
open scoped Matrix

set_option linter.style.longLine false

namespace GKEK.Internal

variable {d : ℕ}

private theorem quadraticOmegaSmall (C rs : ℝ) (hC : 0 ≤ C)
    (hrs : rs ≤ 1 / (256 * (C + 1) ^ 2)) :
    ∀ t ∈ Icc (0 : ℝ) (4 * rs), C * t ^ (3 / 2 : ℝ) ≤ t / 8 := by
  intro t ht
  by_cases ht0 : t = 0
  · simp [ht0]
  have htpos : 0 < t := by
    rcases lt_or_eq_of_le ht.1 with h | h
    · exact h
    · exact (ht0 h.symm).elim
  have hC1 : 0 < C + 1 := by linarith
  have hsquare : t ≤ (1 / (8 * (C + 1))) ^ 2 := by
    calc
      t ≤ 4 * rs := ht.2
      _ ≤ 4 * (1 / (256 * (C + 1) ^ 2)) :=
        mul_le_mul_of_nonneg_left hrs (by norm_num)
      _ = (1 / (8 * (C + 1))) ^ 2 := by field_simp [ne_of_gt hC1]; ring
  have hsqrt : Real.sqrt t ≤ 1 / (8 * (C + 1)) := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith only [hsquare]
  have hroot : t ^ (1 / 2 : ℝ) ≤ 1 / (8 * (C + 1)) := by
    rw [← Real.sqrt_eq_rpow]
    exact hsqrt
  have hpow : t ^ (3 / 2 : ℝ) = t * t ^ (1 / 2 : ℝ) := by
    calc
      t ^ (3 / 2 : ℝ) = t ^ ((1 : ℝ) + 1 / 2) := by congr 1; norm_num
      _ = t ^ (1 : ℝ) * t ^ (1 / 2 : ℝ) := Real.rpow_add htpos _ _
      _ = t * t ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
  have hmul : C * t ^ (1 / 2 : ℝ) ≤ (C + 1) * (1 / (8 * (C + 1))) :=
    mul_le_mul (by linarith) hroot (Real.rpow_nonneg ht.1 _) (le_of_lt hC1)
  rw [hpow]
  calc
    C * (t * t ^ (1 / 2 : ℝ)) = t * (C * t ^ (1 / 2 : ℝ)) := by ring
    _ ≤ t * ((C + 1) * (1 / (8 * (C + 1)))) :=
      mul_le_mul_of_nonneg_left hmul (le_of_lt htpos)
    _ = t / 8 := by field_simp [ne_of_gt hC1]

private theorem quadraticDiffProfilesScaleShrink {d : ℕ}
    (U : GKEK.Pos d → ℝ) (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (Hs rs r r' : ℝ)
    (I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (C₀ C : ℝ) (hr' : 0 < r') (hrle : r' ≤ r)
    (hC₀le : C₀ ≤ C) (hC : 0 ≤ C)
    (h : GKEK.DiffProfiles U z P Hs rs I r g G (fun t => C₀ * t ^ (3 / 2 : ℝ)))
    (h4rs : 4 * rs < r')
    (hωSmall : ∀ t ∈ Icc (0 : ℝ) (4 * rs), C * t ^ (3 / 2 : ℝ) ≤ t / 8) :
    GKEK.DiffProfiles U z P Hs rs I r' g G (fun t => C * t ^ (3 / 2 : ℝ)) := by
  change 0 < r ∧ ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ G ∧
    (∀ s, 0 ≤ g s) ∧ (∀ y, 0 ≤ G y) ∧ g 0 = 0 ∧ G 0 = 0 ∧
    Bornology.IsBounded {s | g s < r} ∧ Bornology.IsBounded {y | G y < r} ∧
    Hs = GKEK.ham U z ∧ MonotoneOn (fun t => C₀ * t ^ (3 / 2 : ℝ)) (Set.Icc 0 r) ∧
    (∀ t ∈ Set.Icc 0 r, 0 ≤ C₀ * t ^ (3 / 2 : ℝ)) ∧
    C₀ * (0 : ℝ) ^ (3 / 2 : ℝ) = 0 ∧
    Tendsto (fun t => C₀ * t ^ (3 / 2 : ℝ) / t) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    (∀ s y, g s < r → G y < r →
      |GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)| ≤
        C₀ * g s ^ (3 / 2 : ℝ) + C₀ * G y ^ (3 / 2 : ℝ)) ∧
    0 < rs ∧ 4 * rs < r ∧
    (∀ t ∈ Set.Icc 0 (4 * rs), C₀ * t ^ (3 / 2 : ℝ) ≤ t / 8) ∧
    I = ({s | g s < 4 * rs}, {y | G y < rs}) at h
  rcases h with ⟨hpos, hrest⟩
  rcases hrest with ⟨hconvG, hrest⟩
  rcases hrest with ⟨hconvH, hrest⟩
  rcases hrest with ⟨hgNonneg, hrest⟩
  rcases hrest with ⟨hGNonneg, hrest⟩
  rcases hrest with ⟨hgZero, hrest⟩
  rcases hrest with ⟨hGZero, hrest⟩
  rcases hrest with ⟨hBoundg, hrest⟩
  rcases hrest with ⟨hBoundG, hrest⟩
  rcases hrest with ⟨hHs, hrest⟩
  rcases hrest with ⟨_hωMono, hrest⟩
  rcases hrest with ⟨_hωNonneg, hrest⟩
  rcases hrest with ⟨_hωZero, hrest⟩
  rcases hrest with ⟨_hωTendsto, hrest⟩
  rcases hrest with ⟨hError, hbridge⟩
  rcases hbridge with ⟨hrs, _h4rsOld, _hωSmallOld, hI⟩
  have hpow : Tendsto (fun t : ℝ => t ^ (1 / 2 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ => t ^ (1 / 2 : ℝ)) 0 :=
      continuousAt_id.rpow_const (Or.inr (by norm_num))
    simpa using hc.continuousWithinAt.tendsto
  have hmul := hpow.const_mul C
  have hEq : (fun t : ℝ => (C * t ^ (3 / 2 : ℝ)) / t) =ᶠ[𝓝[>] (0 : ℝ)]
      fun t => C * t ^ (1 / 2 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ne_of_gt ht
    have hpower : t ^ (1 / 2 : ℝ) = t ^ (3 / 2 : ℝ) / t := by
      calc
        t ^ (1 / 2 : ℝ) = t ^ ((3 / 2 : ℝ) - 1) := by congr 1; norm_num
        _ = t ^ (3 / 2 : ℝ) / t := by rw [Real.rpow_sub ht (3 / 2 : ℝ) 1]; simp
    calc
      (C * t ^ (3 / 2 : ℝ)) / t = C * (t ^ (3 / 2 : ℝ) / t) := by ring
      _ = C * t ^ (1 / 2 : ℝ) := by rw [← hpower]
  have hTendsto : Tendsto (fun t => C * t ^ (3 / 2 : ℝ) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (Filter.tendsto_congr' hEq).mpr (by simpa using hmul)
  refine ⟨hr', hconvG, hconvH, hgNonneg, hGNonneg, hgZero, hGZero, ?_, ?_, hHs,
    ?_, ?_, by simp, hTendsto, ?_, hrs, h4rs, hωSmall, hI⟩
  · apply Bornology.IsBounded.subset hBoundg
    intro s hs
    exact lt_of_lt_of_le hs hrle
  · apply Bornology.IsBounded.subset hBoundG
    intro y hy
    exact lt_of_lt_of_le hy hrle
  · intro x hx y hy hxy
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hx.1 hxy (by norm_num : 0 ≤ (3 / 2 : ℝ))) hC
  · intro t ht
    exact mul_nonneg hC (Real.rpow_nonneg ht.1 _)
  · intro s y hs hy
    have hOld := hError s y (lt_of_lt_of_le hs hrle) (lt_of_lt_of_le hy hrle)
    calc
      |GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)| ≤
          C₀ * g s ^ (3 / 2 : ℝ) + C₀ * G y ^ (3 / 2 : ℝ) := by simpa using hOld
      _ ≤ C * g s ^ (3 / 2 : ℝ) + C * G y ^ (3 / 2 : ℝ) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right hC₀le (Real.rpow_nonneg (hgNonneg s) _)
        · exact mul_le_mul_of_nonneg_right hC₀le (Real.rpow_nonneg (hGNonneg y) _)

/-- Provider for Proposition (prop:ek-quadratic). -/
theorem ek_quadratic_saddle (hd0 : 0 < d) (hd : Module.finrank ℝ (Phase d) = (2 * d - 1) + 1)
    (U : Pos d → ℝ) (γ : ℝ) (hγ : 0 < γ) (qs : Pos d) (Hs : ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (lam1 : ℝ) (e : Pos d) (hA : MorseIndexOne A lam1 e)
    (hexp : QuadSaddleExpansion U qs Hs A)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] Phase d)
    (P : Chart (2 * d - 1) ≃L[ℝ] Phase d)
    (hchart : DiffChart γ (qsNormal γ lam1 e) E P (qsDiff γ lam1)) :
    let μ := qsRate γ lam1
    let a := qsDiff γ lam1
    let z : Phase d := Phase.mk qs 0
    let n : Phase d := qsNormal γ lam1 e
    let g : ℝ → ℝ := fun s => μ / (2 * a) * s ^ 2
    let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun y => (1 / 2) * hamHessForm A (E y)
    let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
      fun s y => ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
    ∃ rs₀ > 0,
      (∃ r₀ C : ℝ, 0 < r₀ ∧ 4 * rs₀ < r₀ ∧ 0 ≤ C ∧
        ContDiffOn ℝ 3 (fun c : Chart (2 * d - 1) => R (WithLp.ofLp c).1 (WithLp.ofLp c).2)
          {c | g (WithLp.ofLp c).1 < r₀ ∧ G (WithLp.ofLp c).2 < r₀} ∧
        R 0 0 = 0 ∧
        fderiv ℝ (fun c : Chart (2 * d - 1) => R (WithLp.ofLp c).1 (WithLp.ofLp c).2) 0 = 0 ∧
        fderiv ℝ (fderiv ℝ (fun c : Chart (2 * d - 1) => R (WithLp.ofLp c).1 (WithLp.ofLp c).2)) 0
          = 0 ∧
        (∀ s y, g s < r₀ → G y < r₀ →
          |R s y| ≤ C * (g s + G y) ^ (3 / 2 : ℝ) ∧
          |deriv (fun s' => R s' y) s| ≤ C * (s ^ 2 + G y)) ∧
        ∀ rs ∈ Ioc 0 rs₀,
          DiffProfiles U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) r₀ g G
              (fun t => C * t ^ (3 / 2 : ℝ)) ∧
          DiffDefect U z P Hs ({s | g s < 4 * rs}, {y | G y < rs}) g G
              (fun ε => ε ^ (3 / 4 : ℝ))) ∧
      (∀ rs ∈ Ioc 0 rs₀, ∀ qa qb : Pos d, Standing U qa qb →
        DiffGlobal U qa qb z n P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) g →
        ∀ lam, IsLevel U qa qb lam → ∀ A' B' : Set (Phase d),
          IsTerminal U lam qa A' → IsTerminal U lam qb B' →
          DiffPlacement U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) A' →
          DiffPlacement U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) B' →
          (fun ε => (capDiff hd U P Hs a A' B' ε).toReal) ~[𝓝[>] (0 : ℝ)]
            fun ε => μ / (2 * Real.pi) * (2 * Real.pi * ε) ^ (d : ℝ) / Real.sqrt |A.det| *
              Real.exp (-Hs / ε)) ∧
      (∀ qa qb : Pos d, Standing U qa qb →
        ∀ Qa : Matrix (Fin d) (Fin d) ℝ, QuadMin U qa Qa →
        ∀ B' : Set (Phase d), ∃ V₀ ∈ 𝓝 (Phase.mk qa 0), ∀ rs ∈ Ioc 0 rs₀,
          DiffGlobal U qa qb z n P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) g →
          ∀ lam, IsLevel U qa qb lam → IsTerminal U lam qb B' →
          DiffPlacement U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) B' →
          ∀ A' ⊆ V₀, IsTerminal U lam qa A' →
          DiffPlacement U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) A' →
          ∀ w : ℝ → ℝ → ℝ → Phase d → ℝ,
            (∀ ε > 0, ∀ k > 0, IsPenalizedSolution U γ ε B' k (w ε k)) →
            ((fun ε => (Raw.hitTime (w ε) (Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)]
              fun ε => 2 * Real.pi / μ * Real.sqrt (|A.det| / Qa.det) *
                Real.exp ((Hs - U qa) / ε)) ∧
            ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V₀, Raw.hitTime (w ε) x < ∞ ∧
              |(Raw.hitTime (w ε) x).toReal / (2 * Real.pi / μ * Real.sqrt (|A.det| / Qa.det) *
                Real.exp ((Hs - U qa) / ε)) - 1| ≤ η) := by
    let μ := GKEK.qsRate γ lam1
    let a := GKEK.qsDiff γ lam1
    let z : GKEK.Phase d := GKEK.Phase.mk qs 0
    let n : GKEK.Phase d := GKEK.qsNormal γ lam1 e
    let g : ℝ → ℝ := fun s => μ / (2 * a) * s ^ 2
    let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
      fun y => (1 / 2) * GKEK.hamHessForm A (E y)
    let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
      fun s y => GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
    have hJet := GKEK.Internal.Examples.Quadratic.propEkQuadraticRemainderJet
      hd0 U γ hγ qs Hs A lam1 e hA hexp E P hchart
    have hBounds := GKEK.Internal.Examples.Quadratic.propEkQuadraticRemainderBounds
      hd0 U γ hγ qs Hs A lam1 e hA hexp E P hchart
    have hProfileData := GKEK.Internal.Examples.Quadratic.propEkQuadraticProfiles
      hd0 U γ hγ qs Hs A lam1 e hA hexp E P hchart
    have hDefectData := GKEK.Internal.Examples.Quadratic.propEkQuadraticDefect
      hd0 U γ hγ qs Hs A lam1 e hA hexp E P hchart (1 / 2 : ℝ) (by norm_num) (by norm_num)
    rcases hJet with ⟨rj, hrj, hContJet, hZero, hD1, hD2⟩
    rcases hBounds with ⟨rb, Cb, hrb, hCb, hRemainderBounds⟩
    rcases hProfileData with ⟨rp, Cp, rsP, hrp, hCp, hrsP, h4rsP, hProfile⟩
    rcases hDefectData with ⟨_Cd, rsD, _hCd, hrsD, hDefect⟩
    let r₀ : ℝ := min rb (min rp rj)
    let C : ℝ := max Cb Cp
    have hr₀ : 0 < r₀ := lt_min hrb (lt_min hrp hrj)
    have hr₀B : r₀ ≤ rb := min_le_left _ _
    have hr₀P : r₀ ≤ rp := (min_le_right _ _).trans (min_le_left _ _)
    have hr₀J : r₀ ≤ rj := (min_le_right _ _).trans (min_le_right _ _)
    have hCbC : Cb ≤ C := le_max_left _ _
    have hCpC : Cp ≤ C := le_max_right _ _
    have hC : 0 ≤ C := le_trans hCb (le_max_left _ _)
    let rs₀ : ℝ := min rsP (min rsD (min (r₀ / 8) (1 / (256 * (C + 1) ^ 2))))
    have hrs₀ : 0 < rs₀ := lt_min hrsP (lt_min hrsD (lt_min (by positivity) (by positivity)))
    have hrs₀P : rs₀ ≤ rsP := min_le_left _ _
    have hrs₀D : rs₀ ≤ rsD := (min_le_right _ _).trans (min_le_left _ _)
    have hrs₀R : rs₀ ≤ r₀ / 8 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hrs₀small : rs₀ ≤ 1 / (256 * (C + 1) ^ 2) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h4rs₀ : 4 * rs₀ < r₀ := by
      calc
        4 * rs₀ ≤ 4 * (r₀ / 8) := mul_le_mul_of_nonneg_left hrs₀R (by norm_num)
        _ = r₀ / 2 := by ring
        _ < r₀ := by linarith
    have hProfileAt := hProfile rsP ⟨hrsP, le_rfl⟩
    have hgNonneg : ∀ s, 0 ≤ g s := by
      change 0 < rp ∧ ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ G ∧
        (∀ s, 0 ≤ g s) ∧ (∀ y, 0 ≤ G y) ∧ _ at hProfileAt
      exact hProfileAt.2.2.2.1
    have hGNonneg : ∀ y, 0 ≤ G y := by
      change 0 < rp ∧ ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ G ∧
        (∀ s, 0 ≤ g s) ∧ (∀ y, 0 ≤ G y) ∧ _ at hProfileAt
      exact hProfileAt.2.2.2.2.1
    have hCont : ContDiffOn ℝ 3
        (fun c : GKEK.Chart (2 * d - 1) => R (WithLp.ofLp c).1 (WithLp.ofLp c).2)
        {c | g (WithLp.ofLp c).1 < r₀ ∧ G (WithLp.ofLp c).2 < r₀} := by
      apply hContJet.mono
      intro c hc
      exact ⟨lt_of_lt_of_le hc.1 hr₀J, lt_of_lt_of_le hc.2 hr₀J⟩
    have hRemainder : ∀ s y, g s < r₀ → G y < r₀ →
        |R s y| ≤ C * (g s + G y) ^ (3 / 2 : ℝ) ∧
          |deriv (fun s' => R s' y) s| ≤ C * (s ^ 2 + G y) := by
      intro s y hs hy
      have h := hRemainderBounds s y (lt_of_lt_of_le hs hr₀B) (lt_of_lt_of_le hy hr₀B)
      constructor
      · exact le_trans h.1 (mul_le_mul_of_nonneg_right hCbC
          (Real.rpow_nonneg (add_nonneg (hgNonneg s) (hGNonneg y)) _))
      · exact le_trans h.2 (mul_le_mul_of_nonneg_right hCbC
          (add_nonneg (sq_nonneg s) (hGNonneg y)))
    have hProfiles : ∀ rs ∈ Ioc 0 rs₀,
        GKEK.DiffProfiles U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs})
          r₀ g G (fun t => C * t ^ (3 / 2 : ℝ)) := by
      intro rs hrs
      have hrsP' : rs ∈ Ioc 0 rsP := ⟨hrs.1, le_trans hrs.2 (min_le_left _ _)⟩
      have h4rs : 4 * rs < r₀ := by
        calc
          4 * rs ≤ 4 * rs₀ := mul_le_mul_of_nonneg_left hrs.2 (by norm_num)
          _ < r₀ := h4rs₀
      have hωSmall := quadraticOmegaSmall C rs hC (le_trans hrs.2 hrs₀small)
      exact quadraticDiffProfilesScaleShrink U z P Hs rs rp r₀
        ({s | g s < 4 * rs}, {y | G y < rs}) g G Cp C hr₀ hr₀P hCpC hC
        (hProfile rs hrsP') h4rs hωSmall
    have hDefectFinal : ∀ rs ∈ Ioc 0 rs₀,
        GKEK.DiffDefect U z P Hs ({s | g s < 4 * rs}, {y | G y < rs})
          g G (fun ε => ε ^ (3 / 4 : ℝ)) := by
      intro rs hrs
      have hrsD' : rs ∈ Ioc 0 rsD := by
        exact ⟨hrs.1, le_trans hrs.2 hrs₀D⟩
      simpa only [z, g, G, μ, a] using (hDefect rs hrsD').2
    have hCapacityBranch : ∀ rs ∈ Ioc 0 rs₀, ∀ qa qb : GKEK.Pos d,
        GKEK.Standing U qa qb →
        GKEK.DiffGlobal U qa qb z n P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) g →
        ∀ lam, GKEK.IsLevel U qa qb lam → ∀ A' B' : Set (GKEK.Phase d),
          GKEK.IsTerminal U lam qa A' → GKEK.IsTerminal U lam qb B' →
          GKEK.DiffPlacement U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) A' →
          GKEK.DiffPlacement U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) B' →
          (fun ε => (GKEK.capDiff hd U P Hs a A' B' ε).toReal) ~[𝓝[>] (0 : ℝ)]
            fun ε => μ / (2 * Real.pi) * (2 * Real.pi * ε) ^ (d : ℝ) /
              Real.sqrt |A.det| * Real.exp (-Hs / ε) := by
      intro rs hrs qa qb hStanding' hGlobal lam hLevel A' B' hAterm hBterm hAplace hBplace
      have hCapacity := GKEK.Internal.Examples.Quadratic.propEkQuadraticCapacity
        hd U qa qb qs hStanding' γ hγ lam1 e A hA Hs hexp E P hchart
        r₀ C rs₀ hr₀ hC hrs₀ h4rs₀ hProfiles rs₀ hrs₀ hDefectFinal
      rcases hCapacity rs ⟨hrs, hrs⟩ hGlobal lam hLevel A' B' hAterm hBterm hAplace hBplace with
        ⟨ηA, ηB, _hSource, _hMassEquivalent, hCapacityEquivalent⟩
      simpa only [a, μ] using hCapacityEquivalent
    have hTimeBranch : ∀ qa qb : GKEK.Pos d, GKEK.Standing U qa qb →
        ∀ Qa : Matrix (Fin d) (Fin d) ℝ, GKEK.QuadMin U qa Qa →
        ∀ B' : Set (GKEK.Phase d), ∃ V₀ ∈ 𝓝 (GKEK.Phase.mk qa 0), ∀ rs ∈ Ioc 0 rs₀,
          GKEK.DiffGlobal U qa qb z n P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) g →
          ∀ lam, GKEK.IsLevel U qa qb lam → GKEK.IsTerminal U lam qb B' →
          GKEK.DiffPlacement U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) B' →
          ∀ A' ⊆ V₀, GKEK.IsTerminal U lam qa A' →
            GKEK.DiffPlacement U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) A' →
            ∀ w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ,
              (∀ ε > 0, ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B' k (w ε k)) →
              ((fun ε => (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0)).toReal) ~[
                𝓝[>] (0 : ℝ)] (fun ε => 2 * Real.pi / μ *
                Real.sqrt (|A.det| / Qa.det) * Real.exp ((Hs - U qa) / ε))) ∧
              ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V₀,
                GKEK.Raw.hitTime (w ε) x < ⊤ ∧
                |(GKEK.Raw.hitTime (w ε) x).toReal /
                  (2 * Real.pi / μ * Real.sqrt (|A.det| / Qa.det) *
                    Real.exp ((Hs - U qa) / ε)) - 1| ≤ η := by
      intro qa qb hStanding' Qa hQa B'
      obtain ⟨V₀, hV₀, _hV₀Open, _hBranch, hUniform⟩ :=
        GKEK.Internal.Examples.Quadratic.propEkQuadraticUniformTime
          hd0 hd U qa qb qs hStanding' Qa hQa γ hγ lam1 e A hA Hs hexp E P hchart
          r₀ C rs₀ rs₀ hr₀ hC hrs₀ h4rs₀ hrs₀ hProfiles hDefectFinal B'
      refine ⟨V₀, hV₀, ?_⟩
      intro rs hrs hGlobal lam hLevel hBterm hBplace A' hAsub hAterm hAplace w hw
      simpa only [z, n, g, G, μ] using
        hUniform rs ⟨hrs, hrs⟩ hGlobal lam hLevel hBterm hBplace A' hAsub hAterm hAplace w hw
    refine ⟨rs₀, hrs₀, ?_⟩
    refine ⟨?_, hCapacityBranch, hTimeBranch⟩
    refine ⟨r₀, C, hr₀, h4rs₀, hC, hCont, hZero, hD1, hD2, hRemainder, ?_⟩
    intro rs hrs
    exact ⟨hProfiles rs hrs, hDefectFinal rs hrs⟩


end GKEK.Internal

end
