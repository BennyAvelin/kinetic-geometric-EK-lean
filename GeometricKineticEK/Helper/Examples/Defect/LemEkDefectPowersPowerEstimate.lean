/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.DiffProfiles
public import GeometricKineticEK.Helper.Examples.Defect.LemEkDefectPowersActiveLength
public import GeometricKineticEK.Helper.Examples.Defect.LemEkDefectPowersConvexMoment
public import GeometricKineticEK.Helper.Examples.Defect.LemEkDefectPowersDefectIntegralComparison
public import GeometricKineticEK.Helper.Examples.Defect.LemEkDefectPowersGibbsDomain

/-! # Power estimate for the defect integral -/

@[expose] public noncomputable section

namespace GKEK.Internal.Examples.Defect

open MeasureTheory

private theorem setIntegral_prod_const_mul {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (A : Set α) (B : Set β)
    [SFinite μ] [SFinite ν]
    (a : ℝ) (f : α → ℝ) (g : β → ℝ) :
    (∫ p in A ×ˢ B, (a * f p.1) * g p.2 ∂μ.prod ν) =
      a * (∫ x in A, f x ∂μ) * (∫ y in B, g y ∂ν) := by
  calc
    _ = (∫ x in A, a * f x ∂μ) * (∫ y in B, g y ∂ν) :=
      setIntegral_prod_mul (μ := μ) (ν := ν) (fun x => a * f x) g A B
    _ = _ := by rw [integral_const_mul]

/-- The power estimate step in the proof of Lemma (lem:ek-defect-powers). -/
theorem power_estimate {d : ℕ} (U : Pos d → ℝ) (z : Phase d)
    (P : Chart (2 * d - 1) ≃L[ℝ] Phase d) (Hs rs r₀ : ℝ)
    (I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (ω : ℝ → ℝ) (hprof : GKEK.DiffProfiles U z P Hs rs I r₀ g G ω)
    (ℓ c h : ℝ) (hℓ : 1 ≤ ℓ) (hc : 0 < c) (hh : 0 < h)
    (hhI : Set.Icc (-h) h ⊆ I.1)
    (hgpow : ∀ s, |s| ≤ h → c * |s| ^ ℓ ≤ g s)
    (C θ κ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hκ : 1 < κ)
    (J : ℕ) (r ν : Fin J → ℝ) (hr : ∀ j, 0 ≤ r j) (hν : ∀ j, 0 ≤ ν j)
    (hR : let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y =>
      GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
      ; ∀ᵐ p ∂(volume.restrict (I.1 ×ˢ I.2)),
        -θ * G p.2 - C * g p.1 ^ κ ≤ R p.1 p.2 ∧
          |deriv (fun s => R s p.2) p.1| ≤ C * ∑ j, |p.1| ^ r j * G p.2 ^ ν j) :
    let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y =>
      GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
    ∃ C₁ C₂ δ₀ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < δ₀ ∧
      2 * δ₀ ≤ min (c * h ^ ℓ) (4 * rs) ∧
      ∀ δ ε : ℝ, 0 < δ → δ < δ₀ → 0 < ε →
        (∫ p in ({s | g s < 2 * δ} ×ˢ I.2),
          Real.exp (-(G p.2 + R p.1 p.2) / ε) *
            |deriv (fun s => R s p.2) p.1|) /
          (ε * (∫ y in I.2, Real.exp (-G y / ε))) ≤
        C₁ * Real.exp (C₂ * δ ^ κ / ε) *
          ∑ j, δ ^ ((r j + 1) / ℓ) * ε ^ (ν j - 1) := by
  dsimp only
  let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y =>
    GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
  have hprof' := hprof
  have hIeq : I = ({s | g s < 4 * rs}, {y | G y < rs}) := by
    dsimp only [GKEK.DiffProfiles] at hprof'
    rcases hprof' with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hIeq⟩
    exact hIeq
  have hprof'' := hprof
  rcases hprof'' with ⟨_, _, _, _, _, _, _, _, _, htail⟩
  rcases htail with ⟨_, htail⟩
  rcases htail with ⟨_, _, _, _, _, hrs, _, _, _⟩
  have hdomain := gibbs_domain U z P Hs rs r₀ I g G ω hprof
  rcases hdomain with
    ⟨hIopen, _, hIconvex, hIzero, _, _, _, _, _, _, hGibbs⟩
  have hgconvexI : ConvexOn ℝ I.1 g :=
    hprof.2.1.subset (Set.subset_univ I.1) hIconvex
  have hgzero : g 0 = 0 := hprof.2.2.2.2.2.1
  have hgnonneg : ∀ s, 0 ≤ g s := hprof.2.2.2.1
  have hGnonneg : ∀ y, 0 ≤ G y := hprof.2.2.2.2.1
  have hlongExists : ∀ j : Fin J, ∃ Lj : ℝ, 0 ≤ Lj ∧
      ∀ (I' : Set ℝ) (g' : ℝ → ℝ) (h' : ℝ), IsOpen I' → ConvexOn ℝ I' g' →
        (0 : ℝ) ∈ I' → g' 0 = 0 → (∀ s ∈ I', 0 ≤ g' s) → 0 < h' →
        Set.Icc (-h') h' ⊆ I' →
        (∀ s, |s| ≤ h' → c * |s| ^ ℓ ≤ g' s) → ∀ δ : ℝ,
          0 < 2 * δ → 2 * δ < c * h' ^ ℓ →
            let Sδ : Set ℝ := {s | s ∈ I' ∧ g' s < 2 * δ}
            (∫ s in Sδ, |s| ^ r j) ≤ Lj * δ ^ ((r j + 1) / ℓ) := by
    intro j
    obtain ⟨Lj, hLj, hbound⟩ := active_length ℓ c (r j) hℓ hc (hr j)
    refine ⟨Lj, hLj, ?_⟩
    intro I' g' h' hI' hconv hzero hgzero hgnonneg hh' hhI' hpower δ hδ hδrange
    have hresult := hbound I' g' h' hI' hconv hzero hgzero hgnonneg hh' hhI'
      hpower δ hδ hδrange
    rcases hresult with ⟨_, _, _, _, _, hresult⟩
    exact hresult
  let L : Fin J → ℝ := fun j => Classical.choose (hlongExists j)
  have hL : ∀ j, 0 ≤ L j ∧ ∀ (I' : Set ℝ) (g' : ℝ → ℝ) (h' : ℝ),
      IsOpen I' → ConvexOn ℝ I' g' → (0 : ℝ) ∈ I' → g' 0 = 0 →
        (∀ s ∈ I', 0 ≤ g' s) → 0 < h' → Set.Icc (-h') h' ⊆ I' →
          (∀ s, |s| ≤ h' → c * |s| ^ ℓ ≤ g' s) → ∀ δ : ℝ,
            0 < 2 * δ → 2 * δ < c * h' ^ ℓ →
              let Sδ : Set ℝ := {s | s ∈ I' ∧ g' s < 2 * δ}
              (∫ s in Sδ, |s| ^ r j) ≤ L j * δ ^ ((r j + 1) / ℓ) := by
    intro j
    simpa only [L] using Classical.choose_spec (hlongExists j)
  have hmomentExists : ∀ j : Fin J, ∃ Vj : ℝ, 0 ≤ Vj ∧
      ∀ ε : ℝ, 0 < ε →
        (∫ y in I.2, G y ^ ν j * Real.exp (-(1 - θ) * G y / ε)) /
          (∫ y in I.2, Real.exp (-G y / ε)) ≤ Vj * ε ^ ν j := by
    intro j
    obtain ⟨A, _, hA⟩ := convex_moment (ν j) θ (hν j) hθ0 hθ1
    obtain ⟨Vj, hVj, hVj_bound⟩ := hA (d := d)
    refine ⟨Vj, hVj, ?_⟩
    intro ε hε
    have hbound := hVj_bound U z P Hs rs r₀ I g G ω hprof ε hε
    exact hbound.1.trans hbound.2.1
  let V : Fin J → ℝ := fun j => Classical.choose (hmomentExists j)
  have hV : ∀ j, 0 ≤ V j ∧ ∀ ε : ℝ, 0 < ε →
      (∫ y in I.2, G y ^ ν j * Real.exp (-(1 - θ) * G y / ε)) /
        (∫ y in I.2, Real.exp (-G y / ε)) ≤ V j * ε ^ ν j := by
    intro j
    simpa only [V] using Classical.choose_spec (hmomentExists j)
  let B : ℝ := ∑ j, L j * V j
  let K : ℝ := max C 0
  let C₁ : ℝ := K * B
  let C₂ : ℝ := K * 2 ^ κ
  let δ₀ : ℝ := min (c * h ^ ℓ) (4 * rs) / 2
  have hK : 0 ≤ K := le_max_right C 0
  have hB : 0 ≤ B := by
    dsimp [B]
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (hL j).1 (hV j).1
  have hC₁ : 0 ≤ C₁ := mul_nonneg hK hB
  have hC₂ : 0 ≤ C₂ := by
    dsimp [C₂]
    exact mul_nonneg hK (Real.rpow_nonneg (by norm_num) κ)
  have hbasepos : 0 < c * h ^ ℓ := mul_pos hc (Real.rpow_pos_of_pos hh ℓ)
  have hminpos : 0 < min (c * h ^ ℓ) (4 * rs) :=
    lt_min hbasepos (mul_pos (by norm_num) hrs)
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity
  have hδrange₀ : 2 * δ₀ ≤ min (c * h ^ ℓ) (4 * rs) := by
    dsimp [δ₀]
    linarith
  refine ⟨C₁, C₂, δ₀, hC₁, hC₂, hδ₀, hδrange₀, ?_⟩
  intro δ ε hδ hδ₀' hε
  have hδtwo : 0 < 2 * δ := by positivity
  have hδrange : 2 * δ < min (c * h ^ ℓ) (4 * rs) := by
    have := hδrange₀
    dsimp [δ₀] at hδ₀'
    dsimp [δ₀] at hδrange₀
    linarith
  have hδlong : 2 * δ < c * h ^ ℓ := lt_of_lt_of_le hδrange (min_le_left _ _)
  have hδrs : 2 * δ < 4 * rs := lt_of_lt_of_le hδrange (min_le_right _ _)
  let Aδ : Set ℝ := {s | g s < 2 * δ}
  let Z : ℝ := ∫ y in I.2, Real.exp (-G y / ε)
  let a : ℝ := K * Real.exp (K * (2 * δ) ^ κ / ε)
  have hZ := hGibbs ε hε
  have hZpos : 0 < Z := by simpa only [Z] using hZ.1
  have hcomp := defect_integral_comparison U z P Hs rs r₀ I g G ω hprof
    ℓ c h hℓ hc hh hhI hgpow C θ κ hθ0 hθ1 hκ J r ν hr hν hR ε δ hε hδtwo hδrange
  dsimp only [R, Aδ, K] at hcomp
  rcases hcomp with ⟨htermInt, hMint, hDnonneg, hDle⟩
  have hAsub : Aδ ⊆ I.1 := by
    intro s hs
    rw [hIeq]
    exact lt_trans hs hδrs
  have hAeq : Aδ = {s | s ∈ I.1 ∧ g s < 2 * δ} := by
    ext s
    simp only [Aδ, Set.mem_ofPred_eq]
    constructor
    · intro hs
      exact ⟨hAsub hs, hs⟩
    · rintro ⟨_, hs⟩
      exact hs
  have hlongBound (j : Fin J) :
      (∫ s in Aδ, |s| ^ r j) ≤ L j * δ ^ ((r j + 1) / ℓ) := by
    have hactive := (hL j).2 I.1 g h hIopen hgconvexI hIzero hgzero
      (fun s _ => hgnonneg s) hh hhI hgpow δ hδtwo hδlong
    simpa only [← hAeq] using hactive
  have hlongNonneg (j : Fin J) : 0 ≤ ∫ s in Aδ, |s| ^ r j :=
    integral_nonneg_of_ae (ae_of_all _ fun s => Real.rpow_nonneg (abs_nonneg s) _)
  have htransBound (j : Fin J) :
      (∫ y in I.2, G y ^ ν j * Real.exp (-(1 - θ) * G y / ε)) ≤
        V j * ε ^ ν j * Z := by
    have hr := (hV j).2 ε hε
    have hm := (div_le_iff₀ hZpos).1 hr
    simpa only [Z] using hm
  have htransNonneg (j : Fin J) :
      0 ≤ ∫ y in I.2, G y ^ ν j * Real.exp (-(1 - θ) * G y / ε) :=
    integral_nonneg_of_ae (ae_of_all _ fun y =>
      mul_nonneg (Real.rpow_nonneg (hGnonneg y) _) (Real.exp_pos _).le)
  let T : Fin J → (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) → ℝ := fun j p =>
    K * Real.exp (K * (2 * δ) ^ κ / ε) * Real.exp (-(1 - θ) * G p.2 / ε) *
      (|p.1| ^ r j * G p.2 ^ ν j)
  have hTint (j : Fin J) : IntegrableOn (T j) (Aδ ×ˢ I.2) := by
    simpa only [T] using htermInt j
  have hMsum (p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) :
      K * Real.exp (K * (2 * δ) ^ κ / ε) * Real.exp (-(1 - θ) * G p.2 / ε) *
          (∑ j, |p.1| ^ r j * G p.2 ^ ν j) = ∑ j, T j p := by
    simp only [T]
    rw [Finset.mul_sum]
  have hMIntegral :
      (∫ p in Aδ ×ˢ I.2,
        K * Real.exp (K * (2 * δ) ^ κ / ε) * Real.exp (-(1 - θ) * G p.2 / ε) *
          (∑ j, |p.1| ^ r j * G p.2 ^ ν j)) =
        ∑ j, ∫ p in Aδ ×ˢ I.2, T j p := by
    calc
      _ = ∫ p in Aδ ×ˢ I.2, ∑ j, T j p := by
        apply integral_congr_ae
        exact ae_of_all _ hMsum
      _ = ∑ j, ∫ p in Aδ ×ˢ I.2, T j p := by
        rw [integral_finsetSum Finset.univ (fun j _ => hTint j)]
  have hfactor (j : Fin J) :
      (∫ p in Aδ ×ˢ I.2, T j p) =
        a * (∫ s in Aδ, |s| ^ r j) *
          (∫ y in I.2, G y ^ ν j * Real.exp (-(1 - θ) * G y / ε)) := by
    rw [Measure.volume_eq_prod]
    calc
      _ = ∫ p in Aδ ×ˢ I.2,
          (a * |p.1| ^ r j) * (G p.2 ^ ν j * Real.exp (-(1 - θ) * G p.2 / ε)) := by
        apply integral_congr_ae
        exact ae_of_all _ (fun p => by dsimp [T, a]; ring)
      _ = _ := setIntegral_prod_const_mul volume volume Aδ I.2 a
        (fun s => |s| ^ r j) (fun y => G y ^ ν j * Real.exp (-(1 - θ) * G y / ε))
  have hfactorBound (j : Fin J) :
      (∫ p in Aδ ×ˢ I.2, T j p) ≤
        a * (L j * δ ^ ((r j + 1) / ℓ)) * (V j * ε ^ ν j * Z) := by
    rw [hfactor j]
    calc
      _ ≤ a * (L j * δ ^ ((r j + 1) / ℓ)) *
          (∫ y in I.2, G y ^ ν j * Real.exp (-(1 - θ) * G y / ε)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hlongBound j) (by dsimp [a]; positivity))
          (htransNonneg j)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (htransBound j)
        exact mul_nonneg (by dsimp [a]; positivity)
          (mul_nonneg (hL j).1 (Real.rpow_nonneg hδ.le _))
  have hcoeff (j : Fin J) : L j * V j ≤ B := by
    dsimp [B]
    exact Finset.single_le_sum (fun i _ => mul_nonneg (hL i).1 (hV i).1)
      (Finset.mem_univ j)
  have hsumB :
      (∑ j, B * (δ ^ ((r j + 1) / ℓ) * ε ^ ν j)) =
        B * ∑ j, δ ^ ((r j + 1) / ℓ) * ε ^ ν j := by
    rw [Finset.mul_sum]
  have hZnonneg : 0 ≤ Z := hZpos.le
  have hMbound :
      (∫ p in Aδ ×ˢ I.2,
        K * Real.exp (K * (2 * δ) ^ κ / ε) * Real.exp (-(1 - θ) * G p.2 / ε) *
          (∑ j, |p.1| ^ r j * G p.2 ^ ν j)) ≤
        a * Z * B * ∑ j, δ ^ ((r j + 1) / ℓ) * ε ^ ν j := by
    rw [hMIntegral]
    calc
      _ ≤ ∑ j, a * (L j * δ ^ ((r j + 1) / ℓ)) * (V j * ε ^ ν j * Z) :=
        Finset.sum_le_sum (fun j _ => hfactorBound j)
      _ = a * Z * ∑ j, (L j * V j) *
          (δ ^ ((r j + 1) / ℓ) * ε ^ ν j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ a * Z * ∑ j, B * (δ ^ ((r j + 1) / ℓ) * ε ^ ν j) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by dsimp [a]; positivity) hZnonneg)
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_right (hcoeff j)
          (mul_nonneg (Real.rpow_nonneg hδ.le _) (Real.rpow_nonneg hε.le _))
      _ = a * Z * B * ∑ j, δ ^ ((r j + 1) / ℓ) * ε ^ ν j := by
        rw [hsumB]
        ring
  have hDupper :
      (∫ p in Aδ ×ˢ I.2,
        Real.exp (-(G p.2 + R p.1 p.2) / ε) * |deriv (fun s => R s p.2) p.1|) ≤
          a * Z * B * ∑ j, δ ^ ((r j + 1) / ℓ) * ε ^ ν j := by
    exact hDle.trans hMbound
  have hsumPow :
      (∑ j, δ ^ ((r j + 1) / ℓ) * ε ^ ν j) =
        ε * ∑ j, δ ^ ((r j + 1) / ℓ) * ε ^ (ν j - 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Real.rpow_sub hε (ν j) 1]
    field_simp [ne_of_gt hε]
    rw [Real.rpow_one]
  have htwoPow : (2 * δ) ^ κ = 2 ^ κ * δ ^ κ :=
    Real.mul_rpow (by norm_num) hδ.le
  have harg : K * (2 * δ) ^ κ / ε = C₂ * δ ^ κ / ε := by
    rw [htwoPow]
    dsimp [C₂]
    ring
  have hargA : a = K * Real.exp (C₂ * δ ^ κ / ε) := by
    dsimp [a]
    rw [harg]
  have hratio := div_le_div_of_nonneg_right hDupper
    (mul_nonneg hε.le hZnonneg)
  calc
    _ ≤ (a * Z * B * ∑ j, δ ^ ((r j + 1) / ℓ) * ε ^ ν j) / (ε * Z) := by
      simpa only [Aδ, Z] using hratio
    _ = C₁ * Real.exp (C₂ * δ ^ κ / ε) *
        ∑ j, δ ^ ((r j + 1) / ℓ) * ε ^ (ν j - 1) := by
      rw [hsumPow, hargA]
      field_simp [ne_of_gt hε, ne_of_gt hZpos]
      dsimp [a, C₁]
      ring

end GKEK.Internal.Examples.Defect

end
