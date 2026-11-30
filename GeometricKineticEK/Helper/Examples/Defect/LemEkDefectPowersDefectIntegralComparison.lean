/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.DiffProfiles
public import GeometricKineticEK.Helper.Examples.Defect.LemEkDefectPowersWeightBound
public import GeometricKineticEK.Helper.Examples.Defect.LemEkDefectPowersActiveLength
public import GeometricKineticEK.Helper.Examples.Defect.LemEkDefectPowersTransverseMomentIntegrability

/-! # Comparison of the frozen defect integral -/

@[expose] public noncomputable section

namespace GKEK.Internal.Examples.Defect

open MeasureTheory

private theorem diffProfiles_I_eq {d : ℕ} (U : Pos d → ℝ) (z : Phase d)
    (P : Chart (2 * d - 1) ≃L[ℝ] Phase d) (Hs rs r₀ : ℝ)
    (I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (ω : ℝ → ℝ) (hprof : GKEK.DiffProfiles U z P Hs rs I r₀ g G ω) :
    I = ({s | g s < 4 * rs}, {y | G y < rs}) := by
  dsimp only [GKEK.DiffProfiles] at hprof
  rcases hprof with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hI⟩
  exact hI

private theorem integrable_product_term {E : Type*} [MeasureSpace E]
    [SFinite (volume : Measure E)]
    {A : Set ℝ} {B : Set E} {a : ℝ} {f : ℝ → ℝ} {g : E → ℝ}
    (hf : IntegrableOn f A) (hg : IntegrableOn g B) :
    IntegrableOn (fun p : ℝ × E => (a * f p.1) * g p.2) (A ×ˢ B) := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact hf.const_mul a |>.mul_prod hg

/-- The defect integral comparison step in the proof of Lemma (lem:ek-defect-powers). -/
theorem defect_integral_comparison {d : ℕ} (U : Pos d → ℝ) (z : Phase d)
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
      ;
      ∀ᵐ p ∂(volume.restrict (I.1 ×ˢ I.2)),
        -θ * G p.2 - C * g p.1 ^ κ ≤ R p.1 p.2 ∧
          |deriv (fun s => R s p.2) p.1| ≤ C * ∑ j, |p.1| ^ r j * G p.2 ^ ν j) :
    let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y =>
      GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
    ;
    ∀ ε δ : ℝ, 0 < ε → 0 < 2 * δ → 2 * δ < min (c * h ^ ℓ) (4 * rs) →
      let Aδ : Set ℝ := {s | g s < 2 * δ}
      ;
      let D : ℝ := ∫ p in Aδ ×ˢ I.2,
        Real.exp (-(G p.2 + R p.1 p.2) / ε) * |deriv (fun s => R s p.2) p.1|
      ;
      let K : ℝ := max C 0
      ;
      let M : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun p =>
        K * Real.exp (K * (2 * δ) ^ κ / ε) *
          Real.exp (-(1 - θ) * G p.2 / ε) *
            ∑ j, |p.1| ^ r j * G p.2 ^ ν j
      ;
      (∀ j, IntegrableOn (fun p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
          K * Real.exp (K * (2 * δ) ^ κ / ε) *
            Real.exp (-(1 - θ) * G p.2 / ε) *
              (|p.1| ^ r j * G p.2 ^ ν j)) (Aδ ×ˢ I.2)) ∧
        IntegrableOn M (Aδ ×ˢ I.2) ∧ 0 ≤ D ∧
          D ≤ ∫ p in Aδ ×ˢ I.2, M p := by
  dsimp only
  intro ε δ hε hδ hδrange
  let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y =>
    GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
  let Aδ : Set ℝ := {s | g s < 2 * δ}
  let K : ℝ := max C 0
  let D : ℝ := ∫ p in Aδ ×ˢ I.2,
    Real.exp (-(G p.2 + R p.1 p.2) / ε) * |deriv (fun s => R s p.2) p.1|
  let M : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun p =>
    K * Real.exp (K * (2 * δ) ^ κ / ε) *
      Real.exp (-(1 - θ) * G p.2 / ε) *
        ∑ j, |p.1| ^ r j * G p.2 ^ ν j
  have hIeq := diffProfiles_I_eq U z P Hs rs r₀ I g G ω hprof
  have hgconv : ConvexOn ℝ Set.univ g := hprof.2.1
  have hgnonneg : ∀ s, 0 ≤ g s := hprof.2.2.2.1
  have hGnonneg : ∀ y, 0 ≤ G y := hprof.2.2.2.2.1
  have hgzero : g 0 = 0 := hprof.2.2.2.2.2.1
  have hIopen : IsOpen I.1 := by
    have hgcont : Continuous g := by
      simpa only [continuousOn_univ] using hgconv.continuousOn isOpen_univ
    rw [hIeq]
    exact hgcont.isOpen_preimage _ isOpen_Iio
  have hIconvex : Convex ℝ I.1 := by
    rw [hIeq]
    simpa only [Set.mem_ofPred_eq, Set.mem_univ, true_and] using
      hgconv.convex_lt (4 * rs)
  have hgconvI : ConvexOn ℝ I.1 g :=
    hgconv.subset (Set.subset_univ I.1) hIconvex
  have hδrs : 2 * δ < 4 * rs := lt_of_lt_of_le hδrange (min_le_right _ _)
  have hIzero : (0 : ℝ) ∈ I.1 := by
    rw [hIeq]
    change g 0 < 4 * rs
    rw [hgzero]
    exact lt_trans hδ hδrs
  have hA_sub : Aδ ⊆ I.1 := by
    intro s hs
    rw [hIeq]
    exact lt_trans hs hδrs
  have hAeq : Aδ = {s | s ∈ I.1 ∧ g s < 2 * δ} := by
    ext s
    simp only [Aδ, Set.mem_ofPred_eq]
    constructor
    · intro hs
      exact ⟨hA_sub hs, hs⟩
    · rintro ⟨_, hs⟩
      exact hs
  have hθbar : 0 < 1 - θ := by linarith only [hθ1]
  have hKnonneg : 0 ≤ K := le_max_right C 0
  have hKC : C ≤ K := le_max_left C 0
  have hRlower := hR.mono (fun _ hp => hp.1)
  have hRderiv := hR.mono (fun _ hp => hp.2)
  have hweight := GKEK.Internal.Examples.Defect.weight_bound U z P Hs rs r₀ I g G ω
    hprof C θ κ hθ0 hθ1 hκ hRlower ε δ hε hδ hδrs
  have hmeasure : volume.restrict (Aδ ×ˢ I.2) ≤ volume.restrict (I.1 ×ˢ I.2) :=
    Measure.restrict_mono_set volume (Set.prod_mono hA_sub (Set.Subset.rfl))
  have hderivA : ∀ᵐ p ∂(volume.restrict (Aδ ×ˢ I.2)),
      |deriv (fun s => R s p.2) p.1| ≤ C * ∑ j, |p.1| ^ r j * G p.2 ^ ν j :=
    MeasureTheory.ae_mono hmeasure hRderiv
  have hterm : ∀ j : Fin J, IntegrableOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
        K * Real.exp (K * (2 * δ) ^ κ / ε) *
          Real.exp (-(1 - θ) * G p.2 / ε) *
            (|p.1| ^ r j * G p.2 ^ ν j)) (Aδ ×ˢ I.2) := by
    intro j
    obtain ⟨Cᵣ, _, hactive⟩ :=
      GKEK.Internal.Examples.Defect.active_length ℓ c (r j) hℓ hc (hr j)
    have hactiveResult := hactive I.1 g h hIopen hgconvI hIzero hgzero
      (fun s _ => hgnonneg s) hh hhI hgpow δ hδ
        (lt_of_lt_of_le hδrange (min_le_left _ _))
    rcases hactiveResult with ⟨_, _, _, _, hlong, _⟩
    have hlongA : IntegrableOn (fun s : ℝ => |s| ^ r j) Aδ := by
      simpa only [← hAeq] using hlong
    have htrans := GKEK.Internal.Examples.Defect.transverse_moment_integrability
      U z P Hs rs r₀ I g G ω hprof (ν j) (1 - θ) ε (hν j) hθbar hε
    have hfac := integrable_product_term
      (A := Aδ) (B := I.2)
      (a := K * Real.exp (K * (2 * δ) ^ κ / ε))
      (f := fun s => |s| ^ r j)
      (g := fun y => G y ^ ν j * Real.exp (-(1 - θ) * G y / ε))
      hlongA htrans
    refine hfac.congr ?_
    filter_upwards with p
    ring
  have hsumInt : Integrable
      (fun p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
        ∑ j : Fin J,
          K * Real.exp (K * (2 * δ) ^ κ / ε) *
            Real.exp (-(1 - θ) * G p.2 / ε) *
              (|p.1| ^ r j * G p.2 ^ ν j))
      ((volume.restrict Aδ).prod (volume.restrict I.2)) := by
    apply integrable_finsetSum Finset.univ
    intro j _
    have hj := hterm j
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hj
    exact hj
  have hM_eq : M = fun p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
      ∑ j : Fin J,
        K * Real.exp (K * (2 * δ) ^ κ / ε) *
          Real.exp (-(1 - θ) * G p.2 / ε) *
            (|p.1| ^ r j * G p.2 ^ ν j) := by
    funext p
    dsimp only [M]
    rw [Finset.mul_sum]
  have hMint : IntegrableOn M (Aδ ×ˢ I.2) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, hM_eq]
    exact hsumInt
  have hDfnonneg : 0 ≤ᵐ[volume.restrict (Aδ ×ˢ I.2)]
      (fun p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
        Real.exp (-(G p.2 + R p.1 p.2) / ε) *
          |deriv (fun s => R s p.2) p.1|) := by
    filter_upwards with p
    exact mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hDnonneg : 0 ≤ D := integral_nonneg_of_ae hDfnonneg
  have hDdom : (fun p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
      Real.exp (-(G p.2 + R p.1 p.2) / ε) *
        |deriv (fun s => R s p.2) p.1|) ≤ᵐ[volume.restrict (Aδ ×ˢ I.2)] M := by
    filter_upwards [hweight, hderivA] with p hw hd
    let S : ℝ := ∑ j, |p.1| ^ r j * G p.2 ^ ν j
    have hSnonneg : 0 ≤ S := by
      dsimp [S]
      apply Finset.sum_nonneg
      intro j _
      exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (hGnonneg _) _)
    have hCST : C * S ≤ K * S := mul_le_mul_of_nonneg_right hKC hSnonneg
    have hdK : |deriv (fun s => R s p.2) p.1| ≤ K * S := by
      dsimp [S] at hd ⊢
      exact hd.trans hCST
    calc
      _ ≤ (Real.exp (K * (2 * δ) ^ κ / ε) *
          Real.exp (-(1 - θ) * G p.2 / ε)) *
            |deriv (fun s => R s p.2) p.1| :=
        mul_le_mul_of_nonneg_right hw (abs_nonneg _)
      _ ≤ (Real.exp (K * (2 * δ) ^ κ / ε) *
          Real.exp (-(1 - θ) * G p.2 / ε)) * (K * S) :=
        mul_le_mul_of_nonneg_left hdK
          (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ = K * Real.exp (K * (2 * δ) ^ κ / ε) *
            Real.exp (-(1 - θ) * G p.2 / ε) * S := by ring
      _ = M p := by rfl
  have hDle : D ≤ ∫ p in Aδ ×ˢ I.2, M p :=
    integral_mono_of_nonneg hDfnonneg hMint hDdom
  exact ⟨hterm, hMint, hDnonneg, hDle⟩

end GKEK.Internal.Examples.Defect

end
