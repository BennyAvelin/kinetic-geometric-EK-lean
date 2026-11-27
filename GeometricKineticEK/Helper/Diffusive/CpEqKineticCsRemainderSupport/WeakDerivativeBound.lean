/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Phase
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-!
# Weak derivative bounds for fixed-coefficient remainders
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace GKEK.Internal.Diffusive

private theorem compact_fixed_coefficient_bounds {d : ℕ} (K : Set (GKEK.Phase d))
    (hK : IsCompact K) (Afix Bfix : GKEK.Phase d → GKEK.Phase d)
    (hA : ContDiff ℝ 1 Afix) (hB : ContDiff ℝ 1 Bfix) :
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧
      (∀ x ∈ K, ‖Afix x‖ ≤ B₀) ∧ (∀ x ∈ K, ‖Bfix x‖ ≤ B₀) ∧
      (∀ x ∈ K, ‖fderiv ℝ Afix x‖ ≤ B₀) ∧
      (∀ x ∈ K, ‖fderiv ℝ Bfix x‖ ≤ B₀) := by
  obtain ⟨a, ha⟩ := hK.exists_bound_of_continuousOn hA.continuous.continuousOn
  obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn hB.continuous.continuousOn
  obtain ⟨da, hda⟩ := hK.exists_bound_of_continuousOn
    (hA.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨db, hdb⟩ := hK.exists_bound_of_continuousOn
    (hB.continuous_fderiv one_ne_zero).continuousOn
  let B₀ : ℝ := max 1 (max a (max b (max da db)))
  have haB : a ≤ B₀ := by
    dsimp [B₀]
    exact (le_max_left a (max b (max da db))).trans (le_max_right 1 _)
  have hbB : b ≤ B₀ := by
    dsimp [B₀]
    exact (le_max_left b (max da db)).trans <|
      (le_max_right a (max b (max da db))).trans (le_max_right 1 _)
  have hdaB : da ≤ B₀ := by
    dsimp [B₀]
    exact (le_max_left da db).trans <|
      (le_max_right b (max da db)).trans <|
        (le_max_right a (max b (max da db))).trans (le_max_right 1 _)
  have hdbB : db ≤ B₀ := by
    dsimp [B₀]
    exact (le_max_right da db).trans <|
      (le_max_right b (max da db)).trans <|
        (le_max_right a (max b (max da db))).trans (le_max_right 1 _)
  refine ⟨B₀, le_max_left _ _, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (ha x hx).trans haB
  · intro x hx
    exact (hb x hx).trans hbB
  · intro x hx
    exact (hda x hx).trans hdaB
  · intro x hx
    exact (hdb x hx).trans hdbB

private theorem fderiv_profile_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (S : E →L[ℝ] ℝ) (z : E) (f : ℝ → ℝ) (x : E)
    (hf : DifferentiableAt ℝ f (S (x - z))) :
    fderiv ℝ (fun y => f (S (y - z))) x = fderiv ℝ f (S (x - z)) ∘L S := by
  calc
    fderiv ℝ (fun y => f (S (y - z))) x =
        (fderiv ℝ f (S (x - z))).comp (fderiv ℝ (fun y => S (y - z)) x) := by
          exact fderiv_comp (f := fun y : E => S (y - z)) (g := f) x hf (by fun_prop)
    _ = fderiv ℝ f (S (x - z)) ∘L S := by
          congr 1
          simp only [fderiv_comp_sub, ContinuousLinearMap.fderiv]

private theorem norm_fderiv_add_smul_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A B : E → E) (g : E → ℝ) (x : E) (B₀ G : ℝ)
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x)
    (hg : DifferentiableAt ℝ g x) (hAderiv : ‖fderiv ℝ A x‖ ≤ B₀)
    (hBval : ‖B x‖ ≤ B₀) (hBderiv : ‖fderiv ℝ B x‖ ≤ B₀)
    (hgval : ‖g x‖ ≤ 1) (hgderiv : ‖fderiv ℝ g x‖ ≤ G) :
    ‖fderiv ℝ (fun y => A y + g y • B y) x‖ ≤ B₀ + B₀ + G * B₀ := by
  have hprod := hg.smul hB
  change ‖fderiv ℝ (A + g • B) x‖ ≤ _
  rw [fderiv_add hA hprod]
  change ‖fderiv ℝ A x +
    fderiv ℝ (fun y => g y • B y) x‖ ≤ _
  rw [fderiv_fun_smul hg hB]
  calc
    ‖fderiv ℝ A x +
        (g x • fderiv ℝ B x + (fderiv ℝ g x).smulRight (B x))‖ ≤
        ‖fderiv ℝ A x‖ + ‖g x • fderiv ℝ B x‖ +
          ‖(fderiv ℝ g x).smulRight (B x)‖ := by
            calc
              _ ≤ ‖fderiv ℝ A x‖ +
                  ‖g x • fderiv ℝ B x + (fderiv ℝ g x).smulRight (B x)‖ :=
                    norm_add_le _ _
              _ ≤ _ := by
                linarith [norm_add_le (g x • fderiv ℝ B x)
                  ((fderiv ℝ g x).smulRight (B x))]
    _ ≤ B₀ + B₀ + G * B₀ := by
      have hsecond : ‖g x • fderiv ℝ B x‖ ≤ B₀ := by
        rw [norm_smul]
        calc
          ‖g x‖ * ‖fderiv ℝ B x‖ ≤ 1 * B₀ :=
            mul_le_mul hgval hBderiv (norm_nonneg _) (by norm_num)
          _ = B₀ := one_mul _
      have hthird : ‖(fderiv ℝ g x).smulRight (B x)‖ ≤ G * B₀ := by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul hgderiv hBval (norm_nonneg _)
          (le_trans (norm_nonneg (fderiv ℝ g x)) hgderiv)
      linarith [hAderiv]

/-- A step in the proof of equation (cp:eq:kinetic-cs-remainder-support): Fixed smooth coefficients
give a uniform pointwise and weak derivative bound for every compactly supported remainder of the
stated form. -/
theorem exists_weak_fderiv_bound_of_fixed_coefficients {d : ℕ}
    (K : Set (GKEK.Phase d)) (hK : IsCompact K) (z : GKEK.Phase d)
    (S : GKEK.Phase d →L[ℝ] ℝ)
    (Afix Bfix : GKEK.Phase d → GKEK.Phase d)
    (hA : ContDiff ℝ 1 Afix) (hB : ContDiff ℝ 1 Bfix) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℝ) (ε : ℝ),
      0 < ε → ε ≤ 1 → ContDiff ℝ 1 f → (∀ s, ‖f s‖ ≤ 1) →
      (∀ s, ‖deriv f s‖ ≤ M * ε⁻¹) →
      let R : GKEK.Phase d → GKEK.Phase d :=
        fun x => Afix x + f (S (x - z)) • Bfix x
      tsupport R ⊆ K →
      ∃ D : GKEK.Phase d → GKEK.Phase d →L[ℝ] GKEK.Phase d,
        TauCeti.HasWeakFDerivOn volume ⟨Set.univ, isOpen_univ⟩ R D ∧
        ∀ᵐ x ∂volume, ‖R x‖ + ‖D x‖ ≤ C * ε ^ (-(1 : ℝ)) := by
  obtain ⟨B₀, hB₀, hA₀, hBfix₀, hDA₀, hDB₀⟩ :=
    compact_fixed_coefficient_bounds K hK Afix Bfix hA hB
  let M₀ : ℝ := max M 0
  let C : ℝ := 4 * B₀ + M₀ * ‖S‖ * B₀
  have hM₀ : 0 ≤ M₀ := le_max_right M 0
  have hC : 0 < C := by
    dsimp [C]
    have hprod : 0 ≤ M₀ * ‖S‖ * B₀ := by positivity
    have hfour : 0 < 4 * B₀ := by positivity
    linarith
  refine ⟨C, hC, ?_⟩
  intro f ε hε hεle hf hfb hfd R hRsupport
  have hεinv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hεle
  have hMbound : ∀ s, ‖deriv f s‖ ≤ M₀ * ε⁻¹ := by
    intro s
    exact (hfd s).trans (mul_le_mul_of_nonneg_right (le_max_left M 0)
      (le_of_lt (inv_pos.mpr hε)))
  have hRcont : ContDiff ℝ 1 R := by
    dsimp [R]
    fun_prop
  let D : GKEK.Phase d → GKEK.Phase d →L[ℝ] GKEK.Phase d := fderiv ℝ R
  have hDweak : TauCeti.HasWeakFDerivOn volume ⟨Set.univ, isOpen_univ⟩ R D := by
    dsimp [D]
    exact hRcont.contDiffOn.hasWeakFDerivOn_fderiv
  have hpoint : ∀ x, ‖R x‖ + ‖D x‖ ≤ C * ε⁻¹ := by
    intro x
    by_cases hxK : x ∈ K
    · have hRval : ‖R x‖ ≤ 2 * B₀ := by
        calc
          ‖R x‖ = ‖Afix x + f (S (x - z)) • Bfix x‖ := rfl
          _ ≤ ‖Afix x‖ + ‖f (S (x - z)) • Bfix x‖ := norm_add_le _ _
          _ ≤ B₀ + 1 * B₀ := by
            rw [norm_smul]
            exact add_le_add (hA₀ x hxK)
              (mul_le_mul (hfb _) (hBfix₀ x hxK) (norm_nonneg _)
                (by norm_num))
          _ = 2 * B₀ := by ring
      have hDval : ‖D x‖ ≤ 2 * B₀ + M₀ * ε⁻¹ * ‖S‖ * B₀ := by
        have hcomp :
            ‖fderiv ℝ (fun y : GKEK.Phase d => f (S (y - z))) x‖ ≤
              M₀ * ε⁻¹ * ‖S‖ := by
          rw [fderiv_profile_comp S z f x (hf.differentiable one_ne_zero _)]
          calc
            ‖fderiv ℝ f (S (x - z)) ∘L S‖ ≤
                ‖fderiv ℝ f (S (x - z))‖ * ‖S‖ :=
                  ContinuousLinearMap.opNorm_comp_le _ _
            _ = ‖deriv f (S (x - z))‖ * ‖S‖ := by
                  rw [norm_deriv_eq_norm_fderiv]
            _ ≤ (M₀ * ε⁻¹) * ‖S‖ :=
                  mul_le_mul_of_nonneg_right (hMbound _) (norm_nonneg _)
            _ = M₀ * ε⁻¹ * ‖S‖ := rfl
        have hAdiff : DifferentiableAt ℝ Afix x := hA.differentiable one_ne_zero x
        have hBdiff : DifferentiableAt ℝ Bfix x := hB.differentiable one_ne_zero x
        have hGdiff : DifferentiableAt ℝ
            (fun y : GKEK.Phase d => f (S (y - z))) x :=
          DifferentiableAt.comp x (hf.differentiable one_ne_zero _)
            (by fun_prop)
        change ‖fderiv ℝ (fun y : GKEK.Phase d =>
          Afix y + f (S (y - z)) • Bfix y) x‖ ≤ _
        calc
          _ ≤ B₀ + B₀ + (M₀ * ε⁻¹ * ‖S‖) * B₀ :=
            norm_fderiv_add_smul_le Afix Bfix
              (fun y : GKEK.Phase d => f (S (y - z))) x B₀
              (M₀ * ε⁻¹ * ‖S‖) hAdiff hBdiff hGdiff (hDA₀ x hxK)
              (hBfix₀ x hxK) (hDB₀ x hxK) (hfb _) hcomp
          _ = 2 * B₀ + M₀ * ε⁻¹ * ‖S‖ * B₀ := by ring
      have hsum : ‖R x‖ + ‖D x‖ ≤ 4 * B₀ + M₀ * ε⁻¹ * ‖S‖ * B₀ := by
        calc
          ‖R x‖ + ‖D x‖ ≤ 2 * B₀ + (2 * B₀ + M₀ * ε⁻¹ * ‖S‖ * B₀) :=
            add_le_add hRval hDval
          _ = 4 * B₀ + M₀ * ε⁻¹ * ‖S‖ * B₀ := by ring
      have hconst : 4 * B₀ ≤ (4 * B₀) * ε⁻¹ := by
        calc
          4 * B₀ = (4 * B₀) * 1 := by ring
          _ ≤ (4 * B₀) * ε⁻¹ :=
            mul_le_mul_of_nonneg_left hεinv (by positivity)
      have hscaled : M₀ * ε⁻¹ * ‖S‖ * B₀ = (M₀ * ‖S‖ * B₀) * ε⁻¹ := by ring
      dsimp [C]
      calc
        ‖R x‖ + ‖D x‖ ≤ 4 * B₀ + M₀ * ε⁻¹ * ‖S‖ * B₀ := hsum
        _ ≤ (4 * B₀) * ε⁻¹ + (M₀ * ‖S‖ * B₀) * ε⁻¹ := by
          rw [hscaled]
          exact add_le_add hconst le_rfl
        _ = (4 * B₀ + M₀ * ‖S‖ * B₀) * ε⁻¹ := by ring
    · have hxnot : x ∉ tsupport R := fun hx => hxK (hRsupport hx)
      have hsupport : Function.support R ⊆ tsupport R := subset_tsupport R
      have hxR : R x = 0 := by
        by_contra hne
        apply hxnot
        apply hsupport
        simpa [Function.mem_support] using hne
      have hDx : D x = 0 := by
        dsimp [D]
        exact fderiv_of_notMem_tsupport ℝ hxnot
      rw [hxR, hDx]
      simp only [norm_zero, zero_add]
      exact le_of_lt (mul_pos hC (inv_pos.mpr hε))
  refine ⟨D, hDweak, ?_⟩
  filter_upwards [Filter.Eventually.of_forall hpoint] with x hx
  simpa only [Real.rpow_neg_one] using hx

end GKEK.Internal.Diffusive
