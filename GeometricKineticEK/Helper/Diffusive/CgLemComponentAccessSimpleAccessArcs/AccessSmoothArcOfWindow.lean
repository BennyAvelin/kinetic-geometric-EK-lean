/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Configuration

/-! # Smooth access arcs with a prescribed affine window -/

@[expose] public section

open Set
open scoped Manifold ContDiff

namespace GKEK.Internal.Diffusive

/-- The simple access arcs step in the proof of Lemma (cg:lem:component-access), supporting the
component-access construction. A compactly supported smooth motion inside `V` moves two points of
the affine line to `w` and `y` while leaving the prescribed initial line segment fixed. -/
theorem accessSmoothArc_of_window {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (hDim : 1 < Module.rank ℝ F) {V : Set F} {x v w y : F}
    {a b : ℝ} (hV : IsOpen V) (hVc : IsPreconnected V) (hv : v ≠ 0) (ha : 0 < a)
    (hab : a < b) (hfix : Disjoint V ((fun t : ℝ => x + t • v) '' Icc (0 : ℝ) a))
    (hline : MapsTo (fun t : ℝ => x + t • v) (Ioc a b) V) (hw : w ∈ V) (hy : y ∈ V)
    (hwy : w ≠ y) :
    ∃ α : ℝ → F, ∃ τ tOld : ℝ, ContDiff ℝ ∞ α ∧ Function.Injective α ∧
      (∀ t, fderiv ℝ α t ≠ 0) ∧ 0 < τ ∧ τ < tOld ∧ tOld < 1 ∧ b * τ = a ∧
      (∀ t ∈ Icc (0 : ℝ) τ, α t = x + (b * t) • v) ∧ α tOld = w ∧ α 1 = y ∧
      MapsTo α (Ioc τ 1) V := by
  classical
  let line : ℝ → F := fun t => x + t • v
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  have hb : 0 < b := lt_trans ha hab
  have hline_inj : Function.Injective line := by
    intro r s hrs
    change x + r • v = x + s • v at hrs
    have hsmul : r • v = s • v := add_left_cancel hrs
    have hzero : (r - s) • v = 0 := by rw [sub_smul, hsmul, sub_self]
    rcases smul_eq_zero.mp hzero with h | h
    · linarith
    · exact (hv h).elim
  have hfc : line c ∈ V := hline ⟨hac, le_of_lt hcb⟩
  have hfb : line b ∈ V := hline ⟨hab, le_rfl⟩
  let f : Bool → F := fun i => if i then line c else line b
  let g : Bool → F := fun i => if i then w else y
  have hf : Function.Injective f := by
    intro i j hij
    cases i <;> cases j
    · rfl
    · have heq : b = c := hline_inj (by simpa [f] using hij)
      linarith
    · have heq : c = b := hline_inj (by simpa [f] using hij)
      linarith
    · rfl
  have hg : Function.Injective g := by
    intro i j hij
    cases i <;> cases j
    · rfl
    · change y = w at hij
      exact (hwy hij.symm).elim
    · change w = y at hij
      exact (hwy hij).elim
    · rfl
  have hfV : ∀ i, f i ∈ V := by
    intro i
    cases i
    · simpa [f] using hfb
    · simpa [f] using hfc
  have hgV : ∀ i, g i ∈ V := by
    intro i
    cases i
    · simpa [g] using hy
    · simpa [g] using hw
  -- Here the diffeotopy order is the top of ℕ∞, the smooth C∞ order; its ambient
  -- manifold order is the analytic top of ℕ∞ω.
  obtain ⟨Φ, K, _, hKV, hΦK, hΦ⟩ :=
    TauCeti.exists_diffeotopy_final_comp_eq_of_isPreconnected
      (n := (⊤ : ℕ∞ω)) (m := (⊤ : ℕ∞)) hDim (by simp) (by simp)
      hV hVc hf hg hfV hgV
  have hΦc : Φ.final (line c) = w := by
    simpa [f, g] using congrFun hΦ true
  have hΦb : Φ.final (line b) = y := by
    simpa [f, g] using congrFun hΦ false
  have hVfinal : MapsTo Φ.final V V :=
    TauCeti.Diffeotopy.mapsTo_final_of_eqOn_compl Φ hKV hΦK
  let τ : ℝ := a / b
  let tOld : ℝ := c / b
  have hτ : 0 < τ := div_pos ha hb
  have hτold : τ < tOld := div_lt_div_of_pos_right hac hb
  have hold1 : tOld < 1 := (div_lt_one hb).2 hcb
  have hbτ : b * τ = a := by
    dsimp [τ]
    field_simp [ne_of_gt hb]
  have hbold : b * tOld = c := by
    dsimp [tOld]
    field_simp [ne_of_gt hb]
  let curve : ℝ → F := fun t => x + (b * t) • v
  let α : ℝ → F := fun t => Φ.final (curve t)
  have hαsmooth : ContDiff ℝ ∞ α := by
    have hfinal : ContDiff ℝ ∞ (Φ.final : F → F) :=
      contMDiff_iff_contDiff.mp Φ.final.contMDiff
    have hcurve : ContDiff ℝ ∞ curve := by
      fun_prop
    exact hfinal.comp hcurve
  have hcurve_deriv (t : ℝ) :
      HasFDerivAt curve ((ContinuousLinearMap.id ℝ ℝ).smulRight (b • v)) t := by
    simpa only [curve, id_eq, smul_smul, mul_comm] using
      ((hasFDerivAt_id t).smul_const (b • v)).const_add x
  have hcurve_deriv_ne (t : ℝ) : fderiv ℝ curve t ≠ 0 := by
    intro hz
    have hzero : (ContinuousLinearMap.id ℝ ℝ).smulRight (b • v) = 0 := by
      rw [← (hcurve_deriv t).fderiv]
      exact hz
    have hval := congrArg (fun L : ℝ →L[ℝ] F => L 1) hzero
    have hbv : b • v = 0 := by simpa using hval
    rcases smul_eq_zero.mp hbv with h | h
    · exact (ne_of_gt hb) h
    · exact (hv h).elim
  have hcurve_inj : Function.Injective curve := by
    intro s t hst
    have hparam : b * s = b * t := hline_inj (by simpa [curve, line] using hst)
    exact mul_left_cancel₀ (ne_of_gt hb) hparam
  have hαinj : Function.Injective α := by
    intro s t hst
    apply hcurve_inj
    exact Φ.final.injective (by simpa [α] using hst)
  have hαderiv : ∀ t, fderiv ℝ α t ≠ 0 := by
    intro t hzero
    have hαdiff : DifferentiableAt ℝ α t := (hαsmooth.differentiable (by simp)) t
    have hinv : ContDiff ℝ ∞ (Φ.final.symm : F → F) :=
      contMDiff_iff_contDiff.mp Φ.final.symm.contMDiff
    have hinvdiff : DifferentiableAt ℝ (Φ.final.symm : F → F) (α t) :=
      (hinv.differentiable (by simp)) (α t)
    have hcomp := fderiv_comp t hinvdiff hαdiff
    have hleft : (Φ.final.symm : F → F) ∘ α = curve := by
      funext s
      change Φ.final.symm (Φ.final (curve s)) = curve s
      exact Φ.final.symm_apply_apply (curve s)
    rw [hleft] at hcomp
    have hcurvezero : fderiv ℝ curve t = 0 := by
      simpa [hzero] using hcomp
    exact hcurve_deriv_ne t hcurvezero
  have hprefix : ∀ t ∈ Icc (0 : ℝ) τ, α t = x + (b * t) • v := by
    intro t ht
    have hbt0 : 0 ≤ b * t := mul_nonneg (le_of_lt hb) ht.1
    have hbta : b * t ≤ a := by
      rw [← hbτ]
      exact mul_le_mul_of_nonneg_left ht.2 (le_of_lt hb)
    have hbt : b * t ∈ Icc (0 : ℝ) a := ⟨hbt0, hbta⟩
    have hnotV : line (b * t) ∉ V := by
      intro hmem
      exact (Set.disjoint_left.mp hfix hmem) ⟨b * t, hbt, rfl⟩
    have hnotK : line (b * t) ∉ K := fun hk => hnotV (hKV hk)
    change Φ.final (line (b * t)) = line (b * t)
    simpa only [TauCeti.Diffeotopy.final_apply, id_eq] using hΦK 1 hnotK
  have hold : α tOld = w := by
    change Φ.final (curve tOld) = w
    rw [show curve tOld = line c by simp [curve, line, hbold]]
    exact hΦc
  have hend : α 1 = y := by
    change Φ.final (curve 1) = y
    rw [show curve 1 = line b by simp [curve, line]]
    exact hΦb
  have htail : MapsTo α (Ioc τ 1) V := by
    intro t ht
    change Φ.final (curve t) ∈ V
    apply hVfinal
    apply hline
    have hbtlower : a < b * t := by
      rw [← hbτ]
      exact mul_lt_mul_of_pos_left ht.1 hb
    have hbtupper : b * t ≤ b := by
      calc
        b * t ≤ b * 1 := mul_le_mul_of_nonneg_left ht.2 (le_of_lt hb)
        _ = b := mul_one b
    exact ⟨hbtlower, hbtupper⟩
  refine ⟨α, τ, tOld, hαsmooth, hαinj, hαderiv, hτ, hτold, hold1, hbτ,
    hprefix, hold, hend, htail⟩

end GKEK.Internal.Diffusive
