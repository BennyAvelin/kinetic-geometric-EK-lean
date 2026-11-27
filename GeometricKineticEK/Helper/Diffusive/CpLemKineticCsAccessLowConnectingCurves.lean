/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsLayers
public import GeometricKineticEK.Helper.Assembly.EqEkNeckBounds
public import GeometricKineticEK.Helper.Diffusive.CgRemNeckReduction
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # Low connecting curves for the kinetic Cauchy--Schwarz layers -/

@[expose] public section

namespace GKEK.Internal.Diffusive

open Set Topology MeasureTheory
open scoped ContDiff

private theorem kineticCsAccess_profileAntitoneLeft {g : ℝ → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hgnonneg : ∀ x, 0 ≤ g x) (hgzero : g 0 = 0) :
    AntitoneOn g (Set.Iic (0 : ℝ)) := by
  intro x hx y hy hxy
  by_cases hEq : x = y
  · simp [hEq]
  have hx' : x ≤ 0 := by simpa using hx
  have hy' : y ≤ 0 := by simpa using hy
  have hxylt : x < y := lt_of_le_of_ne hxy hEq
  have hxneg : x < 0 := lt_of_lt_of_le hxylt hy'
  let θ : ℝ := (y - x) / (-x)
  have hden : 0 < -x := neg_pos.mpr hxneg
  have hθnonneg : 0 ≤ θ := by
    dsimp [θ]
    exact div_nonneg (sub_nonneg.mpr hxy) hden.le
  have hθle : θ ≤ 1 := by
    dsimp [θ]
    rw [div_le_iff₀ hden]
    nlinarith [hy']
  have hprod : θ * (-x) = y - x := by
    dsimp [θ]
    field_simp [ne_of_lt hxneg]
  have hcomb : (1 - θ) * x = y := by
    calc
      (1 - θ) * x = x + θ * (-x) := by ring
      _ = x + (y - x) := by rw [hprod]
      _ = y := by ring
  have hcv := hg.2 (Set.mem_univ x) (Set.mem_univ (0 : ℝ))
    (by linarith [hθle]) hθnonneg (by ring : (1 - θ) + θ = 1)
  have hcv' : g y ≤ (1 - θ) * g x := by
    simpa [smul_eq_mul, hcomb, hgzero] using hcv
  have hmul : (1 - θ) * g x ≤ g x := by
    calc
      (1 - θ) * g x ≤ 1 * g x :=
        mul_le_mul_of_nonneg_right (by linarith [hθnonneg]) (hgnonneg x)
      _ = g x := one_mul _
  exact hcv'.trans hmul

private theorem kineticCsAccess_profileMonotoneRight {g : ℝ → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hgnonneg : ∀ x, 0 ≤ g x) (hgzero : g 0 = 0) :
    MonotoneOn g (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  by_cases hEq : x = y
  · simp [hEq]
  have hx' : 0 ≤ x := by simpa using hx
  have hy' : 0 ≤ y := by simpa using hy
  have hypos : 0 < y := lt_of_le_of_lt hx' (lt_of_le_of_ne hxy hEq)
  let θ : ℝ := x / y
  have hθnonneg : 0 ≤ θ := div_nonneg hx hypos.le
  have hθle : θ ≤ 1 := by
    dsimp [θ]
    rw [div_le_iff₀ hypos]
    simpa using hxy
  have hprod : θ * y = x := by
    dsimp [θ]
    field_simp [ne_of_gt hypos]
  have hcv := hg.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ y)
    (by linarith [hθle]) hθnonneg (by ring : (1 - θ) + θ = 1)
  have hcv' : g x ≤ θ * g y := by
    simpa [smul_eq_mul, hprod, hgzero] using hcv
  have hmul : θ * g y ≤ g y := by
    calc
      θ * g y ≤ 1 * g y := mul_le_mul_of_nonneg_right hθle (hgnonneg y)
      _ = g y := one_mul _
  exact hcv'.trans hmul

private theorem kineticCsAccess_convex_upper_bound {g : ℝ → ℝ}
    (hg : ConvexOn ℝ Set.univ g) {a b t : ℝ} (hab : a < b)
    (ht : t ∈ Set.Icc a b) : g t ≤ max (g a) (g b) := by
  let θ : ℝ := (t - a) / (b - a)
  have hden : 0 < b - a := sub_pos.mpr hab
  have hθ0 : 0 ≤ θ := by
    dsimp [θ]
    exact div_nonneg (sub_nonneg.mpr ht.1) hden.le
  have hθ1 : θ ≤ 1 := by
    dsimp [θ]
    rw [div_le_one hden]
    linarith [ht.2]
  have hcomb : (1 - θ) * a + θ * b = t := by
    dsimp [θ]
    field_simp
    ring
  have hcv := hg.2 (Set.mem_univ a) (Set.mem_univ b) (by linarith [hθ1])
    hθ0 (by ring : (1 - θ) + θ = 1)
  have hcv' : g t ≤ (1 - θ) * g a + θ * g b := by
    rw [← hcomb]
    simpa [smul_eq_mul] using hcv
  have hmax : (1 - θ) * g a + θ * g b ≤ max (g a) (g b) := by
    calc
      (1 - θ) * g a + θ * g b ≤
          (1 - θ) * max (g a) (g b) + θ * max (g a) (g b) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hθ1)
        · exact mul_le_mul_of_nonneg_left (le_max_right _ _) hθ0
      _ = max (g a) (g b) := by ring
  exact hcv'.trans hmax

private theorem kineticCsAccess_terminal_isClosed {d : ℕ}
    (U : GKEK.Pos d → ℝ) (lam : ℝ) (q : GKEK.Pos d)
    (A : Set (GKEK.Phase d)) (hA : GKEK.IsTerminal U lam q A) : IsClosed A := by
  rcases hA.1 with ⟨θ, r, hθ, hr, hEq⟩
  rw [hEq, GKEK.tiltedEllipsoid]
  have hq : Continuous (fun x : GKEK.Phase d => x.q - q) :=
    (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).sub continuous_const
  have hp : Continuous (fun x : GKEK.Phase d => x.p + θ • (x.q - q)) :=
    (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).add
      ((continuous_const : Continuous fun _ : GKEK.Phase d => θ).smul hq)
  have hnormq : Continuous (fun x : GKEK.Phase d => ‖x.q - q‖) :=
    continuous_norm.comp hq
  have hnormp : Continuous (fun x : GKEK.Phase d => ‖x.p + θ • (x.q - q)‖) :=
    continuous_norm.comp hp
  have hval : Continuous (fun x : GKEK.Phase d =>
      ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2) :=
    (hnormq.pow 2).add (hnormp.pow 2)
  exact isClosed_le hval continuous_const

private theorem kineticCsAccess_lastContact
    {X : Type*} [TopologicalSpace X]
    (a b : ℝ) (F : ℝ → X) (ζ : X → ℝ) (A B : Set X)
    (hab : a < b) (hFcont : ContinuousOn F (Set.Icc a b))
    (hAclosed : IsClosed A) (hFa : F a ∈ A)
    (hζF : ∀ t ∈ Set.Icc a b, ζ (F t) = 1)
    (hζB : ∀ x ∈ B, ζ x = 0) :
    ∃ u ∈ Set.Icc a b, F u ∈ A ∧
      ∀ t ∈ Set.Ioc u b, F t ∉ A ∪ B := by
  let J : Set ℝ := Set.Icc a b
  let S : Set J := {t | F t.1 ∈ A}
  have hFJ : Continuous (fun t : J => F t.1) := hFcont.domRestrict
  have hSclosed : IsClosed S := hAclosed.preimage hFJ
  have hScompact : IsCompact S :=
    isCompact_univ.of_isClosed_subset hSclosed (Set.subset_univ _)
  let C : Set ℝ := Subtype.val '' S
  have hCcompact : IsCompact C := hScompact.image continuous_subtype_val
  have hCnonempty : C.Nonempty := by
    refine ⟨a, ?_⟩
    refine ⟨⟨a, left_mem_Icc.mpr hab.le⟩, ?_, rfl⟩
    exact hFa
  obtain ⟨u, huC, hgreatest⟩ := hCcompact.exists_isGreatest hCnonempty
  rcases huC with ⟨⟨u', huJ⟩, huS, huEq⟩
  change u' = u at huEq
  subst u
  change F u' ∈ A at huS
  have huJ' : u' ∈ Set.Icc a b := huJ
  refine ⟨u', huJ', huS, ?_⟩
  intro t ht hterm
  rcases ht with ⟨htu, htb⟩
  have hnotA : F t ∉ A := by
    intro hFt
    have htJ : t ∈ Set.Icc a b := ⟨le_trans huJ'.1 htu.le, htb⟩
    have htC : t ∈ C := by
      exact ⟨⟨t, htJ⟩, hFt, rfl⟩
    have hle := hgreatest htC
    exact (not_le_of_gt htu) hle
  have hnotB : F t ∉ B := by
    intro hFt
    have hζone : ζ (F t) = 1 := hζF t ⟨le_trans huJ'.1 htu.le, htb⟩
    have hζzero : ζ (F t) = 0 := hζB (F t) hFt
    linarith
  exact not_or.mpr ⟨hnotA, hnotB⟩ hterm

private theorem kineticCsAccess_firstContact
    {X : Type*} [TopologicalSpace X]
    (a b : ℝ) (F : ℝ → X) (ζ : X → ℝ) (A B : Set X)
    (hab : a < b) (hFcont : ContinuousOn F (Set.Icc a b))
    (hBclosed : IsClosed B) (hFb : F b ∈ B)
    (hζF : ∀ t ∈ Set.Icc a b, ζ (F t) = 0)
    (hζA : ∀ x ∈ A, ζ x = 1) :
    ∃ u ∈ Set.Icc a b, F u ∈ B ∧
      ∀ t ∈ Set.Ico a u, F t ∉ A ∪ B := by
  let J : Set ℝ := Set.Icc a b
  let S : Set J := {t | F t.1 ∈ B}
  have hFJ : Continuous (fun t : J => F t.1) := hFcont.domRestrict
  have hSclosed : IsClosed S := hBclosed.preimage hFJ
  have hScompact : IsCompact S :=
    isCompact_univ.of_isClosed_subset hSclosed (Set.subset_univ _)
  let C : Set ℝ := Subtype.val '' S
  have hCcompact : IsCompact C := hScompact.image continuous_subtype_val
  have hCnonempty : C.Nonempty := by
    refine ⟨b, ?_⟩
    refine ⟨⟨b, right_mem_Icc.mpr hab.le⟩, ?_, rfl⟩
    exact hFb
  obtain ⟨u, huC, hleast⟩ := hCcompact.exists_isLeast hCnonempty
  rcases huC with ⟨⟨u', huJ⟩, huS, huEq⟩
  change u' = u at huEq
  subst u
  change F u' ∈ B at huS
  have huJ' : u' ∈ Set.Icc a b := huJ
  refine ⟨u', huJ', huS, ?_⟩
  intro t ht hterm
  rcases ht with ⟨hat, htu⟩
  have hnotB : F t ∉ B := by
    intro hFt
    have htJ : t ∈ Set.Icc a b := ⟨hat, le_trans htu.le huJ'.2⟩
    have htC : t ∈ C := by
      exact ⟨⟨t, htJ⟩, hFt, rfl⟩
    have hle := hleast htC
    exact (not_le_of_gt htu) hle
  have hnotA : F t ∉ A := by
    intro hFt
    have hζzero : ζ (F t) = 0 := hζF t ⟨hat, le_trans htu.le huJ'.2⟩
    have hζone : ζ (F t) = 1 := hζA (F t) hFt
    linarith
  exact not_or.mpr ⟨hnotA, hnotB⟩ hterm

set_option maxHeartbeats 400000 in
-- The separator chain differentiates a scalar composition through the finite-dimensional L² chart.
private theorem kineticCsAccess_separatorConstant {d : ℕ}
    (U : GKEK.Pos d → ℝ) (Hstar r a b cval : ℝ)
    (Ψ : GKEK.Chart (2 * d - 1) → GKEK.Phase d)
    (ζ : GKEK.Phase d → ℝ) (O : Set (GKEK.Chart (2 * d - 1)))
    (N : Set (GKEK.Phase d)) (hab : a < b)
    (hO : IsOpen O) (hΨ : ContDiffOn ℝ 1 Ψ O)
    (hζ : ContDiffOn ℝ 2 ζ Set.univ) (hr : 0 < r)
    (hLineO : ∀ t ∈ Set.Icc a b,
      WithLp.toLp 2 (t, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))) ∈ O)
    (hNotN : ∀ t ∈ Set.Icc a b,
      Ψ (WithLp.toLp 2 (t, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) ∉ N)
    (hEnergy : ∀ t ∈ Set.Icc a b,
      GKEK.ham U (Ψ (WithLp.toLp 2 (t, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))))) ≤
        Hstar - r)
    (hGrad : tsupport (gradient ζ) \ N ⊆
      {x | Hstar + r / 4 ≤ GKEK.ham U x})
    (hStart : ζ (Ψ (WithLp.toLp 2 (a,
      (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))))) = cval ∨
      ζ (Ψ (WithLp.toLp 2 (b,
        (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))))) = cval) :
    ∀ t ∈ Set.Icc a b,
      ζ (Ψ (WithLp.toLp 2 (t, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))))) = cval := by
  let c : ℝ → GKEK.Chart (2 * d - 1) := fun t =>
    WithLp.toLp 2 (a, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))) +
      (t - a) • WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))
  let F : ℝ → ℝ := fun t => ζ (Ψ (c t))
  have hcEq (t : ℝ) : c t =
      WithLp.toLp 2 (t, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))) := by
    apply WithLp.ofLp_injective 2
    change (a, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))) +
        (t - a) • (1, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))) = (t, 0)
    ext <;> simp
  have hLineO' : ∀ t ∈ Set.Icc a b, c t ∈ O := by
    intro t ht
    rw [hcEq]
    exact hLineO t ht
  have hNotN' : ∀ t ∈ Set.Icc a b, Ψ (c t) ∉ N := by
    intro t ht
    simpa only [hcEq] using hNotN t ht
  have hEnergy' : ∀ t ∈ Set.Icc a b, GKEK.ham U (Ψ (c t)) ≤ Hstar - r := by
    intro t ht
    simpa only [hcEq] using hEnergy t ht
  have hc : Continuous c := by fun_prop
  have hΨcont : ContinuousOn Ψ O := hΨ.continuousOn
  have hFcont : ContinuousOn F (Set.Icc a b) := by
    apply hζ.continuousOn.comp
    · exact hΨcont.comp hc.continuousOn hLineO'
    · exact Set.mapsTo_univ _ _
  have hζcd : ContDiff ℝ 2 ζ := contDiffOn_univ.mp hζ
  have hFderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt F 0 t := by
    intro t ht
    have htcc : t ∈ Set.Icc a b := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    let x : GKEK.Phase d := Ψ (c t)
    have hxNotN : x ∉ N := hNotN' t htcc
    have hxEnergy : GKEK.ham U x ≤ Hstar - r := hEnergy' t htcc
    have hxtsupport : x ∉ tsupport (gradient ζ) := by
      intro hx
      have hxhigh : Hstar + r / 4 ≤ GKEK.ham U x := hGrad ⟨hx, hxNotN⟩
      linarith
    have hxgrad : gradient ζ x = 0 := by
      by_contra hne
      have hsupport : x ∈ Function.support (gradient ζ) := by
        simpa [Function.mem_support] using hne
      exact hxtsupport (subset_closure hsupport)
    have hζfd : fderiv ℝ ζ x = 0 := by
      calc
        fderiv ℝ ζ x = InnerProductSpace.toDual ℝ (GKEK.Phase d) (gradient ζ x) := by
          symm
          simp
        _ = 0 := by simp [hxgrad]
    have hcO : c t ∈ O := hLineO' t htcc
    have hΨat : HasFDerivAt Ψ (fderiv ℝ Ψ (c t)) (c t) :=
      ((hΨ.contDiffAt (hO.mem_nhds hcO)).differentiableAt (by norm_num)).hasFDerivAt
    have hcHas : HasDerivAt c
        (WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) t := by
      have hsub : HasDerivAt (fun s => s - a) 1 t := (hasDerivAt_id t).sub_const a
      simpa [c] using (hsub.smul_const
        (WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))))).const_add
          (WithLp.toLp 2 (a, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))))
    have hq := hΨat.comp_hasDerivAt_of_eq t hcHas rfl
    have hζat : DifferentiableAt ℝ ζ x :=
      (hζcd.contDiffAt (x := x)).differentiableAt (by norm_num)
    have hζhas : HasFDerivAt ζ (0 : GKEK.Phase d →L[ℝ] ℝ) x := by
      have h := hζat.hasFDerivAt
      rwa [hζfd] at h
    have hcomp := hζhas.comp_hasDerivAt t hq
    have hcomp' : HasDerivAt F 0 t := by
      simpa [F, Function.comp_def, hcEq] using hcomp
    exact hcomp'
  have hFdiff : DifferentiableOn ℝ F (interior (Set.Icc a b)) := by
    rw [interior_Icc]
    intro t ht
    exact (hFderiv t ht).differentiableAt.differentiableWithinAt
  have hFmono : MonotoneOn F (Set.Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b) hFcont hFdiff
      (fun t ht => by rw [(hFderiv t (by simpa [interior_Icc] using ht)).deriv])
  have hFantimono : AntitoneOn F (Set.Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b) hFcont hFdiff
      (fun t ht => by rw [(hFderiv t (by simpa [interior_Icc] using ht)).deriv])
  intro t ht
  rw [← hcEq t]
  change F t = cval
  have h₁ : F a ≤ F t := hFmono (left_mem_Icc.mpr hab.le) ht ht.1
  have h₂ : F t ≤ F a := hFantimono (left_mem_Icc.mpr hab.le) ht ht.1
  have hStart' : F a = cval := by
    rcases hStart with hStart | hFinish
    · simpa [F, hcEq] using hStart
    · have hEqab : F a = F b := le_antisymm
        (hFmono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le)
        (hFantimono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le)
      rw [hEqab]
      simpa [F, hcEq] using hFinish
  calc
    F t = F a := le_antisymm h₂ h₁
    _ = cval := hStart'

private theorem kineticCsAccess_centerlineOutsideBridge {d : ℕ}
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Ψ : GKEK.Chart (2 * d - 1) → GKEK.Phase d)
    (Ψinv : GKEK.Phase d → GKEK.Chart (2 * d - 1))
    (O : Set (GKEK.Chart (2 * d - 1)))
    (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (N : Set (GKEK.Phase d)) (sMinus sPlus a b tMinus tPlus : ℝ)
    (hI : I = Set.Ioo sMinus sPlus)
    (hIrange : I ⊆ Set.Icc tMinus tPlus)
    (hPathRange : Set.Icc a b ⊆ Set.Icc tMinus tPlus) (hYzero :
      (0 : EuclideanSpace ℝ (Fin (2 * d - 1))) ∈ closure Y)
    (hTube : (WithLp.toLp 2 ''
      (Set.Icc tMinus tPlus ×ˢ closure Y)) ⊆ O)
    (hInv : ∀ c ∈ O, Ψinv (Ψ c) = c)
    (hCanonical : ∀ c ∈ WithLp.toLp 2 '' (closure I ×ˢ closure Y),
      Ψ c = z + P c)
    (hN : N = (fun c => z + P c) ''
      (WithLp.toLp 2 '' (I ×ˢ Y)))
    (hSide : ∀ t ∈ Set.Icc a b, t ≤ sMinus ∨ sPlus ≤ t) :
    ∀ t ∈ Set.Icc a b,
      Ψ (WithLp.toLp 2 (t, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) ∉ N := by
  intro t ht hxN
  have hLineO : WithLp.toLp 2 (t,
      (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))) ∈ O := by
    apply hTube
    exact ⟨(t, 0), ⟨hPathRange ht, hYzero⟩, rfl⟩
  rw [hN] at hxN
  rcases hxN with ⟨c, hc, hEq⟩
  rcases hc with ⟨p, hp, hpc⟩
  have hpI : p.1 ∈ I := hp.1
  have hpY : p.2 ∈ Y := hp.2
  have hChartO : WithLp.toLp 2 p ∈ O := by
    apply hTube
    exact ⟨p, ⟨hIrange hpI, subset_closure hpY⟩, rfl⟩
  have hChartCanonical : Ψ (WithLp.toLp 2 p) = z + P (WithLp.toLp 2 p) :=
    hCanonical (WithLp.toLp 2 p)
      ⟨p, ⟨subset_closure hpI, subset_closure hpY⟩, rfl⟩
  have hΨeq : Ψ (WithLp.toLp 2 (t,
      (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) = Ψ (WithLp.toLp 2 p) := by
    calc
      Ψ (WithLp.toLp 2 (t, 0)) = z + P c := hEq.symm
      _ = z + P (WithLp.toLp 2 p) := by rw [← hpc]
      _ = Ψ (WithLp.toLp 2 p) := hChartCanonical.symm
  have hcoord := congrArg Ψinv hΨeq
  rw [hInv _ hLineO, hInv _ hChartO] at hcoord
  have htEq : t = p.1 := by
    have hproj := congrArg (fun c : GKEK.Chart (2 * d - 1) =>
      (WithLp.ofLp c).1) hcoord
    simpa using hproj
  rcases hSide t ht with hleft | hright
  · have hs := hI ▸ hpI
    rw [htEq] at hleft
    exact (not_lt_of_ge hleft) hs.1
  · have hs := hI ▸ hpI
    rw [htEq] at hright
    exact (not_le_of_gt hs.2) hright

/-- The low connecting curves step in the proof of Lemma (cp:lem:kinetic-cs-access): the fixed
access tube has first terminal contacts, a central line outside the narrow region, and a uniform
low-energy bound on each access leg. -/
theorem kineticCsAccess_fixedContacts {d : ℕ}
    (U : GKEK.Pos d → ℝ) (lam : ℝ) (qa qb : GKEK.Pos d)
    (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (r Hstar : ℝ) (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (N : Set (GKEK.Phase d)) (φ₀ : ℝ → ℝ) (scMinus scPlus : ℝ)
    (hgconv : ConvexOn ℝ Set.univ g) (hGzero : G 0 = 0)
    (hAccess : GKEK.Internal.Diffusive.AccessGeometry U z P g G r Hstar I Y N A B
      φ₀ scMinus scPlus) :
    ∃ tMinus sMinus sPlus tPlus : ℝ,
      ∃ Ψ : GKEK.Chart (2 * d - 1) → GKEK.Phase d,
        ∃ Ψinv : GKEK.Phase d → GKEK.Chart (2 * d - 1),
          ∃ O : Set (GKEK.Chart (2 * d - 1)),
            ∃ V : Set (GKEK.Phase d),
                tMinus < sMinus ∧ sMinus < sPlus ∧ sPlus < tPlus ∧
                I = Set.Ioo sMinus sPlus ∧
                Y = {y | G y < r} ∧ (A ∪ B) ∩ closure N = ∅ ∧
                g sMinus = 4 * r ∧ g sPlus = 4 * r ∧
                IsOpen O ∧ IsOpen V ∧
                MapsTo Ψ O V ∧ MapsTo Ψinv V O ∧
                (∀ c ∈ O, Ψinv (Ψ c) = c) ∧ (∀ x ∈ V, Ψ (Ψinv x) = x) ∧
                ContDiffOn ℝ 1 Ψ O ∧ ContDiffOn ℝ 1 Ψinv V ∧
                (WithLp.toLp 2 '' (Set.Icc tMinus tPlus ×ˢ closure Y)) ⊆ O ∧
                (∀ c ∈ WithLp.toLp 2 '' (closure I ×ˢ closure Y), Ψ c = z + P c) ∧
                Ψ '' (WithLp.toLp 2 '' ({tMinus} ×ˢ closure Y)) ⊆ interior A ∧
                Ψ '' (WithLp.toLp 2 '' ({tPlus} ×ˢ closure Y)) ⊆ interior B ∧
                (∀ u ∈ Set.Icc sMinus sPlus,
                  Ψ (WithLp.toLp 2 (u, 0)) = z + P (WithLp.toLp 2 (u, 0)) ∧
                    Ψ (WithLp.toLp 2 (u, 0)) ∈ closure N) ∧
                (∀ u ∈ Set.Icc tMinus sMinus,
                  GKEK.ham U (Ψ (WithLp.toLp 2 (u, 0))) ≤ Hstar - r) ∧
                (∀ u ∈ Set.Icc sPlus tPlus,
                  GKEK.ham U (Ψ (WithLp.toLp 2 (u, 0))) ≤ Hstar - r) ∧
                ∃ uMinus uPlus : ℝ,
                  uMinus ∈ Set.Icc tMinus sMinus ∧ uPlus ∈ Set.Icc sPlus tPlus ∧
                  Ψ (WithLp.toLp 2 (uMinus, 0)) ∈ A ∧
                  Ψ (WithLp.toLp 2 (uPlus, 0)) ∈ B ∧
                  (∀ u ∈ Set.Ioc uMinus sMinus,
                    Ψ (WithLp.toLp 2 (u, 0)) ∉ A ∪ B) ∧
                  (∀ u ∈ Set.Ico sPlus uPlus,
                    Ψ (WithLp.toLp 2 (u, 0)) ∉ A ∪ B) := by
  classical
  rcases hAccess with
    ⟨tMinus, sMinus, sPlus, tPlus, hr, hHamz, htm, hms, hst, hIeq, hIlevel,
      hYlevel, hSmall, hN, hφsmooth, hφrange, hφleft, hφright, hφanti, hφhalf,
      hφderiv, hNoTerm, hTermLow, Ψ, Ψinv, O, V, ζ, hSep, hO, hV, hTube, hMap,
      hMapInv, hInv, hInvInv, hΨ, hΨinv, hCanonical, hFaceA, hFaceB, hSideMinus,
      hSidePlus, hζsupport, hζsmooth, hζrange, hζbridge, hGrad, hRegular⟩
  rcases hSep with ⟨OA, OB, hOAopen, hOBopen, hAinOA, hBinOB, hOAOB,
    hζOA, hζOB⟩
  have hrpos : 0 < r := hr
  have hgcont : Continuous g := continuousOn_univ.mp (hgconv.continuousOn isOpen_univ)
  have hIleft : sMinus ∈ closure I := by
    rw [hIeq, closure_Ioo hms.ne]
    exact left_mem_Icc.mpr hms.le
  have hIright : sPlus ∈ closure I := by
    rw [hIeq, closure_Ioo hms.ne]
    exact right_mem_Icc.mpr hms.le
  have hgInside : MapsTo g (Set.Ioo sMinus sPlus) (Set.Iic (4 * r)) := by
    intro s hs
    have hsI : s ∈ I := by rw [hIeq]; exact hs
    have hsLevel : g s < 4 * r := by simpa [hIlevel] using hsI
    exact hsLevel.le
  have hgLeftLe : g sMinus ≤ 4 * r := by
    have hIleft' : sMinus ∈ closure (Set.Ioo sMinus sPlus) := by
      simpa [hIeq] using hIleft
    have hmem := map_mem_closure hgcont hIleft' hgInside
    rw [isClosed_Iic.closure_eq] at hmem
    exact hmem
  have hgRightLe : g sPlus ≤ 4 * r := by
    have hIright' : sPlus ∈ closure (Set.Ioo sMinus sPlus) := by
      simpa [hIeq] using hIright
    have hmem := map_mem_closure hgcont hIright' hgInside
    rw [isClosed_Iic.closure_eq] at hmem
    exact hmem
  have hgLeftGe : 4 * r ≤ g sMinus := by
    by_contra hlt
    have hlt' : g sMinus < 4 * r := lt_of_not_ge hlt
    have hsmI : sMinus ∈ I := by simpa [hIlevel] using hlt'
    rw [hIeq] at hsmI
    exact (not_lt_of_ge le_rfl) hsmI.1
  have hgRightGe : 4 * r ≤ g sPlus := by
    by_contra hlt
    have hlt' : g sPlus < 4 * r := lt_of_not_ge hlt
    have hspI : sPlus ∈ I := by simpa [hIlevel] using hlt'
    rw [hIeq] at hspI
    exact (not_le_of_gt hspI.2) le_rfl
  have hYzero : (0 : EuclideanSpace ℝ (Fin (2 * d - 1))) ∈ Y := by
    rw [hYlevel]
    change G 0 < r
    rw [hGzero]
    exact hr
  have hYzeroClosure : (0 : EuclideanSpace ℝ (Fin (2 * d - 1))) ∈ closure Y :=
    subset_closure hYzero
  have hIrange : I ⊆ Set.Icc tMinus tPlus := by
    intro s hs
    rw [hIeq] at hs
    exact ⟨le_trans htm.le hs.1.le, le_trans hs.2.le hst.le⟩
  have hPathMinus : Set.Icc tMinus sMinus ⊆ Set.Icc tMinus tPlus := by
    intro t ht
    exact ⟨ht.1, le_trans ht.2 (le_trans hms.le hst.le)⟩
  have hPathPlus : Set.Icc sPlus tPlus ⊆ Set.Icc tMinus tPlus := by
    intro t ht
    exact ⟨le_trans htm.le (le_trans hms.le ht.1), ht.2⟩
  have hLineOminus : ∀ t ∈ Set.Icc tMinus sMinus,
      WithLp.toLp 2 (t, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))) ∈ O := by
    intro t ht
    apply hTube
    exact ⟨(t, 0), ⟨hPathMinus ht, hYzeroClosure⟩, rfl⟩
  have hLineOplus : ∀ t ∈ Set.Icc sPlus tPlus,
      WithLp.toLp 2 (t, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))) ∈ O := by
    intro t ht
    apply hTube
    exact ⟨(t, 0), ⟨hPathPlus ht, hYzeroClosure⟩, rfl⟩
  have hNotNminus := kineticCsAccess_centerlineOutsideBridge z P Ψ Ψinv O I Y N
    sMinus sPlus tMinus sMinus tMinus tPlus hIeq hIrange hPathMinus hYzeroClosure
    hTube hInv hCanonical hN (by intro t ht; exact Or.inl ht.2)
  have hNotNplus := kineticCsAccess_centerlineOutsideBridge z P Ψ Ψinv O I Y N
    sMinus sPlus sPlus tPlus tMinus tPlus hIeq hIrange hPathPlus hYzeroClosure
    hTube hInv hCanonical hN (by intro t ht; exact Or.inr ht.1)
  have hEnergyMinus : ∀ t ∈ Set.Icc tMinus sMinus,
      GKEK.ham U (Ψ (WithLp.toLp 2 (t, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))))) ≤
        Hstar - r := by
    intro t ht
    exact hSideMinus t ht 0 (subset_closure hYzero)
  have hEnergyPlus : ∀ t ∈ Set.Icc sPlus tPlus,
      GKEK.ham U (Ψ (WithLp.toLp 2 (t, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))))) ≤
        Hstar - r := by
    intro t ht
    exact hSidePlus t ht 0 (subset_closure hYzero)
  have hStartA : Ψ (WithLp.toLp 2 (tMinus,
      (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) ∈ interior A := by
    apply hFaceA
    exact ⟨WithLp.toLp 2 (tMinus, 0),
      ⟨(tMinus, 0), ⟨by simp, hYzeroClosure⟩, rfl⟩, rfl⟩
  have hStartB : Ψ (WithLp.toLp 2 (tPlus,
      (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) ∈ interior B := by
    apply hFaceB
    exact ⟨WithLp.toLp 2 (tPlus, 0),
      ⟨(tPlus, 0), ⟨by simp, hYzeroClosure⟩, rfl⟩, rfl⟩
  have hAclosed := kineticCsAccess_terminal_isClosed U lam qa A hA
  have hBclosed := kineticCsAccess_terminal_isClosed U lam qb B hB
  let Fminus : ℝ → GKEK.Phase d := fun t =>
    Ψ (WithLp.toLp 2 (t, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))))
  let Fplus : ℝ → GKEK.Phase d := fun t =>
    Ψ (WithLp.toLp 2 (t, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))))
  have hFminusCont : ContinuousOn Fminus (Set.Icc tMinus sMinus) := by
    dsimp [Fminus]
    apply hΨ.continuousOn.comp
    · exact (by fun_prop : Continuous fun t : ℝ =>
        WithLp.toLp 2 (t, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))).continuousOn
    · exact fun t ht => hLineOminus t ht
  have hFplusCont : ContinuousOn Fplus (Set.Icc sPlus tPlus) := by
    dsimp [Fplus]
    apply hΨ.continuousOn.comp
    · exact (by fun_prop : Continuous fun t : ℝ =>
        WithLp.toLp 2 (t, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))).continuousOn
    · exact fun t ht => hLineOplus t ht
  have hζstartMinus : ζ (Fminus tMinus) = 1 := by
    have hOA : Fminus tMinus ∈ OA := hAinOA (interior_subset hStartA)
    exact hζOA (Fminus tMinus) hOA
  have hζstartPlus : ζ (Fplus tPlus) = 0 := by
    have hOB : Fplus tPlus ∈ OB := hBinOB (interior_subset hStartB)
    exact hζOB (Fplus tPlus) hOB
  have hζminusAll := kineticCsAccess_separatorConstant U Hstar r tMinus sMinus 1
    Ψ ζ O N htm hO hΨ hζsmooth hr hLineOminus
    hNotNminus hEnergyMinus hGrad (Or.inl hζstartMinus)
  have hζplusAll := kineticCsAccess_separatorConstant U Hstar r sPlus tPlus 0
    Ψ ζ O N hst hO hΨ hζsmooth hr hLineOplus
    hNotNplus hEnergyPlus hGrad (Or.inr hζstartPlus)
  have hζminus : ∀ t ∈ Set.Icc tMinus sMinus, ζ (Fminus t) = 1 := by
    intro t ht
    exact hζminusAll t ht
  have hζplus : ∀ t ∈ Set.Icc sPlus tPlus, ζ (Fplus t) = 0 := by
    intro t ht
    exact hζplusAll t ht
  have hContactMinus := kineticCsAccess_lastContact tMinus sMinus Fminus ζ A B
    htm hFminusCont hAclosed
    (by simpa [Fminus] using (interior_subset hStartA)) hζminus
    (fun x hx => hζOB x (hBinOB hx))
  have hContactPlus := kineticCsAccess_firstContact sPlus tPlus Fplus ζ A B
    hst hFplusCont hBclosed
    (by simpa [Fplus] using (interior_subset hStartB)) hζplus
    (fun x hx => hζOA x (hAinOA hx))
  rcases hContactMinus with ⟨uMinus, huMinus, hAtMinus, hAvoidMinus⟩
  rcases hContactPlus with ⟨uPlus, huPlus, hBtPlus, hAvoidPlus⟩
  refine ⟨tMinus, sMinus, sPlus, tPlus, Ψ, Ψinv, O, V, ?_⟩
  refine ⟨htm, hms, hst, hIeq, hYlevel, hNoTerm,
    le_antisymm hgLeftLe hgLeftGe, le_antisymm hgRightLe hgRightGe,
    hO, hV, hMap, hMapInv, hInv, hInvInv,
    hΨ, hΨinv, hTube, hCanonical, hFaceA, hFaceB, ?_, hEnergyMinus,
    hEnergyPlus, ?_⟩
  · intro u hu
    have huI : u ∈ closure I := by
      rw [hIeq, closure_Ioo hms.ne]
      exact hu
    have hPairClosure : (u, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))) ∈
        closure (I ×ˢ Y) := by
      rw [closure_prod_eq]
      exact ⟨huI, hYzeroClosure⟩
    have hChartMem : WithLp.toLp 2 (u,
        (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))) ∈
        WithLp.toLp 2 '' (closure I ×ˢ closure Y) :=
      ⟨(u, 0), ⟨huI, hYzeroClosure⟩, rfl⟩
    have hCanonicalU : Ψ (WithLp.toLp 2 (u, 0)) =
        z + P (WithLp.toLp 2 (u, 0)) := hCanonical _ hChartMem
    let f : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) → GKEK.Phase d :=
      fun p => z + P (WithLp.toLp 2 p)
    have hfcont : Continuous f := by fun_prop
    have hfMaps : Set.MapsTo f (I ×ˢ Y) N := by
      intro p hp
      rw [hN]
      exact ⟨WithLp.toLp 2 p, ⟨p, hp, rfl⟩, rfl⟩
    have hInClosure : f (u, 0) ∈ closure N := map_mem_closure hfcont hPairClosure hfMaps
    exact ⟨hCanonicalU, by rw [hCanonicalU]; exact hInClosure⟩
  · exact ⟨uMinus, uPlus, huMinus, huPlus, hAtMinus, hBtPlus,
      hAvoidMinus, hAvoidPlus⟩

private theorem kineticCsAccess_scaleTransverse_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → ℝ) (hGconv : ConvexOn ℝ Set.univ G) (hGzero : G 0 = 0)
    (hGnonneg : ∀ y, 0 ≤ G y) {c : ℝ} (hc : c ∈ Set.Icc 0 1) (y : E) :
    G (c • y) ≤ G y := by
  have hcv := hGconv.2 (Set.mem_univ (0 : E)) (Set.mem_univ y)
    (by linarith [hc.2]) hc.1 (by ring : (1 - c) + c = 1)
  have hcomb : (1 - c) • (0 : E) + c • y = c • y := by simp
  have hcv' : G (c • y) ≤ (1 - c) * G 0 + c * G y := by
    simpa [smul_eq_mul, hcomb] using hcv
  rw [hGzero] at hcv'
  nlinarith [hGnonneg y, hc.1, hc.2]

private theorem kineticCsAccess_neckEnergyGap {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (a Hstar rstar r₀ : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (omegaMod : ℝ → ℝ) (rtilde : ℝ) (hScale : 100 * rtilde < rstar)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource
      hd U γ qa qb z n E P Hstar a rstar r₀ IY g G omegaMod)
    {δ s : ℝ} {y : EuclideanSpace ℝ (Fin (2 * d - 1))}
    (hδ : 0 < δ) (hδle : δ ≤ rtilde)
    (hgs0 : δ ≤ g s) (hgs : g s ≤ 4 * rtilde)
    (hGy : G y ≤ (1 / 32 : ℝ) * δ) :
    GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) ≤ Hstar - δ / 2 := by
  have hrstar : 0 < rstar := hGeometry.profiles4.2.2.2
  have h4r : 4 * rstar < r₀ := hGeometry.profiles5.1
  have hmodulus := hGeometry.profiles5.2.1
  have hmodulus' : ∀ t, 0 ≤ t → t ≤ 4 * rstar → omegaMod t ≤ t / 8 := by
    intro t ht0 ht4
    exact hmodulus t ⟨ht0, ht4⟩
  have hrtilde : 0 < rtilde := lt_of_lt_of_le hδ hδle
  let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y =>
    GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hstar - g s + G y)
  let Φ : GKEK.Chart (2 * d - 1) → GKEK.Phase d := fun c => z + P c
  have hsplit : ∀ s y, g s < r₀ → G y < r₀ →
      GKEK.ham U (Φ (WithLp.toLp 2 (s, y))) = Hstar - g s + G y + R s y := by
    intro s y _ _
    simp [R, Φ]
  have hR : ∀ s y, g s < r₀ → G y < r₀ →
      |R s y| ≤ omegaMod (g s) + omegaMod (G y) := by
    intro s y hs hy
    simpa [R] using hGeometry.profiles4.2.2.1 s y hs hy
  have hrtildeStar : rtilde < rstar := by
    nlinarith [hScale, hrtilde]
  have hgsnonneg : 0 ≤ g s := by linarith
  have hgsstar : g s ≤ 4 * rstar := by nlinarith [hgs, hrtildeStar]
  have hGnonneg : 0 ≤ G y := hGeometry.profiles2.1 y
  have hGstar : G y ≤ rstar := by
    have : (1 / 32 : ℝ) * δ ≤ rstar := by nlinarith [hδle, hrtildeStar]
    exact hGy.trans this
  have hbound := GKEK.Internal.Assembly.neckEnergy_bounds U g G R omegaMod
    r₀ rstar Hstar hrstar h4r Φ hsplit hR hmodulus'
    (s := s) (y := y) hgsnonneg hgsstar hGnonneg hGstar
  have hneck : GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) ≤
      Hstar - 7 * g s / 8 + 9 * G y / 8 := by simpa [Φ] using hbound.2
  calc
    GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) ≤
        Hstar - 7 * g s / 8 + 9 * G y / 8 := hneck
    _ ≤ Hstar - δ / 2 := by nlinarith [hgs0, hGy]

private theorem kineticCsAccess_profileInterval {d : ℕ}
    {U : GKEK.Pos d → ℝ} {z : GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {g : ℝ → ℝ} {G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ}
    {r Hstar : ℝ} {I : Set ℝ} {Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    {N A B : Set (GKEK.Phase d)} {φ₀ : ℝ → ℝ} {scMinus scPlus : ℝ}
    (hAccess : GKEK.Internal.Diffusive.AccessGeometry U z P g G r Hstar
      I Y N A B φ₀ scMinus scPlus) : I = {s | g s < 4 * r} := by
  rcases hAccess with
    ⟨tMinus, sMinus, sPlus, tPlus, hr, hHamz, htm, hms, hst, hIeq, hIlevel,
      hYlevel, hSmall, hN, hφsmooth, hφrange, hφleft, hφright, hφanti, hφhalf,
      hφderiv, hNoTerm, hTermLow, Ψ, Ψinv, O, V, ζ, hSep, hO, hV, hTube, hMap,
      hMapInv, hInv, hInvInv, hΨ, hΨinv, hCanonical, hFaceA, hFaceB, hSideMinus,
      hSidePlus, hζsupport, hζsmooth, hζrange, hζbridge, hGrad, hRegular⟩
  exact hIlevel

private def kineticCsAccess_clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

private theorem kineticCsAccess_clamp01_mem (t : ℝ) :
    kineticCsAccess_clamp01 t ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact le_max_left _ _
  · exact max_le_iff.mpr ⟨by norm_num, min_le_left _ _⟩

private theorem kineticCsAccess_clamp01_of_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    kineticCsAccess_clamp01 t = t := by
  simp [kineticCsAccess_clamp01, ht.1, ht.2]

private theorem kineticCsAccess_clamp01_le_zero {t : ℝ} (ht : t ≤ 0) :
    kineticCsAccess_clamp01 t = 0 := by
  simp [kineticCsAccess_clamp01, ht]

private theorem kineticCsAccess_clamp01_ge_one {t : ℝ} (ht : 1 ≤ t) :
    kineticCsAccess_clamp01 t = 1 := by
  simp [kineticCsAccess_clamp01, ht]

private theorem kineticCsAccess_clamp01_lipschitz :
    LipschitzWith 1 kineticCsAccess_clamp01 := by
  change LipschitzWith 1 (fun t : ℝ => max 0 (min 1 t))
  simpa using LipschitzWith.max (LipschitzWith.const 0)
    (LipschitzWith.min (LipschitzWith.const 1) LipschitzWith.id)

private theorem kineticCsAccess_affineSmul_lipschitz {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (a v : E) :
    LipschitzWith ‖v‖₊ (fun t : ℝ => a + t • v) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [dist_eq_norm]
  have hdiff : (a + x • v) - (a + y • v) = (x - y) • v := by module
  rw [hdiff, norm_smul]
  rw [Real.norm_eq_abs]
  rw [Real.dist_eq]
  simp [mul_comm]

private theorem kineticCsAccess_affineReal_lipschitz (a b : ℝ) :
    LipschitzWith ‖a‖₊ (fun t : ℝ => a * t + b) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq]
  have hdiff : (a * x + b) - (a * y + b) = a * (x - y) := by ring
  rw [hdiff, abs_mul]
  rw [show (‖a‖₊ : ℝ) = |a| by simp [Real.norm_eq_abs]]
  rw [Real.dist_eq]

private theorem kineticCsAccess_scaledClamp_lipschitz (a b : ℝ) :
    LipschitzWith ‖a‖₊ (fun t : ℝ => kineticCsAccess_clamp01 (a * t + b)) := by
  change LipschitzWith ‖a‖₊
    (kineticCsAccess_clamp01 ∘ fun t : ℝ => a * t + b)
  simpa using kineticCsAccess_clamp01_lipschitz.comp
    (kineticCsAccess_affineReal_lipschitz a b)

private theorem kineticCsAccess_lip_deriv_integral {d : ℕ}
    (sigma : ℝ → GKEK.Phase d) (K : NNReal)
    (hLip : LipschitzWith K sigma) :
    AbsolutelyContinuousOnInterval sigma 0 1 ∧
      (∫ t in Set.Icc (0 : ℝ) 1, ‖deriv sigma t‖) ≤ (K : ℝ) := by
  have hLipOn : LipschitzOnWith K sigma (Set.uIcc (0 : ℝ) 1) :=
    hLip.lipschitzOnWith.mono (Set.subset_univ _)
  have hAC : AbsolutelyContinuousOnInterval sigma 0 1 := by
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
      hLipOn.absolutelyContinuousOnInterval
  have hDerivInt : IntervalIntegrable (fun t => ‖deriv sigma t‖) volume 0 1 :=
    hAC.intervalIntegrable_deriv_of_finiteDimensional.norm
  have hPoint : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv sigma t‖ ≤ (K : ℝ) := by
    intro t ht
    exact (norm_deriv_le_of_lipschitz hLip (x₀ := t)).trans le_rfl
  refine ⟨hAC, ?_⟩
  calc
    (∫ t in Set.Icc (0 : ℝ) 1, ‖deriv sigma t‖) =
        ∫ t in Set.Ioc (0 : ℝ) 1, ‖deriv sigma t‖ := integral_Icc_eq_integral_Ioc
    _ = ∫ t in (0 : ℝ)..1, ‖deriv sigma t‖ := by
      symm
      exact intervalIntegral.integral_of_le (by norm_num)
    _ ≤ ∫ t in (0 : ℝ)..1, (K : ℝ) :=
      intervalIntegral.integral_mono_on (by norm_num) hDerivInt intervalIntegrable_const
        (fun t ht => hPoint t ⟨ht.1, ht.2⟩)
    _ = (K : ℝ) := by simp

-- Deciding the nested WithLp chart identities and the three-stage Lipschitz bound exceeds the
-- default reduction budget, so this helper uses a 400000-heartbeat budget.
set_option maxHeartbeats 400000 in
-- The nested chart coordinates and piecewise Lipschitz estimate exceed the default heartbeat budget.
private theorem kineticCsAccess_pathCurve {d : ℕ}
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Ψ : GKEK.Chart (2 * d - 1) → GKEK.Phase d)
    (C : Set (GKEK.Chart (2 * d - 1))) (kP kΨ M : NNReal)
    (hCnorm : ∀ c ∈ C, ‖c‖₊ ≤ M)
    (hP : LipschitzWith kP (fun c => z + P c))
    (hΨ : LipschitzOnWith kΨ Ψ C) (hCconvex : Convex ℝ C)
    (s face contact : ℝ) (y : EuclideanSpace ℝ (Fin (2 * d - 1)))
    (hFaceCanonical : Ψ (WithLp.toLp 2 (face, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) =
      z + P (WithLp.toLp 2 (face, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))))
    (hsY : WithLp.toLp 2 (s, y) ∈ C)
    (hfaceY : WithLp.toLp 2 (face, y) ∈ C)
    (hface0 : WithLp.toLp 2 (face, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))) ∈ C)
    (hcontact0 : WithLp.toLp 2 (contact,
      (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))) ∈ C)
    (hcontactFace : contact ≤ face ∨ face ≤ contact) :
    ∃ sigma : ℝ → GKEK.Phase d,
      sigma 0 = z + P (WithLp.toLp 2 (s, y)) ∧
      sigma 1 = Ψ (WithLp.toLp 2 (contact, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))) ) ∧
      (∀ t, t ≤ 0 → sigma t = z + P (WithLp.toLp 2 (s, y))) ∧
      LipschitzWith (6 * M * (2 * kP + kΨ) + 1) sigma ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (1 / 3),
        sigma t = z + P (WithLp.toLp 2 (s + (face - s) * (3 * t), y))) ∧
      (∀ t ∈ Set.Icc (1 / 3 : ℝ) (2 / 3),
        sigma t = z + P (WithLp.toLp 2 (face, (1 - (3 * t - 1)) • y))) ∧
      (∀ t ∈ Set.Icc (2 / 3 : ℝ) 1,
        ∃ u ∈ Set.uIcc contact face,
          u = face + (contact - face) * (3 * t - 2) ∧
            sigma t = Ψ (WithLp.toLp 2 (u, 0))) := by
  let cF0 : GKEK.Chart (2 * d - 1) := WithLp.toLp 2 (s, y)
  let cF1 : GKEK.Chart (2 * d - 1) := WithLp.toLp 2 (face, y)
  let cQ1 : GKEK.Chart (2 * d - 1) :=
    WithLp.toLp 2 (face, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))
  let cR1 : GKEK.Chart (2 * d - 1) :=
    WithLp.toLp 2 (contact, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))
  let vF : GKEK.Chart (2 * d - 1) :=
    WithLp.toLp 2 (face - s, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))
  let vQ : GKEK.Chart (2 * d - 1) := WithLp.toLp 2 ((0 : ℝ), -y)
  let vR : GKEK.Chart (2 * d - 1) :=
    WithLp.toLp 2 (contact - face, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))
  let wF : ℝ → ℝ := fun t => kineticCsAccess_clamp01 (3 * t)
  let wQ : ℝ → ℝ := fun t => kineticCsAccess_clamp01 (3 * t - 1)
  let wR : ℝ → ℝ := fun t => kineticCsAccess_clamp01 (3 * t - 2)
  let cF : ℝ → GKEK.Chart (2 * d - 1) := fun t => cF0 + wF t • vF
  let cQ : ℝ → GKEK.Chart (2 * d - 1) := fun t => cF1 + wQ t • vQ
  let cR : ℝ → GKEK.Chart (2 * d - 1) := fun t => cQ1 + wR t • vR
  let F : ℝ → GKEK.Phase d := fun t => z + P (cF t)
  let Q : ℝ → GKEK.Phase d := fun t => z + P (cQ t)
  let R : ℝ → GKEK.Phase d := fun t => Ψ (cR t)
  let Fend : GKEK.Phase d := z + P cF1
  let Rstart : GKEK.Phase d := Ψ cQ1
  let sigma : ℝ → GKEK.Phase d := fun t => F t + (Q t - Fend) + (R t - Rstart)
  have hvF : vF = cF1 - cF0 := by
    apply WithLp.ofLp_injective 2
    simp [vF, cF1, cF0]
  have hvQ : vQ = cQ1 - cF1 := by
    apply WithLp.ofLp_injective 2
    simp [vQ, cQ1, cF1]
  have hvR : vR = cR1 - cQ1 := by
    apply WithLp.ofLp_injective 2
    simp [vR, cR1, cQ1]
  have hnormF : ‖vF‖₊ ≤ 2 * M := by
    rw [hvF]
    calc
      ‖cF1 - cF0‖₊ ≤ ‖cF1‖₊ + ‖cF0‖₊ := nnNorm_sub_le _ _
      _ ≤ M + M := add_le_add (hCnorm cF1 hfaceY) (hCnorm cF0 hsY)
      _ = 2 * M := by ring
  have hnormQ : ‖vQ‖₊ ≤ 2 * M := by
    rw [hvQ]
    calc
      ‖cQ1 - cF1‖₊ ≤ ‖cQ1‖₊ + ‖cF1‖₊ := nnNorm_sub_le _ _
      _ ≤ M + M := add_le_add (hCnorm cQ1 hface0) (hCnorm cF1 hfaceY)
      _ = 2 * M := by ring
  have hnormR : ‖vR‖₊ ≤ 2 * M := by
    rw [hvR]
    calc
      ‖cR1 - cQ1‖₊ ≤ ‖cR1‖₊ + ‖cQ1‖₊ := nnNorm_sub_le _ _
      _ ≤ M + M := add_le_add (hCnorm cR1 hcontact0) (hCnorm cQ1 hface0)
      _ = 2 * M := by ring
  have hwF : LipschitzWith 3 wF := by
    have h := kineticCsAccess_scaledClamp_lipschitz (3 : ℝ) 0
    norm_num at h
    simpa [wF] using h
  have hwQ : LipschitzWith 3 wQ := by
    have h := kineticCsAccess_scaledClamp_lipschitz (3 : ℝ) (-1)
    norm_num at h
    simpa [wQ, sub_eq_add_neg] using h
  have hwR : LipschitzWith 3 wR := by
    have h := kineticCsAccess_scaledClamp_lipschitz (3 : ℝ) (-2)
    norm_num at h
    simpa [wR, sub_eq_add_neg] using h
  have hcFLip : LipschitzWith (3 * ‖vF‖₊) cF := by
    simpa [cF, Function.comp_def, mul_comm] using
      (kineticCsAccess_affineSmul_lipschitz cF0 vF).comp hwF
  have hcQLip : LipschitzWith (3 * ‖vQ‖₊) cQ := by
    simpa [cQ, Function.comp_def, mul_comm] using
      (kineticCsAccess_affineSmul_lipschitz cF1 vQ).comp hwQ
  have hcRLip : LipschitzWith (3 * ‖vR‖₊) cR := by
    simpa [cR, Function.comp_def, mul_comm] using
      (kineticCsAccess_affineSmul_lipschitz cQ1 vR).comp hwR
  have hPFLip : LipschitzWith (kP * (3 * ‖vF‖₊)) F := by
    change LipschitzWith (kP * (3 * ‖vF‖₊)) (fun t => z + P (cF t))
    exact hP.comp hcFLip
  have hPQLip : LipschitzWith (kP * (3 * ‖vQ‖₊)) Q := by
    change LipschitzWith (kP * (3 * ‖vQ‖₊)) (fun t => z + P (cQ t))
    exact hP.comp hcQLip
  have hcRmem : ∀ t, cR t ∈ C := by
    intro t
    have hw := kineticCsAccess_clamp01_mem (3 * t - 2)
    have hline : cR t = AffineMap.lineMap cQ1 cR1 (wR t) := by
      rw [AffineMap.lineMap_apply_module]
      change cQ1 + wR t • vR = (1 - wR t) • cQ1 + wR t • cR1
      have hv : vR = cR1 - cQ1 := by
        apply WithLp.ofLp_injective 2
        simp [vR, cR1, cQ1]
      rw [hv]
      module
    rw [hline]
    exact hCconvex.lineMap_mem hface0 hcontact0 hw
  have hRlip : LipschitzWith (kΨ * (3 * ‖vR‖₊)) R := by
    have hmaps : Set.MapsTo cR Set.univ C := by
      intro t ht
      exact hcRmem t
    have hRcomp := hΨ.comp hcRLip.lipschitzOnWith hmaps
    have hRcomp' : LipschitzOnWith (kΨ * (3 * ‖vR‖₊)) (Ψ ∘ cR) Set.univ := hRcomp
    have hRall : LipschitzWith (kΨ * (3 * ‖vR‖₊)) (Ψ ∘ cR) := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro t t'
      exact hRcomp'.dist_le_mul t (Set.mem_univ _) t' (Set.mem_univ _)
    simpa [R, Function.comp_def] using hRall
  have hσLip : LipschitzWith
      (kP * (3 * ‖vF‖₊) + kP * (3 * ‖vQ‖₊) + kΨ * (3 * ‖vR‖₊)) sigma := by
    have hQ' : LipschitzWith (kP * (3 * ‖vQ‖₊)) (fun t => Q t - Fend) := by
      simpa using hPQLip.sub (LipschitzWith.const Fend)
    have hR' : LipschitzWith (kΨ * (3 * ‖vR‖₊)) (fun t => R t - Rstart) := by
      simpa using hRlip.sub (LipschitzWith.const Rstart)
    simpa [sigma, add_assoc] using (hPFLip.add hQ').add hR'
  have hσLipBound : LipschitzWith (6 * M * (2 * kP + kΨ) + 1) sigma := by
    have hCoeff : kP * (3 * ‖vF‖₊) + kP * (3 * ‖vQ‖₊) +
        kΨ * (3 * ‖vR‖₊) ≤ 6 * M * (2 * kP + kΨ) := by
      calc
        _ ≤ kP * (3 * (2 * M)) + kP * (3 * (2 * M)) +
            kΨ * (3 * (2 * M)) := by gcongr
        _ = 6 * M * (2 * kP + kΨ) := by ring
    have hCoeffLe :
        ((kP * (3 * ‖vF‖₊) + kP * (3 * ‖vQ‖₊) + kΨ * (3 * ‖vR‖₊) : NNReal) : ℝ) ≤
          ((6 * M * (2 * kP + kΨ) + 1 : NNReal) : ℝ) := by
      exact_mod_cast le_add_of_le_of_nonneg hCoeff (by positivity)
    rw [lipschitzWith_iff_dist_le_mul]
    intro t t'
    calc
      dist (sigma t) (sigma t') ≤
          ((kP * (3 * ‖vF‖₊) + kP * (3 * ‖vQ‖₊) +
            kΨ * (3 * ‖vR‖₊) : NNReal) : ℝ) * dist t t' := hσLip.dist_le_mul t t'
      _ ≤ ((6 * M * (2 * kP + kΨ) + 1 : NNReal) : ℝ) * dist t t' := by
        exact mul_le_mul_of_nonneg_right hCoeffLe dist_nonneg
  have hclampF (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (1 / 3)) :
      wF t = 3 * t := by
    apply kineticCsAccess_clamp01_of_mem
    constructor
    · change 0 ≤ 3 * t
      nlinarith [ht.1]
    · change 3 * t ≤ 1
      nlinarith [ht.2]
  have hclampQ0 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (1 / 3)) :
      wQ t = 0 := by
    apply kineticCsAccess_clamp01_le_zero
    nlinarith [ht.2]
  have hclampR0 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (2 / 3)) :
      wR t = 0 := by
    apply kineticCsAccess_clamp01_le_zero
    nlinarith [ht.2]
  have hclampF1 (t : ℝ) (ht : t ∈ Set.Icc (1 / 3 : ℝ) 1) :
      wF t = 1 := by
    apply kineticCsAccess_clamp01_ge_one
    nlinarith [ht.1]
  have hclampQ (t : ℝ) (ht : t ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)) :
      wQ t = 3 * t - 1 := by
    apply kineticCsAccess_clamp01_of_mem
    constructor
    · change 0 ≤ 3 * t - 1
      nlinarith [ht.1]
    · change 3 * t - 1 ≤ 1
      nlinarith [ht.2]
  have hclampR (t : ℝ) (ht : t ∈ Set.Icc (2 / 3 : ℝ) 1) :
      wR t = 3 * t - 2 := by
    apply kineticCsAccess_clamp01_of_mem
    constructor
    · change 0 ≤ 3 * t - 2
      nlinarith [ht.1]
    · change 3 * t - 2 ≤ 1
      nlinarith [ht.2]
  have hclampQ1 (t : ℝ) (ht : t ∈ Set.Icc (2 / 3 : ℝ) 1) :
      wQ t = 1 := by
    apply kineticCsAccess_clamp01_ge_one
    nlinarith [ht.1]
  have hchartF (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (1 / 3)) :
      cF t = WithLp.toLp 2 (s + (face - s) * (3 * t), y) := by
    dsimp [cF, cF0, vF]
    rw [hclampF t ht]
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · simp
      ring
    · simp
  have hchartQ (t : ℝ) (ht : t ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)) :
      cQ t = WithLp.toLp 2 (face, (1 - (3 * t - 1)) • y) := by
    dsimp [cQ, cF1, vQ]
    rw [hclampQ t ht]
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · simp
    · simp [smul_eq_mul]
      module
  have hchartR (t : ℝ) (ht : t ∈ Set.Icc (2 / 3 : ℝ) 1) :
      cR t = WithLp.toLp 2 (face + (contact - face) * (3 * t - 2), 0) := by
    dsimp [cR, cQ1, vR]
    rw [hclampR t ht]
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · simp
      ring
    · simp
  have hstart : sigma 0 = z + P (WithLp.toLp 2 (s, y)) := by
    have hF0 : wF 0 = 0 := by norm_num [wF, kineticCsAccess_clamp01]
    have hQ0 : wQ 0 = 0 := by norm_num [wQ, kineticCsAccess_clamp01]
    have hR0 : wR 0 = 0 := by norm_num [wR, kineticCsAccess_clamp01]
    simp [sigma, F, Q, R, cF, cQ, cR, cF0, cF1, cQ1, vF, vQ, vR,
      Fend, Rstart, hF0, hQ0, hR0]
  have hend : sigma 1 = Ψ (WithLp.toLp 2 (contact, 0)) := by
    have hF1 : wF 1 = 1 := by norm_num [wF, kineticCsAccess_clamp01]
    have hQ1 : wQ 1 = 1 := by norm_num [wQ, kineticCsAccess_clamp01]
    have hR1 : wR 1 = 1 := by norm_num [wR, kineticCsAccess_clamp01]
    have hcF1 : cF 1 = cF1 := by
      apply WithLp.ofLp_injective 2
      apply Prod.ext <;> simp [cF, cF0, cF1, vF, hF1]
    have hcQ1 : cQ 1 = cQ1 := by
      apply WithLp.ofLp_injective 2
      apply Prod.ext <;> simp [cQ, cF1, cQ1, vQ, hQ1]
    have hcR1 : cR 1 = cR1 := by
      apply WithLp.ofLp_injective 2
      apply Prod.ext <;> simp [cR, cQ1, cR1, vR, hR1]
    simp [sigma, F, Q, R, Fend, Rstart, hcF1, hcQ1, hcR1, cQ1, cR1,
      hFaceCanonical]
  have hpre : ∀ t, t ≤ 0 → sigma t = z + P (WithLp.toLp 2 (s, y)) := by
    intro t ht
    have hwF : wF t = 0 := kineticCsAccess_clamp01_le_zero (by linarith)
    have hwQ : wQ t = 0 := kineticCsAccess_clamp01_le_zero (by linarith)
    have hwR : wR t = 0 := kineticCsAccess_clamp01_le_zero (by linarith)
    have hcFt : cF t = cF0 := by simp [cF, hwF]
    have hcQt : cQ t = cF1 := by simp [cQ, hwQ]
    have hcRt : cR t = cQ1 := by simp [cR, hwR]
    have hQt : Q t = Fend := by simp [Q, Fend, hcQt, cF1]
    have hRt : R t = Rstart := by simp [R, Rstart, hcRt, cQ1]
    have hσ : sigma t = F t := by simp [sigma, hQt, hRt]
    calc
      sigma t = F t := hσ
      _ = z + P cF0 := by simp [F, hcFt]
      _ = z + P (WithLp.toLp 2 (s, y)) := rfl
  have hfirst (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (1 / 3)) :
      sigma t = z + P (WithLp.toLp 2 (s + (face - s) * (3 * t), y)) := by
    have hcQ : cQ t = cF1 := by
      dsimp [cQ, cF1, vQ]
      rw [hclampQ0 t ht]
      simp
    have hcR : cR t = cQ1 := by
      have ht' : t ∈ Set.Icc (0 : ℝ) (2 / 3) := ⟨ht.1, by linarith [ht.2]⟩
      dsimp [cR, cQ1, vR]
      rw [hclampR0 t ht']
      simp
    have hQt : Q t = Fend := by simp [Q, Fend, hcQ]
    have hRt : R t = Rstart := by simp [R, Rstart, hcR]
    have hσ : sigma t = F t := by simp [sigma, hQt, hRt]
    rw [hσ]
    simp [F, hchartF t ht]
  have hsecond (t : ℝ) (ht : t ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)) :
      sigma t = z + P (WithLp.toLp 2 (face, (1 - (3 * t - 1)) • y)) := by
    have htF : t ∈ Set.Icc (1 / 3 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
    have htR : t ∈ Set.Icc (0 : ℝ) (2 / 3) := ⟨by linarith [ht.1], ht.2⟩
    have hcF : cF t = cF1 := by
      dsimp [cF, cF0, cF1, vF]
      rw [hclampF1 t htF]
      apply WithLp.ofLp_injective 2
      apply Prod.ext <;> simp
    have hcR : cR t = cQ1 := by
      dsimp [cR, cQ1, vR]
      rw [hclampR0 t htR]
      simp
    have hFt : F t = Fend := by simp [F, Fend, hcF]
    have hRt : R t = Rstart := by simp [R, Rstart, hcR]
    have hσ : sigma t = Q t := by simp [sigma, hFt, hRt]
    rw [hσ]
    simp [Q, hchartQ t ht]
  have hthird (t : ℝ) (ht : t ∈ Set.Icc (2 / 3 : ℝ) 1) :
      ∃ u ∈ Set.uIcc contact face,
        u = face + (contact - face) * (3 * t - 2) ∧
          sigma t = Ψ (WithLp.toLp 2 (u, 0)) := by
    have htF : t ∈ Set.Icc (1 / 3 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have hcF : cF t = cF1 := by
      dsimp [cF, cF0, cF1, vF]
      rw [hclampF1 t htF]
      apply WithLp.ofLp_injective 2
      apply Prod.ext <;> simp
    have hcQ : cQ t = cQ1 := by
      dsimp [cQ, cF1, cQ1, vQ]
      rw [hclampQ1 t ht]
      apply WithLp.ofLp_injective 2
      apply Prod.ext <;> simp
    have hFt : F t = Fend := by simp [F, Fend, hcF]
    have hQt : Q t = Rstart := by
      simpa [Q, Rstart, cQ1, hcQ] using hFaceCanonical.symm
    let u : ℝ := face + (contact - face) * (3 * t - 2)
    have huIcc : u ∈ Set.uIcc contact face := by
      rcases hcontactFace with hcf | hfc
      · rw [Set.uIcc_of_le hcf]
        have hw0 : 0 ≤ 3 * t - 2 := by linarith [ht.1]
        have hw1 : 3 * t - 2 ≤ 1 := by linarith [ht.2]
        have hdelta : contact - face ≤ 0 := sub_nonpos.mpr hcf
        have hlo : contact - face ≤ (contact - face) * (3 * t - 2) := by
          calc
            contact - face = (contact - face) * 1 := by ring
            _ ≤ (contact - face) * (3 * t - 2) := mul_le_mul_of_nonpos_left hw1 hdelta
        have hhi : (contact - face) * (3 * t - 2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hdelta hw0
        constructor <;> dsimp [u] <;> nlinarith
      · rw [Set.uIcc_of_ge hfc]
        have hw0 : 0 ≤ 3 * t - 2 := by linarith [ht.1]
        have hw1 : 3 * t - 2 ≤ 1 := by linarith [ht.2]
        have hdelta : 0 ≤ contact - face := sub_nonneg.mpr hfc
        have hlo : 0 ≤ (contact - face) * (3 * t - 2) := mul_nonneg hdelta hw0
        have hhi : (contact - face) * (3 * t - 2) ≤ contact - face := by
          calc
            (contact - face) * (3 * t - 2) ≤ (contact - face) * 1 :=
              mul_le_mul_of_nonneg_left hw1 hdelta
            _ = contact - face := by ring
        constructor <;> dsimp [u] <;> nlinarith
    have hσ : sigma t = R t := by
      change F t + (Q t - Fend) + (R t - Rstart) = R t
      rw [hFt, hQt]
      abel
    have hfinal : sigma t = Ψ (WithLp.toLp 2 (u, 0)) := by
      rw [hσ]
      simp [R, hchartR t ht, u]
    exact ⟨u, And.intro huIcc (And.intro rfl hfinal)⟩
  exact ⟨sigma, hstart, hend, hpre, hσLipBound, hfirst, hsecond, hthird⟩


-- This packages the three stage checks; its nested target needs the same raised budget.
set_option maxHeartbeats 400000 in
-- Bundling the stage estimates with the nested curve conclusion exceeds the default heartbeat budget.
private theorem kineticCsAccess_pathProperties {d : ℕ}
    (U : GKEK.Pos d → ℝ) (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Ψ : GKEK.Chart (2 * d - 1) → GKEK.Phase d)
    (C : Set (GKEK.Chart (2 * d - 1)))
    (kP kΨ M : NNReal) (A B : Set (GKEK.Phase d))
    (s face contact : ℝ) (y : EuclideanSpace ℝ (Fin (2 * d - 1)))
    (Hstar δ : ℝ)
    (hCnorm : ∀ c ∈ C, ‖c‖₊ ≤ M)
    (hP : LipschitzWith kP (fun c => z + P c))
    (hΨ : LipschitzOnWith kΨ Ψ C) (hCconvex : Convex ℝ C)
    (hFaceCanonical : Ψ (WithLp.toLp 2 (face, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) =
      z + P (WithLp.toLp 2 (face, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))))
    (hsY : WithLp.toLp 2 (s, y) ∈ C)
    (hfaceY : WithLp.toLp 2 (face, y) ∈ C)
    (hface0 : WithLp.toLp 2 (face, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))) ∈ C)
    (hcontact0 : WithLp.toLp 2 (contact,
      (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))) ∈ C)
    (hContactFace : contact ≤ face ∨ face ≤ contact)
    (hContactNeFace : contact ≠ face)
    (hFiberC : ∀ v ∈ Set.Icc (0 : ℝ) 1,
      WithLp.toLp 2 (s + (face - s) * v, y) ∈ C)
    (hFaceC : ∀ v ∈ Set.Icc (0 : ℝ) 1,
      WithLp.toLp 2 (face, v • y) ∈ C)
    (hAccessC : ∀ u ∈ Set.uIcc contact face,
      WithLp.toLp 2 (u, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))) ∈ C)
    (hFiberCanonical : ∀ v ∈ Set.Icc (0 : ℝ) 1,
      Ψ (WithLp.toLp 2 (s + (face - s) * v, y)) =
        z + P (WithLp.toLp 2 (s + (face - s) * v, y)))
    (hFaceCanonicalAll : ∀ v ∈ Set.Icc (0 : ℝ) 1,
      Ψ (WithLp.toLp 2 (face, v • y)) = z + P (WithLp.toLp 2 (face, v • y)))
    (hFiberEnergy : ∀ v ∈ Set.Icc (0 : ℝ) 1,
      GKEK.ham U (z + P (WithLp.toLp 2 (s + (face - s) * v, y))) ≤ Hstar - δ / 2)
    (hFaceEnergy : ∀ v ∈ Set.Icc (0 : ℝ) 1,
      GKEK.ham U (z + P (WithLp.toLp 2 (face, v • y))) ≤ Hstar - δ / 2)
    (hAccessEnergy : ∀ u ∈ Set.uIcc contact face,
      GKEK.ham U (Ψ (WithLp.toLp 2 (u, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))))) ≤
        Hstar - δ / 2)
    (hFiberAvoid : ∀ v ∈ Set.Icc (0 : ℝ) 1,
      z + P (WithLp.toLp 2 (s + (face - s) * v, y)) ∉ A ∪ B)
    (hFaceAvoid : ∀ v ∈ Set.Icc (0 : ℝ) 1,
      z + P (WithLp.toLp 2 (face, v • y)) ∉ A ∪ B)
    (hAccessAvoid : ∀ u ∈ Set.uIcc contact face, u ≠ contact →
      Ψ (WithLp.toLp 2 (u, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) ∉ A ∪ B) :
    ∃ sigma : ℝ → GKEK.Phase d,
      AbsolutelyContinuousOnInterval sigma 0 1 ∧
      sigma 0 = z + P (WithLp.toLp 2 (s, y)) ∧
      sigma 1 = Ψ (WithLp.toLp 2 (contact, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, GKEK.ham U (sigma t) ≤ Hstar - δ / 2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, sigma t ∈ Ψ '' C) ∧
      (∀ t, t < 1 → sigma t ∉ A ∪ B) ∧
      (∫ t in Set.Icc (0 : ℝ) 1, ‖deriv sigma t‖) ≤
        (6 * M * (2 * kP + kΨ) + 1 : NNReal) ∧
      ∃ τfiber τface : ℝ, 0 < τfiber ∧ τfiber < τface ∧ τface < 1 ∧
        (∀ t ∈ Set.Icc (0 : ℝ) τfiber,
          sigma t = z + P (WithLp.toLp 2 (s + (face - s) * t / τfiber, y))) ∧
        (∀ t ∈ Set.Icc τfiber τface,
          sigma t = z + P (WithLp.toLp 2 (face,
            (1 - (t - τfiber) / (τface - τfiber)) • y))) ∧
        (∀ t ∈ Set.Icc τface 1, ∃ u ∈ Set.uIcc contact face,
          sigma t = Ψ (WithLp.toLp 2 (u, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) ) := by
  obtain ⟨sigma, hstart, hend, hpre, hLip, hfirst, hsecond, hthird⟩ :=
    kineticCsAccess_pathCurve z P Ψ C kP kΨ M hCnorm hP hΨ hCconvex
      s face contact y hFaceCanonical hsY hfaceY hface0 hcontact0 hContactFace
  obtain ⟨hAC, hLength⟩ :=
    kineticCsAccess_lip_deriv_integral sigma (6 * M * (2 * kP + kΨ) + 1) hLip
  have hEnergy : ∀ t ∈ Set.Icc (0 : ℝ) 1, GKEK.ham U (sigma t) ≤ Hstar - δ / 2 := by
    intro t ht
    by_cases hleft : t ≤ 1 / 3
    · have hv : 3 * t ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> nlinarith [ht.1, hleft]
      rw [hfirst t ⟨ht.1, hleft⟩]
      exact hFiberEnergy (3 * t) hv
    · by_cases hmid : t ≤ 2 / 3
      · have hv : 1 - (3 * t - 1) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> nlinarith [hleft, hmid]
        rw [hsecond t ⟨le_of_not_ge hleft, hmid⟩]
        exact hFaceEnergy (1 - (3 * t - 1)) hv
      · obtain ⟨u, hu, _, hσ⟩ := hthird t ⟨le_of_not_ge hmid, ht.2⟩
        rw [hσ]
        exact hAccessEnergy u hu
  have hRange : ∀ t ∈ Set.Icc (0 : ℝ) 1, sigma t ∈ Ψ '' C := by
    intro t ht
    by_cases hleft : t ≤ 1 / 3
    · have hv : 3 * t ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> nlinarith [ht.1, hleft]
      rw [hfirst t ⟨ht.1, hleft⟩]
      exact ⟨WithLp.toLp 2 (s + (face - s) * (3 * t), y), hFiberC _ hv,
        hFiberCanonical _ hv⟩
    · by_cases hmid : t ≤ 2 / 3
      · have hv : 1 - (3 * t - 1) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> nlinarith [hleft, hmid]
        rw [hsecond t ⟨le_of_not_ge hleft, hmid⟩]
        exact ⟨WithLp.toLp 2 (face, (1 - (3 * t - 1)) • y), hFaceC _ hv,
          hFaceCanonicalAll _ hv⟩
      · obtain ⟨u, hu, _, hσ⟩ := hthird t ⟨le_of_not_ge hmid, ht.2⟩
        rw [hσ]
        exact ⟨WithLp.toLp 2 (u, 0), hAccessC _ hu, rfl⟩
  have hAvoid : ∀ t, t < 1 → sigma t ∉ A ∪ B := by
    intro t ht
    by_cases hpre' : t ≤ 0
    · rw [hpre t hpre']
      simpa only [mul_zero, add_zero] using hFiberAvoid 0 ⟨le_rfl, by norm_num⟩
    · have htpos : 0 < t := lt_of_not_ge hpre'
      by_cases hleft : t ≤ 1 / 3
      · have hv : 3 * t ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> nlinarith [htpos, hleft]
        rw [hfirst t ⟨htpos.le, hleft⟩]
        exact hFiberAvoid _ hv
      · by_cases hmid : t ≤ 2 / 3
        · have hv : 1 - (3 * t - 1) ∈ Set.Icc (0 : ℝ) 1 := by
            constructor <;> nlinarith [hleft, hmid]
          rw [hsecond t ⟨le_of_not_ge hleft, hmid⟩]
          exact hFaceAvoid _ hv
        · have htlo : 2 / 3 ≤ t := le_of_not_ge hmid
          obtain ⟨u, hu, huEq, hσ⟩ := hthird t ⟨htlo, by linarith⟩
          have hune : u ≠ contact := by
            intro heq
            have hmul : (contact - face) * (3 * t - 3) = 0 := by
              calc
                (contact - face) * (3 * t - 3) =
                    (face + (contact - face) * (3 * t - 2)) - contact := by ring
                _ = u - contact := by rw [← huEq]
                _ = 0 := by rw [heq]; ring
            rcases mul_eq_zero.mp hmul with hcf | htEq
            · exact hContactNeFace (sub_eq_zero.mp hcf)
            · nlinarith [ht]
          rw [hσ]
          exact hAccessAvoid u hu hune
  have htauFiber : 0 < (1 / 3 : ℝ) := by norm_num
  have htauFace : (1 / 3 : ℝ) < 2 / 3 := by norm_num
  have htauEnd : (2 / 3 : ℝ) < 1 := by norm_num
  refine ⟨sigma, hAC, hstart, hend, hEnergy, hRange, hAvoid, hLength, ?_⟩
  refine ⟨1 / 3, 2 / 3, htauFiber, htauFace, htauEnd, ?_, ?_, ?_⟩
  · intro t ht
    rw [hfirst t ht]
    have hcoord : s + (face - s) * (3 * t) =
        s + (face - s) * t / (1 / 3 : ℝ) := by norm_num; ring
    have hpair : (s + (face - s) * (3 * t), y) =
        (s + (face - s) * t / (1 / 3 : ℝ), y) := Prod.ext hcoord rfl
    exact congrArg (fun c : GKEK.Chart (2 * d - 1) => z + P c)
      (congrArg (WithLp.toLp 2) hpair)
  · intro t ht
    rw [hsecond t ht]
    have hcoef : 1 - (3 * t - 1) =
        1 - ((t - (1 / 3 : ℝ)) / (2 / 3 - 1 / 3)) := by norm_num; ring
    have hpair : (face, (1 - (3 * t - 1)) • y) =
        (face, (1 - ((t - (1 / 3 : ℝ)) / (2 / 3 - 1 / 3))) • y) := by
      exact Prod.ext rfl (congrArg (fun a : ℝ => a • y) hcoef)
    exact congrArg (fun c : GKEK.Chart (2 * d - 1) => z + P c)
      (congrArg (WithLp.toLp 2) hpair)
  · intro t ht
    obtain ⟨u, hu, _, hσ⟩ := hthird t ht
    exact ⟨u, hu, hσ⟩


-- The source-pinned target is a deeply nested product of all geometric and curve conclusions.
set_option maxHeartbeats 400000 in
-- The source target is a deeply nested existential/conjunction and needs a raised heartbeat budget.
/-- The low connecting curves step in the proof of Lemma (cp:lem:kinetic-cs-access): connect both
Cauchy--Schwarz layers to their fixed first-contact points by uniformly controlled low-energy paths.
-/
theorem kineticCsLowConnectingCurves {d : ℕ} (U : GKEK.Pos d → ℝ) (γ : ℝ) (_hγ : 0 < γ) (qa
    qb : GKEK.Pos d) (_hStanding : GKEK.Standing U qa qb) (lam : ℝ) (A B : Set (GKEK.Phase
    d)) (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B) (_hAB : Disjoint
    A B) (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1) (z n : GKEK.Phase d) (E :
    EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d) (P : GKEK.Chart (2 * d - 1)
    ≃L[ℝ] GKEK.Phase d) (a Hstar rstar r₀ : ℝ) (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 *
    d - 1)))) (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (omegaMod : ℝ → ℝ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource hd U γ qa qb z n E P Hstar
    a rstar r₀ IY g G omegaMod) (hTerminalPlacement : Disjoint (A ∪ B) (closure ((fun c => z
    + P c) '' ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2)))) ∧ ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hstar -
    rstar) (rtilde : ℝ) (hScale : 0 < rtilde ∧ 100 * rtilde < rstar) (I : Set ℝ) (Y : Set
    (EuclideanSpace ℝ (Fin (2 * d - 1)))) (N : Set (GKEK.Phase d)) (phi₀ : ℝ → ℝ) (scMinus
    scPlus : ℝ) (hAccess : GKEK.Internal.Diffusive.AccessGeometry U z P g G rtilde Hstar I Y
    N A B phi₀ scMinus scPlus) : ∃ b δ₁ L : ℝ, 0 < b ∧ 0 < δ₁ ∧ 0 < L ∧ ∃ K : Set
    (GKEK.Phase d), IsCompact K ∧ ∃ tMinus sMinus sPlus tPlus : ℝ, tMinus < sMinus ∧ sMinus
    < sPlus ∧ sPlus < tPlus ∧ I = Set.Ioo sMinus sPlus ∧ g sMinus = 4 * rtilde ∧ g sPlus = 4
    * rtilde ∧ ∃ Ψ : GKEK.Chart (2 * d - 1) → GKEK.Phase d, ∃ Ψinv : GKEK.Phase d →
    GKEK.Chart (2 * d - 1), ∃ O : Set (GKEK.Chart (2 * d - 1)), ∃ V : Set (GKEK.Phase d),
    IsOpen O ∧ IsOpen V ∧ MapsTo Ψ O V ∧ MapsTo Ψinv V O ∧ (∀ c ∈ O, Ψinv (Ψ c) = c) ∧ (∀ x
    ∈ V, Ψ (Ψinv x) = x) ∧ ContDiffOn ℝ 1 Ψ O ∧ ContDiffOn ℝ 1 Ψinv V ∧ (WithLp.toLp 2 ''
    (Set.Icc tMinus tPlus ×ˢ closure Y))⊆O ∧ (∀ c ∈ WithLp.toLp 2 '' (closure I ×ˢ closure
    Y), Ψ c = z + P c) ∧ Ψ '' (WithLp.toLp 2 '' ({tMinus} ×ˢ closure Y))⊆interior A ∧ Ψ ''
    (WithLp.toLp 2 '' ({tPlus} ×ˢ closure Y))⊆interior B ∧ (∀ u ∈ Set.Icc sMinus sPlus, Ψ
    (WithLp.toLp 2 (u,0)) = z + P (WithLp.toLp 2 (u,0)) ∧ Ψ (WithLp.toLp 2 (u,0)) ∈ closure
    N) ∧ (∀ u ∈ Set.Icc tMinus sMinus, GKEK.ham U (Ψ (WithLp.toLp 2 (u,0))) ≤ Hstar -
    rtilde) ∧ (∀ u ∈ Set.Icc sPlus tPlus, GKEK.ham U (Ψ (WithLp.toLp 2 (u,0))) ≤ Hstar -
    rtilde) ∧ ∃ uMinus uPlus : ℝ, uMinus ∈ Set.Icc tMinus sMinus ∧ uPlus ∈ Set.Icc sPlus
    tPlus ∧ Ψ (WithLp.toLp 2 (uMinus,0)) ∈ A ∧ Ψ (WithLp.toLp 2 (uPlus,0)) ∈ B ∧ (∀ u ∈
    Set.Ioc uMinus sMinus, Ψ (WithLp.toLp 2 (u,0)) ∉ A ∪ B) ∧ (∀ u ∈ Set.Ico sPlus uPlus, Ψ
    (WithLp.toLp 2 (u,0)) ∉ A ∪ B) ∧ (∀ δ, 0 < δ → δ ≤ δ₁ → (∀ x ∈
    GKEK.Internal.Diffusive.kineticCsLayerMinus z P g G δ, ∃ s : ℝ, ∃ y : EuclideanSpace ℝ
    (Fin (2 * d - 1)), ∃ sigma : ℝ → GKEK.Phase d, x = z + P (WithLp.toLp 2 (s,y)) ∧ s < 0 ∧
    δ < g s ∧ g s < 2 * δ ∧ G y < (1/32:ℝ) * δ ∧ AbsolutelyContinuousOnInterval sigma 0 1 ∧
    sigma 0 = x ∧ sigma 1 = Ψ (WithLp.toLp 2 (uMinus,0)) ∧ (∀ t ∈ Set.Icc (0:ℝ) 1, GKEK.ham
    U (sigma t) ≤ Hstar - b * δ) ∧ (∀ t ∈ Set.Icc (0:ℝ) 1, sigma t ∈ K) ∧ (∀ t, t < 1 →
    sigma t ∉ A ∪ B) ∧ ∫ t in Set.Icc (0:ℝ) 1, ‖deriv sigma t‖ ≤ L ∧ ∃ τfiber τface : ℝ, 0 <
    τfiber ∧ τfiber < τface ∧ τface < 1 ∧ (∀ t ∈ Set.Icc (0:ℝ) τfiber, sigma t = z + P
    (WithLp.toLp 2 (s + (sMinus - s) * t/τfiber,y))) ∧ (∀ t ∈ Set.Icc τfiber τface, sigma t
    = z + P (WithLp.toLp 2 (sMinus,(1 - (t - τfiber)/(τface - τfiber)) • y))) ∧ (∀ t ∈
    Set.Icc τface 1, ∃ u ∈ Set.Icc uMinus sMinus, sigma t = Ψ (WithLp.toLp 2 (u,0)))) ∧ (∀ x
    ∈ GKEK.Internal.Diffusive.kineticCsLayerPlus z P g G δ, ∃ s : ℝ, ∃ y : EuclideanSpace ℝ
    (Fin (2 * d - 1)), ∃ sigma : ℝ → GKEK.Phase d, x = z + P (WithLp.toLp 2 (s,y)) ∧ 0 < s ∧
    δ < g s ∧ g s < 2 * δ ∧ G y < (1/32:ℝ) * δ ∧ AbsolutelyContinuousOnInterval sigma 0 1 ∧
    sigma 0 = x ∧ sigma 1 = Ψ (WithLp.toLp 2 (uPlus,0)) ∧ (∀ t ∈ Set.Icc (0:ℝ) 1, GKEK.ham U
    (sigma t) ≤ Hstar - b * δ) ∧ (∀ t ∈ Set.Icc (0:ℝ) 1, sigma t ∈ K) ∧ (∀ t, t < 1 → sigma
    t ∉ A ∪ B) ∧ ∫ t in Set.Icc (0:ℝ) 1, ‖deriv sigma t‖ ≤ L ∧ ∃ τfiber τface : ℝ, 0 <
    τfiber ∧ τfiber < τface ∧ τface < 1 ∧ (∀ t ∈ Set.Icc (0:ℝ) τfiber, sigma t = z + P
    (WithLp.toLp 2 (s + (sPlus - s) * t/τfiber,y))) ∧ (∀ t ∈ Set.Icc τfiber τface, sigma t =
    z + P (WithLp.toLp 2 (sPlus,(1 - (t - τfiber)/(τface - τfiber)) • y))) ∧ (∀ t ∈ Set.Icc
    τface 1, ∃ u ∈ Set.Icc sPlus uPlus, sigma t = Ψ (WithLp.toLp 2 (u,0))))) := by
  classical
  rcases hGeometry.profiles1 with ⟨hr₀, hgconv, hGconv, hgnonneg⟩
  rcases hGeometry.profiles2 with ⟨hGnonneg, hgzero, hGzero, hSbounded⟩
  rcases hGeometry.profiles3 with ⟨hYbounded, hHamz, hmodMonotone, hmodNonneg⟩
  rcases hGeometry.profiles4 with ⟨hmodzero, hmodLimit, hApprox, hrstar⟩
  rcases hGeometry.profiles5 with ⟨h4rstar, hmodulus, hIY, hGlobal⟩
  have hCore := kineticCsAccess_fixedContacts U lam qa qb A B hA hB z P g G
    rtilde Hstar I Y N phi₀ scMinus scPlus hgconv hGzero hAccess
  rcases hCore with ⟨tMinus, sMinus, sPlus, tPlus, Ψ, Ψinv, O, V,
    htm, hms, hst, hIeq, hYeq, hNoTerm, hgsMinus, hgsPlus, hO, hV, hMap,
    hMapInv, hInv, hInvInv, hΨ, hΨinv, hTube, hCanonical, hFaceA, hFaceB,
    hCentral, hEnergyMinus, hEnergyPlus,
    ⟨uMinus, uPlus, huMinus, huPlus, hAtMinus, hAtPlus, hAvoidMinus, hAvoidPlus⟩⟩
  have hrtilde0 : 0 < rtilde := hScale.1
  have hrtildeR₀ : rtilde < r₀ := by
    have hrtildeStar : rtilde < rstar := by nlinarith [hScale.2]
    nlinarith [hrtildeStar, h4rstar]
  have hYconvex : Convex ℝ Y := by
    rw [hYeq]
    simpa using hGconv.convex_lt rtilde
  have hYclosureConvex : Convex ℝ (closure Y) := hYconvex.closure
  have hYbelowR₀ : Y ⊆ {y | G y < r₀} := by
    rw [hYeq]
    intro y hy
    exact hy.trans hrtildeR₀
  have hYbounded' : Bornology.IsBounded Y := hYbounded.subset hYbelowR₀
  have hYclosureBounded : Bornology.IsBounded (closure Y) := hYbounded'.closure
  have hYclosureCompact : IsCompact (closure Y) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hYclosureBounded⟩
  let D : Set (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) :=
    Set.Icc tMinus tPlus ×ˢ closure Y
  have hDcompact : IsCompact D := isCompact_Icc.prod hYclosureCompact
  have hDconvex : Convex ℝ D := Convex.prod (convex_Icc tMinus tPlus) hYclosureConvex
  let toChart : (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) →
      GKEK.Chart (2 * d - 1) := WithLp.toLp 2
  let C : Set (GKEK.Chart (2 * d - 1)) := toChart '' D
  have hToChartCont : Continuous toChart := by fun_prop
  have hCcompact : IsCompact C := hDcompact.image hToChartCont
  have hCconvex : Convex ℝ C := by
    dsimp [C, toChart]
    exact hDconvex.linear_image
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
        (EuclideanSpace ℝ (Fin (2 * d - 1)))).symm.toLinearEquiv.toLinearMap)
  have hCO : C ⊆ O := by
    intro c hc
    rcases hc with ⟨p, hp, rfl⟩
    exact hTube ⟨p, hp, rfl⟩
  obtain ⟨kΨ, hΨLip⟩ :=
    (hΨ.mono hCO).exists_lipschitzOnWith (by norm_num) hCconvex hCcompact
  let K : Set (GKEK.Phase d) := Ψ '' C
  have hK : IsCompact K := by
    dsimp [K]
    exact hCcompact.image_of_continuousOn (hΨ.continuousOn.mono hCO)
  obtain ⟨Rlong, hRlongPos, hRlong⟩ := hSbounded.subset_ball_lt 0 (0 : ℝ)
  obtain ⟨Rtrans, hRtransPos, hRtrans⟩ := hYbounded.subset_ball_lt 0
    (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))
  obtain ⟨Mreal, hMreal, hCball⟩ :=
    hCcompact.isBounded.subset_ball_lt 0 (0 : GKEK.Chart (2 * d - 1))
  let M : NNReal := ⟨Mreal, hMreal.le⟩
  have hCnorm : ∀ c ∈ C, ‖c‖₊ ≤ M := by
    intro c hc
    have hcball : c ∈ Metric.ball (0 : GKEK.Chart (2 * d - 1)) Mreal := hCball hc
    have hcnorm : ‖c‖ < Mreal := by simpa [dist_eq_norm] using hcball
    apply NNReal.coe_le_coe.mp
    change ‖c‖ ≤ Mreal
    exact hcnorm.le
  let kP : NNReal := ‖P.toContinuousLinearMap‖₊
  have hPlinear : LipschitzWith kP (P : GKEK.Chart (2 * d - 1) → GKEK.Phase d) := by
    simpa [kP] using ContinuousLinearMap.lipschitzWith P.toContinuousLinearMap
  have hP : LipschitzWith kP (fun c : GKEK.Chart (2 * d - 1) => z + P c) := by
    apply LipschitzWith.of_dist_le_mul
    intro c₁ c₂
    simpa only [dist_add_left] using hPlinear.dist_le_mul c₁ c₂
  let Lnn : NNReal := 6 * M * (2 * kP + kΨ) + 1
  let L : ℝ := Lnn
  have hLpos : 0 < L := by dsimp [L, Lnn]; positivity
  have hIprofile := kineticCsAccess_profileInterval hAccess
  have h0I : (0 : ℝ) ∈ I := by
    rw [hIprofile]
    change g 0 < 4 * rtilde
    rw [hgzero]
    linarith
  have h0I' : sMinus < 0 ∧ 0 < sPlus := by simpa [hIeq] using h0I
  have h4rtStar : 4 * rtilde < rstar := by nlinarith [hScale.2]
  have hrtStar : rtilde < rstar := by nlinarith [hScale.2]
  have h4rt4rstar : 4 * rtilde < 4 * rstar := by nlinarith [hrtStar]
  have hIYlong : IY.1 = {u : ℝ | g u < 4 * rstar} := congrArg Prod.fst hIY
  have hIYtrans : IY.2 = {v | G v < rstar} := congrArg Prod.snd hIY
  have hCanonicalPoint {u : ℝ} {v : EuclideanSpace ℝ (Fin (2 * d - 1))}
      (hu : u ∈ closure I) (hv : v ∈ closure Y) :
      Ψ (WithLp.toLp 2 (u, v)) = z + P (WithLp.toLp 2 (u, v)) := by
    apply hCanonical
    exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩
  have hCpoint {u : ℝ} {v : EuclideanSpace ℝ (Fin (2 * d - 1))}
      (hu : u ∈ Set.Icc tMinus tPlus) (hv : v ∈ closure Y) :
      WithLp.toLp 2 (u, v) ∈ C := by
    change WithLp.toLp 2 (u, v) ∈ toChart '' D
    exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩
  have hTerminalAvoidCanonical {u : ℝ} {v : EuclideanSpace ℝ (Fin (2 * d - 1))}
      (hu : g u ≤ 4 * rtilde) (hv : G v < rstar) :
      z + P (WithLp.toLp 2 (u, v)) ∉ A ∪ B := by
    intro hterm
    apply (Set.disjoint_left.mp hTerminalPlacement.1) hterm
    apply subset_closure
    refine ⟨WithLp.toLp 2 (u, v), ?_, rfl⟩
    refine ⟨(u, v), ?_, rfl⟩
    constructor
    · rw [hIYlong]
      exact lt_of_le_of_lt hu h4rt4rstar
    · rw [hIYtrans]
      exact hv
  have hMinusFaceNotTerm :
      Ψ (WithLp.toLp 2 (sMinus, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) ∉ A ∪ B := by
    intro hterm
    have hcentral := hCentral sMinus ⟨le_rfl, hms.le⟩
    have hmem : Ψ (WithLp.toLp 2 (sMinus, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) ∈
        (A ∪ B) ∩ closure N := ⟨hterm, hcentral.2⟩
    rw [hNoTerm] at hmem
    exact hmem
  have hPlusFaceNotTerm :
      Ψ (WithLp.toLp 2 (sPlus, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) ∉ A ∪ B := by
    intro hterm
    have hcentral := hCentral sPlus ⟨hms.le, le_rfl⟩
    have hmem : Ψ (WithLp.toLp 2 (sPlus, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) ∈
        (A ∪ B) ∩ closure N := ⟨hterm, hcentral.2⟩
    rw [hNoTerm] at hmem
    exact hmem
  have hIleft : sMinus ∈ closure I := by
    rw [hIeq, closure_Ioo hms.ne]
    exact left_mem_Icc.mpr hms.le
  have hIright : sPlus ∈ closure I := by
    rw [hIeq, closure_Ioo hms.ne]
    exact right_mem_Icc.mpr hms.le
  have hYzero : (0 : EuclideanSpace ℝ (Fin (2 * d - 1))) ∈ Y := by
    rw [hYeq]
    change G 0 < rtilde
    rw [hGzero]
    exact hrtilde0
  have hYzeroClosure : (0 : EuclideanSpace ℝ (Fin (2 * d - 1))) ∈ closure Y :=
    subset_closure hYzero
  have hMinusPath : ∀ δ, 0 < δ → δ ≤ rtilde →
      ∀ x ∈ GKEK.Internal.Diffusive.kineticCsLayerMinus z P g G δ,
        ∃ s : ℝ, ∃ y : EuclideanSpace ℝ (Fin (2 * d - 1)),
          ∃ sigma : ℝ → GKEK.Phase d,
            x = z + P (WithLp.toLp 2 (s, y)) ∧ s < 0 ∧ δ < g s ∧
            g s < 2 * δ ∧ G y < (1 / 32 : ℝ) * δ ∧
            AbsolutelyContinuousOnInterval sigma 0 1 ∧ sigma 0 = x ∧
            sigma 1 = Ψ (WithLp.toLp 2 (uMinus, 0)) ∧
            (∀ t ∈ Set.Icc (0 : ℝ) 1, GKEK.ham U (sigma t) ≤ Hstar - (1 / 2 : ℝ) * δ) ∧
            (∀ t ∈ Set.Icc (0 : ℝ) 1, sigma t ∈ K) ∧
            (∀ t, t < 1 → sigma t ∉ A ∪ B) ∧
            (∫ t in Set.Icc (0 : ℝ) 1, ‖deriv sigma t‖) ≤ L ∧
            ∃ τfiber τface : ℝ, 0 < τfiber ∧ τfiber < τface ∧ τface < 1 ∧
              (∀ t ∈ Set.Icc (0 : ℝ) τfiber,
                sigma t = z + P (WithLp.toLp 2 (s + (sMinus - s) * t / τfiber, y))) ∧
              (∀ t ∈ Set.Icc τfiber τface,
                sigma t = z + P (WithLp.toLp 2 (sMinus,
                  (1 - (t - τfiber) / (τface - τfiber)) • y))) ∧
              (∀ t ∈ Set.Icc τface 1, ∃ u ∈ Set.Icc uMinus sMinus,
                sigma t = Ψ (WithLp.toLp 2 (u, 0))) := by
    intro δ hδ hδle x hx
    change x ∈ (fun c => z + P c) '' {c : GKEK.Chart (2 * d - 1) |
      (WithLp.ofLp c).1 < 0 ∧ δ < g (WithLp.ofLp c).1 ∧
        g (WithLp.ofLp c).1 < 2 * δ ∧
        G (WithLp.ofLp c).2 < (1 / 32 : ℝ) * δ} at hx
    rcases hx with ⟨c, hc, hxc⟩
    change (WithLp.ofLp c).1 < 0 ∧ δ < g (WithLp.ofLp c).1 ∧
      g (WithLp.ofLp c).1 < 2 * δ ∧
      G (WithLp.ofLp c).2 < (1 / 32 : ℝ) * δ at hc
    let s : ℝ := (WithLp.ofLp c).1
    let y : EuclideanSpace ℝ (Fin (2 * d - 1)) := (WithLp.ofLp c).2
    have hs0 : s < 0 := by simpa [s] using hc.1
    have hδg : δ < g s := by simpa [s] using hc.2.1
    have hgs2 : g s < 2 * δ := by simpa [s] using hc.2.2.1
    have hGy : G y < (1 / 32 : ℝ) * δ := by simpa [y] using hc.2.2.2
    have hcEq : c = WithLp.toLp 2 (s, y) := by
      apply WithLp.ofLp_injective 2
      exact Prod.ext rfl rfl
    have hxrep : x = z + P (WithLp.toLp 2 (s, y)) := by
      calc
        x = z + P c := hxc.symm
        _ = z + P (WithLp.toLp 2 (s, y)) := by rw [hcEq]
    have hsMinusLt : sMinus < s := by
      by_contra hnot
      have hle : s ≤ sMinus := le_of_not_gt hnot
      have hanti := kineticCsAccess_profileAntitoneLeft hgconv hgnonneg hgzero
        (show s ∈ Set.Iic 0 from le_of_lt hs0)
        (show sMinus ∈ Set.Iic 0 from h0I'.1.le) hle
      nlinarith [hgsMinus, hgs2, hδle]
    have hysmall : G y < rtilde := by
      apply lt_of_lt_of_le hGy
      have : (1 / 32 : ℝ) * δ ≤ rtilde := by nlinarith [hδle]
      exact this
    have hyY : y ∈ Y := by rw [hYeq]; exact hysmall
    have hyClosure : y ∈ closure Y := subset_closure hyY
    have hfaceNotEq : uMinus ≠ sMinus := by
      intro heq
      apply hMinusFaceNotTerm
      exact Or.inl (by simpa [heq] using hAtMinus)
    have hContactLeFace : uMinus ≤ sMinus := huMinus.2
    have hContactNeFace : uMinus ≠ sMinus := hfaceNotEq
    have hFiberCoord : ∀ v ∈ Set.Icc (0 : ℝ) 1,
        sMinus ≤ s + (sMinus - s) * v ∧ s + (sMinus - s) * v ≤ s := by
      intro v hv
      have hdiff : sMinus - s ≤ 0 := sub_nonpos.mpr hsMinusLt.le
      have hlo : sMinus - s ≤ (sMinus - s) * v := by
        calc
          sMinus - s = (sMinus - s) * 1 := by ring
          _ ≤ (sMinus - s) * v := mul_le_mul_of_nonpos_left hv.2 hdiff
      have hhi : (sMinus - s) * v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hdiff hv.1
      constructor
      · calc
          sMinus = s + (sMinus - s) := by ring
          _ ≤ s + (sMinus - s) * v := add_le_add_right hlo s
      · calc
          s + (sMinus - s) * v ≤ s + 0 := add_le_add_right hhi s
          _ = s := by ring
    have hGScale : ∀ v ∈ Set.Icc (0 : ℝ) 1, G (v • y) ≤ G y := by
      intro v hv
      exact kineticCsAccess_scaleTransverse_le G hGconv hGzero hGnonneg hv y
    have hFiberProfile : ∀ v ∈ Set.Icc (0 : ℝ) 1,
        δ ≤ g (s + (sMinus - s) * v) ∧ g (s + (sMinus - s) * v) ≤ 4 * rtilde := by
      intro v hv
      let u : ℝ := s + (sMinus - s) * v
      have hu := hFiberCoord v hv
      have huAnti := kineticCsAccess_profileAntitoneLeft hgconv hgnonneg hgzero
        (show u ∈ Set.Iic 0 from le_trans hu.2 (le_of_lt hs0))
        (show s ∈ Set.Iic 0 from le_of_lt hs0) hu.2
      have huUpper := kineticCsAccess_convex_upper_bound hgconv hsMinusLt ⟨hu.1, hu.2⟩
      have hgsUpper : g s ≤ 4 * rtilde := by nlinarith [hgs2, hδle]
      have hmax : max (g sMinus) (g s) ≤ 4 * rtilde := by
        rw [hgsMinus]
        exact max_le_iff.mpr ⟨le_rfl, hgsUpper⟩
      constructor
      · have : δ < g s := hδg
        change δ ≤ g u
        linarith [huAnti]
      · change g u ≤ 4 * rtilde
        exact huUpper.trans hmax
    have hfaceCanonical :
        Ψ (WithLp.toLp 2 (sMinus, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) =
          z + P (WithLp.toLp 2 (sMinus, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) :=
      (hCentral sMinus ⟨le_rfl, hms.le⟩).1
    have hface0 : WithLp.toLp 2 (sMinus,
        (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))) ∈ C :=
      hCpoint ⟨htm.le, le_trans hms.le hst.le⟩ hYzeroClosure
    have hcontact0 : WithLp.toLp 2 (uMinus,
        (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))) ∈ C :=
      hCpoint ⟨huMinus.1, le_trans huMinus.2 (le_trans hms.le hst.le)⟩ hYzeroClosure
    have hsY : WithLp.toLp 2 (s, y) ∈ C := by
      exact hCpoint ⟨le_trans htm.le hsMinusLt.le,
        le_trans (le_of_lt (lt_trans hs0 h0I'.2)) hst.le⟩ hyClosure
    have hfaceY : WithLp.toLp 2 (sMinus, y) ∈ C := by
      exact hCpoint ⟨htm.le, le_trans hms.le hst.le⟩ hyClosure
    have hFiberC : ∀ v ∈ Set.Icc (0 : ℝ) 1,
        WithLp.toLp 2 (s + (sMinus - s) * v, y) ∈ C := by
      intro v hv
      have hu := hFiberCoord v hv
      exact hCpoint ⟨le_trans htm.le hu.1,
        le_trans (le_of_lt (lt_of_le_of_lt hu.2 (lt_trans hs0 h0I'.2))) hst.le⟩ hyClosure
    have hFaceYClosure : ∀ v ∈ Set.Icc (0 : ℝ) 1, v • y ∈ closure Y := by
      intro v hv
      apply subset_closure
      rw [hYeq]
      have hval := (hGScale v hv).trans_lt hysmall
      exact hval
    have hFaceC : ∀ v ∈ Set.Icc (0 : ℝ) 1,
        WithLp.toLp 2 (sMinus, v • y) ∈ C := by
      intro v hv
      exact hCpoint ⟨htm.le, le_trans hms.le hst.le⟩ (hFaceYClosure v hv)
    have hAccessC : ∀ u ∈ Set.uIcc uMinus sMinus,
        WithLp.toLp 2 (u, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))) ∈ C := by
      intro u hu
      have hu' : u ∈ Set.Icc uMinus sMinus := by
        simpa [Set.uIcc_of_le hContactLeFace] using hu
      exact hCpoint ⟨le_trans huMinus.1 hu'.1,
        le_trans hu'.2 (le_trans hms.le hst.le)⟩ hYzeroClosure
    have hFiberCanonical : ∀ v ∈ Set.Icc (0 : ℝ) 1,
        Ψ (WithLp.toLp 2 (s + (sMinus - s) * v, y)) =
          z + P (WithLp.toLp 2 (s + (sMinus - s) * v, y)) := by
      intro v hv
      apply hCanonicalPoint
      · rw [hIeq, closure_Ioo hms.ne]
        exact ⟨(hFiberCoord v hv).1,
          le_of_lt (lt_of_le_of_lt (hFiberCoord v hv).2 (lt_trans hs0 h0I'.2))⟩
      · exact hyClosure
    have hFaceCanonicalAll : ∀ v ∈ Set.Icc (0 : ℝ) 1,
        Ψ (WithLp.toLp 2 (sMinus, v • y)) = z + P (WithLp.toLp 2 (sMinus, v • y)) := by
      intro v hv
      apply hCanonicalPoint
      · exact hIleft
      · exact hFaceYClosure v hv
    have hFiberEnergy : ∀ v ∈ Set.Icc (0 : ℝ) 1,
        GKEK.ham U (z + P (WithLp.toLp 2 (s + (sMinus - s) * v, y))) ≤ Hstar - δ / 2 := by
      intro v hv
      have hprof := hFiberProfile v hv
      exact kineticCsAccess_neckEnergyGap hd U γ qa qb z n E P a Hstar rstar r₀ IY g G
        omegaMod rtilde hScale.2 hGeometry hδ hδle hprof.1 hprof.2 hGy.le
    have hFaceEnergy : ∀ v ∈ Set.Icc (0 : ℝ) 1,
        GKEK.ham U (z + P (WithLp.toLp 2 (sMinus, v • y))) ≤ Hstar - δ / 2 := by
      intro v hv
      have hgv := hGScale v hv
      have hGyv : G (v • y) ≤ (1 / 32 : ℝ) * δ := le_trans hgv hGy.le
      exact kineticCsAccess_neckEnergyGap hd U γ qa qb z n E P a Hstar rstar r₀ IY g G
        omegaMod rtilde hScale.2 hGeometry hδ hδle (by nlinarith [hδle, hrtilde0])
        (by simp [hgsMinus]) hGyv
    have hAccessEnergy : ∀ u ∈ Set.uIcc uMinus sMinus,
        GKEK.ham U (Ψ (WithLp.toLp 2 (u, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) ) ≤
          Hstar - δ / 2 := by
      intro u hu
      have hu' : u ∈ Set.Icc uMinus sMinus := by
        simpa [Set.uIcc_of_le hContactLeFace] using hu
      have huOuter : u ∈ Set.Icc tMinus sMinus :=
        ⟨le_trans huMinus.1 hu'.1, hu'.2⟩
      have hbound := hEnergyMinus u huOuter
      have hhalf : δ / 2 ≤ rtilde := by linarith [hδ, hδle]
      exact le_trans hbound (sub_le_sub_left hhalf Hstar)
    have hFiberAvoid : ∀ v ∈ Set.Icc (0 : ℝ) 1,
        z + P (WithLp.toLp 2 (s + (sMinus - s) * v, y)) ∉ A ∪ B := by
      intro v hv
      exact hTerminalAvoidCanonical (hFiberProfile v hv).2
        (lt_trans hysmall hrtStar)
    have hFaceAvoid : ∀ v ∈ Set.Icc (0 : ℝ) 1,
        z + P (WithLp.toLp 2 (sMinus, v • y)) ∉ A ∪ B := by
      intro v hv
      exact hTerminalAvoidCanonical (by simp [hgsMinus])
        (lt_of_le_of_lt (hGScale v hv) (lt_trans hysmall hrtStar))
    have hAccessAvoid : ∀ u ∈ Set.uIcc uMinus sMinus, u ≠ uMinus →
        Ψ (WithLp.toLp 2 (u, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) ∉ A ∪ B := by
      intro u hu hune
      have hu' : u ∈ Set.Icc uMinus sMinus := by
        simpa [Set.uIcc_of_le hContactLeFace] using hu
      have hlt : uMinus < u := lt_of_le_of_ne hu'.1 (Ne.symm hune)
      exact hAvoidMinus u ⟨hlt, hu'.2⟩
    obtain ⟨sigma, hAC, hstart, hend, hEnergy, hRange, hAvoid, hLength,
      ⟨τfiber, τface, hτpos, hτlt, hτend, hFirst, hSecond, hThird⟩⟩ :=
      kineticCsAccess_pathProperties U z P Ψ C kP kΨ M A B s sMinus uMinus y
        Hstar δ hCnorm hP hΨLip hCconvex hfaceCanonical hsY hfaceY hface0 hcontact0
        (Or.inl hContactLeFace) hContactNeFace hFiberC hFaceC hAccessC hFiberCanonical
        hFaceCanonicalAll hFiberEnergy hFaceEnergy hAccessEnergy hFiberAvoid hFaceAvoid
        hAccessAvoid
    refine ⟨s, y, sigma, hxrep, hs0, hδg, hgs2, hGy,
      hAC, ?_, hend, ?_, ?_, hAvoid, ?_, ?_⟩
    · calc
        sigma 0 = z + P (WithLp.toLp 2 (s, y)) := hstart
        _ = x := hxrep.symm
    · intro t ht
      calc
        GKEK.ham U (sigma t) ≤ Hstar - δ / 2 := hEnergy t ht
        _ = Hstar - (1 / 2 : ℝ) * δ := by ring
    · intro t ht
      simpa [K] using hRange t ht
    · simpa [L, Lnn] using hLength
    · refine ⟨τfiber, τface, hτpos, hτlt, hτend, hFirst, hSecond, ?_⟩
      intro t ht
      simpa [Set.uIcc_of_le hContactLeFace] using hThird t ht
  have hPlusPath : ∀ δ, 0 < δ → δ ≤ rtilde →
      ∀ x ∈ GKEK.Internal.Diffusive.kineticCsLayerPlus z P g G δ,
        ∃ s : ℝ, ∃ y : EuclideanSpace ℝ (Fin (2 * d - 1)),
          ∃ sigma : ℝ → GKEK.Phase d,
            x = z + P (WithLp.toLp 2 (s, y)) ∧ 0 < s ∧ δ < g s ∧
            g s < 2 * δ ∧ G y < (1 / 32 : ℝ) * δ ∧
            AbsolutelyContinuousOnInterval sigma 0 1 ∧ sigma 0 = x ∧
            sigma 1 = Ψ (WithLp.toLp 2 (uPlus, 0)) ∧
            (∀ t ∈ Set.Icc (0 : ℝ) 1, GKEK.ham U (sigma t) ≤ Hstar - (1 / 2 : ℝ) * δ) ∧
            (∀ t ∈ Set.Icc (0 : ℝ) 1, sigma t ∈ K) ∧
            (∀ t, t < 1 → sigma t ∉ A ∪ B) ∧
            (∫ t in Set.Icc (0 : ℝ) 1, ‖deriv sigma t‖) ≤ L ∧
            ∃ τfiber τface : ℝ, 0 < τfiber ∧ τfiber < τface ∧ τface < 1 ∧
              (∀ t ∈ Set.Icc (0 : ℝ) τfiber,
                sigma t = z + P (WithLp.toLp 2 (s + (sPlus - s) * t / τfiber, y))) ∧
              (∀ t ∈ Set.Icc τfiber τface,
                sigma t = z + P (WithLp.toLp 2 (sPlus,
                  (1 - (t - τfiber) / (τface - τfiber)) • y))) ∧
              (∀ t ∈ Set.Icc τface 1, ∃ u ∈ Set.Icc sPlus uPlus,
                sigma t = Ψ (WithLp.toLp 2 (u, 0))) := by
    intro δ hδ hδle x hx
    change x ∈ (fun c => z + P c) '' {c : GKEK.Chart (2 * d - 1) |
      0 < (WithLp.ofLp c).1 ∧ δ < g (WithLp.ofLp c).1 ∧
        g (WithLp.ofLp c).1 < 2 * δ ∧
        G (WithLp.ofLp c).2 < (1 / 32 : ℝ) * δ} at hx
    rcases hx with ⟨c, hc, hxc⟩
    change 0 < (WithLp.ofLp c).1 ∧ δ < g (WithLp.ofLp c).1 ∧
      g (WithLp.ofLp c).1 < 2 * δ ∧
      G (WithLp.ofLp c).2 < (1 / 32 : ℝ) * δ at hc
    let s : ℝ := (WithLp.ofLp c).1
    let y : EuclideanSpace ℝ (Fin (2 * d - 1)) := (WithLp.ofLp c).2
    have hsPos : 0 < s := by simpa [s] using hc.1
    have hδg : δ < g s := by simpa [s] using hc.2.1
    have hgs2 : g s < 2 * δ := by simpa [s] using hc.2.2.1
    have hGy : G y < (1 / 32 : ℝ) * δ := by simpa [y] using hc.2.2.2
    have hcEq : c = WithLp.toLp 2 (s, y) := by
      apply WithLp.ofLp_injective 2
      exact Prod.ext rfl rfl
    have hxrep : x = z + P (WithLp.toLp 2 (s, y)) := by
      calc
        x = z + P c := hxc.symm
        _ = z + P (WithLp.toLp 2 (s, y)) := by rw [hcEq]
    have hsPlusLt : s < sPlus := by
      by_contra hnot
      have hle : sPlus ≤ s := le_of_not_gt hnot
      have hmono := kineticCsAccess_profileMonotoneRight hgconv hgnonneg hgzero
        (show sPlus ∈ Set.Ici 0 from h0I'.2.le)
        (show s ∈ Set.Ici 0 from le_of_lt hsPos) hle
      nlinarith [hgsPlus, hgs2, hδle]
    have hysmall : G y < rtilde := by
      apply lt_of_lt_of_le hGy
      have : (1 / 32 : ℝ) * δ ≤ rtilde := by nlinarith [hδle]
      exact this
    have hyY : y ∈ Y := by rw [hYeq]; exact hysmall
    have hyClosure : y ∈ closure Y := subset_closure hyY
    have hfaceNotEq : sPlus ≠ uPlus := by
      intro heq
      apply hPlusFaceNotTerm
      exact Or.inr (by simpa [heq] using hAtPlus)
    have hFaceLeContact : sPlus ≤ uPlus := huPlus.1
    have hContactNeFace : uPlus ≠ sPlus := Ne.symm hfaceNotEq
    have hFiberCoord : ∀ v ∈ Set.Icc (0 : ℝ) 1,
        s ≤ s + (sPlus - s) * v ∧ s + (sPlus - s) * v ≤ sPlus := by
      intro v hv
      have hdiff : 0 ≤ sPlus - s := sub_nonneg.mpr hsPlusLt.le
      have hlo : 0 ≤ (sPlus - s) * v := mul_nonneg hdiff hv.1
      have hhi : (sPlus - s) * v ≤ sPlus - s := by
        calc
          (sPlus - s) * v ≤ (sPlus - s) * 1 := mul_le_mul_of_nonneg_left hv.2 hdiff
          _ = sPlus - s := by ring
      constructor
      · calc
          s = s + 0 := by ring
          _ ≤ s + (sPlus - s) * v := add_le_add_right hlo s
      · calc
          s + (sPlus - s) * v ≤ s + (sPlus - s) := add_le_add_right hhi s
          _ = sPlus := by ring
    have hGScale : ∀ v ∈ Set.Icc (0 : ℝ) 1, G (v • y) ≤ G y := by
      intro v hv
      exact kineticCsAccess_scaleTransverse_le G hGconv hGzero hGnonneg hv y
    have hFiberProfile : ∀ v ∈ Set.Icc (0 : ℝ) 1,
        δ ≤ g (s + (sPlus - s) * v) ∧ g (s + (sPlus - s) * v) ≤ 4 * rtilde := by
      intro v hv
      let u : ℝ := s + (sPlus - s) * v
      have hu := hFiberCoord v hv
      have huMono := kineticCsAccess_profileMonotoneRight hgconv hgnonneg hgzero
        (show s ∈ Set.Ici 0 from le_of_lt hsPos)
        (show u ∈ Set.Ici 0 from le_trans (le_of_lt hsPos) hu.1) hu.1
      have huUpper := kineticCsAccess_convex_upper_bound hgconv hsPlusLt ⟨hu.1, hu.2⟩
      have hgsUpper : g s ≤ 4 * rtilde := by nlinarith [hgs2, hδle]
      have hmax : max (g s) (g sPlus) ≤ 4 * rtilde := by
        rw [hgsPlus]
        exact max_le_iff.mpr ⟨hgsUpper, le_rfl⟩
      constructor
      · have : δ < g s := hδg
        change δ ≤ g u
        linarith [huMono]
      · change g u ≤ 4 * rtilde
        exact huUpper.trans hmax
    have hfaceCanonical :
        Ψ (WithLp.toLp 2 (sPlus, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) =
          z + P (WithLp.toLp 2 (sPlus, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) :=
      (hCentral sPlus ⟨hms.le, le_rfl⟩).1
    have hface0 : WithLp.toLp 2 (sPlus,
        (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))) ∈ C :=
      hCpoint ⟨htm.le.trans hms.le, hst.le⟩ hYzeroClosure
    have hcontact0 : WithLp.toLp 2 (uPlus,
        (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))) ∈ C :=
      hCpoint ⟨le_trans (le_trans htm.le hms.le) huPlus.1, huPlus.2⟩ hYzeroClosure
    have hsY : WithLp.toLp 2 (s, y) ∈ C := by
      exact hCpoint ⟨le_trans htm.le (le_of_lt (lt_trans h0I'.1 hsPos)),
        le_trans (le_of_lt hsPlusLt) hst.le⟩ hyClosure
    have hfaceY : WithLp.toLp 2 (sPlus, y) ∈ C := by
      exact hCpoint ⟨htm.le.trans hms.le, hst.le⟩ hyClosure
    have hFiberC : ∀ v ∈ Set.Icc (0 : ℝ) 1,
        WithLp.toLp 2 (s + (sPlus - s) * v, y) ∈ C := by
      intro v hv
      have hu := hFiberCoord v hv
      exact hCpoint ⟨le_trans htm.le
        (le_trans (le_of_lt (lt_trans h0I'.1 hsPos)) hu.1),
        le_trans hu.2 hst.le⟩ hyClosure
    have hFaceYClosure : ∀ v ∈ Set.Icc (0 : ℝ) 1, v • y ∈ closure Y := by
      intro v hv
      apply subset_closure
      rw [hYeq]
      exact (hGScale v hv).trans_lt hysmall
    have hFaceC : ∀ v ∈ Set.Icc (0 : ℝ) 1,
        WithLp.toLp 2 (sPlus, v • y) ∈ C := by
      intro v hv
      exact hCpoint ⟨htm.le.trans hms.le, hst.le⟩ (hFaceYClosure v hv)
    have hAccessC : ∀ u ∈ Set.uIcc uPlus sPlus,
        WithLp.toLp 2 (u, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))) ∈ C := by
      intro u hu
      have hu' : u ∈ Set.Icc sPlus uPlus := by
        simpa [Set.uIcc_of_ge hFaceLeContact] using hu
      exact hCpoint ⟨le_trans (htm.le.trans hms.le) hu'.1,
        le_trans hu'.2 huPlus.2⟩ hYzeroClosure
    have hFiberCanonical : ∀ v ∈ Set.Icc (0 : ℝ) 1,
        Ψ (WithLp.toLp 2 (s + (sPlus - s) * v, y)) =
          z + P (WithLp.toLp 2 (s + (sPlus - s) * v, y)) := by
      intro v hv
      apply hCanonicalPoint
      · rw [hIeq, closure_Ioo hms.ne]
        exact ⟨le_trans (le_of_lt (lt_trans h0I'.1 hsPos)) (hFiberCoord v hv).1,
          (hFiberCoord v hv).2⟩
      · exact hyClosure
    have hFaceCanonicalAll : ∀ v ∈ Set.Icc (0 : ℝ) 1,
        Ψ (WithLp.toLp 2 (sPlus, v • y)) = z + P (WithLp.toLp 2 (sPlus, v • y)) := by
      intro v hv
      apply hCanonicalPoint
      · exact hIright
      · exact hFaceYClosure v hv
    have hFiberEnergy : ∀ v ∈ Set.Icc (0 : ℝ) 1,
        GKEK.ham U (z + P (WithLp.toLp 2 (s + (sPlus - s) * v, y))) ≤ Hstar - δ / 2 := by
      intro v hv
      have hprof := hFiberProfile v hv
      exact kineticCsAccess_neckEnergyGap hd U γ qa qb z n E P a Hstar rstar r₀ IY g G
        omegaMod rtilde hScale.2 hGeometry hδ hδle hprof.1 hprof.2 hGy.le
    have hFaceEnergy : ∀ v ∈ Set.Icc (0 : ℝ) 1,
        GKEK.ham U (z + P (WithLp.toLp 2 (sPlus, v • y))) ≤ Hstar - δ / 2 := by
      intro v hv
      have hGyv : G (v • y) ≤ (1 / 32 : ℝ) * δ := le_trans (hGScale v hv) hGy.le
      exact kineticCsAccess_neckEnergyGap hd U γ qa qb z n E P a Hstar rstar r₀ IY g G
        omegaMod rtilde hScale.2 hGeometry hδ hδle (by nlinarith [hδle, hrtilde0])
        (by simp [hgsPlus]) hGyv
    have hAccessEnergy : ∀ u ∈ Set.uIcc uPlus sPlus,
        GKEK.ham U (Ψ (WithLp.toLp 2 (u, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) ) ≤
          Hstar - δ / 2 := by
      intro u hu
      have hu' : u ∈ Set.Icc sPlus uPlus := by
        simpa [Set.uIcc_of_ge hFaceLeContact] using hu
      have huOuter : u ∈ Set.Icc sPlus tPlus :=
        ⟨hu'.1, le_trans hu'.2 huPlus.2⟩
      have hbound := hEnergyPlus u huOuter
      have hhalf : δ / 2 ≤ rtilde := by linarith [hδ, hδle]
      exact le_trans hbound (sub_le_sub_left hhalf Hstar)
    have hFiberAvoid : ∀ v ∈ Set.Icc (0 : ℝ) 1,
        z + P (WithLp.toLp 2 (s + (sPlus - s) * v, y)) ∉ A ∪ B := by
      intro v hv
      exact hTerminalAvoidCanonical (hFiberProfile v hv).2
        (lt_trans hysmall hrtStar)
    have hFaceAvoid : ∀ v ∈ Set.Icc (0 : ℝ) 1,
        z + P (WithLp.toLp 2 (sPlus, v • y)) ∉ A ∪ B := by
      intro v hv
      exact hTerminalAvoidCanonical (by simp [hgsPlus])
        (lt_of_le_of_lt (hGScale v hv) (lt_trans hysmall hrtStar))
    have hAccessAvoid : ∀ u ∈ Set.uIcc uPlus sPlus, u ≠ uPlus →
        Ψ (WithLp.toLp 2 (u, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) ∉ A ∪ B := by
      intro u hu hune
      have hu' : u ∈ Set.Icc sPlus uPlus := by
        simpa [Set.uIcc_of_ge hFaceLeContact] using hu
      have hlt : u < uPlus := lt_of_le_of_ne hu'.2 hune
      exact hAvoidPlus u ⟨hu'.1, hlt⟩
    obtain ⟨sigma, hAC, hstart, hend, hEnergy, hRange, hAvoid, hLength,
      ⟨τfiber, τface, hτpos, hτlt, hτend, hFirst, hSecond, hThird⟩⟩ :=
      kineticCsAccess_pathProperties U z P Ψ C kP kΨ M A B s sPlus uPlus y
        Hstar δ hCnorm hP hΨLip hCconvex hfaceCanonical hsY hfaceY hface0 hcontact0
        (Or.inr hFaceLeContact) hContactNeFace hFiberC hFaceC hAccessC hFiberCanonical
        hFaceCanonicalAll hFiberEnergy hFaceEnergy hAccessEnergy hFiberAvoid hFaceAvoid
        hAccessAvoid
    refine ⟨s, y, sigma, hxrep, hsPos, hδg, hgs2, hGy,
      hAC, ?_, hend, ?_, ?_, hAvoid, ?_, ?_⟩
    · calc
        sigma 0 = z + P (WithLp.toLp 2 (s, y)) := hstart
        _ = x := hxrep.symm
    · intro t ht
      calc
        GKEK.ham U (sigma t) ≤ Hstar - δ / 2 := hEnergy t ht
        _ = Hstar - (1 / 2 : ℝ) * δ := by ring
    · intro t ht
      simpa [K] using hRange t ht
    · simpa [L, Lnn] using hLength
    · refine ⟨τfiber, τface, hτpos, hτlt, hτend, hFirst, hSecond, ?_⟩
      intro t ht
      simpa [Set.uIcc_of_ge hFaceLeContact] using hThird t ht
  refine ⟨(1 / 2 : ℝ), rtilde, L, by norm_num, hrtilde0, hLpos, K, hK,
    tMinus, sMinus, sPlus, tPlus, ?_⟩
  refine ⟨htm, hms, hst, hIeq, hgsMinus, hgsPlus, Ψ, Ψinv, O, V, ?_⟩
  refine ⟨hO, hV, hMap, hMapInv, hInv, hInvInv, hΨ, hΨinv, hTube, hCanonical,
    hFaceA, hFaceB, hCentral, hEnergyMinus, hEnergyPlus, uMinus, uPlus, ?_⟩
  refine ⟨huMinus, huPlus, hAtMinus, hAtPlus, hAvoidMinus, hAvoidPlus, ?_⟩
  intro δ hδ hδle
  constructor
  · exact hMinusPath δ hδ (by simpa using hδle)
  · exact hPlusPath δ hδ (by simpa using hδle)

end GKEK.Internal.Diffusive
