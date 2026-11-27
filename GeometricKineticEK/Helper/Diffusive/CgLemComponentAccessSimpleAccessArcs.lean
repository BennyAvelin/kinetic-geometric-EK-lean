/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.Defs
public import GeometricKineticEK.Helper.Assembly.EqEkNeckBounds
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessSimpleAccessArcs.AccessAxisProfileBounds
public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessSimpleAccessArcs.AccessChartImageClosure
public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessSimpleAccessArcs.AccessCompactSeparatorModel
public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessSimpleAccessArcs.AccessStrictSides
public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessSimpleAccessArcs.AccessSmoothArcWithClearance

/-!
# Smoothed access arcs
-/

@[expose] public section

namespace GKEK.Internal.Diffusive

open scoped ContDiff

private theorem simpleAccessArcs_terminalCenterInterior {d : ℕ}
    (U : GKEK.Pos d → ℝ) (lam : ℝ) (q : GKEK.Pos d) (A : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam q A) : GKEK.Phase.mk q 0 ∈ interior A := by
  rcases hA.1 with ⟨θ, r, hθ, hr, hAeq⟩
  rw [hAeq]
  let F : GKEK.Phase d → ℝ := fun x =>
    ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2
  have hqcont : Continuous (fun x : GKEK.Phase d => x.q) := by
    change Continuous (WithLp.fst : GKEK.Phase d → GKEK.Pos d)
    exact WithLp.continuous_fst 2 _ _
  have hpcont : Continuous (fun x : GKEK.Phase d => x.p) := by
    change Continuous (WithLp.snd : GKEK.Phase d → GKEK.Pos d)
    exact WithLp.continuous_snd 2 _ _
  have hqdiff : Continuous (fun x : GKEK.Phase d => x.q - q) :=
    hqcont.sub continuous_const
  have hpTilt : Continuous (fun x : GKEK.Phase d => x.p + θ • (x.q - q)) :=
    hpcont.add ((continuous_const : Continuous fun _ : GKEK.Phase d => θ).smul hqdiff)
  have hF : Continuous F := by
    dsimp [F]
    exact ((continuous_norm.comp hqdiff).pow 2).add
      ((continuous_norm.comp hpTilt).pow 2)
  let V : Set (GKEK.Phase d) := {x | F x < r ^ 2}
  have hVopen : IsOpen V := isOpen_lt hF continuous_const
  have hVsub : V ⊆ GKEK.tiltedEllipsoid q θ r := by
    intro x hx
    change F x ≤ r ^ 2
    exact hx.le
  have hq : (GKEK.Phase.mk q 0).q = q := by
    simp only [GKEK.Phase.q, GKEK.Phase.mk, WithLp.ofLp_toLp]
  have hp : (GKEK.Phase.mk q 0).p = 0 := by
    simp only [GKEK.Phase.p, GKEK.Phase.mk, WithLp.ofLp_toLp]
  have hcenter : GKEK.Phase.mk q 0 ∈ V := by
    change F (GKEK.Phase.mk q 0) < r ^ 2
    have hFcenter : F (GKEK.Phase.mk q 0) = 0 := by
      simp only [F, hq, hp, sub_self, norm_zero, smul_zero, add_zero]
      norm_num
    rw [hFcenter]
    exact sq_pos_of_pos hr
  rw [mem_interior]
  exact ⟨V, hVsub, hVopen, hcenter⟩

private theorem simpleAccessArcs_islandCenter {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (z : GKEK.Phase d)
    (γ : ℝ) (qa qb : GKEK.Pos d) (n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (a rstar r₀ Hstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (omegaMod : ℝ → ℝ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource hd U γ qa qb z n E P
      Hstar a rstar r₀ IY g G omegaMod)
    (δ₀ sEnd : ℝ) (q : GKEK.Pos d) (O : Set (GKEK.Phase d))
    (A : Set (GKEK.Phase d)) (lam : ℝ)
    (hA : GKEK.IsTerminal U lam q A)
    (hEndFace : (fun c => z + P c) '' ((WithLp.toLp 2) ''
      ({sEnd} ×ˢ closure IY.2)) ⊆ O)
    (hO : O = connectedComponentIn {x | GKEK.ham U x < Hstar - δ₀}
      (GKEK.Phase.mk q 0)) :
    GKEK.Phase.mk q 0 ∈ O ∧ GKEK.Phase.mk q 0 ∈ interior A := by
  have hrstar : 0 < rstar := hGeometry.profiles4.2.2.2
  have hIY := hGeometry.profiles5.2.2.1
  have hGzero : G 0 = 0 := hGeometry.profiles2.2.2.1
  have hZeroY : (0 : EuclideanSpace ℝ (Fin (2 * d - 1))) ∈ IY.2 := by
    rw [hIY]
    change G 0 < rstar
    rw [hGzero]
    exact hrstar
  have hEndPoint : z + P (WithLp.toLp 2 (sEnd, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) ∈ O := by
    apply hEndFace
    apply Set.mem_image_of_mem
    apply Set.mem_image_of_mem
    exact ⟨by simp, subset_closure hZeroY⟩
  have hO_nonempty : O.Nonempty := ⟨_, hEndPoint⟩
  have hq_low : GKEK.Phase.mk q 0 ∈ {x | GKEK.ham U x < Hstar - δ₀} := by
    have hcomp_nonempty :
        (connectedComponentIn {x | GKEK.ham U x < Hstar - δ₀}
          (GKEK.Phase.mk q 0)).Nonempty := by
      rwa [← hO]
    exact connectedComponentIn_nonempty_iff.mp hcomp_nonempty
  constructor
  · rw [hO]
    exact mem_connectedComponentIn hq_low
  · exact simpleAccessArcs_terminalCenterInterior U lam q A hA

private theorem simpleAccessArcs_profileAntitoneLeft {g : ℝ → ℝ}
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

private theorem simpleAccessArcs_profileMonotoneRight {g : ℝ → ℝ}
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
  have hcomb : θ * y = x := hprod
  have hcv := hg.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ y)
    (by linarith [hθle]) hθnonneg (by ring : (1 - θ) + θ = 1)
  have hcv' : g x ≤ θ * g y := by
    simpa [smul_eq_mul, hcomb, hgzero] using hcv
  have hmul : θ * g y ≤ g y := by
    calc
      θ * g y ≤ 1 * g y := mul_le_mul_of_nonneg_right hθle (hgnonneg y)
      _ = g y := one_mul _
  exact hcv'.trans hmul

private theorem simpleAccessArcs_profileStrictAntitoneLeft {g : ℝ → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hgzero : g 0 = 0)
    {x y : ℝ} (hx : x < 0) (hxy : x < y) (hy : y < 0) (hgy : 0 < g y) :
    g y < g x := by
  let θ : ℝ := (y - x) / (-x)
  have hden : 0 < -x := neg_pos.mpr hx
  have hθpos : 0 < θ := by
    dsimp [θ]
    exact div_pos (sub_pos.mpr hxy) hden
  have hθlt : θ < 1 := by
    dsimp [θ]
    rw [div_lt_one₀ hden]
    nlinarith [hy]
  have hprod : θ * (-x) = y - x := by
    dsimp [θ]
    field_simp [ne_of_lt hx]
  have hcomb : (1 - θ) * x = y := by
    calc
      (1 - θ) * x = x + θ * (-x) := by ring
      _ = x + (y - x) := by rw [hprod]
      _ = y := by ring
  have hcv := hg.2 (Set.mem_univ x) (Set.mem_univ (0 : ℝ))
    (by linarith [hθlt]) (le_of_lt hθpos) (by ring : (1 - θ) + θ = 1)
  have hcv' : g y ≤ (1 - θ) * g x := by
    simpa [smul_eq_mul, hcomb, hgzero] using hcv
  have hcoeff : 0 < 1 - θ := by linarith [hθlt]
  have hgx : 0 < g x := by
    by_contra h
    have hgx' : g x ≤ 0 := le_of_not_gt h
    have hmul : (1 - θ) * g x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hcoeff.le hgx'
    linarith
  have hmul : (1 - θ) * g x < g x := by
    calc
      (1 - θ) * g x < 1 * g x :=
        mul_lt_mul_of_pos_right (by linarith [hθpos]) hgx
      _ = g x := one_mul _
  exact lt_of_le_of_lt hcv' hmul

private theorem simpleAccessArcs_profileStrictMonotoneRight {g : ℝ → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hgzero : g 0 = 0)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : 0 < y) (hgx : 0 < g x) :
    g x < g y := by
  let θ : ℝ := x / y
  have hθpos : 0 < θ := div_pos hx hy
  have hθlt : θ < 1 := by
    dsimp [θ]
    rw [div_lt_one₀ hy]
    exact hxy
  have hprod : θ * y = x := by
    dsimp [θ]
    field_simp [ne_of_gt hy]
  have hcv := hg.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ y)
    (by linarith [hθlt]) (le_of_lt hθpos) (by ring : (1 - θ) + θ = 1)
  have hcv' : g x ≤ θ * g y := by
    simpa [smul_eq_mul, hprod, hgzero] using hcv
  have hcoeff : 0 < 1 - θ := by linarith [hθlt]
  have hgy : 0 < g y := by
    by_contra h
    have hgy' : g y ≤ 0 := le_of_not_gt h
    have hmul : θ * g y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθpos.le hgy'
    linarith
  have hmul : θ * g y < g y := by
    calc
      θ * g y < 1 * g y := mul_lt_mul_of_pos_right (by linarith [hcoeff]) hgy
      _ = g y := one_mul _
  exact lt_of_le_of_lt hcv' hmul

private theorem simpleAccessArcs_leftInitialProfileCollar {g : ℝ → ℝ}
    (hgcont : Continuous g) (hgconv : ConvexOn ℝ Set.univ g)
    (hgnonneg : ∀ x, 0 ≤ g x) (hgzero : g 0 = 0)
    {rtilde sMinus : ℝ} (hrt : 0 < rtilde) (hs : sMinus < 0)
    (hgs : g sMinus = 4 * rtilde) :
    ∃ τ, 0 < τ ∧ τ < 1 ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) τ, 4 * rtilde < g (sMinus - t)) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) τ,
        4 * rtilde ≤ g (sMinus - t) ∧ g (sMinus - t) ≤ 8 * rtilde := by
  have hanti := simpleAccessArcs_profileAntitoneLeft hgconv hgnonneg hgzero
  let S : Set ℝ := {s | g s < 8 * rtilde}
  have hSopen : IsOpen S := isOpen_lt hgcont continuous_const
  have hSpoint : sMinus ∈ S := by
    change g sMinus < 8 * rtilde
    rw [hgs]
    nlinarith
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hSopen sMinus hSpoint
  let τ := min (ε / 2) (1 / 2 : ℝ)
  have hτpos : 0 < τ := by dsimp [τ]; positivity
  have hτlt : τ < 1 := by
    dsimp [τ]
    have hmin : min (ε / 2) (1 / 2 : ℝ) ≤ 1 / 2 := min_le_right _ _
    linarith
  refine ⟨τ, hτpos, hτlt, ?_, ?_⟩
  · intro t ht
    have htpos : 0 < t := ht.1
    have hstrict := simpleAccessArcs_profileStrictAntitoneLeft hgconv hgzero
      (x := sMinus - t) (y := sMinus)
      (by linarith [hs, htpos]) (by linarith) hs (by rw [hgs]; positivity)
    simpa [hgs] using hstrict
  intro t ht
  have htNonneg : 0 ≤ t := ht.1
  have htSmall : t ≤ ε / 2 := le_trans ht.2 (min_le_left _ _)
  have hballMem : sMinus - t ∈ Metric.ball sMinus ε := by
    rw [Metric.mem_ball]
    rw [Real.dist_eq]
    have hdiff : sMinus - t - sMinus = -t := by ring
    rw [hdiff, abs_of_nonpos (by linarith : -t ≤ 0)]
    linarith [hε]
  have hupper : g (sMinus - t) < 8 * rtilde := hball hballMem
  have hlower : g sMinus ≤ g (sMinus - t) := by
    apply hanti
    · change sMinus - t ≤ 0
      linarith
    · exact le_of_lt hs
    · linarith
  rw [hgs] at hlower
  exact ⟨hlower, hupper.le⟩

private theorem simpleAccessArcs_rightInitialProfileCollar {g : ℝ → ℝ}
    (hgcont : Continuous g) (hgconv : ConvexOn ℝ Set.univ g)
    (hgnonneg : ∀ x, 0 ≤ g x) (hgzero : g 0 = 0)
    {rtilde sPlus : ℝ} (hrt : 0 < rtilde) (hs : 0 < sPlus)
    (hgs : g sPlus = 4 * rtilde) :
    ∃ τ, 0 < τ ∧ τ < 1 ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) τ, 4 * rtilde < g (sPlus + t)) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) τ,
        4 * rtilde ≤ g (sPlus + t) ∧ g (sPlus + t) ≤ 8 * rtilde := by
  have hmono := simpleAccessArcs_profileMonotoneRight hgconv hgnonneg hgzero
  let S : Set ℝ := {s | g s < 8 * rtilde}
  have hSopen : IsOpen S := isOpen_lt hgcont continuous_const
  have hSpoint : sPlus ∈ S := by
    change g sPlus < 8 * rtilde
    rw [hgs]
    nlinarith
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hSopen sPlus hSpoint
  let τ := min (ε / 2) (1 / 2 : ℝ)
  have hτpos : 0 < τ := by dsimp [τ]; positivity
  have hτlt : τ < 1 := by
    dsimp [τ]
    have hmin : min (ε / 2) (1 / 2 : ℝ) ≤ 1 / 2 := min_le_right _ _
    linarith
  refine ⟨τ, hτpos, hτlt, ?_, ?_⟩
  · intro t ht
    have htpos : 0 < t := ht.1
    have hstrict := simpleAccessArcs_profileStrictMonotoneRight hgconv hgzero
      (x := sPlus) (y := sPlus + t) hs (by linarith [htpos]) (by linarith)
      (by rw [hgs]; positivity)
    simpa [hgs] using hstrict
  intro t ht
  have htNonneg : 0 ≤ t := ht.1
  have htSmall : t ≤ ε / 2 := le_trans ht.2 (min_le_left _ _)
  have hballMem : sPlus + t ∈ Metric.ball sPlus ε := by
    rw [Metric.mem_ball]
    rw [Real.dist_eq]
    have hdiff : sPlus + t - sPlus = t := by ring
    rw [hdiff, abs_of_nonneg htNonneg]
    linarith [hε]
  have hupper : g (sPlus + t) < 8 * rtilde := hball hballMem
  have hlower : g sPlus ≤ g (sPlus + t) := by
    apply hmono
    · exact le_of_lt hs
    · change 0 ≤ sPlus + t
      linarith
    · linarith
  rw [hgs] at hlower
  exact ⟨hlower, hupper.le⟩

private theorem simpleAccessArcs_leftStemProfile {g : ℝ → ℝ}
    (hgcont : Continuous g) (hgconv : ConvexOn ℝ Set.univ g)
    (hgnonneg : ∀ x, 0 ≤ g x) (hgzero : g 0 = 0)
    {rstar δ rtilde sOld sMinus : ℝ}
    (hδ : 0 < δ ∧ δ < rstar)
    (hsmall : 0 < rtilde ∧ 100 * rtilde < min rstar δ)
    (hOld : g sOld = 4 * rstar) (hMinus : g sMinus = 4 * rtilde)
    (hOrder : sOld < sMinus ∧ sMinus < 0) :
    ∃ sδ, sOld < sδ ∧ sδ < sMinus ∧ g sδ = 2 * δ ∧
      (∀ s ∈ Set.Icc sδ sMinus,
        4 * rtilde ≤ g s ∧ g s ≤ 2 * δ) ∧
      (∀ s ∈ Set.Icc sOld sδ,
        2 * δ ≤ g s ∧ g s ≤ 4 * rstar) := by
  have hanti := simpleAccessArcs_profileAntitoneLeft hgconv hgnonneg hgzero
  have hsmallδ : 4 * rtilde < 2 * δ := by
    have hrtδ : 100 * rtilde < δ := lt_of_lt_of_le hsmall.2 (min_le_right _ _)
    nlinarith [hsmall.1]
  have hδstar : 2 * δ < 4 * rstar := by nlinarith [hδ.2]
  have hdomain : sOld ≤ sMinus := hOrder.1.le
  have hrange : -2 * δ ∈ Set.Icc (-g sOld) (-g sMinus) := by
    rw [hOld, hMinus]
    constructor <;> linarith
  obtain ⟨sδ, hsδ, hval⟩ := intermediate_value_Icc hdomain
    (continuous_neg.comp hgcont).continuousOn hrange
  change -g sδ = -2 * δ at hval
  have hgδ : g sδ = 2 * δ := by linarith
  have hsOld : sOld < sδ := by
    rcases lt_or_eq_of_le hsδ.1 with hlt | heq
    · exact hlt
    · subst sδ
      rw [hOld] at hgδ
      linarith
  have hsMinus : sδ < sMinus := by
    rcases lt_or_eq_of_le hsδ.2 with hlt | heq
    · exact hlt
    · subst sδ
      rw [hMinus] at hgδ
      linarith
  refine ⟨sδ, hsOld, hsMinus, hgδ, ?_, ?_⟩
  · intro s hs
    have hlow : g sMinus ≤ g s := by
      apply hanti
      · change s ≤ 0
        linarith [hs.2, hOrder.2]
      · change sMinus ≤ 0
        exact hOrder.2.le
      · exact hs.2
    have hupp : g s ≤ g sδ := by
      apply hanti
      · change sδ ≤ 0
        linarith [hsδ.2, hOrder.2]
      · change s ≤ 0
        linarith [hs.2, hOrder.2]
      · exact hs.1
    rw [hMinus] at hlow
    rw [hgδ] at hupp
    exact ⟨hlow, hupp⟩
  · intro s hs
    have hlow : g sδ ≤ g s := by
      apply hanti
      · change s ≤ 0
        linarith [hs.2, hOrder.2]
      · change sδ ≤ 0
        linarith [hsδ.2, hOrder.2]
      · exact hs.2
    have hupp : g s ≤ g sOld := by
      apply hanti
      · change sOld ≤ 0
        linarith [hOrder.1, hOrder.2]
      · change s ≤ 0
        linarith [hs.2, hOrder.2]
      · exact hs.1
    rw [hgδ] at hlow
    rw [hOld] at hupp
    exact ⟨hlow, hupp⟩

private theorem simpleAccessArcs_rightStemProfile {g : ℝ → ℝ}
    (hgcont : Continuous g) (hgconv : ConvexOn ℝ Set.univ g)
    (hgnonneg : ∀ x, 0 ≤ g x) (hgzero : g 0 = 0)
    {rstar δ rtilde sPlus sOld : ℝ}
    (hδ : 0 < δ ∧ δ < rstar)
    (hsmall : 0 < rtilde ∧ 100 * rtilde < min rstar δ)
    (hPlus : g sPlus = 4 * rtilde) (hOld : g sOld = 4 * rstar)
    (hOrder : 0 < sPlus ∧ sPlus < sOld) :
    ∃ sδ, sPlus < sδ ∧ sδ < sOld ∧ g sδ = 2 * δ ∧
      (∀ s ∈ Set.Icc sPlus sδ,
        4 * rtilde ≤ g s ∧ g s ≤ 2 * δ) ∧
      (∀ s ∈ Set.Icc sδ sOld,
        2 * δ ≤ g s ∧ g s ≤ 4 * rstar) := by
  have hmono := simpleAccessArcs_profileMonotoneRight hgconv hgnonneg hgzero
  have hsmallδ : 4 * rtilde < 2 * δ := by
    have hrtδ : 100 * rtilde < δ := lt_of_lt_of_le hsmall.2 (min_le_right _ _)
    nlinarith [hsmall.1]
  have hδstar : 2 * δ < 4 * rstar := by nlinarith [hδ.2]
  have hdomain : sPlus ≤ sOld := hOrder.2.le
  have hrange : 2 * δ ∈ Set.Icc (g sPlus) (g sOld) := by
    rw [hPlus, hOld]
    exact ⟨hsmallδ.le, hδstar.le⟩
  obtain ⟨sδ, hsδ, hgδ⟩ := intermediate_value_Icc hdomain hgcont.continuousOn hrange
  have hsPlus : sPlus < sδ := by
    rcases lt_or_eq_of_le hsδ.1 with hlt | heq
    · exact hlt
    · subst sδ
      rw [hPlus] at hgδ
      linarith
  have hsOld : sδ < sOld := by
    rcases lt_or_eq_of_le hsδ.2 with hlt | heq
    · exact hlt
    · subst sδ
      rw [hOld] at hgδ
      linarith
  refine ⟨sδ, hsPlus, hsOld, hgδ, ?_, ?_⟩
  · intro s hs
    have hlow : g sPlus ≤ g s := by
      apply hmono
      · exact le_of_lt hOrder.1
      · change 0 ≤ s
        linarith [hs.1, hOrder.1]
      · exact hs.1
    have hupp : g s ≤ g sδ := by
      apply hmono
      · change 0 ≤ s
        linarith [hs.1, hOrder.1]
      · change 0 ≤ sδ
        linarith [hsδ.1, hOrder.1]
      · exact hs.2
    rw [hPlus] at hlow
    rw [hgδ] at hupp
    exact ⟨hlow, hupp⟩
  · intro s hs
    have hlow : g sδ ≤ g s := by
      apply hmono
      · change 0 ≤ sδ
        linarith [hsδ.1, hOrder.1]
      · change 0 ≤ s
        linarith [hs.1, hOrder.1]
      · exact hs.1
    have hupp : g s ≤ g sOld := by
      apply hmono
      · change 0 ≤ s
        linarith [hs.1, hOrder.1]
      · change 0 ≤ sOld
        linarith [hOrder.1, hOrder.2]
      · exact hs.2
    rw [hgδ] at hlow
    rw [hOld] at hupp
    exact ⟨hlow, hupp⟩

private theorem simpleAccessArcs_hamContinuous {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU : LocallyLipschitz U) :
    Continuous (GKEK.ham U) := by
  have hUcont : Continuous U := LocallyLipschitz.continuous hU
  unfold GKEK.ham
  have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
    change Continuous (WithLp.fst : GKEK.Phase d → GKEK.Pos d)
    exact WithLp.continuous_fst 2 _ _
  have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
    change Continuous (WithLp.snd : GKEK.Phase d → GKEK.Pos d)
    exact WithLp.continuous_snd 2 _ _
  exact (hUcont.comp hq).add (((continuous_norm.comp hp).pow 2).div_const (2 : ℝ))

private theorem simpleAccessArcs_islandPathConnected {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU : LocallyLipschitz U) (Hstar δ₀ : ℝ)
    (q : GKEK.Pos d) (O : Set (GKEK.Phase d))
    (hO : O = connectedComponentIn {x | GKEK.ham U x < Hstar - δ₀}
      (GKEK.Phase.mk q 0))
    (hq : GKEK.ham U (GKEK.Phase.mk q 0) < Hstar - δ₀) :
    IsPathConnected O := by
  have hlowOpen : IsOpen {x | GKEK.ham U x < Hstar - δ₀} :=
    isOpen_lt (simpleAccessArcs_hamContinuous U hU) continuous_const
  rw [hO]
  exact hlowOpen.connectedComponentIn.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr hq)

private theorem simpleAccessArcs_joinIslandCenter {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU : LocallyLipschitz U) (Hstar δ₀ : ℝ)
    (q : GKEK.Pos d) (O : Set (GKEK.Phase d))
    (hO : O = connectedComponentIn {x | GKEK.ham U x < Hstar - δ₀}
      (GKEK.Phase.mk q 0))
    (hq : GKEK.ham U (GKEK.Phase.mk q 0) < Hstar - δ₀)
    {w : GKEK.Phase d} (hw : w ∈ O) :
    JoinedIn O w (GKEK.Phase.mk q 0) := by
  have hpath := simpleAccessArcs_islandPathConnected U hU Hstar δ₀ q O hO hq
  apply hpath.joinedIn w hw
  rw [hO]
  exact mem_connectedComponentIn hq

private theorem simpleAccessArcs_joinOldFaceToTerminalCenter {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (hU : LocallyLipschitz U) (z : GKEK.Phase d)
    (γ : ℝ) (qa qb : GKEK.Pos d) (n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (a rstar r₀ Hstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (omegaMod : ℝ → ℝ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource hd U γ qa qb z n E P
      Hstar a rstar r₀ IY g G omegaMod)
    (δ₀ δ rtilde sEnd : ℝ) (q : GKEK.Pos d) (O A : Set (GKEK.Phase d)) (lam : ℝ)
    (hA : GKEK.IsTerminal U lam q A)
    (hδ : δ < δ₀) (hrt : 0 < rtilde ∧ 100 * rtilde < δ)
    (hEndFace : (fun c => z + P c) '' ((WithLp.toLp 2) ''
      ({sEnd} ×ˢ closure IY.2)) ⊆ O)
    (hO : O = connectedComponentIn {x | GKEK.ham U x < Hstar - δ₀}
      (GKEK.Phase.mk q 0)) :
    ∃ p : Path (z + P (WithLp.toLp 2 (sEnd, 0))) (GKEK.Phase.mk q 0),
      GKEK.Phase.mk q 0 ∈ interior A ∧
        (∀ t, GKEK.ham U (p t) < Hstar - δ₀) ∧
        ∀ t, GKEK.ham U (p t) ≤ Hstar - rtilde := by
  have hcenter := simpleAccessArcs_islandCenter hd U z γ qa qb n E P a rstar r₀ Hstar
    IY g G omegaMod hGeometry δ₀ sEnd q O A lam hA hEndFace hO
  have hrstar : 0 < rstar := hGeometry.profiles4.2.2.2
  have hGzero : G 0 = 0 := hGeometry.profiles2.2.2.1
  have hZeroY : (0 : EuclideanSpace ℝ (Fin (2 * d - 1))) ∈ IY.2 := by
    rw [hGeometry.profiles5.2.2.1]
    change G 0 < rstar
    rw [hGzero]
    exact hrstar
  have hOldFace : z + P (WithLp.toLp 2 (sEnd, 0)) ∈ O := by
    apply hEndFace
    apply Set.mem_image_of_mem
    apply Set.mem_image_of_mem
    exact ⟨by simp, subset_closure hZeroY⟩
  have hOsub : O ⊆ {x | GKEK.ham U x < Hstar - δ₀} := by
    rw [hO]
    exact connectedComponentIn_subset _ _
  have hcenterLow : GKEK.ham U (GKEK.Phase.mk q 0) < Hstar - δ₀ := by
    rw [hO] at hcenter
    exact connectedComponentIn_subset _ _ hcenter.1
  have hjoined := simpleAccessArcs_joinIslandCenter U hU Hstar δ₀ q O hO
    hcenterLow hOldFace
  refine ⟨hjoined.somePath, hcenter.2, ?_, ?_⟩
  · intro t
    exact hOsub (hjoined.somePath_mem t)
  · intro t
    have htLow := hOsub (hjoined.somePath_mem t)
    have htLow' : GKEK.ham U (hjoined.somePath t) < Hstar - δ := by
      have hδGap : Hstar - δ₀ < Hstar - δ := by linarith
      exact lt_trans htLow hδGap
    nlinarith [hrt.2]

private theorem simpleAccessArcs_lowSublevelEnergyBound
    {d : ℕ} (U : GKEK.Pos d → ℝ) {Hstar δ rtilde : ℝ}
    (hrt : 0 < rtilde) (hδ : 100 * rtilde < δ)
    {x : GKEK.Phase d} (hLow : GKEK.ham U x < Hstar - δ) :
    GKEK.ham U x ≤ Hstar - rtilde := by
  have hrtδ : rtilde < δ := by nlinarith
  linarith

/-- The simple access arcs step in the proof of Lemma (cg:lem:component-access): the whole initial
centerline collar has the source's lower and upper energy margins. -/
theorem simpleAccessArcs_collarEnergy
    {d : ℕ} (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar r₀ : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (omegaMod : ℝ → ℝ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource hd U γ qa qb z n E P
      Hstar a rstar r₀ IY g G omegaMod)
    (rtilde : ℝ) (hrt : 0 < rtilde ∧ 100 * rtilde < rstar)
    {s : ℝ} {y : EuclideanSpace ℝ (Fin (2 * d - 1))}
    (hgs : 4 * rtilde ≤ g s ∧ g s ≤ 8 * rtilde)
    (hGy : G y ≤ rtilde) :
    Hstar - 9 * rtilde ≤ GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) ∧
      GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) ≤ Hstar - 19 * rtilde / 8 := by
  have hrstar : 0 < rstar := hGeometry.profiles4.2.2.2
  have h4r : 4 * rstar < r₀ := hGeometry.profiles5.1
  have hmodulus := hGeometry.profiles5.2.1
  have hmodulus' : ∀ t, 0 ≤ t → t ≤ 4 * rstar → omegaMod t ≤ t / 8 := by
    intro t ht0 ht4
    exact hmodulus t ⟨ht0, ht4⟩
  have hgsStar : g s ≤ 4 * rstar := by
    nlinarith [hrt.1, hrt.2, hgs.2]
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
  have hbound := GKEK.Internal.Assembly.neckEnergy_bounds U g G R omegaMod r₀ rstar Hstar
    hrstar h4r Φ hsplit hR hmodulus'
    (s := s) (y := y)
    (by nlinarith [hrt.1]) hgsStar
    (hGeometry.profiles2.1 y) (by nlinarith [hrt.1, hrt.2, hGy])
  constructor
  · calc
      Hstar - 9 * rtilde ≤ Hstar - 9 * g s / 8 + 7 * G y / 8 := by
        nlinarith [hgs.2, hGeometry.profiles2.1 y]
      _ ≤ GKEK.ham U (Φ (WithLp.toLp 2 (s, y))) := hbound.1
  · calc
      GKEK.ham U (Φ (WithLp.toLp 2 (s, y))) ≤ Hstar - 7 * g s / 8 + 9 * G y / 8 :=
        hbound.2
      _ ≤ Hstar - 19 * rtilde / 8 := by nlinarith [hgs.1, hGy]

private theorem simpleAccessArcs_stemEnergyUpper {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar r₀ : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (omegaMod : ℝ → ℝ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource hd U γ qa qb z n E P
      Hstar a rstar r₀ IY g G omegaMod)
    {rtilde s : ℝ} (hrt : 0 < rtilde)
    (hgs : 4 * rtilde ≤ g s ∧ g s ≤ 4 * rstar) :
    GKEK.ham U (z + P (WithLp.toLp 2 (s, 0))) ≤ Hstar - 7 * g s / 8 ∧
      GKEK.ham U (z + P (WithLp.toLp 2 (s, 0))) ≤ Hstar - rtilde := by
  have hrstar : 0 < rstar := hGeometry.profiles4.2.2.2
  have h4r : 4 * rstar < r₀ := hGeometry.profiles5.1
  have hmodulus := hGeometry.profiles5.2.1
  have hmodulus' : ∀ t, 0 ≤ t → t ≤ 4 * rstar → omegaMod t ≤ t / 8 := by
    intro t ht0 ht4
    exact hmodulus t ⟨ht0, ht4⟩
  have hGzero : G 0 = 0 := hGeometry.profiles2.2.2.1
  have hGzeroNonneg : 0 ≤ G 0 := hGeometry.profiles2.1 0
  have hGzeroStar : G 0 ≤ rstar := by rw [hGzero]; exact hrstar.le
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
  have hgsNonneg : 0 ≤ g s := by nlinarith [hgs.1]
  have hgsR₀ : g s ≤ 4 * rstar := hgs.2
  have hbound := GKEK.Internal.Assembly.neckEnergy_bounds U g G R omegaMod
    r₀ rstar Hstar hrstar h4r Φ hsplit hR hmodulus'
    (s := s) (y := 0) hgsNonneg hgsR₀ hGzeroNonneg hGzeroStar
  have hNeck : GKEK.ham U (z + P (WithLp.toLp 2 (s, 0))) ≤ Hstar - 7 * g s / 8 := by
    simpa [Φ, hGzero] using hbound.2
  refine ⟨hNeck, ?_⟩
  calc
    GKEK.ham U (z + P (WithLp.toLp 2 (s, 0))) ≤
        Hstar - 7 * g s / 8 := hNeck
    _ ≤ Hstar - rtilde := by nlinarith [hgs.1]

private theorem simpleAccessArcs_straightPoint_not_smallBridgeClosure {d : ℕ}
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (rtilde s : ℝ)
    (hProfiles : ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ G ∧
      (∀ s, 0 ≤ g s) ∧ (∀ y, 0 ≤ G y) ∧ g 0 = 0 ∧ G 0 = 0)
    (hgs : 4 * rtilde < g s) :
    z + P (WithLp.toLp 2 (s, 0)) ∉
      closure ((fun c => z + P c) '' ((WithLp.toLp 2) ''
        ({s | g s < 4 * rtilde} ×ˢ {y | G y < rtilde}))) := by
  let coord : GKEK.Phase d → ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) :=
    fun x => WithLp.ofLp (P.symm (x - z))
  have hcoord : Continuous coord := by fun_prop
  have hgcont : Continuous g := continuousOn_univ.mp
    (hProfiles.1.continuousOn isOpen_univ)
  have hGcont : Continuous G := continuousOn_univ.mp
    (hProfiles.2.1.continuousOn isOpen_univ)
  have hcoordG : Continuous (fun x => g (coord x).1) :=
    hgcont.comp (continuous_fst.comp hcoord)
  have hcoordY : Continuous (fun x => G (coord x).2) :=
    hGcont.comp (continuous_snd.comp hcoord)
  let C : Set (GKEK.Phase d) :=
    {x | g (coord x).1 ≤ 4 * rtilde ∧ G (coord x).2 ≤ rtilde}
  have hCclosed : IsClosed C := by
    change IsClosed {x | g (coord x).1 ≤ 4 * rtilde ∧
      G (coord x).2 ≤ rtilde}
    exact (isClosed_le hcoordG continuous_const).inter
      (isClosed_le hcoordY continuous_const)
  let Nsmall : Set (GKEK.Phase d) :=
    (fun c => z + P c) '' ((WithLp.toLp 2) ''
      ({s | g s < 4 * rtilde} ×ˢ {y | G y < rtilde}))
  have hNsmallC : Nsmall ⊆ C := by
    rintro x ⟨c, hc, rfl⟩
    rcases hc with ⟨p, hp, hpc⟩
    rcases p with ⟨s', y'⟩
    rcases hp with ⟨hs', hy'⟩
    cases hpc
    simpa [C, coord] using And.intro (le_of_lt hs') (le_of_lt hy')
  have hclosureC : closure Nsmall ⊆ C := closure_minimal hNsmallC hCclosed
  have hcoordPoint : coord (z + P (WithLp.toLp 2 (s, 0))) = (s, 0) := by
    apply Prod.ext
    · simp [coord]
    · simp [coord]
  intro hmem
  have hC := hclosureC hmem
  have hbound : g s ≤ 4 * rtilde := by
    simpa [hcoordPoint] using hC.1
  linarith

private theorem simpleAccessArcs_lowSublevelDisjointSmallBridgeClosure {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar r₀ : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (omegaMod : ℝ → ℝ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource hd U γ qa qb z n E P
      Hstar a rstar r₀ IY g G omegaMod)
    (rtilde δ : ℝ) (hsmall : 0 < rtilde ∧ 100 * rtilde < min rstar δ) :
    Disjoint
      (closure ((fun c => z + P c) '' ((WithLp.toLp 2) ''
        ({s | g s < 4 * rtilde} ×ˢ {y | G y < rtilde}))))
      {x | GKEK.ham U x < Hstar - δ} := by
  rcases hGeometry.profiles1 with ⟨hr₀, hgconv, hGconv, hgnonneg⟩
  rcases hGeometry.profiles2 with ⟨hGnonneg, hgzero, hGzero, hgbounded⟩
  rcases hGeometry.profiles3 with ⟨hGBounded, hH, hωmono, hωnonneg⟩
  rcases hGeometry.profiles4 with ⟨hωzero, hωlimit, hsplitBound, hrspos⟩
  rcases hGeometry.profiles5 with ⟨h4rs, hωsmall, hBridge, hGlobal⟩
  have hrtltstar : rtilde < rstar := by
    have h100 : 100 * rtilde < rstar := lt_of_lt_of_le hsmall.2 (min_le_left _ _)
    nlinarith [hsmall.1]
  let coord : GKEK.Phase d → ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) :=
    fun x => WithLp.ofLp (P.symm (x - z))
  let Nsmall : Set (GKEK.Phase d) :=
    (fun c => z + P c) '' ((WithLp.toLp 2) ''
      ({s | g s < 4 * rtilde} ×ˢ {y | G y < rtilde}))
  let C : Set (GKEK.Phase d) :=
    {x | g (coord x).1 ≤ 4 * rtilde ∧ G (coord x).2 ≤ rtilde}
  have hgcont : Continuous g := continuousOn_univ.mp (hgconv.continuousOn isOpen_univ)
  have hGcont : Continuous G := continuousOn_univ.mp (hGconv.continuousOn isOpen_univ)
  have hcoord : Continuous coord := by fun_prop
  have hcoordG : Continuous (fun x => g (coord x).1) :=
    hgcont.comp (continuous_fst.comp hcoord)
  have hcoordY : Continuous (fun x => G (coord x).2) :=
    hGcont.comp (continuous_snd.comp hcoord)
  have hCclosed : IsClosed C := by
    change IsClosed {x | g (coord x).1 ≤ 4 * rtilde ∧ G (coord x).2 ≤ rtilde}
    exact (isClosed_le hcoordG continuous_const).inter
      (isClosed_le hcoordY continuous_const)
  have hNsmallC : Nsmall ⊆ C := by
    rintro x ⟨c, hc, rfl⟩
    rcases hc with ⟨p, hp, rfl⟩
    rcases p with ⟨s, y⟩
    rcases hp with ⟨hs, hy⟩
    simpa [C, coord] using And.intro (le_of_lt hs) (le_of_lt hy)
  have hclosureC : closure Nsmall ⊆ C := closure_minimal hNsmallC hCclosed
  let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y =>
    GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hstar - g s + G y)
  have hsplit : ∀ s y, g s < r₀ → G y < r₀ →
      GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) = Hstar - g s + G y + R s y := by
    intro s y _ _
    dsimp [R]
    ring
  have hR : ∀ s y, g s < r₀ → G y < r₀ →
      |R s y| ≤ omegaMod (g s) + omegaMod (G y) := by
    intro s y hs hy
    simpa [R] using hsplitBound s y hs hy
  have hmodulus : ∀ t, 0 ≤ t → t ≤ 4 * rstar → omegaMod t ≤ t / 8 := by
    intro t ht0 ht
    exact hωsmall t ⟨ht0, ht⟩
  have hneck : ∀ s y, g s ≤ 4 * rtilde → G y ≤ rtilde →
      Hstar - 9 * g s / 8 + 7 * G y / 8 ≤
        GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) := by
    intro s y hgs hGy
    have hgs0 : 0 ≤ g s := hgnonneg s
    have hGy0 : 0 ≤ G y := hGnonneg y
    have hgsStar : g s ≤ 4 * rstar := by nlinarith [hsmall.1, hsmall.2]
    have hGyStar : G y ≤ rstar := le_trans hGy hrtltstar.le
    exact (GKEK.Internal.Assembly.neckEnergy_bounds U g G R omegaMod r₀ rstar
      Hstar hrspos h4rs (fun c => z + P c) hsplit hR hmodulus
      hgs0 hgsStar hGy0 hGyStar).1
  rw [Set.disjoint_left]
  intro x hx hlow
  have hxC := hclosureC hx
  let u := coord x
  let s := u.1
  let y := u.2
  have hgs : g s ≤ 4 * rtilde := by simpa [C, u, s, coord] using hxC.1
  have hGy : G y ≤ rtilde := by simpa [C, u, y, coord] using hxC.2
  have hxrepr : x = z + P (WithLp.toLp 2 (s, y)) := by
    dsimp [s, y, u, coord]
    calc
      x = z + (x - z) := by abel
      _ = z + P (P.symm (x - z)) := by rw [P.apply_symm_apply]
      _ = z + P (WithLp.toLp 2 (WithLp.ofLp (P.symm (x - z)))) := by simp
  have henergy := hneck s y hgs hGy
  have hlower : Hstar - 9 * rtilde / 2 ≤ GKEK.ham U x := by
    rw [hxrepr]
    calc
      Hstar - 9 * rtilde / 2 ≤ Hstar - 9 * g s / 8 + 7 * G y / 8 := by
        nlinarith [hgs, hGnonneg y]
      _ ≤ GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) := henergy
  have hgap : Hstar - 9 * rtilde / 2 > Hstar - δ := by
    have hscale : 100 * rtilde < δ := lt_of_lt_of_le hsmall.2 (min_le_right _ _)
    nlinarith [hsmall.1]
  change GKEK.ham U x < Hstar - δ at hlow
  linarith

private theorem simpleAccessArcs_joinedIn_avoidsClosedSet
    {X : Type*} [TopologicalSpace X] {Ω K : Set X} {x y : X}
    (hDisjoint : Disjoint Ω K) (hPath : JoinedIn Ω x y) :
    ∀ t, hPath.somePath t ∉ K := by
  rw [Set.disjoint_left] at hDisjoint
  intro t ht
  exact hDisjoint (hPath.somePath_mem t) ht

private theorem simpleAccessArcs_joinedIn_mono
    {X : Type*} [TopologicalSpace X] {Ω Ω' : Set X} {x y : X}
    (hSub : Ω ⊆ Ω') (hPath : JoinedIn Ω x y) : JoinedIn Ω' x y := by
  refine ⟨hPath.somePath, ?_⟩
  intro t
  exact hSub (hPath.somePath_mem t)

private theorem simpleAccessArcs_joinedIn_avoidClosedSet_toDiff
    {X : Type*} [TopologicalSpace X] {Ω K : Set X} {x y : X}
    (hDisjoint : Disjoint Ω K) (hPath : JoinedIn Ω x y) :
    JoinedIn (Ω \ K) x y := by
  rw [Set.disjoint_left] at hDisjoint
  refine ⟨hPath.somePath, ?_⟩
  intro t
  refine ⟨hPath.somePath_mem t, ?_⟩
  intro htK
  exact hDisjoint (hPath.somePath_mem t) htK

private theorem simpleAccessArcs_openLowBridgeComplement {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU : LocallyLipschitz U) (Hstar δ : ℝ)
    (K : Set (GKEK.Phase d)) (hK : IsClosed K) :
    IsOpen ({x | GKEK.ham U x < Hstar - δ} \ K) := by
  have hham : Continuous (GKEK.ham U) := simpleAccessArcs_hamContinuous U hU
  have hLow : IsOpen {x | GKEK.ham U x < Hstar - δ} :=
    isOpen_lt hham continuous_const
  exact hLow.inter hK.isOpen_compl

private theorem simpleAccessArcs_leftStemPrefix {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar r₀ : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (omegaMod : ℝ → ℝ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource hd U γ qa qb z n E P
      Hstar a rstar r₀ IY g G omegaMod)
    (δ rtilde : ℝ) (hsmall : 0 < rtilde ∧ 100 * rtilde < min rstar δ)
    (hProfiles : ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ G ∧
      (∀ s, 0 ≤ g s) ∧ (∀ y, 0 ≤ G y) ∧ g 0 = 0 ∧ G 0 = 0)
    (sOld sMinus : ℝ) (hδ : 0 < δ ∧ δ < rstar)
    (hOld : g sOld = 4 * rstar)
    (hEndpoints : sOld < sMinus ∧ sMinus < 0 ∧ g sMinus = 4 * rtilde) :
    ∃ τ κ : ℝ, 0 < τ ∧ τ < 1 ∧ 0 < κ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) τ,
        4 * rtilde ≤ g (sMinus - κ * t) ∧ g (sMinus - κ * t) ≤ 2 * δ ∧
          GKEK.ham U (z + P (WithLp.toLp 2 (sMinus - κ * t, 0))) ≤
            Hstar - rtilde) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) τ,
        z + P (WithLp.toLp 2 (sMinus - κ * t, 0)) ∉
          closure ((fun c => z + P c) '' ((WithLp.toLp 2) ''
            ({s | g s < 4 * rtilde} ×ˢ {y | G y < rtilde})))) ∧
      g (sMinus - κ * τ) = 2 * δ := by
  have hProfiles' := hProfiles
  rcases hProfiles with ⟨hgconv, hGconv, hgnonneg, hGnonneg, hgzero, hGzero⟩
  have hgcont : Continuous g := continuousOn_univ.mp
    (hgconv.continuousOn isOpen_univ)
  rcases simpleAccessArcs_leftStemProfile hgcont hgconv hgnonneg hgzero hδ hsmall
      hOld hEndpoints.2.2 ⟨hEndpoints.1, hEndpoints.2.1⟩ with
    ⟨sδ, hsOld, hsMinus, hgδ, hinner, houter⟩
  let τ : ℝ := 1 / 2
  let κ : ℝ := 2 * (sMinus - sδ)
  have hτpos : 0 < τ := by norm_num [τ]
  have hτlt : τ < 1 := by norm_num [τ]
  have hκpos : 0 < κ := by dsimp [κ]; nlinarith
  have hcoords : ∀ t ∈ Set.Icc (0 : ℝ) τ,
      sδ ≤ sMinus - κ * t ∧ sMinus - κ * t ≤ sMinus := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht2 : 2 * t ≤ 1 := by norm_num [τ] at ht ⊢; linarith
    have hdiff : 0 ≤ sMinus - sδ := by linarith
    have hmul : κ * t ≤ sMinus - sδ := by
      calc
        κ * t = (2 * t) * (sMinus - sδ) := by dsimp [κ]; ring
        _ ≤ 1 * (sMinus - sδ) := mul_le_mul_of_nonneg_right ht2 hdiff
        _ = sMinus - sδ := one_mul _
    constructor <;> dsimp [κ] <;> nlinarith [hκpos, ht0]
  refine ⟨τ, κ, hτpos, hτlt, hκpos, ?_, ?_, ?_⟩
  · intro t ht
    have hs := hcoords t ht
    have hprof := hinner (sMinus - κ * t) ⟨hs.1, hs.2⟩
    have hUpper : g (sMinus - κ * t) ≤ 4 * rstar := by
      linarith [hprof.2, hδ.2]
    have hEnergy := simpleAccessArcs_stemEnergyUpper hd U γ qa qb z n E P Hstar
      a rstar r₀ IY g G omegaMod hGeometry hsmall.1 ⟨hprof.1, hUpper⟩
    exact ⟨hprof.1, hprof.2, hEnergy.2⟩
  · intro t ht
    have htpos : 0 < t := ht.1
    have hs : sMinus - κ * t < sMinus := by nlinarith [hκpos, htpos]
    have hsneg : sMinus - κ * t < 0 := lt_trans hs hEndpoints.2.1
    have hstrict := simpleAccessArcs_profileStrictAntitoneLeft hgconv hgzero
      (x := sMinus - κ * t) (y := sMinus) hsneg hs hEndpoints.2.1
      (by rw [hEndpoints.2.2]; nlinarith [hsmall.1])
    exact simpleAccessArcs_straightPoint_not_smallBridgeClosure z P g G rtilde
      (sMinus - κ * t) hProfiles' (by simpa [hEndpoints.2.2] using hstrict)
  · have hhalf : κ * τ = sMinus - sδ := by dsimp [κ, τ]; ring
    rw [hhalf]
    calc
      g (sMinus - (sMinus - sδ)) = g sδ := by congr 1; ring
      _ = 2 * δ := hgδ

private theorem simpleAccessArcs_rightStemPrefix {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar r₀ : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (omegaMod : ℝ → ℝ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource hd U γ qa qb z n E P
      Hstar a rstar r₀ IY g G omegaMod)
    (δ rtilde : ℝ) (hsmall : 0 < rtilde ∧ 100 * rtilde < min rstar δ)
    (hProfiles : ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ G ∧
      (∀ s, 0 ≤ g s) ∧ (∀ y, 0 ≤ G y) ∧ g 0 = 0 ∧ G 0 = 0)
    (sPlus sOld : ℝ) (hδ : 0 < δ ∧ δ < rstar)
    (hOld : g sOld = 4 * rstar)
    (hEndpoints : 0 < sPlus ∧ sPlus < sOld ∧ g sPlus = 4 * rtilde) :
    ∃ τ κ : ℝ, 0 < τ ∧ τ < 1 ∧ 0 < κ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) τ,
        4 * rtilde ≤ g (sPlus + κ * t) ∧ g (sPlus + κ * t) ≤ 2 * δ ∧
          GKEK.ham U (z + P (WithLp.toLp 2 (sPlus + κ * t, 0))) ≤
            Hstar - rtilde) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) τ,
        z + P (WithLp.toLp 2 (sPlus + κ * t, 0)) ∉
          closure ((fun c => z + P c) '' ((WithLp.toLp 2) ''
            ({s | g s < 4 * rtilde} ×ˢ {y | G y < rtilde})))) ∧
      g (sPlus + κ * τ) = 2 * δ := by
  have hProfiles' := hProfiles
  rcases hProfiles with ⟨hgconv, hGconv, hgnonneg, hGnonneg, hgzero, hGzero⟩
  have hgcont : Continuous g := continuousOn_univ.mp
    (hgconv.continuousOn isOpen_univ)
  rcases simpleAccessArcs_rightStemProfile hgcont hgconv hgnonneg hgzero hδ hsmall
      hEndpoints.2.2 hOld ⟨hEndpoints.1, hEndpoints.2.1⟩ with
    ⟨sδ, hsPlus, hsOld, hgδ, hinner, houter⟩
  let τ : ℝ := 1 / 2
  let κ : ℝ := 2 * (sδ - sPlus)
  have hτpos : 0 < τ := by norm_num [τ]
  have hτlt : τ < 1 := by norm_num [τ]
  have hκpos : 0 < κ := by dsimp [κ]; nlinarith
  have hcoords : ∀ t ∈ Set.Icc (0 : ℝ) τ,
      sPlus ≤ sPlus + κ * t ∧ sPlus + κ * t ≤ sδ := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht2 : 2 * t ≤ 1 := by norm_num [τ] at ht ⊢; linarith
    have hdiff : 0 ≤ sδ - sPlus := by linarith
    have hmul : κ * t ≤ sδ - sPlus := by
      calc
        κ * t = (2 * t) * (sδ - sPlus) := by dsimp [κ]; ring
        _ ≤ 1 * (sδ - sPlus) := mul_le_mul_of_nonneg_right ht2 hdiff
        _ = sδ - sPlus := one_mul _
    constructor <;> dsimp [κ] <;> nlinarith [hκpos, ht0]
  refine ⟨τ, κ, hτpos, hτlt, hκpos, ?_, ?_, ?_⟩
  · intro t ht
    have hs := hcoords t ht
    have hprof := hinner (sPlus + κ * t) ⟨hs.1, hs.2⟩
    have hUpper : g (sPlus + κ * t) ≤ 4 * rstar := by
      linarith [hprof.2, hδ.2]
    have hEnergy := simpleAccessArcs_stemEnergyUpper hd U γ qa qb z n E P Hstar
      a rstar r₀ IY g G omegaMod hGeometry hsmall.1 ⟨hprof.1, hUpper⟩
    exact ⟨hprof.1, hprof.2, hEnergy.2⟩
  · intro t ht
    have htpos : 0 < t := ht.1
    have hs : sPlus < sPlus + κ * t := by nlinarith [hκpos, htpos]
    have hspos : 0 < sPlus + κ * t := lt_trans hEndpoints.1 hs
    have hstrict := simpleAccessArcs_profileStrictMonotoneRight hgconv hgzero
      (x := sPlus) (y := sPlus + κ * t) hEndpoints.1 hs hspos
      (by rw [hEndpoints.2.2]; nlinarith [hsmall.1])
    exact simpleAccessArcs_straightPoint_not_smallBridgeClosure z P g G rtilde
      (sPlus + κ * t) hProfiles' (by simpa [hEndpoints.2.2] using hstrict)
  · have hhalf : κ * τ = sδ - sPlus := by dsimp [κ, τ]; ring
    rw [hhalf]
    calc
      g (sPlus + (sδ - sPlus)) = g sδ := by congr 1; ring
      _ = 2 * δ := hgδ

private theorem simpleAccessArcs_leftTailJoinedIn {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (hU : LocallyLipschitz U) (z : GKEK.Phase d)
    (γ : ℝ) (qa qb : GKEK.Pos d) (n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar r₀ : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (omegaMod : ℝ → ℝ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource hd U γ qa qb z n E P
      Hstar a rstar r₀ IY g G omegaMod)
    (δ₀ δ rtilde : ℝ) (hδ : 0 < δ ∧ δ < rstar)
    (hδ₀ : δ < δ₀) (hsmall : 0 < rtilde ∧ 100 * rtilde < min rstar δ)
    (hProfiles : ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ G ∧
      (∀ s, 0 ≤ g s) ∧ (∀ y, 0 ≤ G y) ∧ g 0 = 0 ∧ G 0 = 0)
    (sOld sMinus : ℝ) (hOld : g sOld = 4 * rstar)
    (hEndpoints : sOld < sMinus ∧ sMinus < 0 ∧ g sMinus = 4 * rtilde)
    (q : GKEK.Pos d) (A O : Set (GKEK.Phase d)) (lam : ℝ)
    (hA : GKEK.IsTerminal U lam q A)
    (hEndFace : (fun c => z + P c) '' ((WithLp.toLp 2) ''
      ({sOld} ×ˢ closure IY.2)) ⊆ O)
    (hO : O = connectedComponentIn {x | GKEK.ham U x < Hstar - δ₀}
      (GKEK.Phase.mk q 0)) :
    ∃ sδ, sOld < sδ ∧ sδ < sMinus ∧ g sδ = 2 * δ ∧
      JoinedIn {x | GKEK.ham U x < Hstar - δ}
        (z + P (WithLp.toLp 2 (sδ, 0)))
        (z + P (WithLp.toLp 2 (sOld, 0))) ∧
      JoinedIn {x | GKEK.ham U x < Hstar - δ}
        (z + P (WithLp.toLp 2 (sOld, 0))) (GKEK.Phase.mk q 0) ∧
      GKEK.Phase.mk q 0 ∈ interior A := by
  have hProfiles' := hProfiles
  rcases hProfiles with ⟨hgconv, hGconv, hgnonneg, hGnonneg, hgzero, hGzero⟩
  have hgcont : Continuous g := continuousOn_univ.mp
    (hgconv.continuousOn isOpen_univ)
  rcases simpleAccessArcs_leftStemProfile hgcont hgconv hgnonneg hgzero hδ hsmall
      hOld hEndpoints.2.2 ⟨hEndpoints.1, hEndpoints.2.1⟩ with
    ⟨sδ, hsOld, hsMinus, hgδ, _hinner, houter⟩
  have h4rt : 4 * rtilde ≤ 2 * δ := by
    have hrtδ : 100 * rtilde < δ := lt_of_lt_of_le hsmall.2 (min_le_right _ _)
    nlinarith [hsmall.1]
  let sAxis : ℝ → ℝ := fun t => (1 - t) * sδ + t * sOld
  let sigma : ℝ → GKEK.Phase d := fun t =>
    z + P (WithLp.toLp 2 (sAxis t, 0))
  have hsigmaCont : ContinuousOn sigma (Set.Icc (0 : ℝ) 1) := by
    fun_prop
  have hsigma0 : sigma 0 = z + P (WithLp.toLp 2 (sδ, 0)) := by
    simp [sigma, sAxis]
  have hsigma1 : sigma 1 = z + P (WithLp.toLp 2 (sOld, 0)) := by
    simp [sigma, sAxis]
  have hlineRange : sigma '' Set.Icc (0 : ℝ) 1 ⊆
      {x | GKEK.ham U x < Hstar - δ} := by
    rintro x ⟨t, ht, rfl⟩
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hgap : 0 ≤ sδ - sOld := by linarith
    have hAxis : sAxis t ∈ Set.Icc sOld sδ := by
      dsimp [sAxis]
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr ht1) hgap]
      · nlinarith [mul_nonneg ht0 hgap]
    have hprof := houter (sAxis t) hAxis
    have hEnergy := simpleAccessArcs_stemEnergyUpper hd U γ qa qb z n E P
      Hstar a rstar r₀ IY g G omegaMod hGeometry hsmall.1
      ⟨le_trans h4rt hprof.1, hprof.2⟩
    change GKEK.ham U (z + P (WithLp.toLp 2 (sAxis t, 0))) < Hstar - δ
    exact lt_of_le_of_lt hEnergy.1 (by nlinarith [hδ.1, hprof.1])
  have hline : JoinedIn {x | GKEK.ham U x < Hstar - δ}
      (z + P (WithLp.toLp 2 (sδ, 0))) (z + P (WithLp.toLp 2 (sOld, 0))) :=
    JoinedIn.ofLine hsigmaCont hsigma0 hsigma1 hlineRange
  rcases simpleAccessArcs_joinOldFaceToTerminalCenter hd U hU z γ qa qb n E P
      a rstar r₀ Hstar IY g G omegaMod hGeometry δ₀ δ rtilde sOld q O A lam hA
      hδ₀ ⟨hsmall.1, lt_of_lt_of_le hsmall.2 (min_le_right _ _)⟩ hEndFace hO with
    ⟨pOld, hcenterInterior, hpOldδ₀, _hpOldBound⟩
  have hOldLow : JoinedIn {x | GKEK.ham U x < Hstar - δ}
      (z + P (WithLp.toLp 2 (sOld, 0))) (GKEK.Phase.mk q 0) := by
    refine ⟨pOld, ?_⟩
    intro t
    have ht := hpOldδ₀ t
    exact lt_trans ht (by linarith [hδ₀])
  exact ⟨sδ, hsOld, hsMinus, hgδ, hline, hOldLow, hcenterInterior⟩

private theorem simpleAccessArcs_rightTailJoinedIn {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (hU : LocallyLipschitz U) (z : GKEK.Phase d)
    (γ : ℝ) (qa qb : GKEK.Pos d) (n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar r₀ : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (omegaMod : ℝ → ℝ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource hd U γ qa qb z n E P
      Hstar a rstar r₀ IY g G omegaMod)
    (δ₀ δ rtilde : ℝ) (hδ : 0 < δ ∧ δ < rstar)
    (hδ₀ : δ < δ₀) (hsmall : 0 < rtilde ∧ 100 * rtilde < min rstar δ)
    (hProfiles : ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ G ∧
      (∀ s, 0 ≤ g s) ∧ (∀ y, 0 ≤ G y) ∧ g 0 = 0 ∧ G 0 = 0)
    (sPlus sOld : ℝ) (hOld : g sOld = 4 * rstar)
    (hEndpoints : 0 < sPlus ∧ sPlus < sOld ∧ g sPlus = 4 * rtilde)
    (q : GKEK.Pos d) (B O : Set (GKEK.Phase d)) (lam : ℝ)
    (hB : GKEK.IsTerminal U lam q B)
    (hEndFace : (fun c => z + P c) '' ((WithLp.toLp 2) ''
      ({sOld} ×ˢ closure IY.2)) ⊆ O)
    (hO : O = connectedComponentIn {x | GKEK.ham U x < Hstar - δ₀}
      (GKEK.Phase.mk q 0)) :
    ∃ sδ, sPlus < sδ ∧ sδ < sOld ∧ g sδ = 2 * δ ∧
      JoinedIn {x | GKEK.ham U x < Hstar - δ}
        (z + P (WithLp.toLp 2 (sδ, 0)))
        (z + P (WithLp.toLp 2 (sOld, 0))) ∧
      JoinedIn {x | GKEK.ham U x < Hstar - δ}
        (z + P (WithLp.toLp 2 (sOld, 0))) (GKEK.Phase.mk q 0) ∧
      GKEK.Phase.mk q 0 ∈ interior B := by
  have hProfiles' := hProfiles
  rcases hProfiles with ⟨hgconv, hGconv, hgnonneg, hGnonneg, hgzero, hGzero⟩
  have hgcont : Continuous g := continuousOn_univ.mp
    (hgconv.continuousOn isOpen_univ)
  rcases simpleAccessArcs_rightStemProfile hgcont hgconv hgnonneg hgzero hδ hsmall
      hEndpoints.2.2 hOld ⟨hEndpoints.1, hEndpoints.2.1⟩ with
    ⟨sδ, hsPlus, hsOld, hgδ, _hinner, houter⟩
  have h4rt : 4 * rtilde ≤ 2 * δ := by
    have hrtδ : 100 * rtilde < δ := lt_of_lt_of_le hsmall.2 (min_le_right _ _)
    nlinarith [hsmall.1]
  let sAxis : ℝ → ℝ := fun t => (1 - t) * sδ + t * sOld
  let sigma : ℝ → GKEK.Phase d := fun t =>
    z + P (WithLp.toLp 2 (sAxis t, 0))
  have hsigmaCont : ContinuousOn sigma (Set.Icc (0 : ℝ) 1) := by
    fun_prop
  have hsigma0 : sigma 0 = z + P (WithLp.toLp 2 (sδ, 0)) := by
    simp [sigma, sAxis]
  have hsigma1 : sigma 1 = z + P (WithLp.toLp 2 (sOld, 0)) := by
    simp [sigma, sAxis]
  have hlineRange : sigma '' Set.Icc (0 : ℝ) 1 ⊆
      {x | GKEK.ham U x < Hstar - δ} := by
    rintro x ⟨t, ht, rfl⟩
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hgap : 0 ≤ sOld - sδ := by linarith
    have hAxis : sAxis t ∈ Set.Icc sδ sOld := by
      dsimp [sAxis]
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr ht1) hgap]
      · nlinarith [mul_nonneg ht0 hgap]
    have hprof := houter (sAxis t) hAxis
    have hEnergy := simpleAccessArcs_stemEnergyUpper hd U γ qa qb z n E P
      Hstar a rstar r₀ IY g G omegaMod hGeometry hsmall.1
      ⟨le_trans h4rt hprof.1, hprof.2⟩
    change GKEK.ham U (z + P (WithLp.toLp 2 (sAxis t, 0))) < Hstar - δ
    exact lt_of_le_of_lt hEnergy.1 (by nlinarith [hδ.1, hprof.1])
  have hline : JoinedIn {x | GKEK.ham U x < Hstar - δ}
      (z + P (WithLp.toLp 2 (sδ, 0))) (z + P (WithLp.toLp 2 (sOld, 0))) :=
    JoinedIn.ofLine hsigmaCont hsigma0 hsigma1 hlineRange
  rcases simpleAccessArcs_joinOldFaceToTerminalCenter hd U hU z γ qa qb n E P
      a rstar r₀ Hstar IY g G omegaMod hGeometry δ₀ δ rtilde sOld q O B lam hB
      hδ₀ ⟨hsmall.1, lt_of_lt_of_le hsmall.2 (min_le_right _ _)⟩ hEndFace hO with
    ⟨pOld, hcenterInterior, hpOldδ₀, _hpOldBound⟩
  have hOldLow : JoinedIn {x | GKEK.ham U x < Hstar - δ}
      (z + P (WithLp.toLp 2 (sOld, 0))) (GKEK.Phase.mk q 0) := by
    refine ⟨pOld, ?_⟩
    intro t
    have ht := hpOldδ₀ t
    exact lt_trans ht (by linarith [hδ₀])
  exact ⟨sδ, hsPlus, hsOld, hgδ, hline, hOldLow, hcenterInterior⟩

private theorem simpleAccessArcs_straightCollarEnergy {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar r₀ : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (omegaMod : ℝ → ℝ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource hd U γ qa qb z n E P
      Hstar a rstar r₀ IY g G omegaMod)
    (δ rtilde : ℝ) (hsmall : 0 < rtilde ∧ 100 * rtilde < min rstar δ)
    (hProfiles : ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ G ∧
      (∀ s, 0 ≤ g s) ∧ (∀ y, 0 ≤ G y) ∧ g 0 = 0 ∧ G 0 = 0)
    (sMinus sPlus : ℝ)
    (hEndpoints : sMinus < 0 ∧ 0 < sPlus ∧
      g sMinus = 4 * rtilde ∧ g sPlus = 4 * rtilde) :
    ∃ τminus τplus : ℝ,
      0 < τminus ∧ τminus < 1 ∧ 0 < τplus ∧ τplus < 1 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) τminus,
        Hstar - 9 * rtilde ≤
            GKEK.ham U (z + P (WithLp.toLp 2 (sMinus - t, 0))) ∧
          GKEK.ham U (z + P (WithLp.toLp 2 (sMinus - t, 0))) ≤
            Hstar - 19 * rtilde / 8) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) τplus,
        Hstar - 9 * rtilde ≤
            GKEK.ham U (z + P (WithLp.toLp 2 (sPlus + t, 0))) ∧
          GKEK.ham U (z + P (WithLp.toLp 2 (sPlus + t, 0))) ≤
            Hstar - 19 * rtilde / 8) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) τminus,
        z + P (WithLp.toLp 2 (sMinus - t, 0)) ∉
          closure ((fun c => z + P c) '' ((WithLp.toLp 2) ''
            ({s | g s < 4 * rtilde} ×ˢ {y | G y < rtilde})))) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) τplus,
        z + P (WithLp.toLp 2 (sPlus + t, 0)) ∉
          closure ((fun c => z + P c) '' ((WithLp.toLp 2) ''
            ({s | g s < 4 * rtilde} ×ˢ {y | G y < rtilde})))) := by
  have hProfiles' := hProfiles
  rcases hProfiles with ⟨hgconv, hGconv, hgnonneg, hGnonneg, hgzero, hGzero⟩
  rcases hEndpoints with ⟨hsminus, hsplus, hgsminus, hgsplus⟩
  have hgcont : Continuous g := continuousOn_univ.mp
    (hgconv.continuousOn isOpen_univ)
  rcases simpleAccessArcs_leftInitialProfileCollar hgcont hgconv hgnonneg hgzero
      hsmall.1 hsminus hgsminus with
    ⟨τminus, hτminusPos, hτminusLt, hleftStrict, hleft⟩
  rcases simpleAccessArcs_rightInitialProfileCollar hgcont hgconv hgnonneg hgzero
      hsmall.1 hsplus hgsplus with
    ⟨τplus, hτplusPos, hτplusLt, hrightStrict, hright⟩
  have hscale : 100 * rtilde < rstar :=
    lt_of_lt_of_le hsmall.2 (min_le_left _ _)
  have hGzero_le : G 0 ≤ rtilde := by rw [hGzero]; linarith [hsmall.1]
  refine ⟨τminus, τplus, hτminusPos, hτminusLt, hτplusPos, hτplusLt,
    ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact simpleAccessArcs_collarEnergy hd U γ qa qb z n E P Hstar a rstar r₀ IY
      g G omegaMod hGeometry rtilde ⟨hsmall.1, hscale⟩ (hleft t ht) hGzero_le
  · intro t ht
    exact simpleAccessArcs_collarEnergy hd U γ qa qb z n E P Hstar a rstar r₀ IY
      g G omegaMod hGeometry rtilde ⟨hsmall.1, hscale⟩ (hright t ht) hGzero_le
  · intro t ht
    exact simpleAccessArcs_straightPoint_not_smallBridgeClosure z P g G rtilde
      (sMinus - t) hProfiles' (hleftStrict t ht)
  · intro t ht
    exact simpleAccessArcs_straightPoint_not_smallBridgeClosure z P g G rtilde
      (sPlus + t) hProfiles' (hrightStrict t ht)

private theorem simpleAccessArcs_lowSublevelDisjointWideCollarClosure {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar r₀ : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (omegaMod : ℝ → ℝ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource hd U γ qa qb z n E P
      Hstar a rstar r₀ IY g G omegaMod)
    (δ rtilde : ℝ) (hsmall : 0 < rtilde ∧ 100 * rtilde < min rstar δ) :
    Disjoint {x | GKEK.ham U x < Hstar - δ}
      (closure ((fun c => z + P c) '' ((WithLp.toLp 2) ''
        ({s | 4 * rtilde ≤ g s ∧ g s ≤ 8 * rtilde} ×ˢ
          {y | G y ≤ rtilde})))) := by
  rcases hGeometry.profiles1 with ⟨_, hgconv, hGconv, _⟩
  rcases hGeometry.profiles2 with ⟨hGnonneg, _, _, _⟩
  have hscale : 100 * rtilde < δ := lt_of_lt_of_le hsmall.2 (min_le_right _ _)
  have hrtstar : rtilde < rstar := by
    have hscale' : 100 * rtilde < rstar := lt_of_lt_of_le hsmall.2 (min_le_left _ _)
    nlinarith [hsmall.1]
  have hgcont : Continuous g := continuousOn_univ.mp (hgconv.continuousOn isOpen_univ)
  have hGcont : Continuous G := continuousOn_univ.mp (hGconv.continuousOn isOpen_univ)
  let I : Set ℝ := {s | 4 * rtilde ≤ g s ∧ g s ≤ 8 * rtilde}
  let Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))) := {y | G y ≤ rtilde}
  have hIclosed : IsClosed I := by
    change IsClosed {s | 4 * rtilde ≤ g s ∧ g s ≤ 8 * rtilde}
    exact (isClosed_le continuous_const hgcont).inter (isClosed_le hgcont continuous_const)
  have hYclosed : IsClosed Y := by
    change IsClosed {y | G y ≤ rtilde}
    exact isClosed_le hGcont continuous_const
  rw [Set.disjoint_left]
  intro x hxLow hxCollar
  have hxChart : x ∈ (fun c => z + P c) '' ((WithLp.toLp 2) ''
      (closure I ×ˢ closure Y)) := by
    rw [← GKEK.Internal.Diffusive.accessChartImage_closure z P I Y]
    exact hxCollar
  rcases hxChart with ⟨c, hc, rfl⟩
  rcases hc with ⟨p, hp, rfl⟩
  rcases p with ⟨s, y⟩
  rcases hp with ⟨hs, hy⟩
  have hsI : s ∈ I := closure_minimal (subset_rfl : I ⊆ I) hIclosed hs
  have hyY : y ∈ Y := closure_minimal (subset_rfl : Y ⊆ Y) hYclosed hy
  have hgs : 4 * rtilde ≤ g s ∧ g s ≤ 8 * rtilde := hsI
  have hGy : G y ≤ rtilde := hyY
  have hcollar := simpleAccessArcs_collarEnergy hd U γ qa qb z n E P Hstar a rstar r₀
    IY g G omegaMod hGeometry rtilde
    ⟨hsmall.1, lt_of_lt_of_le hsmall.2 (min_le_left _ _)⟩ hgs hGy
  have hgap : Hstar - 9 * rtilde > Hstar - δ := by nlinarith [hscale]
  change GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) < Hstar - δ at hxLow
  linarith [hcollar.1]

private theorem simpleAccessArcs_chartAxisAffine {d : ℕ} (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (s₀ s₁ t : ℝ) :
    z + P (WithLp.toLp 2 (s₀, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))) ) +
      t • P (WithLp.toLp 2 (s₁ - s₀, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) =
        z + P (WithLp.toLp 2 (s₀ + t * (s₁ - s₀), 0)) := by
  let c₀ : GKEK.Chart (2 * d - 1) :=
    WithLp.toLp 2 (s₀, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))
  let c₁ : GKEK.Chart (2 * d - 1) :=
    WithLp.toLp 2 (s₁ - s₀, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))
  let c : GKEK.Chart (2 * d - 1) :=
    WithLp.toLp 2 (s₀ + t * (s₁ - s₀), (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))
  change z + P c₀ + t • P c₁ = z + P c
  rw [← map_smul]
  calc
    _ = z + (P c₀ + P (t • c₁)) := by abel
    _ = z + P (c₀ + t • c₁) := by
      rw [← map_add]
    _ = z + P c := by
      congr 2
      rw [WithLp.ext_iff]
      simp [c₀, c₁, c, smul_eq_mul]

private theorem simpleAccessArcs_lowEnergyNotWideCollar
    {d : ℕ} (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar r₀ : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (omegaMod : ℝ → ℝ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource hd U γ qa qb z n E P
      Hstar a rstar r₀ IY g G omegaMod)
    (δ rtilde : ℝ) (hsmall : 0 < rtilde ∧ 100 * rtilde < min rstar δ)
    {s : ℝ} {y : EuclideanSpace ℝ (Fin (2 * d - 1))}
    (hgs : 4 * rtilde ≤ g s ∧ g s ≤ 8 * rtilde)
    (hGy : G y ≤ rtilde) :
    ¬ GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) < Hstar - δ := by
  have hcollar := simpleAccessArcs_collarEnergy hd U γ qa qb z n E P Hstar a rstar r₀ IY
    g G omegaMod hGeometry rtilde ⟨hsmall.1, lt_of_lt_of_le hsmall.2 (min_le_left _ _)⟩
    hgs hGy
  have hδ : 100 * rtilde < δ := lt_of_lt_of_le hsmall.2 (min_le_right _ _)
  have hgap : Hstar - 9 * rtilde > Hstar - δ := by nlinarith [hδ]
  intro hLow
  linarith [hcollar.1]

/-- The simple access arcs step in the proof of Lemma (cg:lem:component-access): construct the two
fixed smooth access arcs with their straight initial collars, strict small-bridge and wide-collar
clearance, and terminal interior endpoints. -/
theorem simpleAccessArcs {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (qa qb : GKEK.Pos d) (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hStanding : GKEK.Standing U qa qb) (lam : ℝ)
    (hLevel : GKEK.IsLevel U qa qb lam)
    (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (hAB : Disjoint A B)
    (hTerminalPlacement : Disjoint (A ∪ B)
        (closure ((fun c => z + P c) '' ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2)))) ∧
      ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hstar - rstar)
    (r₀ : ℝ) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (omegaMod : ℝ → ℝ)
    (hγ : 0 < γ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource
      hd U γ qa qb z n E P Hstar a rstar r₀ IY g G omegaMod)
    (δ₀ δ : ℝ) (Ominus Oplus : Set (GKEK.Phase d))
    (sOldMinus sOldPlus : ℝ)
    (hIslands : 0 < δ₀ ∧ 0 < δ ∧ δ < δ₀ ∧ δ < rstar ∧
      Ominus = connectedComponentIn {x | GKEK.ham U x < Hstar - δ₀}
        (GKEK.Phase.mk qa 0) ∧
      Oplus = connectedComponentIn {x | GKEK.ham U x < Hstar - δ₀}
        (GKEK.Phase.mk qb 0) ∧
      IY.1 = Set.Ioo sOldMinus sOldPlus ∧
      (fun c => z + P c) '' ((WithLp.toLp 2) '' ({sOldMinus} ×ˢ closure IY.2)) ⊆ Ominus ∧
      (fun c => z + P c) '' ((WithLp.toLp 2) '' ({sOldPlus} ×ˢ closure IY.2)) ⊆ Oplus ∧
      Ominus ⊆ {x | GKEK.ham U x < Hstar - δ} ∧
      Oplus ⊆ {x | GKEK.ham U x < Hstar - δ})
    (rtilde sMinus sPlus : ℝ)
    (hsmall : 0 < rtilde ∧ 100 * rtilde < min rstar δ)
    (hProfiles : ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ G ∧
      (∀ s, 0 ≤ g s) ∧ (∀ y, 0 ≤ G y) ∧ g 0 = 0 ∧ G 0 = 0)
    (hEndpoints : sMinus < 0 ∧ 0 < sPlus ∧
      g sMinus = 4 * rtilde ∧ g sPlus = 4 * rtilde)
    (hSplit : ∀ s y, g s < rstar * 4 → G y < rstar →
      |GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hstar - g s + G y)| ≤
        omegaMod (g s) + omegaMod (G y)) :
    ∃ α β : ℝ → GKEK.Phase d,
      ContDiff ℝ ∞ α ∧ ContDiff ℝ ∞ β ∧
      Set.InjOn α (Set.Icc (0 : ℝ) 1) ∧ Set.InjOn β (Set.Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasFDerivWithinAt α (fderiv ℝ α t) (Set.Icc (0 : ℝ) 1) t ∧
          fderiv ℝ α t ≠ 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasFDerivWithinAt β (fderiv ℝ β t) (Set.Icc (0 : ℝ) 1) t ∧
          fderiv ℝ β t ≠ 0) ∧
      Disjoint (Set.range α) (Set.range β) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1,
        α t ∉ closure ((fun c => z + P c) '' ((WithLp.toLp 2) ''
          ({s | g s < 4 * rtilde} ×ˢ {y | G y < rtilde})))) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1,
        β t ∉ closure ((fun c => z + P c) '' ((WithLp.toLp 2) ''
          ({s | g s < 4 * rtilde} ×ˢ {y | G y < rtilde})))) ∧
      ∃ τminus τplus κminus κplus : ℝ,
        0 < τminus ∧ τminus < 1 ∧ 0 < τplus ∧ τplus < 1 ∧
        0 < κminus ∧ 0 < κplus ∧
        (∀ t ∈ Set.Icc (0 : ℝ) τminus,
          α t = z + P (WithLp.toLp 2 (sMinus - κminus * t, 0))) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) τplus,
          β t = z + P (WithLp.toLp 2 (sPlus + κplus * t, 0))) ∧
        ∃ tOldMinus tOldPlus : ℝ,
          τminus < tOldMinus ∧ tOldMinus < 1 ∧
          τplus < tOldPlus ∧ tOldPlus < 1 ∧
          α tOldMinus = z + P (WithLp.toLp 2 (sOldMinus, 0)) ∧
          β tOldPlus = z + P (WithLp.toLp 2 (sOldPlus, 0)) ∧
          (∀ t ∈ Set.Ioc τminus 1,
            α t ∉ closure ((fun c => z + P c) '' ((WithLp.toLp 2) ''
              ({s | 4 * rtilde ≤ g s ∧ g s ≤ 8 * rtilde} ×ˢ {y | G y ≤ rtilde}))) ∧
              GKEK.ham U (α t) < Hstar - δ) ∧
          (∀ t ∈ Set.Ioc τplus 1,
            β t ∉ closure ((fun c => z + P c) '' ((WithLp.toLp 2) ''
              ({s | 4 * rtilde ≤ g s ∧ g s ≤ 8 * rtilde} ×ˢ {y | G y ≤ rtilde}))) ∧
              GKEK.ham U (β t) < Hstar - δ) ∧
          α 0 = z + P (WithLp.toLp 2 (sMinus, 0)) ∧
          β 0 = z + P (WithLp.toLp 2 (sPlus, 0)) ∧
          α 1 ∈ interior A ∧ β 1 ∈ interior B ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, GKEK.ham U (α t) ≤ Hstar - rtilde) ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1, GKEK.ham U (β t) ≤ Hstar - rtilde := by
  classical
  rcases hIslands with
    ⟨hδ₀, hδ, hδlt₀, hδltstar, hOminus, hOplus, hOldInterval,
      hMinusFace, hPlusFace, hMinusLow, hPlusLow⟩
  rcases hProfiles with ⟨hgconv, hGconv, hgnonneg, hGnonneg, hgzero, hGzero⟩
  rcases hGeometry.profiles5 with ⟨h4r, hωsmall, hBridge, hGlobal⟩
  have hIY1 : IY.1 = {s | g s < 4 * rstar} := congrArg Prod.fst hBridge
  have hHold : {s | g s < 4 * rstar} = Set.Ioo sOldMinus sOldPlus :=
    hIY1.symm.trans hOldInterval
  have hrtstar : rtilde < rstar := by
    have hsmallStar := lt_of_lt_of_le hsmall.2 (min_le_left _ _)
    nlinarith [hsmall.1]
  have hOldBounds := GKEK.Internal.Diffusive.accessAxisProfileBounds
    (R := 4 * rstar) (r := 4 * rtilde) hgconv hgzero
    (by nlinarith [hsmall.1]) (by nlinarith [hrtstar]) hHold
    ⟨hEndpoints.1, hEndpoints.2.1,
      by rw [hEndpoints.2.2.1], by rw [hEndpoints.2.2.2]⟩
  rcases hOldBounds with ⟨hOldMinusLt, hPlusOldLt, hSegments, hStrict⟩
  have hOldOrder : sOldMinus < sOldPlus := by
    linarith [hOldMinusLt, hEndpoints.1, hEndpoints.2.1, hPlusOldLt]
  have ht01 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hOldMinusLe : g sOldMinus ≤ 4 * rstar := by
    have h := (hSegments 1 ht01).2.2.1.2
    simpa using h
  have hOldPlusLe : g sOldPlus ≤ 4 * rstar := by
    have h := (hSegments 1 ht01).2.2.2.2
    simpa using h
  have hOldMinusNot : sOldMinus ∉ {s | g s < 4 * rstar} := by
    rw [hHold]
    simp
  have hOldPlusNot : sOldPlus ∉ {s | g s < 4 * rstar} := by
    rw [hHold]
    simp
  have hOldMinus : g sOldMinus = 4 * rstar := by
    apply le_antisymm hOldMinusLe
    by_contra h
    exact hOldMinusNot (not_le.mp h)
  have hOldPlus : g sOldPlus = 4 * rstar := by
    apply le_antisymm hOldPlusLe
    by_contra h
    exact hOldPlusNot (not_le.mp h)
  have hOldFaceMinus : z + P (WithLp.toLp 2 (sOldMinus, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) ∈
      closure ((fun c => z + P c) '' ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2))) := by
    rw [GKEK.Internal.Diffusive.accessChartImage_closure]
    apply Set.mem_image_of_mem
    apply Set.mem_image_of_mem
    have hsl : sOldMinus ∈ closure IY.1 := by
      rw [hOldInterval, closure_Ioo (ne_of_lt hOldOrder)]
      exact ⟨le_rfl, le_of_lt hOldOrder⟩
    have hy : (0 : EuclideanSpace ℝ (Fin (2 * d - 1))) ∈ IY.2 := by
      rw [congrArg Prod.snd hBridge]
      change G 0 < rstar
      rw [hGzero]
      exact hGeometry.profiles4.2.2.2
    exact ⟨hsl, subset_closure hy⟩
  have hOldFacePlus : z + P (WithLp.toLp 2 (sOldPlus, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) ∈
      closure ((fun c => z + P c) '' ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2))) := by
    rw [GKEK.Internal.Diffusive.accessChartImage_closure]
    apply Set.mem_image_of_mem
    apply Set.mem_image_of_mem
    have hs : sOldPlus ∈ closure IY.1 := by
      rw [hOldInterval, closure_Ioo (ne_of_lt hOldOrder)]
      exact ⟨le_of_lt hOldOrder, le_rfl⟩
    have hy : (0 : EuclideanSpace ℝ (Fin (2 * d - 1))) ∈ IY.2 := by
      rw [congrArg Prod.snd hBridge]
      change G 0 < rstar
      rw [hGzero]
      exact hGeometry.profiles4.2.2.2
    exact ⟨hs, subset_closure hy⟩
  have hCenterA := simpleAccessArcs_terminalCenterInterior U lam qa A hA
  have hCenterB := simpleAccessArcs_terminalCenterInterior U lam qb B hB
  have hOldNotABMinus :
      z + P (WithLp.toLp 2 (sOldMinus, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) ∉ A ∪ B := by
    intro hx
    exact (Set.disjoint_left.mp hTerminalPlacement.1 hx hOldFaceMinus)
  have hOldNotABPlus :
      z + P (WithLp.toLp 2 (sOldPlus, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) ∉ A ∪ B := by
    intro hx
    exact (Set.disjoint_left.mp hTerminalPlacement.1 hx hOldFacePlus)
  have hOldNeqA : z + P (WithLp.toLp 2 (sOldMinus, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) ≠
      GKEK.Phase.mk qa 0 := by
    intro heq
    apply hOldNotABMinus
    rw [heq]
    exact Or.inl (interior_subset hCenterA)
  have hOldNeqB : z + P (WithLp.toLp 2 (sOldPlus, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) ≠
      GKEK.Phase.mk qb 0 := by
    intro heq
    apply hOldNotABPlus
    rw [heq]
    exact Or.inr (interior_subset hCenterB)
  have hdimPos : 0 < d := by
    by_contra h
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos h
    subst d
    exact hGeometry.chart.2.1 (Subsingleton.elim _ _)
  have hfin : 2 ≤ Module.finrank ℝ (GKEK.Phase d) := by
    rw [hd]
    omega
  have hdim : 1 < Module.rank ℝ (GKEK.Phase d) := by
    rw [← Module.finrank_eq_rank']
    exact_mod_cast hfin
  have hζ := GKEK.Internal.Diffusive.accessCompactSeparatorModel hd U γ hγ qa qb z n E P
    Hstar a rstar IY hStanding lam hLevel A B hA hB hAB hTerminalPlacement r₀ g G omegaMod
    hGeometry
  rcases hζ with ⟨ζ, φ, hζcont, hζchart, hφleft, hφright, hζoutside⟩
  let S : Set (GKEK.Phase d) := {x | 1 / 2 < ζ x}
  let T : Set (GKEK.Phase d) := {x | ζ x < 1 / 2}
  have hSides := GKEK.Internal.Diffusive.accessStrictSides hd U γ qa qb z n E P
    Hstar a rstar r₀ IY g G omegaMod hGeometry ζ φ hζcont hζchart hφleft hφright hζoutside
  rcases hSides with ⟨hSopen, hTopen, hST, hSidesCover, hAxisMinus, hAxisPlus⟩
  have hCover : {x | GKEK.ham U x < Hstar - δ} ⊆ S ∪ T := by
    intro x hx
    change GKEK.ham U x < Hstar - δ at hx
    exact hSidesCover (lt_trans hx (by linarith))
  let bridge : Set (GKEK.Phase d) := closure ((fun c => z + P c) '' ((WithLp.toLp 2) ''
    ({s | g s < 4 * rtilde} ×ˢ {y | G y < rtilde})))
  let collar : Set (GKEK.Phase d) := closure ((fun c => z + P c) '' ((WithLp.toLp 2) ''
    ({s | 4 * rtilde ≤ g s ∧ g s ≤ 8 * rtilde} ×ˢ {y | G y ≤ rtilde})))
  have hProfiles' : ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ G ∧
      (∀ s, 0 ≤ g s) ∧ (∀ y, 0 ≤ G y) ∧ g 0 = 0 ∧ G 0 = 0 :=
    ⟨hgconv, hGconv, hgnonneg, hGnonneg, hgzero, hGzero⟩
  have hsmallBridgeDisjoint := simpleAccessArcs_lowSublevelDisjointSmallBridgeClosure
    hd U γ qa qb z n E P Hstar a rstar r₀ IY g G omegaMod hGeometry rtilde δ hsmall
  have hWideCollarDisjoint := simpleAccessArcs_lowSublevelDisjointWideCollarClosure
    hd U γ qa qb z n E P Hstar a rstar r₀ IY g G omegaMod hGeometry δ rtilde hsmall
  have hLowClear : ∀ p, GKEK.ham U p < Hstar - δ → p ∉ bridge ∧ p ∉ collar := by
    intro p hp
    constructor
    · intro hmem
      exact (Set.disjoint_left.mp hsmallBridgeDisjoint hmem hp)
    · intro hmem
      exact (Set.disjoint_left.mp hWideCollarDisjoint hp hmem)
  have hLevels : Hstar - δ ≤ Hstar - rtilde := by
    have hscale : rtilde < δ := by
      have hδsmall := lt_of_lt_of_le hsmall.2 (min_le_right _ _)
      nlinarith [hsmall.1]
    linarith
  have hEnergy : Continuous (GKEK.ham U) := simpleAccessArcs_hamContinuous U hStanding.lip
  have hGzeroLe : G 0 ≤ rtilde := by rw [hGzero]; linarith [hsmall.1]
  let xMinus : GKEK.Phase d :=
    z + P (WithLp.toLp 2 (sMinus, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))))
  let vMinus : GKEK.Phase d := P (WithLp.toLp 2 (sOldMinus - sMinus,
    (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))))
  let xPlus : GKEK.Phase d :=
    z + P (WithLp.toLp 2 (sPlus, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))))
  let vPlus : GKEK.Phase d := P (WithLp.toLp 2 (sOldPlus - sPlus,
    (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))))
  have hMinusOldPlus : sMinus < sOldPlus := by
    linarith [hOldMinusLt, hEndpoints.1, hEndpoints.2.1, hPlusOldLt]
  have hAxisMinusMap : Set.MapsTo (fun t : ℝ => xMinus + t • vMinus) (Set.Icc 0 1) S := by
    intro t ht
    change z + P (WithLp.toLp 2 (sMinus, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) +
      t • P (WithLp.toLp 2 (sOldMinus - sMinus,
        (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) ∈ S
    have hs := (hSegments t ht).1
    have hcoord : sMinus + t * (sOldMinus - sMinus) ∈ closure IY.1 := by
      rw [hOldInterval, closure_Ioo (ne_of_lt hOldOrder)]
      exact ⟨hs.1, le_trans hs.2 (le_of_lt hMinusOldPlus)⟩
    have hneg : sMinus + t * (sOldMinus - sMinus) < 0 := by
      exact lt_of_le_of_lt hs.2 hEndpoints.1
    have hside := hAxisMinus _ hcoord hneg
    rw [simpleAccessArcs_chartAxisAffine]
    exact hside
  have hAxisPlusMap : Set.MapsTo (fun t : ℝ => xPlus + t • vPlus) (Set.Icc 0 1) T := by
    intro t ht
    change z + P (WithLp.toLp 2 (sPlus, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) +
      t • P (WithLp.toLp 2 (sOldPlus - sPlus,
        (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) ∈ T
    have hs := (hSegments t ht).2.1
    have hcoord : sPlus + t * (sOldPlus - sPlus) ∈ closure IY.1 := by
      rw [hOldInterval, closure_Ioo (ne_of_lt hOldOrder)]
      exact ⟨le_trans (le_of_lt (by linarith [hOldMinusLt, hEndpoints.1, hEndpoints.2.1])) hs.1,
        hs.2⟩
    have hpos : 0 < sPlus + t * (sOldPlus - sPlus) := by
      exact lt_of_lt_of_le hEndpoints.2.1 hs.1
    have hside := hAxisPlus _ hcoord hpos
    rw [simpleAccessArcs_chartAxisAffine]
    exact hside
  have hPrefixClearMinus : ∀ t ∈ Set.Ioc (0 : ℝ) 1, xMinus + t • vMinus ∉ bridge := by
    intro t ht
    have hgs := (hStrict t ht).1
    have hnot := simpleAccessArcs_straightPoint_not_smallBridgeClosure z P g G rtilde
      (sMinus + t * (sOldMinus - sMinus)) hProfiles' hgs
    simpa [bridge, xMinus, vMinus, simpleAccessArcs_chartAxisAffine] using hnot
  have hPrefixClearPlus : ∀ t ∈ Set.Ioc (0 : ℝ) 1, xPlus + t • vPlus ∉ bridge := by
    intro t ht
    have hgs := (hStrict t ht).2
    have hnot := simpleAccessArcs_straightPoint_not_smallBridgeClosure z P g G rtilde
      (sPlus + t * (sOldPlus - sPlus)) hProfiles' hgs
    simpa [bridge, xPlus, vPlus, simpleAccessArcs_chartAxisAffine] using hnot
  have hPrefixEnergyMinus : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      GKEK.ham U (xMinus + t • vMinus) ≤ Hstar - rtilde := by
    intro t ht
    have hgs := (hSegments t ht).2.2.1
    rw [simpleAccessArcs_chartAxisAffine]
    exact (simpleAccessArcs_stemEnergyUpper hd U γ qa qb z n E P Hstar a rstar r₀ IY
      g G omegaMod hGeometry hsmall.1 ⟨hgs.1, hgs.2⟩).2
  have hPrefixEnergyPlus : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      GKEK.ham U (xPlus + t • vPlus) ≤ Hstar - rtilde := by
    intro t ht
    have hgs := (hSegments t ht).2.2.2
    rw [simpleAccessArcs_chartAxisAffine]
    exact (simpleAccessArcs_stemEnergyUpper hd U γ qa qb z n E P Hstar a rstar r₀ IY
      g G omegaMod hGeometry hsmall.1 ⟨hgs.1, hgs.2⟩).2
  have hStartMinusLower : Hstar - δ ≤ GKEK.ham U xMinus := by
    have h100r : 100 * rtilde < rstar := lt_of_lt_of_le hsmall.2 (min_le_left _ _)
    have hstartgs : 4 * rtilde ≤ g sMinus ∧ g sMinus ≤ 8 * rtilde := by
      rw [hEndpoints.2.2.1]
      constructor <;> nlinarith [hsmall.1]
    have h := simpleAccessArcs_collarEnergy hd U γ qa qb z n E P Hstar a rstar r₀ IY
      g G omegaMod hGeometry rtilde ⟨hsmall.1, h100r⟩ hstartgs hGzeroLe
    have hgap : Hstar - δ < Hstar - 9 * rtilde := by
      have hscale := lt_of_lt_of_le hsmall.2 (min_le_right _ _)
      nlinarith [hsmall.1]
    dsimp [xMinus]
    linarith [h.1]
  have hStartPlusLower : Hstar - δ ≤ GKEK.ham U xPlus := by
    have h100r : 100 * rtilde < rstar := lt_of_lt_of_le hsmall.2 (min_le_left _ _)
    have hstartgs : 4 * rtilde ≤ g sPlus ∧ g sPlus ≤ 8 * rtilde := by
      rw [hEndpoints.2.2.2]
      constructor <;> nlinarith [hsmall.1]
    have h := simpleAccessArcs_collarEnergy hd U γ qa qb z n E P Hstar a rstar r₀ IY
      g G omegaMod hGeometry rtilde ⟨hsmall.1, h100r⟩ hstartgs hGzeroLe
    have hgap : Hstar - δ < Hstar - 9 * rtilde := by
      have hscale := lt_of_lt_of_le hsmall.2 (min_le_right _ _)
      nlinarith [hsmall.1]
    dsimp [xPlus]
    linarith [h.1]
  have hδSmall : 0 < δ ∧ δ < rstar := ⟨hδ, hδltstar⟩
  rcases simpleAccessArcs_leftTailJoinedIn hd U hStanding.lip z γ qa qb n E P Hstar a rstar r₀
    IY g G omegaMod hGeometry δ₀ δ rtilde hδSmall hδlt₀ hsmall hProfiles'
      sOldMinus sMinus hOldMinus ⟨hOldMinusLt, hEndpoints.1, hEndpoints.2.2.1⟩
      qa A Ominus lam hA hMinusFace hOminus with
    ⟨_, _, _, _, _, hPathMinus, hInteriorA⟩
  rcases simpleAccessArcs_rightTailJoinedIn hd U hStanding.lip z γ qa qb n E P Hstar a rstar r₀
    IY g G omegaMod hGeometry δ₀ δ rtilde hδSmall hδlt₀ hsmall hProfiles'
      sPlus sOldPlus hOldPlus ⟨hEndpoints.2.1, hPlusOldLt, hEndpoints.2.2.2⟩
      qb B Oplus lam hB hPlusFace hOplus with
    ⟨_, _, _, _, _, hPathPlus, hInteriorB⟩
  have hdimV : 0 < Module.finrank ℝ (GKEK.Phase d) := by omega
  have hVMinusNe : vMinus ≠ 0 := by
    intro hv
    have hp : P (WithLp.toLp 2 (sOldMinus - sMinus,
        (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) = 0 := by
      simpa [vMinus] using hv
    have hp' : P (WithLp.toLp 2 (sOldMinus - sMinus,
        (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) = P 0 := by simpa using hp
    have hcoord := P.injective hp'
    have hf := congrArg WithLp.ofLp hcoord
    simp at hf
    linarith [hOldMinusLt]
  have hVPlusNe : vPlus ≠ 0 := by
    intro hv
    have hp : P (WithLp.toLp 2 (sOldPlus - sPlus,
        (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) = 0 := by
      simpa [vPlus] using hv
    have hp' : P (WithLp.toLp 2 (sOldPlus - sPlus,
        (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) = P 0 := by simpa using hp
    have hcoord := P.injective hp'
    have hf := congrArg WithLp.ofLp hcoord
    simp at hf
    linarith [hPlusOldLt]
  have hOldLineMinus : xMinus + vMinus =
      z + P (WithLp.toLp 2 (sOldMinus, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) := by
    simpa [xMinus, vMinus] using simpleAccessArcs_chartAxisAffine z P sMinus sOldMinus 1
  have hOldLinePlus : xPlus + vPlus =
      z + P (WithLp.toLp 2 (sOldPlus, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) := by
    simpa [xPlus, vPlus] using simpleAccessArcs_chartAxisAffine z P sPlus sOldPlus 1
  have hPathMinus' : JoinedIn {p | GKEK.ham U p < Hstar - δ}
      (xMinus + vMinus) (GKEK.Phase.mk qa 0) := by
    rw [hOldLineMinus]
    exact hPathMinus
  have hPathPlus' : JoinedIn {p | GKEK.ham U p < Hstar - δ}
      (xPlus + vPlus) (GKEK.Phase.mk qb 0) := by
    rw [hOldLinePlus]
    exact hPathPlus
  have hArcMinus := GKEK.Internal.Diffusive.accessSmoothArc_withClearance hdim
    (S := S) (T := T) (bridge := bridge) (collar := collar)
    (x := xMinus) (v := vMinus) (y := GKEK.Phase.mk qa 0)
    (energy := GKEK.ham U) (low := Hstar - δ) (bound := Hstar - rtilde)
    hEnergy hLevels hSopen hTopen hST hCover hVMinusNe hStartMinusLower
    (by simpa [hOldLineMinus] using hOldNeqA)
    hPathMinus' hAxisMinusMap hPrefixClearMinus hPrefixEnergyMinus hLowClear
  have hArcPlus := GKEK.Internal.Diffusive.accessSmoothArc_withClearance hdim
    (S := T) (T := S) (bridge := bridge) (collar := collar)
    (x := xPlus) (v := vPlus) (y := GKEK.Phase.mk qb 0)
    (energy := GKEK.ham U) (low := Hstar - δ) (bound := Hstar - rtilde)
    hEnergy hLevels hTopen hSopen hST.symm (by simpa [Set.union_comm] using hCover)
    hVPlusNe hStartPlusLower (by simpa [hOldLinePlus] using hOldNeqB)
    hPathPlus' hAxisPlusMap hPrefixClearPlus hPrefixEnergyPlus hLowClear
  rcases hArcMinus with
    ⟨α, τα, ka, tOldMinus, hαsmooth, hαinj, hαderiv, hτα, hταOld, htOldA, hka,
      hαprefix, hαold, hαzero, hαend, hαrange, hαbridge, hαcollar, hαenergy⟩
  rcases hArcPlus with
    ⟨β, τb, kb, tOldPlus, hβsmooth, hβinj, hβderiv, hτb, hτbOld, htOldB, hkb,
      hβprefix, hβold, hβzero, hβend, hβrange, hβbridge, hβcollar, hβenergy⟩
  let κminus : ℝ := ka * (sMinus - sOldMinus)
  let κplus : ℝ := kb * (sOldPlus - sPlus)
  have hκminus : 0 < κminus := by
    dsimp [κminus]
    exact mul_pos hka (sub_pos.mpr hOldMinusLt)
  have hκplus : 0 < κplus := by
    dsimp [κplus]
    exact mul_pos hkb (sub_pos.mpr hPlusOldLt)
  have hαPrefixTarget : ∀ t ∈ Set.Icc (0 : ℝ) τα,
      α t = z + P (WithLp.toLp 2 (sMinus - κminus * t, 0)) := by
    intro t ht
    have h := hαprefix t ht
    rw [simpleAccessArcs_chartAxisAffine] at h
    have harg : sMinus + (ka * t) * (sOldMinus - sMinus) = sMinus - κminus * t := by
      dsimp [κminus]
      ring
    rw [harg] at h
    exact h
  have hβPrefixTarget : ∀ t ∈ Set.Icc (0 : ℝ) τb,
      β t = z + P (WithLp.toLp 2 (sPlus + κplus * t, 0)) := by
    intro t ht
    have h := hβprefix t ht
    rw [simpleAccessArcs_chartAxisAffine] at h
    have harg : sPlus + (kb * t) * (sOldPlus - sPlus) = sPlus + κplus * t := by
      dsimp [κplus]
      ring
    rw [harg] at h
    exact h
  have hαoldTarget : α tOldMinus =
      z + P (WithLp.toLp 2 (sOldMinus, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) := by
    rw [hαold]
    simpa [xMinus, vMinus] using simpleAccessArcs_chartAxisAffine z P sMinus sOldMinus 1
  have hβoldTarget : β tOldPlus =
      z + P (WithLp.toLp 2 (sOldPlus, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) := by
    rw [hβold]
    simpa [xPlus, vPlus] using simpleAccessArcs_chartAxisAffine z P sPlus sOldPlus 1
  have hRangeDisjoint : Disjoint (Set.range α) (Set.range β) := by
    rw [Set.disjoint_left]
    intro p hp hq
    exact Set.disjoint_left.mp hST (hαrange hp) (hβrange hq)
  refine ⟨α, β, hαsmooth, hβsmooth, hαinj, hβinj, hαderiv, hβderiv,
    hRangeDisjoint, hαbridge, hβbridge, ?_⟩
  refine ⟨τα, τb, κminus, κplus, hτα, lt_trans hταOld htOldA,
    hτb, lt_trans hτbOld htOldB, hκminus, hκplus,
    hαPrefixTarget, hβPrefixTarget, ?_⟩
  refine ⟨tOldMinus, tOldPlus, hταOld, htOldA, hτbOld, htOldB, hαoldTarget, hβoldTarget,
    ?_, ?_, ?_, ?_, ?_, ?_, hαenergy, hβenergy⟩
  · intro t ht
    exact hαcollar t ht
  · intro t ht
    exact hβcollar t ht
  · simpa [xMinus] using hαzero
  · simpa [xPlus] using hβzero
  · rw [hαend]
    exact hInteriorA
  · rw [hβend]
    exact hInteriorB

end GKEK.Internal.Diffusive
