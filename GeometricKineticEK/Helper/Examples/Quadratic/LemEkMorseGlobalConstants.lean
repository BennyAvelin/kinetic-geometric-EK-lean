/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Examples.Quadratic.LemEkMorseGlobalUniformOrientation
public import GeometricKineticEK.Frozen.Defs.bridge
public import Mathlib.Analysis.Calculus.MeanValue
public import GeometricKineticEK.Helper.Examples.Quadratic.LemEkMorseGlobalLocalBounds
public import GeometricKineticEK.Helper.Examples.Quadratic.LemEkMorseGlobalTouchPointCritical
public import GeometricKineticEK.Helper.Examples.Quadratic.LemEkMorseGlobalSublevelClosure
public import GeometricKineticEK.Helper.Examples.Quadratic.PropEkQuadraticProfiles
public import GeometricKineticEK.Helper.Assembly.EqEkNeck
public import GeometricKineticEK.Helper.Standing.AssmStandingHamiltonianSublevels
public import GeometricKineticEK.Helper.Wells.LemSeparatorStrictHeightGap

/-! # Shared constants for the global Morse double well argument -/

@[expose] public section

noncomputable section

open Filter Topology Set Asymptotics
open scoped Matrix

namespace GKEK.Internal.Examples.Quadratic

private theorem constantsStrictBall {α : Type*} [PseudoMetricSpace α] {f : α → ℝ}
    {x : α} (h : ∃ s ∈ 𝓝 x, ∀ y ∈ s, y ≠ x → f x < f y) :
    ∃ r : ℝ, 0 < r ∧ ∀ y, dist y x < r → y ≠ x → f x < f y := by
  rcases h with ⟨s, hs, hstrict⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨r, hr, ?_⟩
  intro y hyd hyx
  exact hstrict y (hball hyd) hyx

private theorem constantsBoxOpen {d m : ℕ} (z : GKEK.Phase d)
    (P : GKEK.Chart m ≃L[ℝ] GKEK.Phase d) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin m) → ℝ) (ρ : ℝ)
    (hg : Continuous g) (hG : Continuous G) :
    IsOpen ((fun c : GKEK.Chart m => z + P c) ''
      (WithLp.toLp 2 '' ({s | g s < ρ} ×ˢ {y | G y < ρ}))) := by
  let A : Set ℝ := {s | g s < ρ}
  let B : Set (EuclideanSpace ℝ (Fin m)) := {y | G y < ρ}
  let D : Set (GKEK.Chart m) :=
    {c | g (WithLp.ofLp c).1 < ρ ∧ G (WithLp.ofLp c).2 < ρ}
  let Ψ : GKEK.Chart m ≃ₜ GKEK.Phase d :=
    P.toHomeomorph.trans (Homeomorph.addLeft z)
  have hOfLp : Continuous (WithLp.ofLp : GKEK.Chart m → ℝ × EuclideanSpace ℝ (Fin m)) :=
    WithLp.prod_continuous_ofLp 2 ℝ (EuclideanSpace ℝ (Fin m))
  have hDopen : IsOpen D := by
    dsimp [D]
    exact (isOpen_lt (hg.comp (continuous_fst.comp hOfLp)) continuous_const).inter
      (isOpen_lt (hG.comp (continuous_snd.comp hOfLp)) continuous_const)
  have hDimage : WithLp.toLp 2 '' (A ×ˢ B) = D := by
    ext c
    constructor
    · rintro ⟨⟨s, y⟩, hsy, rfl⟩
      simpa [D, A, B, Set.mem_prod, Set.mem_ofPred_eq] using hsy
    · intro hc
      refine ⟨WithLp.ofLp c, ?_, WithLp.toLp_ofLp 2 c⟩
      simpa [D, A, B, Set.mem_prod, Set.mem_ofPred_eq] using hc
  have hImage :
      (fun c : GKEK.Chart m => z + P c) ''
          (WithLp.toLp 2 '' (A ×ˢ B)) = Ψ '' D := by
    rw [hDimage]
    rfl
  rw [hImage]
  exact Ψ.isOpenMap D hDopen

private theorem constantsBoxClosureSubset {d m : ℕ} (z : GKEK.Phase d)
    (P : GKEK.Chart m ≃L[ℝ] GKEK.Phase d) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin m) → ℝ) (r R : ℝ) (hrR : r < R)
    (hg : Continuous g) (hG : Continuous G) :
    closure ((fun c : GKEK.Chart m => z + P c) ''
      (WithLp.toLp 2 '' ({s | g s < r} ×ˢ {y | G y < r}))) ⊆
    (fun c : GKEK.Chart m => z + P c) ''
      (WithLp.toLp 2 '' ({s | g s < R} ×ˢ {y | G y < R})) := by
  let A : Set ℝ := {s | g s < r}
  let B : Set (EuclideanSpace ℝ (Fin m)) := {y | G y < r}
  let D : Set (GKEK.Chart m) :=
    {c | g (WithLp.ofLp c).1 < r ∧ G (WithLp.ofLp c).2 < r}
  let C : Set (GKEK.Chart m) :=
    {c | g (WithLp.ofLp c).1 ≤ r ∧ G (WithLp.ofLp c).2 ≤ r}
  let D' : Set (GKEK.Chart m) :=
    {c | g (WithLp.ofLp c).1 < R ∧ G (WithLp.ofLp c).2 < R}
  let A' : Set ℝ := {s | g s < R}
  let B' : Set (EuclideanSpace ℝ (Fin m)) := {y | G y < R}
  let Ψ : GKEK.Chart m ≃ₜ GKEK.Phase d :=
    P.toHomeomorph.trans (Homeomorph.addLeft z)
  have hOfLp : Continuous (WithLp.ofLp : GKEK.Chart m → ℝ × EuclideanSpace ℝ (Fin m)) :=
    WithLp.prod_continuous_ofLp 2 ℝ (EuclideanSpace ℝ (Fin m))
  have hfst : Continuous (fun c : GKEK.Chart m => (WithLp.ofLp c).1) :=
    continuous_fst.comp hOfLp
  have hsnd : Continuous (fun c : GKEK.Chart m => (WithLp.ofLp c).2) :=
    continuous_snd.comp hOfLp
  have hDimage : WithLp.toLp 2 '' (A ×ˢ B) = D := by
    ext c
    constructor
    · rintro ⟨⟨s, y⟩, hsy, rfl⟩
      simpa [D, A, B, Set.mem_prod, Set.mem_ofPred_eq] using hsy
    · intro hc
      refine ⟨WithLp.ofLp c, ?_, WithLp.toLp_ofLp 2 c⟩
      simpa [D, A, B, Set.mem_prod, Set.mem_ofPred_eq] using hc
  have hDimage' : WithLp.toLp 2 '' (A' ×ˢ B') = D' := by
    ext c
    constructor
    · rintro ⟨⟨s, y⟩, hsy, rfl⟩
      simpa [D', A', B', Set.mem_prod, Set.mem_ofPred_eq] using hsy
    · intro hc
      refine ⟨WithLp.ofLp c, ?_, WithLp.toLp_ofLp 2 c⟩
      simpa [D', A', B', Set.mem_prod, Set.mem_ofPred_eq] using hc
  have hbox :
      (fun c : GKEK.Chart m => z + P c) ''
          (WithLp.toLp 2 '' (A ×ˢ B)) = Ψ '' D := by
    rw [hDimage]
    rfl
  have hbox' :
      (fun c : GKEK.Chart m => z + P c) ''
          (WithLp.toLp 2 '' (A' ×ˢ B')) = Ψ '' D' := by
    rw [hDimage']
    rfl
  have hCclosed : IsClosed C := by
    dsimp [C]
    exact (isClosed_le (hg.comp hfst) continuous_const).inter
      (isClosed_le (hG.comp hsnd) continuous_const)
  have hDsub : D ⊆ C := by
    intro c hc
    exact ⟨le_of_lt hc.1, le_of_lt hc.2⟩
  intro x hx
  rw [hbox] at hx
  rw [← Ψ.image_closure D] at hx
  rcases hx with ⟨c, hc, hcx⟩
  have hcC : c ∈ C := (closure_minimal hDsub hCclosed) hc
  have hcD' : c ∈ D' :=
    ⟨lt_of_le_of_lt hcC.1 hrR, lt_of_le_of_lt hcC.2 hrR⟩
  rw [hbox']
  exact ⟨c, hcD', hcx⟩

private theorem constantsCompactSeparation {α : Type*} [MetricSpace α] [ProperSpace α]
    {A B : Set α} (hA : IsCompact A) (hB : IsCompact B) (hDisj : Disjoint A B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ A, ∀ y ∈ B, 2 * δ < dist x y := by
  by_cases hAnonempty : A.Nonempty
  · by_cases hBnonempty : B.Nonempty
    · let S : Set (α × α) := A ×ˢ B
      let f : α × α → ℝ := fun p => dist p.1 p.2
      have hScompact : IsCompact S := hA.prod hB
      have hSnonempty : S.Nonempty := by
        rcases hAnonempty with ⟨x, hx⟩
        rcases hBnonempty with ⟨y, hy⟩
        exact ⟨(x, y), hx, hy⟩
      have hf : Continuous f := by
        dsimp [f]
        fun_prop
      obtain ⟨p, hp, hmin⟩ := hScompact.exists_isMinOn hSnonempty hf.continuousOn
      have hpA : p.1 ∈ A := hp.1
      have hpB : p.2 ∈ B := hp.2
      have hne : p.1 ≠ p.2 := by
        intro hEq
        have hpNotB : p.1 ∉ B := Set.disjoint_left.mp hDisj hpA
        exact hpNotB (hEq ▸ hpB)
      have hpos : 0 < f p := dist_pos.mpr hne
      let δ : ℝ := f p / 3
      have hδ : 0 < δ := by dsimp [δ]; positivity
      refine ⟨δ, hδ, ?_⟩
      intro x hx y hy
      have hminxy := hmin (a := (x, y)) ⟨hx, hy⟩
      dsimp [δ, f] at hminxy hpos ⊢
      linarith
    · refine ⟨1, by norm_num, ?_⟩
      intro x hx y hy
      exact (hBnonempty ⟨y, hy⟩).elim
  · refine ⟨1, by norm_num, ?_⟩
    intro x hx y hy
    exact (hAnonempty ⟨x, hx⟩).elim

private theorem constantsTwoCompactNeighborhood {α : Type*} [MetricSpace α] [ProperSpace α]
    {A B V : Set α} (hA : IsCompact A)
    (hAnonempty : A.Nonempty) (hBnonempty : B.Nonempty)
    (hAB : closure A ∩ closure B ⊆ V) (hV : IsOpen V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, (∃ a ∈ A, dist x a < 2 * δ) →
      (∃ b ∈ B, dist x b < 2 * δ) → x ∈ V := by
  let K : Set α := Metric.cthickening 1 A ∩ Vᶜ
  let f : α → ℝ := fun x => max (Metric.infDist x A) (Metric.infDist x B)
  have hKcompact : IsCompact K := by
    apply (hA.cthickening (r := 1)).of_isClosed_subset
    · exact Metric.isClosed_cthickening.inter hV.isClosed_compl
    · exact inter_subset_left
  have hf : Continuous f := by
    dsimp [f]
    exact (Metric.continuous_infDist_pt A).max (Metric.continuous_infDist_pt B)
  have hpos : ∀ x ∈ K, 0 < f x := by
    intro x hx
    by_contra hnot
    have hfnonpos : f x ≤ 0 := le_of_not_gt hnot
    have hfa : Metric.infDist x A = 0 := by
      apply le_antisymm
      · exact le_trans (le_max_left _ _) hfnonpos
      · exact Metric.infDist_nonneg
    have hfb : Metric.infDist x B = 0 := by
      apply le_antisymm
      · exact le_trans (le_max_right _ _) hfnonpos
      · exact Metric.infDist_nonneg
    have hxA : x ∈ closure A := (Metric.mem_closure_iff_infDist_zero hAnonempty).2 hfa
    have hxB : x ∈ closure B := (Metric.mem_closure_iff_infDist_zero hBnonempty).2 hfb
    exact hx.2 (hAB ⟨hxA, hxB⟩)
  by_cases hKnonempty : K.Nonempty
  · obtain ⟨a, ha, hmin⟩ := hKcompact.exists_forall_le' hf.continuousOn hpos
    let δ : ℝ := min (a / 4) (1 / 4)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hδsmall : δ ≤ 1 / 4 := by dsimp [δ]; exact min_le_right _ _
    refine ⟨δ, hδ, ?_⟩
    intro x hxA hxB
    by_contra hxV
    have hxKcthick : x ∈ Metric.cthickening 1 A := by
      rcases hxA with ⟨y, hy, hxy⟩
      rw [Metric.mem_cthickening_iff]
      calc
        Metric.infEDist x A ≤ edist x y := Metric.infEDist_le_edist_of_mem hy
        _ = ENNReal.ofReal (dist x y) := by rw [edist_dist]
        _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (by linarith [hxy, hδsmall])
    have hxK : x ∈ K := ⟨hxKcthick, hxV⟩
    have hminx := hmin x hxK
    have hfxA : Metric.infDist x A < 2 * δ := by
      rcases hxA with ⟨y, hy, hxy⟩
      exact lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hy) hxy
    have hfxB : Metric.infDist x B < 2 * δ := by
      rcases hxB with ⟨y, hy, hxy⟩
      exact lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hy) hxy
    have hfx : f x < 2 * δ := max_lt hfxA hfxB
    have hδa : 2 * δ < a := by
      dsimp [δ]
      have h1 : min (a / 4) (1 / 4) ≤ a / 4 := min_le_left _ _
      linarith
    dsimp [f] at hminx hfx
    linarith
  · refine ⟨1 / 4, by norm_num, ?_⟩
    intro x hxA hxB
    by_contra hxV
    have hxKcthick : x ∈ Metric.cthickening 1 A := by
      rcases hxA with ⟨y, hy, hxy⟩
      rw [Metric.mem_cthickening_iff]
      calc
        Metric.infEDist x A ≤ edist x y := Metric.infEDist_le_edist_of_mem hy
        _ = ENNReal.ofReal (dist x y) := by rw [edist_dist]
        _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (by linarith [hxy])
    exact hKnonempty ⟨x, hxKcthick, hxV⟩

private theorem constantsHamHessFormContinuous {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) : Continuous (GKEK.hamHessForm A) := by
  let Aop : GKEK.Pos d →L[ℝ] GKEK.Pos d :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  let qProj : GKEK.Phase d →L[ℝ] GKEK.Pos d :=
    WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  let pProj : GKEK.Phase d →L[ℝ] GKEK.Pos d :=
    WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
    change Continuous (fun x => qProj x)
    exact qProj.continuous
  have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
    change Continuous (fun x => pProj x)
    exact pProj.continuous
  have hAq : Continuous (fun x : GKEK.Phase d => Aop x.q) := Aop.continuous.comp hq
  have hinner : Continuous (fun x : GKEK.Phase d => inner ℝ x.q (Aop x.q)) :=
    continuous_inner.comp (hq.prodMk hAq)
  have hnorm : Continuous (fun x : GKEK.Phase d => ‖x.p‖ ^ 2) :=
    (continuous_norm.comp hp).pow 2
  have hrepr : GKEK.hamHessForm A =
      fun x => inner ℝ x.q (Aop x.q) + ‖x.p‖ ^ 2 := by
    funext x
    change (WithLp.ofLp x.q) ⬝ᵥ A *ᵥ (WithLp.ofLp x.q) + ‖x.p‖ ^ 2 = _
    dsimp [Aop]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct_comm]
  rw [hrepr]
  exact hinner.add hnorm

private theorem constantsChartInner {d : ℕ} (γ lam1 : ℝ) (hγ : 0 < γ)
    (n : GKEK.Phase d) (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (hChart : GKEK.DiffChart γ n E P (GKEK.qsDiff γ lam1))
    (s : ℝ) (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
    inner ℝ n (P (WithLp.toLp 2 (s, y))) = s := by
  have hM : inner ℝ n (GKEK.Mγ γ n) = γ * ‖n.p‖ ^ 2 := by
    rw [GKEK.Mγ, WithLp.prod_inner_apply]
    simp only [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
      inner_add_right, inner_neg_right, inner_smul_right]
    rw [real_inner_comm (n.ofLp.1) (n.ofLp.2)]
    simp
  have ha : GKEK.qsDiff γ lam1 = γ * ‖n.p‖ ^ 2 := hChart.2.2.2.1
  have hE : inner ℝ n (E y) = 0 := hChart.2.2.1 y
  rw [hChart.2.2.2.2 s y]
  rw [inner_add_right, inner_smul_right, inner_smul_right, hE, hM, ha]
  simp only [add_zero]
  have hnp : ‖n.p‖ ≠ 0 := ne_of_gt (norm_pos_iff.mpr hChart.2.1)
  have hden : γ * ‖n.p‖ ^ 2 ≠ 0 :=
    mul_ne_zero (ne_of_gt hγ) (pow_ne_zero 2 hnp)
  field_simp [hden, hnp]

private theorem constantsRadialGrowthBound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {W : Set E} {r K : ℝ}
    (hWconvex : Convex ℝ W) (hW0 : (0 : E) ∈ W)
    (hWball : ∀ x, ‖x‖ < r → x ∈ W) (hK : 0 ≤ K) (p : ℕ) (f : E → F)
    (hf : ∀ x, ‖x‖ < r → x ∈ W → DifferentiableAt ℝ f x)
    (hderiv : ∀ x, ‖x‖ < r → x ∈ W → ‖fderiv ℝ f x‖ ≤ K * ‖x‖ ^ p)
    (hzero : f 0 = 0) :
    ∀ x, ‖x‖ < r → ‖f x‖ ≤ K * ‖x‖ ^ (p + 1) := by
  intro x hx
  have hdiff : ∀ y ∈ W ∩ Metric.closedBall (0 : E) ‖x‖, DifferentiableAt ℝ f y := by
    intro y hy
    have hyx : ‖y‖ ≤ ‖x‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hy.2
    exact hf y (hyx.trans_lt hx) hy.1
  have hbound : ∀ y ∈ W ∩ Metric.closedBall (0 : E) ‖x‖,
      ‖fderiv ℝ f y‖ ≤ K * ‖x‖ ^ p := by
    intro y hy
    have hyx : ‖y‖ ≤ ‖x‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hy.2
    have hylt : ‖y‖ < r := hyx.trans_lt hx
    calc
      ‖fderiv ℝ f y‖ ≤ K * ‖y‖ ^ p := hderiv y hylt hy.1
      _ ≤ K * ‖x‖ ^ p :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hyx p) hK
  have hxclosed : x ∈ W ∩ Metric.closedBall (0 : E) ‖x‖ :=
    ⟨hWball x hx, by simp [Metric.mem_closedBall]⟩
  have h0closed : (0 : E) ∈ W ∩ Metric.closedBall 0 ‖x‖ :=
    ⟨hW0, by simp [Metric.mem_closedBall]⟩
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbound
    (hWconvex.inter (convex_closedBall 0 ‖x‖)) h0closed hxclosed
  simpa only [hzero, sub_zero, pow_succ, mul_assoc] using hmv

set_option maxSynthPendingDepth 4
/-- The third-order Taylor remainder: one radius and constant give the cubic value bound and
quadratic derivative bound throughout the ball. -/
theorem constantsC3TaylorRemainder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {W : Set E} (hWopen : IsOpen W) (hWconvex : Convex ℝ W)
    (hW0 : (0 : E) ∈ W) (F : E → ℝ) (hF : ContDiffOn ℝ 3 F W) (hF0 : F 0 = 0)
    (hDF0 : fderiv ℝ F 0 = 0) (hD2F0 : fderiv ℝ (fderiv ℝ F) 0 = 0) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ Metric.ball (0 : E) r ⊆ W ∧
      ∀ c : E, ‖c‖ < r → |F c| ≤ C * ‖c‖ ^ 3 ∧ ‖fderiv ℝ F c‖ ≤ C * ‖c‖ ^ 2 := by
  let D1 : E → E →L[ℝ] ℝ := fun x => fderiv ℝ F x
  let D2 : E → E →L[ℝ] (E →L[ℝ] ℝ) := fun x => fderiv ℝ D1 x
  let D3 : E → E →L[ℝ] (E →L[ℝ] (E →L[ℝ] ℝ)) := fun x => fderiv ℝ D2 x
  have hD1 : ContDiffOn ℝ 2 D1 W := by
    change ContDiffOn ℝ 2 (fderiv ℝ F) W
    exact hF.fderiv_of_isOpen (m := 2) (n := 3) hWopen (by norm_num)
  have hD2 : ContDiffOn ℝ 1 D2 W := by
    change ContDiffOn ℝ 1 (fderiv ℝ D1) W
    exact hD1.fderiv_of_isOpen (m := 1) (n := 2) hWopen (by norm_num)
  have hD3 : ContDiffOn ℝ 0 D3 W := by
    change ContDiffOn ℝ 0 (fderiv ℝ D2) W
    exact hD2.fderiv_of_isOpen (m := 0) (n := 1) hWopen (by norm_num)
  have hD3at : ContinuousAt D3 0 :=
    hD3.continuousOn.continuousAt (hWopen.mem_nhds hW0)
  have hD3near : ∀ᶠ x : E in 𝓝 (0 : E), ‖D3 x - D3 0‖ < 1 := by
    filter_upwards [hD3at.eventually (Metric.ball_mem_nhds (D3 0) one_pos)] with x hx
    simpa only [Metric.mem_ball, dist_eq_norm] using hx
  let K : ℝ := ‖D3 0‖ + 1
  have hgood : ∀ᶠ x : E in 𝓝 (0 : E), x ∈ W ∧ ‖D3 x‖ ≤ K := by
    filter_upwards [hWopen.mem_nhds hW0, hD3near] with x hxW hxD3
    refine ⟨hxW, ?_⟩
    have htriangle : ‖D3 x‖ ≤ ‖D3 x - D3 0‖ + ‖D3 0‖ := by
      calc
        ‖D3 x‖ = ‖(D3 x - D3 0) + D3 0‖ := by congr 1; abel
        _ ≤ ‖D3 x - D3 0‖ + ‖D3 0‖ := norm_add_le _ _
    dsimp [K]
    linarith
  obtain ⟨r, hr, hrW⟩ := Metric.eventually_nhds_iff.mp hgood
  have hballW : Metric.ball (0 : E) r ⊆ W := by
    intro x hx
    exact (hrW (by simpa only [Metric.mem_ball] using hx)).1
  have hballD3 : ∀ x ∈ Metric.ball (0 : E) r, ‖D3 x‖ ≤ K := by
    intro x hx
    exact (hrW (by simpa only [Metric.mem_ball] using hx)).2
  have hballWnorm : ∀ x, ‖x‖ < r → x ∈ W := by
    intro x hx
    exact hballW (by simpa only [Metric.mem_ball, dist_zero_right] using hx)
  have hD1diffOn : DifferentiableOn ℝ D1 W :=
    hD1.differentiableOn (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hD2diffOn : DifferentiableOn ℝ D2 W := hD2.differentiableOn_one
  have hFdiffOn : DifferentiableOn ℝ F W :=
    hF.differentiableOn (by norm_num : (3 : WithTop ℕ∞) ≠ 0)
  have hD2diff : ∀ x, ‖x‖ < r → x ∈ W → DifferentiableAt ℝ D2 x := by
    intro x hx hxW
    exact hD2diffOn.differentiableAt (hWopen.mem_nhds hxW)
  have hD1diff : ∀ x, ‖x‖ < r → x ∈ W → DifferentiableAt ℝ D1 x := by
    intro x hx hxW
    exact hD1diffOn.differentiableAt (hWopen.mem_nhds hxW)
  have hFdiff : ∀ x, ‖x‖ < r → x ∈ W → DifferentiableAt ℝ F x := by
    intro x hx hxW
    exact hFdiffOn.differentiableAt (hWopen.mem_nhds hxW)
  have hD2deriv : ∀ x, ‖x‖ < r → x ∈ W → ‖fderiv ℝ D2 x‖ ≤ K := by
    intro x hx _
    have hxball : x ∈ Metric.ball (0 : E) r := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx
    simpa only [D3] using hballD3 x hxball
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hD2zero : D2 0 = 0 := hD2F0
  have hD2bound : ∀ x, ‖x‖ < r → ‖D2 x‖ ≤ K * ‖x‖ := by
    intro x hx
    have h := constantsRadialGrowthBound hWconvex hW0 hballWnorm hK 0 D2 hD2diff (by
      intro y hy hyW
      simpa only [pow_zero, mul_one] using hD2deriv y hy hyW) hD2zero x hx
    simpa only [Nat.zero_add, pow_one] using h
  have hD1zero : D1 0 = 0 := hDF0
  have hD1deriv : ∀ x, ‖x‖ < r → ‖fderiv ℝ D1 x‖ ≤ K * ‖x‖ := by
    intro x hx
    change ‖D2 x‖ ≤ K * ‖x‖
    exact hD2bound x hx
  have hD1bound : ∀ x, ‖x‖ < r → ‖D1 x‖ ≤ K * ‖x‖ ^ 2 := by
    intro x hx
    have h := constantsRadialGrowthBound hWconvex hW0 hballWnorm hK 1 D1 hD1diff (by
      intro y hy _
      simpa only [pow_one] using hD1deriv y hy) hD1zero x hx
    simpa only [Nat.one_add] using h
  have hFderiv : ∀ x, ‖x‖ < r → ‖fderiv ℝ F x‖ ≤ K * ‖x‖ ^ 2 := by
    intro x hx
    change ‖D1 x‖ ≤ K * ‖x‖ ^ 2
    exact hD1bound x hx
  have hFbound : ∀ x, ‖x‖ < r → ‖F x‖ ≤ K * ‖x‖ ^ 3 := by
    intro x hx
    have h := constantsRadialGrowthBound hWconvex hW0 hballWnorm hK 2 F hFdiff (by
      intro y hy _
      simpa only [Nat.reduceAdd] using hFderiv y hy) hF0 x hx
    simpa only [Nat.reduceAdd] using h
  refine ⟨r, K, hr, hK, hballW, ?_⟩
  intro c hc
  exact ⟨by simpa only [Real.norm_eq_abs] using hFbound c hc, by
    change ‖D1 c‖ ≤ K * ‖c‖ ^ 2
    exact hD1bound c hc⟩

private def matrixCLM {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    GKEK.Pos d →L[ℝ] GKEK.Pos d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
    ((Matrix.toLin' A).toContinuousLinearMap.comp
      (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap)

private theorem matrixCLM_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : GKEK.Pos d) :
    matrixCLM A x = WithLp.toLp 2 (A *ᵥ WithLp.ofLp x) := by
  simp [matrixCLM, EuclideanSpace.equiv, Matrix.toLin'_apply,
    PiLp.coe_continuousLinearEquiv]

private theorem matrixCLM_inner_comm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.IsSymm) (x y : GKEK.Pos d) :
    inner ℝ x (matrixCLM A y) = inner ℝ y (matrixCLM A x) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, matrixCLM_apply, WithLp.ofLp_toLp,
    star_trivial, EuclideanSpace.inner_eq_star_dotProduct, matrixCLM_apply,
    WithLp.ofLp_toLp, star_trivial]
  calc
    A *ᵥ y.ofLp ⬝ᵥ x.ofLp = x.ofLp ⬝ᵥ A *ᵥ y.ofLp := dotProduct_comm _ _
    _ = y.ofLp ⬝ᵥ A *ᵥ x.ofLp := hA.dotProduct_mulVec_comm
    _ = A *ᵥ x.ofLp ⬝ᵥ y.ofLp := dotProduct_comm _ _

private theorem bilinear_eq_matrixCLM {d : ℕ}
    (H : GKEK.Pos d →L[ℝ] GKEK.Pos d →L[ℝ] ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i j, A i j = H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    (x y : GKEK.Pos d) : H x y = inner ℝ x (matrixCLM A y) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hbasis (i j : Fin d) :
      H (b i) (b j) = inner ℝ (b i) (matrixCLM A (b j)) := by
    simp [b, EuclideanSpace.basisFun_apply, hA, matrixCLM,
      EuclideanSpace.inner_single_left, EuclideanSpace.equiv,
      Matrix.toLin'_apply, PiLp.coe_continuousLinearEquiv]
  have hfirst (i : Fin d) (y : GKEK.Pos d) :
      H (b i) y = inner ℝ (b i) (matrixCLM A y) := by
    rw [← b.sum_repr y]
    simp only [map_sum, map_smul, inner_sum, inner_smul_right]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hbasis]
    simp
  rw [← b.sum_repr x]
  simp only [map_sum, map_smul, sum_apply, smul_apply, sum_inner, real_inner_smul_left]
  apply Finset.sum_congr rfl
  intro i hi
  simp [hfirst i y]

private def quadForm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x : GKEK.Pos d) : ℝ :=
  (1 / 2) * inner ℝ x (matrixCLM A x)

private theorem quadForm_eq_dotProduct {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : GKEK.Pos d) :
    quadForm A x = (1 / 2) * (WithLp.ofLp x ⬝ᵥ A *ᵥ WithLp.ofLp x) := by
  rw [quadForm, EuclideanSpace.inner_eq_star_dotProduct, matrixCLM_apply,
    WithLp.ofLp_toLp, star_trivial, dotProduct_comm]

private theorem quadForm_fderiv {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.IsSymm) (x y : GKEK.Pos d) :
    fderiv ℝ (quadForm A) x y = inner ℝ (matrixCLM A x) y := by
  have hTdiff : Differentiable ℝ (matrixCLM A) := (matrixCLM A).differentiable
  have hInnerDiff : DifferentiableAt ℝ (fun z : GKEK.Pos d =>
      inner ℝ z (matrixCLM A z)) x :=
    DifferentiableAt.inner ℝ differentiableAt_id (hTdiff x)
  change fderiv ℝ ((1 / 2 : ℝ) • (fun z => inner ℝ z (matrixCLM A z))) x y = _
  rw [fderiv_const_smul hInnerDiff]
  change (1 / 2 : ℝ) • fderiv ℝ
    (fun z => inner ℝ (id z) (matrixCLM A z)) x y = _
  rw [fderiv_inner_apply ℝ differentiableAt_id (hTdiff x) y]
  rw [fderiv_id, ContinuousLinearMap.fderiv]
  calc
    (1 / 2) * (inner ℝ x (matrixCLM A y) + inner ℝ y (matrixCLM A x)) =
        (1 / 2) * (inner ℝ y (matrixCLM A x) + inner ℝ y (matrixCLM A x)) := by
          rw [matrixCLM_inner_comm A hA x y]
    _ = inner ℝ (matrixCLM A x) y := by rw [real_inner_comm]; ring

private theorem hessMat_bilinear {d : ℕ} (U : GKEK.Pos d → ℝ) (qs : GKEK.Pos d)
    (x y : GKEK.Pos d) :
    fderiv ℝ (fderiv ℝ U) qs x y =
      inner ℝ x (matrixCLM (GKEK.hessMat U qs) y) := by
  apply bilinear_eq_matrixCLM
  intro i j
  rfl

private theorem fderiv_clm_apply_const
    {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (c : E → G →L[ℝ] H) (x v : E) (y : G)
    (hc : DifferentiableAt ℝ c x) :
    fderiv ℝ (fun z => (c z) y) x v = (fderiv ℝ c x v) y := by
  have h := fderiv_clm_apply hc (differentiableAt_const y)
  have hv := congrArg (fun L : E →L[ℝ] H => L v) h
  simpa [ContinuousLinearMap.fderiv] using hv


private theorem constantsSaddleExpansion {d : ℕ} (U : GKEK.Pos d → ℝ)
    (qs : GKEK.Pos d) (Hs lam1 : ℝ) (e : GKEK.Pos d)
    (hU : ContDiff ℝ 2 U) (hcrit : fderiv ℝ U qs = 0) (hheight : U qs = Hs)
    (_hunique : ∀ q, fderiv ℝ U q = 0 → U q = Hs → q = qs)
    (hA : GKEK.MorseIndexOne (GKEK.hessMat U qs) lam1 e)
    (hC3 : ∃ ρ > 0, ContDiffOn ℝ 3 U (Metric.ball qs ρ)) :
    GKEK.QuadSaddleExpansion U qs Hs (GKEK.hessMat U qs) := by
  rcases hC3 with ⟨ρ, hρ, hU3⟩
  let F : GKEK.Pos d → ℝ := fun ξ =>
    U (qs + ξ) - Hs - quadForm (GKEK.hessMat U qs) ξ
  refine ⟨⟨ρ, hρ, hU3⟩, ?_⟩
  have hWopen : IsOpen (Metric.ball (0 : GKEK.Pos d) ρ) := Metric.isOpen_ball
  have hWconvex : Convex ℝ (Metric.ball (0 : GKEK.Pos d) ρ) := convex_ball _ _
  have hW0 : (0 : GKEK.Pos d) ∈ Metric.ball 0 ρ := by
    simpa [Metric.mem_ball] using hρ
  have hTranslate : ContDiffOn ℝ 3 (fun ξ : GKEK.Pos d => qs + ξ)
      (Metric.ball 0 ρ) := by
    fun_prop
  have hTranslateMaps : Set.MapsTo (fun ξ : GKEK.Pos d => qs + ξ)
      (Metric.ball 0 ρ) (Metric.ball qs ρ) := by
    intro ξ hξ
    simpa [Metric.mem_ball, dist_eq_norm] using hξ
  have hShift : ContDiffOn ℝ 3 (fun ξ : GKEK.Pos d => U (qs + ξ))
      (Metric.ball 0 ρ) := by
    exact hU3.comp hTranslate hTranslateMaps
  have hQuad : ContDiff ℝ 3 (quadForm (GKEK.hessMat U qs)) := by
    change ContDiff ℝ 3 (fun ξ => (1 / 2) *
      inner ℝ ξ (matrixCLM (GKEK.hessMat U qs) ξ))
    have hPair : ContDiff ℝ 3
        (fun ξ : GKEK.Pos d => (ξ, matrixCLM (GKEK.hessMat U qs) ξ)) := by
      exact contDiff_id.prodMk (matrixCLM (GKEK.hessMat U qs)).contDiff
    have hInner : ContDiff ℝ 3
        (fun ξ : GKEK.Pos d => inner ℝ ξ (matrixCLM (GKEK.hessMat U qs) ξ)) := by
      exact contDiff_inner.comp hPair
    exact contDiff_const.mul hInner
  have hQuadOn : ContDiffOn ℝ 3 (quadForm (GKEK.hessMat U qs))
      (Metric.ball 0 ρ) := hQuad.contDiffOn
  have hF3 : ContDiffOn ℝ 3 F (Metric.ball 0 ρ) := by
    change ContDiffOn ℝ 3
      (fun ξ => (U (qs + ξ) - Hs) - quadForm (GKEK.hessMat U qs) ξ)
      (Metric.ball 0 ρ)
    exact (hShift.sub contDiffOn_const).sub hQuadOn
  have hF0 : F 0 = 0 := by
    simp [F, quadForm, hheight]
  have hSdiff (ξ : GKEK.Pos d) :
      DifferentiableAt ℝ (fun z : GKEK.Pos d => U (qs + z)) ξ := by
    exact (hU.differentiable (by norm_num) (qs + ξ)).comp ξ (by fun_prop)
  have hQdiff (ξ : GKEK.Pos d) :
      DifferentiableAt ℝ (quadForm (GKEK.hessMat U qs)) ξ := by
    exact hQuad.differentiable (by norm_num) ξ
  have hFderiv (ξ : GKEK.Pos d) :
      fderiv ℝ F ξ =
        fderiv ℝ (fun z : GKEK.Pos d => U (qs + z)) ξ -
          fderiv ℝ (quadForm (GKEK.hessMat U qs)) ξ := by
    change fderiv ℝ
      ((fun z : GKEK.Pos d => U (qs + z) - Hs) -
        quadForm (GKEK.hessMat U qs)) ξ = _
    rw [fderiv_sub (hSdiff ξ |>.sub_const Hs) (hQdiff ξ), fderiv_sub_const]
  have hShiftFderiv (ξ : GKEK.Pos d) :
      fderiv ℝ (fun z : GKEK.Pos d => U (qs + z)) ξ = fderiv ℝ U (qs + ξ) := by
    simpa only [add_comm] using
      (fderiv_comp_add_right (𝕜 := ℝ) (f := U) (x := ξ) qs)
  have hDF0 : fderiv ℝ F 0 = 0 := by
    have hQ0 : fderiv ℝ (quadForm (GKEK.hessMat U qs)) 0 = 0 := by
      ext ξ
      rw [quadForm_fderiv (GKEK.hessMat U qs) hA.1 0 ξ]
      simp [matrixCLM_apply]
    ext ξ
    rw [hFderiv 0, hShiftFderiv 0]
    simp only [add_zero]
    rw [hcrit, hQ0]
    simp
  have hD2F0 : fderiv ℝ (fderiv ℝ F) 0 = 0 := by
    have hFAt : ContDiffAt ℝ 3 F 0 := hF3.contDiffAt (hWopen.mem_nhds hW0)
    have hFGradAt : ContDiffAt ℝ 2 (fderiv ℝ F) 0 :=
      hFAt.fderiv_right (by norm_num)
    have hFGradDiff : DifferentiableAt ℝ (fun z => fderiv ℝ F z) 0 :=
      hFGradAt.differentiableAt (by norm_num)
    have hUGradDiff : DifferentiableAt ℝ (fun q => fderiv ℝ U q) qs := by
      exact (hU.fderiv_right (m := 1) (by norm_num)).differentiable
        (by norm_num) qs
    have hTdiff : Differentiable ℝ (matrixCLM (GKEK.hessMat U qs)) :=
      (matrixCLM (GKEK.hessMat U qs)).differentiable
    have hFirstEvalDiff (ξ : GKEK.Pos d) :
        DifferentiableAt ℝ (fun z => fderiv ℝ U (qs + z) ξ) 0 := by
      have hEval : DifferentiableAt ℝ (fun q => fderiv ℝ U q ξ) qs :=
        hUGradDiff.clm_apply (differentiableAt_const ξ)
      have hShiftDiff : DifferentiableAt ℝ (fun z : GKEK.Pos d => qs + z) 0 := by
        fun_prop
      have hEvalAt : DifferentiableAt ℝ (fun q => fderiv ℝ U q ξ) (qs + 0) := by
        simpa only [add_zero] using hEval
      exact hEvalAt.comp 0 hShiftDiff
    have hInnerEvalDiff (ξ : GKEK.Pos d) :
        DifferentiableAt ℝ (fun z => inner ℝ (matrixCLM (GKEK.hessMat U qs) z) ξ) 0 := by
      exact DifferentiableAt.inner ℝ (hTdiff 0) (differentiableAt_const ξ)
    have hFirstEvalDeriv (η ξ : GKEK.Pos d) :
        fderiv ℝ (fun z => fderiv ℝ U (qs + z) ξ) 0 η =
          fderiv ℝ (fun q => fderiv ℝ U q ξ) qs η := by
      have h := fderiv_comp_add_right (𝕜 := ℝ)
        (f := fun q : GKEK.Pos d => fderiv ℝ U q ξ) (x := 0) qs
      simpa only [add_comm, add_zero] using
        congrArg (fun L : GKEK.Pos d →L[ℝ] ℝ => L η) h
    have hGradUEvalDeriv (η ξ : GKEK.Pos d) :
        fderiv ℝ (fun q => fderiv ℝ U q ξ) qs η =
          fderiv ℝ (fderiv ℝ U) qs η ξ := by
      exact fderiv_clm_apply_const (fun q => fderiv ℝ U q) qs η ξ hUGradDiff
    have hInnerEvalDeriv (η ξ : GKEK.Pos d) :
        fderiv ℝ (fun z => inner ℝ (matrixCLM (GKEK.hessMat U qs) z) ξ) 0 η =
          inner ℝ (matrixCLM (GKEK.hessMat U qs) η) ξ := by
      rw [fderiv_inner_apply ℝ (hTdiff 0) (differentiableAt_const ξ) η]
      simp [ContinuousLinearMap.fderiv]
    have hFderivApply (z ξ : GKEK.Pos d) :
        fderiv ℝ F z ξ =
          fderiv ℝ U (qs + z) ξ - inner ℝ (matrixCLM (GKEK.hessMat U qs) z) ξ := by
      rw [hFderiv z, hShiftFderiv z]
      change fderiv ℝ U (qs + z) ξ -
        fderiv ℝ (quadForm (GKEK.hessMat U qs)) z ξ = _
      rw [quadForm_fderiv (GKEK.hessMat U qs) hA.1 z ξ]
    ext η ξ
    have hScalarEq :
        (fun z : GKEK.Pos d => fderiv ℝ F z ξ) =
          (fun z => fderiv ℝ U (qs + z) ξ -
            inner ℝ (matrixCLM (GKEK.hessMat U qs) z) ξ) := by
      funext z
      exact hFderivApply z ξ
    have hDerivativeEq := congrArg (fun g : GKEK.Pos d → ℝ => fderiv ℝ g 0 η) hScalarEq
    calc
      (fderiv ℝ (fderiv ℝ F) 0 η) ξ =
          fderiv ℝ (fun z : GKEK.Pos d => fderiv ℝ F z ξ) 0 η := by
            symm
            exact fderiv_clm_apply_const (fun z => fderiv ℝ F z) 0 η ξ hFGradDiff
      _ = fderiv ℝ (fun z => fderiv ℝ U (qs + z) ξ -
          inner ℝ (matrixCLM (GKEK.hessMat U qs) z) ξ) 0 η := hDerivativeEq
      _ = fderiv ℝ (fun z => fderiv ℝ U (qs + z) ξ) 0 η -
          fderiv ℝ (fun z => inner ℝ (matrixCLM (GKEK.hessMat U qs) z) ξ) 0 η := by
            change fderiv ℝ
              ((fun z => fderiv ℝ U (qs + z) ξ) -
                (fun z => inner ℝ (matrixCLM (GKEK.hessMat U qs) z) ξ)) 0 η = _
            rw [fderiv_sub (hFirstEvalDiff ξ) (hInnerEvalDiff ξ)]
            simp only [sub_apply]
      _ = fderiv ℝ (fderiv ℝ U) qs η ξ -
          inner ℝ (matrixCLM (GKEK.hessMat U qs) η) ξ := by
            rw [hFirstEvalDeriv η ξ, hGradUEvalDeriv η ξ, hInnerEvalDeriv η ξ]
      _ = 0 := by
            rw [hessMat_bilinear U qs η ξ,
              matrixCLM_inner_comm (GKEK.hessMat U qs) hA.1 η ξ,
              real_inner_comm]
            simp
  obtain ⟨r, C, hr, hC, hball, hbound⟩ :=
    constantsC3TaylorRemainder hWopen hWconvex hW0 F hF3 hF0 hDF0 hD2F0
  have hFBigO : F =O[𝓝 (0 : GKEK.Pos d)] (fun ξ => ‖ξ‖ ^ 3) := by
    rw [isBigO_iff]
    refine ⟨C, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : GKEK.Pos d) hr] with ξ hξ
    have hξnorm : ‖ξ‖ < r := by
      simpa [Metric.mem_ball] using hξ
    simpa only [F, Real.norm_eq_abs, norm_pow,
      abs_of_nonneg (norm_nonneg ξ)] using (hbound ξ hξnorm).1
  have hTargetEq :
      (fun ξ : GKEK.Pos d => U (qs + ξ) - Hs -
        (1 / 2) * (WithLp.ofLp ξ ⬝ᵥ GKEK.hessMat U qs *ᵥ WithLp.ofLp ξ)) = F := by
    funext ξ
    simp [F, quadForm_eq_dotProduct]
  rw [hTargetEq]
  exact hFBigO

set_option linter.style.longLine false
set_option linter.unusedVariables false in
/-- The constants step in the proof of Lemma (lem:ek-morse-global), sourced: choose one
friction-independent orientation and chart-dependent constants controlling the local sides, annular
separation, compact-sublevel neighborhood, and admissible bridges. -/
theorem lemEkMorseGlobalConstants {d : ℕ} (U : GKEK.Pos d → ℝ)
    (qa qb qs : GKEK.Pos d)
    (lam1 : ℝ)
    (e₀ : GKEK.Pos d)
    (hM : GKEK.MorseDoubleWell U qa qb qs lam1 e₀) : ∃ e : GKEK.Pos d, (e = e₀ ∨ e = -e₀)
    ∧ ∀ (γ : ℝ), 0 < γ → ∀ (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d), GKEK.DiffChart γ (GKEK.qsNormal γ lam1 e) E P (GKEK.qsDiff γ lam1) → let Hs := GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0);
    let μ := GKEK.qsRate γ lam1;
    let a := GKEK.qsDiff γ lam1;
    let z : GKEK.Phase d := GKEK.Phase.mk qs 0;
    let n := GKEK.qsNormal γ lam1 e;
    let g : ℝ → ℝ := fun s => μ / (2 * a) * s ^ 2;
    let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun y => (1 / 2) * GKEK.hamHessForm (GKEK.hessMat U qs) (E y);
    let Φ : GKEK.Chart (2 * d - 1) → GKEK.Phase d := fun c => z + P c;
    let Uρ : ℝ → Set (GKEK.Phase d) := fun ρ => Φ '' (WithLp.toLp 2 '' ({s | g s < ρ} ×ˢ {y | G y < ρ}));
    let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y => GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y);
    let L : Set (GKEK.Phase d) := {x | GKEK.ham U x < Hs};
    let Ca := connectedComponentIn L (GKEK.Phase.mk qa 0);
    let Cb := connectedComponentIn L (GKEK.Phase.mk qb 0); ∃ c₁ C₁ C₂ ρ₁ c₀ dist₀ rprof Cprof rsprof r₁ : ℝ, 0 < c₁
    ∧ 0 < C₁
    ∧ 0 < C₂
    ∧ 0 < ρ₁
    ∧ 0 < c₀
    ∧ 0 < dist₀
    ∧ 0 < rprof
    ∧ 0 ≤ Cprof
    ∧ 0 < rsprof
    ∧ 4 * rsprof < rprof
    ∧ 0 < r₁
    ∧ r₁ ≤ rsprof
    ∧ (∀ y, c₁ * ‖y‖ ^ 2 ≤ G y
    ∧ G y ≤ C₁ * ‖y‖ ^ 2)
    ∧ (∀ s y, g s < ρ₁ → G y < ρ₁ → ‖fderiv ℝ (fun y' => R s y') y‖ ≤ C₂ * (|s| + ‖y‖) ^ 2)
    ∧ (∀ s y, g s < ρ₁ → G y < ρ₁ → |R s y| ≤ (g s + G y) / 8)
    ∧ GKEK.Phase.mk qa 0 ∉ closure (Uρ ρ₁)
    ∧ GKEK.Phase.mk qb 0 ∉ closure (Uρ ρ₁)
    ∧ let L : Set (GKEK.Phase d) := {x | GKEK.ham U x < Hs};
    let Ca := connectedComponentIn L (GKEK.Phase.mk qa 0);
    let Cb := connectedComponentIn L (GKEK.Phase.mk qb 0);
    let sOf : GKEK.Phase d → ℝ := fun x => inner ℝ n (x - z);
    let Sminus := Uρ ρ₁ ∩ {x | GKEK.ham U x < Hs} ∩ {x | sOf x < 0};
    let Splus := Uρ ρ₁ ∩ {x | GKEK.ham U x < Hs} ∩ {x | 0 < sOf x}; Sminus ⊆ Ca
    ∧ Splus ⊆ Cb
    ∧ Ca ∩ Uρ ρ₁ = Sminus
    ∧ Cb ∩ Uρ ρ₁ = Splus
    ∧ (∀ ρ ∈ Ioo 0 ρ₁, let Uρsmall : Set (GKEK.Phase d) := Φ '' (WithLp.toLp 2 '' ({s | g s < ρ} ×ˢ {y | G y < ρ})); closure Ca ∩ closure Uρsmall ⊆ {x | sOf x ≤ 0}
    ∧ closure Cb ∩ closure Uρsmall ⊆ {x | 0 ≤ sOf x})
    ∧ let ρ' := ρ₁ / 2;
    let ρ₂ := ρ₁ / 4;
    let Uρ' : Set (GKEK.Phase d) := Φ '' (WithLp.toLp 2 '' ({s | g s < ρ'} ×ˢ {y | G y < ρ'}));
    let Uρ₂ : Set (GKEK.Phase d) := Φ '' (WithLp.toLp 2 '' ({s | g s < ρ₂} ×ˢ {y | G y < ρ₂})); (∀ r x, 0 < r → r ≤ 3 * ρ₂ / 8 → GKEK.ham U x < Hs + r → x ∈ closure Uρ' \ Uρ₂ → c₀ ≤ |inner ℝ n (x - z)|)
    ∧ (∀ x, (∃ y ∈ closure Ca, dist x y < 2 * dist₀) → (∃ y ∈ closure Cb, dist x y < 2 * dist₀) → x ∈ Uρ₂)
    ∧ (∀ x ∈ closure Cb, ∀ y ∈ closure Uρ' ∩ {y | inner ℝ n (y - z) ≤ -c₀}, 2 * dist₀ < dist x y)
    ∧ (∀ x ∈ closure Ca, ∀ y ∈ closure Uρ' ∩ {y | c₀ ≤ inner ℝ n (y - z)}, 2 * dist₀ < dist x y)
    ∧ (∀ y ∈ closure Cb, 2 * dist₀ < dist (GKEK.Phase.mk qa 0) y)
    ∧ (∀ y ∈ closure Ca, 2 * dist₀ < dist (GKEK.Phase.mk qb 0) y)
    ∧ ∀ rstar ∈ Ioc 0 r₁, let I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))) := ({s | g s < 4 * rstar}, {y | G y < rstar});
    let N : Set (GKEK.Phase d) := GKEK.bridge z P I;
    let Wstar : Set (GKEK.Phase d) := {x | GKEK.ham U x < Hs + rstar / 8}; 4 * rstar < ρ₂
    ∧ rstar / 8 ≤ 3 * ρ₂ / 8
    ∧ max (U qa) (U qb) < Hs - 2 * rstar
    ∧ (∀ x ∈ Wstar, ∃ y ∈ closure Ca ∪ closure Cb, dist x y < dist₀)
    ∧ Phase.mk qa 0 ∉ closure N
    ∧ Phase.mk qb 0 ∉ closure N
    ∧ GKEK.DiffProfiles U z P Hs rstar I rprof g G (fun t => Cprof * t ^ (3 / 2 : ℝ)) := by
  classical
  have hd : 0 < d := by
    by_contra h
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos h
    subst d
    have hnorm : ‖e₀‖ = 1 := hM.index.2.2.1
    have he0 : e₀ = 0 := Subsingleton.elim _ _
    rw [he0, norm_zero] at hnorm
    norm_num at hnorm
  obtain ⟨e, he, hOrientAll⟩ :=
    lemEkMorseGlobalUniformOrientation U qa qb qs lam1 e₀ hM
  refine ⟨e, he, ?_⟩
  intro γ hγ E P hChart
  let Hs := GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)
  let A := GKEK.hessMat U qs
  let μ := GKEK.qsRate γ lam1
  let a := GKEK.qsDiff γ lam1
  let z : GKEK.Phase d := GKEK.Phase.mk qs 0
  let n := GKEK.qsNormal γ lam1 e
  let g : ℝ → ℝ := fun s => μ / (2 * a) * s ^ 2
  let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
    fun y => (1 / 2) * GKEK.hamHessForm A (E y)
  let Φ : GKEK.Chart (2 * d - 1) → GKEK.Phase d := fun c => z + P c
  let Uρ : ℝ → Set (GKEK.Phase d) := fun ρ =>
    Φ '' (WithLp.toLp 2 '' ({s | g s < ρ} ×ˢ {y | G y < ρ}))
  let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
    fun s y => GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
  let L : Set (GKEK.Phase d) := {x | GKEK.ham U x < Hs}
  let Ca := connectedComponentIn L (GKEK.Phase.mk qa 0)
  let Cb := connectedComponentIn L (GKEK.Phase.mk qb 0)
  have hOrient := hOrientAll γ hγ E P hChart
  rcases hOrient with ⟨ρori, ρsmall, hρsmall, hρless, hOrientData⟩
  have hBounds := lemEkMorseGlobalLocalBounds U qa qb qs lam1 e₀ e hM he γ hγ E P hChart
  rcases hBounds with ⟨c₁, C₁, C₂, ρlb, hc₁, hRest⟩
  rcases hRest with ⟨hC₁, hRest⟩
  rcases hRest with ⟨hC₂, hRest⟩
  rcases hRest with ⟨hρlb, hRest⟩
  rcases hRest with ⟨hQuad, hRest⟩
  rcases hRest with ⟨hDeriv, hRest⟩
  rcases hRest with ⟨hRbound, hRest⟩
  rcases hRest with ⟨hqaBound, hRest⟩
  rcases hRest with ⟨hqbBound, hEnergy⟩
  have hIndex : GKEK.MorseIndexOne A lam1 e := by
    rcases he with he0 | hem
    · subst e
      exact hM.index
    · subst e
      rcases hM.index with ⟨hSym, hlam, hnorm, heig, hpos⟩
      refine ⟨hSym, hlam, ?_, ?_, ?_⟩
      · simpa using hnorm
      · change A *ᵥ (-(WithLp.ofLp e₀)) = (-lam1) • (-(WithLp.ofLp e₀))
        change A *ᵥ WithLp.ofLp e₀ = (-lam1) • WithLp.ofLp e₀ at heig
        rw [Matrix.mulVec_neg, heig]
        module
      · intro v hv hv0
        apply hpos v ?_ hv0
        simpa using hv
  have hExp : GKEK.QuadSaddleExpansion U qs Hs A :=
    constantsSaddleExpansion U qs Hs lam1 e₀ hM.c2 hM.crit
      (by simpa [Hs] using hM.height) (by simpa [Hs] using hM.unique) hM.index hM.c3
  have hProfileResult :=
    propEkQuadraticProfiles hd U γ hγ qs Hs A lam1 e hIndex hExp E P hChart
  rcases hProfileResult with ⟨rprof, Cprof, rsprof, hrprof, hRest⟩
  rcases hRest with ⟨hCprof, hRest⟩
  rcases hRest with ⟨hrsprof, hRest⟩
  rcases hRest with ⟨h4rsprof, hProfiles⟩
  let ρ₁ : ℝ := min ρlb ρsmall / 2
  let ρ' : ℝ := ρ₁ / 2
  let ρ₂ : ℝ := ρ₁ / 4
  let Uρ' : Set (GKEK.Phase d) := Uρ ρ'
  let Uρ₂ : Set (GKEK.Phase d) := Uρ ρ₂
  let sOf : GKEK.Phase d → ℝ := fun x => inner ℝ n (x - z)
  have hρ₁ : 0 < ρ₁ := by
    dsimp [ρ₁]
    positivity
  have hρlb : ρ₁ < ρlb := by
    dsimp [ρ₁]
    have hmin : min ρlb ρsmall ≤ ρlb := min_le_left _ _
    linarith
  have hρsmall' : ρ₁ < ρsmall := by
    dsimp [ρ₁]
    have hmin : min ρlb ρsmall ≤ ρsmall := min_le_right _ _
    linarith
  have hρori : ρ₁ < ρori := hρsmall'.trans hρless
  have hρ'pos : 0 < ρ' := by dsimp [ρ']; positivity
  have hρ2pos : 0 < ρ₂ := by dsimp [ρ₂]; positivity
  have hρ2small : ρ₂ < ρ₁ := by dsimp [ρ₂]; linarith
  have hgcont : Continuous g := by fun_prop
  have hGcont : Continuous G := by
    dsimp [G]
    exact continuous_const.mul ((constantsHamHessFormContinuous A).comp E.continuous)
  have hρ1smallBox := constantsBoxClosureSubset z P g G ρ₁ ρsmall hρsmall'
    hgcont hGcont
  have hρ1oriBox := constantsBoxClosureSubset z P g G ρ₁ ρori hρori
    hgcont hGcont
  have hρ1lbBox := constantsBoxClosureSubset z P g G ρ₁ ρlb hρlb
    hgcont hGcont
  have hρ'small : ρ' < ρ₁ := by
    change ρ₁ / 2 < ρ₁
    linarith [hρ₁]
  have hρ'smallBox := constantsBoxClosureSubset z P g G ρ' ρ₁ hρ'small
    hgcont hGcont
  have hρ2box := constantsBoxClosureSubset z P g G ρ₂ ρ₁ hρ2small
    hgcont hGcont
  have hOrientSigns := hOrientData
  rcases hOrientSigns with ⟨hSminusOri, hSplusOri, hSignA, hSignB⟩
  have hCoords (ρ : ℝ) (x : GKEK.Phase d) (hx : x ∈ Uρ ρ) :
      ∃ s y, g s < ρ ∧ G y < ρ ∧ x = Φ (WithLp.toLp 2 (s, y)) := by
    rcases hx with ⟨c, ⟨v, hv, hvc⟩, hxc⟩
    rcases v with ⟨s, y⟩
    have hv' : g s < ρ ∧ G y < ρ := by
      simpa only [Set.mem_prod, Set.mem_ofPred_eq] using hv
    refine ⟨s, y, hv'.1, hv'.2, ?_⟩
    have hEq : Φ (WithLp.toLp 2 (s, y)) = x := by
      calc
        Φ (WithLp.toLp 2 (s, y)) = Φ c := by rw [hvc]
        _ = x := hxc
    exact hEq.symm
  have hChartSof (s : ℝ) (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
      sOf (Φ (WithLp.toLp 2 (s, y))) = s := by
    change inner ℝ n ((z + P (WithLp.toLp 2 (s, y))) - z) = s
    have hvec : (z + P (WithLp.toLp 2 (s, y))) - z =
        P (WithLp.toLp 2 (s, y)) := by abel
    rw [hvec]
    exact constantsChartInner γ lam1 hγ n E P hChart s y
  have hg0 : g 0 = 0 := by simp [g]
  have hG0 : G 0 = 0 := by simp [G, GKEK.hamHessForm, GKEK.Phase.q, GKEK.Phase.p]
  have hzBox (ρ : ℝ) (hρ : 0 < ρ) : z ∈ Uρ ρ := by
    refine ⟨WithLp.toLp 2 (0, 0), ?_, ?_⟩
    · refine ⟨(0, 0), ?_, rfl⟩
      change g 0 < ρ ∧ G 0 < ρ
      rw [hg0, hG0]
      exact ⟨hρ, hρ⟩
    · simp [Φ, z]
  have hU1Energy : ∀ x ∈ Uρ ρ₁, GKEK.ham U x ≤ Hs + 2 * ρ₁ := by
    intro x hx
    obtain ⟨s, y, hgs, hGy, rfl⟩ := hCoords ρ₁ x hx
    have hgs' : g s < ρlb := hgs.trans hρlb
    have hGy' : G y < ρlb := hGy.trans hρlb
    have hE := hEnergy s y hgs' hGy'
    have hGnonneg : 0 ≤ G y :=
      le_trans (mul_nonneg (le_of_lt hc₁) (sq_nonneg ‖y‖)) (hQuad y).1
    have hUpper : GKEK.ham U (Φ (WithLp.toLp 2 (s, y))) ≤
        Hs - (7 / 8 : ℝ) * g s + (9 / 8) * G y := by
      simpa [Φ, Hs, g, G] using hE.2
    have hGsmall : G y ≤ ρ₁ := le_of_lt hGy
    linarith
  have hU1subset : Uρ ρ₁ ⊆ {x | GKEK.ham U x ≤ Hs + 2 * ρ₁} := hU1Energy
  have hU1closedEnergy : closure (Uρ ρ₁) ⊆ {x | GKEK.ham U x ≤ Hs + 2 * ρ₁} := by
    exact closure_minimal hU1subset (isClosed_le
      (GKEK.Internal.Standing.hamiltonianSublevels hd U qa qb hM.standing).1 continuous_const)
  have hHamCont : Continuous (GKEK.ham U) :=
    (GKEK.Internal.Standing.hamiltonianSublevels hd U qa qb hM.standing).1
  have hHamCompact := (GKEK.Internal.Standing.hamiltonianSublevels hd U qa qb hM.standing).2.1
  have hU'compact : IsCompact (closure Uρ') := by
    apply (hHamCompact (Hs + 2 * ρ₁)).of_isClosed_subset isClosed_closure
    intro x hx
    exact hU1closedEnergy (closure_mono (by
      intro y hy
      exact hρ'smallBox (subset_closure hy)) hx)
  have hSubRaw := lemEkMorseGlobalSublevelClosure U qa qb hM.standing
  have hSub : (GKEK.Phase.mk qa 0 ∈ Ca ∧ GKEK.Phase.mk qb 0 ∈ Cb ∧
      Disjoint Ca Cb ∧ ∀ x, (x ∈ L ↔ x ∈ Ca ∨ x ∈ Cb)) ∧
      {x | GKEK.ham U x ≤ Hs} = closure Ca ∪ closure Cb := by
    simpa only [Hs, L, Ca, Cb] using hSubRaw
  rcases hSub with ⟨⟨hqaCa, hqbCb, hDisjoint, hLcases⟩, hClosedLevel⟩
  have hCaClosedSub : closure Ca ⊆ {x | GKEK.ham U x ≤ Hs} := by
    apply closure_minimal
    · intro x hx
      have hxL : x ∈ L := connectedComponentIn_subset L (GKEK.Phase.mk qa 0) hx
      change GKEK.ham U x < Hs at hxL
      exact le_of_lt hxL
    · exact isClosed_le hHamCont continuous_const
  have hCbClosedSub : closure Cb ⊆ {x | GKEK.ham U x ≤ Hs} := by
    apply closure_minimal
    · intro x hx
      have hxL : x ∈ L := connectedComponentIn_subset L (GKEK.Phase.mk qb 0) hx
      change GKEK.ham U x < Hs at hxL
      exact le_of_lt hxL
    · exact isClosed_le hHamCont continuous_const
  have hCaCompact : IsCompact (closure Ca) := by
    apply (hHamCompact Hs).of_isClosed_subset isClosed_closure
    exact hCaClosedSub
  have hCbCompact : IsCompact (closure Cb) := by
    apply (hHamCompact Hs).of_isClosed_subset isClosed_closure
    exact hCbClosedSub
  have hCaNonempty : (closure Ca).Nonempty := ⟨GKEK.Phase.mk qa 0, subset_closure hqaCa⟩
  have hCbNonempty : (closure Cb).Nonempty := ⟨GKEK.Phase.mk qb 0, subset_closure hqbCb⟩
  have hTouchRaw := lemEkMorseGlobalTouchPointCritical U qa qb qs hM.standing
    hM.c2 hM.crit hM.height hM.unique
  have hTouch : closure Ca ∩ closure Cb = {z} := by
    simpa only [Hs, L, Ca, Cb, z] using hTouchRaw
  have hAB : closure Ca ∩ closure Cb ⊆ Uρ₂ := by
    intro x hx
    rw [hTouch] at hx
    have hxz : x = z := by simpa using hx
    rw [hxz]
    exact hzBox ρ₂ hρ2pos
  have hVopen : IsOpen Uρ₂ := by
    exact constantsBoxOpen z P g G ρ₂ hgcont hGcont
  have hHamiltonian := GKEK.Internal.Standing.hamiltonianSublevels hd U qa qb hM.standing
  rcases hHamiltonian with ⟨_hcont, _hcompact, _hminima, hStrictMin⟩
  have hqa0qb0 : GKEK.Phase.mk qa 0 ≠ GKEK.Phase.mk qb 0 := by
    intro h
    have hq : qa = qb := by
      have hq := congrArg GKEK.Phase.q h
      simpa [GKEK.Phase.q, GKEK.Phase.mk] using hq
    exact hM.standing.ne hq
  have hHeightGap' := GKEK.Internal.Wells.separator_strict_height_gap
    ⟨GKEK.ham U, hHamCont⟩ (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)
    hqa0qb0
    (constantsStrictBall (hStrictMin _ (by simp)))
    (constantsStrictBall (hStrictMin _ (by simp)))
  have hHeightGap : max (U qa) (U qb) < Hs := by
    have hGapRaw :
        max (GKEK.ham U (GKEK.Phase.mk qa 0))
          (GKEK.ham U (GKEK.Phase.mk qb 0)) <
          GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0) := by
      rw [← GKEK.Internal.Wells.phaseCommunicationHeight_ham U hHamCont
        (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)]
      exact hHeightGap'
    simpa [Hs, GKEK.ham, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using hGapRaw
  have hlam : 0 < lam1 := hM.index.2.1
  have hμ : 0 < μ := by
    dsimp [μ, GKEK.qsRate]
    have hsqrt : γ < Real.sqrt (γ ^ 2 + 4 * lam1) := by
      apply Real.lt_sqrt_of_sq_lt
      nlinarith only [hγ, hlam]
    linarith
  have ha : 0 < a := by
    dsimp [a, GKEK.qsDiff]
    positivity
  let α : ℝ := μ / (2 * a)
  have hα : 0 < α := by
    dsimp [α]
    exact div_pos hμ (mul_pos (by norm_num) ha)
  let c₀ : ℝ := Real.sqrt (4 * ρ₂ / (9 * α))
  have hc₀ : 0 < c₀ := by
    dsimp [c₀]
    apply Real.sqrt_pos.2
    positivity
  have hc₀sq : c₀ ^ 2 = 4 * ρ₂ / (9 * α) := by
    dsimp [c₀]
    rw [Real.sq_sqrt]
    positivity
  have hAnnular : ∀ r x, 0 < r → r ≤ 3 * ρ₂ / 8 →
      GKEK.ham U x < Hs + r → x ∈ closure Uρ' \ Uρ₂ → c₀ ≤ |sOf x| := by
    intro r x hr hrsmall hxenergy hxann
    obtain ⟨hxclose, hxnot⟩ := hxann
    have hx1 : x ∈ Uρ ρ₁ := hρ'smallBox hxclose
    obtain ⟨s, y, hgs, hGy, hxEq⟩ := hCoords ρ₁ x hx1
    have hgs' : g s < ρlb := hgs.trans hρlb
    have hGy' : G y < ρlb := hGy.trans hρlb
    have hE := hEnergy s y hgs' hGy'
    have hlow : Hs - (9 / 8 : ℝ) * g s + (7 / 8) * G y ≤ GKEK.ham U x := by
      simpa [hxEq, Φ, Hs, g, G] using hE.1
    have hOut : ρ₂ ≤ g s ∨ ρ₂ ≤ G y := by
      by_contra hnotOut
      have hgsNot : ¬ ρ₂ ≤ g s := by
        intro h
        exact hnotOut (Or.inl h)
      have hGyNot : ¬ ρ₂ ≤ G y := by
        intro h
        exact hnotOut (Or.inr h)
      have hsmallBox : g s < ρ₂ ∧ G y < ρ₂ :=
        ⟨lt_of_not_ge hgsNot, lt_of_not_ge hGyNot⟩
      apply hxnot
      rw [hxEq]
      exact ⟨WithLp.toLp 2 (s, y), ⟨(s, y), hsmallBox, rfl⟩, rfl⟩
    have hgLower : 4 * ρ₂ / 9 ≤ g s := by
      rcases hOut with hgs2 | hGy2
      · have hfrac : 4 * ρ₂ / 9 ≤ ρ₂ := by linarith [hρ2pos]
        exact hfrac.trans hgs2
      · have hxUpper : GKEK.ham U x < Hs + 3 * ρ₂ / 8 :=
          hxenergy.trans_le (by linarith)
        linarith
    have hgEq : g s = α * s ^ 2 := by
      simp [g, α]
    have hquot : (4 * ρ₂ / 9) / α ≤ s ^ 2 := by
      apply (div_le_iff₀ hα).2
      rw [hgEq] at hgLower
      simpa [mul_comm] using hgLower
    have hsq : c₀ ^ 2 ≤ |s| ^ 2 := by
      calc
        c₀ ^ 2 = 4 * ρ₂ / (9 * α) := hc₀sq
        _ = (4 * ρ₂ / 9) / α := by ring
        _ ≤ s ^ 2 := hquot
        _ = |s| ^ 2 := by symm; exact sq_abs s
    have hcs : c₀ ≤ |s| :=
      (sq_le_sq₀ (le_of_lt hc₀) (abs_nonneg s)).mp hsq
    have hsOf : sOf x = s := by
      rw [hxEq]
      change inner ℝ n ((z + P (WithLp.toLp 2 (s, y))) - z) = s
      have hvec : (z + P (WithLp.toLp 2 (s, y))) - z =
          P (WithLp.toLp 2 (s, y)) := by abel
      rw [hvec]
      exact constantsChartInner γ lam1 hγ n E P hChart s y
    simpa [hsOf] using hcs
  have hNoZero : ∀ x, x ∈ Uρ ρ₁ → GKEK.ham U x < Hs → sOf x ≠ 0 := by
    intro x hxBox hxL hs0
    obtain ⟨s, y, hgs, hGy, hxEq⟩ := hCoords ρ₁ x hxBox
    have hsCoord : sOf x = s := by rw [hxEq]; exact hChartSof s y
    have hsZero : s = 0 := by rw [← hsCoord]; exact hs0
    have hgs' : g s < ρlb := hgs.trans hρlb
    have hGy' : G y < ρlb := hGy.trans hρlb
    have hE := hEnergy s y hgs' hGy'
    have hGnonneg : 0 ≤ G y :=
      le_trans (mul_nonneg (le_of_lt hc₁) (sq_nonneg ‖y‖)) (hQuad y).1
    have hE' : Hs - (9 / 8 : ℝ) * g s + (7 / 8) * G y ≤
        GKEK.ham U (Φ (WithLp.toLp 2 (s, y))) := by
      simpa [Hs, g, G] using hE.1
    have hE0 : Hs ≤ GKEK.ham U (Φ (WithLp.toLp 2 (0, y))) := by
      have h : Hs + (7 / 8 : ℝ) * G y ≤
          GKEK.ham U (Φ (WithLp.toLp 2 (0, y))) := by
        simpa [hsZero, g] using hE'
      have hH : Hs ≤ Hs + (7 / 8 : ℝ) * G y :=
        le_add_of_nonneg_right (mul_nonneg (by norm_num) hGnonneg)
      exact hH.trans h
    have hxL' : GKEK.ham U (Φ (WithLp.toLp 2 (0, y))) < Hs := by
      have hLx : GKEK.ham U (Φ (WithLp.toLp 2 (s, y))) < Hs := by
        change GKEK.ham U x < Hs at hxL
        simpa [hxEq] using hxL
      simpa [hsZero] using hLx
    exact (not_lt_of_ge hE0) hxL'
  let Sminus : Set (GKEK.Phase d) :=
    Uρ ρ₁ ∩ L ∩ {x | sOf x < 0}
  let Splus : Set (GKEK.Phase d) :=
    Uρ ρ₁ ∩ L ∩ {x | 0 < sOf x}
  have hSminus : Sminus ⊆ Ca := by
    intro x hx
    rcases hx with ⟨⟨hxbox, hxL⟩, hxs⟩
    have hxOri : x ∈ Uρ ρori := hρ1oriBox (subset_closure hxbox)
    exact hSminusOri ⟨⟨hxOri, hxL⟩, hxs⟩
  have hSplus : Splus ⊆ Cb := by
    intro x hx
    rcases hx with ⟨⟨hxbox, hxL⟩, hxs⟩
    have hxOri : x ∈ Uρ ρori := hρ1oriBox (subset_closure hxbox)
    exact hSplusOri ⟨⟨hxOri, hxL⟩, hxs⟩
  have hCaIntersection : Ca ∩ Uρ ρ₁ = Sminus := by
    ext x
    constructor
    · rintro ⟨hxCa, hxbox⟩
      have hxL : x ∈ L := connectedComponentIn_subset L (GKEK.Phase.mk qa 0) hxCa
      have hxSmall : x ∈ Uρ ρsmall := hρ1smallBox (subset_closure hxbox)
      have hxsle : sOf x ≤ 0 := hSignA ⟨subset_closure hxCa, hxSmall⟩
      have hxsne : sOf x ≠ 0 := hNoZero x hxbox hxL
      have hxneg : sOf x < 0 := by
        by_contra hnot
        have hxge : 0 ≤ sOf x := le_of_not_gt hnot
        exact hxsne (le_antisymm hxsle hxge)
      exact ⟨⟨hxbox, hxL⟩, hxneg⟩
    · intro hx
      exact ⟨hSminus hx, hx.1.1⟩
  have hCbIntersection : Cb ∩ Uρ ρ₁ = Splus := by
    ext x
    constructor
    · rintro ⟨hxCb, hxbox⟩
      have hxL : x ∈ L := connectedComponentIn_subset L (GKEK.Phase.mk qb 0) hxCb
      have hxSmall : x ∈ Uρ ρsmall := hρ1smallBox (subset_closure hxbox)
      have hxsge : 0 ≤ sOf x := hSignB ⟨subset_closure hxCb, hxSmall⟩
      have hxsne : sOf x ≠ 0 := hNoZero x hxbox hxL
      have hxpos : 0 < sOf x := by
        by_contra hnot
        have hxle : sOf x ≤ 0 := le_of_not_gt hnot
        exact hxsne (le_antisymm hxle hxsge)
      exact ⟨⟨hxbox, hxL⟩, hxpos⟩
    · intro hx
      exact ⟨hSplus hx, hx.1.1⟩
  have hInnerSigns : ∀ ρ ∈ Ioo 0 ρ₁,
      closure Ca ∩ closure (Uρ ρ) ⊆ {x | sOf x ≤ 0} ∧
      closure Cb ∩ closure (Uρ ρ) ⊆ {x | 0 ≤ sOf x} := by
    intro ρ hρ
    have hρsmall : ρ < ρsmall := hρ.2.trans hρsmall'
    have hρBox := constantsBoxClosureSubset z P g G ρ ρsmall hρsmall hgcont hGcont
    constructor
    · intro x hx
      exact hSignA ⟨hx.1, hρBox hx.2⟩
    · intro x hx
      exact hSignB ⟨hx.1, hρBox hx.2⟩
  have hsOfcont : Continuous sOf := by
    dsimp [sOf]
    fun_prop
  let Bminus : Set (GKEK.Phase d) := closure Uρ' ∩ {x | sOf x ≤ -c₀}
  let Bplus : Set (GKEK.Phase d) := closure Uρ' ∩ {x | c₀ ≤ sOf x}
  have hBminusCompact : IsCompact Bminus := by
    apply hU'compact.inter_right
    exact isClosed_le hsOfcont continuous_const
  have hBplusCompact : IsCompact Bplus := by
    apply hU'compact.inter_right
    exact isClosed_le continuous_const hsOfcont
  have hCbBminusDisjoint : Disjoint (closure Cb) Bminus := by
    apply Set.disjoint_left.mpr
    intro x hxCb hxB
    have hxU1 : x ∈ Uρ ρ₁ := hρ'smallBox hxB.1
    have hxUsmall : x ∈ Uρ ρsmall := hρ1smallBox (subset_closure hxU1)
    have hsign := hSignB ⟨hxCb, hxUsmall⟩
    change 0 ≤ sOf x at hsign
    have hminus : sOf x ≤ -c₀ := hxB.2
    linarith [hminus, hsign, hc₀]
  have hCaBplusDisjoint : Disjoint (closure Ca) Bplus := by
    apply Set.disjoint_left.mpr
    intro x hxCa hxB
    have hxU1 : x ∈ Uρ ρ₁ := hρ'smallBox hxB.1
    have hxUsmall : x ∈ Uρ ρsmall := hρ1smallBox (subset_closure hxU1)
    have hsign := hSignA ⟨hxCa, hxUsmall⟩
    change sOf x ≤ 0 at hsign
    have hplus : c₀ ≤ sOf x := hxB.2
    linarith [hplus, hsign, hc₀]
  have hABclosures : closure (closure Ca) ∩ closure (closure Cb) ⊆ Uρ₂ := by
    simpa only [closure_closure] using hAB
  obtain ⟨δnear, hδnear, hNear⟩ :=
    constantsTwoCompactNeighborhood hCaCompact hCaNonempty hCbNonempty hABclosures hVopen
  obtain ⟨δminus, hδminus, hMinus⟩ :=
    constantsCompactSeparation hCbCompact hBminusCompact hCbBminusDisjoint
  obtain ⟨δplus, hδplus, hPlus⟩ :=
    constantsCompactSeparation hCaCompact hBplusCompact hCaBplusDisjoint
  have hqaNotCb : Disjoint ({GKEK.Phase.mk qa 0} : Set (GKEK.Phase d)) (closure Cb) := by
    apply Set.disjoint_left.mpr
    intro x hxqa hxCb
    have hxqa' : x = GKEK.Phase.mk qa 0 := by simpa using hxqa
    subst x
    have hqaInCaClosure : GKEK.Phase.mk qa 0 ∈ closure Ca := subset_closure hqaCa
    have hqaeqz : GKEK.Phase.mk qa 0 = z := by
      have hmem : GKEK.Phase.mk qa 0 ∈ closure Ca ∩ closure Cb := ⟨hqaInCaClosure, hxCb⟩
      have := hTouch ▸ hmem
      simpa using this
    have hhamEq : GKEK.ham U (GKEK.Phase.mk qa 0) = GKEK.ham U z :=
      congrArg (GKEK.ham U) hqaeqz
    have hzHam : GKEK.ham U z = Hs := by
      simp [z, Hs, GKEK.ham, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk, hM.height]
    have hqaLt : U qa < Hs := lt_of_le_of_lt (le_max_left _ _) hHeightGap
    have hqaHam : GKEK.ham U (GKEK.Phase.mk qa 0) = U qa := by
      simp [GKEK.ham, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]
    rw [hqaHam, hzHam] at hhamEq
    linarith
  have hqbNotCa : Disjoint ({GKEK.Phase.mk qb 0} : Set (GKEK.Phase d)) (closure Ca) := by
    apply Set.disjoint_left.mpr
    intro x hxqb hxCa
    have hxqb' : x = GKEK.Phase.mk qb 0 := by simpa using hxqb
    subst x
    have hqbInCbClosure : GKEK.Phase.mk qb 0 ∈ closure Cb := subset_closure hqbCb
    have hqbeqz : GKEK.Phase.mk qb 0 = z := by
      have hmem : GKEK.Phase.mk qb 0 ∈ closure Ca ∩ closure Cb := ⟨hxCa, hqbInCbClosure⟩
      have := hTouch ▸ hmem
      simpa using this
    have hhamEq : GKEK.ham U (GKEK.Phase.mk qb 0) = GKEK.ham U z :=
      congrArg (GKEK.ham U) hqbeqz
    have hzHam : GKEK.ham U z = Hs := by
      simp [z, Hs, GKEK.ham, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk, hM.height]
    have hqbLt : U qb < Hs := lt_of_le_of_lt (le_max_right _ _) hHeightGap
    have hqbHam : GKEK.ham U (GKEK.Phase.mk qb 0) = U qb := by
      simp [GKEK.ham, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]
    rw [hqbHam, hzHam] at hhamEq
    linarith
  have hqaSingletonCompact : IsCompact ({GKEK.Phase.mk qa 0} : Set (GKEK.Phase d)) := isCompact_singleton
  have hqbSingletonCompact : IsCompact ({GKEK.Phase.mk qb 0} : Set (GKEK.Phase d)) := isCompact_singleton
  obtain ⟨δqa, hδqa, hQa⟩ :=
    constantsCompactSeparation hqaSingletonCompact hCbCompact hqaNotCb
  obtain ⟨δqb, hδqb, hQb⟩ :=
    constantsCompactSeparation hqbSingletonCompact hCaCompact hqbNotCa
  let δmin : ℝ := min δnear (min δminus (min δplus (min δqa δqb)))
  let dist₀ : ℝ := δmin / 2
  have hδmin : 0 < δmin := by
    dsimp [δmin]
    positivity
  have hdist₀ : 0 < dist₀ := by
    dsimp [dist₀]
    linarith
  have hdistNear : dist₀ ≤ δnear := by
    dsimp [dist₀, δmin]
    have h := min_le_left δnear (min δminus (min δplus (min δqa δqb)))
    linarith
  have hdistMinus : dist₀ ≤ δminus := by
    dsimp [dist₀, δmin]
    have h₁ : min δnear (min δminus (min δplus (min δqa δqb))) ≤
        min δminus (min δplus (min δqa δqb)) := min_le_right _ _
    have h₂ : min δminus (min δplus (min δqa δqb)) ≤ δminus := min_le_left _ _
    linarith
  have hdistPlus : dist₀ ≤ δplus := by
    dsimp [dist₀, δmin]
    have h₁ : min δnear (min δminus (min δplus (min δqa δqb))) ≤
        min δminus (min δplus (min δqa δqb)) := min_le_right _ _
    have h₂ : min δminus (min δplus (min δqa δqb)) ≤ min δplus (min δqa δqb) := min_le_right _ _
    have h₃ : min δplus (min δqa δqb) ≤ δplus := min_le_left _ _
    linarith
  have hdistQa : dist₀ ≤ δqa := by
    dsimp [dist₀, δmin]
    have h₁ : min δnear (min δminus (min δplus (min δqa δqb))) ≤
        min δminus (min δplus (min δqa δqb)) := min_le_right _ _
    have h₂ : min δminus (min δplus (min δqa δqb)) ≤ min δplus (min δqa δqb) := min_le_right _ _
    have h₃ : min δplus (min δqa δqb) ≤ min δqa δqb := min_le_right _ _
    have h₄ : min δqa δqb ≤ δqa := min_le_left _ _
    linarith
  have hdistQb : dist₀ ≤ δqb := by
    dsimp [dist₀, δmin]
    have h₁ : min δnear (min δminus (min δplus (min δqa δqb))) ≤
        min δminus (min δplus (min δqa δqb)) := min_le_right _ _
    have h₂ : min δminus (min δplus (min δqa δqb)) ≤ min δplus (min δqa δqb) := min_le_right _ _
    have h₃ : min δplus (min δqa δqb) ≤ min δqa δqb := min_le_right _ _
    have h₄ : min δqa δqb ≤ δqb := min_le_right _ _
    linarith
  let Ksub : Set (GKEK.Phase d) :=
    {x | GKEK.ham U x ≤ Hs + 1 ∧ dist₀ ≤ Metric.infDist x (closure Ca ∪ closure Cb)}
  have hKsubClosed : IsClosed Ksub := by
    have hf : Continuous (fun x : GKEK.Phase d => Metric.infDist x (closure Ca ∪ closure Cb)) :=
      Metric.continuous_infDist_pt _
    exact (isClosed_le hHamCont continuous_const).inter (isClosed_le continuous_const hf)
  have hKsubCompact : IsCompact Ksub := by
    apply (hHamCompact (Hs + 1)).of_isClosed_subset hKsubClosed
    intro x hx
    exact hx.1
  have hKsubEnergy : ∀ x ∈ Ksub, Hs < GKEK.ham U x := by
    intro x hx
    by_contra hnot
    have hxLevel : GKEK.ham U x ≤ Hs := le_of_not_gt hnot
    have hxUnion : x ∈ closure Ca ∪ closure Cb := by
      have hx' : x ∈ {x | GKEK.ham U x ≤ Hs} := hxLevel
      rw [hClosedLevel] at hx'
      exact hx'
    have hzero : Metric.infDist x (closure Ca ∪ closure Cb) = 0 :=
      Metric.infDist_zero_of_mem hxUnion
    have hxδ' : dist₀ ≤ Metric.infDist x (closure Ca ∪ closure Cb) := hx.2
    have hxδ : dist₀ ≤ 0 := by rw [hzero] at hxδ'; exact hxδ'
    linarith [hdist₀]
  have hεgap : ∃ ε : ℝ, 0 < ε ∧ ∀ x,
      GKEK.ham U x < Hs + ε → GKEK.ham U x ≤ Hs + 1 →
      ¬ dist₀ ≤ Metric.infDist x (closure Ca ∪ closure Cb) := by
    by_cases hKnonempty : Ksub.Nonempty
    · obtain ⟨x₀, hx₀, hmin⟩ := hKsubCompact.exists_isMinOn hKnonempty hHamCont.continuousOn
      have hminGap : Hs < GKEK.ham U x₀ := hKsubEnergy x₀ hx₀
      let ε : ℝ := (GKEK.ham U x₀ - Hs) / 2
      refine ⟨ε, by dsimp [ε]; linarith, ?_⟩
      intro x hxenergy hxlevel hxδ
      have hxK : x ∈ Ksub := ⟨hxlevel, hxδ⟩
      have hminx := hmin (a := x) hxK
      have hupper : GKEK.ham U x < GKEK.ham U x₀ := by
        dsimp [ε] at hxenergy
        linarith
      exact (not_lt_of_ge hminx) hupper
    · refine ⟨1, by norm_num, ?_⟩
      intro x _ hxlevel hxδ
      exact hKnonempty ⟨x, hxlevel, hxδ⟩
  obtain ⟨ε, hε, hεgap⟩ := hεgap
  let gap : ℝ := Hs - max (U qa) (U qb)
  have hgap : 0 < gap := by dsimp [gap]; linarith [hHeightGap]
  let r₁ : ℝ := min rsprof (min (ρ₂ / 8) (min (gap / 4) (min ε 1)))
  have hr₁ : 0 < r₁ := by
    dsimp [r₁]
    positivity
  have hr₁rs : r₁ ≤ rsprof := by dsimp [r₁]; exact min_le_left _ _
  have hr₁rho : r₁ ≤ ρ₂ / 8 := by
    dsimp [r₁]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hr₁gap : r₁ ≤ gap / 4 := by
    dsimp [r₁]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hr₁ε : r₁ ≤ ε := by
    dsimp [r₁]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hr₁one : r₁ ≤ 1 := by
    dsimp [r₁]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have h4r₁ : 4 * r₁ < ρ₂ := by
    have hle : 4 * r₁ ≤ 4 * (ρ₂ / 8) := mul_le_mul_of_nonneg_left hr₁rho (by norm_num)
    linarith
  have hr₁eight : r₁ / 8 ≤ 3 * ρ₂ / 8 := by
    have hle : r₁ / 8 ≤ (ρ₂ / 8) / 8 := by
      exact div_le_div_of_nonneg_right hr₁rho (by norm_num)
    linarith
  have hWellHeight : ∀ rstar, rstar ≤ r₁ → max (U qa) (U qb) < Hs - 2 * rstar := by
    intro rstar hrstar
    dsimp [gap] at hr₁gap
    have h2r : 2 * rstar ≤ gap / 2 := by linarith
    linarith
  have hSnonempty : (closure Ca ∪ closure Cb).Nonempty :=
    ⟨GKEK.Phase.mk qa 0, Or.inl (subset_closure hqaCa)⟩
  have hUniformCover : ∀ rstar x, rstar ≤ r₁ →
      GKEK.ham U x < Hs + rstar / 8 →
      ∃ y ∈ closure Ca ∪ closure Cb, dist x y < dist₀ := by
    intro rstar x hrstar hxenergy
    have hlevel : GKEK.ham U x ≤ Hs + 1 := by
      apply le_of_lt
      have hrstar1 : rstar / 8 ≤ 1 := by
        have := hrstar.trans hr₁one
        linarith
      linarith
    by_contra hNo
    have hδ : dist₀ ≤ Metric.infDist x (closure Ca ∪ closure Cb) := by
      apply (Metric.le_infDist hSnonempty).2
      intro y hy
      by_contra hnot
      have hdist : dist x y < dist₀ := lt_of_not_ge hnot
      exact hNo ⟨y, hy, hdist⟩
    have hxε : GKEK.ham U x < Hs + ε := by
      have hrstarε : rstar / 8 ≤ ε := by linarith [hrstar.trans hr₁ε]
      linarith
    exact hεgap x hxε hlevel hδ
  have hNearFinal : ∀ x,
      (∃ y ∈ closure Ca, dist x y < 2 * dist₀) →
      (∃ y ∈ closure Cb, dist x y < 2 * dist₀) → x ∈ Uρ₂ := by
    intro x hA hB
    apply hNear x
    · rcases hA with ⟨y, hy, hxy⟩
      refine ⟨y, hy, ?_⟩
      have hle : 2 * dist₀ ≤ 2 * δnear := mul_le_mul_of_nonneg_left hdistNear (by norm_num)
      exact hxy.trans_le hle
    · rcases hB with ⟨y, hy, hxy⟩
      refine ⟨y, hy, ?_⟩
      have hle : 2 * dist₀ ≤ 2 * δnear := mul_le_mul_of_nonneg_left hdistNear (by norm_num)
      exact hxy.trans_le hle
  have hMinusFinal : ∀ x ∈ closure Cb, ∀ y ∈ closure Uρ' ∩ {y | sOf y ≤ -c₀},
      2 * dist₀ < dist x y := by
    intro x hx y hy
    have hyB : y ∈ Bminus := hy
    have h := hMinus x hx y hyB
    have hle : 2 * dist₀ ≤ 2 * δminus := mul_le_mul_of_nonneg_left hdistMinus (by norm_num)
    exact hle.trans_lt h
  have hPlusFinal : ∀ x ∈ closure Ca, ∀ y ∈ closure Uρ' ∩ {y | c₀ ≤ sOf y},
      2 * dist₀ < dist x y := by
    intro x hx y hy
    have hyB : y ∈ Bplus := hy
    have h := hPlus x hx y hyB
    have hle : 2 * dist₀ ≤ 2 * δplus := mul_le_mul_of_nonneg_left hdistPlus (by norm_num)
    exact hle.trans_lt h
  have hQaFinal : ∀ y ∈ closure Cb,
      2 * dist₀ < dist (GKEK.Phase.mk qa 0) y := by
    intro y hy
    have h := hQa (GKEK.Phase.mk qa 0) (by simp) y hy
    have hle : 2 * dist₀ ≤ 2 * δqa := mul_le_mul_of_nonneg_left hdistQa (by norm_num)
    linarith
  have hQbFinal : ∀ y ∈ closure Ca,
      2 * dist₀ < dist (GKEK.Phase.mk qb 0) y := by
    intro y hy
    have h := hQb (GKEK.Phase.mk qb 0) (by simp) y hy
    have hle : 2 * dist₀ ≤ 2 * δqb := mul_le_mul_of_nonneg_left hdistQb (by norm_num)
    linarith
  refine ⟨c₁, C₁, C₂, ρ₁, c₀, dist₀, rprof, Cprof, rsprof, r₁,
    hc₁, hC₁, hC₂, hρ₁, hc₀, hdist₀, hrprof, hCprof, hrsprof, h4rsprof,
    hr₁, hr₁rs, hQuad, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s y hgs hGy
    exact hDeriv s y (hgs.trans hρlb) (hGy.trans hρlb)
  · intro s y hgs hGy
    exact hRbound s y (hgs.trans hρlb) (hGy.trans hρlb)
  · intro hqa
    exact hqaBound (subset_closure (hρ1lbBox hqa))
  · intro hqb
    exact hqbBound (subset_closure (hρ1lbBox hqb))
  · exact hSminus
  · exact hSplus
  · exact hCaIntersection
  · exact hCbIntersection
  · exact hInnerSigns
  · exact hAnnular
  · exact hNearFinal
  · exact hMinusFinal
  · exact hPlusFinal
  · exact hQaFinal
  · exact hQbFinal
  · intro rstar hrstar
    change rstar ∈ Ioc 0 r₁ at hrstar
    rcases hrstar with ⟨hstarPos, hstarLe⟩
    have h4star : 4 * rstar < ρ₂ := by
      have hle : 4 * rstar ≤ 4 * r₁ := mul_le_mul_of_nonneg_left hstarLe (by norm_num)
      exact hle.trans_lt h4r₁
    have hstarEight : rstar / 8 ≤ 3 * ρ₂ / 8 := by
      have hle : rstar / 8 ≤ r₁ / 8 := div_le_div_of_nonneg_right hstarLe (by norm_num)
      exact hle.trans hr₁eight
    have hstarHeight : max (U qa) (U qb) < Hs - 2 * rstar :=
      hWellHeight rstar hstarLe
    have hstarCover : ∀ x, GKEK.ham U x < Hs + rstar / 8 →
        ∃ y ∈ closure Ca ∪ closure Cb, dist x y < dist₀ :=
      by
        intro x hx
        exact hUniformCover rstar x hstarLe hx
    let Istar : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))) :=
      ({s | g s < 4 * rstar}, {y | G y < rstar})
    let Nstar : Set (GKEK.Phase d) := GKEK.bridge z P Istar
    let Wstar : Set (GKEK.Phase d) := {x | GKEK.ham U x < Hs + rstar / 8}
    have hNsub : Nstar ⊆ Uρ ρ₁ := by
      have hprod : {s | g s < 4 * rstar} ×ˢ {y | G y < rstar} ⊆
          {s | g s < ρ₁} ×ˢ {y | G y < ρ₁} := by
        intro q hq
        rcases q with ⟨s, y⟩
        have hq' : g s < 4 * rstar ∧ G y < rstar := by
          simpa only [Set.mem_prod, Set.mem_ofPred_eq] using hq
        have h4ρ1 : 4 * rstar < ρ₁ := h4star.trans hρ2small
        have hrstarρ1 : rstar < ρ₁ := by
          have : rstar ≤ r₁ := hstarLe
          have hrho : r₁ ≤ ρ₂ / 8 := hr₁rho
          linarith
        change g s < ρ₁ ∧ G y < ρ₁
        exact ⟨hq'.1.trans h4ρ1, hq'.2.trans hrstarρ1⟩
      change (fun c : GKEK.Chart (2 * d - 1) => z + P c) ''
          (WithLp.toLp 2 '' ({s | g s < 4 * rstar} ×ˢ {y | G y < rstar})) ⊆ Uρ ρ₁
      rw [show Uρ ρ₁ = Φ '' (WithLp.toLp 2 ''
          ({s | g s < ρ₁} ×ˢ {y | G y < ρ₁})) by rfl]
      exact Set.image_mono (Set.image_mono hprod)
    have hNclosure : closure Nstar ⊆ Uρ ρlb :=
      fun x hx => hρ1lbBox (closure_mono hNsub hx)
    have hqaN : GKEK.Phase.mk qa 0 ∉ closure Nstar := by
      intro hx
      exact hqaBound (subset_closure (hNclosure hx))
    have hqbN : GKEK.Phase.mk qb 0 ∉ closure Nstar := by
      intro hx
      exact hqbBound (subset_closure (hNclosure hx))
    have hProfilesStar : GKEK.DiffProfiles U z P Hs rstar Istar rprof g G
        (fun t => Cprof * t ^ (3 / 2 : ℝ)) := by
      exact hProfiles rstar ⟨hstarPos, hstarLe.trans hr₁rs⟩
    refine ⟨h4star, hstarEight, hstarHeight, ?_, hqaN, hqbN, ?_⟩
    · intro x hx
      exact hstarCover x hx
    · simpa [Istar, z, Hs, g, G] using hProfilesStar

end GKEK.Internal.Examples.Quadratic

end
