/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Examples.Quadratic.LemEkMorseGlobalConstants
public import GeometricKineticEK.Helper.Examples.Corner.EqTerminalsShrink
public import GeometricKineticEK.Frozen.Defs.DiffPlacement

/-! # Placement of small terminals around the marked wells -/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped Matrix

namespace GKEK.Internal.Examples.Quadratic

set_option linter.style.longLine false

private theorem placementBridgeClosureSubset {d : ℕ}
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (rstar ρ₂ : ℝ) (hg : Continuous g) (hG : Continuous G)
    (hrstar : 0 < rstar) (h4star : 4 * rstar < ρ₂) :
    closure (GKEK.bridge z P
      ({s | g s < 4 * rstar}, {y | G y < rstar})) ⊆
      (fun c : GKEK.Chart (2 * d - 1) => z + P c) ''
        (WithLp.toLp 2 '' ({s | g s < ρ₂} ×ˢ {y | G y < ρ₂})) := by
  let A : Set ℝ := {s | g s < 4 * rstar}
  let B : Set (EuclideanSpace ℝ (Fin (2 * d - 1))) := {y | G y < rstar}
  let D : Set (GKEK.Chart (2 * d - 1)) :=
    {c | g (WithLp.ofLp c).1 < 4 * rstar ∧ G (WithLp.ofLp c).2 < rstar}
  let C : Set (GKEK.Chart (2 * d - 1)) :=
    {c | g (WithLp.ofLp c).1 ≤ 4 * rstar ∧ G (WithLp.ofLp c).2 ≤ rstar}
  let A' : Set ℝ := {s | g s < ρ₂}
  let B' : Set (EuclideanSpace ℝ (Fin (2 * d - 1))) := {y | G y < ρ₂}
  let D' : Set (GKEK.Chart (2 * d - 1)) :=
    {c | g (WithLp.ofLp c).1 < ρ₂ ∧ G (WithLp.ofLp c).2 < ρ₂}
  let Ψ : GKEK.Chart (2 * d - 1) ≃ₜ GKEK.Phase d :=
    P.toHomeomorph.trans (Homeomorph.addLeft z)
  have hOfLp : Continuous
      (WithLp.ofLp : GKEK.Chart (2 * d - 1) → ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) :=
    WithLp.prod_continuous_ofLp 2 ℝ (EuclideanSpace ℝ (Fin (2 * d - 1)))
  have hfst : Continuous (fun c : GKEK.Chart (2 * d - 1) => (WithLp.ofLp c).1) :=
    continuous_fst.comp hOfLp
  have hsnd : Continuous (fun c : GKEK.Chart (2 * d - 1) => (WithLp.ofLp c).2) :=
    continuous_snd.comp hOfLp
  have hrstarρ₂ : rstar < ρ₂ := by linarith only [hrstar, h4star]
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
  have hBridgeEq : GKEK.bridge z P (A, B) = Ψ '' D := by
    change (fun c : GKEK.Chart (2 * d - 1) => z + P c) ''
      (WithLp.toLp 2 '' (A ×ˢ B)) = Ψ '' D
    rw [hDimage]
    rfl
  have hBoxEq : (fun c : GKEK.Chart (2 * d - 1) => z + P c) ''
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
  rw [hBridgeEq] at hx
  rw [← Ψ.image_closure D] at hx
  rcases hx with ⟨c, hc, hcx⟩
  have hcC : c ∈ C := (closure_minimal hDsub hCclosed) hc
  have hcD' : c ∈ D' := by
    exact ⟨lt_of_le_of_lt hcC.1 h4star, lt_of_le_of_lt hcC.2 hrstarρ₂⟩
  rw [hBoxEq]
  exact ⟨c, hcD', hcx⟩

private theorem placementDotProduct_eq_inner_toEuclideanLin {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (x : GKEK.Pos d) :
    WithLp.ofLp x ⬝ᵥ A *ᵥ WithLp.ofLp x =
      inner ℝ x ((Matrix.toEuclideanLin A) x) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct_comm]

private theorem placementHessFormContinuous {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (GKEK.hamHessForm A) := by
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
  have hAq : Continuous (fun x : GKEK.Phase d => Aop (x.q)) := Aop.continuous.comp hq
  have hinner : Continuous (fun x : GKEK.Phase d => inner ℝ x.q (Aop (x.q))) :=
    continuous_inner.comp (hq.prodMk hAq)
  have hnorm : Continuous (fun x : GKEK.Phase d => ‖x.p‖ ^ 2) :=
    (continuous_norm.comp hp).pow 2
  have hrepr : GKEK.hamHessForm A =
      fun x => inner ℝ x.q (Aop (x.q)) + ‖x.p‖ ^ 2 := by
    funext x
    change WithLp.ofLp x.q ⬝ᵥ A *ᵥ WithLp.ofLp x.q + ‖x.p‖ ^ 2 = _
    dsimp [Aop]
    rw [placementDotProduct_eq_inner_toEuclideanLin]
  rw [hrepr]
  exact hinner.add hnorm

private theorem placementHamContinuous {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU : Continuous U) : Continuous (GKEK.ham U) := by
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
  have hkin : Continuous (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) :=
    ((continuous_norm.comp hp).pow 2).div_const 2
  unfold GKEK.ham
  exact (hU.comp hq).add hkin

set_option linter.unusedVariables false in
/-- The placement step in the proof of Lemma (lem:ek-morse-global), sourced: for each admissible
bridge radius and pair of positive tilts, sufficiently small terminal ellipsoids lie near their
wells, stay below the required energy, and avoid the closed bridge. -/
theorem lemEkMorseGlobalPlacement {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb qs : GKEK.Pos d) (lam1 : ℝ) (e₀ e : GKEK.Pos d) (hM : GKEK.MorseDoubleWell U qa qb qs lam1 e₀) (he : e = e₀ ∨ e = -e₀) (γ : ℝ) (hγ : 0 < γ) (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (hChart : GKEK.DiffChart γ (GKEK.qsNormal γ lam1 e) E P (GKEK.qsDiff γ lam1)) (ρlb ρ₁ ρ₂ dist₀ r₁ : ℝ) (hρlb : 0 < ρlb) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hDist : 0 < dist₀) (hr₁ : 0 < r₁) (hρ₁lb : ρ₁ ≤ ρlb) (hLocal : GKEK.Phase.mk qa 0 ∉ closure ((fun c => GKEK.Phase.mk qs 0 + P c) '' (WithLp.toLp 2 '' ({s | GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2 < ρlb} ×ˢ {y | (1 / 2) * GKEK.hamHessForm (GKEK.hessMat U qs) (E y) < ρlb}))) ∧ GKEK.Phase.mk qb 0 ∉ closure ((fun c => GKEK.Phase.mk qs 0 + P c) '' (WithLp.toLp 2 '' ({s | GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2 < ρlb} ×ˢ {y | (1 / 2) * GKEK.hamHessForm (GKEK.hessMat U qs) (E y) < ρlb})))) (hSmall : ρ₂ = ρ₁ / 4 ∧ ∀ rstar ∈ Ioc 0 r₁, 4 * rstar < ρ₂ ∧ max (U qa) (U qb) < GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0) - 2 * rstar) : let Hs := GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0); let z : GKEK.Phase d := GKEK.Phase.mk qs 0; let Uρlb : Set (GKEK.Phase d) := (fun c => z + P c) '' (WithLp.toLp 2 '' ({s | GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2 < ρlb} ×ˢ {y | (1 / 2) * GKEK.hamHessForm (GKEK.hessMat U qs) (E y) < ρlb})); let Uρ₂ : Set (GKEK.Phase d) := (fun c => z + P c) '' (WithLp.toLp 2 '' ({s | GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2 < ρ₂} ×ˢ {y | (1 / 2) * GKEK.hamHessForm (GKEK.hessMat U qs) (E y) < ρ₂})); ∀ rstar ∈ Ioc 0 r₁, ∀ θA > 0, ∀ θB > 0, ∃ ϱ > 0, ∀ rA ∈ Ioo 0 ϱ, ∀ rB ∈ Ioo 0 ϱ, let I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))) := ({s | GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2 < 4 * rstar}, {y | (1 / 2) * GKEK.hamHessForm (GKEK.hessMat U qs) (E y) < rstar}); GKEK.Phase.mk qa 0 ∉ closure Uρlb ∧ GKEK.Phase.mk qb 0 ∉ closure Uρlb ∧ closure (GKEK.bridge z P I) ⊆ Uρ₂ ∧ GKEK.DiffPlacement U z P Hs rstar I (GKEK.tiltedEllipsoid qa θA rA) ∧ GKEK.DiffPlacement U z P Hs rstar I (GKEK.tiltedEllipsoid qb θB rB) ∧ GKEK.tiltedEllipsoid qa θA rA ⊆ Metric.ball (GKEK.Phase.mk qa 0) dist₀ ∧ GKEK.tiltedEllipsoid qb θB rB ⊆ Metric.ball (GKEK.Phase.mk qb 0) dist₀ ∧ (∀ x ∈ GKEK.tiltedEllipsoid qa θA rA, GKEK.ham U x < Hs - rstar) ∧ (∀ x ∈ GKEK.tiltedEllipsoid qb θB rB, GKEK.ham U x < Hs - rstar) ∧ Disjoint (GKEK.tiltedEllipsoid qa θA rA ∪ GKEK.tiltedEllipsoid qb θB rB) (closure Uρlb) := by
  classical
  intro Hs z Uρlb Uρ₂ rstar hrstar θA hθA θB hθB
  let μ := GKEK.qsRate γ lam1
  let a := GKEK.qsDiff γ lam1
  let g : ℝ → ℝ := fun s => μ / (2 * a) * s ^ 2
  let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
    fun y => (1 / 2) * GKEK.hamHessForm (GKEK.hessMat U qs) (E y)
  let Istar : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))) :=
    ({s | g s < 4 * rstar}, {y | G y < rstar})
  have hrstarIoc : rstar ∈ Ioc 0 r₁ := hrstar
  rcases hSmall.2 rstar hrstarIoc with ⟨h4star, hWellHeight⟩
  have hρ₂lb : ρ₂ ≤ ρlb := by
    rw [hSmall.1]
    linarith only [hρ₁, hρ₁lb]
  have hg : Continuous g := by
    dsimp [g]
    fun_prop
  have hHessCont : Continuous (GKEK.hamHessForm (GKEK.hessMat U qs)) :=
    placementHessFormContinuous _
  have hG : Continuous G := by
    dsimp [G]
    exact (continuous_const.mul (hHessCont.comp E.continuous))
  have hBridgeρ₂ : closure (GKEK.bridge z P Istar) ⊆ Uρ₂ := by
    change closure (GKEK.bridge z P
        ({s | g s < 4 * rstar}, {y | G y < rstar})) ⊆
      (fun c : GKEK.Chart (2 * d - 1) => z + P c) ''
        (WithLp.toLp 2 '' ({s | g s < ρ₂} ×ˢ {y | G y < ρ₂}))
    exact placementBridgeClosureSubset z P g G rstar ρ₂ hg hG hrstar.1 h4star
  have hUρ₂lb : Uρ₂ ⊆ Uρlb := by
    change (fun c : GKEK.Chart (2 * d - 1) => z + P c) ''
        (WithLp.toLp 2 '' ({s | g s < ρ₂} ×ˢ {y | G y < ρ₂})) ⊆
      (fun c : GKEK.Chart (2 * d - 1) => z + P c) ''
        (WithLp.toLp 2 '' ({s | g s < ρlb} ×ˢ {y | G y < ρlb}))
    apply Set.image_mono
    apply Set.image_mono
    intro p hp
    rcases p with ⟨s, y⟩
    have hp' : g s < ρ₂ ∧ G y < ρ₂ := by
      simpa only [Set.mem_prod, Set.mem_ofPred_eq] using hp
    change g s < ρlb ∧ G y < ρlb
    exact ⟨lt_of_lt_of_le hp'.1 hρ₂lb, lt_of_lt_of_le hp'.2 hρ₂lb⟩
  have hBridgeρlb : closure (GKEK.bridge z P Istar) ⊆ Uρlb :=
    fun x hx => hUρ₂lb (hBridgeρ₂ hx)
  have hqaNot : GKEK.Phase.mk qa 0 ∉ closure Uρlb := hLocal.1
  have hqbNot : GKEK.Phase.mk qb 0 ∉ closure Uρlb := hLocal.2
  have hHamCont : Continuous (GKEK.ham U) := placementHamContinuous U hM.c2.continuous
  let Va : Set (GKEK.Phase d) :=
    (Metric.ball (GKEK.Phase.mk qa 0) dist₀ ∩
      {x | GKEK.ham U x < Hs - rstar}) ∩ (closure Uρlb)ᶜ
  let Vb : Set (GKEK.Phase d) :=
    (Metric.ball (GKEK.Phase.mk qb 0) dist₀ ∩
      {x | GKEK.ham U x < Hs - rstar}) ∩ (closure Uρlb)ᶜ
  have hVaOpen : IsOpen Va := by
    dsimp [Va]
    exact (Metric.isOpen_ball.inter (isOpen_lt hHamCont continuous_const)).inter
      isClosed_closure.isOpen_compl
  have hVbOpen : IsOpen Vb := by
    dsimp [Vb]
    exact (Metric.isOpen_ball.inter (isOpen_lt hHamCont continuous_const)).inter
      isClosed_closure.isOpen_compl
  have hqaEnergy : GKEK.ham U (GKEK.Phase.mk qa 0) < Hs - rstar := by
    have hqaWell : U qa < Hs - 2 * rstar := by
      calc
        U qa ≤ max (U qa) (U qb) := le_max_left _ _
        _ < Hs - 2 * rstar := by simpa only [Hs] using hWellHeight
    have hqaEnergy' : U qa < Hs - rstar := by
      linarith only [hqaWell, hrstar.1]
    change U (GKEK.Phase.mk qa 0).q + ‖(GKEK.Phase.mk qa 0).p‖ ^ 2 / 2 < Hs - rstar
    rw [show (GKEK.Phase.mk qa 0).q = qa by simp [GKEK.Phase.q, GKEK.Phase.mk],
      show (GKEK.Phase.mk qa 0).p = 0 by simp [GKEK.Phase.p, GKEK.Phase.mk]]
    simpa using hqaEnergy'
  have hqbEnergy : GKEK.ham U (GKEK.Phase.mk qb 0) < Hs - rstar := by
    have hqbWell : U qb < Hs - 2 * rstar := by
      calc
        U qb ≤ max (U qa) (U qb) := le_max_right _ _
        _ < Hs - 2 * rstar := by simpa only [Hs] using hWellHeight
    have hqbEnergy' : U qb < Hs - rstar := by
      linarith only [hqbWell, hrstar.1]
    change U (GKEK.Phase.mk qb 0).q + ‖(GKEK.Phase.mk qb 0).p‖ ^ 2 / 2 < Hs - rstar
    rw [show (GKEK.Phase.mk qb 0).q = qb by simp [GKEK.Phase.q, GKEK.Phase.mk],
      show (GKEK.Phase.mk qb 0).p = 0 by simp [GKEK.Phase.p, GKEK.Phase.mk]]
    simpa using hqbEnergy'
  have hqaVa : GKEK.Phase.mk qa 0 ∈ Va := by
    refine ⟨⟨Metric.mem_ball_self hDist, hqaEnergy⟩, ?_⟩
    exact hqaNot
  have hqbVb : GKEK.Phase.mk qb 0 ∈ Vb := by
    refine ⟨⟨Metric.mem_ball_self hDist, hqbEnergy⟩, ?_⟩
    exact hqbNot
  obtain ⟨ρA, hρA, hshrinkA⟩ :=
    GKEK.Internal.Examples.Corner.terminalsShrink qa θA hθA Va (hVaOpen.mem_nhds hqaVa)
  obtain ⟨ρB, hρB, hshrinkB⟩ :=
    GKEK.Internal.Examples.Corner.terminalsShrink qb θB hθB Vb (hVbOpen.mem_nhds hqbVb)
  refine ⟨min ρA ρB, lt_min hρA hρB, ?_⟩
  intro rA hrA rB hrB I
  have hrApos : 0 < rA := hrA.1
  have hrBpos : 0 < rB := hrB.1
  have hrAρA : rA < ρA := lt_of_lt_of_le hrA.2 (min_le_left _ _)
  have hrBρB : rB < ρB := lt_of_lt_of_le hrB.2 (min_le_right _ _)
  rcases hshrinkA rA hrApos hrAρA with ⟨hcenterA, _, hAinVa⟩
  rcases hshrinkB rB hrBpos hrBρB with ⟨hcenterB, _, hBinVb⟩
  have hDiffA : GKEK.DiffPlacement U z P Hs rstar I
      (GKEK.tiltedEllipsoid qa θA rA) := by
    change Disjoint (GKEK.tiltedEllipsoid qa θA rA) (closure (GKEK.bridge z P I)) ∧
      ∀ x ∈ GKEK.tiltedEllipsoid qa θA rA, GKEK.ham U x ≤ Hs - rstar
    constructor
    · apply Set.disjoint_left.mpr
      intro x hx hxBridge
      have hxNot := (hAinVa hx).2
      have hxU := hBridgeρlb (by simpa only [I, Istar] using hxBridge)
      exact hxNot (subset_closure hxU)
    · intro x hx
      exact le_of_lt (hAinVa hx).1.2
  have hDiffB : GKEK.DiffPlacement U z P Hs rstar I
      (GKEK.tiltedEllipsoid qb θB rB) := by
    change Disjoint (GKEK.tiltedEllipsoid qb θB rB) (closure (GKEK.bridge z P I)) ∧
      ∀ x ∈ GKEK.tiltedEllipsoid qb θB rB, GKEK.ham U x ≤ Hs - rstar
    constructor
    · apply Set.disjoint_left.mpr
      intro x hx hxBridge
      have hxNot := (hBinVb hx).2
      have hxU := hBridgeρlb (by simpa only [I, Istar] using hxBridge)
      exact hxNot (subset_closure hxU)
    · intro x hx
      exact le_of_lt (hBinVb hx).1.2
  have hBallA : GKEK.tiltedEllipsoid qa θA rA ⊆
      Metric.ball (GKEK.Phase.mk qa 0) dist₀ := by
    intro x hx
    exact (hAinVa hx).1.1
  have hBallB : GKEK.tiltedEllipsoid qb θB rB ⊆
      Metric.ball (GKEK.Phase.mk qb 0) dist₀ := by
    intro x hx
    exact (hBinVb hx).1.1
  have hEnergyA : ∀ x ∈ GKEK.tiltedEllipsoid qa θA rA, GKEK.ham U x < Hs - rstar := by
    intro x hx
    exact (hAinVa hx).1.2
  have hEnergyB : ∀ x ∈ GKEK.tiltedEllipsoid qb θB rB, GKEK.ham U x < Hs - rstar := by
    intro x hx
    exact (hBinVb hx).1.2
  have hDisjoint : Disjoint
      (GKEK.tiltedEllipsoid qa θA rA ∪ GKEK.tiltedEllipsoid qb θB rB)
      (closure Uρlb) := by
    apply Set.disjoint_left.mpr
    intro x hx hxClosure
    rcases hx with hxA | hxB
    · exact (hAinVa hxA).2 hxClosure
    · exact (hBinVb hxB).2 hxClosure
  exact ⟨hqaNot, hqbNot, hBridgeρ₂, hDiffA, hDiffB,
    hBallA, hBallB, hEnergyA, hEnergyB, hDisjoint⟩

end GKEK.Internal.Examples.Quadratic

end
