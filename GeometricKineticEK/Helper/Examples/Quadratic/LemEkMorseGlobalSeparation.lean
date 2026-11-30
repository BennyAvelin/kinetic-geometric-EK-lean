/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Examples.Quadratic.LemEkMorseGlobalPlacement
public import GeometricKineticEK.Helper.Assembly.EncCommunicationHeight
public import Mathlib.Topology.Connected.LocallyConnected

/-! # Separation outside the Morse bridge -/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped Matrix

namespace GKEK.Internal.Examples.Quadratic

set_option linter.style.longLine false

private theorem separationDotProduct_eq_inner_toEuclideanLin {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (x : GKEK.Pos d) :
    WithLp.ofLp x ⬝ᵥ A *ᵥ WithLp.ofLp x =
      inner ℝ x ((Matrix.toEuclideanLin A) x) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct_comm]

private theorem separationHessFormContinuous {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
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
    rw [separationDotProduct_eq_inner_toEuclideanLin]
  rw [hrepr]
  exact hinner.add hnorm

private theorem separationHamContinuous {d : ℕ} (U : GKEK.Pos d → ℝ)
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

private theorem separationInnerChart {d : ℕ} (γ lam1 : ℝ) (hγ : 0 < γ)
    (e : GKEK.Pos d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (hChart : GKEK.DiffChart γ (GKEK.qsNormal γ lam1 e) E P
      (GKEK.qsDiff γ lam1)) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
    inner ℝ (GKEK.qsNormal γ lam1 e)
      (P (WithLp.toLp 2 (s, y))) = s := by
  let n : GKEK.Phase d := GKEK.qsNormal γ lam1 e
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

private theorem separationBoxOpen {d m : ℕ} (z : GKEK.Phase d)
    (P : GKEK.Chart m ≃L[ℝ] GKEK.Phase d) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin m) → ℝ) (ρs ρG : ℝ)
    (hg : Continuous g) (hG : Continuous G) :
    IsOpen ((fun c : GKEK.Chart m => z + P c) ''
      (WithLp.toLp 2 '' ({s | g s < ρs} ×ˢ {y | G y < ρG}))) := by
  let A : Set ℝ := {s | g s < ρs}
  let B : Set (EuclideanSpace ℝ (Fin m)) := {y | G y < ρG}
  let D : Set (GKEK.Chart m) :=
    {c | g (WithLp.ofLp c).1 < ρs ∧ G (WithLp.ofLp c).2 < ρG}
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
      (fun c : GKEK.Chart m => z + P c) '' (WithLp.toLp 2 '' (A ×ˢ B)) = Ψ '' D := by
    rw [hDimage]
    rfl
  rw [hImage]
  exact Ψ.isOpenMap D hDopen

private theorem separationBoxClosureSubset {d m : ℕ} (z : GKEK.Phase d)
    (P : GKEK.Chart m ≃L[ℝ] GKEK.Phase d) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin m) → ℝ) (r R : ℝ)
    (hg : Continuous g) (hG : Continuous G) (hrR : r < R) :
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
  let A' : Set ℝ := {s | g s < R}
  let B' : Set (EuclideanSpace ℝ (Fin m)) := {y | G y < R}
  let D' : Set (GKEK.Chart m) :=
    {c | g (WithLp.ofLp c).1 < R ∧ G (WithLp.ofLp c).2 < R}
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
  have hSmallEq : (fun c : GKEK.Chart m => z + P c) ''
      (WithLp.toLp 2 '' (A ×ˢ B)) = Ψ '' D := by
    rw [hDimage]
    rfl
  have hLargeEq : (fun c : GKEK.Chart m => z + P c) ''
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
  rw [hSmallEq] at hx
  rw [← Ψ.image_closure D] at hx
  rcases hx with ⟨c, hc, hcx⟩
  have hcC : c ∈ C := (closure_minimal hDsub hCclosed) hc
  have hcD' : c ∈ D' := by
    exact ⟨lt_of_le_of_lt hcC.1 hrR, lt_of_le_of_lt hcC.2 hrR⟩
  rw [hLargeEq]
  exact ⟨c, hcD', hcx⟩

private theorem separationBridgeClosureSubset {d : ℕ}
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

/-- The separation step for Lemma (lem:ek-morse-global), using the hypotheses encoded. -/
theorem lemEkMorseGlobalSeparation {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb qs : GKEK.Pos d) (lam1 : ℝ) (e₀ e : GKEK.Pos d) (hM : GKEK.MorseDoubleWell U qa qb qs lam1 e₀) (he : e = e₀ ∨ e = -e₀) (γ : ℝ) (hγ : 0 < γ) (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (hChart : GKEK.DiffChart γ (GKEK.qsNormal γ lam1 e) E P (GKEK.qsDiff γ lam1)) (r₁ rstar ρ₁ c₀ dist₀ : ℝ) (hScale : 0 < rstar ∧ rstar ≤ r₁ ∧ 0 < ρ₁ ∧ 0 < c₀ ∧ 0 < dist₀ ∧ 4 * rstar < ρ₁ / 4 ∧ rstar / 8 ≤ 3 * (ρ₁ / 4) / 8) (hCover : ∀ x, GKEK.ham U x < GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0) + rstar / 8 → ((∃ y ∈ closure (connectedComponentIn {y | GKEK.ham U y < GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)} (GKEK.Phase.mk qa 0)), dist x y < dist₀) ∨ (∃ y ∈ closure (connectedComponentIn {y | GKEK.ham U y < GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)} (GKEK.Phase.mk qb 0)), dist x y < dist₀))) (hNear : ∀ x, (∃ y ∈ closure (connectedComponentIn {y | GKEK.ham U y < GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)} (GKEK.Phase.mk qa 0)), dist x y < 2 * dist₀) → (∃ y ∈ closure (connectedComponentIn {y | GKEK.ham U y < GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)} (GKEK.Phase.mk qb 0)), dist x y < 2 * dist₀) → x ∈ ((fun c => GKEK.Phase.mk qs 0 + P c) '' (WithLp.toLp 2 '' ({s | GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2 < ρ₁ / 4} ×ˢ {y | (1 / 2) * GKEK.hamHessForm (GKEK.hessMat U qs) (E y) < ρ₁ / 4})))) (hCross : (∀ x ∈ closure (connectedComponentIn {y | GKEK.ham U y < GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)} (GKEK.Phase.mk qb 0)), ∀ y ∈ closure ((fun c => GKEK.Phase.mk qs 0 + P c) '' (WithLp.toLp 2 '' ({s | GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2 < ρ₁ / 2} ×ˢ {y | (1 / 2) * GKEK.hamHessForm (GKEK.hessMat U qs) (E y) < ρ₁ / 2}))) ∩ {y | inner ℝ (GKEK.qsNormal γ lam1 e) (y - GKEK.Phase.mk qs 0) ≤ -c₀}, 2 * dist₀ < dist x y) ∧ (∀ x ∈ closure (connectedComponentIn {y | GKEK.ham U y < GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)} (GKEK.Phase.mk qa 0)), ∀ y ∈ closure ((fun c => GKEK.Phase.mk qs 0 + P c) '' (WithLp.toLp 2 '' ({s | GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2 < ρ₁ / 2} ×ˢ {y | (1 / 2) * GKEK.hamHessForm (GKEK.hessMat U qs) (E y) < ρ₁ / 2}))) ∩ {y | c₀ ≤ inner ℝ (GKEK.qsNormal γ lam1 e) (y - GKEK.Phase.mk qs 0)}, 2 * dist₀ < dist x y)) (hCenters : (∀ y ∈ closure (connectedComponentIn {y | GKEK.ham U y < GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)} (GKEK.Phase.mk qb 0)), 2 * dist₀ < dist (GKEK.Phase.mk qa 0) y) ∧ (∀ y ∈ closure (connectedComponentIn {y | GKEK.ham U y < GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)} (GKEK.Phase.mk qa 0)), 2 * dist₀ < dist (GKEK.Phase.mk qb 0) y)) (hBoxCenters : GKEK.Phase.mk qa 0 ∉ closure ((fun c => GKEK.Phase.mk qs 0 + P c) '' (WithLp.toLp 2 '' ({s | GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2 < ρ₁} ×ˢ {y | (1 / 2) * GKEK.hamHessForm (GKEK.hessMat U qs) (E y) < ρ₁}))) ∧ GKEK.Phase.mk qb 0 ∉ closure ((fun c => GKEK.Phase.mk qs 0 + P c) '' (WithLp.toLp 2 '' ({s | GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2 < ρ₁} ×ˢ {y | (1 / 2) * GKEK.hamHessForm (GKEK.hessMat U qs) (E y) < ρ₁})))) (hLocal : ∀ s y, GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2 < ρ₁ → (1 / 2) * GKEK.hamHessForm (GKEK.hessMat U qs) (E y) < ρ₁ → GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0) - (9 / 8 : ℝ) * (GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2) + (7 / 8 : ℝ) * ((1 / 2) * GKEK.hamHessForm (GKEK.hessMat U qs) (E y)) ≤ GKEK.ham U (GKEK.Phase.mk qs 0 + P (WithLp.toLp 2 (s, y))) ∧ GKEK.ham U (GKEK.Phase.mk qs 0 + P (WithLp.toLp 2 (s, y))) ≤ GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0) - (7 / 8 : ℝ) * (GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2) + (9 / 8 : ℝ) * ((1 / 2) * GKEK.hamHessForm (GKEK.hessMat U qs) (E y))) (Uρannular Uρinner : Set (GKEK.Phase d)) (hUρannular : Uρannular = ((fun c => GKEK.Phase.mk qs 0 + P c) '' (WithLp.toLp 2 '' ({s | GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2 < ρ₁ / 2} ×ˢ {y | (1 / 2) * GKEK.hamHessForm (GKEK.hessMat U qs) (E y) < ρ₁ / 2})))) (hUρinner : Uρinner = ((fun c => GKEK.Phase.mk qs 0 + P c) '' (WithLp.toLp 2 '' ({s | GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2 < ρ₁ / 4} ×ˢ {y | (1 / 2) * GKEK.hamHessForm (GKEK.hessMat U qs) (E y) < ρ₁ / 4})))) (hAnnular : ∀ r x, 0 < r → r ≤ 3 * (ρ₁ / 4) / 8 → GKEK.ham U x < GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0) + r → x ∈ closure Uρannular → x ∉ Uρinner → c₀ ≤ abs (inner ℝ (GKEK.qsNormal γ lam1 e) (x - GKEK.Phase.mk qs 0))) : let Hs := GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0); let z : GKEK.Phase d := GKEK.Phase.mk qs 0; let μ := GKEK.qsRate γ lam1; let a := GKEK.qsDiff γ lam1; let n := GKEK.qsNormal γ lam1 e; let g : ℝ → ℝ := fun s => μ / (2 * a) * s ^ 2; let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun y => (1 / 2) * GKEK.hamHessForm (GKEK.hessMat U qs) (E y); let Φ : GKEK.Chart (2 * d - 1) → GKEK.Phase d := fun c => z + P c; let ρ' := ρ₁ / 2; let ρ₂ := ρ₁ / 4; let Uρ' : Set (GKEK.Phase d) := Φ '' (WithLp.toLp 2 '' ({s | g s < ρ'} ×ˢ {y | G y < ρ'})); let Uρ₂ : Set (GKEK.Phase d) := Φ '' (WithLp.toLp 2 '' ({s | g s < ρ₂} ×ˢ {y | G y < ρ₂})); let I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))) := ({s | g s < 4 * rstar}, {y | G y < rstar}); let N := GKEK.bridge z P I; let Wstar : Set (GKEK.Phase d) := {x | GKEK.ham U x < Hs + rstar / 8}; let Ic := {s | g s < rstar / 8}; let sOf : GKEK.Phase d → ℝ := fun x => inner ℝ n (x - z); let AN : Set (GKEK.Phase d) := {GKEK.Phase.mk qa 0} ∪ {x ∈ frontier N ∩ Wstar | ∀ s ∈ Ic, sOf x ≤ s}; let BN : Set (GKEK.Phase d) := {GKEK.Phase.mk qb 0} ∪ {x ∈ frontier N ∩ Wstar | ∀ s ∈ Ic, s ≤ sOf x}; (∀ x ∈ Uρ' ∩ Wstar, sOf x = 0 → x ∈ N) ∧ ∀ x ∈ Wstar \ closure N, let D := connectedComponentIn (Wstar \ closure N) x; let Ca := connectedComponentIn {y | GKEK.ham U y < Hs} (GKEK.Phase.mk qa 0); let Cb := connectedComponentIn {y | GKEK.ham U y < Hs} (GKEK.Phase.mk qb 0); let Da : Set (GKEK.Phase d) := (D ∩ Uρ' ∩ {y | sOf y < 0}) ∪ {y | y ∈ D ∧ y ∉ closure Uρ₂ ∧ Metric.infDist y (closure Ca) < dist₀}; let Db : Set (GKEK.Phase d) := (D ∩ Uρ' ∩ {y | 0 < sOf y}) ∪ {y | y ∈ D ∧ y ∉ closure Uρ₂ ∧ Metric.infDist y (closure Cb) < dist₀}; IsOpen Da ∧ IsOpen Db ∧ Disjoint Da Db ∧ D = Da ∪ Db ∧ ((D = Da → (∀ y ∈ closure D, (y ∈ closure Uρ' ∧ sOf y ≤ 0) ∨ (y ∉ Uρ₂ ∧ Metric.infDist y (closure Ca) ≤ dist₀)) ∧ Disjoint (closure D) BN) ∧ (D = Db → (∀ y ∈ closure D, (y ∈ closure Uρ' ∧ 0 ≤ sOf y) ∨ (y ∉ Uρ₂ ∧ Metric.infDist y (closure Cb) ≤ dist₀)) ∧ Disjoint (closure D) AN)) ∧ ¬ ((closure D ∩ AN).Nonempty ∧ (closure D ∩ BN).Nonempty) := by
  classical
  let Hs := GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)
  let z : GKEK.Phase d := GKEK.Phase.mk qs 0
  let μ := GKEK.qsRate γ lam1
  let a := GKEK.qsDiff γ lam1
  let n := GKEK.qsNormal γ lam1 e
  let g : ℝ → ℝ := fun s => μ / (2 * a) * s ^ 2
  let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
    fun y => (1 / 2) * GKEK.hamHessForm (GKEK.hessMat U qs) (E y)
  let Φ : GKEK.Chart (2 * d - 1) → GKEK.Phase d := fun c => z + P c
  let ρ' := ρ₁ / 2
  let ρ₂ := ρ₁ / 4
  let Uρ' : Set (GKEK.Phase d) := Φ ''
    (WithLp.toLp 2 '' ({s | g s < ρ'} ×ˢ {y | G y < ρ'}))
  let Uρ₂ : Set (GKEK.Phase d) := Φ ''
    (WithLp.toLp 2 '' ({s | g s < ρ₂} ×ˢ {y | G y < ρ₂}))
  let Uρ₁ : Set (GKEK.Phase d) := Φ ''
    (WithLp.toLp 2 '' ({s | g s < ρ₁} ×ˢ {y | G y < ρ₁}))
  let I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))) :=
    ({s | g s < 4 * rstar}, {y | G y < rstar})
  let N : Set (GKEK.Phase d) := GKEK.bridge z P I
  let Wstar : Set (GKEK.Phase d) := {x | GKEK.ham U x < Hs + rstar / 8}
  let Ic : Set ℝ := {s | g s < rstar / 8}
  let sOf : GKEK.Phase d → ℝ := fun x => inner ℝ n (x - z)
  let AN : Set (GKEK.Phase d) := {GKEK.Phase.mk qa 0} ∪
    {x ∈ frontier N ∩ Wstar | ∀ s ∈ Ic, sOf x ≤ s}
  let BN : Set (GKEK.Phase d) := {GKEK.Phase.mk qb 0} ∪
    {x ∈ frontier N ∩ Wstar | ∀ s ∈ Ic, s ≤ sOf x}
  rcases hScale with ⟨hrstar, hrstar₁, hρ₁, hc₀, hdist₀, h4rstar, hrstarCover⟩
  let Ca : Set (GKEK.Phase d) :=
    connectedComponentIn {y | GKEK.ham U y < Hs} (GKEK.Phase.mk qa 0)
  let Cb : Set (GKEK.Phase d) :=
    connectedComponentIn {y | GKEK.ham U y < Hs} (GKEK.Phase.mk qb 0)
  have hρ'ρ₁ : ρ' < ρ₁ := by
    dsimp [ρ']
    linarith only [hρ₁]
  have hρ₂ρ' : ρ₂ < ρ' := by
    dsimp [ρ₂, ρ']
    linarith only [hρ₁]
  have hg : Continuous g := by
    dsimp [g]
    fun_prop
  have hGbase : Continuous (GKEK.hamHessForm (GKEK.hessMat U qs)) :=
    separationHessFormContinuous _
  have hG : Continuous G := by
    dsimp [G]
    exact continuous_const.mul (hGbase.comp E.continuous)
  have hHam : Continuous (GKEK.ham U) := separationHamContinuous U hM.c2.continuous
  have hsOf : Continuous sOf := by
    change Continuous (fun x => inner ℝ n (x - z))
    fun_prop
  have hUρ'open : IsOpen Uρ' := separationBoxOpen z P g G ρ' ρ' hg hG
  have hUρ₂open : IsOpen Uρ₂ := separationBoxOpen z P g G ρ₂ ρ₂ hg hG
  have hNopen : IsOpen N := by
    change IsOpen ((fun c : GKEK.Chart (2 * d - 1) => z + P c) ''
      (WithLp.toLp 2 '' ({s | g s < 4 * rstar} ×ˢ {y | G y < rstar})))
    exact separationBoxOpen z P g G (4 * rstar) rstar hg hG
  have hWopen : IsOpen Wstar := isOpen_lt hHam continuous_const
  have hUρ'close : closure Uρ' ⊆ Uρ₁ := by
    change closure ((fun c : GKEK.Chart (2 * d - 1) => z + P c) ''
      (WithLp.toLp 2 '' ({s | g s < ρ'} ×ˢ {y | G y < ρ'}))) ⊆
      (fun c : GKEK.Chart (2 * d - 1) => z + P c) ''
        (WithLp.toLp 2 '' ({s | g s < ρ₁} ×ˢ {y | G y < ρ₁}))
    exact separationBoxClosureSubset z P g G ρ' ρ₁ hg hG hρ'ρ₁
  have hUρ₂close : closure Uρ₂ ⊆ Uρ' := by
    change closure ((fun c : GKEK.Chart (2 * d - 1) => z + P c) ''
      (WithLp.toLp 2 '' ({s | g s < ρ₂} ×ˢ {y | G y < ρ₂}))) ⊆
      (fun c : GKEK.Chart (2 * d - 1) => z + P c) ''
        (WithLp.toLp 2 '' ({s | g s < ρ'} ×ˢ {y | G y < ρ'}))
    exact separationBoxClosureSubset z P g G ρ₂ ρ' hg hG hρ₂ρ'
  have hNclose : closure N ⊆ Uρ₂ := by
    change closure (GKEK.bridge z P I) ⊆
      (fun c : GKEK.Chart (2 * d - 1) => z + P c) ''
        (WithLp.toLp 2 '' ({s | g s < ρ₂} ×ˢ {y | G y < ρ₂}))
    exact separationBridgeClosureSubset z P g G rstar ρ₂ hg hG hrstar h4rstar
  have hEndpointLower := GKEK.Internal.Assembly.communicationHeight_path_maximum
    U hM.c2.continuous (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)
  have hCaLower : GKEK.ham U (GKEK.Phase.mk qa 0) ≤ Hs := by
    exact (le_max_left _ _).trans (by simpa [Hs] using hEndpointLower.2.1)
  have hCbLower : GKEK.ham U (GKEK.Phase.mk qb 0) ≤ Hs := by
    exact (le_max_right _ _).trans (by simpa [Hs] using hEndpointLower.2.1)
  have hWqa : GKEK.ham U (GKEK.Phase.mk qa 0) < Hs + rstar / 8 := by
    linarith only [hCaLower, hrstar]
  have hWqb : GKEK.ham U (GKEK.Phase.mk qb 0) < Hs + rstar / 8 := by
    linarith only [hCbLower, hrstar]
  have hCaCloseNonempty : (closure Ca).Nonempty := by
    rcases hCover (GKEK.Phase.mk qa 0) hWqa with ⟨y, hy, hyd⟩ | ⟨y, hy, hyd⟩
    · exact ⟨y, hy⟩
    · have hsep := hCenters.1 y hy
      linarith only [hsep, hyd, hdist₀]
  have hCbCloseNonempty : (closure Cb).Nonempty := by
    rcases hCover (GKEK.Phase.mk qb 0) hWqb with ⟨y, hy, hyd⟩ | ⟨y, hy, hyd⟩
    · have hsep := hCenters.2 y hy
      linarith only [hsep, hyd, hdist₀]
    · exact ⟨y, hy⟩
  have hZero : ∀ x ∈ Uρ₁, x ∈ Wstar → sOf x = 0 → x ∈ N := by
    intro x hxBox hxW hxS
    rcases hxBox with ⟨c, hc, rfl⟩
    rcases hc with ⟨v, hv, rfl⟩
    rcases v with ⟨s, y⟩
    have hsc : sOf (z + P (WithLp.toLp 2 (s, y))) = s := by
      change inner ℝ n ((z + P (WithLp.toLp 2 (s, y))) - z) = s
      rw [add_sub_cancel_left]
      exact separationInnerChart γ lam1 hγ e E P hChart s y
    have hs0 : s = 0 := hsc.symm.trans hxS
    rcases hLocal s y hv.1 hv.2 with ⟨hLower, hUpper⟩
    have hLower' : Hs + (7 / 8 : ℝ) * G y ≤
        GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) := by
      simpa [g, G, Hs, z, hs0] using hLower
    change GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) < Hs + rstar / 8 at hxW
    have hGstar : G y < rstar := by
      have hscaled : (7 / 8 : ℝ) * G y < rstar / 8 := by
        linarith only [hLower', hxW]
      linarith only [hscaled, hrstar]
    have hg0 : g 0 = 0 := by simp [g]
    have hgBridge : g s < 4 * rstar := by
      rw [hs0, hg0]
      linarith only [hrstar]
    change (z + P (WithLp.toLp 2 (s, y))) ∈
      (fun c : GKEK.Chart (2 * d - 1) => z + P c) ''
        (WithLp.toLp 2 '' ({s | g s < 4 * rstar} ×ˢ {y | G y < rstar}))
    refine ⟨WithLp.toLp 2 (s, y), ?_, rfl⟩
    refine ⟨(s, y), ?_, rfl⟩
    exact ⟨hgBridge, hGstar⟩
  constructor
  · intro x ⟨hxBox, hxW⟩ hs
    exact hZero x (hUρ'close (subset_closure hxBox)) hxW hs
  · intro x hx
    let D : Set (GKEK.Phase d) := connectedComponentIn (Wstar \ closure N) x
    let Da : Set (GKEK.Phase d) :=
      (D ∩ Uρ' ∩ {y | sOf y < 0}) ∪
        {y | y ∈ D ∧ y ∉ closure Uρ₂ ∧ Metric.infDist y (closure Ca) < dist₀}
    let Db : Set (GKEK.Phase d) :=
      (D ∩ Uρ' ∩ {y | 0 < sOf y}) ∪
        {y | y ∈ D ∧ y ∉ closure Uρ₂ ∧ Metric.infDist y (closure Cb) < dist₀}
    change x ∈ Wstar \ closure N at hx
    have hxD : x ∈ D := mem_connectedComponentIn hx
    have hDbase : D ⊆ Wstar \ closure N := connectedComponentIn_subset _ _
    have hDopen : IsOpen D := by
      change IsOpen (connectedComponentIn (Wstar \ closure N) x)
      exact (hWopen.inter isClosed_closure.isOpen_compl).connectedComponentIn
    have hDpre : IsPreconnected D := isPreconnected_connectedComponentIn
    have hCaNo : ∀ y ∈ D, y ∉ N := by
      intro y hy hyN
      have hyF := hDbase hy
      exact hyF.2 (subset_closure hyN)
    have hDaDistOpen : IsOpen {y | Metric.infDist y (closure Ca) < dist₀} :=
      isOpen_lt (Metric.continuous_infDist_pt _) continuous_const
    have hDbDistOpen : IsOpen {y | Metric.infDist y (closure Cb) < dist₀} :=
      isOpen_lt (Metric.continuous_infDist_pt _) continuous_const
    have hDaOutOpen : IsOpen {y | y ∈ D ∧ y ∉ closure Uρ₂ ∧
        Metric.infDist y (closure Ca) < dist₀} := by
      have hSet : {y | y ∈ D ∧ y ∉ closure Uρ₂ ∧
          Metric.infDist y (closure Ca) < dist₀} =
          D ∩ (closure Uρ₂)ᶜ ∩ {y | Metric.infDist y (closure Ca) < dist₀} := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff]
        tauto
      rw [hSet]
      exact (hDopen.inter isClosed_closure.isOpen_compl).inter hDaDistOpen
    have hDbOutOpen : IsOpen {y | y ∈ D ∧ y ∉ closure Uρ₂ ∧
        Metric.infDist y (closure Cb) < dist₀} := by
      have hSet : {y | y ∈ D ∧ y ∉ closure Uρ₂ ∧
          Metric.infDist y (closure Cb) < dist₀} =
          D ∩ (closure Uρ₂)ᶜ ∩ {y | Metric.infDist y (closure Cb) < dist₀} := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff]
        tauto
      rw [hSet]
      exact (hDopen.inter isClosed_closure.isOpen_compl).inter hDbDistOpen
    have hDaOpen : IsOpen Da := by
      change IsOpen ((D ∩ Uρ' ∩ {y | sOf y < 0}) ∪
        {y | y ∈ D ∧ y ∉ closure Uρ₂ ∧ Metric.infDist y (closure Ca) < dist₀})
      exact ((hDopen.inter hUρ'open).inter (isOpen_lt hsOf continuous_const)).union hDaOutOpen
    have hDbOpen : IsOpen Db := by
      change IsOpen ((D ∩ Uρ' ∩ {y | 0 < sOf y}) ∪
        {y | y ∈ D ∧ y ∉ closure Uρ₂ ∧ Metric.infDist y (closure Cb) < dist₀})
      exact ((hDopen.inter hUρ'open).inter (isOpen_lt continuous_const hsOf)).union hDbOutOpen
    have hDcover : D ⊆ Da ∪ Db := by
      intro y hy
      have hyBase := hDbase hy
      have hyW : y ∈ Wstar := hyBase.1
      by_cases hyU : y ∈ Uρ'
      · have hySNe : sOf y ≠ 0 := by
          intro hyS
          exact (hCaNo y hy) (hZero y (hUρ'close (subset_closure hyU)) hyW hyS)
        by_cases hyNeg : sOf y < 0
        · exact Or.inl (Or.inl ⟨⟨hy, hyU⟩, hyNeg⟩)
        · have hyPos : 0 < sOf y := lt_of_le_of_ne (le_of_not_gt hyNeg) (Ne.symm hySNe)
          exact Or.inr (Or.inl ⟨⟨hy, hyU⟩, hyPos⟩)
      · have hyOut : y ∉ closure Uρ₂ := by
          intro hy₂
          exact hyU (hUρ₂close hy₂)
        change GKEK.ham U y < Hs + rstar / 8 at hyW
        rcases hCover y hyW with ⟨za, hza, hdistA⟩ | ⟨zb, hzb, hdistB⟩
        · have hinfA : Metric.infDist y (closure Ca) < dist₀ :=
            lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hza) hdistA
          exact Or.inl (Or.inr ⟨hy, hyOut, hinfA⟩)
        · have hinfB : Metric.infDist y (closure Cb) < dist₀ :=
            lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hzb) hdistB
          exact Or.inr (Or.inr ⟨hy, hyOut, hinfB⟩)
    have hDaDbDisjoint : Disjoint Da Db := by
      apply Set.disjoint_left.mpr
      intro y hyA hyB
      change y ∈ (D ∩ Uρ' ∩ {y | sOf y < 0}) ∪
        {y | y ∈ D ∧ y ∉ closure Uρ₂ ∧ Metric.infDist y (closure Ca) < dist₀} at hyA
      change y ∈ (D ∩ Uρ' ∩ {y | 0 < sOf y}) ∪
        {y | y ∈ D ∧ y ∉ closure Uρ₂ ∧ Metric.infDist y (closure Cb) < dist₀} at hyB
      rcases hyA with ⟨⟨hyD, hyU⟩, hyNeg⟩ | ⟨hyD, hyOut, hinfA⟩
      · rcases hyB with ⟨⟨_, _⟩, hyPos⟩ | ⟨_, hyOut, hinfB⟩
        · change sOf y < 0 at hyNeg
          change 0 < sOf y at hyPos
          linarith only [hyNeg, hyPos]
        · have hyW : GKEK.ham U y < Hs + rstar / 8 := (hDbase hyD).1
          have hAnn0 := hAnnular (rstar / 8) y (by positivity) hrstarCover hyW
            (by
              rw [hUρannular]
              exact subset_closure (by simpa [Uρ', ρ', g, G, Φ] using hyU))
            (by
              intro hyInner
              rw [hUρinner] at hyInner
              exact hyOut (subset_closure (by simpa [Uρ₂, ρ₂, g, G, Φ] using hyInner)))
          have hAnn : c₀ ≤ |sOf y| := by simpa [sOf, n, z] using hAnn0
          change sOf y < 0 at hyNeg
          have hNegBound : sOf y ≤ -c₀ := by
            rw [abs_of_neg hyNeg] at hAnn
            linarith only [hAnn]
          obtain ⟨zb, hzb, hdistB⟩ :=
            (Metric.infDist_lt_iff hCbCloseNonempty).mp hinfB
          have hCross := hCross.1 zb hzb y ⟨subset_closure hyU, hNegBound⟩
          have hdistSymm : dist zb y < dist₀ := by simpa [dist_comm] using hdistB
          linarith only [hCross, hdistSymm, hdist₀]
      · rcases hyB with ⟨⟨hyD, hyU⟩, hyPos⟩ | ⟨_, hyOutB, hinfB⟩
        · have hyW : GKEK.ham U y < Hs + rstar / 8 := (hDbase hyD).1
          have hAnn0 := hAnnular (rstar / 8) y (by positivity) hrstarCover hyW
            (by
              rw [hUρannular]
              exact subset_closure (by simpa [Uρ', ρ', g, G, Φ] using hyU))
            (by
              intro hyInner
              rw [hUρinner] at hyInner
              exact hyOut (subset_closure (by simpa [Uρ₂, ρ₂, g, G, Φ] using hyInner)))
          have hAnn : c₀ ≤ |sOf y| := by simpa [sOf, n, z] using hAnn0
          change 0 < sOf y at hyPos
          have hPosBound : c₀ ≤ sOf y := by
            rw [abs_of_pos hyPos] at hAnn
            exact hAnn
          obtain ⟨za, hza, hdistA⟩ :=
            (Metric.infDist_lt_iff hCaCloseNonempty).mp hinfA
          have hCross := hCross.2 za hza y ⟨subset_closure hyU, hPosBound⟩
          have hdistSymm : dist za y < dist₀ := by simpa [dist_comm] using hdistA
          linarith only [hCross, hdistSymm, hdist₀]
        · obtain ⟨za, hza, hdistA⟩ :=
            (Metric.infDist_lt_iff hCaCloseNonempty).mp hinfA
          obtain ⟨zb, hzb, hdistB⟩ :=
            (Metric.infDist_lt_iff hCbCloseNonempty).mp hinfB
          have hdistA' : dist y za < 2 * dist₀ := by linarith only [hdistA, hdist₀]
          have hdistB' : dist y zb < 2 * dist₀ := by linarith only [hdistB, hdist₀]
          have hyIn : y ∈ Uρ₂ := hNear y ⟨za, hza, hdistA'⟩ ⟨zb, hzb, hdistB'⟩
          exact hyOut (subset_closure hyIn)
    have hDaSubset : Da ⊆ D := by
      intro y hy
      change y ∈ (D ∩ Uρ' ∩ {y | sOf y < 0}) ∪
        {y | y ∈ D ∧ y ∉ closure Uρ₂ ∧ Metric.infDist y (closure Ca) < dist₀} at hy
      rcases hy with hy | hy
      · exact hy.1.1
      · exact hy.1
    have hDbSubset : Db ⊆ D := by
      intro y hy
      change y ∈ (D ∩ Uρ' ∩ {y | 0 < sOf y}) ∪
        {y | y ∈ D ∧ y ∉ closure Uρ₂ ∧ Metric.infDist y (closure Cb) < dist₀} at hy
      rcases hy with hy | hy
      · exact hy.1.1
      · exact hy.1
    have hDchoice : D ⊆ Da ∨ D ⊆ Db :=
      hDpre.subset_or_subset hDaOpen hDbOpen hDaDbDisjoint hDcover
    have hDcase : D = Da ∨ D = Db := by
      rcases hDchoice with h | h
      · exact Or.inl (Set.Subset.antisymm h hDaSubset)
      · exact Or.inr (Set.Subset.antisymm h hDbSubset)
    have hDsplit : D = Da ∪ Db := by
      rcases hDcase with hEq | hEq
      · rw [hEq]
        apply le_antisymm
        · intro y hy
          exact Or.inl hy
        · rintro y (hy | hy)
          · exact hy
          · exact hEq ▸ hDbSubset hy
      · rw [hEq]
        apply le_antisymm
        · intro y hy
          exact Or.inr hy
        · rintro y (hy | hy)
          · exact hEq ▸ hDaSubset hy
          · exact hy
    have hNegClosed : IsClosed {y | sOf y ≤ 0} := isClosed_le hsOf continuous_const
    have hPosClosed : IsClosed {y | 0 ≤ sOf y} := isClosed_le continuous_const hsOf
    have hCaDistClosed : IsClosed {y | Metric.infDist y (closure Ca) ≤ dist₀} :=
      isClosed_le (Metric.continuous_infDist_pt _) continuous_const
    have hCbDistClosed : IsClosed {y | Metric.infDist y (closure Cb) ≤ dist₀} :=
      isClosed_le (Metric.continuous_infDist_pt _) continuous_const
    have hUρ₂ComplClosed : IsClosed ((Uρ₂)ᶜ) := hUρ₂open.isClosed_compl
    have hClosureA : ∀ (hEq : D = Da) (y : GKEK.Phase d), y ∈ closure D →
        (y ∈ closure Uρ' ∧ sOf y ≤ 0) ∨
          (y ∉ Uρ₂ ∧ Metric.infDist y (closure Ca) ≤ dist₀) := by
      intro hEq y hy
      rw [hEq] at hy
      change y ∈ closure ((D ∩ Uρ' ∩ {z | sOf z < 0}) ∪
        {z | z ∈ D ∧ z ∉ closure Uρ₂ ∧ Metric.infDist z (closure Ca) < dist₀}) at hy
      rw [closure_union] at hy
      rcases hy with hyA | hyA
      · left
        constructor
        · exact closure_mono (by intro z hz; exact hz.1.2) hyA
        · have hsub : D ∩ Uρ' ∩ {z | sOf z < 0} ⊆ {z | sOf z ≤ 0} := by
            intro z hz
            change z ∈ D ∩ Uρ' ∧ z ∈ {z | sOf z < 0} at hz
            have hzNeg : sOf z < 0 := by
              simpa only [Set.mem_ofPred_eq] using hz.2
            exact le_of_lt hzNeg
          exact closure_minimal hsub hNegClosed hyA
      · right
        constructor
        · have hsub : {z | z ∈ D ∧ z ∉ closure Uρ₂ ∧
              Metric.infDist z (closure Ca) < dist₀} ⊆ (Uρ₂)ᶜ := by
            intro z hz
            change z ∈ D ∧ z ∉ closure Uρ₂ ∧
              Metric.infDist z (closure Ca) < dist₀ at hz
            exact fun hz₂ => hz.2.1 (subset_closure hz₂)
          have hyNot : y ∈ (Uρ₂)ᶜ := closure_minimal hsub hUρ₂ComplClosed hyA
          exact by simpa only [Set.mem_compl_iff] using hyNot
        · have hsub : {z | z ∈ D ∧ z ∉ closure Uρ₂ ∧
              Metric.infDist z (closure Ca) < dist₀} ⊆
              {z | Metric.infDist z (closure Ca) ≤ dist₀} := by
            intro z hz
            change z ∈ D ∧ z ∉ closure Uρ₂ ∧
              Metric.infDist z (closure Ca) < dist₀ at hz
            exact le_of_lt hz.2.2
          exact closure_minimal hsub hCaDistClosed hyA
    have hClosureB : ∀ (hEq : D = Db) (y : GKEK.Phase d), y ∈ closure D →
        (y ∈ closure Uρ' ∧ 0 ≤ sOf y) ∨
          (y ∉ Uρ₂ ∧ Metric.infDist y (closure Cb) ≤ dist₀) := by
      intro hEq y hy
      rw [hEq] at hy
      change y ∈ closure ((D ∩ Uρ' ∩ {z | 0 < sOf z}) ∪
        {z | z ∈ D ∧ z ∉ closure Uρ₂ ∧ Metric.infDist z (closure Cb) < dist₀}) at hy
      rw [closure_union] at hy
      rcases hy with hyB | hyB
      · left
        constructor
        · exact closure_mono (by intro z hz; exact hz.1.2) hyB
        · have hsub : D ∩ Uρ' ∩ {z | 0 < sOf z} ⊆ {z | 0 ≤ sOf z} := by
            intro z hz
            change z ∈ D ∩ Uρ' ∧ z ∈ {z | 0 < sOf z} at hz
            have hzPos : 0 < sOf z := by
              simpa only [Set.mem_ofPred_eq] using hz.2
            exact le_of_lt hzPos
          exact closure_minimal hsub hPosClosed hyB
      · right
        constructor
        · have hsub : {z | z ∈ D ∧ z ∉ closure Uρ₂ ∧
              Metric.infDist z (closure Cb) < dist₀} ⊆ (Uρ₂)ᶜ := by
            intro z hz
            change z ∈ D ∧ z ∉ closure Uρ₂ ∧
              Metric.infDist z (closure Cb) < dist₀ at hz
            exact fun hz₂ => hz.2.1 (subset_closure hz₂)
          have hyNot : y ∈ (Uρ₂)ᶜ := closure_minimal hsub hUρ₂ComplClosed hyB
          exact by simpa only [Set.mem_compl_iff] using hyNot
        · have hsub : {z | z ∈ D ∧ z ∉ closure Uρ₂ ∧
              Metric.infDist z (closure Cb) < dist₀} ⊆
              {z | Metric.infDist z (closure Cb) ≤ dist₀} := by
            intro z hz
            change z ∈ D ∧ z ∉ closure Uρ₂ ∧
              Metric.infDist z (closure Cb) < dist₀ at hz
            exact le_of_lt hz.2.2
          exact closure_minimal hsub hCbDistClosed hyB
    have hZeroIc : (0 : ℝ) ∈ Ic := by
      change g 0 < rstar / 8
      simpa [g] using (div_pos hrstar (by norm_num : (0 : ℝ) < 8))
    have hFrontNdisj : Disjoint (frontier N) N :=
      disjoint_frontier_iff_isOpen.mpr hNopen
    have hClDaBN : D = Da → Disjoint (closure D) BN := by
      intro hEq
      apply Set.disjoint_left.mpr
      intro y hyD hyBN
      change y ∈ {GKEK.Phase.mk qb 0} ∪
        {x | x ∈ frontier N ∩ Wstar ∧ ∀ s ∈ Ic, s ≤ sOf x} at hyBN
      rcases hyBN with hyCenter | hyBoundary
      · have hyEq : y = GKEK.Phase.mk qb 0 := by
          simpa only [Set.mem_singleton_iff] using hyCenter
        subst y
        rcases hClosureA hEq _ hyD with ⟨hyU, _⟩ | ⟨_, hyDist⟩
        · exact hBoxCenters.2 (subset_closure (hUρ'close hyU))
        · have hLower : 2 * dist₀ ≤
              Metric.infDist (GKEK.Phase.mk qb 0) (closure Ca) :=
              (Metric.le_infDist hCaCloseNonempty).2 (by
                intro z hz
                exact (hCenters.2 z hz).le)
          linarith only [hLower, hyDist, hdist₀]
      · rcases hyBoundary with ⟨⟨hyFront, hyW⟩, hSide⟩
        rcases hClosureA hEq y hyD with ⟨hyU, hyS⟩ | ⟨hyOut, _⟩
        · have hyZero : sOf y = 0 := by
            have hside0 := hSide 0 hZeroIc
            linarith only [hside0, hyS]
          have hyN := hZero y (hUρ'close hyU) hyW hyZero
          exact (Set.disjoint_left.mp hFrontNdisj) hyFront hyN
        · exact hyOut (hNclose (frontier_subset_closure hyFront))
    have hClDbAN : D = Db → Disjoint (closure D) AN := by
      intro hEq
      apply Set.disjoint_left.mpr
      intro y hyD hyAN
      change y ∈ {GKEK.Phase.mk qa 0} ∪
        {x | x ∈ frontier N ∩ Wstar ∧ ∀ s ∈ Ic, sOf x ≤ s} at hyAN
      rcases hyAN with hyCenter | hyBoundary
      · have hyEq : y = GKEK.Phase.mk qa 0 := by
          simpa only [Set.mem_singleton_iff] using hyCenter
        subst y
        rcases hClosureB hEq _ hyD with ⟨hyU, _⟩ | ⟨_, hyDist⟩
        · exact hBoxCenters.1 (subset_closure (hUρ'close hyU))
        · have hLower : 2 * dist₀ ≤
              Metric.infDist (GKEK.Phase.mk qa 0) (closure Cb) :=
              (Metric.le_infDist hCbCloseNonempty).2 (by
                intro z hz
                exact (hCenters.1 z hz).le)
          linarith only [hLower, hyDist, hdist₀]
      · rcases hyBoundary with ⟨⟨hyFront, hyW⟩, hSide⟩
        rcases hClosureB hEq y hyD with ⟨hyU, hyS⟩ | ⟨hyOut, _⟩
        · have hyZero : sOf y = 0 := by
            have hside0 := hSide 0 hZeroIc
            linarith only [hside0, hyS]
          have hyN := hZero y (hUρ'close hyU) hyW hyZero
          exact (Set.disjoint_left.mp hFrontNdisj) hyFront hyN
        · exact hyOut (hNclose (frontier_subset_closure hyFront))
    have hNoBoth : ¬ ((closure D ∩ AN).Nonempty ∧ (closure D ∩ BN).Nonempty) := by
      rintro ⟨hAN, hBN⟩
      rcases hDcase with hEq | hEq
      · obtain ⟨y, hy⟩ := hBN
        exact (Set.disjoint_left.mp (hClDaBN hEq)) hy.1 hy.2
      · obtain ⟨y, hy⟩ := hAN
        exact (Set.disjoint_left.mp (hClDbAN hEq)) hy.1 hy.2
    refine ⟨hDaOpen, hDbOpen, hDaDbDisjoint, hDsplit, ?_, hNoBoth⟩
    constructor
    · intro hEq
      exact ⟨hClosureA hEq, hClDaBN hEq⟩
    · intro hEq
      exact ⟨hClosureB hEq, hClDbAN hEq⟩

end GKEK.Internal.Examples.Quadratic
