/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Examples.Quadratic.LemEkMorseGlobalLocalStructure
public import GeometricKineticEK.Helper.Examples.Quadratic.LemEkMorseGlobalTouchPointCritical
public import GeometricKineticEK.Helper.Examples.Quadratic.LemEkMorseGlobalSublevelClosure
import Mathlib.Topology.Closure

/-! # Assigning the two local sides to the global sublevel components -/

@[expose] public section

noncomputable section

open Set Topology
open scoped Matrix

namespace GKEK.Internal.Examples.Quadratic

private theorem sideAssignment_innerChart {d : ℕ} (γ lam1 : ℝ) (hγ : 0 < γ)
    (e : GKEK.Pos d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (hChart : GKEK.DiffChart γ (GKEK.qsNormal γ lam1 e) E P
      (GKEK.qsDiff γ lam1)) (s : ℝ) (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
    inner ℝ (GKEK.qsNormal γ lam1 e) (P (WithLp.toLp 2 (s, y))) = s := by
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

/-- The side assignment step in the proof of Lemma (lem:ek-morse-global), sourced: the local saddle
sides are assigned consistently to the two global sublevel components, with the corresponding
closure signs on every smaller box. -/
theorem lemEkMorseGlobalSideAssignment {d : ℕ} (U : GKEK.Pos d → ℝ)
    (qa qb qs : GKEK.Pos d) (lam1 : ℝ) (e₀ e : GKEK.Pos d)
    (hM : GKEK.MorseDoubleWell U qa qb qs lam1 e₀)
    (he : e = e₀ ∨ e = -e₀) (γ : ℝ) (hγ : 0 < γ)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (hChart : GKEK.DiffChart γ (GKEK.qsNormal γ lam1 e) E P
      (GKEK.qsDiff γ lam1)) :
    let Hs := GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)
    let L : Set (GKEK.Phase d) := {x | GKEK.ham U x < Hs}
    let Ca := connectedComponentIn L (GKEK.Phase.mk qa 0)
    let Cb := connectedComponentIn L (GKEK.Phase.mk qb 0)
    let z : GKEK.Phase d := GKEK.Phase.mk qs 0
    let μ := GKEK.qsRate γ lam1
    let a := GKEK.qsDiff γ lam1
    let n := GKEK.qsNormal γ lam1 e
    let g : ℝ → ℝ := fun s => μ / (2 * a) * s ^ 2
    let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
      fun y => (1 / 2) * GKEK.hamHessForm (GKEK.hessMat U qs) (E y)
    let Φ : GKEK.Chart (2 * d - 1) → GKEK.Phase d := fun c => z + P c
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧
      let Uρ₁ : Set (GKEK.Phase d) :=
        Φ '' (WithLp.toLp 2 '' ({s | g s < ρ₁} ×ˢ {y | G y < ρ₁}))
      let sOf : GKEK.Phase d → ℝ := fun x => inner ℝ n (x - z)
      let Sminus := Uρ₁ ∩ {x | GKEK.ham U x < Hs} ∩ {x | sOf x < 0}
      let Splus := Uρ₁ ∩ {x | GKEK.ham U x < Hs} ∩ {x | 0 < sOf x}
      ((Sminus ⊆ Ca ∧ Splus ⊆ Cb ∧ Ca ∩ Uρ₁ = Sminus ∧ Cb ∩ Uρ₁ = Splus ∧
          ∀ ρ ∈ Ioo 0 ρ₁,
            let Uρ : Set (GKEK.Phase d) :=
              Φ '' (WithLp.toLp 2 '' ({s | g s < ρ} ×ˢ {y | G y < ρ}))
            closure Ca ∩ closure Uρ ⊆ {x | sOf x ≤ 0} ∧
              closure Cb ∩ closure Uρ ⊆ {x | 0 ≤ sOf x}) ∨
        (Splus ⊆ Ca ∧ Sminus ⊆ Cb ∧ Ca ∩ Uρ₁ = Splus ∧ Cb ∩ Uρ₁ = Sminus ∧
          ∀ ρ ∈ Ioo 0 ρ₁,
            let Uρ : Set (GKEK.Phase d) :=
              Φ '' (WithLp.toLp 2 '' ({s | g s < ρ} ×ˢ {y | G y < ρ}))
            closure Ca ∩ closure Uρ ⊆ {x | 0 ≤ sOf x} ∧
              closure Cb ∩ closure Uρ ⊆ {x | sOf x ≤ 0})) := by
  classical
  let Hs := GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)
  let L : Set (GKEK.Phase d) := {x | GKEK.ham U x < Hs}
  let Ca := connectedComponentIn L (GKEK.Phase.mk qa 0)
  let Cb := connectedComponentIn L (GKEK.Phase.mk qb 0)
  let z : GKEK.Phase d := GKEK.Phase.mk qs 0
  let μ := GKEK.qsRate γ lam1
  let a := GKEK.qsDiff γ lam1
  let n := GKEK.qsNormal γ lam1 e
  let g : ℝ → ℝ := fun s => μ / (2 * a) * s ^ 2
  let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
    fun y => (1 / 2) * GKEK.hamHessForm (GKEK.hessMat U qs) (E y)
  let Φ : GKEK.Chart (2 * d - 1) → GKEK.Phase d := fun c => z + P c
  let Uρ : ℝ → Set (GKEK.Phase d) := fun ρ =>
    Φ '' (WithLp.toLp 2 '' ({s | g s < ρ} ×ˢ {y | G y < ρ}))
  let sOf : GKEK.Phase d → ℝ := fun x => inner ℝ n (x - z)
  have hLoc := lemEkMorseGlobalLocalStructure U qa qb qs lam1 e₀ e hM he γ hγ E P hChart
  rcases hLoc with ⟨ρ₁, _C₃, hρ₁, _hC₃, hcoord, hSides⟩
  rcases hSides with ⟨hSminusConn, hSplusConn, _hzSides⟩
  let Sminus := Uρ ρ₁ ∩ {x | GKEK.ham U x < Hs} ∩ {x | sOf x < 0}
  let Splus := Uρ ρ₁ ∩ {x | GKEK.ham U x < Hs} ∩ {x | 0 < sOf x}
  have hTouch := lemEkMorseGlobalTouchPointCritical U qa qb qs hM.standing hM.c2
    hM.crit hM.height hM.unique
  have hTouch' : closure Ca ∩ closure Cb = {z} := by
    simpa only [Hs, L, Ca, Cb, z] using hTouch
  have hSub := lemEkMorseGlobalSublevelClosure U qa qb hM.standing
  have hSub' :
      (GKEK.Phase.mk qa 0 ∈ Ca ∧ GKEK.Phase.mk qb 0 ∈ Cb ∧ Disjoint Ca Cb ∧
        ∀ x, (x ∈ L ↔ x ∈ Ca ∨ x ∈ Cb)) ∧
        {x | GKEK.ham U x ≤ Hs} = closure Ca ∪ closure Cb := by
    simpa only [Hs, L, Ca, Cb] using hSub
  rcases hSub' with ⟨⟨_hqaCa, _hqbCb, hDisjoint, hLcases⟩, _hClosedLevel⟩
  have hzTouch : z ∈ closure Ca ∩ closure Cb := by
    rw [hTouch']
    simp
  let coord : GKEK.Phase d → GKEK.Chart (2 * d - 1) := fun x => P.symm (x - z)
  let f₁ : GKEK.Phase d → ℝ := fun x => g (WithLp.ofLp (coord x)).1
  let f₂ : GKEK.Phase d → ℝ := fun x => G (WithLp.ofLp (coord x)).2
  have hCoordCont : Continuous coord := by
    dsimp [coord]
    fun_prop
  have hChartCoordCont : Continuous (fun x => WithLp.ofLp (coord x)) := by
    exact (WithLp.prod_continuous_ofLp (2 : ENNReal) ℝ
      (EuclideanSpace ℝ (Fin (2 * d - 1)))).comp hCoordCont
  have hf₁ : Continuous f₁ := by
    dsimp [f₁]
    exact (by fun_prop : Continuous g).comp (continuous_fst.comp hChartCoordCont)
  have hf₂ : Continuous f₂ := by
    dsimp [f₂]
    let Aop : GKEK.Pos d →L[ℝ] GKEK.Pos d :=
      (Matrix.toEuclideanLin (GKEK.hessMat U qs)).toContinuousLinearMap
    have hrepr : GKEK.hamHessForm (GKEK.hessMat U qs) =
        fun x : GKEK.Phase d => inner ℝ x.q (Aop x.q) + ‖x.p‖ ^ 2 := by
      funext x
      change (WithLp.ofLp x.q) ⬝ᵥ
          (GKEK.hessMat U qs *ᵥ (WithLp.ofLp x.q)) + ‖x.p‖ ^ 2 = _
      dsimp [Aop]
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct_comm]
    have hq : Continuous (fun y : EuclideanSpace ℝ (Fin (2 * d - 1)) => (E y).q) := by
      let qProj : GKEK.Phase d →L[ℝ] GKEK.Pos d :=
        WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
      change Continuous (fun y => qProj (E y))
      exact qProj.continuous.comp E.continuous
    have hp : Continuous (fun y : EuclideanSpace ℝ (Fin (2 * d - 1)) => (E y).p) := by
      let pProj : GKEK.Phase d →L[ℝ] GKEK.Pos d :=
        WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
      change Continuous (fun y => pProj (E y))
      exact pProj.continuous.comp E.continuous
    have hAq : Continuous (fun y : EuclideanSpace ℝ (Fin (2 * d - 1)) => Aop ((E y).q)) :=
      Aop.continuous.comp hq
    have hinner : Continuous (fun y : EuclideanSpace ℝ (Fin (2 * d - 1)) =>
        inner ℝ (E y).q (Aop ((E y).q))) := hq.inner hAq
    have hnorm : Continuous (fun y : EuclideanSpace ℝ (Fin (2 * d - 1)) =>
        ‖(E y).p‖ ^ 2) := by
      fun_prop
    have hG : Continuous G := by
      change Continuous (fun y => (1 / 2 : ℝ) *
        GKEK.hamHessForm (GKEK.hessMat U qs) (E y))
      have hG_repr :
          (fun y : EuclideanSpace ℝ (Fin (2 * d - 1)) =>
            (1 / 2 : ℝ) * GKEK.hamHessForm (GKEK.hessMat U qs) (E y)) =
          (fun y => (1 / 2 : ℝ) *
            (inner ℝ (E y).q (Aop ((E y).q)) + ‖(E y).p‖ ^ 2)) := by
        funext y
        rw [hrepr]
      rw [hG_repr]
      exact continuous_const.mul (hinner.add hnorm)
    exact hG.comp (continuous_snd.comp hChartCoordCont)
  have hUmem (ρ : ℝ) (x : GKEK.Phase d) : x ∈ Uρ ρ ↔ f₁ x < ρ ∧ f₂ x < ρ := by
    constructor
    · rintro ⟨c, ⟨v, hv, hvc⟩, hxc⟩
      rcases v with ⟨s, y⟩
      have hv' : g s < ρ ∧ G y < ρ := by
        simpa only [Set.mem_prod, Set.mem_ofPred_eq] using hv
      have hcoordEq : coord x = WithLp.toLp 2 (s, y) := by
        change P.symm (x - z) = WithLp.toLp 2 (s, y)
        rw [← hxc, ← hvc]
        simp [Φ]
      change g (WithLp.ofLp (coord x)).1 < ρ ∧ G (WithLp.ofLp (coord x)).2 < ρ
      rw [hcoordEq]
      simpa only [WithLp.ofLp_toLp] using hv'
    · intro hx
      let c := coord x
      let v := WithLp.ofLp c
      refine ⟨c, ⟨v, ?_, rfl⟩, ?_⟩
      · change g v.1 < ρ ∧ G v.2 < ρ
        exact hx
      · simp [c, coord, Φ]
  have hUeq (ρ : ℝ) : Uρ ρ = {x | f₁ x < ρ ∧ f₂ x < ρ} := by
    ext x
    exact hUmem ρ x
  have hUopen : IsOpen (Uρ ρ₁) := by
    rw [hUeq]
    exact (isOpen_lt hf₁ continuous_const).inter (isOpen_lt hf₂ continuous_const)
  have hUzero : z ∈ Uρ ρ₁ := by
    rw [hUeq ρ₁]
    have hf₁z : f₁ z = 0 := by simp [f₁, coord, z, g]
    have hGzero : G 0 = 0 := by
      change (1 / 2 : ℝ) * GKEK.hamHessForm (GKEK.hessMat U qs) (E 0) = 0
      rw [map_zero E]
      simp [GKEK.hamHessForm, GKEK.Phase.q, GKEK.Phase.p]
    have hf₂z : f₂ z = 0 := by simp [f₂, coord, z, hGzero]
    change f₁ z < ρ₁ ∧ f₂ z < ρ₁
    rw [hf₁z, hf₂z]
    exact ⟨hρ₁, hρ₁⟩
  have hClosedBox (ρ : ℝ) : IsClosed {x | f₁ x ≤ ρ ∧ f₂ x ≤ ρ} := by
    exact (isClosed_le hf₁ continuous_const).inter (isClosed_le hf₂ continuous_const)
  have hBoxClosure (ρ : ℝ) :
      closure (Uρ ρ) ⊆ {x | f₁ x ≤ ρ ∧ f₂ x ≤ ρ} := by
    apply closure_minimal _ (hClosedBox ρ)
    intro x hx
    rw [hUeq] at hx
    exact ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  have hNested (ρ : ℝ) (hρ : ρ < ρ₁) : closure (Uρ ρ) ⊆ Uρ ρ₁ := by
    intro x hx
    rw [hUeq ρ₁]
    have hbox := hBoxClosure ρ hx
    exact ⟨hbox.1.trans_lt hρ, hbox.2.trans_lt hρ⟩
  have hCoordSof (x : GKEK.Phase d) (hx : x ∈ Uρ ρ₁) :
      sOf x = (WithLp.ofLp (coord x)).1 := by
    rcases hx with ⟨c, ⟨v, hv, hvc⟩, hxc⟩
    rcases v with ⟨s, y⟩
    have hcoordEq : coord x = WithLp.toLp 2 (s, y) := by
      change P.symm (x - z) = WithLp.toLp 2 (s, y)
      rw [← hxc, ← hvc]
      simp [Φ]
    have hs : sOf (Φ (WithLp.toLp 2 (s, y))) = s := by
      change inner ℝ n ((z + P (WithLp.toLp 2 (s, y))) - z) = s
      rw [add_sub_cancel_left]
      exact sideAssignment_innerChart γ lam1 hγ e E P hChart s y
    calc
      sOf x = sOf (Φ (WithLp.toLp 2 (s, y))) := by
        change inner ℝ n (x - z) = inner ℝ n ((Φ (WithLp.toLp 2 (s, y))) - z)
        rw [← hxc, ← hvc]
      _ = s := hs
      _ = (WithLp.ofLp (coord x)).1 := by rw [hcoordEq]
  have hSmallBox (ρ : ℝ) (hρ : ρ < ρ₁) :
      closure (Uρ ρ) ⊆ Uρ ρ₁ := hNested ρ hρ
  have hSminusSubL : Sminus ⊆ L := by
    intro x hx
    exact hx.1.2
  have hSplusSubL : Splus ⊆ L := by
    intro x hx
    exact hx.1.2
  have hzCa : z ∈ closure Ca := hzTouch.1
  have hzCb : z ∈ closure Cb := hzTouch.2
  have hCaNear : (Ca ∩ Uρ ρ₁).Nonempty :=
    (closure_inter_open_nonempty_iff hUopen).1 ⟨z, hzCa, hUzero⟩
  have hCbNear : (Cb ∩ Uρ ρ₁).Nonempty :=
    (closure_inter_open_nonempty_iff hUopen).1 ⟨z, hzCb, hUzero⟩
  obtain ⟨xA, hxACa, hxAU⟩ := hCaNear
  obtain ⟨xB, hxBCb, hxBU⟩ := hCbNear
  have hxAL : xA ∈ L := connectedComponentIn_subset L _ hxACa
  have hxBL : xB ∈ L := connectedComponentIn_subset L _ hxBCb
  have hxASide : xA ∈ Sminus ∨ xA ∈ Splus := by
    have hsign := hcoord xA hxAU (by simpa [L] using hxAL)
    have hsne : sOf xA ≠ 0 := by
      intro hs
      have hfirst : (WithLp.ofLp (coord xA)).1 = 0 := by
        rw [← hCoordSof xA hxAU, hs]
      exact hsign.1 hfirst
    rcases lt_or_gt_of_ne hsne with hneg | hpos
    · exact Or.inl ⟨⟨hxAU, hxAL⟩, hneg⟩
    · exact Or.inr ⟨⟨hxAU, hxAL⟩, hpos⟩
  have hxBSide : xB ∈ Sminus ∨ xB ∈ Splus := by
    have hsign := hcoord xB hxBU (by simpa [L] using hxBL)
    have hsne : sOf xB ≠ 0 := by
      intro hs
      have hfirst : (WithLp.ofLp (coord xB)).1 = 0 := by
        rw [← hCoordSof xB hxBU, hs]
      exact hsign.1 hfirst
    rcases lt_or_gt_of_ne hsne with hneg | hpos
    · exact Or.inl ⟨⟨hxBU, hxBL⟩, hneg⟩
    · exact Or.inr ⟨⟨hxBU, hxBL⟩, hpos⟩
  have hSideSubset (S : Set (GKEK.Phase d)) (hS : IsConnected S)
      (hSL : S ⊆ L) (x : GKEK.Phase d) (hxS : x ∈ S) (hxC : x ∈ Ca) : S ⊆ Ca := by
    have hcomp : connectedComponentIn L x = Ca := (connectedComponentIn_eq hxC).symm
    rw [← hcomp]
    exact hS.2.subset_connectedComponentIn hxS hSL
  have hSideSubsetB (S : Set (GKEK.Phase d)) (hS : IsConnected S)
      (hSL : S ⊆ L) (x : GKEK.Phase d) (hxS : x ∈ S) (hxC : x ∈ Cb) : S ⊆ Cb := by
    have hcomp : connectedComponentIn L x = Cb := (connectedComponentIn_eq hxC).symm
    rw [← hcomp]
    exact hS.2.subset_connectedComponentIn hxS hSL
  have hsOfCont : Continuous sOf := by
    change Continuous (fun x => inner ℝ n (x - z))
    fun_prop
  have hMinusClosure : closure Sminus ⊆ {x | sOf x ≤ 0} := by
    apply closure_minimal _ (isClosed_le hsOfCont continuous_const)
    intro x hx
    exact le_of_lt hx.2
  have hPlusClosure : closure Splus ⊆ {x | 0 ≤ sOf x} := by
    apply closure_minimal _ (isClosed_le continuous_const hsOfCont)
    intro x hx
    exact le_of_lt hx.2
  have hLocalClosure (C S : Set (GKEK.Phase d))
      (hEq : C ∩ Uρ ρ₁ = S) : closure C ∩ Uρ ρ₁ ⊆ closure S := by
    intro x hx
    apply mem_closure_iff.2
    intro V hV hxV
    have hOpen : IsOpen (V ∩ Uρ ρ₁) := hV.inter hUopen
    have hpoint : x ∈ V ∩ Uρ ρ₁ := ⟨hxV, hx.2⟩
    obtain ⟨y, hyV, hyC⟩ := (mem_closure_iff.1 hx.1) (V ∩ Uρ ρ₁) hOpen hpoint
    have hyS : y ∈ S := by
      rw [← hEq]
      exact ⟨hyC, hyV.2⟩
    exact ⟨y, hyV.1, hyS⟩
  have hBoxClassification (x : GKEK.Phase d) (hxU : x ∈ Uρ ρ₁) (hxL : x ∈ L) :
      x ∈ Sminus ∨ x ∈ Splus := by
    have hsign := hcoord x hxU (by simpa [L] using hxL)
    have hsne : sOf x ≠ 0 := by
      intro hs
      have hfirst : (WithLp.ofLp (coord x)).1 = 0 := by
        rw [← hCoordSof x hxU, hs]
      exact hsign.1 hfirst
    rcases lt_or_gt_of_ne hsne with hneg | hpos
    · exact Or.inl ⟨⟨hxU, hxL⟩, hneg⟩
    · exact Or.inr ⟨⟨hxU, hxL⟩, hpos⟩
  have hInterCaMinus (hSC : Sminus ⊆ Ca) (hTD : Splus ⊆ Cb) :
      Ca ∩ Uρ ρ₁ = Sminus := by
    apply Subset.antisymm
    · intro x hx
      rcases hBoxClassification x hx.2 (connectedComponentIn_subset L _ hx.1) with hS | hT
      · exact hS
      · exact False.elim (Set.disjoint_left.mp hDisjoint hx.1 (hTD hT))
    · intro x hx
      exact ⟨hSC hx, hx.1.1⟩
  have hInterCbPlus (hSC : Sminus ⊆ Ca) (hTD : Splus ⊆ Cb) :
      Cb ∩ Uρ ρ₁ = Splus := by
    apply Subset.antisymm
    · intro x hx
      rcases hBoxClassification x hx.2 (connectedComponentIn_subset L _ hx.1) with hS | hT
      · exact False.elim (Set.disjoint_left.mp hDisjoint (hSC hS) hx.1)
      · exact hT
    · intro x hx
      exact ⟨hTD hx, hx.1.1⟩
  have hInterCaPlus (hSC : Splus ⊆ Ca) (hTD : Sminus ⊆ Cb) :
      Ca ∩ Uρ ρ₁ = Splus := by
    apply Subset.antisymm
    · intro x hx
      rcases hBoxClassification x hx.2 (connectedComponentIn_subset L _ hx.1) with hS | hT
      · exact False.elim (Set.disjoint_left.mp hDisjoint hx.1 (hTD hS))
      · exact hT
    · intro x hx
      exact ⟨hSC hx, hx.1.1⟩
  have hInterCbMinus (hSC : Splus ⊆ Ca) (hTD : Sminus ⊆ Cb) :
      Cb ∩ Uρ ρ₁ = Sminus := by
    apply Subset.antisymm
    · intro x hx
      rcases hBoxClassification x hx.2 (connectedComponentIn_subset L _ hx.1) with hS | hT
      · exact hS
      · exact False.elim (Set.disjoint_left.mp hDisjoint (hSC hT) hx.1)
    · intro x hx
      exact ⟨hTD hx, hx.1.1⟩
  have hSmallSame (hCa : Ca ∩ Uρ ρ₁ = Sminus) (hCb : Cb ∩ Uρ ρ₁ = Splus)
      (ρ : ℝ) (hρ : ρ < ρ₁) :
      closure Ca ∩ closure (Uρ ρ) ⊆ {x | sOf x ≤ 0} ∧
        closure Cb ∩ closure (Uρ ρ) ⊆ {x | 0 ≤ sOf x} := by
    constructor
    · intro x hx
      exact hMinusClosure <| hLocalClosure Ca Sminus hCa ⟨hx.1, hSmallBox ρ hρ hx.2⟩
    · intro x hx
      exact hPlusClosure <| hLocalClosure Cb Splus hCb ⟨hx.1, hSmallBox ρ hρ hx.2⟩
  have hSmallRev (hCa : Ca ∩ Uρ ρ₁ = Splus) (hCb : Cb ∩ Uρ ρ₁ = Sminus)
      (ρ : ℝ) (hρ : ρ < ρ₁) :
      closure Ca ∩ closure (Uρ ρ) ⊆ {x | 0 ≤ sOf x} ∧
        closure Cb ∩ closure (Uρ ρ) ⊆ {x | sOf x ≤ 0} := by
    constructor
    · intro x hx
      exact hPlusClosure <| hLocalClosure Ca Splus hCa ⟨hx.1, hSmallBox ρ hρ hx.2⟩
    · intro x hx
      exact hMinusClosure <| hLocalClosure Cb Sminus hCb ⟨hx.1, hSmallBox ρ hρ hx.2⟩
  refine ⟨ρ₁, hρ₁, ?_⟩
  change
    ((Sminus ⊆ Ca ∧ Splus ⊆ Cb ∧ Ca ∩ Uρ ρ₁ = Sminus ∧ Cb ∩ Uρ ρ₁ = Splus ∧
        ∀ ρ ∈ Ioo 0 ρ₁, closure Ca ∩ closure (Uρ ρ) ⊆ {x | sOf x ≤ 0} ∧
          closure Cb ∩ closure (Uρ ρ) ⊆ {x | 0 ≤ sOf x}) ∨
      (Splus ⊆ Ca ∧ Sminus ⊆ Cb ∧ Ca ∩ Uρ ρ₁ = Splus ∧ Cb ∩ Uρ ρ₁ = Sminus ∧
        ∀ ρ ∈ Ioo 0 ρ₁, closure Ca ∩ closure (Uρ ρ) ⊆ {x | 0 ≤ sOf x} ∧
          closure Cb ∩ closure (Uρ ρ) ⊆ {x | sOf x ≤ 0}))
  rcases hxASide with hAminus | hAplus
  · have hSminusToCa := hSideSubset Sminus hSminusConn hSminusSubL xA hAminus hxACa
    have hSplusToCb : Splus ⊆ Cb := by
      rcases hxBSide with hBminus | hBplus
      · exfalso
        exact Set.disjoint_left.mp hDisjoint (hSminusToCa hBminus) hxBCb
      · exact hSideSubsetB Splus hSplusConn hSplusSubL xB hBplus hxBCb
    have hCaEq := hInterCaMinus hSminusToCa hSplusToCb
    have hCbEq := hInterCbPlus hSminusToCa hSplusToCb
    left
    refine ⟨hSminusToCa, hSplusToCb, hCaEq, hCbEq, ?_⟩
    intro ρ hρ
    exact hSmallSame hCaEq hCbEq ρ hρ.2
  · have hSplusToCa := hSideSubset Splus hSplusConn hSplusSubL xA hAplus hxACa
    have hSminusToCb : Sminus ⊆ Cb := by
      rcases hxBSide with hBminus | hBplus
      · exact hSideSubsetB Sminus hSminusConn hSminusSubL xB hBminus hxBCb
      · exfalso
        exact Set.disjoint_left.mp hDisjoint (hSplusToCa hBplus) hxBCb
    have hCaEq := hInterCaPlus hSplusToCa hSminusToCb
    have hCbEq := hInterCbMinus hSplusToCa hSminusToCb
    right
    refine ⟨hSplusToCa, hSminusToCb, hCaEq, hCbEq, ?_⟩
    intro ρ hρ
    exact hSmallRev hCaEq hCbEq ρ hρ.2

end GKEK.Internal.Examples.Quadratic

end
