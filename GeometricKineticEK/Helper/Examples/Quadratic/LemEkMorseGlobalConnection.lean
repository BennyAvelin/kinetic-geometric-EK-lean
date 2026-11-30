/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Examples.Quadratic.LemEkMorseGlobalLocalBounds
public import GeometricKineticEK.Helper.Standing.AssmStandingHamiltonianSublevels
public import GeometricKineticEK.Helper.Wells.LemSublevelAccessMinimumInComponent
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Connected.Basic

/-! # Connecting the quadratic bridge end faces to the marked wells -/

set_option linter.style.longLine false

@[expose] public section

noncomputable section

open Set Topology
open scoped Matrix

namespace GKEK.Internal.Examples.Quadratic

private theorem connectionInnerChart {d : ℕ} (γ lam1 : ℝ) (hγ : 0 < γ)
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

private theorem connectionHamHessFormSmul {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) (x : GKEK.Phase d) :
    GKEK.hamHessForm A (t • x) = t ^ 2 * GKEK.hamHessForm A x := by
  simp only [GKEK.hamHessForm, GKEK.Phase.q, GKEK.Phase.p,
    WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul,
    smul_dotProduct, dotProduct_smul, norm_smul, Real.norm_eq_abs, smul_eq_mul]
  rw [mul_pow, sq_abs]
  ring

private theorem connectionHamHessFormContinuous {d : ℕ}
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
    change WithLp.ofLp x.q ⬝ᵥ A *ᵥ WithLp.ofLp x.q + ‖x.p‖ ^ 2 = _
    dsimp [Aop]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct_comm]
  rw [hrepr]
  exact hinner.add hnorm

private theorem connectionFaceConnected {d : ℕ}
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (hGhom : ∀ (t : ℝ) y, G (t • y) = t ^ 2 * G y)
    (hGnonneg : ∀ y, 0 ≤ G y) (hGzero : G 0 = 0)
    (r s : ℝ) (hr : 0 < r)
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) :
    IsConnected ((fun c : GKEK.Chart (2 * d - 1) => z + P c) ''
      (WithLp.toLp 2 '' ({s} ×ˢ closure {y | G y < r}))) := by
  let J : Set (EuclideanSpace ℝ (Fin (2 * d - 1))) := {y | G y < r}
  have hzero : (0 : EuclideanSpace ℝ (Fin (2 * d - 1))) ∈ J := by
    change G 0 < r
    rw [hGzero]
    exact hr
  have hstar : StarConvex ℝ (0 : EuclideanSpace ℝ (Fin (2 * d - 1))) J := by
    intro y hy a b ha hb hab
    change G (a • (0 : EuclideanSpace ℝ (Fin (2 * d - 1))) + b • y) < r
    change G y < r at hy
    simp only [smul_zero, zero_add]
    rw [hGhom]
    have hb1 : b ≤ 1 := by linarith
    have hbSq : b ^ 2 ≤ 1 := by nlinarith
    calc
      b ^ 2 * G y ≤ 1 * G y := mul_le_mul_of_nonneg_right hbSq (hGnonneg y)
      _ < r := by simpa using hy
  have hJconn : IsConnected J := hstar.isPathConnected hzero |>.isConnected
  have hclconn : IsConnected (closure J) := hJconn.closure
  have hprod : IsConnected (({s} : Set ℝ) ×ˢ closure J) :=
    isConnected_singleton.prod hclconn
  have hto : Continuous (WithLp.toLp 2 : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) →
      GKEK.Chart (2 * d - 1)) :=
    WithLp.prod_continuous_toLp 2 ℝ (EuclideanSpace ℝ (Fin (2 * d - 1)))
  have hΦ : Continuous (fun c : GKEK.Chart (2 * d - 1) => z + P c) := by fun_prop
  exact (hprod.image _ hto.continuousOn).image _ hΦ.continuousOn

private theorem connectionFaceInLowerComponent {d : ℕ}
    (H : GKEK.Phase d → ℝ) (hHcontinuous : Continuous H)
    (hHsublevelsCompact : ∀ t : ℝ, IsCompact {x | H x ≤ t})
    (a b : GKEK.Phase d)
    (hminCases : ∀ x, IsLocalMin H x → x = a ∨ x = b)
    (t0 t : ℝ) (ht : t < t0)
    (hbNotComponent : b ∉ connectedComponentIn {x | H x < t0} a)
    (F : Set (GKEK.Phase d)) (hFdeep : F ⊆ {x | H x < t})
    (hFbroad : F ⊆ connectedComponentIn {x | H x < t0} a) :
    F ⊆ connectedComponentIn {x | H x < t} a := by
  intro x hxF
  let O : Set (GKEK.Phase d) := connectedComponentIn {x | H x < t} x
  have hxDeep : H x < t := hFdeep hxF
  have hxO : x ∈ O := mem_connectedComponentIn hxDeep
  have hOpre : IsPreconnected O := isPreconnected_connectedComponentIn
  have hOsubsetX : O ⊆ connectedComponentIn {x | H x < t0} x := by
    apply hOpre.subset_connectedComponentIn hxO
    intro y hy
    have hyDeep : H y < t := connectedComponentIn_subset _ _ hy
    exact lt_trans hyDeep ht
  have hxBroad : x ∈ connectedComponentIn {x | H x < t0} a := hFbroad hxF
  have hBroadEq : connectedComponentIn {x | H x < t0} a =
      connectedComponentIn {x | H x < t0} x := connectedComponentIn_eq hxBroad
  have hOsubsetBroad : O ⊆ connectedComponentIn {x | H x < t0} a := by
    simpa only [← hBroadEq] using hOsubsetX
  obtain ⟨_, ⟨y, hyO, _, hyLocalMin⟩⟩ :=
    GKEK.Internal.Wells.sublevel_component_minimum H hHcontinuous hHsublevelsCompact
      t x hxDeep
  have hyBroad : y ∈ connectedComponentIn {x | H x < t0} a := hOsubsetBroad hyO
  rcases hminCases y hyLocalMin with hya | hyb
  · subst y
    have haO : a ∈ O := hyO
    have hOeq : O = connectedComponentIn {x | H x < t} a :=
      connectedComponentIn_eq haO
    rw [hOeq] at hxO
    exact hxO
  · subst y
    exact (hbNotComponent hyBroad).elim

/-- The connection step in the proof of Lemma (lem:ek-morse-global), sourced: the connected bridge
end faces lie in the corresponding components below the reduced level. -/
theorem lemEkMorseGlobalConnection {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb qs : GKEK.Pos d) (lam1 : ℝ) (e₀ e : GKEK.Pos d) (hM : GKEK.MorseDoubleWell U qa qb qs lam1 e₀) (he : e = e₀ ∨ e = -e₀) (γ : ℝ) (hγ : 0 < γ) (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (hChart : GKEK.DiffChart γ (GKEK.qsNormal γ lam1 e) E P (GKEK.qsDiff γ lam1)) (ρ₁ ρ₂ r₁ : ℝ) (hSmall : 0 < ρ₁ ∧ ρ₂ = ρ₁ / 4 ∧ 0 < r₁ ∧ ∀ rstar ∈ Ioc 0 r₁, 4 * rstar < ρ₂ ∧ rstar / 8 ≤ 3 * ρ₂ / 8 ∧ max (U qa) (U qb) < GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0) - 2 * rstar) (ρ : ℝ) (hSide : 0 < ρ ∧ ρ < ρ₁ ∧ let z : GKEK.Phase d := GKEK.Phase.mk qs 0; let μ := GKEK.qsRate γ lam1; let a := GKEK.qsDiff γ lam1; let n := GKEK.qsNormal γ lam1 e; let g : ℝ → ℝ := fun s => μ / (2 * a) * s ^ 2; let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun y => (1 / 2) * GKEK.hamHessForm (GKEK.hessMat U qs) (E y); let Φ : GKEK.Chart (2 * d - 1) → GKEK.Phase d := fun c => z + P c; let Uρ₁ : Set (GKEK.Phase d) := Φ '' (WithLp.toLp 2 '' ({s | g s < ρ₁} ×ˢ {y | G y < ρ₁})); let Uρ : Set (GKEK.Phase d) := Φ '' (WithLp.toLp 2 '' ({s | g s < ρ} ×ˢ {y | G y < ρ})); let sOf : GKEK.Phase d → ℝ := fun x => inner ℝ n (x - z); let Sminus := Uρ₁ ∩ {x | GKEK.ham U x < GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)} ∩ {x | sOf x < 0}; let Splus := Uρ₁ ∩ {x | GKEK.ham U x < GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)} ∩ {x | 0 < sOf x}; Sminus ⊆ connectedComponentIn {x | GKEK.ham U x < GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)} (GKEK.Phase.mk qa 0) ∧ Splus ⊆ connectedComponentIn {x | GKEK.ham U x < GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)} (GKEK.Phase.mk qb 0) ∧ closure (connectedComponentIn {x | GKEK.ham U x < GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)} (GKEK.Phase.mk qa 0)) ∩ Uρ ⊆ {x | sOf x ≤ 0} ∧ closure (connectedComponentIn {x | GKEK.ham U x < GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)} (GKEK.Phase.mk qb 0)) ∩ Uρ ⊆ {x | 0 ≤ sOf x}) (hEnergy : ∀ s y, GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2 < ρ₁ → (1 / 2) * GKEK.hamHessForm (GKEK.hessMat U qs) (E y) < ρ₁ → GKEK.ham U (GKEK.Phase.mk qs 0 + P (WithLp.toLp 2 (s, y))) ≤ GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0) - (7 / 8 : ℝ) * (GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2) + (9 / 8 : ℝ) * ((1 / 2) * GKEK.hamHessForm (GKEK.hessMat U qs) (E y))) : let Hs := GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0); let z : GKEK.Phase d := GKEK.Phase.mk qs 0; let μ := GKEK.qsRate γ lam1; let a := GKEK.qsDiff γ lam1; let g : ℝ → ℝ := fun s => μ / (2 * a) * s ^ 2; let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun y => (1 / 2) * GKEK.hamHessForm (GKEK.hessMat U qs) (E y); let Φ : GKEK.Chart (2 * d - 1) → GKEK.Phase d := fun c => z + P c; let Uρ₁ : Set (GKEK.Phase d) := Φ '' (WithLp.toLp 2 '' ({s | g s < ρ₁} ×ˢ {y | G y < ρ₁})); ∀ rstar ∈ Ioc 0 r₁, ∃ δ₀ > 0, ∃ sMinus sPlus : ℝ, {s | g s < 4 * rstar} = Ioo sMinus sPlus ∧ sMinus < 0 ∧ 0 < sPlus ∧ let J : Set (EuclideanSpace ℝ (Fin (2 * d - 1))) := {y | G y < rstar}; let faceMinus : Set (GKEK.Phase d) := Φ '' (WithLp.toLp 2 '' ({sMinus} ×ˢ closure J)); let facePlus : Set (GKEK.Phase d) := Φ '' (WithLp.toLp 2 '' ({sPlus} ×ˢ closure J)); IsConnected faceMinus ∧ IsConnected facePlus ∧ faceMinus ∪ facePlus ⊆ Uρ₁ ∧ (∀ x ∈ faceMinus, GKEK.ham U x ≤ Hs - (19 / 8 : ℝ) * rstar) ∧ (∀ x ∈ facePlus, GKEK.ham U x ≤ Hs - (19 / 8 : ℝ) * rstar) ∧ faceMinus ⊆ connectedComponentIn {x | GKEK.ham U x < Hs - δ₀} (GKEK.Phase.mk qa 0) ∧ facePlus ⊆ connectedComponentIn {x | GKEK.ham U x < Hs - δ₀} (GKEK.Phase.mk qb 0) ∧ δ₀ = 2 * rstar := by
  classical
  dsimp only
  intro rstar hrstar
  let Hs : ℝ := GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)
  let z : GKEK.Phase d := GKEK.Phase.mk qs 0
  let μ : ℝ := GKEK.qsRate γ lam1
  let a : ℝ := GKEK.qsDiff γ lam1
  let n : GKEK.Phase d := GKEK.qsNormal γ lam1 e
  let g : ℝ → ℝ := fun s => μ / (2 * a) * s ^ 2
  let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
    fun y => (1 / 2) * GKEK.hamHessForm (GKEK.hessMat U qs) (E y)
  let Φ : GKEK.Chart (2 * d - 1) → GKEK.Phase d := fun c => z + P c
  let Uρ₁ : Set (GKEK.Phase d) :=
    Φ '' (WithLp.toLp 2 '' ({s | g s < ρ₁} ×ˢ {y | G y < ρ₁}))
  let Uρ : Set (GKEK.Phase d) :=
    Φ '' (WithLp.toLp 2 '' ({s | g s < ρ} ×ˢ {y | G y < ρ}))
  let sOf : GKEK.Phase d → ℝ := fun x => inner ℝ n (x - z)
  let L : Set (GKEK.Phase d) := {x | GKEK.ham U x < Hs}
  let Ca : Set (GKEK.Phase d) := connectedComponentIn L (GKEK.Phase.mk qa 0)
  let Cb : Set (GKEK.Phase d) := connectedComponentIn L (GKEK.Phase.mk qb 0)
  let Sminus : Set (GKEK.Phase d) :=
    Uρ₁ ∩ {x | GKEK.ham U x < Hs} ∩ {x | sOf x < 0}
  let Splus : Set (GKEK.Phase d) :=
    Uρ₁ ∩ {x | GKEK.ham U x < Hs} ∩ {x | 0 < sOf x}
  rcases hSmall with ⟨hρ₁pos, hρ₂eq, _, hSmallR⟩
  rcases hSide with ⟨hρpos, _, hSideRest⟩
  rcases hSideRest with ⟨hSminus, hSideRest⟩
  rcases hSideRest with ⟨hSplus, hSideRest⟩
  rcases hSideRest with ⟨hCaSign, hCbSign⟩
  have h4rρ₂ := (hSmallR rstar hrstar).1
  have h4rρ₁ : 4 * rstar < ρ₁ := by nlinarith [h4rρ₂, hρ₂eq, hρ₁pos]
  have hrρ₁ : rstar < ρ₁ := by nlinarith [h4rρ₁, hrstar.1]
  have hLevel : Hs - 2 * rstar < Hs := by nlinarith [hrstar.1]
  have hμ : 0 < μ := by
    dsimp [μ, GKEK.qsRate]
    have hroot : γ < Real.sqrt (γ ^ 2 + 4 * lam1) := by
      apply Real.lt_sqrt_of_sq_lt
      nlinarith only [hγ, hM.index.2.1]
    linarith
  have ha : 0 < a := by
    have haEq : a = γ * ‖n.p‖ ^ 2 := hChart.2.2.2.1
    rw [haEq]
    exact mul_pos hγ (sq_pos_of_pos (norm_pos_iff.mpr hChart.2.1))
  let κ : ℝ := μ / (2 * a)
  have hκ : 0 < κ := by
    dsimp [κ]
    exact div_pos hμ (mul_pos (by norm_num) ha)
  have hg : ∀ s, g s = κ * s ^ 2 := by intro s; rfl
  obtain ⟨_, hLB⟩ :=
    GKEK.Internal.Examples.Quadratic.lemEkMorseGlobalLocalBounds
      U qa qb qs lam1 e₀ e hM he γ hγ E P hChart
  obtain ⟨_, hLB⟩ := hLB
  obtain ⟨_, hLB⟩ := hLB
  obtain ⟨_, hLB⟩ := hLB
  rcases hLB with ⟨_, hLB⟩
  rcases hLB with ⟨_, hLB⟩
  rcases hLB with ⟨_, hLB⟩
  rcases hLB with ⟨_, hLB⟩
  rcases hLB with ⟨hGbounds, _⟩
  have hGnonneg : ∀ y, 0 ≤ G y := by
    intro y
    exact le_trans (by positivity) (hGbounds y).1
  have hGzero : G 0 = 0 := by
    simp [G, GKEK.hamHessForm, GKEK.Phase.q, GKEK.Phase.p]
  have hGhom : ∀ (t : ℝ) y, G (t • y) = t ^ 2 * G y := by
    intro t y
    dsimp [G]
    rw [map_smul, connectionHamHessFormSmul]
    ring
  have hGcont : Continuous G := by
    change Continuous (fun y => (1 / 2 : ℝ) *
      GKEK.hamHessForm (GKEK.hessMat U qs) (E y))
    exact continuous_const.mul
      ((connectionHamHessFormContinuous _).comp E.continuous)
  have henergyAt (s : ℝ) (y : EuclideanSpace ℝ (Fin (2 * d - 1)))
      (hs : g s < ρ₁) (hy : G y < ρ₁) :
      GKEK.ham U (Φ (WithLp.toLp 2 (s, y))) ≤
        Hs - (7 / 8 : ℝ) * g s + (9 / 8 : ℝ) * G y := by
    simpa [Hs, z, μ, a, g, G, Φ] using hEnergy s y hs hy
  have hpointBox (R s : ℝ) (y : EuclideanSpace ℝ (Fin (2 * d - 1)))
      (hs : g s < R) (hy : G y < R) :
      Φ (WithLp.toLp 2 (s, y)) ∈
        Φ '' (WithLp.toLp 2 '' ({s | g s < R} ×ˢ {y | G y < R})) := by
    refine ⟨WithLp.toLp 2 (s, y), ?_, rfl⟩
    refine ⟨(s, y), ?_, rfl⟩
    exact ⟨hs, hy⟩
  have hpointSide (s : ℝ) (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
      sOf (Φ (WithLp.toLp 2 (s, y))) = s := by
    change inner ℝ n ((z + P (WithLp.toLp 2 (s, y))) - z) = s
    rw [add_sub_cancel_left]
    exact connectionInnerChart γ lam1 hγ e E P hChart s y
  have hd : 0 < d := by
    by_contra hnot
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos hnot
    subst d
    exact hM.standing.ne (Subsingleton.elim _ _)
  obtain ⟨hHamContinuous, hHamCompact, hMinSet, _⟩ :=
    GKEK.Internal.Standing.hamiltonianSublevels hd U qa qb hM.standing
  have hminCases : ∀ x, IsLocalMin (GKEK.ham U) x →
      x = GKEK.Phase.mk qa 0 ∨ x = GKEK.Phase.mk qb 0 := by
    intro x hx
    have hxmem : x ∈ ({GKEK.Phase.mk qa 0, GKEK.Phase.mk qb 0} : Set (GKEK.Phase d)) := by
      rw [← hMinSet]
      exact hx
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hxmem
  have hminCasesSwap : ∀ x, IsLocalMin (GKEK.ham U) x →
      x = GKEK.Phase.mk qb 0 ∨ x = GKEK.Phase.mk qa 0 := by
    intro x hx
    rcases hminCases x hx with hqa | hqb
    · exact Or.inr hqa
    · exact Or.inl hqb
  let J : Set (EuclideanSpace ℝ (Fin (2 * d - 1))) := {y | G y < rstar}
  let c : ℝ := 4 * rstar / κ
  let sMinus : ℝ := -Real.sqrt c
  let sPlus : ℝ := Real.sqrt c
  let faceMinus : Set (GKEK.Phase d) :=
    Φ '' (WithLp.toLp 2 '' ({sMinus} ×ˢ closure J))
  let facePlus : Set (GKEK.Phase d) :=
    Φ '' (WithLp.toLp 2 '' ({sPlus} ×ˢ closure J))
  have hc : 0 < c := by
    dsimp [c]
    exact div_pos (mul_pos (by norm_num) hrstar.1) hκ
  have hrootSq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  have hInterval : {s | g s < 4 * rstar} = Set.Ioo sMinus sPlus := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
    rw [hg s]
    have hsq : κ * s ^ 2 < 4 * rstar ↔ s ^ 2 < c := by
      dsimp [c]
      rw [lt_div_iff₀ hκ]
      simp only [mul_comm]
    rw [hsq, Real.sq_lt]
  have hgsMinus : g sMinus = 4 * rstar := by
    rw [hg]
    change κ * (-Real.sqrt c) ^ 2 = 4 * rstar
    rw [neg_sq, hrootSq]
    dsimp [c]
    field_simp [ne_of_gt hκ]
  have hgsPlus : g sPlus = 4 * rstar := by
    rw [hg]
    change κ * (Real.sqrt c) ^ 2 = 4 * rstar
    rw [hrootSq]
    dsimp [c]
    field_simp [ne_of_gt hκ]
  have hsMinus : sMinus < 0 := by
    dsimp [sMinus]
    exact neg_neg_of_pos (Real.sqrt_pos.2 hc)
  have hsPlus : 0 < sPlus := Real.sqrt_pos.2 hc
  have hclosureG : closure J ⊆ {y | G y ≤ rstar} := by
    apply closure_minimal ?_ (isClosed_le hGcont continuous_const)
    intro y hy
    change G y < rstar at hy
    exact le_of_lt hy
  have hGltρ₁ (y : EuclideanSpace ℝ (Fin (2 * d - 1))) (hy : y ∈ closure J) :
      G y < ρ₁ := lt_of_le_of_lt (hclosureG hy) hrρ₁
  have hgsMinusρ₁ : g sMinus < ρ₁ := by rw [hgsMinus]; exact h4rρ₁
  have hgsPlusρ₁ : g sPlus < ρ₁ := by rw [hgsPlus]; exact h4rρ₁
  have hFaceConnectedMinus : IsConnected faceMinus := by
    simpa [faceMinus, J, Φ] using
      connectionFaceConnected G hGhom hGnonneg hGzero rstar sMinus hrstar.1 z P
  have hFaceConnectedPlus : IsConnected facePlus := by
    simpa [facePlus, J, Φ] using
      connectionFaceConnected G hGhom hGnonneg hGzero rstar sPlus hrstar.1 z P
  have hFaceBoxMinus : faceMinus ⊆ Uρ₁ := by
    intro x hx
    rcases hx with ⟨c', hc', rfl⟩
    rcases hc' with ⟨v, hv, rfl⟩
    rcases v with ⟨s, y⟩
    rcases hv with ⟨hs, hy⟩
    have hs' : s = sMinus := by simpa using hs
    subst s
    exact hpointBox ρ₁ sMinus y hgsMinusρ₁ (hGltρ₁ y hy)
  have hFaceBoxPlus : facePlus ⊆ Uρ₁ := by
    intro x hx
    rcases hx with ⟨c', hc', rfl⟩
    rcases hc' with ⟨v, hv, rfl⟩
    rcases v with ⟨s, y⟩
    rcases hv with ⟨hs, hy⟩
    have hs' : s = sPlus := by simpa using hs
    subst s
    exact hpointBox ρ₁ sPlus y hgsPlusρ₁ (hGltρ₁ y hy)
  have hFaceEnergy (s : ℝ) (hs : g s = 4 * rstar) :
      ∀ x ∈ Φ '' (WithLp.toLp 2 '' ({s} ×ˢ closure J)),
        GKEK.ham U x ≤ Hs - (19 / 8 : ℝ) * rstar := by
    intro x hx
    rcases hx with ⟨c', hc', rfl⟩
    rcases hc' with ⟨v, hv, rfl⟩
    rcases v with ⟨s', y⟩
    rcases hv with ⟨hs', hy⟩
    have hseq : s' = s := by simpa using hs'
    subst s'
    have hGy : G y ≤ rstar := hclosureG hy
    have hGlt : G y < ρ₁ := lt_of_le_of_lt hGy hrρ₁
    have hE := henergyAt s y (by rw [hs]; exact h4rρ₁) hGlt
    rw [hs] at hE
    calc
      GKEK.ham U (Φ (WithLp.toLp 2 (s, y))) ≤
          Hs - (7 / 8 : ℝ) * (4 * rstar) + (9 / 8 : ℝ) * G y := by
            simpa [Φ] using hE
      _ ≤ Hs - (19 / 8 : ℝ) * rstar := by
        have hGterm : (9 / 8 : ℝ) * G y ≤ (9 / 8 : ℝ) * rstar :=
          mul_le_mul_of_nonneg_left hGy (by norm_num)
        linarith only [hGterm]
  have hFaceEnergyMinus : ∀ x ∈ faceMinus,
      GKEK.ham U x ≤ Hs - (19 / 8 : ℝ) * rstar := by
    intro x hx
    change x ∈ Φ '' (WithLp.toLp 2 '' ({sMinus} ×ˢ closure J)) at hx
    exact hFaceEnergy sMinus hgsMinus x hx
  have hFaceEnergyPlus : ∀ x ∈ facePlus,
      GKEK.ham U x ≤ Hs - (19 / 8 : ℝ) * rstar := by
    intro x hx
    change x ∈ Φ '' (WithLp.toLp 2 '' ({sPlus} ×ˢ closure J)) at hx
    exact hFaceEnergy sPlus hgsPlus x hx
  have hFaceInCa : faceMinus ⊆ Ca := by
    intro x hx
    apply hSminus
    change x ∈ Uρ₁ ∩ {x | GKEK.ham U x < Hs} ∩ {x | sOf x < 0}
    refine ⟨⟨hFaceBoxMinus hx,
      lt_of_le_of_lt (hFaceEnergyMinus x hx) (by nlinarith only [hrstar.1])⟩, ?_⟩
    · have hsign : sOf x = sMinus := by
        rcases hx with ⟨c', hc', rfl⟩
        rcases hc' with ⟨v, hv, rfl⟩
        rcases v with ⟨s, y⟩
        rcases hv with ⟨hs, hy⟩
        have hs' : s = sMinus := by simpa using hs
        subst s
        exact hpointSide sMinus y
      change sOf x < 0
      rw [hsign]
      exact hsMinus
  have hFaceInCb : facePlus ⊆ Cb := by
    intro x hx
    apply hSplus
    change x ∈ Uρ₁ ∩ {x | GKEK.ham U x < Hs} ∩ {x | 0 < sOf x}
    refine ⟨⟨hFaceBoxPlus hx,
      lt_of_le_of_lt (hFaceEnergyPlus x hx) (by nlinarith only [hrstar.1])⟩, ?_⟩
    · have hsign : sOf x = sPlus := by
        rcases hx with ⟨c', hc', rfl⟩
        rcases hc' with ⟨v, hv, rfl⟩
        rcases v with ⟨s, y⟩
        rcases hv with ⟨hs, hy⟩
        have hs' : s = sPlus := by simpa using hs
        subst s
        exact hpointSide sPlus y
      change 0 < sOf x
      rw [hsign]
      exact hsPlus
  have hgcont : Continuous g := by fun_prop
  have hsmallAtZero : {s : ℝ | g s < min ρ ρ₁} ∈ 𝓝 (0 : ℝ) := by
    apply (isOpen_lt hgcont continuous_const).mem_nhds
    simpa [g] using lt_min hρpos hρ₁pos
  obtain ⟨δ, hδpos, hδball⟩ := Metric.mem_nhds_iff.mp hsmallAtZero
  let s₀ : ℝ := δ / 2
  have hs₀pos : 0 < s₀ := by dsimp [s₀]; linarith
  have hs₀ball : s₀ ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs]
    dsimp [s₀]
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hg₀small : g s₀ < min ρ ρ₁ := hδball hs₀ball
  have hg₀ρ : g s₀ < ρ := lt_of_lt_of_le hg₀small (min_le_left _ _)
  have hg₀ρ₁ : g s₀ < ρ₁ := lt_of_lt_of_le hg₀small (min_le_right _ _)
  have hgs₀pos : 0 < g s₀ := by rw [hg]; exact mul_pos hκ (sq_pos_of_pos hs₀pos)
  let xplus : GKEK.Phase d := Φ (WithLp.toLp 2 (s₀, 0))
  have hxplusUρ : xplus ∈ Uρ := by
    simpa [xplus, Uρ] using hpointBox ρ s₀ 0 hg₀ρ (by rw [hGzero]; exact hρpos)
  have hxplusUρ₁ : xplus ∈ Uρ₁ := by
    simpa [xplus, Uρ₁] using hpointBox ρ₁ s₀ 0 hg₀ρ₁ (by rw [hGzero]; exact hρ₁pos)
  have hEplus := henergyAt s₀ 0 hg₀ρ₁ (by rw [hGzero]; exact hρ₁pos)
  have hxplusHam : GKEK.ham U xplus < Hs := by
    have hEplus' : GKEK.ham U xplus ≤
        Hs - (7 / 8 : ℝ) * g s₀ + (9 / 8 : ℝ) * G 0 := by
      simpa [xplus] using hEplus
    rw [hGzero] at hEplus'
    linarith only [hEplus', hgs₀pos]
  have hxplusSign : sOf xplus = s₀ := hpointSide s₀ 0
  have hxplusInSide : xplus ∈ Splus := by
    change xplus ∈ Uρ₁ ∩ {x | GKEK.ham U x < Hs} ∩ {x | 0 < sOf x}
    refine ⟨⟨hxplusUρ₁, hxplusHam⟩, ?_⟩
    change 0 < sOf xplus
    rw [hxplusSign]
    exact hs₀pos
  have hxplusCb : xplus ∈ Cb := hSplus hxplusInSide
  have hqbNotCa : GKEK.Phase.mk qb 0 ∉ Ca := by
    intro hqbCa
    have hCaEqCb : Ca = Cb := connectedComponentIn_eq hqbCa
    have hxplusCa : xplus ∈ Ca := by rw [hCaEqCb]; exact hxplusCb
    have hsign : sOf xplus ≤ 0 := by
      have := hCaSign ⟨subset_closure hxplusCa, hxplusUρ⟩
      change sOf xplus ≤ 0 at this
      exact this
    rw [hxplusSign] at hsign
    linarith only [hsign, hs₀pos]
  let xminus : GKEK.Phase d := Φ (WithLp.toLp 2 (-s₀, 0))
  have hgminusρ : g (-s₀) < ρ := by simpa [g] using hg₀ρ
  have hgminusρ₁ : g (-s₀) < ρ₁ := by simpa [g] using hg₀ρ₁
  have hxminusUρ : xminus ∈ Uρ := by
    simpa [xminus, Uρ] using hpointBox ρ (-s₀) 0 hgminusρ (by rw [hGzero]; exact hρpos)
  have hxminusUρ₁ : xminus ∈ Uρ₁ := by
    simpa [xminus, Uρ₁] using hpointBox ρ₁ (-s₀) 0 hgminusρ₁ (by rw [hGzero]; exact hρ₁pos)
  have hEminus := henergyAt (-s₀) 0 hgminusρ₁ (by rw [hGzero]; exact hρ₁pos)
  have hxminusHam : GKEK.ham U xminus < Hs := by
    have hEminus' : GKEK.ham U xminus ≤
        Hs - (7 / 8 : ℝ) * g (-s₀) + (9 / 8 : ℝ) * G 0 := by
      simpa [xminus] using hEminus
    rw [hGzero] at hEminus'
    have hgminuspos : 0 < g (-s₀) := by simpa [g] using hgs₀pos
    linarith only [hEminus', hgminuspos]
  have hxminusSign : sOf xminus = -s₀ := hpointSide (-s₀) 0
  have hxminusInSide : xminus ∈ Sminus := by
    change xminus ∈ Uρ₁ ∩ {x | GKEK.ham U x < Hs} ∩ {x | sOf x < 0}
    refine ⟨⟨hxminusUρ₁, hxminusHam⟩, ?_⟩
    change sOf xminus < 0
    rw [hxminusSign]
    linarith only [hs₀pos]
  have hxminusCa : xminus ∈ Ca := hSminus hxminusInSide
  have hqaNotCb : GKEK.Phase.mk qa 0 ∉ Cb := by
    intro hqaCb
    have hCbEqCa : Cb = Ca := connectedComponentIn_eq hqaCb
    have hxminusCb : xminus ∈ Cb := by rw [hCbEqCa]; exact hxminusCa
    have hsign : 0 ≤ sOf xminus := by
      have := hCbSign ⟨subset_closure hxminusCb, hxminusUρ⟩
      change 0 ≤ sOf xminus at this
      exact this
    rw [hxminusSign] at hsign
    linarith only [hsign, hs₀pos]
  have hFaceDeepMinus : faceMinus ⊆ {x | GKEK.ham U x < Hs - 2 * rstar} := by
    intro x hx
    exact lt_of_le_of_lt (hFaceEnergyMinus x hx) (by nlinarith only [hrstar.1])
  have hFaceDeepPlus : facePlus ⊆ {x | GKEK.ham U x < Hs - 2 * rstar} := by
    intro x hx
    exact lt_of_le_of_lt (hFaceEnergyPlus x hx) (by nlinarith only [hrstar.1])
  have hLowerMinus : faceMinus ⊆
      connectedComponentIn {x | GKEK.ham U x < Hs - 2 * rstar} (GKEK.Phase.mk qa 0) :=
    connectionFaceInLowerComponent (GKEK.ham U) hHamContinuous hHamCompact
      (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0) hminCases Hs (Hs - 2 * rstar)
      hLevel hqbNotCa faceMinus hFaceDeepMinus hFaceInCa
  have hLowerPlus : facePlus ⊆
      connectedComponentIn {x | GKEK.ham U x < Hs - 2 * rstar} (GKEK.Phase.mk qb 0) :=
    connectionFaceInLowerComponent (GKEK.ham U) hHamContinuous hHamCompact
      (GKEK.Phase.mk qb 0) (GKEK.Phase.mk qa 0) hminCasesSwap Hs (Hs - 2 * rstar)
      hLevel hqaNotCb facePlus hFaceDeepPlus hFaceInCb
  refine ⟨2 * rstar, by nlinarith only [hrstar.1], sMinus, sPlus, hInterval, hsMinus,
    hsPlus, hFaceConnectedMinus, hFaceConnectedPlus, ?_, hFaceEnergyMinus,
    hFaceEnergyPlus, ?_, ?_, rfl⟩
  · intro x hx
    rcases hx with hx | hx
    · exact hFaceBoxMinus hx
    · exact hFaceBoxPlus hx
  · exact hLowerMinus
  · exact hLowerPlus

end GKEK.Internal.Examples.Quadratic

end
