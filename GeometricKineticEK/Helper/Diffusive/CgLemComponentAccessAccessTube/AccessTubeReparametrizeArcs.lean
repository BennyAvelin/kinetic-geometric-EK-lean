/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessAccessTube.AccessTubeExtendIncreasingParameter

/-! # Reparameterized access arcs -/

@[expose] public section

open Set
open scoped ContDiff

namespace GKEK.Internal.Diffusive

/-- The access tube step in the proof of Lemma (cg:lem:component-access): reparameterize the outer
arcs while preserving their straight collars. -/
theorem accessTubeReparametrizeArcs (l u τminus τplus : ℝ)
    (hτminus : τminus ∈ Ioo (0 : ℝ) 1) (hτplus : τplus ∈ Ioo (0 : ℝ) 1)
    (p q : ℝ → ℝ) (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hp0 : p 0 = l) (hq0 : q 0 = u)
    (hp' : ∀ t ∈ Icc (0 : ℝ) τminus, deriv p t < 0)
    (hq' : ∀ t ∈ Icc (0 : ℝ) τplus, 0 < deriv q t) :
    ∃ a c d b : ℝ, ∃ pm pp : ℝ → ℝ,
      a < c ∧ c < l ∧ u < d ∧ d < b ∧
      ContDiff ℝ ∞ pm ∧ ContDiff ℝ ∞ pp ∧ StrictAnti pm ∧ StrictMono pp ∧
      (∀ x, deriv pm x ≠ 0) ∧ (∀ x, deriv pp x ≠ 0) ∧
      pm a = 1 ∧ pm c = τminus ∧ pm l = 0 ∧
      pp u = 0 ∧ pp d = τplus ∧ pp b = 1 ∧
      (∀ s ∈ Icc c l, pm s ∈ Icc 0 τminus ∧ p (pm s) = s) ∧
      (∀ s ∈ Icc u d, pp s ∈ Icc 0 τplus ∧ q (pp s) = s) := by
  have hτminus0 : 0 < τminus := hτminus.1
  have hτminus1 : τminus < 1 := hτminus.2
  have hτplus0 : 0 < τplus := hτplus.1
  have hτplus1 : τplus < 1 := hτplus.2
  have hpNeg : ContDiff ℝ ∞ (fun t : ℝ => -p t) := by
    simpa using hp.neg
  have hpNeg' : ∀ t ∈ Icc (0 : ℝ) τminus, 0 < deriv (fun t : ℝ => -p t) t := by
    intro t ht
    simpa using (neg_pos.mpr (hp' t ht))
  obtain ⟨Fminus, Iminus, hFminus, hIminus, hFminusMono, hIminusMono,
      hIminusDeriv, hIminusLeft, hIminusRight, hFminusEq⟩ :=
    accessTubeExtendIncreasingParameter τminus hτminus0 (fun t => -p t) hpNeg hpNeg'
  obtain ⟨Fplus, Iplus, hFplus, hIplus, hFplusMono, hIplusMono,
      hIplusDeriv, hIplusLeft, hIplusRight, hFplusEq⟩ :=
    accessTubeExtendIncreasingParameter τplus hτplus0 q hq hq'
  have hFminus0 : Fminus 0 = -l := by
    have h := hFminusEq (x := 0) ⟨le_rfl, hτminus0.le⟩
    simpa [hp0] using h
  have hFplus0 : Fplus 0 = u := by
    have h := hFplusEq (x := 0) ⟨le_rfl, hτplus0.le⟩
    simpa [hq0] using h
  let pm : ℝ → ℝ := fun s => Iminus (-s)
  let pp : ℝ → ℝ := Iplus
  let a : ℝ := -Fminus 1
  let c : ℝ := -Fminus τminus
  let d : ℝ := Fplus τplus
  let b : ℝ := Fplus 1
  have hac : a < c := by
    dsimp [a, c]
    exact neg_lt_neg (hFminusMono hτminus1)
  have hcl : c < l := by
    calc
      c = -Fminus τminus := rfl
      _ < -Fminus 0 := neg_lt_neg (hFminusMono hτminus0)
      _ = l := by rw [hFminus0]; ring
  have hud : u < d := by
    calc
      u = Fplus 0 := hFplus0.symm
      _ < Fplus τplus := hFplusMono hτplus0
      _ = d := rfl
  have hdb : d < b := by
    dsimp [d, b]
    exact hFplusMono hτplus1
  have hpmSmooth : ContDiff ℝ ∞ pm := by
    simpa [pm, Function.comp_def] using hIminus.comp contDiff_neg
  have hppSmooth : ContDiff ℝ ∞ pp := by
    simpa [pp] using hIplus
  have hpmAnti : StrictAnti pm := by
    intro x y hxy
    dsimp [pm]
    exact hIminusMono (neg_lt_neg hxy)
  have hppMono : StrictMono pp := by
    simpa [pp] using hIplusMono
  have hpmA : pm a = 1 := by
    simpa [pm, a] using hIminusLeft 1
  have hpmC : pm c = τminus := by
    simpa [pm, c] using hIminusLeft τminus
  have hpmL : pm l = 0 := by
    change Iminus (-l) = 0
    rw [← hFminus0]
    exact hIminusLeft 0
  have hppU : pp u = 0 := by
    change Iplus u = 0
    rw [← hFplus0]
    exact hIplusLeft 0
  have hppD : pp d = τplus := by
    simpa [pp, d] using hIplusLeft τplus
  have hppB : pp b = 1 := by
    simpa [pp, b] using hIplusLeft 1
  have hpmDeriv (x : ℝ) : HasDerivAt pm (deriv Iminus (-x) * -1) x := by
    dsimp [pm]
    exact (hIminus.differentiable (by simp) (-x)).hasDerivAt.comp x (hasDerivAt_neg x)
  have hppDeriv (x : ℝ) : HasDerivAt pp (deriv Iplus x) x := by
    dsimp [pp]
    exact (hIplus.differentiable (by simp) x).hasDerivAt
  have hpmDerivNe : ∀ x, deriv pm x ≠ 0 := by
    intro x
    rw [(hpmDeriv x).deriv]
    exact mul_ne_zero (ne_of_gt (hIminusDeriv (-x))) (by norm_num)
  have hppDerivNe : ∀ x, deriv pp x ≠ 0 := by
    intro x
    rw [(hppDeriv x).deriv]
    exact ne_of_gt (hIplusDeriv x)
  have hpmRange : ∀ s ∈ Icc c l, pm s ∈ Icc 0 τminus := by
    intro s hs
    have hanti := hpmAnti.antitone
    constructor
    · simpa [hpmL] using hanti hs.2
    · simpa [hpmC] using hanti hs.1
  have hppRange : ∀ s ∈ Icc u d, pp s ∈ Icc 0 τplus := by
    intro s hs
    constructor
    · simpa [hppU] using hppMono.monotone hs.1
    · simpa [hppD] using hppMono.monotone hs.2
  have hpInverse : ∀ s ∈ Icc c l, p (pm s) = s := by
    intro s hs
    have harg := hpmRange s hs
    have hF : Fminus (pm s) = -s := by
      simpa [pm] using hIminusRight (-s)
    have hEq : Fminus (pm s) = -p (pm s) := by
      simpa using hFminusEq (x := pm s) harg
    linarith
  have hqInverse : ∀ s ∈ Icc u d, q (pp s) = s := by
    intro s hs
    have harg := hppRange s hs
    have hF : Fplus (pp s) = s := by
      simpa [pp] using hIplusRight s
    have hEq : Fplus (pp s) = q (pp s) := by
      simpa using hFplusEq (x := pp s) harg
    linarith
  refine ⟨a, c, d, b, pm, pp, hac, hcl, hud, hdb, hpmSmooth, hppSmooth,
    hpmAnti, hppMono, hpmDerivNe, hppDerivNe, hpmA, hpmC, hpmL, hppU,
    hppD, hppB, ?_, ?_⟩
  · intro s hs
    exact ⟨hpmRange s hs, hpInverse s hs⟩
  · intro s hs
    exact ⟨hppRange s hs, hqInverse s hs⟩

end GKEK.Internal.Diffusive
