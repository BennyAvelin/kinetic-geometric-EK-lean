/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib

/-!
# Smooth axis parameters for access arcs
-/

@[expose] public section

open Set Topology
open scoped ContDiff

namespace GKEK.Internal.Diffusive

private theorem accessTubeAxisParameters_deriv_ne_zero
    {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : (ℝ × H) ≃L[ℝ] F) (z : F) (c : ℝ) (hc : 0 < c)
    (f : ℝ → F) (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ t ∈ Icc (0 : ℝ) c, fderiv ℝ f t ≠ 0)
    (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p)
    (hAxis : ∀ t ∈ Icc (0 : ℝ) c, f t = z + L (p t, (0 : H))) :
    ∀ t ∈ Icc (0 : ℝ) c, deriv p t ≠ 0 := by
  intro t ht hzero
  let D : ℝ →L[ℝ] ℝ := ContinuousLinearMap.toSpanSingleton ℝ (deriv p t)
  have hpAt : HasDerivAt p (deriv p t) t :=
    ((hp.differentiable (by simp) t).hasDerivAt)
  have hpPair : HasFDerivAt (fun x : ℝ => (p x, (0 : H))) (D.prod 0) t := by
    exact hpAt.hasFDerivAt.prodMk (hasFDerivAt_const (0 : H) t)
  have hCurve : HasFDerivAt (fun x : ℝ => z + L (p x, (0 : H)))
      ((L : (ℝ × H) →L[ℝ] F).comp (D.prod 0)) t := by
    have hComp : HasFDerivAt (fun x : ℝ => L (p x, (0 : H)))
        ((L : (ℝ × H) →L[ℝ] F).comp (D.prod 0)) t :=
      ((L : (ℝ × H) →L[ℝ] F).hasFDerivAt).comp t hpPair
    exact hComp.const_add z
  have hfAt : HasFDerivAt f (fderiv ℝ f t) t :=
    ((hf.differentiable (by simp) t).hasFDerivAt)
  have hUnique : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) c) t :=
    (uniqueDiffOn_Icc hc).uniqueDiffWithinAt ht
  have hEqWithin : fderivWithin ℝ f (Icc (0 : ℝ) c) t =
      fderivWithin ℝ (fun x : ℝ => z + L (p x, (0 : H))) (Icc (0 : ℝ) c) t :=
    fderivWithin_congr' (fun x hx => hAxis x hx) ht
  have hDerivEq : fderiv ℝ f t =
      (L : (ℝ × H) →L[ℝ] F).comp (D.prod 0) := by
    calc
      fderiv ℝ f t = fderivWithin ℝ f (Icc (0 : ℝ) c) t :=
        (hfAt.hasFDerivWithinAt.fderivWithin hUnique).symm
      _ = fderivWithin ℝ (fun x : ℝ => z + L (p x, (0 : H)))
          (Icc (0 : ℝ) c) t := hEqWithin
      _ = fderiv ℝ (fun x : ℝ => z + L (p x, (0 : H))) t :=
        (hCurve.hasFDerivWithinAt.fderivWithin hUnique).trans hCurve.fderiv.symm
      _ = (L : (ℝ × H) →L[ℝ] F).comp (D.prod 0) := hCurve.fderiv
  apply hreg t ht
  rw [hDerivEq]
  have hD : D = 0 := by simp [D, hzero]
  rw [hD]
  have hprod : (0 : ℝ →L[ℝ] ℝ).prod (0 : ℝ →L[ℝ] H) = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    change ((0 : ℝ →L[ℝ] ℝ) x, (0 : ℝ →L[ℝ] H) x) = 0
    simp
  rw [hprod]
  simp

private theorem accessTubeAxisParameters_left
    {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : (ℝ × H) ≃L[ℝ] F) (z : F) (l u c : ℝ)
    (hlu : l < u) (hc : 0 < c) (α : ℝ → F) (hα : ContDiff ℝ ∞ α)
    (hαreg : ∀ t ∈ Icc (0 : ℝ) c, fderiv ℝ α t ≠ 0)
    (hα0 : α 0 = z + L (l, 0))
    (hαaxis : ∀ t ∈ Icc (0 : ℝ) c, ∃ s ∉ Ioo l u, α t = z + L (s, 0)) :
    ∃ p : ℝ → ℝ, ContDiff ℝ ∞ p ∧ p 0 = l ∧
      (∀ t ∈ Icc (0 : ℝ) c, α t = z + L (p t, 0)) ∧
      (∀ t ∈ Icc (0 : ℝ) c, deriv p t < 0) := by
  let p : ℝ → ℝ := fun t => (L.symm (α t - z)).1
  have hp : ContDiff ℝ ∞ p := by
    dsimp [p]
    fun_prop
  have hp0 : p 0 = l := by
    simp [p, hα0]
  have hpAxis : ∀ t ∈ Icc (0 : ℝ) c, α t = z + L (p t, (0 : H)) := by
    intro t ht
    obtain ⟨s, hs, hEq⟩ := hαaxis t ht
    have hpt : p t = s := by
      simp [p, hEq]
    simpa [hpt] using hEq
  have hpOutside : ∀ t ∈ Icc (0 : ℝ) c, p t ∉ Ioo l u := by
    intro t ht
    obtain ⟨s, hs, hEq⟩ := hαaxis t ht
    have hpt : p t = s := by
      simp [p, hEq]
    simpa [hpt] using hs
  have hpLe : ∀ t ∈ Icc (0 : ℝ) c, p t ≤ l := by
    intro t ht
    by_contra hnot
    have hlt : l < p t := lt_of_not_ge hnot
    have hge : u ≤ p t := by
      by_contra hnot'
      exact hpOutside t ht ⟨hlt, lt_of_not_ge hnot'⟩
    by_cases ht0 : t = 0
    · subst t
      rw [hp0] at hlt
      exact (lt_irrefl l hlt)
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      let m : ℝ := (l + u) / 2
      have hmL : l < m := by dsimp [m]; linarith
      have hmU : m < u := by dsimp [m]; linarith
      have hIVT : Icc (p 0) (p t) ⊆ p '' Icc (0 : ℝ) t :=
        intermediate_value_Icc htpos.le hp.continuous.continuousOn
      have hmMem : m ∈ Icc (p 0) (p t) := by
        rw [hp0]
        exact ⟨hmL.le, hmU.le.trans hge⟩
      obtain ⟨x, hx, hpx⟩ := hIVT hmMem
      have hxInterval : x ∈ Icc (0 : ℝ) c :=
        ⟨hx.1, le_trans hx.2 ht.2⟩
      have hpxgap : p x ∈ Ioo l u := by
        rw [hpx]
        exact ⟨hmL, hmU⟩
      exact hpOutside x hxInterval hpxgap
  have hpNonzero := accessTubeAxisParameters_deriv_ne_zero
    L z c hc α hα hαreg p hp hpAxis
  have hpMax : IsMaxOn p (Icc (0 : ℝ) c) 0 :=
    (isMaxOn_iff).2 (fun t ht => by rw [hp0]; exact hpLe t ht)
  have hdir : (1 : ℝ) ∈ posTangentConeAt (Icc (0 : ℝ) c) 0 := by
    rw [one_mem_posTangentConeAt_iff_frequently]
    have hevent : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Icc (0 : ℝ) c := by
      filter_upwards [Ioo_mem_nhdsGT hc] with t ht
      exact ⟨ht.1.le, ht.2.le⟩
    exact hevent.frequently
  have hderivWithin : derivWithin p (Icc (0 : ℝ) c) 0 ≤ 0 := by
    have h := hpMax.isLocalMaxOn.fderivWithin_nonpos hdir
    simpa only [fderivWithin_derivWithin] using h
  have hderivWithinEq : derivWithin p (Icc (0 : ℝ) c) 0 = deriv p 0 :=
    (hp.differentiable (by simp) 0).hasDerivAt.hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_Icc hc).uniqueDiffWithinAt (left_mem_Icc.mpr hc.le))
  have hderiv0 : deriv p 0 < 0 := by
    have hle : deriv p 0 ≤ 0 := by rw [← hderivWithinEq]; exact hderivWithin
    exact lt_of_le_of_ne hle (hpNonzero 0 (left_mem_Icc.mpr hc.le))
  have hderivCont : Continuous (deriv p) := hp.continuous_deriv (by simp)
  have hpDeriv : ∀ t ∈ Icc (0 : ℝ) c, deriv p t < 0 := by
    intro t ht
    by_contra hnot
    have hnonneg : 0 ≤ deriv p t := le_of_not_gt hnot
    have hIVT : Icc (deriv p 0) (deriv p t) ⊆ (deriv p) '' Icc (0 : ℝ) t :=
      intermediate_value_Icc ht.1 hderivCont.continuousOn
    have hzeroMem : (0 : ℝ) ∈ Icc (deriv p 0) (deriv p t) :=
      ⟨hderiv0.le, hnonneg⟩
    obtain ⟨x, hx, hdx⟩ := hIVT hzeroMem
    exact hpNonzero x ⟨hx.1, le_trans hx.2 ht.2⟩ hdx
  exact ⟨p, hp, hp0, hpAxis, hpDeriv⟩

private theorem accessTubeAxisParameters_right
    {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : (ℝ × H) ≃L[ℝ] F) (z : F) (l u c : ℝ)
    (hlu : l < u) (hc : 0 < c) (β : ℝ → F) (hβ : ContDiff ℝ ∞ β)
    (hβreg : ∀ t ∈ Icc (0 : ℝ) c, fderiv ℝ β t ≠ 0)
    (hβ0 : β 0 = z + L (u, 0))
    (hβaxis : ∀ t ∈ Icc (0 : ℝ) c, ∃ s ∉ Ioo l u, β t = z + L (s, 0)) :
    ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧ q 0 = u ∧
      (∀ t ∈ Icc (0 : ℝ) c, β t = z + L (q t, 0)) ∧
      (∀ t ∈ Icc (0 : ℝ) c, 0 < deriv q t) := by
  let q : ℝ → ℝ := fun t => (L.symm (β t - z)).1
  have hq : ContDiff ℝ ∞ q := by
    dsimp [q]
    fun_prop
  have hq0 : q 0 = u := by
    simp [q, hβ0]
  have hqAxis : ∀ t ∈ Icc (0 : ℝ) c, β t = z + L (q t, (0 : H)) := by
    intro t ht
    obtain ⟨s, hs, hEq⟩ := hβaxis t ht
    have hqt : q t = s := by
      simp [q, hEq]
    simpa [hqt] using hEq
  have hqOutside : ∀ t ∈ Icc (0 : ℝ) c, q t ∉ Ioo l u := by
    intro t ht
    obtain ⟨s, hs, hEq⟩ := hβaxis t ht
    have hqt : q t = s := by
      simp [q, hEq]
    simpa [hqt] using hs
  have huLe : ∀ t ∈ Icc (0 : ℝ) c, u ≤ q t := by
    intro t ht
    by_contra hnot
    have hlt : q t < u := lt_of_not_ge hnot
    have hle : q t ≤ l := by
      by_contra hnot'
      exact hqOutside t ht ⟨lt_of_not_ge hnot', hlt⟩
    by_cases ht0 : t = 0
    · subst t
      rw [hq0] at hlt
      exact (lt_irrefl u hlt)
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      let m : ℝ := (l + u) / 2
      have hmL : l < m := by dsimp [m]; linarith
      have hmU : m < u := by dsimp [m]; linarith
      have hIVT : Icc (q t) (q 0) ⊆ q '' Icc (0 : ℝ) t :=
        intermediate_value_Icc' htpos.le hq.continuous.continuousOn
      have hmMem : m ∈ Icc (q t) (q 0) := by
        rw [hq0]
        exact ⟨hle.trans hmL.le, hmU.le⟩
      obtain ⟨x, hx, hqx⟩ := hIVT hmMem
      have hxInterval : x ∈ Icc (0 : ℝ) c :=
        ⟨hx.1, le_trans hx.2 ht.2⟩
      have hqxgap : q x ∈ Ioo l u := by
        rw [hqx]
        exact ⟨hmL, hmU⟩
      exact hqOutside x hxInterval hqxgap
  have hqNonzero := accessTubeAxisParameters_deriv_ne_zero
    L z c hc β hβ hβreg q hq hqAxis
  have hqMin : IsMinOn q (Icc (0 : ℝ) c) 0 :=
    (isMinOn_iff).2 (fun t ht => by rw [hq0]; exact huLe t ht)
  have hdir : (1 : ℝ) ∈ posTangentConeAt (Icc (0 : ℝ) c) 0 := by
    rw [one_mem_posTangentConeAt_iff_frequently]
    have hevent : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Icc (0 : ℝ) c := by
      filter_upwards [Ioo_mem_nhdsGT hc] with t ht
      exact ⟨ht.1.le, ht.2.le⟩
    exact hevent.frequently
  have hderivWithin : 0 ≤ derivWithin q (Icc (0 : ℝ) c) 0 := by
    have h := hqMin.isLocalMinOn.fderivWithin_nonneg hdir
    simpa only [fderivWithin_derivWithin] using h
  have hderivWithinEq : derivWithin q (Icc (0 : ℝ) c) 0 = deriv q 0 :=
    (hq.differentiable (by simp) 0).hasDerivAt.hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_Icc hc).uniqueDiffWithinAt (left_mem_Icc.mpr hc.le))
  have hderiv0 : 0 < deriv q 0 := by
    have hle : 0 ≤ deriv q 0 := by rw [← hderivWithinEq]; exact hderivWithin
    exact lt_of_le_of_ne hle (Ne.symm (hqNonzero 0 (left_mem_Icc.mpr hc.le)))
  have hderivCont : Continuous (deriv q) := hq.continuous_deriv (by simp)
  have hqDeriv : ∀ t ∈ Icc (0 : ℝ) c, 0 < deriv q t := by
    intro t ht
    by_contra hnot
    have hnonpos : deriv q t ≤ 0 := le_of_not_gt hnot
    have hIVT : Icc (deriv q t) (deriv q 0) ⊆ (deriv q) '' Icc (0 : ℝ) t :=
      intermediate_value_Icc' ht.1 hderivCont.continuousOn
    have hzeroMem : (0 : ℝ) ∈ Icc (deriv q t) (deriv q 0) :=
      ⟨hnonpos, hderiv0.le⟩
    obtain ⟨x, hx, hdx⟩ := hIVT hzeroMem
    exact hqNonzero x ⟨hx.1, le_trans hx.2 ht.2⟩ hdx
  exact ⟨q, hq, hq0, hqAxis, hqDeriv⟩

/-- The access tube step in the proof of Lemma (cg:lem:component-access). Extract the longitudinal
coordinates of the two arcs in the affine chart; the gap exclusion forces the left coordinate to
decrease and the right coordinate to increase. -/
theorem accessTubeAxisParameters
    {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : (ℝ × H) ≃L[ℝ] F) (z : F) (l u c d : ℝ)
    (hlu : l < u) (hc : 0 < c) (hd : 0 < d)
    (α β : ℝ → F) (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β)
    (hαreg : ∀ t ∈ Icc (0 : ℝ) c, fderiv ℝ α t ≠ 0)
    (hβreg : ∀ t ∈ Icc (0 : ℝ) d, fderiv ℝ β t ≠ 0)
    (hα0 : α 0 = z + L (l, 0)) (hβ0 : β 0 = z + L (u, 0))
    (hαaxis : ∀ t ∈ Icc (0 : ℝ) c, ∃ s ∉ Ioo l u, α t = z + L (s, 0))
    (hβaxis : ∀ t ∈ Icc (0 : ℝ) d, ∃ s ∉ Ioo l u, β t = z + L (s, 0)) :
    ∃ p q : ℝ → ℝ, ContDiff ℝ ∞ p ∧ ContDiff ℝ ∞ q ∧ p 0 = l ∧ q 0 = u ∧
      (∀ t ∈ Icc (0 : ℝ) c, α t = z + L (p t, 0)) ∧
      (∀ t ∈ Icc (0 : ℝ) d, β t = z + L (q t, 0)) ∧
      (∀ t ∈ Icc (0 : ℝ) c, deriv p t < 0) ∧
      (∀ t ∈ Icc (0 : ℝ) d, 0 < deriv q t) := by
  obtain ⟨p, hp, hp0, hpAxis, hpDeriv⟩ :=
    accessTubeAxisParameters_left L z l u c hlu hc α hα hαreg hα0 hαaxis
  obtain ⟨q, hq, hq0, hqAxis, hqDeriv⟩ :=
    accessTubeAxisParameters_right L z l u d hlu hd β hβ hβreg hβ0 hβaxis
  exact ⟨p, q, hp, hq, hp0, hq0, hpAxis, hqAxis, hpDeriv, hqDeriv⟩

end GKEK.Internal.Diffusive
