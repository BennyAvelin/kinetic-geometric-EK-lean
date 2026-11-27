/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Splicing access arcs along an affine centerline -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

namespace GKEK.Internal.Diffusive

/-- The access tube step in the proof of Lemma (cg:lem:component-access): splice the reparameterized
arcs to the affine centerline inside their straight overlaps. -/
theorem accessTubeSpliceCenterline {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : (ℝ × H) ≃L[ℝ] F) (z : F) (a c l u d b : ℝ)
    (hac : a < c) (hcl : c < l) (hlu : l < u) (hud : u < d) (hdb : d < b)
    (α β : ℝ → F) (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β)
    (hαreg : ∀ t ∈ Icc (0 : ℝ) 1, fderiv ℝ α t ≠ 0)
    (hβreg : ∀ t ∈ Icc (0 : ℝ) 1, fderiv ℝ β t ≠ 0)
    (hαinj : InjOn α (Icc 0 1)) (hβinj : InjOn β (Icc 0 1))
    (hdisj : Disjoint (range α) (range β))
    (pm pp : ℝ → ℝ) (hm : ContDiff ℝ ∞ pm) (hp : ContDiff ℝ ∞ pp)
    (hmanti : StrictAnti pm) (hpmono : StrictMono pp)
    (hmreg : ∀ t, deriv pm t ≠ 0) (hpreg : ∀ t, deriv pp t ≠ 0)
    (hma : pm a = 1) (hml : pm l = 0) (hpu : pp u = 0) (hpb : pp b = 1)
    (hmStem : EqOn (α ∘ pm) (fun s => z + L (s, 0)) (Icc c l))
    (hpStem : EqOn (β ∘ pp) (fun s => z + L (s, 0)) (Icc u d))
    (hmAvoid : ∀ t ∈ Ioc (0 : ℝ) 1,
      α t ∉ (fun s => z + L (s, 0)) '' Icc l u)
    (hpAvoid : ∀ t ∈ Ioc (0 : ℝ) 1,
      β t ∉ (fun s => z + L (s, 0)) '' Icc l u) :
    ∃ C : ℝ → F, ContDiff ℝ ∞ C ∧ InjOn C (Icc a b) ∧
      (∀ s ∈ Icc a b, deriv C s ≠ 0) ∧
      EqOn C (α ∘ pm) (Icc a l) ∧ EqOn C (β ∘ pp) (Icc u b) ∧
      EqOn C (fun s => z + L (s, 0)) (Icc c d) := by
  let m : ℝ := (c + l) / 2
  let n : ℝ := (u + d) / 2
  let axis : ℝ → F := fun s => z + L (s, 0)
  let left : ℝ → F := α ∘ pm
  let right : ℝ → F := β ∘ pp
  let C : ℝ → F := fun s => if s < m then left s else if s < n then axis s else right s
  have hcm : c < m := by dsimp [m]; linarith
  have hmlm : m < l := by dsimp [m]; linarith
  have hmn : m < n := by dsimp [m, n]; linarith
  have hnu : u < n := by dsimp [n]; linarith
  have hnd : n < d := by dsimp [n]; linarith
  have hln : l < n := lt_trans hlu hnu
  have hmu : m < u := lt_trans hmlm hlu
  have hcd : c < d := lt_trans (lt_trans hcm hmn) hnd
  have hpmRange {s : ℝ} (hs : s ∈ Icc a l) : pm s ∈ Icc (0 : ℝ) 1 := by
    constructor
    · by_cases hsl : s = l
      · simp [hsl, hml]
      · have hlt : s < l := lt_of_le_of_ne hs.2 hsl
        have := hmanti hlt
        rw [hml] at this
        linarith
    · by_cases hsa : s = a
      · simp [hsa, hma]
      · have hlt : a < s := lt_of_le_of_ne hs.1 (Ne.symm hsa)
        have := hmanti hlt
        rw [hma] at this
        linarith
  have hppRange {s : ℝ} (hs : s ∈ Icc u b) : pp s ∈ Icc (0 : ℝ) 1 := by
    constructor
    · by_cases hsu : s = u
      · simp [hsu, hpu]
      · have hlt : u < s := lt_of_le_of_ne hs.1 (Ne.symm hsu)
        have := hpmono hlt
        rw [hpu] at this
        linarith
    · by_cases hsb : s = b
      · simp [hsb, hpb]
      · have hlt : s < b := lt_of_le_of_ne hs.2 hsb
        have := hpmono hlt
        rw [hpb] at this
        linarith
  have haxisFormula : axis = fun s => z + s • L (1, (0 : H)) := by
    funext s
    dsimp [axis]
    have hp : (s, (0 : H)) = s • (1, (0 : H)) := by ext <;> simp
    rw [hp, map_smul]
  have haxisSmooth : ContDiff ℝ ∞ axis := by
    rw [haxisFormula]
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  have hleftSmooth : ContDiff ℝ ∞ left := hα.comp hm
  have hrightSmooth : ContDiff ℝ ∞ right := hβ.comp hp
  have hleftEq : EqOn C left (Icc a l) := by
    intro s hs
    by_cases hsm : s < m
    · simp [C, hsm, left]
    · have hsm' : m ≤ s := le_of_not_gt hsm
      have hsn : s < n := lt_of_le_of_lt hs.2 hln
      have hsStem : s ∈ Icc c l := ⟨le_of_lt (lt_of_lt_of_le hcm hsm'), hs.2⟩
      change C s = left s
      simp only [C, hsm, hsn, axis, left]
      exact (hmStem hsStem).symm
  have hrightEq : EqOn C right (Icc u b) := by
    intro s hs
    by_cases hsn : s < n
    · have hsm : ¬ s < m := not_lt_of_ge (le_trans (le_of_lt hmu) hs.1)
      have hsStem : s ∈ Icc u d := ⟨hs.1, le_of_lt (lt_trans hsn hnd)⟩
      change C s = right s
      simp only [C, hsm, hsn, axis, right]
      exact (hpStem hsStem).symm
    · have hsm : ¬ s < m := not_lt_of_ge (le_trans (le_of_lt hmu) hs.1)
      simp [C, hsm, hsn, right]
  have hAxisEq : EqOn C axis (Icc c d) := by
    intro s hs
    by_cases hsm : s < m
    · have hsStem : s ∈ Icc c l := ⟨hs.1, le_of_lt (lt_trans hsm hmlm)⟩
      change C s = axis s
      simp only [C, hsm, left, axis]
      exact hmStem hsStem
    · by_cases hsn : s < n
      · simp [C, hsm, hsn]
      · have hns : n ≤ s := le_of_not_gt hsn
        have hsStem : s ∈ Icc u d :=
          ⟨le_of_lt (lt_of_lt_of_le hnu hns), hs.2⟩
        change C s = axis s
        simp only [C, hsm, hsn, right, axis]
        exact hpStem hsStem
  have hCeqLeftNear {s : ℝ} (hs : s < m) : C =ᶠ[𝓝 s] left := by
    filter_upwards [Iio_mem_nhds hs] with t ht
    have htm : t < m := ht
    simp [C, htm]
  have hCeqRightNear {s : ℝ} (hs : n < s) : C =ᶠ[𝓝 s] right := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    have htm : ¬ t < m := not_lt_of_ge (le_of_lt (lt_trans hmn ht))
    have htn : ¬ t < n := not_lt_of_ge (le_of_lt ht)
    simp [C, htm, htn]
  have hCeqAxisAtM : C =ᶠ[𝓝 m] axis := by
    have hnb : Ioo c l ∈ 𝓝 m := isOpen_Ioo.mem_nhds ⟨hcm, hmlm⟩
    filter_upwards [hnb] with s hs
    by_cases hsm : s < m
    · have hsn : s < n := lt_trans hs.2 hln
      simp only [C, hsm, left, axis]
      exact hmStem ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    · simp [C, hsm, lt_trans hs.2 hln]
  have hCeqAxisAtN : C =ᶠ[𝓝 n] axis := by
    have hnb : Ioo u d ∈ 𝓝 n := isOpen_Ioo.mem_nhds ⟨hnu, hnd⟩
    filter_upwards [hnb] with s hs
    by_cases hsn : s < n
    · have hsm : ¬ s < m := not_lt_of_ge (le_trans (le_of_lt hmu) (le_of_lt hs.1))
      simp [C, hsm, hsn]
    · have hsm : ¬ s < m := not_lt_of_ge (le_trans (le_of_lt hmu) (le_of_lt hs.1))
      simp only [C, hsm, hsn, right, axis]
      exact hpStem ⟨le_of_lt hs.1, le_of_lt hs.2⟩
  have hCsmooth : ContDiff ℝ ∞ C := by
    apply contDiff_iff_contDiffAt.mpr
    intro s
    by_cases hsm : s < m
    · exact hleftSmooth.contDiffAt.congr_of_eventuallyEq (hCeqLeftNear hsm)
    · by_cases hsmEq : s = m
      · subst s
        exact haxisSmooth.contDiffAt.congr_of_eventuallyEq hCeqAxisAtM
      · have hms : m < s := lt_of_le_of_ne (le_of_not_gt hsm) (Ne.symm hsmEq)
        by_cases hsn : s < n
        · have hloc : C =ᶠ[𝓝 s] axis := by
            have hnb : Ioo m n ∈ 𝓝 s := isOpen_Ioo.mem_nhds ⟨hms, hsn⟩
            filter_upwards [hnb] with t ht
            simp [C, not_lt_of_ge (le_of_lt ht.1), ht.2]
          exact haxisSmooth.contDiffAt.congr_of_eventuallyEq hloc
        · by_cases hsnEq : s = n
          · subst s
            exact haxisSmooth.contDiffAt.congr_of_eventuallyEq hCeqAxisAtN
          · have hns : n < s := lt_of_le_of_ne (le_of_not_gt hsn) (Ne.symm hsnEq)
            exact hrightSmooth.contDiffAt.congr_of_eventuallyEq (hCeqRightNear hns)
  have hleftDeriv (s : ℝ) : deriv left s = deriv pm s • deriv α (pm s) := by
    have hαd : DifferentiableAt ℝ α (pm s) :=
      (hα.differentiable (by simp)).differentiableAt
    have hpd : DifferentiableAt ℝ pm s := (hm.differentiable (by simp)).differentiableAt
    have hcomp := HasDerivAt.scomp s hαd.hasDerivAt hpd.hasDerivAt
    simpa [left] using hcomp.deriv
  have hrightDeriv (s : ℝ) : deriv right s = deriv pp s • deriv β (pp s) := by
    have hβd : DifferentiableAt ℝ β (pp s) :=
      (hβ.differentiable (by simp)).differentiableAt
    have hpd : DifferentiableAt ℝ pp s := (hp.differentiable (by simp)).differentiableAt
    have hcomp := HasDerivAt.scomp s hβd.hasDerivAt hpd.hasDerivAt
    simpa [right] using hcomp.deriv
  have haxisDeriv (s : ℝ) : deriv axis s = L (1, (0 : H)) := by
    rw [haxisFormula]
    have hsmul : HasDerivAt (fun t : ℝ => t • L (1, (0 : H)))
        (L (1, (0 : H))) s := by
      simpa using (hasDerivAt_id s).smul_const (L (1, (0 : H)))
    exact (hsmul.const_add z).deriv
  have haxisDerivNe : L (1, (0 : H)) ≠ 0 := by
    intro hzero
    have hpair : ((1 : ℝ), (0 : H)) = ((0 : ℝ), (0 : H)) :=
      L.injective (hzero.trans (map_zero L).symm)
    have : (1 : ℝ) = 0 := congrArg Prod.fst hpair
    norm_num at this
  have hαderivNe {s : ℝ} (hs : s ∈ Icc a l) : deriv α (pm s) ≠ 0 := by
    intro hz
    apply hαreg (pm s) (hpmRange hs)
    apply ContinuousLinearMap.ext
    intro r
    simp [hz]
  have hβderivNe {s : ℝ} (hs : s ∈ Icc u b) : deriv β (pp s) ≠ 0 := by
    intro hz
    apply hβreg (pp s) (hppRange hs)
    apply ContinuousLinearMap.ext
    intro r
    simp [hz]
  have hleftInj : InjOn C (Icc a c) := by
    intro s hs t ht hEq
    have hs' : s ∈ Icc a l := ⟨hs.1, le_trans hs.2 hcl.le⟩
    have ht' : t ∈ Icc a l := ⟨ht.1, le_trans ht.2 hcl.le⟩
    have hEq' : α (pm s) = α (pm t) := by
      calc
        α (pm s) = C s := (hleftEq hs').symm
        _ = C t := hEq
        _ = α (pm t) := hleftEq ht'
    have hps : pm s ∈ Icc (0 : ℝ) 1 := hpmRange ⟨hs.1, le_trans hs.2 hcl.le⟩
    have hpt : pm t ∈ Icc (0 : ℝ) 1 := hpmRange ⟨ht.1, le_trans ht.2 hcl.le⟩
    have hpmEq := hαinj hps hpt hEq'
    exact hmanti.injective hpmEq
  have haxisInj : InjOn C (Icc c d) := by
    intro s hs t ht hEq
    have haxisEq : axis s = axis t := (hAxisEq hs).symm.trans (hEq.trans (hAxisEq ht))
    have hEq' : L (s, (0 : H)) = L (t, 0) := by
      have := congrArg (fun x : F => x - z) haxisEq
      simpa [axis] using this
    have hpair := L.injective hEq'
    exact congrArg Prod.fst hpair
  have hrightInj : InjOn C (Icc d b) := by
    intro s hs t ht hEq
    have hs' : s ∈ Icc u b := ⟨le_trans hud.le hs.1, hs.2⟩
    have ht' : t ∈ Icc u b := ⟨le_trans hud.le ht.1, ht.2⟩
    have hEq' : β (pp s) = β (pp t) := by
      calc
        β (pp s) = C s := (hrightEq hs').symm
        _ = C t := hEq
        _ = β (pp t) := hrightEq ht'
    have hps : pp s ∈ Icc (0 : ℝ) 1 := hppRange ⟨le_trans hud.le hs.1, hs.2⟩
    have hpt : pp t ∈ Icc (0 : ℝ) 1 := hppRange ⟨le_trans hud.le ht.1, ht.2⟩
    have hppEq := hβinj hps hpt hEq'
    exact hpmono.injective hppEq
  have hleftAxisEq {s t : ℝ} (hs : s ∈ Icc a c) (ht : t ∈ Icc c d)
      (hEq : C s = C t) : s = t := by
    have hs' : s ∈ Icc a l := ⟨hs.1, le_trans hs.2 hcl.le⟩
    have hEq' : α (pm s) = axis t :=
      (hleftEq hs').symm.trans (hEq.trans (hAxisEq ht))
    by_cases htl : t ≤ l
    · have htStem : α (pm t) = axis t := hmStem ⟨ht.1, htl⟩
      have hαEq : α (pm s) = α (pm t) := hEq'.trans htStem.symm
      have hps : pm s ∈ Icc (0 : ℝ) 1 := hpmRange ⟨hs.1, le_trans hs.2 hcl.le⟩
      have hpt : pm t ∈ Icc (0 : ℝ) 1 := hpmRange ⟨le_trans hac.le ht.1, htl⟩
      exact hmanti.injective (hαinj hps hpt hαEq)
    · by_cases htu : t ≤ u
      · have hstl : s < l := lt_of_le_of_lt hs.2 hcl
        have hpos : 0 < pm s := by
          have := hmanti hstl
          rw [hml] at this
          exact this
        have hbound : pm s ≤ 1 := (hpmRange ⟨hs.1, le_trans hs.2 hcl.le⟩).2
        exact False.elim ((hmAvoid (pm s) ⟨hpos, hbound⟩)
          ⟨t, ⟨le_of_lt (lt_of_not_ge htl), htu⟩, hEq'.symm⟩)
      · have htStem : β (pp t) = axis t := hpStem ⟨le_of_lt (lt_of_not_ge htu), ht.2⟩
        have hαβ : α (pm s) = β (pp t) := hEq'.trans htStem.symm
        have hmemα : β (pp t) ∈ range α := ⟨pm s, hαβ⟩
        have hmemβ : β (pp t) ∈ range β := ⟨pp t, rfl⟩
        exact False.elim ((Set.disjoint_left.mp hdisj) hmemα hmemβ)
  have hAxisRightEq {s t : ℝ} (hs : s ∈ Icc c d) (ht : t ∈ Icc d b)
      (hEq : C s = C t) : s = t := by
    have ht' : t ∈ Icc u b := ⟨le_trans hud.le ht.1, ht.2⟩
    have hEq' : axis s = β (pp t) :=
      (hAxisEq hs).symm.trans (hEq.trans (hrightEq ht'))
    by_cases hsl : l ≤ s
    · by_cases hsu : s ≤ u
      · have hpos : 0 < pp t := by
          have htu : u < t := lt_of_lt_of_le hud ht.1
          have := hpmono htu
          rw [hpu] at this
          exact this
        have hbound : pp t ≤ 1 := (hppRange ⟨le_trans hud.le ht.1, ht.2⟩).2
        have havoid := hpAvoid (pp t) ⟨hpos, hbound⟩
        exact False.elim (havoid ⟨s, ⟨hsl, hsu⟩, hEq'⟩)
      · have hsStem : β (pp s) = axis s :=
          hpStem ⟨le_of_lt (lt_of_not_ge hsu), hs.2⟩
        have hβEq : β (pp s) = β (pp t) := hsStem.trans hEq'
        have hps : pp s ∈ Icc (0 : ℝ) 1 :=
          hppRange ⟨le_of_lt (lt_of_not_ge hsu), le_trans hs.2 hdb.le⟩
        have hpt : pp t ∈ Icc (0 : ℝ) 1 := hppRange ⟨le_trans hud.le ht.1, ht.2⟩
        exact hpmono.injective (hβinj hps hpt hβEq)
    · have hsStem : α (pm s) = axis s := hmStem ⟨hs.1, le_of_lt (lt_of_not_ge hsl)⟩
      have hαβ : α (pm s) = β (pp t) := hsStem.trans hEq'
      have hmemα : β (pp t) ∈ range α := ⟨pm s, hαβ⟩
      have hmemβ : β (pp t) ∈ range β := ⟨pp t, rfl⟩
      exact False.elim ((Set.disjoint_left.mp hdisj) hmemα hmemβ)
  have hleftRightNe {s t : ℝ} (hs : s ∈ Icc a c) (ht : t ∈ Icc d b)
      (hEq : C s = C t) : False := by
    have hs' : s ∈ Icc a l := ⟨hs.1, le_trans hs.2 hcl.le⟩
    have ht' : t ∈ Icc u b := ⟨le_trans hud.le ht.1, ht.2⟩
    have hmemα : C t ∈ range α := ⟨pm s, (hleftEq hs').symm.trans hEq⟩
    have hmemβ : C t ∈ range β := ⟨pp t, (hrightEq ht').symm⟩
    exact (Set.disjoint_left.mp hdisj) hmemα hmemβ
  have hInj : InjOn C (Icc a b) := by
    intro s hs t ht hEq
    have hUnequal {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
        (hst : s < t) (hEq : C s = C t) : False := by
      by_cases htC : t ≤ c
      · exact False.elim ((ne_of_lt hst) (hleftInj ⟨hs.1, le_trans (le_of_lt hst) htC⟩
          ⟨ht.1, htC⟩ hEq))
      · by_cases hdS : d ≤ s
        · exact False.elim ((ne_of_lt hst) (hrightInj ⟨hdS, hs.2⟩
            ⟨le_trans hdS (le_of_lt hst), ht.2⟩ hEq))
        · by_cases hcS : c ≤ s
          · by_cases htD : t ≤ d
            · exact False.elim ((ne_of_lt hst) (haxisInj ⟨hcS, le_trans (le_of_lt hst) htD⟩
                ⟨le_trans hcS (le_of_lt hst), htD⟩ hEq))
            · have hsd : s ∈ Icc c d := ⟨hcS, le_of_lt (lt_of_not_ge hdS)⟩
              have htd : t ∈ Icc d b := ⟨le_of_lt (lt_of_not_ge htD), ht.2⟩
              exact False.elim ((ne_of_lt hst) (hAxisRightEq hsd htd hEq))
          · by_cases htD : t ≤ d
            · have hsc : s ∈ Icc a c := ⟨hs.1, le_of_not_ge hcS⟩
              have htc : t ∈ Icc c d := ⟨le_of_lt (lt_of_not_ge htC), htD⟩
              exact False.elim ((ne_of_lt hst) (hleftAxisEq hsc htc hEq))
            · have hsc : s ∈ Icc a c := ⟨hs.1, le_of_not_ge hcS⟩
              have htd : t ∈ Icc d b := ⟨le_of_lt (lt_of_not_ge htD), ht.2⟩
              exact hleftRightNe hsc htd hEq
    rcases le_total s t with hst | hts
    · rcases lt_or_eq_of_le hst with hlt | heq
      · exact False.elim (hUnequal hs ht hlt hEq)
      · exact heq
    · rcases lt_or_eq_of_le hts with hlt | heq
      · exact False.elim (hUnequal ht hs hlt hEq.symm)
      · exact heq.symm
  have hderiv : ∀ s ∈ Icc a b, deriv C s ≠ 0 := by
    intro s hs
    by_cases hsm : s < m
    · have hleftDiff : Differentiable ℝ left := hleftSmooth.differentiable (by simp)
      have hlocal : HasDerivAt left (deriv left s) s := (hleftDiff s).hasDerivAt
      have hlocalC := hlocal.congr_of_eventuallyEq (hCeqLeftNear hsm)
      have hder : deriv C s = deriv left s := hlocalC.deriv
      rw [hder, hleftDeriv]
      have hsleft : s ∈ Icc a l := ⟨hs.1, le_of_lt (lt_trans hsm hmlm)⟩
      exact smul_ne_zero (hmreg s) (hαderivNe hsleft)
    · by_cases hsn : s ≤ n
      · have hEqNear : C =ᶠ[𝓝 s] axis := by
          have hsOpen : s ∈ Ioo c d :=
            ⟨lt_of_lt_of_le hcm (le_of_not_gt hsm), lt_of_le_of_lt hsn hnd⟩
          have hnb : Ioo c d ∈ 𝓝 s := isOpen_Ioo.mem_nhds hsOpen
          filter_upwards [hnb] with t ht
          exact hAxisEq ⟨le_of_lt ht.1, le_of_lt ht.2⟩
        have haxisDiff : Differentiable ℝ axis := haxisSmooth.differentiable (by simp)
        have hlocal : HasDerivAt axis (deriv axis s) s := (haxisDiff s).hasDerivAt
        have hlocalC := hlocal.congr_of_eventuallyEq hEqNear
        rw [hlocalC.deriv, haxisDeriv]
        exact haxisDerivNe
      · have hns : n < s := lt_of_not_ge hsn
        have hrightDiff : Differentiable ℝ right := hrightSmooth.differentiable (by simp)
        have hlocal : HasDerivAt right (deriv right s) s := (hrightDiff s).hasDerivAt
        have hlocalC := hlocal.congr_of_eventuallyEq (hCeqRightNear hns)
        have hder : deriv C s = deriv right s := hlocalC.deriv
        rw [hder, hrightDeriv]
        have hsright : s ∈ Icc u b := ⟨le_trans (le_of_lt hnu) (le_of_lt hns), hs.2⟩
        exact smul_ne_zero (hpreg s) (hβderivNe hsright)
  refine ⟨C, hCsmooth, hInj, hderiv, ?_, ?_, ?_⟩
  · intro s hs
    change C s = left s
    exact hleftEq hs
  · intro s hs
    change C s = right s
    exact hrightEq hs
  · intro s hs
    change C s = axis s
    exact hAxisEq hs

end GKEK.Internal.Diffusive

end
