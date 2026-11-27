/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.Module.Basic

/-! Injectivity for a tapered affine access tube. -/

@[expose] public section

namespace GKEK.Internal.Diffusive

open Set

/-- The access tube step in the proof of Lemma (cg:lem:component-access): the tapered framed map is
injective on the parameter cylinder. -/
theorem accessTubeTaperInjective
    {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : (ℝ × H) ≃L[ℝ] F) (z : F) (a c d e f b : ℝ)
    (hcd : c < d) (hef : e < f) (K : Set H)
    (hK : ∀ y ∈ K, ∀ k ∈ Icc (0 : ℝ) 1, k • y ∈ K)
    (C : ℝ → F) (frame : ℝ → H →L[ℝ] F)
    (hax : EqOn C (fun s => z + L (s, 0)) (Icc c f))
    (hframe : ∀ t ∈ Icc c f, ∀ y, frame t y = L (0, y))
    (scale : ℝ → ℝ) (ε : ℝ)
    (hpos : ∀ x, 0 < scale x) (hle : ∀ x, scale x ≤ 1)
    (hthin : ∀ x ∉ Icc d e, scale x = ε)
    (thin : ℝ × H → F)
    (hThin : ∀ p, thin p = C p.1 + frame p.1 (ε • p.2))
    (hInj : InjOn thin (Icc a b ×ˢ K))
    (hAvoid : ∀ s ∈ Icc a c ∪ Icc f b, ∀ y ∈ K,
      thin (s, y) ∉ (fun p : ℝ × H => z + L p) '' (Icc d e ×ˢ K)) :
    InjOn (fun p : ℝ × H => C p.1 + frame p.1 (scale p.1 • p.2))
      (Icc a b ×ˢ K) := by
  intro p hp q hq hpq
  rcases p with ⟨s, y⟩
  rcases q with ⟨t, y'⟩
  rcases hp with ⟨hsab, hys⟩
  rcases hq with ⟨htab, hyt⟩
  change s ∈ Icc a b at hsab
  change t ∈ Icc a b at htab
  change y ∈ K at hys
  change y' ∈ K at hyt
  rcases hsab with ⟨hsa, hsb⟩
  rcases htab with ⟨hta, htb⟩
  have hAffine (u : ℝ) (w : H) (hu : u ∈ Icc c f) :
      C u + frame u w = z + L (u, w) := by
    rw [hax hu, hframe u hu]
    calc
      (z + L (u, 0)) + L (0, w) = z + (L (u, 0) + L (0, w)) := by abel
      _ = z + L ((u, 0) + (0, w)) := by
        congr 1
        exact (L.map_add (u, 0) (0, w)).symm
      _ = z + L (u, w) := by
        congr 2
        ext <;> simp
  have hNotInner (u : ℝ) (hu : u ∉ Icc c f) : u ∉ Icc d e := by
    intro hde
    exact hu ⟨(le_of_lt hcd).trans hde.1, hde.2.trans (le_of_lt hef)⟩
  have hInnerOuter {u v : ℝ} {w w' : H}
      (hu : u ∈ Icc d e) (hvab : v ∈ Icc a b)
      (hv : v ∉ Icc c f)
      (hw : w ∈ K) (hw' : w' ∈ K)
      (heq : C u + frame u (scale u • w) =
        C v + frame v (scale v • w')) : False := by
    have huCF : u ∈ Icc c f :=
      ⟨(le_of_lt hcd).trans hu.1, hu.2.trans (le_of_lt hef)⟩
    have hscale : scale u ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt (hpos u), hle u⟩
    have hscaled : scale u • w ∈ K := hK w hw (scale u) hscale
    have hcenter : C u + frame u (scale u • w) ∈
        (fun p : ℝ × H => z + L p) '' (Icc d e ×ˢ K) := by
      rw [hAffine u (scale u • w) huCF]
      exact ⟨(u, scale u • w), ⟨hu, hscaled⟩, rfl⟩
    have hvDE : v ∉ Icc d e := hNotInner v hv
    have hvBand : v ∈ Icc a c ∪ Icc f b := by
      rcases not_and_or.mp hv with hvc | hvf
      · left
        exact ⟨hvab.1, le_of_lt (lt_of_not_ge hvc)⟩
      · right
        exact ⟨le_of_lt (lt_of_not_ge hvf), hvab.2⟩
    have hvAvoid := hAvoid v hvBand w' hw'
    have hout : C v + frame v (scale v • w') = thin (v, w') := by
      calc
        C v + frame v (scale v • w') = C v + frame v (ε • w') := by
          rw [hthin v hvDE]
        _ = thin (v, w') := (hThin (v, w')).symm
    apply hvAvoid
    rw [← hout, ← heq]
    exact hcenter
  have thinPairEq {u v : ℝ} {w w' : H}
      (huab : u ∈ Icc a b) (hvab : v ∈ Icc a b)
      (hw : w ∈ K) (hw' : w' ∈ K)
      (hu : u ∉ Icc d e) (hv : v ∉ Icc d e)
      (heq : C u + frame u (scale u • w) =
        C v + frame v (scale v • w')) : (u, w) = (v, w') := by
    have heqThin : thin (u, w) = thin (v, w') := by
      calc
        thin (u, w) = C u + frame u (ε • w) := hThin (u, w)
        _ = C u + frame u (scale u • w) := by rw [← hthin u hu]
        _ = C v + frame v (scale v • w') := heq
        _ = C v + frame v (ε • w') := by rw [hthin v hv]
        _ = thin (v, w') := (hThin (v, w')).symm
    exact hInj ⟨huab, hw⟩ ⟨hvab, hw'⟩ heqThin
  by_cases hsCF : s ∈ Icc c f
  · by_cases htCF : t ∈ Icc c f
    · have hL : L (s, scale s • y) = L (t, scale t • y') := by
        apply add_left_cancel
        calc
          z + L (s, scale s • y) = C s + frame s (scale s • y) :=
            (hAffine s (scale s • y) hsCF).symm
          _ = C t + frame t (scale t • y') := hpq
          _ = z + L (t, scale t • y') := hAffine t (scale t • y') htCF
      have hcoords := L.injective hL
      have hst : s = t := congrArg Prod.fst hcoords
      have hyscale : scale s • y = scale s • y' := by
        simpa [hst] using congrArg Prod.snd hcoords
      have hyy' : y = y' := by
        have hnonzero : scale s ≠ 0 := ne_of_gt (hpos s)
        have hinv := congrArg (fun v : H => (scale s)⁻¹ • v) hyscale
        simpa [hnonzero] using hinv
      exact Prod.ext hst hyy'
    · by_cases hsDE : s ∈ Icc d e
      · exact False.elim (hInnerOuter hsDE ⟨hta, htb⟩ htCF hys hyt hpq)
      · exact thinPairEq ⟨hsa, hsb⟩ ⟨hta, htb⟩ hys hyt hsDE
          (hNotInner t htCF) hpq
  · have hsDE : s ∉ Icc d e := hNotInner s hsCF
    by_cases htDE : t ∈ Icc d e
    · exact False.elim (hInnerOuter htDE ⟨hsa, hsb⟩ hsCF hyt hys hpq.symm)
    · exact thinPairEq ⟨hsa, hsb⟩ ⟨hta, htb⟩ hys hyt hsDE htDE hpq

end GKEK.Internal.Diffusive

end
