/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.Defs

/-!
# Centerline estimates for the access tube
-/

@[expose] public section

namespace GKEK.Internal.Diffusive

open Set

/-- The access tube step in the proof of Lemma (cg:lem:component-access): the reparameterized
centerline stays below the high level on its access portions and avoids the closed affine core away
from the bridge. -/
theorem accessTubeCenterlineEstimates {F H : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : (ℝ × H) ≃L[ℝ] F) (z : F) (a c lo li l u ri ro d b : ℝ)
    (hac : a < c) (hclo : c < lo) (hloi : lo < li) (hil : li < l)
    (hlu : l < u) (huri : u < ri) (hiro : ri < ro) (hrod : ro < d)
    (hdb : d < b) (K : Set H) (Hfun : F → ℝ) (high low core τminus τplus : ℝ)
    (hHeight : low < core)
    (hLower : ∀ s ∈ Icc li ri, ∀ y ∈ K, core ≤ Hfun (z + L (s, y)))
    (C α β : ℝ → F) (pm pp : ℝ → ℝ) (hmanti : StrictAnti pm)
    (hpmono : StrictMono pp) (hma : pm a = 1) (hmc : pm c = τminus)
    (hml : pm l = 0) (hpu : pp u = 0) (hpd : pp d = τplus) (hpb : pp b = 1)
    (hm : EqOn C (α ∘ pm) (Icc a l)) (hp : EqOn C (β ∘ pp) (Icc u b))
    (hax : EqOn C (fun s => z + L (s, 0)) (Icc c d))
    (hmhigh : ∀ t ∈ Icc (0 : ℝ) 1, Hfun (α t) < high)
    (hphigh : ∀ t ∈ Icc (0 : ℝ) 1, Hfun (β t) < high)
    (hmlow : ∀ t ∈ Ioc τminus 1, Hfun (α t) < low)
    (hplow : ∀ t ∈ Ioc τplus 1, Hfun (β t) < low) :
    (∀ s ∈ Icc a l ∪ Icc u b, Hfun (C s) < high) ∧
      (∀ s ∈ Icc a lo ∪ Icc ro b,
        C s ∉ (fun p : ℝ × H => z + L p) '' (Icc li ri ×ˢ K)) := by
  have _hacUsed : a < c := hac
  have _hdbUsed : d < b := hdb
  have hld : lo < d := by linarith
  have hcr : c < ro := by linarith
  constructor
  · intro s hs
    rcases hs with hsLeft | hsRight
    · have hsAccess : s ∈ Icc a l := hsLeft
      have hpmLower : 0 ≤ pm s := by
        calc
          0 = pm l := hml.symm
          _ ≤ pm s := by
            rcases lt_or_eq_of_le hsAccess.2 with hsl | hsl
            · exact (hmanti hsl).le
            · simp [hsl]
      have hpmUpper : pm s ≤ 1 := by
        calc
          pm s ≤ pm a := by
            rcases lt_or_eq_of_le hsAccess.1 with hsa | hsa
            · exact (hmanti hsa).le
            · simp [hsa]
          _ = 1 := hma
      calc
        Hfun (C s) = Hfun (α (pm s)) := by
          calc
            Hfun (C s) = Hfun ((α ∘ pm) s) := congrArg Hfun (hm hsAccess)
            _ = Hfun (α (pm s)) := rfl
        _ < high := hmhigh (pm s) ⟨hpmLower, hpmUpper⟩
    · have hsAccess : s ∈ Icc u b := ⟨by linarith [hlu, huri, hiro, hsRight.1], hsRight.2⟩
      have hppLower : 0 ≤ pp s := by
        calc
          0 = pp u := hpu.symm
          _ ≤ pp s := by
            rcases lt_or_eq_of_le hsAccess.1 with hus | hus
            · exact (hpmono hus).le
            · simp [hus]
      have hppUpper : pp s ≤ 1 := by
        calc
          pp s ≤ pp b := by
            rcases lt_or_eq_of_le hsAccess.2 with hsb | hsb
            · exact (hpmono hsb).le
            · simp [hsb]
          _ = 1 := hpb
      calc
        Hfun (C s) = Hfun ((β ∘ pp) s) := congrArg Hfun (hp hsAccess)
        _ = Hfun (β (pp s)) := rfl
        _ < high := hphigh (pp s) ⟨hppLower, hppUpper⟩
  · intro s hs
    rcases hs with hsLeft | hsRight
    · intro hmem
      rcases hmem with ⟨p, hpMem, hpEq⟩
      rcases p with ⟨t, y⟩
      rcases mem_prod.mp hpMem with ⟨ht, hy⟩
      change t ∈ Icc li ri at ht
      change y ∈ K at hy
      rcases lt_or_ge s c with hsc | hcs
      · have hparamLower : τminus < pm s := by
          simpa [hmc] using hmanti hsc
        have hparamUpper : pm s ≤ 1 := by
          calc
            pm s ≤ pm a := by
              rcases lt_or_eq_of_le hsLeft.1 with has | has
              · exact (hmanti has).le
              · simp [has]
            _ = 1 := hma
        have hsAccess : s ∈ Icc a l := ⟨hsLeft.1, by linarith [hloi, hil]⟩
        have hCs : C s = α (pm s) := by simpa only [Function.comp_apply] using hm hsAccess
        have henergy : core ≤ Hfun (C s) := by
          calc
            core ≤ Hfun (z + L (t, y)) := hLower t ht y hy
            _ = Hfun (C s) := congrArg Hfun hpEq
        have hlow : Hfun (C s) < low := by
          rw [hCs]
          exact hmlow (pm s) ⟨hparamLower, hparamUpper⟩
        linarith
      · have hsAxis : s ∈ Icc c d := ⟨hcs, le_trans hsLeft.2 hld.le⟩
        have haxisEq : C s = z + L (s, 0) := hax hsAxis
        have hcoords : (t, y) = (s, 0) :=
          L.injective (add_left_cancel (hpEq.trans haxisEq))
        have htEq : t = s := congrArg Prod.fst hcoords
        have hliS : li ≤ s := by
          calc
            li ≤ t := ht.1
            _ = s := htEq
        have hsLi : s < li := by linarith [hsLeft.2, hloi]
        exact (not_le_of_gt hsLi) hliS
    · intro hmem
      rcases hmem with ⟨p, hpMem, hpEq⟩
      rcases p with ⟨t, y⟩
      rcases mem_prod.mp hpMem with ⟨ht, hy⟩
      change t ∈ Icc li ri at ht
      change y ∈ K at hy
      rcases le_or_gt s d with hsd | hds
      · have hsAxis : s ∈ Icc c d := ⟨le_trans hcr.le hsRight.1, hsd⟩
        have haxisEq : C s = z + L (s, 0) := hax hsAxis
        have hcoords : (t, y) = (s, 0) :=
          L.injective (add_left_cancel (hpEq.trans haxisEq))
        have htEq : t = s := congrArg Prod.fst hcoords
        have hsRi : s ≤ ri := by
          calc
            s = t := htEq.symm
            _ ≤ ri := ht.2
        have hRiS : ri < s := by linarith [hsRight.1, hiro]
        exact (not_le_of_gt hRiS) hsRi
      · have hparamLower : τplus < pp s := by
          simpa [hpd] using hpmono hds
        have hparamUpper : pp s ≤ 1 := by
          calc
            pp s ≤ pp b := by
              rcases lt_or_eq_of_le hsRight.2 with hsb | hsb
              · exact (hpmono hsb).le
              · simp [hsb]
            _ = 1 := hpb
        have hsAccess : s ∈ Icc u b := ⟨by linarith [hlu, huri, hiro, hsRight.1], hsRight.2⟩
        have hCs : C s = β (pp s) := by simpa only [Function.comp_apply] using hp hsAccess
        have henergy : core ≤ Hfun (C s) := by
          calc
            core ≤ Hfun (z + L (t, y)) := hLower t ht y hy
            _ = Hfun (C s) := congrArg Hfun hpEq
        have hlow : Hfun (C s) < low := by
          rw [hCs]
          exact hplow (pp s) ⟨hparamLower, hparamUpper⟩
        linarith

end GKEK.Internal.Diffusive
