/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.Defs

/-!
# The fixed diffusive neck
-/

@[expose] public section

namespace GKEK.Internal.Assembly

open Set
open scoped Interval

private theorem convexStrictSublevel_eq_Ioo_endpoints (g : ℝ → ℝ) (c r0 : ℝ)
    (hgconv : ConvexOn ℝ Set.univ g) (hzero : g 0 = 0)
    (hr : 0 < c) (hcr0 : c < r0)
    (hbounded : Bornology.IsBounded {x | g x < r0}) :
    {x | g x < c} = Ioo (sInf {x | g x < c}) (sSup {x | g x < c}) ∧
      sInf {x | g x < c} < 0 ∧ 0 < sSup {x | g x < c} := by
  let S : Set ℝ := {x | g x < c}
  have hSsub : S ⊆ {x | g x < r0} := by
    intro x hx
    exact lt_trans hx hcr0
  have hSbounded : Bornology.IsBounded S := hbounded.subset hSsub
  have hSbelow : BddBelow S := hSbounded.bddBelow
  have hSabove : BddAbove S := hSbounded.bddAbove
  have hSnonempty : S.Nonempty := by
    refine ⟨0, ?_⟩
    change g 0 < c
    rw [hzero]
    exact hr
  have hSopen : IsOpen S := by
    have hgcont : Continuous g :=
      continuousOn_univ.mp (hgconv.continuousOn isOpen_univ)
    change IsOpen (g ⁻¹' Iio c)
    exact isOpen_Iio.preimage hgcont
  have hSconv : Convex ℝ S := by
    simpa [S] using hgconv.convex_lt c
  have hSsubIoo : S ⊆ Ioo (sInf S) (sSup S) := by
    intro x hx
    obtain ⟨a, b, hxab, habS⟩ :=
      (mem_nhds_iff_exists_Ioo_subset).mp (hSopen.mem_nhds hx)
    obtain ⟨a', haa', ha'x⟩ := exists_between hxab.1
    obtain ⟨b', hxb', hb'b⟩ := exists_between hxab.2
    have ha'S : a' ∈ S := habS ⟨haa', ha'x.trans hxab.2⟩
    have hb'S : b' ∈ S := habS ⟨hxab.1.trans hxb', hb'b⟩
    exact ⟨(csInf_le hSbelow ha'S).trans_lt ha'x,
      hxb'.trans_le (le_csSup hSabove hb'S)⟩
  have hIooS : Ioo (sInf S) (sSup S) ⊆ S := by
    intro x hx
    obtain ⟨a, haS, hax⟩ := exists_lt_of_csInf_lt hSnonempty hx.1
    obtain ⟨b, hbS, hxb⟩ := exists_lt_of_lt_csSup hSnonempty hx.2
    exact hSconv.ordConnected.out haS hbS ⟨hax.le, hxb.le⟩
  have hzeroS : (0 : ℝ) ∈ S := by
    change g 0 < c
    rw [hzero]
    exact hr
  have hends := hSsubIoo hzeroS
  constructor
  · exact Set.Subset.antisymm hSsubIoo hIooS
  · exact hends

/-- The fixed bridge interval, central interval, and face sets of equation (eq:ek-neck). -/
theorem ekNeckEndpoints {d : ℕ} (z : GKEK.Phase d) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (modulus : ℝ → ℝ)
    (r0 rstar : ℝ) (hgconv : ConvexOn ℝ Set.univ g)
    (hGconv : ConvexOn ℝ Set.univ G) (hgnonneg : ∀ s, 0 ≤ g s)
    (hGnonneg : ∀ y, 0 ≤ G y) (hgzero : g 0 = 0) (hGzero : G 0 = 0)
    (hgBounded : Bornology.IsBounded {s | g s < r0})
    (hGBounded : Bornology.IsBounded {y | G y < r0}) (hr0 : 0 < r0)
    (hrstar : 0 < rstar) (h4r : 4 * rstar < r0)
    (hmod : ∀ t ∈ Set.Icc (0 : ℝ) (4 * rstar), modulus t ≤ t / 8)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) :
    let Φ : GKEK.Chart (2 * d - 1) → GKEK.Phase d := fun c => z + P c
    let D := GKEK.Internal.Assembly.ekNeckData g G modulus r0 rstar hgconv hGconv
      hgnonneg hGnonneg hgzero hGzero hgBounded hGBounded hr0 hrstar h4r hmod Φ
    D.I = Set.Ioo D.sMinus D.sPlus ∧ D.sMinus < 0 ∧ 0 < D.sPlus ∧
      D.Ic = Set.Ioo D.scMinus D.scPlus ∧ D.scMinus < 0 ∧ 0 < D.scPlus ∧
      D.N = Φ '' GKEK.Internal.Assembly.chartPairSet (D.I ×ˢ D.Y) ∧
      D.endMinus = Φ '' GKEK.Internal.Assembly.chartPairSet
        ({D.sMinus} ×ˢ closure D.Y) ∧
      D.endPlus = Φ '' GKEK.Internal.Assembly.chartPairSet
        ({D.sPlus} ×ˢ closure D.Y) ∧
      D.lateralBoundary = Φ '' GKEK.Internal.Assembly.chartPairSet
        (closure D.I ×ˢ frontier D.Y) := by
  let Φ : GKEK.Chart (2 * d - 1) → GKEK.Phase d := fun c => z + P c
  let D := GKEK.Internal.Assembly.ekNeckData g G modulus r0 rstar hgconv hGconv
    hgnonneg hGnonneg hgzero hGzero hgBounded hGBounded hr0 hrstar h4r hmod Φ
  have hOuter := convexStrictSublevel_eq_Ioo_endpoints g (4 * rstar) r0 hgconv
    hgzero (mul_pos (by norm_num) hrstar) h4r hgBounded
  have hInner := convexStrictSublevel_eq_Ioo_endpoints g (rstar / 8) r0 hgconv
    hgzero (by positivity) (by nlinarith) hgBounded
  dsimp only [D, ekNeckData]
  refine ⟨hOuter.1, hOuter.2.1, hOuter.2.2, hInner.1, hInner.2.1,
    hInner.2.2, rfl, rfl, rfl, rfl⟩

end GKEK.Internal.Assembly
