/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrVSel
public import GeometricKineticEK.Helper.Regularity.KrSecSettingCylinders

/-!
# Weak maximal estimate for covering cylinders
-/

@[expose] public section

open MeasureTheory

namespace GKEK.Internal.Regularity

private theorem coveringCylinder_measurable {d : ℕ} (s : ℝ) (hs : 0 < s)
    (z : ℝ × GKEK.Phase d) :
    MeasurableSet (coveringCylinder s hs z) := by
  simp only [coveringCylinder, GKEK.kineticCylinder, Set.ofPred_and]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt (by fun_prop [GKEK.Phase.q]) measurable_const).inter
        (measurableSet_lt (by fun_prop [GKEK.Phase.p]) measurable_const)))

private theorem coveringCylinder_self_mem {d : ℕ} (s : ℝ) (hs : 0 < s)
    (z : ℝ × GKEK.Phase d) : z ∈ coveringCylinder s hs z := by
  simp only [coveringCylinder, GKEK.kineticCylinder, GKEK.kolmogorovMul,
    GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_fst,
    WithLp.ofLp_snd, WithLp.ofLp_toLp, Set.mem_ofPred_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [sq_pos_of_pos hs]
  · nlinarith [sq_pos_of_pos hs]
  · have hcancel :
        WithLp.fst z.2 - (WithLp.fst z.2 + (2 * s ^ 2) • WithLp.snd z.2) -
            (z.1 - (z.1 + 2 * s ^ 2)) • WithLp.snd z.2 = 0 := by
      module
    simp only [add_zero]
    rw [hcancel]
    simpa using (show 0 < (2 * s) ^ 3 by positivity)
  · simp [hs]

private theorem coveringCylinder_volume {d : ℕ} (s : ℝ) (hs : 0 < s)
    (z : ℝ × GKEK.Phase d) :
    volume (coveringCylinder s hs z) =
      ENNReal.ofReal ((2 * s) ^ (4 * d + 2)) *
        volume (GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)) := by
  simpa only [coveringCylinder] using
    (cylinders (d := d) (2 * s) (by positivity)
      (GKEK.kolmogorovMul z (2 * s ^ 2, GKEK.Phase.mk 0 0))).2.2.2

private theorem coveringCylinder_fivefold_volume {d : ℕ} (s : ℝ) (hs : 0 < s)
    (z : ℝ × GKEK.Phase d) :
    volume (coveringCylinder (5 * s) (by positivity) z) =
      ENNReal.ofReal ((5 : ℝ) ^ (4 * d + 2)) * volume (coveringCylinder s hs z) := by
  rw [coveringCylinder_volume, coveringCylinder_volume]
  have hp : (2 * (5 * s)) ^ (4 * d + 2) =
      (5 : ℝ) ^ (4 * d + 2) * (2 * s) ^ (4 * d + 2) := by
    rw [show 2 * (5 * s) = 5 * (2 * s) by ring, mul_pow]
  rw [hp, ENNReal.ofReal_mul (by positivity : 0 ≤ (5 : ℝ) ^ (4 * d + 2))]
  ac_rfl

private theorem weakMaximal_average_mass {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (hf : Integrable f volume)
    (hfn : ∀ x, 0 ≤ f x) (s : Set (ℝ × GKEK.Phase d))
    (b : ℝ) (hb : 0 < b)
    (havg : b < (∫ x in s, f x ∂volume) / (volume s).toReal) :
    ENNReal.ofReal b * volume s ≤ ∫⁻ x in s, ENNReal.ofReal (f x) ∂volume := by
  have hden : 0 < (volume s).toReal := by
    by_contra h
    have hz : (volume s).toReal = 0 := le_antisymm (le_of_not_gt h) (by positivity)
    rw [hz, div_zero] at havg
    exact (not_lt_of_ge hb.le) havg
  rcases ENNReal.toReal_pos_iff.mp hden with ⟨_, hvolTop⟩
  have hmul : b * (volume s).toReal < ∫ x in s, f x ∂volume :=
    (lt_div_iff₀ hden).mp havg
  calc
    ENNReal.ofReal b * volume s =
        ENNReal.ofReal b * ENNReal.ofReal (volume s).toReal := by
          rw [ENNReal.ofReal_toReal hvolTop.ne]
    _ = ENNReal.ofReal (b * (volume s).toReal) := by
          rw [← ENNReal.ofReal_mul hb.le]
    _ ≤ ENNReal.ofReal (∫ x in s, f x ∂volume) :=
          ENNReal.ofReal_le_ofReal hmul.le
    _ = ∫⁻ x in s, ENNReal.ofReal (f x) ∂volume :=
          ofReal_integral_eq_lintegral_ofReal hf.integrableOn
            (ae_of_all (volume.restrict s) hfn)

/-- The weak maximal step in the proof of the kinetic Vitali selection and differentiation lemma:
the weak-(1,1) bound for the kinetic cylinder maximal operator (the kinetic Vitali selection and
differentiation lemma). -/
theorem kineticWeakMaximalEstimate {d : ℕ} (h : ℝ × GKEK.Phase d → ℝ)
    (hInt : Integrable (fun z => |h z|) volume) (K : Set (ℝ × GKEK.Phase d))
    (hK : Bornology.IsBounded K) (b : ℝ) (hb : 0 < b) :
    volume.toOuterMeasure {z | z ∈ K ∧ ∃ s : ℝ, ∃ hs : 0 < s, s ≤ 1 ∧
      b < (∫ y in coveringCylinder (d := d) s hs z, |h y| ∂volume) /
        (volume (coveringCylinder (d := d) s hs z)).toReal} ≤
      ENNReal.ofReal ((5 : ℝ) ^ (4 * d + 2) * (∫ z, |h z| ∂volume) / b) := by
  classical
  let E : Set (ℝ × GKEK.Phase d) := {z | z ∈ K ∧ ∃ s : ℝ, ∃ hs : 0 < s, s ≤ 1 ∧
    b < (∫ y in coveringCylinder (d := d) s hs z, |h y| ∂volume) /
      (volume (coveringCylinder (d := d) s hs z)).toReal}
  let I := {z : ℝ × GKEK.Phase d // z ∈ E}
  let radius : I → ℝ := fun i => Classical.choose i.2.2
  have hradius (i : I) : 0 < radius i :=
    Classical.choose (Classical.choose_spec i.2.2)
  have hradius_spec (i : I) : radius i ≤ 1 ∧
      b < (∫ y in coveringCylinder (d := d) (radius i) (hradius i) i.1,
        |h y| ∂volume) /
        (volume (coveringCylinder (d := d) (radius i) (hradius i) i.1)).toReal :=
    Classical.choose_spec (Classical.choose_spec i.2.2)
  let cylinder (i : I) : Set (ℝ × GKEK.Phase d) :=
    coveringCylinder (radius i) (hradius i) i.1
  let enlarged (i : I) : Set (ℝ × GKEK.Phase d) :=
    coveringCylinder (5 * radius i) (by have := hradius i; positivity) i.1
  have hcenterBound : Bornology.IsBounded (Set.range (fun i : I => i.1)) := by
    apply hK.subset
    rintro x ⟨i, rfl⟩
    exact i.2.1
  have hradiusBound : BddAbove (Set.range radius) := by
    refine ⟨1, ?_⟩
    rintro r ⟨i, rfl⟩
    exact (hradius_spec i).1
  obtain ⟨J, hJcount, hJdisjoint, hJcover⟩ :=
    kineticVitaliSelection (fun i : I => i.1) radius hradius hcenterBound hradiusBound
  let J' := {i : I // i ∈ J}
  set_option linter.style.haveILetI false in
    haveI instRegularityVitaliWeakMaximalCountable : Countable J' := hJcount.to_subtype
  let selected (j : J') : Set (ℝ × GKEK.Phase d) := cylinder j.1
  let selectedEnlarged (j : J') : Set (ℝ × GKEK.Phase d) := enlarged j.1
  have hselectedDisjoint : Pairwise (fun i j => Disjoint (selected i) (selected j)) := by
    intro i j hij
    apply hJdisjoint i.1 i.2 j.1 j.2
    intro h
    apply hij
    exact Subtype.ext h
  have hselectedMeasurable (j : J') : MeasurableSet (selected j) :=
    coveringCylinder_measurable _ _ _
  have hselectedEnlargedMeasurable (j : J') : MeasurableSet (selectedEnlarged j) :=
    coveringCylinder_measurable _ _ _
  have hcover : E ⊆ ⋃ j : J', selectedEnlarged j := by
    intro x hx
    let i : I := ⟨x, hx⟩
    obtain ⟨j, hj, hsub⟩ := hJcover i
    have hxmem : x ∈ cylinder i := coveringCylinder_self_mem _ _ _
    exact Set.mem_iUnion.mpr ⟨⟨j, hj⟩, hsub hxmem⟩
  have houter : volume.toOuterMeasure E ≤
      ENNReal.ofReal ((5 : ℝ) ^ (4 * d + 2)) *
        (∑' j : J', volume (selected j)) := by
    calc
      volume.toOuterMeasure E ≤ volume.toOuterMeasure (⋃ j : J', selectedEnlarged j) :=
        (volume.toOuterMeasure).mono hcover
      _ ≤ ∑' j : J', volume.toOuterMeasure (selectedEnlarged j) := measure_iUnion_le _
      _ = ∑' j : J', volume (selectedEnlarged j) := by simp
      _ = ENNReal.ofReal ((5 : ℝ) ^ (4 * d + 2)) *
          (∑' j : J', volume (selected j)) := by
        calc
          _ = ∑' j : J', ENNReal.ofReal ((5 : ℝ) ^ (4 * d + 2)) * volume (selected j) :=
            tsum_congr fun j => coveringCylinder_fivefold_volume _ _ _
          _ = _ := ENNReal.tsum_mul_left
  have hsumLower :
      (ENNReal.ofReal b) * (∑' j : J', volume (selected j)) ≤
        ENNReal.ofReal (∫ z, |h z| ∂volume) := by
    calc
      ENNReal.ofReal b * (∑' j : J', volume (selected j)) =
          ∑' j : J', ENNReal.ofReal b * volume (selected j) := by
            rw [ENNReal.tsum_mul_left]
      _ ≤ ∑' j : J', ∫⁻ y in selected j, ENNReal.ofReal (|h y|) ∂volume :=
            tsum_le_tsum fun j => weakMaximal_average_mass (fun y => |h y|) hInt
              (fun _ => abs_nonneg _) (selected j) b hb (hradius_spec j.1).2
      _ ≤ ∫⁻ y, ENNReal.ofReal (|h y|) ∂volume := by
            rw [← lintegral_iUnion hselectedMeasurable hselectedDisjoint]
            simpa using
              (lintegral_mono_set (Set.subset_univ (⋃ j : J', selected j)))
      _ = ENNReal.ofReal (∫ z, |h z| ∂volume) := by
            symm
            exact ofReal_integral_eq_lintegral_ofReal hInt
              (ae_of_all volume fun z => abs_nonneg (h z))
  have hsumBound :
      (∑' j : J', volume (selected j)) ≤
        ENNReal.ofReal (∫ z, |h z| ∂volume) / ENNReal.ofReal b := by
    have hbne0 : ENNReal.ofReal b ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hb
    have hbneTop : ENNReal.ofReal b ≠ ⊤ := ENNReal.ofReal_ne_top
    apply (ENNReal.le_div_iff_mul_le (Or.inl hbne0) (Or.inl hbneTop)).2
    simpa [mul_comm] using hsumLower
  have hfinal :
      ENNReal.ofReal ((5 : ℝ) ^ (4 * d + 2)) *
          (∑' j : J', volume (selected j)) ≤
        ENNReal.ofReal ((5 : ℝ) ^ (4 * d + 2) *
          (∫ z, |h z| ∂volume) / b) := by
    calc
      _ ≤ ENNReal.ofReal ((5 : ℝ) ^ (4 * d + 2)) *
          (ENNReal.ofReal (∫ z, |h z| ∂volume) / ENNReal.ofReal b) :=
            by gcongr
      _ = _ := by
        rw [ENNReal.ofReal_div_of_pos hb,
          ENNReal.ofReal_mul (by positivity : 0 ≤ (5 : ℝ) ^ (4 * d + 2)),
          mul_div_assoc]
  change volume.toOuterMeasure E ≤
    ENNReal.ofReal ((5 : ℝ) ^ (4 * d + 2) *
      (∫ z, |h z| ∂volume) / b)
  exact houter.trans hfinal

end GKEK.Internal.Regularity

end
