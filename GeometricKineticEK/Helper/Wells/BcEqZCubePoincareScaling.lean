/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Helper.Wells.BcEqZSobolevSlices
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Cube Poincaré scaling

Coordinate chart helpers for reducing a cube estimate to a product of the selected edge coordinate
and its complementary coordinates (the cube poincare scaling step in the proof of the momentum
fluctuation bound with its side-length factor). -/

@[expose] public noncomputable section

namespace GKEK.Internal.Wells

open MeasureTheory
open Set Topology TopologicalSpace
open scoped ENNReal

/-- Split a positive-dimensional Euclidean position into the selected coordinate and its complement,
placing the selected coordinate in the final one-dimensional factor (the cube poincare scaling step
in the proof of the momentum fluctuation bound with its side-length factor). -/
def bcZCubePoincareSplit {d : ℕ} (hd : 0 < d) (j : Fin d) :
    GKEK.Pos d ≃L[ℝ] GKEK.Pos (d - 1) × GKEK.Pos 1 := by
  let hcast : d - 1 + 1 = d := Nat.sub_add_cancel hd
  let last : Fin d := Fin.cast hcast (Fin.last (d - 1))
  let p : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap j last)
  let c : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos (d - 1 + 1) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hcast.symm)
  exact (p.trans c).toContinuousLinearEquiv.trans EuclideanSpace.finAddEquivProd

/-- The coordinate split preserves Lebesgue measure (the cube poincare scaling step in the proof of
the momentum fluctuation bound with its side-length factor). -/
theorem bc_z_cube_poincare_split_measurePreserving {d : ℕ} (hd : 0 < d) (j : Fin d) :
    MeasurePreserving (bcZCubePoincareSplit hd j) volume volume := by
  let hcast : d - 1 + 1 = d := Nat.sub_add_cancel hd
  let last : Fin d := Fin.cast hcast (Fin.last (d - 1))
  let p : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap j last)
  let c : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos (d - 1 + 1) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hcast.symm)
  let s : GKEK.Pos (d - 1 + 1) ≃ₗᵢ[ℝ]
      WithLp 2 (GKEK.Pos (d - 1) × GKEK.Pos 1) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
      (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin (d - 1) ⊕ Fin 1 => ℝ))
  have hp := LinearIsometryEquiv.measurePreserving p
  have hc := LinearIsometryEquiv.measurePreserving c
  have hs := LinearIsometryEquiv.measurePreserving s
  have hsp : MeasurePreserving (fun x : GKEK.Pos (d - 1 + 1) => WithLp.ofLp (s x))
      volume volume :=
    (WithLp.volume_preserving_ofLp (GKEK.Pos (d - 1)) (GKEK.Pos 1)).comp hs
  change MeasurePreserving (fun x => WithLp.ofLp (s (c (p x)))) volume volume
  exact hsp.comp (hc.comp hp)

/-- Index correspondence for the complementary coordinates and the selected edge coordinate (the
cube poincare scaling step in the proof of the momentum fluctuation bound with its side-length
factor). -/
def bcZCubePoincareIndex {d : ℕ} (hd : 0 < d) (j : Fin d) :
    (Fin (d - 1) ⊕ Fin 1) ≃ Fin d := by
  let hc : d - 1 + 1 = d := Nat.sub_add_cancel hd
  let last : Fin d := Fin.cast hc (Fin.last (d - 1))
  exact (finSumFinEquiv.trans (finCongr hc)).trans (Equiv.swap j last)

/-- The complementary coordinates of the chart are the corresponding original coordinates (the cube
poincare scaling step in the proof of the momentum fluctuation bound with its side-length factor).
-/
theorem bc_z_cube_poincare_split_left_apply {d : ℕ} (hd : 0 < d) (j : Fin d)
    (x : GKEK.Pos d) (i : Fin (d - 1)) :
    (bcZCubePoincareSplit hd j x).1 i = x (bcZCubePoincareIndex hd j (Sum.inl i)) := by
  simp only [bcZCubePoincareSplit, LinearIsometryEquiv.toContinuousLinearEquiv_trans,
    EuclideanSpace.finAddEquivProd, ContinuousLinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, WithLp.prodContinuousLinearEquiv_apply,
    PiLp.sumPiLpEquivProdLpPiLp_apply_ofLp, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply, Equiv.symm_symm, finSumFinEquiv_apply_left, finCongr_symm,
    finCongr_apply, Equiv.symm_swap, finSumFinEquiv_apply_right, bcZCubePoincareIndex,
    Equiv.trans_apply]

/-- Every coordinate of the final factor is the selected original coordinate (the cube poincare
scaling step in the proof of the momentum fluctuation bound with its side-length factor). -/
theorem bc_z_cube_poincare_split_right_apply {d : ℕ} (hd : 0 < d) (j : Fin d)
    (x : GKEK.Pos d) (i : Fin 1) :
    (bcZCubePoincareSplit hd j x).2 i = x (bcZCubePoincareIndex hd j (Sum.inr i)) := by
  simp only [bcZCubePoincareSplit, LinearIsometryEquiv.toContinuousLinearEquiv_trans,
    EuclideanSpace.finAddEquivProd, ContinuousLinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, WithLp.prodContinuousLinearEquiv_apply,
    PiLp.sumPiLpEquivProdLpPiLp_apply_ofLp, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply, Equiv.symm_symm, finSumFinEquiv_apply_left, finCongr_symm,
    finCongr_apply, Equiv.symm_swap, finSumFinEquiv_apply_right, bcZCubePoincareIndex,
    Equiv.trans_apply]

private def bcZCubePoincareQq {d : ℕ} (hd : 0 < d) (j : Fin d)
    (c : GKEK.Pos d) (L : ℝ) : Set (GKEK.Pos (d - 1)) :=
  {q | ∀ i, q i ∈ Set.Ioo ((bcZCubePoincareSplit hd j c).1 i - L / 2)
      ((bcZCubePoincareSplit hd j c).1 i + L / 2)}

private def bcZCubePoincareQp {d : ℕ} (hd : 0 < d) (j : Fin d)
    (c : GKEK.Pos d) (L : ℝ) : Set (GKEK.Pos 1) :=
  {p | ∀ i, p i ∈ Set.Ioo ((bcZCubePoincareSplit hd j c).2 i - L / 2)
      ((bcZCubePoincareSplit hd j c).2 i + L / 2)}

private theorem bcZCubePoincareQq_open {d : ℕ} (hd : 0 < d) (j : Fin d)
    (c : GKEK.Pos d) (L : ℝ) : IsOpen (bcZCubePoincareQq hd j c L) := by
  classical
  rw [show bcZCubePoincareQq hd j c L = ⋂ i : Fin (d - 1),
      {q : GKEK.Pos (d - 1) | q i ∈
        Set.Ioo ((bcZCubePoincareSplit hd j c).1 i - L / 2)
          ((bcZCubePoincareSplit hd j c).1 i + L / 2)} by
    ext q
    simp only [bcZCubePoincareQq, Set.mem_ofPred_eq, Set.mem_iInter]]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_Ioo.preimage ((continuous_apply i).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin (d - 1) => ℝ)))

private theorem bcZCubePoincareQp_open {d : ℕ} (hd : 0 < d) (j : Fin d)
    (c : GKEK.Pos d) (L : ℝ) : IsOpen (bcZCubePoincareQp hd j c L) := by
  classical
  rw [show bcZCubePoincareQp hd j c L = ⋂ i : Fin 1,
      {p : GKEK.Pos 1 | p i ∈
        Set.Ioo ((bcZCubePoincareSplit hd j c).2 i - L / 2)
          ((bcZCubePoincareSplit hd j c).2 i + L / 2)} by
    ext p
    simp only [bcZCubePoincareQp, Set.mem_ofPred_eq, Set.mem_iInter]]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_Ioo.preimage ((continuous_apply i).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin 1 => ℝ)))

private theorem bcZCubePoincareQq_bounded {d : ℕ} (hd : 0 < d) (j : Fin d)
    (c : GKEK.Pos d) (L : ℝ) : Bornology.IsBounded (bcZCubePoincareQq hd j c L) := by
  classical
  rw [Bornology.isBounded_induced]
  have himage : (WithLp.ofLp '' bcZCubePoincareQq hd j c L) = Set.pi Set.univ
      (fun i : Fin (d - 1) => Set.Ioo ((bcZCubePoincareSplit hd j c).1 i - L / 2)
        ((bcZCubePoincareSplit hd j c).1 i + L / 2)) := by
    ext f
    constructor
    · rintro ⟨q, hq, rfl⟩
      simpa [bcZCubePoincareQq] using hq
    · intro hf
      exact ⟨WithLp.toLp 2 f, by simpa [bcZCubePoincareQq] using hf, rfl⟩
  rw [himage, Bornology.isBounded_pi]
  right
  intro i
  exact Metric.isBounded_Ioo _ _

private theorem bcZCubePoincareQp_bounded {d : ℕ} (hd : 0 < d) (j : Fin d)
    (c : GKEK.Pos d) (L : ℝ) : Bornology.IsBounded (bcZCubePoincareQp hd j c L) := by
  classical
  rw [Bornology.isBounded_induced]
  have himage : (WithLp.ofLp '' bcZCubePoincareQp hd j c L) = Set.pi Set.univ
      (fun i : Fin 1 => Set.Ioo ((bcZCubePoincareSplit hd j c).2 i - L / 2)
        ((bcZCubePoincareSplit hd j c).2 i + L / 2)) := by
    ext f
    constructor
    · rintro ⟨p, hp, rfl⟩
      simpa [bcZCubePoincareQp] using hp
    · intro hf
      exact ⟨WithLp.toLp 2 f, by simpa [bcZCubePoincareQp] using hf, rfl⟩
  rw [himage, Bornology.isBounded_pi]
  right
  intro i
  exact Metric.isBounded_Ioo _ _

private theorem abs_sub_lt_iff_mem_Ioo {x a r : ℝ} :
    |x - a| < r ↔ x ∈ Set.Ioo (a - r) (a + r) := by
  rw [abs_lt, Set.mem_Ioo]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith⟩

private theorem bcZCubePoincare_split_preimage_cube {d : ℕ} (hd : 0 < d)
    (j : Fin d) (c : GKEK.Pos d) (L : ℝ) :
    (bcZCubePoincareSplit hd j) ⁻¹'
        (bcZCubePoincareQq hd j c L ×ˢ bcZCubePoincareQp hd j c L) =
      {x : GKEK.Pos d | ∀ i, |x i - c i| < L / 2} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod]
  constructor
  · rintro ⟨hq, hp⟩ i
    obtain ⟨a, rfl⟩ := (bcZCubePoincareIndex hd j).surjective i
    cases a with
    | inl k =>
      have hk := (abs_sub_lt_iff_mem_Ioo).2 (hq k)
      simpa only [bc_z_cube_poincare_split_left_apply] using hk
    | inr k =>
      have hk := (abs_sub_lt_iff_mem_Ioo).2 (hp k)
      simpa only [bc_z_cube_poincare_split_right_apply] using hk
  · intro hx
    constructor
    · intro i
      have hi := hx (bcZCubePoincareIndex hd j (Sum.inl i))
      rw [← bc_z_cube_poincare_split_left_apply hd j x i,
        ← bc_z_cube_poincare_split_left_apply hd j c i] at hi
      exact (abs_sub_lt_iff_mem_Ioo).1 hi
    · intro i
      have hi := hx (bcZCubePoincareIndex hd j (Sum.inr i))
      rw [← bc_z_cube_poincare_split_right_apply hd j x i,
        ← bc_z_cube_poincare_split_right_apply hd j c i] at hi
      exact (abs_sub_lt_iff_mem_Ioo).1 hi

/-- The final component of `bcZCubePoincareSplit` is the chosen coordinate (the cube poincare
scaling step in the proof of the momentum fluctuation bound with its side-length factor). -/
theorem bc_z_cube_poincare_split_coordinate {d : ℕ} (hd : 0 < d) (j : Fin d)
    (x : GKEK.Pos d) : (bcZCubePoincareSplit hd j x).2 0 = x j := by
  simp only [Fin.isValue, bcZCubePoincareSplit, LinearIsometryEquiv.toContinuousLinearEquiv_trans,
    EuclideanSpace.finAddEquivProd, ContinuousLinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, WithLp.prodContinuousLinearEquiv_apply,
    PiLp.sumPiLpEquivProdLpPiLp_apply_ofLp, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply, Equiv.symm_symm, finSumFinEquiv_apply_left, finCongr_symm,
    finCongr_apply, Equiv.symm_swap, finSumFinEquiv_apply_right]
  have hl : Fin.cast (Nat.sub_add_cancel hd) (Fin.natAdd (d - 1) 0) =
      Fin.cast (Nat.sub_add_cancel hd) (Fin.last (d - 1)) := by
    apply Fin.ext
    simp [Fin.val_cast, Fin.natAdd]
  rw [hl, Equiv.swap_apply_right]

/-- The chart sends the selected unit coordinate vector to the final factor's unit vector (the cube
poincare scaling step in the proof of the momentum fluctuation bound with its side-length factor).
-/
theorem bc_z_cube_poincare_split_single {d : ℕ} (hd : 0 < d) (j : Fin d) :
    bcZCubePoincareSplit hd j (EuclideanSpace.single j (1 : ℝ)) =
      (0, EuclideanSpace.single 0 (1 : ℝ)) := by
  apply Prod.ext
  · ext i
    simp only [bcZCubePoincareSplit, LinearIsometryEquiv.toContinuousLinearEquiv_trans,
      EuclideanSpace.finAddEquivProd, ContinuousLinearEquiv.trans_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearIsometryEquiv.piLpCongrLeft_single, Equiv.swap_apply_left, finCongr_apply,
      Fin.cast_cast, Fin.cast_eq_self, finSumFinEquiv_symm_last, Fin.isValue,
      WithLp.prodContinuousLinearEquiv_apply, PiLp.sumPiLpEquivProdLpPiLp_apply_ofLp,
      ne_eq, reduceCtorEq, not_false_eq_true, PiLp.single_eq_of_ne, PiLp.single_apply,
      Sum.inr.injEq, PiLp.zero_apply]
  · ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp only [bcZCubePoincareSplit, LinearIsometryEquiv.toContinuousLinearEquiv_trans,
      EuclideanSpace.finAddEquivProd, ContinuousLinearEquiv.trans_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearIsometryEquiv.piLpCongrLeft_single, Equiv.swap_apply_left, finCongr_apply,
      Fin.cast_cast, Fin.cast_eq_self, finSumFinEquiv_symm_last, Fin.isValue,
      WithLp.prodContinuousLinearEquiv_apply, PiLp.sumPiLpEquivProdLpPiLp_apply_ofLp,
      PiLp.single_apply]

set_option linter.style.haveILetI false in
private theorem bcZCubePoincare_split_lineWeak {d : ℕ} (hd : 0 < d)
    (c : GKEK.Pos d) (L : ℝ)
    (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < L / 2})
    (hQ_open : IsOpen Q) (v : GKEK.Pos d → ℝ) (Dv : GKEK.Pos d → GKEK.Pos d)
    (hweak : TauCeti.HasWeakFDerivOn volume ⟨Q, hQ_open⟩ v
      (fun x => innerSL ℝ (Dv x))) (j : Fin d) :
    TauCeti.HasWeakLineDerivOn volume
      ⟨bcZCubePoincareQq hd j c L ×ˢ bcZCubePoincareQp hd j c L,
        (bcZCubePoincareQq_open hd j c L).prod (bcZCubePoincareQp_open hd j c L)⟩
      (fun z => v ((bcZCubePoincareSplit hd j).symm z))
      (fun z => (Dv ((bcZCubePoincareSplit hd j).symm z)) j)
      ((0 : GKEK.Pos (d - 1)), EuclideanSpace.single 0 1) := by
  let split := bcZCubePoincareSplit hd j
  let Qq := bcZCubePoincareQq hd j c L
  let Qp := bcZCubePoincareQp hd j c L
  let Qprod := Qq ×ˢ Qp
  letI instBcEqZCubePoincareProductMeasurable :
      MeasurableSpace (GKEK.Pos (d - 1) × GKEK.Pos 1) :=
        Measure.prod.measureSpace.toMeasurableSpace
  letI instBcEqZCubePoincareProductHaar :
      (volume : Measure (GKEK.Pos (d - 1) × GKEK.Pos 1)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure volume volume
  let O : Opens (GKEK.Pos (d - 1) × GKEK.Pos 1) :=
    ⟨Qprod, (bcZCubePoincareQq_open hd j c L).prod (bcZCubePoincareQp_open hd j c L)⟩
  let V : Opens (GKEK.Pos d) := ⟨Q, hQ_open⟩
  have hMP : MeasurePreserving (split.symm) volume volume := by
    exact MeasureTheory.MeasurePreserving.symm split.toHomeomorph.toMeasurableEquiv
      (bc_z_cube_poincare_split_measurePreserving hd j)
  have hMap : MapsTo split.symm Qprod Q := by
    intro z hz
    rw [hQ]
    have hzpre : split.symm z ∈ split ⁻¹' Qprod := by
      change split (split.symm z) ∈ Qprod
      simpa using hz
    rw [bcZCubePoincare_split_preimage_cube hd j c L] at hzpre
    exact hzpre
  have hweakProd := hweak.comp_continuousLinearEquiv (U := O) (V := V)
    split.symm hMP (by simpa [O, V, Qprod, Qq, Qp] using hMap)
  have hdir : split.symm (0, EuclideanSpace.single 0 1) = EuclideanSpace.single j 1 := by
    have hs : split (EuclideanSpace.single j 1) = (0, EuclideanSpace.single 0 1) := by
      simpa [split] using bc_z_cube_poincare_split_single hd j
    rw [← hs]
    exact split.symm_apply_apply _
  have hdirCLM : (split.symm : GKEK.Pos (d - 1) × GKEK.Pos 1 →L[ℝ] GKEK.Pos d)
      (0, EuclideanSpace.single 0 1) = EuclideanSpace.single j 1 := by
    simpa using hdir
  have hline := hweakProd.hasWeakLineDerivOn
    ((0 : GKEK.Pos (d - 1)), EuclideanSpace.single 0 1)
  have hline' : TauCeti.HasWeakLineDerivOn volume
      ⟨Qq ×ˢ Qp, (bcZCubePoincareQq_open hd j c L).prod
        (bcZCubePoincareQp_open hd j c L)⟩
      (fun z => v (split.symm z)) (fun z => (Dv (split.symm z)) j)
      ((0 : GKEK.Pos (d - 1)), EuclideanSpace.single 0 1) := by
    convert hline using 1
    · rfl
    · funext z
      rw [ContinuousLinearMap.comp_apply, hdirCLM, innerSL_apply_apply,
        EuclideanSpace.inner_single_right]
      simp
  simpa [V, O, Qprod, Qq, Qp, split, hdir, EuclideanSpace.inner_single_right] using hline'

set_option linter.style.haveILetI false in
private theorem bcZCubePoincare_split_restrictedMeasurePreserving {d : ℕ}
    (hd : 0 < d) (j : Fin d) (c : GKEK.Pos d) (L : ℝ) (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < L / 2}) :
    MeasurePreserving (bcZCubePoincareSplit hd j).symm
      (volume.restrict (bcZCubePoincareQq hd j c L ×ˢ bcZCubePoincareQp hd j c L))
      (volume.restrict Q) := by
  letI instBcEqZCubePoincareProductMeasurable :
      MeasurableSpace (GKEK.Pos (d - 1) × GKEK.Pos 1) :=
        Measure.prod.measureSpace.toMeasurableSpace
  letI instBcEqZCubePoincareProductHaar :
      (volume : Measure (GKEK.Pos (d - 1) × GKEK.Pos 1)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure volume volume
  let split := bcZCubePoincareSplit hd j
  let Qprod := bcZCubePoincareQq hd j c L ×ˢ bcZCubePoincareQp hd j c L
  have hpre : split.symm ⁻¹' Q = Qprod := by
    ext z
    rw [hQ, ← bcZCubePoincare_split_preimage_cube hd j c L]
    change split (split.symm z) ∈ Qprod ↔ z ∈ Qprod
    rw [split.apply_symm_apply]
  let e : (GKEK.Pos (d - 1) × GKEK.Pos 1) ≃ᵐ GKEK.Pos d :=
    split.symm.toHomeomorph.toMeasurableEquiv
  have hrest := e.restrict_map volume Q
  have hMP : MeasurePreserving (split.symm) volume volume := by
    exact MeasureTheory.MeasurePreserving.symm split.toHomeomorph.toMeasurableEquiv
      (bc_z_cube_poincare_split_measurePreserving hd j)
  have hmap : Measure.map (split.symm) (volume.restrict Qprod) = volume.restrict Q := by
    calc
      Measure.map (split.symm) (volume.restrict Qprod) =
          Measure.map (split.symm) (volume.restrict (split.symm ⁻¹' Q)) := by rw [hpre]
      _ = (Measure.map (split.symm) volume).restrict Q := hrest.symm
      _ = volume.restrict Q := by rw [hMP.map_eq]
  exact ⟨e.measurable, by simpa [Qprod, split] using hmap⟩


private def bcZCubePoincareEdgeEquiv : GKEK.Pos 1 ≃L[ℝ] ℝ :=
  PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)

private theorem bcZCubePoincareEdgeEquiv_measurePreserving :
    MeasurePreserving bcZCubePoincareEdgeEquiv volume volume := by
  have h0 : MeasurePreserving (fun x : GKEK.Pos 1 => x.ofLp) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 1)
  have h1 : MeasurePreserving (fun f : Fin 1 → ℝ => f 0) volume volume :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have heq : bcZCubePoincareEdgeEquiv = fun x : GKEK.Pos 1 => x.ofLp 0 := by
    ext x
    rfl
  rw [heq]
  exact h1.comp h0

private theorem bcZCubePoincareEdge_preimage_Qp {d : ℕ} (hd : 0 < d) (j : Fin d)
    (c : GKEK.Pos d) (L : ℝ) :
    bcZCubePoincareEdgeEquiv.symm ⁻¹' bcZCubePoincareQp hd j c L =
      Set.Ioo (c j - L / 2) (c j + L / 2) := by
  ext t
  have hc : (bcZCubePoincareSplit hd j c).2 0 = c j :=
    bc_z_cube_poincare_split_coordinate hd j c
  constructor
  · intro ht
    have h0 := ht 0
    rw [hc] at h0
    simpa [bcZCubePoincareEdgeEquiv] using h0
  · intro ht i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [hc]
    simpa [bcZCubePoincareEdgeEquiv] using ht

private theorem bcZCubePoincareEdge_restrictedMeasurePreserving {d : ℕ} (hd : 0 < d)
    (j : Fin d) (c : GKEK.Pos d) (L : ℝ) :
    MeasurePreserving bcZCubePoincareEdgeEquiv.symm
      (volume.restrict (Set.Ioo (c j - L / 2) (c j + L / 2)))
      (volume.restrict (bcZCubePoincareQp hd j c L)) := by
  have hpre := bcZCubePoincareEdge_preimage_Qp hd j c L
  let e : ℝ ≃ᵐ GKEK.Pos 1 :=
    bcZCubePoincareEdgeEquiv.symm.toHomeomorph.toMeasurableEquiv
  have hrest := e.restrict_map volume (bcZCubePoincareQp hd j c L)
  have hMP : MeasurePreserving bcZCubePoincareEdgeEquiv.symm volume volume :=
    MeasureTheory.MeasurePreserving.symm
      bcZCubePoincareEdgeEquiv.toHomeomorph.toMeasurableEquiv
      bcZCubePoincareEdgeEquiv_measurePreserving
  have hmap : Measure.map bcZCubePoincareEdgeEquiv.symm
      (volume.restrict (Set.Ioo (c j - L / 2) (c j + L / 2))) =
      volume.restrict (bcZCubePoincareQp hd j c L) := by
    calc
      Measure.map bcZCubePoincareEdgeEquiv.symm
          (volume.restrict (Set.Ioo (c j - L / 2) (c j + L / 2))) =
          Measure.map bcZCubePoincareEdgeEquiv.symm
            (volume.restrict (bcZCubePoincareEdgeEquiv.symm ⁻¹'
              bcZCubePoincareQp hd j c L)) := by rw [hpre]
      _ = (Measure.map bcZCubePoincareEdgeEquiv.symm volume).restrict
            (bcZCubePoincareQp hd j c L) := hrest.symm
      _ = volume.restrict (bcZCubePoincareQp hd j c L) := by rw [hMP.map_eq]
  exact ⟨e.measurable, by simpa using hmap⟩

private theorem bcZCubePoincare_edge_lineWeak {a b : ℝ} (ha : IsOpen (Set.Ioo a b))
    (Qp : Set (GKEK.Pos 1)) (hQp : IsOpen Qp)
    (hMapsTo : MapsTo bcZCubePoincareEdgeEquiv.symm (Set.Ioo a b) Qp)
    (u : GKEK.Pos 1 → ℝ) (G : GKEK.Pos 1 → GKEK.Pos 1)
    (hweak : TauCeti.HasWeakFDerivOn volume ⟨Qp, hQp⟩ u
      (fun p => innerSL ℝ (G p))) :
    TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo a b, ha⟩
      (fun t => u (bcZCubePoincareEdgeEquiv.symm t))
      (fun t => (G (bcZCubePoincareEdgeEquiv.symm t)) 0) 1 := by
  let e := bcZCubePoincareEdgeEquiv.symm
  let O : Opens ℝ := ⟨Set.Ioo a b, ha⟩
  let V : Opens (GKEK.Pos 1) := ⟨Qp, hQp⟩
  have hMP : MeasurePreserving e volume volume :=
    MeasureTheory.MeasurePreserving.symm
      bcZCubePoincareEdgeEquiv.toHomeomorph.toMeasurableEquiv
      bcZCubePoincareEdgeEquiv_measurePreserving
  have hweak' := hweak.comp_continuousLinearEquiv (U := O) (V := V) e hMP
    (by simpa [O, V] using hMapsTo)
  have hedge : bcZCubePoincareEdgeEquiv = fun x : GKEK.Pos 1 => x.ofLp 0 := by
    ext x
    rfl
  have hdir0 : (e 1).ofLp 0 = 1 := by
    calc
      (e 1).ofLp 0 = bcZCubePoincareEdgeEquiv (e 1) :=
        (congrFun hedge (e 1)).symm
      _ = 1 := bcZCubePoincareEdgeEquiv.apply_symm_apply 1
  have hdir : (e : ℝ →L[ℝ] GKEK.Pos 1) 1 = EuclideanSpace.single 0 1 := by
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change (e 1).ofLp 0 = 1
    exact hdir0
  have hline := hweak'.hasWeakLineDerivOn (1 : ℝ)
  convert hline using 1
  · rfl
  · funext t
    rw [ContinuousLinearMap.comp_apply, hdir, innerSL_apply_apply,
      EuclideanSpace.inner_single_right]
    simp [e]

private theorem bcZCubePoincare_interval_pointwise {a b : ℝ} (hab : a < b)
    {u u' : ℝ → ℝ}
    (hu : MemLp u (2 : ℝ≥0∞) (volume.restrict (Ioo a b)))
    (hu' : MemLp u' (2 : ℝ≥0∞) (volume.restrict (Ioo a b)))
    (h : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u u' 1) :
    ∀ᵐ t ∂(volume.restrict (Ioo a b)),
      |u t - (b - a)⁻¹ * ∫ s in Ioo a b, u s| ≤ ∫ s in Ioo a b, |u' s| := by
  have hint : IntegrableOn u' (Ioo a b) := hu'.integrable (by norm_num)
  obtain ⟨w, hw, hae⟩ := h.exists_continuousOn_ae_eq hint
  have huInt : IntegrableOn u (Ioo a b) := hu.integrable (by norm_num)
  have hlen : volume.real (Ioo a b) = b - a := by simp [Measure.real, hab.le]
  have haeInt : ∫ s in Ioo a b, u s = ∫ s in Ioo a b, w s := integral_congr_ae hae
  have hdiff : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      |w t - w s| ≤ ∫ r in Ioo a b, |u' r| := by
    intro s hs t ht
    have hMIcc : ∫ r in Ioo a b, |u' r| = ∫ r in Icc a b, |u' r| := by
      exact integral_Icc_eq_integral_Ioo.symm
    rw [← h.integral_eq_sub hint hw hae hs ht, hMIcc]
    refine (intervalIntegral.norm_integral_le_integral_norm_uIoc (f := u') |>.trans ?_)
    apply setIntegral_mono_set
      ((integrableOn_Icc_iff_integrableOn_Ioo (f := |u'|) (a := a) (b := b)).2 hint.norm)
      (Filter.Eventually.of_forall fun _ => abs_nonneg _) (Filter.Eventually.of_forall ?_)
    intro r hr
    exact uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht) hr
  have hpt : ∀ t ∈ Icc a b,
      |w t - (b - a)⁻¹ * ∫ s in Ioo a b, u s| ≤ ∫ s in Ioo a b, |u' s| := by
    intro t ht
    have hconst : IntegrableOn (fun s : ℝ => w t) (Ioo a b) :=
      integrableOn_const measure_Ioo_lt_top.ne
    have hdiffInt : IntegrableOn (fun s : ℝ => w t - u s) (Ioo a b) := hconst.sub huInt
    have hdecomp : w t - (b - a)⁻¹ * ∫ s in Ioo a b, u s =
        (b - a)⁻¹ * ∫ s in Ioo a b, (w t - u s) := by
      rw [integral_sub hconst huInt, setIntegral_const, hlen, smul_eq_mul]
      field_simp
    rw [hdecomp, abs_mul, abs_of_pos (inv_pos.mpr (sub_pos.mpr hab))]
    calc (b - a)⁻¹ * |∫ s in Ioo a b, (w t - u s)|
        ≤ (b - a)⁻¹ * ∫ s in Ioo a b, |w t - u s| := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hi : |∫ s in Ioo a b, (w t - u s)| ≤ ∫ s in Ioo a b, |w t - u s| := by
            simpa only [Real.norm_eq_abs] using
              (norm_integral_le_integral_norm (μ := volume.restrict (Ioo a b))
                (f := fun s : ℝ => w t - u s))
          exact hi
      _ ≤ (b - a)⁻¹ * ∫ s in Ioo a b, (∫ r in Ioo a b, |u' r|) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hbound : ∀ᵐ s ∂(volume.restrict (Ioo a b)),
              |w t - u s| ≤ ∫ r in Ioo a b, |u' r| := by
            filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with s hs hsmeas
            rw [hs]
            exact hdiff s (Ioo_subset_Icc_self hsmeas) t ht
          have h1 : IntegrableOn (fun s : ℝ => |w t - u s|) (Ioo a b) := by
            change Integrable (fun s : ℝ => |w t - u s|) (volume.restrict (Ioo a b))
            simpa only [Real.norm_eq_abs] using hdiffInt.integrable.norm
          exact setIntegral_mono_ae_restrict h1 (integrableOn_const measure_Ioo_lt_top.ne) hbound
      _ = ∫ s in Ioo a b, |u' s| := by
          rw [setIntegral_const, hlen, smul_eq_mul]
          field_simp
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t htu htmem
  rw [htu]
  exact hpt t (Ioo_subset_Icc_self htmem)

private theorem bcZCubePoincare_interval_poincare {a b : ℝ} (hab : a < b)
    {u u' : ℝ → ℝ}
    (hu : MemLp u (2 : ℝ≥0∞) (volume.restrict (Ioo a b)))
    (hu' : MemLp u' (2 : ℝ≥0∞) (volume.restrict (Ioo a b)))
    (h : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u u' 1) :
    eLpNorm (fun t => u t - (b - a)⁻¹ * ∫ s in Ioo a b, u s) 2
      (volume.restrict (Ioo a b)) ≤ ENNReal.ofReal (b - a) * eLpNorm u' 2
        (volume.restrict (Ioo a b)) := by
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  let M : ℝ := ∫ s in Ioo a b, |u' s|
  have hMnonneg : 0 ≤ M := integral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => abs_nonneg _)
  have hpoint := bcZCubePoincare_interval_pointwise hab hu hu' h
  have hAESM : AEStronglyMeasurable
      (fun t => u t - (b - a)⁻¹ * ∫ s in Ioo a b, u s) μ := by
    exact hu.aestronglyMeasurable.sub aestronglyMeasurable_const
  have hbound : ∀ᵐ t ∂μ,
      ‖u t - (b - a)⁻¹ * ∫ s in Ioo a b, u s‖ ≤ M := by
    simpa only [Real.norm_eq_abs, M] using hpoint
  have hraw := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) hAESM hbound
  have hμ : μ Set.univ = ENNReal.ofReal (b - a) := by
    simp [μ, Real.volume_Ioo]
  have hInt : IntegrableOn u' (Ioo a b) := hu'.integrable (by norm_num)
  have hM : ENNReal.ofReal M = eLpNorm u' 1 μ := by
    calc ENNReal.ofReal M = ∫⁻ t, ‖u' t‖ₑ ∂μ := by
          simpa only [M, Real.norm_eq_abs] using
            (ofReal_integral_norm_eq_lintegral_eNorm (μ := μ) (f := u') hInt)
      _ = eLpNorm u' 1 μ := (eLpNorm_one_eq_lintegral_eNorm hu'.aestronglyMeasurable).symm
  have h12 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (p := (1 : ℝ≥0∞)) (q := (2 : ℝ≥0∞)) (by norm_num) hu'.aestronglyMeasurable
  have h12' : eLpNorm u' 1 μ ≤ eLpNorm u' 2 μ * μ Set.univ ^ (1 / 2 : ℝ) := by
    have htemp := h12
    norm_num [μ, ENNReal.toReal_ofNat] at htemp
    simpa [μ] using htemp
  have hMle : ENNReal.ofReal M ≤ eLpNorm u' 2 μ * (ENNReal.ofReal (b - a)) ^ (1 / 2 : ℝ) := by
    rw [hM]
    simpa [hμ] using h12' 
  rw [hμ] at hraw
  have hbase : ENNReal.ofReal (b - a) ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  calc eLpNorm (fun t => u t - (b - a)⁻¹ * ∫ s in Ioo a b, u s) 2 μ
      ≤ ENNReal.ofReal (b - a) ^ (1 / 2 : ℝ) * ENNReal.ofReal M := by
        simpa [μ, ENNReal.toReal_ofNat, one_div] using hraw
    _ ≤ ENNReal.ofReal (b - a) ^ (1 / 2 : ℝ) *
        (eLpNorm u' 2 μ * ENNReal.ofReal (b - a) ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hMle (by positivity)
    _ = ENNReal.ofReal (b - a) * eLpNorm u' 2 μ := by
      calc
        _ = eLpNorm u' 2 μ *
            (ENNReal.ofReal (b - a) ^ (1 / 2 : ℝ) *
              ENNReal.ofReal (b - a) ^ (1 / 2 : ℝ)) := by ac_rfl
        _ = eLpNorm u' 2 μ * ENNReal.ofReal (b - a) := by
          congr 1
          rw [← ENNReal.rpow_add _ _ hbase ENNReal.ofReal_ne_top]
          norm_num
        _ = ENNReal.ofReal (b - a) * eLpNorm u' 2 μ := mul_comm _ _


private theorem bcZCubePoincare_edge_slice_estimate {d : ℕ} (hd : 0 < d)
    (j : Fin d) (c : GKEK.Pos d) (L : ℝ) (hL : 0 < L)
    (u : GKEK.Pos 1 → ℝ) (G : GKEK.Pos 1 → GKEK.Pos 1)
    (hu : MemLp u (2 : ℝ≥0∞)
      (volume.restrict (bcZCubePoincareQp hd j c L)))
    (hG : MemLp G (2 : ℝ≥0∞)
      (volume.restrict (bcZCubePoincareQp hd j c L)))
    (hweak : TauCeti.HasWeakFDerivOn volume
      ⟨bcZCubePoincareQp hd j c L, bcZCubePoincareQp_open hd j c L⟩ u
      (fun p => innerSL ℝ (G p))) :
    eLpNorm (fun p => u p - (1 / L) *
      ∫ r in bcZCubePoincareQp hd j c L, u r ∂volume) 2
        (volume.restrict (bcZCubePoincareQp hd j c L)) ≤
      ENNReal.ofReal L * eLpNorm (fun p => (G p) 0) 2
        (volume.restrict (bcZCubePoincareQp hd j c L)) := by
  let a := c j - L / 2
  let b := c j + L / 2
  let e := bcZCubePoincareEdgeEquiv.symm
  let ν : Measure ℝ := volume.restrict (Set.Ioo a b)
  let μp : Measure (GKEK.Pos 1) := volume.restrict (bcZCubePoincareQp hd j c L)
  have hside : b - a = L := by dsimp [a, b]; ring
  have hMP : MeasurePreserving e ν μp := by
    simpa [e, ν, μp, a, b] using
      bcZCubePoincareEdge_restrictedMeasurePreserving hd j c L
  have hMap : MapsTo e (Set.Ioo a b) (bcZCubePoincareQp hd j c L) := by
    intro t ht
    change t ∈ e ⁻¹' bcZCubePoincareQp hd j c L
    rw [bcZCubePoincareEdge_preimage_Qp hd j c L]
    exact ht
  have hline : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩
      (fun t => u (e t)) (fun t => (G (e t)) 0) 1 :=
    bcZCubePoincare_edge_lineWeak isOpen_Ioo _
      (bcZCubePoincareQp_open hd j c L) hMap u G hweak
  have huR : MemLp (fun t => u (e t)) (2 : ℝ≥0∞) ν :=
    hu.comp_measurePreserving hMP
  have hGR : MemLp (fun t => (G (e t)) 0) (2 : ℝ≥0∞) ν := by
    have hGcomp : MemLp (G ∘ e) (2 : ℝ≥0∞) ν :=
      hG.comp_measurePreserving hMP
    apply hGcomp.norm.mono'
    · exact ((continuous_apply 0).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin 1 => ℝ))).comp_aestronglyMeasurable
        hGcomp.aestronglyMeasurable
    · filter_upwards [] with t
      simpa only [Real.norm_eq_abs, Function.comp_apply] using
        PiLp.norm_apply_le (G (e t)) 0
  have hinterval := bcZCubePoincare_interval_poincare (a := a) (b := b)
    (by linarith [hside, hL]) huR hGR hline
  have hInt : ∫ t, u (e t) ∂ν = ∫ p, u p ∂μp := by
    exact hMP.integral_comp e.toHomeomorph.measurableEmbedding u
  have hmean : (b - a)⁻¹ * ∫ t in Set.Ioo a b, u (e t) ∂volume =
      (1 / L) * ∫ p in bcZCubePoincareQp hd j c L, u p ∂volume := by
    change (b - a)⁻¹ * ∫ t, u (e t) ∂ν =
      (1 / L) * ∫ p, u p ∂μp
    rw [hInt, hside]
    ring
  have hAESM : AEStronglyMeasurable
      (fun p => u p - (1 / L) * ∫ r in bcZCubePoincareQp hd j c L, u r ∂volume) μp :=
    hu.aestronglyMeasurable.sub aestronglyMeasurable_const
  have hGcoord : MemLp (fun p => (G p) 0) (2 : ℝ≥0∞) μp := by
    apply hG.norm.mono'
    · exact ((continuous_apply 0).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin 1 => ℝ))).comp_aestronglyMeasurable
        hG.aestronglyMeasurable
    · filter_upwards [] with p
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (G p) 0
  have hAESMG : AEStronglyMeasurable (fun p => (G p) 0) μp := hGcoord.aestronglyMeasurable
  have hnormU := eLpNorm_comp_measurePreserving (p := (2 : ℝ≥0∞)) hAESM hMP
  have hnormG := eLpNorm_comp_measurePreserving (p := (2 : ℝ≥0∞)) hAESMG hMP
  calc eLpNorm (fun p => u p - (1 / L) *
      ∫ r in bcZCubePoincareQp hd j c L, u r ∂volume) 2 μp
      = eLpNorm (fun t => u (e t) - (1 / L) *
          ∫ r in bcZCubePoincareQp hd j c L, u r ∂volume) 2 ν := hnormU.symm
    _ = eLpNorm (fun t => u (e t) - (b - a)⁻¹ *
          ∫ r in Set.Ioo a b, u (e r) ∂volume) 2 ν := by rw [hmean]
    _ ≤ ENNReal.ofReal (b - a) * eLpNorm (fun t => (G (e t)) 0) 2 ν := hinterval
    _ = ENNReal.ofReal L * eLpNorm (fun p => (G p) 0) 2 μp := by
      rw [hside]
      change ENNReal.ofReal L *
        eLpNorm ((fun p => (G p) 0) ∘ e) 2 ν =
        ENNReal.ofReal L * eLpNorm (fun p => (G p) 0) 2 μp
      rw [hnormG]

set_option linter.style.haveILetI false in
private theorem bcZCubePoincare_ae_chart_slice_bound {d : ℕ} (hd : 0 < d)
    (j : Fin d) (c : GKEK.Pos d) (L : ℝ) (hL : 0 < L)
    (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < L / 2})
    (hQ_open : IsOpen Q) (v : GKEK.Pos d → ℝ) (Dv : GKEK.Pos d → GKEK.Pos d)
    (hv : MemLp v (2 : ℝ≥0∞) (volume.restrict Q))
    (hDv : MemLp Dv (2 : ℝ≥0∞) (volume.restrict Q))
    (hweak : TauCeti.HasWeakFDerivOn volume ⟨Q, hQ_open⟩ v
      (fun x => innerSL ℝ (Dv x))) :
    ∀ᵐ q ∂(volume.restrict (bcZCubePoincareQq hd j c L)),
      eLpNorm (fun p => v ((bcZCubePoincareSplit hd j).symm (q, p)) -
        (1 / L) * ∫ r in bcZCubePoincareQp hd j c L,
          v ((bcZCubePoincareSplit hd j).symm (q, r)) ∂volume) 2
          (volume.restrict (bcZCubePoincareQp hd j c L)) ≤
        ENNReal.ofReal L * eLpNorm (fun p => (Dv ((bcZCubePoincareSplit hd j).symm
          (q, p))) j) 2 (volume.restrict (bcZCubePoincareQp hd j c L)) := by
  let Qq := bcZCubePoincareQq hd j c L
  let Qp := bcZCubePoincareQp hd j c L
  let Qprod := Qq ×ˢ Qp
  letI instBcEqZCubePoincareChartProductMeasurable :
      MeasurableSpace (GKEK.Pos (d - 1) × GKEK.Pos 1) :=
        Measure.prod.measureSpace.toMeasurableSpace
  letI instBcEqZCubePoincareChartProductHaar :
      (volume : Measure (GKEK.Pos (d - 1) × GKEK.Pos 1)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure volume volume
  let coordEmbed : GKEK.Pos d →L[ℝ] GKEK.Pos 1 :=
    bcZCubePoincareEdgeEquiv.symm.toContinuousLinearMap.comp (EuclideanSpace.proj j)
  let u : GKEK.Pos (d - 1) × GKEK.Pos 1 → ℝ :=
    fun z => v ((bcZCubePoincareSplit hd j).symm z)
  let G : GKEK.Pos (d - 1) × GKEK.Pos 1 → GKEK.Pos 1 :=
    fun z => coordEmbed (Dv ((bcZCubePoincareSplit hd j).symm z))
  let μ : Measure (GKEK.Pos (d - 1) × GKEK.Pos 1) := volume.restrict Qprod
  have hcoordEmbed (x : GKEK.Pos d) : (coordEmbed x) 0 = x j := by
    change bcZCubePoincareEdgeEquiv
      (bcZCubePoincareEdgeEquiv.symm (EuclideanSpace.proj j x)) = x j
    rw [EuclideanSpace.coe_proj, bcZCubePoincareEdgeEquiv.apply_symm_apply]
  have hMP := bcZCubePoincare_split_restrictedMeasurePreserving hd j c L Q hQ
  have hu : MemLp u (2 : ℝ≥0∞) μ := by
    exact hv.comp_measurePreserving hMP
  have hDvChart : MemLp (fun z => Dv ((bcZCubePoincareSplit hd j).symm z))
      (2 : ℝ≥0∞) μ :=
    hDv.comp_measurePreserving hMP
  have hG : MemLp G (2 : ℝ≥0∞) μ := by
    change MemLp (fun z => coordEmbed (Dv ((bcZCubePoincareSplit hd j).symm z)))
      (2 : ℝ≥0∞) μ
    exact hDvChart.continuousLinearMap_comp coordEmbed
  have hline := bcZCubePoincare_split_lineWeak hd c L Q hQ hQ_open v Dv hweak j
  have hweakProd : ∀ k : Fin 1,
      TauCeti.HasWeakLineDerivOn volume
        ⟨Qq ×ˢ Qp, (bcZCubePoincareQq_open hd j c L).prod
          (bcZCubePoincareQp_open hd j c L)⟩ u
        (fun z => inner ℝ (G z) (EuclideanSpace.single k 1))
        ((0 : GKEK.Pos (d - 1)), EuclideanSpace.single k 1) := by
    intro k
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    convert hline using 1
    funext z
    simp [G, hcoordEmbed, EuclideanSpace.inner_single_right]
  have hSlices := bc_z_sobolev_slices_prod Qq Qp
    (bcZCubePoincareQq_open hd j c L) (bcZCubePoincareQp_open hd j c L)
    (bcZCubePoincareQq_bounded hd j c L) (bcZCubePoincareQp_bounded hd j c L)
    u G hu hG hweakProd
  filter_upwards [hSlices] with q hq
  let uq : GKEK.Pos 1 → ℝ := fun p => u (q, p)
  let Gq : GKEK.Pos 1 → GKEK.Pos 1 := fun p => G (q, p)
  have hbound := bcZCubePoincare_edge_slice_estimate hd j c L hL uq Gq
    (by simpa [uq] using hq.1) (by simpa [Gq] using hq.2.1)
    (by simpa [uq, Gq] using hq.2.2)
  simpa [uq, Gq, u, G, coordEmbed, Qq, Qp, EuclideanSpace.coe_proj,
    bcZCubePoincareEdgeEquiv] using hbound

private theorem bcZCubePoincare_line_average_chart {d : ℕ} (hd : 0 < d)
    (j : Fin d) (c : GKEK.Pos d) (L : ℝ) (v : GKEK.Pos d → ℝ)
    (x : GKEK.Pos d) :
    ∫ t in Set.Ioo (c j - L / 2) (c j + L / 2),
      v (x + (t - x j) • EuclideanSpace.single j 1) ∂volume =
    ∫ p in bcZCubePoincareQp hd j c L,
      v ((bcZCubePoincareSplit hd j).symm ((bcZCubePoincareSplit hd j x).1, p))
        ∂volume := by
  let split := bcZCubePoincareSplit hd j
  let e := bcZCubePoincareEdgeEquiv.symm
  let I := Set.Ioo (c j - L / 2) (c j + L / 2)
  let Qp := bcZCubePoincareQp hd j c L
  let ν : Measure ℝ := volume.restrict I
  let μp : Measure (GKEK.Pos 1) := volume.restrict Qp
  have hMP : MeasurePreserving e ν μp := by
    simpa [e, ν, μp, I, Qp] using
      bcZCubePoincareEdge_restrictedMeasurePreserving hd j c L
  have hxj : (split x).2 0 = x j := by
    exact bc_z_cube_poincare_split_coordinate hd j x
  have hedge : (e : ℝ → GKEK.Pos 1) = fun t => EuclideanSpace.single 0 t := by
    ext t i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change (bcZCubePoincareEdgeEquiv (e t)) = t
    exact bcZCubePoincareEdgeEquiv.apply_symm_apply t
  have hlinePoint (t : ℝ) :
      x + (t - x j) • EuclideanSpace.single j 1 = split.symm ((split x).1, e t) := by
    apply split.injective
    rw [split.apply_symm_apply]
    rw [map_add, map_smul, bc_z_cube_poincare_split_single]
    apply Prod.ext
    · simp
    · ext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      change (split x).2 0 + (t - x j) * 1 = (e t) 0
      rw [hxj, hedge]
      simp
  let f : GKEK.Pos 1 → ℝ := fun p => v (split.symm ((split x).1, p))
  have hfun : (fun t => v (x + (t - x j) • EuclideanSpace.single j 1)) =
      fun t => f (e t) := by
    funext t
    congr 1
    exact hlinePoint t
  change ∫ t, v (x + (t - x j) • EuclideanSpace.single j 1) ∂ν = ∫ p, f p ∂μp
  rw [hfun]
  exact hMP.integral_comp e.toHomeomorph.measurableEmbedding f

private theorem bcZCubePoincare_eLpNorm_sq {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [TopologicalSpace E] [ContinuousENorm E]
    {μ : Measure α} (f : α → E) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (2 : ℝ≥0∞) μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
  simpa using (eLpNorm_nnreal_pow_eq_lintegral (f := f) (p := 2) (by norm_num) hf)

private theorem bcZCubePoincare_eLpNorm_sq_prod {α β E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E]
    [TopologicalSpace E] [ContinuousENorm E]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    (f : α × β → E) (hf : AEStronglyMeasurable f (μ.prod ν)) :
    eLpNorm f (2 : ℝ≥0∞) (μ.prod ν) ^ 2 =
      ∫⁻ x, eLpNorm (fun y => f (x, y)) (2 : ℝ≥0∞) ν ^ 2 ∂μ := by
  rw [bcZCubePoincare_eLpNorm_sq f hf,
    lintegral_prod _ (hf.eNorm.pow_const (2 : ℝ))]
  apply lintegral_congr_ae
  filter_upwards [hf.prodMk_left] with x hx
  exact (bcZCubePoincare_eLpNorm_sq (fun y => f (x, y)) hx).symm

-- Cauchy--Schwarz on each one-dimensional factor makes normalized averaging an L²
-- contraction. This is the scalar input for product tensorization.
private theorem bcZCubePoincare_average_contraction {β : Type*} [MeasurableSpace β]
    {ν : Measure β} [IsFiniteMeasure ν] (hν : 0 < ν.real Set.univ) (f : β → ℝ)
    (hf : MemLp f (2 : ℝ≥0∞) ν) :
    eLpNorm (fun _ : β => (ν.real Set.univ)⁻¹ * ∫ y, f y ∂ν) 2 ν ≤
      eLpNorm f 2 ν := by
  have hν0 : ν Set.univ ≠ 0 := by
    by_contra h
    change 0 < (ν Set.univ).toReal at hν
    simp [h] at hν
  have hνr : ν.real Set.univ ≠ 0 := hν.ne'
  have hνne : ν ≠ 0 := by
    intro h
    exact hν0 (by simp [h])
  have hsquare : Integrable (fun y => |f y| ^ 2) ν := by
    simpa [Real.norm_eq_abs] using hf.integrable_sq
  have hf' : MemLp f (ENNReal.ofReal (2 : ℝ)) ν := by simpa using hf
  have hconst : MemLp (fun _ : β => (1 : ℝ)) (ENNReal.ofReal (2 : ℝ)) ν := by
    simpa using (memLp_const (μ := ν) (p := ENNReal.ofReal (2 : ℝ)) (1 : ℝ))
  have hcs := integral_mul_norm_le_Lp_mul_Lq
    (p := 2) (q := 2)
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
    hf' hconst
  have hcs' : ∫ y, |f y| ∂ν ≤
      (∫ y, |f y| ^ 2 ∂ν) ^ (1 / 2 : ℝ) *
        (ν.real Set.univ) ^ (1 / 2 : ℝ) := by
    simpa [Real.norm_eq_abs, Real.rpow_two, Measure.real] using hcs
  have hnorm : |∫ y, f y ∂ν| ≤ ∫ y, |f y| ∂ν := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm f
  have hc : |(ν.real Set.univ)⁻¹ * ∫ y, f y ∂ν| *
      (ν.real Set.univ) ^ (1 / 2 : ℝ) ≤
      (∫ y, |f y| ^ 2 ∂ν) ^ (1 / 2 : ℝ) := by
    have hsqrt : 0 < (ν.real Set.univ) ^ (1 / 2 : ℝ) :=
      Real.rpow_pos_of_pos hν _
    have hI := hnorm.trans hcs'
    have hpow : (ν.real Set.univ) ^ (1 / 2 : ℝ) *
        (ν.real Set.univ) ^ (1 / 2 : ℝ) = ν.real Set.univ := by
      rw [← Real.rpow_add hν]
      norm_num
    have hIdiv := mul_le_mul_of_nonneg_right hI (inv_nonneg.mpr hsqrt.le)
    calc
      _ = |∫ y, f y ∂ν| * ((ν.real Set.univ) ^ (1 / 2 : ℝ))⁻¹ := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hν)]
        field_simp [ne_of_gt hν, ne_of_gt hsqrt]
        rw [pow_two, hpow]
        ring
      _ ≤ ((∫ y, |f y| ^ 2 ∂ν) ^ (1 / 2 : ℝ) *
          (ν.real Set.univ) ^ (1 / 2 : ℝ)) *
            ((ν.real Set.univ) ^ (1 / 2 : ℝ))⁻¹ := by
        simpa [mul_assoc, hsqrt.ne'] using hIdiv
      _ = (∫ y, |f y| ^ 2 ∂ν) ^ (1 / 2 : ℝ) := by
        field_simp [ne_of_gt hsqrt]
  have hmass : ENNReal.ofReal (ν.real Set.univ) = ν Set.univ := by
    simp [Measure.real, measure_ne_top ν Set.univ]
  have hmassPow : (ν Set.univ) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal ((ν.real Set.univ) ^ (1 / 2 : ℝ)) := by
    rw [← hmass, ENNReal.ofReal_rpow_of_nonneg hν.le (by norm_num)]
  have hconstNorm := eLpNorm_const
    ((ν.real Set.univ)⁻¹ * ∫ y, f y ∂ν)
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) hνne
  have hconstNorm' : eLpNorm
      (fun _ : β => (ν.real Set.univ)⁻¹ * ∫ y, f y ∂ν) 2 ν =
      ENNReal.ofReal (|(ν.real Set.univ)⁻¹ * ∫ y, f y ∂ν| *
        (ν.real Set.univ) ^ (1 / 2 : ℝ)) := by
    rw [hconstNorm, show ENNReal.toReal (2 : ℝ≥0∞) = (2 : ℝ) from by norm_num,
      Real.eNorm_eq_ofReal_abs, hmassPow,
      ← ENNReal.ofReal_mul (abs_nonneg _), ← Real.sqrt_eq_rpow]
  rw [hconstNorm']
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top]
  apply ENNReal.ofReal_le_ofReal
  simpa [Real.norm_eq_abs, Real.sqrt_eq_rpow] using hc

-- This combines the L² square identity with Tonelli in both product variables.
-- The product lintegral rearrangements exceed Lean's default heartbeat budget.
set_option maxHeartbeats 400000 in
private theorem bcZCubePoincare_prod_slice_bound {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [SFinite μ] [SFinite ν]
    (f g : α × β → ℝ) (H : α → ℝ) (K : ℝ≥0∞) (hK : K ≠ ∞)
    (hf : AEStronglyMeasurable f (μ.prod ν))
    (hg : MemLp g (2 : ℝ≥0∞) (μ.prod ν))
    (hH : AEStronglyMeasurable H μ)
    (hbound : ∀ᵐ x ∂μ,
      eLpNorm (fun y => f (x, y) - H x) (2 : ℝ≥0∞) ν ≤
        K * eLpNorm (fun y => g (x, y)) (2 : ℝ≥0∞) ν) :
    eLpNorm (fun z => f z - H z.1) (2 : ℝ≥0∞) (μ.prod ν) ≤
      K * eLpNorm g (2 : ℝ≥0∞) (μ.prod ν) := by
  let F : α × β → ℝ := fun z => f z - H z.1
  have hF : AEStronglyMeasurable F (μ.prod ν) := by
    exact hf.sub hH.comp_fst
  have hsq : eLpNorm F (2 : ℝ≥0∞) (μ.prod ν) ^ 2 ≤
      (K * eLpNorm g (2 : ℝ≥0∞) (μ.prod ν)) ^ 2 := by
    calc
      eLpNorm F (2 : ℝ≥0∞) (μ.prod ν) ^ 2 =
          ∫⁻ x, eLpNorm (fun y => F (x, y)) (2 : ℝ≥0∞) ν ^ 2 ∂μ :=
            bcZCubePoincare_eLpNorm_sq_prod F hF
      _ ≤ ∫⁻ x, (K * eLpNorm (fun y => g (x, y))
          (2 : ℝ≥0∞) ν) ^ 2 ∂μ := by
            apply lintegral_mono_ae
            filter_upwards [hbound] with x hx
            dsimp [F]
            gcongr
      _ = K ^ 2 * (eLpNorm g (2 : ℝ≥0∞) (μ.prod ν) ^ 2) := by
            rw [show (fun x => (K * eLpNorm (fun y => g (x, y))
              (2 : ℝ≥0∞) ν) ^ 2) = fun x => K ^ 2 *
                eLpNorm (fun y => g (x, y)) (2 : ℝ≥0∞) ν ^ 2 by
                  funext x
                  rw [mul_pow]]
            rw [lintegral_const_mul' (K ^ 2)
              (fun x => eLpNorm (fun y => g (x, y)) (2 : ℝ≥0∞) ν ^ 2)
              (by simpa [pow_two] using ENNReal.mul_ne_top hK hK),
              ← bcZCubePoincare_eLpNorm_sq_prod g
              hg.aestronglyMeasurable]
      _ = (K * eLpNorm g (2 : ℝ≥0∞) (μ.prod ν)) ^ 2 := by rw [mul_pow]
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : 0 < (2 : ℝ))).mp
  simpa [F, ENNReal.rpow_natCast] using hsq

-- Fubini lifts the scalar L² contraction of normalized averaging to product measures.
-- The product L² identity and Fubini rearrangement exceed the default heartbeat budget.
set_option maxHeartbeats 400000 in
private theorem bcZCubePoincare_prod_average_contraction {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [SFinite μ] [SFinite ν] [IsFiniteMeasure ν]
    (hν : 0 < ν.real Set.univ) (f : α × β → ℝ)
    (hf : MemLp f (2 : ℝ≥0∞) (μ.prod ν)) :
    eLpNorm (fun z => (ν.real Set.univ)⁻¹ * ∫ y, f (z.1, y) ∂ν)
      (2 : ℝ≥0∞) (μ.prod ν) ≤ eLpNorm f (2 : ℝ≥0∞) (μ.prod ν) := by
  let H : α → ℝ := fun x => -(ν.real Set.univ)⁻¹ * ∫ y, f (x, y) ∂ν
  have hH : AEStronglyMeasurable H μ := by
    have hInt := hf.aestronglyMeasurable.integral_prod_right'
    dsimp [H]
    exact hInt.const_mul (-(ν.real Set.univ)⁻¹)
  have hsquare : Integrable (fun z => f z ^ 2) (μ.prod ν) := hf.integrable_sq
  have hSlicesSq := (integrable_prod_iff hsquare.aestronglyMeasurable).mp hsquare
  have hSlicesAesm : ∀ᵐ x ∂μ,
      AEStronglyMeasurable (fun y => f (x, y)) ν := hf.aestronglyMeasurable.prodMk_left
  have hSlices : ∀ᵐ x ∂μ, MemLp (fun y => f (x, y)) (2 : ℝ≥0∞) ν := by
    filter_upwards [hSlicesSq.1, hSlicesAesm] with x hxSq hxMeas
    apply (memLp_two_iff_integrable_sq hxMeas).2
    simpa using hxSq
  have hbound : ∀ᵐ x ∂μ,
      eLpNorm (fun _ : β => (0 : ℝ) - H x) (2 : ℝ≥0∞) ν ≤
        1 * eLpNorm (fun y => f (x, y)) (2 : ℝ≥0∞) ν := by
    filter_upwards [hSlices] with x hx
    have h := bcZCubePoincare_average_contraction hν (fun y => f (x, y)) hx
    simpa [H, eLpNorm_neg] using h
  have hK : (1 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hglobal := bcZCubePoincare_prod_slice_bound
    (fun _ : α × β => (0 : ℝ)) f H 1 hK aestronglyMeasurable_const hf hH hbound
  have hcongr : (fun z => (fun _ : α × β => (0 : ℝ)) z - H z.1) =
      (fun z => (ν.real Set.univ)⁻¹ * ∫ y, f (z.1, y) ∂ν) := by
    funext z
    simp [H]
  rw [hcongr] at hglobal
  simpa using hglobal

private theorem bcZCubePoincare_eLpNorm_vector_sq {d : ℕ} {α : Type*}
    [MeasurableSpace α] {μ : Measure α} (f : α → GKEK.Pos d)
    (hf : MemLp f (2 : ℝ≥0∞) μ) :
    eLpNorm f (2 : ℝ≥0∞) μ ^ 2 =
      ∑ j : Fin d, eLpNorm (fun x => (f x) j) (2 : ℝ≥0∞) μ ^ 2 := by
  have hcoord : ∀ j : Fin d, MemLp (fun x => (f x) j) (2 : ℝ≥0∞) μ := by
    intro j
    change MemLp (fun x => (EuclideanSpace.proj (𝕜 := ℝ) j) (f x))
      (2 : ℝ≥0∞) μ
    exact hf.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) j)
  have hform {g : α → GKEK.Pos d} (hg : MemLp g (2 : ℝ≥0∞) μ) :
      eLpNorm g (2 : ℝ≥0∞) μ ^ 2 =
        ENNReal.ofReal (∫ x, ‖g x‖ ^ 2 ∂μ) := by
    have hsqrt : 0 ≤ ∫ x, ‖g x‖ ^ 2 ∂μ :=
      integral_nonneg_of_ae (Filter.Eventually.of_forall fun x => sq_nonneg ‖g x‖)
    have hLpForm : eLpNorm g (2 : ℝ≥0∞) μ =
        ENNReal.ofReal (Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ)) := by
      rw [hg.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top]
      congr 1
      norm_num [Real.sqrt_eq_rpow]
    rw [hLpForm]
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2]
    congr 1
    exact Real.sq_sqrt hsqrt
  have hcoordform (j : Fin d) :
      eLpNorm (fun x => (f x) j) (2 : ℝ≥0∞) μ ^ 2 =
        ENNReal.ofReal (∫ x, ((f x) j) ^ 2 ∂μ) := by
    have hsqrt : 0 ≤ ∫ x, |(f x) j| ^ 2 ∂μ :=
      integral_nonneg_of_ae (Filter.Eventually.of_forall fun x => sq_nonneg _)
    have hLpForm : eLpNorm (fun x => (f x) j) (2 : ℝ≥0∞) μ =
        ENNReal.ofReal (Real.sqrt (∫ x, |(f x) j| ^ 2 ∂μ)) := by
      rw [(hcoord j).eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top]
      congr 1
      norm_num [Real.sqrt_eq_rpow, Real.norm_eq_abs]
    rw [hLpForm]
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2]
    congr 1
    simpa only [sq_abs] using Real.sq_sqrt hsqrt
  have hintCoord : ∀ j : Fin d, Integrable (fun x => ((f x) j) ^ 2) μ := by
    intro j
    exact (memLp_two_iff_integrable_sq (hcoord j).aestronglyMeasurable).mp (hcoord j)
  have hnormSum : ∫ x, ‖f x‖ ^ 2 ∂μ =
      ∑ j : Fin d, ∫ x, ((f x) j) ^ 2 ∂μ := by
    calc
      _ = ∫ x, ∑ j : Fin d, ((f x) j) ^ 2 ∂μ := by
        congr 1
        funext x
        exact EuclideanSpace.real_norm_sq_eq (f x)
      _ = ∑ j : Fin d, ∫ x, ((f x) j) ^ 2 ∂μ :=
        integral_finsetSum Finset.univ (fun j hj => hintCoord j)
  calc
    eLpNorm f (2 : ℝ≥0∞) μ ^ 2 = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := hform hf
    _ = ENNReal.ofReal (∑ j : Fin d, ∫ x, ((f x) j) ^ 2 ∂μ) := by rw [hnormSum]
    _ = ∑ j : Fin d, eLpNorm (fun x => (f x) j) (2 : ℝ≥0∞) μ ^ 2 := by
      rw [ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
        (f := fun j => ∫ x, ((f x) j) ^ 2 ∂μ) (by
          intro j hj
          exact integral_nonneg_of_ae
            (Filter.Eventually.of_forall fun x => sq_nonneg _))]
      simp_rw [← hcoordform]

set_option linter.style.haveILetI false in
private theorem bcZCubePoincare_coordinate_bound {d : ℕ} (hd : 0 < d)
    (j : Fin d) (c : GKEK.Pos d) (L : ℝ) (hL : 0 < L)
    (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < L / 2})
    (hQ_open : IsOpen Q) (v : GKEK.Pos d → ℝ) (Dv : GKEK.Pos d → GKEK.Pos d)
    (hv : MemLp v (2 : ℝ≥0∞) (volume.restrict Q))
    (hDv : MemLp Dv (2 : ℝ≥0∞) (volume.restrict Q))
    (hweak : TauCeti.HasWeakFDerivOn volume ⟨Q, hQ_open⟩ v
      (fun x => innerSL ℝ (Dv x))) :
    eLpNorm (fun x => v x - (1 / L) *
      ∫ t in Set.Ioo (c j - L / 2) (c j + L / 2),
        v (x + (t - x j) • EuclideanSpace.single j 1) ∂volume) 2
        (volume.restrict Q) ≤
      ENNReal.ofReal L * eLpNorm (fun x => (Dv x) j) 2 (volume.restrict Q) := by
  let Qq := bcZCubePoincareQq hd j c L
  let Qp := bcZCubePoincareQp hd j c L
  let Qprod := Qq ×ˢ Qp
  let μq : Measure (GKEK.Pos (d - 1)) := volume.restrict Qq
  let μp : Measure (GKEK.Pos 1) := volume.restrict Qp
  let μprod : Measure (GKEK.Pos (d - 1) × GKEK.Pos 1) := μq.prod μp
  letI instBcEqZCubePoincareCoordinateProductMeasurable :
      MeasurableSpace (GKEK.Pos (d - 1) × GKEK.Pos 1) :=
        Measure.prod.measureSpace.toMeasurableSpace
  letI instBcEqZCubePoincareCoordinateProductHaar :
      (volume : Measure (GKEK.Pos (d - 1) × GKEK.Pos 1)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure volume volume
  have hprodMeasure : μprod = volume.restrict Qprod := by
    dsimp [μprod, μq, μp, Qprod, Qq, Qp]
    rw [Measure.prod_restrict, Measure.volume_eq_prod]
  let u : GKEK.Pos (d - 1) × GKEK.Pos 1 → ℝ :=
    fun z => v ((bcZCubePoincareSplit hd j).symm z)
  let g : GKEK.Pos (d - 1) × GKEK.Pos 1 → ℝ :=
    fun z => (Dv ((bcZCubePoincareSplit hd j).symm z)) j
  let H : GKEK.Pos (d - 1) → ℝ := fun q =>
    (1 / L) * ∫ p, u (q, p) ∂μp
  have hMP : MeasurePreserving (bcZCubePoincareSplit hd j).symm μprod
      (volume.restrict Q) := by
    rw [hprodMeasure]
    exact bcZCubePoincare_split_restrictedMeasurePreserving hd j c L Q hQ
  have hu : MemLp u (2 : ℝ≥0∞) μprod := by
    exact hv.comp_measurePreserving hMP
  have hDvChart : MemLp (fun z => Dv ((bcZCubePoincareSplit hd j).symm z))
      (2 : ℝ≥0∞) μprod := hDv.comp_measurePreserving hMP
  have hg : MemLp g (2 : ℝ≥0∞) μprod := by
    change MemLp (fun z => (EuclideanSpace.proj (𝕜 := ℝ) j :
      GKEK.Pos d →L[ℝ] ℝ)
      (Dv ((bcZCubePoincareSplit hd j).symm z))) (2 : ℝ≥0∞) μprod
    exact hDvChart.continuousLinearMap_comp
      (EuclideanSpace.proj (𝕜 := ℝ) j : GKEK.Pos d →L[ℝ] ℝ)
  have hSlice := bcZCubePoincare_ae_chart_slice_bound hd j c L hL Q hQ hQ_open
    v Dv hv hDv hweak
  have hH : AEStronglyMeasurable H μq := by
    have hInt := hu.aestronglyMeasurable.integral_prod_right'
    dsimp [H]
    exact hInt.const_mul (1 / L)
  have hbound : ∀ᵐ q ∂μq,
      eLpNorm (fun p => u (q, p) - H q) (2 : ℝ≥0∞) μp ≤
        ENNReal.ofReal L * eLpNorm (fun p => g (q, p)) (2 : ℝ≥0∞) μp := by
    simpa [μq, μp, Qq, Qp, u, g, H] using hSlice
  have hProdBound := bcZCubePoincare_prod_slice_bound u g H (ENNReal.ofReal L)
    ENNReal.ofReal_ne_top hu.aestronglyMeasurable hg hH hbound
  have hMPsym : MeasurePreserving (bcZCubePoincareSplit hd j)
      (volume.restrict Q) μprod := by
    refine ⟨(bcZCubePoincareSplit hd j).continuous.measurable, ?_⟩
    rw [← hMP.map_eq]
    rw [Measure.map_map (bcZCubePoincareSplit hd j).continuous.measurable
      (bcZCubePoincareSplit hd j).symm.continuous.measurable]
    simp
  let F : GKEK.Pos (d - 1) × GKEK.Pos 1 → ℝ := fun z => u z - H z.1
  have hF : AEStronglyMeasurable F μprod := by
    exact hu.aestronglyMeasurable.sub hH.comp_fst
  let E : GKEK.Pos d → ℝ := fun x => (1 / L) *
    ∫ t in Set.Ioo (c j - L / 2) (c j + L / 2),
      v (x + (t - x j) • EuclideanSpace.single j 1) ∂volume
  have hMean (x : GKEK.Pos d) : E x = H ((bcZCubePoincareSplit hd j x).1) := by
    dsimp [E, H, u, μp, Qp]
    rw [bcZCubePoincare_line_average_chart hd j c L v x]
  have hFcompEq : (fun x => F (bcZCubePoincareSplit hd j x)) =
      fun x => v x - E x := by
    funext x
    change v ((bcZCubePoincareSplit hd j).symm (bcZCubePoincareSplit hd j x)) -
      H (bcZCubePoincareSplit hd j x).1 = v x - E x
    rw [(bcZCubePoincareSplit hd j).symm_apply_apply, ← hMean]
  have hDiffAesm : AEStronglyMeasurable (fun x => v x - E x) (volume.restrict Q) := by
    have h : AEStronglyMeasurable (fun x => F (bcZCubePoincareSplit hd j x))
        (volume.restrict Q) := by
      change AEStronglyMeasurable (F ∘ (bcZCubePoincareSplit hd j)) (volume.restrict Q)
      exact hF.comp_measurePreserving hMPsym
    rw [hFcompEq] at h
    exact h
  have hnorm := eLpNorm_comp_measurePreserving (p := (2 : ℝ≥0∞))
    hDiffAesm hMP
  have hFcomp : (fun x => v x - E x) ∘ (bcZCubePoincareSplit hd j).symm = F := by
    funext z
    change v ((bcZCubePoincareSplit hd j).symm z) -
      E ((bcZCubePoincareSplit hd j).symm z) = F z
    rw [hMean, (bcZCubePoincareSplit hd j).apply_symm_apply]
  have hnormEq : eLpNorm (fun x => v x - E x) 2 (volume.restrict Q) =
      eLpNorm F 2 μprod := by
    calc
      _ = eLpNorm ((fun x => v x - E x) ∘
          (bcZCubePoincareSplit hd j).symm) 2 μprod := hnorm.symm
      _ = eLpNorm F 2 μprod := eLpNorm_congr_ae
        (Filter.Eventually.of_forall fun z => congrFun hFcomp z)
  have hDvCoord : MemLp (fun x => (Dv x) j) (2 : ℝ≥0∞) (volume.restrict Q) := by
    change MemLp (fun x => (EuclideanSpace.proj (𝕜 := ℝ) j :
      GKEK.Pos d →L[ℝ] ℝ) (Dv x)) (2 : ℝ≥0∞) (volume.restrict Q)
    exact hDv.continuousLinearMap_comp
      (EuclideanSpace.proj (𝕜 := ℝ) j : GKEK.Pos d →L[ℝ] ℝ)
  have hnormDv := eLpNorm_comp_measurePreserving (p := (2 : ℝ≥0∞))
    hDvCoord.aestronglyMeasurable hMP
  have hGcomp : (fun x => (Dv x) j) ∘ (bcZCubePoincareSplit hd j).symm = g := by
    rfl
  have hnormDvEq : eLpNorm g 2 μprod =
      eLpNorm (fun x => (Dv x) j) 2 (volume.restrict Q) := by
    calc
      _ = eLpNorm ((fun x => (Dv x) j) ∘ (bcZCubePoincareSplit hd j).symm)
          2 μprod := eLpNorm_congr_ae
            (Filter.Eventually.of_forall fun z => (congrFun hGcomp z).symm)
      _ = eLpNorm (fun x => (Dv x) j) 2 (volume.restrict Q) := hnormDv
  rw [← hnormEq, hnormDvEq] at hProdBound
  exact hProdBound

private theorem bcZCubePoincare_sum_le_sqrt_card {ι : Type*} [Fintype ι]
    (a : ι → ℝ) :
    ∑ i, a i ≤ Real.sqrt (Fintype.card ι : ℝ) * Real.sqrt (∑ i, (a i) ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a (fun _ => (1 : ℝ))
  simpa [Finset.sum_const_zero, mul_comm] using h

private def bcZCubePoincareShift {d : ℕ} (j : Fin d)
    (x : GKEK.Pos d) (t : ℝ) : GKEK.Pos d :=
  x + (t - x j) • EuclideanSpace.single j 1

private def bcZCubePoincareEdgeAverage {d : ℕ} (j : Fin d)
    (c : GKEK.Pos d) (L : ℝ) (f : GKEK.Pos d → ℝ) : GKEK.Pos d → ℝ :=
  fun x => (1 / L) * ∫ t in Set.Ioo (c j - L / 2) (c j + L / 2),
    f (bcZCubePoincareShift j x t) ∂volume

private theorem bcZCubePoincareEdgeAverage_chart {d : ℕ} (hd : 0 < d)
    (j : Fin d) (c : GKEK.Pos d) (L : ℝ) (hL : 0 < L) (f : GKEK.Pos d → ℝ)
    (x : GKEK.Pos d) :
    bcZCubePoincareEdgeAverage j c L f x =
      ((volume.restrict (bcZCubePoincareQp hd j c L)).real Set.univ)⁻¹ *
        ∫ p, f ((bcZCubePoincareSplit hd j).symm ((bcZCubePoincareSplit hd j x).1, p))
          ∂(volume.restrict (bcZCubePoincareQp hd j c L)) := by
  have hmass : (volume.restrict (bcZCubePoincareQp hd j c L)).real Set.univ = L := by
    rw [Measure.real_def, Measure.restrict_apply_univ]
    have hMP := bcZCubePoincareEdge_restrictedMeasurePreserving hd j c L
    have hvol : volume (bcZCubePoincareQp hd j c L) =
        volume (Set.Ioo (c j - L / 2) (c j + L / 2)) := by
      have h := hMP.measure_preimage (μb := volume.restrict (bcZCubePoincareQp hd j c L))
        (by simp : NullMeasurableSet Set.univ _)
      simpa [bcZCubePoincareEdge_preimage_Qp, Measure.restrict_apply_univ] using h.symm
    rw [hvol, Real.volume_Ioo]
    rw [show c j + L / 2 - (c j - L / 2) = L by ring]
    exact ENNReal.toReal_ofReal hL.le
  dsimp [bcZCubePoincareEdgeAverage, bcZCubePoincareShift]
  rw [bcZCubePoincare_line_average_chart hd j c L f x]
  rw [hmass]
  simp [one_div]

set_option linter.style.haveILetI false in
private theorem bcZCubePoincareEdgeAverage_contraction {d : ℕ} (hd : 0 < d)
    (j : Fin d) (c : GKEK.Pos d) (L : ℝ) (hL : 0 < L)
    (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < L / 2})
    (f : GKEK.Pos d → ℝ)
    (hf : MemLp f (2 : ℝ≥0∞) (volume.restrict Q)) :
    eLpNorm (bcZCubePoincareEdgeAverage j c L f) (2 : ℝ≥0∞)
      (volume.restrict Q) ≤ eLpNorm f (2 : ℝ≥0∞) (volume.restrict Q) := by
  let Qq := bcZCubePoincareQq hd j c L
  let Qp := bcZCubePoincareQp hd j c L
  let Qprod := Qq ×ˢ Qp
  let μq : Measure (GKEK.Pos (d - 1)) := volume.restrict Qq
  let μp : Measure (GKEK.Pos 1) := volume.restrict Qp
  let μprod : Measure (GKEK.Pos (d - 1) × GKEK.Pos 1) := μq.prod μp
  letI instBcEqZCubeAvgProductMeasurable : MeasurableSpace
      (GKEK.Pos (d - 1) × GKEK.Pos 1) := Measure.prod.measureSpace.toMeasurableSpace
  letI instBcEqZCubeAvgProductHaar :
      (volume : Measure (GKEK.Pos (d - 1) × GKEK.Pos 1)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure volume volume
  have hprod : μprod = volume.restrict Qprod := by
    dsimp [μprod, μq, μp, Qprod]
    rw [Measure.prod_restrict, Measure.volume_eq_prod]
  have hMP : MeasurePreserving (bcZCubePoincareSplit hd j).symm μprod
      (volume.restrict Q) := by
    rw [hprod]
    exact bcZCubePoincare_split_restrictedMeasurePreserving hd j c L Q hQ
  let u : GKEK.Pos (d - 1) × GKEK.Pos 1 → ℝ :=
    fun z => f ((bcZCubePoincareSplit hd j).symm z)
  have hu : MemLp u (2 : ℝ≥0∞) μprod := hf.comp_measurePreserving hMP
  have hmass : μp.real Set.univ = L := by
    dsimp [μp, Qp]
    rw [Measure.real_def, Measure.restrict_apply_univ]
    have hMPp := bcZCubePoincareEdge_restrictedMeasurePreserving hd j c L
    have hvol : volume (bcZCubePoincareQp hd j c L) =
        volume (Set.Ioo (c j - L / 2) (c j + L / 2)) := by
      have h := hMPp.measure_preimage (μb := volume.restrict (bcZCubePoincareQp hd j c L))
        (by simp : NullMeasurableSet Set.univ _)
      simpa [bcZCubePoincareEdge_preimage_Qp, Measure.restrict_apply_univ] using h.symm
    rw [hvol, Real.volume_Ioo]
    rw [show c j + L / 2 - (c j - L / 2) = L by ring]
    exact ENNReal.toReal_ofReal hL.le
  have hmass' : volume.real Qp = L := by simpa [μp] using hmass
  have hfiniteP : volume Qp ≠ ∞ := by
    have hMPp := bcZCubePoincareEdge_restrictedMeasurePreserving hd j c L
    have hvol : volume Qp = volume (Set.Ioo (c j - L / 2) (c j + L / 2)) := by
      have h := hMPp.measure_preimage (μb := volume.restrict Qp)
        (by simp : NullMeasurableSet Set.univ _)
      simpa [bcZCubePoincareEdge_preimage_Qp, Measure.restrict_apply_univ] using h.symm
    rw [hvol]
    exact measure_Ioo_lt_top.ne
  letI instBcEqZCubeAverageFinite : IsFiniteMeasure μp := by
    dsimp [μp]
    exact isFiniteMeasure_restrict.mpr hfiniteP
  have hmasspos : 0 < μp.real Set.univ := by rw [hmass]; exact hL
  have hAvg := bcZCubePoincare_prod_average_contraction hmasspos u hu
  let F : GKEK.Pos (d - 1) × GKEK.Pos 1 → ℝ := fun z =>
    (μp.real Set.univ)⁻¹ * ∫ p, u (z.1, p) ∂μp
  have hF : AEStronglyMeasurable F μprod := by
    have hH : AEStronglyMeasurable
        (fun q => (μp.real Set.univ)⁻¹ * ∫ p, u (q, p) ∂μp) μq := by
      exact hu.aestronglyMeasurable.integral_prod_right'.const_mul _
    simpa [F] using hH.comp_fst
  have hMPsym : MeasurePreserving (bcZCubePoincareSplit hd j)
      (volume.restrict Q) μprod := by
    refine ⟨(bcZCubePoincareSplit hd j).continuous.measurable, ?_⟩
    rw [← hMP.map_eq]
    rw [Measure.map_map (bcZCubePoincareSplit hd j).continuous.measurable
      (bcZCubePoincareSplit hd j).symm.continuous.measurable]
    simp
  have hAcomp : (bcZCubePoincareEdgeAverage j c L f) ∘
      (bcZCubePoincareSplit hd j).symm = F := by
    funext z
    have h := bcZCubePoincareEdgeAverage_chart hd j c L hL f
      ((bcZCubePoincareSplit hd j).symm z)
    rw [(bcZCubePoincareSplit hd j).apply_symm_apply] at h
    change bcZCubePoincareEdgeAverage j c L f
        ((bcZCubePoincareSplit hd j).symm z) =
      (μp.real Set.univ)⁻¹ * ∫ p in Qp,
        f ((bcZCubePoincareSplit hd j).symm (z.1, p)) ∂volume at h
    rw [hmass] at h
    change bcZCubePoincareEdgeAverage j c L f ((bcZCubePoincareSplit hd j).symm z) =
      (μp.real Set.univ)⁻¹ * ∫ p, u (z.1, p) ∂μp
    rw [hmass]
    simpa [u] using h
  have hAesm : AEStronglyMeasurable
      (bcZCubePoincareEdgeAverage j c L f) (volume.restrict Q) := by
    have hc := hF.comp_measurePreserving hMPsym
    apply hc.congr
    filter_upwards with x
    have hx := congrFun hAcomp ((bcZCubePoincareSplit hd j x))
    simpa [(bcZCubePoincareSplit hd j).symm_apply_apply] using hx.symm
  have hnorm := eLpNorm_comp_measurePreserving (p := (2 : ℝ≥0∞)) hAesm hMP
  have hnormF := eLpNorm_comp_measurePreserving (p := (2 : ℝ≥0∞))
    hf.aestronglyMeasurable hMP
  calc
    _ = eLpNorm ((bcZCubePoincareEdgeAverage j c L f) ∘
        (bcZCubePoincareSplit hd j).symm) (2 : ℝ≥0∞) μprod := hnorm.symm
    _ = eLpNorm F (2 : ℝ≥0∞) μprod := eLpNorm_congr_ae
      (Filter.Eventually.of_forall fun z => congrFun hAcomp z)
    _ ≤ eLpNorm u (2 : ℝ≥0∞) μprod := by
      simpa [F, hmass] using hAvg
    _ = eLpNorm f (2 : ℝ≥0∞) (volume.restrict Q) := by
      change eLpNorm (f ∘ (bcZCubePoincareSplit hd j).symm) (2 : ℝ≥0∞) μprod = _
      exact hnormF

private theorem bcZCubePoincareEdgeAverage_memLp {d : ℕ} (hd : 0 < d)
    (j : Fin d) (c : GKEK.Pos d) (L : ℝ) (hL : 0 < L)
    (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < L / 2})
    (f : GKEK.Pos d → ℝ)
    (hf : MemLp f (2 : ℝ≥0∞) (volume.restrict Q)) :
    MemLp (bcZCubePoincareEdgeAverage j c L f) (2 : ℝ≥0∞) (volume.restrict Q) := by
  rw [memLp_iff]
  exact (bcZCubePoincareEdgeAverage_contraction hd j c L hL Q hQ f hf).trans_lt
    hf.eLpNorm_lt_top

set_option linter.style.haveILetI false in
private theorem bcZCubePoincareEdgeAverage_sub_ae {d : ℕ} (hd : 0 < d)
    (j : Fin d) (c : GKEK.Pos d) (L : ℝ) (hL : 0 < L)
    (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < L / 2})
    (f g : GKEK.Pos d → ℝ)
    (hf : MemLp f (2 : ℝ≥0∞) (volume.restrict Q))
    (hg : MemLp g (2 : ℝ≥0∞) (volume.restrict Q)) :
    bcZCubePoincareEdgeAverage j c L (f - g) =ᵐ[volume.restrict Q]
      bcZCubePoincareEdgeAverage j c L f - bcZCubePoincareEdgeAverage j c L g := by
  let Qq := bcZCubePoincareQq hd j c L
  let Qp := bcZCubePoincareQp hd j c L
  let μq : Measure (GKEK.Pos (d - 1)) := volume.restrict Qq
  let μp : Measure (GKEK.Pos 1) := volume.restrict Qp
  let μprod : Measure (GKEK.Pos (d - 1) × GKEK.Pos 1) := μq.prod μp
  letI instBcEqZCubeAddProductMeasurable : MeasurableSpace
      (GKEK.Pos (d - 1) × GKEK.Pos 1) := Measure.prod.measureSpace.toMeasurableSpace
  letI instBcEqZCubeAddProductHaar :
      (volume : Measure (GKEK.Pos (d - 1) × GKEK.Pos 1)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure volume volume
  have hMP : MeasurePreserving (bcZCubePoincareSplit hd j).symm μprod
      (volume.restrict Q) := by
    have hprod : μprod = volume.restrict (Qq ×ˢ Qp) := by
      dsimp [μprod, μq, μp]
      rw [Measure.prod_restrict, Measure.volume_eq_prod]
    rw [hprod]
    exact bcZCubePoincare_split_restrictedMeasurePreserving hd j c L Q hQ
  let u : GKEK.Pos (d - 1) × GKEK.Pos 1 → ℝ :=
    fun z => f ((bcZCubePoincareSplit hd j).symm z)
  let w : GKEK.Pos (d - 1) × GKEK.Pos 1 → ℝ :=
    fun z => g ((bcZCubePoincareSplit hd j).symm z)
  have hu : MemLp u (2 : ℝ≥0∞) μprod := hf.comp_measurePreserving hMP
  have hw : MemLp w (2 : ℝ≥0∞) μprod := hg.comp_measurePreserving hMP
  have hqfinite : volume Qq ≠ ∞ :=
    (bcZCubePoincareQq_bounded hd j c L).measure_lt_top.ne
  have hpfinite : volume Qp ≠ ∞ :=
    (bcZCubePoincareQp_bounded hd j c L).measure_lt_top.ne
  letI instBcEqZCubeAddFiniteQ : IsFiniteMeasure μq := by
    dsimp [μq]
    exact isFiniteMeasure_restrict.mpr hqfinite
  letI instBcEqZCubeAddFiniteP : IsFiniteMeasure μp := by
    dsimp [μp]
    exact isFiniteMeasure_restrict.mpr hpfinite
  have hIntU := hu.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hIntW := hw.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hSlices : ∀ᵐ q ∂μq,
      Integrable (fun p => u (q, p)) μp ∧ Integrable (fun p => w (q, p)) μp := by
    filter_upwards [hIntU.prod_right_ae, hIntW.prod_right_ae] with q hq hw
    exact ⟨hq, hw⟩
  have hMPsym : MeasurePreserving (bcZCubePoincareSplit hd j)
      (volume.restrict Q) μprod := by
    refine ⟨(bcZCubePoincareSplit hd j).continuous.measurable, ?_⟩
    rw [← hMP.map_eq]
    rw [Measure.map_map (bcZCubePoincareSplit hd j).continuous.measurable
      (bcZCubePoincareSplit hd j).symm.continuous.measurable]
    simp
  have hQMP : QuasiMeasurePreserving (fun x => (bcZCubePoincareSplit hd j x).1)
      (volume.restrict Q) μq := by
    exact MeasureTheory.Measure.quasiMeasurePreserving_fst.comp
      hMPsym.quasiMeasurePreserving
  filter_upwards [hQMP.tendsto_ae.eventually hSlices] with x hx
  have hsub := bcZCubePoincareEdgeAverage_chart hd j c L hL (f - g) x
  have hf' := bcZCubePoincareEdgeAverage_chart hd j c L hL f x
  have hg' := bcZCubePoincareEdgeAverage_chart hd j c L hL g x
  have huf : Integrable (fun p => u ((bcZCubePoincareSplit hd j x).1, p)) μp := hx.1
  have hwf : Integrable (fun p => w ((bcZCubePoincareSplit hd j x).1, p)) μp := hx.2
  have huf' : Integrable (fun p => f ((bcZCubePoincareSplit hd j).symm
      ((bcZCubePoincareSplit hd j x).1, p))) μp := by simpa [u] using huf
  have hwf' : Integrable (fun p => g ((bcZCubePoincareSplit hd j).symm
      ((bcZCubePoincareSplit hd j x).1, p))) μp := by simpa [w] using hwf
  have hsubM : bcZCubePoincareEdgeAverage j c L (f - g) x =
      (μp.real Set.univ)⁻¹ * ∫ p,
        (f ((bcZCubePoincareSplit hd j).symm ((bcZCubePoincareSplit hd j x).1, p)) -
          g ((bcZCubePoincareSplit hd j).symm ((bcZCubePoincareSplit hd j x).1, p))) ∂μp := by
    simpa [μp, Pi.sub_apply] using hsub
  have hfM : bcZCubePoincareEdgeAverage j c L f x =
      (μp.real Set.univ)⁻¹ * ∫ p,
        f ((bcZCubePoincareSplit hd j).symm ((bcZCubePoincareSplit hd j x).1, p)) ∂μp := by
    simpa [μp] using hf'
  have hgM : bcZCubePoincareEdgeAverage j c L g x =
      (μp.real Set.univ)⁻¹ * ∫ p,
        g ((bcZCubePoincareSplit hd j).symm ((bcZCubePoincareSplit hd j x).1, p)) ∂μp := by
    simpa [μp] using hg'
  calc
    bcZCubePoincareEdgeAverage j c L (f - g) x = _ := hsubM
    _ = _ := by rw [integral_sub huf' hwf']
    _ = bcZCubePoincareEdgeAverage j c L f x -
          bcZCubePoincareEdgeAverage j c L g x := by
      rw [mul_sub, ← hfM, ← hgM]

set_option linter.style.haveILetI false in
private theorem bcZCubePoincareEdgeAverage_integral_eq {d : ℕ} (hd : 0 < d)
    (j : Fin d) (c : GKEK.Pos d) (L : ℝ) (hL : 0 < L)
    (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < L / 2})
    (f : GKEK.Pos d → ℝ)
    (hf : MemLp f (2 : ℝ≥0∞) (volume.restrict Q)) :
    ∫ x in Q, bcZCubePoincareEdgeAverage j c L f x ∂volume =
      ∫ x in Q, f x ∂volume := by
  let Qq := bcZCubePoincareQq hd j c L
  let Qp := bcZCubePoincareQp hd j c L
  let μq : Measure (GKEK.Pos (d - 1)) := volume.restrict Qq
  let μp : Measure (GKEK.Pos 1) := volume.restrict Qp
  let μprod : Measure (GKEK.Pos (d - 1) × GKEK.Pos 1) := μq.prod μp
  letI instBcEqZCubeIntProductMeasurable : MeasurableSpace
      (GKEK.Pos (d - 1) × GKEK.Pos 1) := Measure.prod.measureSpace.toMeasurableSpace
  letI instBcEqZCubeIntProductHaar :
      (volume : Measure (GKEK.Pos (d - 1) × GKEK.Pos 1)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure volume volume
  have hqfinite : volume Qq ≠ ∞ :=
    (bcZCubePoincareQq_bounded hd j c L).measure_lt_top.ne
  have hpfinite : volume Qp ≠ ∞ :=
    (bcZCubePoincareQp_bounded hd j c L).measure_lt_top.ne
  letI instBcEqZCubeIntFiniteQ : IsFiniteMeasure μq := by
    dsimp [μq]
    exact isFiniteMeasure_restrict.mpr hqfinite
  letI instBcEqZCubeIntFiniteP : IsFiniteMeasure μp := by
    dsimp [μp]
    exact isFiniteMeasure_restrict.mpr hpfinite
  have hMP : MeasurePreserving (bcZCubePoincareSplit hd j).symm μprod
      (volume.restrict Q) := by
    have hprod : μprod = volume.restrict (Qq ×ˢ Qp) := by
      dsimp [μprod, μq, μp]
      rw [Measure.prod_restrict, Measure.volume_eq_prod]
    rw [hprod]
    exact bcZCubePoincare_split_restrictedMeasurePreserving hd j c L Q hQ
  have hQfin : volume Q ≠ ∞ := by
    have hmap := congrArg (fun μ : Measure (GKEK.Pos d) => μ Set.univ) hMP.map_eq
    rw [Measure.map_apply (bcZCubePoincareSplit hd j).symm.continuous.measurable
      MeasurableSet.univ, Measure.restrict_apply_univ] at hmap
    have hmap' : μprod Set.univ = volume Q := by simpa using hmap
    rw [← hmap']
    exact measure_ne_top μprod Set.univ
  letI instBcEqZCubeIntFiniteCube : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.mpr hQfin
  let u : GKEK.Pos (d - 1) × GKEK.Pos 1 → ℝ :=
    fun z => f ((bcZCubePoincareSplit hd j).symm z)
  have hu : MemLp u (2 : ℝ≥0∞) μprod := hf.comp_measurePreserving hMP
  let F : GKEK.Pos (d - 1) × GKEK.Pos 1 → ℝ := fun z =>
    (μp.real Set.univ)⁻¹ * ∫ p, u (z.1, p) ∂μp
  have hmass : μp.real Set.univ = L := by
    dsimp [μp, Qp]
    rw [Measure.real_def, Measure.restrict_apply_univ]
    have hMPp := bcZCubePoincareEdge_restrictedMeasurePreserving hd j c L
    have hvol : volume (bcZCubePoincareQp hd j c L) =
        volume (Set.Ioo (c j - L / 2) (c j + L / 2)) := by
      have h := hMPp.measure_preimage (μb := volume.restrict Qp)
        (by simp : NullMeasurableSet Set.univ _)
      simpa [bcZCubePoincareEdge_preimage_Qp, Measure.restrict_apply_univ] using h.symm
    rw [hvol, Real.volume_Ioo, show c j + L / 2 - (c j - L / 2) = L by ring]
    exact ENNReal.toReal_ofReal hL.le
  have hAcomp : (bcZCubePoincareEdgeAverage j c L f) ∘
      (bcZCubePoincareSplit hd j).symm = F := by
    funext z
    have h := bcZCubePoincareEdgeAverage_chart hd j c L hL f
      ((bcZCubePoincareSplit hd j).symm z)
    rw [(bcZCubePoincareSplit hd j).apply_symm_apply] at h
    change bcZCubePoincareEdgeAverage j c L f
        ((bcZCubePoincareSplit hd j).symm z) =
      (μp.real Set.univ)⁻¹ * ∫ p in Qp,
        f ((bcZCubePoincareSplit hd j).symm (z.1, p)) ∂volume at h
    rw [hmass] at h
    change bcZCubePoincareEdgeAverage j c L f ((bcZCubePoincareSplit hd j).symm z) =
      (μp.real Set.univ)⁻¹ * ∫ p, u (z.1, p) ∂μp
    rw [hmass]
    simpa [u] using h
  have hF : MemLp F (2 : ℝ≥0∞) μprod := by
    rw [← hAcomp]
    exact (bcZCubePoincareEdgeAverage_memLp hd j c L hL Q hQ f hf).comp_measurePreserving hMP
  have hIu := hu.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hIF := hF.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hmasspos : 0 < μp.real Set.univ := by rw [hmass]; exact hL
  have hinner (q : GKEK.Pos (d - 1)) :
      ∫ p, F (q, p) ∂μp = ∫ p, u (q, p) ∂μp := by
    change ∫ p, (μp.real Set.univ)⁻¹ * (∫ r, u (q, r) ∂μp) ∂μp = _
    rw [integral_const]
    simp only [smul_eq_mul, Measure.real_def]
    change (μp.real Set.univ) * ((μp.real Set.univ)⁻¹ *
      (∫ r, u (q, r) ∂μp)) = _
    rw [hmass]
    field_simp [hL.ne']
  have hprod : ∫ z, F z ∂μprod = ∫ z, u z ∂μprod := by
    rw [integral_prod F hIF, integral_prod u hIu]
    exact integral_congr_ae (Filter.Eventually.of_forall hinner)
  have hAcompInt := hMP.integral_comp
    (bcZCubePoincareSplit hd j).symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (bcZCubePoincareEdgeAverage j c L f)
  have hFcongr : (bcZCubePoincareEdgeAverage j c L f) ∘
      (bcZCubePoincareSplit hd j).symm =ᵐ[μprod] F :=
    Filter.Eventually.of_forall fun z => congrFun hAcomp z
  have hUcompInt := hMP.integral_comp
    (bcZCubePoincareSplit hd j).symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding f
  calc
    ∫ x in Q, bcZCubePoincareEdgeAverage j c L f x ∂volume =
        ∫ z, bcZCubePoincareEdgeAverage j c L f
          ((bcZCubePoincareSplit hd j).symm z) ∂μprod := hAcompInt.symm
    _ = ∫ z, F z ∂μprod := integral_congr_ae hFcongr
    _ = ∫ z, u z ∂μprod := hprod
    _ = ∫ x in Q, f x ∂volume := hUcompInt

private theorem bcZCubePoincareShift_apply {d : ℕ} (j i : Fin d)
    (x : GKEK.Pos d) (t : ℝ) :
    bcZCubePoincareShift j x t i = if i = j then t else x i := by
  by_cases hij : i = j
  · subst i
    simp [bcZCubePoincareShift, smul_eq_mul]
  · simp [bcZCubePoincareShift, hij]

private theorem bcZCubePoincareEdgeAverage_congr_integrand {d : ℕ} (j : Fin d)
    (c : GKEK.Pos d) (L : ℝ) (f : GKEK.Pos d → ℝ) (x y : GKEK.Pos d)
    (h : ∀ t, f (bcZCubePoincareShift j x t) = f (bcZCubePoincareShift j y t)) :
    bcZCubePoincareEdgeAverage j c L f x = bcZCubePoincareEdgeAverage j c L f y := by
  dsimp [bcZCubePoincareEdgeAverage]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall h)

private theorem bcZCubePoincareEdgeAverage_invariant {d : ℕ} (j : Fin d)
    (c : GKEK.Pos d) (L : ℝ) (f : GKEK.Pos d → ℝ) (x y : GKEK.Pos d)
    (hxy : ∀ i, i ≠ j → x i = y i) :
    bcZCubePoincareEdgeAverage j c L f x = bcZCubePoincareEdgeAverage j c L f y := by
  apply bcZCubePoincareEdgeAverage_congr_integrand
  intro t
  apply congrArg f
  ext i
  by_cases hij : i = j
  · subst i
    simp [bcZCubePoincareShift_apply]
  · simp [bcZCubePoincareShift_apply, hij, hxy i hij]

private theorem bcZCubePoincareEdgeAverage_preserves_invariant {d : ℕ} (j k : Fin d)
    (c : GKEK.Pos d) (L : ℝ) (f : GKEK.Pos d → ℝ)
    (hinv : ∀ x y, (∀ i, i ≠ k → x i = y i) → f x = f y)
    (x y : GKEK.Pos d) (hxy : ∀ i, i ≠ k → x i = y i) :
    bcZCubePoincareEdgeAverage j c L f x = bcZCubePoincareEdgeAverage j c L f y := by
  apply bcZCubePoincareEdgeAverage_congr_integrand
  intro t
  exact hinv (bcZCubePoincareShift j x t) (bcZCubePoincareShift j y t) (by
    intro i hik
    rw [bcZCubePoincareShift_apply, bcZCubePoincareShift_apply]
    by_cases hij : i = j
    · subst i
      simp
    · simp [hij, hxy i hik])

private def bcZCubePoincareComposeEdgeAverages {d : ℕ}
    (c : GKEK.Pos d) (L : ℝ) :
    List (Fin d) → (GKEK.Pos d → ℝ) → GKEK.Pos d → ℝ
  | [], f => f
  | j :: js, f => bcZCubePoincareEdgeAverage j c L
      (bcZCubePoincareComposeEdgeAverages c L js f)

private theorem bcZCubePoincareComposeEdgeAverages_memLp {d : ℕ}
    (hd : 0 < d) (c : GKEK.Pos d) (L : ℝ) (hL : 0 < L)
    (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < L / 2}) :
    ∀ js (f : GKEK.Pos d → ℝ), MemLp f (2 : ℝ≥0∞) (volume.restrict Q) →
      MemLp (bcZCubePoincareComposeEdgeAverages c L js f) (2 : ℝ≥0∞)
        (volume.restrict Q) := by
  intro js
  induction js with
  | nil => intro f hf; exact hf
  | cons j js ih =>
      intro f hf
      exact bcZCubePoincareEdgeAverage_memLp hd j c L hL Q hQ
        (bcZCubePoincareComposeEdgeAverages c L js f) (ih f hf)

private theorem bcZCubePoincareComposeEdgeAverages_telescope {d : ℕ}
    (hd : 0 < d) (c : GKEK.Pos d) (L : ℝ) (hL : 0 < L)
    (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < L / 2}) :
    ∀ js (f : GKEK.Pos d → ℝ), MemLp f (2 : ℝ≥0∞) (volume.restrict Q) →
      eLpNorm (fun x => f x - bcZCubePoincareComposeEdgeAverages c L js f x)
          (2 : ℝ≥0∞) (volume.restrict Q) ≤
        (js.map fun j => eLpNorm
          (fun x => f x - bcZCubePoincareEdgeAverage j c L f x)
          (2 : ℝ≥0∞) (volume.restrict Q)).sum := by
  intro js
  induction js with
  | nil => intro f hf; simp [bcZCubePoincareComposeEdgeAverages]
  | cons j js ih =>
      intro f hf
      let tail := bcZCubePoincareComposeEdgeAverages c L js f
      have htail : MemLp tail (2 : ℝ≥0∞) (volume.restrict Q) := by
        exact bcZCubePoincareComposeEdgeAverages_memLp hd c L hL Q hQ js f hf
      have hdiff : MemLp (f - tail) (2 : ℝ≥0∞) (volume.restrict Q) := hf.sub htail
      have hsub := bcZCubePoincareEdgeAverage_sub_ae hd j c L hL Q hQ f tail hf htail
      have hdecomp : (fun x => f x - bcZCubePoincareEdgeAverage j c L tail x) =ᵐ[
          volume.restrict Q]
          (fun x => f x - bcZCubePoincareEdgeAverage j c L f x) +
            bcZCubePoincareEdgeAverage j c L (f - tail) := by
        filter_upwards [hsub] with x hx
        change f x - bcZCubePoincareEdgeAverage j c L tail x =
          (f x - bcZCubePoincareEdgeAverage j c L f x) +
            bcZCubePoincareEdgeAverage j c L (f - tail) x
        rw [hx]
        simp only [Pi.sub_apply]
        ring
      change eLpNorm (fun x => f x - bcZCubePoincareEdgeAverage j c L tail x)
          (2 : ℝ≥0∞) (volume.restrict Q) ≤ _
      calc
        _ = eLpNorm ((fun x => f x - bcZCubePoincareEdgeAverage j c L f x) +
            bcZCubePoincareEdgeAverage j c L (f - tail))
              (2 : ℝ≥0∞) (volume.restrict Q) := eLpNorm_congr_ae hdecomp
        _ ≤ eLpNorm (fun x => f x - bcZCubePoincareEdgeAverage j c L f x)
              (2 : ℝ≥0∞) (volume.restrict Q) +
            eLpNorm (bcZCubePoincareEdgeAverage j c L (f - tail))
              (2 : ℝ≥0∞) (volume.restrict Q) := eLpNorm_add_le (by norm_num)
        _ ≤ eLpNorm (fun x => f x - bcZCubePoincareEdgeAverage j c L f x)
              (2 : ℝ≥0∞) (volume.restrict Q) + eLpNorm (f - tail)
              (2 : ℝ≥0∞) (volume.restrict Q) := by
                exact add_le_add le_rfl
                  (bcZCubePoincareEdgeAverage_contraction hd j c L hL Q hQ
                    (f - tail) hdiff)
        _ ≤ _ := by
              change eLpNorm (fun x => f x - bcZCubePoincareEdgeAverage j c L f x)
                  (2 : ℝ≥0∞) (volume.restrict Q) +
                eLpNorm (fun x => f x - tail x) (2 : ℝ≥0∞) (volume.restrict Q) ≤ _
              exact add_le_add le_rfl (ih f hf)

private theorem bcZCubePoincareComposeEdgeAverages_integral {d : ℕ}
    (hd : 0 < d) (c : GKEK.Pos d) (L : ℝ) (hL : 0 < L)
    (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < L / 2}) :
    ∀ js (f : GKEK.Pos d → ℝ), MemLp f (2 : ℝ≥0∞) (volume.restrict Q) →
      ∫ x in Q, bcZCubePoincareComposeEdgeAverages c L js f x ∂volume =
        ∫ x in Q, f x ∂volume := by
  intro js
  induction js with
  | nil => intro f hf; rfl
  | cons j js ih =>
      intro f hf
      change ∫ x in Q, bcZCubePoincareEdgeAverage j c L
          (bcZCubePoincareComposeEdgeAverages c L js f) x ∂volume = _
      calc
        ∫ x in Q, bcZCubePoincareEdgeAverage j c L
            (bcZCubePoincareComposeEdgeAverages c L js f) x ∂volume =
          ∫ x in Q, bcZCubePoincareComposeEdgeAverages c L js f x ∂volume :=
            bcZCubePoincareEdgeAverage_integral_eq hd j c L hL Q hQ
              _ (bcZCubePoincareComposeEdgeAverages_memLp hd c L hL Q hQ js f hf)
        _ = ∫ x in Q, f x ∂volume := ih f hf

private theorem bcZCubePoincareComposeEdgeAverages_invariant {d : ℕ}
    (c : GKEK.Pos d) (L : ℝ) :
    ∀ js (k : Fin d) (f : GKEK.Pos d → ℝ), k ∈ js →
      ∀ x y, (∀ i, i ≠ k → x i = y i) →
        bcZCubePoincareComposeEdgeAverages c L js f x =
          bcZCubePoincareComposeEdgeAverages c L js f y := by
  intro js
  induction js with
  | nil => simp
  | cons j js ih =>
      intro k f hk x y hxy
      change bcZCubePoincareEdgeAverage j c L
          (bcZCubePoincareComposeEdgeAverages c L js f) x =
        bcZCubePoincareEdgeAverage j c L
          (bcZCubePoincareComposeEdgeAverages c L js f) y
      rcases List.mem_cons.mp hk with hkj | hkt
      · subst k
        exact bcZCubePoincareEdgeAverage_invariant j c L
          (bcZCubePoincareComposeEdgeAverages c L js f) x y hxy
      · by_cases hjk : j = k
        · subst k
          exact bcZCubePoincareEdgeAverage_invariant j c L
            (bcZCubePoincareComposeEdgeAverages c L js f) x y hxy
        · exact bcZCubePoincareEdgeAverage_preserves_invariant j k c L
            (bcZCubePoincareComposeEdgeAverages c L js f)
            (ih k f hkt) x y hxy

private theorem bcZCubePoincare_cube_volume {d : ℕ} (c : GKEK.Pos d)
    (L : ℝ) (hL : 0 < L) (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < L / 2}) :
    volume Q = ENNReal.ofReal (L ^ d) := by
  rw [hQ]
  let B : Set (Fin d → ℝ) := Set.pi Set.univ
    (fun i => Set.Ioo (c i - L / 2) (c i + L / 2))
  have hMP : MeasurePreserving (fun x : GKEK.Pos d => x.ofLp) volume volume :=
    PiLp.volume_preserving_ofLp (Fin d)
  have hpre : (fun x : GKEK.Pos d => x.ofLp) ⁻¹' B =
      {x | ∀ i : Fin d, |x i - c i| < L / 2} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, B, Set.mem_pi,
      Set.mem_univ, true_implies]
    exact forall_congr' fun i => by
      simp only [Set.mem_Ioo]
      rw [abs_sub_lt_iff]
      constructor <;> intro h <;> constructor <;> linarith
  have hB : MeasurableSet B := by
    exact MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ioo
  have hmeasure := hMP.measure_preimage hB.nullMeasurableSet
  calc
    volume {x : GKEK.Pos d | ∀ i : Fin d, |x i - c i| < L / 2} = volume B := by
      simpa [hpre] using hmeasure
    _ = ∏ i : Fin d, ENNReal.ofReal
        ((c i + L / 2) - (c i - L / 2)) := by
      simpa [B] using (Real.volume_pi_Ioo (a := fun i : Fin d => c i - L / 2)
        (b := fun i : Fin d => c i + L / 2))
    _ = ENNReal.ofReal (L ^ d) := by
      simp_rw [show ∀ i : Fin d, (c i + L / 2) - (c i - L / 2) = L by
        intro i; ring]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact (ENNReal.ofReal_pow hL.le d).symm

private def bcZCubePoincareUpdateZero {d : ℕ}
    (s : Finset (Fin d)) (x : GKEK.Pos d) : GKEK.Pos d :=
  WithLp.toLp 2 (fun i => if i ∈ s then 0 else x i)

private theorem bcZCubePoincare_invariant_eq_zero {d : ℕ}
    (f : GKEK.Pos d → ℝ)
    (hinv : ∀ k x y, (∀ i, i ≠ k → x i = y i) → f x = f y) :
    ∀ x, f x = f 0 := by
  intro x
  have hstep : ∀ s : Finset (Fin d),
      f (bcZCubePoincareUpdateZero s x) = f x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [bcZCubePoincareUpdateZero]
    | @insert k s hks ih =>
        have hcoord : ∀ i, i ≠ k →
            (bcZCubePoincareUpdateZero (insert k s) x) i =
              (bcZCubePoincareUpdateZero s x) i := by
          intro i hik
          simp [bcZCubePoincareUpdateZero, hik]
        calc
          f (bcZCubePoincareUpdateZero (insert k s) x) =
              f (bcZCubePoincareUpdateZero s x) := hinv k _ _ hcoord
          _ = f x := ih
  have hzero : bcZCubePoincareUpdateZero Finset.univ x = 0 := by
    ext i
    simp [bcZCubePoincareUpdateZero]
  simpa [hzero] using (hstep Finset.univ).symm

private theorem bcZCubePoincareComposeEdgeAverages_eq_mean {d : ℕ}
    (hd : 0 < d) (c : GKEK.Pos d) (L : ℝ) (hL : 0 < L)
    (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < L / 2})
    (v : GKEK.Pos d → ℝ) (hv : MemLp v (2 : ℝ≥0∞) (volume.restrict Q)) :
    bcZCubePoincareComposeEdgeAverages c L Finset.univ.toList v =
      fun _ => (∫ x in Q, v x ∂volume) / L ^ d := by
  let js : List (Fin d) := Finset.univ.toList
  let F : GKEK.Pos d → ℝ := bcZCubePoincareComposeEdgeAverages c L js v
  have hInv : ∀ k x y, (∀ i, i ≠ k → x i = y i) → F x = F y := by
    intro k x y hxy
    exact bcZCubePoincareComposeEdgeAverages_invariant c L js k v
      (by simp [js]) x y hxy
  have hconst := bcZCubePoincare_invariant_eq_zero F hInv
  have hconstFun : F = fun _ => F 0 := by
    funext x
    exact hconst x
  have hInt := bcZCubePoincareComposeEdgeAverages_integral hd c L hL Q hQ js v hv
  have hCubeVol := bcZCubePoincare_cube_volume c L hL Q hQ
  have hconstInt : ∫ x in Q, F x ∂volume = F 0 * L ^ d := by
    rw [hconstFun, integral_const]
    simp only [smul_eq_mul, Measure.restrict_apply_univ, Measure.real_def]
    rw [hCubeVol, ENNReal.toReal_ofReal]
    · ring
    · positivity
  have hmul : F 0 * L ^ d = ∫ x in Q, v x ∂volume := by
    calc
      _ = ∫ x in Q, F x ∂volume := hconstInt.symm
      _ = ∫ x in Q, v x ∂volume := hInt
  have hmean : F 0 = (∫ x in Q, v x ∂volume) / L ^ d := by
    field_simp [pow_ne_zero d hL.ne']
    exact hmul
  funext x
  change F x = _
  rw [hconst x, hmean]

private theorem bcZCubePoincare_mean_bound {d : ℕ} (hd : 0 < d)
    (c : GKEK.Pos d) (L : ℝ) (hL : 0 < L) (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < L / 2})
    (hQ_open : IsOpen Q) (v : GKEK.Pos d → ℝ) (Dv : GKEK.Pos d → GKEK.Pos d)
    (hv : MemLp v (2 : ℝ≥0∞) (volume.restrict Q))
    (hDv : MemLp Dv (2 : ℝ≥0∞) (volume.restrict Q))
    (hweak : TauCeti.HasWeakFDerivOn volume ⟨Q, hQ_open⟩ v
      (fun x => innerSL ℝ (Dv x))) :
    eLpNorm (fun x => v x - (∫ x in Q, v x ∂volume) / L ^ d) 2
      (volume.restrict Q) ≤
    ENNReal.ofReal (Real.sqrt (d : ℝ) * L) * eLpNorm Dv 2
      (volume.restrict Q) := by
  let js : List (Fin d) := Finset.univ.toList
  let a : Fin d → ℝ := fun j =>
    (eLpNorm (fun x => (Dv x) j) 2 (volume.restrict Q)).toReal
  have hcoordMem (j : Fin d) :
      MemLp (fun x => (Dv x) j) 2 (volume.restrict Q) := by
    change MemLp (fun x => (EuclideanSpace.proj (𝕜 := ℝ) j) (Dv x)) 2 _
    exact hDv.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) j)
  have hvec := bcZCubePoincare_eLpNorm_vector_sq Dv hDv
  have hvecReal : (eLpNorm Dv 2 (volume.restrict Q)).toReal ^ 2 =
      ∑ j : Fin d, a j ^ 2 := by
    have h := congrArg ENNReal.toReal hvec
    have hfinite : ∀ j ∈ Finset.univ,
        eLpNorm (fun x => (Dv x) j) 2 (volume.restrict Q) ^ 2 ≠ ∞ := by
      intro j hj
      exact ENNReal.pow_ne_top ((hcoordMem j).eLpNorm_ne_top)
    rw [ENNReal.toReal_pow, ENNReal.toReal_sum hfinite] at h
    simpa [a, ENNReal.toReal_pow] using h
  have hroot : Real.sqrt (∑ j : Fin d, a j ^ 2) =
      (eLpNorm Dv 2 (volume.restrict Q)).toReal := by
    rw [← hvecReal, Real.sqrt_sq_eq_abs, abs_of_nonneg]
    exact ENNReal.toReal_nonneg
  have hcs : ∑ j : Fin d, a j ≤
      Real.sqrt (d : ℝ) * (eLpNorm Dv 2 (volume.restrict Q)).toReal := by
    simpa [a, Fintype.card_fin, hroot] using
      bcZCubePoincare_sum_le_sqrt_card a
  have hterm (j : Fin d) :
      eLpNorm (fun x => v x - bcZCubePoincareEdgeAverage j c L v x) 2
          (volume.restrict Q) ≤ ENNReal.ofReal (L * a j) := by
    have hbound := bcZCubePoincare_coordinate_bound hd j c L hL Q hQ
      hQ_open v Dv hv hDv hweak
    have hfin := (hcoordMem j).eLpNorm_ne_top
    calc
      _ ≤ ENNReal.ofReal L * eLpNorm (fun x => (Dv x) j) 2
          (volume.restrict Q) := by
            simpa [bcZCubePoincareEdgeAverage, bcZCubePoincareShift] using hbound
      _ = ENNReal.ofReal L * ENNReal.ofReal (a j) := by
            rw [ENNReal.ofReal_toReal hfin]
      _ = ENNReal.ofReal (L * a j) := by
            rw [← ENNReal.ofReal_mul hL.le]
  have hsumList : (js.map fun j =>
      eLpNorm (fun x => v x - bcZCubePoincareEdgeAverage j c L v x) 2
        (volume.restrict Q)).sum =
      ∑ j : Fin d, eLpNorm (fun x =>
        v x - bcZCubePoincareEdgeAverage j c L v x) 2 (volume.restrict Q) := by
    dsimp [js]
    rw [← Finset.univ.toList_toFinset,
      List.sum_toFinset _ Finset.univ.nodup_toList]
    simp
  have hsumBound : (js.map fun j =>
      eLpNorm (fun x => v x - bcZCubePoincareEdgeAverage j c L v x) 2
        (volume.restrict Q)).sum ≤
      ENNReal.ofReal (Real.sqrt (d : ℝ) * L) *
        eLpNorm Dv 2 (volume.restrict Q) := by
    rw [hsumList]
    calc
      _ ≤ ∑ j : Fin d, ENNReal.ofReal (L * a j) :=
        Finset.sum_le_sum fun j _ => hterm j
      _ = ENNReal.ofReal (L * ∑ j : Fin d, a j) := by
        calc
          _ = ENNReal.ofReal (∑ j : Fin d, L * a j) :=
            (ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
              (fun j _ => mul_nonneg hL.le ENNReal.toReal_nonneg)).symm
          _ = _ := by congr 1; simp only [Finset.mul_sum]
      _ ≤ ENNReal.ofReal (Real.sqrt (d : ℝ) * L) *
          eLpNorm Dv 2 (volume.restrict Q) := by
        rw [← ENNReal.ofReal_toReal hDv.eLpNorm_ne_top]
        rw [← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) hL.le)]
        apply ENNReal.ofReal_le_ofReal
        calc
          L * ∑ j : Fin d, a j ≤
              L * (Real.sqrt (d : ℝ) * (eLpNorm Dv 2
                (volume.restrict Q)).toReal) := mul_le_mul_of_nonneg_left hcs hL.le
          _ = Real.sqrt (d : ℝ) * L * (eLpNorm Dv 2
              (volume.restrict Q)).toReal := by ring
  have htelescope := bcZCubePoincareComposeEdgeAverages_telescope
    hd c L hL Q hQ js v hv
  have hmean := bcZCubePoincareComposeEdgeAverages_eq_mean
    hd c L hL Q hQ v hv
  rw [hmean] at htelescope
  exact htelescope.trans hsumBound

/-- Prove the coordinate-average half of the explicit cube Poincaré estimate (the cube poincare
scaling step in the proof of the momentum fluctuation bound with its side-length factor). -/
theorem bc_z_cube_poincare_coordinate_average_bound {d : ℕ} (hd : 0 < d)
    (c : GKEK.Pos d) (L : ℝ) (hL : 0 < L) (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < L / 2})
    (hQ_open : IsOpen Q) (v : GKEK.Pos d → ℝ) (Dv : GKEK.Pos d → GKEK.Pos d)
    (hv : MemLp v (2 : ℝ≥0∞) (volume.restrict Q))
    (hDv : MemLp Dv (2 : ℝ≥0∞) (volume.restrict Q))
    (hweak : TauCeti.HasWeakFDerivOn volume ⟨Q, hQ_open⟩ v
      (fun x => innerSL ℝ (Dv x))) :
    ∀ j : Fin d,
      eLpNorm (fun x => v x - (1 / L) *
        ∫ t in Set.Ioo (c j - L / 2) (c j + L / 2),
          v (x + (t - x j) • EuclideanSpace.single j 1) ∂volume) 2
          (volume.restrict Q) ≤
        ENNReal.ofReal L * eLpNorm (fun x => (Dv x) j) 2 (volume.restrict Q) := by
  intro j
  exact bcZCubePoincare_coordinate_bound hd j c L hL Q hQ hQ_open v Dv hv hDv hweak

/-- The coordinate and full-cube mean estimates with their explicit side-length factors (the cube
poincare scaling step in the proof of the momentum fluctuation bound with its side-length factor).
-/
theorem bc_z_cube_poincare_scaling {d : ℕ} (hd : 0 < d) (c : GKEK.Pos d)
    (L : ℝ) (hL : 0 < L) (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < L / 2})
    (hQ_open : IsOpen Q) (v : GKEK.Pos d → ℝ) (Dv : GKEK.Pos d → GKEK.Pos d)
    (hv : MemLp v (2 : ℝ≥0∞) (volume.restrict Q))
    (hDv : MemLp Dv (2 : ℝ≥0∞) (volume.restrict Q))
    (hweak : TauCeti.HasWeakFDerivOn volume ⟨Q, hQ_open⟩ v
      (fun x => innerSL ℝ (Dv x))) :
    ∀ j : Fin d, (let E_j : GKEK.Pos d → ℝ := fun x => (1 / L) *
        (∫ t in Set.Ioo (c j - L / 2) (c j + L / 2),
          v (x + (t - x j) • EuclideanSpace.single j 1) ∂volume);
      eLpNorm (fun x => v x - E_j x) 2 (volume.restrict Q) ≤
          ENNReal.ofReal L * eLpNorm (fun x => (Dv x) j) 2 (volume.restrict Q) ∧
        eLpNorm (fun x => v x - (∫ x in Q, v x ∂volume) / L ^ d) 2
          (volume.restrict Q) ≤
          ENNReal.ofReal (Real.sqrt (d : ℝ) * L) * eLpNorm Dv 2
            (volume.restrict Q)) := by
  intro j
  dsimp only
  constructor
  · exact bc_z_cube_poincare_coordinate_average_bound hd c L hL Q hQ hQ_open
      v Dv hv hDv hweak j
  · exact bcZCubePoincare_mean_bound hd c L hL Q hQ hQ_open v Dv hv hDv hweak


end GKEK.Internal.Wells
