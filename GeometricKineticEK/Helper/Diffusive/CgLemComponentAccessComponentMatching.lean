/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CgEqComponentLateralGap
public import GeometricKineticEK.Helper.Diffusive.Defs
public import GeometricKineticEK.Helper.Std.StdConvexBoundaryGraph
public import GeometricKineticEK.Helper.Standing.AssmTerminalsDiffusivePlacement
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Matching separator values across the bridge boundary
-/

@[expose] public section

open Set Topology Metric
open Bornology
open scoped ContDiff

namespace GKEK.Internal.Diffusive

private noncomputable def componentMatchingChartHomeo {d : ℕ}
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (z : GKEK.Phase d) :
    GKEK.Chart (2 * d - 1) ≃ₜ GKEK.Phase d where
  toFun c := z + P c
  invFun x := P.symm (x - z)
  left_inv c := by simp
  right_inv x := by simp
  continuous_toFun := continuous_const.add P.continuous
  continuous_invFun := P.symm.continuous.comp (continuous_id.sub continuous_const)

private noncomputable def componentMatchingChartAffine {d : ℕ}
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (z : GKEK.Phase d) :
    GKEK.Chart (2 * d - 1) →ᵃ[ℝ] GKEK.Phase d where
  toFun c := z + P c
  linear := P.toContinuousLinearMap.toLinearMap
  map_vadd' c v := by
    change z + P (v + c) = P v + (z + P c)
    simp only [map_add]
    abel

private theorem componentMatching_sublevel_convex_open
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : F → ℝ) (hg : ConvexOn ℝ Set.univ g) (hgc : Continuous g)
    (r : ℝ) : Convex ℝ {x : F | g x < r} ∧ IsOpen {x : F | g x < r} := by
  constructor
  · simpa using hg.convex_lt r
  · exact isOpen_lt hgc continuous_const

private theorem componentMatching_profile_continuous
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F]
    (g : F → ℝ) (hg : ConvexOn ℝ Set.univ g) : Continuous g := by
  have hc := hg.continuousOn_interior
  simpa using hc

private theorem componentMatching_open_convex_regular
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Set F) (hs : Convex ℝ s) (ho : IsOpen s)
    (hne : (interior s).Nonempty) : s = interior (closure s) := by
  calc
    s = interior s := ho.interior_eq.symm
    _ = interior (closure s) :=
      (hs.interior_closure_eq_interior_of_nonempty_interior hne).symm

private theorem componentMatching_longitudinalCoordinate {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar : ℝ) (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (r₀ : ℝ) (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (omegaMod : ℝ → ℝ) (hγ : 0 < γ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource
      hd U γ qa qb z n E P
      Hstar a rstar r₀ IY g G omegaMod) :
    ∀ x : GKEK.Phase d,
      inner ℝ n (x - z) = (WithLp.ofLp (P.symm (x - z))).1 := by
  classical
  rcases hGeometry.chart with ⟨hn, hnp, hE, ha, hP⟩
  have hnormp : ‖n.p‖ ≠ 0 := norm_ne_zero_iff.mpr hnp
  have ha0 : a ≠ 0 := by
    rw [ha]
    exact mul_ne_zero hγ.ne' (pow_ne_zero 2 hnormp)
  have hM : inner ℝ n (GKEK.Mγ γ n) = a := by
    rw [ha]
    simp [GKEK.Mγ, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
      inner_add_right, inner_neg_right, inner_smul_right, real_inner_comm]
  have hnw : inner ℝ n (a⁻¹ • GKEK.Mγ γ n) = 1 := by
    rw [inner_smul_right, hM]
    exact inv_mul_cancel₀ ha0
  have hfirst (c : GKEK.Chart (2 * d - 1)) :
      (WithLp.ofLp c).1 = inner ℝ n (P c) := by
    rw [← WithLp.toLp_ofLp (p := 2) c]
    rw [hP]
    simp [inner_add_right, inner_smul_right, hE, hnw]
  intro x
  have hc := hfirst (P.symm (x - z))
  rw [P.apply_symm_apply] at hc
  exact hc.symm

private theorem componentMatching_cutoff_locally_constant
    {g : ℝ → ℝ} {phi : ℝ → ℝ} {a b r s : ℝ}
    (hg : Continuous g) (hlevel : {t | g t < r} = Set.Ioo a b)
    (hleft : ∀ t ∈ Set.Iic a, phi t = 1)
    (hright : ∀ t ∈ Set.Ici b, phi t = 0)
    (hab0 : a < 0 ∧ 0 < b)
    (hs : r < g s) :
    ∃ V : Set ℝ, IsOpen V ∧ s ∈ V ∧
      (∀ t ∈ V, phi t = phi s) ∧ (phi s = 1 ∨ phi s = 0) := by
  have hsub : Set.Ioo a b ⊆ {t | g t ≤ r} := by
    intro t ht
    have : t ∈ {t | g t < r} := by simpa [hlevel] using ht
    change g t < r at this
    exact this.le
  have hclosed : IsClosed {t | g t ≤ r} :=
    isClosed_Iic.preimage hg
  have hab : a < b := lt_trans hab0.1 hab0.2
  have ha_mem : a ∈ closure (Set.Ioo a b) := by
    rw [closure_Ioo hab.ne]
    exact left_mem_Icc.mpr hab.le
  have hb_mem : b ∈ closure (Set.Ioo a b) := by
    rw [closure_Ioo hab.ne]
    exact right_mem_Icc.mpr hab.le
  have hga_le : g a ≤ r := closure_minimal hsub hclosed ha_mem
  have hgb_le : g b ≤ r := closure_minimal hsub hclosed hb_mem
  have hga_ge : r ≤ g a := by
    have hnot : a ∉ {t | g t < r} := by rw [hlevel]; simp
    exact le_of_not_gt hnot
  have hgb_ge : r ≤ g b := by
    have hnot : b ∉ {t | g t < r} := by rw [hlevel]; simp
    exact le_of_not_gt hnot
  have hga : g a = r := le_antisymm hga_le hga_ge
  have hgb : g b = r := le_antisymm hgb_le hgb_ge
  have hnotI : s ∉ Set.Ioo a b := by
    intro h
    have hgs : s ∈ {t | g t < r} := by rw [hlevel]; exact h
    change g s < r at hgs
    linarith
  have hside : s ≤ a ∨ b ≤ s := by
    simp only [Set.mem_Ioo, not_and_or, not_lt] at hnotI
    exact hnotI
  rcases hside with hleftSide | hrightSide
  · have hsa : s < a := by
      rcases lt_or_eq_of_le hleftSide with hlt | heq
      · exact hlt
      · subst s
        rw [hga] at hs
        linarith
    refine ⟨Set.Iio a, isOpen_Iio, hsa, ?_, ?_⟩
    · intro t ht
      exact (hleft t (Set.mem_Iic.mpr ht.le)).trans
        (hleft s (Set.mem_Iic.mpr hsa.le)).symm
    · left
      exact hleft s (Set.mem_Iic.mpr hsa.le)
  · have hbs : b < s := by
      rcases lt_or_eq_of_le hrightSide with hlt | heq
      · exact hlt
      · subst s
        rw [hgb] at hs
        linarith
    refine ⟨Set.Ioi b, isOpen_Ioi, hbs, ?_, ?_⟩
    · intro t ht
      exact (hright t (Set.mem_Ici.mpr ht.le)).trans
        (hright s (Set.mem_Ici.mpr hbs.le)).symm
    · right
      exact hright s (Set.mem_Ici.mpr hbs.le)

private theorem componentMatching_cutoff_sides
    {g : ℝ → ℝ} {phi : ℝ → ℝ} {a b r s : ℝ}
    (hlevel : {t | g t < r} = Set.Ioo a b)
    (hleft : ∀ t ∈ Set.Iic a, phi t = 1)
    (hright : ∀ t ∈ Set.Ici b, phi t = 0)
    (hab : a < b) (hs : r < g s) :
    (phi s = 1 ↔ ∀ t ∈ Set.Ioo a b, s ≤ t) ∧
      (phi s = 0 ↔ ∀ t ∈ Set.Ioo a b, t ≤ s) := by
  have hnot : s ∉ Set.Ioo a b := by
    intro h
    have hs' : s ∈ {t | g t < r} := by rw [hlevel]; exact h
    change g s < r at hs'
    linarith
  have hside : s ≤ a ∨ b ≤ s := by
    simpa only [Set.mem_Ioo, not_and_or, not_lt] using hnot
  have hleft_iff : phi s = 1 ↔ ∀ t ∈ Set.Ioo a b, s ≤ t := by
    constructor
    · intro hphi
      rcases hside with hsa | hbs
      · exact fun t ht => le_trans hsa (le_of_lt ht.1)
      · have hzero := hright s (Set.mem_Ici.mpr hbs)
        rw [hzero] at hphi
        norm_num at hphi
    · intro hall
      have hsa : s ≤ a := by
        by_contra hnotle
        have has : a < s := lt_of_not_ge hnotle
        obtain ⟨t, hat, hts⟩ := exists_between (lt_min has hab)
        have htI : t ∈ Set.Ioo a b := ⟨hat, lt_of_lt_of_le hts (min_le_right _ _)⟩
        have hst := hall t htI
        exact (not_le_of_gt (lt_of_lt_of_le hts (min_le_left _ _))) hst
      exact hleft s (Set.mem_Iic.mpr hsa)
  have hright_iff : phi s = 0 ↔ ∀ t ∈ Set.Ioo a b, t ≤ s := by
    constructor
    · intro hphi
      rcases hside with hsa | hbs
      · have hone := hleft s (Set.mem_Iic.mpr hsa)
        rw [hone] at hphi
        norm_num at hphi
      · exact fun t ht => le_trans (le_of_lt ht.2) hbs
    · intro hall
      have hbs : b ≤ s := by
        by_contra hnotle
        have hsb : s < b := lt_of_not_ge hnotle
        obtain ⟨t, hst, htb⟩ := exists_between (max_lt_iff.mpr ⟨hab, hsb⟩)
        have htI : t ∈ Set.Ioo a b := ⟨lt_of_le_of_lt (le_max_left _ _) hst, htb⟩
        have hts := hall t htI
        exact (not_le_of_gt (lt_of_le_of_lt (le_max_right _ _) hst)) hts
      exact hright s (Set.mem_Ici.mpr hbs)
  exact ⟨hleft_iff, hright_iff⟩

-- The frozen geometry source nests its profile and component-separation clauses deeply.
set_option maxHeartbeats 400000 in
private theorem componentMatching_bridgeGeometry {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar : ℝ) (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (r₀ : ℝ) (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (omegaMod : ℝ → ℝ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource
      hd U γ qa qb z n E P Hstar a rstar r₀ IY g G omegaMod) :
    let N : Set (GKEK.Phase d) :=
      (fun c => z + P c) '' ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2))
    IsOpen N ∧ Convex ℝ N ∧ IsCompact (closure N) ∧
      (interior (closure N)).Nonempty ∧ N = interior (closure N) := by
  classical
  dsimp
  rcases hGeometry.profiles1 with ⟨hr₀, hgconv, hGconv, _⟩
  rcases hGeometry.profiles2 with ⟨_, hgzero, hGzero, hgbdd⟩
  rcases hGeometry.profiles3 with ⟨hGBdd, _, _, _⟩
  rcases hGeometry.profiles4 with ⟨_, _, _, hrstar⟩
  rcases hGeometry.profiles5 with ⟨h4r, _, hI, _⟩
  have hI1 : IY.1 = {s | g s < 4 * rstar} := congrArg Prod.fst hI
  have hI2 : IY.2 = {y | G y < rstar} := congrArg Prod.snd hI
  have hgcont : Continuous g := componentMatching_profile_continuous g hgconv
  have hGcont : Continuous G := componentMatching_profile_continuous G hGconv
  have hIproperties := componentMatching_sublevel_convex_open g hgconv hgcont (4 * rstar)
  have hYproperties := componentMatching_sublevel_convex_open G hGconv hGcont rstar
  have hIconv : Convex ℝ IY.1 := by rw [hI1]; exact hIproperties.1
  have hIopen : IsOpen IY.1 := by rw [hI1]; exact hIproperties.2
  have hYconv : Convex ℝ IY.2 := by rw [hI2]; exact hYproperties.1
  have hYopen : IsOpen IY.2 := by rw [hI2]; exact hYproperties.2
  have hrstar0 : 0 < rstar := by linarith [hr₀, h4r]
  have hrstar_r₀ : rstar < r₀ := by linarith [h4r]
  have hgbddI : IsBounded IY.1 := by
    apply hgbdd.subset
    rw [hI1]
    intro s hs
    simp only [Set.mem_ofPred_eq] at hs ⊢
    linarith
  have hGBddY : IsBounded IY.2 := by
    apply hGBdd.subset
    rw [hI2]
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy ⊢
    linarith
  let S : Set (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) := IY.1 ×ˢ IY.2
  let H : GKEK.Chart (2 * d - 1) ≃ₜ
      (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) :=
    WithLp.homeomorphProd 2 ℝ (EuclideanSpace ℝ (Fin (2 * d - 1)))
  let Q : Set (GKEK.Chart (2 * d - 1)) :=
    (WithLp.toLp 2) '' S
  let Φ := componentMatchingChartHomeo P z
  let Ψ := componentMatchingChartAffine P z
  let N : Set (GKEK.Phase d) := Φ '' Q
  have hSopen : IsOpen S := hIopen.prod hYopen
  have hSconv : Convex ℝ S := hIconv.prod hYconv
  have hSbdd : IsBounded S := hgbddI.prod hGBddY
  have hQopen : IsOpen Q := by
    change IsOpen (H.symm '' S)
    exact H.symm.isOpenMap S hSopen
  have hQconv : Convex ℝ Q := by
    change Convex ℝ ((WithLp.linearEquiv 2 ℝ
      (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)))).symm.toLinearMap '' S)
    exact hSconv.linear_image _
  have hQbdd : IsBounded Q := by
    change IsBounded ((WithLp.toLp 2) '' S)
    exact (WithLp.prod_lipschitzWith_toLp 2 ℝ
      (EuclideanSpace ℝ (Fin (2 * d - 1)))).isBounded_image hSbdd
  have hNopen : IsOpen N := Φ.isOpenMap Q hQopen
  have hNconv : Convex ℝ N := Convex.affine_image Ψ hQconv
  have htranslate : LipschitzWith 1 (fun x : GKEK.Phase d => z + x) := by
    refine lipschitzWith_iff_dist_le_mul.mpr ?_
    intro x y
    simp [dist_eq_norm]
  have hNbounded : IsBounded N := by
    change IsBounded (Φ '' Q)
    simpa [Φ, componentMatchingChartHomeo, Set.image_image] using
      htranslate.isBounded_image
        ((P.toContinuousLinearMap.lipschitzWith).isBounded_image hQbdd)
  have hKcompact : IsCompact (closure N) :=
    isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hNbounded.closure⟩
  have hg0 : 0 ∈ IY.1 := by
    rw [hI1]
    simp only [Set.mem_ofPred_eq, hgzero]
    linarith
  have hG0 : 0 ∈ IY.2 := by
    rw [hI2]
    simp only [Set.mem_ofPred_eq, hGzero]
    exact hrstar0
  have hzQ : WithLp.toLp 2 (0, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))) ∈ Q := by
    refine ⟨(0, 0), ⟨hg0, hG0⟩, rfl⟩
  have hzN : z ∈ N := by
    refine ⟨WithLp.toLp 2 (0, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))), hzQ, ?_⟩
    simp [Φ, componentMatchingChartHomeo]
  have hzInteriorN : z ∈ interior N :=
    mem_interior_iff_mem_nhds.mpr (hNopen.mem_nhds hzN)
  have hzInteriorK : z ∈ interior (closure N) :=
    (interior_maximal subset_closure hNopen) hzN
  have hNinterior : N = interior (closure N) :=
    componentMatching_open_convex_regular N hNconv hNopen ⟨z, hzInteriorN⟩
  exact ⟨hNopen, hNconv, hKcompact, ⟨z, hzInteriorK⟩, hNinterior⟩

private theorem componentMatching_closureCoordinates {d : ℕ}
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (z : GKEK.Phase d)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))) :
    let N : Set (GKEK.Phase d) :=
      (fun c => z + P c) '' ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2))
    ∀ x, x ∈ closure N ↔
      (WithLp.ofLp (P.symm (x - z))) ∈ closure IY.1 ×ˢ closure IY.2 := by
  classical
  dsimp
  let H := WithLp.homeomorphProd 2 ℝ (EuclideanSpace ℝ (Fin (2 * d - 1)))
  let Φ := componentMatchingChartHomeo P z
  let S : Set (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) := IY.1 ×ˢ IY.2
  let Q : Set (GKEK.Chart (2 * d - 1)) := (WithLp.toLp 2) '' S
  have hQ : Q = H ⁻¹' S := by
    ext c
    change c ∈ (WithLp.toLp 2) '' S ↔ WithLp.ofLp c ∈ S
    constructor
    · rintro ⟨p, hp, hpc⟩
      simpa [← hpc] using hp
    · intro hc
      exact ⟨WithLp.ofLp c, hc, by simp⟩
  have hN : (fun c => z + P c) '' Q = Φ '' Q := rfl
  have hNclosure :
      closure ((fun c => z + P c) '' Q) = Φ '' closure Q := by
    rw [hN]
    exact (Φ.image_closure Q).symm
  have hQclosure : closure Q = H ⁻¹' closure S := by
    rw [hQ]
    exact (H.preimage_closure S).symm
  intro x
  rw [hNclosure]
  have himage : x ∈ Φ '' closure Q ↔ Φ.symm x ∈ closure Q := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨Φ.symm x, hx, by simp⟩
  rw [himage, hQclosure]
  change H (Φ.symm x) ∈ closure S ↔ _
  change (WithLp.ofLp (P.symm (x - z))) ∈ closure S ↔ _
  rw [closure_prod_eq]

private theorem componentMatching_membershipCoordinates {d : ℕ}
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (z : GKEK.Phase d)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))) :
    let N : Set (GKEK.Phase d) :=
      (fun c => z + P c) '' ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2))
    ∀ x, x ∈ N ↔
      (WithLp.ofLp (P.symm (x - z))) ∈ IY.1 ×ˢ IY.2 := by
  classical
  dsimp
  let H := WithLp.homeomorphProd 2 ℝ (EuclideanSpace ℝ (Fin (2 * d - 1)))
  let Φ := componentMatchingChartHomeo P z
  let S : Set (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) := IY.1 ×ˢ IY.2
  let Q : Set (GKEK.Chart (2 * d - 1)) := (WithLp.toLp 2) '' S
  have hQ : Q = H ⁻¹' S := by
    ext c
    change c ∈ (WithLp.toLp 2) '' S ↔ WithLp.ofLp c ∈ S
    constructor
    · rintro ⟨p, hp, hpc⟩
      simpa [← hpc] using hp
    · intro hc
      exact ⟨WithLp.ofLp c, hc, by simp⟩
  have hN : (fun c => z + P c) '' Q = Φ '' Q := rfl
  intro x
  rw [hN]
  have himage : x ∈ Φ '' Q ↔ Φ.symm x ∈ Q := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨Φ.symm x, hx, by simp⟩
  rw [himage, hQ]
  change H (Φ.symm x) ∈ S ↔ _
  change (WithLp.ofLp (P.symm (x - z))) ∈ S ↔ _
  rfl

set_option linter.unusedVariables false in
/-- The component matching step in the proof of Lemma (cg:lem:component-access): construct the
smooth separator by matching the bridge profile with labels of the exterior components. -/
theorem componentMatching {d : ℕ} (hd : Module.finrank ℝ (GKEK.Phase d)=(2*d-1)+1) (U : GKEK.Pos d → ℝ) (γ : ℝ) (qa qb : GKEK.Pos d) (z n : GKEK.Phase d) (E : EuclideanSpace ℝ (Fin (2*d-1)) →ₗᵢ[ℝ] GKEK.Phase d) (P : GKEK.Chart (2*d-1) ≃L[ℝ] GKEK.Phase d) (Hstar a rstar : ℝ) (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2*d-1)))) (hStanding : GKEK.Standing U qa qb) (lamA lamB : ℝ) (A B : Set (GKEK.Phase d)) (hA : GKEK.IsTerminal U lamA qa A) (hB : GKEK.IsTerminal U lamB qb B) (hTerminalPlacement : Disjoint (A ∪ B) (closure ((fun c : GKEK.Chart (2*d-1) => z + P c) '' ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2)))) ∧ ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hstar-rstar) (r₀ : ℝ) (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2*d-1)) → ℝ) (omegaMod : ℝ → ℝ) (hγ : 0 < γ) (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource hd U γ qa qb z n E P Hstar a rstar r₀ IY g G omegaMod) (phi₀ : ℝ → ℝ) (scMinus scPlus : ℝ) (hPhi : ContDiff ℝ ∞ phi₀ ∧ (∀ (s : ℝ), phi₀ s∈Set.Icc (0:ℝ) 1) ∧ (∀ s ∈ Set.Iic scMinus, phi₀ s=1) ∧ (∀ s ∈ Set.Ici scPlus, phi₀ s=0) ∧ {s | g s<rstar/8}=Set.Ioo scMinus scPlus ∧ StrictAntiOn phi₀ (Set.Ioo scMinus scPlus) ∧ phi₀ 0=1/2 ∧ deriv phi₀ 0<0) : let W : Set (GKEK.Phase d) := {x | GKEK.ham U x < Hstar+rstar/8}; let N : Set (GKEK.Phase d) := (fun c => z+P c) '' ((WithLp.toLp 2) '' (IY.1×ˢIY.2)); let sOf : GKEK.Phase d → ℝ := fun x => inner ℝ n (x-z); let Ic : Set ℝ := {s | (g) s<rstar/8}; let A_N : Set (GKEK.Phase d) := (GKEK.Internal.Assembly.ekSideSets U z n (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0) Hstar rstar N phi₀).1; let B_N : Set (GKEK.Phase d) := (GKEK.Internal.Assembly.ekSideSets U z n (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0) Hstar rstar N phi₀).2; ∃ F : GKEK.Phase d → ℝ, ContDiffOn ℝ ∞ F W ∧ (∀ x, F x∈Set.Icc (0:ℝ) 1) ∧ (∀ x∈W∩closure N, ∃ s∈closure IY.1, ∃ y∈closure IY.2, x=z+P (WithLp.toLp 2 (s,y)) ∧ F x=phi₀ s) ∧ (∀ x∈W\closure N, let C := connectedComponentIn (W\closure N) x; (∀ y∈C, (((closure C∩A_N).Nonempty → F y=1) ∧ (¬(closure C∩A_N).Nonempty → F y=0))) ∧ ¬((closure C∩A_N).Nonempty ∧ (closure C∩B_N).Nonempty)) ∧ ∃ OA OB : Set (GKEK.Phase d), IsOpen OA ∧ IsOpen OB ∧ A⊆OA ∧ B⊆OB ∧ (∀ x∈OA, F x=1) ∧ (∀ x∈OB, F x=0) := by
  classical
  rcases hPhi with ⟨hφsmooth, hφrange, hφleft, hφright, hφlevel,
    hφanti, hφzero, hφderiv⟩
  let W : Set (GKEK.Phase d) := {x | GKEK.ham U x < Hstar + rstar / 8}
  let N : Set (GKEK.Phase d) :=
    (fun c => z + P c) '' ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2))
  let K : Set (GKEK.Phase d) := closure N
  let sOf : GKEK.Phase d → ℝ := fun x => inner ℝ n (x - z)
  let Ic : Set ℝ := {s | g s < rstar / 8}
  let ANsource : Set (GKEK.Phase d) :=
    {GKEK.Phase.mk qa 0} ∪
      {x ∈ frontier N ∩ W | ∀ s ∈ Ic, sOf x ≤ s}
  let BNsource : Set (GKEK.Phase d) :=
    {GKEK.Phase.mk qb 0} ∪
      {x ∈ frontier N ∩ W | ∀ s ∈ Ic, s ≤ sOf x}
  let AN : Set (GKEK.Phase d) :=
    (GKEK.Internal.Assembly.ekSideSets U z n (GKEK.Phase.mk qa 0)
      (GKEK.Phase.mk qb 0) Hstar rstar N phi₀).1
  let BN : Set (GKEK.Phase d) :=
    (GKEK.Internal.Assembly.ekSideSets U z n (GKEK.Phase.mk qa 0)
      (GKEK.Phase.mk qb 0) Hstar rstar N phi₀).2
  let ext : Set (GKEK.Phase d) := W \ K
  let F : GKEK.Phase d → ℝ := fun x =>
    if x ∈ K then phi₀ (sOf x)
    else if (closure (connectedComponentIn ext x) ∩ AN).Nonempty then 1 else 0
  have hhamCont : Continuous (GKEK.ham U) := by
    have hUcont := hStanding.lip.continuous
    change Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.fst x)
      exact WithLp.continuous_fst 2 _ _
    have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.snd x)
      exact WithLp.continuous_snd 2 _ _
    have hkin : Continuous (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) :=
      ((continuous_norm.comp hp).pow 2).div_const 2
    exact (hUcont.comp hq).add hkin
  have hWopen : IsOpen W := isOpen_lt hhamCont continuous_const
  rcases componentMatching_bridgeGeometry hd U γ qa qb z n E P Hstar a rstar IY
      r₀ g G omegaMod hGeometry with ⟨hNopen, hNconv, hKcompact, hKinterior, hNregular⟩
  have hKclosed : IsClosed K := isClosed_closure
  have hKconv : Convex ℝ K := hNconv.closure
  have hKfull : (interior K).Nonempty := hKinterior
  have hNopen' : IsOpen N := by simpa [N] using hNopen
  have hNregular' : N = interior K := by simpa [N, K] using hNregular
  rcases hGeometry.profiles1 with ⟨hr₀, hgconv, hGconv, hgnonneg⟩
  rcases hGeometry.profiles2 with ⟨hGnonneg, hgzero, hGzero, hgbounded⟩
  rcases hGeometry.profiles3 with ⟨hGBounded, hHs, hωmono, hωnonneg⟩
  rcases hGeometry.profiles4 with ⟨hωzero, hωlimit, hsplitBound, hrstar⟩
  rcases hGeometry.profiles5 with ⟨h4r, hωsmall, hI, hGlobal⟩
  have hI1 : IY.1 = {s | g s < 4 * rstar} := congrArg Prod.fst hI
  have hI2 : IY.2 = {y | G y < rstar} := congrArg Prod.snd hI
  have hgcont : Continuous g := componentMatching_profile_continuous g hgconv
  have hGcont : Continuous G := componentMatching_profile_continuous G hGconv
  have hrstar0 : 0 < rstar := hrstar
  have hsplit : ∀ s y, g s < r₀ → G y < r₀ →
      GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) =
        Hstar - g s + G y +
          (GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hstar - g s + G y)) := by
    intro s y hs hy
    ring
  have hR : ∀ s y, g s < r₀ → G y < r₀ →
      |GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hstar - g s + G y)| ≤
        omegaMod (g s) + omegaMod (G y) := by
    intro s y hs hy
    exact hsplitBound s y hs hy
  have hmodulus : ∀ t, 0 ≤ t → t ≤ 4 * rstar → omegaMod t ≤ t / 8 := by
    intro t ht0 ht
    exact hωsmall t ⟨ht0, ht⟩
  have hgapAtLateral : ∀ s y, g s ≤ rstar / 8 → G y = rstar →
      Hstar + 47 * rstar / 64 ≤
        GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) := by
    intro s y hgs hGy
    exact GKEK.Internal.Diffusive.componentLateralGap U z P g G
      (fun s y => GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) -
        (Hstar - g s + G y)) omegaMod r₀ rstar Hstar hrstar h4r hHs
      (by intro s' y' hs hy; exact hsplit s' y' hs hy)
      (by intro s' y' hs hy; exact hR s' y' hs hy)
      hmodulus s y (le_trans (hgnonneg s) (by linarith)) hgs
      (hGnonneg y) hGy
  have hboundaryActive : ∀ x, x ∈ frontier N → x ∈ W → rstar / 8 < g (sOf x) := by
    intro x hxFront hxW
    have hxK : x ∈ K := by
      have hx' : x ∈ closure N \ interior N := by
        rw [closure_sdiff_interior]
        exact hxFront
      exact hx'.1
    have hxnotN : x ∉ N := by
      intro hxN
      have hxempty : x ∈ N ∩ frontier N := ⟨hxN, hxFront⟩
      rw [hNopen'.inter_frontier_eq] at hxempty
      simp at hxempty
    have hcoords :
        (WithLp.ofLp (P.symm (x - z))) ∈ closure IY.1 ×ˢ closure IY.2 := by
      exact (componentMatching_closureCoordinates P z IY x).mp hxK
    have hcoords' := hcoords
    simp only [Set.mem_prod] at hcoords'
    let s := (WithLp.ofLp (P.symm (x - z))).1
    let y := (WithLp.ofLp (P.symm (x - z))).2
    have hscl : s ∈ closure IY.1 := hcoords'.1
    have hycl : y ∈ closure IY.2 := hcoords'.2
    have hrepr : x = z + P (WithLp.toLp 2 (s, y)) := by
      dsimp [s, y]
      calc
        x = z + (x - z) := by abel
        _ = z + P (P.symm (x - z)) := by rw [P.apply_symm_apply]
        _ = z + P (WithLp.toLp 2 (WithLp.ofLp (P.symm (x - z)))) := by simp
    have hcoordS : sOf x = s := by
      change inner ℝ n (x - z) = (WithLp.ofLp (P.symm (x - z))).1
      exact componentMatching_longitudinalCoordinate hd U γ qa qb z n E P
        Hstar a rstar IY r₀ g G omegaMod hγ hGeometry x
    by_contra hnot
    have hgs : g s ≤ rstar / 8 := le_of_not_gt (by simpa [hcoordS] using hnot)
    have hGle : G y ≤ rstar := by
      have hset : IsClosed {v | G v ≤ rstar} := isClosed_le hGcont continuous_const
      have hsub : IY.2 ⊆ {v | G v ≤ rstar} := by
        rw [hI2]
        intro v hv
        exact (show G v < rstar from hv).le
      have : closure IY.2 ⊆ {v | G v ≤ rstar} := closure_minimal hsub hset
      exact this hycl
    have hGge : rstar ≤ G y := by
      by_contra hlt
      have hyI : y ∈ IY.2 := by
        rw [hI2]
        exact lt_of_not_ge hlt
      have hsI : s ∈ IY.1 := by
        rw [hI1]
        change g s < 4 * rstar
        nlinarith [hgs, hrstar]
      have hxN' : x ∈ N := by
        change x ∈ (fun c => z + P c) '' ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2))
        refine ⟨WithLp.toLp 2 (s, y), ?_, hrepr.symm⟩
        exact ⟨(s, y), ⟨hsI, hyI⟩, rfl⟩
      exact hxnotN hxN'
    have hGeq : G y = rstar := le_antisymm hGle hGge
    have henergy := hgapAtLateral s y hgs hGeq
    have hxW' : GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) < Hstar + rstar / 8 := by
      simpa [W, hrepr] using hxW
    linarith
  have hscSides : scMinus < 0 ∧ 0 < scPlus := by
    have hleft0 : ¬ 0 ≤ scMinus := by
      intro h
      have hval := hφleft 0 (Set.mem_Iic.mpr h)
      rw [hφzero] at hval
      norm_num at hval
    have hright0 : ¬ scPlus ≤ 0 := by
      intro h
      have hval := hφright 0 (Set.mem_Ici.mpr h)
      rw [hφzero] at hval
      norm_num at hval
    exact ⟨lt_of_not_ge hleft0, lt_of_not_ge hright0⟩
  have hscorder : scMinus < scPlus := lt_trans hscSides.1 hscSides.2
  have hsideCut : ∀ s, rstar / 8 < g s →
      (phi₀ s = 1 ↔ ∀ t ∈ Ic, s ≤ t) ∧
        (phi₀ s = 0 ↔ ∀ t ∈ Ic, t ≤ s) := by
    intro s hs
    simpa [Ic, hφlevel] using
      componentMatching_cutoff_sides hφlevel hφleft hφright hscorder hs
  have hANeq : AN = ANsource := by
    ext x
    change (x = GKEK.Phase.mk qa 0 ∨
        (x ∈ frontier N ∧ x ∈ W ∧ phi₀ (sOf x) = 1)) ↔
      (x = GKEK.Phase.mk qa 0 ∨
        ((x ∈ frontier N ∧ x ∈ W) ∧ ∀ s ∈ Ic, sOf x ≤ s))
    constructor
    · rintro (hxa | ⟨hxFront, hxW, hphi⟩)
      · exact Or.inl hxa
      · right
        refine ⟨⟨hxFront, hxW⟩, ?_⟩
        exact (hsideCut (sOf x) (hboundaryActive x hxFront hxW)).1.mp hphi
    · rintro (hxa | ⟨⟨hxFront, hxW⟩, hall⟩)
      · exact Or.inl hxa
      · right
        exact ⟨hxFront, hxW, (hsideCut (sOf x)
          (hboundaryActive x hxFront hxW)).1.mpr hall⟩
  have hBNeq : BN = BNsource := by
    ext x
    change (x = GKEK.Phase.mk qb 0 ∨
        (x ∈ frontier N ∧ x ∈ W ∧ phi₀ (sOf x) = 0)) ↔
      (x = GKEK.Phase.mk qb 0 ∨
        ((x ∈ frontier N ∧ x ∈ W) ∧ ∀ s ∈ Ic, s ≤ sOf x))
    constructor
    · rintro (hxb | ⟨hxFront, hxW, hphi⟩)
      · exact Or.inl hxb
      · right
        refine ⟨⟨hxFront, hxW⟩, ?_⟩
        exact (hsideCut (sOf x) (hboundaryActive x hxFront hxW)).2.mp hphi
    · rintro (hxb | ⟨⟨hxFront, hxW⟩, hall⟩)
      · exact Or.inl hxb
      · right
        exact ⟨hxFront, hxW, (hsideCut (sOf x)
          (hboundaryActive x hxFront hxW)).2.mpr hall⟩
  rcases hGlobal with ⟨hxaOutside, hxbOutside, hheight, hcollars, hsepSource⟩
  have hsep : ∀ x ∈ ext,
      ¬ ((closure (connectedComponentIn ext x) ∩ AN).Nonempty ∧
        (closure (connectedComponentIn ext x) ∩ BN).Nonempty) := by
    intro x hx
    have hx' : x ∈ W \ closure N := by simpa [ext, K] using hx
    have h := hsepSource x hx'
    rw [hANeq, hBNeq]
    exact h
  have hcoordinate : ∀ x ∈ K,
      ∃ s ∈ closure IY.1, ∃ y ∈ closure IY.2,
        x = z + P (WithLp.toLp 2 (s, y)) ∧ sOf x = s := by
    intro x hxK
    have hcoords :
        (WithLp.ofLp (P.symm (x - z))) ∈ closure IY.1 ×ˢ closure IY.2 :=
      (componentMatching_closureCoordinates P z IY x).mp hxK
    simp only [Set.mem_prod] at hcoords
    let s := (WithLp.ofLp (P.symm (x - z))).1
    let y := (WithLp.ofLp (P.symm (x - z))).2
    have hrepr : x = z + P (WithLp.toLp 2 (s, y)) := by
      dsimp [s, y]
      calc
        x = z + (x - z) := by abel
        _ = z + P (P.symm (x - z)) := by rw [P.apply_symm_apply]
        _ = z + P (WithLp.toLp 2 (WithLp.ofLp (P.symm (x - z)))) := by simp
    have hsOf : sOf x = s := by
      change inner ℝ n (x - z) = (WithLp.ofLp (P.symm (x - z))).1
      exact componentMatching_longitudinalCoordinate hd U γ qa qb z n E P
        Hstar a rstar IY r₀ g G omegaMod hγ hGeometry x
    exact ⟨s, hcoords.1, y, hcoords.2, hrepr, hsOf⟩
  have hFrange : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    by_cases hxK : x ∈ K
    · simpa [F, hxK] using hφrange (sOf x)
    · by_cases hlabel : (closure (connectedComponentIn ext x) ∩ AN).Nonempty
      · simp [F, hxK, hlabel]
      · simp [F, hxK, hlabel]
  have hFbridge : ∀ x ∈ W ∩ K,
      ∃ s ∈ closure IY.1, ∃ y ∈ closure IY.2,
        x = z + P (WithLp.toLp 2 (s, y)) ∧ F x = phi₀ s := by
    intro x hx
    obtain ⟨s, hs, y, hy, hrepr, hsOf⟩ := hcoordinate x hx.2
    refine ⟨s, hs, y, hy, hrepr, ?_⟩
    simp [F, hx.2, hsOf]
  have hFexterior : ∀ x ∈ ext,
      let C := connectedComponentIn ext x
      (∀ y ∈ C,
        (((closure C ∩ AN).Nonempty → F y = 1) ∧
          (¬(closure C ∩ AN).Nonempty → F y = 0))) ∧
        ¬((closure C ∩ AN).Nonempty ∧ (closure C ∩ BN).Nonempty) := by
    intro x hx
    let C := connectedComponentIn ext x
    have hCeq : ∀ y ∈ C, connectedComponentIn ext y = C := by
      intro y hy
      exact (connectedComponentIn_eq hy).symm
    constructor
    · intro y hy
      have hyExt : y ∈ ext := connectedComponentIn_subset ext x hy
      have hyNotK : y ∉ K := hyExt.2
      have hlabel :
          (closure (connectedComponentIn ext y) ∩ AN).Nonempty ↔
            (closure C ∩ AN).Nonempty := by rw [hCeq y hy]
      constructor
      · intro hlabelC
        simp [F, hyNotK, hlabel.mpr hlabelC]
      · intro hnot
        have hnot' : ¬(closure (connectedComponentIn ext y) ∩ AN).Nonempty :=
          fun hlabelY => hnot (hlabel.mp hlabelY)
        simp [F, hyNotK, hnot']
    · exact hsep x hx
  rcases hcollars with ⟨δ₀, hδ₀, sm, sp, hIends, hEndMinus, hEndPlus⟩
  have hYzero : (0 : EuclideanSpace ℝ (Fin (2 * d - 1))) ∈ IY.2 := by
    rw [hI2]
    change G 0 < rstar
    rw [hGzero]
    exact hrstar
  have hYzeroClosure : (0 : EuclideanSpace ℝ (Fin (2 * d - 1))) ∈ closure IY.2 :=
    subset_closure hYzero
  let xa := GKEK.Phase.mk qa 0
  let xb := GKEK.Phase.mk qb 0
  let low := {x : GKEK.Phase d | GKEK.ham U x < Hstar - δ₀}
  let Ominus := connectedComponentIn low xa
  let Oplus := connectedComponentIn low xb
  have hfaceA :
      z + P (WithLp.toLp 2 (sm, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) ∈
        (fun c => z + P c) '' ((WithLp.toLp 2) '' ({sm} ×ˢ closure IY.2)) := by
    refine ⟨WithLp.toLp 2 (sm, 0), ?_, rfl⟩
    exact ⟨(sm, 0), ⟨by simp, hYzeroClosure⟩, rfl⟩
  have hfaceB :
      z + P (WithLp.toLp 2 (sp, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) ∈
        (fun c => z + P c) '' ((WithLp.toLp 2) '' ({sp} ×ˢ closure IY.2)) := by
    refine ⟨WithLp.toLp 2 (sp, 0), ?_, rfl⟩
    exact ⟨(sp, 0), ⟨by simp, hYzeroClosure⟩, rfl⟩
  have hxaLow : xa ∈ low := by
    have hnonempty : Ominus.Nonempty := ⟨_, hEndMinus hfaceA⟩
    exact connectedComponentIn_nonempty_iff.mp hnonempty
  have hxbLow : xb ∈ low := by
    have hnonempty : Oplus.Nonempty := ⟨_, hEndPlus hfaceB⟩
    exact connectedComponentIn_nonempty_iff.mp hnonempty
  have hxaIsland : xa ∈ Ominus := mem_connectedComponentIn hxaLow
  have hxbIsland : xb ∈ Oplus := mem_connectedComponentIn hxbLow
  have hNplacement : N =
      (fun c => z + P c) '' ((WithLp.toLp 2) '' (Set.Ioo sm sp ×ˢ IY.2)) := by
    simp [N, hIends]
  have hxaExt : xa ∈ ext := by
    constructor
    · change GKEK.ham U xa < Hstar + rstar / 8
      have hmax : U qa ≤ max (U qa) (U qb) := le_max_left _ _
      have hham : GKEK.ham U xa = U qa := by
        change U qa + ‖(0 : GKEK.Pos d)‖ ^ 2 / 2 = U qa
        simp
      rw [hham]
      linarith [hheight]
    · simpa [K, N] using hxaOutside
  have hxbExt : xb ∈ ext := by
    constructor
    · change GKEK.ham U xb < Hstar + rstar / 8
      have hmax : U qb ≤ max (U qa) (U qb) := le_max_right _ _
      have hham : GKEK.ham U xb = U qb := by
        change U qb + ‖(0 : GKEK.Pos d)‖ ^ 2 / 2 = U qb
        simp
      rw [hham]
      linarith [hheight]
    · simpa [K, N] using hxbOutside
  let OA := connectedComponentIn ext xa
  let OB := connectedComponentIn ext xb
  have hExtOpen : IsOpen ext := hWopen.sdiff hKclosed
  have hOAopen : IsOpen OA := by dsimp [OA]; exact hExtOpen.connectedComponentIn
  have hOBopen : IsOpen OB := by dsimp [OB]; exact hExtOpen.connectedComponentIn
  have hdPos : 0 < d := by
    by_contra h
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos h
    subst d
    exact hStanding.ne (Subsingleton.elim _ _)
  have hplacement := GKEK.Internal.Standing.terminalsDiffusivePlacement
    hdPos U qa qb hStanding z n Hstar rstar N phi₀ P sm sp IY.2 Ominus Oplus δ₀
    hrstar hδ₀ hNplacement rfl rfl hxaIsland hxbIsland hxaOutside hxbOutside hheight
    hEndMinus hEndPlus hsep
  have hplaced := hplacement.2 lamA lamB A B hA hB
    hTerminalPlacement.1 hTerminalPlacement.2
  have hAinOA : A ⊆ OA := by simpa [OA, ext, K] using hplaced.1
  have hBinOB : B ⊆ OB := by simpa [OB, ext, K] using hplaced.2.1
  have hxaAN : xa ∈ AN := by simp [AN, GKEK.Internal.Assembly.ekSideSets, xa]
  have hxbBN : xb ∈ BN := by simp [BN, GKEK.Internal.Assembly.ekSideSets, xb]
  have hFoneOA : ∀ x ∈ OA, F x = 1 := by
    intro x hx
    have hxExt : x ∈ ext := connectedComponentIn_subset ext xa hx
    have hxNotK : x ∉ K := hxExt.2
    have hcomp : connectedComponentIn ext xa = connectedComponentIn ext x :=
      connectedComponentIn_eq (x := xa) (y := x) hx
    have hxaComp : xa ∈ connectedComponentIn ext x := by
      rw [← hcomp]
      exact mem_connectedComponentIn hxaExt
    have hlabel : (closure (connectedComponentIn ext x) ∩ AN).Nonempty :=
      ⟨xa, subset_closure hxaComp, hxaAN⟩
    simp [F, hxNotK, hlabel]
  have hFzeroOB : ∀ x ∈ OB, F x = 0 := by
    intro x hx
    have hxExt : x ∈ ext := connectedComponentIn_subset ext xb hx
    have hxNotK : x ∉ K := hxExt.2
    have hcomp : connectedComponentIn ext xb = connectedComponentIn ext x :=
      connectedComponentIn_eq (x := xb) (y := x) hx
    have hxbComp : xb ∈ connectedComponentIn ext x := by
      rw [← hcomp]
      exact mem_connectedComponentIn hxbExt
    have hBNlabel : (closure (connectedComponentIn ext x) ∩ BN).Nonempty :=
      ⟨xb, subset_closure hxbComp, hxbBN⟩
    have hANlabel : ¬(closure (connectedComponentIn ext x) ∩ AN).Nonempty := by
      intro hANlabel
      exact (hsep x hxExt) ⟨hANlabel, hBNlabel⟩
    simp [F, hxNotK, hANlabel]
  have hsOfCont : Continuous sOf := by
    dsimp [sOf]
    exact (innerSL ℝ n).continuous.comp (continuous_id.sub continuous_const)
  have hsOfSmooth : ContDiff ℝ ∞ sOf := by
    have hlin : ContDiff ℝ ∞ (fun x : GKEK.Phase d => innerSL ℝ n (x - z)) :=
      (innerSL ℝ n).contDiff.comp (contDiff_id.sub contDiff_const)
    change ContDiff ℝ ∞ (fun x : GKEK.Phase d => inner ℝ n (x - z))
    simpa only [innerSL_apply_apply] using hlin
  have hprofile : ContDiff ℝ ∞ (fun x => phi₀ (sOf x)) := hφsmooth.comp hsOfSmooth
  have hContDiff : ContDiffOn ℝ ∞ F W := by
    apply hWopen.contDiffOn_iff.mpr
    intro x hxW
    by_cases hxN : x ∈ N
    · have hxProf : ContDiffAt ℝ ∞ (fun y => phi₀ (sOf y)) x := hprofile.contDiffAt
      have heq : F =ᶠ[𝓝 x] fun y => phi₀ (sOf y) := by
        filter_upwards [hNopen'.mem_nhds hxN] with y hy
        have hyK : y ∈ K := subset_closure hy
        simp [F, hyK]
      exact hxProf.congr_of_eventuallyEq heq
    · by_cases hxK : x ∈ K
      · have hxFront : x ∈ frontier N := by
          rw [hNopen'.frontier_eq]
          exact ⟨hxK, hxN⟩
        have hxNotI_K : x ∉ interior K := by
          intro hxI
          have hxInN : x ∈ N := by rw [hNregular']; exact hxI
          exact hxN hxInN
        have hxFrontK : x ∈ frontier K := by
          rw [hKclosed.frontier_eq]
          exact ⟨hxK, hxNotI_K⟩
        have hboundaryGap := hboundaryActive x hxFront hxW
        obtain ⟨Us, hUsopen, hUsx, hUconst, hUrange⟩ :=
          componentMatching_cutoff_locally_constant hgcont hφlevel hφleft hφright
            hscSides hboundaryGap
        let Wloc := W ∩ sOf ⁻¹' Us
        have hWlocOpen : IsOpen Wloc := hWopen.inter (hUsopen.preimage hsOfCont)
        have hxWloc : x ∈ Wloc := ⟨hxW, hUsx⟩
        obtain ⟨Ψ, hΨx, hGraph⟩ :=
          GKEK.Internal.Std.convexBoundaryGraph hd K hKclosed hKconv hKcompact hKfull
            hxFrontK Wloc hWlocOpen hxWloc
        rcases hGraph with
          ⟨fgraph, L, r, δ, hr, hδ, hLip, hfzero, hfbnd,
            hVsub, hVmem, hVfront, hPath, hxclosure⟩
        let Vgraph : Set (GKEK.Phase d) :=
          {y | |(WithLp.ofLp (Ψ y)).1| < δ ∧ ‖(WithLp.ofLp (Ψ y)).2‖ < r}
        have hVgraphSub : Vgraph ⊆ Wloc := by
          simpa [Vgraph] using hVsub
        have hPath' : IsPathConnected (Vgraph \ K) := by
          simpa [Vgraph] using hPath
        have hxclosure' : x ∈ closure (Vgraph \ K) := by
          simpa [Vgraph] using hxclosure
        have hVgraphOpen : IsOpen Vgraph := by
          have hΨcont : Continuous Ψ := Ψ.continuous
          have hpaircont : Continuous (fun y : GKEK.Phase d => WithLp.ofLp (Ψ y)) :=
            (WithLp.prod_continuous_ofLp 2 ℝ
              (EuclideanSpace ℝ (Fin (2 * d - 1)))).comp hΨcont
          have hfirst : Continuous (fun y : GKEK.Phase d =>
              |(WithLp.ofLp (Ψ y)).1|) :=
            continuous_abs.comp (continuous_fst.comp hpaircont)
          have hsecond : Continuous (fun y : GKEK.Phase d =>
              ‖(WithLp.ofLp (Ψ y)).2‖) :=
            continuous_norm.comp (continuous_snd.comp hpaircont)
          exact (isOpen_lt hfirst continuous_const).inter
            (isOpen_lt hsecond continuous_const)
        have hxVgraph : x ∈ Vgraph := by
          simp [Vgraph, hΨx, hr, hδ]
        have hclosureNonempty : (closure (Vgraph \ K)).Nonempty := ⟨x, hxclosure'⟩
        have hSnonempty : (Vgraph \ K).Nonempty := Set.Nonempty.of_closure hclosureNonempty
        obtain ⟨y₀, hy₀⟩ := hSnonempty
        have hSext : Vgraph \ K ⊆ ext := by
          intro y hy
          have hyVloc := hVgraphSub hy.1
          exact ⟨hyVloc.1, hy.2⟩
        let C₀ := connectedComponentIn ext y₀
        have hScomp : Vgraph \ K ⊆ C₀ := by
          exact hPath'.isConnected.isPreconnected.subset_connectedComponentIn
            hy₀ hSext
        have hxclosureC₀ : x ∈ closure C₀ :=
          (closure_mono hScomp) hxclosure'
        have hUatx := hUconst (sOf x) hUsx
        have hboundaryChoice : phi₀ (sOf x) = 1 ∨ phi₀ (sOf x) = 0 := hUrange
        have hxAN : phi₀ (sOf x) = 1 → x ∈ AN := by
          intro hphi
          have hsource : x ∈ ANsource := by
            right
            exact ⟨⟨hxFront, hxW⟩,
              (hsideCut (sOf x) hboundaryGap).1.mp hphi⟩
          rw [hANeq]
          exact hsource
        have hxBN : phi₀ (sOf x) = 0 → x ∈ BN := by
          intro hphi
          have hsource : x ∈ BNsource := by
            right
            exact ⟨⟨hxFront, hxW⟩,
              (hsideCut (sOf x) hboundaryGap).2.mp hphi⟩
          rw [hBNeq]
          exact hsource
        have hC₀A : phi₀ (sOf x) = 1 →
            (closure C₀ ∩ AN).Nonempty := by
          intro hphi
          exact ⟨x, hxclosureC₀, hxAN hphi⟩
        have hC₀B : phi₀ (sOf x) = 0 →
            (closure C₀ ∩ BN).Nonempty := by
          intro hphi
          exact ⟨x, hxclosureC₀, hxBN hphi⟩
        have hVconst : ∀ y ∈ Vgraph, F y = phi₀ (sOf x) := by
          intro y hyV
          have hyVloc := hVgraphSub hyV
          have hyScalar : sOf y ∈ Us := hyVloc.2
          have hscalarEq := hUconst (sOf y) hyScalar
          by_cases hyK : y ∈ K
          · simp [F, hyK, hscalarEq]
          · have hyS : y ∈ Vgraph \ K := ⟨hyV, hyK⟩
            have hyC₀ : y ∈ C₀ := hScomp hyS
            have hcompEq : connectedComponentIn ext y = C₀ :=
              (connectedComponentIn_eq hyC₀).symm
            have hlabelEq :
                (closure (connectedComponentIn ext y) ∩ AN).Nonempty ↔
                  (closure C₀ ∩ AN).Nonempty := by rw [hcompEq]
            rcases hboundaryChoice with hOne | hZero
            · have hlabel := hlabelEq.mpr (hC₀A hOne)
              simpa [F, hyK, hlabel] using hOne.symm
            · have hlabelB :
                (closure (connectedComponentIn ext y) ∩ BN).Nonempty := by
                  rw [hcompEq]
                  exact hC₀B hZero
              have hnoLabel :
                  ¬(closure (connectedComponentIn ext y) ∩ AN).Nonempty := by
                intro hlabel
                exact (hsep y (hSext hyS)) ⟨hlabel, hlabelB⟩
              simpa [F, hyK, hnoLabel] using hZero.symm
        have heq : F =ᶠ[𝓝 x] fun _ => phi₀ (sOf x) := by
          filter_upwards [hVgraphOpen.mem_nhds hxVgraph] with y hy
          exact hVconst y hy
        exact (contDiffAt_const).congr_of_eventuallyEq heq
      · have hxExt : x ∈ ext := ⟨hxW, hxK⟩
        let Cₓ := connectedComponentIn ext x
        have hxCₓ : x ∈ Cₓ := mem_connectedComponentIn hxExt
        have hCₓopen : IsOpen Cₓ := by
          dsimp [Cₓ]
          exact hExtOpen.connectedComponentIn
        have hEx := hFexterior x hxExt
        have heq : F =ᶠ[𝓝 x] fun _ => F x := by
          filter_upwards [hCₓopen.mem_nhds hxCₓ] with y hy
          have hyOne := (hEx.1 y hy).1
          have hyZero := (hEx.1 y hy).2
          have hxOne := (hEx.1 x hxCₓ).1
          have hxZero := (hEx.1 x hxCₓ).2
          by_cases hlabel : (closure Cₓ ∩ AN).Nonempty
          · rw [hyOne hlabel, hxOne hlabel]
          · rw [hyZero hlabel, hxZero hlabel]
        exact (contDiffAt_const).congr_of_eventuallyEq heq
  refine ⟨F, hContDiff, hFrange, hFbridge, hFexterior, ?_⟩
  exact ⟨OA, OB, hOAopen, hOBopen, hAinOA, hBinOB, hFoneOA, hFzeroOB⟩

end GKEK.Internal.Diffusive
