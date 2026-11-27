/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.Defs
public import GeometricKineticEK.Helper.Assembly.Defs
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Frozen.Defs.IsTerminal

import GeometricKineticEK.Helper.Diffusive.CgEqComponentLateralGap
import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessComponentMatching
import GeometricKineticEK.Helper.Standing.AssmStandingHamiltonianSublevels
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Separation.Regular

/-!
# Compactly supported separator with an exterior energy gap
-/

@[expose] public section

open Set Filter Topology Bornology
open scoped ContDiff Manifold

namespace GKEK.Internal.Diffusive

private theorem compactSeparator_profileContinuous
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (f : F → ℝ) (hf : ConvexOn ℝ Set.univ f) : Continuous f := by
  have hcont : ContinuousOn f Set.univ := hf.continuousOn isOpen_univ
  simpa only [continuousOn_univ] using hcont

private theorem compactSeparator_bridgeCompact {d : ℕ}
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
    IsCompact (closure ((fun c => z + P c) ''
      ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2)))) := by
  classical
  rcases hGeometry.profiles1 with ⟨hr₀, hgconv, hGconv, _⟩
  rcases hGeometry.profiles2 with ⟨_, _, _, hgbdd⟩
  rcases hGeometry.profiles3 with ⟨hGBdd, _, _, _⟩
  rcases hGeometry.profiles4 with ⟨_, _, _, hrstar⟩
  rcases hGeometry.profiles5 with ⟨h4r, _, hI, _⟩
  have hI1 : IY.1 = {s | g s < 4 * rstar} := congrArg Prod.fst hI
  have hI2 : IY.2 = {y | G y < rstar} := congrArg Prod.snd hI
  have hI1bdd : IsBounded IY.1 := by
    apply hgbdd.subset
    rw [hI1]
    intro s hs
    change g s < 4 * rstar at hs
    change g s < r₀
    linarith
  have hrstar₀ : rstar < r₀ := by nlinarith [hrstar, h4r]
  have hI2bdd : IsBounded IY.2 := by
    apply hGBdd.subset
    rw [hI2]
    intro y hy
    change G y < rstar at hy
    change G y < r₀
    exact lt_trans hy hrstar₀
  let S : Set (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) := IY.1 ×ˢ IY.2
  let Q : Set (GKEK.Chart (2 * d - 1)) := (WithLp.toLp 2) '' S
  have hQbdd : IsBounded Q := by
    change IsBounded ((WithLp.toLp 2) '' S)
    exact (WithLp.prod_lipschitzWith_toLp 2 ℝ
      (EuclideanSpace ℝ (Fin (2 * d - 1)))).isBounded_image (hI1bdd.prod hI2bdd)
  have hPbd : IsBounded ((fun c : GKEK.Chart (2 * d - 1) => P c) '' Q) :=
    P.toContinuousLinearMap.lipschitzWith.isBounded_image hQbdd
  have htranslate : LipschitzWith 1 (fun x : GKEK.Phase d => z + x) := by
    refine lipschitzWith_iff_dist_le_mul.mpr ?_
    intro x y
    simp [dist_eq_norm]
  have hNbd : IsBounded ((fun c : GKEK.Chart (2 * d - 1) => z + P c) '' Q) := by
    have h := htranslate.isBounded_image hPbd
    convert h using 1
    simp only [Set.image_image]
  have hbounded : IsBounded ((fun c => z + P c) ''
      ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2))) := by
    simpa only [S, Q] using hNbd
  exact Metric.isCompact_of_isClosed_isBounded isClosed_closure hbounded.closure

private theorem compactSeparator_lateralGap {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (_hγ : 0 < γ)
    (qa qb : GKEK.Pos d) (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar : ℝ) (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (r₀ : ℝ) (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (omegaMod : ℝ → ℝ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource
      hd U γ qa qb z n E P Hstar a rstar r₀ IY g G omegaMod) :
    ∀ s y, g s ≤ rstar / 8 → G y = rstar →
      Hstar + 47 * rstar / 64 ≤ GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) := by
  rcases hGeometry.profiles1 with ⟨_, _, _, hgnonneg⟩
  rcases hGeometry.profiles3 with ⟨_, hHs, _, _⟩
  rcases hGeometry.profiles4 with ⟨_, _, hsplitBound, hrstar⟩
  rcases hGeometry.profiles5 with ⟨h4r, hωsmall, _, _⟩
  have hsplit : ∀ s y, g s < r₀ → G y < r₀ →
      GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) =
        Hstar - g s + G y +
          (GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hstar - g s + G y)) := by
    intro s y _ _
    ring
  have hR : ∀ s y, g s < r₀ → G y < r₀ →
      |GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hstar - g s + G y)| ≤
        omegaMod (g s) + omegaMod (G y) := by
    intro s y hs hy
    exact hsplitBound s y hs hy
  have hmodulus : ∀ t, 0 ≤ t → t ≤ 4 * rstar → omegaMod t ≤ t / 8 := by
    intro t ht0 ht
    exact hωsmall t ⟨ht0, ht⟩
  intro s y hgs hGy
  exact GKEK.Internal.Diffusive.componentLateralGap U z P g G
    (fun s y => GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) -
      (Hstar - g s + G y)) omegaMod r₀ rstar Hstar hrstar h4r hHs
    (by intro s' y' hs hy; exact hsplit s' y' hs hy)
    (by intro s' y' hs hy; exact hR s' y' hs hy)
    hmodulus s y (le_trans (hgnonneg s) (by linarith)) hgs
    (hGeometry.profiles2.1 y) hGy

private theorem compactSeparator_cutoffLocallyConstant
    {g : ℝ → ℝ} {phi : ℝ → ℝ} {a b r s : ℝ}
    (hg : Continuous g) (hlevel : {t | g t < r} = Set.Ioo a b)
    (hleft : ∀ t ∈ Set.Iic a, phi t = 1)
    (hright : ∀ t ∈ Set.Ici b, phi t = 0)
    (hab0 : a < 0 ∧ 0 < b) (hs : r < g s) :
    ∃ V : Set ℝ, IsOpen V ∧ s ∈ V ∧
      (∀ t ∈ V, phi t = phi s) ∧ (phi s = 1 ∨ phi s = 0) := by
  classical
  have hsub : Set.Ioo a b ⊆ {t | g t ≤ r} := by
    intro t ht
    have hgt : t ∈ {t | g t < r} := by rw [hlevel]; exact ht
    change g t < r at hgt
    exact hgt.le
  have hclosed : IsClosed {t | g t ≤ r} := isClosed_Iic.preimage hg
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
    simpa only [Set.mem_Ioo, not_and_or, not_lt] using hnotI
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
    · exact Or.inl (hleft s (Set.mem_Iic.mpr hsa.le))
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
    · exact Or.inr (hright s (Set.mem_Ici.mpr hbs.le))

open Classical in
private theorem compactSeparator_contDiffMulZeroOutside
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} (hW : IsOpen W) (beta F : E → ℝ)
    (hbeta : ContDiff ℝ ∞ beta) (hF : ContDiffOn ℝ ∞ F W)
    (hTs : tsupport beta ⊆ W) :
    ContDiff ℝ ∞ (fun x => if x ∈ W then beta x * F x else 0) := by
  classical
  apply contDiffOn_univ.1
  intro x _
  rw [contDiffWithinAt_univ]
  by_cases hx : x ∈ W
  · have hWn : W ∈ nhds x := hW.mem_nhds hx
    have hEq : (fun y => if y ∈ W then beta y * F y else 0) =ᶠ[nhds x]
        (fun y => beta y * F y) := by
      filter_upwards [hWn] with y hy
      simp [hy]
    exact (hbeta.contDiffAt.mul (hF.contDiffAt hWn)).congr_of_eventuallyEq hEq
  · have hxTs : x ∉ tsupport beta := fun hxTs => hx (hTs hxTs)
    let V : Set E := (tsupport beta)ᶜ
    have htsuppClosed : IsClosed (tsupport beta) := isClosed_tsupport beta
    have hVopen : IsOpen V := htsuppClosed.isOpen_compl
    have hVn : V ∈ nhds x := hVopen.mem_nhds hxTs
    have hEq : (fun y => if y ∈ W then beta y * F y else 0) =ᶠ[nhds x]
        (fun _ : E => 0) := by
      filter_upwards [hVn] with y hy
      have hyβ : y ∉ Function.support beta := by
        intro hys
        exact hy (subset_tsupport beta hys)
      have hβzero : beta y = 0 := by
        by_contra hne
        exact hyβ (Function.mem_support.mpr hne)
      by_cases hyW : y ∈ W <;> simp [hyW, hβzero]
    exact contDiff_const.contDiffAt.congr_of_eventuallyEq hEq

private theorem compactSeparator_gradientZeroOfLocallyConstant
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) {x : E} {c : ℝ} (hf : ∀ᶠ y in nhds x, f y = c) :
    gradient f x = 0 := by
  have hfd0 : HasFDerivAt (fun _ : E => c) (0 : E →L[ℝ] ℝ) x :=
    hasFDerivAt_const c x
  have hfd : HasFDerivAt f 0 x := hfd0.congr_of_eventuallyEq hf
  apply (InnerProductSpace.toDual ℝ E).injective
  calc
    InnerProductSpace.toDual ℝ E (gradient f x) = fderiv ℝ f x := by simp
    _ = 0 := hfd.fderiv
    _ = InnerProductSpace.toDual ℝ E 0 := by simp

private theorem compactSeparator_locallyConstantOnComplement
    {E : Type*} [TopologicalSpace E] {W K N : Set E}
    {F : E → ℝ} {sOf : E → ℝ} {phi : ℝ → ℝ}
    (hWopen : IsOpen W) (hKclosed : IsClosed K)
    (hFcontinuous : ContinuousOn F W)
    (hFbridge : ∀ x, x ∈ W → x ∈ K → F x = phi (sOf x))
    (hFbinary : ∀ x, x ∈ W → x ∉ K → F x = 1 ∨ F x = 0)
    (hPlateau : ∀ x, x ∈ W → x ∈ K → x ∉ N →
      ∃ V : Set ℝ, IsOpen V ∧ sOf x ∈ V ∧
        (∀ s ∈ V, phi s = phi (sOf x)) ∧
        (phi (sOf x) = 1 ∨ phi (sOf x) = 0))
    (hsOf : Continuous sOf) :
    ∀ x, x ∈ W → x ∉ N →
      ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧ ∀ y ∈ V, F y = F x := by
  classical
  intro x hxW hxN
  have hFcontinuousAt : ContinuousAt F x :=
    hFcontinuous.continuousAt (hWopen.mem_nhds hxW)
  by_cases hxK : x ∈ K
  · obtain ⟨Vφ, hVφopen, hsVφ, hφconstant, hφbinary⟩ :=
      hPlateau x hxW hxK hxN
    have hFx : F x = phi (sOf x) := hFbridge x hxW hxK
    have hVopen : IsOpen (sOf ⁻¹' Vφ) := hVφopen.preimage hsOf
    have hxV : x ∈ sOf ⁻¹' Vφ := hsVφ
    rcases hφbinary with hφone | hφzero
    · have hFxone : F x = 1 := by
        rw [hFx]
        exact hφone
      have hside : Set.Ioi (1 / 2 : ℝ) ∈ 𝓝 (F x) :=
        isOpen_Ioi.mem_nhds (by rw [hFxone]; norm_num)
      have hnear := hFcontinuousAt.preimage_mem_nhds hside
      have hS : {y | y ∈ W ∧ sOf y ∈ Vφ ∧ F y ∈ Set.Ioi (1 / 2 : ℝ)} ∈ 𝓝 x := by
        filter_upwards [hWopen.mem_nhds hxW, hVopen.mem_nhds hxV, hnear]
          with y hyW hyV hyF
        exact ⟨hyW, hyV, hyF⟩
      obtain ⟨V, hVsub, hVopen', hxV'⟩ := mem_nhds_iff.mp hS
      refine ⟨V, hVopen', hxV', ?_, ?_⟩
      · intro y hy
        exact (hVsub hy).1
      intro y hy
      rcases hVsub hy with ⟨hyW, hyφ, hySide⟩
      by_cases hyK : y ∈ K
      · have hFy : F y = 1 := by
          rw [hFbridge y hyW hyK, hφconstant (sOf y) hyφ, hφone]
        exact hFy.trans hFxone.symm
      · rcases hFbinary y hyW hyK with hFy | hFy
        · exact hFy.trans hFxone.symm
        · rw [hFy] at hySide
          norm_num at hySide
    · have hFxzero : F x = 0 := by
        rw [hFx]
        exact hφzero
      have hside : Set.Iio (1 / 2 : ℝ) ∈ 𝓝 (F x) :=
        isOpen_Iio.mem_nhds (by rw [hFxzero]; norm_num)
      have hnear := hFcontinuousAt.preimage_mem_nhds hside
      have hS : {y | y ∈ W ∧ sOf y ∈ Vφ ∧ F y ∈ Set.Iio (1 / 2 : ℝ)} ∈ 𝓝 x := by
        filter_upwards [hWopen.mem_nhds hxW, hVopen.mem_nhds hxV, hnear]
          with y hyW hyV hyF
        exact ⟨hyW, hyV, hyF⟩
      obtain ⟨V, hVsub, hVopen', hxV'⟩ := mem_nhds_iff.mp hS
      refine ⟨V, hVopen', hxV', ?_, ?_⟩
      · intro y hy
        exact (hVsub hy).1
      intro y hy
      rcases hVsub hy with ⟨hyW, hyφ, hySide⟩
      by_cases hyK : y ∈ K
      · have hFy : F y = 0 := by
          rw [hFbridge y hyW hyK, hφconstant (sOf y) hyφ, hφzero]
        exact hFy.trans hFxzero.symm
      · rcases hFbinary y hyW hyK with hFy | hFy
        · rw [hFy] at hySide
          norm_num at hySide
        · exact hFy.trans hFxzero.symm
  · rcases hFbinary x hxW hxK with hFxone | hFxzero
    · have hside : Set.Ioi (1 / 2 : ℝ) ∈ 𝓝 (F x) :=
        isOpen_Ioi.mem_nhds (by rw [hFxone]; norm_num)
      have hnear := hFcontinuousAt.preimage_mem_nhds hside
      have hKcomp : IsOpen Kᶜ := hKclosed.isOpen_compl
      have hxKcomp : x ∈ Kᶜ := hxK
      have hS : {y | y ∈ W ∧ y ∉ K ∧ F y ∈ Set.Ioi (1 / 2 : ℝ)} ∈ 𝓝 x := by
        filter_upwards [hWopen.mem_nhds hxW, hKcomp.mem_nhds hxKcomp, hnear]
          with y hyW hyK hyF
        exact ⟨hyW, hyK, hyF⟩
      obtain ⟨V, hVsub, hVopen, hxV⟩ := mem_nhds_iff.mp hS
      refine ⟨V, hVopen, hxV, ?_, ?_⟩
      · intro y hy
        exact (hVsub hy).1
      intro y hy
      rcases hVsub hy with ⟨hyW, hyK, hySide⟩
      rcases hFbinary y hyW hyK with hFy | hFy
      · exact hFy.trans hFxone.symm
      · rw [hFy] at hySide
        norm_num at hySide
    · have hside : Set.Iio (1 / 2 : ℝ) ∈ 𝓝 (F x) :=
        isOpen_Iio.mem_nhds (by rw [hFxzero]; norm_num)
      have hnear := hFcontinuousAt.preimage_mem_nhds hside
      have hKcomp : IsOpen Kᶜ := hKclosed.isOpen_compl
      have hxKcomp : x ∈ Kᶜ := hxK
      have hS : {y | y ∈ W ∧ y ∉ K ∧ F y ∈ Set.Iio (1 / 2 : ℝ)} ∈ 𝓝 x := by
        filter_upwards [hWopen.mem_nhds hxW, hKcomp.mem_nhds hxKcomp, hnear]
          with y hyW hyK hyF
        exact ⟨hyW, hyK, hyF⟩
      obtain ⟨V, hVsub, hVopen, hxV⟩ := mem_nhds_iff.mp hS
      refine ⟨V, hVopen, hxV, ?_, ?_⟩
      · intro y hy
        exact (hVsub hy).1
      intro y hy
      rcases hVsub hy with ⟨hyW, hyK, hySide⟩
      rcases hFbinary y hyW hyK with hFy | hFy
      · rw [hFy] at hySide
        norm_num at hySide
      · exact hFy.trans hFxzero.symm

private noncomputable def compactSeparatorChartHomeo {d : ℕ}
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (z : GKEK.Phase d) :
    GKEK.Chart (2 * d - 1) ≃ₜ GKEK.Phase d where
  toFun c := z + P c
  invFun x := P.symm (x - z)
  left_inv c := by simp
  right_inv x := by simp
  continuous_toFun := continuous_const.add P.continuous
  continuous_invFun := P.symm.continuous.comp (continuous_id.sub continuous_const)

private theorem compactSeparator_closureCoordinates {d : ℕ}
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (z : GKEK.Phase d) (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))) :
    let N : Set (GKEK.Phase d) := (fun c => z + P c) ''
      ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2))
    ∀ x, x ∈ closure N ↔
      (WithLp.ofLp (P.symm (x - z))) ∈ closure IY.1 ×ˢ closure IY.2 := by
  classical
  dsimp
  let H := WithLp.homeomorphProd 2 ℝ (EuclideanSpace ℝ (Fin (2 * d - 1)))
  let Φ := compactSeparatorChartHomeo P z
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
  have hNclosure :
      closure ((fun c => z + P c) '' Q) = Φ '' closure Q := by
    change closure (Φ '' Q) = Φ '' closure Q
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

private theorem compactSeparator_longitudinalCoordinate {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar : ℝ) (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (r₀ : ℝ) (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (omegaMod : ℝ → ℝ) (hγ : 0 < γ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource
      hd U γ qa qb z n E P Hstar a rstar r₀ IY g G omegaMod) :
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

private theorem compactSeparator_longitudinalCoordinate_of_repr {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar : ℝ) (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (r₀ : ℝ) (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (omegaMod : ℝ → ℝ) (hγ : 0 < γ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource
      hd U γ qa qb z n E P Hstar a rstar r₀ IY g G omegaMod)
    {x : GKEK.Phase d} {s : ℝ}
    {y : EuclideanSpace ℝ (Fin (2 * d - 1))}
    (hrepr : x = z + P (WithLp.toLp 2 (s, y))) :
    inner ℝ n (x - z) = s := by
  rw [hrepr]
  have hlong := compactSeparator_longitudinalCoordinate hd U γ qa qb z n E P
    Hstar a rstar IY r₀ g G omegaMod hγ hGeometry
    (z + P (WithLp.toLp 2 (s, y)))
  simpa using hlong

open Classical in
set_option linter.unusedVariables false in
/-- The compact separator step in the proof of Lemma (cg:lem:component-access): Extend the bridge
separator to compact support with an exterior energy gap. -/
theorem compactSeparator {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (hγ : 0 < γ)
    (qa qb : GKEK.Pos d) (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hStanding : GKEK.Standing U qa qb) (lam : ℝ)
    (hLevel : GKEK.IsLevel U qa qb lam)
    (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (hAB : Disjoint A B)
    (hPlacement :
      Disjoint (A ∪ B)
        (closure ((fun c => z + P c) ''
          ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2)))) ∧
      ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hstar - rstar)
    (r₀ : ℝ) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (omegaMod : ℝ → ℝ)
    (hGeometry :
      GKEK.Internal.Diffusive.DiffusiveGeometrySource
        hd U γ qa qb z n E P Hstar a rstar r₀ IY g G omegaMod)
    (phi₀ : ℝ → ℝ) (scMinus scPlus : ℝ)
    (hPhi :
      ContDiff ℝ ∞ phi₀ ∧
      (∀ s, phi₀ s ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ s ∈ Set.Iic scMinus, phi₀ s = 1) ∧
      (∀ s ∈ Set.Ici scPlus, phi₀ s = 0) ∧
      {s | g s < rstar / 8} = Set.Ioo scMinus scPlus ∧
      StrictAntiOn phi₀ (Set.Ioo scMinus scPlus) ∧
      phi₀ 0 = 1 / 2 ∧ deriv phi₀ 0 < 0) :
    let W : Set (GKEK.Phase d) :=
      {x | GKEK.ham U x < Hstar + rstar / 8}
    let N : Set (GKEK.Phase d) :=
      (fun c => z + P c) '' ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2))
    let sideSets :=
      GKEK.Internal.Assembly.ekSideSets U z n
        (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0) Hstar rstar N phi₀
    let A_N : Set (GKEK.Phase d) := sideSets.1
    let B_N : Set (GKEK.Phase d) := sideSets.2
    ∃ F : GKEK.Phase d → ℝ,
      ContDiffOn ℝ ∞ F W ∧
      (∀ x, F x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ W ∩ closure N,
        ∃ s ∈ closure IY.1, ∃ y ∈ closure IY.2,
          x = z + P (WithLp.toLp 2 (s, y)) ∧ F x = phi₀ s) ∧
      (∀ x ∈ W \ (closure N),
        let C := connectedComponentIn (W \ (closure N)) x;
        (∀ y ∈ C,
          ((closure C ∩ A_N).Nonempty → F y = 1) ∧
          (¬(closure C ∩ A_N).Nonempty → F y = 0)) ∧
        ¬((closure C ∩ A_N).Nonempty ∧ (closure C ∩ B_N).Nonempty)) ∧
      (∃ OAF OBF : Set (GKEK.Phase d),
        IsOpen OAF ∧ IsOpen OBF ∧ A ⊆ OAF ∧ B ⊆ OBF ∧
        (∀ x ∈ OAF, F x = 1) ∧ (∀ x ∈ OBF, F x = 0)) ∧
      ∃ beta f0 zeta₀ : GKEK.Phase d → ℝ,
        HasCompactSupport beta ∧
        ContDiff ℝ ∞ beta ∧
        (∀ x, beta x ∈ Set.Icc (0 : ℝ) 1) ∧
        tsupport beta ⊆ W ∧
        (∀ x, GKEK.ham U x ≤ Hstar + rstar / 16 → beta x = 1) ∧
        (∃ Oprotected : Set (GKEK.Phase d),
          IsOpen Oprotected ∧
          {x | GKEK.ham U x ≤ Hstar + rstar / 16} ⊆ Oprotected ∧
          (∀ x ∈ Oprotected, beta x = 1)) ∧
        HasCompactSupport f0 ∧
        ContDiff ℝ ∞ f0 ∧
        (∀ x, f0 x ∈ Set.Icc (0 : ℝ) 1) ∧
        (∃ Obridge : Set (GKEK.Phase d),
          IsOpen Obridge ∧ closure N ⊆ Obridge ∧
          (∀ x ∈ Obridge,
            ∃ s y, x = z + P (WithLp.toLp 2 (s, y)) ∧ f0 x = phi₀ s)) ∧
        zeta₀ =
          (fun x => (if x ∈ W then beta x * F x else 0) +
            (1 - beta x) * f0 x) ∧
        HasCompactSupport zeta₀ ∧
        ContDiff ℝ ∞ zeta₀ ∧
        (∀ x, zeta₀ x ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ x ∈ A, zeta₀ x = 1) ∧
        (∀ x ∈ B, zeta₀ x = 0) ∧
        (∃ OA OB : Set (GKEK.Phase d),
          IsOpen OA ∧ IsOpen OB ∧ A ⊆ OA ∧ B ⊆ OB ∧ Disjoint OA OB ∧
          (∀ x ∈ OA, zeta₀ x = 1) ∧ (∀ x ∈ OB, zeta₀ x = 0)) ∧
        (∀ x ∈ closure N,
          ∃ s ∈ closure IY.1, ∃ y ∈ closure IY.2,
            x = z + P (WithLp.toLp 2 (s, y)) ∧ zeta₀ x = phi₀ s) ∧
        tsupport (gradient zeta₀) \ N ⊆
          {x | Hstar + rstar / 16 ≤ GKEK.ham U x} := by
  classical
  rcases hPhi with ⟨hφsmooth, hφrange, hφleft, hφright, hφlevel,
    hφanti, hφzero, hφderiv⟩
  let W : Set (GKEK.Phase d) := {x | GKEK.ham U x < Hstar + rstar / 8}
  let N : Set (GKEK.Phase d) := (fun c => z + P c) ''
    ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2))
  let K : Set (GKEK.Phase d) := closure N
  let K₁ : Set (GKEK.Phase d) := {x | GKEK.ham U x ≤ Hstar + rstar / 16}
  let sOf : GKEK.Phase d → ℝ := fun x => inner ℝ n (x - z)
  let sideSets := GKEK.Internal.Assembly.ekSideSets U z n
    (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0) Hstar rstar N phi₀
  let A_N : Set (GKEK.Phase d) := sideSets.1
  let B_N : Set (GKEK.Phase d) := sideSets.2
  have hmatching := GKEK.Internal.Diffusive.componentMatching hd U γ qa qb z n E P
    Hstar a rstar IY hStanding lam lam A B hA hB hPlacement r₀ g G omegaMod hγ
    hGeometry phi₀ scMinus scPlus
    ⟨hφsmooth, hφrange, hφleft, hφright, hφlevel, hφanti, hφzero, hφderiv⟩
  rcases hmatching with ⟨F, hFcont, hFrange, hFbridge, hFcomponents, hFends⟩
  rcases hFends with ⟨OAF, OBF, hOAFopen, hOBFopen, hAOAF, hBOBF, hFone, hFzero⟩
  have hdpos : 0 < d := by
    by_contra hnot
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos hnot
    subst d
    exact hStanding.ne (Subsingleton.elim _ _)
  rcases GKEK.Internal.Standing.hamiltonianSublevels hdpos U qa qb hStanding with
    ⟨hhamContinuous, hhamCompact, _, _⟩
  rcases hGeometry.profiles1 with ⟨hr₀, hgconv, hGconv, hgnonneg⟩
  rcases hGeometry.profiles2 with ⟨hGnonneg, hgzero, hGzero, hgbounded⟩
  rcases hGeometry.profiles3 with ⟨hGBounded, hHs, hωmono, hωnonneg⟩
  rcases hGeometry.profiles4 with ⟨hωzero, hωlimit, hsplitBound, hrstar⟩
  rcases hGeometry.profiles5 with ⟨h4r, hωsmall, hI, hGlobal⟩
  have hI1 : IY.1 = {s | g s < 4 * rstar} := congrArg Prod.fst hI
  have hI2 : IY.2 = {y | G y < rstar} := congrArg Prod.snd hI
  have hgcontinuous : Continuous g := compactSeparator_profileContinuous g hgconv
  have hGcontinuous : Continuous G := compactSeparator_profileContinuous G hGconv
  have hWopen : IsOpen W := isOpen_lt hhamContinuous continuous_const
  have hK₁compact : IsCompact K₁ := hhamCompact (Hstar + rstar / 16)
  have hK₁subsetW : K₁ ⊆ W := by
    intro x hx
    change GKEK.ham U x ≤ Hstar + rstar / 16 at hx
    change GKEK.ham U x < Hstar + rstar / 8
    linarith
  have hK₁closed : IsClosed K₁ := hK₁compact.isClosed
  obtain ⟨Lβ, hLβcompact, hLβclosed, hK₁Lβ, hLβW⟩ :=
    exists_compact_closed_between hK₁compact hWopen hK₁subsetW
  obtain ⟨betaC, hbetaOne, hbetaZero, hbetaRange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior
      (I := 𝓘(ℝ, GKEK.Phase d)) (M := GKEK.Phase d) (n := (⊤ : ℕ∞))
      hK₁closed hK₁Lβ
  let beta : GKEK.Phase d → ℝ := betaC
  have hBetaSmooth : ContDiff ℝ ∞ beta := by
    change ContDiff ℝ ∞ (betaC : GKEK.Phase d → ℝ)
    exact ContMDiff.contDiff betaC.contMDiff
  have hBetaZero : ∀ x, x ∉ Lβ → beta x = 0 := hbetaZero
  have hBetaRange : ∀ x, beta x ∈ Set.Icc (0 : ℝ) 1 := hbetaRange
  have hBetaCompact : HasCompactSupport beta := by
    apply HasCompactSupport.intro' hLβcompact hLβclosed
    intro x hx
    exact hBetaZero x hx
  have hBetaSupport : Function.support beta ⊆ Lβ := by
    exact Function.support_subset_iff'.2 hBetaZero
  have hBetaTsupport : tsupport beta ⊆ Lβ := by
    rw [tsupport]
    exact closure_minimal hBetaSupport hLβclosed
  have hBetaTsW : tsupport beta ⊆ W := hBetaTsupport.trans hLβW
  have hBetaNear : {x | beta x = 1} ∈ nhdsSet K₁ := by
    change ∀ᶠ x in nhdsSet K₁, beta x = 1
    simpa [beta] using hbetaOne
  obtain ⟨Oprotected, hOprotectedOpen, hK₁Oprotected, hOprotectedBeta⟩ :=
    mem_nhdsSet_iff_exists.mp hBetaNear
  have hBetaOneOnSublevel : ∀ x, GKEK.ham U x ≤ Hstar + rstar / 16 → beta x = 1 := by
    intro x hx
    have hxK₁ : x ∈ K₁ := hx
    exact hOprotectedBeta (hK₁Oprotected hxK₁)
  have hKcompact : IsCompact K := by
    simpa [K, N] using compactSeparator_bridgeCompact hd U γ qa qb z n E P
      Hstar a rstar IY r₀ g G omegaMod hGeometry
  have hKclosed : IsClosed K := hKcompact.isClosed
  obtain ⟨Lη, hLηcompact, hLηclosed, hKLη, _⟩ :=
    exists_compact_closed_between hKcompact isOpen_univ (subset_univ K)
  obtain ⟨etaC, hetaOne, hetaZero, hetaRange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior
      (I := 𝓘(ℝ, GKEK.Phase d)) (M := GKEK.Phase d) (n := (⊤ : ℕ∞))
      hKclosed hKLη
  let eta : GKEK.Phase d → ℝ := etaC
  have hEtaSmooth : ContDiff ℝ ∞ eta := by
    change ContDiff ℝ ∞ (etaC : GKEK.Phase d → ℝ)
    exact ContMDiff.contDiff etaC.contMDiff
  have hEtaZero : ∀ x, x ∉ Lη → eta x = 0 := hetaZero
  have hEtaCompact : HasCompactSupport eta := by
    apply HasCompactSupport.intro' hLηcompact hLηclosed
    intro x hx
    exact hEtaZero x hx
  have hEtaSupport : Function.support eta ⊆ Lη :=
    Function.support_subset_iff'.2 hEtaZero
  have hEtaTsupport : tsupport eta ⊆ Lη := by
    rw [tsupport]
    exact closure_minimal hEtaSupport hLηclosed
  have hEtaNear : {x | eta x = 1} ∈ nhdsSet K := by
    change ∀ᶠ x in nhdsSet K, eta x = 1
    simpa [eta] using hetaOne
  obtain ⟨Obridge, hObridgeOpen, hKObridge, hObridgeEta⟩ :=
    mem_nhdsSet_iff_exists.mp hEtaNear
  have hsOfSmooth : ContDiff ℝ ∞ sOf := by
    have hlinear : ContDiff ℝ ∞ (fun x : GKEK.Phase d =>
        (innerSL ℝ n) (x - z)) :=
      (innerSL ℝ n).contDiff.comp (contDiff_id.sub contDiff_const)
    simpa only [sOf, innerSL_apply_apply] using hlinear
  have hsOfContinuous : Continuous sOf := hsOfSmooth.continuous
  have hprofileSmooth : ContDiff ℝ ∞ (fun x => phi₀ (sOf x)) :=
    hφsmooth.comp hsOfSmooth
  let f0 : GKEK.Phase d → ℝ := fun x => eta x * phi₀ (sOf x)
  have hF0Smooth : ContDiff ℝ ∞ f0 := by
    exact hEtaSmooth.mul hprofileSmooth
  have hF0Compact : HasCompactSupport f0 := by
    apply HasCompactSupport.intro' hLηcompact hLηclosed
    intro x hx
    dsimp [f0]
    rw [hEtaZero x hx]
    simp
  have hF0Range : ∀ x, f0 x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    have hη := hetaRange x
    have hφ := hφrange (sOf x)
    change 0 ≤ eta x * phi₀ (sOf x) ∧ eta x * phi₀ (sOf x) ≤ 1
    constructor
    · exact mul_nonneg hη.1 hφ.1
    · have hmul : eta x * phi₀ (sOf x) ≤ eta x := by
        nlinarith [mul_nonneg hη.1 (sub_nonneg.mpr hφ.2)]
      exact hmul.trans hη.2
  have hEtaOneOnBridge : ∀ x, x ∈ Obridge → eta x = 1 := hObridgeEta
  have hCoordinate : ∀ x, x ∈ K →
      ∃ s ∈ closure IY.1, ∃ y ∈ closure IY.2,
        x = z + P (WithLp.toLp 2 (s, y)) ∧ sOf x = s := by
    intro x hx
    have hcoords := (compactSeparator_closureCoordinates P z IY) x |>.mp hx
    let c := WithLp.ofLp (P.symm (x - z))
    have hs : c.1 ∈ closure IY.1 := hcoords.1
    have hy : c.2 ∈ closure IY.2 := hcoords.2
    have hrepr : x = z + P (WithLp.toLp 2 (c.1, c.2)) := by
      calc
        x = z + (x - z) := by abel
        _ = z + P (P.symm (x - z)) := by rw [P.apply_symm_apply]
        _ = z + P (WithLp.toLp 2 (WithLp.ofLp (P.symm (x - z)))) := by simp
    have hsOf : sOf x = c.1 := by
      have hlong := compactSeparator_longitudinalCoordinate hd U γ qa qb z n E P
        Hstar a rstar IY r₀ g G omegaMod hγ hGeometry x
      simpa [sOf, c] using hlong
    exact ⟨c.1, hs, c.2, hy, by simpa [c] using hrepr, hsOf⟩
  have hF0Bridge : ∀ x, x ∈ Obridge →
      ∃ s y, x = z + P (WithLp.toLp 2 (s, y)) ∧ f0 x = phi₀ s := by
    intro x hx
    let c := WithLp.ofLp (P.symm (x - z))
    have hrepr : x = z + P (WithLp.toLp 2 (c.1, c.2)) := by
      calc
        x = z + (x - z) := by abel
        _ = z + P (P.symm (x - z)) := by rw [P.apply_symm_apply]
        _ = z + P (WithLp.toLp 2 (WithLp.ofLp (P.symm (x - z)))) := by simp
    have hsOf : sOf x = c.1 := by
      have hlong := compactSeparator_longitudinalCoordinate hd U γ qa qb z n E P
        Hstar a rstar IY r₀ g G omegaMod hγ hGeometry x
      simpa [sOf, c] using hlong
    have hη : eta x = 1 := hEtaOneOnBridge x hx
    refine ⟨c.1, c.2, by simpa [c] using hrepr, ?_⟩
    dsimp [f0]
    rw [hη, hsOf]
    ring
  have hF0OnClosure : ∀ x, x ∈ K →
      ∃ s ∈ closure IY.1, ∃ y ∈ closure IY.2,
        x = z + P (WithLp.toLp 2 (s, y)) ∧ f0 x = phi₀ s := by
    intro x hx
    obtain ⟨s, hs, y, hy, hrepr, hsOf⟩ := hCoordinate x hx
    have hη : eta x = 1 := hEtaOneOnBridge x (hKObridge hx)
    refine ⟨s, hs, y, hy, hrepr, ?_⟩
    dsimp [f0]
    rw [hη, hsOf]
    ring
  have hgap := compactSeparator_lateralGap hd U γ hγ qa qb z n E P
    Hstar a rstar IY r₀ g G omegaMod hGeometry
  have hPlateau : ∀ x, x ∈ W → x ∈ K → x ∉ N →
      ∃ V : Set ℝ, IsOpen V ∧ sOf x ∈ V ∧
        (∀ s ∈ V, phi₀ s = phi₀ (sOf x)) ∧
        (phi₀ (sOf x) = 1 ∨ phi₀ (sOf x) = 0) := by
    intro x hxW hxK hxN
    obtain ⟨s, hs, y, hy, hrepr, _⟩ := hFbridge x ⟨hxW, hxK⟩
    have hsUpper : g s ≤ 4 * rstar := by
      have hsub : IY.1 ⊆ {t | g t ≤ 4 * rstar} := by
        rw [hI1]
        intro t ht
        change g t < 4 * rstar at ht
        exact ht.le
      exact closure_minimal hsub (isClosed_le hgcontinuous continuous_const) hs
    have hyUpper : G y ≤ rstar := by
      have hsub : IY.2 ⊆ {v | G v ≤ rstar} := by
        rw [hI2]
        intro v hv
        change G v < rstar at hv
        exact hv.le
      exact closure_minimal hsub (isClosed_le hGcontinuous continuous_const) hy
    have hnotboth : ¬ (g s < 4 * rstar ∧ G y < rstar) := by
      rintro ⟨hgs, hGy⟩
      have hsI : s ∈ IY.1 := by rw [hI1]; exact hgs
      have hyI : y ∈ IY.2 := by rw [hI2]; exact hGy
      apply hxN
      refine ⟨WithLp.toLp 2 (s, y), ?_, hrepr.symm⟩
      exact ⟨(s, y), ⟨hsI, hyI⟩, rfl⟩
    have hboundaryCase : g s = 4 * rstar ∨ G y = rstar := by
      rcases eq_or_lt_of_le hsUpper with hsEq | hsLt
      · exact Or.inl hsEq
      · right
        apply le_antisymm hyUpper
        exact le_of_not_gt (fun hyLt => hnotboth ⟨hsLt, hyLt⟩)
    have hgs : rstar / 8 < g s := by
      rcases hboundaryCase with hsEq | hyEq
      · nlinarith [hrstar]
      · by_contra hnot
        have hlow : g s ≤ rstar / 8 := le_of_not_gt hnot
        have hgap' := hgap s y hlow hyEq
        rw [← hrepr] at hgap'
        change GKEK.ham U x < Hstar + rstar / 8 at hxW
        linarith [hgap', hrstar]
    have hscSides : scMinus < 0 ∧ 0 < scPlus := by
      have hleft : ¬ 0 ≤ scMinus := by
        intro h
        have hval := hφleft 0 (Set.mem_Iic.mpr h)
        rw [hφzero] at hval
        norm_num at hval
      have hright : ¬ scPlus ≤ 0 := by
        intro h
        have hval := hφright 0 (Set.mem_Ici.mpr h)
        rw [hφzero] at hval
        norm_num at hval
      exact ⟨lt_of_not_ge hleft, lt_of_not_ge hright⟩
    obtain ⟨V, hVopen, hsV, hφconstant, hφbinary⟩ :=
      compactSeparator_cutoffLocallyConstant hgcontinuous hφlevel hφleft hφright
        hscSides hgs
    have hsOf : sOf x = s := by
      simpa [sOf] using compactSeparator_longitudinalCoordinate_of_repr
        hd U γ qa qb z n E P Hstar a rstar IY r₀ g G omegaMod hγ hGeometry hrepr
    refine ⟨V, hVopen, ?_, ?_, ?_⟩
    · simpa [hsOf] using hsV
    · intro t ht
      rw [hsOf]
      exact hφconstant t ht
    · rw [hsOf]
      exact hφbinary
  have hFbridgeFormula : ∀ x, x ∈ W → x ∈ K → F x = phi₀ (sOf x) := by
    intro x hxW hxK
    obtain ⟨s, _, y, _, hrepr, hFx⟩ := hFbridge x ⟨hxW, hxK⟩
    have hsOf : sOf x = s := by
      simpa [sOf] using compactSeparator_longitudinalCoordinate_of_repr
        hd U γ qa qb z n E P Hstar a rstar IY r₀ g G omegaMod hγ hGeometry hrepr
    exact hFx.trans (congrArg phi₀ hsOf.symm)
  have hFbinary : ∀ x, x ∈ W → x ∉ K → F x = 1 ∨ F x = 0 := by
    intro x hxW hxK
    have hparts := hFcomponents x ⟨hxW, hxK⟩
    dsimp only at hparts
    rcases hparts with ⟨hvalues, _⟩
    have hxC : x ∈ connectedComponentIn (W \ K) x :=
      mem_connectedComponentIn ⟨hxW, hxK⟩
    by_cases hlabel : (closure (connectedComponentIn (W \ K) x) ∩ A_N).Nonempty
    · exact Or.inl ((hvalues x hxC).1 hlabel)
    · exact Or.inr ((hvalues x hxC).2 hlabel)
  have hFcontinuous : ContinuousOn F W := hFcont.continuousOn
  have hFlocal := compactSeparator_locallyConstantOnComplement
    hWopen hKclosed hFcontinuous hFbridgeFormula hFbinary hPlateau hsOfContinuous
  let Wmap : GKEK.Phase d → ℝ := fun x => if x ∈ W then beta x * F x else 0
  let zeta₀ : GKEK.Phase d → ℝ := fun x =>
    Wmap x + (1 - beta x) * f0 x
  have hWmapSmooth : ContDiff ℝ ∞ Wmap :=
    compactSeparator_contDiffMulZeroOutside hWopen beta F hBetaSmooth hFcont hBetaTsW
  have hWmapCompact : HasCompactSupport Wmap := by
    apply HasCompactSupport.intro' hLβcompact hLβclosed
    intro x hx
    by_cases hxW : x ∈ W
    · have hβzero : beta x = 0 := hBetaZero x hx
      simp [Wmap, hxW, hβzero]
    · simp [Wmap, hxW]
  have hOtherSmooth : ContDiff ℝ ∞ (fun x => (1 - beta x) * f0 x) := by
    exact (contDiff_const.sub hBetaSmooth).mul hF0Smooth
  have hOtherCompact : HasCompactSupport (fun x => (1 - beta x) * f0 x) := by
    apply HasCompactSupport.intro' hLηcompact hLηclosed
    intro x hx
    dsimp [f0]
    rw [hEtaZero x hx]
    simp
  have hZetaSmooth : ContDiff ℝ ∞ zeta₀ := by
    exact hWmapSmooth.add hOtherSmooth
  have hZetaCompact : HasCompactSupport zeta₀ := by
    exact hWmapCompact.add hOtherCompact
  have hZetaRange : ∀ x, zeta₀ x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    have hβ := hBetaRange x
    have hf := hF0Range x
    by_cases hxW : x ∈ W
    · have hF := hFrange x
      have hFirstLow : 0 ≤ beta x * F x := mul_nonneg hβ.1 hF.1
      have hFirstHigh : beta x * F x ≤ beta x := by
        calc
          beta x * F x ≤ beta x * 1 := mul_le_mul_of_nonneg_left hF.2 hβ.1
          _ = beta x := by ring
      have hSecondLow : 0 ≤ (1 - beta x) * f0 x := by
        exact mul_nonneg (by linarith [hβ.2]) hf.1
      have hSecondHigh : (1 - beta x) * f0 x ≤ 1 - beta x := by
        have hcoef : 0 ≤ 1 - beta x := by linarith [hβ.2]
        calc
          (1 - beta x) * f0 x ≤ (1 - beta x) * 1 :=
            mul_le_mul_of_nonneg_left hf.2 hcoef
          _ = 1 - beta x := by ring
      have hWif : (if x ∈ W then beta x * F x else 0) = beta x * F x := by
        by_cases h : x ∈ W
        · simp [h]
        · exact (h hxW).elim
      constructor
      · change 0 ≤ (if x ∈ W then beta x * F x else 0) + (1 - beta x) * f0 x
        rw [hWif]
        exact add_nonneg hFirstLow hSecondLow
      · change (if x ∈ W then beta x * F x else 0) + (1 - beta x) * f0 x ≤ 1
        rw [hWif]
        calc
          beta x * F x + (1 - beta x) * f0 x ≤ beta x + (1 - beta x) :=
            add_le_add hFirstHigh hSecondHigh
          _ = 1 := by ring
    · have hβzero : beta x = 0 := by
        apply hBetaZero
        intro hxL
        exact hxW (hLβW hxL)
      constructor
      · change 0 ≤ (if x ∈ W then beta x * F x else 0) + (1 - beta x) * f0 x
        simp [hxW, hβzero]
        simpa using hf.1
      · change (if x ∈ W then beta x * F x else 0) + (1 - beta x) * f0 x ≤ 1
        simp [hxW, hβzero]
        simpa using hf.2
  have hBetaOnProtected : ∀ x, x ∈ Oprotected → beta x = 1 := hOprotectedBeta
  have hBetaOnProtectedW : ∀ x, x ∈ Oprotected → x ∈ W → zeta₀ x = F x := by
    intro x hxO hxW
    dsimp [zeta₀, Wmap]
    simp [hxW, hBetaOnProtected x hxO]
  have hAenergy : ∀ x, x ∈ A → x ∈ K₁ := by
    intro x hx
    have hE := hPlacement.2 x (Or.inl hx)
    change GKEK.ham U x ≤ Hstar - rstar at hE
    change GKEK.ham U x ≤ Hstar + rstar / 16
    linarith
  have hBenergy : ∀ x, x ∈ B → x ∈ K₁ := by
    intro x hx
    have hE := hPlacement.2 x (Or.inr hx)
    change GKEK.ham U x ≤ Hstar - rstar at hE
    change GKEK.ham U x ≤ Hstar + rstar / 16
    linarith
  let OA : Set (GKEK.Phase d) := OAF ∩ (Oprotected ∩ W)
  let OB : Set (GKEK.Phase d) := OBF ∩ (Oprotected ∩ W)
  have hOAopen : IsOpen OA := hOAFopen.inter (hOprotectedOpen.inter hWopen)
  have hOBopen : IsOpen OB := hOBFopen.inter (hOprotectedOpen.inter hWopen)
  have hAinOA : A ⊆ OA := by
    intro x hx
    have hxK₁ := hAenergy x hx
    have hxO := hK₁Oprotected hxK₁
    have hxW := hK₁subsetW hxK₁
    exact ⟨hAOAF hx, hxO, hxW⟩
  have hBinOB : B ⊆ OB := by
    intro x hx
    have hxK₁ := hBenergy x hx
    have hxO := hK₁Oprotected hxK₁
    have hxW := hK₁subsetW hxK₁
    exact ⟨hBOBF hx, hxO, hxW⟩
  have hZetaOneA : ∀ x ∈ OA, zeta₀ x = 1 := by
    intro x hx
    have hxF := hFone x hx.1
    rw [hBetaOnProtectedW x hx.2.1 hx.2.2]
    exact hxF
  have hZetaZeroB : ∀ x ∈ OB, zeta₀ x = 0 := by
    intro x hx
    have hxF := hFzero x hx.1
    rw [hBetaOnProtectedW x hx.2.1 hx.2.2]
    exact hxF
  have hOAOBdisjoint : Disjoint OA OB := by
    apply Set.disjoint_left.mpr
    intro x hxOA hxOB
    have hone := hZetaOneA x hxOA
    have hzero := hZetaZeroB x hxOB
    rw [hone] at hzero
    norm_num at hzero
  have hZetaBridge : ∀ x, x ∈ K →
      ∃ s ∈ closure IY.1, ∃ y ∈ closure IY.2,
        x = z + P (WithLp.toLp 2 (s, y)) ∧ zeta₀ x = phi₀ s := by
    intro x hxK
    obtain ⟨s, hs, y, hy, hrepr, hsOf⟩ := hCoordinate x hxK
    have hη := hEtaOneOnBridge x (hKObridge hxK)
    have hF₀ : f0 x = phi₀ s := by
      dsimp [f0]
      rw [hη, hsOf]
      ring
    by_cases hxW : x ∈ W
    · have hFx : F x = phi₀ s := by
        rw [hFbridgeFormula x hxW hxK, hsOf]
      have hβ := hBetaRange x
      have hz : zeta₀ x = beta x * F x + (1 - beta x) * f0 x := by
        dsimp [zeta₀, Wmap]
        simp [hxW]
      rw [hz, hFx, hF₀]
      refine ⟨s, hs, y, hy, hrepr, ?_⟩
      ring
    · have hβzero : beta x = 0 := by
        apply hBetaZero
        intro hxL
        exact hxW (hLβW hxL)
      have hz : zeta₀ x = f0 x := by
        dsimp [zeta₀, Wmap]
        simp [hxW, hβzero]
      rw [hz, hF₀]
      exact ⟨s, hs, y, hy, hrepr, rfl⟩
  have hFLoc : ∀ x, x ∈ W → x ∉ N →
      ∃ V : Set (GKEK.Phase d), IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧
        ∀ y ∈ V, F y = F x := hFlocal
  have hGradientSupport : tsupport (gradient zeta₀) \ N ⊆
      {x | Hstar + rstar / 16 ≤ GKEK.ham U x} := by
    intro x hx
    by_contra hhigh
    have hxlow : GKEK.ham U x < Hstar + rstar / 16 := lt_of_not_ge hhigh
    have hxW : x ∈ W := by
      change GKEK.ham U x < Hstar + rstar / 8
      linarith
    have hxK₁ : x ∈ K₁ := hxlow.le
    obtain ⟨V, hVopen, hxV, hVW, hFconstant⟩ := hFLoc x hxW hx.2
    let V' : Set (GKEK.Phase d) := V ∩ Oprotected
    have hV'open : IsOpen V' := hVopen.inter hOprotectedOpen
    have hxV' : x ∈ V' := ⟨hxV, hK₁Oprotected hxK₁⟩
    have hZetaConstant : ∀ y ∈ V', zeta₀ y = F x := by
      intro y hy
      have hyF := hFconstant y hy.1
      rw [hBetaOnProtectedW y hy.2 (hVW hy.1)]
      exact hyF
    have hgradZero : ∀ y ∈ V', gradient zeta₀ y = 0 := by
      intro y hy
      exact compactSeparator_gradientZeroOfLocallyConstant zeta₀ (by
        filter_upwards [hV'open.mem_nhds hy] with t ht
        exact hZetaConstant t ht)
    have hsupport : Function.support (gradient zeta₀) ⊆ V'ᶜ := by
      intro y hy
      change y ∉ V'
      intro hyV
      exact (Function.mem_support.mp hy) (hgradZero y hyV)
    have hclosure : closure (Function.support (gradient zeta₀)) ⊆ V'ᶜ :=
      closure_minimal hsupport hV'open.isClosed_compl
    have hxnot : x ∉ tsupport (gradient zeta₀) := by
      intro hxTs
      have hxVcomp : x ∈ V'ᶜ := hclosure hxTs
      exact hxVcomp hxV'
    exact hxnot hx.1
  refine ⟨F, hFcont, hFrange, hFbridge, hFcomponents,
    ⟨OAF, OBF, hOAFopen, hOBFopen, hAOAF, hBOBF, hFone, hFzero⟩, ?_⟩
  refine ⟨beta, f0, zeta₀, hBetaCompact, hBetaSmooth, hBetaRange, hBetaTsW,
    hBetaOneOnSublevel, ⟨Oprotected, hOprotectedOpen, hK₁Oprotected, hBetaOnProtected⟩,
    hF0Compact, hF0Smooth, hF0Range, ⟨Obridge, hObridgeOpen, hKObridge, hF0Bridge⟩,
    ?_, hZetaCompact, hZetaSmooth, hZetaRange, ?_, ?_, ?_, hZetaBridge, hGradientSupport⟩
  · rfl
  · intro x hx
    have hxK₁ := hAenergy x hx
    have hxO := hK₁Oprotected hxK₁
    have hxW := hK₁subsetW hxK₁
    rw [hBetaOnProtectedW x hxO hxW, hFone x (by
      exact hAOAF hx)]
  · intro x hx
    have hxK₁ := hBenergy x hx
    have hxO := hK₁Oprotected hxK₁
    have hxW := hK₁subsetW hxK₁
    rw [hBetaOnProtectedW x hxO hxW, hFzero x (by
      exact hBOBF hx)]
  · exact ⟨OA, OB, hOAopen, hOBopen, hAinOA, hBinOB, hOAOBdisjoint,
      hZetaOneA, hZetaZeroB⟩

end GKEK.Internal.Diffusive
