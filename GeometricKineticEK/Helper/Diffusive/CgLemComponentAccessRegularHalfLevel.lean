/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessCompactSeparator
public import GeometricKineticEK.Helper.Standing.AssmStandingHamiltonianSublevels
public import TauCeti.Analysis.Fredholm.LevelSet.FiniteDimensional
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Regular half level for the component access separator
-/

@[expose] public section

open Set Filter Topology Metric Bornology
open scoped ContDiff Gradient

namespace GKEK.Internal.Diffusive

private instance regularHalfLevelContinuousSMulPhase (d : ℕ) :
    ContinuousSMul ℝ (GKEK.Phase d) := IsBoundedSMul.continuousSMul

set_option maxHeartbeats 400000 in
-- The frozen statement has a long dependent signature and the regularity argument identifies
-- derivatives of the parameter slice with derivatives of the perturbed cutoff.
set_option linter.unusedVariables false in
/-- The regular half level step in the proof of Lemma (cg:lem:component-access): Perturb the compact
separator away from the bridge and low sublevel so its half level is regular and lies at or above
the saddle height. -/
theorem regularHalfLevel
    {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ)
    (γ : ℝ)
    (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hStanding : GKEK.Standing U qa qb)
    (lamA lamB : ℝ)
    (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lamA qa A)
    (hB : GKEK.IsTerminal U lamB qb B)
    (r₀ : ℝ)
    (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (omegaMod : ℝ → ℝ)
    (hγ : 0 < γ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource hd U γ qa qb z n E P
      Hstar a rstar r₀ IY g G omegaMod)
    (ζ₀ : GKEK.Phase d → ℝ)
    (phi₀ : ℝ → ℝ)
    (I : Set ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (N Ominus Oplus : Set (GKEK.Phase d))
    (hN : N = (fun c => z + P c) '' ((WithLp.toLp 2) '' (I ×ˢ Y)) ∧ I = {s | g s < 4 *
      rstar} ∧ Y = {y | G y < rstar})
    (sMinus sPlus δ₀ δ : ℝ)
    (hIslands : 0 < δ₀ ∧ 0 < δ ∧ δ < δ₀ ∧ δ < rstar ∧ Ominus = connectedComponentIn {x |
      GKEK.ham U x < Hstar - δ₀} (GKEK.Phase.mk qa 0) ∧ Oplus = connectedComponentIn {x
      | GKEK.ham U x < Hstar - δ₀} (GKEK.Phase.mk qb 0) ∧ (fun c => z + P c) ''
      ((WithLp.toLp 2) '' ({sMinus} ×ˢ closure Y)) ⊆ Ominus ∧ (fun c => z + P c) ''
      ((WithLp.toLp 2) '' ({sPlus} ×ˢ closure Y)) ⊆ Oplus ∧ Ominus ⊆ {x | GKEK.ham U x <
      Hstar - δ} ∧ Oplus ⊆ {x | GKEK.ham U x < Hstar - δ})
    (hζ : HasCompactSupport ζ₀ ∧ ContDiff ℝ ∞ ζ₀ ∧ (∀ x, ζ₀ x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀
      x ∈ A, ζ₀ x = 1) ∧ (∀ x ∈ B, ζ₀ x = 0) ∧ (∃ OA OB : Set (GKEK.Phase d), IsOpen OA
      ∧ IsOpen OB ∧ A ⊆ OA ∧ B ⊆ OB ∧ Disjoint OA OB ∧ (∀ x ∈ OA, ζ₀ x = 1) ∧ (∀ x ∈ OB,
      ζ₀ x = 0)) ∧ (∀ s ∈ I, ∀ y ∈ Y, ζ₀ (z + P (WithLp.toLp 2 (s, y))) = phi₀ s) ∧ (∀
      s, phi₀ s = 1 / 2 ↔ s = 0) ∧ (∀ y ∈ Y, Hstar ≤ GKEK.ham U (z + P (WithLp.toLp 2
      (0, y)))) ∧ (∀ x ∈ closure N, ζ₀ x = 1 / 2 → fderiv ℝ ζ₀ x ≠ 0) ∧ (∀ x, GKEK.ham U
      x ≤ Hstar + rstar / 16 → x ∉ N → (ζ₀ x = 0 ∨ ζ₀ x = 1)) ∧ tsupport (gradient ζ₀) \
      N ⊆ {x | Hstar + rstar / 16 ≤ GKEK.ham U x})
    : ∃ ζ : GKEK.Phase d → ℝ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ (∀ x, ζ x ∈
      Set.Icc (0 : ℝ) 1) ∧ (∀ x ∈ A, ζ x = 1) ∧ (∀ x ∈ B, ζ x = 0) ∧ (∀ x ∈ closure
      N, ζ x = ζ₀ x) ∧ (∀ x, GKEK.ham U x ≤ Hstar + rstar / 16 → ζ x = ζ₀ x) ∧ (∃
      Obridge Oprotected : Set (GKEK.Phase d), IsOpen Obridge ∧ IsOpen Oprotected ∧
      closure N ⊆ Obridge ∧ {x | GKEK.ham U x ≤ Hstar + rstar / 16} ⊆ Oprotected ∧
      (∀ x ∈ Obridge, ζ x = ζ₀ x) ∧ (∀ x ∈ Oprotected, ζ x = ζ₀ x)) ∧ tsupport
      (gradient ζ) \ N ⊆ {x | Hstar + rstar / 16 ≤ GKEK.ham U x} ∧ (∀ x ∈ Ominus, ζ
      x > 1 / 2) ∧ (∀ x ∈ Oplus, ζ x < 1 / 2) ∧ (∀ x, ζ x = 1 / 2 → fderiv ℝ ζ x ≠
      0) ∧ (∀ x, ζ x = 1 / 2 → Hstar ≤ GKEK.ham U x) ∧ (∃ OA OB : Set (GKEK.Phase
      d), IsOpen OA ∧ IsOpen OB ∧ A ⊆ OA ∧ B ⊆ OB ∧ Disjoint OA OB ∧ (∀ x ∈ OA, ζ x
      = 1) ∧ (∀ x ∈ OB, ζ x = 0)) := by
  classical
  rcases hζ with ⟨hζcompact, hζsmooth, hζrange, hζA, hζB, hζAB,
    hζbridge, hphiHalf, hbridgeHeight, hζregularBridge, hζlow, hζgradient⟩
  rcases hζAB with ⟨OA, OB, hOAopen, hOBopen, hAOA, hBOB, hOAOB,
    hζOA, hζOB⟩
  rcases hIslands with ⟨hδ₀, hδ, hδδ₀, hδr, hOminus, hOplus,
    hFaceMinus, hFacePlus, hOminusLow, hOplusLow⟩
  rcases hGeometry.profiles1 with ⟨hr₀, hgConv, hGConv, hgNonneg⟩
  rcases hGeometry.profiles2 with ⟨hGNonneg, hgZero, hGZero, hgBounded⟩
  rcases hGeometry.profiles3 with ⟨hGBounded, hHs, hωMono, hωNonneg⟩
  rcases hGeometry.profiles4 with ⟨hωZero, hωLimit, hApprox, hGeomRpos⟩
  rcases hGeometry.profiles5 with ⟨hScaleR, hωSmall, hProfileSets, hGlobal⟩
  have hdPos : 0 < d := by
    by_contra h
    have hd0 : d = 0 := by omega
    subst d
    have hzero : Module.finrank ℝ (GKEK.Phase 0) = 0 := by
      change Module.finrank ℝ (WithLp 2
        (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 0))) = 0
      rw [(WithLp.linearEquiv 2 ℝ
        (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 0))).finrank_eq,
        Module.finrank_prod]
      simp
    rw [hzero] at hd
    norm_num at hd
  have hHamFacts := GKEK.Internal.Standing.hamiltonianSublevels
    (d := d) hdPos U qa qb hStanding
  have hHamCont : Continuous (GKEK.ham U) := hHamFacts.1
  let K₁ : Set (GKEK.Phase d) := {x | GKEK.ham U x ≤ Hstar + rstar / 16}
  have hK₁compact : IsCompact K₁ := hHamFacts.2.1 (Hstar + rstar / 16)
  have hK₁closed : IsClosed K₁ := hK₁compact.isClosed
  let L : Set (GKEK.Phase d) := {x | ζ₀ x = 1 / 2}
  have hLclosed : IsClosed L := by
    exact isClosed_singleton.preimage hζsmooth.continuous
  have hLsupport : L ⊆ tsupport ζ₀ := by
    intro x hx
    apply subset_closure
    change ζ₀ x = 1 / 2 at hx
    change ζ₀ x ≠ 0
    linarith
  have hLcompact : IsCompact L := hζcompact.of_isClosed_subset hLclosed hLsupport
  let C : Set (GKEK.Phase d) := {x | x ∈ L ∧ fderiv ℝ ζ₀ x = 0}
  have hFderivCont : Continuous (fderiv ℝ ζ₀) :=
    hζsmooth.continuous_fderiv (by simp)
  have hCclosed : IsClosed C := by
    change IsClosed (L ∩ {x | fderiv ℝ ζ₀ x = 0})
    exact hLclosed.inter (isClosed_singleton.preimage hFderivCont)
  have hCcompact : IsCompact C := hLcompact.of_isClosed_subset hCclosed fun x hx => hx.1
  have hCnotBridge : ∀ x ∈ C, x ∉ closure N := by
    intro x hx hxN
    rcases hx with ⟨hxL, hxderiv⟩
    change ζ₀ x = 1 / 2 at hxL
    exact (hζregularBridge x hxN hxL) hxderiv
  have hCnotK₁ : ∀ x ∈ C, x ∉ K₁ := by
    intro x hx hxK₁
    have hxN : x ∉ N := fun hxN => hCnotBridge x hx (subset_closure hxN)
    rcases hx with ⟨hxL, hxderiv⟩
    change ζ₀ x = 1 / 2 at hxL
    rcases hζlow x hxK₁ hxN with hx0 | hx1 <;> linarith
  let V : Set (GKEK.Phase d) :=
    ζ₀ ⁻¹' Set.Ioo (1 / 4) (3 / 4) ∩ (closure N)ᶜ ∩ K₁ᶜ
  have hVopen : IsOpen V := by
    dsimp [V]
    exact (hζsmooth.continuous.isOpen_preimage _ isOpen_Ioo).inter
      isClosed_closure.isOpen_compl |>.inter hK₁closed.isOpen_compl
  have hCsubV : C ⊆ V := by
    intro x hx
    rcases hx with ⟨hxL, hxderiv⟩
    change ζ₀ x = 1 / 2 at hxL
    refine ⟨⟨?_, hCnotBridge x ⟨hxL, hxderiv⟩⟩,
      hCnotK₁ x ⟨hxL, hxderiv⟩⟩
    constructor <;> linarith [hxL]
  have hBumpExists (c : C) : ∃ f : GKEK.Phase d → ℝ,
      tsupport f ⊆ V ∧ HasCompactSupport f ∧ ContDiff ℝ ∞ f ∧
        Set.range f ⊆ Set.Icc (0 : ℝ) 1 ∧ f c.1 = 1 := by
    exact exists_contDiff_tsupport_subset (s := V) (x := c.1) (n := (⊤ : ℕ∞))
      (hVopen.mem_nhds (hCsubV c.2))
  choose bump hbump using hBumpExists
  let U₁ : C → Set (GKEK.Phase d) := fun c => {x | bump c x ≠ 0}
  have hU₁open : ∀ c, IsOpen (U₁ c) := by
    intro c
    exact ((hbump c).2.2.1.continuous.isOpen_preimage _ isClosed_singleton.isOpen_compl)
  have hCcovered : C ⊆ ⋃ c : C, U₁ c := by
    intro x hx
    change x ∈ ⋃ c : C, {y | bump c y ≠ 0}
    rw [Set.mem_iUnion]
    refine ⟨⟨x, hx⟩, ?_⟩
    change bump ⟨x, hx⟩ x ≠ 0
    rw [(hbump ⟨x, hx⟩).2.2.2.2]
    norm_num
  obtain ⟨S, hCover⟩ := hCcompact.elim_finite_subcover U₁ hU₁open hCcovered
  let b : GKEK.Phase d → ℝ := fun x => ∑ c ∈ S, bump c x
  have hbSmooth : ContDiff ℝ ∞ b := by
    dsimp [b]
    exact ContDiff.sum fun c hc => (hbump c).2.2.1
  let K : Set (GKEK.Phase d) := ⋃ c ∈ S, tsupport (bump c)
  have hKcompact : IsCompact K := by
    dsimp [K]
    apply Finset.isCompact_biUnion S
    intro c hc
    exact (hbump c).2.1
  have hKclosed : IsClosed K := hKcompact.isClosed
  have hbSupport : Function.support b ⊆ K := by
    intro x hx
    by_contra hxK
    have hzero : ∀ c ∈ S, bump c x = 0 := by
      intro c hc
      by_contra hne
      apply hxK
      exact Set.mem_iUnion₂.mpr ⟨c, hc, subset_tsupport (bump c)
        (Function.mem_support.mpr hne)⟩
    have hbsum : b x = 0 := by
      dsimp [b]
      exact Finset.sum_eq_zero hzero
    exact (Function.mem_support.mp hx) hbsum
  have hBsupport : tsupport b ⊆ K := by
    change closure (Function.support b) ⊆ K
    exact closure_minimal hbSupport hKclosed
  have hbCompact : HasCompactSupport b :=
    hKcompact.of_isClosed_subset (isClosed_tsupport b) hBsupport
  have hKsubV : K ⊆ V := by
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨c, hc, hcx⟩
    exact (hbump c).1 hcx
  have hbNonneg : ∀ x, 0 ≤ b x := by
    intro x
    dsimp [b]
    exact Finset.sum_nonneg fun c hc => ((hbump c).2.2.2.1 (Set.mem_range_self x)).1
  have hbBound : ∀ x, b x ≤ (S.card : ℝ) := by
    intro x
    dsimp [b]
    calc
      _ ≤ S.card • (1 : ℝ) := Finset.sum_le_card_nsmul S
        (fun c => bump c x) 1 (fun c hc =>
          ((hbump c).2.2.2.1 (Set.mem_range_self x)).2)
      _ = (S.card : ℝ) := by simp
  have hCpositive : ∀ x ∈ C, b x ≠ 0 := by
    intro x hx
    have hxcover := hCover hx
    rcases Set.mem_iUnion₂.mp hxcover with ⟨c, hc, hbx⟩
    have hterm : 0 < bump c x := by
      have hnonneg := ((hbump c).2.2.2.1 (Set.mem_range_self x)).1
      exact lt_of_le_of_ne hnonneg (Ne.symm hbx)
    have hsumpos : 0 < ∑ c ∈ S, bump c x :=
      Finset.sum_pos' (fun c hc => ((hbump c).2.2.2.1
        (Set.mem_range_self x)).1) ⟨c, hc, hterm⟩
    simpa [b] using hsumpos.ne'
  let f : GKEK.Phase d × ℝ → ℝ := fun z =>
    ζ₀ z.1 - 1 / 2 + z.2 * b z.1
  have hfSmooth : ContDiff ℝ ∞ f := by
    dsimp [f]
    exact ((hζsmooth.comp contDiff_fst).sub contDiff_const).add
      (contDiff_snd.mul (hbSmooth.comp contDiff_fst))
  let D : Set (GKEK.Phase d × ℝ) := {z | b z.1 ≠ 0}
  have htotal : ∀ z ∈ D, f z = 0 → Function.Surjective (fderiv ℝ f z) := by
    intro z hzD _
    have hbz : b z.1 ≠ 0 := hzD
    let q : ℝ → GKEK.Phase d × ℝ := fun t => (z.1, t)
    have hq : HasFDerivAt q (ContinuousLinearMap.inr ℝ (GKEK.Phase d) ℝ) z.2 :=
      hasFDerivAt_prodMk_right z.1 z.2
    have hfC1 : ContDiff ℝ 1 f := hfSmooth.of_le (by simp)
    have hfAt : HasFDerivAt f (fderiv ℝ f z) z :=
      (hfC1.contDiffAt (x := z)).differentiableAt
        (by norm_num : (1 : ℕ∞ω) ≠ 0) |>.hasFDerivAt
    have hcomp := hfAt.comp z.2 hq
    have hslice : HasDerivAt (fun t => f (z.1, t)) (b z.1) z.2 := by
      convert (((hasDerivAt_id z.2).mul_const (b z.1)).const_add
        (ζ₀ z.1 - 1 / 2)) using 1 <;> simp [f]
    have hcompEq : (fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ (GKEK.Phase d) ℝ) =
        ContinuousLinearMap.toSpanSingleton ℝ (b z.1) := by
      simpa [q, Function.comp_def] using hcomp.unique hslice.hasFDerivAt
    have hderivNe : fderiv ℝ f z ≠ 0 := by
      intro hzero
      have hzeroComp : (fderiv ℝ f z).comp
          (ContinuousLinearMap.inr ℝ (GKEK.Phase d) ℝ) = 0 := by simp [hzero]
      rw [hcompEq] at hzeroComp
      have hval := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hzeroComp
      have : b z.1 = 0 := by simpa using hval
      exact hbz this
    have hlinNe : (fderiv ℝ f z).toLinearMap ≠ 0 := by
      intro hzero
      have hderivVal : (fderiv ℝ f z).toLinearMap
          (ContinuousLinearMap.inr ℝ (GKEK.Phase d) ℝ 1) = 0 := by
        have hval := congrArg (fun L : (GKEK.Phase d × ℝ) →ₗ[ℝ] ℝ =>
          L (ContinuousLinearMap.inr ℝ (GKEK.Phase d) ℝ 1)) hzero
        simpa using hval
      have hcompVal := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hcompEq
      have hbval : (fderiv ℝ f z).toLinearMap
          (ContinuousLinearMap.inr ℝ (GKEK.Phase d) ℝ 1) = b z.1 := by
        simpa using hcompVal
      rw [hderivVal] at hbval
      have hbzero : b z.1 = 0 := hbval.symm
      exact hbz hbzero
    exact surjective_of_ne_zero_of_finrank_eq_one (by norm_num : Module.finrank ℝ ℝ = 1) hlinNe
  have hdim : Module.finrank ℝ (GKEK.Phase d) = 2 * d := by
    rw [hd]
    omega
  have hSmoothOrder : ((2 * d : ℕ) : ℕ∞ω) ≤ ∞ := by
    change ((2 * d : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)
    exact_mod_cast (le_top : ((2 * d : ℕ) : ℕ∞) ≤ ⊤)
  have hParamDim : Module.finrank ℝ (GKEK.Phase d) - Module.finrank ℝ ℝ + 1 ≤ 2 * d := by
    rw [hdim]
    have hdimR : Module.finrank ℝ ℝ = 1 := by simp
    rw [hdimR]
    omega
  have hparamDense : Dense {t : ℝ | TauCeti.IsRegularParameterOn f D 0 t} := by
    apply TauCeti.dense_setOf_isRegularParameterOn (f := f) (U := D) (c := 0)
      (n := (2 * d : ℕ))
    · intro z hzD hzf
      exact (hfSmooth.of_le hSmoothOrder).contDiffAt
    · exact htotal
    · exact_mod_cast hParamDim
  let η : ℝ := 1 / (8 * ((S.card : ℝ) + 1))
  have hηpos : 0 < η := by positivity
  have hηsmall : η * (S.card : ℝ) < 1 / 8 := by
    dsimp [η]
    have hcard : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
    have hden : 0 < (S.card : ℝ) + 1 := by positivity
    field_simp
    nlinarith
  have hηopen : IsOpen (Set.Ioo (-η) η) := isOpen_Ioo
  have hηnonempty : (Set.Ioo (-η) η).Nonempty := ⟨0, by simp [hηpos], by simp [hηpos]⟩
  obtain ⟨t, htRegular, htη⟩ := hparamDense.exists_mem_open hηopen hηnonempty
  have htSmall : |t| < η := abs_lt.mpr ⟨htη.1, htη.2⟩
  let ζ : GKEK.Phase d → ℝ := ζ₀ + t • b
  have hζsmoothNew : ContDiff ℝ ∞ ζ := hζsmooth.add (ContDiff.const_smul t hbSmooth)
  have hζcompactNew : HasCompactSupport ζ := hζcompact.add (HasCompactSupport.smul_left hbCompact)
  have hbzeroOnK₁ : ∀ x ∈ K₁, b x = 0 := by
    intro x hxK₁
    by_contra hbx
    exact (hKsubV (hbSupport (Function.mem_support.mpr hbx))).2 hxK₁
  have hbzeroOnBridge : ∀ x ∈ closure N, b x = 0 := by
    intro x hxN
    by_contra hbx
    exact (hKsubV (hbSupport (Function.mem_support.mpr hbx))).1.2 hxN
  have hbzeroOnOA : ∀ x ∈ OA, b x = 0 := by
    intro x hxOA
    by_contra hbx
    have hxV := hKsubV (hbSupport (Function.mem_support.mpr hbx))
    have hxrange : ζ₀ x ∈ Set.Ioo (1 / 4) (3 / 4) := hxV.1.1
    rw [hζOA x hxOA] at hxrange
    norm_num at hxrange
  have hbzeroOnOB : ∀ x ∈ OB, b x = 0 := by
    intro x hxOB
    by_contra hbx
    have hxV := hKsubV (hbSupport (Function.mem_support.mpr hbx))
    have hxrange : ζ₀ x ∈ Set.Ioo (1 / 4) (3 / 4) := hxV.1.1
    rw [hζOB x hxOB] at hxrange
    norm_num at hxrange
  have hperturbSmall : ∀ x, |t * b x| < 1 / 8 := by
    intro x
    rw [abs_mul, abs_of_nonneg (hbNonneg x)]
    calc
      |t| * b x ≤ η * b x := mul_le_mul_of_nonneg_right htSmall.le (hbNonneg x)
      _ ≤ η * (S.card : ℝ) := mul_le_mul_of_nonneg_left (hbBound x) hηpos.le
      _ < 1 / 8 := hηsmall
  have hζrangeNew : ∀ x, ζ x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    by_cases hbx : b x = 0
    · simpa [ζ, hbx] using hζrange x
    · have hxV := hKsubV (hbSupport (Function.mem_support.mpr hbx))
      have hζ₀mid : ζ₀ x ∈ Set.Ioo (1 / 4) (3 / 4) := hxV.1.1
      have hpert := abs_lt.mp (hperturbSmall x)
      change ζ₀ x + t * b x ∈ Set.Icc (0 : ℝ) 1
      constructor <;> linarith [hζ₀mid.1, hζ₀mid.2]
  have hderivEqAtZero : ∀ x, b x = 0 → fderiv ℝ ζ x = fderiv ℝ ζ₀ x := by
    intro x hbx
    have hbmin : IsLocalMin b x := by
      change ∀ᶠ y in 𝓝 x, b x ≤ b y
      rw [hbx]
      filter_upwards [] with y
      exact hbNonneg y
    have hbderiv : fderiv ℝ b x = 0 := hbmin.fderiv_eq_zero
    have hζC1 : ContDiff ℝ 1 ζ₀ := hζsmooth.of_le (by simp)
    have hbC1 : ContDiff ℝ 1 b := hbSmooth.of_le (by simp)
    have hζdiff := (hζC1.contDiffAt (x := x)).differentiableAt
      (by norm_num : (1 : ℕ∞ω) ≠ 0)
    have hbdiff := (hbC1.contDiffAt (x := x)).differentiableAt
      (by norm_num : (1 : ℕ∞ω) ≠ 0)
    have hfdEq : fderiv ℝ ζ x = fderiv ℝ ζ₀ x + t • fderiv ℝ b x := by
      dsimp [ζ]
      rw [fderiv_add hζdiff (hbdiff.const_smul t), fderiv_const_smul hbdiff t]
    rw [hfdEq, hbderiv]
    simp
  have hregularLevel : ∀ x, ζ x = 1 / 2 → fderiv ℝ ζ x ≠ 0 := by
    intro x hxlevel
    by_cases hbx : b x = 0
    · have hζ₀level : ζ₀ x = 1 / 2 := by simpa [ζ, hbx] using hxlevel
      intro hzero
      have hzeroOld : fderiv ℝ ζ₀ x = 0 := by
        rw [← hderivEqAtZero x hbx]
        exact hzero
      exact (hCpositive x ⟨hζ₀level, hzeroOld⟩) hbx
    · have hparamReg : TauCeti.IsRegularParameterOn f D 0 t := htRegular
      have hfx : f (x, t) = 0 := by
        change ζ₀ x + t * b x = 1 / 2 at hxlevel
        dsimp [f]
        linarith
      have hparamReg' := (TauCeti.isRegularParameterOn_iff).mp hparamReg
      have hsurjParam := hparamReg' x (by exact hbx) hfx
      have hfunction : (fun y : GKEK.Phase d => f (y, t)) =
          (fun y => ζ y - 1 / 2) := by
        funext y
        change ζ₀ y - 1 / 2 + t * b y = (ζ₀ y + t • b y) - 1 / 2
        rw [smul_eq_mul]
        ring
      have hfC1 : ContDiff ℝ 1 f := hfSmooth.of_le (by simp)
      have hfdiff : DifferentiableAt ℝ f (x, t) :=
        (hfC1.contDiffAt (x := (x, t))).differentiableAt
          (by norm_num : (1 : ℕ∞ω) ≠ 0)
      have hpairFDeriv : HasFDerivAt (fun y : GKEK.Phase d => (y, t))
          (ContinuousLinearMap.inl ℝ (GKEK.Phase d) ℝ) x :=
        hasFDerivAt_prodMk_left x t
      have hprodDiff : DifferentiableAt ℝ (fun y : GKEK.Phase d => (y, t)) x :=
        hpairFDeriv.differentiableAt
      have hpairDeriv : fderiv ℝ (fun y : GKEK.Phase d => (y, t)) x =
          ContinuousLinearMap.inl ℝ (GKEK.Phase d) ℝ := hpairFDeriv.fderiv
      have hsliceDeriv : fderiv ℝ (fun y : GKEK.Phase d => f (y, t)) x =
          (fderiv ℝ f (x, t)).comp (ContinuousLinearMap.inl ℝ (GKEK.Phase d) ℝ) := by
        rw [show (fun y : GKEK.Phase d => f (y, t)) =
            f ∘ (fun y : GKEK.Phase d => (y, t)) by rfl]
        rw [fderiv_comp x hfdiff hprodDiff, hpairDeriv]
      have hfunDeriv := congrArg (fun g : GKEK.Phase d → ℝ => fderiv ℝ g x) hfunction
      have hderivEq :
          (fderiv ℝ f (x, t)).comp (ContinuousLinearMap.inl ℝ (GKEK.Phase d) ℝ) =
            fderiv ℝ ζ x := by
        calc
          _ = fderiv ℝ (fun y : GKEK.Phase d => f (y, t)) x := hsliceDeriv.symm
          _ = fderiv ℝ (fun y : GKEK.Phase d => ζ y - 1 / 2) x := hfunDeriv
          _ = fderiv ℝ ζ x := by rw [fderiv_sub_const]
      have hsurjζ : Function.Surjective (fderiv ℝ ζ x) := by
        simpa [hderivEq] using hsurjParam
      intro hzero
      obtain ⟨v, hv⟩ := hsurjζ 1
      rw [hzero] at hv
      simp at hv
  have hζeqOnLow : Set.EqOn ζ ζ₀ {x | GKEK.ham U x < Hstar + rstar / 16} := by
    intro x hx
    change GKEK.ham U x < Hstar + rstar / 16 at hx
    have hxK₁ : x ∈ K₁ := le_of_lt hx
    change ζ₀ x + t • b x = ζ₀ x
    rw [hbzeroOnK₁ x hxK₁]
    simp
  have hlowOpen : IsOpen {x | GKEK.ham U x < Hstar + rstar / 16} :=
    isOpen_lt hHamCont continuous_const
  have hgradEqOnLow : Set.EqOn (gradient ζ) (gradient ζ₀)
      {x | GKEK.ham U x < Hstar + rstar / 16} := by
    intro x hx
    have hEq : ζ =ᶠ[𝓝 x] ζ₀ := by
      have hmem : {y | GKEK.ham U y < Hstar + rstar / 16} ∈ 𝓝 x :=
        hlowOpen.mem_nhds hx
      filter_upwards [hmem] with y hy
      exact hζeqOnLow hy
    unfold gradient
    rw [hEq.fderiv_eq]
  have hζgradientNew : tsupport (gradient ζ) \ N ⊆
      {x | Hstar + rstar / 16 ≤ GKEK.ham U x} := by
    intro x hx
    by_contra hhigh
    have hxlow : GKEK.ham U x < Hstar + rstar / 16 := lt_of_not_ge hhigh
    have hxnotOld : x ∉ tsupport (gradient ζ₀) := by
      intro hxOld
      exact (not_lt_of_ge (hζgradient ⟨hxOld, hx.2⟩) hxlow)
    let W : Set (GKEK.Phase d) := {y | GKEK.ham U y < Hstar + rstar / 16} ∩
      (tsupport (gradient ζ₀))ᶜ
    have hWopen : IsOpen W := hlowOpen.inter (isClosed_tsupport _).isOpen_compl
    have hxW : x ∈ W := ⟨hxlow, hxnotOld⟩
    have hgradzero : ∀ y ∈ W, gradient ζ y = 0 := by
      intro y hy
      rw [hgradEqOnLow hy.1]
      have hyNotSupport : y ∉ Function.support (gradient ζ₀) :=
        fun hs => hy.2 (subset_tsupport (gradient ζ₀) hs)
      exact not_ne_iff.mp hyNotSupport
    have hsupport : Function.support (gradient ζ) ⊆ Wᶜ := by
      intro y hy
      change y ∉ W
      intro hyW
      exact (Function.mem_support.mp hy) (hgradzero y hyW)
    have hclosed : closure (Function.support (gradient ζ)) ⊆ Wᶜ :=
      closure_minimal hsupport hWopen.isClosed_compl
    have hxnotW : x ∉ W := hclosed hx.1
    exact hxnotW hxW
  let ψ : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) → GKEK.Phase d :=
    fun p => z + P (WithLp.toLp 2 p)
  have hlevelHeight : ∀ x, ζ x = 1 / 2 → Hstar ≤ GKEK.ham U x := by
    intro x hxlevel
    by_cases hxN : x ∈ closure N
    · by_cases hxN' : x ∈ N
      · rw [hN.1] at hxN'
        rcases hxN' with ⟨c, hc, rfl⟩
        rcases hc with ⟨p, hp, rfl⟩
        rcases p with ⟨s, y⟩
        rcases hp with ⟨hs, hy⟩
        have hφ : phi₀ s = 1 / 2 := by
          have hxNψ : ψ (s, y) ∈ closure N := by simpa [ψ] using hxN
          have hzero := hbzeroOnBridge (ψ (s, y)) hxNψ
          have hζeq : ζ (ψ (s, y)) = ζ₀ (ψ (s, y)) := by
            change ζ₀ (ψ (s, y)) + t • b (ψ (s, y)) = ζ₀ (ψ (s, y))
            rw [hzero]
            simp
          rw [← hζbridge s hs y hy, ← hζeq]
          exact hxlevel
        have hs0 : s = 0 := (hphiHalf s).mp hφ
        simpa [ψ, hs0] using hbridgeHeight y hy
      · have hhigh : Hstar + rstar / 16 < GKEK.ham U x := by
          by_contra hnot
          have hlow : GKEK.ham U x ≤ Hstar + rstar / 16 := le_of_not_gt hnot
          have hζold : ζ₀ x = 1 / 2 := by
            simpa [ζ, hbzeroOnBridge x hxN] using hxlevel
          rcases hζlow x hlow hxN' with hzero | hone <;> linarith
        linarith [hGeomRpos]
    · have hgradNonzero : gradient ζ x ≠ 0 := by
        intro hz
        have hdual := congrArg (InnerProductSpace.toDual ℝ (GKEK.Phase d)) hz
        have hfd : fderiv ℝ ζ x = 0 := by simpa using hdual
        exact hregularLevel x hxlevel hfd
      have hgradSupport : x ∈ tsupport (gradient ζ) :=
        subset_tsupport (gradient ζ) (Function.mem_support.mpr hgradNonzero)
      have hxnotN : x ∉ N := fun h => hxN (subset_closure h)
      have hhigh := hζgradientNew ⟨hgradSupport, hxnotN⟩
      change Hstar + rstar / 16 ≤ GKEK.ham U x at hhigh
      linarith [hGeomRpos]
  have hNoHalfOminus : ∀ x ∈ Ominus, ζ x ≠ 1 / 2 := by
    intro x hx hxhalf
    have hlow := hOminusLow hx
    change GKEK.ham U x < Hstar - δ at hlow
    have hheight := hlevelHeight x hxhalf
    linarith [hδ]
  have hNoHalfOplus : ∀ x ∈ Oplus, ζ x ≠ 1 / 2 := by
    intro x hx hxhalf
    have hlow := hOplusLow hx
    change GKEK.ham U x < Hstar - δ at hlow
    have hheight := hlevelHeight x hxhalf
    linarith [hδ]
  have hYzero : (0 : EuclideanSpace ℝ (Fin (2 * d - 1))) ∈ Y := by
    rw [hN.2.2]
    simp [hGZero, hGeomRpos]
  have hYzeroClosure : (0 : EuclideanSpace ℝ (Fin (2 * d - 1))) ∈ closure Y :=
    subset_closure hYzero
  have hfacePointMinus : ψ (sMinus, 0) ∈
      (fun c => z + P c) '' ((WithLp.toLp 2) '' ({sMinus} ×ˢ closure Y)) := by
    refine ⟨WithLp.toLp 2 (sMinus, 0), ?_, rfl⟩
    exact ⟨(sMinus, 0), ⟨rfl, hYzeroClosure⟩, rfl⟩
  have hfacePointPlus : ψ (sPlus, 0) ∈
      (fun c => z + P c) '' ((WithLp.toLp 2) '' ({sPlus} ×ˢ closure Y)) := by
    refine ⟨WithLp.toLp 2 (sPlus, 0), ?_, rfl⟩
    exact ⟨(sPlus, 0), ⟨rfl, hYzeroClosure⟩, rfl⟩
  have hOminusNe : Ominus.Nonempty :=
    ⟨ψ (sMinus, 0), hFaceMinus hfacePointMinus⟩
  have hOplusNe : Oplus.Nonempty :=
    ⟨ψ (sPlus, 0), hFacePlus hfacePointPlus⟩
  have hqaBase : GKEK.Phase.mk qa 0 ∈ {x | GKEK.ham U x < Hstar - δ₀} := by
    apply (connectedComponentIn_nonempty_iff).mp
    rw [← hOminus]
    exact hOminusNe
  have hqbBase : GKEK.Phase.mk qb 0 ∈ {x | GKEK.ham U x < Hstar - δ₀} := by
    apply (connectedComponentIn_nonempty_iff).mp
    rw [← hOplus]
    exact hOplusNe
  have hqaOminus : GKEK.Phase.mk qa 0 ∈ Ominus := by
    rw [hOminus]
    exact mem_connectedComponentIn hqaBase
  have hqbOplus : GKEK.Phase.mk qb 0 ∈ Oplus := by
    rw [hOplus]
    exact mem_connectedComponentIn hqbBase
  rcases hA.1 with ⟨θA, rA, hθA, hrA, hAshape⟩
  rcases hB.1 with ⟨θB, rB, hθB, hrB, hBshape⟩
  have hqaA : GKEK.Phase.mk qa 0 ∈ A := by
    rw [hAshape]
    change ‖(GKEK.Phase.mk qa 0).q - qa‖ ^ 2 +
      ‖(GKEK.Phase.mk qa 0).p + θA • ((GKEK.Phase.mk qa 0).q - qa)‖ ^ 2 ≤ rA ^ 2
    simp only [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk, WithLp.ofLp_toLp,
      sub_self, smul_zero, norm_zero, zero_add]
    norm_num
    exact sq_nonneg rA
  have hqbB : GKEK.Phase.mk qb 0 ∈ B := by
    rw [hBshape]
    change ‖(GKEK.Phase.mk qb 0).q - qb‖ ^ 2 +
      ‖(GKEK.Phase.mk qb 0).p + θB • ((GKEK.Phase.mk qb 0).q - qb)‖ ^ 2 ≤ rB ^ 2
    simp only [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk, WithLp.ofLp_toLp,
      sub_self, smul_zero, norm_zero, zero_add]
    norm_num
    exact sq_nonneg rB
  have hqaValue : ζ (GKEK.Phase.mk qa 0) = 1 := by
    have hval₀ := hζA _ hqaA
    have hlow := hOminusLow hqaOminus
    change GKEK.ham U (GKEK.Phase.mk qa 0) < Hstar - δ at hlow
    have hK₁ : GKEK.Phase.mk qa 0 ∈ K₁ := by
      change GKEK.ham U (GKEK.Phase.mk qa 0) ≤ Hstar + rstar / 16
      linarith [hδ, hδ₀, hδδ₀, hδr]
    simp [ζ, hbzeroOnK₁ _ hK₁, hval₀]
  have hqbValue : ζ (GKEK.Phase.mk qb 0) = 0 := by
    have hval₀ := hζB _ hqbB
    have hlow := hOplusLow hqbOplus
    change GKEK.ham U (GKEK.Phase.mk qb 0) < Hstar - δ at hlow
    have hK₁ : GKEK.Phase.mk qb 0 ∈ K₁ := by
      change GKEK.ham U (GKEK.Phase.mk qb 0) ≤ Hstar + rstar / 16
      linarith [hδ, hδ₀, hδδ₀, hδr]
    simp [ζ, hbzeroOnK₁ _ hK₁, hval₀]
  have hOminusPre : IsPreconnected Ominus := by
    rw [hOminus]
    exact isPreconnected_connectedComponentIn
  have hOplusPre : IsPreconnected Oplus := by
    rw [hOplus]
    exact isPreconnected_connectedComponentIn
  have hζcont : Continuous ζ := hζsmoothNew.continuous
  have hOminusSign : ∀ x ∈ Ominus, ζ x > 1 / 2 := by
    intro x hx
    exact hOminusPre.lt_of_ne hζcont.continuousOn
      (fun y hy => hNoHalfOminus y hy)
      ⟨GKEK.Phase.mk qa 0, hqaOminus, by rw [hqaValue]; norm_num⟩ hx
  have hOplusSign : ∀ x ∈ Oplus, ζ x < 1 / 2 := by
    intro x hx
    exact hOplusPre.gt_of_ne hζcont.continuousOn
      (fun y hy => hNoHalfOplus y hy)
      ⟨GKEK.Phase.mk qb 0, hqbOplus, by rw [hqbValue]; norm_num⟩ hx
  refine ⟨ζ, hζsmoothNew, hζcompactNew, hζrangeNew, ?_, ?_, ?_, ?_, ?_,
    hζgradientNew, hOminusSign, hOplusSign, hregularLevel, hlevelHeight,
    ⟨OA, OB, hOAopen, hOBopen, hAOA, hBOB, hOAOB, ?_, ?_⟩⟩
  · intro x hx
    simpa [ζ, hbzeroOnOA x (hAOA hx)] using hζA x hx
  · intro x hx
    simpa [ζ, hbzeroOnOB x (hBOB hx)] using hζB x hx
  · intro x hx
    simp [ζ, hbzeroOnBridge x hx]
  · intro x hx
    simp [ζ, hbzeroOnK₁ x hx]
  · refine ⟨(K)ᶜ, (K)ᶜ, hKclosed.isOpen_compl, hKclosed.isOpen_compl, ?_, ?_, ?_, ?_⟩
    · intro x hx hK
      have hxV := hKsubV hK
      exact hxV.1.2 hx
    · intro x hx hK
      have hxV := hKsubV hK
      exact hxV.2 hx
    · intro x hx
      have hzero : b x = 0 := by
        by_contra hbx
        exact hx (hbSupport (Function.mem_support.mpr hbx))
      simp [ζ, hzero]
    · intro x hx
      have hzero : b x = 0 := by
        by_contra hbx
        exact hx (hbSupport (Function.mem_support.mpr hbx))
      simp [ζ, hzero]
  · intro x hx
    simpa [ζ, hbzeroOnOA x hx] using hζOA x hx
  · intro x hx
    simpa [ζ, hbzeroOnOB x hx] using hζOB x hx

end GKEK.Internal.Diffusive
