/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Pos
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Momentum Sobolev slices

For almost every position, the momentum slice of a product-cube Sobolev function has the sliced weak
momentum gradient (the sobolev slices step in the proof of the momentum fluctuation bound with its
side-length factor). -/

@[expose] public noncomputable section

open MeasureTheory Set Topology TopologicalSpace TestFunction
open scoped ENNReal Distributions Gradient ContDiff

namespace GKEK.Internal.Wells

local instance instBcEqZSobolevSlicesFactTwoLe : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance instBcEqZSobolevSlicesFactTwoNeTop :
    Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

private def tensorTest {dq dp : ℕ} {Oq : Opens (GKEK.Pos dq)}
    {Op : Opens (GKEK.Pos dp)}
    (O : Opens (GKEK.Pos dq × GKEK.Pos dp))
    (hO : (O : Set (GKEK.Pos dq × GKEK.Pos dp)) =
      (Oq : Set (GKEK.Pos dq)) ×ˢ (Op : Set (GKEK.Pos dp)))
    (α : 𝓓(Oq, ℝ)) (β : 𝓓(Op, ℝ)) : 𝓓(O, ℝ) := by
  let f : GKEK.Pos dq × GKEK.Pos dp → ℝ := fun z => α z.1 * β z.2
  have hα : ContDiff ℝ ∞ (α : GKEK.Pos dq → ℝ) := TestFunction.contDiff α
  have hβ : ContDiff ℝ ∞ (β : GKEK.Pos dp → ℝ) := TestFunction.contDiff β
  have hf : ContDiff ℝ ∞ f := by
    dsimp [f]
    simpa only [Function.comp_apply] using
      (hα.comp contDiff_fst).mul (hβ.comp contDiff_snd)
  have hK : IsCompact (tsupport α ×ˢ tsupport β) :=
    (TestFunction.hasCompactSupport α).prod (TestFunction.hasCompactSupport β)
  have hsupport : Function.support f ⊆ tsupport α ×ˢ tsupport β := by
    rintro ⟨x, y⟩ hxy
    change f (x, y) ≠ 0 at hxy
    have hxy' : α x * β y ≠ 0 := by simpa [f] using hxy
    refine ⟨?_, ?_⟩
    · apply (subset_tsupport α)
      change α x ≠ 0
      intro hx
      exact hxy' (by rw [hx]; simp)
    · apply (subset_tsupport β)
      change β y ≠ 0
      intro hy
      exact hxy' (by rw [hy]; simp)
  have hcompact : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact hK hsupport
  have htsupport : tsupport f ⊆ tsupport α ×ˢ tsupport β := by
    change closure (Function.support f) ⊆ tsupport α ×ˢ tsupport β
    exact closure_minimal hsupport hK.isClosed
  have hsub : tsupport f ⊆ (Oq : Set (GKEK.Pos dq)) ×ˢ (Op : Set (GKEK.Pos dp)) :=
    htsupport.trans (Set.prod_mono
      (TestFunction.tsupport_subset α) (TestFunction.tsupport_subset β))
  exact ⟨f, hf, hcompact, by rw [hO]; exact hsub⟩

private theorem lineDeriv_tensorTest {dq dp : ℕ} {Oq : Opens (GKEK.Pos dq)}
    {Op : Opens (GKEK.Pos dp)}
    {O : Opens (GKEK.Pos dq × GKEK.Pos dp)}
    (hO : (O : Set (GKEK.Pos dq × GKEK.Pos dp)) =
      (Oq : Set (GKEK.Pos dq)) ×ˢ (Op : Set (GKEK.Pos dp)))
    (α : 𝓓(Oq, ℝ)) (β : 𝓓(Op, ℝ)) (x : GKEK.Pos dq) (y v : GKEK.Pos dp) :
    lineDeriv ℝ (tensorTest O hO α β : GKEK.Pos dq × GKEK.Pos dp → ℝ) (x, y)
      ((0 : GKEK.Pos dq), v) =
      α x * lineDeriv ℝ (β : GKEK.Pos dp → ℝ) y v := by
  simp [tensorTest, lineDeriv, Prod.smul_mk, Prod.mk_add_mk]

private theorem ae_memLp_slices {dq dp : ℕ} (Qq : Set (GKEK.Pos dq))
    (Qp : Set (GKEK.Pos dp)) (u : GKEK.Pos dq × GKEK.Pos dp → ℝ)
    (G : GKEK.Pos dq × GKEK.Pos dp → GKEK.Pos dp)
    (hu : MemLp u (2 : ℝ≥0∞) (volume.restrict (Qq ×ˢ Qp)))
    (hG : MemLp G (2 : ℝ≥0∞) (volume.restrict (Qq ×ˢ Qp))) :
    ∀ᵐ q ∂(volume.restrict Qq),
      MemLp (fun p => u (q, p)) (2 : ℝ≥0∞) (volume.restrict Qp) ∧
      MemLp (fun p => G (q, p)) (2 : ℝ≥0∞) (volume.restrict Qp) := by
  let μq : Measure (GKEK.Pos dq) := volume.restrict Qq
  let μp : Measure (GKEK.Pos dp) := volume.restrict Qp
  let μprod : Measure (GKEK.Pos dq × GKEK.Pos dp) := μq.prod μp
  have hmeasure : μprod = volume.restrict (Qq ×ˢ Qp) := by
    simp only [μprod, μq, μp, Measure.prod_restrict, ← Measure.volume_eq_prod]
  have huProd : MemLp u (2 : ℝ≥0∞) μprod := by simpa [hmeasure] using hu
  have hGProd : MemLp G (2 : ℝ≥0∞) μprod := by simpa [hmeasure] using hG
  have huSecAesm : ∀ᵐ q ∂μq, AEStronglyMeasurable (fun p => u (q, p)) μp :=
    huProd.aestronglyMeasurable.prodMk_left
  have hGSecAesm : ∀ᵐ q ∂μq, AEStronglyMeasurable (fun p => G (q, p)) μp :=
    hGProd.aestronglyMeasurable.prodMk_left
  have huSq : Integrable (fun z => ‖u z‖ ^ 2) μprod :=
    (memLp_two_iff_integrable_sq_norm huProd.aestronglyMeasurable).mp huProd
  have hGSq : Integrable (fun z => ‖G z‖ ^ 2) μprod :=
    (memLp_two_iff_integrable_sq_norm hGProd.aestronglyMeasurable).mp hGProd
  have huSecSq := huSq.prod_right_ae
  have hGSecSq := hGSq.prod_right_ae
  filter_upwards [huSecAesm, hGSecAesm, huSecSq, hGSecSq] with q huAesm hGAesm huSqq hGSqq
  constructor
  · exact (memLp_two_iff_integrable_sq_norm huAesm).2 huSqq
  · exact (memLp_two_iff_integrable_sq_norm hGAesm).2 hGSqq

private theorem testFunction_norm_bound {d : ℕ} {O : Opens (GKEK.Pos d)}
    (φ : 𝓓(O, ℝ)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖φ x‖ ≤ C := by
  obtain ⟨C, hC⟩ := BoundedContinuousMapClass.map_bounded φ
  have hC0 : 0 ≤ C := by simpa using hC 0 0
  refine ⟨C + ‖φ 0‖, add_nonneg hC0 (norm_nonneg _), fun x => ?_⟩
  calc
    ‖φ x‖ = ‖(φ x - φ 0) + φ 0‖ := by congr 1; ring
    _ ≤ ‖φ x - φ 0‖ + ‖φ 0‖ := norm_add_le _ _
    _ = dist (φ x) (φ 0) + ‖φ 0‖ := by rw [dist_eq_norm]
    _ ≤ C + ‖φ 0‖ := add_le_add (hC x 0) le_rfl

set_option linter.style.haveILetI false in
private theorem ae_pairing_for_test {dq dp : ℕ} (Qq : Set (GKEK.Pos dq)) (Qp : Set (GKEK.Pos dp))
    (hQq_open : IsOpen Qq) (hQp_open : IsOpen Qp)
    (hQq_bounded : Bornology.IsBounded Qq) (hQp_bounded : Bornology.IsBounded Qp)
    (u : GKEK.Pos dq × GKEK.Pos dp → ℝ) (G : GKEK.Pos dq × GKEK.Pos dp → GKEK.Pos dp)
    (hu : MemLp u (2 : ℝ≥0∞) (volume.restrict (Qq ×ˢ Qp)))
    (hG : MemLp G (2 : ℝ≥0∞) (volume.restrict (Qq ×ˢ Qp)))
    (hweak : ∀ j : Fin dp,
      TauCeti.HasWeakLineDerivOn volume
        ⟨Qq ×ˢ Qp, hQq_open.prod hQp_open⟩ u
        (fun z => inner ℝ (G z) (EuclideanSpace.single j 1))
        ((0 : GKEK.Pos dq), EuclideanSpace.single j 1))
    (j : Fin dp) (β : 𝓓(⟨Qp, hQp_open⟩, ℝ)) :
    ∀ᵐ q ∂(volume.restrict Qq),
      ∫ p, lineDeriv ℝ (β : GKEK.Pos dp → ℝ) p (EuclideanSpace.single j 1) * u (q, p)
          ∂(volume.restrict Qp) =
        -∫ p, (β : GKEK.Pos dp → ℝ) p * inner ℝ (G (q, p)) (EuclideanSpace.single j 1)
          ∂(volume.restrict Qp) := by
  let Oq : Opens (GKEK.Pos dq) := ⟨Qq, hQq_open⟩
  let Op : Opens (GKEK.Pos dp) := ⟨Qp, hQp_open⟩
  let O : Opens (GKEK.Pos dq × GKEK.Pos dp) := ⟨Qq ×ˢ Qp, hQq_open.prod hQp_open⟩
  have hO : (O : Set (GKEK.Pos dq × GKEK.Pos dp)) =
      (Oq : Set (GKEK.Pos dq)) ×ˢ (Op : Set (GKEK.Pos dp)) := rfl
  let μq : Measure (GKEK.Pos dq) := volume.restrict Qq
  let μp : Measure (GKEK.Pos dp) := volume.restrict Qp
  let μprod : Measure (GKEK.Pos dq × GKEK.Pos dp) := μq.prod μp
  have hμqFinite : IsFiniteMeasure μq := by
    apply (isFiniteMeasure_restrict).2
    exact hQq_bounded.measure_lt_top.ne
  have hμpFinite : IsFiniteMeasure μp := by
    apply (isFiniteMeasure_restrict).2
    exact hQp_bounded.measure_lt_top.ne
  letI instBcEqZSobolevSlicesFiniteQq : IsFiniteMeasure μq := hμqFinite
  letI instBcEqZSobolevSlicesFiniteQp : IsFiniteMeasure μp := hμpFinite
  letI instBcEqZSobolevSlicesFiniteProd : IsFiniteMeasure μprod := inferInstance
  have hmeasure : μprod = volume.restrict (Qq ×ˢ Qp) := by
    simp only [μprod, μq, μp, Measure.prod_restrict, ← Measure.volume_eq_prod]
  have huProd : MemLp u (2 : ℝ≥0∞) μprod := by simpa [hmeasure] using hu
  have hGProd : MemLp G (2 : ℝ≥0∞) μprod := by simpa [hmeasure] using hG
  have huL1 : Integrable u μprod :=
    memLp_one_iff_integrable.mp (huProd.mono_exponent (by norm_num))
  let e : GKEK.Pos dp := EuclideanSpace.single j 1
  let gj : GKEK.Pos dq × GKEK.Pos dp → ℝ := fun z => inner ℝ e (G z)
  have hgjAesm : AEStronglyMeasurable gj μprod := by
    exact (innerSL ℝ e).continuous.comp_aestronglyMeasurable hGProd.aestronglyMeasurable
  have hgjBound : ∀ᵐ z ∂μprod, ‖gj z‖ ≤ ‖G z‖ := by
    filter_upwards with z
    dsimp [gj]
    simpa [e] using (norm_inner_le_norm (𝕜 := ℝ) e (G z))
  have hgjProd : MemLp gj (2 : ℝ≥0∞) μprod := hGProd.mono hgjAesm hgjBound
  have hgjL1 : Integrable gj μprod :=
    memLp_one_iff_integrable.mp (hgjProd.mono_exponent (by norm_num))
  let βD : 𝓓(Op, ℝ) := LineDeriv.lineDerivOp e β
  have hβD (p : GKEK.Pos dp) : βD p = lineDeriv ℝ (β : GKEK.Pos dp → ℝ) p e :=
    by simp [βD]
  obtain ⟨CD, hCD0, hCD⟩ := testFunction_norm_bound βD
  obtain ⟨Cβ, hCβ0, hCβ⟩ := testFunction_norm_bound β
  have hβDMeas : AEStronglyMeasurable (fun z : GKEK.Pos dq × GKEK.Pos dp => βD z.2) μprod :=
    ((TestFunction.continuous βD).comp continuous_snd).aestronglyMeasurable
  have hβMeas : AEStronglyMeasurable (fun z : GKEK.Pos dq × GKEK.Pos dp => β z.2) μprod :=
    ((TestFunction.continuous β).comp continuous_snd).aestronglyMeasurable
  have hβDBound : ∀ᵐ z ∂μprod, ‖βD z.2‖ ≤ CD :=
    Filter.Eventually.of_forall fun z => hCD z.2
  have hβBound : ∀ᵐ z ∂μprod, ‖β z.2‖ ≤ Cβ :=
    Filter.Eventually.of_forall fun z => hCβ z.2
  have hDU : Integrable (fun z : GKEK.Pos dq × GKEK.Pos dp => βD z.2 * u z) μprod :=
    huL1.bdd_mul hβDMeas hβDBound
  have hβG : Integrable (fun z : GKEK.Pos dq × GKEK.Pos dp => β z.2 * gj z) μprod :=
    hgjL1.bdd_mul hβMeas hβBound
  let f₁ : GKEK.Pos dq → ℝ := fun q => ∫ p, βD p * u (q, p) ∂μp
  let f₂ : GKEK.Pos dq → ℝ := fun q => ∫ p, β p * gj (q, p) ∂μp
  let f : GKEK.Pos dq → ℝ := f₁ + f₂
  have hf₁ : Integrable f₁ μq := by
    exact hDU.integral_prod_left
  have hf₂ : Integrable f₂ μq := by
    exact hβG.integral_prod_left
  have hf : Integrable f μq := hf₁.add hf₂
  let αTest (a : GKEK.Pos dq → ℝ) (ha : ContDiff ℝ ∞ a)
      (hac : HasCompactSupport a) (has : tsupport a ⊆ Qq) : 𝓓(Oq, ℝ) := ⟨a, ha, hac, has⟩
  have hfLoc : LocallyIntegrableOn f Qq volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict hf.locallyIntegrable
  have hzero : ∀ᵐ q ∂volume, q ∈ Qq → f q = 0 :=
    hQq_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero hfLoc fun a ha hac has => by
      let αt := αTest a ha hac has
      let φ : 𝓓(O, ℝ) := tensorTest O hO αt β
      have hφline : ∀ z, lineDeriv ℝ (φ : GKEK.Pos dq × GKEK.Pos dp → ℝ) z
          ((0 : GKEK.Pos dq), e) =
          a z.1 * βD z.2 := by
        intro z
        rw [show φ = tensorTest O hO αt β from rfl,
          lineDeriv_tensorTest hO αt β z.1 z.2 e, hβD]
        simp [αt, αTest]
      have hleftIdent (z : GKEK.Pos dq × GKEK.Pos dp) :
          a z.1 * (βD z.2 * u z) =
            lineDeriv ℝ (φ : GKEK.Pos dq × GKEK.Pos dp → ℝ) z
              ((0 : GKEK.Pos dq), e) * u z := by
        rw [hφline z]
        ring
      have hrightIdent (z : GKEK.Pos dq × GKEK.Pos dp) :
          a z.1 * (β z.2 * gj z) =
            (φ : GKEK.Pos dq × GKEK.Pos dp → ℝ) z * inner ℝ (G z) e := by
        change a z.1 * (β z.2 * inner ℝ e (G z)) =
          a z.1 * β z.2 * inner ℝ (G z) e
        rw [real_inner_comm]
        ring
      have hleftSupport : ∀ z ∉ Qq ×ˢ Qp,
          a z.1 * (βD z.2 * u z) = 0 := by
        intro z hz
        have hz' : z.1 ∉ Qq ∨ z.2 ∉ Qp := by
          by_cases hq : z.1 ∈ Qq
          · exact Or.inr (fun hp => hz ⟨hq, hp⟩)
          · exact Or.inl hq
        rcases hz' with hq | hp
        · have ha0 : a z.1 = 0 := by
            by_contra hne
            exact hq ((TestFunction.tsupport_subset αt) ((subset_tsupport a) hne))
          simp [ha0]
        · have hD0 : βD z.2 = 0 := by
            by_contra hne
            exact hp ((TestFunction.tsupport_subset βD) ((subset_tsupport βD) hne))
          simp [hD0]
      have hrightSupport : ∀ z ∉ Qq ×ˢ Qp,
          a z.1 * (β z.2 * gj z) = 0 := by
        intro z hz
        have hz' : z.1 ∉ Qq ∨ z.2 ∉ Qp := by
          by_cases hq : z.1 ∈ Qq
          · exact Or.inr (fun hp => hz ⟨hq, hp⟩)
          · exact Or.inl hq
        rcases hz' with hq | hp
        · have ha0 : a z.1 = 0 := by
            by_contra hne
            exact hq ((TestFunction.tsupport_subset αt) ((subset_tsupport a) hne))
          simp [ha0]
        · have hβ0 : β z.2 = 0 := by
            by_contra hne
            exact hp ((TestFunction.tsupport_subset β) ((subset_tsupport β) hne))
          simp [hβ0]
      have hleftRestr :
          ∫ z, a z.1 * (βD z.2 * u z) ∂μprod =
              ∫ z, lineDeriv ℝ (φ : GKEK.Pos dq × GKEK.Pos dp → ℝ) z
                ((0 : GKEK.Pos dq), e) * u z
                ∂volume := by
        calc
          ∫ z, a z.1 * (βD z.2 * u z) ∂μprod =
              ∫ z in Qq ×ˢ Qp, a z.1 * (βD z.2 * u z) ∂volume := by
                rw [hmeasure]
          _ = ∫ z, a z.1 * (βD z.2 * u z) ∂volume :=
                setIntegral_eq_integral_of_forall_compl_eq_zero hleftSupport
          _ = ∫ z, lineDeriv ℝ (φ : GKEK.Pos dq × GKEK.Pos dp → ℝ) z
              ((0 : GKEK.Pos dq), e) * u z
            ∂volume := by
                exact integral_congr_ae (Filter.Eventually.of_forall hleftIdent)
      have hrightRestr :
          ∫ z, a z.1 * (β z.2 * gj z) ∂μprod =
            ∫ z, (φ : GKEK.Pos dq × GKEK.Pos dp → ℝ) z * inner ℝ (G z) e ∂volume := by
        calc
          ∫ z, a z.1 * (β z.2 * gj z) ∂μprod =
              ∫ z in Qq ×ˢ Qp, a z.1 * (β z.2 * gj z) ∂volume := by
                rw [hmeasure]
          _ = ∫ z, a z.1 * (β z.2 * gj z) ∂volume :=
                setIntegral_eq_integral_of_forall_compl_eq_zero hrightSupport
          _ = ∫ z, (φ : GKEK.Pos dq × GKEK.Pos dp → ℝ) z * inner ℝ (G z) e ∂volume := by
                exact integral_congr_ae (Filter.Eventually.of_forall hrightIdent)
      have hleftProd : Integrable
          (fun z : GKEK.Pos dq × GKEK.Pos dp => a z.1 * (βD z.2 * u z)) μprod := by
        have haMeas : AEStronglyMeasurable (fun z : GKEK.Pos dq × GKEK.Pos dp => a z.1) μprod :=
          (ha.continuous.comp continuous_fst).aestronglyMeasurable
        obtain ⟨Ca, hCa0, hCa⟩ := testFunction_norm_bound αt
        have haBound : ∀ᵐ z ∂μprod, ‖a z.1‖ ≤ Ca :=
          Filter.Eventually.of_forall fun z => by simpa [αt, αTest] using hCa z.1
        exact hDU.bdd_mul haMeas haBound
      have hrightProd : Integrable
          (fun z : GKEK.Pos dq × GKEK.Pos dp => a z.1 * (β z.2 * gj z)) μprod := by
        have haMeas : AEStronglyMeasurable (fun z : GKEK.Pos dq × GKEK.Pos dp => a z.1) μprod :=
          (ha.continuous.comp continuous_fst).aestronglyMeasurable
        obtain ⟨Ca, hCa0, hCa⟩ := testFunction_norm_bound αt
        have haBound : ∀ᵐ z ∂μprod, ‖a z.1‖ ≤ Ca :=
          Filter.Eventually.of_forall fun z => by simpa [αt, αTest] using hCa z.1
        exact hβG.bdd_mul haMeas haBound
      have hiterLeft :
          ∫ z, a z.1 * (βD z.2 * u z) ∂μprod = ∫ q, a q * f₁ q ∂μq := by
        rw [MeasureTheory.integral_prod _ hleftProd]
        simp [f₁, μq, μp, integral_const_mul]
      have hiterRight :
          ∫ z, a z.1 * (β z.2 * gj z) ∂μprod = ∫ q, a q * f₂ q ∂μq := by
        rw [MeasureTheory.integral_prod _ hrightProd]
        simp [f₂, μq, μp, integral_const_mul]
      have hweakId := (hweak j).integral_lineDeriv_smul_eq_neg_integral_smul φ
      have hweakProd :
          ∫ z, a z.1 * (βD z.2 * u z) ∂μprod =
            -∫ z, a z.1 * (β z.2 * gj z) ∂μprod := by
        calc
          ∫ z, a z.1 * (βD z.2 * u z) ∂μprod =
              ∫ z, lineDeriv ℝ (φ : GKEK.Pos dq × GKEK.Pos dp → ℝ) z
                ((0 : GKEK.Pos dq), e) * u z
                ∂volume := hleftRestr
          _ = -∫ z, (φ : GKEK.Pos dq × GKEK.Pos dp → ℝ) z * inner ℝ (G z) e ∂volume := by
                simpa only [smul_eq_mul] using hweakId
          _ = -∫ z, a z.1 * (β z.2 * gj z) ∂μprod := by
                rw [← hrightRestr]
      have houter : ∫ q, a q * f₁ q ∂μq = -∫ q, a q * f₂ q ∂μq :=
        hiterLeft.symm.trans (hweakProd.trans (congrArg Neg.neg hiterRight))
      have haMeasQ : AEStronglyMeasurable a μq := ha.continuous.aestronglyMeasurable
      obtain ⟨Ca, hCa0, hCa⟩ := testFunction_norm_bound αt
      have haBoundQ : ∀ᵐ q ∂μq, ‖a q‖ ≤ Ca := Filter.Eventually.of_forall hCa
      have haF₁ : Integrable (fun q => a q * f₁ q) μq := hf₁.bdd_mul haMeasQ haBoundQ
      have haF₂ : Integrable (fun q => a q * f₂ q) μq := hf₂.bdd_mul haMeasQ haBoundQ
      have hFzero : ∫ q, a q * f q ∂μq = 0 := by
        rw [show (fun q => a q * f q) = fun q => a q * f₁ q + a q * f₂ q by
          funext q; simp [f]; ring, integral_add haF₁ haF₂, houter]
        ring
      have haZero : ∀ q ∉ Qq, a q * f q = 0 := by
        intro q hq
        have hq' : q ∉ tsupport a := fun h => hq (has h)
        have haq : a q = 0 := by
          by_contra hne
          exact hq' ((subset_tsupport a) hne)
        simp [haq]
      calc
        ∫ q, a q • f q ∂volume = ∫ q in Qq, a q • f q ∂volume :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero
            (by simpa only [smul_eq_mul] using haZero)).symm
        _ = ∫ q, a q * f q ∂μq := rfl
        _ = 0 := hFzero
  filter_upwards [(ae_restrict_iff' hQq_open.measurableSet).2 hzero] with q hq
  have hsum : f₁ q + f₂ q = 0 := by simpa [f] using hq
  have hpair : f₁ q = -f₂ q := by linarith
  simpa [f₁, f₂, βD, gj, e, hβD, real_inner_comm] using hpair

set_option linter.style.haveILetI false in
private theorem hasWeakFDerivOn_of_slice_pairings {dp : ℕ} (Qp : Set (GKEK.Pos dp))
    (hQp_open : IsOpen Qp) (hQp_bounded : Bornology.IsBounded Qp)
    (u G : GKEK.Pos dp → _) (hu : MemLp u (2 : ℝ≥0∞) (volume.restrict Qp))
    (hG : MemLp G (2 : ℝ≥0∞) (volume.restrict Qp))
    (hpair : ∀ j : Fin dp, ∀ β : 𝓓(⟨Qp, hQp_open⟩, ℝ),
      ∫ p, lineDeriv ℝ (β : GKEK.Pos dp → ℝ) p (EuclideanSpace.single j 1) * u p
          ∂(volume.restrict Qp) =
        -∫ p, (β : GKEK.Pos dp → ℝ) p * inner ℝ (G p) (EuclideanSpace.single j 1)
          ∂(volume.restrict Qp)) :
    TauCeti.HasWeakFDerivOn volume ⟨Qp, hQp_open⟩ u (fun p => innerSL ℝ (G p)) := by
  let Op : Opens (GKEK.Pos dp) := ⟨Qp, hQp_open⟩
  let μp : Measure (GKEK.Pos dp) := volume.restrict Qp
  have hμpFinite : IsFiniteMeasure μp := by
    apply (isFiniteMeasure_restrict).2
    exact hQp_bounded.measure_lt_top.ne
  letI instBcEqZSobolevSlicesPairingFinite : IsFiniteMeasure μp := hμpFinite
  have huL1 : Integrable u μp :=
    memLp_one_iff_integrable.mp (hu.mono_exponent (by norm_num))
  have huLoc : LocallyIntegrableOn u Qp volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict huL1.locallyIntegrable
  let b : Module.Basis (Fin dp) ℝ (GKEK.Pos dp) :=
    (EuclideanSpace.basisFun (Fin dp) ℝ).toBasis
  let D : GKEK.Pos dp → GKEK.Pos dp →L[ℝ] ℝ := fun p => innerSL ℝ (G p)
  have hline (j : Fin dp) :
      TauCeti.HasWeakLineDerivOn volume Op u
        (fun p => inner ℝ (G p) (EuclideanSpace.single j 1))
        (EuclideanSpace.single j 1) := by
    let e : GKEK.Pos dp := EuclideanSpace.single j 1
    let gj : GKEK.Pos dp → ℝ := fun p => inner ℝ (G p) e
    have hgjAesm : AEStronglyMeasurable gj μp := by
      exact (innerSL ℝ e).continuous.comp_aestronglyMeasurable hG.aestronglyMeasurable |>.congr
        (Filter.Eventually.of_forall fun p => (real_inner_comm e (G p)).symm)
    have hgjBound : ∀ᵐ p ∂μp, ‖gj p‖ ≤ ‖G p‖ := by
      filter_upwards with p
      simpa [gj, e] using (norm_inner_le_norm (𝕜 := ℝ) (G p) e)
    have hgj : MemLp gj (2 : ℝ≥0∞) μp := hG.mono hgjAesm hgjBound
    have hgjL1 : Integrable gj μp :=
      memLp_one_iff_integrable.mp (hgj.mono_exponent (by norm_num))
    have hgjLoc : LocallyIntegrableOn gj Qp volume :=
      locallyIntegrableOn_of_locallyIntegrable_restrict hgjL1.locallyIntegrable
    have hweak : TauCeti.HasWeakLineDerivOn volume Op u gj e := by
      apply (TauCeti.hasWeakLineDerivOn_iff_testFunction).2
      refine ⟨inferInstance, huLoc, hgjLoc, ?_⟩
      intro β
      have hderivZero (p : GKEK.Pos dp) (hp : p ∉ Qp) :
          lineDeriv ℝ (β : GKEK.Pos dp → ℝ) p e = 0 := by
        have hpTs : p ∉ tsupport (LineDeriv.lineDerivOp e β) := by
          intro hts
          exact hp ((TestFunction.tsupport_subset (LineDeriv.lineDerivOp e β)) hts)
        have hzero := image_eq_zero_of_notMem_tsupport hpTs
        simpa [TestFunction.lineDerivOp_apply] using hzero
      have hβZero (p : GKEK.Pos dp) (hp : p ∉ Qp) : (β : GKEK.Pos dp → ℝ) p = 0 := by
        have hpTs : p ∉ tsupport β := fun hts => hp (TestFunction.tsupport_subset β hts)
        exact image_eq_zero_of_notMem_tsupport hpTs
      have hleft :
          ∫ p, lineDeriv ℝ (β : GKEK.Pos dp → ℝ) p e * u p ∂volume =
            ∫ p, lineDeriv ℝ (β : GKEK.Pos dp → ℝ) p e * u p ∂μp := by
        calc
          ∫ p, lineDeriv ℝ (β : GKEK.Pos dp → ℝ) p e * u p ∂volume =
              ∫ p in Qp, lineDeriv ℝ (β : GKEK.Pos dp → ℝ) p e * u p ∂volume :=
                (setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => by
                  rw [hderivZero p hp]; simp)).symm
          _ = _ := rfl
      have hright :
          ∫ p, (β : GKEK.Pos dp → ℝ) p * gj p ∂volume =
            ∫ p, (β : GKEK.Pos dp → ℝ) p * gj p ∂μp := by
        calc
          ∫ p, (β : GKEK.Pos dp → ℝ) p * gj p ∂volume =
              ∫ p in Qp, (β : GKEK.Pos dp → ℝ) p * gj p ∂volume :=
                (setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => by
                  rw [hβZero p hp]; simp)).symm
          _ = _ := rfl
      have hpairFull := hpair j β
      rw [← hleft, ← hright] at hpairFull
      simpa [gj, e, smul_eq_mul] using hpairFull
    apply hweak.congr_ae_deriv
    filter_upwards with p
    simp [gj, e]
  have hlineBasis (j : Fin dp) :
      TauCeti.HasWeakLineDerivOn volume Op u (fun p => D p (b j)) (b j) := by
    simpa [D, b, Op, EuclideanSpace.basisFun_apply, innerSL_apply_apply] using hline j
  exact b.hasWeakFDerivOn_of_forall huLoc hlineBasis

set_option maxHeartbeats 350000 in
-- The graph-space dense-range step uses nested Lp maps; this increase keeps extensionality checks
-- within one elaboration.
set_option linter.style.haveILetI false in
/-- For almost every position, the momentum slice has the sliced weak momentum gradient (the sobolev
slices step in the proof of the momentum fluctuation bound with its side-length factor), with
independent factor dimensions. -/
theorem bc_z_sobolev_slices_prod {dq dp : ℕ}
    (Qq : Set (GKEK.Pos dq)) (Qp : Set (GKEK.Pos dp))
    (hQq_open : IsOpen Qq) (hQp_open : IsOpen Qp)
    (hQq_bounded : Bornology.IsBounded Qq) (hQp_bounded : Bornology.IsBounded Qp)
    (u : GKEK.Pos dq × GKEK.Pos dp → ℝ)
    (G : GKEK.Pos dq × GKEK.Pos dp → GKEK.Pos dp)
    (hu : MemLp u (2 : ℝ≥0∞) (volume.restrict (Qq ×ˢ Qp)))
    (hG : MemLp G (2 : ℝ≥0∞) (volume.restrict (Qq ×ˢ Qp)))
    (hweak : ∀ j : Fin dp,
      TauCeti.HasWeakLineDerivOn volume ⟨Qq ×ˢ Qp, hQq_open.prod hQp_open⟩ u
        (fun z => inner ℝ (G z) (EuclideanSpace.single j 1))
        ((0 : GKEK.Pos dq), EuclideanSpace.single j 1)) :
    ∀ᵐ q ∂(volume.restrict Qq),
      MemLp (fun p => u (q, p)) (2 : ℝ≥0∞) (volume.restrict Qp) ∧
      MemLp (fun p => G (q, p)) (2 : ℝ≥0∞) (volume.restrict Qp) ∧
      TauCeti.HasWeakFDerivOn volume ⟨Qp, hQp_open⟩ (fun p => u (q, p))
        (fun p => innerSL ℝ (G (q, p))) := by
  let Oq : Opens (GKEK.Pos dq) := ⟨Qq, hQq_open⟩
  let Op : Opens (GKEK.Pos dp) := ⟨Qp, hQp_open⟩
  let μp : Measure (GKEK.Pos dp) := volume.restrict Qp
  have hμpFinite : IsFiniteMeasure μp := by
    apply (isFiniteMeasure_restrict).2
    exact hQp_bounded.measure_lt_top.ne
  letI instBcEqZSobolevSlicesMainFiniteP : IsFiniteMeasure μp := hμpFinite
  have hμpSeparable : MeasureTheory.IsSeparable μp :=
    MeasureTheory.isSeparable_of_sigmaFinite μp
  letI instBcEqZSobolevSlicesMainSeparableP : MeasureTheory.IsSeparable μp := hμpSeparable
  let S : Set (TauCeti.W1p volume Op 2) :=
    Set.range (TauCeti.W1p.ofTestFunctionₗ volume Op 2)
  letI instBcEqZSobolevSlicesW1pSecondCountable :
      SecondCountableTopology (TauCeti.W1p volume Op 2) := inferInstance
  letI instBcEqZSobolevSlicesRangeSecondCountable : SecondCountableTopology S := inferInstance
  letI instBcEqZSobolevSlicesRangeNonempty : Nonempty S := by
    refine ⟨⟨TauCeti.W1p.ofTestFunctionₗ volume Op 2 0, ?_⟩⟩
    exact ⟨0, by simp⟩
  obtain ⟨seq, hseq⟩ := TopologicalSpace.exists_dense_seq S
  let βseq (n : ℕ) : 𝓓(Op, ℝ) := Classical.choose (seq n).property
  have hβseq (n : ℕ) : TauCeti.W1p.ofTestFunctionₗ volume Op 2 (βseq n) = (seq n).val :=
    Classical.choose_spec (seq n).property
  have hseqPair : ∀ᵐ q ∂(volume.restrict Qq), ∀ j : Fin dp, ∀ n : ℕ,
      ∫ p, lineDeriv ℝ (βseq n : GKEK.Pos dp → ℝ) p (EuclideanSpace.single j 1) * u (q, p)
          ∂(volume.restrict Qp) =
        -∫ p, (βseq n : GKEK.Pos dp → ℝ) p *
          inner ℝ (G (q, p)) (EuclideanSpace.single j 1) ∂(volume.restrict Qp) := by
    filter_upwards [ae_all_iff.2 fun j => ae_all_iff.2 fun n =>
      ae_pairing_for_test Qq Qp hQq_open hQp_open hQq_bounded hQp_bounded u G hu hG hweak j
        (βseq n)] with q hq
    exact hq
  have hSlices := ae_memLp_slices Qq Qp u G hu hG
  filter_upwards [hSlices, hseqPair] with q hqSlice hqPair
  let uq : GKEK.Pos dp → ℝ := fun p => u (q, p)
  let Gq : GKEK.Pos dp → GKEK.Pos dp := fun p => G (q, p)
  have huq : MemLp uq (2 : ℝ≥0∞) (volume.restrict Qp) := by simpa [uq] using hqSlice.1
  have hGq : MemLp Gq (2 : ℝ≥0∞) (volume.restrict Qp) := by simpa [Gq] using hqSlice.2
  have hPairAll : ∀ j : Fin dp, ∀ β : 𝓓(Op, ℝ),
      ∫ p, lineDeriv ℝ (β : GKEK.Pos dp → ℝ) p (EuclideanSpace.single j 1) * uq p
          ∂(volume.restrict Qp) =
        -∫ p, (β : GKEK.Pos dp → ℝ) p * inner ℝ (Gq p) (EuclideanSpace.single j 1)
          ∂(volume.restrict Qp) := by
    intro j β
    let e : GKEK.Pos dp := EuclideanSpace.single j 1
    have heNorm : ‖e‖ = 1 := by
      simp [e]
    let gj : GKEK.Pos dp → ℝ := fun p => inner ℝ e (Gq p)
    have hgjAesm : AEStronglyMeasurable gj μp := by
      exact (innerSL ℝ e).continuous.comp_aestronglyMeasurable hGq.aestronglyMeasurable
    have hgjBound : ∀ᵐ p ∂μp, ‖gj p‖ ≤ ‖Gq p‖ := by
      filter_upwards with p
      calc
        ‖gj p‖ = ‖inner ℝ e (Gq p)‖ := rfl
        _ ≤ ‖e‖ * ‖Gq p‖ := norm_inner_le_norm e (Gq p)
        _ = ‖Gq p‖ := by rw [heNorm, one_mul]
    have hgj : MemLp gj (2 : ℝ≥0∞) μp := hGq.mono hgjAesm hgjBound
    let uLp : Lp ℝ 2 μp := huq.toLp uq
    let gLp : Lp ℝ 2 μp := hgj.toLp gj
    let eLp : GKEK.Pos dp →L[ℝ] ℝ := innerSL ℝ e
    let eLpLp := eLp.compLpL (2 : ℝ≥0∞) μp
    let T : TauCeti.W1p volume Op 2 →L[ℝ] ℝ :=
      (innerSL ℝ gLp).comp TauCeti.W1p.valueL +
        (innerSL ℝ uLp).comp (eLpLp.comp TauCeti.W1p.gradientL)
    have hvalue (β : 𝓓(Op, ℝ)) :
        inner ℝ gLp (TauCeti.W1p.valueL (TauCeti.W1p.ofTestFunctionₗ volume Op 2 β)) =
          ∫ p, (β : GKEK.Pos dp → ℝ) p * gj p ∂μp := by
      rw [TauCeti.W1p.valueL_apply, TauCeti.W1p.value_ofTestFunctionₗ, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hgj.coeFn_toLp,
        TauCeti.testFunctionLp_apply_ae (mu := volume) 2 β] with p hp hβ
      rw [hp, hβ]
      simp [gj, e, mul_comm]
    have hcoordAesm (β : 𝓓(Op, ℝ)) :
        AEStronglyMeasurable (fun p => inner ℝ e (∇ (β : GKEK.Pos dp → ℝ) p)) μp := by
      exact eLp.continuous.comp_aestronglyMeasurable
        (TauCeti.memLp_gradient_testFunction (mu := volume) 2 β).aestronglyMeasurable
    have hcoordBound (β : 𝓓(Op, ℝ)) :
        ∀ᵐ p ∂μp, ‖inner ℝ e (∇ (β : GKEK.Pos dp → ℝ) p)‖ ≤
          ‖∇ (β : GKEK.Pos dp → ℝ) p‖ := by
      filter_upwards with p
      calc
        ‖inner ℝ e (∇ (β : GKEK.Pos dp → ℝ) p)‖ ≤
            ‖e‖ * ‖∇ (β : GKEK.Pos dp → ℝ) p‖ :=
          norm_inner_le_norm (𝕜 := ℝ) e (∇ (β : GKEK.Pos dp → ℝ) p)
        _ = ‖∇ (β : GKEK.Pos dp → ℝ) p‖ := by rw [heNorm, one_mul]
    have hcoordMem (β : 𝓓(Op, ℝ)) :
        MemLp (fun p => inner ℝ e (∇ (β : GKEK.Pos dp → ℝ) p)) 2 μp :=
      (TauCeti.memLp_gradient_testFunction (mu := volume) 2 β).mono
        (hcoordAesm β) (hcoordBound β)
    have hcoordEq (β : 𝓓(Op, ℝ)) :
        eLpLp (TauCeti.gradientTestFunctionLp (mu := volume) 2 β) =
          (hcoordMem β).toLp _ := by
      apply Lp.ext
      have hcomp : eLpLp (TauCeti.gradientTestFunctionLp (mu := volume) 2 β) =ᵐ[μp]
          fun p => eLp (TauCeti.gradientTestFunctionLp (mu := volume) 2 β p) := by
        simpa [eLpLp, μp, Op] using
          eLp.coeFn_compLpL (TauCeti.gradientTestFunctionLp (mu := volume) 2 β)
      have hgrad : ∀ᵐ p ∂μp,
          TauCeti.gradientTestFunctionLp (mu := volume) 2 β p =
            ∇ (β : GKEK.Pos dp → ℝ) p := by
        simpa [μp, Op] using TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 β
      filter_upwards [hcomp, hgrad, (hcoordMem β).coeFn_toLp] with p hcomp hgrad hcoord
      rw [hcomp, hgrad, hcoord]
      simp [eLp, innerSL_apply_apply]
    have hder (β : 𝓓(Op, ℝ)) (p : GKEK.Pos dp) :
        inner ℝ e (∇ (β : GKEK.Pos dp → ℝ) p) =
          lineDeriv ℝ (β : GKEK.Pos dp → ℝ) p e := by
      rw [inner_gradient_right]
      simpa using (β.contDiff.differentiable (by simp) p).lineDeriv_eq_fderiv.symm
    have hgradient (β : 𝓓(Op, ℝ)) :
        inner ℝ uLp (eLpLp (TauCeti.W1p.gradientL
          (TauCeti.W1p.ofTestFunctionₗ volume Op 2 β))) =
          ∫ p, lineDeriv ℝ (β : GKEK.Pos dp → ℝ) p e * uq p ∂μp := by
      rw [TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradient_ofTestFunctionₗ,
        hcoordEq β, L2.inner_toLp]
      apply integral_congr_ae
      filter_upwards [huq.coeFn_toLp] with p hp
      rw [hp, hder β p]
      simp [mul_comm]
    have hTeval (β : 𝓓(Op, ℝ)) :
        T (TauCeti.W1p.ofTestFunctionₗ volume Op 2 β) =
          (∫ p, (β : GKEK.Pos dp → ℝ) p * gj p ∂μp) +
            (∫ p, lineDeriv ℝ (β : GKEK.Pos dp → ℝ) p e * uq p ∂μp) := by
      simp only [T, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      rw [hvalue β, hgradient β]
    have hTseq : ∀ n : ℕ, T (seq n).val = 0 := by
      intro n
      have hpairn := hqPair j n
      have hpairn' :
          ∫ p, lineDeriv ℝ (βseq n : GKEK.Pos dp → ℝ) p e * uq p ∂μp =
            -∫ p, (βseq n : GKEK.Pos dp → ℝ) p * inner ℝ (Gq p) e ∂μp := by
        simpa [uq, Gq, e] using hpairn
      calc
        T (seq n).val = T (TauCeti.W1p.ofTestFunctionₗ volume Op 2 (βseq n)) :=
          congrArg T (hβseq n).symm
        _ = _ := by
          rw [hTeval]
          dsimp [gj]
          rw [hpairn']
          simp [e, real_inner_comm]
    let Tsub : S → ℝ := fun x => T x.val
    have hTsubContinuous : Continuous Tsub := T.continuous.comp continuous_subtype_val
    have hkernelClosed : IsClosed {x : S | Tsub x = 0} :=
      isClosed_eq hTsubContinuous continuous_const
    have hseqClosure : closure (Set.range seq) = (Set.univ : Set S) :=
      denseRange_iff_closure_range.mp hseq
    have hrangeZero : Set.range seq ⊆ {x : S | Tsub x = 0} := by
      rintro x ⟨n, rfl⟩
      exact hTseq n
    have hclosureZero : closure (Set.range seq) ⊆ {x : S | Tsub x = 0} :=
      closure_minimal hrangeZero hkernelClosed
    have hTOnS : ∀ x : S, T x.val = 0 := by
      intro x
      have hx : x ∈ closure (Set.range seq) := by rw [hseqClosure]; simp
      exact hclosureZero hx
    have hTβ : T (TauCeti.W1p.ofTestFunctionₗ volume Op 2 β) = 0 := by
      have hx : (TauCeti.W1p.ofTestFunctionₗ volume Op 2 β) ∈ S := ⟨β, rfl⟩
      exact hTOnS ⟨_, hx⟩
    have hpairβ :
        ∫ p, lineDeriv ℝ (β : GKEK.Pos dp → ℝ) p e * uq p ∂μp =
          -∫ p, (β : GKEK.Pos dp → ℝ) p * inner ℝ (Gq p) e ∂μp := by
      have h := hTeval β
      rw [hTβ] at h
      dsimp [gj] at h
      have hcomm :
          (∫ p, (β : GKEK.Pos dp → ℝ) p * inner ℝ e (Gq p) ∂μp) =
            ∫ p, (β : GKEK.Pos dp → ℝ) p * inner ℝ (Gq p) e ∂μp := by
        apply integral_congr_ae
        filter_upwards with p
        rw [real_inner_comm]
      rw [hcomm] at h
      linarith [h]
    simpa [e] using hpairβ
  have hweakSlice :=
    hasWeakFDerivOn_of_slice_pairings Qp hQp_open hQp_bounded uq Gq huq hGq hPairAll
  exact ⟨huq, hGq, hweakSlice⟩


/-- The equal-dimension graph export is the specialization of `bc_z_sobolev_slices_prod` (the
sobolev slices step in the proof of the momentum fluctuation bound with its side-length factor). -/
theorem bc_z_sobolev_slices {d : ℕ} (_hd : 0 < d)
    (Qq Qp : Set (GKEK.Pos d)) (hQq_open : IsOpen Qq) (hQp_open : IsOpen Qp)
    (hQq_bounded : Bornology.IsBounded Qq) (hQp_bounded : Bornology.IsBounded Qp)
    (u : GKEK.Pos d × GKEK.Pos d → ℝ)
    (G : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d)
    (hu : MemLp u (2 : ℝ≥0∞) (volume.restrict (Qq ×ˢ Qp)))
    (hG : MemLp G (2 : ℝ≥0∞) (volume.restrict (Qq ×ˢ Qp)))
    (hweak : ∀ j : Fin d,
      TauCeti.HasWeakLineDerivOn volume ⟨Qq ×ˢ Qp, hQq_open.prod hQp_open⟩ u
        (fun z => inner ℝ (G z) (EuclideanSpace.single j 1))
        ((0 : GKEK.Pos d), EuclideanSpace.single j 1)) :
    ∀ᵐ q ∂(volume.restrict Qq),
      MemLp (fun p => u (q, p)) (2 : ℝ≥0∞) (volume.restrict Qp) ∧
      MemLp (fun p => G (q, p)) (2 : ℝ≥0∞) (volume.restrict Qp) ∧
      TauCeti.HasWeakFDerivOn volume ⟨Qp, hQp_open⟩ (fun p => u (q, p))
        (fun p => innerSL ℝ (G (q, p))) := by
  exact bc_z_sobolev_slices_prod Qq Qp hQq_open hQp_open hQq_bounded hQp_bounded
    u G hu hG hweak

end GKEK.Internal.Wells
