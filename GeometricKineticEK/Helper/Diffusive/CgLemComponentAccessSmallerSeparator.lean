/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessRegularHalfLevel
public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessSmallBridgeClearance
public import GeometricKineticEK.Helper.Assembly.EqEkNeckBounds
public import GeometricKineticEK.Helper.Assembly.EqEkNeckLongitudinalCutoff
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Separation.Regular
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Topology.Order.IntermediateValue

/-!
# Separator on the reduced component-access bridge
-/

@[expose] public section

open Set Filter Topology Bornology
open SignType
open scoped ContDiff Manifold Gradient

namespace GKEK.Internal.Diffusive

private instance smallerSeparatorContinuousSMulPhase (d : ℕ) :
    ContinuousSMul ℝ (GKEK.Phase d) := IsBoundedSMul.continuousSMul

private theorem smallerSeparator_gradientZeroOfLocallyConstant
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) {x : E} {c : ℝ} (hf : ∀ᶠ y in 𝓝 x, f y = c) :
    gradient f x = 0 := by
  have hfd0 : HasFDerivAt (fun _ : E => c) (0 : E →L[ℝ] ℝ) x :=
    hasFDerivAt_const c x
  have hfd : HasFDerivAt f 0 x := hfd0.congr_of_eventuallyEq hf
  apply (InnerProductSpace.toDual ℝ E).injective
  calc
    InnerProductSpace.toDual ℝ E (gradient f x) = fderiv ℝ f x := by simp
    _ = 0 := hfd.fderiv
    _ = InnerProductSpace.toDual ℝ E 0 := by simp

private theorem smallerSeparator_sign_of_unique_half
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hzero : f 0 = 1 / 2)
    (hderiv : deriv f 0 < 0) (hunique : ∀ s, f s = 1 / 2 ↔ s = 0) :
    (∀ s < 0, 1 / 2 < f s) ∧ (∀ s > 0, f s < 1 / 2) := by
  have hF : ContDiff ℝ ∞ (fun s => f s - 1 / 2) := hf.sub contDiff_const
  have hFzero : (fun s => f s - 1 / 2) 0 = 0 := by simp [hzero]
  have hFderiv : deriv (fun s => f s - 1 / 2) 0 < 0 := by simpa using hderiv
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_neg hFderiv hFzero
  have hleft : ∀ᶠ t in 𝓝[<] (0 : ℝ), sign (f t - 1 / 2) = 1 := by
    filter_upwards [hsign.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hlt
    have htlt : t < 0 := by simpa using hlt
    have hpos : 0 < 0 - t := by linarith
    rw [ht, sign_pos hpos]
  have hright : ∀ᶠ t in 𝓝[>] (0 : ℝ), sign (f t - 1 / 2) = -1 := by
    filter_upwards [hsign.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hgt
    have htgt : 0 < t := by simpa using hgt
    have hneg : 0 - t < 0 := by linarith
    rw [ht, sign_neg hneg]
  constructor
  · intro s hs
    by_contra hnot
    have hsle : f s ≤ 1 / 2 := le_of_not_gt hnot
    have hevent : ∀ᶠ t in 𝓝[<] (0 : ℝ), t ∈ Set.Ioo s 0 := by
      exact (nhdsLT_basis (0 : ℝ)).eventually_iff.mpr ⟨s, hs, fun t ht => ht⟩
    obtain ⟨t, htSign, htIoo⟩ := (hleft.and hevent).exists
    have hFt : 1 / 2 < f t := by
      have hpos : 0 < f t - 1 / 2 := (sign_eq_one_iff.mp htSign)
      linarith
    have hzeroRange : 0 ∈ Set.Icc (f s - 1 / 2) (f t - 1 / 2) :=
      ⟨by linarith, by linarith⟩
    have hzeroImage : 0 ∈ (fun u => f u - 1 / 2) '' Set.Icc s t :=
      intermediate_value_Icc (le_of_lt htIoo.1) hF.continuous.continuousOn hzeroRange
    rcases hzeroImage with ⟨u, hu, huval⟩
    have hu0 : u ≠ 0 := ne_of_lt (lt_of_le_of_lt hu.2 htIoo.2)
    have huhalf : f u = 1 / 2 := by linarith
    exact hu0 ((hunique u).mp huhalf)
  · intro s hs
    by_contra hnot
    have hsge : 1 / 2 ≤ f s := le_of_not_gt hnot
    have hevent : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo 0 s := by
      exact (nhdsGT_basis (0 : ℝ)).eventually_iff.mpr ⟨s, hs, fun t ht => ht⟩
    obtain ⟨t, htSign, htIoo⟩ := (hright.and hevent).exists
    have hFt : f t < 1 / 2 := by
      have hneg : f t - 1 / 2 < 0 := (sign_eq_neg_one_iff.mp htSign)
      linarith
    have hzeroRange : 0 ∈ Set.Icc (f t - 1 / 2) (f s - 1 / 2) :=
      ⟨by linarith, by linarith⟩
    have hzeroImage : 0 ∈ (fun u => f u - 1 / 2) '' Set.Icc t s :=
      intermediate_value_Icc (le_of_lt htIoo.2) hF.continuous.continuousOn hzeroRange
    rcases hzeroImage with ⟨u, hu, huval⟩
    have hu0 : u ≠ 0 := ne_of_gt (lt_of_lt_of_le htIoo.1 hu.1)
    have huhalf : f u = 1 / 2 := by linarith
    exact hu0 ((hunique u).mp huhalf)

private noncomputable def smallerSeparatorChartHomeo {d : ℕ}
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (z : GKEK.Phase d) :
    GKEK.Chart (2 * d - 1) ≃ₜ GKEK.Phase d where
  toFun c := z + P c
  invFun x := P.symm (x - z)
  left_inv c := by simp
  right_inv x := by simp
  continuous_toFun := continuous_const.add P.continuous
  continuous_invFun := P.symm.continuous.comp (continuous_id.sub continuous_const)

private theorem smallerSeparator_closedInterval_sublevel
    {f : ℝ → ℝ} {a b c : ℝ} (hf : Continuous f)
    (hset : {s | f s < c} = Set.Ioo a b) (hab : a < b) :
    Set.Icc a b ⊆ {s | f s ≤ c} := by
  have hclosed : IsClosed {s | f s ≤ c} := isClosed_le hf continuous_const
  have hsub : Set.Ioo a b ⊆ {s | f s ≤ c} := by
    intro s hs
    have hfs : s ∈ {s | f s < c} := by rw [hset]; exact hs
    change f s < c at hfs
    exact le_of_lt hfs
  have hclosure : closure (Set.Ioo a b) ⊆ {s | f s ≤ c} := closure_minimal hsub hclosed
  rw [closure_Ioo (ne_of_lt hab)] at hclosure
  exact hclosure

private theorem smallerSeparator_gradient_comp_withLpProductCoordinates {N : ℕ}
    (F : ℝ × EuclideanSpace ℝ (Fin N) → ℝ) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin N))
    (hF : DifferentiableAt ℝ F (s, y)) :
    gradient (fun c : GKEK.Chart N => F (WithLp.ofLp c)) (WithLp.toLp 2 (s, y)) =
      WithLp.toLp 2
        (deriv (fun t => F (t, y)) s, gradient (fun w => F (s, w)) y) := by
  let C := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin N))
  have hlineS : fderiv ℝ (fun t : ℝ => F (t, y)) s =
      (fderiv ℝ F (s, y)).comp
        (ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin N))) := by
    have h := HasFDerivAt.comp (f := fun t : ℝ => (t, y)) (x := s)
      hF.hasFDerivAt (hasFDerivAt_prodMk_left s y)
    exact h.fderiv
  have hlineY : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin N) => F (s, w)) y =
      (fderiv ℝ F (s, y)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin N))) := by
    have h := HasFDerivAt.comp (f := fun w : EuclideanSpace ℝ (Fin N) => (s, w)) (x := y)
      hF.hasFDerivAt (hasFDerivAt_prodMk_right s y)
    exact h.fderiv
  have haxisS : fderiv ℝ F (s, y) (1, (0 : EuclideanSpace ℝ (Fin N))) =
      deriv (fun t => F (t, y)) s := by
    calc
      fderiv ℝ F (s, y) (1, (0 : EuclideanSpace ℝ (Fin N))) =
          ((fderiv ℝ F (s, y)).comp
            (ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin N)))) 1 := by simp
      _ = fderiv ℝ (fun t : ℝ => F (t, y)) s 1 := by rw [← hlineS]
      _ = deriv (fun t => F (t, y)) s := rfl
  have haxisY (b : EuclideanSpace ℝ (Fin N)) :
      fderiv ℝ F (s, y) (0, b) = inner ℝ (gradient (fun w => F (s, w)) y) b := by
    calc
      fderiv ℝ F (s, y) (0, b) =
          ((fderiv ℝ F (s, y)).comp
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin N))) b) := by simp
      _ = fderiv ℝ (fun w : EuclideanSpace ℝ (Fin N) => F (s, w)) y b := by
        rw [← hlineY]
      _ = inner ℝ (gradient (fun w => F (s, w)) y) b := by rw [inner_gradient_left]
  have hderiv (a : ℝ) (b : EuclideanSpace ℝ (Fin N)) :
      fderiv ℝ F (s, y) (a, b) =
        deriv (fun t => F (t, y)) s * a +
          inner ℝ (gradient (fun w => F (s, w)) y) b := by
    have hsplit : (a, b) = a • (1, (0 : EuclideanSpace ℝ (Fin N))) + (0, b) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, haxisS, haxisY]
    ring
  let c := WithLp.toLp 2 (s, y)
  have hC : HasFDerivAt (WithLp.ofLp : GKEK.Chart N → ℝ × EuclideanSpace ℝ (Fin N))
      C.toContinuousLinearMap c := C.toContinuousLinearMap.hasFDerivAt
  have hcomp := hF.hasFDerivAt.comp c hC
  apply (InnerProductSpace.toDual ℝ (GKEK.Chart N)).injective
  apply ContinuousLinearMap.ext
  intro v
  rw [toDual_gradient, InnerProductSpace.toDual_apply_apply]
  change fderiv ℝ (fun c : GKEK.Chart N => F (WithLp.ofLp c)) c v =
    inner ℝ (WithLp.toLp 2
      (deriv (fun t => F (t, y)) s, gradient (fun w => F (s, w)) y)) v
  rw [show (fun c : GKEK.Chart N => F (WithLp.ofLp c)) = F ∘ WithLp.ofLp by rfl]
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ F (s, y) ((WithLp.ofLp v).1, (WithLp.ofLp v).2) = _
  rw [hderiv]
  simp [WithLp.prod_inner_apply]
  ring

private theorem smallerSeparator_deriv_eq_zero_of_eventuallyEq_const
    {f : ℝ → ℝ} {s c : ℝ} (h : ∀ᶠ t in 𝓝 s, f t = c) : deriv f s = 0 := by
  have hfd : HasDerivAt f 0 s := (hasDerivAt_const s c).congr_of_eventuallyEq h
  exact hfd.deriv

set_option maxHeartbeats 400000 in
/-- The smaller separator step in the proof of Lemma (cg:lem:component-access): construct a compact
transverse cutoff and glue the reduced longitudinal cutoff to the old separator while retaining the
energy gap and regular half level. -/
private theorem smallerSeparatorAtSeparateLevels {d : ℕ} (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ)
    (γ : ℝ)
    (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (_hStanding : GKEK.Standing U qa qb)
    (lamA lamB : ℝ)
    (A B : Set (GKEK.Phase d))
    (_hA : GKEK.IsTerminal U lamA qa A)
    (_hB : GKEK.IsTerminal U lamB qb B)
    (r₀ : ℝ)
    (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (omegaMod : ℝ → ℝ)
    (_hγ : 0 < γ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource
      hd U γ qa qb z n E P Hstar a rstar r₀ IY g G omegaMod)
    (rtilde : ℝ)
    (Iold : Set ℝ)
    (Yold : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (Nold : Set (GKEK.Phase d))
    (scMinus scPlus : ℝ)
    (phi₀ phiTilde : ℝ → ℝ)
    (scMinusT scPlusT : ℝ)
    (ζ₀ : GKEK.Phase d → ℝ)
    (Ntilde : Set (GKEK.Phase d))
    (hScale : 0 < rtilde ∧
      100 * rtilde < rstar)
    (hTerminalPlacement : Disjoint (A ∪ B)
    (closure Nold) ∧
      ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hstar - rstar)
    (hOld : Iold = {s | (g) s < 4 * rstar} ∧
      Yold = {y | (G) y < rstar} ∧
      Nold = (fun c => z + P c) '' ((WithLp.toLp 2) '' (Iold ×ˢ Yold)) ∧
      Ntilde = (fun c => z + P c) '' ((WithLp.toLp 2) ''
        ({s | (g) s < 4 * rtilde} ×ˢ {y | (G) y < rtilde})) ∧
      {s | (g) s < rstar / 8} = Set.Ioo scMinus scPlus)
    (hProfiles : ConvexOn ℝ Set.univ (g) ∧
      ConvexOn ℝ Set.univ (G) ∧
      (∀ s, 0 ≤ (g) s) ∧
      (∀ y, 0 ≤ (G) y) ∧
      (g) 0 = 0 ∧
      (G) 0 = 0)
    (hSplit : ∀ s y, (g) s < 4 * rstar →
      (G) y < rstar →
      |GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hstar - (g) s + (G) y)| ≤ (omegaMod)
    ((g) s) + (omegaMod)
    ((G) y))
    (hPhi : ContDiff ℝ ∞ phi₀ ∧
      ContDiff ℝ ∞ phiTilde ∧
      (∀ s, phi₀ s ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ s, phiTilde s ∈ Set.Icc (0 : ℝ) 1) ∧
      {s | (g) s < rtilde / 8} = Set.Ioo scMinusT scPlusT ∧
      (∀ s : ℝ, s ∈ Set.Iic scMinusT →
      phiTilde s = 1) ∧
      (∀ s : ℝ, s ∈ Set.Ici scPlusT →
      phiTilde s = 0) ∧
      phiTilde 0 = 1 / 2 ∧
      deriv phiTilde 0 < 0 ∧
      (∀ s, phiTilde s = 1 / 2 ↔ s = 0) ∧
      StrictAntiOn phiTilde (Set.Ioo scMinusT scPlusT) ∧
      (∀ s ≤ scMinus, phi₀ s = 1) ∧
      (∀ s ≥ scPlus, phi₀ s = 0) ∧
      (∀ s, phi₀ s = 1 / 2 ↔ s = 0) ∧
      deriv phi₀ 0 < 0)
    (hζ₀ : HasCompactSupport ζ₀ ∧
      ContDiff ℝ 2 ζ₀ ∧
      (∀ x, ζ₀ x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ A, ζ₀ x = 1) ∧
      (∀ x ∈ B, ζ₀ x = 0) ∧
      (∃ OA OB : Set (GKEK.Phase d), IsOpen OA ∧
      IsOpen OB ∧
      A ⊆ OA ∧
      B ⊆ OB ∧
      Disjoint OA OB ∧
      (∀ x ∈ OA, ζ₀ x = 1) ∧
      (∀ x ∈ OB, ζ₀ x = 0)) ∧
      (∀ s ∈ Iold, ∀ y ∈ Yold, ζ₀ (z + P (WithLp.toLp 2 (s, y))) = phi₀ s) ∧
      tsupport (gradient ζ₀) \ Nold ⊆ {x | Hstar + rstar / 16 ≤ GKEK.ham U x} ∧
      (∀ x, ζ₀ x = 1 / 2 → fderiv ℝ ζ₀ x ≠ 0)) :
      ∃ chi : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ, ContDiff ℝ ∞ chi ∧
      HasCompactSupport chi ∧
      tsupport chi ⊆ Yold ∧
      (∀ y, chi y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ y, (G) y ≤ rstar / 2 →
      chi y = 1) ∧
      (∀ y, 3 * rstar / 4 ≤ (G) y →
      chi y = 0) ∧
      ∃ ζ : GKEK.Phase d →
      ℝ, HasCompactSupport ζ ∧
      ContDiff ℝ 2 ζ ∧
      (∀ x, ζ x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ A, ζ x = 1) ∧
      (∀ x ∈ B, ζ x = 0) ∧
      (∃ OA OB : Set (GKEK.Phase d), IsOpen OA ∧
      IsOpen OB ∧
      A ⊆ OA ∧
      B ⊆ OB ∧
      Disjoint OA OB ∧
      (∀ x ∈ OA, ζ x = 1) ∧
      (∀ x ∈ OB, ζ x = 0)) ∧
      (∀ s ∈ Iold, ∀ y ∈ Yold,
        ζ (z + P (WithLp.toLp 2 (s, y))) =
          chi y * phiTilde s + (1 - chi y) * phi₀ s) ∧
      (∀ x, x ∉ Nold →
      ζ x = ζ₀ x) ∧
      (∀ s, (g) s < 4 * rtilde →
      ∀ y, (G) y < rtilde →
      ζ (z + P (WithLp.toLp 2 (s, y))) = phiTilde s) ∧
      tsupport (gradient ζ) \ Ntilde ⊆ {x | Hstar + rtilde / 4 ≤ GKEK.ham U x} ∧
      (∀ x, ζ x = 1 / 2 → fderiv ℝ ζ x ≠ 0) ∧
      (∀ x, ζ x = 1 / 2 → Hstar ≤ GKEK.ham U x) := by
  classical
  rcases hProfiles with ⟨hgconv, hGconv, hgnonneg, hGnonneg, hgzero, hGzero⟩
  rcases hPhi with ⟨hphi0smooth, hphiTsmooth, hphi0range, hphiTrange, hIcT,
    hphiTleft, hphiTright, hphiTzero, hphiTderiv, hphiTunique, _,
    hphi0left, hphi0right, hphi0unique, hphi0deriv⟩
  rcases hζ₀ with ⟨hζ0compact, hζ0smooth, hζ0range, hζ0A, hζ0B, hζ0neighborhoods,
    hζ0bridge, hζ0gradientGap, hζ0regular⟩
  rcases hζ0neighborhoods with ⟨OA, OB, hOAopen, hOBopen, hAOA, hBOB, hOAOB,
    hζ0OA, hζ0OB⟩
  rcases hOld with ⟨hIoldEq, hYoldEq, hNoldEq, hNtildeEq, hIcentral⟩
  rcases hScale with ⟨hrtpos, hrtScale⟩
  rcases hGeometry.profiles1 with ⟨hr₀geom, _, _, _⟩
  rcases hGeometry.profiles3 with ⟨hGboundedFull, _, _, _⟩
  rcases hGeometry.profiles4 with ⟨_, _, _, hrstar⟩
  rcases hGeometry.profiles5 with ⟨h4r, hωsmall, _, _⟩
  have hr0 : 0 < r₀ := hr₀geom
  have hrstar₀ : rstar < r₀ := by nlinarith [hrstar, h4r]
  have hgcontinuous : Continuous g := by
    have hcont := hgconv.continuousOn isOpen_univ
    simpa only [continuousOn_univ] using hcont
  have hGcontinuous : Continuous G := by
    have hcont := hGconv.continuousOn isOpen_univ
    simpa only [continuousOn_univ] using hcont
  have hscOld : scMinus < 0 ∧ 0 < scPlus := by
    have h0 : g 0 < rstar / 8 := by rw [hgzero]; linarith
    have h0I : 0 ∈ Set.Ioo scMinus scPlus := by rw [← hIcentral]; exact h0
    exact h0I
  have hscNew : scMinusT < 0 ∧ 0 < scPlusT := by
    constructor
    · by_contra hnot
      have hle : 0 ≤ scMinusT := not_lt.mp hnot
      have := hphiTleft 0 hle
      rw [hphiTzero] at this
      norm_num at this
    · by_contra hnot
      have hle : scPlusT ≤ 0 := not_lt.mp hnot
      have := hphiTright 0 hle
      rw [hphiTzero] at this
      norm_num at this
  have hsmallProfileSubset : {s | g s < rtilde / 8} ⊆ {s | g s < rstar / 8} := by
    intro s hs
    change g s < rtilde / 8 at hs
    change g s < rstar / 8
    nlinarith
  have hintervalSubset : Set.Ioo scMinusT scPlusT ⊆ Set.Ioo scMinus scPlus := by
    intro s hs
    have hsT : s ∈ {s | g s < rtilde / 8} := by rw [hIcT]; exact hs
    have hsOld : s ∈ {s | g s < rstar / 8} := hsmallProfileSubset hsT
    rw [hIcentral] at hsOld
    exact hsOld
  have hscOrderLeft : scMinus ≤ scMinusT := by
    by_contra hnot
    have hlt : scMinusT < scMinus := lt_of_not_ge hnot
    let s : ℝ := (scMinusT + scMinus) / 2
    have hsleft : scMinusT < s := by dsimp [s]; linarith
    have hsold : s < scMinus := by dsimp [s]; linarith
    have hsright : s < scPlusT := by
      have := hscNew.2
      dsimp [s]
      linarith [hscOld.1]
    have hmem : s ∈ Set.Ioo scMinusT scPlusT := ⟨hsleft, hsright⟩
    have hmemold := hintervalSubset hmem
    linarith [hmemold.1, hsold]
  have hscOrderRight : scPlusT ≤ scPlus := by
    by_contra hnot
    have hlt : scPlus < scPlusT := lt_of_not_ge hnot
    let s : ℝ := (scPlus + scPlusT) / 2
    have hsleft : scMinusT < s := by
      have := hscNew.1
      dsimp [s]
      linarith [hscOld.2]
    have hsright : s < scPlusT := by dsimp [s]; linarith
    have hsold : scPlus < s := by dsimp [s]; linarith
    have hmem : s ∈ Set.Ioo scMinusT scPlusT := ⟨hsleft, hsright⟩
    have hmemold := hintervalSubset hmem
    linarith [hmemold.2, hsold]
  have hIccOld : Set.Icc scMinus scPlus ⊆ {s | g s ≤ rstar / 8} :=
    smallerSeparator_closedInterval_sublevel hgcontinuous hIcentral
      (lt_trans hscOld.1 hscOld.2)
  have hIccNew : Set.Icc scMinusT scPlusT ⊆ {s | g s ≤ rtilde / 8} :=
    smallerSeparator_closedInterval_sublevel hgcontinuous hIcT
      (lt_trans hscNew.1 hscNew.2)
  let K : Set (EuclideanSpace ℝ (Fin (2 * d - 1))) := {y | G y ≤ rstar / 2}
  have hKclosed : IsClosed K := by
    change IsClosed {y | G y ≤ rstar / 2}
    exact isClosed_le hGcontinuous continuous_const
  have hKbounded : IsBounded K := by
    apply hGboundedFull.subset
    intro y hy
    change G y < r₀
    change G y ≤ rstar / 2 at hy
    linarith
  have hKcompact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hKclosed hKbounded
  let V : Set (EuclideanSpace ℝ (Fin (2 * d - 1))) := {y | G y < 3 * rstar / 4}
  have hVopen : IsOpen V := isOpen_lt hGcontinuous continuous_const
  have hKV : K ⊆ V := by
    intro y hy
    change G y < 3 * rstar / 4
    change G y ≤ rstar / 2 at hy
    linarith
  obtain ⟨L, hLcompact, hLclosed, hKinteriorL, hLV⟩ :=
    exists_compact_closed_between hKcompact hVopen hKV
  obtain ⟨chiC, hchiOne, hchiZero, hchiRange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * d - 1))))
      (M := EuclideanSpace ℝ (Fin (2 * d - 1))) (n := (⊤ : ℕ∞)) hKclosed hKinteriorL
  let chi : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := chiC
  have hChiSmooth : ContDiff ℝ ∞ chi := by
    change ContDiff ℝ ∞ (chiC : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    exact ContMDiff.contDiff chiC.contMDiff
  have hChiNearOne : {y | chi y = 1} ∈ nhdsSet K := by
    change {y | chiC y = 1} ∈ nhdsSet K
    exact hchiOne
  obtain ⟨Ochi, hOchiOpen, hKOchi, hOchiOne⟩ :=
    mem_nhdsSet_iff_exists.mp hChiNearOne
  have hChiOne : ∀ y, G y ≤ rstar / 2 → chi y = 1 := by
    intro y hy
    exact hOchiOne (hKOchi hy)
  have hChiZero : ∀ y, 3 * rstar / 4 ≤ G y → chi y = 0 := by
    intro y hy
    apply hchiZero y
    intro hyL
    have hlt := hLV hyL
    change G y < 3 * rstar / 4 at hlt
    linarith
  have hChiRange : ∀ y, chi y ∈ Set.Icc (0 : ℝ) 1 := hchiRange
  have hChiZeroOutside : ∀ y, y ∉ L → chi y = 0 := hchiZero
  have hChiCompact : HasCompactSupport chi := by
    apply HasCompactSupport.intro' hLcompact hLclosed
    exact hChiZeroOutside
  have hChiSupport : Function.support chi ⊆ L :=
    Function.support_subset_iff'.2 hChiZeroOutside
  have hChiTsupport : tsupport chi ⊆ L := by
    rw [tsupport]
    exact closure_minimal hChiSupport hLclosed
  have hLsubsetY : L ⊆ Yold := by
    intro y hy
    rw [hYoldEq]
    have hyV := hLV hy
    change G y < 3 * rstar / 4 at hyV
    change G y < rstar
    linarith
  have hChiTsupportY : tsupport chi ⊆ Yold := hChiTsupport.trans hLsubsetY
  let Φ : GKEK.Chart (2 * d - 1) → GKEK.Phase d := fun c => z + P c
  let Φhomeo := smallerSeparatorChartHomeo P z
  let Hprod := WithLp.homeomorphProd 2 ℝ (EuclideanSpace ℝ (Fin (2 * d - 1)))
  let Hlin : GKEK.Chart (2 * d - 1) ≃L[ℝ]
      ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) :=
    WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin (2 * d - 1)))
  let coord : GKEK.Phase d → ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) :=
    fun x => Hlin (P.symm (x - z))
  let sOf : GKEK.Phase d → ℝ := fun x => (coord x).1
  let yOf : GKEK.Phase d → EuclideanSpace ℝ (Fin (2 * d - 1)) := fun x => (coord x).2
  have hcoordSmooth : ContDiff ℝ ∞ coord := by
    exact Hlin.contDiff.comp (P.symm.contDiff.comp (contDiff_id.sub contDiff_const))
  have hsOfSmooth : ContDiff ℝ ∞ sOf := contDiff_fst.comp hcoordSmooth
  have hyOfSmooth : ContDiff ℝ ∞ yOf := contDiff_snd.comp hcoordSmooth
  have hcoordChart (s : ℝ) (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
      coord (z + P (WithLp.toLp 2 (s, y))) = (s, y) := by
    simp [coord, Hlin]
  have hcoordReconstruct (x : GKEK.Phase d) :
      z + P (WithLp.toLp 2 (sOf x, yOf x)) = x := by
    have hcoord : WithLp.toLp 2 (coord x) = P.symm (x - z) := by
      simp [coord, Hlin]
    calc
      z + P (WithLp.toLp 2 (sOf x, yOf x)) = z + P (WithLp.toLp 2 (coord x)) := by
        congr 2
      _ = z + P (P.symm (x - z)) := by rw [hcoord]
      _ = x := by simp
  have hIoldOpen : IsOpen Iold := by
    rw [hIoldEq]
    exact isOpen_lt hgcontinuous continuous_const
  have hYoldOpen : IsOpen Yold := by
    rw [hYoldEq]
    exact isOpen_lt hGcontinuous continuous_const
  have hNoldOpen : IsOpen Nold := by
    rw [hNoldEq]
    have hparamOpen : IsOpen (Iold ×ˢ Yold) := hIoldOpen.prod hYoldOpen
    have hchartOpen : IsOpen ((WithLp.toLp 2) '' (Iold ×ˢ Yold)) := by
      change IsOpen (Hprod.symm '' (Iold ×ˢ Yold))
      exact Hprod.symm.isOpenMap _ hparamOpen
    exact Φhomeo.isOpenMap _ hchartOpen
  let Kphase : Set (GKEK.Phase d) :=
    Φ '' ((WithLp.toLp 2) '' (Set.Icc scMinus scPlus ×ˢ L))
  have hKphaseCompact : IsCompact Kphase := by
    have himage : IsCompact
        ((fun p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
          z + P (WithLp.toLp 2 p)) '' (Set.Icc scMinus scPlus ×ˢ L)) :=
      (isCompact_Icc.prod hLcompact).image
        (continuous_const.add (P.continuous.comp Hprod.symm.continuous))
    simpa only [Kphase, Φ, Set.image_image] using himage
  have hKphaseSubsetNold : Kphase ⊆ Nold := by
    intro x hx
    rcases hx with ⟨c, hc, rfl⟩
    rcases hc with ⟨p, hp, rfl⟩
    rcases p with ⟨s, y⟩
    rcases hp with ⟨hs, hy⟩
    have hgs : g s ≤ rstar / 8 := by
      have := hIccOld hs
      simpa using this
    have hsIold : s ∈ Iold := by
      rw [hIoldEq]
      change g s < 4 * rstar
      nlinarith [hrstar]
    have hyYold : y ∈ Yold := hLsubsetY hy
    rw [hNoldEq]
    exact ⟨WithLp.toLp 2 (s, y), ⟨(s, y), ⟨hsIold, hyYold⟩, rfl⟩, rfl⟩
  have hKphaseClosed : IsClosed Kphase := hKphaseCompact.isClosed
  let correction : GKEK.Phase d → ℝ := fun x =>
    chi (yOf x) * (phiTilde (sOf x) - phi₀ (sOf x))
  have hCorrectionSmooth : ContDiff ℝ ∞ correction := by
    exact (hChiSmooth.comp hyOfSmooth).mul
      ((hphiTsmooth.comp hsOfSmooth).sub (hphi0smooth.comp hsOfSmooth))
  have hCorrectionSupport : Function.support correction ⊆ Kphase := by
    intro x hx
    have hval : correction x ≠ 0 := Function.mem_support.mp hx
    have hchi : chi (yOf x) ≠ 0 := by
      intro hzero
      apply hval
      simp [correction, hzero]
    have hdiff : phiTilde (sOf x) - phi₀ (sOf x) ≠ 0 := by
      intro hzero
      apply hval
      simp [correction, hzero]
    have hyL : yOf x ∈ L := hChiTsupport (subset_tsupport chi (Function.mem_support.mpr hchi))
    have hsIcc : sOf x ∈ Set.Icc scMinus scPlus := by
      by_contra hnot
      have hleftOrRight : sOf x < scMinus ∨ scPlus < sOf x := by
        simpa only [Set.mem_Icc, not_and_or, not_le] using hnot
      rcases hleftOrRight with hleft | hright
      · have hnew : sOf x ≤ scMinusT := le_trans (le_of_lt hleft) hscOrderLeft
        have hφ0 := hphi0left (sOf x) (le_of_lt hleft)
        have hφT := hphiTleft (sOf x) hnew
        exact hdiff (sub_eq_zero.mpr (hφT.trans hφ0.symm))
      · have hnew : scPlusT ≤ sOf x := le_trans hscOrderRight (le_of_lt hright)
        have hφ0 := hphi0right (sOf x) (le_of_lt hright)
        have hφT := hphiTright (sOf x) hnew
        exact hdiff (sub_eq_zero.mpr (hφT.trans hφ0.symm))
    have hxrepr := hcoordReconstruct x
    change x ∈ Φ '' ((WithLp.toLp 2) '' (Set.Icc scMinus scPlus ×ˢ L))
    exact ⟨WithLp.toLp 2 (sOf x, yOf x),
      ⟨(sOf x, yOf x), ⟨hsIcc, hyL⟩, rfl⟩, hxrepr⟩
  have hCorrectionZeroOutside : ∀ x, x ∉ Nold → correction x = 0 := by
    intro x hxN
    by_contra hne
    have hxSupport : x ∈ Function.support correction := Function.mem_support.mpr hne
    exact hxN (hKphaseSubsetNold (hCorrectionSupport hxSupport))
  let ζ : GKEK.Phase d → ℝ := fun x => ζ₀ x + correction x
  have hζsmooth : ContDiff ℝ 2 ζ := by
    have hcorr2 : ContDiff ℝ 2 correction := hCorrectionSmooth.of_le (by norm_num)
    exact hζ0smooth.add hcorr2
  have hζcompact : HasCompactSupport ζ := by
    apply HasCompactSupport.of_support_subset_isCompact
      (hζ0compact.isCompact.union hKphaseCompact)
    intro x hx
    change ζ₀ x + correction x ≠ 0 at hx
    by_contra hnot
    have hxNotζ0 : x ∉ tsupport ζ₀ := by
      intro hxTs
      exact hnot (Or.inl hxTs)
    have hxNotCorr : x ∉ Kphase := by
      intro hxK
      exact hnot (Or.inr hxK)
    have hζ0zero : ζ₀ x = 0 := by
      by_contra hζ0
      have hx0 : x ∈ Function.support ζ₀ := Function.mem_support.mpr hζ0
      exact hxNotζ0 (subset_tsupport ζ₀ hx0)
    have hCorrZero : correction x = 0 := by
      by_contra hne
      exact hxNotCorr (hCorrectionSupport (Function.mem_support.mpr hne))
    exact hx (by simp [hζ0zero, hCorrZero])
  have hNoldCoord (x : GKEK.Phase d) :
      x ∈ Nold ↔ sOf x ∈ Iold ∧ yOf x ∈ Yold := by
    rw [hNoldEq]
    constructor
    · rintro ⟨c, ⟨p, hp, rfl⟩, rfl⟩
      rcases p with ⟨s, y⟩
      rcases hp with ⟨hs, hy⟩
      have hsOf : sOf (z + P (WithLp.toLp 2 (s, y))) = s := by
        change (coord (z + P (WithLp.toLp 2 (s, y)))).1 = s
        rw [hcoordChart]
      have hyOf : yOf (z + P (WithLp.toLp 2 (s, y))) = y := by
        change (coord (z + P (WithLp.toLp 2 (s, y)))).2 = y
        rw [hcoordChart]
      rw [hsOf, hyOf]
      exact ⟨hs, hy⟩
    · rintro ⟨hs, hy⟩
      exact ⟨WithLp.toLp 2 (sOf x, yOf x),
        ⟨(sOf x, yOf x), ⟨hs, hy⟩, rfl⟩, hcoordReconstruct x⟩
  have hζbridge : ∀ s ∈ Iold, ∀ y ∈ Yold,
      ζ (z + P (WithLp.toLp 2 (s, y))) =
        chi y * phiTilde s + (1 - chi y) * phi₀ s := by
    intro s hs y hy
    have hcoord := hcoordChart s y
    have hsOf : sOf (z + P (WithLp.toLp 2 (s, y))) = s := by
      change (coord (z + P (WithLp.toLp 2 (s, y)))).1 = s
      rw [hcoord]
    have hyOf : yOf (z + P (WithLp.toLp 2 (s, y))) = y := by
      change (coord (z + P (WithLp.toLp 2 (s, y)))).2 = y
      rw [hcoord]
    change ζ₀ (z + P (WithLp.toLp 2 (s, y))) +
      correction (z + P (WithLp.toLp 2 (s, y))) = _
    simp only [correction, hsOf, hyOf, hζ0bridge s hs y hy]
    ring
  have hζoutside : ∀ x, x ∉ Nold → ζ x = ζ₀ x := by
    intro x hx
    change ζ₀ x + correction x = ζ₀ x
    rw [hCorrectionZeroOutside x hx]
    ring
  have hζsmallBridge : ∀ s, g s < 4 * rtilde → ∀ y, G y < rtilde →
      ζ (z + P (WithLp.toLp 2 (s, y))) = phiTilde s := by
    intro s hs y hy
    have hsOld : s ∈ Iold := by
      rw [hIoldEq]
      change g s < 4 * rstar
      nlinarith [hrtScale, hrstar]
    have hyOld : y ∈ Yold := by
      rw [hYoldEq]
      change G y < rstar
      nlinarith [hrtScale, hrstar]
    have hyCut : G y ≤ rstar / 2 := by
      linarith [hy, hrtScale, hrstar]
    rw [hζbridge s hsOld y hyOld, hChiOne y hyCut]
    ring
  have hζrange : ∀ x, ζ x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    by_cases hx : x ∈ Nold
    · obtain ⟨hs, hy⟩ := (hNoldCoord x).mp hx
      have hbridgeValue := hζbridge (sOf x) hs (yOf x) hy
      rw [hcoordReconstruct x] at hbridgeValue
      rw [hbridgeValue]
      have hχ := hChiRange (yOf x)
      have hT := hphiTrange (sOf x)
      have h0 := hphi0range (sOf x)
      constructor <;> dsimp at * <;> nlinarith [mul_nonneg hχ.1 hT.1,
        mul_nonneg hχ.1 (sub_nonneg.mpr hT.2),
        mul_nonneg (sub_nonneg.mpr hχ.2) h0.1,
        mul_nonneg (sub_nonneg.mpr hχ.2) (sub_nonneg.mpr h0.2)]
    · rw [hζoutside x hx]
      exact hζ0range x
  have hAoutside : ∀ x ∈ A, x ∉ Nold := by
    intro x hxA hxN
    have hxUnion : x ∈ A ∪ B := Or.inl hxA
    have hxClosure : x ∈ closure Nold := subset_closure hxN
    exact (Set.disjoint_left.mp hTerminalPlacement.1 hxUnion) hxClosure
  have hBoutside : ∀ x ∈ B, x ∉ Nold := by
    intro x hxB hxN
    have hxUnion : x ∈ A ∪ B := Or.inr hxB
    have hxClosure : x ∈ closure Nold := subset_closure hxN
    exact (Set.disjoint_left.mp hTerminalPlacement.1 hxUnion) hxClosure
  have hζA : ∀ x ∈ A, ζ x = 1 := by
    intro x hxA
    rw [hζoutside x (hAoutside x hxA)]
    exact hζ0A x hxA
  have hζB : ∀ x ∈ B, ζ x = 0 := by
    intro x hxB
    rw [hζoutside x (hBoutside x hxB)]
    exact hζ0B x hxB
  let OA' : Set (GKEK.Phase d) := OA ∩ (closure Nold)ᶜ
  let OB' : Set (GKEK.Phase d) := OB ∩ (closure Nold)ᶜ
  have hOA'open : IsOpen OA' := hOAopen.inter isClosed_closure.isOpen_compl
  have hOB'open : IsOpen OB' := hOBopen.inter isClosed_closure.isOpen_compl
  have hAOA' : A ⊆ OA' := by
    intro x hxA
    have hxNotClosure : x ∉ closure Nold := by
      exact (Set.disjoint_left.mp hTerminalPlacement.1 (Or.inl hxA))
    exact ⟨hAOA hxA, hxNotClosure⟩
  have hBOB' : B ⊆ OB' := by
    intro x hxB
    have hxNotClosure : x ∉ closure Nold := by
      exact (Set.disjoint_left.mp hTerminalPlacement.1 (Or.inr hxB))
    exact ⟨hBOB hxB, hxNotClosure⟩
  have hOAOB' : Disjoint OA' OB' := hOAOB.mono (Set.inter_subset_left) (Set.inter_subset_left)
  have hζOA' : ∀ x ∈ OA', ζ x = 1 := by
    intro x hx
    rw [hζoutside x (fun hxN => hx.2 (subset_closure hxN))]
    exact hζ0OA x hx.1
  have hζOB' : ∀ x ∈ OB', ζ x = 0 := by
    intro x hx
    rw [hζoutside x (fun hxN => hx.2 (subset_closure hxN))]
    exact hζ0OB x hx.1
  let F : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun p =>
    chi p.2 * phiTilde p.1 + (1 - chi p.2) * phi₀ p.1
  have hFsmooth : ContDiff ℝ ∞ F := by
    dsimp [F]
    exact (hChiSmooth.comp contDiff_snd).mul (hphiTsmooth.comp contDiff_fst) |>.add
      ((contDiff_const.sub (hChiSmooth.comp contDiff_snd)).mul
        (hphi0smooth.comp contDiff_fst))
  let Fchart : GKEK.Chart (2 * d - 1) → ℝ := fun c => F (WithLp.ofLp c)
  have hFchartSmooth : ContDiff ℝ ∞ Fchart := by
    change ContDiff ℝ ∞ (F ∘ Hlin)
    exact hFsmooth.comp Hlin.contDiff
  let Cto : GKEK.Phase d → GKEK.Chart (2 * d - 1) := fun x => P.symm (x - z)
  have hζEqChart : ∀ x ∈ Nold, ζ x = Fchart (Cto x) := by
    intro x hx
    obtain ⟨hs, hy⟩ := (hNoldCoord x).mp hx
    have hvalue := hζbridge (sOf x) hs (yOf x) hy
    rw [hcoordReconstruct x] at hvalue
    simpa [Fchart, F, Cto, coord, sOf, yOf, Hlin] using hvalue
  have hNtildeCoord (x : GKEK.Phase d) :
      x ∈ Ntilde ↔ g (sOf x) < 4 * rtilde ∧ G (yOf x) < rtilde := by
    rw [hNtildeEq]
    constructor
    · rintro ⟨c, ⟨p, hp, rfl⟩, rfl⟩
      rcases p with ⟨s, y⟩
      rcases hp with ⟨hs, hy⟩
      have hsOf : sOf (z + P (WithLp.toLp 2 (s, y))) = s := by
        change (coord (z + P (WithLp.toLp 2 (s, y)))).1 = s
        rw [hcoordChart]
      have hyOf : yOf (z + P (WithLp.toLp 2 (s, y))) = y := by
        change (coord (z + P (WithLp.toLp 2 (s, y)))).2 = y
        rw [hcoordChart]
      rw [hsOf, hyOf]
      exact ⟨hs, hy⟩
    · rintro ⟨hs, hy⟩
      exact ⟨WithLp.toLp 2 (sOf x, yOf x),
        ⟨(sOf x, yOf x), ⟨hs, hy⟩, rfl⟩, hcoordReconstruct x⟩
  let S₁ : Set (GKEK.Phase d) :=
    {x | g (sOf x) ≤ rtilde / 8 ∧ yOf x ∈ L}
  let S₂ : Set (GKEK.Phase d) :=
    {x | g (sOf x) ≤ rstar / 8 ∧ rstar / 2 ≤ G (yOf x)}
  let Sactive : Set (GKEK.Phase d) := S₁ ∪ S₂
  have hS₁Closed : IsClosed S₁ := by
    change IsClosed ({x | g (sOf x) ≤ rtilde / 8} ∩ {x | yOf x ∈ L})
    apply (isClosed_le (hgcontinuous.comp hsOfSmooth.continuous) continuous_const).inter
    exact hLclosed.preimage hyOfSmooth.continuous
  have hS₂Closed : IsClosed S₂ := by
    change IsClosed ({x | g (sOf x) ≤ rstar / 8} ∩ {x | rstar / 2 ≤ G (yOf x)})
    apply (isClosed_le (hgcontinuous.comp hsOfSmooth.continuous) continuous_const).inter
    exact isClosed_le continuous_const (hGcontinuous.comp hyOfSmooth.continuous)
  have hSactiveClosed : IsClosed Sactive := hS₁Closed.union hS₂Closed
  have hderivT_left : ∀ s < scMinusT, deriv phiTilde s = 0 := by
    intro s hs
    have hconst : ∀ᶠ t in 𝓝 s, phiTilde t = 1 := by
      filter_upwards [eventually_lt_nhds hs] with t ht
      exact hphiTleft t (le_of_lt ht)
    exact smallerSeparator_deriv_eq_zero_of_eventuallyEq_const hconst
  have hderivT_right : ∀ s > scPlusT, deriv phiTilde s = 0 := by
    intro s hs
    have hconst : ∀ᶠ t in 𝓝 s, phiTilde t = 0 := by
      filter_upwards [eventually_gt_nhds hs] with t ht
      exact hphiTright t (le_of_lt ht)
    exact smallerSeparator_deriv_eq_zero_of_eventuallyEq_const hconst
  have hderiv0_left : ∀ s < scMinus, deriv phi₀ s = 0 := by
    intro s hs
    have hconst : ∀ᶠ t in 𝓝 s, phi₀ t = 1 := by
      filter_upwards [eventually_lt_nhds hs] with t ht
      exact hphi0left t (le_of_lt ht)
    exact smallerSeparator_deriv_eq_zero_of_eventuallyEq_const hconst
  have hderiv0_right : ∀ s > scPlus, deriv phi₀ s = 0 := by
    intro s hs
    have hconst : ∀ᶠ t in 𝓝 s, phi₀ t = 0 := by
      filter_upwards [eventually_gt_nhds hs] with t ht
      exact hphi0right t (le_of_lt ht)
    exact smallerSeparator_deriv_eq_zero_of_eventuallyEq_const hconst
  have hlongDerivative (s : ℝ) (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
      deriv (fun t => F (t, y)) s =
        chi y * deriv phiTilde s + (1 - chi y) * deriv phi₀ s := by
    have hfun : (fun t => F (t, y)) =
        (fun t => chi y * phiTilde t + (1 - chi y) * phi₀ t) := by
      funext t
      rfl
    rw [hfun]
    have hphiTd : DifferentiableAt ℝ phiTilde s :=
      hphiTsmooth.contDiffAt.differentiableAt (by norm_num)
    have hphi0d : DifferentiableAt ℝ phi₀ s :=
      hphi0smooth.contDiffAt.differentiableAt (by norm_num)
    rw [deriv_fun_add (hphiTd.const_mul (chi y)) (hphi0d.const_mul (1 - chi y))]
    simp [deriv_const_mul_field]
  have htransverseGradient (s : ℝ) (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
      gradient (fun w => F (s, w)) y =
        (phiTilde s - phi₀ s) • gradient chi y := by
    have hfun : (fun w => F (s, w)) =
        (fun w => (phiTilde s - phi₀ s) * chi w + phi₀ s) := by
      funext w
      dsimp [F]
      ring
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (2 * d - 1)))).injective
    calc
      InnerProductSpace.toDual ℝ _ (gradient (fun w => F (s, w)) y) =
          fderiv ℝ (fun w => F (s, w)) y := by simp
      _ = (phiTilde s - phi₀ s) • fderiv ℝ chi y := by
        have hChiDiff : DifferentiableAt ℝ chi y :=
          hChiSmooth.contDiffAt.differentiableAt (by norm_num)
        rw [hfun, fderiv_add_const, fderiv_const_mul hChiDiff]
      _ = InnerProductSpace.toDual ℝ _
          ((phiTilde s - phi₀ s) • gradient chi y) := by simp
  have hchiGradLarge : ∀ y, gradient chi y ≠ 0 → rstar / 2 ≤ G y := by
    intro y hgrad
    by_contra hnot
    have hlt : G y < rstar / 2 := lt_of_not_ge hnot
    have hsmall : ∀ᶠ w in 𝓝 y, G w ≤ rstar / 2 := by
      filter_upwards [(isOpen_lt hGcontinuous continuous_const).mem_nhds hlt] with w hw
      exact le_of_lt hw
    have hone : ∀ᶠ w in 𝓝 y, chi w = 1 := hsmall.mono fun w hw => hChiOne w hw
    exact hgrad (smallerSeparator_gradientZeroOfLocallyConstant chi hone)
  have hζFderivAt (x : GKEK.Phase d) (hxN : x ∈ Nold) :
      fderiv ℝ ζ x =
        (fderiv ℝ Fchart (Cto x)).comp P.symm.toContinuousLinearMap := by
    have hlocalEq : ζ =ᶠ[𝓝 x] fun w => Fchart (Cto w) := by
      filter_upwards [hNoldOpen.mem_nhds hxN] with w hw
      exact hζEqChart w hw
    have hCtoDiff : DifferentiableAt ℝ Cto x := by fun_prop
    have hCtoEq : Cto = (fun w : GKEK.Phase d => P.symm w - P.symm z) := by
      funext w
      change P.symm (w - z) = P.symm w - P.symm z
      exact map_sub P.symm w z
    have hCtoFderiv : fderiv ℝ Cto x = P.symm.toContinuousLinearMap := by
      rw [hCtoEq, fderiv_sub_const]
      change fderiv ℝ P.symm.toContinuousLinearMap x = P.symm.toContinuousLinearMap
      exact (P.symm.toContinuousLinearMap.hasFDerivAt (x := x)).fderiv
    have hFchartDiff : DifferentiableAt ℝ Fchart (Cto x) :=
      hFchartSmooth.contDiffAt.differentiableAt (by norm_num)
    calc
      fderiv ℝ ζ x = fderiv ℝ (fun w => Fchart (Cto w)) x := hlocalEq.fderiv_eq
      _ = fderiv ℝ (Fchart ∘ Cto) x := by rfl
      _ = (fderiv ℝ Fchart (Cto x)).comp (fderiv ℝ Cto x) := by
        rw [fderiv_comp x hFchartDiff hCtoDiff]
      _ = (fderiv ℝ Fchart (Cto x)).comp P.symm.toContinuousLinearMap := by
        rw [hCtoFderiv]
  have hSupportActive : Function.support (gradient ζ) ∩ Nold ⊆ Sactive := by
    intro x hx
    have hxGrad : gradient ζ x ≠ 0 := Function.mem_support.mp hx.1
    have hxN : x ∈ Nold := hx.2
    let s := sOf x
    let y := yOf x
    have hζFderiv := hζFderivAt x hxN
    have hζFderivNe : fderiv ℝ ζ x ≠ 0 := by
      intro hzero
      apply hxGrad
      apply (InnerProductSpace.toDual ℝ (GKEK.Phase d)).injective
      calc
        InnerProductSpace.toDual ℝ (GKEK.Phase d) (gradient ζ x) =
            fderiv ℝ ζ x := by simp
        _ = InnerProductSpace.toDual ℝ (GKEK.Phase d) 0 := by simp [hzero]
    have hFderivNe : fderiv ℝ Fchart (Cto x) ≠ 0 := by
      intro hzero
      apply hζFderivNe
      rw [hζFderiv, hzero]
      simp
    have hFgradNe : gradient Fchart (Cto x) ≠ 0 := by
      intro hzero
      have hdual := congrArg (InnerProductSpace.toDual ℝ (GKEK.Chart (2 * d - 1))) hzero
      have hfd : fderiv ℝ Fchart (Cto x) = 0 := by simpa using hdual
      exact hFderivNe hfd
    have hc : Cto x = WithLp.toLp 2 (s, y) := by
      apply P.injective
      rw [P.apply_symm_apply]
      have hcoord := congrArg (fun v : GKEK.Phase d => v - z) (hcoordReconstruct x)
      have hP : P (WithLp.toLp 2 (s, y)) = x - z := by
        simpa [s, y] using hcoord
      exact hP.symm
    have hFdiff : DifferentiableAt ℝ F (s, y) :=
      hFsmooth.contDiffAt.differentiableAt (by norm_num)
    have hgradFormula := smallerSeparator_gradient_comp_withLpProductCoordinates
      F s y hFdiff
    have hgradAt : gradient Fchart (WithLp.toLp 2 (s, y)) ≠ 0 := by
      simpa [hc] using hFgradNe
    have hgradValue : gradient Fchart (WithLp.toLp 2 (s, y)) =
        WithLp.toLp 2
          (deriv (fun t => F (t, y)) s, gradient (fun w => F (s, w)) y) := by
      simpa [Fchart] using hgradFormula
    have hcomponent : deriv (fun t => F (t, y)) s ≠ 0 ∨
        gradient (fun w => F (s, w)) y ≠ 0 := by
      by_contra hnot
      have ⟨hfirst, hsecond⟩ := not_or.mp hnot
      have hfirstZero := not_ne_iff.mp hfirst
      have hsecondZero := not_ne_iff.mp hsecond
      apply hgradAt
      rw [hgradValue]
      simp [hfirstZero, hsecondZero]
    rcases hcomponent with hlong | htrans
    · rw [hlongDerivative s y] at hlong
      have hterm : chi y * deriv phiTilde s ≠ 0 ∨
          (1 - chi y) * deriv phi₀ s ≠ 0 := by
        by_contra hnot
        have ⟨hTzero, h0zero⟩ := not_or.mp hnot
        have hTzero' := not_ne_iff.mp hTzero
        have h0zero' := not_ne_iff.mp h0zero
        apply hlong
        rw [hTzero', h0zero']
        simp
      rcases hterm with hTterm | h0term
      · have hchi : chi y ≠ 0 := by
          intro hz
          exact hTterm (by simp [hz])
        have hderiv : deriv phiTilde s ≠ 0 := by
          intro hz
          exact hTterm (by simp [hz])
        have hsIcc : s ∈ Set.Icc scMinusT scPlusT := by
          constructor
          · by_contra hnot
            exact hderiv (hderivT_left s (lt_of_not_ge hnot))
          · by_contra hnot
            exact hderiv (hderivT_right s (lt_of_not_ge hnot))
        have hgs := hIccNew hsIcc
        have hyL : y ∈ L := hChiTsupport
          (subset_tsupport chi (Function.mem_support.mpr hchi))
        exact Or.inl ⟨hgs, hyL⟩
      · have hchi : chi y ≠ 1 := by
          intro hz
          exact h0term (by simp [hz])
        have hderiv : deriv phi₀ s ≠ 0 := by
          intro hz
          exact h0term (by simp [hz])
        have hsIcc : s ∈ Set.Icc scMinus scPlus := by
          constructor
          · by_contra hnot
            exact hderiv (hderiv0_left s (lt_of_not_ge hnot))
          · by_contra hnot
            exact hderiv (hderiv0_right s (lt_of_not_ge hnot))
        have hgs := hIccOld hsIcc
        have hyLarge : rstar / 2 ≤ G y := by
          by_contra hnot
          have hChiOneAt := hChiOne y (le_of_lt (lt_of_not_ge hnot))
          exact hchi hChiOneAt
        exact Or.inr ⟨hgs, hyLarge⟩
    · rw [htransverseGradient s y] at htrans
      have hdiff : phiTilde s - phi₀ s ≠ 0 := by
        intro hz
        exact htrans (by simp [hz])
      have hgradChi : gradient chi y ≠ 0 := by
        intro hz
        exact htrans (by simp [hz])
      have hsIcc : s ∈ Set.Icc scMinus scPlus := by
        by_contra hnot
        have hleftOrRight : s < scMinus ∨ scPlus < s := by
          simpa only [Set.mem_Icc, not_and_or, not_le] using hnot
        rcases hleftOrRight with hleft | hright
        · have hT := hphiTleft s (le_trans (le_of_lt hleft) hscOrderLeft)
          have h0 := hphi0left s (le_of_lt hleft)
          exact hdiff (sub_eq_zero.mpr (hT.trans h0.symm))
        · have hT := hphiTright s (le_trans hscOrderRight (le_of_lt hright))
          have h0 := hphi0right s (le_of_lt hright)
          exact hdiff (sub_eq_zero.mpr (hT.trans h0.symm))
      have hgs := hIccOld hsIcc
      have hyLarge := hchiGradLarge y hgradChi
      exact Or.inr ⟨hgs, hyLarge⟩
  have hNeckLower (s : ℝ) (y : EuclideanSpace ℝ (Fin (2 * d - 1)))
      (hgslt : g s < 4 * rstar) (hGylt : G y < rstar) :
      Hstar - 9 * g s / 8 + 7 * G y / 8 ≤
        GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) := by
    have hgs0 := hgnonneg s
    have hGy0 := hGnonneg y
    have hgsle : g s ≤ 4 * rstar := le_of_lt hgslt
    have hGyle : G y ≤ 4 * rstar := by linarith [hGylt, hrstar]
    have hmodg := hωsmall (g s) ⟨hgs0, hgsle⟩
    have hmodY := hωsmall (G y) ⟨hGy0, hGyle⟩
    have hsplit := abs_le.mp (hSplit s y hgslt hGylt)
    have hlower : Hstar - g s + G y - (omegaMod (g s) + omegaMod (G y)) ≤
        GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) := by
      linarith [hsplit.1]
    linarith
  have hEnergyActive₁ : ∀ x ∈ S₁, x ∉ Ntilde →
      Hstar + rtilde / 4 ≤ GKEK.ham U x := by
    intro x hx hnotTilde
    have hgs : g (sOf x) ≤ rtilde / 8 := hx.1
    have hgsltTilde : g (sOf x) < 4 * rtilde := by nlinarith [hrtpos]
    have hGyltThree : G (yOf x) < 3 * rstar / 4 := hLV hx.2
    have hGylt : G (yOf x) < rstar := by linarith
    have hGygeTilde : rtilde ≤ G (yOf x) := by
      by_contra hnot
      have hmem : x ∈ Ntilde := (hNtildeCoord x).2
        ⟨hgsltTilde, lt_of_not_ge hnot⟩
      exact hnotTilde hmem
    have hgslt : g (sOf x) < 4 * rstar := by nlinarith [hgs, hrtScale, hrstar]
    have henergy := hNeckLower (sOf x) (yOf x) hgslt hGylt
    have henergyX : Hstar - 9 * g (sOf x) / 8 + 7 * G (yOf x) / 8 ≤
        GKEK.ham U x := by
      have hham := congrArg (GKEK.ham U) (hcoordReconstruct x)
      rw [← hham]
      exact henergy
    change Hstar + rtilde / 4 ≤ GKEK.ham U x
    nlinarith [henergyX, hgs, hGygeTilde, hrtpos]
  have hEnergyActive₂ : ∀ x ∈ Nold, x ∈ S₂ →
      Hstar + rtilde / 4 ≤ GKEK.ham U x := by
    intro x hxN hx
    obtain ⟨hsOld, hyOld⟩ := (hNoldCoord x).mp hxN
    have hgs : g (sOf x) ≤ rstar / 8 := hx.1
    have hgslt : g (sOf x) < 4 * rstar := by nlinarith [hgs, hrstar]
    have hGylt : G (yOf x) < rstar := by simpa [hYoldEq] using hyOld
    have henergy := hNeckLower (sOf x) (yOf x) hgslt hGylt
    have henergyX : Hstar - 9 * g (sOf x) / 8 + 7 * G (yOf x) / 8 ≤
        GKEK.ham U x := by
      have hham := congrArg (GKEK.ham U) (hcoordReconstruct x)
      rw [← hham]
      exact henergy
    have hGyge := hx.2
    change Hstar + rtilde / 4 ≤ GKEK.ham U x
    nlinarith [henergyX, hgs, hGyge, hrtScale, hrtpos]
  have hTSactiveAt : ∀ x, x ∈ tsupport (gradient ζ) → x ∈ Nold → x ∈ Sactive := by
    intro x hxTs hxN
    have hxActive : x ∈ closure Sactive := by
      rw [mem_closure_iff_nhds]
      intro V hV
      have hVN : V ∩ Nold ∈ 𝓝 x := inter_mem hV (hNoldOpen.mem_nhds hxN)
      obtain ⟨y, ⟨hyV, hyN⟩, hyGrad⟩ :=
        (mem_closure_iff_nhds.mp hxTs) (V ∩ Nold) hVN
      exact ⟨y, ⟨hyV, hSupportActive ⟨hyGrad, hyN⟩⟩⟩
    exact closure_minimal (subset_rfl : Sactive ⊆ Sactive) hSactiveClosed hxActive
  have hGradEqOutsideK : ∀ x ∉ Kphase, gradient ζ x = gradient ζ₀ x := by
    intro x hxK
    have hlocal : ζ =ᶠ[𝓝 x] ζ₀ := by
      filter_upwards [hKphaseClosed.isOpen_compl.mem_nhds hxK] with y hy
      have hcorr : correction y = 0 := by
        by_contra hne
        exact hy (hCorrectionSupport (Function.mem_support.mpr hne))
      change ζ₀ y + correction y = ζ₀ y
      simp [hcorr]
    unfold gradient
    rw [hlocal.fderiv_eq]
  have hTSoutsideOld : ∀ x, x ∈ tsupport (gradient ζ) → x ∉ Nold →
      x ∈ tsupport (gradient ζ₀) := by
    intro x hxTs hxN
    have hxK : x ∉ Kphase := fun hx => hxN (hKphaseSubsetNold hx)
    apply mem_closure_iff_nhds.mpr
    intro V hV
    have hVW : V ∩ Kphaseᶜ ∈ 𝓝 x :=
      inter_mem hV (hKphaseClosed.isOpen_compl.mem_nhds hxK)
    obtain ⟨y, ⟨hyV, hyK⟩, hyGrad⟩ :=
      (mem_closure_iff_nhds.mp hxTs) (V ∩ Kphaseᶜ) hVW
    have hyGradOld : gradient ζ₀ y ≠ 0 := by
      rw [← hGradEqOutsideK y hyK]
      exact Function.mem_support.mp hyGrad
    exact ⟨y, ⟨hyV, Function.mem_support.mpr hyGradOld⟩⟩
  have hζgradientGap : tsupport (gradient ζ) \ Ntilde ⊆
      {x | Hstar + rtilde / 4 ≤ GKEK.ham U x} := by
    intro x hx
    rcases hx with ⟨hxTs, hxNotTilde⟩
    by_cases hxN : x ∈ Nold
    · have hxActive := hTSactiveAt x hxTs hxN
      rcases hxActive with hxS₁ | hxS₂
      · exact hEnergyActive₁ x hxS₁ hxNotTilde
      · exact hEnergyActive₂ x hxN hxS₂
    · have hxOldTs := hTSoutsideOld x hxTs hxN
      have hgap := hζ0gradientGap ⟨hxOldTs, hxN⟩
      change Hstar + rstar / 16 ≤ GKEK.ham U x at hgap
      change Hstar + rtilde / 4 ≤ GKEK.ham U x
      nlinarith [hrtScale, hrtpos]
  have hphiTsign := smallerSeparator_sign_of_unique_half phiTilde hphiTsmooth
    hphiTzero hphiTderiv hphiTunique
  have hphi0zero : phi₀ 0 = 1 / 2 := (hphi0unique 0).mpr rfl
  have hphi0sign := smallerSeparator_sign_of_unique_half phi₀ hphi0smooth
    hphi0zero hphi0deriv hphi0unique
  have hζhalfCoord : ∀ x ∈ Nold, ζ x = 1 / 2 → sOf x = 0 := by
    intro x hxN hxhalf
    obtain ⟨hs, hy⟩ := (hNoldCoord x).mp hxN
    have hmix : ζ x = chi (yOf x) * phiTilde (sOf x) +
        (1 - chi (yOf x)) * phi₀ (sOf x) := by
      have h := hζbridge (sOf x) hs (yOf x) hy
      rw [hcoordReconstruct x] at h
      exact h
    by_contra hsne
    rcases lt_or_gt_of_ne hsne with hsneg | hspos
    · have hT := hphiTsign.1 (sOf x) hsneg
      have h0 := hphi0sign.1 (sOf x) hsneg
      by_cases hχ : chi (yOf x) = 0
      · rw [hmix, hχ] at hxhalf
        simp at hxhalf
        linarith
      · have hχpos : 0 < chi (yOf x) :=
          lt_of_le_of_ne (hChiRange (yOf x)).1 (Ne.symm hχ)
        have hrest : 0 ≤ 1 - chi (yOf x) := by
          have := (hChiRange (yOf x)).2
          linarith
        have htermT : 0 < chi (yOf x) * (phiTilde (sOf x) - 1 / 2) :=
          mul_pos hχpos (by linarith)
        have hterm0 : 0 ≤ (1 - chi (yOf x)) * (phi₀ (sOf x) - 1 / 2) :=
          mul_nonneg hrest (by linarith)
        rw [hmix] at hxhalf
        nlinarith [htermT, hterm0]
    · have hT := hphiTsign.2 (sOf x) hspos
      have h0 := hphi0sign.2 (sOf x) hspos
      by_cases hχ : chi (yOf x) = 1
      · rw [hmix, hχ] at hxhalf
        simp at hxhalf
        linarith
      · have hχle : chi (yOf x) ≤ 1 := (hChiRange (yOf x)).2
        have hrestpos : 0 < 1 - chi (yOf x) := by
          by_contra hnot
          have hge : 1 ≤ chi (yOf x) := by linarith
          exact hχ (le_antisymm hχle hge)
        have hterm0 : 0 < (1 - chi (yOf x)) * (1 / 2 - phi₀ (sOf x)) :=
          mul_pos hrestpos (by linarith)
        have htermT : 0 ≤ chi (yOf x) * (1 / 2 - phiTilde (sOf x)) :=
          mul_nonneg (hChiRange (yOf x)).1 (by linarith)
        rw [hmix] at hxhalf
        nlinarith [htermT, hterm0]
  have hζregularInside : ∀ x ∈ Nold, sOf x = 0 →
      fderiv ℝ ζ x ≠ 0 := by
    intro x hxN hs0 hzero
    let y := yOf x
    have hc : Cto x = WithLp.toLp 2 (0, y) := by
      apply P.injective
      rw [P.apply_symm_apply]
      have hrec := congrArg (fun v : GKEK.Phase d => v - z) (hcoordReconstruct x)
      have hP : P (WithLp.toLp 2 (0, y)) = x - z := by
        simpa [y, hs0] using hrec
      exact hP.symm
    have hFdiff : DifferentiableAt ℝ F (0, y) :=
      hFsmooth.contDiffAt.differentiableAt (by norm_num)
    have hgradFormula := smallerSeparator_gradient_comp_withLpProductCoordinates
      F 0 y hFdiff
    have haxis : fderiv ℝ Fchart (WithLp.toLp 2 (0, y))
        (WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) =
          deriv (fun t => F (t, y)) 0 := by
      rw [← inner_gradient_left, hgradFormula]
      simp [WithLp.prod_inner_apply]
    have hlongNeg : chi y * deriv phiTilde 0 +
        (1 - chi y) * deriv phi₀ 0 < 0 := by
      by_cases hχ : chi y = 0
      · simpa [hχ] using hphi0deriv
      · have hχpos : 0 < chi y :=
          lt_of_le_of_ne (hChiRange y).1 (Ne.symm hχ)
        have hχrest : 0 ≤ 1 - chi y := by linarith [(hChiRange y).2]
        have htermT : chi y * deriv phiTilde 0 < 0 :=
          mul_neg_of_pos_of_neg hχpos hphiTderiv
        have hterm0 : (1 - chi y) * deriv phi₀ 0 ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hχrest (le_of_lt hphi0deriv)
        linarith
    have haxisNeg : fderiv ℝ Fchart (WithLp.toLp 2 (0, y))
        (WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) < 0 := by
      calc
        _ = deriv (fun t => F (t, y)) 0 := haxis
        _ = chi y * deriv phiTilde 0 + (1 - chi y) * deriv phi₀ 0 := by
          rw [hlongDerivative]
        _ < 0 := hlongNeg
    have hEval := congrArg
      (fun L : GKEK.Phase d →L[ℝ] ℝ => L (P (WithLp.toLp 2 (1,
        (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))))) hzero
    rw [hζFderivAt x hxN] at hEval
    have hFzero : fderiv ℝ Fchart (WithLp.toLp 2 (0, y))
        (WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) = 0 := by
      simpa [hc] using hEval
    exact (ne_of_lt haxisNeg) hFzero
  have hζregular : ∀ x, ζ x = 1 / 2 → fderiv ℝ ζ x ≠ 0 := by
    intro x hxhalf
    by_cases hxN : x ∈ Nold
    · exact hζregularInside x hxN (hζhalfCoord x hxN hxhalf)
    · have hlocal : ζ =ᶠ[𝓝 x] ζ₀ := by
        have hxK : x ∉ Kphase := fun hx => hxN (hKphaseSubsetNold hx)
        filter_upwards [hKphaseClosed.isOpen_compl.mem_nhds hxK] with w hw
        have hcorr : correction w = 0 := by
          by_contra hne
          exact hw (hCorrectionSupport (Function.mem_support.mpr hne))
        change ζ₀ w + correction w = ζ₀ w
        simp [hcorr]
      have hhalf0 : ζ₀ x = 1 / 2 := by rw [← hζoutside x hxN]; exact hxhalf
      rw [hlocal.fderiv_eq]
      exact hζ0regular x hhalf0
  have hζhalfHeight : ∀ x, ζ x = 1 / 2 → Hstar ≤ GKEK.ham U x := by
    intro x hxhalf
    by_cases hxN : x ∈ Nold
    · have hs0 := hζhalfCoord x hxN hxhalf
      have hyOld : yOf x ∈ Yold := ((hNoldCoord x).mp hxN).2
      have hGy : G (yOf x) < rstar := by simpa [hYoldEq] using hyOld
      have hgs : g 0 < 4 * rstar := by rw [hgzero]; linarith [hrstar]
      have henergy := hNeckLower 0 (yOf x) hgs hGy
      have henergyX : Hstar + 7 * G (yOf x) / 8 ≤ GKEK.ham U x := by
        have hrec := hcoordReconstruct x
        rw [hs0] at hrec
        have hham := congrArg (GKEK.ham U) hrec
        rw [← hham]
        simpa [hgzero] using henergy
      have hbase : Hstar ≤ Hstar + 7 * G (yOf x) / 8 := by
        linarith [hGnonneg (yOf x)]
      exact le_trans hbase henergyX
    · have hhalf0 : ζ₀ x = 1 / 2 := by rw [← hζoutside x hxN]; exact hxhalf
      have hgrad0 : gradient ζ₀ x ≠ 0 := by
        intro hz
        have hfd : fderiv ℝ ζ₀ x = 0 := by
          have hdual : InnerProductSpace.toDual ℝ (GKEK.Phase d)
              (gradient ζ₀ x) = InnerProductSpace.toDual ℝ (GKEK.Phase d) 0 :=
            congrArg (InnerProductSpace.toDual ℝ (GKEK.Phase d)) hz
          calc
            fderiv ℝ ζ₀ x = InnerProductSpace.toDual ℝ (GKEK.Phase d)
                (gradient ζ₀ x) := toDual_gradient.symm
            _ = InnerProductSpace.toDual ℝ (GKEK.Phase d) 0 := hdual
            _ = 0 := map_zero _
        exact (hζ0regular x hhalf0) hfd
      have hxTs : x ∈ tsupport (gradient ζ₀) :=
        subset_closure (Function.mem_support.mpr hgrad0)
      have hgap := hζ0gradientGap ⟨hxTs, hxN⟩
      change Hstar + rstar / 16 ≤ GKEK.ham U x at hgap
      change Hstar ≤ GKEK.ham U x
      have hbase : Hstar ≤ Hstar + rstar / 16 := by linarith [hrstar]
      exact le_trans hbase hgap
  refine ⟨chi, hChiSmooth, hChiCompact, hChiTsupportY, hChiRange, hChiOne,
    hChiZero, ζ, hζcompact, hζsmooth, hζrange, hζA, hζB,
    ⟨OA', OB', hOA'open, hOB'open, hAOA', hBOB', hOAOB', hζOA', hζOB'⟩,
    hζbridge, hζoutside, hζsmallBridge, hζgradientGap, hζregular, hζhalfHeight⟩

/-- The smaller separator step in the proof of Lemma (cg:lem:component-access) at the common
terminal level. The implementation specializes the construction proved for separate terminal levels.
-/
theorem smallerSeparator
    {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d)=(2*d-1)+1)
    (U : GKEK.Pos d → ℝ)
    (γ : ℝ)
    (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2*d-1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2*d-1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2*d-1))))
    (hStanding : GKEK.Standing U qa qb)
    (lam : ℝ)
    (hLevel : GKEK.IsLevel U qa qb lam)
    (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B)
    (r₀ : ℝ)
    (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2*d-1)) → ℝ)
    (omegaMod : ℝ → ℝ)
    (hγ : 0 < γ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource hd U γ qa qb z n E P Hstar a rstar r₀ IY g G omegaMod)
    (rtilde : ℝ)
    (Iold : Set ℝ)
    (Yold : Set (EuclideanSpace ℝ (Fin (2*d-1))))
    (Nold : Set (GKEK.Phase d))
    (scMinus scPlus : ℝ)
    (phi₀ phiTilde : ℝ → ℝ)
    (scMinusT scPlusT : ℝ)
    (ζ₀ : GKEK.Phase d → ℝ)
    (Ntilde : Set (GKEK.Phase d))
    (hScale : 0<rtilde
      ∧ 100*rtilde<rstar)
    (hTerminalPlacement : Disjoint (A∪B) (closure Nold)
      ∧ ∀ x∈A∪B, GKEK.ham U x≤Hstar-rstar)
    (hOld : Iold={s | (g) s<4*rstar}
      ∧ Yold={y | (G) y<rstar}
      ∧ Nold=(fun c => z+P c) '' ((WithLp.toLp 2) '' (Iold×ˢYold))
      ∧ Ntilde=(fun c => z+P c) '' ((WithLp.toLp 2) '' ({s | (g) s<4*rtilde}×ˢ{y | (G) y<rtilde}))
      ∧ {s | (g) s<rstar/8}=Set.Ioo scMinus scPlus)
    (hProfiles : ConvexOn ℝ Set.univ (g)
      ∧ ConvexOn ℝ Set.univ (G)
      ∧ (∀ s, 0≤(g) s)
      ∧ (∀ y, 0≤(G) y)
      ∧ (g) 0=0
      ∧ (G) 0=0)
    (hSplit : ∀ s y, (g) s<4*rstar → (G) y<rstar → |GKEK.ham U (z+P (WithLp.toLp 2 (s,y)))-(Hstar-(g) s+(G) y)|≤(omegaMod) ((g) s)+(omegaMod) ((G) y))
    (hPhi : ContDiff ℝ ∞ phi₀
      ∧ ContDiff ℝ ∞ phiTilde
      ∧ (∀ s, phi₀ s∈Set.Icc (0:ℝ) 1)
      ∧ (∀ s, phiTilde s∈Set.Icc (0:ℝ) 1)
      ∧ {s | (g) s < rtilde/8}=Set.Ioo scMinusT scPlusT
      ∧ (∀ s : ℝ, s∈Set.Iic scMinusT → phiTilde s=1)
      ∧ (∀ s : ℝ, s∈Set.Ici scPlusT → phiTilde s=0)
      ∧ phiTilde 0=1/2
      ∧ deriv phiTilde 0<0
      ∧ (∀ s, phiTilde s=1/2 ↔ s=0)
      ∧ StrictAntiOn phiTilde (Set.Ioo scMinusT scPlusT)
      ∧ (∀ s ≤ scMinus, phi₀ s=1)
      ∧ (∀ s ≥ scPlus, phi₀ s=0)
      ∧ (∀ s, phi₀ s=1/2 ↔ s=0)
      ∧ deriv phi₀ 0<0)
    (hζ₀ : HasCompactSupport ζ₀
      ∧ ContDiff ℝ 2 ζ₀
      ∧ (∀ x, ζ₀ x∈Set.Icc (0:ℝ) 1)
      ∧ (∀ x∈A, ζ₀ x=1)
      ∧ (∀ x∈B, ζ₀ x=0)
      ∧ (∃ OA OB : Set (GKEK.Phase d), IsOpen OA
      ∧ IsOpen OB
      ∧ A⊆OA
      ∧ B⊆OB
      ∧ Disjoint OA OB
      ∧ (∀ x∈OA, ζ₀ x=1)
      ∧ (∀ x∈OB, ζ₀ x=0))
      ∧ (∀ s∈Iold, ∀ y∈Yold, ζ₀ (z+P (WithLp.toLp 2 (s,y)))=phi₀ s)
      ∧ tsupport (gradient ζ₀) \ Nold ⊆ {x | Hstar+rstar/16≤GKEK.ham U x}
      ∧ (∀ x, ζ₀ x=1/2 → fderiv ℝ ζ₀ x≠0)):
      ∃ chi : EuclideanSpace ℝ (Fin (2*d-1)) → ℝ, ContDiff ℝ ∞ chi
      ∧ HasCompactSupport chi
      ∧ tsupport chi⊆Yold
      ∧ (∀ y, chi y∈Set.Icc (0:ℝ) 1)
      ∧ (∀ y, (G) y≤rstar/2 → chi y=1)
      ∧ (∀ y, 3*rstar/4≤(G) y → chi y=0)
      ∧ ∃ ζ : GKEK.Phase d → ℝ, HasCompactSupport ζ
      ∧ ContDiff ℝ 2 ζ
      ∧ (∀ x, ζ x∈Set.Icc (0:ℝ) 1)
      ∧ (∀ x∈A, ζ x=1)
      ∧ (∀ x∈B, ζ x=0)
      ∧ (∃ OA OB : Set (GKEK.Phase d), IsOpen OA
      ∧ IsOpen OB
      ∧ A⊆OA
      ∧ B⊆OB
      ∧ Disjoint OA OB
      ∧ (∀ x∈OA, ζ x=1)
      ∧ (∀ x∈OB, ζ x=0))
      ∧ (∀ s∈Iold, ∀ y∈Yold, ζ (z+P (WithLp.toLp 2 (s,y)))=chi y*phiTilde s+(1-chi y)*phi₀ s)
      ∧ (∀ x, x∉Nold → ζ x=ζ₀ x)
      ∧ (∀ s, (g) s<4*rtilde → ∀ y, (G) y<rtilde → ζ (z+P (WithLp.toLp 2 (s,y)))=phiTilde s)
      ∧ tsupport (gradient ζ) \ Ntilde ⊆ {x | Hstar+rtilde/4≤GKEK.ham U x}
      ∧ (∀ x, ζ x=1/2 → fderiv ℝ ζ x≠0)
      ∧ (∀ x, ζ x=1/2 → Hstar≤GKEK.ham U x) := by
  have _hLevel := hLevel
  exact smallerSeparatorAtSeparateLevels
    hd U γ qa qb z n E P Hstar a rstar IY hStanding lam lam A B hA hB
    r₀ g G omegaMod hγ hGeometry rtilde Iold Yold Nold scMinus scPlus phi₀ phiTilde
    scMinusT scPlusT ζ₀ Ntilde hScale hTerminalPlacement hOld hProfiles hSplit hPhi hζ₀

end GKEK.Internal.Diffusive
