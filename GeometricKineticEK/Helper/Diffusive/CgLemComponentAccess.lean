/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.Defs
public import GeometricKineticEK.Helper.Assembly.EqEkNeck
public import GeometricKineticEK.Helper.Assembly.EqEkNeckLongitudinalCutoff
public import GeometricKineticEK.Helper.Assembly.EncCommunicationHeight
public import GeometricKineticEK.Helper.Assembly.EncTerminalDisjointness
public import GeometricKineticEK.Helper.Standing.AssmTerminalsDiffusivePlacement
public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessSmallBridgeClearance
public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessTerminalClearance
public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessComponentMatching
public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessCompactSeparator
public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessRegularHalfLevel
public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessSmallerSeparator
public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessSimpleAccessArcs
public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessAccessTube
public import Mathlib.Analysis.Normed.Module.Connected

/-! The component-access construction for the fixed diffusive profiles. -/

@[expose] public section

namespace GKEK.Internal.Diffusive

open Set Topology
open scoped ContDiff

private instance componentAccessContinuousSMulPhase (d : ℕ) :
    ContinuousSMul ℝ (GKEK.Phase d) := IsBoundedSMul.continuousSMul

private def componentAccessShearCLM {d : ℕ} (θ : ℝ) :
    GKEK.Phase d →L[ℝ] GKEK.Phase d := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  exact e.symm.toContinuousLinearMap.comp
    ((WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).prod
      (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d) +
        θ • WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)))

private theorem componentAccessShearCLM_apply {d : ℕ} (θ : ℝ)
    (x : GKEK.Phase d) :
    componentAccessShearCLM θ x = GKEK.Phase.mk x.q (x.p + θ • x.q) := by
  simp [componentAccessShearCLM, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]

private noncomputable def componentAccessShearCLE {d : ℕ} (θ : ℝ) :
    GKEK.Phase d ≃L[ℝ] GKEK.Phase d where
  toLinearEquiv :=
    { toFun := componentAccessShearCLM θ
      invFun := componentAccessShearCLM (-θ)
      left_inv := by
        intro x
        apply (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).injective
        ext <;> simp [componentAccessShearCLM_apply, GKEK.Phase.q,
          GKEK.Phase.p, GKEK.Phase.mk, add_assoc]
      right_inv := by
        intro x
        apply (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).injective
        ext <;> simp [componentAccessShearCLM_apply, GKEK.Phase.q,
          GKEK.Phase.p, GKEK.Phase.mk, add_assoc]
      map_add' := by
        intro x y
        exact (componentAccessShearCLM θ).map_add x y
      map_smul' := by
        intro c x
        exact (componentAccessShearCLM θ).map_smulₛₗ c x }
  continuous_toFun := (componentAccessShearCLM θ).continuous
  continuous_invFun := (componentAccessShearCLM (-θ)).continuous

private noncomputable def componentAccessTiltHomeomorph {d : ℕ}
    (q : GKEK.Pos d) (θ : ℝ) : GKEK.Phase d ≃ₜ GKEK.Phase d where
  toFun := fun x => componentAccessShearCLE θ (x - GKEK.Phase.mk q 0)
  invFun := fun x => GKEK.Phase.mk q 0 + (componentAccessShearCLE θ).symm x
  left_inv := by intro x; simp
  right_inv := by intro x; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem componentAccessTiltHomeomorph_apply {d : ℕ}
    (q : GKEK.Pos d) (θ : ℝ) (x : GKEK.Phase d) :
    componentAccessTiltHomeomorph q θ x =
      GKEK.Phase.mk (x.q - q) (x.p + θ • (x.q - q)) := by
  simp [componentAccessTiltHomeomorph, componentAccessShearCLE,
    componentAccessShearCLM_apply, GKEK.Phase.q, GKEK.Phase.p,
    GKEK.Phase.mk]

private theorem componentAccessTiltHomeomorph_norm_sq {d : ℕ}
    (q : GKEK.Pos d) (θ : ℝ) (x : GKEK.Phase d) :
    ‖componentAccessTiltHomeomorph q θ x‖ ^ 2 =
      ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2 := by
  rw [componentAccessTiltHomeomorph_apply, WithLp.prod_norm_sq_eq_of_L2]
  rfl

private theorem componentAccessTiltEllipsoid_preimage_closedBall {d : ℕ}
    (q : GKEK.Pos d) (θ r : ℝ) (hr : 0 < r) :
    GKEK.tiltedEllipsoid q θ r =
      (componentAccessTiltHomeomorph q θ) ⁻¹' Metric.closedBall 0 r := by
  ext x
  simp only [GKEK.tiltedEllipsoid, Set.mem_ofPred_eq, mem_preimage,
    Metric.mem_closedBall, dist_eq_norm, sub_zero]
  rw [← componentAccessTiltHomeomorph_norm_sq]
  exact sq_le_sq₀ (norm_nonneg _) hr.le

private theorem componentAccessTiltEllipsoid_connected {d : ℕ}
    (q : GKEK.Pos d) (θ r : ℝ) (hr : 0 < r) :
    IsConnected (GKEK.tiltedEllipsoid q θ r) := by
  rw [componentAccessTiltEllipsoid_preimage_closedBall q θ r hr,
    ← (componentAccessTiltHomeomorph q θ).image_symm]
  exact (Metric.isConnected_closedBall hr.le).image _
    ((componentAccessTiltHomeomorph q θ).symm.continuous.continuousOn)

private theorem componentAccessTerminalCenter_mem {d : ℕ}
    (q : GKEK.Pos d) (θ r : ℝ) :
    GKEK.Phase.mk q 0 ∈ GKEK.tiltedEllipsoid q θ r := by
  change ‖(GKEK.Phase.mk q 0).q - q‖ ^ 2 +
    ‖(GKEK.Phase.mk q 0).p + θ • ((GKEK.Phase.mk q 0).q - q)‖ ^ 2 ≤ r ^ 2
  have hq : (GKEK.Phase.mk q 0).q = q := by
    simp only [GKEK.Phase.q, GKEK.Phase.mk, WithLp.ofLp_toLp]
  have hp : (GKEK.Phase.mk q 0).p = 0 := by
    simp only [GKEK.Phase.p, GKEK.Phase.mk, WithLp.ofLp_toLp]
  rw [hq, hp]
  simp only [sub_self, norm_zero, smul_zero, add_zero]
  calc
    0 ^ 2 + 0 ^ 2 = 0 := by norm_num
    _ ≤ r ^ 2 := sq_nonneg r

private theorem componentAccessTerminalAtLevel {d : ℕ}
    (U : GKEK.Pos d → ℝ) (q : GKEK.Pos d) (lamOld lam : ℝ)
    (A : Set (GKEK.Phase d)) (hA : GKEK.IsTerminal U lamOld q A)
    (hEnergy : ∀ x ∈ A, GKEK.ham U x ≤ lam) :
    GKEK.IsTerminal U lam q A := by
  rcases hA.1 with ⟨θ, r, hθ, hr, hAeq⟩
  refine ⟨⟨θ, r, hθ, hr, hAeq⟩, ?_⟩
  rw [hAeq]
  intro x hx
  change x ∈ connectedComponentIn {y | GKEK.ham U y ≤ lam}
    (GKEK.Phase.mk q 0)
  have hcenter : GKEK.Phase.mk q 0 ∈ GKEK.tiltedEllipsoid q θ r :=
    componentAccessTerminalCenter_mem q θ r
  have hsub : GKEK.tiltedEllipsoid q θ r ⊆ {y | GKEK.ham U y ≤ lam} := by
    intro y hy
    have hyA : y ∈ A := by rw [hAeq]; exact hy
    exact hEnergy y hyA
  have hconn := componentAccessTiltEllipsoid_connected q θ r hr
  exact hconn.isPreconnected.subset_connectedComponentIn hcenter hsub hx

private theorem componentAccessProfileCutoff {d : ℕ}
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (r₀ rstar : ℝ) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (omegaMod : ℝ → ℝ)
    (hgconv : ConvexOn ℝ Set.univ g) (hGconv : ConvexOn ℝ Set.univ G)
    (hgnonneg : ∀ s, 0 ≤ g s) (hGnonneg : ∀ y, 0 ≤ G y)
    (hgzero : g 0 = 0) (hGzero : G 0 = 0)
    (hgbounded : Bornology.IsBounded {s | g s < r₀})
    (hGBounded : Bornology.IsBounded {y | G y < r₀})
    (hr₀ : 0 < r₀) (hrstar : 0 < rstar) (h4r : 4 * rstar < r₀)
    (hmod : ∀ t ∈ Set.Icc (0 : ℝ) (4 * rstar), omegaMod t ≤ t / 8) :
    ∃ φ₀ : ℝ → ℝ, ∃ scMinus scPlus : ℝ,
      scMinus < 0 ∧ 0 < scPlus ∧
      ContDiff ℝ ∞ φ₀ ∧ (∀ s, φ₀ s ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ s ∈ Set.Iic scMinus, φ₀ s = 1) ∧
      (∀ s ∈ Set.Ici scPlus, φ₀ s = 0) ∧
      {s | g s < rstar / 8} = Set.Ioo scMinus scPlus ∧
      StrictAntiOn φ₀ (Set.Ioo scMinus scPlus) ∧
      φ₀ 0 = 1 / 2 ∧ deriv φ₀ 0 < 0 := by
  let Φ : GKEK.Chart (2 * d - 1) → GKEK.Phase d := fun c => z + P c
  let D := GKEK.Internal.Assembly.ekNeckData g G omegaMod r₀ rstar
    hgconv hGconv hgnonneg hGnonneg hgzero hGzero hgbounded hGBounded
    hr₀ hrstar h4r hmod Φ
  have hEnds := GKEK.Internal.Assembly.ekNeckEndpoints z g G omegaMod r₀ rstar
    hgconv hGconv hgnonneg hGnonneg hgzero hGzero hgbounded hGBounded
    hr₀ hrstar h4r hmod P
  rcases hEnds with ⟨_, _, _, hIc, hscMinus, hscPlus, _⟩
  have hCentral : {s | g s < rstar / 8} = Set.Ioo D.scMinus D.scPlus := by
    simpa [D, GKEK.Internal.Assembly.ekNeckData] using hIc
  obtain ⟨φ₀, hφsmooth, hφrange, hφleft, hφright, hφanti, hφzero, hφderiv⟩ :=
    GKEK.Internal.Assembly.longitudinalCutoff_exists hscMinus hscPlus
  exact ⟨φ₀, D.scMinus, D.scPlus, hscMinus, hscPlus, hφsmooth, hφrange,
    hφleft, hφright, hCentral, hφanti, hφzero, hφderiv⟩

private theorem componentAccessSublevelEndpointValues {g : ℝ → ℝ}
    {r sMinus sPlus : ℝ} (hg : ConvexOn ℝ Set.univ g)
    (hI : {s | g s < r} = Set.Ioo sMinus sPlus)
    (hs : sMinus < sPlus) : g sMinus = r ∧ g sPlus = r := by
  have hcont : Continuous g := by
    rw [← continuousOn_univ]
    exact hg.continuousOn isOpen_univ
  have hclosed : IsClosed {s | g s ≤ r} :=
    isClosed_Iic.preimage hcont
  have hinside : Set.Ioo sMinus sPlus ⊆ {s | g s ≤ r} := by
    intro s hs
    have hs' : s ∈ {s | g s < r} := by rw [hI]; exact hs
    exact (show g s < r from hs').le
  have hMinusClose : sMinus ∈ closure (Set.Ioo sMinus sPlus) := by
    rw [closure_Ioo hs.ne]
    exact ⟨le_rfl, le_of_lt hs⟩
  have hPlusClose : sPlus ∈ closure (Set.Ioo sMinus sPlus) := by
    rw [closure_Ioo hs.ne]
    exact ⟨le_of_lt hs, le_rfl⟩
  have hMinusLe : g sMinus ≤ r := closure_minimal hinside hclosed hMinusClose
  have hPlusLe : g sPlus ≤ r := closure_minimal hinside hclosed hPlusClose
  have hMinusGe : r ≤ g sMinus := by
    by_contra h
    have hmem : sMinus ∈ {s | g s < r} := lt_of_not_ge h
    exact (not_lt_of_ge le_rfl) ((hI ▸ hmem).1)
  have hPlusGe : r ≤ g sPlus := by
    by_contra h
    have hmem : sPlus ∈ {s | g s < r} := lt_of_not_ge h
    exact (not_lt_of_ge le_rfl) ((hI ▸ hmem).2)
  exact ⟨le_antisymm hMinusLe hMinusGe, le_antisymm hPlusLe hPlusGe⟩

private theorem componentAccessScaleEndpoints {d : ℕ}
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (r₀ rstar rtilde : ℝ) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (omegaMod : ℝ → ℝ)
    (hgconv : ConvexOn ℝ Set.univ g) (hGconv : ConvexOn ℝ Set.univ G)
    (hgnonneg : ∀ s, 0 ≤ g s) (hGnonneg : ∀ y, 0 ≤ G y)
    (hgzero : g 0 = 0) (hGzero : G 0 = 0)
    (hgbounded : Bornology.IsBounded {s | g s < r₀})
    (hGBounded : Bornology.IsBounded {y | G y < r₀})
    (hr₀ : 0 < r₀)
    (h4r : 4 * rstar < r₀) (hmod : ∀ t ∈ Set.Icc (0 : ℝ) (4 * rstar),
      omegaMod t ≤ t / 8)
    (hScale : 0 < rtilde ∧ 100 * rtilde < rstar) :
    ∃ sMinus sPlus : ℝ,
      sMinus < 0 ∧ 0 < sPlus ∧ g sMinus = 4 * rtilde ∧
      g sPlus = 4 * rtilde ∧ {s | g s < 4 * rtilde} = Set.Ioo sMinus sPlus := by
  let Φ : GKEK.Chart (2 * d - 1) → GKEK.Phase d := fun c => z + P c
  let D := GKEK.Internal.Assembly.ekNeckData g G omegaMod r₀ rtilde
    hgconv hGconv hgnonneg hGnonneg hgzero hGzero hgbounded hGBounded
    hr₀ hScale.1 (by nlinarith [hScale.2])
    (fun t ht => hmod t ⟨ht.1, le_trans ht.2 (by nlinarith [hScale.2])⟩) Φ
  have hEnds := GKEK.Internal.Assembly.ekNeckEndpoints z g G omegaMod r₀ rtilde
    hgconv hGconv hgnonneg hGnonneg hgzero hGzero hgbounded hGBounded
    hr₀ hScale.1 (by nlinarith [hScale.2])
    (fun t ht => hmod t ⟨ht.1, le_trans ht.2 (by nlinarith [hScale.2])⟩) P
  rcases hEnds with ⟨hI, hMinus, hPlus, _, _, _, _⟩
  have hI' : {s | g s < 4 * rtilde} = Set.Ioo D.sMinus D.sPlus := by
    simpa [D, GKEK.Internal.Assembly.ekNeckData] using hI
  have hVals := componentAccessSublevelEndpointValues hgconv hI'
    (lt_trans hMinus hPlus)
  exact ⟨D.sMinus, D.sPlus, hMinus, hPlus, hVals.1, hVals.2, hI'⟩

private theorem componentAccessCutoffHalfUnique {φ₀ : ℝ → ℝ}
    {scMinus scPlus s : ℝ}
    (hleft : ∀ s ∈ Set.Iic scMinus, φ₀ s = 1)
    (hright : ∀ s ∈ Set.Ici scPlus, φ₀ s = 0)
    (hanti : StrictAntiOn φ₀ (Set.Ioo scMinus scPlus))
    (hzero : φ₀ 0 = 1 / 2)
    (hMinus : scMinus < 0) (hPlus : 0 < scPlus)
    (hHalf : φ₀ s = 1 / 2) : s = 0 := by
  by_cases hsleft : s ≤ scMinus
  · have hval := hleft s (by simpa using hsleft)
    rw [hval] at hHalf
    norm_num at hHalf
  · by_cases hsright : scPlus ≤ s
    · have hval := hright s (by simpa using hsright)
      rw [hval] at hHalf
      norm_num at hHalf
    · have hsI : s ∈ Set.Ioo scMinus scPlus := ⟨lt_of_not_ge hsleft,
        lt_of_not_ge hsright⟩
      have hzeroI : (0 : ℝ) ∈ Set.Ioo scMinus scPlus := ⟨hMinus, hPlus⟩
      rcases lt_trichotomy s 0 with hs | rfl | hs
      · have hlt := hanti hsI hzeroI hs
        rw [hzero] at hlt
        linarith
      · rfl
      · have hlt := hanti hzeroI hsI hs
        rw [hzero] at hlt
        linarith

private theorem componentAccess_chartPairInjective {d : ℕ}
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    {s s' : ℝ} {y y' : EuclideanSpace ℝ (Fin (2 * d - 1))}
    (h : z + P (WithLp.toLp 2 (s, y)) =
      z + P (WithLp.toLp 2 (s', y'))) : s = s' ∧ y = y' := by
  have hc := P.injective (add_left_cancel h)
  have hp : (s, y) = (s', y') := WithLp.toLp_injective 2 hc
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

set_option maxHeartbeats 400000 in
-- The product-chart chain rule needs this limit to elaborate its Fréchet derivative composition.
private theorem componentAccess_chartLongitudinalDeriv {d : ℕ}
    (f : GKEK.Phase d → ℝ) (hf : ContDiff ℝ ∞ f)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (z : GKEK.Phase d) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
    HasDerivAt (fun t : ℝ => f (z + P (WithLp.toLp 2 (t, y))))
      (fderiv ℝ f (z + P (WithLp.toLp 2 (s, y)))
        (P (WithLp.toLp 2 (1, 0)))) s := by
  let x := z + P (WithLp.toLp 2 (s, y))
  let v := P (WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))))
  have hcoord (t : ℝ) : WithLp.toLp 2 (t, y) =
      WithLp.toLp 2 (s, y) + (t - s) • WithLp.toLp 2 (1, 0) := by
    apply WithLp.ofLp_injective 2
    change (t, y) = (s, y) + (t - s) • (1, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))
    ext <;> simp
  have hcurveEq : (fun t : ℝ => z + P (WithLp.toLp 2 (t, y))) =
      fun t => x + (t - s) • v := by
    funext t
    dsimp [x, v]
    rw [hcoord, map_add, map_smul]
    abel
  have hline : HasDerivAt (fun t : ℝ => x + (t - s) • v) v s := by
    have hsub : HasDerivAt (fun t : ℝ => t - s) 1 s :=
      (hasDerivAt_id s).sub_const s
    simpa using (hsub.smul_const v).const_add x
  have hfd := (hf.contDiffAt (x := x)).differentiableAt (by norm_num)
  have hcomp := hfd.hasFDerivAt.comp_hasDerivAt_of_eq s hline (by simp [x, v])
  have hfun : (fun t : ℝ => f (z + P (WithLp.toLp 2 (t, y)))) =
      (f ∘ fun t : ℝ => x + (t - s) • v) := by
    funext t
    exact congrArg f (congrFun hcurveEq t)
  have hcomp' : HasDerivAt
      (fun t : ℝ => f (z + P (WithLp.toLp 2 (t, y))))
      (fderiv ℝ f x v) s := by
    rw [hfun]
    exact hcomp
  exact hcomp'

private theorem componentAccessSeparatorRegularOnBridge {d : ℕ}
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (g : ℝ → ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (N : Set (GKEK.Phase d))
    (hN : N = (fun c => z + P c) '' ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2)))
    (phi₀ : ℝ → ℝ) (scMinus scPlus rstar : ℝ)
    (hgzero : g 0 = 0) (hgcont : Continuous g) (hrstar : 0 < rstar)
    (hI : IY.1 = {s | g s < 4 * rstar})
    (hφderiv : deriv phi₀ 0 < 0)
    (hφleft : ∀ s ∈ Set.Iic scMinus, phi₀ s = 1)
    (hφright : ∀ s ∈ Set.Ici scPlus, phi₀ s = 0)
    (hφanti : StrictAntiOn phi₀ (Set.Ioo scMinus scPlus))
    (hφzero : phi₀ 0 = 1 / 2) (hscMinus : scMinus < 0) (hscPlus : 0 < scPlus)
    (ζ₀ : GKEK.Phase d → ℝ) (hζsmooth : ContDiff ℝ ∞ ζ₀)
    (hζbridge : ∀ x ∈ closure N,
      ∃ s ∈ closure IY.1, ∃ y ∈ closure IY.2,
        x = z + P (WithLp.toLp 2 (s, y)) ∧ ζ₀ x = phi₀ s) :
    ∀ x ∈ closure N, ζ₀ x = 1 / 2 → fderiv ℝ ζ₀ x ≠ 0 := by
  let v : GKEK.Phase d := P (WithLp.toLp 2 (1, 0))
  let k : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun y =>
    fderiv ℝ ζ₀ (z + P (WithLp.toLp 2 (0, y))) v
  have hkcont : Continuous k := by
    have hfdcont := hζsmooth.continuous_fderiv (by norm_num)
    have hcoord : Continuous
        (fun y : EuclideanSpace ℝ (Fin (2 * d - 1)) =>
          z + P (WithLp.toLp 2 (0, y))) := by fun_prop
    have happly := (hfdcont.comp hcoord).clm_apply (continuous_const :
      Continuous (fun _ : EuclideanSpace ℝ (Fin (2 * d - 1)) => v))
    change Continuous (fun y =>
      fderiv ℝ ζ₀ (z + P (WithLp.toLp 2 (0, y))) v)
    exact happly
  have hIopen : IsOpen IY.1 := by
    rw [hI]
    exact isOpen_lt hgcont continuous_const
  have hzeroI : (0 : ℝ) ∈ IY.1 := by
    rw [hI]
    change g 0 < 4 * rstar
    rw [hgzero]
    nlinarith [hrstar]
  have hkOn : ∀ y ∈ IY.2, k y = deriv phi₀ 0 := by
    intro y hy
    let ψ : ℝ → GKEK.Phase d := fun t => z + P (WithLp.toLp 2 (t, y))
    have hsame : ∀ᶠ t in 𝓝 (0 : ℝ), ζ₀ (ψ t) = phi₀ t := by
      filter_upwards [hIopen.mem_nhds hzeroI] with t ht
      have hpoint : ψ t ∈ (fun c => z + P c) ''
          ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2)) := by
        refine ⟨WithLp.toLp 2 (t, y), ?_, rfl⟩
        exact ⟨(t, y), ⟨ht, hy⟩, rfl⟩
      obtain ⟨s, hs, y', hy', hrepr, hvalue⟩ :=
        hζbridge (ψ t) (by rw [hN]; exact subset_closure hpoint)
      have hpair := componentAccess_chartPairInjective z P hrepr.symm
      have hst : s = t := hpair.1
      simpa [ψ, hst] using hvalue
    have hderiv := componentAccess_chartLongitudinalDeriv ζ₀ hζsmooth P z 0 y
    have hcurve : HasDerivAt (fun t : ℝ => ζ₀ (ψ t)) (k y) 0 := by
      simpa [ψ, k, v] using hderiv
    have hsameFun : (fun t : ℝ => phi₀ t) =ᶠ[𝓝 0]
        (fun t => ζ₀ (ψ t)) := by
      filter_upwards [hsame] with t ht
      exact ht.symm
    have heq := hcurve.congr_of_eventuallyEq hsameFun
    have hderivEq := heq.deriv
    exact hderivEq.symm
  have hclosed : IsClosed {y | k y = deriv phi₀ 0} :=
    isClosed_singleton.preimage hkcont
  have hclosure : closure IY.2 ⊆ {y | k y = deriv phi₀ 0} :=
    closure_minimal hkOn hclosed
  intro x hx hxhalf
  obtain ⟨s, hs, y, hy, hrepr, hvalue⟩ := hζbridge x hx
  have hsHalf : phi₀ s = 1 / 2 := hvalue.symm.trans hxhalf
  have hsZero : s = 0 := componentAccessCutoffHalfUnique
    hφleft hφright hφanti hφzero hscMinus hscPlus hsHalf
  have hxrep : x = z + P (WithLp.toLp 2 (0, y)) := by simpa [hsZero] using hrepr
  have hky := hclosure hy
  have hkneq : k y ≠ 0 := by
    rw [hky]
    exact ne_of_lt hφderiv
  intro hzero
  apply hkneq
  dsimp [k]
  have hzero' : fderiv ℝ ζ₀ (z + P (WithLp.toLp 2 (0, y))) v = 0 := by
    rw [← hxrep]
    exact congrArg (fun L : GKEK.Phase d →L[ℝ] ℝ => L v) hzero
  exact hzero'

private theorem componentAccessHeightLower {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hStanding : GKEK.Standing U qa qb)
    (lamA lamB : ℝ) (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lamA qa A)
    (hB : GKEK.IsTerminal U lamB qb B)
    (hTerminalPlacement : Disjoint (A ∪ B)
      (closure ((fun c : GKEK.Chart (2 * d - 1) => z + P c) ''
        ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2)))) ∧
      ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hstar - rstar)
    (r₀ : ℝ) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (omegaMod : ℝ → ℝ)
    (hγ : 0 < γ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource
      hd U γ qa qb z n E P Hstar a rstar r₀ IY g G omegaMod) :
    Hstar ≤ GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0) ∧
      ∀ y ∈ closure IY.2,
        Hstar ≤ GKEK.ham U (z + P (WithLp.toLp 2 (0, y))) := by
  rcases hGeometry.profiles1 with ⟨hr₀, hgconv, hGconv, hgnonneg⟩
  rcases hGeometry.profiles2 with ⟨hGnonneg, hgzero, hGzero, hgbounded⟩
  rcases hGeometry.profiles3 with ⟨hGBounded, _, _, _⟩
  rcases hGeometry.profiles4 with ⟨hωzero, _, hsplit, hrstar⟩
  rcases hGeometry.profiles5 with ⟨h4r, hωsmall, hBridge, _⟩
  obtain ⟨φ₀, scMinus, scPlus, hscMinus, hscPlus, hφsmooth, hφrange,
    hφleft, hφright, hφcentral, hφanti, hφzero, hφderiv⟩ :=
    componentAccessProfileCutoff z P
    r₀ rstar g G omegaMod hgconv hGconv hgnonneg hGnonneg hgzero hGzero
    hgbounded hGBounded hr₀ hrstar h4r hωsmall
  have hPhi : ContDiff ℝ ∞ φ₀ ∧ (∀ s, φ₀ s ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ s ∈ Set.Iic scMinus, φ₀ s = 1) ∧
      (∀ s ∈ Set.Ici scPlus, φ₀ s = 0) ∧
      {s | g s < rstar / 8} = Set.Ioo scMinus scPlus ∧
      StrictAntiOn φ₀ (Set.Ioo scMinus scPlus) ∧
      φ₀ 0 = 1 / 2 ∧ deriv φ₀ 0 < 0 :=
    ⟨hφsmooth, hφrange, hφleft, hφright, hφcentral, hφanti, hφzero, hφderiv⟩
  have hMatching := componentMatching hd U γ qa qb z n E P Hstar a rstar IY
    hStanding lamA lamB A B hA hB hTerminalPlacement r₀ g G omegaMod hγ
    hGeometry φ₀ scMinus scPlus hPhi
  rcases hPhi with ⟨hφsmooth, hφrange, hφleft, hφright, hφcentral,
    hφanti, hφzero, hφderiv⟩
  rcases hMatching with ⟨F, hFcont, _, hFbridge, hFcomponents, hFends⟩
  rcases hFends with ⟨OAF, OBF, _, _, hAOAF, hBOBF, hFone, hFzero⟩
  rcases hA.1 with ⟨θA, rA, _, _, hAeq⟩
  rcases hB.1 with ⟨θB, rB, _, _, hBeq⟩
  have hqaA : GKEK.Phase.mk qa 0 ∈ A := by
    rw [hAeq]
    exact componentAccessTerminalCenter_mem qa θA rA
  have hqbB : GKEK.Phase.mk qb 0 ∈ B := by
    rw [hBeq]
    exact componentAccessTerminalCenter_mem qb θB rB
  have hFqa : F (GKEK.Phase.mk qa 0) = 1 := hFone _ (hAOAF hqaA)
  have hFqb : F (GKEK.Phase.mk qb 0) = 0 := hFzero _ (hBOBF hqbB)
  have hIY2 : IY.2 = {y | G y < rstar} := congrArg Prod.snd hBridge
  have hGcont : Continuous G :=
    continuousOn_univ.mp (hGconv.continuousOn isOpen_univ)
  have hGle {y : EuclideanSpace ℝ (Fin (2 * d - 1))}
      (hy : y ∈ closure IY.2) : G y ≤ rstar := by
    apply closure_minimal ?_ (isClosed_le hGcont continuous_const) hy
    intro y hy
    rw [hIY2] at hy
    exact (show G y < rstar from hy).le
  have hCenterlineHeight {y : EuclideanSpace ℝ (Fin (2 * d - 1))}
      (hy : y ∈ closure IY.2) :
      Hstar ≤ GKEK.ham U (z + P (WithLp.toLp 2 (0, y))) := by
    have hGy0 : 0 ≤ G y := hGnonneg y
    have hGy := hGle hy
    have hrstar0 : rstar < r₀ := by nlinarith [hrstar, h4r]
    have hGyR₀ : G y < r₀ := lt_of_le_of_lt hGy hrstar0
    have hmod : omegaMod (G y) ≤ G y / 8 := by
      exact hωsmall (G y) ⟨hGy0, by nlinarith [hGy, hrstar]⟩
    have happrox := hsplit 0 y (by rw [hgzero]; exact hr₀) hGyR₀
    have hlower : Hstar + G y - omegaMod (G y) ≤
        GKEK.ham U (z + P (WithLp.toLp 2 (0, y))) := by
      rw [hgzero, hωzero] at happrox
      linarith [(abs_le.mp happrox).1]
    linarith [hmod, hGy0, hlower]
  have hPaths {σ : C(unitInterval, GKEK.Phase d)}
      (hσ0 : σ 0 = GKEK.Phase.mk qa 0)
      (hσ1 : σ 1 = GKEK.Phase.mk qb 0) :
      Hstar ≤ ⨆ t : unitInterval, GKEK.ham U (σ t) := by
    let σe : {σ : C(unitInterval, GKEK.Phase d) //
        σ 0 = GKEK.Phase.mk qa 0 ∧ σ 1 = GKEK.Phase.mk qb 0} := ⟨σ, hσ0, hσ1⟩
    obtain ⟨tmax, hmax⟩ :=
      (GKEK.Internal.Assembly.communicationHeight_path_maximum U
        (LocallyLipschitz.continuous hStanding.lip)
        (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)).1 σe
    have hBdd : BddAbove (Set.range fun t : unitInterval => GKEK.ham U (σ t)) := by
      refine ⟨GKEK.ham U (σ tmax), ?_⟩
      rintro y ⟨t, rfl⟩
      exact hmax t
    by_contra hnot
    have hsup : (⨆ t : unitInterval, GKEK.ham U (σ t)) < Hstar :=
      lt_of_not_ge hnot
    have hW : ∀ t : unitInterval,
        σ t ∈ {x | GKEK.ham U x < Hstar + rstar / 8} := by
      intro t
      change GKEK.ham U (σ t) < Hstar + rstar / 8
      exact lt_of_le_of_lt (le_ciSup hBdd t) (by linarith)
    have hFσcont : Continuous (fun t : unitInterval => F (σ t)) :=
      hFcont.continuousOn.comp_continuous σ.continuous (fun t => hW t)
    have hhalfRange : (1 / 2 : ℝ) ∈
        Set.Icc (F (σ 1)) (F (σ 0)) := by
      rw [hσ1, hσ0, hFqb, hFqa]
      norm_num
    obtain ⟨t, hFt⟩ :=
      (intermediate_value_univ (1 : unitInterval) 0 hFσcont) hhalfRange
    have hhalf : F (σ t) = 1 / 2 := hFt
    have hxW := hW t
    have hxN : σ t ∈ closure
        ((fun c : GKEK.Chart (2 * d - 1) => z + P c) ''
          ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2))) := by
      by_contra hxN
      have hxComp : σ t ∈ {x | GKEK.ham U x < Hstar + rstar / 8} \ closure
          ((fun c : GKEK.Chart (2 * d - 1) => z + P c) ''
            ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2))) := ⟨hxW, hxN⟩
      rcases hFcomponents (σ t) hxComp with ⟨hvals, _⟩
      let C := connectedComponentIn
        ({x | GKEK.ham U x < Hstar + rstar / 8} \ closure
          ((fun c : GKEK.Chart (2 * d - 1) => z + P c) ''
            ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2)))) (σ t)
      have hmem : σ t ∈ C := mem_connectedComponentIn hxComp
      by_cases hleft : (closure C ∩
          (GKEK.Internal.Assembly.ekSideSets U z n
            (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0) Hstar rstar
            ((fun c : GKEK.Chart (2 * d - 1) => z + P c) ''
              ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2))) φ₀).1).Nonempty
      · have hvalue := (hvals (σ t) hmem).1 hleft
        linarith
      · have hvalue := (hvals (σ t) hmem).2 hleft
        linarith
    obtain ⟨s, hs, y, hy, hrepr, hFvalue⟩ :=
      hFbridge (σ t) ⟨hxW, hxN⟩
    have hsZero : s = 0 := componentAccessCutoffHalfUnique
      hφleft hφright hφanti hφzero hscMinus hscPlus (hFvalue.symm.trans hhalf)
    have henergy := hCenterlineHeight hy
    have hrepr' := hrepr
    rw [hsZero] at hrepr'
    rw [← hrepr'] at henergy
    exact (not_lt_of_ge henergy) (lt_of_le_of_lt (le_ciSup hBdd t) hsup)
  have hUcont : Continuous U := LocallyLipschitz.continuous hStanding.lip
  obtain ⟨σ₀, hσ₀⟩ :=
    (GKEK.Internal.Assembly.communicationHeight_path_maximum U hUcont
      (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)).2.2.1
  have hcomm : Hstar ≤ sInf (Set.range fun σ :
      {σ : C(unitInterval, GKEK.Phase d) //
        σ 0 = GKEK.Phase.mk qa 0 ∧ σ 1 = GKEK.Phase.mk qb 0} =>
          ⨆ t : unitInterval, GKEK.ham U (σ.1 t)) := by
    apply le_csInf
    · exact ⟨⨆ t : unitInterval, GKEK.ham U (σ₀ t),
        ⟨⟨σ₀, hσ₀.1, hσ₀.2.1⟩, rfl⟩⟩
    · intro y hy
      rcases hy with ⟨σ, rfl⟩
      exact hPaths σ.2.1 σ.2.2
  exact ⟨hcomm, fun y hy => hCenterlineHeight hy⟩

set_option maxHeartbeats 800000 in
-- One fixed-scale application composes the separator, two arcs, and dependent tube data.
/-- The fixed profiles carry a shared access geometry at every sufficiently small bridge scale
(Lemma (cg:lem:component-access)). -/
theorem componentAccess {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hStanding : GKEK.Standing U qa qb)
    (lamA lamB : ℝ) (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lamA qa A)
    (hB : GKEK.IsTerminal U lamB qb B)
    (hTerminalPlacement : Disjoint (A ∪ B)
      (closure ((fun c : GKEK.Chart (2 * d - 1) => z + P c) ''
        ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2)))) ∧
      ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hstar - rstar)
    (r₀ : ℝ) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (omegaMod : ℝ → ℝ)
    (hγ : 0 < γ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource
      hd U γ qa qb z n E P Hstar a rstar r₀ IY g G omegaMod) :
    ∃ rSmall : ℝ, 0 < rSmall ∧ ∀ rtilde, 0 < rtilde → rtilde < rSmall →
      100 * rtilde < rstar → ∃ phi₀ : ℝ → ℝ, ∃ scMinus scPlus : ℝ,
        ∃ N : Set (GKEK.Phase d),
          GKEK.Internal.Diffusive.AccessGeometry U z P g G rtilde Hstar
            {s | g s < 4 * rtilde} {y | G y < rtilde} N A B phi₀ scMinus scPlus := by
  rcases hGeometry.profiles1 with ⟨hr₀, hgconv, hGconv, hgnonneg⟩
  rcases hGeometry.profiles2 with ⟨hGnonneg, hgzero, hGzero, hgbounded⟩
  rcases hGeometry.profiles3 with ⟨hGBounded, hHs, hωmono, hωnonneg⟩
  rcases hGeometry.profiles4 with ⟨hωzero, hωlimit, hsplit, hrstar⟩
  rcases hGeometry.profiles5 with ⟨h4r, hωsmall, hBridge, hGlobal⟩
  rcases hGlobal with ⟨_, _, hEndpoint, hComponents, _⟩
  have hHeight := componentAccessHeightLower hd U γ qa qb z n E P Hstar a rstar
    IY hStanding lamA lamB A B hA hB hTerminalPlacement r₀ g G omegaMod hγ hGeometry
  let lam : ℝ := Hstar - rstar / 2
  have hLevel : GKEK.IsLevel U qa qb lam := by
    refine ⟨?_, ?_⟩
    · change max (U qa) (U qb) < Hstar - rstar / 2
      linarith
    · rw [show lam = Hstar - rstar / 2 by rfl]
      linarith [hHeight.1]
  have henergyLevel : ∀ x ∈ A ∪ B, GKEK.ham U x ≤ lam := by
    intro x hx
    have hxenergy := hTerminalPlacement.2 x hx
    dsimp [lam]
    linarith
  have hAlevel := componentAccessTerminalAtLevel U qa lamA lam A hA
    (fun x hx => henergyLevel x (Or.inl hx))
  have hBlevel := componentAccessTerminalAtLevel U qb lamB lam B hB
    (fun x hx => henergyLevel x (Or.inr hx))
  have hAB : Disjoint A B :=
    (GKEK.Internal.Assembly.terminalDisjointness U qa qb hStanding lam hLevel B hBlevel
      ).2.2.2 A hAlevel |>.2.1
  rcases GKEK.Internal.Diffusive.smallBridgeClearance U γ hγ qa qb hStanding z n E P
      Hstar a rstar IY hd r₀ g G omegaMod hGeometry with
    ⟨δ₀, δ, hδ₀, hδ, hδδ₀, hδstar, sOldMinus, sOldPlus, hOldInterval,
      Ominus, Oplus, hOminus, hOplus, hOldFaceMinus, hOldFacePlus,
      hOminusLow, hOplusLow, hSmallBridge⟩
  let rSmall : ℝ := min rstar δ / 200
  have hrSmall : 0 < rSmall := by
    dsimp [rSmall]
    positivity
  refine ⟨rSmall, hrSmall, ?_⟩
  intro rtilde hrtilde hrtildeSmall h100
  have hscale : 0 < rtilde ∧ 100 * rtilde < min rstar δ := by
    refine ⟨hrtilde, ?_⟩
    have hrt : rtilde < min rstar δ / 200 := by simpa [rSmall] using hrtildeSmall
    nlinarith
  have hTerminalClear := GKEK.Internal.Diffusive.terminalClearance U z P g G
    rstar rtilde Hstar A B ⟨hrtilde, by nlinarith [hscale.2, min_le_left rstar δ]⟩
    (by simpa only [hBridge] using hTerminalPlacement.1) hTerminalPlacement.2
  obtain ⟨phi₀, scMinus, scPlus, hscMinus, hscPlus, hphiSmooth, hphiRange,
    hphiLeft, hphiRight, hphiInterval, hphiAnti, hphiZero, hphiDeriv⟩ :=
    componentAccessProfileCutoff z P r₀ rstar g G omegaMod
      hgconv hGconv hgnonneg hGnonneg hgzero hGzero hgbounded hGBounded
      hr₀ hrstar h4r hωsmall
  have hPhi : ContDiff ℝ ∞ phi₀ ∧ (∀ s, phi₀ s ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ s ∈ Set.Iic scMinus, phi₀ s = 1) ∧
      (∀ s ∈ Set.Ici scPlus, phi₀ s = 0) ∧
      {s | g s < rstar / 8} = Set.Ioo scMinus scPlus ∧
      StrictAntiOn phi₀ (Set.Ioo scMinus scPlus) ∧ phi₀ 0 = 1 / 2 ∧ deriv phi₀ 0 < 0 :=
    ⟨hphiSmooth, hphiRange, hphiLeft, hphiRight, hphiInterval, hphiAnti,
      hphiZero, hphiDeriv⟩
  let Nold : Set (GKEK.Phase d) :=
    (fun c => z + P c) '' ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2))
  have hNold : Nold = (fun c => z + P c) ''
      ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2)) := rfl
  have hIold : IY.1 = {s | g s < 4 * rstar} := congrArg Prod.fst hBridge
  obtain ⟨F, hFcont, hFrange, hFbridge, hFcomponents,
      ⟨OAF, OBF, hOAFopen, hOBFopen, hAOAF, hBOBF, hFone, hFzero⟩,
      beta, f0, zeta₀, hBetaCompact, hBetaSmooth, hBetaRange, hBetaTsW,
      hBetaOneOnSublevel, hProtected, hF0Compact, hF0Smooth, hF0Range,
      hBridgeOpen, hZetaEq, hZetaCompact, hZetaSmooth, hZetaRange,
      hZetaA, hZetaB, hZetaAB, hZetaBridge, hZetaGradient⟩ :=
    GKEK.Internal.Diffusive.compactSeparator hd U γ hγ qa qb z n E P Hstar a rstar
      IY hStanding lam hLevel A B hAlevel hBlevel hAB hTerminalPlacement
      r₀ g G omegaMod hGeometry phi₀ scMinus scPlus hPhi
  have hphiHalf : ∀ s, phi₀ s = 1 / 2 ↔ s = 0 := by
    intro s
    constructor
    · intro hs
      exact componentAccessCutoffHalfUnique hphiLeft hphiRight hphiAnti hphiZero
        hscMinus hscPlus hs
    · rintro rfl
      exact hphiZero
  have hgcont : Continuous g := continuousOn_univ.mp (hgconv.continuousOn isOpen_univ)
  have hζregularBridge := componentAccessSeparatorRegularOnBridge z P g IY Nold hNold
    phi₀ scMinus scPlus rstar hgzero hgcont hrstar hIold hphiDeriv hphiLeft hphiRight
    hphiAnti hphiZero hscMinus hscPlus zeta₀ hZetaSmooth hZetaBridge
  have hζlow : ∀ x, GKEK.ham U x ≤ Hstar + rstar / 16 → x ∉ Nold →
      (zeta₀ x = 0 ∨ zeta₀ x = 1) := by
    intro x hxenergy hxnotN
    have hxW : x ∈ {x | GKEK.ham U x < Hstar + rstar / 8} := by
      change GKEK.ham U x < Hstar + rstar / 8
      linarith [hrstar]
    have hFbinary : F x = 0 ∨ F x = 1 := by
      by_cases hxK : x ∈ closure Nold
      · obtain ⟨s, hs, y, hy, hrepr, hFx⟩ := hFbridge x ⟨hxW, hxK⟩
        have hgcont' : Continuous g := continuousOn_univ.mp (hgconv.continuousOn isOpen_univ)
        have hGcont' : Continuous G := continuousOn_univ.mp (hGconv.continuousOn isOpen_univ)
        have hgs : g s ≤ 4 * rstar := by
          apply closure_minimal ?_ (isClosed_le hgcont' continuous_const) hs
          rw [hIold]
          intro t ht
          exact (show g t < 4 * rstar from ht).le
        have hGy : G y ≤ rstar := by
          apply closure_minimal ?_ (isClosed_le hGcont' continuous_const) hy
          have hIY2 : IY.2 = {v | G v < rstar} := congrArg Prod.snd hBridge
          rw [hIY2]
          intro v hv
          exact (show G v < rstar from hv).le
        have hnotboth : ¬ (g s < 4 * rstar ∧ G y < rstar) := by
          rintro ⟨hgs, hGylt⟩
          apply hxnotN
          rw [hNold]
          have hgsI : s ∈ IY.1 := by rw [hIold]; exact hgs
          have hGyI : y ∈ IY.2 := by
            rw [congrArg Prod.snd hBridge]
            exact hGylt
          exact ⟨WithLp.toLp 2 (s, y),
            ⟨(s, y), ⟨hgsI, hGyI⟩, rfl⟩, hrepr.symm⟩
        have hgsCentral : ¬ g s < rstar / 8 := by
          intro hgsSmall
          have hgsBridge : g s < 4 * rstar := by nlinarith [hrstar, hgsSmall]
          have hGyLower : rstar ≤ G y := by
            by_contra h
            exact hnotboth ⟨hgsBridge, lt_of_not_ge h⟩
          have hgsNonneg : 0 ≤ g s := hgnonneg s
          have hGNonneg : 0 ≤ G y := hGnonneg y
          have hmodg : omegaMod (g s) ≤ g s / 8 := hωsmall (g s)
            ⟨hgsNonneg, by linarith [hgs, hrstar]⟩
          have hmodG : omegaMod (G y) ≤ G y / 8 := hωsmall (G y)
            ⟨hGNonneg, by linarith [hGy, hrstar]⟩
          have hsr₀ : g s < r₀ := lt_of_le_of_lt hgs (by nlinarith [hrstar, h4r])
          have hYr₀ : G y < r₀ := lt_of_le_of_lt hGy (by nlinarith [hrstar, h4r])
          have happrox := hsplit s y hsr₀ hYr₀
          have hlargeCoord : Hstar + 47 * rstar / 64 ≤
              GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) := by
            nlinarith [(abs_le.mp happrox).1, hmodg, hmodG, hgsSmall, hGyLower]
          have hlarge := hlargeCoord
          rw [← hrepr] at hlarge
          change GKEK.ham U x ≤ Hstar + rstar / 16 at hxenergy
          linarith [hlarge, hrstar]
        have hsnot : s ∉ Set.Ioo scMinus scPlus := by
          intro hsI
          have hgsSmall : g s < rstar / 8 := by
            rw [← hphiInterval] at hsI
            exact hsI
          exact hgsCentral hgsSmall
        have hsides : s ≤ scMinus ∨ scPlus ≤ s := by
          by_contra h
          push Not at h
          exact hsnot ⟨h.1, h.2⟩
        rcases hsides with hsleft | hsright
        · exact Or.inr (hFx.trans (hphiLeft s (Set.mem_Iic.mpr hsleft)))
        · exact Or.inl (hFx.trans (hphiRight s (Set.mem_Ici.mpr hsright)))
      · rcases hFcomponents x ⟨hxW, hxK⟩ with ⟨hvals, _⟩
        let C := connectedComponentIn
          ({x | GKEK.ham U x < Hstar + rstar / 8} \ closure Nold) x
        have hmem : x ∈ C := mem_connectedComponentIn ⟨hxW, hxK⟩
        by_cases hleft : (closure C ∩
            (GKEK.Internal.Assembly.ekSideSets U z n (GKEK.Phase.mk qa 0)
              (GKEK.Phase.mk qb 0) Hstar rstar Nold phi₀).1).Nonempty
        · exact Or.inr ((hvals x hmem).1 hleft)
        · exact Or.inl ((hvals x hmem).2 hleft)
    have hzetaEqx : zeta₀ x = F x := by
      rw [hZetaEq]
      simp [hxW, hBetaOneOnSublevel x hxenergy]
    rw [hzetaEqx]
    exact hFbinary
  have hregularInput : HasCompactSupport zeta₀ ∧ ContDiff ℝ ∞ zeta₀ ∧
      (∀ x, zeta₀ x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ A, zeta₀ x = 1) ∧ (∀ x ∈ B, zeta₀ x = 0) ∧
      (∃ OA OB : Set (GKEK.Phase d), IsOpen OA ∧ IsOpen OB ∧ A ⊆ OA ∧
        B ⊆ OB ∧ Disjoint OA OB ∧ (∀ x ∈ OA, zeta₀ x = 1) ∧
        (∀ x ∈ OB, zeta₀ x = 0)) ∧
      (∀ s ∈ IY.1, ∀ y ∈ IY.2,
        zeta₀ (z + P (WithLp.toLp 2 (s, y))) = phi₀ s) ∧
      (∀ s, phi₀ s = 1 / 2 ↔ s = 0) ∧
      (∀ y ∈ IY.2, Hstar ≤ GKEK.ham U (z + P (WithLp.toLp 2 (0, y)))) ∧
      (∀ x ∈ closure Nold, zeta₀ x = 1 / 2 → fderiv ℝ zeta₀ x ≠ 0) ∧
      (∀ x, GKEK.ham U x ≤ Hstar + rstar / 16 → x ∉ Nold →
        (zeta₀ x = 0 ∨ zeta₀ x = 1)) ∧
      tsupport (gradient zeta₀) \ Nold ⊆
        {x | Hstar + rstar / 16 ≤ GKEK.ham U x} := by
    refine ⟨hZetaCompact, hZetaSmooth, hZetaRange, hZetaA, hZetaB, hZetaAB,
      ?_, hphiHalf, ?_, hζregularBridge, hζlow, hZetaGradient⟩
    · intro s hs y hy
      have hpoint : z + P (WithLp.toLp 2 (s, y)) ∈
          (fun c => z + P c) '' ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2)) := by
        exact ⟨WithLp.toLp 2 (s, y), ⟨(s, y), ⟨hs, hy⟩, rfl⟩, rfl⟩
      have hbridge := hZetaBridge (z + P (WithLp.toLp 2 (s, y)))
        (subset_closure hpoint)
      rcases hbridge with ⟨s', hs', y', hy', hrepr, hval⟩
      have hpair := componentAccess_chartPairInjective z P hrepr
      calc
        zeta₀ (z + P (WithLp.toLp 2 (s, y))) = phi₀ s' := hval
        _ = phi₀ s := congrArg phi₀ hpair.1 |>.symm
    · intro y hy
      exact hHeight.2 y (subset_closure hy)
  rcases GKEK.Internal.Diffusive.regularHalfLevel hd U γ qa qb z n E P Hstar a rstar
      IY hStanding lamA lamB A B hA hB r₀ g G omegaMod hγ hGeometry zeta₀ phi₀
      IY.1 IY.2 Nold Ominus Oplus ⟨hNold, hIold, congrArg Prod.snd hBridge⟩
      sOldMinus sOldPlus δ₀ δ
      ⟨hδ₀, hδ, hδδ₀, hδstar, hOminus, hOplus, hOldFaceMinus, hOldFacePlus,
        hOminusLow, hOplusLow⟩ hregularInput with
    ⟨zeta, hzetaSmooth, hzetaCompact, hzetaRange, hzetaA, hzetaB, hzetaN, hzetaK,
      ⟨Obridge, Oprotected, hObridgeOpen, hOprotectedOpen, hNbridge, hKprotected,
        hZetaOnBridge, hZetaOnProtected⟩, hzetaGradient, hOminusHalf, hOplusHalf,
      hzetaRegular, hzetaHalfEnergy, hzetaAB⟩
  rcases hregularInput with
    ⟨hZeta0Compact, hZeta0Smooth, hZeta0Range, hZeta0A, hZeta0B,
      hZeta0AB, hZeta0Profile, hZeta0Half, hZeta0Center, hZeta0RegularBridge,
      hZeta0Low, hZeta0Gradient⟩
  have hrtstar : rtilde < rstar := by
    have hrt100 : rtilde < 100 * rtilde := by nlinarith [hrtilde]
    exact lt_trans hrt100 (lt_of_lt_of_le hscale.2 (min_le_left _ _))
  have h4rt : 4 * rtilde < r₀ := by nlinarith [h4r, hrtstar]
  have hωsmallT : ∀ t ∈ Set.Icc (0 : ℝ) (4 * rtilde), omegaMod t ≤ t / 8 := by
    intro t ht
    apply hωsmall t ⟨ht.1, le_trans ht.2 (by nlinarith [hrtstar])⟩
  obtain ⟨phiTilde, scMinusT, scPlusT, hscMinusT, hscPlusT, hphiTSmooth,
      hphiTRange, hphiTLeft, hphiTRight, hphiTInterval, hphiTAnti,
      hphiTZero, hphiTDeriv⟩ :=
    componentAccessProfileCutoff z P r₀ rtilde g G omegaMod hgconv hGconv
      hgnonneg hGnonneg hgzero hGzero hgbounded hGBounded hr₀ hrtilde h4rt hωsmallT
  have hphiTHalf : ∀ s, phiTilde s = 1 / 2 ↔ s = 0 := by
    intro s
    constructor
    · intro hs
      exact componentAccessCutoffHalfUnique hphiTLeft hphiTRight hphiTAnti
        hphiTZero hscMinusT hscPlusT hs
    · rintro rfl
      exact hphiTZero
  have hPhiSmall : ContDiff ℝ ∞ phi₀ ∧ ContDiff ℝ ∞ phiTilde ∧
      (∀ s, phi₀ s ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ s, phiTilde s ∈ Set.Icc (0 : ℝ) 1) ∧
      {s | g s < rtilde / 8} = Set.Ioo scMinusT scPlusT ∧
      (∀ s : ℝ, s ∈ Set.Iic scMinusT → phiTilde s = 1) ∧
      (∀ s : ℝ, s ∈ Set.Ici scPlusT → phiTilde s = 0) ∧
      phiTilde 0 = 1 / 2 ∧ deriv phiTilde 0 < 0 ∧
      (∀ s, phiTilde s = 1 / 2 ↔ s = 0) ∧
      StrictAntiOn phiTilde (Set.Ioo scMinusT scPlusT) ∧
      (∀ s ≤ scMinus, phi₀ s = 1) ∧ (∀ s ≥ scPlus, phi₀ s = 0) ∧
      (∀ s, phi₀ s = 1 / 2 ↔ s = 0) ∧ deriv phi₀ 0 < 0 := by
    refine ⟨hphiSmooth, hphiTSmooth, hphiRange, hphiTRange, hphiTInterval,
      hphiTLeft, hphiTRight, hphiTZero, hphiTDeriv, hphiTHalf, hphiTAnti,
      ?_, ?_, hphiHalf, hphiDeriv⟩
    · intro s hs
      exact hphiLeft s (Set.mem_Iic.mpr hs)
    · intro s hs
      exact hphiRight s (Set.mem_Ici.mpr hs)
  let Ntilde : Set (GKEK.Phase d) :=
    (fun c => z + P c) '' ((WithLp.toLp 2) ''
      ({s | g s < 4 * rtilde} ×ˢ {y | G y < rtilde}))
  have hNtilde : Ntilde = (fun c => z + P c) '' ((WithLp.toLp 2) ''
      ({s | g s < 4 * rtilde} ×ˢ {y | G y < rtilde})) := rfl
  obtain ⟨sMinus, sPlus, hsMinus, hsPlus, hgsMinus, hgsPlus, hItilde⟩ :=
    componentAccessScaleEndpoints z P r₀ rstar rtilde g G omegaMod
      hgconv hGconv hgnonneg hGnonneg hgzero hGzero hgbounded hGBounded
      hr₀ h4r hωsmall ⟨hrtilde, h100⟩
  have hEnds : {s | g s < 4 * rtilde} = Set.Ioo sMinus sPlus ∧
      {s | g s < 4 * rtilde} = {s | g s < 4 * rtilde} :=
    ⟨hItilde, rfl⟩
  have hOld : IY.1 = {s | g s < 4 * rstar} ∧
      IY.2 = {y | G y < rstar} ∧ Nold =
        (fun c => z + P c) '' ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2)) ∧
      Ntilde = (fun c => z + P c) '' ((WithLp.toLp 2) ''
        ({s | g s < 4 * rtilde} ×ˢ {y | G y < rtilde})) ∧
      {s | g s < rstar / 8} = Set.Ioo scMinus scPlus := by
    exact ⟨hIold, congrArg Prod.snd hBridge, hNold, hNtilde, hphiInterval⟩
  have hProfiles : ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ G ∧
      (∀ s, 0 ≤ g s) ∧ (∀ y, 0 ≤ G y) ∧ g 0 = 0 ∧ G 0 = 0 :=
    ⟨hgconv, hGconv, hgnonneg, hGnonneg, hgzero, hGzero⟩
  have hζoldC2 : ContDiff ℝ 2 zeta := hzetaSmooth.of_le (by norm_num)
  have hζoldProfile : ∀ s ∈ IY.1, ∀ y ∈ IY.2,
      zeta (z + P (WithLp.toLp 2 (s, y))) = phi₀ s := by
    intro s hs y hy
    have hpoint : z + P (WithLp.toLp 2 (s, y)) ∈ Nold := by
      rw [hNold]
      exact ⟨WithLp.toLp 2 (s, y), ⟨(s, y), ⟨hs, hy⟩, rfl⟩, rfl⟩
    calc
      zeta (z + P (WithLp.toLp 2 (s, y))) = zeta₀ (z + P (WithLp.toLp 2 (s, y))) :=
        (hzetaN _ (subset_closure hpoint))
      _ = phi₀ s := hZeta0Profile s hs y hy
  have hζSmallInput : HasCompactSupport zeta ∧ ContDiff ℝ 2 zeta ∧
      (∀ x, zeta x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ A, zeta x = 1) ∧ (∀ x ∈ B, zeta x = 0) ∧
      (∃ OA OB : Set (GKEK.Phase d), IsOpen OA ∧ IsOpen OB ∧ A ⊆ OA ∧
        B ⊆ OB ∧ Disjoint OA OB ∧ (∀ x ∈ OA, zeta x = 1) ∧
        (∀ x ∈ OB, zeta x = 0)) ∧
      (∀ s ∈ IY.1, ∀ y ∈ IY.2,
        zeta (z + P (WithLp.toLp 2 (s, y))) = phi₀ s) ∧
      tsupport (gradient zeta) \ Nold ⊆
        {x | Hstar + rstar / 16 ≤ GKEK.ham U x} ∧
      (∀ x, zeta x = 1 / 2 → fderiv ℝ zeta x ≠ 0) := by
    exact ⟨hzetaCompact, hζoldC2, hzetaRange, hzetaA, hzetaB, hzetaAB,
      hζoldProfile, hzetaGradient, hzetaRegular⟩
  rcases GKEK.Internal.Diffusive.smallerSeparator hd U γ qa qb z n E P Hstar a rstar
      IY hStanding lam hLevel A B hAlevel hBlevel r₀ g G omegaMod hγ hGeometry
      rtilde IY.1 IY.2 Nold scMinus scPlus phi₀ phiTilde scMinusT scPlusT zeta
      Ntilde ⟨hrtilde, h100⟩ hTerminalPlacement hOld hProfiles
      (fun s y hgs hGy => hsplit s y (lt_trans hgs (by nlinarith [h4r]))
        (lt_trans hGy (by nlinarith [h4r, hrstar]))) hPhiSmall
      hζSmallInput with
    ⟨chi, hChiSmooth, hChiCompact, hChiSupport, hChiRange, hChiOne, hChiZero,
      zetaSmall, hZetaSmallCompact, hZetaSmallC2, hZetaSmallRange,
      hZetaSmallA, hZetaSmallB, hZetaSmallAB, hZetaSmallOldProfile,
      hZetaSmallOutsideOld, hZetaSmallOnBridge, hZetaSmallGradient,
      hZetaSmallRegular, hZetaSmallEnergy⟩
  have hHold : {s | g s < 4 * rstar} = Set.Ioo sOldMinus sOldPlus :=
    hIold.symm.trans hOldInterval
  have hOldBounds := GKEK.Internal.Diffusive.accessAxisProfileBounds
    (R := 4 * rstar) (r := 4 * rtilde) hgconv hgzero
    (by nlinarith [hrtilde]) (by nlinarith [hrtstar]) hHold
    ⟨hsMinus, hsPlus, hgsMinus, hgsPlus⟩
  obtain ⟨alpha, beta, hAlphaSmooth, hBetaSmooth, hAlphaInj, hBetaInj,
      hAlphaReg, hBetaReg, hArcDisjoint, hAlphaAvoidSmall, hBetaAvoidSmall,
      tauMinus, tauPlus, kappaMinus, kappaPlus, hTauMinus, hTauMinusOne,
      hTauPlus, hTauPlusOne, hKappaMinus, hKappaPlus, hAlphaInitial,
      hBetaInitial, tOldMinus, tOldPlus, hTauOldMinus, hOldMinusOne,
      hTauOldPlus, hOldPlusOne, hAlphaOld, hBetaOld, hAlphaWide, hBetaWide,
      hAlphaZero, hBetaZero, hAlphaEnd, hBetaEnd, hAlphaEnergy, hBetaEnergy⟩ :=
    GKEK.Internal.Diffusive.simpleAccessArcs hd U γ qa qb z n E P Hstar a rstar
      IY hStanding lam hLevel A B hAlevel hBlevel hAB hTerminalPlacement
      r₀ g G omegaMod hγ hGeometry δ₀ δ Ominus Oplus sOldMinus sOldPlus
      ⟨hδ₀, hδ, hδδ₀, hδstar, hOminus, hOplus, hOldInterval,
        hOldFaceMinus, hOldFacePlus, hOminusLow, hOplusLow⟩
      rtilde sMinus sPlus hscale hProfiles
      ⟨hsMinus, hsPlus, hgsMinus, hgsPlus⟩
      (fun s y hgs hGy => hsplit s y (lt_trans hgs (by nlinarith [h4r]))
        (lt_trans hGy (by nlinarith [h4r, hrstar])))
  have hAlphaAxis : ∀ t ∈ Set.Icc (0 : ℝ) tauMinus,
      ∃ s, 4 * rtilde ≤ g s ∧ g s ≤ 4 * rstar ∧
        alpha t = z + P (WithLp.toLp 2 (s, 0)) := by
    intro t ht
    let s := sMinus - kappaMinus * t
    have hAlphaT := hAlphaInitial t ht
    have hsLe : s ≤ sMinus := by
      dsimp [s]
      exact sub_le_self _ (mul_nonneg hKappaMinus.le ht.1)
    have hsOld : sOldMinus < s := by
      by_contra hsnot
      have hcrossLe : (sMinus - sOldMinus) / kappaMinus ≤ t := by
        change ¬ sOldMinus < sMinus - kappaMinus * t at hsnot
        have hgap : 0 < sMinus - sOldMinus := sub_pos.mpr hOldBounds.1
        apply (div_le_iff₀ hKappaMinus).2
        nlinarith [hgap, hKappaMinus]
      let tc := (sMinus - sOldMinus) / kappaMinus
      have htcNonneg : 0 ≤ tc := by
        dsimp [tc]
        exact div_nonneg (sub_nonneg.mpr hOldBounds.1.le) hKappaMinus.le
      have htcLeTau : tc ≤ tauMinus := le_trans hcrossLe ht.2
      have htcIcc : tc ∈ Set.Icc (0 : ℝ) tauMinus := ⟨htcNonneg, htcLeTau⟩
      have htcEq : sMinus - kappaMinus * tc = sOldMinus := by
        dsimp [tc]
        field_simp [ne_of_gt hKappaMinus]
        ring
      have hAlphaCross : alpha tc =
          z + P (WithLp.toLp 2 (sOldMinus, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) := by
        rw [hAlphaInitial tc htcIcc, htcEq]
      have htc01 : tc ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨htcNonneg, le_of_lt (lt_of_le_of_lt htcLeTau hTauMinusOne)⟩
      have hOld01 : tOldMinus ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans hTauMinus.le hTauOldMinus.le, le_of_lt hOldMinusOne⟩
      have hsame : alpha tc = alpha tOldMinus := hAlphaCross.trans hAlphaOld.symm
      have hparam := hAlphaInj htc01 hOld01 hsame
      have htcOld : tc < tOldMinus := lt_of_le_of_lt htcLeTau hTauOldMinus
      exact (ne_of_lt htcOld) hparam
    have hqNonneg : 0 ≤ kappaMinus * t / (sMinus - sOldMinus) :=
      div_nonneg (mul_nonneg hKappaMinus.le ht.1) (sub_nonneg.mpr hOldBounds.1.le)
    have hqLe : kappaMinus * t / (sMinus - sOldMinus) ≤ 1 := by
      apply (div_le_one (sub_pos.mpr hOldBounds.1)).2
      change sOldMinus < sMinus - kappaMinus * t at hsOld
      linarith
    let q := kappaMinus * t / (sMinus - sOldMinus)
    have hq : q ∈ Set.Icc (0 : ℝ) 1 := ⟨by simpa [q] using hqNonneg, by simpa [q] using hqLe⟩
    have hsRep : s = sMinus + q * (sOldMinus - sMinus) := by
      dsimp [s, q]
      rw [div_eq_mul_inv]
      field_simp [ne_of_gt (sub_pos.mpr hOldBounds.1)]
      ring
    have hprofile := ((hOldBounds.2.2.1 q hq).2.2.1).2
    have hUpper : g s ≤ 4 * rstar := by
      rw [hsRep]
      exact hprofile
    have hLower : 4 * rtilde ≤ g s := by
      apply le_of_not_gt
      intro hlt
      have hsI : s ∈ Set.Ioo sMinus sPlus := by rw [← hItilde]; exact hlt
      exact (not_lt_of_ge hsLe) hsI.1
    exact ⟨s, hLower, hUpper, by simpa [s] using hAlphaT⟩
  have hBetaAxis : ∀ t ∈ Set.Icc (0 : ℝ) tauPlus,
      ∃ s, 4 * rtilde ≤ g s ∧ g s ≤ 4 * rstar ∧
        beta t = z + P (WithLp.toLp 2 (s, 0)) := by
    intro t ht
    let s := sPlus + kappaPlus * t
    have hBetaT := hBetaInitial t ht
    have hsGe : sPlus ≤ s := by dsimp [s]; nlinarith [hKappaPlus, ht.1]
    have hsOld : s < sOldPlus := by
      by_contra hsnot
      have hcrossLe : (sOldPlus - sPlus) / kappaPlus ≤ t := by
        change ¬ s < sOldPlus at hsnot
        have hgap : 0 < sOldPlus - sPlus := sub_pos.mpr hOldBounds.2.1
        apply (div_le_iff₀ hKappaPlus).2
        nlinarith [hgap, hKappaPlus]
      let tc := (sOldPlus - sPlus) / kappaPlus
      have htcNonneg : 0 ≤ tc := by
        dsimp [tc]
        exact div_nonneg (sub_nonneg.mpr hOldBounds.2.1.le) hKappaPlus.le
      have htcLeTau : tc ≤ tauPlus := le_trans hcrossLe ht.2
      have htcIcc : tc ∈ Set.Icc (0 : ℝ) tauPlus := ⟨htcNonneg, htcLeTau⟩
      have htcEq : sPlus + kappaPlus * tc = sOldPlus := by
        dsimp [tc]
        field_simp [ne_of_gt hKappaPlus]
        ring
      have hBetaCross : beta tc =
          z + P (WithLp.toLp 2 (sOldPlus, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) := by
        rw [hBetaInitial tc htcIcc, htcEq]
      have htc01 : tc ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨htcNonneg, le_of_lt (lt_of_le_of_lt htcLeTau hTauPlusOne)⟩
      have hOld01 : tOldPlus ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans hTauPlus.le hTauOldPlus.le, le_of_lt hOldPlusOne⟩
      have hsame : beta tc = beta tOldPlus := hBetaCross.trans hBetaOld.symm
      have hparam := hBetaInj htc01 hOld01 hsame
      have htcOld : tc < tOldPlus := lt_of_le_of_lt htcLeTau hTauOldPlus
      exact (ne_of_lt htcOld) hparam
    have hqNonneg : 0 ≤ kappaPlus * t / (sOldPlus - sPlus) :=
      div_nonneg (mul_nonneg hKappaPlus.le ht.1) (sub_nonneg.mpr hOldBounds.2.1.le)
    have hqLe : kappaPlus * t / (sOldPlus - sPlus) ≤ 1 := by
      apply (div_le_one (sub_pos.mpr hOldBounds.2.1)).2
      change sPlus + kappaPlus * t < sOldPlus at hsOld
      linarith
    let q := kappaPlus * t / (sOldPlus - sPlus)
    have hq : q ∈ Set.Icc (0 : ℝ) 1 := ⟨by simpa [q] using hqNonneg, by simpa [q] using hqLe⟩
    have hsRep : s = sPlus + q * (sOldPlus - sPlus) := by
      dsimp [s, q]
      rw [div_eq_mul_inv]
      field_simp [ne_of_gt (sub_pos.mpr hOldBounds.2.1)]
    have hprofile := ((hOldBounds.2.2.1 q hq).2.2.2).2
    have hUpper : g s ≤ 4 * rstar := by
      rw [hsRep]
      exact hprofile
    have hLower : 4 * rtilde ≤ g s := by
      apply le_of_not_gt
      intro hlt
      have hsI : s ∈ Set.Ioo sMinus sPlus := by rw [← hItilde]; exact hlt
      exact (not_lt_of_ge hsGe) hsI.2
    exact ⟨s, hLower, hUpper, by simpa [s] using hBetaT⟩
  have hArcs : ContDiff ℝ ∞ alpha ∧ ContDiff ℝ ∞ beta ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasFDerivWithinAt alpha (fderiv ℝ alpha t) (Set.Icc (0 : ℝ) 1) t ∧
          fderiv ℝ alpha t ≠ 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasFDerivWithinAt beta (fderiv ℝ beta t) (Set.Icc (0 : ℝ) 1) t ∧
          fderiv ℝ beta t ≠ 0) ∧ Set.InjOn alpha (Set.Icc (0 : ℝ) 1) ∧
      Set.InjOn beta (Set.Icc (0 : ℝ) 1) ∧ Disjoint (Set.range alpha) (Set.range beta) ∧
      alpha 0 = z + P (WithLp.toLp 2 (sMinus, 0)) ∧
      beta 0 = z + P (WithLp.toLp 2 (sPlus, 0)) ∧ alpha 1 ∈ interior A ∧
      beta 1 ∈ interior B ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) tauMinus,
        alpha t ∉ closure ((fun c => z + P c) '' ((WithLp.toLp 2) ''
          ({s | g s < 4 * rtilde} ×ˢ {y | G y < rtilde})))) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) tauPlus,
        beta t ∉ closure ((fun c => z + P c) '' ((WithLp.toLp 2) ''
          ({s | g s < 4 * rtilde} ×ˢ {y | G y < rtilde})))) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) tauMinus, GKEK.ham U (alpha t) ≤ Hstar - rtilde) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) tauPlus, GKEK.ham U (beta t) ≤ Hstar - rtilde) ∧
      (∀ t ∈ Set.Ioc tauMinus 1,
        alpha t ∉ closure ((fun c => z + P c) '' ((WithLp.toLp 2) ''
          ({s | 4 * rtilde ≤ g s ∧ g s ≤ 8 * rtilde} ×ˢ {y | G y ≤ rtilde}))) ∧
          GKEK.ham U (alpha t) < Hstar - δ) ∧
      (∀ t ∈ Set.Ioc tauPlus 1,
        beta t ∉ closure ((fun c => z + P c) '' ((WithLp.toLp 2) ''
          ({s | 4 * rtilde ≤ g s ∧ g s ≤ 8 * rtilde} ×ˢ {y | G y ≤ rtilde}))) ∧
          GKEK.ham U (beta t) < Hstar - δ) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) tauMinus, ∃ s, 4 * rtilde ≤ g s ∧
        g s ≤ 4 * rstar ∧ alpha t = z + P (WithLp.toLp 2 (s, 0))) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) tauPlus, ∃ s, 4 * rtilde ≤ g s ∧
        g s ≤ 4 * rstar ∧ beta t = z + P (WithLp.toLp 2 (s, 0))) ∧
      ∃ tOldMinus tOldPlus : ℝ,
        tauMinus < tOldMinus ∧ tOldMinus < 1 ∧ tauPlus < tOldPlus ∧
          tOldPlus < 1 ∧ alpha tOldMinus = z + P (WithLp.toLp 2 (sOldMinus, 0)) ∧
          beta tOldPlus = z + P (WithLp.toLp 2 (sOldPlus, 0)) := by
    refine ⟨hAlphaSmooth, hBetaSmooth, hAlphaReg, hBetaReg, hAlphaInj, hBetaInj,
      hArcDisjoint, ?_, ?_, hAlphaEnd, hBetaEnd, ?_, ?_, ?_, ?_, ?_, ?_, hAlphaAxis,
      hBetaAxis, ?_⟩
    · have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) tauMinus := ⟨le_rfl, hTauMinus.le⟩
      simpa using hAlphaInitial 0 h0
    · have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) tauPlus := ⟨le_rfl, hTauPlus.le⟩
      simpa using hBetaInitial 0 h0
    · intro t ht
      exact hAlphaAvoidSmall t ⟨ht.1, lt_trans ht.2 hTauMinusOne⟩
    · intro t ht
      exact hBetaAvoidSmall t ⟨ht.1, lt_trans ht.2 hTauPlusOne⟩
    · intro t ht
      exact hAlphaEnergy t ⟨ht.1, le_trans ht.2 (le_of_lt hTauMinusOne)⟩
    · intro t ht
      exact hBetaEnergy t ⟨ht.1, le_trans ht.2 (le_of_lt hTauPlusOne)⟩
    · intro t ht
      exact hAlphaWide t ht
    · intro t ht
      exact hBetaWide t ht
    · exact ⟨tOldMinus, tOldPlus, hTauOldMinus, hOldMinusOne,
        hTauOldPlus, hOldPlusOne, hAlphaOld, hBetaOld⟩
  have hTube := GKEK.Internal.Diffusive.componentAccessTube hd U γ qa qb z n E P
    Hstar a rstar IY hStanding lam hLevel A B hAlevel hBlevel r₀ g G omegaMod hγ
    hGeometry δ₀ δ Ominus Oplus sOldMinus sOldPlus
    ⟨hδ₀, hδ, hδδ₀, hδstar, hOminus, hOplus, hOldInterval,
      hOldFaceMinus, hOldFacePlus, hOminusLow, hOplusLow⟩
    rtilde hscale {s | g s < 4 * rtilde} {y | G y < rtilde} rfl rfl
    sMinus sPlus ⟨hItilde, rfl⟩ tauMinus tauPlus
    ⟨hTauMinus, hTauMinusOne, hTauPlus, hTauPlusOne⟩ alpha beta hArcs
  rcases hTube with ⟨tMinus, tPlus, htMinus, htPlus, Ψ, Ψinv, O, V,
    hOopen, hVopen, hTubeSubset, hMaps, hMapsInv, hInvLeft, hInvRight,
    hΨsmooth, hΨinvSmooth, hΨchart, hFaceMinus, hFacePlus, hCollarMinus,
    hCollarPlus⟩
  have hTerminalDisjoint : (A ∪ B) ∩ closure Ntilde = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false]
    constructor
    · rintro ⟨hx, hN⟩
      exact False.elim ((Set.disjoint_left.mp hTerminalClear.1) hx hN)
    · intro hx
      exact False.elim hx
  refine ⟨phiTilde, scMinusT, scPlusT, Ntilde, ?_⟩
  have hsOrder : sMinus < sPlus := lt_trans hsMinus hsPlus
  refine ⟨tMinus, sMinus, sPlus, tPlus, hrtilde, hHs, htMinus, hsOrder,
    htPlus, hItilde, rfl, rfl, hphiTInterval, hNtilde, hphiTSmooth,
    hphiTRange, ?_, ?_, hphiTAnti, hphiTZero, hphiTDeriv, hTerminalDisjoint,
    hTerminalClear.2, ?_⟩
  · intro s hs
    exact hphiTLeft s (Set.mem_Iic.mpr hs)
  · intro s hs
    exact hphiTRight s (Set.mem_Ici.mpr hs)
  · refine ⟨Ψ, Ψinv, O, V, zetaSmall, hZetaSmallAB, hOopen, hVopen,
      hTubeSubset, hMaps, hMapsInv, hInvLeft, hInvRight, hΨsmooth,
      hΨinvSmooth, hΨchart, hFaceMinus, hFacePlus, hCollarMinus,
      hCollarPlus, hZetaSmallCompact, hZetaSmallC2.contDiffOn,
      hZetaSmallRange, hZetaSmallOnBridge, hZetaSmallGradient,
      hZetaSmallRegular⟩

end GKEK.Internal.Diffusive

end
