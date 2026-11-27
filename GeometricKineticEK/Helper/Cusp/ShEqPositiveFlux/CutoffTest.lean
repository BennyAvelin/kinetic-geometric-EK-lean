/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import Mathlib.Analysis.Normed.Affine.Isometry
public import GeometricKineticEK.Helper.Cusp.Defs
public import GeometricKineticEK.Foundations.WeakSolutions

/-! # Compactly supported test for the positive cusp flux -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Laplacian

namespace GKEK.Internal.Cusp

-- Adapted from the checked private cutoff and chart calculations in
-- `ShEqPositiveFlux.lean`.
private theorem cuspPositiveFluxSmoothCutoff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Set E) (hK : IsCompact K) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      ∀ z, z ∈ K → ∀ᶠ w in 𝓝 z, χ w = 1 := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn continuous_norm.continuousOn
  let R : ℝ := |B| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hBnorm : ∀ z ∈ K, ‖z‖ ≤ B := by
    intro z hz
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)] using hB z hz
  have hsubset : Metric.closedBall (0 : E) R ⊆ Metric.ball 0 (R + 1) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    have hz' : ‖z‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz
    linarith
  obtain ⟨χ, hχdiff, -, hχsupport, hχone⟩ :=
    exists_contDiff_support_eq_eq_one_iff Metric.isOpen_ball Metric.isClosed_closedBall
      hsubset
  have hχsupportBound : Function.support χ ⊆ Metric.closedBall (0 : E) (R + 1) := by
    rw [hχsupport]
    exact Metric.ball_subset_closedBall
  have hχcompact : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E) (R + 1)) hχsupportBound
  refine ⟨χ, hχdiff, hχcompact, ?_⟩
  intro z hz
  have hzR : ‖z‖ ≤ |B| := (hBnorm z hz).trans (le_abs_self _)
  filter_upwards [Metric.ball_mem_nhds z (show (0 : ℝ) < 1 by norm_num)] with w hw
  have hw' : ‖w - z‖ < 1 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hwR : ‖w‖ ≤ R := by
    have htriangle : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
      calc
        ‖w‖ = ‖(w - z) + z‖ := by congr 1; abel
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
    dsimp [R]
    linarith
  have hwclosed : w ∈ Metric.closedBall (0 : E) R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hwR
  exact (hχone w).mp hwclosed

private noncomputable def cuspPositiveFluxCoordinatesHomeomorph {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) :
    Phase d ≃ₜ ℝ × (EuclideanSpace ℝ (Fin (d - 1)) ×
      (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let h₀ := WithLp.homeomorphProd 2 (Pos d) (Pos d)
  let h₁ := (Ψ.toHomeomorph).prodCongr Ψ.linearIsometryEquiv.toHomeomorph
  let h₂ := (WithLp.homeomorphProd 2 ℝ E).prodCongr
    (WithLp.homeomorphProd 2 ℝ E)
  exact h₀.trans (h₁.trans (h₂.trans (Homeomorph.prodAssoc ℝ E (ℝ × E))) )

private noncomputable def cuspPositiveFluxCoordinates {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) (x : Phase d) :
    ℝ × (EuclideanSpace ℝ (Fin (d - 1)) ×
      (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
  let q := WithLp.ofLp (Ψ x.q)
  let p := WithLp.ofLp (Ψ.linearIsometryEquiv x.p)
  (q.1, (q.2, (p.1, p.2)))

private theorem cuspPositiveFluxCoordinates_eq_homeomorph {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) (x : Phase d) :
    cuspPositiveFluxCoordinatesHomeomorph Ψ x = cuspPositiveFluxCoordinates Ψ x := by
  rfl

private theorem cuspPositiveFluxChartCoordinates {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (s : ℝ) (y : EuclideanSpace ℝ (Fin (d - 1)))
    (p₁ : ℝ) (p' : EuclideanSpace ℝ (Fin (d - 1))) :
    cuspPositiveFluxCoordinates Ψ (cuspChartPhase Ψ s y p₁ p') = (s, (y, (p₁, p'))) := by
  simp [cuspPositiveFluxCoordinates, cuspChartPhase, Phase.mk, Phase.q, Phase.p]
private theorem cuspPositiveFluxChartTest {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (χ : EuclideanSpace ℝ (Fin (d - 1)) ×
      (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    GKEK.IsPhaseTest (fun x => ψ (cuspPositiveFluxCoordinates Ψ x).1 *
      χ (cuspPositiveFluxCoordinates Ψ x).2) := by
  let H := cuspPositiveFluxCoordinatesHomeomorph Ψ
  let F : ℝ × (EuclideanSpace ℝ (Fin (d - 1)) ×
      (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) → ℝ := fun z => ψ z.1 * χ z.2
  have hF : ContDiff ℝ ∞ F := by
    exact (hψ.comp contDiff_fst).mul (hχ.comp contDiff_snd)
  have hFc : HasCompactSupport F := by
    apply HasCompactSupport.of_support_subset_isCompact
      (hψc.isCompact.prod hχc.isCompact)
    rintro ⟨s, z⟩ hs
    have hsψ : ψ s ≠ 0 := by
      intro hz
      exact hs (by simp [F, hz])
    have hzχ : χ z ≠ 0 := by
      intro hz
      exact hs (by simp [F, hz])
    exact ⟨subset_tsupport ψ (Function.mem_support.mpr hsψ),
      subset_tsupport χ (Function.mem_support.mpr hzχ)⟩
  have hH : ContDiff ℝ ∞ (H : Phase d →
      ℝ × (EuclideanSpace ℝ (Fin (d - 1)) ×
        (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) := by
    let E := EuclideanSpace ℝ (Fin (d - 1))
    have hΨ : ContDiff ℝ ∞ (Ψ : Pos d → Chart (d - 1)) := by
      exact (⟨Ψ, Ψ.continuous⟩ : Pos d →ᴬ[ℝ] Chart (d - 1)).contDiff
    have hL : ContDiff ℝ ∞ (Ψ.linearIsometryEquiv : Pos d → Chart (d - 1)) :=
      Ψ.linearIsometryEquiv.contDiff
    have hdecode : ContDiff ℝ ∞ (WithLp.ofLp : Chart (d - 1) → ℝ × E) :=
      WithLp.contDiff_ofLp
    have hphaseq : ContDiff ℝ ∞ (Phase.q : Phase d → Pos d) :=
      WithLp.contDiff_ofLp.fst
    have hphasep : ContDiff ℝ ∞ (Phase.p : Phase d → Pos d) :=
      WithLp.contDiff_ofLp.snd
    have hq : ContDiff ℝ ∞ (fun x : Phase d => (WithLp.ofLp (Ψ x.q) : ℝ × E)) :=
      hdecode.comp (hΨ.comp hphaseq)
    have hp : ContDiff ℝ ∞
        (fun x : Phase d => (WithLp.ofLp (Ψ.linearIsometryEquiv x.p) : ℝ × E)) :=
      hdecode.comp (hL.comp hphasep)
    have h₁ := hq.fst
    have h₂ := hq.snd.prodMk (hp.fst.prodMk hp.snd)
    have hExplicit := h₁.prodMk h₂
    convert hExplicit using 1
    funext x
    rfl
  have heq : (fun x => ψ (cuspPositiveFluxCoordinates Ψ x).1 *
      χ (cuspPositiveFluxCoordinates Ψ x).2) = F ∘ H := by
    funext x
    simp [F, H, cuspPositiveFluxCoordinates_eq_homeomorph]
  rw [heq]
  constructor
  · exact hF.comp hH
  · exact hFc.comp_homeomorph H

private noncomputable def cuspPositiveFluxLongCoordinate {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) (x : Phase d) : ℝ :=
  (cuspPositiveFluxCoordinates Ψ x).1

private noncomputable def cuspPositiveFluxMomentumLongCoordinate {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) (x : Phase d) : ℝ :=
  ((cuspPositiveFluxCoordinates Ψ x).2.2).1

private theorem cuspPositiveFluxLongCoordinate_add {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) (q v : Pos d) :
    (WithLp.ofLp (Ψ (q + v))).1 =
      (WithLp.ofLp (Ψ q)).1 + (WithLp.ofLp (Ψ.linearIsometryEquiv v)).1 := by
  have h := Ψ.map_vadd q v
  change (WithLp.ofLp (Ψ (q + v))).1 = _
  rw [show q + v = v +ᵥ q by simp [add_comm]]
  rw [h]
  simp [WithLp.ofLp_add, add_comm]

private theorem cuspPositiveFluxLaplacian_eventuallyConst {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {x c} (hf : f =ᶠ[𝓝 x] fun _ => c) :
    Laplacian.laplacian f x = 0 := by
  have hiter : iteratedFDeriv ℝ 2 f x = iteratedFDeriv ℝ 2 (fun _ : E => c) x := by
    have hx : f x = c := hf.self_of_nhds
    have h' : f =ᶠ[𝓝[Set.univ] x] fun _ => c := hf.filter_mono inf_le_left
    have h := h'.iteratedFDerivWithin_eq (𝕜 := ℝ) hx 2
    simpa [iteratedFDerivWithin_univ] using h
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis f]
  change (∑ i,
      (iteratedFDeriv ℝ 2 f x) ![(stdOrthonormalBasis ℝ E) i,
        (stdOrthonormalBasis ℝ E) i]) = 0
  rw [hiter]
  simp [iteratedFDeriv_const_of_ne (by norm_num : 2 ≠ 0)]
private theorem cuspPositiveFluxChartTestAdjoint {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ)
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (χ : EuclideanSpace ℝ (Fin (d - 1)) ×
      (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ)
    (x : Phase d) (hχone : ∀ᶠ z in 𝓝 (cuspPositiveFluxCoordinates Ψ x).2,
      χ z = 1) :
    GKEK.gibbsAdjointTestOperator .forward U γ ε
      (fun z => ψ (cuspPositiveFluxLongCoordinate Ψ z.2) *
        χ (cuspPositiveFluxCoordinates Ψ z.2).2) (0, x) =
      -cuspPositiveFluxMomentumLongCoordinate Ψ x *
        deriv ψ (cuspPositiveFluxLongCoordinate Ψ x) := by
  let s := cuspPositiveFluxLongCoordinate Ψ x
  let p₁ := cuspPositiveFluxMomentumLongCoordinate Ψ x
  let φ : Phase d → ℝ := fun y =>
    ψ (cuspPositiveFluxLongCoordinate Ψ y) * χ (cuspPositiveFluxCoordinates Ψ y).2
  let φ₀ : Phase d → ℝ := fun y => ψ (cuspPositiveFluxLongCoordinate Ψ y)
  let φq : Pos d → ℝ := fun q => φ (Phase.mk q x.p)
  let φq₀ : Pos d → ℝ := fun q => φ₀ (Phase.mk q x.p)
  let φp : Pos d → ℝ := fun p => φ (Phase.mk x.q p)
  have hcoordsCont : Continuous (cuspPositiveFluxCoordinates Ψ) := by
    convert (cuspPositiveFluxCoordinatesHomeomorph Ψ).continuous using 1
    funext y
    exact (cuspPositiveFluxCoordinates_eq_homeomorph Ψ y).symm
  have hmapq : Continuous (fun q : Pos d => Phase.mk q x.p) := by
    change Continuous (fun q : Pos d => WithLp.toLp 2 (q, x.p))
    exact (WithLp.prod_continuous_toLp 2 (Pos d) (Pos d)).comp
      (continuous_id.prodMk continuous_const)
  have hmapp : Continuous (fun p : Pos d => Phase.mk x.q p) := by
    change Continuous (fun p : Pos d => WithLp.toLp 2 (x.q, p))
    exact (WithLp.prod_continuous_toLp 2 (Pos d) (Pos d)).comp
      (continuous_const.prodMk continuous_id)
  have hcoordq : Continuous
      (fun q : Pos d => (cuspPositiveFluxCoordinates Ψ (Phase.mk q x.p)).2) :=
    continuous_snd.comp (hcoordsCont.comp hmapq)
  have hcoordp : Continuous
      (fun p : Pos d => (cuspPositiveFluxCoordinates Ψ (Phase.mk x.q p)).2) :=
    continuous_snd.comp (hcoordsCont.comp hmapp)
  have hχq : ∀ᶠ q in 𝓝 x.q,
      χ (cuspPositiveFluxCoordinates Ψ (Phase.mk q x.p)).2 = 1 :=
    hcoordq.continuousAt.tendsto.eventually hχone
  have hχp : ∀ᶠ p in 𝓝 x.p,
      χ (cuspPositiveFluxCoordinates Ψ (Phase.mk x.q p)).2 = 1 :=
    hcoordp.continuousAt.tendsto.eventually hχone
  have hφq : φq =ᶠ[𝓝 x.q] φq₀ := by
    filter_upwards [hχq] with q hq
    simp [φq, φq₀, φ, φ₀, hq]
  have hφp : φp =ᶠ[𝓝 x.p] fun _ => ψ s := by
    filter_upwards [hχp] with p hp
    have hlong : cuspPositiveFluxLongCoordinate Ψ (Phase.mk x.q p) = s := by
      simp [s, cuspPositiveFluxLongCoordinate, cuspPositiveFluxCoordinates,
        Phase.mk, Phase.q]
    simp [φp, φ, hp, hlong]
  have hqfun : ContDiff ℝ ∞ φq₀ := by
    have hΨ : ContDiff ℝ ∞ (Ψ : Pos d → Chart (d - 1)) := by
      exact (⟨Ψ, Ψ.continuous⟩ : Pos d →ᴬ[ℝ] Chart (d - 1)).contDiff
    have hlong : ContDiff ℝ ∞ (fun q : Pos d => (WithLp.ofLp (Ψ q)).1) := by
      exact (WithLp.contDiff_ofLp.fst).comp hΨ
    change ContDiff ℝ ∞ (ψ ∘ fun q : Pos d => (WithLp.ofLp (Ψ q)).1)
    exact hψ.comp hlong
  have hψd : HasDerivAt ψ (deriv ψ s) s :=
    (hψ.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hsline (t : ℝ) :
      cuspPositiveFluxLongCoordinate Ψ (Phase.mk (x.q + t • x.p) x.p) = s + t * p₁ := by
    change (WithLp.ofLp (Ψ (x.q + t • x.p))).1 = s + t * p₁
    rw [cuspPositiveFluxLongCoordinate_add]
    have hscale : (WithLp.ofLp (Ψ.linearIsometryEquiv (t • x.p))).1 = t * p₁ := by
      simp [p₁, cuspPositiveFluxMomentumLongCoordinate, cuspPositiveFluxCoordinates,
        Phase.p, WithLp.ofLp_smul, smul_eq_mul]
    rw [hscale]
    rfl
  have hcurve : HasDerivAt (fun t : ℝ => s + t * p₁) p₁ 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).const_mul p₁
    have h' := h.const_add s
    simpa [mul_comm] using h'
  have hψd' : HasDerivAt ψ (deriv ψ s) (s + (0 : ℝ) * p₁) := by
    simpa using hψd
  have hψcurve := hψd'.comp 0 hcurve
  have hqdiff : DifferentiableAt ℝ φq₀ x.q :=
    (hqfun.differentiable (by norm_num)).differentiableAt
  have hline₀ := hqdiff.hasFDerivAt.hasLineDerivAt x.p
  have hline₀' : HasDerivAt (fun t : ℝ => φq₀ (x.q + t • x.p))
      (fderiv ℝ φq₀ x.q x.p) 0 := by
    simpa [HasLineDerivAt] using hline₀
  have hlineEq : (fun t : ℝ => φq₀ (x.q + t • x.p)) =
      (fun t => ψ (s + t * p₁)) := by
    funext t
    simp [φq₀, φ₀, hsline t]
  have hlineψ : HasDerivAt (fun t : ℝ => φq₀ (x.q + t • x.p))
      (deriv ψ s * p₁) 0 := by
    rw [hlineEq]
    exact hψcurve
  have hderiv : fderiv ℝ φq₀ x.q x.p = deriv ψ s * p₁ :=
    hline₀'.unique hlineψ
  have hqderiv : HasFDerivAt φq (fderiv ℝ φq₀ x.q) x.q := by
    exact hqdiff.hasFDerivAt.congr_of_eventuallyEq hφq
  have hgradq : gradient φq x.q = gradient φq₀ x.q := by
    apply (InnerProductSpace.toDual ℝ (Pos d)).injective
    rw [toDual_gradient, toDual_gradient]
    exact hqderiv.fderiv
  have hgradqPair : inner ℝ x.p (gradient φq x.q) = deriv ψ s * p₁ := by
    rw [hgradq, real_inner_comm, inner_gradient_left, hderiv]
  have hpconst : HasFDerivAt (fun _ : Pos d => ψ s)
      (0 : Pos d →L[ℝ] ℝ) x.p := by
    simpa using (hasFDerivAt_const (ψ s) x.p)
  have hpderiv : HasFDerivAt φp (0 : Pos d →L[ℝ] ℝ) x.p :=
    hpconst.congr_of_eventuallyEq hφp
  have hgradp : gradient φp x.p = 0 := by
    apply (InnerProductSpace.toDual ℝ (Pos d)).injective
    rw [toDual_gradient]
    simpa using hpderiv.fderiv
  have hlap : Laplacian.laplacian φp x.p = 0 :=
    cuspPositiveFluxLaplacian_eventuallyConst hφp
  unfold GKEK.gibbsAdjointTestOperator GKEK.adjOp
  change -inner ℝ x.p (gradient φq x.q) +
      inner ℝ (gradient U x.q - γ • x.p) (gradient φp x.p) +
        γ * ε * Laplacian.laplacian φp x.p = _
  rw [hgradqPair, hgradp, hlap]
  dsimp [s, p₁]
  simp
  ring

/-- A step in the proof of equation (sh:eq:positive-flux): a compactly supported chart test agrees
with the longitudinal test and has the claimed Gibbs-adjoint value on the fixed transverse compact
set and wherever the longitudinal test vanishes. -/
theorem cuspPositiveFluxCutoffTest {d : ℕ} (U : Pos d → ℝ)
    (_hUlip : LocallyLipschitz U) (γ ε ζ : ℝ) (_hγ : 0 < γ) (_hε : 0 < ε)
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (K : Set (EuclideanSpace ℝ (Fin (d - 1)) × ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (hK : IsCompact K) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψD : tsupport ψ ⊆ Ioi ζ) :
    ∃ Φ : Phase d → ℝ, GKEK.IsPhaseTest Φ ∧
      tsupport Φ ⊆ {x | ζ < (WithLp.ofLp (Ψ x.q)).1} ∧
      ∀ x, ((WithLp.ofLp (Ψ x.q)).2,
        (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1,
        (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).2) ∈ K ∨
        (WithLp.ofLp (Ψ x.q)).1 ∉ tsupport ψ →
          Φ x = ψ (WithLp.ofLp (Ψ x.q)).1 ∧
          GKEK.gibbsAdjointTestOperator .forward U γ ε (fun z => Φ z.2) (0, x) =
            -(WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1 *
              deriv ψ (WithLp.ofLp (Ψ x.q)).1 := by
  let χ : EuclideanSpace ℝ (Fin (d - 1)) ×
      (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ :=
    Classical.choose (cuspPositiveFluxSmoothCutoff K hK)
  have hχ := Classical.choose_spec (cuspPositiveFluxSmoothCutoff K hK)
  have hχdiff : ContDiff ℝ ∞ χ := hχ.1
  have hχcompact : HasCompactSupport χ := hχ.2.1
  have hχone : ∀ z, z ∈ K → ∀ᶠ w in 𝓝 z, χ w = 1 := hχ.2.2
  let Φ : Phase d → ℝ := fun x =>
    ψ (cuspPositiveFluxCoordinates Ψ x).1 * χ (cuspPositiveFluxCoordinates Ψ x).2
  have htest : GKEK.IsPhaseTest Φ := by
    simpa [Φ] using cuspPositiveFluxChartTest Ψ ψ hψ hψc χ hχdiff hχcompact
  have hcoordsContinuous : Continuous (cuspPositiveFluxCoordinates Ψ) := by
    convert (cuspPositiveFluxCoordinatesHomeomorph Ψ).continuous using 1
    funext x
    exact (cuspPositiveFluxCoordinates_eq_homeomorph Ψ x).symm
  have hlongContinuous : Continuous (fun x : Phase d =>
      (cuspPositiveFluxCoordinates Ψ x).1) := continuous_fst.comp hcoordsContinuous
  have hsupportLong : tsupport Φ ⊆
      (fun x : Phase d => (cuspPositiveFluxCoordinates Ψ x).1) ⁻¹' tsupport ψ := by
    calc
      tsupport Φ ⊆ tsupport (fun x : Phase d =>
          ψ (cuspPositiveFluxCoordinates Ψ x).1) := by
        simpa [Φ] using (tsupport_mul_subset_left
          (f := fun x : Phase d => ψ (cuspPositiveFluxCoordinates Ψ x).1)
          (g := fun x : Phase d => χ (cuspPositiveFluxCoordinates Ψ x).2))
      _ ⊆ (fun x : Phase d => (cuspPositiveFluxCoordinates Ψ x).1) ⁻¹' tsupport ψ :=
        tsupport_comp_subset_preimage ψ hlongContinuous
  have hsupportD : tsupport Φ ⊆ {x : Phase d |
      ζ < (WithLp.ofLp (Ψ x.q)).1} := by
    intro x hx
    have hxs : (cuspPositiveFluxCoordinates Ψ x).1 ∈ tsupport ψ := hsupportLong hx
    exact hψD hxs
  refine ⟨Φ, htest, hsupportD, ?_⟩
  intro x hx
  rcases hx with hxK | hxψ
  · let z := (cuspPositiveFluxCoordinates Ψ x).2
    have hχat : ∀ᶠ w in 𝓝 z, χ w = 1 := hχone z hxK
    have hχx : χ (cuspPositiveFluxCoordinates Ψ x).2 = 1 := hχat.self_of_nhds
    constructor
    · change ψ (WithLp.ofLp (Ψ x.q)).1 *
        χ (cuspPositiveFluxCoordinates Ψ x).2 = ψ (WithLp.ofLp (Ψ x.q)).1
      rw [hχx, mul_one]
    · have hformula := cuspPositiveFluxChartTestAdjoint U γ ε Ψ ψ hψ χ x hχat
      simpa [Φ, cuspPositiveFluxLongCoordinate, cuspPositiveFluxMomentumLongCoordinate,
        cuspPositiveFluxCoordinates] using hformula
  · let s := (cuspPositiveFluxCoordinates Ψ x).1
    let φq : Pos d → ℝ := fun q => Φ (Phase.mk q x.p)
    let φp : Pos d → ℝ := fun p => Φ (Phase.mk x.q p)
    have hψlocal : ψ =ᶠ[𝓝 s] fun _ => (0 : ℝ) :=
      notMem_tsupport_iff_eventuallyEq.mp hxψ
    have hψs : ψ s = 0 := hψlocal.self_of_nhds
    have hψderiv : deriv ψ s = 0 := deriv_of_notMem_tsupport hxψ
    have hΦlocal : Φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      have hlocal := hlongContinuous.continuousAt.tendsto.eventually hψlocal
      filter_upwards [hlocal] with y hy
      simp [Φ, hy]
    have hmapq : Continuous (fun q : Pos d => Phase.mk q x.p) := by
      change Continuous (fun q : Pos d => WithLp.toLp 2 (q, x.p))
      exact (WithLp.prod_continuous_toLp 2 (Pos d) (Pos d)).comp
        (continuous_id.prodMk continuous_const)
    have hmapp : Continuous (fun p : Pos d => Phase.mk x.q p) := by
      change Continuous (fun p : Pos d => WithLp.toLp 2 (x.q, p))
      exact (WithLp.prod_continuous_toLp 2 (Pos d) (Pos d)).comp
        (continuous_const.prodMk continuous_id)
    have hφqlocal : φq =ᶠ[𝓝 x.q] fun _ => (0 : ℝ) :=
      hΦlocal.comp_tendsto hmapq.continuousAt.tendsto
    have hφplocal : φp =ᶠ[𝓝 x.p] fun _ => (0 : ℝ) :=
      hΦlocal.comp_tendsto hmapp.continuousAt.tendsto
    have hgradq : gradient φq x.q = 0 := by
      rw [hφqlocal.gradient_eq]
      simp
    have hgradp : gradient φp x.p = 0 := by
      rw [hφplocal.gradient_eq]
      simp
    have hlap : Laplacian.laplacian φp x.p = 0 :=
      cuspPositiveFluxLaplacian_eventuallyConst hφplocal
    have hvalue : Φ x = ψ s := by
      simp [Φ, s, hψs]
    constructor
    · simpa [s, cuspPositiveFluxCoordinates] using hvalue
    · unfold GKEK.gibbsAdjointTestOperator GKEK.adjOp
      change -inner ℝ x.p (gradient φq x.q) +
          inner ℝ (gradient U x.q - γ • x.p) (gradient φp x.p) +
            γ * ε * Laplacian.laplacian φp x.p = _
      rw [hgradq, hgradp, hlap]
      have hs : s = (WithLp.ofLp (Ψ x.q)).1 := rfl
      rw [← hs, hψderiv]
      simp

end GKEK.Internal.Cusp

end
