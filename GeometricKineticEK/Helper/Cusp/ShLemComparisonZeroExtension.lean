/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.ShEqRenormalization
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.MeasureTheory.Function.UnifTight
import TauCeti.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # Positive-level truncation and zero extension -/

@[expose] public section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped Convolution ContDiff ENNReal Laplacian Topology

namespace GKEK.Internal.Cusp

/-- The zero extension step in the proof of Lemma (sh:lem:comparison); the fixed positive-level
truncation profile from the comparison proof. -/
noncomputable def cuspZeroExtensionTruncation (k : ℝ) : ℝ → ℝ :=
  fun t => ∫ s in k..t, Real.smoothTransition (s - k)

/-- The zero extension step in the proof of Lemma (sh:lem:comparison); the truncation profile is
smooth, convex, nondecreasing, zero through level `k`, and positive above it. -/
theorem cuspZeroExtensionTruncation_properties (k : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (cuspZeroExtensionTruncation k) ∧
      ConvexOn ℝ Set.univ (cuspZeroExtensionTruncation k) ∧
      MonotoneOn (cuspZeroExtensionTruncation k) Set.univ ∧
      (∀ t ≤ k, cuspZeroExtensionTruncation k t = 0) ∧
      (∀ t > k, 0 < cuspZeroExtensionTruncation k t) := by
  let g : ℝ → ℝ := fun s => Real.smoothTransition (s - k)
  let B : ℝ → ℝ := fun t => ∫ s in k..t, g s
  have hg : Continuous g := Real.smoothTransition.continuous.comp
    (continuous_id.sub continuous_const)
  have hBderiv (t : ℝ) : HasDerivAt B (Real.smoothTransition (t - k)) t := by
    exact intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable k t)
      (hg.aestronglyMeasurable.stronglyMeasurableAtFilter)
      (hg.continuousAt)
  have hBdiff : Differentiable ℝ B := fun t => (hBderiv t).differentiableAt
  have hBderiv_eq : deriv B = fun t => Real.smoothTransition (t - k) := by
    funext t
    exact (hBderiv t).deriv
  have hBcd : ContDiff ℝ (⊤ : ℕ∞) B := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨hBdiff, ?_⟩
    rw [hBderiv_eq]
    exact Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hBmono : Monotone B := by
    apply monotone_of_deriv_nonneg hBdiff
    intro t
    rw [hBderiv_eq]
    exact Real.smoothTransition.nonneg (t - k)
  have hBconv : ConvexOn ℝ Set.univ B := by
    exact Monotone.convexOn_univ_of_deriv hBdiff <| by
      rw [hBderiv_eq]
      exact Real.smoothTransition.monotone.comp fun x y hxy => sub_le_sub_right hxy k
  have hzero (t : ℝ) (ht : t ≤ k) : B t = 0 := by
    change (∫ s in k..t, g s) = 0
    rw [intervalIntegral.integral_of_ge ht]
    have hz : g =ᵐ[volume.restrict (Ioc t k)] (fun _ => 0) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs.2)
    rw [integral_congr_ae hz]
    simp
  have hpos (t : ℝ) (ht : t > k) : 0 < B t := by
    change 0 < ∫ s in k..t, g s
    apply intervalIntegral.integral_pos ht hg.continuousOn
    · intro s hs
      exact Real.smoothTransition.nonneg _
    · let s : ℝ := (k + t) / 2
      have hsk : k < s := by dsimp [s]; linarith
      have hst : s ≤ t := by dsimp [s]; linarith
      refine ⟨s, ⟨le_of_lt hsk, hst⟩, ?_⟩
      exact Real.smoothTransition.pos_of_pos (sub_pos.mpr hsk)
  change ContDiff ℝ (⊤ : ℕ∞) B ∧ ConvexOn ℝ Set.univ B ∧
    MonotoneOn B Set.univ ∧ (∀ t ≤ k, B t = 0) ∧ (∀ t > k, 0 < B t)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hBcd
  · exact hBconv
  · intro x hx y hy hxy
    change B x ≤ B y
    exact hBmono hxy
  · intro t ht
    exact hzero t ht
  · intro t ht
    exact hpos t ht

/-- The zero extension step in the proof of Lemma (sh:lem:comparison); the derivative of the fixed
truncation profile is the translated smooth transition. -/
private theorem cuspZeroExtensionTruncation_deriv (k : ℝ) :
    deriv (cuspZeroExtensionTruncation k) = fun t => Real.smoothTransition (t - k) := by
  funext t
  change deriv (fun t => ∫ s in k..t, Real.smoothTransition (s - k)) t = _
  have hcont : Continuous (fun s : ℝ => Real.smoothTransition (s - k)) :=
    Real.smoothTransition.continuous.comp (continuous_id.sub continuous_const)
  exact (intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable k t)
    (hcont.aestronglyMeasurable.stronglyMeasurableAtFilter)
    hcont.continuousAt).deriv

/-- The zero extension step in the proof of Lemma (sh:lem:comparison); both the first and second
derivatives of the truncation profile are nonnegative. -/
private theorem cuspZeroExtensionTruncation_derivs_nonneg (k t : ℝ) :
    0 ≤ deriv (cuspZeroExtensionTruncation k) t ∧
      0 ≤ deriv (deriv (cuspZeroExtensionTruncation k)) t := by
  have hfirst : 0 ≤ deriv (cuspZeroExtensionTruncation k) t := by
    rw [cuspZeroExtensionTruncation_deriv]
    exact Real.smoothTransition.nonneg (t - k)
  have hmono : Monotone (deriv (cuspZeroExtensionTruncation k)) := by
    rw [cuspZeroExtensionTruncation_deriv]
    exact Real.smoothTransition.monotone.comp fun x y hxy =>
      sub_le_sub_right hxy k
  exact ⟨hfirst, hmono.deriv_nonneg⟩

private theorem cuspZeroExtensionSmoothTransition_deriv_zero {t : ℝ} (ht : t ≤ 0) :
    deriv Real.smoothTransition t = 0 := by
  by_cases hzero : t = 0
  · subst t
    have hmin : IsLocalMin Real.smoothTransition 0 := by
      filter_upwards with x
      simpa using Real.smoothTransition.nonneg x
    have hsmooth : ContDiff ℝ 1 Real.smoothTransition :=
      Real.smoothTransition.contDiff.of_le
        (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    have hdiff : Differentiable ℝ Real.smoothTransition :=
      hsmooth.differentiable (by norm_num)
    have hderiv : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition 0) 0 := by
      exact (hdiff.differentiableAt).hasDerivAt
    have hzero' := hmin.hasDerivAt_eq_zero hderiv
    simpa using hzero'
  · have htlt : t < 0 := lt_of_le_of_ne ht hzero
    have heq : (fun x : ℝ => Real.smoothTransition x) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds htlt] with x hx
      exact Real.smoothTransition.zero_of_nonpos hx.le
    have hderiv : HasDerivAt Real.smoothTransition 0 t :=
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq
    simpa using hderiv.deriv

/-- The zero extension step in the proof of Lemma (sh:lem:comparison); the truncation's first two
derivatives vanish at and below the positive level. -/
private theorem cuspZeroExtensionTruncation_derivs_zero_of_le (k t : ℝ) (ht : t ≤ k) :
    deriv (cuspZeroExtensionTruncation k) t = 0 ∧
      deriv (deriv (cuspZeroExtensionTruncation k)) t = 0 := by
  have hfirst : deriv (cuspZeroExtensionTruncation k) t = 0 := by
    rw [cuspZeroExtensionTruncation_deriv]
    exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht)
  have hsecond : deriv (deriv (cuspZeroExtensionTruncation k)) t = 0 := by
    rw [cuspZeroExtensionTruncation_deriv]
    have hchain : HasDerivAt (fun s : ℝ => Real.smoothTransition (s - k))
        (deriv Real.smoothTransition (t - k)) t := by
      have hsmooth : ContDiff ℝ 1 Real.smoothTransition :=
        Real.smoothTransition.contDiff.of_le
          (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
      have hdiff : Differentiable ℝ Real.smoothTransition :=
        hsmooth.differentiable (by norm_num)
      have houter : HasDerivAt Real.smoothTransition
          (deriv Real.smoothTransition (t - k)) (t - k) := by
        exact (hdiff.differentiableAt).hasDerivAt
      have hh := houter.comp t ((hasDerivAt_id t).sub_const k)
      convert hh using 1 <;> simp [Function.comp_def]
    rw [hchain.deriv]
    exact cuspZeroExtensionSmoothTransition_deriv_zero (sub_nonpos.mpr ht)
  exact ⟨hfirst, hsecond⟩

/-- The zero extension step in the proof of Lemma (sh:lem:comparison); the source expression
produced by renormalization is nonnegative wherever the original source is nonnegative. -/
private theorem cuspZeroExtensionSource_nonneg {d : ℕ} {k γ ε : ℝ}
    {z f : Phase d → ℝ}
    {G : Phase d → Pos d} (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (x : Phase d)
    (hfx : 0 ≤ f x) :
    0 ≤ deriv (cuspZeroExtensionTruncation k) (z x) * f x +
      γ * ε * deriv (deriv (cuspZeroExtensionTruncation k)) (z x) * ‖G x‖ ^ 2 := by
  have hB' := (cuspZeroExtensionTruncation_derivs_nonneg k (z x)).1
  have hB'' := (cuspZeroExtensionTruncation_derivs_nonneg k (z x)).2
  have hnorm : 0 ≤ ‖G x‖ ^ 2 := sq_nonneg _
  positivity

/-- The zero extension step in the proof of Lemma (sh:lem:comparison); below the cutoff level both
the truncated function and its renormalized source vanish. -/
private theorem cuspZeroExtensionTruncation_source_eq_zero {d : ℕ} {k γ ε : ℝ}
    {z f : Phase d → ℝ}
    {G : Phase d → Pos d} (x : Phase d) (hx : z x ≤ k) :
    cuspZeroExtensionTruncation k (z x) = 0 ∧
      deriv (cuspZeroExtensionTruncation k) (z x) * f x +
        γ * ε * deriv (deriv (cuspZeroExtensionTruncation k)) (z x) * ‖G x‖ ^ 2 = 0 := by
  have hB := cuspZeroExtensionTruncation_properties k
  have hderivs := cuspZeroExtensionTruncation_derivs_zero_of_le k (z x) hx
  refine ⟨hB.2.2.2.1 (z x) hx, ?_⟩
  rw [hderivs.1, hderivs.2]
  ring

/-- The zero extension step in the proof of Lemma (sh:lem:comparison); on any compact longitudinal
subslab strictly above `ζ`, the closed positive superlevel set stays inside `Ω`. -/
private theorem cuspZeroExtensionPositiveLevelSetCompact {d : ℕ}
    (Ω V : Set (Phase d)) (hΩ : IsOpen Ω) (hK : IsCompact (closure Ω))
    (hclosure : closure Ω ⊆ V) (z : Phase d → ℝ) (hcont : ContinuousOn z V)
    (q : Phase d → ℝ) (hq : Continuous q) (ζ k : ℝ) (hk : 0 < k)
    (hboundary : ∀ x ∈ frontier Ω, ζ < q x → z x ≤ 0)
    (I : Set ℝ) (hI : IsCompact I) (hIζ : I ⊆ Ioi ζ) :
    IsCompact {x | x ∈ closure Ω ∧ q x ∈ I ∧ k ≤ z x} ∧
      {x | x ∈ closure Ω ∧ q x ∈ I ∧ k ≤ z x} ⊆ Ω := by
  have hqclosed : IsClosed (closure Ω ∩ q ⁻¹' I) :=
    hq.continuousOn.preimage_isClosed_of_isClosed hK.isClosed hI.isClosed
  have hzcont : ContinuousOn z (closure Ω) := hcont.mono hclosure
  have hzclosed : IsClosed (closure Ω ∩ z ⁻¹' Ici k) :=
    hzcont.preimage_isClosed_of_isClosed hK.isClosed isClosed_Ici
  have hclosed : IsClosed {x | x ∈ closure Ω ∧ q x ∈ I ∧ k ≤ z x} := by
    have haux : IsClosed ((closure Ω ∩ q ⁻¹' I) ∩ (closure Ω ∩ z ⁻¹' Ici k)) :=
      hqclosed.inter hzclosed
    convert haux using 1
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici]
    tauto
  have hcompact : IsCompact {x | x ∈ closure Ω ∧ q x ∈ I ∧ k ≤ z x} :=
    hK.of_isClosed_subset hclosed (by
      intro x hx
      exact hx.1)
  refine ⟨hcompact, ?_⟩
  intro x hx
  by_contra hxΩ
  have hxfront : x ∈ frontier Ω := by
    rw [hΩ.frontier_eq]
    exact ⟨hx.1, hxΩ⟩
  have hxq : ζ < q x := hIζ hx.2.1
  have hxz := hboundary x hxfront hxq
  linarith [hk, hx.2.2]

private theorem cuspZeroExtensionChartLongitudinalOpenMap {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) :
    IsOpenMap (fun x : Phase d => (WithLp.ofLp (Ψ x.q)).1) := by
  have hchart : IsOpenMap (fun c : Chart (d - 1) => (WithLp.ofLp c).1) := by
    change IsOpenMap ((fun c : ℝ × EuclideanSpace ℝ (Fin (d - 1)) => c.1) ∘
      (WithLp.ofLp : Chart (d - 1) → ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    exact isOpenMap_fst.comp
      (WithLp.homeomorphProd 2 ℝ (EuclideanSpace ℝ (Fin (d - 1)))).isOpenMap
  have hposition : IsOpenMap (fun q : Pos d => (WithLp.ofLp (Ψ q)).1) := by
    change IsOpenMap ((fun c : Chart (d - 1) => (WithLp.ofLp c).1) ∘ Ψ)
    exact hchart.comp Ψ.toHomeomorph.isOpenMap
  have hphase : IsOpenMap (Phase.q (d := d)) := by
    change IsOpenMap ((fun p : Pos d × Pos d => p.1) ∘
      (WithLp.ofLp : Phase d → Pos d × Pos d))
    exact isOpenMap_fst.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).isOpenMap
  change IsOpenMap ((fun q : Pos d => (WithLp.ofLp (Ψ q)).1) ∘ Phase.q)
  exact hposition.comp hphase

/-- The zero extension step in the proof of Lemma (sh:lem:comparison); on a compact longitudinal
subslab, all points where the truncation or its source can be nonzero have compact transverse
coordinates. -/
private theorem cuspZeroExtensionCommonSupport {d : ℕ} {E : Type*} [TopologicalSpace E]
    (Ω V : Set (Phase d)) (hΩ : IsOpen Ω) (hcompact : IsCompact (closure Ω))
    (hclosure : closure Ω ⊆ V) (z : Phase d → ℝ) (hcont : ContinuousOn z V)
    (q : Phase d → ℝ) (hq : Continuous q) (T : Phase d → E) (hT : Continuous T)
    (ζ k : ℝ) (hk : 0 < k) (hboundary : ∀ x ∈ frontier Ω, ζ < q x → z x ≤ 0)
    (I : Set ℝ) (hI : IsCompact I) (hIζ : I ⊆ Ioi ζ) :
    ∃ K : Set E, IsCompact K ∧ ∀ x, q x ∈ I → T x ∉ K →
      x ∈ Ω → z x ≤ k := by
  let A : Set (Phase d) := {x | x ∈ closure Ω ∧ q x ∈ I ∧ k ≤ z x}
  have hA := cuspZeroExtensionPositiveLevelSetCompact Ω V hΩ hcompact hclosure
    z hcont q hq ζ k hk hboundary I hI hIζ
  refine ⟨T '' A, hA.1.image hT, ?_⟩
  intro x hxI hxNot hxΩ
  by_contra hxk
  have hxk' : k ≤ z x := le_of_lt (lt_of_not_ge hxk)
  have hxA : x ∈ A := by
    exact ⟨subset_closure hxΩ, hxI, hxk'⟩
  exact hxNot ⟨x, hxA, rfl⟩

/-- The zero extension step in the proof of Lemma (sh:lem:comparison); the exit face has a uniform
collar where the fixed positive-level profile and source vanish. -/
private theorem cuspZeroExtensionExitCollar {d : ℕ}
    (Ω V : Set (Phase d)) (hΩ : IsOpen Ω) (hcompact : IsCompact (closure Ω))
    (hclosure : closure Ω ⊆ V) (z : Phase d → ℝ) (hcont : ContinuousOn z V)
    (q : Phase d → ℝ) (hq : Continuous q) (hqOpen : IsOpenMap q)
    (ζ δ k : ℝ) (hζδ : ζ < δ) (hk : 0 < k)
    (hboundary : ∀ x ∈ frontier Ω, ζ < q x → z x ≤ 0)
    (hupper : ∀ x ∈ closure Ω, q x ≤ δ) :
    ∃ ρ, 0 < ρ ∧ ∀ x, δ - ρ ≤ q x → x ∈ Ω → z x ≤ k := by
  let A : Set (Phase d) := {x | x ∈ closure Ω ∧ k ≤ z x}
  have hzcont : ContinuousOn z (closure Ω) := hcont.mono hclosure
  have hAclosed : IsClosed (closure Ω ∩ z ⁻¹' Ici k) :=
    hzcont.preimage_isClosed_of_isClosed hcompact.isClosed isClosed_Ici
  have hAcompact : IsCompact A := by
    apply hcompact.of_isClosed_subset hAclosed
    intro x hx
    exact hx.1
  have hAstrict (x : Phase d) (hx : x ∈ A) : q x < δ := by
    by_contra hnot
    have hqx : q x = δ := le_antisymm (hupper x hx.1) (le_of_not_gt hnot)
    by_cases hxΩ : x ∈ Ω
    · have hximage : δ ∈ q '' Ω := ⟨x, hxΩ, hqx⟩
      have himageOpen : IsOpen (q '' Ω) := hqOpen Ω hΩ
      have himageBound : q '' Ω ⊆ Iic δ := by
        rintro y ⟨y, hyΩ, rfl⟩
        exact hupper y (subset_closure hyΩ)
      have hxinterior : δ ∈ interior (q '' Ω) := by
        rw [himageOpen.interior_eq]
        exact hximage
      have hxinteriorBound : δ ∈ interior (Iic δ) := interior_mono himageBound hxinterior
      have : δ ∈ Iio δ := by simpa only [interior_Iic] using hxinteriorBound
      exact (lt_irrefl δ) this
    · have hxfront : x ∈ frontier Ω := by
        rw [hΩ.frontier_eq]
        exact ⟨hx.1, hxΩ⟩
      have hxz := hboundary x hxfront (by rw [hqx]; exact hζδ)
      linarith [hk, hx.2]
  by_cases hAne : A.Nonempty
  · obtain ⟨x₀, hx₀, hmax⟩ := hAcompact.exists_isMaxOn hAne hq.continuousOn
    refine ⟨(δ - q x₀) / 2, by linarith [hAstrict x₀ hx₀], ?_⟩
    intro x hxnear hxΩ
    by_contra hxk
    have hxA : x ∈ A := ⟨subset_closure hxΩ, le_of_lt (lt_of_not_ge hxk)⟩
    have hbound := (isMaxOn_iff.mp hmax) x hxA
    have hx₀lt := hAstrict x₀ hx₀
    linarith
  · refine ⟨1, by norm_num, ?_⟩
    intro x _ hxΩ
    by_contra hxk
    exact hAne ⟨x, subset_closure hxΩ, le_of_lt (lt_of_not_ge hxk)⟩

/-- The zero extension step in the proof of Lemma (sh:lem:comparison); the exit collar is a common
zero collar for the truncated function and its source inside `Ω`. -/
private theorem cuspZeroExtensionExitCollarVanishing {d : ℕ}
    (Ω V : Set (Phase d)) (hΩ : IsOpen Ω) (hcompact : IsCompact (closure Ω))
    (hclosure : closure Ω ⊆ V) (z : Phase d → ℝ) (hcont : ContinuousOn z V)
    (q : Phase d → ℝ) (hq : Continuous q) (hqOpen : IsOpenMap q)
    (ζ δ k : ℝ) (hζδ : ζ < δ) (hk : 0 < k)
    (hboundary : ∀ x ∈ frontier Ω, ζ < q x → z x ≤ 0)
    (hupper : ∀ x ∈ closure Ω, q x ≤ δ) {γ ε : ℝ} {f : Phase d → ℝ}
    {G : Phase d → Pos d} :
    ∃ ρ, 0 < ρ ∧ ∀ x, δ - ρ ≤ q x → x ∈ Ω →
      cuspZeroExtensionTruncation k (z x) = 0 ∧
        deriv (cuspZeroExtensionTruncation k) (z x) * f x +
          γ * ε * deriv (deriv (cuspZeroExtensionTruncation k)) (z x) * ‖G x‖ ^ 2 = 0 := by
  obtain ⟨ρ, hρ, hcollar⟩ := cuspZeroExtensionExitCollar Ω V hΩ hcompact hclosure
    z hcont q hq hqOpen ζ δ k hζδ hk hboundary hupper
  refine ⟨ρ, hρ, ?_⟩
  intro x hxq hxΩ
  exact cuspZeroExtensionTruncation_source_eq_zero x (hcollar x hxq hxΩ)

private theorem cuspZeroExtensionTargetExitCollar {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (Ω V : Set (Phase d)) (hΩ : IsOpen Ω) (hcompact : IsCompact (closure Ω))
    (hclosure : closure Ω ⊆ V) (ζ δ : ℝ) (hslab : ∀ x ∈ closure Ω,
      ζ ≤ (WithLp.ofLp (Ψ x.q)).1 ∧ (WithLp.ofLp (Ψ x.q)).1 ≤ δ ∧
        0 < (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1)
    (z : Phase d → ℝ) (hcont : ContinuousOn z V) (f : Phase d → ℝ)
    (G : Phase d → Pos d) (hboundary : ∀ x ∈ frontier Ω,
      ζ < (WithLp.ofLp (Ψ x.q)).1 → z x ≤ 0) (hζδ : ζ < δ) (k : ℝ) (hk : 0 < k)
    {γ ε : ℝ} :
    ∃ ρ, 0 < ρ ∧ ∀ x,
      δ - ρ ≤ (WithLp.ofLp (Ψ x.q)).1 → x ∈ Ω →
        cuspZeroExtensionTruncation k (z x) = 0 ∧
          deriv (cuspZeroExtensionTruncation k) (z x) * f x +
            γ * ε * deriv (deriv (cuspZeroExtensionTruncation k)) (z x) * ‖G x‖ ^ 2 = 0 := by
  let q : Phase d → ℝ := fun x => (WithLp.ofLp (Ψ x.q)).1
  have hq : Continuous q := by
    have hqphase : Continuous (Phase.q (d := d)) := WithLp.continuous_fst 2 _ _
    have hqchart : Continuous (fun c : Chart (d - 1) => (WithLp.ofLp c).1) :=
      WithLp.continuous_fst 2 _ _
    exact hqchart.comp (Ψ.continuous.comp hqphase)
  have hupper : ∀ x ∈ closure Ω, q x ≤ δ := by
    intro x hx
    exact (hslab x hx).2.1
  simpa [q] using cuspZeroExtensionExitCollarVanishing Ω V hΩ hcompact hclosure z hcont
    q hq (cuspZeroExtensionChartLongitudinalOpenMap Ψ) ζ δ k hζδ hk hboundary hupper

private theorem cuspZeroExtensionContinuousExtension {d : ℕ}
    (Ω V : Set (Phase d)) (hΩ : IsOpen Ω) (hV : IsOpen V)
    (hclosure : closure Ω ⊆ V) (z : Phase d → ℝ) (hcont : ContinuousOn z V)
    (q : Phase d → ℝ) (ζ k : ℝ) (hk : 0 < k)
    (hboundary : ∀ x ∈ frontier Ω, ζ < q x → z x ≤ 0) :
    ContinuousOn
      (Ω.indicator (fun x => cuspZeroExtensionTruncation k (z x)))
      {x | ζ < q x} := by
  classical
  intro x hx
  by_cases hxΩ : x ∈ Ω
  · have hxV : x ∈ V := hclosure (subset_closure hxΩ)
    have hzc : ContinuousAt z x := hcont.continuousAt (hV.mem_nhds hxV)
    have hBc : ContinuousAt (fun y => cuspZeroExtensionTruncation k (z y)) x :=
      (cuspZeroExtensionTruncation_properties k).1.continuous.continuousAt.comp hzc
    have hΩnhds : Ω ∈ 𝓝 x := hΩ.mem_nhds hxΩ
    have heq : Ω.indicator (fun y => cuspZeroExtensionTruncation k (z y)) =ᶠ[𝓝 x]
        fun y => cuspZeroExtensionTruncation k (z y) := by
      filter_upwards [hΩnhds] with y hy
      rw [Set.indicator_of_mem hy]
    exact (hBc.congr_of_eventuallyEq heq).continuousWithinAt
  · by_cases hxcl : x ∈ closure Ω
    · have hxfront : x ∈ frontier Ω := by
        rw [hΩ.frontier_eq]
        exact ⟨hxcl, hxΩ⟩
      have hxV : x ∈ V := hclosure hxcl
      have hxzk : z x < k := lt_of_le_of_lt (hboundary x hxfront hx) hk
      have hzc : ContinuousAt z x := hcont.continuousAt (hV.mem_nhds hxV)
      have hN : {y | z y < k} ∈ 𝓝 x :=
        hzc.preimage_mem_nhds (Iio_mem_nhds hxzk)
      have heq : Ω.indicator (fun y => cuspZeroExtensionTruncation k (z y)) =ᶠ[𝓝 x]
          fun _ => (0 : ℝ) := by
        filter_upwards [hN] with y hy
        by_cases hyΩ : y ∈ Ω
        · rw [Set.indicator_of_mem hyΩ]
          exact (cuspZeroExtensionTruncation_properties k).2.2.2.1
            (z y) (le_of_lt hy)
        · rw [Set.indicator_of_notMem hyΩ]
      exact (continuousAt_const.congr_of_eventuallyEq heq).continuousWithinAt
    · have hN : (closure Ω)ᶜ ∈ 𝓝 x :=
        isClosed_closure.isOpen_compl.mem_nhds hxcl
      have heq : Ω.indicator (fun y => cuspZeroExtensionTruncation k (z y)) =ᶠ[𝓝 x]
          fun _ => (0 : ℝ) := by
        filter_upwards [hN] with y hy
        have hyΩ : y ∉ Ω := fun hyΩ => hy (subset_closure hyΩ)
        rw [Set.indicator_of_notMem hyΩ]
      exact (continuousAt_const.congr_of_eventuallyEq heq).continuousWithinAt

private theorem cuspZeroExtensionLocallyIntegrableOfContinuous {d : ℕ}
    (W : Set (Phase d)) (hW : IsOpen W) {u : Phase d → ℝ}
    (hu : ContinuousOn u W) : LocallyIntegrableOn u W volume := by
  rw [locallyIntegrableOn_iff hW.isLocallyClosed]
  intro K hKW hK
  exact (hu.mono hKW).integrableOn_compact hK

private theorem cuspZeroExtensionSourceLocallyIntegrable {d : ℕ}
    (Ω V W : Set (Phase d)) (hΩ : IsOpen Ω) (hW : IsOpen W)
    (hcompact : IsCompact (closure Ω)) (hclosure : closure Ω ⊆ V)
    (z : Phase d → ℝ) (hcont : ContinuousOn z V) (q : Phase d → ℝ)
    (hq : Continuous q) (ζ k : ℝ) (hk : 0 < k)
    (hWsubset : W ⊆ {x | ζ < q x})
    (hboundary : ∀ x ∈ frontier Ω, ζ < q x → z x ≤ 0)
    {γ ε : ℝ} {f : Phase d → ℝ} {G : Phase d → Pos d}
    (hQloc : LocallyIntegrableOn
      (fun x => deriv (cuspZeroExtensionTruncation k) (z x) * f x +
        γ * ε * deriv (deriv (cuspZeroExtensionTruncation k)) (z x) * ‖G x‖ ^ 2)
      Ω volume) :
    LocallyIntegrableOn
      (Ω.indicator (fun x => deriv (cuspZeroExtensionTruncation k) (z x) * f x +
        γ * ε * deriv (deriv (cuspZeroExtensionTruncation k)) (z x) * ‖G x‖ ^ 2)) W volume := by
  let Q : Phase d → ℝ := fun x =>
    deriv (cuspZeroExtensionTruncation k) (z x) * f x +
      γ * ε * deriv (deriv (cuspZeroExtensionTruncation k)) (z x) * ‖G x‖ ^ 2
  have hQloc' : LocallyIntegrableOn Q Ω volume := hQloc
  rw [locallyIntegrableOn_iff hW.isLocallyClosed]
  intro K hKsub hK
  let I : Set ℝ := q '' K
  have hI : IsCompact I := hK.image hq
  have hIζ : I ⊆ Ioi ζ := by
    rintro y ⟨x, hxK, rfl⟩
    exact hWsubset (hKsub hxK)
  have hactive := cuspZeroExtensionPositiveLevelSetCompact Ω V hΩ hcompact hclosure
    z hcont q hq ζ k hk hboundary I hI hIζ
  let A : Set (Phase d) := {x | x ∈ closure Ω ∧ q x ∈ I ∧ k ≤ z x}
  have hAcompact : IsCompact A := by simpa [A] using hactive.1
  have hAΩ : A ⊆ Ω := by simpa [A] using hactive.2
  have hAint : Integrable (A.indicator Q) volume := by
    rw [integrable_indicator_iff hAcompact.measurableSet]
    exact (locallyIntegrableOn_iff hΩ.isLocallyClosed).mp hQloc'
      A hAΩ hAcompact
  have hAintK : Integrable (A.indicator Q) (volume.restrict K) :=
    hAint.mono_measure Measure.restrict_le_self
  have hEq : ∀ x ∈ K, Ω.indicator Q x = A.indicator Q x := by
    intro x hxK
    by_cases hxΩ : x ∈ Ω
    · have hxq : q x ∈ I := ⟨x, hxK, rfl⟩
      by_cases hxk : k ≤ z x
      · have hxA : x ∈ A := ⟨subset_closure hxΩ, hxq, hxk⟩
        rw [Set.indicator_of_mem hxΩ, Set.indicator_of_mem hxA]
      · have hxzk : z x ≤ k := le_of_not_ge hxk
        have hxQ : Q x = 0 := by
          have hz := cuspZeroExtensionTruncation_source_eq_zero
            (γ := γ) (ε := ε) (f := f) (G := G) x hxzk
          dsimp [Q] at hz ⊢
          exact hz.2
        rw [Set.indicator_of_mem hxΩ, Set.indicator_of_notMem (by
          intro hxA
          exact hxk hxA.2.2)]
        exact hxQ
    · rw [Set.indicator_of_notMem hxΩ, Set.indicator_of_notMem (by
        intro hxA
        exact hxΩ (hAΩ hxA))]
  have hEqAE : Ω.indicator Q =ᵐ[volume.restrict K] A.indicator Q :=
    ae_restrict_of_forall_mem hK.measurableSet hEq
  exact hAintK.congr hEqAE.symm

private theorem cuspZeroExtensionSourceNonnegOnRegion {d : ℕ}
    (Ω W : Set (Phase d)) (hΩ : IsOpen Ω) (γ ε : ℝ)
    (hγ : 0 ≤ γ) (hε : 0 ≤ ε) {k : ℝ} {z f : Phase d → ℝ}
    {G : Phase d → Pos d} (hfnn : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ f x) :
    ∀ᵐ x ∂(volume.restrict W),
      0 ≤ Ω.indicator (fun x => deriv (cuspZeroExtensionTruncation k) (z x) * f x +
        γ * ε * deriv (deriv (cuspZeroExtensionTruncation k)) (z x) * ‖G x‖ ^ 2) x := by
  let Q : Phase d → ℝ := fun x =>
    deriv (cuspZeroExtensionTruncation k) (z x) * f x +
      γ * ε * deriv (deriv (cuspZeroExtensionTruncation k)) (z x) * ‖G x‖ ^ 2
  have hfnn' : ∀ᵐ x ∂volume, x ∈ Ω → 0 ≤ f x :=
    (ae_restrict_iff' hΩ.measurableSet).mp hfnn
  have hnonneg : ∀ᵐ x ∂volume, 0 ≤ Ω.indicator Q x := by
    filter_upwards [hfnn'] with x hx
    by_cases hxΩ : x ∈ Ω
    · rw [Set.indicator_of_mem hxΩ]
      exact cuspZeroExtensionSource_nonneg hγ hε x (hx hxΩ)
    · rw [Set.indicator_of_notMem hxΩ]
  exact ae_restrict_of_ae hnonneg

private theorem cuspZeroExtensionSmoothCutoff {d : ℕ} {Ω : Set (Phase d)}
    (hΩ : IsOpen Ω) (K : Set (Phase d)) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ η : Phase d → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ Ω ∧ ∀ x ∈ K, η =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
  obtain ⟨r, hr, hrΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  let s : Set (Phase d) := Metric.thickening (r / 2) K
  let t : Set (Phase d) := Metric.cthickening (r / 4) K
  have hs : IsOpen s := Metric.isOpen_thickening
  have ht : IsClosed t := Metric.isClosed_cthickening
  have hts : t ⊆ s := by
    exact Metric.cthickening_subset_thickening' (by linarith) (by linarith) K
  obtain ⟨η, hη, hηrange, hηsupport, hηone⟩ :=
    exists_contDiff_support_eq_eq_one_iff hs ht hts
  have htsΩ : t ⊆ Ω := (Metric.cthickening_mono (by linarith : r / 4 ≤ r) K).trans hrΩ
  have hηzero : ∀ x ∉ Metric.cthickening r K, η x = 0 := by
    intro x hx
    have hxs : x ∉ Function.support η := by
      intro hxs
      have hx' : x ∈ s := by simpa [hηsupport] using hxs
      exact hx ((Metric.thickening_subset_cthickening_of_le
        (by linarith : r / 2 ≤ r) K) hx')
    simpa [Function.support] using hxs
  have hηcompact : HasCompactSupport η :=
    HasCompactSupport.intro' hK.cthickening Metric.isClosed_cthickening hηzero
  have hηtsupport : tsupport η ⊆ Metric.cthickening r K := by
    change closure (Function.support η) ⊆ Metric.cthickening r K
    rw [hηsupport]
    exact (closure_mono ((Metric.thickening_subset_cthickening_of_le
      (by linarith : r / 2 ≤ r) K))).trans Metric.isClosed_cthickening.closure_subset
  have hηtsΩ : tsupport η ⊆ Ω := hηtsupport.trans hrΩ
  refine ⟨η, hη, hηcompact, hηtsΩ, ?_⟩
  intro x hxK
  have hball : Metric.ball x (r / 4) ⊆ t := by
    intro y hy
    exact Metric.mem_cthickening_of_dist_le y x (r / 4) K hxK hy.le
  filter_upwards [Metric.ball_mem_nhds x (by positivity : 0 < r / 4)] with y hy
  exact (hηone y).mp (hball hy)

private theorem cuspZeroExtensionPhaseAdjointCongrAt {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (φ ψ : Phase d → ℝ) (x : Phase d)
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hEq : φ =ᶠ[𝓝 x] ψ) :
    GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x =
      GKEK.phaseLebesgueAdjointFor .forward U γ ε ψ x := by
  let Fq : Pos d → ℝ := fun q => φ (Phase.mk q x.p)
  let Fq' : Pos d → ℝ := fun q => ψ (Phase.mk q x.p)
  let Fp : Pos d → ℝ := fun p => φ (Phase.mk x.q p)
  let Fp' : Pos d → ℝ := fun p => ψ (Phase.mk x.q p)
  have hqmap : ContDiff ℝ ∞ (fun q : Pos d => Phase.mk q x.p) := by
    change ContDiff ℝ ∞ (fun q => WithLp.toLp 2 (q, x.p))
    exact WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const)
  have hpmap : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk x.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (x.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hqEq : Fq =ᶠ[𝓝 x.q] Fq' := hEq.comp_tendsto hqmap.continuous.continuousAt
  have hpEq : Fp =ᶠ[𝓝 x.p] Fp' := hEq.comp_tendsto hpmap.continuous.continuousAt
  have hFq : ContDiff ℝ ∞ Fq := hφ.comp hqmap
  have hFq' : ContDiff ℝ ∞ Fq' := hψ.comp hqmap
  have hFp : ContDiff ℝ ∞ Fp := hφ.comp hpmap
  have hFp' : ContDiff ℝ ∞ Fp' := hψ.comp hpmap
  have hqDeriv : fderiv ℝ Fq x.q = fderiv ℝ Fq' x.q := by
    have h₁ := (hFq'.differentiable (by simp) x.q).hasFDerivAt
    have h₂ := (hFq.differentiable (by simp) x.q).hasFDerivAt
    exact ((h₁.congr_of_eventuallyEq hqEq).unique h₂).symm
  have hpDeriv : fderiv ℝ Fp x.p = fderiv ℝ Fp' x.p := by
    have h₁ := (hFp'.differentiable (by simp) x.p).hasFDerivAt
    have h₂ := (hFp.differentiable (by simp) x.p).hasFDerivAt
    exact ((h₁.congr_of_eventuallyEq hpEq).unique h₂).symm
  have hgradQ : GKEK.gradQ (fun y : ℝ × Phase d => φ y.2) (0, x) =
      GKEK.gradQ (fun y : ℝ × Phase d => ψ y.2) (0, x) := by
    change gradient Fq x.q = gradient Fq' x.q
    unfold gradient
    rw [hqDeriv]
  have hgradP : GKEK.gradP (fun y : ℝ × Phase d => φ y.2) (0, x) =
      GKEK.gradP (fun y : ℝ × Phase d => ψ y.2) (0, x) := by
    change gradient Fp x.p = gradient Fp' x.p
    unfold gradient
    rw [hpDeriv]
  have hlap : GKEK.lapP (fun y : ℝ × Phase d => φ y.2) (0, x) =
      GKEK.lapP (fun y : ℝ × Phase d => ψ y.2) (0, x) := by
    change Δ Fp x.p = Δ Fp' x.p
    exact (InnerProductSpace.laplacian_congr_nhds hpEq).self_of_nhds
  simp [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
    GKEK.spatialLebesgueAdjoint, hgradQ, hgradP, hlap, hEq.self_of_nhds]

private theorem cuspZeroExtensionPhaseAdjointZeroOutsideTsupport {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (φ : Phase d → ℝ) (x : Phase d)
    (hφ : ContDiff ℝ ∞ φ) (hx : x ∉ tsupport φ) :
    GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x = 0 := by
  have hzero : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
    have hys : y ∉ Function.support φ := fun hys => hy (subset_tsupport φ hys)
    simp only [Function.support, Set.mem_ofPred_eq, ne_eq, not_not] at hys
    exact hys
  have hzeroCD : ContDiff ℝ ∞ (fun _ : Phase d => (0 : ℝ)) := contDiff_const
  rw [cuspZeroExtensionPhaseAdjointCongrAt U γ ε φ 0 x hφ hzeroCD hzero]
  simp [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
    GKEK.spatialLebesgueAdjoint, GKEK.gradQ, GKEK.gradP, GKEK.lapP]

private theorem cuspZeroExtensionSetIntegralEqOfZeroOff
    {α : Type*} [MeasurableSpace α] (μ : Measure α) {s t K : Set α}
    {g : α → ℝ} (hKs : K ⊆ s) (hKt : K ⊆ t)
    (hzero : ∀ x, x ∉ K → g x = 0) :
    (∫ x in s, g x ∂μ) = ∫ x in t, g x ∂μ := by
  have hs : (∫ x in s, g x ∂μ) = ∫ x in K, g x ∂μ := by
    calc
      (∫ x in s, g x ∂μ) = ∫ x, g x ∂(μ.restrict s) := rfl
      _ = ∫ x in K, g x ∂(μ.restrict s) :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero
          (μ := μ.restrict s) hzero).symm
      _ = ∫ x in K, g x ∂μ := by rw [Measure.restrict_restrict_of_subset hKs]
  have ht : (∫ x in t, g x ∂μ) = ∫ x in K, g x ∂μ := by
    calc
      (∫ x in t, g x ∂μ) = ∫ x, g x ∂(μ.restrict t) := rfl
      _ = ∫ x in K, g x ∂(μ.restrict t) :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero
          (μ := μ.restrict t) hzero).symm
      _ = ∫ x in K, g x ∂μ := by rw [Measure.restrict_restrict_of_subset hKt]
  exact hs.trans ht.symm

private theorem cuspZeroExtensionPhaseTestMul {d : ℕ} {a b : Phase d → ℝ}
    (ha : GKEK.IsPhaseTest a) (hb : GKEK.IsPhaseTest b) :
    GKEK.IsPhaseTest (fun x => a x * b x) := by
  refine ⟨ha.1.mul hb.1, ?_⟩
  exact ha.2.mul_right

private theorem cuspZeroExtensionMemLpBoundedCompAux {α : Type*}
    [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {u : α → ℝ}
    (hu : MemLp u 2 μ) {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    (hβb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv β x| ≤ C) :
    MemLp (fun x => β (u x)) 2 μ := by
  obtain ⟨C, hC, hCb⟩ := hβb
  let f : ℝ → ℝ := fun x => β x - β 0
  have hf : ContDiff ℝ 1 f := hβ.sub contDiff_const
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv (x : ℝ) : deriv f x = deriv β x := by simp [f]
  have hderivBound (x : ℝ) : ‖deriv f x‖₊ ≤ C.toNNReal := by
    rw [hderiv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
      Real.coe_toNNReal C hC]
    exact hCb x
  have hLip : LipschitzWith C.toNNReal f :=
    lipschitzWith_of_nnNorm_deriv_le (hf.differentiable one_ne_zero) hderivBound
  have hcomp : MemLp (fun x => f (u x)) 2 μ := hLip.comp_memLp hf0 hu
  have hconst : MemLp (fun _ : α => β 0) 2 μ := memLp_const _
  have hsum := hcomp.add hconst
  convert hsum using 1
  ext x
  simp [f]

private theorem cuspZeroExtensionMemLpScalarDerivMulAux {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {u g : α → ℝ}
    (hu : AEStronglyMeasurable u μ) (hg : MemLp g 2 μ) {β : ℝ → ℝ}
    (hβ : ContDiff ℝ 1 β)
    (hβb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv β x| ≤ C) :
    MemLp (fun x => deriv β (u x) * g x) 2 μ := by
  obtain ⟨C, hC, hCb⟩ := hβb
  have hc : AEStronglyMeasurable (fun x => deriv β (u x)) μ :=
    (hβ.continuous_deriv le_rfl).comp_aestronglyMeasurable hu
  refine hg.of_le_mul (c := C) (hc.mul hg.aestronglyMeasurable) ?_
  filter_upwards with x
  calc
    ‖deriv β (u x) * g x‖ = |deriv β (u x)| * ‖g x‖ := by
      rw [norm_mul, Real.norm_eq_abs]
    _ ≤ C * ‖g x‖ := mul_le_mul_of_nonneg_right (hCb (u x)) (norm_nonneg _)

set_option linter.style.haveILetI false in
/-- Directional weak chain rule from mollification and the weak-derivative limit theorem.
The proof uses the direct Tau Ceti convolution and weak-limit interfaces, specialized here to the
bounded-derivative scalar composition required by the fixed truncation profile. -/
private theorem cuspZeroExtensionWeakLineDerivBoundedComp {E : Type*}
    [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
    {u g : E → ℝ} {v : E}
    (hu : ∀ K : Set E, IsCompact K → K ⊆ (Ω : Set E) → MemLp u 2 (μ.restrict K))
    (hg : ∀ K : Set E, IsCompact K → K ⊆ (Ω : Set E) → MemLp g 2 (μ.restrict K))
    (hweak : TauCeti.HasWeakLineDerivOn μ Ω u g v) {β : ℝ → ℝ}
    (hβ : ContDiff ℝ 1 β)
    (hβb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv β x| ≤ C) :
    TauCeti.HasWeakLineDerivOn μ Ω (fun x => β (u x))
      (fun x => deriv β (u x) * g x) v := by
  have huLoc : LocallyIntegrableOn u (Ω : Set E) μ :=
    locallyIntegrableOn_iff_forall_isCompact_closure.2 fun V hVc hVΩ => by
      have hfinite : IsFiniteMeasure (μ.restrict (closure (V : Set E))) :=
        isFiniteMeasure_restrict.2 hVc.measure_lt_top.ne
      have hLp1 : MemLp u 1 (μ.restrict (closure (V : Set E))) :=
        (hu _ hVc hVΩ).mono_exponent one_le_two
      have hInt : IntegrableOn u (V : Set E) μ :=
        ((memLp_one_iff_integrable).1 hLp1).mono_measure
          (Measure.restrict_mono_set μ subset_closure)
      exact hInt.locallyIntegrableOn
  have hgLoc : LocallyIntegrableOn g (Ω : Set E) μ :=
    locallyIntegrableOn_iff_forall_isCompact_closure.2 fun V hVc hVΩ => by
      have hfinite : IsFiniteMeasure (μ.restrict (closure (V : Set E))) :=
        isFiniteMeasure_restrict.2 hVc.measure_lt_top.ne
      have hLp1 : MemLp g 1 (μ.restrict (closure (V : Set E))) :=
        (hg _ hVc hVΩ).mono_exponent one_le_two
      have hInt : IntegrableOn g (V : Set E) μ :=
        ((memLp_one_iff_integrable).1 hLp1).mono_measure
          (Measure.restrict_mono_set μ subset_closure)
      exact hInt.locallyIntegrableOn
  have hcompLp : ∀ K : Set E, IsCompact K → K ⊆ (Ω : Set E) →
      MemLp (fun x => β (u x)) 2 (μ.restrict K) := by
    intro K hK hKΩ
    haveI cuspZeroExtensionRestrictedFinite : IsFiniteMeasure (μ.restrict K) :=
      isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    exact cuspZeroExtensionMemLpBoundedCompAux (hu K hK hKΩ) hβ hβb
  have hgradLp : ∀ K : Set E, IsCompact K → K ⊆ (Ω : Set E) →
      MemLp (fun x => deriv β (u x) * g x) 2 (μ.restrict K) := by
    intro K hK hKΩ
    exact cuspZeroExtensionMemLpScalarDerivMulAux
      (hu K hK hKΩ).aestronglyMeasurable (hg K hK hKΩ) hβ hβb
  have hcompLoc : LocallyIntegrableOn (fun x => β (u x)) (Ω : Set E) μ :=
    locallyIntegrableOn_iff_forall_isCompact_closure.2 fun V hVc hVΩ => by
      have hfinite : IsFiniteMeasure (μ.restrict (closure (V : Set E))) :=
        isFiniteMeasure_restrict.2 hVc.measure_lt_top.ne
      have hLp1 := (hcompLp _ hVc hVΩ).mono_exponent one_le_two
      have hInt : IntegrableOn (fun x => β (u x)) (V : Set E) μ :=
        ((memLp_one_iff_integrable).1 hLp1).mono_measure
          (Measure.restrict_mono_set μ subset_closure)
      exact hInt.locallyIntegrableOn
  have hgradLoc : LocallyIntegrableOn
      (fun x => deriv β (u x) * g x) (Ω : Set E) μ :=
    locallyIntegrableOn_iff_forall_isCompact_closure.2 fun V hVc hVΩ => by
      have hfinite : IsFiniteMeasure (μ.restrict (closure (V : Set E))) :=
        isFiniteMeasure_restrict.2 hVc.measure_lt_top.ne
      have hLp1 := (hgradLp _ hVc hVΩ).mono_exponent one_le_two
      have hInt : IntegrableOn (fun x => deriv β (u x) * g x) (V : Set E) μ :=
        ((memLp_one_iff_integrable).1 hLp1).mono_measure
          (Measure.restrict_mono_set μ subset_closure)
      exact hInt.locallyIntegrableOn
  rw [TauCeti.hasWeakLineDerivOn_iff_forall_isCompact_closure]
  intro V hVc hVΩ
  let S : Set E := closure (V : Set E)
  obtain ⟨δ, hδ, hδΩ⟩ := hVc.exists_cthickening_subset_open Ω.isOpen hVΩ
  let O : Opens E := ⟨thickening δ S, isOpen_thickening⟩
  have hOc : (O : Set E) ⊆ cthickening δ S := thickening_subset_cthickening δ S
  have hOS : (O : Set E) ⊆ (Ω : Set E) := hOc.trans hδΩ
  have hSO : S ⊆ (O : Set E) := self_subset_thickening hδ S
  have hcompactO : IsCompact (cthickening δ S) := hVc.cthickening
  have huO : IntegrableOn u (O : Set E) μ :=
    (huLoc.integrableOn_compact_subset hδΩ hcompactO).mono_set hOc
  have hgO : IntegrableOn g (O : Set E) μ :=
    (hgLoc.integrableOn_compact_subset hδΩ hcompactO).mono_set hOc
  let uext : E → ℝ := (O : Set E).indicator u
  let gext : E → ℝ := (O : Set E).indicator g
  have huExt : Integrable uext μ := huO.integrable_indicator O.isOpen.measurableSet
  have hgExt : Integrable gext μ := hgO.integrable_indicator O.isOpen.measurableSet
  have hweakO : TauCeti.HasWeakLineDerivOn μ O uext gext v :=
    (hweak.mono (show O ≤ Ω from SetLike.coe_subset_coe.mpr hOS)).indicator
  obtain ⟨φ, hφ, hsupp⟩ := ContDiffBump.exists_seq_sub_tsupport_subset (μ := μ) hVc hSO
  let fn : ℕ → E → ℝ := fun n =>
    (φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] uext
  let gn : ℕ → E → ℝ := fun n =>
    (φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] gext
  have hfnSmooth (n : ℕ) : ContDiff ℝ ∞ (fn n) := by
    dsimp [fn]
    exact (φ n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (φ n).contDiff_normed huExt.locallyIntegrable
  have hgnSmooth (n : ℕ) : ContDiff ℝ ∞ (gn n) := by
    dsimp [gn]
    exact (φ n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (φ n).contDiff_normed hgExt.locallyIntegrable
  have hweakFn (n : ℕ) : TauCeti.HasWeakLineDerivOn μ V
      (fun x => β (fn n x)) (fun x => deriv β (fn n x) * gn n x) v := by
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt ?_ ?_ fun x hx => ?_
    · exact ((hβ.continuous.comp (hfnSmooth n).continuous).locallyIntegrable).locallyIntegrableOn
        (V : Set E)
    · exact ((((hβ.continuous_deriv le_rfl).comp (hfnSmooth n).continuous).mul
        (hgnSmooth n).continuous).locallyIntegrable).locallyIntegrableOn (V : Set E)
    · have hline := hweakO.hasLineDerivAt_convolution_right huExt.locallyIntegrable
        ((φ n).normed μ) (φ n).contDiff_normed (φ n).hasCompactSupport_normed x (hsupp n x hx)
      have hlineFn : HasLineDerivAt ℝ (fn n) (gn n x) x v := by
        simpa [fn, gn, convolution_flip] using hline
      have hfnDeriv : HasFDerivAt (fn n) (fderiv ℝ (fn n) x) x :=
        ((hfnSmooth n).differentiable (by simp) x).hasFDerivAt
      have hβDeriv : HasFDerivAt β (fderiv ℝ β (fn n x)) (fn n x) :=
        (hβ.differentiable one_ne_zero (fn n x)).hasFDerivAt
      have hdir : fderiv ℝ (fn n) x v = gn n x :=
        (hfnDeriv.hasLineDerivAt v).unique hlineFn
      have hchain := (hβDeriv.comp x hfnDeriv).hasLineDerivAt v
      convert hchain using 1
      · rfl
      · simp [ContinuousLinearMap.comp_apply, hdir]
        ring
  have hfnMem (n : ℕ) : MemLp (fn n) 1 μ := by
    apply memLp_one_iff_integrable.mpr
    simpa [fn] using (φ n).integrable_normed.integrable_convolution
      (ContinuousLinearMap.lsmul ℝ ℝ) huExt
  have hgnMem (n : ℕ) : MemLp (gn n) 1 μ := by
    apply memLp_one_iff_integrable.mpr
    simpa [gn] using (φ n).integrable_normed.integrable_convolution
      (ContinuousLinearMap.lsmul ℝ ℝ) hgExt
  have huExtMem : MemLp uext 1 μ := memLp_one_iff_integrable.mpr huExt
  have hgExtMem : MemLp gext 1 μ := memLp_one_iff_integrable.mpr hgExt
  have hfnConv : Tendsto (fun n => eLpNorm (fn n - uext) 1 μ) atTop (𝓝 0) := by
    simpa [fn] using TauCeti.tendsto_eLpNorm_normed_convolution_sub
      ENNReal.one_ne_top hφ huExtMem
  have hgnConv : Tendsto (fun n => eLpNorm (gn n - gext) 1 μ) atTop (𝓝 0) := by
    simpa [gn] using TauCeti.tendsto_eLpNorm_normed_convolution_sub
      ENNReal.one_ne_top hφ hgExtMem
  obtain ⟨C, hC, hCb⟩ := hβb
  let D : ℝ := C + 1
  have hD : 0 < D := by dsimp [D]; linarith
  let P : ℝ → ℝ := fun t => (β t - β 0) / D
  have hPcont : Continuous P := by
    dsimp [P]
    exact (hβ.continuous.sub continuous_const).div_const D
  let q : ℝ → ℝ := fun t => β t - β 0
  have hq : ContDiff ℝ 1 q := hβ.sub contDiff_const
  have hq0 : q 0 = 0 := by simp [q]
  have hqderiv (t : ℝ) : deriv q t = deriv β t := by simp [q]
  have hqderivBound (t : ℝ) : ‖deriv q t‖₊ ≤ C.toNNReal := by
    rw [hqderiv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
      Real.coe_toNNReal C hC]
    exact hCb t
  have hqLip : LipschitzWith C.toNNReal q :=
    lipschitzWith_of_nnNorm_deriv_le (hq.differentiable one_ne_zero) hqderivBound
  have hqNorm (t : ℝ) : ‖q t‖ ≤ C * ‖t‖ := by
    have ht := hqLip.norm_sub_le t 0
    simpa [q, hq0, Real.coe_toNNReal C hC] using ht
  have hPnorm (t : ℝ) : ‖P t‖ ≤ ‖t‖ := by
    dsimp [P]
    rw [abs_div, abs_of_pos hD]
    have hCD : C ≤ D := by dsimp [D]; linarith
    calc
      |β t - β 0| / D ≤ (D * |t|) / D := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hD)
        calc
          |β t - β 0| = ‖q t‖ := by simp [q, Real.norm_eq_abs]
          _ ≤ C * |t| := by simpa [Real.norm_eq_abs] using hqNorm t
          _ ≤ D * |t| := mul_le_mul_of_nonneg_right hCD (abs_nonneg t)
      _ = |t| := by field_simp [ne_of_gt hD]
  have hPconv : Tendsto
      (fun n => eLpNorm ((P ∘ fn n) - (P ∘ uext)) 1 μ) atTop (𝓝 0) :=
    MeasureTheory.tendsto_eLpNorm_comp_sub_comp_of_tendsto le_rfl ENNReal.one_ne_top
      hPcont hPnorm hfnMem huExtMem hfnConv
  have hvalEq (n : ℕ) :
      (fun x => β (fn n x) - β (uext x)) = D • ((P ∘ fn n) - (P ∘ uext)) := by
    funext x
    dsimp [P]
    field_simp [ne_of_gt hD]
    ring
  have hvalConvGlobal : Tendsto
      (fun n => eLpNorm (fun x => β (fn n x) - β (uext x)) 1 μ) atTop (𝓝 0) := by
    have hscaled : Tendsto
        (fun n => eLpNorm (D • ((P ∘ fn n) - (P ∘ uext))) 1 μ) atTop (𝓝 0) := by
      simpa [eLpNorm_const_smul] using
        ENNReal.Tendsto.const_mul (a := ‖D‖ₑ) hPconv (Or.inr eNorm_ne_top)
    simpa only [hvalEq] using hscaled
  have huExtEq (x : E) (hx : x ∈ (V : Set E)) : uext x = u x := by
    simp [uext, indicator_of_mem (hSO (subset_closure hx))]
  have hgExtEq (x : E) (hx : x ∈ (V : Set E)) : gext x = g x := by
    simp [gext, indicator_of_mem (hSO (subset_closure hx))]
  have hvalConvV : Tendsto
      (fun n => ∫⁻ x in (V : Set E), ‖β (fn n x) - β (u x)‖ₑ ∂μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvalConvGlobal
      (fun _ => zero_le) fun n => ?_
    calc
      ∫⁻ x in (V : Set E), ‖β (fn n x) - β (u x)‖ₑ ∂μ =
          ∫⁻ x in (V : Set E), ‖β (fn n x) - β (uext x)‖ₑ ∂μ := by
            apply setLIntegral_congr_fun V.isOpen.measurableSet
            intro x hx
            simp [huExtEq x hx]
      _ ≤ ∫⁻ x in (Set.univ : Set E), ‖β (fn n x) - β (uext x)‖ₑ ∂μ :=
        lintegral_mono_set (μ := μ) (s := (V : Set E)) (t := Set.univ)
          (f := fun x => ‖β (fn n x) - β (uext x)‖ₑ) (subset_univ _)
      _ = ∫⁻ x, ‖β (fn n x) - β (uext x)‖ₑ ∂μ := by simp
      _ ≤ eLpNorm (fun x => β (fn n x) - β (uext x)) 1 μ := lintegral_eNorm_le_eLpNorm_one
  have hgnConvV : Tendsto
      (fun n => ∫⁻ x in (V : Set E), ‖gn n x - g x‖ₑ ∂μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgnConv
      (fun _ => zero_le) fun n => ?_
    calc
      ∫⁻ x in (V : Set E), ‖gn n x - g x‖ₑ ∂μ =
          ∫⁻ x in (V : Set E), ‖gn n x - gext x‖ₑ ∂μ := by
            apply setLIntegral_congr_fun V.isOpen.measurableSet
            intro x hx
            simp [hgExtEq x hx]
      _ ≤ ∫⁻ x in (Set.univ : Set E), ‖gn n x - gext x‖ₑ ∂μ :=
        lintegral_mono_set (μ := μ) (s := (V : Set E)) (t := Set.univ)
          (f := fun x => ‖gn n x - gext x‖ₑ) (subset_univ _)
      _ = ∫⁻ x, ‖gn n x - gext x‖ₑ ∂μ := by simp
      _ ≤ eLpNorm (gn n - gext) 1 μ := lintegral_eNorm_le_eLpNorm_one
  have hfnMeasure : TendstoInMeasure μ fn atTop uext :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hfnConv
  obtain ⟨ns, hns, hnsAE⟩ := hfnMeasure.exists_seq_tendsto_ae
  have hnsAtTop : Tendsto ns atTop atTop := hns.tendsto_atTop
  have hfnAEV : ∀ᵐ x ∂(μ.restrict (V : Set E)),
      Tendsto (fun n => fn (ns n) x) atTop (𝓝 (u x)) := by
    filter_upwards [hnsAE.filter_mono ae_restrict_le,
      ae_restrict_mem V.isOpen.measurableSet] with x hx hxV
    rw [← huExtEq x hxV]
    exact hx
  have hcoeffLimit : ∀ᵐ x ∂(μ.restrict (V : Set E)),
      Tendsto (fun n => deriv β (fn (ns n) x)) atTop (𝓝 (deriv β (u x))) := by
    filter_upwards [hfnAEV] with x hx
    exact (Continuous.tendsto (hβ.continuous_deriv le_rfl) (u x)).comp hx
  have hcoeffMeas (n : ℕ) : AEStronglyMeasurable
      (fun x => deriv β (fn (ns n) x)) (μ.restrict (V : Set E)) := by
    have hmeas : AEStronglyMeasurable (fun x => deriv β (fn (ns n) x)) μ :=
      ((hβ.continuous_deriv le_rfl).comp (hfnSmooth (ns n)).continuous).aestronglyMeasurable
    exact hmeas.mono_measure Measure.restrict_le_self
  have hcoeffBound (n : ℕ) : ∀ᵐ x ∂(μ.restrict (V : Set E)),
      ‖deriv β (fn (ns n) x)‖₊ ≤ C.toNNReal := by
    filter_upwards with x
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal C hC]
    exact hCb _
  have hgV : IntegrableOn g (V : Set E) μ :=
    (hgLoc.integrableOn_compact_subset hVΩ hVc).mono_set subset_closure
  have hgVmeas : AEStronglyMeasurable g (μ.restrict (V : Set E)) := hgV.aestronglyMeasurable
  have hgVfinite : ∫⁻ x, ‖g x‖ₑ ∂(μ.restrict (V : Set E)) ≠ (∞ : ℝ≥0∞) :=
    ne_of_lt hgV.hasFiniteIntegral
  have hgnConvVSub : Tendsto
      (fun n => ∫⁻ x, ‖gn (ns n) x - g x‖ₑ ∂(μ.restrict (V : Set E))) atTop (𝓝 0) :=
    hgnConvV.comp hnsAtTop
  have hprodConv : Tendsto
      (fun n => ∫⁻ x in (V : Set E),
        ‖deriv β (fn (ns n) x) * gn (ns n) x - deriv β (u x) * g x‖ₑ ∂μ)
      atTop (𝓝 0) := by
    simpa [smul_eq_mul] using TauCeti.tendsto_lintegral_enorm_smul_sub
      (ν := μ.restrict (V : Set E)) (M := C.toNNReal) hcoeffMeas hgVmeas hcoeffBound
      hcoeffLimit hgVfinite hgnConvVSub
  have hweakSub (n : ℕ) : TauCeti.HasWeakLineDerivOn μ V
      (fun x => β (fn (ns n) x))
      (fun x => deriv β (fn (ns n) x) * gn (ns n) x) v := hweakFn (ns n)
  have hVΩ' : (V : Set E) ⊆ (Ω : Set E) := subset_closure.trans hVΩ
  exact TauCeti.hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub
    (hcompLoc.mono_set hVΩ') (hgradLoc.mono_set hVΩ') hweakSub
    (hvalConvV.comp hnsAtTop) hprodConv

private noncomputable def cuspZeroExtensionMomentumDirection {d : ℕ} (i : Fin d) : Phase d :=
  Phase.mk 0 (EuclideanSpace.single i 1)

private theorem cuspZeroExtensionMomentumPartialEqLineDeriv {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin d) (x : Phase d) :
    GKEK.phaseMomentumPartial φ i x =
      lineDeriv ℝ φ x (cuspZeroExtensionMomentumDirection i) := by
  let e : Pos d := EuclideanSpace.single i 1
  let pslice : Pos d → ℝ := fun p => φ (Phase.mk x.q p)
  have hslice : ContDiff ℝ ∞ pslice := by
    let L : Pos d →ₗ[ℝ] Phase d :=
      (WithLp.linearEquiv 2 ℝ (Pos d × Pos d)).symm.toLinearMap.comp
        (LinearMap.inr ℝ (Pos d) (Pos d))
    let f : Pos d → Phase d := fun p => Phase.mk x.q p
    have hmap (p : Pos d) : f p = L p + f 0 := by
      change WithLp.toLp 2 (x.q, p) =
        WithLp.toLp 2 (0, p) + WithLp.toLp 2 (x.q, 0)
      rw [← WithLp.toLp_add]
      congr 1
      ext <;> simp
    let A : Pos d →ᵃ[ℝ] Phase d := AffineMap.mk' f L 0 (by
      intro p
      simpa using hmap p)
    let Ac : Pos d →ᴬ[ℝ] Phase d := ⟨A, A.continuous_of_finiteDimensional⟩
    have hA : ContDiff ℝ ∞ (A : Pos d → Phase d) := Ac.contDiff
    simpa [Function.comp_def, A, f, pslice] using hφ.comp hA
  have hpd : DifferentiableAt ℝ pslice x.p :=
    (hslice.differentiable (by norm_num)).differentiableAt
  have hphase : DifferentiableAt ℝ φ x :=
    (hφ.differentiable (by norm_num)).differentiableAt
  have hcoord : HasDerivAt (fun t : ℝ => pslice (x.p + t • e))
      (fderiv ℝ pslice x.p e) 0 := by
    have hline : HasDerivAt (fun t : ℝ => x.p + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.p
    have hpd0 : HasFDerivAt pslice (fderiv ℝ pslice x.p)
        (x.p + (0 : ℝ) • e) := by simpa using hpd.hasFDerivAt
    simpa [Function.comp_def] using hpd0.comp_hasDerivAt 0 hline
  have hphaseLine : HasDerivAt (fun t : ℝ => φ (x + t • cuspZeroExtensionMomentumDirection i))
      (fderiv ℝ φ x (cuspZeroExtensionMomentumDirection i)) 0 :=
    hphase.hasFDerivAt.hasLineDerivAt (cuspZeroExtensionMomentumDirection i)
  have hphaseCoord (t : ℝ) :
      Phase.mk x.q (x.p + t • e) = x + t • cuspZeroExtensionMomentumDirection i := by
    apply WithLp.ofLp_injective (p := (2 : ℝ≥0∞))
    apply Prod.ext <;>
      simp [cuspZeroExtensionMomentumDirection, Phase.mk, Phase.q, Phase.p,
        WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hfun : (fun t : ℝ => pslice (x.p + t • e)) =
      (fun t => φ (x + t • cuspZeroExtensionMomentumDirection i)) := by
    funext t
    exact congrArg φ (hphaseCoord t)
  rw [GKEK.phaseMomentumPartial]
  change fderiv ℝ pslice x.p e =
    lineDeriv ℝ φ x (cuspZeroExtensionMomentumDirection i)
  rw [lineDeriv, ← hfun]
  exact hcoord.deriv.symm

private theorem cuspZeroExtensionMomentumPartialZeroOutside {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin d) (x : Phase d)
    (hx : x ∉ tsupport φ) : GKEK.phaseMomentumPartial φ i x = 0 := by
  let m : Pos d → Phase d := fun p => Phase.mk x.q p
  let f : Pos d → ℝ := fun p => φ (m p)
  have hmCD : ContDiff ℝ ∞ m := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (x.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hm : Continuous m := hmCD.continuous
  have heq : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hx
  have hfeq : f =ᶠ[𝓝 x.p] fun _ => (0 : ℝ) :=
    heq.comp_tendsto hm.continuousAt
  have hfd : fderiv ℝ f x.p = 0 := by
    have hf := (hφ.comp hmCD).differentiable (by norm_num) x.p |>.hasFDerivAt
    have hzero : HasFDerivAt (fun _ : Pos d => (0 : ℝ))
        (0 : Pos d →L[ℝ] ℝ) x.p := hasFDerivAt_const _ _
    exact (hf.congr_of_eventuallyEq hfeq.symm).unique hzero
  change fderiv ℝ f x.p (EuclideanSpace.single i 1) = 0
  rw [hfd]
  simp

private theorem cuspZeroExtensionLocallyIntegrableOfMemLpTwo {d : ℕ}
    {D : Set (Phase d)} (hD : IsOpen D) {g : Phase d → ℝ}
    (hg : GKEK.LocallyMemLpOn volume D g) : LocallyIntegrableOn g D volume := by
  rw [locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  have hfinite : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hLp1 : MemLp g 1 (volume.restrict K) :=
    (hg K hK hKD).mono_exponent one_le_two
  exact (memLp_one_iff_integrable).1 hLp1

private theorem cuspZeroExtensionMemLpIndicator {d : ℕ} {β : Type*}
    [NormedAddCommGroup β] [NormedSpace ℝ β]
    {Ω W V K : Set (Phase d)} (hK : IsClosed K)
    (hKW : W ∩ K ⊆ Ω) (hΩV : Ω ⊆ V)
    {f : Phase d → β} (hf : GKEK.LocallyMemLpOn volume V f)
    (hzero : ∀ x ∈ Ω, x ∉ K → f x = 0) :
    GKEK.LocallyMemLpOn volume W (Ω.indicator f) := by
  intro L hL hLW
  let S : Set (Phase d) := L ∩ K
  have hScompact : IsCompact S := hL.inter_right hK
  have hSL : S ⊆ L := inter_subset_left
  have hSV : S ⊆ V := fun x hx => hΩV (hKW ⟨hLW hx.1, hx.2⟩)
  have hSmeas : NullMeasurableSet S (volume.restrict L) := by
    exact hScompact.measurableSet.nullMeasurableSet
  have hbase : MemLp f (2 : ℝ≥0∞) ((volume.restrict L).restrict S) := by
    rw [Measure.restrict_restrict_of_subset hSL]
    exact hf S hScompact hSV
  have hSindicator : MemLp (S.indicator f) (2 : ℝ≥0∞) (volume.restrict L) :=
    (memLp_indicator_iff_restrict hSmeas).2 hbase
  have heq : Ω.indicator f =ᵐ[volume.restrict L] S.indicator f := by
    filter_upwards [ae_restrict_mem hL.measurableSet] with x hxL
    by_cases hxK : x ∈ K
    · have hxΩ : x ∈ Ω := hKW ⟨hLW hxL, hxK⟩
      simp [S, hxL, hxK, hxΩ]
    · by_cases hxΩ : x ∈ Ω
      · simp [S, hxL, hxK, hxΩ, hzero x hxΩ hxK]
      · simp [S, hxL, hxK, hxΩ]
  have hmeas : AEStronglyMeasurable (Ω.indicator f) (volume.restrict L) :=
    hSindicator.aestronglyMeasurable.congr heq.symm
  refine hSindicator.congr_norm hmeas ?_
  filter_upwards [heq] with x hx
  rw [← hx]

private theorem cuspZeroExtensionMomentumLine {d : ℕ} {D : Set (Phase d)}
    {u : Phase d → ℝ} {G : Phase d → Pos d} (hgrad : GKEK.HasWeakMomentumGradientOn D u G)
    (i : Fin d) : TauCeti.HasWeakLineDerivOn volume ⟨D, hgrad.1⟩ u
      (fun x => G x i) (cuspZeroExtensionMomentumDirection i) := by
  have huLoc := cuspZeroExtensionLocallyIntegrableOfMemLpTwo hgrad.1 hgrad.2.2.1
  have hcoordLp : GKEK.LocallyMemLpOn volume D (fun x => G x i) := by
    intro K hK hKD
    have hGK := hgrad.2.2.2.1 K hK hKD
    change MemLp (fun x => (EuclideanSpace.proj (𝕜 := ℝ) i) (G x))
      2 (volume.restrict K)
    exact hGK.continuousLinearMap_comp
      (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  have hgLoc := cuspZeroExtensionLocallyIntegrableOfMemLpTwo hgrad.1 hcoordLp
  apply (TauCeti.hasWeakLineDerivOn_iff huLoc hgLoc).2
  intro φ hφ hφcompact hφD
  have hpair := hgrad.2.2.2.2 φ ⟨hφ, hφcompact⟩ hφD i
  have hpartialZero (x : Phase d) (hx : x ∉ D) :
      GKEK.phaseMomentumPartial φ i x = 0 :=
    cuspZeroExtensionMomentumPartialZeroOutside φ hφ i x (fun h => hx (hφD h))
  have hphiZero (x : Phase d) (hx : x ∉ D) : φ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hφD h))
  have hleft := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
    (f := fun x => lineDeriv ℝ φ x (cuspZeroExtensionMomentumDirection i) * u x)
    (by intro x hx; rw [← cuspZeroExtensionMomentumPartialEqLineDeriv φ hφ i x,
      hpartialZero x hx]; simp)
  have hright := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
    (f := fun x => φ x * G x i) (by intro x hx; rw [hphiZero x hx]; simp)
  calc
    ∫ x, lineDeriv ℝ φ x (cuspZeroExtensionMomentumDirection i) * u x ∂volume =
        ∫ x in D, lineDeriv ℝ φ x (cuspZeroExtensionMomentumDirection i) * u x ∂volume :=
      hleft.symm
    _ = ∫ x in D, u x * GKEK.phaseMomentumPartial φ i x ∂volume := by
      apply setIntegral_congr_fun hgrad.1.measurableSet
      intro x _
      change lineDeriv ℝ φ x (cuspZeroExtensionMomentumDirection i) * u x =
        u x * GKEK.phaseMomentumPartial φ i x
      rw [← cuspZeroExtensionMomentumPartialEqLineDeriv φ hφ i x]
      ring
    _ = -∫ x in D, φ x * G x i ∂volume := by
      rw [hpair]
      congr 1
      apply setIntegral_congr_fun hgrad.1.measurableSet
      intro x _
      ring
    _ = -∫ x, φ x * G x i ∂volume := by rw [hright]

private theorem cuspZeroExtensionWeakGradientExtension {d : ℕ}
    {Ω W V K : Set (Phase d)} (hΩ : IsOpen Ω) (hW : IsOpen W)
    (hK : IsClosed K) (hKW : W ∩ K ⊆ Ω) (hΩV : Ω ⊆ V)
    {u : Phase d → ℝ} {G : Phase d → Pos d}
    (hgrad : GKEK.HasWeakMomentumGradientOn V u G)
    (hzero : ∀ x ∈ Ω, x ∉ K → u x = 0)
    (hGzero : ∀ x ∈ Ω, x ∉ K → G x = 0) :
    GKEK.HasWeakMomentumGradientOn W (Ω.indicator u) (Ω.indicator G) := by
  have hvalueLp := cuspZeroExtensionMemLpIndicator hK hKW hΩV hgrad.2.2.1 hzero
  have hgradientLp := cuspZeroExtensionMemLpIndicator hK hKW hΩV hgrad.2.2.2.1 hGzero
  have hGmeas : AEStronglyMeasurable (Ω.indicator G) (volume.restrict W) := by
    have hGΩ : AEStronglyMeasurable G (volume.restrict Ω) :=
      hgrad.2.1.mono_measure (Measure.restrict_mono_set volume hΩV)
    have hGambient : AEStronglyMeasurable (Ω.indicator G) volume :=
      (aestronglyMeasurable_indicator_iff hΩ.measurableSet).2 hGΩ
    exact hGambient.mono_measure Measure.restrict_le_self
  refine ⟨hW, hGmeas, hvalueLp, hgradientLp, ?_⟩
  intro φ hφ hφW i
  let Ωo : Opens (Phase d) := ⟨Ω, hΩ⟩
  let Wo : Opens (Phase d) := ⟨W, hW⟩
  let Vo : Opens (Phase d) := ⟨V, hgrad.1⟩
  have hlineV := cuspZeroExtensionMomentumLine hgrad i
  have hlineΩ := hlineV.mono (show Ωo ≤ Vo from hΩV)
  have hKW' : (Wo : Set (Phase d)) ∩ K ⊆ (Ωo : Set (Phase d)) := by
    simpa [Wo, Ωo] using hKW
  have hlineW' := hlineΩ.indicator_of_isClosed (V := Wo) hK hKW'
    (by
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hxΩ
      intro hxK
      exact hzero x hxΩ hxK)
    (by
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hxΩ
      intro hxK
      simpa using congrArg (fun g : Pos d => g i) (hGzero x hxΩ hxK))
  have hcoordInd : (fun x => (Ω.indicator G x) i) = Ω.indicator (fun x => G x i) := by
    funext x
    by_cases hx : x ∈ Ω <;> simp [hx]
  have hlineW : TauCeti.HasWeakLineDerivOn volume Wo (Ω.indicator u)
      (fun x => (Ω.indicator G x) i) (cuspZeroExtensionMomentumDirection i) := by
    simpa [Ωo, hcoordInd] using hlineW'
  have hpartialZero (x : Phase d) (hx : x ∉ W) :
      GKEK.phaseMomentumPartial φ i x = 0 :=
    cuspZeroExtensionMomentumPartialZeroOutside φ hφ.1 i x (fun h => hx (hφW h))
  have hphiZero (x : Phase d) (hx : x ∉ W) : φ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hφW h))
  have hleft := setIntegral_eq_integral_of_forall_compl_eq_zero (s := W)
    (μ := volume) (f := fun x => Ω.indicator u x * GKEK.phaseMomentumPartial φ i x)
    (by intro x hx; simp [hpartialZero x hx])
  have hright := setIntegral_eq_integral_of_forall_compl_eq_zero (s := W)
    (μ := volume) (f := fun x => φ x * (Ω.indicator G x) i)
    (by intro x hx; simp [hphiZero x hx])
  have hpair := hlineW.integral_lineDeriv_smul_eq_neg_integral_smul
    ⟨φ, hφ.1, hφ.2, hφW⟩
  calc
    ∫ x in W, Ω.indicator u x * GKEK.phaseMomentumPartial φ i x ∂volume =
        ∫ x, lineDeriv ℝ φ x (cuspZeroExtensionMomentumDirection i) *
          Ω.indicator u x ∂volume := by
      rw [hleft]
      apply integral_congr_ae
      filter_upwards with x
      rw [← cuspZeroExtensionMomentumPartialEqLineDeriv φ hφ.1 i x]
      ring
    _ = -∫ x, φ x * (Ω.indicator G x) i ∂volume := by
      simpa only [TestFunction.coe_mk, smul_eq_mul] using hpair
    _ = -∫ x in W, φ x * (Ω.indicator G x) i ∂volume := by rw [← hright]
    _ = -∫ x in W, (Ω.indicator G x) i * φ x ∂volume := by
      congr 1
      apply setIntegral_congr_fun hW.measurableSet
      intro x _
      ring

set_option maxHeartbeats 400000 in
-- The componentwise chain rule is proved by mollifying both the function and its weak derivative,
-- then passing the bounded-derivative composition and derivative products to the limit.
set_option linter.style.haveILetI false in
private theorem cuspZeroExtensionMomentumChainRule {d : ℕ}
    (V : Set (Phase d)) (hV : IsOpen V) (z : Phase d → ℝ) (G : Phase d → Pos d)
    (hgrad : GKEK.HasWeakMomentumGradientOn V z G)
    (hcont : ContinuousOn z V) (k : ℝ) :
    GKEK.HasWeakMomentumGradientOn V
      (fun x => cuspZeroExtensionTruncation k (z x))
      (fun x => deriv (cuspZeroExtensionTruncation k) (z x) • G x) := by
  let B : ℝ → ℝ := cuspZeroExtensionTruncation k
  have hBtop : ContDiff ℝ ∞ B := cuspZeroExtensionTruncation_properties k |>.1
  have hB1 : ContDiff ℝ 1 B := hBtop.of_le (by norm_num)
  have hBderiv : deriv B = fun t => Real.smoothTransition (t - k) :=
    cuspZeroExtensionTruncation_deriv k
  have hBderivBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |deriv B t| ≤ C := by
    refine ⟨1, by norm_num, fun t => ?_⟩
    rw [hBderiv, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  haveI cuspZeroExtensionPhaseVolumeHaar :
      (volume : Measure (Phase d)).IsAddHaarMeasure := by infer_instance
  have hu : ∀ K : Set (Phase d), IsCompact K → K ⊆ V →
      MemLp z 2 (volume.restrict K) := hgrad.2.2.1
  have hcoordLp (i : Fin d) : ∀ K : Set (Phase d), IsCompact K → K ⊆ V →
      MemLp (fun x => G x i) 2 (volume.restrict K) := by
    intro K hK hKV
    have hGK := hgrad.2.2.2.1 K hK hKV
    change MemLp (fun x => (EuclideanSpace.proj (𝕜 := ℝ) i) (G x))
      2 (volume.restrict K)
    exact hGK.continuousLinearMap_comp
      (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  have huLoc : LocallyIntegrableOn z V volume :=
    cuspZeroExtensionLocallyIntegrableOfMemLpTwo hV hu
  have hcoordLoc (i : Fin d) : LocallyIntegrableOn (fun x => G x i) V volume :=
    cuspZeroExtensionLocallyIntegrableOfMemLpTwo hV (hcoordLp i)
  have hweak (i : Fin d) : TauCeti.HasWeakLineDerivOn volume ⟨V, hV⟩ z
      (fun x => G x i) (cuspZeroExtensionMomentumDirection i) := by
    apply (TauCeti.hasWeakLineDerivOn_iff huLoc (hcoordLoc i)).2
    intro φ hφ hφcompact hφV
    let hφtest : GKEK.IsPhaseTest φ := ⟨hφ, hφcompact⟩
    have hpair := hgrad.2.2.2.2 φ hφtest hφV i
    have hpartialZero (x : Phase d) (hx : x ∉ V) :
        GKEK.phaseMomentumPartial φ i x = 0 :=
      cuspZeroExtensionMomentumPartialZeroOutside φ hφ i x (fun h => hx (hφV h))
    have hphiZero (x : Phase d) (hx : x ∉ V) : φ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (hφV h))
    have hleftzero (x : Phase d) (hx : x ∉ V) :
        lineDeriv ℝ φ x (cuspZeroExtensionMomentumDirection i) * z x = 0 := by
      rw [← cuspZeroExtensionMomentumPartialEqLineDeriv φ hφ i x, hpartialZero x hx]
      simp
    have hrightzero (x : Phase d) (hx : x ∉ V) : φ x * G x i = 0 := by
      rw [hphiZero x hx]
      simp
    have hleft := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) hleftzero
    have hright := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) hrightzero
    calc
      ∫ x, lineDeriv ℝ φ x (cuspZeroExtensionMomentumDirection i) * z x ∂volume =
          ∫ x in V, lineDeriv ℝ φ x (cuspZeroExtensionMomentumDirection i) * z x ∂volume :=
        hleft.symm
      _ = ∫ x in V, z x * GKEK.phaseMomentumPartial φ i x ∂volume := by
        apply setIntegral_congr_fun hV.measurableSet
        intro x _
        change lineDeriv ℝ φ x (cuspZeroExtensionMomentumDirection i) * z x =
          z x * GKEK.phaseMomentumPartial φ i x
        rw [← cuspZeroExtensionMomentumPartialEqLineDeriv φ hφ i x]
        ring
      _ = -∫ x in V, φ x * G x i ∂volume := by
        rw [hpair]
        congr 1
        apply setIntegral_congr_fun hV.measurableSet
        intro x _
        ring
      _ = -∫ x, φ x * G x i ∂volume := by rw [hright]
  have hvalueLp : GKEK.LocallyMemLpOn volume V (fun x => B (z x)) := by
    intro K hK hKV
    have hfinite : IsFiniteMeasure (volume.restrict K) :=
      isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    exact cuspZeroExtensionMemLpBoundedCompAux (hu K hK hKV) hB1 hBderivBound
  have hgradientLp : GKEK.LocallyMemLpOn volume V
      (fun x => deriv B (z x) • G x) := by
    intro K hK hKV
    have hGK := hgrad.2.2.2.1 K hK hKV
    have hzK := hu K hK hKV
    have hcoeff : AEStronglyMeasurable (fun x => deriv B (z x))
        (volume.restrict K) :=
      (hBtop.continuous_deriv (by norm_num)).comp_aestronglyMeasurable hzK.aestronglyMeasurable
    have hmul : AEStronglyMeasurable (fun x => deriv B (z x) • G x)
        (volume.restrict K) := hcoeff.smul hGK.aestronglyMeasurable
    refine hGK.of_le_mul (c := 1) hmul ?_
    filter_upwards with x
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (by
      rw [hBderiv]
      exact abs_le.mpr ⟨by linarith [Real.smoothTransition.nonneg (z x - k)],
        Real.smoothTransition.le_one (z x - k)⟩) (norm_nonneg _)
  have hgrad' : GKEK.HasWeakMomentumGradientOn V (fun x => B (z x))
      (fun x => deriv B (z x) • G x) := by
    refine ⟨hV, ?_, hvalueLp, hgradientLp, ?_⟩
    · have hz : AEStronglyMeasurable z (volume.restrict V) :=
        hcont.aestronglyMeasurable hV.measurableSet
      have hcoeff : AEStronglyMeasurable (fun x => deriv B (z x))
          (volume.restrict V) :=
        (hBtop.continuous_deriv (by norm_num)).comp_aestronglyMeasurable hz
      exact hcoeff.smul hgrad.2.1
    · intro φ hφ hφV i
      have hweak' := cuspZeroExtensionWeakLineDerivBoundedComp
        hu (hcoordLp i) (hweak i) hB1 hBderivBound
      have hpartialZero (x : Phase d) (hx : x ∉ V) :
          GKEK.phaseMomentumPartial φ i x = 0 :=
        cuspZeroExtensionMomentumPartialZeroOutside φ hφ.1 i x (fun h => hx (hφV h))
      have hphiZero (x : Phase d) (hx : x ∉ V) : φ x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hx (hφV h))
      have hleft := setIntegral_eq_integral_of_forall_compl_eq_zero (s := V)
        (μ := volume)
        (f := fun x => B (z x) * GKEK.phaseMomentumPartial φ i x)
        (by intro x hx; simp [hpartialZero x hx])
      have hright := setIntegral_eq_integral_of_forall_compl_eq_zero (s := V)
        (μ := volume)
        (f := fun x => φ x * (deriv B (z x) * G x i))
        (by intro x hx; simp [hphiZero x hx])
      have hline := hweak'.integral_lineDeriv_smul_eq_neg_integral_smul
        ⟨φ, hφ.1, hφ.2, hφV⟩
      calc
        ∫ x in V, B (z x) * GKEK.phaseMomentumPartial φ i x ∂volume =
            ∫ x, lineDeriv ℝ φ x (cuspZeroExtensionMomentumDirection i) * B (z x) ∂volume := by
              rw [hleft]
              apply integral_congr_ae
              filter_upwards with x
              rw [← cuspZeroExtensionMomentumPartialEqLineDeriv φ hφ.1 i x]
              ring
        _ = -∫ x, φ x * (deriv B (z x) * G x i) ∂volume := by
              have hline' :
                  ∫ x, lineDeriv ℝ φ x (cuspZeroExtensionMomentumDirection i) * B (z x)
                    ∂volume =
                  -∫ x, φ x * (deriv B (z x) * G x i) ∂volume := by
                calc
                  _ = ∫ x, lineDeriv ℝ φ x (cuspZeroExtensionMomentumDirection i) • B (z x)
                      ∂volume := by
                        apply integral_congr_ae
                        filter_upwards with x
                        change lineDeriv ℝ φ x (cuspZeroExtensionMomentumDirection i) * B (z x) =
                          lineDeriv ℝ φ x (cuspZeroExtensionMomentumDirection i) * B (z x)
                        rfl
                  _ = -∫ x, φ x • (deriv B (z x) * G x i) ∂volume := by
                        simpa only [TestFunction.coe_mk, smul_eq_mul] using hline
                  _ = _ := by
                        apply congrArg Neg.neg
                        apply integral_congr_ae
                        filter_upwards with x
                        simp [smul_eq_mul]
              exact hline'
        _ = -∫ x in V, φ x * (deriv B (z x) * G x i) ∂volume := by rw [← hright]
        _ = -∫ x in V, (deriv B (z x) • G x) i * φ x ∂volume := by
              apply congrArg Neg.neg
              apply setIntegral_congr_fun hV.measurableSet
              intro x _
              simp [smul_eq_mul]
              ring
  simpa [B] using hgrad'

private theorem cuspZeroExtensionWeakGeneratorEquation {d : ℕ}
    (U : Pos d → ℝ) (γ ε ζ k : ℝ) (hk : 0 < k)
    (Ω V W : Set (Phase d)) (hΩ : IsOpen Ω) (hW : IsOpen W)
    (hcompact : IsCompact (closure Ω)) (hclosure : closure Ω ⊆ V)
    (z : Phase d → ℝ) (hcont : ContinuousOn z V)
    (q : Phase d → ℝ) (hq : Continuous q)
    (hWsubset : W ⊆ {x | ζ < q x})
    (hWregion : ∀ x, ζ < q x → x ∈ W)
    (hboundary : ∀ x ∈ frontier Ω, ζ < q x → z x ≤ 0)
    (Q : Phase d → ℝ)
    (hBzero : ∀ x, z x ≤ k → cuspZeroExtensionTruncation k (z x) = 0)
    (hQzero : ∀ x, z x ≤ k → Q x = 0)
    (hΩeq : GKEK.WeakNegativeGeneratorEquationOn .forward Ω U γ ε
      (fun x => cuspZeroExtensionTruncation k (z x)) (-Q))
    (hucont : ContinuousOn
      (Ω.indicator (fun x => cuspZeroExtensionTruncation k (z x))) W)
    (hQloc : LocallyIntegrableOn (Ω.indicator Q) W volume) :
    GKEK.WeakNegativeGeneratorEquationOn .forward W U γ ε
      (Ω.indicator (fun x => cuspZeroExtensionTruncation k (z x)))
      (-Ω.indicator Q) := by
  have huLoc := cuspZeroExtensionLocallyIntegrableOfContinuous W hW hucont
  refine ⟨hW, huLoc, ?_, ?_⟩
  · exact hQloc.neg
  · intro φ hφ hφW
    let I : Set ℝ := q '' tsupport φ
    have hI : IsCompact I := hφ.2.image hq
    have hIζ : I ⊆ Ioi ζ := by
      rintro s ⟨x, hxφ, rfl⟩
      exact hWsubset (hφW hxφ)
    let A : Set (Phase d) := {x | x ∈ closure Ω ∧ q x ∈ I ∧ k ≤ z x}
    have hAcompact : IsCompact A := by
      simpa [A] using (cuspZeroExtensionPositiveLevelSetCompact Ω V hΩ hcompact
        hclosure z hcont q hq ζ k hk hboundary I hI hIζ).1
    have hAΩ : A ⊆ Ω := by
      simpa [A] using (cuspZeroExtensionPositiveLevelSetCompact Ω V hΩ hcompact
        hclosure z hcont q hq ζ k hk hboundary I hI hIζ).2
    have hAW : A ⊆ W := by
      intro x hx
      exact hWregion x (hIζ hx.2.1)
    obtain ⟨η, hη, hηcompact, hηsupport, hηnear⟩ :=
      cuspZeroExtensionSmoothCutoff hΩ A hAcompact hAΩ
    let ψ : Phase d → ℝ := fun x => η x * φ x
    have hψ : GKEK.IsPhaseTest ψ := by
      simpa [ψ] using cuspZeroExtensionPhaseTestMul ⟨hη, hηcompact⟩ hφ
    have hψcd : ContDiff ℝ ∞ ψ := hψ.1
    have hψΩ : tsupport ψ ⊆ Ω := tsupport_mul_subset_left.trans hηsupport
    have hψV : tsupport ψ ⊆ V := hψΩ.trans (subset_trans subset_closure hclosure)
    let FΩ : Phase d → ℝ := fun x =>
      cuspZeroExtensionTruncation k (z x) *
        (-GKEK.phaseLebesgueAdjointFor .forward U γ ε ψ x)
    let FW : Phase d → ℝ := fun x =>
      Ω.indicator (fun y => cuspZeroExtensionTruncation k (z y)) x *
        (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x)
    let SΩ : Phase d → ℝ := fun x => (-Q x) * ψ x
    let SW : Phase d → ℝ := fun x => (-Ω.indicator Q x) * φ x
    have hFΩzero : ∀ x, x ∉ A → Ω.indicator FΩ x = 0 := by
      intro x hxA
      by_cases hxΩ : x ∈ Ω
      · by_cases hxφ : x ∈ tsupport φ
        · by_cases hxk : k ≤ z x
          · have hxAI : x ∈ A := ⟨subset_closure hxΩ, ⟨x, hxφ, rfl⟩, hxk⟩
            exact (hxA hxAI).elim
          · have hxzk : z x ≤ k := le_of_not_ge hxk
            rw [Set.indicator_of_mem hxΩ]
            simp [FΩ, hBzero x hxzk]
        · have hOpzero := cuspZeroExtensionPhaseAdjointZeroOutsideTsupport
            U γ ε ψ x hψcd (fun h => hxφ (tsupport_mul_subset_right h))
          rw [Set.indicator_of_mem hxΩ]
          simp [FΩ, hOpzero]
      · rw [Set.indicator_of_notMem hxΩ]
    have hFWzero : ∀ x, x ∉ A → Ω.indicator FW x = 0 := by
      intro x hxA
      by_cases hxΩ : x ∈ Ω
      · by_cases hxφ : x ∈ tsupport φ
        · by_cases hxk : k ≤ z x
          · have hxAI : x ∈ A := ⟨subset_closure hxΩ, ⟨x, hxφ, rfl⟩, hxk⟩
            exact (hxA hxAI).elim
          · have hxzk : z x ≤ k := le_of_not_ge hxk
            rw [Set.indicator_of_mem hxΩ]
            simp [FW, hBzero x hxzk]
        · have hOpzero := cuspZeroExtensionPhaseAdjointZeroOutsideTsupport
            U γ ε φ x hφ.1 hxφ
          rw [Set.indicator_of_mem hxΩ]
          simp [FW, hOpzero]
      · rw [Set.indicator_of_notMem hxΩ]
    have hSΩzero : ∀ x, x ∉ A → Ω.indicator SΩ x = 0 := by
      intro x hxA
      by_cases hxΩ : x ∈ Ω
      · by_cases hxφ : x ∈ tsupport φ
        · by_cases hxk : k ≤ z x
          · have hxAI : x ∈ A := ⟨subset_closure hxΩ, ⟨x, hxφ, rfl⟩, hxk⟩
            exact (hxA hxAI).elim
          · have hxzk : z x ≤ k := le_of_not_ge hxk
            rw [Set.indicator_of_mem hxΩ]
            simp [SΩ, hQzero x hxzk]
        · rw [Set.indicator_of_mem hxΩ]
          have hφzero : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
            filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hxφ] with y hy
            have hys : y ∉ Function.support φ := fun hys => hy (subset_tsupport φ hys)
            simpa [Function.support] using hys
          have hψzero : ψ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
            filter_upwards [hφzero] with y hy
            simp [ψ, hy]
          have hψx : ψ x = 0 := hψzero.self_of_nhds
          simp [SΩ, hψx]
      · rw [Set.indicator_of_notMem hxΩ]
    have hSWzero : ∀ x, x ∉ A → Ω.indicator SW x = 0 := by
      intro x hxA
      by_cases hxΩ : x ∈ Ω
      · by_cases hxφ : x ∈ tsupport φ
        · by_cases hxk : k ≤ z x
          · have hxAI : x ∈ A := ⟨subset_closure hxΩ, ⟨x, hxφ, rfl⟩, hxk⟩
            exact (hxA hxAI).elim
          · have hxzk : z x ≤ k := le_of_not_ge hxk
            rw [Set.indicator_of_mem hxΩ]
            simp [SW, hQzero x hxzk]
        · rw [Set.indicator_of_mem hxΩ]
          have hφzero : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
            filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hxφ] with y hy
            have hys : y ∉ Function.support φ := fun hys => hy (subset_tsupport φ hys)
            simpa [Function.support] using hys
          simp [SW, hφzero.self_of_nhds]
      · rw [Set.indicator_of_notMem hxΩ]
    have hFOnA : ∀ x ∈ A, FΩ x = FW x := by
      intro x hxA
      have hηx := hηnear x hxA
      have hψφ : ψ =ᶠ[𝓝 x] φ := by
        filter_upwards [hηx] with y hy
        simp [ψ, hy]
      have hOp := cuspZeroExtensionPhaseAdjointCongrAt U γ ε ψ φ x hψcd hφ.1 hψφ
      dsimp [FΩ, FW]
      rw [Set.indicator_of_mem (hAΩ hxA), hOp]
    have hSOnA : ∀ x ∈ A, SΩ x = SW x := by
      intro x hxA
      have hηx := hηnear x hxA
      have hψφ : ψ x = φ x := by
        have := hηx.self_of_nhds
        simp [ψ, this]
      dsimp [SΩ, SW]
      rw [Set.indicator_of_mem (hAΩ hxA), hψφ]
    have hLΩ : (∫ x in Ω, FΩ x ∂volume) = ∫ x in A, FΩ x ∂volume := by
      calc
        _ = ∫ x in Ω, Ω.indicator FΩ x ∂volume := by
          apply setIntegral_congr_fun hΩ.measurableSet
          intro x hx
          simp [hx]
        _ = ∫ x in A, Ω.indicator FΩ x ∂volume :=
          cuspZeroExtensionSetIntegralEqOfZeroOff volume hAΩ subset_rfl hFΩzero
        _ = _ := by
          apply setIntegral_congr_fun hAcompact.measurableSet
          intro x hx
          simp only [Set.indicator_of_mem (hAΩ hx)]
    have hLW : (∫ x in W, FW x ∂volume) = ∫ x in A, FΩ x ∂volume := by
      calc
        _ = ∫ x in W, Ω.indicator FW x ∂volume := by
          apply setIntegral_congr_fun hW.measurableSet
          intro x hx
          dsimp [FW]
          by_cases hxΩ : x ∈ Ω <;> simp [hxΩ]
        _ = ∫ x in A, Ω.indicator FW x ∂volume :=
          cuspZeroExtensionSetIntegralEqOfZeroOff volume hAW subset_rfl hFWzero
        _ = _ := by
          apply setIntegral_congr_fun hAcompact.measurableSet
          intro x hx
          rw [Set.indicator_of_mem (hAΩ hx), hFOnA x hx]
    have hRΩ : (∫ x in Ω, SΩ x ∂volume) = ∫ x in A, SΩ x ∂volume := by
      calc
        _ = ∫ x in Ω, Ω.indicator SΩ x ∂volume := by
          apply setIntegral_congr_fun hΩ.measurableSet
          intro x hx
          simp [hx]
        _ = ∫ x in A, Ω.indicator SΩ x ∂volume :=
          cuspZeroExtensionSetIntegralEqOfZeroOff volume hAΩ subset_rfl hSΩzero
        _ = _ := by
          apply setIntegral_congr_fun hAcompact.measurableSet
          intro x hx
          simp only [Set.indicator_of_mem (hAΩ hx)]
    have hRW : (∫ x in W, SW x ∂volume) = ∫ x in A, SΩ x ∂volume := by
      calc
        _ = ∫ x in W, Ω.indicator SW x ∂volume := by
          apply setIntegral_congr_fun hW.measurableSet
          intro x hx
          dsimp [SW]
          by_cases hxΩ : x ∈ Ω <;> simp [hxΩ]
        _ = ∫ x in A, Ω.indicator SW x ∂volume :=
          cuspZeroExtensionSetIntegralEqOfZeroOff volume hAW subset_rfl hSWzero
        _ = _ := by
          apply setIntegral_congr_fun hAcompact.measurableSet
          intro x hx
          rw [Set.indicator_of_mem (hAΩ hx), hSOnA x hx]
    have hEquation := hΩeq.2.2.2 ψ hψ hψΩ
    change (∫ x in Ω, FΩ x ∂volume) = ∫ x in Ω, SΩ x ∂volume at hEquation
    calc
      ∫ x in W, FW x ∂volume = ∫ x in A, FΩ x ∂volume := hLW
      _ = ∫ x in A, SΩ x ∂volume := by rw [← hLΩ, hEquation, hRΩ]
      _ = ∫ x in W, SW x ∂volume := hRW.symm

/-- The zero extension step in the proof of Lemma (sh:lem:comparison); on compact longitudinal
subslabs the profile and source share a compact transverse support. -/
private theorem cuspZeroExtensionCommonSupportVanishing {d : ℕ} {E : Type*} [TopologicalSpace E]
    (Ω V : Set (Phase d)) (hΩ : IsOpen Ω) (hcompact : IsCompact (closure Ω))
    (hclosure : closure Ω ⊆ V) (z : Phase d → ℝ) (hcont : ContinuousOn z V)
    (q : Phase d → ℝ) (hq : Continuous q) (T : Phase d → E) (hT : Continuous T)
    (ζ k : ℝ) (hk : 0 < k) (hboundary : ∀ x ∈ frontier Ω, ζ < q x → z x ≤ 0)
    (I : Set ℝ) (hI : IsCompact I) (hIζ : I ⊆ Ioi ζ) {γ ε : ℝ}
    {f : Phase d → ℝ} {G : Phase d → Pos d} :
    ∃ K : Set E, IsCompact K ∧ ∀ x, q x ∈ I → T x ∉ K → x ∈ Ω →
      cuspZeroExtensionTruncation k (z x) = 0 ∧
        deriv (cuspZeroExtensionTruncation k) (z x) * f x +
          γ * ε * deriv (deriv (cuspZeroExtensionTruncation k)) (z x) * ‖G x‖ ^ 2 = 0 := by
  obtain ⟨K, hK, hsupport⟩ := cuspZeroExtensionCommonSupport Ω V hΩ hcompact hclosure
    z hcont q hq T hT ζ k hk hboundary I hI hIζ
  refine ⟨K, hK, ?_⟩
  intro x hxI hxK hxΩ
  exact cuspZeroExtensionTruncation_source_eq_zero x (hsupport x hxI hxK hxΩ)

private theorem cuspZeroExtensionTargetCommonSupport {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (Ω V : Set (Phase d)) (hΩ : IsOpen Ω) (hcompact : IsCompact (closure Ω))
    (hclosure : closure Ω ⊆ V) (z : Phase d → ℝ) (hcont : ContinuousOn z V)
    (ζ k : ℝ) (hk : 0 < k) (hboundary : ∀ x ∈ frontier Ω,
      ζ < (WithLp.ofLp (Ψ x.q)).1 → z x ≤ 0)
    (I : Set ℝ) (hI : IsCompact I) (hIζ : I ⊆ Ioi ζ)
    {γ ε : ℝ} (f : Phase d → ℝ) (G : Phase d → Pos d) :
    ∃ K : Set (EuclideanSpace ℝ (Fin (d - 1)) × ℝ × EuclideanSpace ℝ (Fin (d - 1))),
      IsCompact K ∧ ∀ x, (WithLp.ofLp (Ψ x.q)).1 ∈ I →
        ((WithLp.ofLp (Ψ x.q)).2,
          (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1,
          (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).2) ∉ K →
        x ∈ Ω → cuspZeroExtensionTruncation k (z x) = 0 ∧
          deriv (cuspZeroExtensionTruncation k) (z x) * f x +
            γ * ε * deriv (deriv (cuspZeroExtensionTruncation k)) (z x) * ‖G x‖ ^ 2 = 0 := by
  let q : Phase d → ℝ := fun x => (WithLp.ofLp (Ψ x.q)).1
  let T : Phase d → EuclideanSpace ℝ (Fin (d - 1)) × ℝ ×
      EuclideanSpace ℝ (Fin (d - 1)) := fun x =>
    ((WithLp.ofLp (Ψ x.q)).2,
      (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1,
      (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).2)
  have hqphase : Continuous (Phase.q (d := d)) := WithLp.continuous_fst 2 _ _
  have hphasep : Continuous (Phase.p (d := d)) := WithLp.continuous_snd 2 _ _
  have hchartfst : Continuous (fun c : Chart (d - 1) => (WithLp.ofLp c).1) :=
    WithLp.continuous_fst 2 _ _
  have hchartsnd : Continuous (fun c : Chart (d - 1) => (WithLp.ofLp c).2) :=
    WithLp.continuous_snd 2 _ _
  have hq : Continuous q := hchartfst.comp (Ψ.continuous.comp hqphase)
  have hy : Continuous (fun x : Phase d => (WithLp.ofLp (Ψ x.q)).2) :=
    hchartsnd.comp (Ψ.continuous.comp hqphase)
  have hp : Continuous (fun x : Phase d => Ψ.linearIsometryEquiv x.p) :=
    Ψ.linearIsometryEquiv.continuous.comp hphasep
  have hp1 : Continuous (fun x : Phase d => (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1) :=
    hchartfst.comp hp
  have hp2 : Continuous (fun x : Phase d => (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).2) :=
    hchartsnd.comp hp
  have hT : Continuous T := by
    dsimp [T]
    exact hy.prodMk (hp1.prodMk hp2)
  simpa [q, T] using cuspZeroExtensionCommonSupportVanishing Ω V hΩ hcompact hclosure
    z hcont q hq T hT ζ k hk hboundary I hI hIζ (f := f) (G := G)

/-- The zero extension step in the proof of Lemma (sh:lem:comparison); the fixed positive-level
profile satisfies the renormalized equation on `Ω` with its locally integrable. -/
theorem cuspZeroExtensionRenormalizedOnΩ {d : ℕ} (U : Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (Ω V : Set (Phase d)) (hΩ : IsOpen Ω) (hV : IsOpen V)
    (hcompact : IsCompact (closure Ω)) (hclosure : closure Ω ⊆ V)
    (z f : Phase d → ℝ) (G : Phase d → Pos d)
    (hgrad : GKEK.HasWeakMomentumGradientOn V z G) (hcont : ContinuousOn z V)
    (hsource : GKEK.WeakNegativeGeneratorEquationOn .forward Ω U γ ε z (-f))
    (hf : GKEK.LocallyMemLpOn volume Ω f)
    (hfnn : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ f x) (k : ℝ) :
    let B := cuspZeroExtensionTruncation k
    let Q := fun x : Phase d =>
      deriv B (z x) * f x + γ * ε * deriv (deriv B) (z x) * ‖G x‖ ^ 2
    ContinuousOn (fun x => B (z x)) V ∧ LocallyIntegrableOn Q Ω volume ∧
      GKEK.WeakNegativeGeneratorEquationOn .forward Ω U γ ε
        (fun x => B (z x)) (-Q) ∧ ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ Q x := by
  dsimp
  let B : ℝ → ℝ := cuspZeroExtensionTruncation k
  let Q : Phase d → ℝ := fun x =>
    deriv B (z x) * f x + γ * ε * deriv (deriv B) (z x) * ‖G x‖ ^ 2
  have hBtop : ContDiff ℝ (⊤ : ℕ∞) B := by
    exact cuspZeroExtensionTruncation_properties k |>.1
  have hB2 : ContDiff ℝ 2 B := hBtop.of_le (by norm_num)
  have hB3 : ContDiff ℝ 3 B := hBtop.of_le (by norm_num)
  have hBderiv2 : ContDiff ℝ 2 (deriv B) :=
    (contDiff_succ_iff_deriv.mp hB3).2.2
  have hB'cont : Continuous (deriv B) := hBderiv2.continuous
  have hB''cont : Continuous (deriv (deriv B)) :=
    hBderiv2.continuous_deriv (by norm_num)
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn (hcont.mono hclosure)
  have hB'bound : ∃ C, ∀ x ∈ closure Ω, ‖deriv B (z x)‖ ≤ C := by
    obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn
      (hB'cont.comp_continuousOn (hcont.mono hclosure))
    exact ⟨C, hC⟩
  have hB''bound : ∃ C, ∀ x ∈ closure Ω, ‖deriv (deriv B) (z x)‖ ≤ C := by
    obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn
      (hB''cont.comp_continuousOn (hcont.mono hclosure))
    exact ⟨C, hC⟩
  have hrenorm := cuspStationaryRenormalization U hUlip γ ε hγ hε Ω V hΩ hV
    hclosure hcompact z f G hgrad hcont ⟨M, fun x hx => by
      simpa only [Real.norm_eq_abs] using hM x hx⟩ hsource hf hfnn B hB2
    hB'bound hB''bound
  have hQloc : LocallyIntegrableOn Q Ω volume := by
    have hEq := hrenorm.2
    convert hEq.2.2.1.neg using 1
    ext x
    dsimp [Q, B]
    ring
  have hQnn : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ Q x := by
    filter_upwards [hfnn] with x hfx
    exact cuspZeroExtensionSource_nonneg hγ.le hε.le x hfx
  exact ⟨by simpa [B] using hrenorm.1, hQloc, hrenorm.2, hQnn⟩

/-- The zero extension step in the proof of Lemma (sh:lem:comparison): the positive-level
truncation, source, weak momentum gradient, and equation extend by zero above the lower slab face,
with compact transverse support and a common zero collar at the exit face. -/
theorem cuspZeroExtension {d : ℕ} (U : Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) (γ ε ζ δ : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hζδ : ζ < δ)
    (Ω V : Set (Phase d)) (hΩ : IsOpen Ω) (hcompact : IsCompact (closure Ω))
    (hV : IsOpen V) (hclosure : closure Ω ⊆ V)
    (hslab : ∀ x ∈ closure Ω,
      ζ ≤ (WithLp.ofLp (Ψ x.q)).1 ∧ (WithLp.ofLp (Ψ x.q)).1 ≤ δ ∧
        0 < (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1)
    (z f : Phase d → ℝ) (G : Phase d → Pos d)
    (hgrad : GKEK.HasWeakMomentumGradientOn V z G) (hcont : ContinuousOn z V)
    (hsource : GKEK.WeakNegativeGeneratorEquationOn .forward Ω U γ ε z (-f))
    (hf : GKEK.LocallyMemLpOn volume Ω f)
    (hfnn : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ f x)
    (hboundary : ∀ x ∈ frontier Ω,
      ζ < (WithLp.ofLp (Ψ x.q)).1 → z x ≤ 0)
    (k : ℝ) (hk : 0 < k) :
    ∃ B : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) B ∧ ConvexOn ℝ Set.univ B ∧
      MonotoneOn B Set.univ ∧ (∀ t ≤ k, B t = 0) ∧ (∀ t > k, 0 < B t) ∧
      ∃ u Q : Phase d → ℝ, ∃ Gext : Phase d → Pos d,
        (∀ x ∈ Ω, u x = B (z x)) ∧ (∀ x ∉ Ω, u x = 0) ∧
        (∀ x ∈ Ω, Q x = deriv B (z x) * f x +
          γ * ε * deriv (deriv B) (z x) * ‖G x‖ ^ 2) ∧
        (∀ x ∉ Ω, Q x = 0) ∧ (∀ x, 0 ≤ u x) ∧
        LocallyIntegrableOn Q {x | ζ < (WithLp.ofLp (Ψ x.q)).1} volume ∧
        (∀ᵐ x ∂(volume.restrict {x | ζ < (WithLp.ofLp (Ψ x.q)).1}), 0 ≤ Q x) ∧
        GKEK.HasWeakMomentumGradientOn {x | ζ < (WithLp.ofLp (Ψ x.q)).1} u Gext ∧
        ContinuousOn u {x | ζ < (WithLp.ofLp (Ψ x.q)).1} ∧
        GKEK.WeakNegativeGeneratorEquationOn .forward
          {x | ζ < (WithLp.ofLp (Ψ x.q)).1} U γ ε u (-Q) ∧
        (∃ ρ, 0 < ρ ∧ ∀ x,
          δ - ρ ≤ (WithLp.ofLp (Ψ x.q)).1 → u x = 0 ∧ Q x = 0) ∧
        ∀ I : Set ℝ, IsCompact I → I ⊆ Ioi ζ →
          ∃ K : Set (EuclideanSpace ℝ (Fin (d - 1)) × ℝ ×
            EuclideanSpace ℝ (Fin (d - 1))),
            IsCompact K ∧ ∀ x,
              (WithLp.ofLp (Ψ x.q)).1 ∈ I →
              ((WithLp.ofLp (Ψ x.q)).2,
                (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1,
                (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).2) ∉ K →
              u x = 0 ∧ Q x = 0 := by
  classical
  let B : ℝ → ℝ := cuspZeroExtensionTruncation k
  let q : Phase d → ℝ := fun x => (WithLp.ofLp (Ψ x.q)).1
  let W : Set (Phase d) := {x | ζ < q x}
  let Qsrc : Phase d → ℝ := fun x =>
    deriv B (z x) * f x + γ * ε * deriv (deriv B) (z x) * ‖G x‖ ^ 2
  let u : Phase d → ℝ := Ω.indicator (fun x => B (z x))
  let Q : Phase d → ℝ := Ω.indicator Qsrc
  let Gext : Phase d → Pos d := Ω.indicator (fun x => deriv B (z x) • G x)
  have hprof := cuspZeroExtensionTruncation_properties k
  have hqphase : Continuous (Phase.q (d := d)) := WithLp.continuous_fst 2 _ _
  have hchartfst : Continuous (fun c : Chart (d - 1) => (WithLp.ofLp c).1) :=
    WithLp.continuous_fst 2 _ _
  have hq : Continuous q := hchartfst.comp (Ψ.continuous.comp hqphase)
  have hW : IsOpen W := by
    change IsOpen {x | ζ < q x}
    exact isOpen_lt continuous_const hq
  have hWsubset : W ⊆ {x | ζ < q x} := by intro x hx; exact hx
  have hWregion : ∀ x, ζ < q x → x ∈ W := by intro x hx; exact hx
  have hQlocΩ : LocallyIntegrableOn Qsrc Ω volume := by
    have hrenorm := cuspZeroExtensionRenormalizedOnΩ U hUlip γ ε hγ hε Ω V
      hΩ hV hcompact hclosure z f G hgrad hcont hsource hf hfnn k
    simpa [Qsrc, B] using hrenorm.2.1
  have hΩeq : GKEK.WeakNegativeGeneratorEquationOn .forward Ω U γ ε
      (fun x => B (z x)) (-Qsrc) := by
    have hrenorm := cuspZeroExtensionRenormalizedOnΩ U hUlip γ ε hγ hε Ω V
      hΩ hV hcompact hclosure z f G hgrad hcont hsource hf hfnn k
    simpa [Qsrc, B] using hrenorm.2.2.1
  have hQloc : LocallyIntegrableOn Q W volume := by
    simpa [Q, Qsrc, B, W, q] using cuspZeroExtensionSourceLocallyIntegrable
      Ω V W hΩ hW hcompact hclosure z hcont q hq ζ k hk hWsubset hboundary hQlocΩ
  have hQnn : ∀ᵐ x ∂(volume.restrict W), 0 ≤ Q x := by
    simpa [Q, Qsrc, B, W] using cuspZeroExtensionSourceNonnegOnRegion Ω W hΩ γ ε
      hγ.le hε.le (k := k) (z := z) (f := f) (G := G) hfnn
  have hBzero (x : Phase d) (hx : z x ≤ k) : B (z x) = 0 :=
    hprof.2.2.2.1 (z x) hx
  have hQzero (x : Phase d) (hx : z x ≤ k) : Qsrc x = 0 := by
    have hz := cuspZeroExtensionTruncation_source_eq_zero
      (γ := γ) (ε := ε) (f := f) (G := G) x hx
    simpa [Qsrc, B] using hz.2
  have hK : IsClosed (closure Ω ∩ z ⁻¹' Ici k) := by
    exact (hcont.mono hclosure).preimage_isClosed_of_isClosed hcompact.isClosed isClosed_Ici
  have hKW : W ∩ (closure Ω ∩ z ⁻¹' Ici k) ⊆ Ω := by
    intro x hx
    by_contra hxΩ
    have hxfront : x ∈ frontier Ω := by
      rw [hΩ.frontier_eq]
      exact ⟨hx.2.1, hxΩ⟩
    have hxq : ζ < q x := hx.1
    have hxboundary := hboundary x hxfront hxq
    have hxk : k ≤ z x := by simpa using hx.2.2
    linarith [hk, hxk]
  have hvaluezero : ∀ x ∈ Ω, x ∉ (closure Ω ∩ z ⁻¹' Ici k) → B (z x) = 0 := by
    intro x hxΩ hxK
    have hxzk : z x ≤ k := le_of_not_ge (fun hxk => hxK ⟨subset_closure hxΩ, hxk⟩)
    exact hBzero x hxzk
  have hgradientzero : ∀ x ∈ Ω, x ∉ (closure Ω ∩ z ⁻¹' Ici k) →
      deriv B (z x) • G x = 0 := by
    intro x hxΩ hxK
    have hxzk : z x ≤ k := le_of_not_ge (fun hxk => hxK ⟨subset_closure hxΩ, hxk⟩)
    have hderiv0 : deriv B (z x) = 0 := by
      simpa [B] using (cuspZeroExtensionTruncation_derivs_zero_of_le k (z x) hxzk).1
    simp [hderiv0]
  have hgradB : GKEK.HasWeakMomentumGradientOn V (fun x => B (z x))
      (fun x => deriv B (z x) • G x) := by
    simpa [B] using cuspZeroExtensionMomentumChainRule V hV z G hgrad hcont k
  have hgradExt : GKEK.HasWeakMomentumGradientOn W u Gext := by
    simpa [u, Gext] using cuspZeroExtensionWeakGradientExtension hΩ hW hK hKW
      (subset_trans subset_closure hclosure) hgradB hvaluezero hgradientzero
  have hucont : ContinuousOn u W := by
    simpa [u, B] using cuspZeroExtensionContinuousExtension Ω V hΩ hV hclosure
      z hcont q ζ k hk hboundary
  have hWeq : GKEK.WeakNegativeGeneratorEquationOn .forward W U γ ε u (-Q) := by
    simpa [u, Q, Qsrc, B] using cuspZeroExtensionWeakGeneratorEquation U γ ε ζ k hk
      Ω V W hΩ hW hcompact hclosure z hcont q hq hWsubset hWregion hboundary Qsrc
      hBzero hQzero hΩeq hucont hQloc
  have hcollar := cuspZeroExtensionTargetExitCollar Ψ Ω V hΩ hcompact hclosure ζ δ
    hslab z hcont f G hboundary hζδ k hk (γ := γ) (ε := ε)
  have hcommon (I : Set ℝ) (hI : IsCompact I) (hIζ : I ⊆ Ioi ζ) :=
    cuspZeroExtensionTargetCommonSupport Ψ Ω V hΩ hcompact hclosure z hcont ζ k hk
      hboundary I hI hIζ (γ := γ) (ε := ε) f G
  refine ⟨B, hprof.1, hprof.2.1, hprof.2.2.1, hprof.2.2.2.1, hprof.2.2.2.2,
    u, Q, Gext, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, hQloc, hQnn, hgradExt, hucont, hWeq, ?_, ?_⟩
  · intro x hx
    simp [u, B, hx]
  · intro x hx
    simp [u, hx]
  · intro x hx
    simp [Q, Qsrc, B, hx]
  · intro x hx
    simp [Q, hx]
  · intro x
    by_cases hxΩ : x ∈ Ω
    · dsimp only [u]
      rw [Set.indicator_of_mem hxΩ]
      by_cases hxk : z x ≤ k
      · rw [hBzero x hxk]
      · have hpositive := hprof.2.2.2.2 (z x) (lt_of_not_ge hxk)
        exact le_of_lt hpositive
    · simp [u, hxΩ]
  · rcases hcollar with ⟨ρ, hρ, hcollar⟩
    refine ⟨ρ, hρ, ?_⟩
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · have hzq := hcollar x hx hxΩ
      simp [u, Q, Qsrc, B, hxΩ, hzq.1, hzq.2]
    · simp [u, Q, hxΩ]
  · intro I hI hIζ
    obtain ⟨K, hKcompact, hvanish⟩ := hcommon I hI hIζ
    refine ⟨K, hKcompact, ?_⟩
    intro x hxI hxK
    by_cases hxΩ : x ∈ Ω
    · have hz := hvanish x hxI hxK hxΩ
      simp [u, Q, Qsrc, B, hxΩ, hz.1, hz.2]
    · simp [u, Q, hxΩ]

end GKEK.Internal.Cusp
