/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs
public import GeometricKineticEK.Foundations.KineticOperator
import GeometricKineticEK.Helper.Cusp.ShEqBarrierOp
import GeometricKineticEK.Helper.Cusp.ShLemCurve
import GeometricKineticEK.Helper.Cusp.ShEqTube
import GeometricKineticEK.Helper.Cusp.ShEqPlaneProfileComparison
import GeometricKineticEK.Helper.Cusp.ShLemProfilePositiveIncreasing

/-!
# Upper bound for the longitudinal square

Equation (sh:eq:long-bound). -/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal Laplacian ContDiff

namespace GKEK.Internal.Cusp

private def cuspLongBoundClip (δ s : ℝ) : ℝ := max 0 (min s δ)

private theorem cuspLongBoundClip_eq_of_mem {δ s : ℝ} (hs : s ∈ Ioo 0 δ) :
    cuspLongBoundClip δ s = s := by
  simp [cuspLongBoundClip, max_eq_right hs.1.le, min_eq_left hs.2.le]

private def cuspLongBoundCenterlineExtension (δ : ℝ) (Ebar : ℝ → ℝ) : ℝ → ℝ :=
  fun s => Ebar (cuspLongBoundClip δ s)

private theorem cuspLongBoundGenerator_congr_of_eventuallyEq {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (ψ χ : ℝ × Phase d → ℝ)
    (z : ℝ × Phase d) (hEq : ψ =ᶠ[𝓝 z] χ) :
    GKEK.generator U γ ε ψ z = GKEK.generator U γ ε χ z := by
  have hq : (fun q => ψ (z.1, Phase.mk q z.2.p)) =ᶠ[𝓝 z.2.q]
      fun q => χ (z.1, Phase.mk q z.2.p) := by
    apply hEq.comp_tendsto
    have hcont : ContinuousAt (fun q => (z.1, Phase.mk q z.2.p)) z.2.q := by
      change ContinuousAt (fun q => (z.1, WithLp.toLp 2 (q, z.2.p))) z.2.q
      fun_prop
    exact hcont.tendsto
  have hp : (fun p => ψ (z.1, Phase.mk z.2.q p)) =ᶠ[𝓝 z.2.p]
      fun p => χ (z.1, Phase.mk z.2.q p) := by
    apply hEq.comp_tendsto
    have hcont : ContinuousAt (fun p => (z.1, Phase.mk z.2.q p)) z.2.p := by
      change ContinuousAt (fun p => (z.1, WithLp.toLp 2 (z.2.q, p))) z.2.p
      fun_prop
    exact hcont.tendsto
  have hLap : Laplacian.laplacian
      (fun p => ψ (z.1, Phase.mk z.2.q p)) z.2.p =
      Laplacian.laplacian (fun p => χ (z.1, Phase.mk z.2.q p)) z.2.p := by
    have hiter := (hp.iteratedFDeriv ℝ 2).eq_of_nhds
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
      InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    change (∑ i, iteratedFDeriv ℝ 2 (fun p => ψ (z.1, Phase.mk z.2.q p)) z.2.p
        ![(stdOrthonormalBasis ℝ (Pos d)) i, (stdOrthonormalBasis ℝ (Pos d)) i]) = _
    exact congrArg (fun D => ∑ i,
      D ![(stdOrthonormalBasis ℝ (Pos d)) i, (stdOrthonormalBasis ℝ (Pos d)) i]) hiter
  unfold GKEK.generator GKEK.gradQ GKEK.gradP GKEK.lapP
  rw [hq.gradient_eq, hp.gradient_eq, hLap]

private theorem cuspLongBound_aeDifferentiableAt_of_locallyLipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [MeasureTheory.Measure.IsAddHaarMeasure μ]
    (g : E → ℝ) (hg : LocallyLipschitz g) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ g x := by
  have hballs (n : ℕ) : ∀ᵐ x ∂μ,
      x ∈ Metric.closedBall (0 : E) (n : ℝ) →
        DifferentiableWithinAt ℝ g (Metric.closedBall (0 : E) (n : ℝ)) x := by
    obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall (0 : E) (n : ℝ)) hg.locallyLipschitzOn
    exact hK.ae_differentiableWithinAt_of_mem
  have hballDiff (n : ℕ) :
      ∀ᵐ x ∂(μ.restrict (Metric.ball (0 : E) (n : ℝ))), DifferentiableAt ℝ g x := by
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [hballs (n + 1)] with x hx hxball
    have hinner : x ∈ Metric.ball (0 : E) ((n + 1 : ℕ) : ℝ) :=
      Metric.ball_subset_ball (by norm_num) hxball
    have hclosed : x ∈ Metric.closedBall (0 : E) ((n + 1 : ℕ) : ℝ) :=
      Metric.ball_subset_closedBall hinner
    exact (hx hclosed).differentiableAt (Metric.closedBall_mem_nhds_of_mem hinner)
  have hcover : (⋃ n : ℕ, Metric.ball (0 : E) (n : ℝ)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt (dist x (0 : E))
    exact ⟨n, by simpa using hn⟩
  have hAE := (ae_restrict_iUnion_iff (μ := μ)
    (s := fun n : ℕ => Metric.ball (0 : E) (n : ℝ))
    (p := fun x => DifferentiableAt ℝ g x)).2 hballDiff
  simpa [hcover] using hAE

private theorem cuspLongBoundDerivative_nonneg (f : ℝ → ℝ)
    (hf : ConvexOn ℝ Set.univ f) (hfn : ∀ t, 0 ≤ f t) (hf0 : f 0 = 0)
    {t : ℝ} (ht : 0 < t) : 0 ≤ deriv f t := by
  by_cases hdiff : DifferentiableAt ℝ f t
  · have hslope := hf.slope_le_deriv (Set.mem_univ 0) (Set.mem_univ t) ht hdiff
    have hnonneg : 0 ≤ slope f 0 t := by
      simpa [slope_def_field, hf0] using div_nonneg (hfn t) ht.le
    exact le_trans hnonneg hslope
  · rw [deriv_zero_of_not_differentiableAt hdiff]

private theorem cuspLongBoundRpowAddBound (x y r : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ r) :
    (x + y) ^ r ≤ 2 ^ r * (x ^ r + y ^ r) := by
  have hsum : x + y ≤ 2 * max x y := by
    rcases le_total x y with hxy | hyx
    · rw [max_eq_right hxy]
      linarith
    · rw [max_eq_left hyx]
      linarith
  calc
    (x + y) ^ r ≤ (2 * max x y) ^ r :=
      Real.rpow_le_rpow (add_nonneg hx hy) hsum hr
    _ = 2 ^ r * (max x y) ^ r :=
      Real.mul_rpow (by norm_num) (le_max_of_le_left hx)
    _ = 2 ^ r * max (x ^ r) (y ^ r) := by rw [Real.rpow_max hx hy hr]
    _ ≤ 2 ^ r * (x ^ r + y ^ r) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) r)
      exact max_le_add_of_nonneg (Real.rpow_nonneg hx r) (Real.rpow_nonneg hy r)

private theorem cuspLongBoundDiffusionEstimate (γ ε θ Ω p C₀ : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hθ : 0 < θ) (hΩ : 0 < Ω)
    (hp : 0 ≤ p) (hC₀ : 0 < C₀) (hpSq : p ^ 2 ≤ 2 * C₀ * Ω) :
    2 * γ * ε * p / (θ ^ 2 * Ω ^ 2) ≤
      2 * γ * Real.sqrt (2 * C₀) * ε / (θ ^ 2 * Ω ^ (3 / 2 : ℝ)) := by
  have hsqrtΩ : 0 < Real.sqrt Ω := Real.sqrt_pos.2 hΩ
  have hsqrtC : 0 < Real.sqrt (2 * C₀) := Real.sqrt_pos.2 (by positivity)
  have hpUpper : p ≤ Real.sqrt (2 * C₀) * Real.sqrt Ω := by
    calc
      p = Real.sqrt (p ^ 2) := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hp]
      _ ≤ Real.sqrt (2 * C₀ * Ω) := Real.sqrt_le_sqrt hpSq
      _ = Real.sqrt (2 * C₀) * Real.sqrt Ω := Real.sqrt_mul (by positivity) Ω
  have hpRatio : p / Real.sqrt Ω ≤ Real.sqrt (2 * C₀) :=
    (div_le_iff₀ hsqrtΩ).2 hpUpper
  have hΩpow : Ω ^ (3 / 2 : ℝ) = Ω * Real.sqrt Ω := by
    rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add hΩ, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hsplit :
      2 * γ * ε * p / (θ ^ 2 * Ω ^ 2) =
        (2 * γ * ε / (θ ^ 2 * Ω ^ (3 / 2 : ℝ))) * (p / Real.sqrt Ω) := by
    rw [hΩpow]
    field_simp [hθ.ne', hΩ.ne', hsqrtΩ.ne']
    rw [Real.sq_sqrt hΩ.le]
  calc
    2 * γ * ε * p / (θ ^ 2 * Ω ^ 2) =
        (2 * γ * ε / (θ ^ 2 * Ω ^ (3 / 2 : ℝ))) * (p / Real.sqrt Ω) := hsplit
    _ ≤ (2 * γ * ε / (θ ^ 2 * Ω ^ (3 / 2 : ℝ))) * Real.sqrt (2 * C₀) :=
      mul_le_mul_of_nonneg_left hpRatio (by positivity)
    _ = 2 * γ * Real.sqrt (2 * C₀) * ε /
        (θ ^ 2 * Ω ^ (3 / 2 : ℝ)) := by ring

private theorem cuspLongBoundReciprocal_lipschitzOn
    {ε : ℝ} (hε : 0 < ε) :
    LipschitzOnWith (((ε ^ 2)⁻¹).toNNReal) (fun x : ℝ => x⁻¹) (Ici ε) := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro x hx y hy
  have hxpos : 0 < x := lt_of_lt_of_le hε hx
  have hypos : 0 < y := lt_of_lt_of_le hε hy
  have hden : ε ^ 2 ≤ x * y := by
    calc
      ε ^ 2 = ε * ε := by ring
      _ ≤ x * y := mul_le_mul hx hy (le_of_lt hε) (le_of_lt hxpos)
  have hdiv : |x - y| / (x * y) ≤ |x - y| / ε ^ 2 := by
    apply div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hε) hden
  calc
    dist (x⁻¹) (y⁻¹) = |x⁻¹ - y⁻¹| := Real.dist_eq _ _
    _ = |x - y| / (x * y) := by
      have hrec : x⁻¹ - y⁻¹ = (y - x) / (x * y) := by
        field_simp
      rw [hrec]
      simp [abs_div, abs_of_pos (mul_pos hxpos hypos), abs_sub_comm]
    _ ≤ |x - y| / ε ^ 2 := hdiv
    _ = (ε ^ 2)⁻¹ * dist x y := by
      rw [Real.dist_eq]
      field_simp
    _ = (((ε ^ 2)⁻¹).toNNReal : ℝ) * dist x y := by
      rw [Real.coe_toNNReal _ (by positivity)]

private theorem cuspLongBoundReciprocal_locallyLipschitz
    (ε : ℝ) (hε : 0 < ε) (f : ℝ → ℝ) (hf : LocallyLipschitz f)
    (hfn : ∀ t, 0 ≤ f t) :
    LocallyLipschitz (fun t => (ε + f t)⁻¹) := by
  let Ω : ℝ → ℝ := fun t => ε + f t
  have hΩ : LocallyLipschitz Ω := (LocallyLipschitz.const ε).add hf
  have hInv := cuspLongBoundReciprocal_lipschitzOn hε
  intro x
  obtain ⟨K, s, hs, hK⟩ := hΩ x
  have hmaps : MapsTo Ω s (Ici ε) := by
    intro y hy
    exact le_add_of_nonneg_right (hfn y)
  refine ⟨(((ε ^ 2)⁻¹).toNNReal) * K, s, hs, ?_⟩
  change LipschitzOnWith ((((ε ^ 2)⁻¹).toNNReal) * K) ((fun y => y⁻¹) ∘ Ω) s
  exact hInv.comp hK hmaps

private def cuspLongBoundProfile (f EbarExt : ℝ → ℝ) (ε θ : ℝ)
    (s E : ℝ) : ℝ :=
  (E - EbarExt s) ^ 2 / (θ ^ 2 * (ε + f s) ^ 2)

private theorem cuspLongBoundProfile_deriv_s
    (f EbarExt : ℝ → ℝ) (ε θ s E af bf : ℝ)
    (hEbar : HasDerivAt EbarExt af s) (hf : HasDerivAt f bf s)
    (hθ : θ ≠ 0) (hΩ : 0 < ε + f s) :
    deriv (fun r => cuspLongBoundProfile f EbarExt ε θ r E) s =
      -2 * (E - EbarExt s) * af / (θ ^ 2 * (ε + f s) ^ 2) -
        2 * bf * (E - EbarExt s) ^ 2 / (θ ^ 2 * (ε + f s) ^ 3) := by
  let N : ℝ → ℝ := fun r => E - EbarExt r
  let D : ℝ → ℝ := fun r => θ ^ 2 * (ε + f r) ^ 2
  have hN : HasDerivAt N (-af) s := by
    convert (hasDerivAt_const s E).sub hEbar using 1; simp
  have hΩ' : HasDerivAt (fun r => ε + f r) bf s := by
    convert (hasDerivAt_const s ε).add hf using 1; simp only [zero_add]
  have hD : HasDerivAt D (θ ^ 2 * (2 * (ε + f s) * bf)) s := by
    convert (hasDerivAt_const s (θ ^ 2)).mul (hΩ'.pow 2) using 1; simp [zero_mul]
  have hDne : D s ≠ 0 := by
    dsimp [D]
    exact mul_ne_zero (pow_ne_zero 2 hθ) (pow_ne_zero 2 hΩ.ne')
  have hquot : HasDerivAt (fun r => N r ^ 2 / D r)
      ((2 * N s * (-af) * D s - N s ^ 2 *
        (θ ^ 2 * (2 * (ε + f s) * bf))) / D s ^ 2) s := by
    convert (hN.pow 2).div hD hDne using 1; simp [N, D]
  have hfun : (fun r => cuspLongBoundProfile f EbarExt ε θ r E) =
      (fun r => N r ^ 2 / D r) := by
    funext r
    rfl
  rw [hfun, hquot.deriv]
  dsimp [N, D]
  field_simp

private theorem cuspLongBoundProfile_deriv_E
    (f EbarExt : ℝ → ℝ) (ε θ s e : ℝ)
    (_hden : θ ^ 2 * (ε + f s) ^ 2 ≠ 0) :
    deriv (fun r => cuspLongBoundProfile f EbarExt ε θ s r) e =
      2 * (e - EbarExt s) / (θ ^ 2 * (ε + f s) ^ 2) := by
  let D : ℝ := θ ^ 2 * (ε + f s) ^ 2
  have hnum : HasDerivAt (fun r => r - EbarExt s) 1 e :=
    (hasDerivAt_id e).sub_const (EbarExt s)
  have hdiv : HasDerivAt (fun r => (r - EbarExt s) ^ 2 / D)
      (2 * (e - EbarExt s) / D) e := by
    convert (hnum.pow 2).div_const D using 1; simp [D]
  change deriv (fun r => (r - EbarExt s) ^ 2 / D) e = _
  rw [hdiv.deriv]

private theorem cuspLongBoundProfile_deriv_EE
    (f EbarExt : ℝ → ℝ) (ε θ s e : ℝ)
    (hden : θ ^ 2 * (ε + f s) ^ 2 ≠ 0) :
    deriv (deriv (fun r => cuspLongBoundProfile f EbarExt ε θ s r)) e =
      2 / (θ ^ 2 * (ε + f s) ^ 2) := by
  let D : ℝ := θ ^ 2 * (ε + f s) ^ 2
  have hfirst : (fun r => deriv (fun e => cuspLongBoundProfile f EbarExt ε θ s e) r) =
      (fun r => 2 * (r - EbarExt s) / D) := by
    funext r
    exact cuspLongBoundProfile_deriv_E f EbarExt ε θ s r (by simpa [D] using hden)
  change deriv (fun r => deriv (fun e => cuspLongBoundProfile f EbarExt ε θ s e) r) e = _
  rw [hfirst]
  have hnum : HasDerivAt (fun r => r - EbarExt s) 1 e :=
    (hasDerivAt_id e).sub_const (EbarExt s)
  have hderiv : HasDerivAt (fun r => 2 * (r - EbarExt s) / D) (2 / D) e := by
    simpa using (hnum.const_mul 2).div_const D
  exact hderiv.deriv

private theorem cuspLongBoundProfile_locallyLipschitz
    (d : ℕ) (ε θ : ℝ) (hε : 0 < ε) (hθ : 0 < θ) (f EbarExt : ℝ → ℝ)
    (hf : LocallyLipschitz f) (hfn : ∀ t, 0 ≤ f t)
    (hEbar : LocallyLipschitz EbarExt) :
    LocallyLipschitz (fun z : ((ℝ × EuclideanSpace ℝ (Fin (d - 1))) ×
      (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) =>
      cuspLongBoundProfile f EbarExt ε θ z.1.1 z.2.1) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let X := ((ℝ × E) × (ℝ × E))
  have hs : LocallyLipschitz (fun z : X => z.1.1) :=
    (LipschitzWith.prod_fst.comp LipschitzWith.prod_fst).locallyLipschitz
  have hE : LocallyLipschitz (fun z : X => z.2.1) :=
    (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz
  have hext : LocallyLipschitz (fun z : X => EbarExt z.1.1) := hEbar.comp hs
  have hnum : LocallyLipschitz (fun z : X => z.2.1 - EbarExt z.1.1) := hE.sub hext
  have hnumSq : LocallyLipschitz (fun z : X => (z.2.1 - EbarExt z.1.1) ^ 2) := by
    change LocallyLipschitz ((fun x : ℝ => x ^ 2) ∘ fun z : X => z.2.1 - EbarExt z.1.1)
    have hpow : ContDiff ℝ 1 (fun x : ℝ => x ^ 2) := by fun_prop
    exact hpow.locallyLipschitz.comp hnum
  have hinvΩ := cuspLongBoundReciprocal_locallyLipschitz ε hε f hf hfn
  have hinv : LocallyLipschitz (fun z : X => (ε + f z.1.1)⁻¹) := hinvΩ.comp hs
  have hinvSq : LocallyLipschitz (fun z : X => (ε + f z.1.1)⁻¹ ^ 2) := by
    change LocallyLipschitz ((fun x : ℝ => x ^ 2) ∘ fun z : X => (ε + f z.1.1)⁻¹)
    have hpow : ContDiff ℝ 1 (fun x : ℝ => x ^ 2) := by fun_prop
    exact hpow.locallyLipschitz.comp hinv
  have hθconst : LocallyLipschitz (fun _ : X => (θ ^ 2)⁻¹) :=
    LocallyLipschitz.const _
  have hfactorPair := hθconst.prodMk hinvSq
  have hfactor : LocallyLipschitz
      (fun z : X => (θ ^ 2)⁻¹ * (ε + f z.1.1)⁻¹ ^ 2) := by
    have hmul : ContDiff ℝ 1 (fun x : ℝ × ℝ => x.1 * x.2) := by fun_prop
    change LocallyLipschitz ((fun x : ℝ × ℝ => x.1 * x.2) ∘
      fun z : X => ((θ ^ 2)⁻¹, (ε + f z.1.1)⁻¹ ^ 2))
    exact hmul.locallyLipschitz.comp hfactorPair
  have hfun : (fun z : X => cuspLongBoundProfile f EbarExt ε θ z.1.1 z.2.1) =
      (fun z : X => (z.2.1 - EbarExt z.1.1) ^ 2 *
        ((θ ^ 2)⁻¹ * (ε + f z.1.1)⁻¹ ^ 2)) := by
    funext z
    dsimp [cuspLongBoundProfile]
    have hΩ : ε + f z.1.1 ≠ 0 := by
      exact ne_of_gt (lt_of_lt_of_le hε (le_add_of_nonneg_right (hfn z.1.1)))
    field_simp
  rw [hfun]
  have hpair := hnumSq.prodMk hfactor
  have hmul : ContDiff ℝ 1 (fun x : ℝ × ℝ => x.1 * x.2) := by fun_prop
  change LocallyLipschitz ((fun x : ℝ × ℝ => x.1 * x.2) ∘
    fun z : X => ((z.2.1 - EbarExt z.1.1) ^ 2,
      (θ ^ 2)⁻¹ * (ε + f z.1.1)⁻¹ ^ 2))
  exact hmul.locallyLipschitz.comp hpair

private def cuspLongBoundGeometryData {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1} {U : Pos d → ℝ}
    {qa qb : Pos d} (geo : CuspGeometrySeparation hd U qa qb) : CuspGeometryData hd U :=
  { chart := geo.chart
    height := geo.height
    radius := geo.radius
    radius_pos := geo.radius_pos
    transverseDomain := geo.transverseDomain
    transverseDomain_open := geo.transverseDomain_open
    transverseDomain_convex := geo.transverseDomain_convex
    zero_mem_transverseDomain := geo.zero_mem_transverseDomain
    unstable := geo.unstable
    transverse := geo.transverse
    modulus := geo.modulus
    unstable_convex := geo.unstable_convex
    transverse_convex := geo.transverse_convex
    unstable_nonneg := geo.unstable_nonneg
    transverse_nonneg := geo.transverse_nonneg
    unstable_zero := geo.unstable_zero
    transverse_zero := geo.transverse_zero
    modulus_monotone := geo.modulus_monotone
    modulus_nonneg := geo.modulus_nonneg
    modulus_zero := geo.modulus_zero
    modulus_small := geo.modulus_small
    split := geo.split
    compactRadius := geo.compactRadius
    compactRadius_pos := geo.compactRadius_pos
    compactSublevel := geo.compactSublevel
    compactSublevel_subset := geo.compactSublevel_subset
    saddleRadius := geo.saddleRadius
    saddleRadius_pos := geo.saddleRadius_pos
    saddleRadius_le := geo.saddleRadius_le
    modulus_eighth := geo.modulus_eighth }

private theorem cuspLongBoundMixedRemainder_locallyLipschitz {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) (U : Pos d → ℝ)
    (Hstar : ℝ) (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (hgconv : ConvexOn ℝ Set.univ g) (hU : LocallyLipschitz U) :
    LocallyLipschitz (fun z : ℝ × EuclideanSpace ℝ (Fin (d - 1)) =>
      cuspMixedRemainder Ψ U Hstar g G z.1 z.2) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let coord : ℝ × E → Pos d := fun z => Ψ.symm (WithLp.toLp 2 z)
  have hcoord : LocallyLipschitz coord := by
    dsimp [coord]
    exact (AffineIsometryEquiv.lipschitzWith Ψ.symm).comp
      (WithLp.prod_lipschitzWith_toLp 2 ℝ E) |>.locallyLipschitz
  have hzeroMap : LipschitzWith 1 (fun z : ℝ × E => ((0 : ℝ), z.2)) := by
    have hfst : LipschitzWith 0 (fun _ : ℝ × E => (0 : ℝ)) := LipschitzWith.const _
    simpa using hfst.prodMk LipschitzWith.prod_snd
  have hu₁ : LocallyLipschitz (fun z : ℝ × E => U (coord z)) := hU.comp hcoord
  have hu₀ : LocallyLipschitz (fun z : ℝ × E => U (coord (0, z.2))) :=
    hU.comp (hcoord.comp hzeroMap.locallyLipschitz)
  have hg : LocallyLipschitz (fun z : ℝ × E => g z.1) :=
    hgconv.locallyLipschitz.comp LipschitzWith.prod_fst.locallyLipschitz
  have hconst : LocallyLipschitz (fun _ : ℝ × E => g 0) := LocallyLipschitz.const _
  have hrepr :
      (fun z : ℝ × E => cuspMixedRemainder Ψ U Hstar g G z.1 z.2) =
        (fun z => U (coord z) - U (coord (0, z.2)) + (g z.1 - g 0)) := by
    funext z
    simp [coord, cuspMixedRemainder, cuspRemainder]
    ring
  rw [hrepr]
  exact (hu₁.sub hu₀).add (hg.sub hconst)

private theorem cuspLongBoundPlanePotential_locallyLipschitz {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) (U : Pos d → ℝ)
    (Hstar : ℝ) (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (hgconv : ConvexOn ℝ Set.univ g) (hGconv : ConvexOn ℝ Set.univ G)
    (hU : LocallyLipschitz U) :
    LocallyLipschitz (fun y : EuclideanSpace ℝ (Fin (d - 1)) =>
      (cuspPlaneData Ψ U Hstar g G).potential y) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  have hcoord : LocallyLipschitz (fun y : E => ((0 : ℝ), y)) := by
    have hfst : LipschitzWith 0 (fun _ : E => (0 : ℝ)) := LipschitzWith.const _
    have hlip : LipschitzWith 1 (fun y : E => ((0 : ℝ), y)) := by
      simpa using hfst.prodMk LipschitzWith.id
    exact hlip.locallyLipschitz
  have hrem : LocallyLipschitz (fun z : ℝ × E =>
      cuspRemainder Ψ U Hstar g G z.1 z.2) := by
    let coord : ℝ × E → Pos d := fun z => Ψ.symm (WithLp.toLp 2 z)
    have hcoord' : LocallyLipschitz coord := by
      dsimp [coord]
      exact (AffineIsometryEquiv.lipschitzWith Ψ.symm).comp
        (WithLp.prod_lipschitzWith_toLp 2 ℝ E) |>.locallyLipschitz
    have hu₁ : LocallyLipschitz (fun z : ℝ × E => U (coord z)) := hU.comp hcoord'
    have hg : LocallyLipschitz (fun z : ℝ × E => g z.1) :=
      hgconv.locallyLipschitz.comp LipschitzWith.prod_fst.locallyLipschitz
    have hG : LocallyLipschitz (fun z : ℝ × E => G z.2) :=
      hGconv.locallyLipschitz.comp LipschitzWith.prod_snd.locallyLipschitz
    have hconst : LocallyLipschitz (fun _ : ℝ × E => Hstar) := LocallyLipschitz.const _
    change LocallyLipschitz (fun z : ℝ × E => U (coord z) -
      (Hstar - g z.1 + G z.2))
    exact hu₁.sub ((hconst.sub hg).add hG)
  have hG : LocallyLipschitz G := hGconv.locallyLipschitz
  have hrem0 : LocallyLipschitz (fun y : E => cuspRemainder Ψ U Hstar g G 0 y) :=
    hrem.comp hcoord
  change LocallyLipschitz (fun y : E => G y + cuspRemainder Ψ U Hstar g G 0 y)
  exact hG.add hrem0

private theorem cuspLongBoundCenterlineExtension_locallyLipschitz
    (ε δ c₀ C₀ γ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hc₀ : 0 < c₀)
    (f Ebar : ℝ → ℝ) (hf : LocallyLipschitz f) (hfn : ∀ t, 0 ≤ f t)
    (hode : ∀ t ∈ Icc 0 δ,
      HasDerivAt Ebar
        (γ * (ε / Real.sqrt (2 * (Ebar t + f t)) -
          Real.sqrt (2 * (Ebar t + f t)))) t)
    (hspeed : ∀ t ∈ Icc 0 δ,
      c₀ * (ε + f t) ≤ 2 * (Ebar t + f t) ∧
        2 * (Ebar t + f t) ≤ C₀ * (ε + f t)) :
    LocallyLipschitz (cuspLongBoundCenterlineExtension δ Ebar) := by
  have hEcont : ContinuousOn Ebar (Icc 0 δ) := by
    intro t ht
    exact (hode t ht).continuousAt.continuousWithinAt
  have hfcont : ContinuousOn f (Icc 0 δ) := hf.continuous.continuousOn
  have hargcont : ContinuousOn (fun t => 2 * (Ebar t + f t)) (Icc 0 δ) := by
    exact continuousOn_const.mul (hEcont.add hfcont)
  have hargpos : ∀ t ∈ Icc 0 δ, 0 < 2 * (Ebar t + f t) := by
    intro t ht
    have hΩ : 0 < ε + f t := lt_of_lt_of_le hε (le_add_of_nonneg_right (hfn t))
    exact lt_of_lt_of_le (by positivity) (hspeed t ht).1
  have hsqrtcont : ContinuousOn (fun t => Real.sqrt (2 * (Ebar t + f t)))
      (Icc 0 δ) := by
    exact Real.continuous_sqrt.continuousOn.comp hargcont
      (by intro t ht; exact Set.mem_univ _)
  have hquotcont : ContinuousOn
      (fun t => ε / Real.sqrt (2 * (Ebar t + f t))) (Icc 0 δ) := by
    apply continuousOn_const.div hsqrtcont
    intro t ht
    exact (Real.sqrt_pos.2 (hargpos t ht)).ne'
  have hslopecont : ContinuousOn
      (fun t => ε / Real.sqrt (2 * (Ebar t + f t)) -
        Real.sqrt (2 * (Ebar t + f t))) (Icc 0 δ) :=
    hquotcont.sub hsqrtcont
  have hodecont : ContinuousOn (fun t => γ *
      (ε / Real.sqrt (2 * (Ebar t + f t)) -
        Real.sqrt (2 * (Ebar t + f t)))) (Icc 0 δ) :=
    continuousOn_const.mul hslopecont
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_norm.continuousOn.comp hodecont
      (by intro t ht; exact Set.mem_univ _))
  have hMnonneg : 0 ≤ M := by
    have hzero : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.le⟩
    exact le_trans (norm_nonneg _) (hM 0 hzero)
  have hLip : LipschitzOnWith M.toNNReal Ebar (Icc 0 δ) := by
    refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f := Ebar)
      (f' := fun t => γ * (ε / Real.sqrt (2 * (Ebar t + f t)) -
        Real.sqrt (2 * (Ebar t + f t))))
      (convex_Icc 0 δ) ?_ ?_
    · intro t ht
      exact (hode t ht).hasDerivWithinAt
    · intro t ht
      apply NNReal.coe_le_coe.mpr
      change ‖γ * (ε / Real.sqrt (2 * (Ebar t + f t)) -
        Real.sqrt (2 * (Ebar t + f t)))‖ ≤ ((M.toNNReal : NNReal) : ℝ)
      rw [Real.coe_toNNReal _ hMnonneg]
      simpa only [Function.comp_apply, norm_norm] using hM t ht
  have hclip : LipschitzWith 1 (cuspLongBoundClip δ) := by
    change LipschitzWith 1 (fun s : ℝ => max 0 (min s δ))
    simpa only [id_eq, max_comm] using
      (LipschitzWith.id.min_const δ).max_const 0
  have hmaps : MapsTo (cuspLongBoundClip δ) Set.univ (Icc 0 δ) := by
    intro s _
    simp only [cuspLongBoundClip, mem_Icc]
    constructor
    · exact le_max_left _ _
    · exact (max_le_iff.mpr ⟨hδ.le, min_le_right _ _⟩)
  have hglobal : LipschitzOnWith M.toNNReal
      (cuspLongBoundCenterlineExtension δ Ebar) Set.univ := by
    change LipschitzOnWith M.toNNReal (Ebar ∘ cuspLongBoundClip δ) Set.univ
    simpa using hLip.comp hclip.lipschitzOnWith hmaps
  exact (lipschitzOnWith_univ.mp hglobal).locallyLipschitz

private theorem cuspChartPhase_measurePreserving_longBound {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) :
    MeasurePreserving
      (fun z : (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ×
        (ℝ × EuclideanSpace ℝ (Fin (d - 1))) =>
          cuspChartPhase Ψ z.1.1 z.1.2 z.2.1 z.2.2)
      (volume : Measure ((ℝ × EuclideanSpace ℝ (Fin (d - 1))) ×
        (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) (volume : Measure (Phase d)) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let A := ℝ × E
  let toChart : A → Chart (d - 1) := WithLp.toLp 2
  have hto : MeasurePreserving toChart (volume : Measure A) (volume : Measure (Chart (d - 1))) :=
    WithLp.volume_preserving_toLp ℝ E
  have hchart : MeasurePreserving
      (fun z : A × A => (toChart z.1, toChart z.2))
      (volume : Measure (A × A)) (volume : Measure (Chart (d - 1) × Chart (d - 1))) := by
    have h := hto.prod hto
    rw [MeasureTheory.Measure.volume_eq_prod A A,
      MeasureTheory.Measure.volume_eq_prod (Chart (d - 1)) (Chart (d - 1))]
    exact h
  have hq : MeasurePreserving (Ψ.symm : Chart (d - 1) → Pos d)
      (volume : Measure (Chart (d - 1))) (volume : Measure (Pos d)) := by
    have hlin : MeasurePreserving (Ψ.symm.linearIsometryEquiv : Chart (d - 1) → Pos d)
        volume volume := LinearIsometryEquiv.measurePreserving _
    have hshift : MeasurePreserving (fun q : Pos d => q + Ψ.symm 0) volume volume :=
      measurePreserving_add_right volume (Ψ.symm 0)
    have h := hshift.comp hlin
    convert h using 1
    funext c
    have hc := Ψ.symm.map_vadd (0 : Chart (d - 1)) c
    simpa using hc
  have hp : MeasurePreserving
      (Ψ.linearIsometryEquiv.symm : Chart (d - 1) → Pos d) volume volume :=
    LinearIsometryEquiv.measurePreserving _
  have hcoords : MeasurePreserving
      (fun z : Chart (d - 1) × Chart (d - 1) => (Ψ.symm z.1,
        Ψ.linearIsometryEquiv.symm z.2))
      (volume : Measure (Chart (d - 1) × Chart (d - 1)))
      (volume : Measure (Pos d × Pos d)) := by
    rw [MeasureTheory.Measure.volume_eq_prod (Chart (d - 1)) (Chart (d - 1)),
      MeasureTheory.Measure.volume_eq_prod (Pos d) (Pos d)]
    exact hq.prod hp
  have hphase : MeasurePreserving (WithLp.toLp 2 : Pos d × Pos d → Phase d)
      (volume : Measure (Pos d × Pos d)) (volume : Measure (Phase d)) :=
    WithLp.volume_preserving_toLp (Pos d) (Pos d)
  have h := hphase.comp (hcoords.comp hchart)
  convert h using 1
  funext z
  rfl

private theorem cuspLongBoundChartToBase_measurePreserving {d : ℕ} :
    MeasurePreserving
      (fun z : Chart (d - 1) × Chart (d - 1) =>
        (WithLp.ofLp z.1, WithLp.ofLp z.2))
      (volume : Measure (Chart (d - 1) × Chart (d - 1)))
      (volume : Measure ((ℝ × EuclideanSpace ℝ (Fin (d - 1))) ×
        (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let A := ℝ × E
  have h : MeasurePreserving (fun z : Chart (d - 1) × Chart (d - 1) =>
      (WithLp.ofLp z.1, WithLp.ofLp z.2))
      (volume : Measure (Chart (d - 1) × Chart (d - 1)))
      (volume : Measure (A × A)) := by
    have hp := (WithLp.volume_preserving_ofLp ℝ E).prod
      (WithLp.volume_preserving_ofLp ℝ E)
    rw [MeasureTheory.Measure.volume_eq_prod (Chart (d - 1)) (Chart (d - 1)),
      MeasureTheory.Measure.volume_eq_prod A A]
    exact hp
  simpa [A, E] using h

private theorem cuspLongBoundChartPhase_measurePreserving {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) :
    MeasurePreserving
      (fun z : Chart (d - 1) × Chart (d - 1) =>
        cuspChartPhase Ψ (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2
          (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2)
      (volume : Measure (Chart (d - 1) × Chart (d - 1)))
      (volume : Measure (Phase d)) := by
  have h := (cuspChartPhase_measurePreserving_longBound Ψ).comp
    cuspLongBoundChartToBase_measurePreserving
  convert h using 1
  funext z
  rfl

private theorem cuspLongBoundChartFirstQuasiMeasurePreserving {d : ℕ} :
    MeasureTheory.QuasiMeasurePreserving
      (fun z : Chart (d - 1) × Chart (d - 1) => (WithLp.ofLp z.1).1)
      (volume : Measure (Chart (d - 1) × Chart (d - 1)))
      (volume : Measure ℝ) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let A := ℝ × E
  have hbase := cuspLongBoundChartToBase_measurePreserving (d := d)
  have hfstAA : MeasureTheory.QuasiMeasurePreserving (Prod.fst : A × A → A)
      (volume : Measure (A × A)) (volume : Measure A) := by
    rw [MeasureTheory.Measure.volume_eq_prod A A]
    exact MeasureTheory.Measure.quasiMeasurePreserving_fst
  have hfstA : MeasureTheory.QuasiMeasurePreserving (Prod.fst : A → ℝ)
      (volume : Measure A) (volume : Measure ℝ) := by
    change MeasureTheory.QuasiMeasurePreserving Prod.fst
      ((volume : Measure ℝ).prod (volume : Measure E)) (volume : Measure ℝ)
    exact MeasureTheory.Measure.quasiMeasurePreserving_fst
  have h := hfstA.comp (hfstAA.comp hbase.quasiMeasurePreserving)
  convert h using 1
  funext z
  rfl

private theorem cuspLongBoundChartConfigQuasiMeasurePreserving {d : ℕ} :
    MeasureTheory.QuasiMeasurePreserving
      (fun z : Chart (d - 1) × Chart (d - 1) => WithLp.ofLp z.1)
      (volume : Measure (Chart (d - 1) × Chart (d - 1)))
      (volume : Measure (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let A := ℝ × E
  have hbase := cuspLongBoundChartToBase_measurePreserving (d := d)
  have hfstAA : MeasureTheory.QuasiMeasurePreserving (Prod.fst : A × A → A)
      (volume : Measure (A × A)) (volume : Measure A) := by
    rw [MeasureTheory.Measure.volume_eq_prod A A]
    exact MeasureTheory.Measure.quasiMeasurePreserving_fst
  have h := hfstAA.comp hbase.quasiMeasurePreserving
  convert h using 1
  funext z
  rfl

set_option maxHeartbeats 400000 in
-- The chart a.e. transfers and pointwise generator calculation together exceed the default budget.
/-- Proves equation (sh:eq:long-bound): the longitudinal square has the claimed a.e. generator bound
on the common positive tube. -/
theorem cuspLongitudinalBarrierBound
    {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1)
    (U : Pos d → ℝ) (qa qb : Pos d)
    (geo : CuspGeometrySeparation hd U qa qb)
    (hstand : GKEK.Standing U qa qb)
    (force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable geo.transverse
      (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y))
    (γ P c₀ C₀ : ℝ) (hγ : 0 < γ) (_hP : 0 < P)
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) :
    ∃ C, 0 < C ∧ ∀ ε θ K δ,
      0 < ε → 0 < θ → θ ≤ c₀ / 4 → 1 ≤ K → 0 < δ →
      δ < force.positive.controls.a₁ →
      (∀ Ebar : ℝ → ℝ,
        Ebar 0 = ε * P ^ 2 / 2 →
        (∀ t ∈ Icc 0 δ,
          HasDerivAt Ebar
            (γ * (ε / Real.sqrt (2 * (Ebar t + geo.unstable t)) -
              Real.sqrt (2 * (Ebar t + geo.unstable t)))) t) →
        (∀ t ∈ Icc 0 δ,
          c₀ * (ε + geo.unstable t) ≤ 2 * (Ebar t + geo.unstable t) ∧
            2 * (Ebar t + geo.unstable t) ≤ C₀ * (ε + geo.unstable t)) →
        ∀ᵐ z ∂(volume.restrict
          (cuspTube (cuspTransverseWell geo.transverse geo.saddleRadius)
            (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
            geo.unstable force.positive.controls.k Ebar ε θ K δ)),
          let q := WithLp.ofLp z.1
          let p := WithLp.ofLp z.2
          (1 / p.1) * GKEK.generator U γ ε
            (fun x : ℝ × Phase d =>
              let qx := WithLp.ofLp (geo.chart x.2.q)
              let px := WithLp.ofLp (geo.chart.linearIsometryEquiv x.2.p)
              (px.1 ^ 2 / 2 - geo.unstable qx.1 - Ebar qx.1) ^ 2 /
                (θ ^ 2 * (ε + geo.unstable qx.1) ^ 2))
            (0, cuspChartPhase geo.chart q.1 q.2 p.1 p.2) ≤
              C * ε / (θ ^ 2 * (ε + geo.unstable q.1) ^ (3 / 2 : ℝ)) +
                C * (force.positive.controls.F q.1 +
                  force.positive.controls.C_R * K ^ force.positive.controls.b *
                    (ε ^ force.positive.controls.b +
                      force.positive.controls.k q.1 ^ force.positive.controls.b)) /
                  (θ * (ε + geo.unstable q.1))) := by
  classical
  let b : ℝ := force.positive.controls.b
  let D : ℝ := (16 / 7 : ℝ) ^ b
  let C : ℝ := 2 + 2 * γ * Real.sqrt (2 * C₀) + 2 * D
  have hC : 0 < C := by
    dsimp [C, D]
    positivity
  have hCtwo : 2 ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg (le_of_lt hγ) (Real.sqrt_nonneg (2 * C₀)),
      Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 16 / 7) b]
  have hCD : 2 * D ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg (le_of_lt hγ) (Real.sqrt_nonneg (2 * C₀))]
  refine ⟨C, hC, ?_⟩
  intro ε θ K δ hε hθ hθsmall hK hδ hδa₁ Ebar hEbar0 hode hspeed
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let A := ℝ × E
  let X := Chart (d - 1) × Chart (d - 1)
  let plane := cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse
  let Q : E → E → ℝ := plane.energy
  let W : E → ℝ := plane.potential
  let R : ℝ → E → ℝ := cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse
  let Y : Set E := cuspTransverseWell geo.transverse geo.saddleRadius
  let tube : Set X := cuspTube Y Q geo.unstable force.positive.controls.k Ebar ε θ K δ
  let Ωset : Set (ℝ × E) := Ioo 0 δ ×ˢ Y
  let EbarExt : ℝ → ℝ := cuspLongBoundCenterlineExtension δ Ebar
  have hf : LocallyLipschitz geo.unstable := geo.unstable_convex.locallyLipschitz
  have hW : LocallyLipschitz W := by
    dsimp [W, plane]
    exact cuspLongBoundPlanePotential_locallyLipschitz geo.chart U geo.height
      geo.unstable geo.transverse geo.unstable_convex geo.transverse_convex hstand.lip
  have hR : LocallyLipschitz (fun z : ℝ × E => R z.1 z.2) := by
    dsimp [R]
    exact cuspLongBoundMixedRemainder_locallyLipschitz geo.chart U geo.height
      geo.unstable geo.transverse geo.unstable_convex hstand.lip
  have hEbarExt : LocallyLipschitz EbarExt := by
    dsimp [EbarExt]
    exact cuspLongBoundCenterlineExtension_locallyLipschitz ε δ c₀ C₀ γ hε hδ hc₀
      geo.unstable Ebar hf geo.unstable_nonneg hode hspeed
  have hYopen : IsOpen Y := by
    have hGcont : Continuous geo.transverse :=
      continuousOn_univ.mp (geo.transverse_convex.continuousOn isOpen_univ)
    exact isOpen_lt hGcont continuous_const
  have hΩopen : IsOpen Ωset := isOpen_Ioo.prod hYopen
  have hsplit : ∀ z ∈ Ωset,
      U (geo.chart.symm (WithLp.toLp 2 z)) =
        geo.height - geo.unstable z.1 + W z.2 + R z.1 z.2 := by
    intro z hz
    simp [W, R, plane, cuspPlaneData, cuspMixedRemainder, cuspRemainder]
    ring
  let φ : ℝ → ℝ → E → E → ℝ := fun s e _ _ =>
    cuspLongBoundProfile geo.unstable EbarExt ε θ s e
  have hφLL : LocallyLipschitz (fun z : ((ℝ × E) × (ℝ × E)) =>
      φ z.1.1 z.2.1 z.1.2 z.2.2) := by
    dsimp [φ, EbarExt]
    exact cuspLongBoundProfile_locallyLipschitz d ε θ hε hθ geo.unstable
      (cuspLongBoundCenterlineExtension δ Ebar) hf geo.unstable_nonneg
      (cuspLongBoundCenterlineExtension_locallyLipschitz ε δ c₀ C₀ γ hε hδ hc₀
        geo.unstable Ebar hf geo.unstable_nonneg hode hspeed)
  have hφC2 : ∀ s y, ContDiff ℝ 2
      (fun ev : ℝ × E => φ s ev.1 y ev.2) := by
    intro s y
    have hΩ : 0 < ε + geo.unstable s :=
      lt_of_lt_of_le hε (le_add_of_nonneg_right (geo.unstable_nonneg s))
    have hden : θ ^ 2 * (ε + geo.unstable s) ^ 2 ≠ 0 := by positivity
    dsimp [φ, cuspLongBoundProfile]
    fun_prop
  have hSopen : IsOpen {x : Phase d |
      let q := WithLp.ofLp (geo.chart x.q)
      let p := WithLp.ofLp (geo.chart.linearIsometryEquiv x.p)
      (q.1, q.2) ∈ Ωset ∧ 0 < p.1} := by
    have hqphase : Continuous (Phase.q : Phase d → Pos d) := by
      change Continuous (fun x : Phase d => (WithLp.ofLp x).1)
      exact continuous_fst.comp (WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d))
    have hpphase : Continuous (Phase.p : Phase d → Pos d) := by
      change Continuous (fun x : Phase d => (WithLp.ofLp x).2)
      exact continuous_snd.comp (WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d))
    have hqchart : Continuous (fun x : Phase d => geo.chart x.q) :=
      geo.chart.continuous.comp hqphase
    have hpchart : Continuous (fun x : Phase d => geo.chart.linearIsometryEquiv x.p) :=
      geo.chart.linearIsometryEquiv.continuous.comp hpphase
    have hqcont : Continuous (fun x : Phase d =>
        WithLp.ofLp (geo.chart x.q)) :=
      (WithLp.prod_continuous_ofLp 2 ℝ E).comp hqchart
    have hpbase : Continuous (fun x : Phase d =>
        WithLp.ofLp (geo.chart.linearIsometryEquiv x.p)) :=
      (WithLp.prod_continuous_ofLp 2 ℝ E).comp hpchart
    have hpcont : Continuous (fun x : Phase d =>
        (WithLp.ofLp (geo.chart.linearIsometryEquiv x.p)).1) :=
      continuous_fst.comp hpbase
    change IsOpen ((fun x : Phase d =>
      ((WithLp.ofLp (geo.chart x.q)).1, (WithLp.ofLp (geo.chart x.q)).2)) ⁻¹' Ωset ∩
      {x : Phase d | 0 < (WithLp.ofLp (geo.chart.linearIsometryEquiv x.p)).1})
    exact (hΩopen.preimage hqcont).inter (isOpen_lt continuous_const hpcont)
  have hSmeas : MeasurableSet {x : Phase d |
      let q := WithLp.ofLp (geo.chart x.q)
      let p := WithLp.ofLp (geo.chart.linearIsometryEquiv x.p)
      (q.1, q.2) ∈ Ωset ∧ 0 < p.1} := hSopen.measurableSet
  have hOpPhase := cuspBarrierOperatorIdentity U hstand.lip geo.chart geo.height
    geo.unstable W R Ωset hΩopen hf hW hR hsplit γ ε hγ hε φ hφLL hφC2
  rw [ae_restrict_iff' hSmeas] at hOpPhase
  have hOpChart :=
    (cuspLongBoundChartPhase_measurePreserving geo.chart).quasiMeasurePreserving.ae hOpPhase
  have hforceAmbient : ∀ᵐ z ∂(volume : Measure A),
      z ∈ Ioo 0 force.positive.controls.a₁ ×ˢ geo.transverseDomain →
        |deriv (fun t => R t z.2) z.1| ≤ force.positive.controls.F z.1 +
          force.positive.controls.C_R * (geo.transverse z.2) ^ b ∧
        ‖gradient (fun y => R z.1 y) z.2‖ ≤ force.positive.controls.J z.1 := by
    have htime : MeasurableSet (Ioo (0 : ℝ) force.positive.controls.a₁) := measurableSet_Ioo
    have hmeas := htime.prod geo.transverseDomain_open.measurableSet
    have hfb := force.positive.force_bound
    exact (ae_restrict_iff' hmeas).mp (by simpa [R, b] using hfb)
  have hforceChart := (cuspLongBoundChartConfigQuasiMeasurePreserving (d := d)).ae
    hforceAmbient
  have hfderiv := cuspLongBound_aeDifferentiableAt_of_locallyLipschitz
    (volume : Measure ℝ) geo.unstable hf
  have hfderivChart := (cuspLongBoundChartFirstQuasiMeasurePreserving (d := d)).ae hfderiv
  let kExt : ℝ → ℝ := fun s => force.positive.controls.k (cuspLongBoundClip δ s)
  have hclipCont : Continuous (cuspLongBoundClip δ) := by
    change Continuous (fun s : ℝ => max 0 (min s δ))
    fun_prop
  have hclipRange : ∀ s, cuspLongBoundClip δ s ∈ Ico 0 force.positive.controls.a₁ := by
    intro s
    have hs : cuspLongBoundClip δ s ∈ Icc 0 δ := by
      simp only [cuspLongBoundClip, mem_Icc]
      constructor
      · exact le_max_left _ _
      · exact (max_le_iff.mpr ⟨le_of_lt hδ, min_le_right _ _⟩)
    exact ⟨hs.1, lt_of_le_of_lt hs.2 hδa₁⟩
  have hkExtCont : Continuous kExt := by
    dsimp [kExt]
    exact force.positive.controls.k_locally_lipschitz.continuousOn.comp_continuous
      hclipCont hclipRange
  have hbaseQ : Continuous (fun z : Chart (d - 1) × Chart (d - 1) => WithLp.ofLp z.1) := by
    change Continuous ((WithLp.ofLp : Chart (d - 1) → ℝ × E) ∘ Prod.fst)
    exact (WithLp.prod_continuous_ofLp 2 ℝ E).comp continuous_fst
  have hbaseP : Continuous (fun z : Chart (d - 1) × Chart (d - 1) => WithLp.ofLp z.2) := by
    change Continuous ((WithLp.ofLp : Chart (d - 1) → ℝ × E) ∘ Prod.snd)
    exact (WithLp.prod_continuous_ofLp 2 ℝ E).comp continuous_snd
  have hq1Cont : Continuous (fun z : Chart (d - 1) × Chart (d - 1) => (WithLp.ofLp z.1).1) :=
    continuous_fst.comp hbaseQ
  have hq2Cont : Continuous (fun z : Chart (d - 1) × Chart (d - 1) => (WithLp.ofLp z.1).2) :=
    continuous_snd.comp hbaseQ
  have hp1Cont : Continuous (fun z : Chart (d - 1) × Chart (d - 1) => (WithLp.ofLp z.2).1) :=
    continuous_fst.comp hbaseP
  have hp2Cont : Continuous (fun z : Chart (d - 1) × Chart (d - 1) => (WithLp.ofLp z.2).2) :=
    continuous_snd.comp hbaseP
  have hfCont : Continuous geo.unstable :=
    continuousOn_univ.mp (geo.unstable_convex.continuousOn isOpen_univ)
  have hGCont : Continuous geo.transverse :=
    continuousOn_univ.mp (geo.transverse_convex.continuousOn isOpen_univ)
  have henergyCont : Continuous (fun z : Chart (d - 1) × Chart (d - 1) =>
      Q (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).2) := by
    change Continuous (fun z : Chart (d - 1) × Chart (d - 1) => W (WithLp.ofLp z.1).2 +
      ‖(WithLp.ofLp z.2).2‖ ^ 2 / 2)
    exact (hW.continuous.comp (continuous_snd.comp hbaseQ)).add (by fun_prop)
  have hwidthLeftCont : Continuous (fun z : Chart (d - 1) × Chart (d - 1) =>
      |(WithLp.ofLp z.2).1 ^ 2 / 2 - geo.unstable (WithLp.ofLp z.1).1 -
        EbarExt (WithLp.ofLp z.1).1|) := by
    have hpSq : Continuous (fun z : Chart (d - 1) × Chart (d - 1) =>
        (WithLp.ofLp z.2).1 ^ 2 / 2) := (continuous_pow 2).comp hp1Cont |>.div_const 2
    have hfu : Continuous (fun z : Chart (d - 1) × Chart (d - 1) =>
        geo.unstable (WithLp.ofLp z.1).1) := hfCont.comp hq1Cont
    have hbar : Continuous (fun z : Chart (d - 1) × Chart (d - 1) =>
        EbarExt (WithLp.ofLp z.1).1) := hEbarExt.continuous.comp hq1Cont
    exact continuous_abs.comp ((hpSq.sub hfu).sub hbar)
  have hwidthRightCont : Continuous (fun z : Chart (d - 1) × Chart (d - 1) =>
      θ * (ε + geo.unstable (WithLp.ofLp z.1).1)) := by fun_prop
  have henergyRightCont : Continuous (fun z : Chart (d - 1) × Chart (d - 1) =>
      K * (ε + kExt (WithLp.ofLp z.1).1)) := by fun_prop
  have hTubeAltOpen : IsOpen {z : Chart (d - 1) × Chart (d - 1) |
      0 < (WithLp.ofLp z.1).1 ∧ (WithLp.ofLp z.1).1 < δ ∧
      0 < (WithLp.ofLp z.2).1 ∧
      |(WithLp.ofLp z.2).1 ^ 2 / 2 - geo.unstable (WithLp.ofLp z.1).1 -
        EbarExt (WithLp.ofLp z.1).1| < θ * (ε + geo.unstable (WithLp.ofLp z.1).1) ∧
      geo.transverse (WithLp.ofLp z.1).2 < geo.saddleRadius ∧
      Q (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).2 <
        K * (ε + kExt (WithLp.ofLp z.1).1)} := by
    have hzero : Continuous (fun _ : Chart (d - 1) × Chart (d - 1) => (0 : ℝ)) :=
      continuous_const
    have hdelta : Continuous (fun _ : Chart (d - 1) × Chart (d - 1) => δ) :=
      continuous_const
    have hsaddle : Continuous (fun _ : Chart (d - 1) × Chart (d - 1) => geo.saddleRadius) :=
      continuous_const
    have h1 := isOpen_lt hzero hq1Cont
    have h2 := isOpen_lt hq1Cont hdelta
    have h3 := isOpen_lt hzero hp1Cont
    have h4 := isOpen_lt hwidthLeftCont hwidthRightCont
    have h5 := isOpen_lt (hGCont.comp (continuous_snd.comp hbaseQ)) hsaddle
    have h6 := isOpen_lt henergyCont henergyRightCont
    exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))
  have hTube_eq_alt : tube = {z : X |
      0 < (WithLp.ofLp z.1).1 ∧ (WithLp.ofLp z.1).1 < δ ∧
      0 < (WithLp.ofLp z.2).1 ∧
      |(WithLp.ofLp z.2).1 ^ 2 / 2 - geo.unstable (WithLp.ofLp z.1).1 -
        EbarExt (WithLp.ofLp z.1).1| < θ * (ε + geo.unstable (WithLp.ofLp z.1).1) ∧
      geo.transverse (WithLp.ofLp z.1).2 < geo.saddleRadius ∧
      Q (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).2 <
        K * (ε + kExt (WithLp.ofLp z.1).1)} := by
    ext z
    simp only [tube, cuspTube, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hq0, hqδ, hp0, hwidth, hy, hQ⟩
      have hq : (WithLp.ofLp z.1).1 ∈ Ioo 0 δ := ⟨hq0, hqδ⟩
      have hEeq : EbarExt (WithLp.ofLp z.1).1 = Ebar (WithLp.ofLp z.1).1 := by
        change Ebar (cuspLongBoundClip δ (WithLp.ofLp z.1).1) = Ebar _
        rw [cuspLongBoundClip_eq_of_mem hq]
      have hkEq : kExt (WithLp.ofLp z.1).1 =
          force.positive.controls.k (WithLp.ofLp z.1).1 := by
        change force.positive.controls.k (cuspLongBoundClip δ (WithLp.ofLp z.1).1) = _
        rw [cuspLongBoundClip_eq_of_mem hq]
      refine ⟨hq0, hqδ, hp0, ?_, ?_, ?_⟩
      · rw [← hEeq] at hwidth
        exact hwidth
      · simpa [Y, cuspTransverseWell] using hy
      · rw [← hkEq] at hQ
        exact hQ
    · rintro ⟨hq0, hqδ, hp0, hwidth, hy, hQ⟩
      have hq : (WithLp.ofLp z.1).1 ∈ Ioo 0 δ := ⟨hq0, hqδ⟩
      have hEeq : EbarExt (WithLp.ofLp z.1).1 = Ebar (WithLp.ofLp z.1).1 := by
        change Ebar (cuspLongBoundClip δ (WithLp.ofLp z.1).1) = Ebar _
        rw [cuspLongBoundClip_eq_of_mem hq]
      have hkEq : kExt (WithLp.ofLp z.1).1 =
          force.positive.controls.k (WithLp.ofLp z.1).1 := by
        change force.positive.controls.k (cuspLongBoundClip δ (WithLp.ofLp z.1).1) = _
        rw [cuspLongBoundClip_eq_of_mem hq]
      refine ⟨hq0, hqδ, hp0, ?_, ?_, ?_⟩
      · rw [hEeq] at hwidth
        exact hwidth
      · simpa [Y, cuspTransverseWell] using hy
      · rw [hkEq] at hQ
        exact hQ
  have hTubeMeas : MeasurableSet tube := by
    rw [hTube_eq_alt]
    exact hTubeAltOpen.measurableSet
  have hPhaseQcont : Continuous (fun x : Phase d =>
      (WithLp.ofLp (geo.chart x.q)).1) := by
    have hqphase : Continuous (Phase.q : Phase d → Pos d) := by
      change Continuous (fun x : Phase d => (WithLp.ofLp x).1)
      exact continuous_fst.comp (WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d))
    exact continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 ℝ E).comp
      (geo.chart.continuous.comp hqphase))
  let ψraw : ℝ × Phase d → ℝ := fun x =>
    let qx := WithLp.ofLp (geo.chart x.2.q)
    let px := WithLp.ofLp (geo.chart.linearIsometryEquiv x.2.p)
    (px.1 ^ 2 / 2 - geo.unstable qx.1 - Ebar qx.1) ^ 2 /
      (θ ^ 2 * (ε + geo.unstable qx.1) ^ 2)
  let ψext : ℝ × Phase d → ℝ := fun x =>
    let qx := WithLp.ofLp (geo.chart x.2.q)
    let px := WithLp.ofLp (geo.chart.linearIsometryEquiv x.2.p)
    φ qx.1 (px.1 ^ 2 / 2 - geo.unstable qx.1) qx.2 px.2
  have hAll : ∀ᵐ z ∂(volume : Measure X), z ∈ tube →
      let q := WithLp.ofLp z.1
      let p := WithLp.ofLp z.2
      (1 / p.1) * GKEK.generator U γ ε ψraw
        (0, cuspChartPhase geo.chart q.1 q.2 p.1 p.2) ≤
        C * ε / (θ ^ 2 * (ε + geo.unstable q.1) ^ (3 / 2 : ℝ)) +
          C * (force.positive.controls.F q.1 + force.positive.controls.C_R *
            K ^ force.positive.controls.b *
              (ε ^ force.positive.controls.b +
                force.positive.controls.k q.1 ^ force.positive.controls.b)) /
            (θ * (ε + geo.unstable q.1)) := by
    filter_upwards [hOpChart, hforceChart, hfderivChart] with z hop hforce hfd
    intro hz
    have hztube := hz
    simp only [tube, cuspTube] at hztube
    rcases hztube with ⟨hs, hsδ, hp, hwidth, hy, hQ⟩
    let q : ℝ × E := WithLp.ofLp z.1
    let p : ℝ × E := WithLp.ofLp z.2
    have hqIoo : q.1 ∈ Ioo 0 δ := ⟨hs, hsδ⟩
    have hqIcc : q.1 ∈ Icc 0 δ := ⟨hs.le, hsδ.le⟩
    have hΩpos : 0 < ε + geo.unstable q.1 :=
      lt_of_lt_of_le hε (le_add_of_nonneg_right (geo.unstable_nonneg q.1))
    have hθΩpos : 0 < θ * (ε + geo.unstable q.1) := mul_pos hθ hΩpos
    have hThetaAbs : |p.1 ^ 2 / 2 - geo.unstable q.1 - Ebar q.1| <
        θ * (ε + geo.unstable q.1) := hwidth
    have hyDomain : q.2 ∈ geo.transverseDomain := by
      apply geo.compactSublevel_subset
      apply subset_closure
      exact lt_of_lt_of_le hy geo.saddleRadius_le
    have hforceInput : z.1.ofLp ∈
        Ioo 0 force.positive.controls.a₁ ×ˢ geo.transverseDomain := by
      change z.1.ofLp.1 ∈ Ioo 0 force.positive.controls.a₁ ∧
        z.1.ofLp.2 ∈ geo.transverseDomain
      exact ⟨⟨hs, lt_trans hsδ hδa₁⟩, hyDomain⟩
    have hforcePoint := hforce hforceInput
    have hfdPoint : DifferentiableAt ℝ geo.unstable q.1 := hfd
    have hspeedAt := hspeed q.1 hqIcc
    have hΩnonneg : 0 ≤ ε + geo.unstable q.1 := hΩpos.le
    have hcC : c₀ ≤ C₀ := by
      exact le_of_mul_le_mul_right (hspeedAt.1.trans hspeedAt.2) hΩpos
    have htwotheta : 2 * θ ≤ C₀ := by nlinarith [hcC, hθsmall]
    have hpSqUpper : p.1 ^ 2 ≤ 2 * C₀ * (ε + geo.unstable q.1) := by
      have hThetaUpper := (abs_lt.mp hThetaAbs).2
      nlinarith [hspeedAt.2, hΩnonneg]
    have hEarg : 0 < 2 * (Ebar q.1 + geo.unstable q.1) := by
      have hlow := hspeedAt.1
      have hΩpos' : 0 < ε + geo.unstable q.1 := hΩpos
      nlinarith [hΩpos', hc₀]
    let pbar : ℝ := Real.sqrt (2 * (Ebar q.1 + geo.unstable q.1))
    have hpbar : 0 < pbar := by dsimp [pbar]; exact Real.sqrt_pos.2 hEarg
    have hpbarSq : pbar ^ 2 = 2 * (Ebar q.1 + geo.unstable q.1) := by
      dsimp [pbar]
      exact Real.sq_sqrt hEarg.le
    have hThetaFactor : p.1 ^ 2 / 2 - geo.unstable q.1 - Ebar q.1 =
        (p.1 - pbar) * (p.1 + pbar) / 2 := by
      calc
        p.1 ^ 2 / 2 - geo.unstable q.1 - Ebar q.1 =
            (p.1 ^ 2 - pbar ^ 2) / 2 := by rw [hpbarSq]; ring
        _ = (p.1 - pbar) * (p.1 + pbar) / 2 := by ring
    have hfricFactor :
        γ * (ε / p.1 - p.1) - γ * (ε / pbar - pbar) =
          -γ * (p.1 - pbar) * (1 + ε / (p.1 * pbar)) := by
      have hpne : p.1 ≠ 0 := ne_of_gt hp
      have hpbarne : pbar ≠ 0 := ne_of_gt hpbar
      field_simp [hpne, hpbarne]
      ring_nf
    have hfricNonpos :
        (p.1 ^ 2 / 2 - geo.unstable q.1 - Ebar q.1) *
          (γ * (ε / p.1 - p.1) - γ * (ε / pbar - pbar)) ≤ 0 := by
      rw [hThetaFactor, hfricFactor]
      have hfactor :
          (p.1 - pbar) * (p.1 + pbar) / 2 *
            (-γ * (p.1 - pbar) * (1 + ε / (p.1 * pbar))) =
          -(γ * (p.1 + pbar) * (1 + ε / (p.1 * pbar)) / 2) *
            (p.1 - pbar) ^ 2 := by ring
      rw [hfactor]
      have hcoeff : 0 ≤ γ * (p.1 + pbar) * (1 + ε / (p.1 * pbar)) / 2 := by
        positivity
      have hnonneg := mul_nonneg hcoeff (sq_nonneg (p.1 - pbar))
      calc
        -(γ * (p.1 + pbar) * (1 + ε / (p.1 * pbar)) / 2) * (p.1 - pbar) ^ 2 =
            -(γ * (p.1 + pbar) * (1 + ε / (p.1 * pbar)) / 2 *
              (p.1 - pbar) ^ 2) := by ring
        _ ≤ 0 := neg_nonpos.mpr hnonneg
    have hEbarEq : EbarExt q.1 = Ebar q.1 := by
      dsimp [EbarExt, cuspLongBoundCenterlineExtension]
      rw [cuspLongBoundClip_eq_of_mem hqIoo]
    have hEbarExtODE : HasDerivAt EbarExt
        (γ * (ε / pbar - pbar)) q.1 := by
      have heq : EbarExt =ᶠ[𝓝 q.1] Ebar := by
        filter_upwards [isOpen_Ioo.mem_nhds hqIoo] with t ht
        change Ebar (cuspLongBoundClip δ t) = Ebar t
        rw [cuspLongBoundClip_eq_of_mem ht]
      have hodeAt := hode q.1 hqIcc
      simpa [pbar] using hodeAt.congr_of_eventuallyEq heq
    have hfAt : HasDerivAt geo.unstable (deriv geo.unstable q.1) q.1 :=
      hfdPoint.hasDerivAt
    have hprofileS := cuspLongBoundProfile_deriv_s geo.unstable EbarExt ε θ q.1
      (p.1 ^ 2 / 2 - geo.unstable q.1) (γ * (ε / pbar - pbar))
      (deriv geo.unstable q.1) hEbarExtODE hfAt hθ.ne' hΩpos
    have hden : θ ^ 2 * (ε + geo.unstable q.1) ^ 2 ≠ 0 := by positivity
    have hprofileE := cuspLongBoundProfile_deriv_E geo.unstable EbarExt ε θ q.1
      (p.1 ^ 2 / 2 - geo.unstable q.1) hden
    have hprofileEE := cuspLongBoundProfile_deriv_EE geo.unstable EbarExt ε θ q.1
      (p.1 ^ 2 / 2 - geo.unstable q.1) hden
    have htransverse : cuspTransverseGenerator γ ε W R φ q.1
        (p.1 ^ 2 / 2 - geo.unstable q.1) q.2 p.2 = 0 := by
      simp [cuspTransverseGenerator, φ]
    have hChartQ :
        (WithLp.ofLp (geo.chart (cuspChartPhase geo.chart q.1 q.2 p.1 p.2).q)) = q := by
      simp [cuspChartPhase, Phase.q, Phase.mk, WithLp.ofLp_toLp]
    have hChartP :
        (WithLp.ofLp (geo.chart.linearIsometryEquiv
          (cuspChartPhase geo.chart q.1 q.2 p.1 p.2).p)) = p := by
      simp [cuspChartPhase, Phase.p, Phase.mk, WithLp.ofLp_toLp]
    have hS : cuspChartPhase geo.chart q.1 q.2 p.1 p.2 ∈
        {x : Phase d |
          let qx := WithLp.ofLp (geo.chart x.q)
          let px := WithLp.ofLp (geo.chart.linearIsometryEquiv x.p)
          (qx.1, qx.2) ∈ Ωset ∧ 0 < px.1} := by
      change ((WithLp.ofLp (geo.chart (cuspChartPhase geo.chart q.1 q.2 p.1 p.2).q)).1,
          (WithLp.ofLp (geo.chart (cuspChartPhase geo.chart q.1 q.2 p.1 p.2).q)).2) ∈ Ωset ∧
        0 < (WithLp.ofLp (geo.chart.linearIsometryEquiv
          (cuspChartPhase geo.chart q.1 q.2 p.1 p.2).p)).1
      rw [hChartQ, hChartP]
      exact ⟨⟨hqIoo, hy⟩, hp⟩
    have hopEq := hop (by simpa [q, p] using hS)
    have hopAt : GKEK.generator U γ ε ψext
        (0, cuspChartPhase geo.chart q.1 q.2 p.1 p.2) / p.1 =
        deriv (fun s => φ s (p.1 ^ 2 / 2 - geo.unstable q.1) q.2 p.2) q.1 +
          (γ * (ε / p.1 - p.1) - deriv (fun s => R s q.2) q.1) *
            deriv (fun e => φ q.1 e q.2 p.2) (p.1 ^ 2 / 2 - geo.unstable q.1) +
          γ * ε * p.1 * deriv (deriv fun e => φ q.1 e q.2 p.2)
            (p.1 ^ 2 / 2 - geo.unstable q.1) +
          1 / p.1 * cuspTransverseGenerator γ ε W R φ q.1
            (p.1 ^ 2 / 2 - geo.unstable q.1) q.2 p.2 := by
      simpa [ψext, φ, q, p, cuspChartPhase, Phase.mk, Phase.q, Phase.p,
        WithLp.ofLp_toLp] using hopEq
    have hphaseCoord : Continuous (fun x : ℝ × Phase d =>
        (geo.chart x.2.q).ofLp.1) := hPhaseQcont.comp continuous_snd
    have hphaseAt :
        (geo.chart (cuspChartPhase geo.chart q.1 q.2 p.1 p.2).q).ofLp = q := hChartQ
    have hphaseMem : ∀ᶠ x : ℝ × Phase d in
        𝓝 (0, cuspChartPhase geo.chart q.1 q.2 p.1 p.2),
        (geo.chart x.2.q).ofLp.1 ∈ Ioo 0 δ := by
      have hmem : (geo.chart (cuspChartPhase geo.chart q.1 q.2 p.1 p.2).q).ofLp.1 ∈
          Ioo 0 δ := by rw [hphaseAt]; exact hqIoo
      exact hphaseCoord.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds hmem)
    have hEq : ψraw =ᶠ[𝓝 (0, cuspChartPhase geo.chart q.1 q.2 p.1 p.2)] ψext := by
      filter_upwards [hphaseMem] with x hx
      dsimp [ψraw, ψext, φ, cuspLongBoundProfile, EbarExt,
        cuspLongBoundCenterlineExtension]
      have hclip : cuspLongBoundClip δ (WithLp.fst (geo.chart x.2.q)) =
          WithLp.fst (geo.chart x.2.q) := by
        apply cuspLongBoundClip_eq_of_mem
        simpa using hx
      rw [hclip]
    have hrawEq := cuspLongBoundGenerator_congr_of_eventuallyEq U γ ε ψraw ψext
      (0, cuspChartPhase geo.chart q.1 q.2 p.1 p.2) hEq
    have hscaled :
        1 / p.1 * GKEK.generator U γ ε ψraw
          (0, cuspChartPhase geo.chart q.1 q.2 p.1 p.2) =
        deriv (fun s => φ s (p.1 ^ 2 / 2 - geo.unstable q.1) q.2 p.2) q.1 +
          (γ * (ε / p.1 - p.1) - deriv (fun s => R s q.2) q.1) *
            deriv (fun e => φ q.1 e q.2 p.2) (p.1 ^ 2 / 2 - geo.unstable q.1) +
          γ * ε * p.1 * deriv (deriv fun e => φ q.1 e q.2 p.2)
            (p.1 ^ 2 / 2 - geo.unstable q.1) +
          1 / p.1 * cuspTransverseGenerator γ ε W R φ q.1
            (p.1 ^ 2 / 2 - geo.unstable q.1) q.2 p.2 := by
      calc
        _ = GKEK.generator U γ ε ψext
              (0, cuspChartPhase geo.chart q.1 q.2 p.1 p.2) / p.1 := by
                rw [hrawEq]
                ring
        _ = _ := hopAt
    let Ω : ℝ := ε + geo.unstable q.1
    let deltaE : ℝ := p.1 ^ 2 / 2 - geo.unstable q.1 - Ebar q.1
    let den : ℝ := θ ^ 2 * Ω ^ 2
    let den3 : ℝ := θ ^ 2 * Ω ^ 3
    have hΩeq : Ω = ε + geo.unstable q.1 := rfl
    have hdeltaEabs : |deltaE| ≤ θ * Ω := by
      dsimp [deltaE, Ω]
      exact le_of_lt hThetaAbs
    have hdenPos : 0 < den := by positivity
    have hden3Pos : 0 < den3 := by positivity
    have hratio : |2 * deltaE / den| ≤ 2 / (θ * Ω) := by
      have hnum : |2 * deltaE| ≤ 2 * (θ * Ω) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul_of_nonneg_left hdeltaEabs (by norm_num)
      calc
        |2 * deltaE / den| = |2 * deltaE| / den := by rw [abs_div, abs_of_pos hdenPos]
        _ ≤ (2 * (θ * Ω)) / den := div_le_div_of_nonneg_right hnum hdenPos.le
        _ = 2 / (θ * Ω) := by
          dsimp [den]
          field_simp [ne_of_gt hθ, ne_of_gt hΩpos]
    have hfricScaled :
        2 * deltaE * (γ * (ε / p.1 - p.1) - γ * (ε / pbar - pbar)) / den ≤ 0 := by
      have heq :
          2 * deltaE * (γ * (ε / p.1 - p.1) - γ * (ε / pbar - pbar)) / den =
            (2 / den) * (deltaE * (γ * (ε / p.1 - p.1) - γ * (ε / pbar - pbar))) := by ring
      rw [heq]
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by norm_num) hdenPos.le)
        hfricNonpos
    have hderivNonneg : 0 ≤ deriv geo.unstable q.1 :=
      @cuspLongBoundDerivative_nonneg geo.unstable geo.unstable_convex
        geo.unstable_nonneg geo.unstable_zero q.1 hs
    have hunstable : -2 * deriv geo.unstable q.1 * deltaE ^ 2 / den3 ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ hden3Pos.le
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hderivNonneg)
        (sq_nonneg deltaE)
    have hforceTime : q.1 ∈ Ico 0 force.positive.controls.a₁ :=
      ⟨hs.le, lt_trans hsδ hδa₁⟩
    have hFnonneg : 0 ≤ force.positive.controls.F q.1 :=
      force.positive.controls.F_nonneg q.1 hforceTime
    have hRbound : |deriv (fun s => R s q.2) q.1| ≤
        force.positive.controls.F q.1 + force.positive.controls.C_R *
          geo.transverse q.2 ^ b := by
      simpa [q, R] using hforcePoint.1
    have hforceNonneg : 0 ≤ force.positive.controls.F q.1 +
        force.positive.controls.C_R * geo.transverse q.2 ^ b :=
      add_nonneg hFnonneg (mul_nonneg force.positive.controls.C_R_nonneg
        (Real.rpow_nonneg (geo.transverse_nonneg q.2) b))
    have hforceScaled :
        -2 * deriv (fun s => R s q.2) q.1 * deltaE / den ≤
          2 * (force.positive.controls.F q.1 +
            force.positive.controls.C_R * geo.transverse q.2 ^ b) / (θ * Ω) := by
      have hmul :
          -2 * deriv (fun s => R s q.2) q.1 * deltaE / den =
            -(deriv (fun s => R s q.2) q.1 * (2 * deltaE / den)) := by ring
      rw [hmul]
      calc
        -(deriv (fun s => R s q.2) q.1 * (2 * deltaE / den)) ≤
            |deriv (fun s => R s q.2) q.1| * |2 * deltaE / den| := by
              calc
                _ ≤ |deriv (fun s => R s q.2) q.1 * (2 * deltaE / den)| := by
                  simpa using le_abs_self
                    (-(deriv (fun s => R s q.2) q.1 * (2 * deltaE / den)) : ℝ)
                _ = _ := by rw [abs_mul]
        _ ≤ (force.positive.controls.F q.1 +
            force.positive.controls.C_R * geo.transverse q.2 ^ b) *
              |2 * deltaE / den| :=
              mul_le_mul_of_nonneg_right hRbound (abs_nonneg _)
        _ ≤ (force.positive.controls.F q.1 +
            force.positive.controls.C_R * geo.transverse q.2 ^ b) *
              (2 / (θ * Ω)) :=
              mul_le_mul_of_nonneg_left hratio hforceNonneg
        _ = _ := by ring
    have hDiffusion := cuspLongBoundDiffusionEstimate γ ε θ Ω p.1 C₀
      hγ hε hθ hΩpos hp.le hC₀ hpSqUpper
    have hoperatorEq :
        1 / p.1 * GKEK.generator U γ ε ψraw
          (0, cuspChartPhase geo.chart q.1 q.2 p.1 p.2) =
        2 * deltaE * (γ * (ε / p.1 - p.1) - γ * (ε / pbar - pbar)) / den +
          (-2 * deriv (fun s => R s q.2) q.1 * deltaE / den) +
          (2 * γ * ε * p.1 / den) +
          (-2 * deriv geo.unstable q.1 * deltaE ^ 2 / den3) := by
      rw [hscaled, hprofileS, hprofileE, hprofileEE, htransverse, hEbarEq]
      dsimp [deltaE, Ω, den, den3, φ]
      ring
    have hpointwise :
        1 / p.1 * GKEK.generator U γ ε ψraw
          (0, cuspChartPhase geo.chart q.1 q.2 p.1 p.2) ≤
        2 * γ * Real.sqrt (2 * C₀) * ε /
            (θ ^ 2 * (ε + geo.unstable q.1) ^ (3 / 2 : ℝ)) +
          2 * (force.positive.controls.F q.1 +
            force.positive.controls.C_R * geo.transverse q.2 ^ b) /
            (θ * (ε + geo.unstable q.1)) := by
      calc
        _ = 2 * deltaE * (γ * (ε / p.1 - p.1) - γ * (ε / pbar - pbar)) / den +
            (-2 * deriv (fun s => R s q.2) q.1 * deltaE / den) +
            (2 * γ * ε * p.1 / den) +
            (-2 * deriv geo.unstable q.1 * deltaE ^ 2 / den3) := hoperatorEq
        _ ≤ 0 +
            2 * (force.positive.controls.F q.1 +
              force.positive.controls.C_R * geo.transverse q.2 ^ b) / (θ * Ω) +
            2 * γ * ε * p.1 / den + 0 := by
              have hleft := add_le_add hfricScaled hforceScaled
              have hright :
                  2 * γ * ε * p.1 / den +
                    (-2 * deriv geo.unstable q.1 * deltaE ^ 2 / den3) ≤
                  2 * γ * ε * p.1 / den + 0 :=
                add_le_add (show 2 * γ * ε * p.1 / den ≤ 2 * γ * ε * p.1 / den from le_rfl)
                  hunstable
              calc
                _ = (2 * deltaE *
                    (γ * (ε / p.1 - p.1) - γ * (ε / pbar - pbar)) / den +
                    (-2 * deriv (fun s => R s q.2) q.1 * deltaE / den)) +
                    (2 * γ * ε * p.1 / den +
                    (-2 * deriv geo.unstable q.1 * deltaE ^ 2 / den3)) := by ring
                _ ≤ (0 +
                    2 * (force.positive.controls.F q.1 +
                      force.positive.controls.C_R * geo.transverse q.2 ^ b) / (θ * Ω)) +
                    (2 * γ * ε * p.1 / den + 0) := add_le_add hleft hright
                _ = 0 +
                    2 * (force.positive.controls.F q.1 +
                      force.positive.controls.C_R * geo.transverse q.2 ^ b) / (θ * Ω) +
                    2 * γ * ε * p.1 / den + 0 := by ring
        _ = 2 * γ * ε * p.1 / den +
            2 * (force.positive.controls.F q.1 +
              force.positive.controls.C_R * geo.transverse q.2 ^ b) / (θ * Ω) := by ring
        _ ≤ 2 * γ * Real.sqrt (2 * C₀) * ε /
            (θ ^ 2 * (ε + geo.unstable q.1) ^ (3 / 2 : ℝ)) +
            2 * (force.positive.controls.F q.1 +
              force.positive.controls.C_R * geo.transverse q.2 ^ b) /
            (θ * (ε + geo.unstable q.1)) := by
              exact add_le_add hDiffusion le_rfl
    have hzeroIco : (0 : ℝ) ∈ Ico 0 force.positive.controls.a₁ :=
      ⟨le_rfl, force.positive.controls.a₁_pos⟩
    have hkNonneg : 0 ≤ force.positive.controls.k q.1 := by
      have hk := force.positive.controls.k_monotone hzeroIco hforceTime hs.le
      rw [force.positive.controls.k_zero] at hk
      exact hk
    have hKnonneg : 0 ≤ K := le_trans (by norm_num) hK
    have hWlower :=
      (cuspPlaneProfileComparison hd U (cuspLongBoundGeometryData geo)).2 q.2 hy |>.1
    have hWleQ : W q.2 ≤ Q q.2 p.2 := by
      dsimp [W, Q, plane, cuspPlaneData]
      exact le_add_of_nonneg_right (by positivity)
    have hGupper : geo.transverse q.2 ≤
        (16 / 7 : ℝ) * K * max ε (force.positive.controls.k q.1) := by
      have hGle : geo.transverse q.2 ≤ (8 / 7 : ℝ) * Q q.2 p.2 := by
        calc
          geo.transverse q.2 = (8 / 7 : ℝ) * (7 * geo.transverse q.2 / 8) := by ring
          _ ≤ (8 / 7 : ℝ) * W q.2 :=
            mul_le_mul_of_nonneg_left hWlower (by norm_num)
          _ ≤ (8 / 7 : ℝ) * Q q.2 p.2 :=
            mul_le_mul_of_nonneg_left hWleQ (by norm_num)
      have hsumMax : ε + force.positive.controls.k q.1 ≤
          2 * max ε (force.positive.controls.k q.1) := by
        rcases le_total ε (force.positive.controls.k q.1) with h | h
        · rw [max_eq_right h]
          linarith
        · rw [max_eq_left h]
          linarith
      have hKsum := mul_le_mul_of_nonneg_left hsumMax hKnonneg
      calc
        geo.transverse q.2 ≤ (8 / 7 : ℝ) * Q q.2 p.2 := hGle
        _ ≤ (8 / 7 : ℝ) * (K * (ε + force.positive.controls.k q.1)) :=
          mul_le_mul_of_nonneg_left hQ.le (by positivity)
        _ ≤ (8 / 7 : ℝ) * (K *
            (2 * max ε (force.positive.controls.k q.1))) :=
          mul_le_mul_of_nonneg_left hKsum (by norm_num)
        _ = (16 / 7 : ℝ) * K * max ε (force.positive.controls.k q.1) := by ring
    have hGpow : geo.transverse q.2 ^ b ≤
        D * K ^ b * (ε ^ b + force.positive.controls.k q.1 ^ b) := by
      have hkmax : 0 ≤ max ε (force.positive.controls.k q.1) :=
        le_max_of_le_left hε.le
      have hfirst := Real.rpow_le_rpow (geo.transverse_nonneg q.2) hGupper
        force.positive.controls.b_pos.le
      have hproduct :
          ((16 / 7 : ℝ) * K * max ε (force.positive.controls.k q.1)) ^ b =
            (16 / 7 : ℝ) ^ b * K ^ b *
              max ε (force.positive.controls.k q.1) ^ b := by
        rw [Real.mul_rpow (by positivity) hkmax,
          Real.mul_rpow (by norm_num) hKnonneg]
      have hmaxpow : max ε (force.positive.controls.k q.1) ^ b ≤
          ε ^ b + force.positive.controls.k q.1 ^ b := by
        rw [Real.rpow_max hε.le hkNonneg force.positive.controls.b_pos.le]
        exact max_le_add_of_nonneg (Real.rpow_nonneg hε.le b)
          (Real.rpow_nonneg hkNonneg b)
      calc
        geo.transverse q.2 ^ b ≤
            ((16 / 7 : ℝ) * K * max ε (force.positive.controls.k q.1)) ^ b := hfirst
        _ = (16 / 7 : ℝ) ^ b * K ^ b *
            max ε (force.positive.controls.k q.1) ^ b := hproduct
        _ ≤ (16 / 7 : ℝ) ^ b * K ^ b *
            (ε ^ b + force.positive.controls.k q.1 ^ b) :=
          mul_le_mul_of_nonneg_left hmaxpow
            (mul_nonneg (Real.rpow_nonneg (by norm_num) b)
              (Real.rpow_nonneg hKnonneg b))
        _ = D * K ^ b * (ε ^ b + force.positive.controls.k q.1 ^ b) := by
          rfl
    have hDnonneg : 0 ≤ D := Real.rpow_nonneg (by norm_num) b
    have hKpow : 0 ≤ K ^ b := Real.rpow_nonneg hKnonneg b
    have hsumPow : 0 ≤ ε ^ b + force.positive.controls.k q.1 ^ b :=
      add_nonneg (Real.rpow_nonneg hε.le b) (Real.rpow_nonneg hkNonneg b)
    have hforceNum :
        2 * (force.positive.controls.F q.1 +
          force.positive.controls.C_R * geo.transverse q.2 ^ b) ≤
        C * (force.positive.controls.F q.1 + force.positive.controls.C_R * K ^ b *
          (ε ^ b + force.positive.controls.k q.1 ^ b)) := by
      have hFpart : 2 * force.positive.controls.F q.1 ≤
          C * force.positive.controls.F q.1 :=
        mul_le_mul_of_nonneg_right hCtwo hFnonneg
      have hGpart : 2 * force.positive.controls.C_R * geo.transverse q.2 ^ b ≤
          C * force.positive.controls.C_R * K ^ b *
            (ε ^ b + force.positive.controls.k q.1 ^ b) := by
        calc
          2 * force.positive.controls.C_R * geo.transverse q.2 ^ b ≤
              2 * force.positive.controls.C_R *
                (D * K ^ b * (ε ^ b + force.positive.controls.k q.1 ^ b)) :=
            mul_le_mul_of_nonneg_left hGpow
              (mul_nonneg (by norm_num) force.positive.controls.C_R_nonneg)
          _ = (2 * D) *
              (force.positive.controls.C_R * K ^ b *
                (ε ^ b + force.positive.controls.k q.1 ^ b)) := by ring
          _ ≤ C * (force.positive.controls.C_R * K ^ b *
              (ε ^ b + force.positive.controls.k q.1 ^ b)) :=
            mul_le_mul_of_nonneg_right hCD
              (mul_nonneg (mul_nonneg force.positive.controls.C_R_nonneg hKpow)
                hsumPow)
          _ = _ := by ring
      calc
        _ = 2 * force.positive.controls.F q.1 +
              2 * force.positive.controls.C_R * geo.transverse q.2 ^ b := by ring
        _ ≤ _ := add_le_add hFpart hGpart
        _ = _ := by ring
    have hdiffConst : 2 * γ * Real.sqrt (2 * C₀) ≤ C := by
      have hcoef : 0 ≤ 2 * γ * Real.sqrt (2 * C₀) := by positivity
      dsimp [C]
      linarith only [hcoef, hDnonneg]
    have hdiffNum := mul_le_mul_of_nonneg_right hdiffConst hε.le
    have hdiffBound := div_le_div_of_nonneg_right hdiffNum (by positivity :
      0 ≤ θ ^ 2 * (ε + geo.unstable q.1) ^ (3 / 2 : ℝ))
    have hforceBound := div_le_div_of_nonneg_right hforceNum hθΩpos.le
    calc
      1 / p.1 * GKEK.generator U γ ε ψraw
          (0, cuspChartPhase geo.chart q.1 q.2 p.1 p.2) ≤
          2 * γ * Real.sqrt (2 * C₀) * ε /
              (θ ^ 2 * (ε + geo.unstable q.1) ^ (3 / 2 : ℝ)) +
            2 * (force.positive.controls.F q.1 +
              force.positive.controls.C_R * geo.transverse q.2 ^ b) /
              (θ * (ε + geo.unstable q.1)) := hpointwise
      _ ≤ C * ε / (θ ^ 2 * (ε + geo.unstable q.1) ^ (3 / 2 : ℝ)) +
            C * (force.positive.controls.F q.1 +
              force.positive.controls.C_R * K ^ b *
                (ε ^ b + force.positive.controls.k q.1 ^ b)) /
              (θ * (ε + geo.unstable q.1)) := add_le_add hdiffBound hforceBound
  rw [ae_restrict_iff' hTubeMeas]
  simpa [tube, Q, Y, plane, ψraw] using hAll

end GKEK.Internal.Cusp

end
