/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Helper.Cusp.Defs
public import GeometricKineticEK.Helper.Cusp.ShEqMixedRemainder
public import GeometricKineticEK.Helper.Cusp.ShEqProfileThermal
public import GeometricKineticEK.Helper.Cusp.ShEqProfileLimits

/-!
# General-force witnesses for the separable cusp split

The force witnesses step in the proof of Corollary (sh:cor:split). -/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Interval

namespace GKEK.Internal.Examples.Cusp

private lemma cuspSplitSideSharp {g : ℝ → ℝ} (hsharp : GKEK.Internal.Cusp.CuspSharpProfile g)
    {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ)) :
    Tendsto (fun t : ℝ => g (σ * t) / t ^ 2) (𝓝[>] 0) atTop := by
  have hσcases : σ = -1 ∨ σ = 1 := by
    simpa using hσ
  have hσsq : σ ^ 2 = 1 := by
    rcases hσcases with h | h <;> simp [h]
  have hσne : σ ≠ 0 := by
    rcases hσcases with h | h <;> simp [h]
  have hmap : Tendsto (fun t : ℝ => σ * t) (𝓝[>] 0)
      (nhdsWithin 0 ({0}ᶜ : Set ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
      have hcont : Continuous (fun t : ℝ => σ * t) := by fun_prop
      simpa using hcont.continuousAt.tendsto.mono_left hle
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_ne_zero hσne (ne_of_gt ht)
  have h := hsharp.comp hmap
  change Tendsto (fun t : ℝ => g (σ * t) / (σ * t) ^ 2) (𝓝[>] 0) atTop at h
  have heq : (fun t : ℝ => g (σ * t) / (σ * t) ^ 2) =
      fun t => g (σ * t) / t ^ 2 := by
    funext t
    rw [mul_pow, hσsq]
    simp
  rw [heq] at h
  exact h

private lemma cuspSplitSideConvex {g : ℝ → ℝ} (hconvex : ConvexOn ℝ Set.univ g)
    (σ : ℝ) : ConvexOn ℝ Set.univ (fun t : ℝ => g (σ * t)) := by
  convert hconvex.comp_linearMap (LinearMap.mul ℝ ℝ σ) using 1 <;>
    ext t <;> simp

private lemma cuspSplitActionScale {g : ℝ → ℝ} (hconvex : ConvexOn ℝ Set.univ g)
    (hnonneg : ∀ t, 0 ≤ g t) (hzero : g 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => g t / t ^ 2) (𝓝[>] 0) atTop)
    {a₀ : ℝ} (ha₀ : 0 < a₀) :
    Tendsto (fun δ : ℝ => GKEK.Internal.Cusp.cuspProfileAction g δ / δ ^ 2)
      (𝓝[>] 0) atTop := by
  have hδ : 0 < a₀ / 2 := by linarith
  have hδa₀ : a₀ / 2 < a₀ := by linarith
  exact (GKEK.Internal.Cusp.profileLimits g hconvex hnonneg hzero hsharp
    ha₀ hδ hδa₀).1

private lemma cuspSplitActionExit {g : ℝ → ℝ} (hconvex : ConvexOn ℝ Set.univ g)
    (hnonneg : ∀ t, 0 ≤ g t) (hzero : g 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => g t / t ^ 2) (𝓝[>] 0) atTop)
    {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) :
    ∀ η, 0 < η → ∃ δ₀, 0 < δ₀ ∧ δ₀ ≤ a₁ ∧
      ∀ δ ∈ Ioo 0 δ₀, δ ^ 2 / GKEK.Internal.Cusp.cuspProfileAction g δ < η := by
  have hscale := cuspSplitActionScale hconvex hnonneg hzero hsharp ha₀
  have hDpos : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      0 < GKEK.Internal.Cusp.cuspProfileAction g δ := by
    filter_upwards [hscale.eventually_gt_atTop 1, self_mem_nhdsWithin] with δ hratio hδ
    have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
    have hlt : δ ^ 2 < GKEK.Internal.Cusp.cuspProfileAction g δ :=
      (one_lt_div₀ hδ2).mp hratio
    exact lt_trans hδ2 hlt
  have hinv := tendsto_inv_atTop_zero.comp hscale
  have heqInv : (fun δ : ℝ =>
      (GKEK.Internal.Cusp.cuspProfileAction g δ / δ ^ 2)⁻¹) =ᶠ[𝓝[>] 0]
      fun δ => δ ^ 2 / GKEK.Internal.Cusp.cuspProfileAction g δ := by
    filter_upwards [hDpos, self_mem_nhdsWithin] with δ hD hδ
    field_simp [ne_of_gt hD, ne_of_gt hδ]
  have hratio : Tendsto
      (fun δ : ℝ => δ ^ 2 / GKEK.Internal.Cusp.cuspProfileAction g δ)
      (𝓝[>] 0) (𝓝 0) := hinv.congr' heqInv
  intro η hη
  have hnear : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      δ ^ 2 / GKEK.Internal.Cusp.cuspProfileAction g δ < η :=
    hratio.eventually (Iio_mem_nhds hη)
  obtain ⟨V, hV, hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnear
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
  let δ₀ := min r a₁
  refine ⟨δ₀, lt_min hr ha₁, min_le_right r a₁, ?_⟩
  intro δ hδ
  have hδr : δ < r := lt_of_lt_of_le hδ.2 (min_le_left r a₁)
  have hδball : δ ∈ Metric.ball (0 : ℝ) r := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hδ.1] using hδr
  exact hVsub ⟨hball hδball, hδ.1⟩

private lemma cuspSplitRemainderDerivatives {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {qa qb : GKEK.Pos d}
    (geo : GKEK.Internal.Cusp.CuspGeometrySeparation hd U qa qb)
    (hRzero : ∀ s ∈ Ioo (-geo.radius) geo.radius, ∀ y ∈ geo.transverseDomain,
      GKEK.Internal.Cusp.cuspMixedRemainder geo.chart U geo.height geo.unstable
        geo.transverse s y = 0)
    {σ s : ℝ} {y : EuclideanSpace ℝ (Fin (d - 1))}
    (hs : σ * s ∈ Ioo (-geo.radius) geo.radius) (hy : y ∈ geo.transverseDomain) :
    deriv (fun t : ℝ => GKEK.Internal.Cusp.cuspMixedRemainder geo.chart U geo.height
      geo.unstable geo.transverse (σ * t) y) s = 0 ∧
    gradient (fun z : EuclideanSpace ℝ (Fin (d - 1)) =>
      GKEK.Internal.Cusp.cuspMixedRemainder geo.chart U geo.height geo.unstable
        geo.transverse (σ * s) z) y = 0 := by
  have htimeOpen : IsOpen {t : ℝ | σ * t ∈ Ioo (-geo.radius) geo.radius} :=
    isOpen_Ioo.preimage (continuous_const.mul continuous_id)
  have htimeEq : (fun t : ℝ => GKEK.Internal.Cusp.cuspMixedRemainder geo.chart U
      geo.height geo.unstable geo.transverse (σ * t) y) =ᶠ[𝓝 s]
      fun _ => (0 : ℝ) := by
    filter_upwards [htimeOpen.mem_nhds hs] with t ht
    exact hRzero (σ * t) ht y hy
  have hderiv : HasDerivAt
      (fun t : ℝ => GKEK.Internal.Cusp.cuspMixedRemainder geo.chart U geo.height
        geo.unstable geo.transverse (σ * t) y) 0 s :=
    (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq htimeEq
  have hspaceEq : (fun z : EuclideanSpace ℝ (Fin (d - 1)) =>
      GKEK.Internal.Cusp.cuspMixedRemainder geo.chart U geo.height geo.unstable
        geo.transverse (σ * s) z) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    filter_upwards [geo.transverseDomain_open.mem_nhds hy] with z hz
    exact hRzero (σ * s) hs z hz
  have hgradient : HasGradientAt
      (fun z : EuclideanSpace ℝ (Fin (d - 1)) =>
        GKEK.Internal.Cusp.cuspMixedRemainder geo.chart U geo.height geo.unstable
          geo.transverse (σ * s) z) 0 y :=
    (hasGradientAt_const y (0 : ℝ)).congr_of_eventuallyEq hspaceEq
  exact ⟨hderiv.deriv, by simpa using hgradient.gradient⟩

private noncomputable def cuspSplitControls {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {qa qb : GKEK.Pos d}
    (geo : GKEK.Internal.Cusp.CuspGeometrySeparation hd U qa qb)
    (σ b : ℝ) (ha₁ : 0 < geo.radius / 2) (ha₁lt : geo.radius / 2 < geo.radius)
    (hb : 0 < b) :
    GKEK.Internal.Cusp.CuspForceControls geo.radius
      (fun t => geo.unstable (σ * t))
      (GKEK.Internal.Cusp.cuspProfileAction (fun t => geo.unstable (σ * t))) := by
  refine {
    a₁ := geo.radius / 2
    b := b
    C_R := 0
    F := fun _ => 0
    J := fun _ => 0
    k := fun t => t ^ 2
    a₁_pos := ha₁
    a₁_lt := ha₁lt
    b_pos := hb
    C_R_nonneg := le_rfl
    F_measurable := by fun_prop
    J_measurable := by fun_prop
    F_nonneg := by simp
    J_nonneg := by simp
    F_locally_bounded := by
      intro K hKcompact hK
      exact ⟨0, by simp⟩
    J_locally_bounded := by
      intro K hKcompact hK
      exact ⟨0, by simp⟩
    k_monotone := by
      intro x hx y hy hxy
      simpa [pow_two] using mul_self_le_mul_self hx.1 hxy
    k_locally_lipschitz := by
      have hcont : ContDiffOn ℝ 1 (fun t : ℝ => t ^ 2) (Ico 0 (geo.radius / 2)) :=
        (contDiff_id.pow 2).contDiffOn
      exact hcont.locallyLipschitzOn (convex_Ico 0 (geo.radius / 2))
    k_zero := by simp
    k_pos := by
      intro t ht
      exact sq_pos_of_pos ht.1
  }

private lemma cuspSplitThermalLimit {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {qa qb : GKEK.Pos d}
    (geo : GKEK.Internal.Cusp.CuspGeometrySeparation hd U qa qb)
    (hsharp : GKEK.Internal.Cusp.CuspSharpProfile geo.unstable)
    {σ δ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ)) (hδ : 0 < δ) (hδr : δ < geo.radius) :
    Tendsto (fun ε : ℝ => ∫ t in Ioc (0 : ℝ) δ,
      ε / (Real.sqrt (ε + geo.unstable (σ * t)) * (ε + t ^ 2)) ∂volume)
      (𝓝[>] 0) (𝓝 0) := by
  let f : ℝ → ℝ := fun t => geo.unstable (σ * t)
  have hconvex : ConvexOn ℝ Set.univ f := by
    simpa [f] using cuspSplitSideConvex geo.unstable_convex σ
  have hnonneg : ∀ t, 0 ≤ f t := fun t => geo.unstable_nonneg _
  have hzero : f 0 = 0 := by simp [f, geo.unstable_zero]
  have hsideSharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop := by
    simpa [f] using cuspSplitSideSharp hsharp hσ
  have hthermal := (GKEK.Internal.Cusp.profileThermal f hconvex hnonneg hzero
    hsideSharp geo.radius_pos hδ hδr).1
  have heq : (fun ε : ℝ => ∫ t in Ioc (0 : ℝ) δ,
      ε / (Real.sqrt (ε + f t) * (ε + t ^ 2)) ∂volume) =ᶠ[𝓝[>] 0]
      fun ε => ε * ∫ t in Icc (0 : ℝ) δ,
        (Real.sqrt (ε + f t) * (ε + t ^ 2))⁻¹ ∂volume := by
    filter_upwards [] with ε
    rw [← integral_Icc_eq_integral_Ioc, ← integral_const_mul]
    congr 1
  exact hthermal.congr' heq.symm

private lemma cuspSplitThermalOrdered {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {qa qb : GKEK.Pos d}
    (geo : GKEK.Internal.Cusp.CuspGeometrySeparation hd U qa qb)
    (hsharp : GKEK.Internal.Cusp.CuspSharpProfile geo.unstable)
    {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ)) :
    GKEK.Internal.Cusp.CuspOrderedLimitZero (geo.radius / 2) (fun ε δ =>
      ∫ t in Ioc (0 : ℝ) δ,
        ε / (Real.sqrt (ε + geo.unstable (σ * t)) * (ε + t ^ 2)) ∂volume) := by
  have ha₁ : 0 < geo.radius / 2 := by linarith [geo.radius_pos]
  have ha₁lt : geo.radius / 2 < geo.radius := by linarith [geo.radius_pos]
  intro η hη
  refine ⟨geo.radius / 2, ha₁, le_rfl, ?_⟩
  intro δ hδ
  have hδr : δ < geo.radius := lt_trans hδ.2 ha₁lt
  have hlim := cuspSplitThermalLimit geo hsharp hσ hδ.1 hδr
  have hnear : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∫ t in Ioc (0 : ℝ) δ,
        ε / (Real.sqrt (ε + geo.unstable (σ * t)) * (ε + t ^ 2)) ∂volume) < η :=
    hlim.eventually (Iio_mem_nhds hη)
  obtain ⟨V, hV, hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnear
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨r, hr, ?_⟩
  intro ε hε
  have hεball : ε ∈ Metric.ball (0 : ℝ) r := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε.1] using hε.2
  exact hVsub ⟨hball hεball, hε.1⟩

private lemma cuspSplitSignedInside {a₀ σ t : ℝ} (_ha₀ : 0 < a₀)
    (hσ : σ = -1 ∨ σ = 1) (ht : 0 < t) (hta₀ : t < a₀) :
    σ * t ∈ Ioo (-a₀) a₀ := by
  rcases hσ with rfl | rfl
  · constructor <;> linarith
  · constructor <;> linarith

private noncomputable def cuspSplitForceSide {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {qa qb : GKEK.Pos d}
    (geo : GKEK.Internal.Cusp.CuspGeometrySeparation hd U qa qb)
    (hsharp : GKEK.Internal.Cusp.CuspSharpProfile geo.unstable)
    (hRzero : ∀ s ∈ Ioo (-geo.radius) geo.radius, ∀ y ∈ geo.transverseDomain,
      GKEK.Internal.Cusp.cuspMixedRemainder geo.chart U geo.height geo.unstable
        geo.transverse s y = 0)
    (σ b : ℝ) (hσ : σ ∈ ({-1, 1} : Set ℝ)) (hb : 0 < b) :
    GKEK.Internal.Cusp.CuspGeneralForceSide geo.radius σ geo.transverseDomain
      geo.unstable geo.transverse
      (fun s y => GKEK.Internal.Cusp.cuspMixedRemainder geo.chart U geo.height
        geo.unstable geo.transverse s y) := by
  have ha₁ : 0 < geo.radius / 2 := by linarith [geo.radius_pos]
  have ha₁lt : geo.radius / 2 < geo.radius := by linarith [geo.radius_pos]
  let controls := cuspSplitControls geo σ b ha₁ ha₁lt hb
  refine {
    controls := controls
    force_bound := ?_
    exit_small := ?_
    longitudinal_integrand := ?_
    transverse_integrand := ?_
  }
  · rw [ae_restrict_iff' (measurableSet_Ioo.prod geo.transverseDomain_open.measurableSet)]
    apply Filter.Eventually.of_forall
    rintro ⟨s, y⟩ hmem
    rcases hmem with ⟨hs, hy⟩
    have hsRadius : s < geo.radius := lt_trans hs.2 ha₁lt
    have hsSigned : σ * s ∈ Ioo (-geo.radius) geo.radius :=
      cuspSplitSignedInside geo.radius_pos (by simpa using hσ) hs.1 hsRadius
    obtain ⟨hderiv, hgradient⟩ :=
      cuspSplitRemainderDerivatives geo hRzero hsSigned hy
    constructor
    · simpa [controls, cuspSplitControls] using hderiv
    · simpa [controls, cuspSplitControls] using hgradient
  · intro η hη
    obtain ⟨δ₀, hδ₀, hδ₀a, hsmall⟩ :=
      cuspSplitActionExit
        (cuspSplitSideConvex geo.unstable_convex σ)
        (fun t => geo.unstable_nonneg (σ * t))
        (by simp [geo.unstable_zero])
        (cuspSplitSideSharp hsharp hσ) geo.radius_pos ha₁ η hη
    refine ⟨δ₀, hδ₀, hδ₀a, ?_⟩
    intro δ hδ
    simpa [controls, cuspSplitControls] using hsmall δ hδ
  · intro η hη
    refine ⟨geo.radius / 2, ha₁, le_rfl, ?_⟩
    intro δ hδ
    refine ⟨1, by norm_num, ?_⟩
    intro ε hε
    simpa only [controls, cuspSplitControls, zero_add, zero_mul, zero_div, integral_zero,
      mul_zero] using hη
  · simpa [controls, cuspSplitControls] using
      cuspSplitThermalOrdered geo hsharp hσ



/-- Proves the force witnesses step in the proof of Corollary (sh:cor:split). -/
theorem cuspSplitForceWitnesses {d : ℕ} (hd : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1) (U :
  GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d) (geo : GKEK.Internal.Cusp.CuspGeometrySeparation hd U qa
  qb) (hsharp : GKEK.Internal.Cusp.CuspSharpProfile geo.unstable) (hRzero : ∀ s ∈ Ioo
  (-geo.radius) geo.radius, ∀ y ∈ geo.transverseDomain, GKEK.Internal.Cusp.cuspMixedRemainder
  geo.chart U geo.height geo.unstable geo.transverse s y = 0) : ∀ b : ℝ, 0 < b → ∃ force :
  GKEK.Internal.Cusp.CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable
  geo.transverse (fun s y => GKEK.Internal.Cusp.cuspMixedRemainder geo.chart U geo.height
  geo.unstable geo.transverse s y), 0 < force.negative.controls.a₁ ∧ force.negative.controls.a₁
  < geo.radius ∧ force.negative.controls.b = b ∧ force.negative.controls.C_R = 0 ∧
  force.negative.controls.F = (fun _ => 0) ∧ force.negative.controls.J = (fun _ => 0) ∧
  force.negative.controls.k = (fun t => t ^ 2) ∧ 0 < force.positive.controls.a₁ ∧
  force.positive.controls.a₁ < geo.radius ∧ force.positive.controls.b = b ∧
  force.positive.controls.C_R = 0 ∧ force.positive.controls.F = (fun _ => 0) ∧
  force.positive.controls.J = (fun _ => 0) ∧ force.positive.controls.k = (fun t => t ^ 2) ∧ (∀ η
  > 0, ∃ δ₀, 0 < δ₀ ∧ δ₀ ≤ force.negative.controls.a₁ ∧ ∀ δ ∈ Ioo 0 δ₀,
  (force.negative.controls.k δ + (∫ t in Ioc 0 δ, force.negative.controls.F t ∂volume) +
  force.negative.controls.C_R * δ * (force.negative.controls.k δ) ^ force.negative.controls.b) /
  GKEK.Internal.Cusp.cuspProfileAction (fun t => geo.unstable (-1 * t)) δ < η) ∧ (∀ η > 0, ∃ δ₀,
  0 < δ₀ ∧ δ₀ ≤ force.positive.controls.a₁ ∧ ∀ δ ∈ Ioo 0 δ₀, (force.positive.controls.k δ + (∫ t
  in Ioc 0 δ, force.positive.controls.F t ∂volume) + force.positive.controls.C_R * δ *
  (force.positive.controls.k δ) ^ force.positive.controls.b) /
  GKEK.Internal.Cusp.cuspProfileAction (fun t => geo.unstable (1 * t)) δ < η) ∧
  GKEK.Internal.Cusp.CuspOrderedLimitZero force.negative.controls.a₁ (fun ε δ => geo.unstable
  (-1 * δ) / GKEK.Internal.Cusp.cuspProfileAction (fun t => geo.unstable (-1 * t)) δ * (∫ t in
  Ioc 0 δ, (force.negative.controls.F t + force.negative.controls.C_R * (ε ^
  force.negative.controls.b + (force.negative.controls.k t) ^ force.negative.controls.b)) / (ε +
  geo.unstable (-1 * t)) ∂volume)) ∧ GKEK.Internal.Cusp.CuspOrderedLimitZero
  force.positive.controls.a₁ (fun ε δ => geo.unstable (1 * δ) /
  GKEK.Internal.Cusp.cuspProfileAction (fun t => geo.unstable (1 * t)) δ * (∫ t in Ioc 0 δ,
  (force.positive.controls.F t + force.positive.controls.C_R * (ε ^ force.positive.controls.b +
  (force.positive.controls.k t) ^ force.positive.controls.b)) / (ε + geo.unstable (1 * t))
  ∂volume)) ∧ GKEK.Internal.Cusp.CuspOrderedLimitZero force.negative.controls.a₁ (fun ε δ => ∫ t
  in Ioc 0 δ, (ε + (force.negative.controls.J t) ^ 2) / (Real.sqrt (ε + geo.unstable (-1 * t)) *
  (ε + force.negative.controls.k t)) ∂volume) ∧ GKEK.Internal.Cusp.CuspOrderedLimitZero
  force.positive.controls.a₁ (fun ε δ => ∫ t in Ioc 0 δ, (ε + (force.positive.controls.J t) ^ 2)
  / (Real.sqrt (ε + geo.unstable (1 * t)) * (ε + force.positive.controls.k t)) ∂volume) ∧ (∀ δ ∈
  Ioo (0 : ℝ) force.negative.controls.a₁, Filter.Tendsto (fun ε : ℝ => ∫ t in Ioc (0 : ℝ) δ, (ε
  + (force.negative.controls.J t) ^ 2) / (Real.sqrt (ε + geo.unstable (-1 * t)) * (ε +
  force.negative.controls.k t)) ∂volume) (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧ (∀ δ ∈ Ioo (0 : ℝ)
  force.positive.controls.a₁, Filter.Tendsto (fun ε : ℝ => ∫ t in Ioc (0 : ℝ) δ, (ε +
  (force.positive.controls.J t) ^ 2) / (Real.sqrt (ε + geo.unstable t) * (ε +
  force.positive.controls.k t)) ∂volume) (𝓝[>] (0 : ℝ)) (𝓝 0)) := by
  intro b hb
  let negative := cuspSplitForceSide geo hsharp hRzero (-1) b (by simp) hb
  let positive := cuspSplitForceSide geo hsharp hRzero 1 b (by simp) hb
  let force : GKEK.Internal.Cusp.CuspGeneralForceData geo.radius geo.transverseDomain
      geo.unstable geo.transverse
      (fun s y => GKEK.Internal.Cusp.cuspMixedRemainder geo.chart U geo.height
        geo.unstable geo.transverse s y) := ⟨negative, positive⟩
  refine ⟨force, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 0 < negative.controls.a₁
    exact negative.controls.a₁_pos
  · change negative.controls.a₁ < geo.radius
    exact negative.controls.a₁_lt
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change 0 < positive.controls.a₁
    exact positive.controls.a₁_pos
  · change positive.controls.a₁ < geo.radius
    exact positive.controls.a₁_lt
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact negative.exit_small
  · exact positive.exit_small
  · exact negative.longitudinal_integrand
  · exact positive.longitudinal_integrand
  · exact negative.transverse_integrand
  · exact positive.transverse_integrand
  · constructor
    · intro δ hδ
      rcases hδ with ⟨hδpos, hδlt⟩
      have hδlt' : δ < geo.radius / 2 := by
        simpa [force, negative, cuspSplitForceSide, cuspSplitControls] using hδlt
      have hδr : δ < geo.radius := lt_trans hδlt' (by linarith [geo.radius_pos])
      simpa [force, negative, cuspSplitForceSide, cuspSplitControls] using
        cuspSplitThermalLimit geo hsharp (σ := -1) (by simp) hδpos hδr
    · intro δ hδ
      rcases hδ with ⟨hδpos, hδlt⟩
      have hδlt' : δ < geo.radius / 2 := by
        simpa [force, positive, cuspSplitForceSide, cuspSplitControls] using hδlt
      have hδr : δ < geo.radius := lt_trans hδlt' (by linarith [geo.radius_pos])
      simpa [force, positive, cuspSplitForceSide, cuspSplitControls] using
        cuspSplitThermalLimit geo hsharp (σ := 1) (by simp) hδpos hδr

end GKEK.Internal.Examples.Cusp

end
