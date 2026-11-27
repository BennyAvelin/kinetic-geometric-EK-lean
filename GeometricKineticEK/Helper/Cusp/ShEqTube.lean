/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs
public import GeometricKineticEK.Helper.Cusp.ShEqWidth
public import GeometricKineticEK.Helper.Cusp.ShLemCurve
public import GeometricKineticEK.Helper.Cusp.ShLemGibbsCuspSpecialization

/-!
# Positive-momentum tube and face geometry

Equation (sh:eq:tube). -/

@[expose] public section

open Filter Set

namespace GKEK.Internal.Cusp

/-- Partial result for equation (sh:eq:tube): choose a common positive-speed centerline, comparable
speed constants, and a width coefficient. -/
theorem cuspTubeCenterlinePartial {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable geo.transverse
      (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y))
    (hsharp : Filter.Tendsto (fun t : ℝ => geo.unstable t / t ^ 2)
      (nhdsWithin 0 (Ioi 0)) atTop)
    (γ P : ℝ) (hγ : 0 < γ) (hP : 0 < P) :
    ∃ δbar c₀ C₀ ε₀ c₂ thetaStar, ∃ Ebar : ℝ → ℝ → ℝ,
      0 < δbar ∧ 0 < c₀ ∧ 0 < C₀ ∧ c₀ ≤ C₀ ∧ thetaStar ≤ c₀ / 4 ∧
      δbar ≤ force.positive.controls.a₁ ∧ 0 < ε₀ ∧ 0 < c₂ ∧
      0 < thetaStar ∧ 2 * thetaStar ≤ c₂ ∧
      (∀ ε ∈ Ioo 0 ε₀,
        Ebar ε 0 = ε * P ^ 2 / 2 ∧
        ∀ t ∈ Icc 0 δbar,
          HasDerivAt (Ebar ε)
            (γ * (ε / Real.sqrt (2 * (Ebar ε t + geo.unstable t)) -
              Real.sqrt (2 * (Ebar ε t + geo.unstable t)))) t) ∧
      (∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc 0 δbar,
        c₀ * (ε + geo.unstable t) ≤ 2 * (Ebar ε t + geo.unstable t) ∧
          2 * (Ebar ε t + geo.unstable t) ≤ C₀ * (ε + geo.unstable t)) ∧
      Filter.Tendsto
        (fun δ => thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
      (∀ δ ∈ Ioc 0 δbar, 0 < geo.unstable δ) ∧
      ∀ δ ∈ Ioc 0 δbar, ∃ εδ, 0 < εδ ∧ εδ ≤ geo.unstable δ ∧
        ∀ ε ∈ Ioo 0 (min ε₀ εδ),
          Ebar ε δ ≤ -2 * c₂ * γ * cuspProfileAction geo.unstable δ := by
  obtain ⟨δ₀, c, C, c₁, ε₀, Ebar, hδ₀, hc, hC, hc₁, hε₀, hcurve⟩ :=
    cuspCurveAndExitLoss geo.unstable geo.unstable_convex geo.unstable_zero
      geo.unstable_nonneg hsharp P γ hP hγ
  let c₀ : ℝ := min c C
  let C₀ : ℝ := max c C
  let c₂ : ℝ := c₁ / 4
  let thetaStar : ℝ := min (c₀ / 4) (c₂ / 2)
  have hc₀ : 0 < c₀ := by
    dsimp [c₀]
    exact lt_min hc hC
  have hC₀ : 0 < C₀ := by
    dsimp [C₀]
    exact lt_of_lt_of_le hC (le_max_right c C)
  have hc₀C₀ : c₀ ≤ C₀ := by
    dsimp [c₀, C₀]
    exact min_le_max
  have hc₂ : 0 < c₂ := by
    dsimp [c₂]
    positivity
  have htheta : 0 < thetaStar := by
    dsimp [thetaStar]
    exact lt_min (by positivity) (by positivity)
  have htheta₀ : thetaStar ≤ c₀ / 4 := by
    dsimp [thetaStar]
    exact min_le_left _ _
  have htheta₂ : thetaStar ≤ c₂ / 2 := by
    dsimp [thetaStar]
    exact min_le_right _ _
  have hthetaBound : 2 * thetaStar ≤ c₂ := by
    calc
      2 * thetaStar ≤ 2 * (c₂ / 2) :=
        mul_le_mul_of_nonneg_left htheta₂ (by norm_num)
      _ = c₂ := by ring
  have hratioEventually : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
      (2 : ℝ) ≤ geo.unstable t / t ^ 2 := hsharp.eventually_ge_atTop 2
  have hratioNhds : ∀ᶠ t : ℝ in nhds 0,
      t ∈ Ioi 0 → (2 : ℝ) ≤ geo.unstable t / t ^ 2 :=
    eventually_nhdsWithin_iff.mp hratioEventually
  obtain ⟨r₀, hr₀, hnear⟩ := Metric.eventually_nhds_iff.mp hratioNhds
  let δbar : ℝ := min (δ₀ / 2) (min (force.positive.controls.a₁ / 2) (r₀ / 2))
  have hδbar : 0 < δbar := by
    dsimp [δbar]
    have hδ : 0 < δ₀ / 2 := by linarith
    have ha : 0 < force.positive.controls.a₁ / 2 := by
      linarith [force.positive.controls.a₁_pos]
    have hr : 0 < r₀ / 2 := by linarith [hr₀]
    exact lt_min hδ (lt_min ha hr)
  have hδbar₀ : δbar < δ₀ := by
    dsimp [δbar]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδbarr₀ : δbar < r₀ := by
    dsimp [δbar]
    have h₁ := min_le_right (δ₀ / 2) (min (force.positive.controls.a₁ / 2) (r₀ / 2))
    have h₂ := min_le_right (force.positive.controls.a₁ / 2) (r₀ / 2)
    linarith [h₁.trans h₂]
  have hδbara₁ : δbar ≤ force.positive.controls.a₁ := by
    dsimp [δbar]
    have h₁ := min_le_right (δ₀ / 2)
      (min (force.positive.controls.a₁ / 2) (r₀ / 2))
    have h₂ := min_le_left (force.positive.controls.a₁ / 2) (r₀ / 2)
    linarith [h₁.trans h₂, force.positive.controls.a₁_pos]
  have hIcc (t : ℝ) (ht : t ∈ Icc 0 δbar) : t ∈ Icc 0 δ₀ := by
    constructor
    · exact ht.1
    · exact le_trans ht.2 (le_of_lt hδbar₀)
  have hprofilePos : ∀ δ ∈ Ioc 0 δbar, 0 < geo.unstable δ := by
    intro δ hδ
    have hdist : dist δ 0 < r₀ := by
      simpa [Real.dist_eq, abs_of_pos hδ.1] using lt_of_le_of_lt hδ.2 hδbarr₀
    have hratio := hnear hdist hδ.1
    have hδsq : 0 < δ ^ 2 := pow_pos hδ.1 2
    have hmul : 2 * δ ^ 2 ≤ geo.unstable δ := (le_div_iff₀ hδsq).mp hratio
    exact lt_of_lt_of_le (by positivity) hmul
  have hDnonneg (δ : ℝ) : 0 ≤ cuspProfileAction geo.unstable δ := by
    rw [cuspProfileAction]
    exact MeasureTheory.setIntegral_nonneg measurableSet_Icc
      (fun _ _ => Real.sqrt_nonneg _)
  have hwidth := cuspTubeWidthLimit (a₀ := geo.radius) geo.unstable
    force.positive.controls.k
    geo.unstable_convex geo.unstable_nonneg geo.unstable_zero hsharp thetaStar γ htheta hγ
  refine ⟨δbar, c₀, C₀, ε₀, c₂, thetaStar, Ebar,
    hδbar, hc₀, hC₀, hc₀C₀, htheta₀, hδbara₁, hε₀, hc₂, htheta,
    hthetaBound, ?_, ?_, hwidth.1, hprofilePos, ?_⟩
  · intro ε hε
    rcases hcurve ε hε with ⟨hinit, hode, _⟩
    exact ⟨hinit, fun t ht => hode t (hIcc t ht)⟩
  · intro ε hε t ht
    rcases hcurve ε hε with ⟨_, _, hspeed, _⟩
    have hs := hspeed ε hε t (hIcc t ht)
    have hΩ : 0 ≤ ε + geo.unstable t := by
      exact add_nonneg hε.1.le (geo.unstable_nonneg t)
    constructor
    · calc
        c₀ * (ε + geo.unstable t) ≤ c * (ε + geo.unstable t) :=
          mul_le_mul_of_nonneg_right (show c₀ ≤ c by dsimp [c₀]; exact min_le_left _ _) hΩ
        _ ≤ 2 * (Ebar ε t + geo.unstable t) := hs.1
    · calc
        2 * (Ebar ε t + geo.unstable t) ≤ C * (ε + geo.unstable t) := hs.2
        _ ≤ C₀ * (ε + geo.unstable t) :=
          mul_le_mul_of_nonneg_right (show C ≤ C₀ by dsimp [C₀]; exact le_max_right _ _) hΩ
  · intro δ hδ
    have hεtest : ε₀ / 2 ∈ Ioo 0 ε₀ := by
      constructor <;> linarith [hε₀]
    rcases hcurve (ε₀ / 2) hεtest with ⟨_, _, _, hexit⟩
    rcases hexit δ ⟨hδ.1, lt_of_le_of_lt hδ.2 hδbar₀⟩ with
      ⟨εδ, hεδ, hexitBound⟩
    have hfunstable : 0 < geo.unstable δ := hprofilePos δ hδ
    let εδ' : ℝ := min εδ (geo.unstable δ)
    have hεδ' : 0 < εδ' := by
      dsimp [εδ']
      exact lt_min hεδ hfunstable
    have hεδ'f : εδ' ≤ geo.unstable δ := min_le_right _ _
    have hεδ'ε : εδ' ≤ εδ := min_le_left _ _
    refine ⟨εδ', hεδ', hεδ'f, ?_⟩
    intro ε hε
    have hεold : ε ∈ Ioo 0 (min ε₀ εδ) := by
      refine ⟨hε.1, ?_⟩
      have hmin : min ε₀ εδ' ≤ min ε₀ εδ :=
        min_le_min le_rfl hεδ'ε
      exact lt_of_lt_of_le hε.2 hmin
    have hD : 0 ≤ cuspProfileAction geo.unstable δ := hDnonneg δ
    have hγD : 0 ≤ γ * cuspProfileAction geo.unstable δ :=
      mul_nonneg hγ.le hD
    have hstrength : -c₁ * γ * cuspProfileAction geo.unstable δ ≤
        -2 * c₂ * γ * cuspProfileAction geo.unstable δ := by
      dsimp [c₂]
      nlinarith [mul_nonneg hc₁.le hγD]
    exact (hexitBound ε hεold).trans hstrength

/-- The closure of a tube remains in the closed longitudinal slab and the closed transverse well.
This is the elementary coordinate part of the boundary analysis in equation (sh:eq:tube). -/
private theorem cuspTubeClosureCoordinates {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (k : ℝ → ℝ) (Ebar : ℝ → ℝ) (ε θ K δ : ℝ) :
    closure (cuspTube (cuspTransverseWell geo.transverse geo.saddleRadius)
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
      geo.unstable k Ebar ε θ K δ) ⊆
      {z | (WithLp.ofLp z.1).1 ∈ Icc 0 δ ∧
        (WithLp.ofLp z.1).2 ∈ closure (cuspTransverseWell geo.transverse geo.saddleRadius)} := by
  let q₁ : Chart (d - 1) × Chart (d - 1) → ℝ := fun z => (WithLp.ofLp z.1).1
  let y : Chart (d - 1) × Chart (d - 1) → EuclideanSpace ℝ (Fin (d - 1)) :=
    fun z => (WithLp.ofLp z.1).2
  have hq₁ : Continuous q₁ := by fun_prop
  have hy : Continuous y := by fun_prop
  have hclosed : IsClosed {z | q₁ z ∈ Icc 0 δ ∧ y z ∈
      closure (cuspTransverseWell geo.transverse geo.saddleRadius)} := by
    exact (isClosed_Icc.preimage hq₁).inter (isClosed_closure.preimage hy)
  have hTube :
      cuspTube (cuspTransverseWell geo.transverse geo.saddleRadius)
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
        geo.unstable k Ebar ε θ K δ ⊆
      {z | q₁ z ∈ Icc 0 δ ∧ y z ∈
        closure (cuspTransverseWell geo.transverse geo.saddleRadius)} := by
    intro z hz
    have hz' := hz
    simp only [cuspTube, Set.mem_ofPred_eq] at hz'
    rcases hz' with ⟨hqpos, hqδ, hp, hwidth, hyY, hQ⟩
    simp only [Set.mem_ofPred_eq, q₁, y]
    exact ⟨⟨le_of_lt hqpos, le_of_lt hqδ⟩, subset_closure hyY⟩
  have hclosure := closure_minimal hTube hclosed
  intro z hz
  exact hclosure hz

/-- If the cusp potential stays above the terminal level on the longitudinal slab, no point in the
closed tube belongs to either terminal. This is the terminal-avoidance part of equation
(sh:eq:tube). -/
private theorem cuspTubeClosureAvoidsTerminals {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (lam : ℝ) (A B : Set (Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (k : ℝ → ℝ) (Ebar : ℝ → ℝ) (ε θ K δ : ℝ)
    (hδradius : δ < geo.radius)
    (hsmall : ∀ t ∈ Icc 0 δ,
      geo.unstable t ≤ geo.saddleRadius ∧
        geo.unstable t + geo.modulus (geo.unstable t) < geo.height - lam) :
    ∀ z ∈ closure (cuspTube (cuspTransverseWell geo.transverse geo.saddleRadius)
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
      geo.unstable k Ebar ε θ K δ),
      cuspChartPhase geo.chart (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2
        (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2 ∉ A ∪ B := by
  have hGcontinuous : Continuous geo.transverse :=
    continuousOn_univ.mp (geo.transverse_convex.continuousOn isOpen_univ)
  have hYbound : ∀ y ∈ closure (cuspTransverseWell geo.transverse geo.saddleRadius),
      0 ≤ geo.transverse y ∧ geo.transverse y ≤ geo.saddleRadius := by
    have hnonnegClosed : IsClosed {y | geo.transverse y ≤ geo.saddleRadius} :=
      isClosed_le hGcontinuous continuous_const
    have hYsubset : cuspTransverseWell geo.transverse geo.saddleRadius ⊆
        {y | geo.transverse y ≤ geo.saddleRadius} := by
      intro y hy
      change geo.transverse y < geo.saddleRadius at hy
      exact le_of_lt hy
    have hclosure := closure_minimal hYsubset hnonnegClosed
    intro y hy
    exact ⟨geo.transverse_nonneg y, hclosure hy⟩
  have hYdomain : closure (cuspTransverseWell geo.transverse geo.saddleRadius) ⊆
      geo.transverseDomain := by
    have hsubset : cuspTransverseWell geo.transverse geo.saddleRadius ⊆
        {y | geo.transverse y < geo.compactRadius} := by
      intro y hy
      exact lt_of_lt_of_le hy geo.saddleRadius_le
    exact (closure_mono hsubset).trans geo.compactSublevel_subset
  have hcoords := cuspTubeClosureCoordinates hd U qa qb geo k Ebar ε θ K δ
  intro z hz hzTerm
  let q := WithLp.ofLp z.1
  let p := WithLp.ofLp z.2
  have hq := (hcoords hz).1
  have hyclosure := (hcoords hz).2
  have hyDomain := hYdomain hyclosure
  have hGy := hYbound (WithLp.ofLp z.1).2 hyclosure
  have hqSplit : q.1 ∈ Ioo (-geo.radius) geo.radius := by
    constructor
    · linarith [hq.1, geo.radius_pos]
    · exact lt_of_le_of_lt hq.2 hδradius
  have hsplit := geo.split q.1 hqSplit q.2 hyDomain
  have hmodY := geo.modulus_eighth (geo.transverse q.2)
    ⟨hGy.1, hGy.2⟩
  have hmodQ := geo.modulus_eighth (geo.unstable q.1)
    ⟨geo.unstable_nonneg q.1, hsmall q.1 hq |>.1⟩
  have hUgt : lam < U (geo.chart.symm (WithLp.toLp 2 (q.1, q.2))) := by
    have habs := abs_le.mp hsplit
    have hbase : geo.height - geo.unstable q.1 + geo.transverse q.2 -
        (geo.modulus (geo.unstable q.1) + geo.modulus (geo.transverse q.2)) ≤
        U (geo.chart.symm (WithLp.toLp 2 (q.1, q.2))) := by
      linarith [habs.1]
    have hGrem : 7 * geo.transverse q.2 / 8 ≤
        geo.transverse q.2 - geo.modulus (geo.transverse q.2) := by
      linarith
    have hqrem : geo.unstable q.1 + geo.modulus (geo.unstable q.1) <
        geo.height - lam := hsmall q.1 hq |>.2
    linarith
  have hphaseq :
      (cuspChartPhase geo.chart q.1 q.2 p.1 p.2).q =
        geo.chart.symm (WithLp.toLp 2 (q.1, q.2)) := by
    simp [cuspChartPhase, Phase.q, Phase.mk]
  have hhamLower : U (geo.chart.symm (WithLp.toLp 2 (q.1, q.2))) ≤
      GKEK.ham U (cuspChartPhase geo.chart q.1 q.2 p.1 p.2) := by
    rw [GKEK.ham, hphaseq]
    exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by norm_num))
  have hUham : lam < GKEK.ham U (cuspChartPhase geo.chart q.1 q.2 p.1 p.2) :=
    lt_of_lt_of_le hUgt hhamLower
  have hnotWell (x : Phase d) (hx : x ∈ GKEK.well U lam (Phase.mk qa 0)) :
      GKEK.ham U x ≤ lam := by
    have hset : x ∈ {y : Phase d | GKEK.ham U y ≤ lam} := by
      change x ∈ connectedComponentIn {y : Phase d | GKEK.ham U y ≤ lam}
        (Phase.mk qa 0) at hx
      exact connectedComponentIn_subset {y : Phase d | GKEK.ham U y ≤ lam}
        (Phase.mk qa 0) hx
    exact hset
  rcases hzTerm with hzA | hzB
  · have hwell := hnotWell _ (hA.2 hzA)
    have hphase : cuspChartPhase geo.chart q.1 q.2 p.1 p.2 =
        cuspChartPhase geo.chart (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2
          (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2 := rfl
    rw [← hphase] at hUham
    exact (not_lt_of_ge hwell) hUham
  · have hnotWellB (x : Phase d) (hx : x ∈ GKEK.well U lam (Phase.mk qb 0)) :
        GKEK.ham U x ≤ lam := by
      have hset : x ∈ {y : Phase d | GKEK.ham U y ≤ lam} := by
        change x ∈ connectedComponentIn {y : Phase d | GKEK.ham U y ≤ lam}
          (Phase.mk qb 0) at hx
        exact connectedComponentIn_subset {y : Phase d | GKEK.ham U y ≤ lam}
          (Phase.mk qb 0) hx
      exact hset
    have hwell := hnotWellB _ (hB.2 hzB)
    have hphase : cuspChartPhase geo.chart q.1 q.2 p.1 p.2 =
        cuspChartPhase geo.chart (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2
          (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2 := rfl
    rw [← hphase] at hUham
    exact (not_lt_of_ge hwell) hUham

/-- Adapts the separated geometry fields to the local geometry record consumed by the Gibbs
specialization. -/
private def cuspTubeGeometryData {d : ℕ}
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

/-- The Gibbs estimate supplies compact transverse energy sublevels below the cutoff used by the
fixed tube. -/
private theorem cuspTubeCompactTransverseSublevels {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (hstand : GKEK.Standing U qa qb) :
    ∀ t, t < 7 * geo.saddleRadius / 8 →
      IsCompact {z : EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1)) |
        z.1 ∈ closure (cuspTransverseWell geo.transverse geo.saddleRadius) ∧
          (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy z.1 z.2 ≤ t} ∧
      {z | z.1 ∈ closure (cuspTransverseWell geo.transverse geo.saddleRadius) ∧
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy z.1 z.2 ≤ t} ⊆
        cuspTransverseWell geo.transverse geo.saddleRadius ×ˢ Set.univ := by
  let gdata := cuspTubeGeometryData geo
  obtain ⟨S, hG, hrstar, hY₀, hW, _, hcompact⟩ :=
    cuspPlaneGibbsSpecialization hd U gdata hstand.lip
  let Y := cuspTransverseWell geo.transverse geo.saddleRadius
  have hY : cuspGibbsWell S = Y := by
    ext y
    constructor
    · intro hy
      change y ∈ S.Y₀ ∧ S.G y < S.rstar at hy
      rw [hG, hrstar, hY₀] at hy
      exact hy.2
    · intro hy
      change geo.transverse y < geo.saddleRadius at hy
      have hcompactProfile : geo.transverse y < geo.compactRadius :=
        lt_of_lt_of_le hy geo.saddleRadius_le
      have hdomain := geo.compactSublevel_subset (subset_closure hcompactProfile)
      change y ∈ S.Y₀ ∧ S.G y < S.rstar
      rw [hY₀, hG, hrstar]
      exact ⟨hdomain, hy⟩
  have hclosureY : closure (cuspGibbsWell S) = closure Y := congrArg closure hY
  have henergy (y v : EuclideanSpace ℝ (Fin (d - 1))) :
      cuspTransverseEnergy S.W y v =
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy y v := by
    simp [cuspTransverseEnergy, cuspPlaneData, gdata, cuspTubeGeometryData, hW]
  intro t ht
  have ht' : t < 7 * S.rstar / 8 := by
    rw [hrstar]
    simpa [gdata, cuspTubeGeometryData] using ht
  have h := hcompact t ht'
  constructor
  · simpa only [hclosureY, henergy] using h.1
  · simpa only [hY, henergy] using h.2

/-- Shrink the positive longitudinal interval so that the cusp potential is above any fixed
level below the saddle height. -/
private theorem cuspTubePotentialGapInterval {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1} {U : Pos d → ℝ}
    {qa qb : Pos d} (geo : CuspGeometrySeparation hd U qa qb)
    (lam : ℝ) (hlam : lam < geo.height) :
    ∃ δ : ℝ, 0 < δ ∧ δ < geo.radius ∧
      ∀ t ∈ Icc 0 δ,
        geo.unstable t ≤ geo.saddleRadius ∧
          geo.unstable t + geo.modulus (geo.unstable t) < geo.height - lam := by
  have hgap : 0 < geo.height - lam := sub_pos.mpr hlam
  let b : ℝ := min geo.saddleRadius ((geo.height - lam) * 8 / 9)
  have hb : 0 < b := by
    dsimp [b]
    apply lt_min geo.saddleRadius_pos
    positivity
  have hfcontinuous : Continuous geo.unstable :=
    continuousOn_univ.mp (geo.unstable_convex.continuousOn isOpen_univ)
  have hevent : ∀ᶠ t : ℝ in nhds 0, geo.unstable t ∈ Iio b :=
    hfcontinuous.continuousAt.eventually
      (Iio_mem_nhds (by rw [geo.unstable_zero]; exact hb))
  obtain ⟨r, hr, hnear⟩ := Metric.eventually_nhds_iff.mp hevent
  let δ : ℝ := min (geo.radius / 2) (r / 2)
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min (by linarith [geo.radius_pos]) (by linarith [hr])
  have hδr : δ < r := by
    dsimp [δ]
    linarith [min_le_right (geo.radius / 2) (r / 2), hr]
  have hδradius : δ < geo.radius := by
    dsimp [δ]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith [geo.radius_pos])
  refine ⟨δ, hδ, hδradius, ?_⟩
  intro t ht
  have hdist : dist t 0 < r := by
    simpa [Real.dist_eq, abs_of_nonneg ht.1] using lt_of_le_of_lt ht.2 hδr
  have hft : geo.unstable t < b := hnear hdist
  have hftSaddle : geo.unstable t ≤ geo.saddleRadius :=
    le_of_lt (lt_of_lt_of_le hft (min_le_left _ _))
  have hmodulus := geo.modulus_eighth (geo.unstable t)
    ⟨geo.unstable_nonneg t, hftSaddle⟩
  refine ⟨hftSaddle, ?_⟩
  have hftgap : geo.unstable t < (geo.height - lam) * 8 / 9 :=
    lt_of_lt_of_le hft (min_le_right _ _)
  nlinarith

/-- For each fixed cutoff K, both the relative energy width and the transverse force width are
small on one common interval at the cusp. -/
private theorem cuspTubeChooseDeltaK {d : ℕ}
    {a₀ : ℝ} {Y₀ : Set (EuclideanSpace ℝ (Fin (d - 1)))}
    {f : ℝ → ℝ} {G : EuclideanSpace ℝ (Fin (d - 1)) → ℝ}
    {R : ℝ → EuclideanSpace ℝ (Fin (d - 1)) → ℝ}
    (force : CuspGeneralForceData (d := d) a₀ Y₀ f G R)
    (thetaStar γ c₀ rstar K : ℝ)
    (hc₀ : 0 < c₀)
    (hrstar : 0 < rstar) (hK : 1 ≤ K)
    (hwidth : Filter.Tendsto
      (fun δ => thetaStar * γ * cuspProfileAction f δ / f δ)
      (nhdsWithin 0 (Ioi 0)) (nhds 0)) :
    ∃ δK, 0 < δK ∧ δK ≤ force.positive.controls.a₁ ∧
      ∀ δ ∈ Ioo 0 δK,
        thetaStar * γ * cuspProfileAction f δ / f δ ≤ c₀ / 4 ∧
        0 ≤ force.positive.controls.k δ ∧
        K * force.positive.controls.k δ < 7 * rstar / 32 := by
  let hc := force.positive.controls
  have hKpos : 0 < K := by linarith
  have hkContinuousOn : ContinuousOn hc.k (Ico 0 hc.a₁) := hc.k_locally_lipschitz.continuousOn
  have hkzero : (0 : ℝ) ∈ Ico 0 hc.a₁ := ⟨le_rfl, hc.a₁_pos⟩
  have hkAt : ContinuousWithinAt hc.k (Ico 0 hc.a₁) 0 :=
    hkContinuousOn.continuousWithinAt hkzero
  have hktend : Filter.Tendsto hc.k (nhdsWithin 0 (Ico 0 hc.a₁)) (nhds 0) := by
    simpa only [ContinuousWithinAt, hc.k_zero] using hkAt
  have hthetaEvent : ∀ᶠ δ in nhdsWithin 0 (Ioi 0),
      thetaStar * γ * cuspProfileAction f δ / f δ < c₀ / 4 :=
    hwidth.eventually (Iio_mem_nhds (by linarith))
  let κ : ℝ := 7 * rstar / (32 * K)
  have hκ : 0 < κ := by
    dsimp [κ]
    positivity
  have hkEvent : ∀ᶠ δ in nhdsWithin 0 (Ico 0 hc.a₁), hc.k δ < κ :=
    hktend.eventually (Iio_mem_nhds hκ)
  have hthetaEventNhds : ∀ᶠ δ in nhds 0,
      δ ∈ Ioi 0 → thetaStar * γ * cuspProfileAction f δ / f δ < c₀ / 4 :=
    eventually_nhdsWithin_iff.mp hthetaEvent
  have hkEventNhds : ∀ᶠ δ in nhds 0, δ ∈ Ico 0 hc.a₁ → hc.k δ < κ :=
    eventually_nhdsWithin_iff.mp hkEvent
  have hEventNhds : ∀ᶠ δ in nhds 0,
      (δ ∈ Ioi 0 → thetaStar * γ * cuspProfileAction f δ / f δ < c₀ / 4) ∧
        (δ ∈ Ico 0 hc.a₁ → hc.k δ < κ) :=
    hthetaEventNhds.and hkEventNhds
  obtain ⟨r, hr, hnear⟩ := Metric.eventually_nhds_iff.mp hEventNhds
  let δK : ℝ := min (hc.a₁ / 2) (r / 2)
  have hδK : 0 < δK := by
    dsimp [δK]
    exact lt_min (by linarith [hc.a₁_pos]) (by linarith [hr])
  have hδKa₁ : δK ≤ hc.a₁ := by
    dsimp [δK]
    exact le_trans (min_le_left _ _) (by linarith [hc.a₁_pos])
  refine ⟨δK, hδK, hδKa₁, ?_⟩
  intro δ hδ
  have hdist : dist δ 0 < r := by
    have hδKr : δK < r := by
      dsimp [δK]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith [hr])
    simpa [Real.dist_eq, abs_of_pos hδ.1] using lt_trans hδ.2 hδKr
  have hδco : δ ∈ Ico 0 hc.a₁ :=
    ⟨hδ.1.le, lt_of_lt_of_le hδ.2 hδKa₁⟩
  rcases hnear hdist with ⟨hθevent, hkevent⟩
  have hθ := hθevent hδ.1
  have hk := hkevent hδco
  have hkNonneg : 0 ≤ hc.k δ := by
    rw [← hc.k_zero]
    exact hc.k_monotone hkzero hδco hδ.1.le
  have hKk : K * hc.k δ < 7 * rstar / 32 := by
    calc
      K * hc.k δ < K * κ := mul_lt_mul_of_pos_left hk hKpos
      _ = 7 * rstar / 32 := by
        dsimp [κ]
        field_simp
  exact ⟨le_of_lt hθ, hkNonneg, hKk⟩

/-- The strict tube inequalities and the centerline speed bounds imply the advertised speed
comparison on the tube closure. -/
private theorem cuspTubeClosureSpeedBounds {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (k : ℝ → ℝ) (Ebar : ℝ → ℝ) (ε θ K δ c₀ C₀ : ℝ)
    (hε : 0 < ε) (hc₀ : 0 < c₀) (hθsmall : θ ≤ c₀ / 4)
    (hc₀C₀ : c₀ ≤ C₀)
    (hspeed : ∀ t ∈ Icc 0 δ,
      c₀ * (ε + geo.unstable t) ≤ 2 * (Ebar t + geo.unstable t) ∧
        2 * (Ebar t + geo.unstable t) ≤ C₀ * (ε + geo.unstable t)) :
    ∀ z ∈ closure (cuspTube (cuspTransverseWell geo.transverse geo.saddleRadius)
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
      geo.unstable k Ebar ε θ K δ),
      0 ≤ (WithLp.ofLp z.1).1 ∧ (WithLp.ofLp z.1).1 ≤ δ ∧
      0 ≤ (WithLp.ofLp z.2).1 ∧
      c₀ / 2 * (ε + geo.unstable (WithLp.ofLp z.1).1) ≤ (WithLp.ofLp z.2).1 ^ 2 ∧
      (WithLp.ofLp z.2).1 ^ 2 ≤ 2 * C₀ *
        (ε + geo.unstable (WithLp.ofLp z.1).1) := by
  let q₁ : Chart (d - 1) × Chart (d - 1) → ℝ := fun z => (WithLp.ofLp z.1).1
  let p₁ : Chart (d - 1) × Chart (d - 1) → ℝ := fun z => (WithLp.ofLp z.2).1
  have hqcont : Continuous q₁ := by fun_prop
  have hpcont : Continuous p₁ := by fun_prop
  have hfcont : Continuous geo.unstable :=
    continuousOn_univ.mp (geo.unstable_convex.continuousOn isOpen_univ)
  have hΩcont : Continuous (fun z => ε + geo.unstable (q₁ z)) :=
    continuous_const.add (hfcont.comp hqcont)
  have hpSqCont : Continuous (fun z => (p₁ z) ^ 2) := by fun_prop
  have hlowCont : Continuous (fun z => c₀ / 2 * (ε + geo.unstable (q₁ z))) := by
    fun_prop
  have huppCont : Continuous (fun z => 2 * C₀ * (ε + geo.unstable (q₁ z))) := by
    fun_prop
  have hclosed : IsClosed {z | q₁ z ∈ Icc 0 δ ∧ 0 ≤ p₁ z ∧
      c₀ / 2 * (ε + geo.unstable (q₁ z)) ≤ (p₁ z) ^ 2 ∧
      (p₁ z) ^ 2 ≤ 2 * C₀ * (ε + geo.unstable (q₁ z))} := by
    have hq : IsClosed {z | q₁ z ∈ Icc 0 δ} := isClosed_Icc.preimage hqcont
    have hp : IsClosed {z | 0 ≤ p₁ z} := isClosed_Ici.preimage hpcont
    have hlow : IsClosed {z | c₀ / 2 * (ε + geo.unstable (q₁ z)) ≤ (p₁ z) ^ 2} :=
      isClosed_le hlowCont hpSqCont
    have hupp : IsClosed {z | (p₁ z) ^ 2 ≤ 2 * C₀ * (ε + geo.unstable (q₁ z))} :=
      isClosed_le hpSqCont huppCont
    exact hq.inter (hp.inter (hlow.inter hupp))
  have hTube :
      cuspTube (cuspTransverseWell geo.transverse geo.saddleRadius)
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
        geo.unstable k Ebar ε θ K δ ⊆
      {z | q₁ z ∈ Icc 0 δ ∧ 0 ≤ p₁ z ∧
        c₀ / 2 * (ε + geo.unstable (q₁ z)) ≤ (p₁ z) ^ 2 ∧
        (p₁ z) ^ 2 ≤ 2 * C₀ * (ε + geo.unstable (q₁ z))} := by
    intro z hz
    have hz' := hz
    simp only [cuspTube, Set.mem_ofPred_eq] at hz'
    rcases hz' with ⟨hqpos, hqδ, hp, hwidth, hy, hQ⟩
    have hq : q₁ z ∈ Icc 0 δ := ⟨hqpos.le, hqδ.le⟩
    have hcurve := hspeed (q₁ z) hq
    have hΩ : 0 ≤ ε + geo.unstable (q₁ z) :=
      add_nonneg hε.le (geo.unstable_nonneg (q₁ z))
    have htwoTheta : 2 * θ ≤ C₀ := by nlinarith [hθsmall, hc₀C₀, hc₀]
    have hthetaOmega : 2 * θ * (ε + geo.unstable (q₁ z)) ≤
        C₀ * (ε + geo.unstable (q₁ z)) :=
      mul_le_mul_of_nonneg_right htwoTheta hΩ
    have hwidth' := abs_lt.mp hwidth
    have hlow : c₀ / 2 * (ε + geo.unstable (q₁ z)) ≤ (p₁ z) ^ 2 := by
      dsimp [p₁] at *
      dsimp [q₁] at *
      nlinarith [hcurve.1, hwidth'.1, hθsmall, hΩ]
    have hupp : (p₁ z) ^ 2 ≤ 2 * C₀ * (ε + geo.unstable (q₁ z)) := by
      dsimp [p₁] at *
      dsimp [q₁] at *
      nlinarith [hcurve.2, hwidth'.2, hthetaOmega]
    simp only [Set.mem_ofPred_eq, q₁, p₁]
    exact ⟨hq, le_of_lt hp, hlow, hupp⟩
  have hclosure := closure_minimal hTube hclosed
  intro z hz
  have h := hclosure hz
  rcases h with ⟨hq, hp, hlow, hupp⟩
  exact ⟨hq.1, hq.2, hp, hlow, hupp⟩

/-- The transverse energy cutoff remains valid on the closure because the force width is
monotone and the saddle-plane energy is continuous. -/
private theorem cuspTubeClosureTransverseEnergy {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (hstand : GKEK.Standing U qa qb)
    (force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable geo.transverse
      (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y))
    (Ebar : ℝ → ℝ) (ε θ K δ : ℝ)
    (hK : 1 ≤ K) (hδ : 0 < δ) (hδa₁ : δ < force.positive.controls.a₁) :
    ∀ z ∈ closure (cuspTube (cuspTransverseWell geo.transverse geo.saddleRadius)
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
      geo.unstable force.positive.controls.k Ebar ε θ K δ),
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
          (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).2 ≤
        K * (ε + force.positive.controls.k δ) := by
  let q₁ : Chart (d - 1) × Chart (d - 1) → ℝ := fun z => (WithLp.ofLp z.1).1
  let y : Chart (d - 1) × Chart (d - 1) → EuclideanSpace ℝ (Fin (d - 1)) :=
    fun z => (WithLp.ofLp z.1).2
  let v : Chart (d - 1) × Chart (d - 1) → EuclideanSpace ℝ (Fin (d - 1)) :=
    fun z => (WithLp.ofLp z.2).2
  have hUcont : Continuous U := hstand.lip.continuous
  have hGcont : Continuous geo.transverse :=
    continuousOn_univ.mp (geo.transverse_convex.continuousOn isOpen_univ)
  have hcoordinates : Continuous (fun y : EuclideanSpace ℝ (Fin (d - 1)) =>
      geo.chart.symm (WithLp.toLp 2 (0, y))) := by
    exact geo.chart.symm.continuous.comp (by fun_prop)
  have hWcont : Continuous
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential := by
    change Continuous (fun y : EuclideanSpace ℝ (Fin (d - 1)) =>
      geo.transverse y +
        (U (geo.chart.symm (WithLp.toLp 2 (0, y))) -
          (geo.height - geo.unstable 0 + geo.transverse y)))
    exact hGcont.add
      ((hUcont.comp hcoordinates).sub (continuous_const.add hGcont))
  have hQcont : Continuous
      (fun z : Chart (d - 1) × Chart (d - 1) =>
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
          (y z) (v z)) := by
    have henergy : Continuous (fun z : EuclideanSpace ℝ (Fin (d - 1)) ×
        EuclideanSpace ℝ (Fin (d - 1)) =>
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy z.1 z.2) := by
      change Continuous (fun z : EuclideanSpace ℝ (Fin (d - 1)) ×
          EuclideanSpace ℝ (Fin (d - 1)) =>
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential z.1 +
          ‖z.2‖ ^ 2 / 2)
      exact (hWcont.comp continuous_fst).add (by fun_prop)
    have hproj : Continuous (fun z => (y z, v z)) := by
      change Continuous (fun z : Chart (d - 1) × Chart (d - 1) =>
        ((WithLp.ofLp z.1).2, (WithLp.ofLp z.2).2))
      fun_prop
    exact henergy.comp hproj
  have hclosed : IsClosed {z | (cuspPlaneData geo.chart U geo.height geo.unstable
      geo.transverse).energy (y z) (v z) ≤ K * (ε + force.positive.controls.k δ)} :=
    (isClosed_Iic.preimage hQcont)
  have hTube :
      cuspTube (cuspTransverseWell geo.transverse geo.saddleRadius)
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
        geo.unstable force.positive.controls.k Ebar ε θ K δ ⊆
      {z | (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
          (y z) (v z) ≤ K * (ε + force.positive.controls.k δ)} := by
    intro z hz
    have hz' := hz
    simp only [cuspTube, Set.mem_ofPred_eq] at hz'
    rcases hz' with ⟨hqpos, hqδ, hp, hwidth, hyY, hQ⟩
    have hqIco : q₁ z ∈ Ico 0 force.positive.controls.a₁ := by
      exact ⟨hqpos.le, lt_trans hqδ hδa₁⟩
    have hδIco : δ ∈ Ico 0 force.positive.controls.a₁ :=
      ⟨hδ.le, hδa₁⟩
    have hk : force.positive.controls.k (q₁ z) ≤
        force.positive.controls.k δ :=
      force.positive.controls.k_monotone hqIco hδIco hqδ.le
    have hΩ : ε + force.positive.controls.k (q₁ z) ≤
        ε + force.positive.controls.k δ := by linarith
    have hKnonneg : 0 ≤ K := le_trans (by norm_num) hK
    have hKΩ : K * (ε + force.positive.controls.k (q₁ z)) ≤
        K * (ε + force.positive.controls.k δ) :=
      mul_le_mul_of_nonneg_left hΩ hKnonneg
    exact le_of_lt hQ |>.trans hKΩ
  have hclosure := closure_minimal hTube hclosed
  intro z hz
  exact hclosure hz

/-- A fixed tube is compact once its transverse energy cutoff is below the Gibbs compactness
threshold and its longitudinal speed is controlled. -/
private theorem cuspTubeCompactClosure {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (hstand : GKEK.Standing U qa qb)
    (force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable geo.transverse
      (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y))
    (Ebar : ℝ → ℝ) (ε θ K δ c₀ C₀ : ℝ)
    (hε : 0 < ε) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hc₀C₀ : c₀ ≤ C₀)
    (hK : 1 ≤ K) (hδ : 0 < δ) (hδa₁ : δ < force.positive.controls.a₁)
    (hcut : K * (ε + force.positive.controls.k δ) < 7 * geo.saddleRadius / 16)
    (hθsmall : θ ≤ c₀ / 4)
    (hspeed : ∀ t ∈ Icc 0 δ,
      c₀ * (ε + geo.unstable t) ≤ 2 * (Ebar t + geo.unstable t) ∧
        2 * (Ebar t + geo.unstable t) ≤ C₀ * (ε + geo.unstable t))
    (hfsmall : ∀ t ∈ Icc 0 δ, geo.unstable t ≤ geo.saddleRadius) :
    IsCompact (closure (cuspTube (cuspTransverseWell geo.transverse geo.saddleRadius)
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
      geo.unstable force.positive.controls.k Ebar ε θ K δ)) := by
  let Y := cuspTransverseWell geo.transverse geo.saddleRadius
  let Q := (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
  let tube := cuspTube Y Q geo.unstable force.positive.controls.k Ebar ε θ K δ
  let tcut := K * (ε + force.positive.controls.k δ)
  have htcut : tcut < 7 * geo.saddleRadius / 8 := by
    dsimp [tcut]
    linarith [hcut, geo.saddleRadius_pos]
  have hYsub : Y ⊆ {y | geo.transverse y < geo.compactRadius} := by
    intro y hy
    change geo.transverse y < geo.saddleRadius at hy
    exact lt_of_lt_of_le hy geo.saddleRadius_le
  have hYcompact : IsCompact (closure Y) :=
    geo.compactSublevel.of_isClosed_subset isClosed_closure (closure_mono hYsub)
  have hZ := cuspTubeCompactTransverseSublevels hd U qa qb geo hstand tcut htcut
  let Z : Set (EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1))) :=
    {w | w.1 ∈ closure Y ∧ Q w.1 w.2 ≤ tcut}
  have hZcompact : IsCompact Z := by
    simpa only [Z, Y, Q, tcut] using hZ.1
  let Vset : Set (EuclideanSpace ℝ (Fin (d - 1))) := Prod.snd '' Z
  have hVset : IsCompact Vset := hZcompact.image continuous_snd
  let M : ℝ := Real.sqrt (2 * C₀ * (ε + geo.saddleRadius))
  have hM : 0 ≤ M := by
    dsimp [M]
    positivity
  have hMbound : M ^ 2 = 2 * C₀ * (ε + geo.saddleRadius) := by
    dsimp [M]
    have harg : 0 ≤ 2 * C₀ * (ε + geo.saddleRadius) :=
      mul_nonneg (mul_nonneg (by norm_num) hC₀.le)
        (add_nonneg hε.le geo.saddleRadius_pos.le)
    rw [Real.sq_sqrt harg]
  let pack :
      (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ×
        (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → Chart (d - 1) × Chart (d - 1) :=
    fun w => (WithLp.toLp 2 w.1, WithLp.toLp 2 w.2)
  let D : Set ((ℝ × EuclideanSpace ℝ (Fin (d - 1))) ×
      (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
    (Icc 0 δ ×ˢ closure Y) ×ˢ (Icc 0 M ×ˢ Vset)
  have hDcompact : IsCompact D := by
    dsimp [D]
    exact (isCompact_Icc.prod hYcompact).prod (isCompact_Icc.prod hVset)
  have hpack : Continuous pack := by fun_prop
  let Kbox := pack '' D
  have hKbox : IsCompact Kbox := hDcompact.image hpack
  have hTube : tube ⊆ Kbox := by
    intro z hz
    have hzcl : z ∈ closure tube := subset_closure hz
    have hcoords := cuspTubeClosureCoordinates hd U qa qb geo
      force.positive.controls.k Ebar ε θ K δ hzcl
    have hspeed' := cuspTubeClosureSpeedBounds hd U qa qb geo
      force.positive.controls.k Ebar ε θ K δ c₀ C₀ hε hc₀ hθsmall hc₀C₀ hspeed z hzcl
    have hQ := cuspTubeClosureTransverseEnergy hd U qa qb geo hstand force Ebar ε θ K δ
      hK hδ hδa₁ z hzcl
    have hq := hcoords.1
    have hy := hcoords.2
    have hrad : (WithLp.ofLp z.2).1 ≤ M := by
      apply (sq_le_sq₀ hspeed'.2.2.1 hM).mp
      have hu := hspeed'.2.2.2.2
      have hfu := hfsmall (WithLp.ofLp z.1).1 hq
      calc
        (WithLp.ofLp z.2).1 ^ 2 ≤ 2 * C₀ * (ε + geo.unstable (WithLp.ofLp z.1).1) := hu
        _ ≤ 2 * C₀ * (ε + geo.saddleRadius) := by
          gcongr
        _ = M ^ 2 := hMbound.symm
    have hwZ : ((WithLp.ofLp z.1).2, (WithLp.ofLp z.2).2) ∈ Z := by
      dsimp [Z, Q, tcut, Y]
      exact ⟨hy, hQ⟩
    have hv : (WithLp.ofLp z.2).2 ∈ Vset := by
      refine ⟨((WithLp.ofLp z.1).2, (WithLp.ofLp z.2).2), hwZ, rfl⟩
    change z ∈ pack '' D
    refine ⟨(((WithLp.ofLp z.1).1, (WithLp.ofLp z.1).2),
      ((WithLp.ofLp z.2).1, (WithLp.ofLp z.2).2)), ?_, ?_⟩
    · dsimp [D]
      exact ⟨⟨hq, hy⟩, ⟨⟨hspeed'.2.2.1, hrad⟩, hv⟩⟩
    · change (WithLp.toLp 2 (WithLp.ofLp z.1),
        WithLp.toLp 2 (WithLp.ofLp z.2)) = z
      rw [WithLp.toLp_ofLp, WithLp.toLp_ofLp]
  have hclosureSubset : closure tube ⊆ Kbox :=
    closure_minimal hTube hKbox.isClosed
  exact hKbox.of_isClosed_subset isClosed_closure hclosureSubset

/-- The closed tube inherits the longitudinal width inequality by continuity. -/
private theorem cuspTubeClosureWidth {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (k : ℝ → ℝ) (Ebar : ℝ → ℝ) (ε θ K δ : ℝ)
    (hδ : 0 < δ)
    (hEcont : ContinuousOn Ebar (Icc 0 δ)) :
    ∀ z ∈ closure (cuspTube (cuspTransverseWell geo.transverse geo.saddleRadius)
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
      geo.unstable k Ebar ε θ K δ),
      |(WithLp.ofLp z.2).1 ^ 2 / 2 - geo.unstable (WithLp.ofLp z.1).1 -
          Ebar (WithLp.ofLp z.1).1| ≤
        θ * (ε + geo.unstable (WithLp.ofLp z.1).1) := by
  let clamp : ℝ → ℝ := fun t => max 0 (min t δ)
  have hclampCont : Continuous clamp := by
    dsimp [clamp]
    exact continuous_const.max (continuous_id.min continuous_const)
  have hclampRange : ∀ t, clamp t ∈ Icc 0 δ := by
    intro t
    dsimp [clamp]
    constructor
    · exact le_max_left _ _
    · exact max_le_iff.mpr ⟨hδ.le, min_le_right _ _⟩
  have hEext : Continuous (fun t => Ebar (clamp t)) :=
    hEcont.comp_continuous hclampCont hclampRange
  have hfcont : Continuous geo.unstable :=
    continuousOn_univ.mp (geo.unstable_convex.continuousOn isOpen_univ)
  let q₁ : Chart (d - 1) × Chart (d - 1) → ℝ := fun z => (WithLp.ofLp z.1).1
  let p₁ : Chart (d - 1) × Chart (d - 1) → ℝ := fun z => (WithLp.ofLp z.2).1
  have hqcont : Continuous q₁ := by fun_prop
  have hpcont : Continuous p₁ := by fun_prop
  have hEcomp : Continuous (fun z => Ebar (clamp (q₁ z))) := hEext.comp hqcont
  have hfcomp : Continuous (fun z => geo.unstable (q₁ z)) := hfcont.comp hqcont
  have hpSq : Continuous (fun z => (p₁ z) ^ 2 / 2) := (hpcont.pow 2).div_const 2
  have hFcont : Continuous (fun z =>
      |(p₁ z) ^ 2 / 2 - geo.unstable (q₁ z) - Ebar (clamp (q₁ z))|) :=
    (hpSq.sub hfcomp |>.sub hEcomp).abs
  have hRcont : Continuous (fun z => θ * (ε + geo.unstable (q₁ z))) := by
    fun_prop
  have hclosed : IsClosed {z | |(p₁ z) ^ 2 / 2 - geo.unstable (q₁ z) -
      Ebar (clamp (q₁ z))| ≤ θ * (ε + geo.unstable (q₁ z))} :=
    isClosed_le hFcont hRcont
  have hTube :
      cuspTube (cuspTransverseWell geo.transverse geo.saddleRadius)
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
        geo.unstable k Ebar ε θ K δ ⊆
      {z | |(p₁ z) ^ 2 / 2 - geo.unstable (q₁ z) - Ebar (clamp (q₁ z))| ≤
        θ * (ε + geo.unstable (q₁ z))} := by
    intro z hz
    have hz' := hz
    simp only [cuspTube, Set.mem_ofPred_eq] at hz'
    rcases hz' with ⟨hqpos, hqδ, hp, hwidth, hy, hQ⟩
    have hclamp : clamp (q₁ z) = q₁ z := by
      change max 0 (min (WithLp.fst z.1) δ) = WithLp.fst z.1
      calc
        max 0 (min (WithLp.fst z.1) δ) = max 0 (WithLp.fst z.1) :=
          congrArg (max 0) (min_eq_left hqδ.le)
        _ = WithLp.fst z.1 := max_eq_right hqpos.le
    change |(p₁ z) ^ 2 / 2 - geo.unstable (q₁ z) - Ebar (clamp (q₁ z))| ≤
      θ * (ε + geo.unstable (q₁ z))
    rw [hclamp]
    exact le_of_lt hwidth
  have hclosure := closure_minimal hTube hclosed
  intro z hz
  have hcoords := cuspTubeClosureCoordinates hd U qa qb geo k Ebar ε θ K δ hz
  have hclamp : clamp (q₁ z) = q₁ z := by
    change max 0 (min (WithLp.fst z.1) δ) = WithLp.fst z.1
    calc
      max 0 (min (WithLp.fst z.1) δ) = max 0 (WithLp.fst z.1) :=
        congrArg (max 0) (min_eq_left hcoords.1.2)
      _ = WithLp.fst z.1 := max_eq_right hcoords.1.1
  have hzclosed := hclosure hz
  change |(WithLp.ofLp z.2).1 ^ 2 / 2 - geo.unstable (WithLp.ofLp z.1).1 -
      Ebar (clamp ((WithLp.ofLp z.1).1))| ≤
    θ * (ε + geo.unstable (WithLp.ofLp z.1).1) at hzclosed
  rw [hclamp] at hzclosed
  exact hzclosed

set_option linter.style.longLine false in
set_option maxHeartbeats 400000 in
-- The exact frozen target is a large dependent conjunction and exceeds the default heartbeat budget.
/-- Proves equation (sh:eq:tube). -/
theorem cuspTubeGeometry {d : ℕ} (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ) (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb) (hstand : GKEK.Standing U qa qb) (lam : ℝ) (hlam : lam < geo.height) (_hlevel : GKEK.IsLevel U qa qb lam) (A B : Set (Phase d)) (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B) (_hAB : Disjoint A B) (force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable geo.transverse (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y)) (hsharp : Filter.Tendsto (fun t : ℝ => geo.unstable t / t ^ 2) (nhdsWithin 0 (Ioi 0)) atTop) (γ P : ℝ) (hγ : 0 < γ) (hP : 0 < P) : ∃ δbar c₀ C₀ ε₀ c₂ thetaStar, ∃ Ebar : ℝ → ℝ → ℝ, 0 < δbar ∧ 0 < c₀ ∧ 0 < C₀ ∧ c₀ ≤ C₀ ∧ 0 < ε₀ ∧ 0 < c₂ ∧ 0 < thetaStar ∧ 2 * thetaStar ≤ c₂ ∧ (∀ ε ∈ Ioo 0 ε₀, Ebar ε 0 = ε * P ^ 2 / 2 ∧ ∀ t ∈ Icc 0 δbar, HasDerivAt (Ebar ε) (γ * (ε / Real.sqrt (2 * (Ebar ε t + geo.unstable t)) - Real.sqrt (2 * (Ebar ε t + geo.unstable t)))) t) ∧ (∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc 0 δbar, c₀ * (ε + geo.unstable t) ≤ 2 * (Ebar ε t + geo.unstable t) ∧ 2 * (Ebar ε t + geo.unstable t) ≤ C₀ * (ε + geo.unstable t)) ∧ Filter.Tendsto (fun δ => thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) (nhdsWithin 0 (Ioo 0 δbar)) (nhds 0) ∧ (∀ δ ∈ Ioc 0 δbar, ∃ εδ, 0 < εδ ∧ εδ ≤ geo.unstable δ ∧ ∀ ε ∈ Ioo 0 (min ε₀ εδ), Ebar ε δ ≤ -2 * c₂ * γ * cuspProfileAction geo.unstable δ) ∧ ∀ K, 1 ≤ K → ∃ δK, 0 < δK ∧ δK ≤ min δbar force.positive.controls.a₁ ∧ ∀ δ ∈ Ioo 0 δK, ∃ εδ, 0 < εδ ∧ ∀ ε ∈ Ioo 0 (min ε₀ εδ), ε ≤ geo.unstable δ ∧ let Q := (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy; let Y := cuspTransverseWell geo.transverse geo.saddleRadius; let tube := cuspTube Y Q geo.unstable force.positive.controls.k (Ebar ε) ε (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) K δ; let transProj := (fun z : Chart (d - 1) × Chart (d - 1) => ((WithLp.ofLp z.1).2, (WithLp.ofLp z.2).2)) '' closure tube; IsCompact (closure tube) ∧ K * (ε + force.positive.controls.k δ) < 7 * geo.saddleRadius / 16 ∧ thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ ≤ c₀ / 4 ∧ let transContainer := {y | geo.transverse y ≤ geo.saddleRadius / 2} ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) (Real.sqrt (7 * geo.saddleRadius / 8)); IsCompact transProj ∧ transProj ⊆ Y ×ˢ Set.univ ∧ IsCompact (closure Y) ∧ IsCompact transContainer ∧ transContainer ⊆ Y ×ˢ Set.univ ∧ transProj ⊆ transContainer ∧ closure Y ⊆ geo.transverseDomain ∧ closure ((fun z : Chart (d - 1) × Chart (d - 1) => (WithLp.ofLp z.1).2) '' closure tube) ⊆ closure Y ∧ (∀ z ∈ closure tube, cuspChartPhase geo.chart (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2 ∉ A ∪ B) ∧ (∀ z ∈ closure tube, 0 ≤ (WithLp.ofLp z.1).1 ∧ (WithLp.ofLp z.1).1 ≤ δ ∧ 0 < (WithLp.ofLp z.2).1 ∧ c₀ / 2 * (ε + geo.unstable (WithLp.ofLp z.1).1) ≤ (WithLp.ofLp z.2).1 ^ 2 ∧ (WithLp.ofLp z.2).1 ^ 2 ≤ 2 * C₀ * (ε + geo.unstable (WithLp.ofLp z.1).1)) ∧ (∀ z ∈ frontier tube, let q := WithLp.ofLp z.1; let p := WithLp.ofLp z.2; |p.1 ^ 2 / 2 - geo.unstable q.1 - Ebar ε q.1| = thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ * (ε + geo.unstable q.1) ∨ (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy q.2 p.2 = K * (ε + force.positive.controls.k q.1) ∨ q.1 = 0 ∨ q.1 = δ) ∧ (∀ T, 0 ≤ T → T < K → ∀ y v, y ∈ Y → (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy y v ≤ T * ε → ∃ z ∈ closure tube, (WithLp.ofLp z.1).2 = y ∧ (WithLp.ofLp z.2).2 = v ∧ (WithLp.ofLp z.1).1 = 0 ∧ (WithLp.ofLp z.2).1 = Real.sqrt ε * P) ∧ (∀ z ∈ closure tube, (WithLp.ofLp z.1).1 = δ → (WithLp.ofLp z.2).1 ^ 2 / 2 - geo.unstable δ ≤ -c₂ * γ * cuspProfileAction geo.unstable δ) := by
  classical
  obtain ⟨δbase, c₀, C₀, ε₀, c₂, thetaStar, Ebar, hδbase, hc₀, hC₀,
      hc₀C₀, htheta₀, hδbasea₁, hε₀, hc₂, htheta, htheta₂,
      hinitOde, hspeed, hwidth, hprofilePos, hexit⟩ :=
    cuspTubeCenterlinePartial hd U qa qb geo force hsharp γ P hγ hP
  obtain ⟨δgap, hδgap, hδgapRadius, hpotentialGap⟩ :=
    cuspTubePotentialGapInterval geo lam hlam
  let δbar : ℝ := min δbase δgap
  have hδbar : 0 < δbar := by
    dsimp [δbar]
    exact lt_min hδbase hδgap
  have hδbarbase : δbar ≤ δbase := min_le_left _ _
  have hδbargap : δbar ≤ δgap := min_le_right _ _
  have hδbara₁ : δbar ≤ force.positive.controls.a₁ :=
    le_trans hδbarbase hδbasea₁
  have hIccbase (t : ℝ) (ht : t ∈ Icc 0 δbar) : t ∈ Icc 0 δbase :=
    ⟨ht.1, ht.2.trans hδbarbase⟩
  have hIccgap (t : ℝ) (ht : t ∈ Icc 0 δbar) : t ∈ Icc 0 δgap :=
    ⟨ht.1, ht.2.trans hδbargap⟩
  have hode' : ∀ ε ∈ Ioo 0 ε₀, Ebar ε 0 = ε * P ^ 2 / 2 ∧
      ∀ t ∈ Icc 0 δbar, HasDerivAt (Ebar ε)
        (γ * (ε / Real.sqrt (2 * (Ebar ε t + geo.unstable t)) -
          Real.sqrt (2 * (Ebar ε t + geo.unstable t)))) t := by
    intro ε hε
    rcases hinitOde ε hε with ⟨hinit, hode⟩
    exact ⟨hinit, fun t ht => hode t (hIccbase t ht)⟩
  have hspeed' : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc 0 δbar,
      c₀ * (ε + geo.unstable t) ≤ 2 * (Ebar ε t + geo.unstable t) ∧
        2 * (Ebar ε t + geo.unstable t) ≤ C₀ * (ε + geo.unstable t) := by
    intro ε hε t ht
    exact hspeed ε hε t (hIccbase t ht)
  have hwidth' : Filter.Tendsto
      (fun δ => thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ)
      (nhdsWithin 0 (Ioo 0 δbar)) (nhds 0) :=
    hwidth.mono_left (nhdsWithin_mono _ Ioo_subset_Ioi_self)
  have hexit' : ∀ δ ∈ Ioc 0 δbar, ∃ εδ, 0 < εδ ∧ εδ ≤ geo.unstable δ ∧
      ∀ ε ∈ Ioo 0 (min ε₀ εδ),
        Ebar ε δ ≤ -2 * c₂ * γ * cuspProfileAction geo.unstable δ := by
    intro δ hδ
    exact hexit δ ⟨hδ.1, hδ.2.trans hδbarbase⟩
  refine ⟨δbar, c₀, C₀, ε₀, c₂, thetaStar, Ebar,
    hδbar, hc₀, hC₀, hc₀C₀, hε₀, hc₂, htheta, htheta₂,
    hode', hspeed', hwidth', hexit', ?_⟩
  intro K hK
  have hrstar : 0 < geo.saddleRadius := geo.saddleRadius_pos
  obtain ⟨δKbase, hδKbase, hδKbasea₁, hsmallK⟩ :=
    cuspTubeChooseDeltaK force thetaStar γ c₀ geo.saddleRadius K hc₀ hrstar hK hwidth
  have hDscale := (profileLossScale geo.unstable geo.unstable_convex
    geo.unstable_nonneg geo.unstable_zero hsharp).1
  have hDpositiveEventually : ∀ᶠ t in nhdsWithin 0 (Ioi 0),
      0 < cuspProfileAction geo.unstable t := by
    filter_upwards [hDscale.eventually_gt_atTop 0, self_mem_nhdsWithin] with t hratio ht
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
    exact (div_pos_iff_of_pos_right ht2).mp hratio
  have hDpositiveNhds : ∀ᶠ t in nhds 0,
      t ∈ Ioi 0 → 0 < cuspProfileAction geo.unstable t :=
    eventually_nhdsWithin_iff.mp hDpositiveEventually
  obtain ⟨rD, hrD, hnearD⟩ := Metric.eventually_nhds_iff.mp hDpositiveNhds
  let δK : ℝ := min δKbase (min δbar (rD / 2))
  have hδK : 0 < δK := by
    dsimp [δK]
    exact lt_min hδKbase (lt_min hδbar (by linarith [hrD]))
  have hδKmin : δK ≤ min δbar force.positive.controls.a₁ := by
    dsimp [δK]
    apply le_min
    · exact le_trans (min_le_right _ _) (min_le_left _ _)
    · exact le_trans (min_le_left _ _) hδKbasea₁
  refine ⟨δK, hδK, hδKmin, ?_⟩
  intro δ hδ
  have hδKbase' : δ ∈ Ioo 0 δKbase :=
    ⟨hδ.1, lt_of_lt_of_le hδ.2 (min_le_left _ _)⟩
  have hδbar' : δ ∈ Ioc 0 δbar :=
    ⟨hδ.1, le_of_lt (lt_of_lt_of_le hδ.2
      (le_trans (min_le_right _ _) (min_le_left _ _)))⟩
  have hδltR : δ < rD := by
    apply lt_of_lt_of_le hδ.2
    exact le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (by linarith [hrD]))
  have hdistD : dist δ 0 < rD := by
    simpa [Real.dist_eq, abs_of_pos hδ.1] using hδltR
  have hDδ : 0 < cuspProfileAction geo.unstable δ := hnearD hdistD hδ.1
  rcases hsmallK δ hδKbase' with ⟨hθδ, hkδnonneg, hKkδ⟩
  rcases hexit' δ hδbar' with ⟨εexit, hεexit, hεexitf, hexitBound⟩
  have hfδ : 0 < geo.unstable δ := lt_of_lt_of_le hεexit hεexitf
  have hKpos : 0 < K := by linarith
  let εK : ℝ := min (min εexit (geo.unstable δ)) (7 * geo.saddleRadius / (32 * K))
  have hεK : 0 < εK := by
    dsimp [εK]
    refine lt_min (lt_min hεexit hfδ) ?_
    positivity
  have hεKexit : εK ≤ εexit := by
    dsimp [εK]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hεKf : εK ≤ geo.unstable δ := by
    dsimp [εK]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hεKwidth : εK ≤ 7 * geo.saddleRadius / (32 * K) :=
    min_le_right _ _
  refine ⟨εK, hεK, ?_⟩
  intro ε hε
  have hεf : ε ≤ geo.unstable δ :=
    le_trans (le_trans hε.2.le (min_le_right _ _)) hεKf
  have hεexit' : ε ∈ Ioo 0 (min ε₀ εexit) := by
    refine ⟨hε.1, ?_⟩
    exact lt_of_lt_of_le hε.2 (min_le_min le_rfl hεKexit)
  have hcut : K * (ε + force.positive.controls.k δ) < 7 * geo.saddleRadius / 16 := by
    have hεsmall : K * ε < 7 * geo.saddleRadius / 32 := by
      have hεthird : ε < 7 * geo.saddleRadius / (32 * K) :=
        lt_of_lt_of_le (lt_of_lt_of_le hε.2 (min_le_right _ _)) hεKwidth
      calc
        K * ε < K * (7 * geo.saddleRadius / (32 * K)) :=
          mul_lt_mul_of_pos_left hεthird hKpos
        _ = 7 * geo.saddleRadius / 32 := by field_simp
    nlinarith [hKkδ, hkδnonneg]
  have hcutoff : K * (ε + force.positive.controls.k δ) < 7 * geo.saddleRadius / 16 := hcut
  let Y := cuspTransverseWell geo.transverse geo.saddleRadius
  let Q := (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
  let tube := cuspTube Y Q geo.unstable force.positive.controls.k (Ebar ε) ε
    (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) K δ
  let transProj := (fun z : Chart (d - 1) × Chart (d - 1) =>
    ((WithLp.ofLp z.1).2, (WithLp.ofLp z.2).2)) '' closure tube
  let transContainer := {y | geo.transverse y ≤ geo.saddleRadius / 2} ×ˢ
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1)))
      (Real.sqrt (7 * geo.saddleRadius / 8))
  have hδa₁ : δ < force.positive.controls.a₁ := by
    exact lt_of_lt_of_le hδ.2 (le_trans hδKmin (min_le_right _ _))
  have hδbarBound : δ ≤ δbar :=
    le_of_lt (lt_of_lt_of_le hδ.2 (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hspeedδ : ∀ t ∈ Icc 0 δ,
      c₀ * (ε + geo.unstable t) ≤ 2 * (Ebar ε t + geo.unstable t) ∧
        2 * (Ebar ε t + geo.unstable t) ≤ C₀ * (ε + geo.unstable t) := by
    intro t ht
    exact hspeed' ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩ t
      ⟨ht.1, le_trans ht.2 hδbarBound⟩
  have hfsmall : ∀ t ∈ Icc 0 δ, geo.unstable t ≤ geo.saddleRadius := by
    intro t ht
    have htδbar : t ≤ δbar := le_trans ht.2
      (le_trans hδ.2.le (le_trans hδKmin (min_le_left _ _)))
    exact (hpotentialGap t ⟨ht.1, le_trans htδbar hδbargap⟩).1
  have hTubeCompact := cuspTubeCompactClosure hd U qa qb geo hstand force (Ebar ε)
    ε (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) K δ c₀ C₀
    hε.1 hc₀ hC₀ hc₀C₀ hK hδ.1 hδa₁ hcutoff hθδ
    hspeedδ hfsmall
  have hYcompact : IsCompact (closure Y) := by
    apply geo.compactSublevel.of_isClosed_subset isClosed_closure
    apply closure_mono
    intro y hy
    change geo.transverse y < geo.saddleRadius at hy
    exact lt_of_lt_of_le hy geo.saddleRadius_le
  have htcut : K * (ε + force.positive.controls.k δ) < 7 * geo.saddleRadius / 8 := by
    nlinarith [hcutoff, geo.saddleRadius_pos]
  have htransSublevel := cuspTubeCompactTransverseSublevels hd U qa qb geo hstand
    (K * (ε + force.positive.controls.k δ)) htcut
  have hpi : Continuous (fun z : Chart (d - 1) × Chart (d - 1) =>
      ((WithLp.ofLp z.1).2, (WithLp.ofLp z.2).2)) := by fun_prop
  have htransProjCompact : IsCompact transProj := by
    dsimp [transProj, tube, Y, Q]
    exact hTubeCompact.image hpi
  have htransProjY : transProj ⊆ Y ×ˢ Set.univ := by
    rintro ⟨y, v⟩ ⟨z, hz, hpair⟩
    rcases hpair with ⟨rfl, rfl⟩
    have hcoords := cuspTubeClosureCoordinates hd U qa qb geo
      force.positive.controls.k (Ebar ε) ε
      (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) K δ hz
    have henergy := cuspTubeClosureTransverseEnergy hd U qa qb geo hstand force
      (Ebar ε) ε (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ)
      K δ hK hδ.1 hδa₁ z hz
    let w := ((WithLp.ofLp z.1).2, (WithLp.ofLp z.2).2)
    have hw : w ∈ {w | w.1 ∈ closure Y ∧ Q w.1 w.2 ≤
        K * (ε + force.positive.controls.k δ)} := ⟨hcoords.2, henergy⟩
    have hcompactMem := htransSublevel.2 hw
    exact ⟨hcompactMem.1, Set.mem_univ _⟩
  have hcontainerBaseCompact : IsCompact {y | geo.transverse y ≤ geo.saddleRadius / 2} := by
    have hGcont : Continuous geo.transverse :=
      continuousOn_univ.mp (geo.transverse_convex.continuousOn isOpen_univ)
    have hclosed : IsClosed {y | geo.transverse y ≤ geo.saddleRadius / 2} :=
      isClosed_le hGcont continuous_const
    have hsubset : {y | geo.transverse y ≤ geo.saddleRadius / 2} ⊆
        closure {y | geo.transverse y < geo.compactRadius} := by
      intro y hy
      apply subset_closure
      change geo.transverse y ≤ geo.saddleRadius / 2 at hy
      change geo.transverse y < geo.compactRadius
      have hhalf : geo.saddleRadius / 2 < geo.saddleRadius := by
        nlinarith [geo.saddleRadius_pos]
      exact lt_of_le_of_lt hy (hhalf.trans_le geo.saddleRadius_le)
    apply geo.compactSublevel.of_isClosed_subset hclosed
    exact hsubset
  have hballCompact : IsCompact
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1)))
        (Real.sqrt (7 * geo.saddleRadius / 8))) := isCompact_closedBall _ _
  have htransContainerCompact : IsCompact transContainer := by
    dsimp [transContainer]
    exact hcontainerBaseCompact.prod hballCompact
  have htransContainerY : transContainer ⊆ Y ×ˢ Set.univ := by
    rintro ⟨y, v⟩ ⟨hy, hv⟩
    constructor
    · change geo.transverse y < geo.saddleRadius
      change geo.transverse y ≤ geo.saddleRadius / 2 at hy
      linarith [geo.saddleRadius_pos]
    · exact Set.mem_univ _
  have hclosureYDomain : closure Y ⊆ geo.transverseDomain := by
    have hsubset : Y ⊆ {y | geo.transverse y < geo.compactRadius} := by
      intro y hy
      change geo.transverse y < geo.saddleRadius at hy
      exact lt_of_lt_of_le hy geo.saddleRadius_le
    exact (closure_mono hsubset).trans geo.compactSublevel_subset
  have hqImageClosure : closure
      ((fun z : Chart (d - 1) × Chart (d - 1) => (WithLp.ofLp z.1).2) '' closure tube)
      ⊆ closure Y := by
    apply closure_minimal ?_ isClosed_closure
    rintro y ⟨z, hz, rfl⟩
    exact (cuspTubeClosureCoordinates hd U qa qb geo force.positive.controls.k
      (Ebar ε) ε (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ)
      K δ hz).2
  have hProjContainer : transProj ⊆ transContainer := by
    rintro pair ⟨z, hz, hpair⟩
    rcases hpair with ⟨rfl, rfl⟩
    let q' := (WithLp.ofLp z.1).2
    let p' := (WithLp.ofLp z.2).2
    have hyclose := (cuspTubeClosureCoordinates hd U qa qb geo
      force.positive.controls.k (Ebar ε) ε
      (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) K δ hz).2
    have hQ := cuspTubeClosureTransverseEnergy hd U qa qb geo hstand force
      (Ebar ε) ε (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ)
      K δ hK hδ.1 hδa₁ z hz
    have hyY := htransSublevel.2
      (show ((WithLp.ofLp z.1).2, (WithLp.ofLp z.2).2) ∈
        {w | w.1 ∈ closure Y ∧ Q w.1 w.2 ≤ K * (ε + force.positive.controls.k δ)}
        from ⟨hyclose, hQ⟩)
    have hplane := cuspPlaneProfileComparison hd U (cuspTubeGeometryData geo)
    have hprof' := hplane.2 q' hyY.1
    have hprof : 7 * geo.transverse q' / 8 ≤
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential q' ∧
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential q' ≤
        9 * geo.transverse q' / 8 := by
      simpa [cuspTubeGeometryData] using hprof'
    change (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential q' +
        ‖p'‖ ^ 2 / 2 ≤ K * (ε + force.positive.controls.k δ) at hQ
    simp only [cuspPlaneData] at hprof hQ
    have hGy : 0 ≤ geo.transverse q' := geo.transverse_nonneg q'
    have hWnonneg : 0 ≤
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential q' := by
      have hG8 : 0 ≤ 7 * geo.transverse q' / 8 := by
        nlinarith only [hGy]
      exact le_trans hG8 hprof.1
    simp only [cuspPlaneData] at hWnonneg
    have hnormnonneg : 0 ≤ ‖p'‖ ^ 2 / 2 := by positivity
    have hGbound : 7 * geo.transverse q' / 8 ≤
        K * (ε + force.positive.controls.k δ) := by
      linarith only [hprof.1, hQ, hnormnonneg]
    have hyhalf : geo.transverse q' ≤ geo.saddleRadius / 2 := by
      nlinarith only [hGbound, hcutoff]
    have hvbound : ‖p'‖ ^ 2 ≤ 7 * geo.saddleRadius / 8 := by
      nlinarith only [hWnonneg, hQ, hcutoff]
    have hsqrt : (Real.sqrt (7 * geo.saddleRadius / 8)) ^ 2 =
        7 * geo.saddleRadius / 8 := by
      rw [Real.sq_sqrt]
      positivity
    have hvnorm : ‖p'‖ ≤ Real.sqrt (7 * geo.saddleRadius / 8) := by
      apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      nlinarith only [hvbound, hsqrt]
    change (q', p') ∈ {y | geo.transverse y ≤ geo.saddleRadius / 2} ×ˢ
      Metric.closedBall 0 (Real.sqrt (7 * geo.saddleRadius / 8))
    exact ⟨hyhalf, by simpa [Metric.mem_closedBall, dist_zero_right] using hvnorm⟩
  have hδbarRadius : δbar < geo.radius := lt_of_le_of_lt hδbargap hδgapRadius
  have hδradius : δ < geo.radius :=
    lt_of_lt_of_le hδ.2
      (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) hδbarRadius.le))
  have hgapOnDelta : ∀ t ∈ Icc 0 δ,
      geo.unstable t ≤ geo.saddleRadius ∧
        geo.unstable t + geo.modulus (geo.unstable t) < geo.height - lam := by
    intro t ht
    have htbar : t ≤ δbar := le_trans ht.2 (le_trans hδ.2.le (le_trans hδKmin (min_le_left _ _)))
    exact hpotentialGap t ⟨ht.1, le_trans htbar hδbargap⟩
  have hNoTerminal := cuspTubeClosureAvoidsTerminals hd U qa qb geo lam A B hA hB
    force.positive.controls.k (Ebar ε) ε
    (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) K δ
    hδradius hgapOnDelta
  have hSpeedClosure : ∀ z ∈ closure tube,
      0 ≤ (WithLp.ofLp z.1).1 ∧ (WithLp.ofLp z.1).1 ≤ δ ∧
      0 < (WithLp.ofLp z.2).1 ∧
      c₀ / 2 * (ε + geo.unstable (WithLp.ofLp z.1).1) ≤ (WithLp.ofLp z.2).1 ^ 2 ∧
      (WithLp.ofLp z.2).1 ^ 2 ≤ 2 * C₀ *
        (ε + geo.unstable (WithLp.ofLp z.1).1) := by
    intro z hz
    have hs := cuspTubeClosureSpeedBounds hd U qa qb geo force.positive.controls.k
      (Ebar ε) ε (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ)
      K δ c₀ C₀ hε.1 hc₀ hθδ hc₀C₀ hspeedδ z hz
    have hΩ : 0 < ε + geo.unstable (WithLp.ofLp z.1).1 :=
      add_pos_of_pos_of_nonneg hε.1 (geo.unstable_nonneg _)
    have hlowpos : 0 < c₀ / 2 * (ε + geo.unstable (WithLp.ofLp z.1).1) := by
      positivity
    have hp : 0 < (WithLp.ofLp z.2).1 := by
      rcases hs with ⟨hq0, hqδ, hp0, hlow, hupp⟩
      have hpsq : 0 < (WithLp.ofLp z.2).1 ^ 2 := lt_of_lt_of_le hlowpos hlow
      have hpne : (WithLp.ofLp z.2).1 ≠ 0 := by
        intro hzero
        rw [hzero] at hpsq
        norm_num at hpsq
      exact lt_of_le_of_ne hp0 (Ne.symm hpne)
    exact ⟨hs.1, hs.2.1, hp, hs.2.2.2.1, hs.2.2.2.2⟩
  have hEcont : ContinuousOn (Ebar ε) (Icc 0 δ) := by
    intro t ht
    have hεbase : ε ∈ Ioo 0 ε₀ :=
      ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
    have htbar : t ∈ Icc 0 δbar := ⟨ht.1, le_trans ht.2 hδbarBound⟩
    exact ((hode' ε hεbase).2 t htbar).continuousAt.continuousWithinAt
  have hExitFace : ∀ z ∈ closure tube,
      (WithLp.ofLp z.1).1 = δ →
        (WithLp.ofLp z.2).1 ^ 2 / 2 - geo.unstable δ ≤
          -c₂ * γ * cuspProfileAction geo.unstable δ := by
    intro z hz hqδ
    have hwidthz := cuspTubeClosureWidth hd U qa qb geo force.positive.controls.k
      (Ebar ε) ε (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ)
      K δ hδ.1 hEcont z hz
    have hcenter := hexitBound ε hεexit'
    have hDnonneg : 0 ≤ cuspProfileAction geo.unstable δ := by
      rw [cuspProfileAction]
      exact MeasureTheory.setIntegral_nonneg measurableSet_Icc
        (fun _ _ => Real.sqrt_nonneg _)
    have hγD : 0 ≤ γ * cuspProfileAction geo.unstable δ :=
      mul_nonneg hγ.le hDnonneg
    have hratio : (ε + geo.unstable δ) / geo.unstable δ ≤ 2 := by
      apply (div_le_iff₀ hfδ).2
      nlinarith [hεf]
    have hcoeff : 0 ≤ thetaStar * γ * cuspProfileAction geo.unstable δ :=
      mul_nonneg (mul_nonneg htheta.le hγ.le) hDnonneg
    have hwidthBound :
        (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) *
          (ε + geo.unstable δ) ≤ c₂ * γ * cuspProfileAction geo.unstable δ := by
      have hfactor := mul_le_mul_of_nonneg_left hratio hcoeff
      calc
        (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) *
            (ε + geo.unstable δ) =
          (thetaStar * γ * cuspProfileAction geo.unstable δ) *
            ((ε + geo.unstable δ) / geo.unstable δ) := by
              field_simp [ne_of_gt hfδ]
        _ ≤ (thetaStar * γ * cuspProfileAction geo.unstable δ) * 2 := hfactor
        _ = 2 * (thetaStar * γ * cuspProfileAction geo.unstable δ) := by ring
        _ ≤ c₂ * γ * cuspProfileAction geo.unstable δ := by
          calc
            2 * (thetaStar * γ * cuspProfileAction geo.unstable δ) =
                (2 * thetaStar) * (γ * cuspProfileAction geo.unstable δ) := by ring
            _ ≤ c₂ * (γ * cuspProfileAction geo.unstable δ) :=
              mul_le_mul_of_nonneg_right htheta₂ hγD
            _ = c₂ * γ * cuspProfileAction geo.unstable δ := by ring
    have hupper : (WithLp.ofLp z.2).1 ^ 2 / 2 - geo.unstable δ - Ebar ε δ ≤
        (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) *
          (ε + geo.unstable δ) := by
      have habs : |(WithLp.ofLp z.2).1 ^ 2 / 2 - geo.unstable δ - Ebar ε δ| ≤
          (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) *
            (ε + geo.unstable δ) := by
        have hqEq : z.1.ofLp.1 = δ := hqδ
        simpa only [hqEq] using hwidthz
      exact le_trans (le_abs_self _) habs
    have hcenter' : Ebar ε δ ≤ -2 * c₂ * γ * cuspProfileAction geo.unstable δ := hcenter
    calc
      (WithLp.ofLp z.2).1 ^ 2 / 2 - geo.unstable δ =
          ((WithLp.ofLp z.2).1 ^ 2 / 2 - geo.unstable δ - Ebar ε δ) + Ebar ε δ := by ring
      _ ≤ c₂ * γ * cuspProfileAction geo.unstable δ + Ebar ε δ :=
        add_le_add (hupper.trans hwidthBound) le_rfl
      _ ≤ c₂ * γ * cuspProfileAction geo.unstable δ -
          2 * c₂ * γ * cuspProfileAction geo.unstable δ := by
        calc
          c₂ * γ * cuspProfileAction geo.unstable δ + Ebar ε δ ≤
              c₂ * γ * cuspProfileAction geo.unstable δ +
                (-2 * c₂ * γ * cuspProfileAction geo.unstable δ) :=
            add_le_add le_rfl hcenter'
          _ = c₂ * γ * cuspProfileAction geo.unstable δ -
              2 * c₂ * γ * cuspProfileAction geo.unstable δ := by ring
      _ = -c₂ * γ * cuspProfileAction geo.unstable δ := by ring
  have hEntrance : ∀ T, 0 ≤ T → T < K → ∀ y v, y ∈ Y →
      Q y v ≤ T * ε →
      ∃ z ∈ closure tube,
        (WithLp.ofLp z.1).2 = y ∧ (WithLp.ofLp z.2).2 = v ∧
          (WithLp.ofLp z.1).1 = 0 ∧ (WithLp.ofLp z.2).1 = Real.sqrt ε * P := by
    intro T hT hTK y v hy hQbound
    let p₀ : ℝ := Real.sqrt ε * P
    let θδ := thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ
    let F : ℝ → Chart (d - 1) × Chart (d - 1) :=
      fun t => cuspChartPoint t y p₀ v
    have hp₀ : 0 < p₀ := by
      dsimp [p₀]
      exact mul_pos (Real.sqrt_pos.2 hε.1) hP
    have hFcont : Continuous F := by
      dsimp [F, cuspChartPoint]
      fun_prop
    have hFlimit : Tendsto F (nhdsWithin 0 (Ioi 0)) (nhds (F 0)) :=
      hFcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hθδ : 0 < θδ := by
      dsimp [θδ]
      exact div_pos (mul_pos (mul_pos htheta hγ) hDδ) hfδ
    have hbase : Ebar ε 0 = ε * P ^ 2 / 2 :=
      (hode' ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩).1
    have hp₀sq : p₀ ^ 2 / 2 = ε * P ^ 2 / 2 := by
      dsimp [p₀]
      rw [mul_pow, Real.sq_sqrt hε.1.le]
    have hwidthAtZero :
        |p₀ ^ 2 / 2 - geo.unstable 0 - Ebar ε 0| - θδ * (ε + geo.unstable 0) < 0 := by
      rw [geo.unstable_zero, hbase, hp₀sq]
      have hprod : 0 < θδ * ε := mul_pos hθδ hε.1
      simpa using (neg_neg_of_pos hprod)
    have hEAt : ContinuousAt (Ebar ε) 0 := by
      exact ((hode' ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩).2
        0 ⟨le_rfl, hδbar.le⟩).continuousAt
    have hfAt : ContinuousAt geo.unstable 0 :=
      continuousOn_univ.mp (geo.unstable_convex.continuousOn isOpen_univ) |>.continuousAt
    have hwidthCont : ContinuousAt
        (fun t => |p₀ ^ 2 / 2 - geo.unstable t - Ebar ε t| -
          θδ * (ε + geo.unstable t)) 0 := by
      fun_prop
    have hwidthEvent : ∀ᶠ t in nhdsWithin 0 (Ioi 0),
        |p₀ ^ 2 / 2 - geo.unstable t - Ebar ε t| <
          θδ * (ε + geo.unstable t) := by
      have hevent := hwidthCont.eventually_lt continuousAt_const hwidthAtZero
      filter_upwards [hevent.filter_mono nhdsWithin_le_nhds] with t ht
      exact sub_neg.mp ht
    let clampK : ℝ → ℝ := fun t => max 0 (min t δ)
    have hclampKcont : Continuous clampK := by
      dsimp [clampK]
      exact continuous_const.max (continuous_id.min continuous_const)
    have hclampKrange : ∀ t, clampK t ∈ Ico 0 force.positive.controls.a₁ := by
      intro t
      dsimp [clampK]
      constructor
      · exact le_max_left _ _
      · have hmax : max 0 (min t δ) ≤ δ :=
          max_le_iff.mpr ⟨hδ.1.le, min_le_right _ _⟩
        exact lt_of_le_of_lt hmax hδa₁
    have hkcontOn : ContinuousOn force.positive.controls.k
        (Ico 0 force.positive.controls.a₁) :=
      force.positive.controls.k_locally_lipschitz.continuousOn
    have hkExt : Continuous (fun t => force.positive.controls.k (clampK t)) :=
      hkcontOn.comp_continuous hclampKcont hclampKrange
    have hQcont : Continuous (fun t => Q y v - K * (ε + force.positive.controls.k (clampK t))) := by
      fun_prop
    have hkAtZero : clampK 0 = 0 := by simp [clampK]
    have hQzero : Q y v - K * (ε + force.positive.controls.k (clampK 0)) < 0 := by
      rw [hkAtZero, force.positive.controls.k_zero]
      nlinarith [hQbound, hε.1, hTK]
    have hQevent : ∀ᶠ t in nhdsWithin 0 (Ioi 0),
        Q y v < K * (ε + force.positive.controls.k (clampK t)) := by
      have hevent := hQcont.continuousAt.eventually_lt continuousAt_const hQzero
      filter_upwards [hevent.filter_mono nhdsWithin_le_nhds] with t ht
      exact sub_neg.mp ht
    have htδNhds : ∀ᶠ t in nhds 0, t < δ := Iio_mem_nhds hδ.1
    have htδevent : ∀ᶠ t in nhdsWithin 0 (Ioi 0), t < δ :=
      htδNhds.filter_mono nhdsWithin_le_nhds
    have hmem : ∀ᶠ t in nhdsWithin 0 (Ioi 0), F t ∈ tube := by
      filter_upwards [self_mem_nhdsWithin, htδevent, hwidthEvent, hQevent]
        with t htpos htδ hwidth hQsmall
      have hclampEq : clampK t = t := by
        dsimp [clampK]
        rw [min_eq_left htδ.le, max_eq_right htpos.le]
      have hqpos : 0 < t := htpos
      have hQsmall' : Q y v < K * (ε + force.positive.controls.k t) := by
        simpa [hclampEq] using hQsmall
      change 0 < t ∧ t < δ ∧ 0 < p₀ ∧
        |p₀ ^ 2 / 2 - geo.unstable t - Ebar ε t| < θδ * (ε + geo.unstable t) ∧
        y ∈ Y ∧ Q y v < K * (ε + force.positive.controls.k t)
      exact ⟨hqpos, htδ, hp₀, hwidth, hy, hQsmall'⟩
    have hlimMem : F 0 ∈ closure tube := mem_closure_of_tendsto hFlimit hmem
    refine ⟨F 0, hlimMem, ?_⟩
    simp [F, cuspChartPoint, p₀, WithLp.ofLp_toLp]
  have hFrontier : ∀ z ∈ frontier tube,
      |(WithLp.ofLp z.2).1 ^ 2 / 2 - geo.unstable (WithLp.ofLp z.1).1 -
          Ebar ε (WithLp.ofLp z.1).1| =
          (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) *
            (ε + geo.unstable (WithLp.ofLp z.1).1) ∨
        Q (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).2 =
          K * (ε + force.positive.controls.k (WithLp.ofLp z.1).1) ∨
        (WithLp.ofLp z.1).1 = 0 ∨ (WithLp.ofLp z.1).1 = δ := by
    intro z hzfront
    have hzcl : z ∈ closure tube := frontier_subset_closure hzfront
    have hcoords := cuspTubeClosureCoordinates hd U qa qb geo force.positive.controls.k
      (Ebar ε) ε (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) K δ hzcl
    have hs := hSpeedClosure z hzcl
    let q : ℝ := (WithLp.ofLp z.1).1
    let p : ℝ := (WithLp.ofLp z.2).1
    let y : EuclideanSpace ℝ (Fin (d - 1)) := (WithLp.ofLp z.1).2
    let v : EuclideanSpace ℝ (Fin (d - 1)) := (WithLp.ofLp z.2).2
    have hyY : y ∈ Y := by
      have hmem : (y, v) ∈ transProj := ⟨z, hzcl, rfl⟩
      exact (htransProjY hmem).1
    have hwidthZ := cuspTubeClosureWidth hd U qa qb geo force.positive.controls.k
      (Ebar ε) ε (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ)
      K δ hδ.1 hEcont z hzcl
    let clamp : ℝ → ℝ := fun t => max 0 (min t δ)
    have hclampCont : Continuous clamp := by
      dsimp [clamp]
      exact continuous_const.max (continuous_id.min continuous_const)
    have hclampIcc : ∀ t, clamp t ∈ Icc 0 δ := by
      intro t
      dsimp [clamp]
      exact ⟨le_max_left _ _, max_le_iff.mpr ⟨hδ.1.le, min_le_right _ _⟩⟩
    have hEext : Continuous (fun t => Ebar ε (clamp t)) :=
      hEcont.comp_continuous hclampCont hclampIcc
    have hkOn : ContinuousOn force.positive.controls.k
        (Ico 0 force.positive.controls.a₁) :=
      force.positive.controls.k_locally_lipschitz.continuousOn
    have hkExt : Continuous (fun t => force.positive.controls.k (clamp t)) := by
      apply hkOn.comp_continuous hclampCont
      intro t
      have hmax : clamp t ≤ δ := by
        dsimp [clamp]
        exact max_le_iff.mpr ⟨hδ.1.le, min_le_right _ _⟩
      exact ⟨(hclampIcc t).1, lt_of_le_of_lt hmax hδa₁⟩
    let qcoord : Chart (d - 1) × Chart (d - 1) → ℝ := fun z => (WithLp.ofLp z.1).1
    let pcoord : Chart (d - 1) × Chart (d - 1) → ℝ := fun z => (WithLp.ofLp z.2).1
    let ycoord : Chart (d - 1) × Chart (d - 1) → EuclideanSpace ℝ (Fin (d - 1)) :=
      fun z => (WithLp.ofLp z.1).2
    let vcoord : Chart (d - 1) × Chart (d - 1) → EuclideanSpace ℝ (Fin (d - 1)) :=
      fun z => (WithLp.ofLp z.2).2
    have hqcont : Continuous qcoord := by fun_prop
    have hpcont : Continuous pcoord := by fun_prop
    have hycont : Continuous ycoord := by fun_prop
    have hvcont : Continuous vcoord := by fun_prop
    have hGcont : Continuous geo.transverse :=
      continuousOn_univ.mp (geo.transverse_convex.continuousOn isOpen_univ)
    have hUcont : Continuous U := hstand.lip.continuous
    have hchartCoords : Continuous
        (fun y : EuclideanSpace ℝ (Fin (d - 1)) =>
          geo.chart.symm (WithLp.toLp 2 (0, y))) := by
      exact geo.chart.symm.continuous.comp (by fun_prop)
    have hWcont : Continuous
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential := by
      change Continuous (fun y : EuclideanSpace ℝ (Fin (d - 1)) =>
        geo.transverse y + (U (geo.chart.symm (WithLp.toLp 2 (0, y))) -
          (geo.height - geo.unstable 0 + geo.transverse y)))
      exact hGcont.add ((hUcont.comp hchartCoords).sub (continuous_const.add hGcont))
    have hQcont : Continuous (fun z => Q (ycoord z) (vcoord z)) := by
      have hbase : Continuous (fun w : EuclideanSpace ℝ (Fin (d - 1)) ×
          EuclideanSpace ℝ (Fin (d - 1)) => Q w.1 w.2) := by
        change Continuous (fun w : EuclideanSpace ℝ (Fin (d - 1)) ×
            EuclideanSpace ℝ (Fin (d - 1)) =>
          (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential w.1 +
            ‖w.2‖ ^ 2 / 2)
        exact (hWcont.comp continuous_fst).add (by fun_prop)
      have hcoordsCont : Continuous (fun z => (ycoord z, vcoord z)) := by fun_prop
      exact hbase.comp hcoordsCont
    let widthL : Chart (d - 1) × Chart (d - 1) → ℝ := fun w =>
      |pcoord w ^ 2 / 2 - geo.unstable (qcoord w) - Ebar ε (clamp (qcoord w))|
    let widthR : Chart (d - 1) × Chart (d - 1) → ℝ := fun w =>
      (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) *
        (ε + geo.unstable (qcoord w))
    have hwidthLcont : Continuous widthL := by
      dsimp [widthL]
      have hEcomp : Continuous (fun w => Ebar ε (clamp (qcoord w))) := hEext.comp hqcont
      have hfcomp : Continuous (fun w => geo.unstable (qcoord w)) :=
        (continuousOn_univ.mp (geo.unstable_convex.continuousOn isOpen_univ)).comp hqcont
      have hpSq : Continuous (fun w => pcoord w ^ 2 / 2) := (hpcont.pow 2).div_const 2
      exact (hpSq.sub hfcomp |>.sub hEcomp).abs
    have hfcompR : Continuous (fun w => geo.unstable (qcoord w)) :=
      (continuousOn_univ.mp (geo.unstable_convex.continuousOn isOpen_univ)).comp hqcont
    have hwidthRcont : Continuous widthR := by
      dsimp [widthR]
      exact continuous_const.mul (continuous_const.add hfcompR)
    let qclamp : Chart (d - 1) × Chart (d - 1) → ℝ := fun w => clamp (qcoord w)
    let Qminus : Chart (d - 1) × Chart (d - 1) → ℝ := fun w =>
      Q (ycoord w) (vcoord w) - K * (ε + force.positive.controls.k (qclamp w))
    have hQminusCont : Continuous Qminus := by
      dsimp [Qminus, qclamp]
      exact hQcont.sub (continuous_const.mul (continuous_const.add (hkExt.comp hqcont)))
    have hQclosed : IsClosed {w | Qminus w ≤ 0} := isClosed_Iic.preimage hQminusCont
    have hTubeQ : tube ⊆ {w | Qminus w ≤ 0} := by
      intro w hw
      have hw' := hw
      change w ∈ cuspTube Y Q geo.unstable force.positive.controls.k
        (Ebar ε) ε (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) K δ at hw'
      simp only [cuspTube, Set.mem_ofPred_eq] at hw'
      rcases hw' with ⟨hqpos, hqδ, hp, hwidth, hy, hQ⟩
      have hclampq : clamp (qcoord w) = qcoord w := by
        change max 0 (min (WithLp.fst w.1) δ) = WithLp.fst w.1
        calc
          max 0 (min (WithLp.fst w.1) δ) = max 0 (WithLp.fst w.1) :=
            congrArg (max 0) (min_eq_left hqδ.le)
          _ = WithLp.fst w.1 := max_eq_right hqpos.le
      change Q (ycoord w) (vcoord w) - K *
        (ε + force.positive.controls.k (clamp (qcoord w))) ≤ 0
      rw [hclampq]
      linarith
    have hQclosure := closure_minimal hTubeQ hQclosed hzcl
    have hclampq : clamp q = q := by
      dsimp [clamp, q]
      calc
        max 0 (min (WithLp.fst z.1) δ) = max 0 (WithLp.fst z.1) :=
          congrArg (max 0) (min_eq_left hcoords.1.2)
        _ = WithLp.fst z.1 := max_eq_right hcoords.1.1
    have hQlocal : Q y v ≤ K * (ε + force.positive.controls.k q) := by
      change Q (ycoord z) (vcoord z) - K *
        (ε + force.positive.controls.k (clamp (qcoord z))) ≤ 0 at hQclosure
      rw [hclampq] at hQclosure
      linarith
    by_cases hwidthEq : |p ^ 2 / 2 - geo.unstable q - Ebar ε q| =
        (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) *
          (ε + geo.unstable q)
    · exact Or.inl hwidthEq
    · by_cases hQeq : Q y v = K * (ε + force.positive.controls.k q)
      · exact Or.inr (Or.inl hQeq)
      · by_cases hqzero : q = 0
        · exact Or.inr (Or.inr (Or.inl hqzero))
        · by_cases hqdelta : q = δ
          · exact Or.inr (Or.inr (Or.inr hqdelta))
          · have hqpos : 0 < q := lt_of_le_of_ne hcoords.1.1 (Ne.symm hqzero)
            have hqδ : q < δ := lt_of_le_of_ne hcoords.1.2 hqdelta
            have hp : 0 < p := hs.2.2.1
            have hwidthStrict : |p ^ 2 / 2 - geo.unstable q - Ebar ε q| <
                (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) *
                  (ε + geo.unstable q) := lt_of_le_of_ne hwidthZ hwidthEq
            have hQstrict : Q y v < K * (ε + force.positive.controls.k q) :=
              lt_of_le_of_ne hQlocal hQeq
            let Uopen : Set (Chart (d - 1) × Chart (d - 1)) :=
              {w | 0 < qcoord w ∧ qcoord w < δ ∧ 0 < pcoord w ∧
                widthL w < widthR w ∧ ycoord w ∈ Y ∧
                Q (ycoord w) (vcoord w) < K *
                  (ε + force.positive.controls.k (qclamp w))}
            have hYopen : IsOpen Y := isOpen_lt hGcont continuous_const
            have hUopen : IsOpen Uopen := by
              dsimp [Uopen]
              exact (isOpen_Ioi.preimage hqcont).inter
                ((isOpen_Iio.preimage hqcont).inter
                  ((isOpen_Ioi.preimage hpcont).inter
                    ((isOpen_lt hwidthLcont hwidthRcont).inter
                      ((hYopen.preimage hycont).inter
                        (isOpen_lt hQcont (by
                          exact continuous_const.mul
                            (continuous_const.add (hkExt.comp hqcont))))))))
            have hUsubset : Uopen ⊆ tube := by
              intro w hw
              change 0 < qcoord w ∧ qcoord w < δ ∧ 0 < pcoord w ∧
                widthL w < widthR w ∧ ycoord w ∈ Y ∧
                Q (ycoord w) (vcoord w) < K *
                  (ε + force.positive.controls.k (qclamp w)) at hw
              rcases hw with ⟨hqpos, hqδ, hp, hwidth, hy, hQ⟩
              have hclampw : clamp (qcoord w) = qcoord w := by
                change max 0 (min (WithLp.fst w.1) δ) = WithLp.fst w.1
                calc
                  max 0 (min (WithLp.fst w.1) δ) = max 0 (WithLp.fst w.1) :=
                    congrArg (max 0) (min_eq_left hqδ.le)
                  _ = WithLp.fst w.1 := max_eq_right hqpos.le
              have hclampw' : clamp (WithLp.fst w.1) = WithLp.fst w.1 := by
                simpa [qcoord] using hclampw
              have hwidth' := hwidth
              dsimp [widthL, widthR, qcoord, pcoord] at hwidth'
              rw [hclampw'] at hwidth'
              change 0 < (WithLp.ofLp w.1).1 ∧ (WithLp.ofLp w.1).1 < δ ∧
                0 < (WithLp.ofLp w.2).1 ∧
                |(WithLp.ofLp w.2).1 ^ 2 / 2 - geo.unstable (WithLp.ofLp w.1).1 -
                  Ebar ε (WithLp.ofLp w.1).1| <
                    (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) *
                      (ε + geo.unstable (WithLp.ofLp w.1).1) ∧
                (WithLp.ofLp w.1).2 ∈ Y ∧
                  Q (WithLp.ofLp w.1).2 (WithLp.ofLp w.2).2 <
                    K * (ε + force.positive.controls.k (WithLp.ofLp w.1).1)
              exact ⟨hqpos, hqδ, hp,
                by simpa [qcoord, pcoord, widthL, widthR] using hwidth',
                hy, by simpa [ycoord, vcoord, qcoord, qclamp, hclampw'] using hQ⟩
            have hzU : z ∈ Uopen := by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
              · simpa [qcoord, q] using hqpos
              · simpa [qcoord, q] using hqδ
              · simpa [pcoord, p] using hp
              · change |p ^ 2 / 2 - geo.unstable q - Ebar ε (clamp q)| <
                  (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) *
                    (ε + geo.unstable q)
                rw [hclampq]
                exact hwidthStrict
              · simpa [ycoord, y] using hyY
              · change Q y v < K * (ε + force.positive.controls.k (clamp q))
                rw [hclampq]
                exact hQstrict
            have hUmem := IsOpen.mem_nhds hUopen hzU
            have htubeMem := Filter.mem_of_superset hUmem hUsubset
            have hzInterior : z ∈ interior tube := mem_interior_iff_mem_nhds.mpr htubeMem
            have hznotInterior : z ∉ interior tube := by
              change z ∈ closure tube \ interior tube at hzfront
              exact hzfront.2
            exact False.elim (hznotInterior hzInterior)
  refine ⟨hεf, ?_⟩
  dsimp only
  refine ⟨hTubeCompact, hcutoff, hθδ, htransProjCompact, htransProjY,
    hYcompact, htransContainerCompact, htransContainerY, hProjContainer, hclosureYDomain,
    hqImageClosure, hNoTerminal, hSpeedClosure, hFrontier, hEntrance, hExitFace⟩

end GKEK.Internal.Cusp

end
