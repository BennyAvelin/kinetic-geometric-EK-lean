/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.ShLemCurrent
public import GeometricKineticEK.Helper.Cusp.ShRemSaddleHeight
public import GeometricKineticEK.Helper.Cusp.ShRemSaddleHeightCutAdmissibility
public import GeometricKineticEK.Helper.Cusp.ShThmCapacityPlaneFlux
public import GeometricKineticEK.Helper.Cusp.ShThmCapacityOffPlaneArea
public import GeometricKineticEK.Helper.Cusp.ShLemGibbsCuspSpecialization
public import GeometricKineticEK.Helper.Std.StdGaussGreen.GaussGreenChartNormalAgreement
public import GeometricKineticEK.Helper.Std.StdGaussGreen.GaussGreenBoundaryIntegrable

/-! # The canonical cut recovers the capacity (proof of Theorem (sh:thm:capacity))

Parts of the normal-field and measurability bookkeeping are copied from the private helpers of
`GeometricKineticEK.Helper.Cusp.ShEqConfigurationFlux` and
`GeometricKineticEK.Helper.Cusp.ShRemSaddleHeightCutAdmissibility` (same project), since those are
private. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff Gradient

namespace GKEK.Internal.Cusp

/-! ### Copied helpers: outward normals and measurability of the flux density -/

section Normal

variable {d : ℕ}

private theorem cfxChart_norm (Ψ : Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1)) (v : GKEK.Chart (d - 1)) :
    ‖Ψ.linear.symm v‖ = ‖v‖ :=
  Ψ.linearIsometryEquiv.symm.norm_map v

/-- Any outward normal field in the sense of `CuspOutwardUnitNormal` satisfies the chart formula
for every chart. -/
private theorem cfxNormal_chart (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1)
    {O : Set (Pos d)} {ν : Pos d → Pos d} (hν : CuspOutwardUnitNormal O hd ν) :
    ∀ x ∈ frontier O,
      ∀ (Ψ : Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1))
        (h : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (V : Set (Pos d)),
        V ∈ 𝓝 x → ContDiff ℝ 1 h →
        (∀ y ∈ V,
          (y ∈ O ↔ (WithLp.ofLp (Ψ y)).1 < h (WithLp.ofLp (Ψ y)).2) ∧
          (y ∈ frontier O ↔ (WithLp.ofLp (Ψ y)).1 = h (WithLp.ofLp (Ψ y)).2)) →
        ν x = ‖Ψ.linear.symm
            (WithLp.toLp 2 ((1 : ℝ), -gradient h (WithLp.ofLp (Ψ x)).2))‖⁻¹ •
          Ψ.linear.symm (WithLp.toLp 2
            ((1 : ℝ), -gradient h (WithLp.ofLp (Ψ x)).2)) := by
  intro x hx Ψ h V hV hh hchart
  obtain ⟨Ψ₁, h₁, hh₁, V₁, hV₁, hchart₁, hνx⟩ := hν x hx
  have hagree := GKEK.Internal.Std.gaussGreenChartNormalAgreement O x Ψ₁ Ψ h₁ h V₁ V hV₁ hV hh₁
    hh hchart₁ hchart hx
  rw [cfxChart_norm, cfxChart_norm] at hagree
  rw [hνx, cfxChart_norm Ψ]
  exact hagree

/-- An outward normal has unit length on the boundary. -/
private theorem cfxNormal_norm (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1)
    {O : Set (Pos d)} {ν : Pos d → Pos d} (hν : CuspOutwardUnitNormal O hd ν)
    {x : Pos d} (hx : x ∈ frontier O) : ‖ν x‖ = 1 := by
  obtain ⟨Ψ, h, hh, V, hV, hchart, hνx⟩ := hν x hx
  have hunit := GKEK.Internal.Std.gaussGreenChartNormal_norm Ψ h x
  unfold GKEK.Internal.Std.gaussGreenChartNormal at hunit
  rw [cfxChart_norm] at hunit
  rw [hνx]
  exact hunit

end Normal

section Cutoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The fixed bump equal to one on the unit ball and supported in the ball of radius two. -/
private def cfxBump : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The expanding cutoffs `ζₙ x = ψ (x / (n + 1))`. -/
private def cfxCut (n : ℕ) (x : E) : ℝ := (cfxBump (E := E)) (((n : ℝ) + 1)⁻¹ • x)

private theorem cfxScale_ne (n : ℕ) : ((n : ℝ) + 1)⁻¹ ≠ 0 := by positivity

private theorem cfxCut_contDiff (n : ℕ) : ContDiff ℝ ∞ (cfxCut (E := E) n) :=
  (cfxBump (E := E)).contDiff.comp (contDiff_const_smul _)

private theorem cfxCut_hasCompactSupport (n : ℕ) : HasCompactSupport (cfxCut (E := E) n) :=
  (cfxBump (E := E)).hasCompactSupport.comp_homeomorph
    (Homeomorph.smulOfNeZero _ (cfxScale_ne n))

private theorem cfxCut_eq_one (n : ℕ) (x : E) (hx : ‖x‖ ≤ (n : ℝ) + 1) : cfxCut n x = 1 := by
  apply (cfxBump (E := E)).one_of_mem_closedBall
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  calc ((n : ℝ) + 1)⁻¹ * ‖x‖ ≤ ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
    _ = 1 := inv_mul_cancel₀ this.ne'
    _ ≤ _ := le_rfl

private theorem cfxCut_eventually_eq_one (x : E) : ∀ᶠ n : ℕ in atTop, cfxCut n x = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
  filter_upwards [eventually_ge_atTop N] with n hn
  apply cfxCut_eq_one
  have : (N : ℝ) ≤ n := by exact_mod_cast hn
  linarith

end Cutoff

section Measurability

variable {d : ℕ}

/-- The normal flux density `⟨j, ν⟩` is a.e. strongly measurable on the boundary: its components
are limits of the integrable boundary fluxes of the cutoff fields `ζₙ bᵢ`. -/
private theorem cfxBoundary_aesm (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1)
    (O : Set (Pos d)) (hC1 : GKEK.IsC1Domain O hd) {ν : Pos d → Pos d}
    (hν : CuspOutwardUnitNormal O hd ν) {j : Pos d → Pos d} (hj : Continuous j) :
    AEStronglyMeasurable (fun q => inner ℝ (j q) (ν q)) (μHE[d - 1].restrict (frontier O)) := by
  classical
  let b := stdOrthonormalBasis ℝ (Pos d)
  have hcomp : ∀ i, AEStronglyMeasurable (fun q => inner ℝ (b i) (ν q))
      (μHE[d - 1].restrict (frontier O)) := by
    intro i
    have hn : ∀ n : ℕ, AEStronglyMeasurable (fun q => cfxCut n q * inner ℝ (b i) (ν q))
        (μHE[d - 1].restrict (frontier O)) := by
      intro n
      have := (GKEK.Internal.Std.gaussGreenBoundaryIntegrable hd O hC1
        (fun x => cfxCut n x • b i)
        (((cfxCut_contDiff n).smul contDiff_const).of_le (by simp))
        ((cfxCut_hasCompactSupport n).smul_right) ν (cfxNormal_chart hd hν)).aestronglyMeasurable
      simpa [real_inner_smul_left] using this
    refine aestronglyMeasurable_of_tendsto_ae atTop hn
      (Filter.Eventually.of_forall fun q => ?_)
    exact tendsto_const_nhds.congr' ((cfxCut_eventually_eq_one q).mono fun n hn => by simp [hn])
  have hsum : (fun q => inner ℝ (j q) (ν q)) =
      fun q => ∑ i, inner ℝ (j q) (b i) * inner ℝ (b i) (ν q) := by
    funext q
    rw [b.sum_inner_mul_inner]
  rw [hsum]
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ (fun i _ => ?_)
  exact ((hj.inner (continuous_const : Continuous fun _ : Pos d => b i)).aestronglyMeasurable).mul
    (hcomp i)

end Measurability

/-! ### The terminals lie on the two sides of the canonical cut (copied) -/

section Terminals

variable {d : ℕ}

private theorem cfxTerminalProjInside
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (hstand : GKEK.Standing U qa qb) (lam : ℝ) (hlamHeight : lam < geo.height)
    (hlevel : GKEK.IsLevel U qa qb lam) (A : Set (Phase d))
    (hA : GKEK.IsTerminal U lam qa A) :
    GKEK.projQ A ⊆ geo.separatingDomain := by
  let t : ℝ := (lam + geo.height) / 2
  have hlamt : lam < t := by
    dsimp [t]
    linarith
  have htheight : t < geo.height := by
    dsimp [t]
    linarith
  have hqaLevel : ham U (Phase.mk qa 0) < t := by
    have hUqa : U qa < lam := lt_of_le_of_lt (le_max_left _ _) hlevel.1
    have hham : ham U (Phase.mk qa 0) = U qa := by
      simp [GKEK.ham, Phase.q, Phase.p, Phase.mk]
    rw [hham]
    exact lt_trans hUqa hlamt
  have hsub := (cuspSaddleHeight hd U qa qb geo hstand).2.1
  have hside := hsub t (le_of_lt htheight) (Phase.mk qa 0) hqaLevel
  have hAcomp : GKEK.well U lam (Phase.mk qa 0) ⊆
      connectedComponentIn {x : Phase d | ham U x < t} (Phase.mk qa 0) := by
    dsimp [GKEK.well]
    apply connectedComponentIn_mono
    intro x hx
    change ham U x ≤ lam at hx
    exact lt_of_le_of_lt hx hlamt
  intro q hq
  rcases hq with ⟨x, hxA, hxq⟩
  have hxcomp := hAcomp (hA.2 hxA)
  have hqaComp : Phase.mk qa 0 ∈
      connectedComponentIn {x : Phase d | ham U x < t} (Phase.mk qa 0) :=
    mem_connectedComponentIn hqaLevel
  rcases hside with hinside | houtside
  · rw [← hxq]
    exact hinside.1 hxcomp
  · have hqaOut : (Phase.mk qa 0).q ∉ closure geo.separatingDomain := houtside.1 hqaComp
    have hqaclos : (Phase.mk qa 0).q ∈ closure geo.separatingDomain := by
      simpa [Phase.q, Phase.mk] using subset_closure geo.qa_inside
    exact (hqaOut hqaclos).elim

private theorem cfxTerminalProjOutside
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (hstand : GKEK.Standing U qa qb) (lam : ℝ) (hlamHeight : lam < geo.height)
    (hlevel : GKEK.IsLevel U qa qb lam) (B : Set (Phase d))
    (hB : GKEK.IsTerminal U lam qb B) :
    GKEK.projQ B ⊆ (closure geo.separatingDomain)ᶜ := by
  let t : ℝ := (lam + geo.height) / 2
  have hlamt : lam < t := by
    dsimp [t]
    linarith
  have htheight : t < geo.height := by
    dsimp [t]
    linarith
  have hqbLevel : ham U (Phase.mk qb 0) < t := by
    have hUqb : U qb < lam := lt_of_le_of_lt (le_max_right _ _) hlevel.1
    have hham : ham U (Phase.mk qb 0) = U qb := by
      simp [GKEK.ham, Phase.q, Phase.p, Phase.mk]
    rw [hham]
    exact lt_trans hUqb hlamt
  have hsub := (cuspSaddleHeight hd U qa qb geo hstand).2.1
  have hside := hsub t (le_of_lt htheight) (Phase.mk qb 0) hqbLevel
  have hBcomp : GKEK.well U lam (Phase.mk qb 0) ⊆
      connectedComponentIn {x : Phase d | ham U x < t} (Phase.mk qb 0) := by
    dsimp [GKEK.well]
    apply connectedComponentIn_mono
    intro x hx
    change ham U x ≤ lam at hx
    exact lt_of_le_of_lt hx hlamt
  intro q hq
  rcases hq with ⟨x, hxB, hxq⟩
  have hxcomp := hBcomp (hB.2 hxB)
  have hqbComp : Phase.mk qb 0 ∈
      connectedComponentIn {x : Phase d | ham U x < t} (Phase.mk qb 0) :=
    mem_connectedComponentIn hqbLevel
  rcases hside with hinside | houtside
  · have hqbIn : (Phase.mk qb 0).q ∈ geo.separatingDomain := hinside.1 hqbComp
    exact (geo.qb_outside (subset_closure hqbIn)).elim
  · rw [← hxq]
    exact houtside.1 hxcomp

end Terminals

/-! ### The saddle patch -/

section Patch

variable {d : ℕ} {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1} {U : Pos d → ℝ} {qa qb : Pos d}

private theorem cfxTransverse_continuous (geo : CuspGeometrySeparation hd U qa qb) :
    Continuous geo.transverse :=
  continuousOn_univ.mp (geo.transverse_convex.continuousOn isOpen_univ)

private theorem cfxY_open (geo : CuspGeometrySeparation hd U qa qb) :
    IsOpen {y | geo.transverse y < geo.saddleRadius} :=
  isOpen_lt (cfxTransverse_continuous geo) continuous_const

private theorem cfxY_subset (geo : CuspGeometrySeparation hd U qa qb) :
    {y | geo.transverse y < geo.saddleRadius} ⊆ geo.transverseDomain := by
  intro y hy
  apply geo.compactSublevel_subset
  apply subset_closure
  exact lt_of_lt_of_le hy geo.saddleRadius_le

private theorem cfxChart_fst_continuous (geo : CuspGeometrySeparation hd U qa qb) :
    Continuous fun z => (WithLp.ofLp (geo.chart z)).1 :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin (d - 1)))).continuous.fst.comp
    geo.chart.continuous

private theorem cfxChart_snd_continuous (geo : CuspGeometrySeparation hd U qa qb) :
    Continuous fun z => (WithLp.ofLp (geo.chart z)).2 :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin (d - 1)))).continuous.snd.comp
    geo.chart.continuous

private theorem cfxPatch_eq (geo : CuspGeometrySeparation hd U qa qb) :
    cuspSaddlePlanePatch geo =
      {z | (WithLp.ofLp (geo.chart z)).1 = 0} ∩
        {z | (WithLp.ofLp (geo.chart z)).2 ∈ {y | geo.transverse y < geo.saddleRadius}} := by
  ext z
  simp only [cuspSaddlePlanePatch, mem_image, mem_prod, mem_singleton_iff, mem_inter_iff,
    mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨⟨a, y⟩, ⟨ha, hy⟩, rfl⟩, rfl⟩
    simp only at ha
    subst ha
    simpa using hy
  · rintro ⟨h1, h2⟩
    refine ⟨geo.chart z, ⟨((WithLp.ofLp (geo.chart z)).1, (WithLp.ofLp (geo.chart z)).2),
      ⟨h1, h2⟩, ?_⟩, by simp⟩
    exact WithLp.toLp_ofLp 2 (geo.chart z)

private theorem cfxPatch_measurable (geo : CuspGeometrySeparation hd U qa qb) :
    MeasurableSet (cuspSaddlePlanePatch geo) := by
  rw [cfxPatch_eq]
  exact ((isClosed_eq (cfxChart_fst_continuous geo) continuous_const).measurableSet).inter
    ((cfxY_open geo).preimage (cfxChart_snd_continuous geo)).measurableSet

private theorem cfxPatch_subset_frontier (geo : CuspGeometrySeparation hd U qa qb) :
    cuspSaddlePlanePatch geo ⊆ frontier geo.separatingDomain := by
  intro z hz
  have hz' : z ∈ geo.chart.symm '' (WithLp.toLp 2 '' ({0} ×ˢ geo.transverseDomain)) := by
    obtain ⟨_, ⟨⟨a, y⟩, ⟨ha, hy⟩, rfl⟩, rfl⟩ := hz
    exact ⟨_, ⟨(a, y), ⟨ha, cfxY_subset geo hy⟩, rfl⟩, rfl⟩
  rw [← geo.separator_patch] at hz'
  exact hz'.1


/-- In the slab `|q₁| < a₀`, `y ∈ Y₀`, the canonical separator is the subgraph `q₁ < 0`. -/
private theorem cfxSlab_chart (hstand : GKEK.Standing U qa qb)
    (geo : CuspGeometrySeparation hd U qa qb) (z : Pos d)
    (hs : (WithLp.ofLp (geo.chart z)).1 ∈ Ioo (-geo.radius) geo.radius)
    (hy : (WithLp.ofLp (geo.chart z)).2 ∈ geo.transverseDomain) :
    (z ∈ geo.separatingDomain ↔
        (WithLp.ofLp (geo.chart z)).1 < (fun _ : EuclideanSpace ℝ (Fin (d - 1)) => (0 : ℝ))
          (WithLp.ofLp (geo.chart z)).2) ∧
      (z ∈ frontier geo.separatingDomain ↔ (WithLp.ofLp (geo.chart z)).1 =
        (fun _ : EuclideanSpace ℝ (Fin (d - 1)) => (0 : ℝ)) (WithLp.ofLp (geo.chart z)).2) := by
  have hsad := cuspSaddleHeight hd U qa qb geo hstand
  have hzeq : z = geo.chart.symm (WithLp.toLp 2 ((WithLp.ofLp (geo.chart z)).1,
      (WithLp.ofLp (geo.chart z)).2)) := by
    rw [WithLp.toLp_ofLp 2 (geo.chart z)]
    exact (geo.chart.symm_apply_apply z).symm
  have hdisj : ∀ w, w ∈ geo.separatingDomain → w ∉ frontier geo.separatingDomain := by
    intro w hw hf
    have := geo.separating_c1.1.inter_frontier_eq
    rw [Set.eq_empty_iff_forall_notMem] at this
    exact this w ⟨hw, hf⟩
  simp only
  rcases lt_trichotomy (WithLp.ofLp (geo.chart z)).1 0 with hlt | heq | hgt
  · have hin : z ∈ geo.separatingDomain := by
      rw [hzeq]
      exact hsad.2.2.1 _ ⟨hs.1, hlt⟩ _ hy
    exact ⟨⟨fun _ => hlt, fun _ => hin⟩, ⟨fun h => (hdisj z hin h).elim, fun h => by
      linarith⟩⟩
  · have hfr : z ∈ frontier geo.separatingDomain := by
      have hmem : z ∈ geo.chart.symm '' (WithLp.toLp 2 '' ({0} ×ˢ geo.transverseDomain)) :=
        ⟨geo.chart z, ⟨((WithLp.ofLp (geo.chart z)).1, (WithLp.ofLp (geo.chart z)).2),
          ⟨heq, hy⟩, WithLp.toLp_ofLp 2 (geo.chart z)⟩, geo.chart.symm_apply_apply z⟩
      rw [← geo.separator_patch] at hmem
      exact hmem.1
    exact ⟨⟨fun h => (hdisj z h hfr).elim, fun h => by linarith⟩, ⟨fun _ => heq, fun _ => hfr⟩⟩
  · have hnot : z ∉ closure geo.separatingDomain := by
      rw [hzeq]
      exact hsad.2.2.2.1 _ ⟨hgt, hs.2⟩ _ hy
    exact ⟨⟨fun h => (hnot (subset_closure h)).elim, fun h => by linarith⟩,
      ⟨fun h => (hnot (frontier_subset_closure h)).elim, fun h => by linarith⟩⟩

/-- On the saddle patch the outward unit normal of the canonical cut is the chart direction `e₁`. -/
private theorem cfxPatch_normal (hstand : GKEK.Standing U qa qb)
    (geo : CuspGeometrySeparation hd U qa qb) {ν : Pos d → Pos d}
    (hν : CuspOutwardUnitNormal geo.separatingDomain hd ν) :
    ∀ x ∈ cuspSaddlePlanePatch geo, ν x = cuspSaddlePlaneNormal geo := by
  intro x hx
  have hxf := cfxPatch_subset_frontier geo hx
  rw [cfxPatch_eq] at hx
  obtain ⟨h1, h2⟩ := hx
  let V : Set (Pos d) := {z | (WithLp.ofLp (geo.chart z)).1 ∈ Ioo (-geo.radius) geo.radius} ∩
    {z | (WithLp.ofLp (geo.chart z)).2 ∈ geo.transverseDomain}
  have hVopen : IsOpen V :=
    (isOpen_Ioo.preimage (cfxChart_fst_continuous geo)).inter
      (geo.transverseDomain_open.preimage (cfxChart_snd_continuous geo))
  have hxV : x ∈ V := by
    refine ⟨?_, cfxY_subset geo h2⟩
    change (WithLp.ofLp (geo.chart x)).1 ∈ Ioo (-geo.radius) geo.radius
    rw [show (WithLp.ofLp (geo.chart x)).1 = 0 from h1]
    exact ⟨neg_lt_zero.2 geo.radius_pos, geo.radius_pos⟩
  have hform := cfxNormal_chart hd hν x hxf geo.chart (fun _ => (0 : ℝ)) V
    (hVopen.mem_nhds hxV) contDiff_const (fun z hz => cfxSlab_chart hstand geo z hz.1 hz.2)
  rw [hform]
  have hg : ∀ y : EuclideanSpace ℝ (Fin (d - 1)),
      gradient (fun _ : EuclideanSpace ℝ (Fin (d - 1)) => (0 : ℝ)) y = 0 := fun y => by
    simp [gradient]
  simp only [hg, neg_zero]
  have hnorm : ‖geo.chart.linear.symm (WithLp.toLp 2 ((1 : ℝ),
      (0 : EuclideanSpace ℝ (Fin (d - 1)))))‖ = 1 := by
    rw [cfxChart_norm]
    simp
  rw [hnorm, inv_one, one_smul]
  rfl

end Patch

/-! ### Splitting the flux through the canonical cut -/

section Split

variable {d : ℕ} {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1} {U : Pos d → ℝ} {qa qb : Pos d}

/-- The exponential weight is integrable on a cut of finite weighted area. -/
private theorem cfxWeight_integrable (hUcont : Continuous U) {ε : ℝ}
    (S : Set (Pos d)) (hfin : ∫⁻ q in S, ENNReal.ofReal (Real.exp (-U q / ε)) ∂μHE[d - 1] < ⊤) :
    Integrable (fun q => Real.exp (-U q / ε)) (μHE[d - 1].restrict S) := by
  refine ⟨(Real.continuous_exp.comp (hUcont.neg.div_const ε)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun q => (Real.exp_pos _).le)]
  exact hfin

/-- The flux through the canonical cut differs from the flux through its saddle patch by at most
`k ∫_{Σ_*'} e^{-U/ε}`. -/
private theorem cfxFlux_split (hstand : GKEK.Standing U qa qb)
    (geo : CuspGeometrySeparation hd U qa qb) {ε k : ℝ} {j ν : Pos d → Pos d}
    (hj : Continuous j) (hbound : ∀ q, ‖j q‖ ≤ k * Real.exp (-U q / ε))
    (hν : CuspOutwardUnitNormal geo.separatingDomain hd ν)
    (hfin : ∫⁻ q in frontier geo.separatingDomain,
      ENNReal.ofReal (Real.exp (-U q / ε)) ∂μHE[d - 1] < ⊤) :
    |(∫ q in frontier geo.separatingDomain, inner ℝ (j q) (ν q) ∂μHE[d - 1]) -
        cuspSaddlePatchFlux geo j| ≤
      k * ∫ q in frontier geo.separatingDomain \ cuspSaddlePlanePatch geo,
        Real.exp (-U q / ε) ∂μHE[d - 1] := by
  set S := frontier geo.separatingDomain with hS
  set P := cuspSaddlePlanePatch geo with hP
  have hSmeas : MeasurableSet S := isClosed_frontier.measurableSet
  have hPmeas : MeasurableSet P := cfxPatch_measurable geo
  have hweight := cfxWeight_integrable hstand.lip.continuous S hfin
  have hGaesm := cfxBoundary_aesm hd geo.separatingDomain geo.separating_c1 hν hj
  have hGbound : ∀ q ∈ S, ‖inner ℝ (j q) (ν q)‖ ≤ k * Real.exp (-U q / ε) := by
    intro q hq
    calc ‖inner ℝ (j q) (ν q)‖ ≤ ‖j q‖ * ‖ν q‖ := norm_inner_le_norm _ _
      _ = ‖j q‖ := by rw [cfxNormal_norm hd hν hq, mul_one]
      _ ≤ _ := hbound q
  have hGint : Integrable (fun q => inner ℝ (j q) (ν q)) (μHE[d - 1].restrict S) :=
    Integrable.mono' (hweight.const_mul k) hGaesm
      ((ae_restrict_iff' hSmeas).2 (Filter.Eventually.of_forall hGbound))
  have hsplit := integral_inter_add_sdiff (μ := μHE[d - 1]) hPmeas hGint
  have hinter : S ∩ P = P := inter_eq_right.2 (cfxPatch_subset_frontier geo)
  rw [hinter] at hsplit
  have hpatch : ∫ q in P, inner ℝ (j q) (ν q) ∂μHE[d - 1] = cuspSaddlePatchFlux geo j := by
    refine setIntegral_congr_fun hPmeas fun q hq => ?_
    rw [cfxPatch_normal hstand geo hν q hq]
  have hdiffmeas : MeasurableSet (S \ P) := hSmeas.diff hPmeas
  have hdiff : (∫ q in S, inner ℝ (j q) (ν q) ∂μHE[d - 1]) - cuspSaddlePatchFlux geo j =
      ∫ q in S \ P, inner ℝ (j q) (ν q) ∂μHE[d - 1] := by
    rw [← hsplit, hpatch]
    ring
  rw [hdiff, ← integral_const_mul]
  have hint2 : Integrable (fun q => k * Real.exp (-U q / ε)) (μHE[d - 1].restrict (S \ P)) :=
    (hweight.const_mul k).mono_measure (Measure.restrict_mono sdiff_subset le_rfl)
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hint2 ?_
  filter_upwards [(ae_restrict_iff' hdiffmeas).2
    (Filter.Eventually.of_forall fun q (hq : q ∈ S \ P) => hGbound q hq.1)] with q hq using hq

end Split

/-! ### The main theorem -/

section Main

variable {d : ℕ}

/-- Copy of the private conversion of the off plane area step in the proof of Theorem
(sh:thm:capacity): the separated geometry contains the unseparated cusp geometry. -/
private def cfxGeometryData {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1} {U : Pos d → ℝ}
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

/-- The plane Gibbs integral over `Y` and the convex profile integral have ratio tending to one (the
cusp specialization step in the proof of Lemma (sh:lem:gibbs)). -/
private theorem cfxGibbsRatio (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (hstand : GKEK.Standing U qa qb) :
    Filter.Tendsto (fun ε => (∫ y in {y | geo.transverse y < geo.saddleRadius},
        Real.exp (-(cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential
          y / ε) ∂volume) /
      (∫ y in {y | geo.transverse y < geo.saddleRadius},
        Real.exp (-geo.transverse y / ε) ∂volume)) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
  obtain ⟨S, hSG, hSr, hSY₀, hSW, hGibbs, _hcompact⟩ :=
    cuspPlaneGibbsSpecialization hd U (cfxGeometryData geo) hstand.lip
  obtain ⟨c, Cg, εg, hc, hCg, hεg, hbounds, hratio, _htail⟩ := hGibbs
  have hwell : cuspGibbsWell S = {y | geo.transverse y < geo.saddleRadius} := by
    ext y
    simp only [cuspGibbsWell, Set.mem_ofPred_eq, hSY₀, hSG, hSr]
    exact ⟨fun hy => hy.2, fun hy => ⟨cfxY_subset geo hy, hy⟩⟩
  have hW : S.W = (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential :=
    hSW
  refine hratio.congr fun ε => ?_
  simp only [cuspGibbsIntegral, hwell, hW, hSG]
  rfl


/-- For one positive temperature: the finite forward and adjoint source package, and, up to the
certified area scale, the canonical-cut flux identity together with the bound of the flux outside
the saddle patch. -/
private theorem cfxPerEps (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (hstand : GKEK.Standing U qa qb) (lam γ : ℝ) (hlam : lam < geo.height)
    (hlevel : GKEK.IsLevel U qa qb lam) (hγ : 0 < γ) (A B : Set (Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B) (hAB : Disjoint A B)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ μA μB ηA ηB : Measure (Phase d),
      (IsFiniteMeasure μA ∧ IsFiniteMeasure μB ∧ IsFiniteMeasure ηA ∧ IsFiniteMeasure ηB ∧
        μA ((frontier A)ᶜ) = 0 ∧ μB ((frontier B)ᶜ) = 0 ∧ ηA ((frontier A)ᶜ) = 0 ∧
        ηB ((frontier B)ᶜ) = 0 ∧
        (∀ φ, GKEK.IsPhaseTest φ →
          GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε
              (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) φ =
            (∫ x, φ x ∂μA) - ∫ x, φ x ∂μB) ∧
        GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
          (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) ηA ηB ∧
        GKEK.Internal.Assembly.sourceCapacityMass A ηA = μA (frontier A)) ∧
      (ε ≤ geo.areaScale → ∃ ν, CuspOutwardUnitNormal geo.separatingDomain hd ν ∧
        ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A ηA) =
          ∫ q in frontier geo.separatingDomain,
            inner ℝ ((cuspCurrentData U ε
              (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B)).current q) (ν q)
              ∂μHE[d - 1] ∧
        |ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A ηA) -
            cuspSaddlePatchFlux geo (cuspCurrentData U ε
              (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B)).current| ≤
          ε * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2) *
            ∫ q in frontier geo.separatingDomain \ cuspSaddlePlanePatch geo,
              Real.exp (-U q / ε) ∂μHE[d - 1]) := by
  obtain ⟨μA, μB, ηA, ηB, hμAfin, hμBfin, hηAfin, hηBfin, hμAsupp, hμBsupp, hηAsupp, hηBsupp,
    hforward, hadj, hmass, -, -, -, hflux⟩ :=
    cuspConfigurationFluxIdentity hd U qa qb hstand lam γ ε hlevel hγ hε A B hA hB hAB
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hjcont, -, hjbound, -⟩ :=
    cuspCurrentLemma hd U qa qb hstand lam γ ε hlevel hγ hε A B hA hB hAB
  have hcut := cuspCanonicalCutAdmissibility hd U qa qb geo hstand lam hlam A B hA hB hlevel hAB
  have hAin := cfxTerminalProjInside hd U qa qb geo hstand lam hlam hlevel A hA
  have hBout := cfxTerminalProjOutside hd U qa qb geo hstand lam hlam hlevel B hB
  refine ⟨μA, μB, ηA, ηB, ⟨hμAfin, hμBfin, hηAfin, hηBfin, hμAsupp, hμBsupp, hηAsupp, hηBsupp,
    hforward, hadj, hmass⟩, fun hεs => ?_⟩
  have hfin := hcut.2.1 ε hε hεs
  obtain ⟨ν, hν, hid, -⟩ := hflux geo.separatingDomain geo.separating_c1.1 geo.separating_c1
    hAin hBout hfin
  refine ⟨ν, hν, hid, ?_⟩
  rw [hid]
  exact cfxFlux_split hstand geo hjcont hjbound hν hfin


/-- The canonical flux step in the proof of Theorem (sh:thm:capacity): there is one finite family of
forward and adjoint boundary-source measures, with the common mass
`c_ε = sourceCapacityMass A (ηA ε) = μA ε (frontier A)`, such that for `0 < ε ≤ geo.areaScale` the
real capacity `c_ε` equals the oriented flux of the selected configuration current through the
canonical cut `∂O_*`, and, as `ε ↓ 0`, `c_ε ~ ε e^{-H_*/ε} (2πε)^{(d-1)/2} I_{W,ε}` and
`I_{W,ε} ~ I_{G,ε}`, where `I_{F,ε} = ∫_Y e^{-F/ε}`. -/
theorem cuspCanonicalFluxAsymptotic {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ) (qa qb : Pos d)
    (geo : CuspGeometrySeparation hd U qa qb) (hsharp : CuspSharpProfile geo.unstable)
    (hstand : GKEK.Standing U qa qb) (lam γ : ℝ) (hlam : lam < geo.height)
    (hlevel : GKEK.IsLevel U qa qb lam) (hγ : 0 < γ) (A B : Set (Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B) (hAB : Disjoint A B)
    (force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable geo.transverse
      (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y)) :
    ∃ μA μB ηA ηB : ℝ → Measure (Phase d),
      (∀ ε, 0 < ε → IsFiniteMeasure (μA ε) ∧ IsFiniteMeasure (μB ε) ∧
        IsFiniteMeasure (ηA ε) ∧ IsFiniteMeasure (ηB ε) ∧
        μA ε ((frontier A)ᶜ) = 0 ∧ μB ε ((frontier B)ᶜ) = 0 ∧
        ηA ε ((frontier A)ᶜ) = 0 ∧ ηB ε ((frontier B)ᶜ) = 0 ∧
        (∀ φ, GKEK.IsPhaseTest φ →
          GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε
              (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) φ =
            (∫ x, φ x ∂(μA ε)) - ∫ x, φ x ∂(μB ε)) ∧
        GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
          (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) (ηA ε) (ηB ε) ∧
        GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) = μA ε (frontier A)) ∧
      (∀ ε, 0 < ε → ε ≤ geo.areaScale →
        ∃ ν, CuspOutwardUnitNormal geo.separatingDomain hd ν ∧
          ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)) =
            ∫ q in frontier geo.separatingDomain,
              inner ℝ ((cuspCurrentData U ε
                (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B)).current q) (ν q)
                ∂μHE[d - 1]) ∧
      Filter.Tendsto
        (fun ε => ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)) /
          (ε * Real.exp (-geo.height / ε) * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2) *
            ∫ y in {y | geo.transverse y < geo.saddleRadius},
              Real.exp (-(cuspPlaneData geo.chart U geo.height geo.unstable
                geo.transverse).potential y / ε) ∂volume))
        (nhdsWithin 0 (Ioi 0)) (nhds 1) ∧
      Filter.Tendsto
        (fun ε => (∫ y in {y | geo.transverse y < geo.saddleRadius},
            Real.exp (-(cuspPlaneData geo.chart U geo.height geo.unstable
              geo.transverse).potential y / ε) ∂volume) /
          (∫ y in {y | geo.transverse y < geo.saddleRadius},
            Real.exp (-geo.transverse y / ε) ∂volume))
        (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
  have hperAll := fun ε (hε : 0 < ε) =>
    cfxPerEps hd U qa qb geo hstand lam γ hlam hlevel hγ A B hA hB hAB ε hε
  choose! μA μB ηA ηB hP using hperAll
  refine ⟨μA, μB, ηA, ηB, fun ε hε => (hP ε hε).1, fun ε hε hεs => ?_, ?_,
    cfxGibbsRatio hd U qa qb geo hstand⟩
  · obtain ⟨ν, hν, hid, -⟩ := (hP ε hε).2 hεs
    exact ⟨ν, hν, hid⟩
  · obtain ⟨-, hplane, -⟩ := cuspSaddlePlaneFluxAsymptotic hd U qa qb geo hsharp hstand lam γ
      hlam A B hA hB hlevel hAB hγ force
    obtain ⟨C, ε₀, hC, hε₀, hoff⟩ := cuspOffPlaneAreaEstimate hd U qa qb geo hstand
    obtain ⟨-, hoffpos, hofflim⟩ := hoff
    set IW : ℝ → ℝ := fun ε => ∫ y in {y | geo.transverse y < geo.saddleRadius},
      Real.exp (-(cuspPlaneData geo.chart U geo.height geo.unstable
        geo.transverse).potential y / ε) ∂volume with hIW
    set Iout : ℝ → ℝ := fun ε => Real.exp (geo.height / ε) *
      ∫ q in frontier geo.separatingDomain \ cuspSaddlePlanePatch geo,
        Real.exp (-U q / ε) ∂μHE[d - 1] with hIout
    set Pf : ℝ → ℝ := fun ε => cuspSaddlePatchFlux geo (cuspCurrentData U ε
      (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B)).current with hPf
    set m : ℝ → ℝ := fun ε => ENNReal.toReal
      (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)) with hm
    set D : ℝ → ℝ := fun ε => ε * Real.exp (-geo.height / ε) *
      (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2) * IW ε with hD
    have hE : Ioo (0 : ℝ) (min ε₀ geo.areaScale) ∈ nhdsWithin (0 : ℝ) (Ioi 0) :=
      Ioo_mem_nhdsGT (lt_min hε₀ geo.areaScale_pos)
    have hplane' : Filter.Tendsto (fun ε => Pf ε / D ε) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      refine hplane.congr fun ε => ?_
      simp only [hD, hPf, hIW, mul_assoc]
    have hzero : Filter.Tendsto (fun ε => (m ε - Pf ε) / D ε) (nhdsWithin 0 (Ioi 0))
        (nhds 0) := by
      refine squeeze_zero_norm' ?_ hofflim
      filter_upwards [hE] with ε hε
      have hε0 : 0 < ε := hε.1
      have hεs : ε ≤ geo.areaScale := (lt_of_lt_of_le hε.2 (min_le_right _ _)).le
      have hIWpos : 0 < IW ε := (hoffpos ε hε).1
      have hexp : Real.exp (geo.height / ε) * Real.exp (-geo.height / ε) = 1 := by
        rw [← Real.exp_add, show geo.height / ε + -geo.height / ε = 0 by ring, Real.exp_zero]
      have hDpos : 0 < D ε := by
        have : 0 < (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2) := by positivity
        simp only [hD]
        positivity
      obtain ⟨ν, hν, hid, hbd⟩ := (hP ε hε0).2 hεs
      set T := ∫ q in frontier geo.separatingDomain \ cuspSaddlePlanePatch geo,
        Real.exp (-U q / ε) ∂μHE[d - 1] with hT
      have hkey : ε * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2) * T / D ε = Iout ε / IW ε := by
        rw [div_eq_div_iff hDpos.ne' hIWpos.ne']
        simp only [hD, hIout]
        linear_combination (-(ε * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2) * T * IW ε)) * hexp
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hDpos]
      exact (div_le_div_of_nonneg_right hbd hDpos.le).trans hkey.le
    have hsum := hplane'.add hzero
    rw [add_zero] at hsum
    refine hsum.congr fun ε => ?_
    rw [← add_div, add_sub_cancel]

end Main

end GKEK.Internal.Cusp

end
