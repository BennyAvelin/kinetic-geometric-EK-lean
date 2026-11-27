/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.ShPropBranchesReflectedWeakEquation
public import GeometricKineticEK.Helper.Wells.ThmFlatness
public import GeometricKineticEK.Helper.Wells.LemSeparator
public import GeometricKineticEK.Helper.Standing.AssmStandingHamiltonianSublevels
public import GeometricKineticEK.Helper.Capacity.CaTerminalEllipsoidLipschitz
public import GeometricKineticEK.Helper.Cusp.ShEqTube
public import GeometricKineticEK.Helper.Cusp.ShEqExit
public import GeometricKineticEK.Helper.Cusp.ShEqLongLimit
public import GeometricKineticEK.Helper.Cusp.ShEqTransStart
public import GeometricKineticEK.Helper.Cusp.ShEqTransBarrier
public import GeometricKineticEK.Helper.Cusp.ShPropBranchesLongitudinalBarrier
public import GeometricKineticEK.Helper.Cusp.ShPropBranchesExitFlatness
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.PhaseOperatorBounds
public import GeometricKineticEK.Helper.Cusp.ShPropBranchesWeakComparison.CuspTubeIsOpen
public import GeometricKineticEK.Helper.Cusp.ShPropBranchesWeakComparison.CuspWeakBarrierGeneratorData
public import GeometricKineticEK.Helper.Cusp.ShPropBranchesWeakComparison.CuspTransverseBarrierRegularity
public import GeometricKineticEK.Helper.Cusp.ShPropBranchesWeakComparison.CuspLongitudinalBarrierRegularity
public import GeometricKineticEK.Helper.Cusp.ShPropBranchesWeakComparison.CuspCompareOnTruncatedSlab
public import GeometricKineticEK.Helper.Cusp.ShPropBranchesWeakComparison.CuspWeakComparisonChartEquiv

/-! # Reflected negative branch: global properties and the section identity

Support for the reflected limit step in the proof of Proposition (sh:prop:branches). This file
proves the part of the target that does not need the barrier comparison: continuity and range of the
Wells selector and of its reflected complement at every positive temperature, and the section
identity that turns the reflected positive-momentum section into the negative-momentum section of
the original selector. -/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace GKEK.Internal.Cusp

/-- The reflection of the saddle plane `(0, y)` is the identity on configuration space. -/
private theorem cuspReflectedFlipQ_plane {d : ℕ} (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (y : EuclideanSpace ℝ (Fin (d - 1))) :
    Ψ.symm (WithLp.toLp 2 (-((WithLp.ofLp (Ψ (Ψ.symm (WithLp.toLp 2 ((0 : ℝ), y))))).1),
      (WithLp.ofLp (Ψ (Ψ.symm (WithLp.toLp 2 ((0 : ℝ), y))))).2)) =
      Ψ.symm (WithLp.toLp 2 ((0 : ℝ), y)) := by
  simp

/-- The reflection flips the longitudinal momentum coordinate of a chart section point. -/
private theorem cuspReflectedFlipP_section {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) (p₁ : ℝ)
    (p' : EuclideanSpace ℝ (Fin (d - 1))) :
    Ψ.linearIsometryEquiv.symm (WithLp.toLp 2
      (-((WithLp.ofLp (Ψ.linearIsometryEquiv
        (Ψ.linearIsometryEquiv.symm (WithLp.toLp 2 (p₁, p'))))).1),
      (WithLp.ofLp (Ψ.linearIsometryEquiv
        (Ψ.linearIsometryEquiv.symm (WithLp.toLp 2 (p₁, p'))))).2)) =
      Ψ.linearIsometryEquiv.symm (WithLp.toLp 2 (-p₁, p')) := by
  simp

/-- The reflected limit step in the proof of Proposition (sh:prop:branches), global part and section
identity: the first and second conjuncts of the target, with the quantifier order of the source (`P`
and `T` fixed first, and the section identity at every positive temperature). -/
theorem cuspReflectedBranchBasics {d : ℕ} (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1)
    (U : Pos d → ℝ) (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (hstand : GKEK.Standing U qa qb) (lam : ℝ) (hlam : lam < geo.height)
    (A B : Set (Phase d)) (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (hlevel : GKEK.IsLevel U qa qb lam) (hAB : Disjoint A B) (γ : ℝ) (hγ : 0 < γ) :
    let flipQ := fun q : Pos d => geo.chart.symm (WithLp.toLp 2
      (-((WithLp.ofLp (geo.chart q)).1), (WithLp.ofLp (geo.chart q)).2))
    let flipP := fun p : Pos d => geo.chart.linearIsometryEquiv.symm (WithLp.toLp 2
      (-((WithLp.ofLp (geo.chart.linearIsometryEquiv p)).1),
        (WithLp.ofLp (geo.chart.linearIsometryEquiv p)).2))
    let S := fun x : Phase d => Phase.mk (flipQ x.q) (flipP x.p)
    let h : ℝ → Phase d → ℝ := fun ε => GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
    let hleft : ℝ → Phase d → ℝ := fun ε x => 1 - h ε (S x)
    (∀ ε, 0 < ε → Continuous (h ε) ∧ (∀ x, 0 ≤ h ε x ∧ h ε x ≤ 1) ∧ Continuous (hleft ε) ∧
        (∀ x, 0 ≤ hleft ε x ∧ hleft ε x ≤ 1)) ∧
      ∀ P : ℝ, ∀ ε, 0 < ε → ∀ y p',
        hleft ε (cuspChartPhase geo.chart 0 y (Real.sqrt ε * P) p') =
          1 - h ε (cuspChartPhase geo.chart 0 y (-Real.sqrt ε * P) p') := by
  intro flipQ flipP S h hleft
  refine ⟨?_, ?_⟩
  · intro ε hε
    obtain ⟨hc, hr, hcl, hrl, -⟩ :=
      cuspReflectedWeakEquation hd U qa qb geo hstand lam γ ε hlam hγ hε hlevel A B hA hB hAB
    exact ⟨hc, hr, hcl, hrl⟩
  · intro P ε hε y p'
    have hS : S (cuspChartPhase geo.chart 0 y (Real.sqrt ε * P) p') =
        cuspChartPhase geo.chart 0 y (-Real.sqrt ε * P) p' := by
      change Phase.mk (flipQ (geo.chart.symm (WithLp.toLp 2 ((0 : ℝ), y))))
        (flipP (geo.chart.linearIsometryEquiv.symm (WithLp.toLp 2 (Real.sqrt ε * P, p')))) = _
      have h1 := cuspReflectedFlipQ_plane geo.chart y
      have h2 := cuspReflectedFlipP_section geo.chart (Real.sqrt ε * P) p'
      change Phase.mk _ _ = Phase.mk _ _
      rw [show flipQ (geo.chart.symm (WithLp.toLp 2 ((0 : ℝ), y))) =
        geo.chart.symm (WithLp.toLp 2 ((0 : ℝ), y)) from h1,
        show flipP (geo.chart.linearIsometryEquiv.symm (WithLp.toLp 2 (Real.sqrt ε * P, p'))) =
          geo.chart.linearIsometryEquiv.symm (WithLp.toLp 2 (-(Real.sqrt ε * P), p')) from h2]
      rw [neg_mul]
    change 1 - h ε (S _) = _
    rw [hS]

/-- The reflected limit step in the proof of Proposition (sh:prop:branches): the negative branch
supremum of the Wells selector equals the positive-momentum section supremum of its reflected
complement. This is the section identity applied inside the supremum; the saddle-plane data `Y` and
`Q` are unchanged because the reflection fixes the plane `q₁ = 0`. -/
theorem cuspNegativeBranchSup_eq_reflectedSection {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) (h hleft : Phase d → ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin (d - 1))))
    (Q : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (ε P T : ℝ)
    (hsec : ∀ y p', hleft (cuspChartPhase Ψ 0 y (Real.sqrt ε * P) p') =
      1 - h (cuspChartPhase Ψ 0 y (-Real.sqrt ε * P) p')) :
    cuspNegativeBranchSup Ψ h Y Q ε P T =
      sSup ((fun z => hleft (cuspChartPhase Ψ 0 z.1 (Real.sqrt ε * P) z.2)) ''
        {z : EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1)) |
          z.1 ∈ Y ∧ Q z.1 z.2 ≤ T * ε}) := by
  unfold cuspNegativeBranchSup
  congr 1
  apply Set.image_congr
  intro z _
  exact (hsec z.1 z.2).symm

/-- The reflected limit step in the proof of Proposition (sh:prop:branches), reduction. The whole
target follows from the one remaining analytic input: the uniform limit of the reflected complement
`1 - h_ε ∘ S` on the positive-momentum saddle-plane section `Q ≤ Tε`. The hypotheses `hsharp` and
the general force data of the target are consumed only by that input. -/
theorem cuspReflectedBranchLimit_of_sectionLimit {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1)
    (U : Pos d → ℝ) (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (hstand : GKEK.Standing U qa qb) (lam : ℝ) (hlam : lam < geo.height)
    (A B : Set (Phase d)) (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (hlevel : GKEK.IsLevel U qa qb lam) (hAB : Disjoint A B) (γ : ℝ) (hγ : 0 < γ) :
    let flipQ := fun q : Pos d => geo.chart.symm (WithLp.toLp 2
      (-((WithLp.ofLp (geo.chart q)).1), (WithLp.ofLp (geo.chart q)).2))
    let flipP := fun p : Pos d => geo.chart.linearIsometryEquiv.symm (WithLp.toLp 2
      (-((WithLp.ofLp (geo.chart.linearIsometryEquiv p)).1),
        (WithLp.ofLp (geo.chart.linearIsometryEquiv p)).2))
    let S := fun x : Phase d => Phase.mk (flipQ x.q) (flipP x.p)
    let h : ℝ → Phase d → ℝ := fun ε => GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
    let hleft : ℝ → Phase d → ℝ := fun ε x => 1 - h ε (S x)
    (∀ P T : ℝ, 0 < P → 0 ≤ T →
      Tendsto (fun ε => sSup ((fun z => hleft ε (cuspChartPhase geo.chart 0 z.1
          (Real.sqrt ε * P) z.2)) ''
        {z : EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1)) |
          z.1 ∈ {y | geo.transverse y < geo.saddleRadius} ∧
            (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy z.1 z.2 ≤
              T * ε})) (nhdsWithin 0 (Ioi 0)) (nhds 0)) →
    (∀ ε, 0 < ε → Continuous (h ε) ∧ (∀ x, 0 ≤ h ε x ∧ h ε x ≤ 1) ∧ Continuous (hleft ε) ∧
        (∀ x, 0 ≤ hleft ε x ∧ hleft ε x ≤ 1)) ∧
      ∀ P T : ℝ, 0 < P → 0 ≤ T →
        (∀ ε, 0 < ε → ∀ y p',
          hleft ε (cuspChartPhase geo.chart 0 y (Real.sqrt ε * P) p') =
            1 - h ε (cuspChartPhase geo.chart 0 y (-Real.sqrt ε * P) p')) ∧
        Tendsto (fun ε => cuspNegativeBranchSup geo.chart (h ε)
          {y | geo.transverse y < geo.saddleRadius}
          (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy ε P T)
          (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  intro flipQ flipP S h hleft hsec
  obtain ⟨hglob, hsecid⟩ :=
    cuspReflectedBranchBasics hd U qa qb geo hstand lam hlam A B hA hB hlevel hAB γ hγ
  refine ⟨hglob, fun P T hP hT => ⟨fun ε hε => hsecid P ε hε, ?_⟩⟩
  refine (hsec P T hP hT).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (cuspNegativeBranchSup_eq_reflectedSection geo.chart (h ε) (hleft ε)
    {y | geo.transverse y < geo.saddleRadius}
    (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy ε P T
    (fun y p' => hsecid P ε hε y p')).symm


/-- The reflected limit step in the proof of Proposition (sh:prop:branches): The linear isometry
`(s, y) ↦ (-s, y)` of the saddle chart. -/
noncomputable def cuspReflectedChartFirst {m : ℕ} :
    GKEK.Chart m ≃ₗᵢ[ℝ] GKEK.Chart m :=
  LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.neg ℝ)
    (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin m)))

/-- The reflected limit step in the proof of Proposition (sh:prop:branches): Coordinates of the
chart reflection. -/
theorem cuspReflectedChartFirst_apply {m : ℕ} (c : GKEK.Chart m) :
    cuspReflectedChartFirst (m := m) c = WithLp.toLp 2 (-(WithLp.ofLp c).1, (WithLp.ofLp c).2) := by
  rfl

/-- The reflected limit step in the proof of Proposition (sh:prop:branches): First coordinate of the
chart reflection. -/
theorem cuspReflectedChartFirst_fst {m : ℕ} (c : GKEK.Chart m) :
    (WithLp.ofLp (cuspReflectedChartFirst (m := m) c)).1 = -(WithLp.ofLp c).1 := rfl

/-- The reflected limit step in the proof of Proposition (sh:prop:branches): Transverse coordinates
of the chart reflection. -/
theorem cuspReflectedChartFirst_snd {m : ℕ} (c : GKEK.Chart m) :
    (WithLp.ofLp (cuspReflectedChartFirst (m := m) c)).2 = (WithLp.ofLp c).2 := rfl

/-- The reflected limit step in the proof of Proposition (sh:prop:branches): the saddle chart with
its longitudinal coordinate reflected. -/
noncomputable def cuspReflectedChart {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) :
    AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)) :=
  Ψ.trans (cuspReflectedChartFirst (m := d - 1)).toAffineIsometryEquiv

/-- The reflected limit step in the proof of Proposition (sh:prop:branches): The inverse of the
reflected chart on chart coordinates. -/
theorem cuspReflectedChart_symm {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin (d - 1))) :
    (cuspReflectedChart Ψ).symm (WithLp.toLp 2 (s, y)) = Ψ.symm (WithLp.toLp 2 (-s, y)) := by
  have h : (cuspReflectedChartFirst (m := d - 1)).symm (WithLp.toLp 2 (s, y)) =
      WithLp.toLp 2 (-s, y) := by
    rw [LinearIsometryEquiv.symm_apply_eq]
    simp [cuspReflectedChartFirst]
  change Ψ.symm ((cuspReflectedChartFirst (m := d - 1)).symm (WithLp.toLp 2 (s, y))) = _
  rw [h]



/-- The reflected limit step in the proof of Proposition (sh:prop:branches): Inside a boundary chart
of an open set the closure is the closed subgraph region. -/
theorem cuspReflectedC1_closure_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} {O : Set E} (hOopen : IsOpen O) (Ψ : E ≃ᵃⁱ[ℝ] GKEK.Chart m)
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (V : Set E)
    (hV : ∀ y ∈ V, (y ∈ O ↔ (WithLp.ofLp (Ψ y)).1 < h (WithLp.ofLp (Ψ y)).2) ∧
      (y ∈ frontier O ↔ (WithLp.ofLp (Ψ y)).1 = h (WithLp.ofLp (Ψ y)).2)) :
    ∀ y ∈ V, (y ∈ closure O ↔ (WithLp.ofLp (Ψ y)).1 ≤ h (WithLp.ofLp (Ψ y)).2) := by
  intro y hy
  obtain ⟨h1, h2⟩ := hV y hy
  constructor
  · intro hcl
    by_cases hyO : y ∈ O
    · exact (h1.1 hyO).le
    · have : y ∈ frontier O := by
        rw [hOopen.frontier_eq]; exact ⟨hcl, hyO⟩
      exact (h2.1 this).le
  · intro hle
    rcases hle.lt_or_eq with hlt | heq
    · exact subset_closure (h1.2 hlt)
    · exact frontier_subset_closure (h2.2 heq)

/-- The reflected limit step in the proof of Proposition (sh:prop:branches): Every neighbourhood of
a boundary point contains chart points strictly above the graph. -/
theorem cuspReflectedC1_exists_above {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (Ψ : E ≃ᵃⁱ[ℝ] GKEK.Chart m)
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (V : Set E) (z : E) (hzV : V ∈ 𝓝 z)
    (hz : (WithLp.ofLp (Ψ z)).1 = h (WithLp.ofLp (Ψ z)).2) (N : Set E) (hN : N ∈ 𝓝 z) :
    ∃ y ∈ N, y ∈ V ∧ h (WithLp.ofLp (Ψ y)).2 < (WithLp.ofLp (Ψ y)).1 := by
  let e : GKEK.Chart m := WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m)))
  let γ : ℝ → E := fun t => Ψ.symm (Ψ z + t • e)
  have hγ : Continuous γ :=
    Ψ.symm.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hγ0 : γ 0 = z := by simp [γ]
  have hpre : γ ⁻¹' (N ∩ V) ∈ 𝓝 (0 : ℝ) := by
    apply hγ.continuousAt.preimage_mem_nhds
    rw [hγ0]
    exact Filter.inter_mem hN hzV
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hpre
  have ht : (r / 2) ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  refine ⟨γ (r / 2), (hball ht).1, (hball ht).2, ?_⟩
  have hΨ : Ψ (γ (r / 2)) = Ψ z + (r / 2) • e := by simp [γ]
  rw [hΨ]
  have h1 : (WithLp.ofLp (Ψ z + (r / 2) • e)).1 = (WithLp.ofLp (Ψ z)).1 + r / 2 := by
    simp [e]
  have h2 : (WithLp.ofLp (Ψ z + (r / 2) • e)).2 = (WithLp.ofLp (Ψ z)).2 := by
    simp [e]
  rw [h1, h2, ← hz]
  linarith

/-- The reflected limit step in the proof of Proposition (sh:prop:branches): the complement of the
closure of a `C¹` domain is a `C¹` domain with the same boundary. -/
theorem cuspReflectedC1Complement {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (O : Set E) (hm : Module.finrank ℝ E = m + 1) (hO : GKEK.IsC1Domain O hm) :
    GKEK.IsC1Domain (closure O)ᶜ hm ∧ frontier (closure O)ᶜ = frontier O := by
  obtain ⟨hOopen, hchart⟩ := hO
  have hfr : frontier (closure O)ᶜ = frontier O := by
    apply Set.Subset.antisymm
    · rw [frontier_compl]; exact frontier_closure_subset
    · intro z hz
      rw [frontier_compl]
      refine ⟨by simpa using frontier_subset_closure hz, ?_⟩
      intro hint
      obtain ⟨Ψ, h, -, V, hV, hloc⟩ := hchart z hz
      obtain ⟨y, hyN, hyV, hab⟩ := cuspReflectedC1_exists_above Ψ h V z hV
        ((hloc z (mem_of_mem_nhds hV)).2.1 hz) _ (mem_interior_iff_mem_nhds.mp hint)
      have hycl : y ∈ closure O := hyN
      have := (cuspReflectedC1_closure_iff hOopen Ψ h V hloc y hyV).1 hycl
      linarith
  refine ⟨⟨isClosed_closure.isOpen_compl, ?_⟩, hfr⟩
  intro z hz
  rw [hfr] at hz
  obtain ⟨Ψ, h, hcont, V, hV, hloc⟩ := hchart z hz
  refine ⟨Ψ.trans (cuspReflectedChartFirst (m := m)).toAffineIsometryEquiv, fun y => -h y,
    hcont.neg, V, hV, ?_⟩
  intro y hy
  have hcl := cuspReflectedC1_closure_iff hOopen Ψ h V hloc y hy
  have hΨ : WithLp.ofLp ((Ψ.trans (cuspReflectedChartFirst (m := m)).toAffineIsometryEquiv) y) =
      (-(WithLp.ofLp (Ψ y)).1, (WithLp.ofLp (Ψ y)).2) := rfl
  rw [hΨ]
  refine ⟨?_, ?_⟩
  · simp only [Set.mem_compl_iff, hcl, not_le, neg_lt_neg_iff]
  · rw [hfr, (hloc y hy).2]
    constructor <;> intro hh <;> linarith

/- The next two declarations are copied from the private `cuspExitChartPosition` and
`cuspExitPositiveSlabOutside` of equation (sh:eq:exit) (`ShEqExit.lean`, same repository). -/
noncomputable def cuspReflPosition {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1}
    {U : Pos d → ℝ} {qa qb : Pos d}
    (geo : CuspGeometrySeparation hd U qa qb)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin (d - 1))) : Pos d :=
  geo.chart.symm (WithLp.toLp 2 (s, y))

/-- The reflected limit step in the proof of Proposition (sh:prop:branches), copied from the private
`cuspExitPositiveSlabOutside` of equation (sh:eq:exit): the positive chart slab is outside the
separator. This follows from the exact boundary patch, the negative slab inclusion, and the
one-sided C1-domain condition. -/
theorem cuspReflectedPositiveSlabOutside {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1}
    {U : Pos d → ℝ} {qa qb : Pos d}
    (geo : CuspGeometrySeparation hd U qa qb) :
    ∀ s ∈ Ioo 0 geo.radius, ∀ y ∈ geo.transverseDomain,
      cuspReflPosition geo s y ∉ closure geo.separatingDomain := by
  let domain : Set (ℝ × EuclideanSpace ℝ (Fin (d - 1))) :=
    Ioo 0 geo.radius ×ˢ geo.transverseDomain
  let position : ℝ × EuclideanSpace ℝ (Fin (d - 1)) → Pos d :=
    fun z => cuspReflPosition geo z.1 z.2
  let slab : Set (Pos d) := position '' domain
  have hdomainConvex : Convex ℝ domain :=
    Convex.prod (convex_Ioo (0 : ℝ) geo.radius) geo.transverseDomain_convex
  have hdomainNonempty : domain.Nonempty := by
    refine ⟨(geo.radius / 2, 0), ?_⟩
    simp only [domain, Set.mem_prod, Set.mem_Ioo]
    exact ⟨⟨by linarith [geo.radius_pos], by linarith [geo.radius_pos]⟩,
      geo.zero_mem_transverseDomain⟩
  have hpositionContinuous : Continuous position := by
    dsimp [position, cuspReflPosition]
    exact geo.chart.symm.continuous.comp (WithLp.prod_continuous_toLp 2 ℝ _)
  have hslabPath : IsPathConnected slab :=
    (hdomainConvex.isPathConnected hdomainNonempty).image hpositionContinuous
  have hOopen := geo.separating_c1.1
  have hslabPartition : slab ⊆ geo.separatingDomain ∪ (closure geo.separatingDomain)ᶜ := by
    intro q hq
    rcases hq with ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩
    have hsPatch : s ∈ Ioo (-geo.radius) geo.radius := by
      rcases hs with ⟨hspos, hsr⟩
      constructor <;> linarith [geo.radius_pos]
    have hpatch : cuspReflPosition geo s y ∈
        geo.chart.symm '' (WithLp.toLp 2 ''
          (Ioo (-geo.radius) geo.radius ×ˢ geo.transverseDomain)) := by
      refine ⟨WithLp.toLp 2 (s, y), ?_, rfl⟩
      exact ⟨(s, y), ⟨hsPatch, hy⟩, rfl⟩
    have hnotfront : cuspReflPosition geo s y ∉ frontier geo.separatingDomain := by
      intro hfront
      have haxis : cuspReflPosition geo s y ∈
          geo.chart.symm '' (WithLp.toLp 2 '' ({0} ×ˢ geo.transverseDomain)) := by
        have hleft : cuspReflPosition geo s y ∈ frontier geo.separatingDomain ∩
            geo.chart.symm '' (WithLp.toLp 2 ''
              (Ioo (-geo.radius) geo.radius ×ˢ geo.transverseDomain)) :=
          ⟨hfront, hpatch⟩
        rw [geo.separator_patch] at hleft
        exact hleft
      rcases haxis with ⟨z, ⟨w, hw, rfl⟩, hq⟩
      rcases w with ⟨s', y'⟩
      have hs' : s' = 0 := by
        simpa only [Set.mem_prod, Set.mem_singleton_iff] using hw |>.1
      have hpair : (s', y') = (s, y) := by
        have hcoords : cuspReflPosition geo s' y' = cuspReflPosition geo s y := by
          simpa [cuspReflPosition] using hq
        have hc := congrArg (fun z => WithLp.ofLp (geo.chart z)) hcoords
        simpa [cuspReflPosition] using hc
      have hs0 : s = 0 := by
        have hfirst := congrArg Prod.fst hpair
        calc
          s = s' := hfirst.symm
          _ = 0 := hs'
      exact (ne_of_gt hs.1) hs0
    by_cases hqO : cuspReflPosition geo s y ∈ geo.separatingDomain
    · exact Or.inl hqO
    · right
      intro hclosure
      have hfront : cuspReflPosition geo s y ∈ frontier geo.separatingDomain := by
        rw [hOopen.frontier_eq]
        exact ⟨hclosure, hqO⟩
      exact hnotfront hfront
  have hside : slab ⊆ geo.separatingDomain ∨ slab ⊆ (closure geo.separatingDomain)ᶜ :=
    hslabPath.isConnected.2.subset_or_subset hOopen isClosed_closure.isOpen_compl
      (by
        refine Set.disjoint_left.2 ?_
        intro q hqO hqout
        exact hqout (subset_closure hqO)) hslabPartition
  let q₀ := cuspReflPosition geo 0 0
  have haxis₀ : q₀ ∈ geo.chart.symm ''
      (WithLp.toLp 2 '' ({0} ×ˢ geo.transverseDomain)) := by
    refine ⟨WithLp.toLp 2 (0, 0), ?_, rfl⟩
    exact ⟨(0, 0), ⟨rfl, geo.zero_mem_transverseDomain⟩, rfl⟩
  have hleft₀ : q₀ ∈ frontier geo.separatingDomain ∩ geo.chart.symm ''
      (WithLp.toLp 2 '' (Ioo (-geo.radius) geo.radius ×ˢ geo.transverseDomain)) := by
    rw [geo.separator_patch]
    exact haxis₀
  have hq₀front : q₀ ∈ frontier geo.separatingDomain := hleft₀.1
  obtain ⟨Ψ, h, hcont, V, hV, hlocal⟩ := geo.separating_c1.2 q₀ hq₀front
  have hq₀V : q₀ ∈ V := mem_of_mem_nhds hV
  let localCoord : ℝ × EuclideanSpace ℝ (Fin (d - 1)) := WithLp.ofLp (Ψ q₀)
  have hcenterGraph := (hlocal q₀ hq₀V).2
  have hcenterEq : localCoord.1 = h localCoord.2 := by
    simpa [localCoord] using hcenterGraph.mp hq₀front
  have hpatchOpen : IsOpen
      ((fun q : Pos d => WithLp.ofLp (geo.chart q)) ⁻¹'
        (Ioo (-geo.radius) geo.radius ×ˢ geo.transverseDomain)) := by
    have hc : Continuous (fun q : Pos d => WithLp.ofLp (geo.chart q)) := by
      exact (WithLp.prod_continuous_ofLp 2 ℝ _).comp geo.chart.continuous
    exact (isOpen_Ioo.prod geo.transverseDomain_open).preimage hc
  let patch : Set (Pos d) :=
    (fun q : Pos d => WithLp.ofLp (geo.chart q)) ⁻¹'
      (Ioo (-geo.radius) geo.radius ×ˢ geo.transverseDomain)
  have hq₀patch : q₀ ∈ patch := by
    change WithLp.ofLp (geo.chart q₀) ∈ Ioo (-geo.radius) geo.radius ×ˢ geo.transverseDomain
    simp [q₀, cuspReflPosition, geo.zero_mem_transverseDomain, geo.radius_pos]
  have hpatchNhds : patch ∈ 𝓝 q₀ := hpatchOpen.mem_nhds hq₀patch
  have hpatchV : patch ∩ V ∈ 𝓝 q₀ := Filter.inter_mem hpatchNhds hV
  let curve : ℝ → Pos d := fun δ => Ψ.symm (WithLp.toLp 2 (localCoord.1 + δ, localCoord.2))
  have hcurveContinuous : Continuous curve := by
    change Continuous (fun δ : ℝ => Ψ.symm (WithLp.toLp 2 (localCoord.1 + δ, localCoord.2)))
    exact Ψ.symm.continuous.comp ((WithLp.prod_continuous_toLp 2 ℝ _).comp
      ((continuous_const.add continuous_id).prodMk continuous_const))
  have hcurveZero : curve 0 = q₀ := by
    apply Ψ.injective
    change Ψ (Ψ.symm (WithLp.toLp 2 (localCoord.1 + 0, localCoord.2))) = Ψ q₀
    rw [Ψ.apply_symm_apply]
    simp only [add_zero]
    change WithLp.toLp 2 (WithLp.ofLp (Ψ q₀)) = Ψ q₀
    exact WithLp.toLp_ofLp 2 (Ψ q₀)
  have hcurveEventual : ∀ᶠ δ : ℝ in 𝓝 0, curve δ ∈ patch ∩ V :=
    hcurveContinuous.continuousAt.eventually (by simpa [hcurveZero] using hpatchV)
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff.mp hcurveEventual
  let δ : ℝ := ε / 2
  have hδpos : 0 < δ := by dsimp [δ]; linarith
  have hδmem : curve δ ∈ patch ∩ V := hnear (by
    dsimp [δ]
    rw [dist_eq_norm, Real.norm_eq_abs, abs_of_pos (by linarith [hε])]
    linarith)
  rcases hδmem with ⟨hδpatch, hδV⟩
  let q := curve δ
  have hcurveCoord : WithLp.ofLp (Ψ q) = (localCoord.1 + δ, localCoord.2) := by
    simp [q, curve, localCoord, Ψ.apply_symm_apply]
  have hqnotO : q ∉ geo.separatingDomain := by
    intro hqO
    have hlt := (hlocal q hδV).1.mp hqO
    rw [hcurveCoord] at hlt
    linarith [hcenterEq]
  have hqnotfront : q ∉ frontier geo.separatingDomain := by
    intro hqfront
    have heq := (hlocal q hδV).2.mp hqfront
    rw [hcurveCoord] at heq
    linarith [hcenterEq, hδpos]
  have hqnotclosure : q ∉ closure geo.separatingDomain := by
    intro hclosure
    apply hqnotfront
    rw [hOopen.frontier_eq]
    exact ⟨hclosure, hqnotO⟩
  change WithLp.ofLp (geo.chart q) ∈
    Ioo (-geo.radius) geo.radius ×ˢ geo.transverseDomain at hδpatch
  simp only [Set.mem_prod, Set.mem_Ioo] at hδpatch
  rcases hδpatch with ⟨hr, hy⟩
  let r : ℝ := (WithLp.ofLp (geo.chart q)).1
  let y : EuclideanSpace ℝ (Fin (d - 1)) := (WithLp.ofLp (geo.chart q)).2
  have hqcoord : q = cuspReflPosition geo r y := by
    apply geo.chart.injective
    change geo.chart q = geo.chart (geo.chart.symm (WithLp.toLp 2 (r, y)))
    rw [geo.chart.apply_symm_apply]
  have hrne : r ≠ 0 := by
    intro hr0
    have hqzero : q = cuspReflPosition geo 0 y := by simpa [hr0] using hqcoord
    have haxis : q ∈ geo.chart.symm '' (WithLp.toLp 2 '' ({0} ×ˢ geo.transverseDomain)) := by
      refine ⟨WithLp.toLp 2 (0, y), ?_, hqzero.symm⟩
      exact ⟨(0, y), ⟨rfl, hy⟩, rfl⟩
    have hleft : q ∈ frontier geo.separatingDomain ∩ geo.chart.symm ''
        (WithLp.toLp 2 '' (Ioo (-geo.radius) geo.radius ×ˢ geo.transverseDomain)) := by
      rw [geo.separator_patch]
      exact haxis
    exact hqnotfront hleft.1
  have hnotO_slab : ∃ q ∈ slab, q ∉ geo.separatingDomain := by
    rcases lt_or_gt_of_ne hrne with hrneg | hrpos
    · have hnegImage : q ∈ geo.chart.symm '' (WithLp.toLp 2 ''
          (Ioo (-geo.radius) 0 ×ˢ geo.transverseDomain)) := by
        refine ⟨WithLp.toLp 2 (r, y), ?_, hqcoord.symm⟩
        exact ⟨(r, y), ⟨⟨hr.1, hrneg⟩, hy⟩, rfl⟩
      exact False.elim (hqnotO (geo.negative_slab_inside hnegImage))
    · have hqslab : q ∈ slab := by
        refine ⟨(r, y), ⟨⟨hrpos, hr.2⟩, hy⟩, hqcoord.symm⟩
      exact ⟨q, hqslab, hqnotO⟩
  rcases hside with hinside | houtside
  · obtain ⟨q', hq'slab, hq'notO⟩ := hnotO_slab
    exact False.elim (hq'notO (hinside hq'slab))
  · intro s hs y hy
    apply houtside
    exact ⟨(s, y), ⟨hs, hy⟩, rfl⟩

/-- The reflected limit step in the proof of Proposition (sh:prop:branches): Reflection of a
longitudinal slab. -/
theorem cuspReflectedNegImage_Ioo {m : ℕ} (a b : ℝ) (T : Set (EuclideanSpace ℝ (Fin m))) :
    (fun w : ℝ × EuclideanSpace ℝ (Fin m) => (-w.1, w.2)) '' (Ioo a b ×ˢ T) =
      Ioo (-b) (-a) ×ˢ T := by
  ext ⟨s, y⟩
  constructor
  · rintro ⟨⟨s', y'⟩, ⟨⟨h1, h2⟩, h3⟩, h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨by linarith, by linarith⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨(-s, y), ⟨⟨by linarith, by linarith⟩, h3⟩, by simp⟩

/-- The reflected limit step in the proof of Proposition (sh:prop:branches): reflection of the
saddle plane. -/
theorem cuspReflectedNegImage_zero {m : ℕ} (T : Set (EuclideanSpace ℝ (Fin m))) :
    (fun w : ℝ × EuclideanSpace ℝ (Fin m) => (-w.1, w.2)) '' ({0} ×ˢ T) = {0} ×ˢ T := by
  ext ⟨s, y⟩
  constructor
  · rintro ⟨⟨s', y'⟩, ⟨h1, h3⟩, h⟩
    simp only [Set.mem_singleton_iff] at h1
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp [h1], h3⟩
  · rintro ⟨h1, h3⟩
    simp only [Set.mem_singleton_iff] at h1
    exact ⟨(-s, y), ⟨by simp [h1], h3⟩, by simp⟩

/-- The reflected limit step in the proof of Proposition (sh:prop:branches): Images under the
reflected chart are images of reflected coordinate sets. -/
theorem cuspReflectedChart_image {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (S : Set (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :
    (cuspReflectedChart Ψ).symm '' (WithLp.toLp 2 '' S) =
      Ψ.symm '' (WithLp.toLp 2 '' ((fun w : ℝ × EuclideanSpace ℝ (Fin (d - 1)) =>
        (-w.1, w.2)) '' S)) := by
  ext q
  constructor
  · rintro ⟨c, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨WithLp.toLp 2 (-w.1, w.2), ⟨(-w.1, w.2), ⟨w, hw, rfl⟩, rfl⟩, ?_⟩
    rw [cuspReflectedChart_symm]
  · rintro ⟨c, ⟨w, ⟨w', hw', rfl⟩, rfl⟩, rfl⟩
    refine ⟨WithLp.toLp 2 w', ⟨w', hw', rfl⟩, ?_⟩
    rw [cuspReflectedChart_symm]

/-- The reflected cusp geometry (the reflected limit step in the proof of Proposition
(sh:prop:branches)): the same potential in the chart with reflected longitudinal coordinate, with
the roles of the two minima exchanged, and `unstable(-·)` as profile. Its separating domain is the
exterior of the closure of the original one. -/
noncomputable def cuspReflectedGeometry {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1} {U : Pos d → ℝ} {qa qb : Pos d}
    (geo : CuspGeometrySeparation hd U qa qb) : CuspGeometrySeparation hd U qb qa where
  chart := cuspReflectedChart geo.chart
  height := geo.height
  radius := geo.radius
  radius_pos := geo.radius_pos
  transverseDomain := geo.transverseDomain
  transverseDomain_open := geo.transverseDomain_open
  transverseDomain_convex := geo.transverseDomain_convex
  zero_mem_transverseDomain := geo.zero_mem_transverseDomain
  unstable := fun s => geo.unstable (-s)
  transverse := geo.transverse
  modulus := geo.modulus
  unstable_convex := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    have h := geo.unstable_convex.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) ha hb hab
    have e : a • (-x) + b • (-y) = -(a • x + b • y) := by
      simp only [smul_eq_mul]; ring
    rw [e] at h
    exact h
  transverse_convex := geo.transverse_convex
  unstable_nonneg := fun s => geo.unstable_nonneg (-s)
  transverse_nonneg := geo.transverse_nonneg
  unstable_zero := by simpa using geo.unstable_zero
  transverse_zero := geo.transverse_zero
  modulus_monotone := geo.modulus_monotone
  modulus_nonneg := geo.modulus_nonneg
  modulus_zero := geo.modulus_zero
  modulus_small := geo.modulus_small
  split := by
    intro s hs y hy
    rw [cuspReflectedChart_symm]
    exact geo.split (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ y hy
  compactRadius := geo.compactRadius
  compactRadius_pos := geo.compactRadius_pos
  compactSublevel := geo.compactSublevel
  compactSublevel_subset := geo.compactSublevel_subset
  saddleRadius := geo.saddleRadius
  saddleRadius_pos := geo.saddleRadius_pos
  saddleRadius_le := geo.saddleRadius_le
  modulus_eighth := geo.modulus_eighth
  separationGap := geo.separationGap
  separationGap_pos := geo.separationGap_pos
  areaScale := geo.areaScale
  areaScale_pos := geo.areaScale_pos
  separatingDomain := (closure geo.separatingDomain)ᶜ
  qa_inside := geo.qb_outside
  qb_outside := by
    rw [closure_compl]
    intro h
    exact h (interior_maximal subset_closure geo.separating_c1.1 geo.qa_inside)
  separating_c1 := (cuspReflectedC1Complement _ _ geo.separating_c1).1
  separating_area := by
    rw [(cuspReflectedC1Complement _ _ geo.separating_c1).2]
    exact geo.separating_area
  separator_patch := by
    rw [(cuspReflectedC1Complement _ _ geo.separating_c1).2, cuspReflectedChart_image,
      cuspReflectedChart_image, cuspReflectedNegImage_Ioo, cuspReflectedNegImage_zero, neg_neg]
    exact geo.separator_patch
  negative_slab_inside := by
    rw [cuspReflectedChart_image, cuspReflectedNegImage_Ioo, neg_neg, neg_zero]
    rintro q ⟨c, ⟨w, ⟨hw1, hw2⟩, rfl⟩, rfl⟩
    exact cuspReflectedPositiveSlabOutside geo w.1 hw1 w.2 hw2
  away_from_saddle := by
    intro q hq
    rw [(cuspReflectedC1Complement _ _ geo.separating_c1).2] at hq
    rw [cuspReflectedChart_image, cuspReflectedNegImage_zero] at hq
    exact geo.away_from_saddle q hq

/-- The reflected limit step in the proof of Proposition (sh:prop:branches): the mixed remainder of
the reflected chart is the reflection of the original one. -/
theorem cuspReflectedMixedRemainder {d : ℕ} (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (U : Pos d → ℝ) (H : ℝ) (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin (d - 1))) :
    cuspMixedRemainder (cuspReflectedChart Ψ) U H (fun t => g (-t)) G s y =
      cuspMixedRemainder Ψ U H g G (-s) y := by
  simp only [cuspMixedRemainder, cuspRemainder, cuspReflectedChart_symm, neg_zero]

/-- The reflected limit step in the proof of Proposition (sh:prop:branches): a one-sided
general-force package, reflected: the side `σ` of `g` becomes the side `-σ` of `g(-·)`. The controls
(`a₁`, `b`, `C_R`, `F`, `J`, `k`) are unchanged. -/
noncomputable def cuspForceSideReflect {d : ℕ} {a₀ σ τ : ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin (d - 1)))} {g g' : ℝ → ℝ}
    {G : EuclideanSpace ℝ (Fin (d - 1)) → ℝ}
    {R R' : ℝ → EuclideanSpace ℝ (Fin (d - 1)) → ℝ}
    (side : CuspGeneralForceSide a₀ σ Y g G R) (hτ : τ = -σ) (hg : g' = fun s => g (-s))
    (hR : R' = fun s y => R (-s) y) :
    CuspGeneralForceSide a₀ τ Y g' G R' where
  controls := { side.controls with }
  force_bound := by
    subst hτ hg hR
    have e : ∀ t : ℝ, -(-σ * t) = σ * t := by intro t; ring
    filter_upwards [side.force_bound] with z hz
    simpa only [e] using hz
  exit_small := by
    subst hτ hg
    have e : ∀ t : ℝ, -(-σ * t) = σ * t := by intro t; ring
    have hf : (fun t : ℝ => (fun s => g (-s)) (-σ * t)) = fun t => g (σ * t) := by
      funext t; simp only [e]
    intro η hη
    simpa only [hf] using side.exit_small η hη
  longitudinal_integrand := by
    subst hτ hg
    have e : ∀ t : ℝ, -(-σ * t) = σ * t := by intro t; ring
    have hf : (fun t : ℝ => (fun s => g (-s)) (-σ * t)) = fun t => g (σ * t) := by
      funext t; simp only [e]
    simpa only [hf, e] using side.longitudinal_integrand
  transverse_integrand := by
    subst hτ hg
    have e : ∀ t : ℝ, -(-σ * t) = σ * t := by intro t; ring
    have hf : (fun t : ℝ => (fun s => g (-s)) (-σ * t)) = fun t => g (σ * t) := by
      funext t; simp only [e]
    simpa only [hf, e] using side.transverse_integrand

/-- The reflected limit step in the proof of Proposition (sh:prop:branches): the general force data
of the reflected geometry: the two one-sided packages exchange. -/
noncomputable def cuspReflectedForce {d : ℕ} {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1}
    {U : Pos d → ℝ} {qa qb : Pos d} (geo : CuspGeometrySeparation hd U qa qb)
    (force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable geo.transverse
      (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y)) :
    CuspGeneralForceData (cuspReflectedGeometry geo).radius
      (cuspReflectedGeometry geo).transverseDomain (cuspReflectedGeometry geo).unstable
      (cuspReflectedGeometry geo).transverse
      (fun s y => cuspMixedRemainder (cuspReflectedGeometry geo).chart U
        (cuspReflectedGeometry geo).height (cuspReflectedGeometry geo).unstable
        (cuspReflectedGeometry geo).transverse s y) where
  negative := cuspForceSideReflect force.positive (by norm_num) rfl (by
    funext s y
    exact cuspReflectedMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y)
  positive := cuspForceSideReflect force.negative (by norm_num) rfl (by
    funext s y
    exact cuspReflectedMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y)

/-- The reflected limit step in the proof of Proposition (sh:prop:branches): two-sided sharpness
gives the one-sided sharpness of the reflected profile `unstable(-·)`. -/
theorem cuspReflectedSharp {d : ℕ} {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1}
    {U : Pos d → ℝ} {qa qb : Pos d} (geo : CuspGeometrySeparation hd U qa qb)
    (hsharp : CuspSharpProfile geo.unstable) :
    Tendsto (fun t : ℝ => (cuspReflectedGeometry geo).unstable t / t ^ 2)
      (nhdsWithin 0 (Ioi 0)) atTop := by
  have hneg : Tendsto (fun t : ℝ => -t) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℝ => -t) (nhds 0) (nhds (-0)) := continuous_neg.tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact neg_ne_zero.2 (ne_of_gt ht)
  refine (hsharp.comp hneg).congr' ?_
  filter_upwards with t
  simp [cuspReflectedGeometry]

/-- The reflected limit step in the proof of Proposition (sh:prop:branches): the standing setting is
symmetric in the two minima. -/
theorem cuspReflectedStanding {d : ℕ} {U : Pos d → ℝ} {qa qb : Pos d}
    (h : GKEK.Standing U qa qb) : GKEK.Standing U qb qa :=
  ⟨h.lip, h.nonneg, h.coercive, h.ne.symm, by rw [h.minima, Set.pair_comm]⟩

/-- The reflected limit step in the proof of Proposition (sh:prop:branches): the communication
height is symmetric in its two endpoints (reverse the path). -/
theorem cuspReflectedCommHeight_comm {d : ℕ} (U : Pos d → ℝ) (xa xb : Phase d) :
    GKEK.Raw.commHeight U xa xb = GKEK.Raw.commHeight U xb xa := by
  let rev : C(unitInterval, unitInterval) := ⟨unitInterval.symm, unitInterval.continuous_symm⟩
  let sy : unitInterval ≃ unitInterval :=
    ⟨unitInterval.symm, unitInterval.symm, unitInterval.symm_symm, unitInterval.symm_symm⟩
  let e : {σ : C(unitInterval, Phase d) // σ 0 = xa ∧ σ 1 = xb} ≃
      {σ : C(unitInterval, Phase d) // σ 0 = xb ∧ σ 1 = xa} :=
    { toFun := fun σ => ⟨σ.1.comp rev, by simpa [rev] using σ.2.2, by simpa [rev] using σ.2.1⟩
      invFun := fun σ => ⟨σ.1.comp rev, by simpa [rev] using σ.2.2, by simpa [rev] using σ.2.1⟩
      left_inv := fun σ => by
        apply Subtype.ext
        ext t
        simp [rev]
      right_inv := fun σ => by
        apply Subtype.ext
        ext t
        simp [rev] }
  unfold GKEK.Raw.commHeight
  refine Equiv.iInf_congr e (fun σ => ?_)
  exact Equiv.iSup_comp (g := fun t => GKEK.ham U (σ.1 t)) sy

/-- The reflected limit step in the proof of Proposition (sh:prop:branches): the level condition is
symmetric in the two minima. -/
theorem cuspReflectedIsLevel {d : ℕ} {U : Pos d → ℝ} {qa qb : Pos d} {lam : ℝ}
    (h : GKEK.IsLevel U qa qb lam) : GKEK.IsLevel U qb qa lam := by
  refine ⟨by rw [max_comm]; exact h.1, ?_⟩
  rw [cuspReflectedCommHeight_comm]
  exact h.2


/-- The reflected limit step in the proof of Proposition (sh:prop:branches), copied from the private
`cuspExitPositiveTiltedBall` of the exit flatness step in the proof of Proposition
(sh:prop:branches): a positive tilted ellipsoid contains a metric ball around its centre. -/
theorem cuspTiltedBall {d : ℕ} (q : Pos d) (θ r : ℝ) (hr : 0 < r) :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball (Phase.mk q 0) ρ ⊆ GKEK.tiltedEllipsoid q θ r := by
  let F : Phase d → ℝ := fun x => ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2
  have hqcont : Continuous (fun x : Phase d => x.q) := by
    change Continuous (fun x : Phase d =>
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d) x).1)
    exact continuous_fst.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).continuous
  have hpcont : Continuous (fun x : Phase d => x.p) := by
    change Continuous (fun x : Phase d =>
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d) x).2)
    exact continuous_snd.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).continuous
  have hdiffcont : Continuous (fun x : Phase d => x.q - q) := hqcont.sub continuous_const
  have hskewcont : Continuous (fun x : Phase d => x.p + θ • (x.q - q)) :=
    hpcont.add ((continuous_const : Continuous (fun _ : Phase d => θ)).smul hdiffcont)
  have hFcont : Continuous F := by
    dsimp [F]
    exact (continuous_norm.comp hdiffcont).pow 2 |>.add
      ((continuous_norm.comp hskewcont).pow 2)
  have hcenter : F (Phase.mk q 0) < r ^ 2 := by
    simpa [F, Phase.q, Phase.p, Phase.mk] using sq_pos_of_pos hr
  have hO : IsOpen {x : Phase d | F x < r ^ 2} := isOpen_lt hFcont continuous_const
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hO (Phase.mk q 0) hcenter
  refine ⟨ρ, hρ, ?_⟩
  intro x hx
  have hx' : x ∈ {y : Phase d | F y < r ^ 2} := hball hx
  change F x < r ^ 2 at hx'
  change x ∈ GKEK.tiltedEllipsoid q θ r
  exact le_of_lt (by simpa [F, GKEK.tiltedEllipsoid] using hx')

/-- The reflected limit step in the proof of Proposition (sh:prop:branches): the `V_a` estimate of
Theorem (thm:flatness) from the nested neighbourhoods that the exit flatness step in the proof of
Proposition (sh:prop:branches) produces for the swapped terminals. With the roles of the two wells
exchanged, the neighbourhoods `VA ⊇ left exit` and `VB` are exactly the data of Theorem
(thm:flatness) for the original terminals; the lifting is taken from Lemma (lem:separator) in the
original order. It bounds `sup_{VA} |1 - h_ε| + sup_{VB} |h_ε|` by `C_c e^{-c/ε}`. -/
theorem cuspLeftFlatnessFromSwapped {d : ℕ} (hd1 : 1 ≤ d) (U : Pos d → ℝ) (qa qb : Pos d)
    (hstand : GKEK.Standing U qa qb) (γ lam levelδ lam₀ : ℝ) (hγ : 0 < γ) (hlam : lam ≤ levelδ)
    (hlevel : GKEK.IsLevel U qa qb levelδ)
    (A B : Set (Phase d)) (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (hAB : Disjoint A B)
    (VA VtA VB VtB : Set (Phase d))
    (hVA : IsOpen VA ∧ Bornology.IsBounded VA ∧ closure VA ⊆ VtA)
    (hVB : IsOpen VB ∧ Bornology.IsBounded VB ∧ closure VB ⊆ VtB)
    (hVtA : IsOpen VtA ∧ Bornology.IsBounded VtA) (hVtB : IsOpen VtB ∧ Bornology.IsBounded VtB)
    (hAVtA : A ⊆ VtA) (hBVtB : B ⊆ VtB)
    (hclA : closure VtA ⊆ connectedComponentIn {x : Phase d | ham U x < levelδ} (Phase.mk qa 0))
    (hclB : closure VtB ⊆ connectedComponentIn {x : Phase d | ham U x < levelδ} (Phase.mk qb 0))
    (hlam₀ : lam₀ = max (sSup (ham U '' VtB)) (sSup (ham U '' VtA)) ∧ lam₀ < levelδ)
    (c : ℝ) (hc : 0 < c) (hcsmall : c < (levelδ - lam₀) / 2) :
    ∃ Cc : ℝ, 0 ≤ Cc ∧ ∃ εc : ℝ, 0 < εc ∧ ∀ ε : ℝ, 0 < ε → ε < εc →
      sSup (insert (0 : ℝ) ((fun x =>
        |1 - GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x|) '' VA)) +
      sSup (insert (0 : ℝ) ((fun x =>
        |GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x|) '' VB)) ≤
        Cc * Real.exp (-c / ε) := by
  classical
  have hdpos : 0 < d := hd1
  obtain ⟨hhamCont, hhamCompact, hhamMinima, hhamStrict⟩ :=
    GKEK.Internal.Standing.hamiltonianSublevels hdpos U qa qb hstand
  have hHamA : ham U (Phase.mk qa 0) = U qa := by simp [ham, Phase.q, Phase.p, Phase.mk]
  have hHamB : ham U (Phase.mk qb 0) = U qb := by simp [ham, Phase.q, Phase.p, Phase.mk]
  have hxab : Phase.mk qa 0 ≠ Phase.mk qb 0 := by
    intro h
    apply hstand.ne
    have hq := congrArg Phase.q h
    simpa [Phase.q, Phase.mk] using hq
  have hstrict : ∀ x ∈ ({Phase.mk qa 0, Phase.mk qb 0} : Set (Phase d)),
      ∃ r : ℝ, 0 < r ∧ ∀ y, dist y x < r → y ≠ x → ham U x < ham U y := by
    intro x hx
    obtain ⟨s, hs, hsmin⟩ := hhamStrict x hx
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs
    refine ⟨r, hr, ?_⟩
    intro y hdist hne
    apply hsmin y (hball ?_) hne
    simpa [Metric.mem_ball] using hdist
  have hqaStrict := hstrict (Phase.mk qa 0) (by simp)
  have hqbStrict := hstrict (Phase.mk qb 0) (by simp)
  have hminima : ∀ x, IsLocalMin (ham U) x → x = Phase.mk qa 0 ∨ x = Phase.mk qb 0 := by
    intro x hx
    have hx' : x ∈ {x : Phase d | IsLocalMin (ham U) x} := hx
    rw [hhamMinima] at hx'
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hx'
  let H : C(Phase d, ℝ) := ⟨ham U, hhamCont⟩
  have hHcompact : ∀ c : ℝ, IsCompact {x : Phase d | H x ≤ c} := by
    intro c
    simpa [H] using hhamCompact c
  obtain ⟨_, hseparator⟩ := GKEK.Internal.Wells.separator hdpos H hHcompact
    (Phase.mk qa 0) (Phase.mk qb 0) hxab hqaStrict hqbStrict hminima
  have hlevels0 : max (H (Phase.mk qa 0)) (H (Phase.mk qb 0)) < levelδ := by
    change max (ham U (Phase.mk qa 0)) (ham U (Phase.mk qb 0)) < levelδ
    rw [hHamA, hHamB]
    exact hlevel.1
  have hlevelSep : levelδ < GKEK.Internal.Wells.phaseCommunicationHeight H
      (Phase.mk qa 0) (Phase.mk qb 0) := by
    rw [GKEK.Internal.Wells.phaseCommunicationHeight_ham U hhamCont]
    exact hlevel.2
  have hsepdata := hseparator levelδ hlevels0 hlevelSep
  dsimp only at hsepdata
  rcases hsepdata with ⟨hKaCompact, hKbCompact, hKaConnected, hKbConnected, hqaKa,
    hqbKb, hKaKbDisjoint, hKaKbUnion, csep, hcsep1, hcsep2, ρsep, hρsep,
    hseparation, lift, hliftSmooth, hliftCompact, hliftRange, hliftKa, hliftKb,
    Klift, hKliftCompact, hKliftHigh, hKliftDeriv, _⟩
  rcases hA.1 with ⟨θA, rA, hθA, hrA, hAshape⟩
  rcases hB.1 with ⟨θB, rB, hθB, hrB, hBshape⟩
  have hAclosure : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure A := by
    rw [hAshape]
    exact GKEK.Internal.Capacity.tiltedEllipsoidDomainClosure hd1 qa θA rA hθA hrA
  have hBclosure : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure B := by
    rw [hBshape]
    exact GKEK.Internal.Capacity.tiltedEllipsoidDomainClosure hd1 qb θB rB hθB hrB
  obtain ⟨ra, hra, hAball⟩ := cuspTiltedBall qa θA rA hrA
  obtain ⟨rb, hrb, hBball⟩ := cuspTiltedBall qb θB rB hrB
  have hA_ball : Metric.ball (Phase.mk qa 0) ra ⊆ A := fun x hx => by
    rw [hAshape]; exact hAball hx
  have hB_ball : Metric.ball (Phase.mk qb 0) rb ⊆ B := fun x hx => by
    rw [hBshape]; exact hBball hx
  let hA' : {D : Set (Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D} :=
    ⟨A, hAclosure⟩
  let hB' : {D : Set (Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D} :=
    ⟨B, hBclosure⟩
  have hAB' : Disjoint hA'.1 hB'.1 := by simpa [hA', hB'] using hAB
  have hsub : {x : Phase d | ham U x ≤ lam} ⊆ {x : Phase d | ham U x ≤ levelδ} :=
    fun y hy => le_trans hy hlam
  have hAwell : hA'.1 ⊆ GKEK.well U levelδ (Phase.mk qa 0) := fun x hx =>
    connectedComponentIn_mono _ hsub (hA.2 hx)
  have hBwell : hB'.1 ⊆ GKEK.well U levelδ (Phase.mk qb 0) := fun x hx =>
    connectedComponentIn_mono _ hsub (hB.2 hx)
  have hlt : {x : Phase d | ham U x < levelδ} ⊆ {x : Phase d | ham U x ≤ levelδ} :=
    fun y (hy : ham U y < levelδ) => le_of_lt hy
  have hliftVtA : ∀ x ∈ VtA, lift x = 1 := fun x hx =>
    hliftKa x (connectedComponentIn_mono _ hlt (hclA (subset_closure hx)))
  have hliftVtB : ∀ x ∈ VtB, lift x = 0 := fun x hx =>
    hliftKb x (connectedComponentIn_mono _ hlt (hclB (subset_closure hx)))
  rcases hstand.coercive with ⟨cconf, hcconf, Cconf, hconf⟩
  have hUconf : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q :=
    ⟨cconf, max 0 Cconf, hcconf, le_max_left _ _, fun q =>
      le_trans (sub_le_sub_left (le_max_right _ _) _) (hconf q)⟩
  obtain ⟨Cc, hCc, εc, hεcpos, -, hFlat⟩ :=
    GKEK.Internal.Wells.flatness_theorem U hstand.lip hstand.nonneg hUconf qa qb hstand γ
      levelδ lam₀ hγ ⟨hlevel.1, hlevel.2⟩ hA' hB' hAB' ra rb hra hrb hA_ball hB_ball
      hAwell hBwell lift hliftSmooth hliftCompact hliftRange hliftKa hliftKb Klift
      hKliftCompact hKliftHigh hKliftDeriv VA VB VtA VtB hVA hVB hVtA hVtB hAVtA hBVtB
      hliftVtA hliftVtB ⟨by rw [hlam₀.1, max_comm], hlam₀.2⟩ c hc hcsmall
  exact ⟨Cc, hCc, εc, hεcpos, fun ε hε hεc => (hFlat ε hε hεc).2⟩


/-- The reflected limit step in the proof of Proposition (sh:prop:branches): the left exit supremum
of `1 - h_ε` tends to zero. A compact set `K` inside the neighbourhood `VA` of the swapped
certificate of `cuspLeftFlatnessFromSwapped` carries the exponentially small bound of Theorem
(thm:flatness). The range of the Wells selector is the only extra input. -/
theorem cuspLeftExitSmall {d : ℕ} (U : Pos d → ℝ) (γ : ℝ) (A B VA VB K : Set (Phase d))
    (hrange : ∀ ε : ℝ, 0 < ε → ∀ x, 0 ≤ GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x ∧
      GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x ≤ 1)
    (hK : K.Nonempty) (hKVA : K ⊆ VA) (c Cc εc : ℝ) (hc : 0 < c)
    (hflat : ∀ ε : ℝ, 0 < ε → ε < εc →
      sSup (insert (0 : ℝ) ((fun x =>
        |1 - GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x|) '' VA)) +
      sSup (insert (0 : ℝ) ((fun x =>
        |GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x|) '' VB)) ≤
        Cc * Real.exp (-c / ε)) :
    Tendsto (fun ε => sSup ((fun x =>
      1 - GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x) '' K))
      (nhdsWithin 0 (Ioo 0 εc)) (nhds 0) := by
  set h : ℝ → Phase d → ℝ := fun ε => GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
    with hh
  have hrange' : ∀ ε : ℝ, 0 < ε → ∀ x, 0 ≤ h ε x ∧ h ε x ≤ 1 := hrange
  have hbddK : ∀ ε, 0 < ε → BddAbove ((fun x => 1 - h ε x) '' K) := by
    intro ε hε
    refine ⟨1, ?_⟩
    rintro y ⟨x, -, rfl⟩
    linarith [(hrange' ε hε x).1]
  have hlower : ∀ ε ∈ Ioo 0 εc, 0 ≤ sSup ((fun x => 1 - h ε x) '' K) := by
    intro ε hε
    obtain ⟨x, hx⟩ := hK
    exact le_trans (by linarith [(hrange' ε hε.1 x).2])
      (le_csSup (hbddK ε hε.1) (mem_image_of_mem _ hx))
  have hupper : ∀ ε ∈ Ioo 0 εc, sSup ((fun x => 1 - h ε x) '' K) ≤ Cc * Real.exp (-c / ε) := by
    intro ε hε
    have hbA : BddAbove (insert (0 : ℝ) ((fun x => |1 - h ε x|) '' VA)) := by
      refine ⟨1, ?_⟩
      rintro y (rfl | ⟨x, -, rfl⟩)
      · norm_num
      · have := hrange' ε hε.1 x
        change |1 - h ε x| ≤ 1
        rw [abs_of_nonneg (by linarith [this.2])]
        linarith [this.1]
    have hbB : BddAbove (insert (0 : ℝ) ((fun x => |h ε x|) '' VB)) := by
      refine ⟨1, ?_⟩
      rintro y (rfl | ⟨x, -, rfl⟩)
      · norm_num
      · have := hrange' ε hε.1 x
        change |h ε x| ≤ 1
        rw [abs_of_nonneg this.1]
        exact this.2
    have hBnonneg : 0 ≤ sSup (insert (0 : ℝ) ((fun x => |h ε x|) '' VB)) :=
      le_csSup hbB (mem_insert _ _)
    obtain ⟨x₀, hx₀⟩ := hK
    apply csSup_le ⟨_, mem_image_of_mem _ hx₀⟩
    rintro y ⟨x, hx, rfl⟩
    have hxA : |1 - h ε x| ≤ sSup (insert (0 : ℝ) ((fun x => |1 - h ε x|) '' VA)) :=
      le_csSup hbA (mem_insert_of_mem _ (mem_image_of_mem _ (hKVA hx)))
    have habs : 1 - h ε x ≤ |1 - h ε x| := le_abs_self _
    linarith [hflat ε hε.1 hε.2]
  have hsource : nhdsWithin (0 : ℝ) (Ioo 0 εc) ≤ nhdsWithin 0 (Ioi 0) :=
    nhdsWithin_mono 0 Ioo_subset_Ioi_self
  have hscale : Tendsto (fun ε : ℝ => c / ε) (nhdsWithin 0 (Ioo 0 εc)) atTop := by
    have hinv := tendsto_inv_nhdsGT_zero.mono_left hsource
    simpa [div_eq_mul_inv] using hinv.const_mul_atTop hc
  have hexp : Tendsto (fun ε : ℝ => Real.exp (-(c / ε))) (nhdsWithin 0 (Ioo 0 εc)) (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hscale
  have hlimit : Tendsto (fun ε : ℝ => Cc * Real.exp (-c / ε)) (nhdsWithin 0 (Ioo 0 εc))
      (nhds 0) := by
    have := hexp.const_mul Cc
    simpa [neg_div] using this
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioo 0 εc), ε ∈ Ioo 0 εc := self_mem_nhdsWithin
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimit
    (hev.mono fun ε hε => hlower ε hε) (hev.mono fun ε hε => hupper ε hε)

/-- The reflected limit step in the proof of Proposition (sh:prop:branches), limit extraction: the
order of limits `ε ↓ 0`, then `δ ↓ 0` at fixed `K`, then `K → ∞`. The branch supremum `s` is
bounded, for every `K > max {1, T}` and small `δ`, by the exit supremum `M` (which may depend on `K`
and `δ` through the exit compact set), the longitudinal entrance value `Bpar` and the transverse
entrance bound `T/K + C/K · I`; the ordered zero limits of `Bpar` and `I` are the equation
(sh:eq:long-limit) and equation (sh:eq:trans-start), and `M → 0` is the exit flatness. -/
theorem cuspBranchLimitExtraction {a₁ T Cperp : ℝ} (hCperp : 0 < Cperp) (s : ℝ → ℝ)
    (hs : ∀ ε, 0 < ε → 0 ≤ s ε) (Bpar : ℝ → ℝ → ℝ → ℝ)
    (hBpar : ∀ K, 1 ≤ K → CuspOrderedLimitZero a₁ (Bpar K))
    (I : ℝ → ℝ → ℝ) (hI : CuspOrderedLimitZero a₁ I)
    (hcomp : ∀ K, 1 ≤ K → T < K → ∃ δK, 0 < δK ∧ δK ≤ a₁ ∧ ∀ δ ∈ Ioo 0 δK, ∃ εδ, 0 < εδ ∧
      ∃ M : ℝ → ℝ, Tendsto M (nhdsWithin 0 (Ioo 0 εδ)) (nhds 0) ∧
        ∀ ε ∈ Ioo 0 εδ, s ε ≤ max 0 (M ε + Bpar K ε δ + (T / K + Cperp / K * I ε δ))) :
    Tendsto s (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hup : ∀ η : ℝ, 0 < η → ∃ ε₁, 0 < ε₁ ∧ ∀ ε ∈ Ioo 0 ε₁, s ε < η := by
    intro η hη
    let K : ℝ := max (max 1 (T + 1)) (4 * (|T| + 1) / η)
    have hK1 : 1 ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
    have hKT : T < K := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) (le_max_left _ _))
    have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
    have hKbig : 4 * (|T| + 1) / η ≤ K := le_max_right _ _
    have hTK : T / K < η / 4 := by
      rw [div_lt_iff₀ hKpos]
      have h1 : 4 * (|T| + 1) ≤ K * η := by
        have := (div_le_iff₀ hη).1 hKbig
        linarith
      nlinarith [le_abs_self T, abs_nonneg T]
    obtain ⟨δK, hδK, hδKa, hδKε⟩ := hcomp K hK1 hKT
    obtain ⟨δB, hδBpos, hδBa, hδB⟩ := hBpar K hK1 (η / 4) (by positivity)
    obtain ⟨δI, hδIpos, hδIa, hδI⟩ := hI (η * K / (4 * Cperp)) (by positivity)
    let δ : ℝ := min (min δB δI) δK / 2
    have hδpos : 0 < δ := by
      have : 0 < min (min δB δI) δK := lt_min (lt_min hδBpos hδIpos) hδK
      positivity
    have hδlt : δ < min (min δB δI) δK := by
      have : 0 < min (min δB δI) δK := lt_min (lt_min hδBpos hδIpos) hδK
      change min (min δB δI) δK / 2 < _
      linarith
    have hδB' : δ ∈ Ioo 0 δB :=
      ⟨hδpos, lt_of_lt_of_le hδlt (le_trans (min_le_left _ _) (min_le_left _ _))⟩
    have hδI' : δ ∈ Ioo 0 δI :=
      ⟨hδpos, lt_of_lt_of_le hδlt (le_trans (min_le_left _ _) (min_le_right _ _))⟩
    have hδK' : δ ∈ Ioo 0 δK := ⟨hδpos, lt_of_lt_of_le hδlt (min_le_right _ _)⟩
    obtain ⟨εB, hεBpos, hεB⟩ := hδB δ hδB'
    obtain ⟨εI, hεIpos, hεI⟩ := hδI δ hδI'
    obtain ⟨εδ, hεδpos, M, hMlim, hεδ⟩ := hδKε δ hδK'
    have hMev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioo 0 εδ), M ε < η / 4 :=
      hMlim.eventually (Iio_mem_nhds (by positivity))
    obtain ⟨u, hu, hu0, husub⟩ := mem_nhdsWithin.1 hMev
    obtain ⟨εM, hεMpos, hball⟩ := Metric.isOpen_iff.mp hu 0 hu0
    refine ⟨min (min εB εI) (min εδ εM), lt_min (lt_min hεBpos hεIpos) (lt_min hεδpos hεMpos), ?_⟩
    intro ε hε
    have hε0 : 0 < ε := hε.1
    have hεB' : ε ∈ Ioo 0 εB :=
      ⟨hε0, lt_of_lt_of_le hε.2 (le_trans (min_le_left _ _) (min_le_left _ _))⟩
    have hεI' : ε ∈ Ioo 0 εI :=
      ⟨hε0, lt_of_lt_of_le hε.2 (le_trans (min_le_left _ _) (min_le_right _ _))⟩
    have hεδ' : ε ∈ Ioo 0 εδ :=
      ⟨hε0, lt_of_lt_of_le hε.2 (le_trans (min_le_right _ _) (min_le_left _ _))⟩
    have hεM : ε ∈ Metric.ball (0 : ℝ) εM := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε0]
      exact lt_of_lt_of_le hε.2 (le_trans (min_le_right _ _) (min_le_right _ _))
    have hM : M ε < η / 4 := husub ⟨hball hεM, hε0, hεδ'.2⟩
    have hBp := hεB ε hεB'
    have hIp := hεI ε hεI'
    have hIterm : Cperp / K * I ε δ < η / 4 := by
      have h1 : I ε δ < η * K / (4 * Cperp) := hIp
      have h2 : Cperp / K * I ε δ < Cperp / K * (η * K / (4 * Cperp)) :=
        mul_lt_mul_of_pos_left h1 (by positivity)
      have h3 : Cperp / K * (η * K / (4 * Cperp)) = η / 4 := by field_simp
      linarith
    have := hεδ ε hεδ'
    have hη0 : (0 : ℝ) < η := hη
    exact lt_of_le_of_lt this (max_lt hη0 (by linarith))
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact lt_of_lt_of_le ha (hs ε hε)
  · obtain ⟨ε₁, hε₁, h⟩ := hup a ha
    filter_upwards [Ioo_mem_nhdsGT hε₁] with ε hε
    exact h ε hε


/-- The reflected limit step in the proof of Proposition (sh:prop:branches): the comparison
principle on the cusp tube for an arbitrary weak solution `w` (with Lemma (sh:lem:comparison)). For
the tube `cuspTube` of the geometry `geo`, the two barriers `cuspLongitudinalBarrier` and
`cuspTransverseBarrier` (with their a.e. supersolution inequalities and face inequalities as
hypotheses, as produced by `cuspLongitudinalBarrierConstruction` and
`cuspTransverseBarrierSuperSolution`), and every continuous `w: Phase d → ℝ` with values in `[0,1]`,
a weak momentum gradient on `univ` and the homogeneous weak equation off `A ∪ B`: if `w ≤ M` on the
exit face, then `w ≤ M + Bpar + Bperp` on the closed tube. This is the analytic input of the
reflected limit step; the reflected branch uses it for `geo := cuspReflectedGeometry geo` and
`w = 1 - h_ε`. -/
def CuspTubeComparisonStatement {d : ℕ} {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1}
    (U : Pos d → ℝ) {qa qb : Pos d} (geo : CuspGeometrySeparation hd U qa qb)
    (force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable geo.transverse
      (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y))
    (A B : Set (Phase d)) (γ : ℝ) : Prop :=
  0 < γ → ∀ (ε K δ δ₀ θ Cparallel Cperp c₀ C₀ : ℝ) (Ebar : ℝ → ℝ),
    0 < ε → 1 ≤ K → 0 < δ → δ < δ₀ → δ < force.positive.controls.a₁ → 0 < θ → 0 < Cparallel →
    0 < c₀ → 0 < C₀ →
    (∀ t ∈ Icc 0 δ₀, HasDerivAt Ebar (γ * (ε / Real.sqrt (2 * (Ebar t + geo.unstable t)) -
      Real.sqrt (2 * (Ebar t + geo.unstable t)))) t) →
    (∀ t ∈ Icc 0 δ₀, c₀ * (ε + geo.unstable t) ≤ 2 * (Ebar t + geo.unstable t) ∧
      2 * (Ebar t + geo.unstable t) ≤ C₀ * (ε + geo.unstable t)) →
    let Y := cuspTransverseWell geo.transverse geo.saddleRadius
    let Q := (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
    let tube := cuspTube Y Q geo.unstable force.positive.controls.k Ebar ε θ K δ
    let chartPt := fun z : Chart (d - 1) × Chart (d - 1) =>
      cuspChartPhase geo.chart (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).1
        (WithLp.ofLp z.2).2
    let Bpar := fun z : Chart (d - 1) × Chart (d - 1) =>
      cuspLongitudinalBarrier geo.unstable force.positive.controls.F force.positive.controls.k
        Cparallel force.positive.controls.C_R force.positive.controls.b ε θ K δ Ebar
        (WithLp.ofLp z.1).1 (WithLp.ofLp z.2).1
    let Bperp := fun z : Chart (d - 1) × Chart (d - 1) =>
      cuspTransverseBarrier
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential
        geo.unstable force.positive.controls.k force.positive.controls.J ε K δ Cperp
        (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).2
    IsCompact (closure tube) →
    (∀ z ∈ closure tube, 0 < (WithLp.ofLp z.2).1 ∧
      c₀ / 2 * (ε + geo.unstable (WithLp.ofLp z.1).1) ≤ (WithLp.ofLp z.2).1 ^ 2 ∧
      (WithLp.ofLp z.2).1 ^ 2 ≤ 2 * C₀ * (ε + geo.unstable (WithLp.ofLp z.1).1)) →
    (∀ z ∈ closure tube, chartPt z ∉ A ∪ B) →
    (∀ z ∈ frontier tube,
      |(WithLp.ofLp z.2).1 ^ 2 / 2 - geo.unstable (WithLp.ofLp z.1).1 - Ebar (WithLp.ofLp z.1).1| =
        θ * (ε + geo.unstable (WithLp.ofLp z.1).1) ∨
      Q (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).2 =
        K * (ε + force.positive.controls.k (WithLp.ofLp z.1).1) ∨
      (WithLp.ofLp z.1).1 = 0 ∨ (WithLp.ofLp z.1).1 = δ) →
    (∀ z ∈ closure tube, 0 ≤ Bpar z) →
    (∀ z ∈ closure tube,
      |(WithLp.ofLp z.2).1 ^ 2 / 2 - geo.unstable (WithLp.ofLp z.1).1 - Ebar (WithLp.ofLp z.1).1| =
        θ * (ε + geo.unstable (WithLp.ofLp z.1).1) → 1 ≤ Bpar z) →
    (∀ᵐ z ∂(volume.restrict tube), GKEK.generator U γ ε
      (fun w : ℝ × Phase d => Bpar (cuspPhaseCoordinates geo.chart w.2)) (0, chartPt z) ≤ 0) →
    (∀ z ∈ closure tube, 0 ≤ Bperp z) →
    (∀ z ∈ closure tube, Q (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).2 =
      K * (ε + force.positive.controls.k (WithLp.ofLp z.1).1) → 1 ≤ Bperp z) →
    (∀ᵐ z ∂(volume.restrict tube), GKEK.generator U γ ε
      (fun w : ℝ × Phase d => Bperp (cuspPhaseCoordinates geo.chart w.2)) (0, chartPt z) ≤ 0) →
    ∀ w : Phase d → ℝ, Continuous w → (∀ x, 0 ≤ w x ∧ w x ≤ 1) →
    (∃ G, GKEK.HasWeakMomentumGradientOn Set.univ w G) →
    GKEK.WeakNegativeGeneratorEquationOn .forward (A ∪ B)ᶜ U γ ε w 0 →
    ∀ M : ℝ, 0 ≤ M → (∀ z ∈ closure tube, (WithLp.ofLp z.1).1 = δ → w (chartPt z) ≤ M) →
    ∀ z ∈ closure tube, w (chartPt z) ≤ M + Bpar z + Bperp z

/-- The reflected limit step in the proof of Proposition (sh:prop:branches): a locally integrable
function times a measurable, compactly supported, a.e. bounded operator is integrable. -/
theorem cuspReflIntegrableMulOperator {d : ℕ} {S : Set (Phase d)} (hS : MeasurableSet S)
    {u O : Phase d → ℝ} (hu : LocallyIntegrableOn u S volume) (hOm : Measurable O)
    {K : Set (Phase d)} (hK : IsCompact K) (hKS : K ⊆ S) (hOsupp : Function.support O ⊆ K)
    (C : ℝ) (hC : ∀ᵐ x ∂(volume.restrict K), ‖O x‖ ≤ C) :
    IntegrableOn (fun x => u x * O x) S volume := by
  have huK : IntegrableOn u K volume := hu.integrableOn_compact_subset hKS hK
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hOmem : MemLp O ⊤ (volume.restrict K) := MemLp.of_bound hOm.aestronglyMeasurable C hC
  have hprod : Integrable (fun x => O x * u x) (volume.restrict K) := huK.mul_of_top_right hOmem
  have hprod' : IntegrableOn (fun x => u x * O x) K volume :=
    hprod.congr (Filter.Eventually.of_forall fun x => mul_comm _ _)
  have hsupp : Function.support (fun x => u x * O x) ⊆ K := fun x hx =>
    hOsupp (fun h0 => hx (by simp [h0]))
  exact (hprod'.mono_set (Set.inter_subset_right.trans hsupp)).of_inter_support hS

/-- The reflected limit step in the proof of Proposition (sh:prop:branches): a locally integrable
function times a continuous compactly supported function is integrable. -/
theorem cuspReflIntegrableMulContinuous {d : ℕ} {S : Set (Phase d)} (hS : IsOpen S)
    {u ψ : Phase d → ℝ} (hu : LocallyIntegrableOn u S volume) (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (hψS : tsupport ψ ⊆ S) :
    IntegrableOn (fun x => u x * ψ x) S volume := by
  have hloc : LocallyIntegrableOn (fun x => u x * ψ x) S volume :=
    hu.mul_continuousOn hψ.continuousOn hS.isLocallyClosed
  have hK : IntegrableOn (fun x => u x * ψ x) (tsupport ψ) volume :=
    hloc.integrableOn_compact_subset hψS hψc
  have hsupp : Function.support (fun x => u x * ψ x) ⊆ tsupport ψ := fun x hx =>
    subset_tsupport ψ (fun h0 => hx (by simp [h0]))
  exact (hK.mono_set (Set.inter_subset_right.trans hsupp)).of_inter_support hS.measurableSet
/-- The reflected limit step in the proof of Proposition (sh:prop:branches): the `i`th momentum
direction (copied from the private `cuspMomentumDirection` of the reflected weak equation step in
the proof of Proposition (sh:prop:branches)). -/
noncomputable def cuspReflMomentumDirection {d : ℕ} (i : Fin d) : Phase d :=
  Phase.mk 0 (EuclideanSpace.single i 1)

/-- The reflected limit step in the proof of Proposition (sh:prop:branches): the frozen momentum
partial is the Fréchet derivative in the momentum direction (copied from the private
`cuspPhaseMomentumPartial_eq_fderiv`). -/
theorem cuspReflMomentumPartialEq {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ 1 φ) (i : Fin d)
    (x : Phase d) :
    GKEK.phaseMomentumPartial φ i x =
      fderiv ℝ φ x (cuspReflMomentumDirection i) := by
  let e : Pos d := EuclideanSpace.single i 1
  let L : Pos d →ₗ[ℝ] Phase d :=
    (WithLp.linearEquiv 2 ℝ (Pos d × Pos d)).symm.toLinearMap.comp
      (LinearMap.inr ℝ (Pos d) (Pos d))
  have hmap (p : Pos d) : Phase.mk x.q p = L p + Phase.mk x.q 0 := by
    change WithLp.toLp 2 (x.q, p) =
      WithLp.toLp 2 (0, p) + WithLp.toLp 2 (x.q, 0)
    rw [← WithLp.toLp_add]
    congr 1
    ext <;> simp
  let A : Pos d →ᵃ[ℝ] Phase d := AffineMap.mk'
    (fun p => Phase.mk x.q p) L 0 (by intro p; simpa using hmap p)
  have hAc : ContDiff ℝ 1 (A : Pos d → Phase d) :=
    (⟨A, A.continuous_of_finiteDimensional⟩ : Pos d →ᴬ[ℝ] Phase d).contDiff
  let pslice : Pos d → ℝ := fun p => φ (Phase.mk x.q p)
  have hslice : ContDiff ℝ 1 pslice := by
    simpa [Function.comp_def, A, pslice] using hφ.comp hAc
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
  have hphaseLine : HasDerivAt
      (fun t : ℝ => φ (x + t • cuspReflMomentumDirection i))
      (fderiv ℝ φ x (cuspReflMomentumDirection i)) 0 :=
    hphase.hasFDerivAt.hasLineDerivAt (cuspReflMomentumDirection i)
  have hphaseCoord (t : ℝ) :
      Phase.mk x.q (x.p + t • e) = x + t • cuspReflMomentumDirection i := by
    apply WithLp.ofLp_injective (p := (2 : ℝ≥0∞))
    apply Prod.ext <;>
      simp [cuspReflMomentumDirection, Phase.mk, Phase.q, Phase.p,
        WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hfun : (fun t : ℝ => pslice (x.p + t • e)) =
      (fun t => φ (x + t • cuspReflMomentumDirection i)) := by
    funext t
    exact congrArg φ (hphaseCoord t)
  have hline : GKEK.phaseMomentumPartial φ i x =
      lineDeriv ℝ φ x (cuspReflMomentumDirection i) := by
    rw [GKEK.phaseMomentumPartial]
    change fderiv ℝ pslice x.p e =
      lineDeriv ℝ φ x (cuspReflMomentumDirection i)
    rw [lineDeriv, ← hfun]
    exact hcoord.deriv.symm
  rw [hline]
  exact hphase.lineDeriv_eq_fderiv

/-- The reflected limit step in the proof of Proposition (sh:prop:branches): the momentum partial of
a test vanishes off its support (copied from the private `cuspMomentumPartialZeroOutside`). -/
theorem cuspReflMomentumPartialZero {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ 1 φ) (i : Fin d)
    (x : Phase d) (hx : x ∉ tsupport φ) :
    GKEK.phaseMomentumPartial φ i x = 0 := by
  rw [cuspReflMomentumPartialEq φ hφ i x]
  have hzero : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    notMem_tsupport_iff_eventuallyEq.mp hx
  have hfd : fderiv ℝ φ x = 0 := by simpa using hzero.fderiv_eq
  exact congrArg (fun T : Phase d →L[ℝ] ℝ => T (cuspReflMomentumDirection i)) hfd


/-- The reflected limit step in the proof of Proposition (sh:prop:branches): the momentum partial of
a `C¹` function is continuous. -/
theorem cuspReflMomentumPartialContinuous {d : ℕ} (φ : Phase d → ℝ) (hφ : ContDiff ℝ 1 φ)
    (i : Fin d) : Continuous (fun x => GKEK.phaseMomentumPartial φ i x) := by
  have : (fun x => GKEK.phaseMomentumPartial φ i x) =
      fun x => fderiv ℝ φ x (cuspReflMomentumDirection i) :=
    funext fun x => cuspReflMomentumPartialEq φ hφ i x
  rw [this]
  exact (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const

/-- The reflected limit step in the proof of Proposition (sh:prop:branches): `L²_loc` on an open set
implies local integrability. -/
theorem cuspReflLocInt {d : ℕ} {D : Set (Phase d)} (hD : IsOpen D) {f : Phase d → ℝ}
    (hf : GKEK.LocallyMemLpOn volume D f) : LocallyIntegrableOn f D volume := by
  rw [locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  have hmem := hf K hK hKD
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  exact hmem.integrable (by norm_num)

/-- The reflected limit step in the proof of Proposition (sh:prop:branches): components of a locally
`L²` vector function are locally `L²`. -/
theorem cuspReflCompLocallyMemLp {d : ℕ} {D : Set (Phase d)} {G : Phase d → Pos d}
    (hG : GKEK.LocallyMemLpOn volume D G) (i : Fin d) :
    GKEK.LocallyMemLpOn volume D (fun x => G x i) := fun K hK hKD =>
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (hG K hK hKD)

set_option linter.style.longLine false in
/-- The reflected limit step in the proof of Proposition (sh:prop:branches), the statement of the
helper the weak comparison step in the proof of Proposition (sh:prop:branches)
(`cuspWeakBarrierDifference`) proved from `cuspWeakBarrierGeneratorData` (for the constant `M`), the
`weightedTestsEquivalencePhaseOperatorData` (bounds of the test adjoint) and local integrability:
`w - M - B₁ - B₂` has the weak gradient on `V` and the weak equation on `Ω` with source
`-(f₁ + f₂)`. -/
theorem cuspReflDifference {d : ℕ} {Ω V D : Set (Phase d)} (hΩ : IsOpen Ω) (hΩV : Ω ⊆ V) (hΩD : Ω ⊆ D) {U : Pos d → ℝ} (hU : LocallyLipschitz U) {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) {h B₁ B₂ f₁ f₂ : Phase d → ℝ} {G G₁ G₂ : Phase d → Pos d} (M : ℝ) (hhG : GKEK.HasWeakMomentumGradientOn Set.univ h G) (h₁G : GKEK.HasWeakMomentumGradientOn V B₁ G₁) (h₂G : GKEK.HasWeakMomentumGradientOn V B₂ G₂) (hhEq : GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε h 0) (h₁Eq : GKEK.WeakNegativeGeneratorEquationOn .forward V U γ ε B₁ f₁) (h₂Eq : GKEK.WeakNegativeGeneratorEquationOn .forward V U γ ε B₂ f₂) :
    let z : Phase d → ℝ := fun x => h x - M - B₁ x - B₂ x; GKEK.HasWeakMomentumGradientOn V z (fun x => G x - G₁ x - G₂ x) ∧ GKEK.WeakNegativeGeneratorEquationOn .forward Ω U γ ε z (fun x => -(f₁ x + f₂ x)) := by
  intro z
  have hV : IsOpen V := h₁G.1
  have hgp : (fun x : Phase d => GKEK.gradP
      (fun w : ℝ × Phase d => (fun _ : Phase d => M) w.2) (0, x)) = fun _ => 0 := by
    funext x
    simp [GKEK.gradP]
  obtain ⟨hcG, hcEq, -⟩ := cuspWeakBarrierGeneratorData (V := V) hV (B := fun _ => M)
    (LocallyLipschitz.const M).locallyLipschitzOn (fun x _ => contDiff_const)
    (by rw [hgp]; exact (LocallyLipschitz.const 0).locallyLipschitzOn) hU hγ hε
  have hgen : ∀ x, GKEK.generator U γ ε (fun w : ℝ × Phase d => (fun _ : Phase d => M) w.2)
      (0, x) = 0 := by
    intro x
    simp [GKEK.generator, GKEK.gradQ, GKEK.gradP, GKEK.lapP]
  refine ⟨?_, ?_⟩
  · obtain ⟨-, hGm, hhL, hGL, hhI⟩ := hhG
    obtain ⟨-, hG1m, h1L, hG1L, h1I⟩ := h₁G
    obtain ⟨-, hG2m, h2L, hG2L, h2I⟩ := h₂G
    obtain ⟨-, -, hcL, -, hcI⟩ := hcG
    have hhLV : GKEK.LocallyMemLpOn volume V h := fun K hK hKV => hhL K hK (Set.subset_univ _)
    have hGLV : GKEK.LocallyMemLpOn volume V G := fun K hK hKV => hGL K hK (Set.subset_univ _)
    refine ⟨hV, ?_, ?_, ?_, ?_⟩
    · exact ((hGm.mono_measure (Measure.restrict_mono (Set.subset_univ V) le_rfl)).sub hG1m).sub
        hG2m
    · intro K hK hKV
      have : IsFiniteMeasure (volume.restrict K) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
      exact ((hhLV K hK hKV).sub (memLp_const M)).sub (h1L K hK hKV) |>.sub (h2L K hK hKV)
    · intro K hK hKV
      exact ((hGLV K hK hKV).sub (hG1L K hK hKV)).sub (hG2L K hK hKV)
    · intro φ hφ hφV i
      have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by norm_num)
      have hψc := cuspReflMomentumPartialContinuous φ hφ1 i
      have hψzero : ∀ x, x ∉ tsupport φ → GKEK.phaseMomentumPartial φ i x = 0 := fun x hx =>
        cuspReflMomentumPartialZero φ hφ1 i x hx
      have hψsupp : tsupport (fun x => GKEK.phaseMomentumPartial φ i x) ⊆ tsupport φ := by
        refine closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)
        by_contra hnot
        exact hx (hψzero x hnot)
      have hψcomp : HasCompactSupport (fun x => GKEK.phaseMomentumPartial φ i x) :=
        hφ.2.of_isClosed_subset (isClosed_tsupport _) hψsupp
      have hψV : tsupport (fun x => GKEK.phaseMomentumPartial φ i x) ⊆ V := hψsupp.trans hφV
      have hI : ∀ u : Phase d → ℝ, LocallyIntegrableOn u V volume →
          IntegrableOn (fun x => u x * GKEK.phaseMomentumPartial φ i x) V volume := fun u hu =>
        cuspReflIntegrableMulContinuous hV hu hψc hψcomp hψV
      have hJ : ∀ u : Phase d → ℝ, LocallyIntegrableOn u V volume →
          IntegrableOn (fun x => u x * φ x) V volume := fun u hu =>
        cuspReflIntegrableMulContinuous hV hu hφ.1.continuous hφ.2 hφV
      have hhV : LocallyIntegrableOn h V volume := cuspReflLocInt hV hhLV
      have hbV1 : LocallyIntegrableOn B₁ V volume := cuspReflLocInt hV h1L
      have hbV2 : LocallyIntegrableOn B₂ V volume := cuspReflLocInt hV h2L
      have hgV : ∀ G' : Phase d → Pos d, GKEK.LocallyMemLpOn volume V G' →
          LocallyIntegrableOn (fun x => G' x i) V volume := fun G' hG' =>
        cuspReflLocInt hV (cuspReflCompLocallyMemLp hG' i)
      have eh : ∫ x in V, h x * GKEK.phaseMomentumPartial φ i x ∂volume =
          -∫ x in V, G x i * φ x ∂volume := by
        have := hhI φ hφ (Set.subset_univ _) i
        rw [Measure.restrict_univ] at this
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero, setIntegral_eq_integral_of_forall_compl_eq_zero]
        · exact this
        · intro x hx
          have : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h' => hx (hφV h'))
          simp [this]
        · intro x hx
          rw [hψzero x (fun h' => hx (hφV h')), mul_zero]
      have ec : ∫ x in V, M * GKEK.phaseMomentumPartial φ i x ∂volume = 0 := by
        have := hcI φ hφ hφV i
        have hz : ∀ x, (GKEK.gradP (fun w : ℝ × Phase d => (fun _ : Phase d => M) w.2) (0, x)) i
            = 0 := fun x => by simp [GKEK.gradP]
        simpa [hz] using this
      have e1 := h1I φ hφ hφV i
      have e2 := h2I φ hφ hφV i
      have iH := hI h hhV
      have iC := hI (fun _ => M) (locallyIntegrableOn_const M)
      have i1 := hI B₁ hbV1
      have i2 := hI B₂ hbV2
      have jG := hJ _ (hgV G hGLV)
      have jG1 := hJ _ (hgV G₁ hG1L)
      have jG2 := hJ _ (hgV G₂ hG2L)
      have iAB : IntegrableOn (fun x => h x * GKEK.phaseMomentumPartial φ i x -
          M * GKEK.phaseMomentumPartial φ i x) V volume := iH.sub iC
      have iABC : IntegrableOn (fun x => h x * GKEK.phaseMomentumPartial φ i x -
          M * GKEK.phaseMomentumPartial φ i x - B₁ x * GKEK.phaseMomentumPartial φ i x) V volume :=
        iAB.sub i1
      have jAB : IntegrableOn (fun x => G x i * φ x - G₁ x i * φ x) V volume := jG.sub jG1
      calc ∫ x in V, z x * GKEK.phaseMomentumPartial φ i x ∂volume
          = ∫ x in V, (h x * GKEK.phaseMomentumPartial φ i x -
              M * GKEK.phaseMomentumPartial φ i x - B₁ x * GKEK.phaseMomentumPartial φ i x -
              B₂ x * GKEK.phaseMomentumPartial φ i x) ∂volume := by
            congr 1; funext x; simp only [z]; ring
        _ = ((∫ x in V, h x * GKEK.phaseMomentumPartial φ i x ∂volume) -
              ∫ x in V, M * GKEK.phaseMomentumPartial φ i x ∂volume) -
              (∫ x in V, B₁ x * GKEK.phaseMomentumPartial φ i x ∂volume) -
              ∫ x in V, B₂ x * GKEK.phaseMomentumPartial φ i x ∂volume := by
            rw [integral_sub iABC i2, integral_sub iAB i1, integral_sub iH iC]
        _ = -∫ x in V, (G x - G₁ x - G₂ x) i * φ x ∂volume := by
            rw [eh, ec, e1, e2]
            have hsplit : ∫ x in V, (G x - G₁ x - G₂ x) i * φ x ∂volume =
                ((∫ x in V, G x i * φ x ∂volume) - ∫ x in V, G₁ x i * φ x ∂volume) -
                  ∫ x in V, G₂ x i * φ x ∂volume := by
              have e : (fun x => (G x - G₁ x - G₂ x) i * φ x) =
                  fun x => G x i * φ x - G₁ x i * φ x - G₂ x i * φ x := by
                funext x; simp only [PiLp.sub_apply]; ring
              rw [e, integral_sub jAB jG2, integral_sub jG jG1]
            rw [hsplit]; ring
  · refine ⟨hΩ, ?_, ?_, ?_⟩
    · have hh : LocallyIntegrableOn h Ω volume := hhEq.2.1.mono_set hΩD
      have hb1 : LocallyIntegrableOn B₁ Ω volume := h₁Eq.2.1.mono_set hΩV
      have hb2 : LocallyIntegrableOn B₂ Ω volume := h₂Eq.2.1.mono_set hΩV
      exact ((hh.sub (locallyIntegrableOn_const M)).sub hb1).sub hb2
    · exact ((h₁Eq.2.2.1.mono_set hΩV).add (h₂Eq.2.2.1.mono_set hΩV)).neg
    · intro φ hφ hφΩ
      have hφV : tsupport φ ⊆ V := hφΩ.trans hΩV
      have hφD : tsupport φ ⊆ D := hφΩ.trans hΩD
      have hLipQ : LocallyLipschitzOn (Phase.q '' (Set.univ : Set (Phase d))) U :=
        hU.locallyLipschitzOn
      obtain ⟨-, hOm, -, hOsupp, C, -, hC⟩ :=
        GKEK.Internal.Cauchy.weightedTestsEquivalencePhaseOperatorData U γ ε hγ hε Set.univ
          isOpen_univ hLipQ .forward φ hφ (Set.subset_univ _)
      have hK : IsCompact (tsupport φ) := hφ.2
      have hOzero : ∀ x ∉ tsupport φ,
          -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x = 0 := fun x hx =>
        image_eq_zero_of_notMem_tsupport
          (f := fun x => -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x)
          (fun hx' => hx (hOsupp hx'))
      have hOsuppFun : Function.support (fun x => -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x)
          ⊆ tsupport φ := fun x hx => by
        by_contra hnot
        exact hx (hOzero x hnot)
      have hCO : ∀ᵐ x ∂(volume.restrict (tsupport φ)),
          ‖-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x‖ ≤ C := hC.mono fun x hx => hx.2
      have hint : ∀ u : Phase d → ℝ, LocallyIntegrableOn u Ω volume → IntegrableOn (fun x => u x *
          -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) Ω volume := fun u hu =>
        cuspReflIntegrableMulOperator hΩ.measurableSet hu hOm hK hφΩ hOsuppFun C hCO
      have hshift : ∀ S : Set (Phase d), MeasurableSet S → Ω ⊆ S → ∀ g : Phase d → ℝ,
          (∀ x, x ∉ tsupport φ → g x = 0) → ∫ x in S, g x ∂volume = ∫ x in Ω, g x ∂volume := by
        intro S hS hΩS g hg
        exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS hΩS
          (fun x hx => hg x (fun hxK => hx.2 (hφΩ hxK)))
      have hOmul : ∀ u : Phase d → ℝ, ∀ x, x ∉ tsupport φ → u x *
          -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x = 0 := fun u x hx => by
        rw [hOzero x hx, mul_zero]
      have hφmul : ∀ u : Phase d → ℝ, ∀ x, x ∉ tsupport φ → u x * φ x = 0 := fun u x hx => by
        rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
      have hh0 : ∫ x in Ω, h x * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x ∂volume = 0 := by
        have := hhEq.2.2.2 φ hφ hφD
        rw [hshift D hhEq.1.measurableSet hΩD _ (hOmul h)] at this
        simpa using this
      have hc0 : ∫ x in Ω, M * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x ∂volume = 0 := by
        have := hcEq.2.2.2 φ hφ hφV
        rw [hshift V hV.measurableSet hΩV _ (hOmul (fun _ => M)),
          hshift V hV.measurableSet hΩV _ (hφmul _)] at this
        simpa [hgen] using this
      have hb1 : ∫ x in Ω, B₁ x * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x ∂volume =
          ∫ x in Ω, f₁ x * φ x ∂volume := by
        have := h₁Eq.2.2.2 φ hφ hφV
        rwa [hshift V hV.measurableSet hΩV _ (hOmul B₁),
          hshift V hV.measurableSet hΩV _ (hφmul f₁)] at this
      have hb2 : ∫ x in Ω, B₂ x * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x ∂volume =
          ∫ x in Ω, f₂ x * φ x ∂volume := by
        have := h₂Eq.2.2.2 φ hφ hφV
        rwa [hshift V hV.measurableSet hΩV _ (hOmul B₂),
          hshift V hV.measurableSet hΩV _ (hφmul f₂)] at this
      have iH := hint h (hhEq.2.1.mono_set hΩD)
      have iC := hint (fun _ => M) (locallyIntegrableOn_const M)
      have i1 := hint B₁ (h₁Eq.2.1.mono_set hΩV)
      have i2 := hint B₂ (h₂Eq.2.1.mono_set hΩV)
      have j1 : IntegrableOn (fun x => f₁ x * φ x) Ω volume :=
        cuspReflIntegrableMulContinuous hΩ (h₁Eq.2.2.1.mono_set hΩV) hφ.1.continuous hφ.2 hφΩ
      have j2 : IntegrableOn (fun x => f₂ x * φ x) Ω volume :=
        cuspReflIntegrableMulContinuous hΩ (h₂Eq.2.2.1.mono_set hΩV) hφ.1.continuous hφ.2 hφΩ
      calc ∫ x in Ω, z x * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x ∂volume
          = ∫ x in Ω, (h x * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x -
              M * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x -
              B₁ x * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x -
              B₂ x * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume := by
            congr 1; funext x; simp only [z]; ring
        _ = ((∫ x in Ω, h x * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x ∂volume) -
              ∫ x in Ω, M * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x ∂volume) -
              (∫ x in Ω, B₁ x * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x ∂volume) -
              ∫ x in Ω, B₂ x * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x ∂volume := by
            have iAB : IntegrableOn (fun x => h x * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x -
                M * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) Ω volume := iH.sub iC
            have iABC : IntegrableOn (fun x => h x * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x -
                M * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x -
                B₁ x * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) Ω volume := iAB.sub i1
            rw [integral_sub iABC i2, integral_sub iAB i1, integral_sub iH iC]
        _ = ∫ x in Ω, -(f₁ x + f₂ x) * φ x ∂volume := by
            rw [hh0, hc0, hb1, hb2]
            have : ∫ x in Ω, -(f₁ x + f₂ x) * φ x ∂volume =
                -(∫ x in Ω, f₁ x * φ x ∂volume) - ∫ x in Ω, f₂ x * φ x ∂volume := by
              have e : (fun x => -(f₁ x + f₂ x) * φ x) =
                  fun x => -(f₁ x * φ x) - f₂ x * φ x := by
                funext x; ring
              have j1' : IntegrableOn (fun x => -(f₁ x * φ x)) Ω volume := j1.neg
              rw [e, integral_sub j1' j2, integral_neg]
            rw [this]; ring


/-- The reflected limit step in the proof of Proposition (sh:prop:branches): the plane potential
`W = G + R₀` is locally Lipschitz (after the private `cuspBarrierPotential_locallyLipschitz` of
equation (sh:eq:trans-barrier)). -/
theorem cuspReflPlanePotentialLL {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) (U : Pos d → ℝ)
    (Hstar : ℝ) (f : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (hG : ConvexOn ℝ Set.univ G)
    (hU : LocallyLipschitz U) :
    LocallyLipschitz (fun y : EuclideanSpace ℝ (Fin (d - 1)) =>
      (cuspPlaneData Ψ U Hstar f G).potential y) := by
  have hcoord : LocallyLipschitz (fun y : EuclideanSpace ℝ (Fin (d - 1)) =>
      Ψ.symm (WithLp.toLp 2 ((0 : ℝ), y))) := by
    have h1 : LipschitzWith 1 (fun y : EuclideanSpace ℝ (Fin (d - 1)) => ((0 : ℝ), y)) := by
      simpa using (LipschitzWith.const (0 : ℝ)).prodMk LipschitzWith.id
    exact ((AffineIsometryEquiv.lipschitzWith Ψ.symm).comp
      ((WithLp.prod_lipschitzWith_toLp 2 ℝ _).comp h1)).locallyLipschitz
  have hG' : LocallyLipschitz G := hG.locallyLipschitz
  have h2 : LocallyLipschitz (fun y : EuclideanSpace ℝ (Fin (d - 1)) =>
      G y + (U (Ψ.symm (WithLp.toLp 2 ((0 : ℝ), y))) - (Hstar - f 0 + G y))) :=
    hG'.add ((hU.comp hcoord).sub (((LocallyLipschitz.const _).add hG')))
  exact h2


/-- The reflected limit step in the proof of Proposition (sh:prop:branches): the primitive
`s ↦ ∫_s^δ j` of an interval-integrable function is continuous on `[0,δ]`. -/
theorem cuspReflPrimitiveContinuousOn {j : ℝ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hj : IntervalIntegrable j volume 0 δ) :
    ContinuousOn (fun s : ℝ => ∫ t in s..δ, j t) (Icc 0 δ) := by
  have h := intervalIntegral.continuousOn_primitive_interval' hj
    (show δ ∈ Set.uIcc 0 δ from Set.right_mem_uIcc)
  have h2 := h.neg
  rw [Set.uIcc_of_le hδ] at h2
  refine h2.congr (fun s _ => ?_)
  rw [intervalIntegral.integral_symm δ s]
  rfl

/-- The reflected limit step in the proof of Proposition (sh:prop:branches): the longitudinal
barrier is continuous on the closed slab `0 ≤ q₁ ≤ δ` (including the entrance `q₁ = 0`). -/
theorem cuspLongitudinalBarrierContinuousOn {d : ℕ} {a₀ : ℝ} {f fctrl Dctrl : ℝ → ℝ}
    (control : CuspForceControls a₀ fctrl Dctrl) (hf : Continuous f) (hf₀ : ∀ s, 0 ≤ f s)
    {C ε θ K δ : ℝ} (hC : 0 < C) (hε : 0 < ε) (hθ : 0 < θ) (hK : 0 < K) (hδ : 0 < δ)
    (hδa : δ < control.a₁) {Ebar : ℝ → ℝ} (hE : ContinuousOn Ebar (Icc 0 δ)) :
    ContinuousOn (fun z : Chart (d - 1) × Chart (d - 1) =>
      cuspLongitudinalBarrier f control.F control.k C control.C_R control.b ε θ K δ Ebar
        (WithLp.ofLp z.1).1 (WithLp.ofLp z.2).1)
      {z | (WithLp.ofLp z.1).1 ∈ Icc 0 δ} := by
  have hq : Continuous (fun z : Chart (d - 1) × Chart (d - 1) => (WithLp.ofLp z.1).1) :=
    continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 ℝ _).comp continuous_fst)
  have hp : Continuous (fun z : Chart (d - 1) × Chart (d - 1) => (WithLp.ofLp z.2).1) :=
    continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 ℝ _).comp continuous_snd)
  obtain ⟨hjint, -⟩ := cuspLongitudinalCorrectionIntegrable control hC hε hθ hK hδ hδa
    hf.continuousOn (fun t _ => hf₀ t)
  have hprim := cuspReflPrimitiveContinuousOn hδ.le hjint
  unfold cuspLongitudinalBarrier
  refine ContinuousOn.add ?_ (hprim.comp hq.continuousOn (fun z hz => hz))
  have hnum : ContinuousOn (fun z : Chart (d - 1) × Chart (d - 1) =>
      ((WithLp.ofLp z.2).1 ^ 2 / 2 - f (WithLp.ofLp z.1).1 - Ebar (WithLp.ofLp z.1).1) ^ 2)
      {z | (WithLp.ofLp z.1).1 ∈ Icc 0 δ} := by
    refine ContinuousOn.pow ?_ 2
    exact (((hp.pow 2).div_const 2).continuousOn.sub (hf.comp hq).continuousOn).sub
      (hE.comp hq.continuousOn (fun z hz => hz))
  refine hnum.div ((continuousOn_const).mul ?_) ?_
  · exact ((continuousOn_const.add (hf.comp hq).continuousOn)).pow 2
  · intro z hz
    have : 0 < ε + f (WithLp.ofLp z.1).1 := add_pos_of_pos_of_nonneg hε (hf₀ _)
    exact mul_ne_zero (pow_ne_zero 2 hθ.ne') (pow_ne_zero 2 this.ne')

/-- The reflected limit step in the proof of Proposition (sh:prop:branches): the transverse barrier
integrand is interval integrable on `[0,δ]`. -/
theorem cuspTransverseIntegrandIntegrable {a₀ : ℝ} {f fctrl Dctrl : ℝ → ℝ}
    (control : CuspForceControls a₀ fctrl Dctrl) (hf : Continuous f) (hf₀ : ∀ s, 0 ≤ f s)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδa : δ < control.a₁) :
    IntervalIntegrable (fun t : ℝ => (ε + control.J t ^ 2) /
      (Real.sqrt (ε + f t) * (ε + control.k t))) volume 0 δ := by
  have hsubset : Icc 0 δ ⊆ Ico 0 control.a₁ := fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hδa⟩
  obtain ⟨MJ, hMJ⟩ := control.J_locally_bounded (Icc 0 δ) isCompact_Icc hsubset
  have hkcont : ContinuousOn control.k (Icc 0 δ) :=
    control.k_locally_lipschitz.continuousOn.mono hsubset
  have hk0 : ∀ t ∈ Icc 0 δ, 0 ≤ control.k t := by
    intro t ht
    have hzero : (0 : ℝ) ∈ Ico 0 control.a₁ := ⟨le_rfl, control.a₁_pos⟩
    have := control.k_monotone hzero (hsubset ht) ht.1
    simpa [control.k_zero] using this
  have hJmeas : Measurable (fun t : Icc 0 δ => control.J t) :=
    control.J_measurable.comp (measurable_inclusion hsubset)
  have hfmeas : Measurable (fun t : Icc 0 δ => f t) := (hf.comp continuous_subtype_val).measurable
  have hkmeas : Measurable (fun t : Icc 0 δ => control.k t) :=
    (continuousOn_iff_continuous_domRestrict.mp hkcont).measurable
  have hmeas : Measurable (fun t : Icc 0 δ => (ε + control.J t ^ 2) /
      (Real.sqrt (ε + f t) * (ε + control.k t))) :=
    (measurable_const.add (hJmeas.pow_const 2)).div
      ((Real.continuous_sqrt.measurable.comp (measurable_const.add hfmeas)).mul
        (measurable_const.add hkmeas))
  have hbound : ∀ t ∈ Icc 0 δ, ‖(ε + control.J t ^ 2) /
      (Real.sqrt (ε + f t) * (ε + control.k t))‖ ≤ (ε + MJ ^ 2) / (Real.sqrt ε * ε) := by
    intro t ht
    have hJ0 : 0 ≤ control.J t := control.J_nonneg t (hsubset ht)
    have hJ : control.J t ≤ MJ := hMJ t ht
    have hden : Real.sqrt ε * ε ≤ Real.sqrt (ε + f t) * (ε + control.k t) :=
      mul_le_mul (Real.sqrt_le_sqrt (by linarith [hf₀ t])) (by linarith [hk0 t ht]) hε.le
        (Real.sqrt_nonneg _)
    have hdenpos : 0 < Real.sqrt ε * ε := mul_pos (Real.sqrt_pos.2 hε) hε
    have hnum : ε + control.J t ^ 2 ≤ ε + MJ ^ 2 := by
      have := pow_le_pow_left₀ hJ0 hJ 2
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity)
      (mul_nonneg (Real.sqrt_nonneg _) (by linarith [hk0 t ht])))]
    calc (ε + control.J t ^ 2) / (Real.sqrt (ε + f t) * (ε + control.k t))
        ≤ (ε + control.J t ^ 2) / (Real.sqrt ε * ε) :=
          div_le_div_of_nonneg_left (by positivity) hdenpos hden
      _ ≤ (ε + MJ ^ 2) / (Real.sqrt ε * ε) := div_le_div_of_nonneg_right hnum hdenpos.le
  have hasm : AEStronglyMeasurable (fun t : ℝ => (ε + control.J t ^ 2) /
      (Real.sqrt (ε + f t) * (ε + control.k t))) (volume.restrict (Icc 0 δ)) :=
    (aemeasurable_restrict_of_measurable_subtype measurableSet_Icc hmeas).aestronglyMeasurable
  have hint : IntegrableOn (fun t : ℝ => (ε + control.J t ^ 2) /
      (Real.sqrt (ε + f t) * (ε + control.k t))) (Icc 0 δ) volume :=
    IntegrableOn.of_bound measure_Icc_lt_top hasm _
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht => hbound t ht)
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hδ.le).2 hint

/-- The reflected limit step in the proof of Proposition (sh:prop:branches): the transverse barrier
is continuous on the closed slab `0 ≤ q₁ ≤ δ`. -/
theorem cuspTransverseBarrierContinuousOn {d : ℕ} {a₀ : ℝ} {f fctrl Dctrl : ℝ → ℝ}
    (control : CuspForceControls a₀ fctrl Dctrl) (hf : Continuous f) (hf₀ : ∀ s, 0 ≤ f s)
    {W : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hW : Continuous W) {C ε K δ : ℝ}
    (hε : 0 < ε) (hK : 0 < K) (hδ : 0 < δ) (hδa : δ < control.a₁) :
    ContinuousOn (fun z : Chart (d - 1) × Chart (d - 1) =>
      cuspTransverseBarrier W f control.k control.J ε K δ C
        (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).2)
      {z | (WithLp.ofLp z.1).1 ∈ Icc 0 δ} := by
  have hsubset : Icc 0 δ ⊆ Ico 0 control.a₁ := fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hδa⟩
  have hkcont : ContinuousOn control.k (Icc 0 δ) :=
    control.k_locally_lipschitz.continuousOn.mono hsubset
  have hk0 : ∀ t ∈ Icc 0 δ, 0 ≤ control.k t := by
    intro t ht
    have hzero : (0 : ℝ) ∈ Ico 0 control.a₁ := ⟨le_rfl, control.a₁_pos⟩
    have := control.k_monotone hzero (hsubset ht) ht.1
    simpa [control.k_zero] using this
  have hq : Continuous (fun z : Chart (d - 1) × Chart (d - 1) => (WithLp.ofLp z.1).1) :=
    continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 ℝ _).comp continuous_fst)
  have hy : Continuous (fun z : Chart (d - 1) × Chart (d - 1) => (WithLp.ofLp z.1).2) :=
    continuous_snd.comp ((WithLp.prod_continuous_ofLp 2 ℝ _).comp continuous_fst)
  have hv : Continuous (fun z : Chart (d - 1) × Chart (d - 1) => (WithLp.ofLp z.2).2) :=
    continuous_snd.comp ((WithLp.prod_continuous_ofLp 2 ℝ _).comp continuous_snd)
  have hint := cuspTransverseIntegrandIntegrable control hf hf₀ hε hδ hδa
  have hprim := cuspReflPrimitiveContinuousOn hδ.le hint
  unfold cuspTransverseBarrier cuspTransverseEnergy
  refine ContinuousOn.add ?_ (continuousOn_const.mul (hprim.comp hq.continuousOn (fun z hz => hz)))
  refine ContinuousOn.div ?_ (continuousOn_const.mul ?_) ?_
  · exact ((hW.comp hy).add (((continuous_norm.comp hv).pow 2).div_const 2)).continuousOn
  · exact continuousOn_const.add (hkcont.comp hq.continuousOn (fun z hz => hz))
  · intro z hz
    have := hk0 _ hz
    exact mul_ne_zero hK.ne' (add_pos_of_pos_of_nonneg hε this).ne'


/-- The reflected limit step in the proof of Proposition (sh:prop:branches): the comparison
principle on the tube for an arbitrary weak solution, assembled from the auxiliary results of the
weak comparison step in the proof of Proposition (sh:prop:branches). The tube is open
(`cuspTubeIsOpen`) and the chart is a measure preserving homeomorphism
(`cuspWeakComparisonChartEquiv`); the barriers are regular and satisfy their weak equations
(`cuspLongitudinalBarrierRegularity`, `cuspTransverseBarrierRegularity`,
`cuspWeakBarrierGeneratorData`); `cuspReflDifference` combines them with `w`;
`cuspCompareOnTruncatedSlab` (`cuspWeakComparison`) gives `w - M - Bpar - Bperp ≤ 0` on the tube;
the barrier continuity lemmas extend the bound to the closed tube. -/
theorem cuspTubeComparison {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1} (U : Pos d → ℝ) (hU : LocallyLipschitz U)
    {qa qb : Pos d} (geo : CuspGeometrySeparation hd U qa qb)
    (force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable geo.transverse
      (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y))
    (A B : Set (Phase d)) (γ : ℝ) :
    CuspTubeComparisonStatement U geo force A B γ := by
  intro hγ ε K δ δ₀ θ Cpar Cperp c₀ C₀ Ebar hε hK hδ hδδ₀ hδa hθ hCpar hc₀ hC₀ hcurve hspeed Y Q
    tube chartPt Bpar Bperp hcomp hpos havoid hfront hBparNN hBparFace hparAE hBperpNN hBperpFace
    hperpAE w hw hwrange hGex heq M hM0 hM
  obtain ⟨G, hG⟩ := hGex
  have hfcont : Continuous geo.unstable :=
    continuousOn_univ.mp (geo.unstable_convex.continuousOn isOpen_univ)
  have hGcont : Continuous geo.transverse :=
    continuousOn_univ.mp (geo.transverse_convex.continuousOn isOpen_univ)
  have hWLL := cuspReflPlanePotentialLL geo.chart U geo.height geo.unstable geo.transverse
    geo.transverse_convex hU
  obtain ⟨e, he_apply, he_symm, he_mp⟩ := cuspWeakComparisonChartEquiv geo.chart
  have hchartPt : chartPt = e := funext fun z => (he_apply z).symm
  have hcoord : ∀ z, cuspPhaseCoordinates geo.chart (e z) = z := fun z =>
    (he_symm (e z)).symm.trans (e.symm_apply_apply z)
  have hYopen : IsOpen Y := isOpen_lt hGcont continuous_const
  have hQcont : Continuous (fun z : EuclideanSpace ℝ (Fin (d - 1)) ×
      EuclideanSpace ℝ (Fin (d - 1)) => Q z.1 z.2) :=
    (hWLL.continuous.comp continuous_fst).add
      (((continuous_norm.comp continuous_snd).pow 2).div_const 2)
  have hkcont : ContinuousOn force.positive.controls.k (Ioo 0 δ) :=
    force.positive.controls.k_locally_lipschitz.continuousOn.mono
      (fun t ht => ⟨ht.1.le, lt_trans ht.2 hδa⟩)
  have hEcont : ContinuousOn Ebar (Ioo 0 δ) := fun t ht =>
    (hcurve t ⟨ht.1.le, (ht.2.trans hδδ₀).le⟩).continuousAt.continuousWithinAt
  have htubeOpen : IsOpen tube := cuspTubeIsOpen hYopen hQcont hfcont hkcont hEcont
  have hδR : δ < min δ₀ force.positive.controls.a₁ := lt_min hδδ₀ hδa
  have hRa : min δ₀ force.positive.controls.a₁ ≤ force.positive.controls.a₁ := min_le_right _ _
  have hRδ₀ : min δ₀ force.positive.controls.a₁ ≤ δ₀ := min_le_left _ _
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hq1 : Continuous (fun x : Phase d => (WithLp.ofLp (geo.chart x.q)).1) :=
    continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 ℝ _).comp
      (geo.chart.continuous.comp (WithLp.continuous_fst 2 _ _)))
  have hVopen : IsOpen {x : Phase d |
      (WithLp.ofLp (geo.chart x.q)).1 ∈ Ioo 0 (min δ₀ force.positive.controls.a₁)} :=
    isOpen_Ioo.preimage hq1
  have hq1coord : ∀ z, (WithLp.ofLp (geo.chart (e z).q)).1 = (WithLp.ofLp z.1).1 := fun z => by
    have := congrArg (fun c => (WithLp.ofLp c.1).1) (hcoord z)
    simpa [cuspPhaseCoordinates] using this
  have hp1coord : ∀ z, (WithLp.ofLp (geo.chart.linearIsometryEquiv (e z).p)).1 =
      (WithLp.ofLp z.2).1 := fun z => by
    have := congrArg (fun c => (WithLp.ofLp c.2).1) (hcoord z)
    simpa [cuspPhaseCoordinates] using this
  have hΩopen : IsOpen (e '' tube) := e.isOpenMap _ htubeOpen
  have hΩV : e '' tube ⊆ {x : Phase d |
      (WithLp.ofLp (geo.chart x.q)).1 ∈ Ioo 0 (min δ₀ force.positive.controls.a₁)} := by
    rintro _ ⟨z, hz, rfl⟩
    change (WithLp.ofLp (geo.chart (e z).q)).1 ∈ Ioo 0 (min δ₀ force.positive.controls.a₁)
    rw [hq1coord]
    exact ⟨hz.1, lt_trans hz.2.1 hδR⟩
  have hΩD : e '' tube ⊆ (A ∪ B)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    have := havoid z (subset_closure hz)
    rwa [hchartPt] at this
  obtain ⟨hlB, hlB2, hlG⟩ := cuspLongitudinalBarrierRegularity geo.chart
    force.positive.controls geo.unstable_convex geo.unstable_nonneg hγ hε hθ hK0 hCpar hδ hδR hRa
    hc₀
    (fun t ht => hcurve t ⟨ht.1.le, ht.2.le.trans hRδ₀⟩)
    (fun t ht => (hspeed t ⟨ht.1.le, ht.2.le.trans hRδ₀⟩).1)
  obtain ⟨hpB, hpB2, hpG⟩ := cuspTransverseBarrierRegularity geo.chart
    force.positive.controls geo.unstable_convex geo.unstable_nonneg hWLL (C := Cperp) hε hK0 hδ
    hδR hRa
  obtain ⟨hlGrad, hlEq, hlMem⟩ := cuspWeakBarrierGeneratorData hVopen hlB hlB2 hlG hU hγ hε
  obtain ⟨hpGrad, hpEq, hpMem⟩ := cuspWeakBarrierGeneratorData hVopen hpB hpB2 hpG hU hγ hε
  let B₁ : Phase d → ℝ := fun x => cuspLongitudinalBarrier geo.unstable
    force.positive.controls.F force.positive.controls.k Cpar force.positive.controls.C_R
    force.positive.controls.b ε θ K δ Ebar (WithLp.ofLp (geo.chart x.q)).1
    (WithLp.ofLp (geo.chart.linearIsometryEquiv x.p)).1
  let B₂ : Phase d → ℝ := fun x => cuspTransverseBarrier
    (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential geo.unstable
    force.positive.controls.k force.positive.controls.J ε K δ Cperp
    (WithLp.ofLp (geo.chart x.q)).1 (WithLp.ofLp (geo.chart x.q)).2
    (WithLp.ofLp (geo.chart.linearIsometryEquiv x.p)).2
  have hq2coord : ∀ z, (WithLp.ofLp (geo.chart (e z).q)).2 = (WithLp.ofLp z.1).2 := fun z => by
    have := congrArg (fun c => (WithLp.ofLp c.1).2) (hcoord z)
    simpa [cuspPhaseCoordinates] using this
  have hp2coord : ∀ z, (WithLp.ofLp (geo.chart.linearIsometryEquiv (e z).p)).2 =
      (WithLp.ofLp z.2).2 := fun z => by
    have := congrArg (fun c => (WithLp.ofLp c.2).2) (hcoord z)
    simpa [cuspPhaseCoordinates] using this
  have hB1eq : ∀ z, B₁ (e z) = Bpar z := fun z => by
    simp only [B₁, Bpar, hq1coord, hp1coord]
  have hB2eq : ∀ z, B₂ (e z) = Bperp z := fun z => by
    simp only [B₂, Bperp, hq1coord, hq2coord, hp2coord]
  obtain ⟨hzGrad, hzEq⟩ := cuspReflDifference hΩopen hΩV hΩD hU hγ hε M hG hlGrad hpGrad heq
    hlEq hpEq
  have hcompΩ : IsCompact (closure (e '' tube)) := by
    rw [← e.image_closure]
    exact hcomp.image e.continuous
  have hΩpos : ∀ x ∈ e '' tube, 0 < (WithLp.ofLp (geo.chart x.q)).1 := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hq1coord]
    exact hz.1
  have hqle : ∀ z ∈ closure tube, (WithLp.ofLp z.1).1 ≤ δ := by
    intro z hz
    have hcl : IsClosed {z : Chart (d - 1) × Chart (d - 1) | (WithLp.ofLp z.1).1 ≤ δ} :=
      isClosed_le (continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 ℝ _).comp continuous_fst))
        continuous_const
    exact closure_minimal (fun z (hz : z ∈ tube) => hz.2.1.le) hcl hz
  have hslab : ∀ x ∈ closure (e '' tube), (WithLp.ofLp (geo.chart x.q)).1 ≤ δ ∧
      0 < (WithLp.ofLp (geo.chart.linearIsometryEquiv x.p)).1 := by
    intro x hx
    rw [← e.image_closure] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    rw [hq1coord, hp1coord]
    exact ⟨hqle z hz, (hpos z hz).1⟩
  have hzcont : ContinuousOn (fun x => w x - M - B₁ x - B₂ x) {x : Phase d |
      (WithLp.ofLp (geo.chart x.q)).1 ∈ Ioo 0 (min δ₀ force.positive.controls.a₁)} :=
    (((hw.continuousOn.sub continuousOn_const).sub hlB.continuousOn).sub hpB.continuousOn)
  have hf : GKEK.LocallyMemLpOn volume (e '' tube) (fun x =>
      (-GKEK.generator U γ ε (fun w : ℝ × Phase d => B₁ w.2) (0, x)) +
        (-GKEK.generator U γ ε (fun w : ℝ × Phase d => B₂ w.2) (0, x))) :=
    fun K hK hKΩ => (hlMem K hK (hKΩ.trans hΩV)).add (hpMem K hK (hKΩ.trans hΩV))
  have hmp' := he_mp.restrict_image_emb e.measurableEmbedding tube
  have hfnn : ∀ᵐ x ∂(volume.restrict (e '' tube)), 0 ≤
      (-GKEK.generator U γ ε (fun w : ℝ × Phase d => B₁ w.2) (0, x)) +
        (-GKEK.generator U γ ε (fun w : ℝ × Phase d => B₂ w.2) (0, x)) := by
    have h1 : ∀ᵐ z ∂(volume.restrict tube), 0 ≤
        (-GKEK.generator U γ ε (fun w : ℝ × Phase d => B₁ w.2) (0, e z)) +
          (-GKEK.generator U γ ε (fun w : ℝ × Phase d => B₂ w.2) (0, e z)) := by
      filter_upwards [hparAE, hperpAE] with z h1 h2
      rw [hchartPt] at h1 h2
      have e1 : GKEK.generator U γ ε (fun w : ℝ × Phase d => B₁ w.2) (0, e z) ≤ 0 := h1
      have e2 : GKEK.generator U γ ε (fun w : ℝ × Phase d => B₂ w.2) (0, e z) ≤ 0 := h2
      linarith [e1, e2]
    have h2 := (e.measurableEmbedding.ae_map_iff (μ := volume.restrict tube)
      (p := fun x => 0 ≤ (-GKEK.generator U γ ε (fun w : ℝ × Phase d => B₁ w.2) (0, x)) +
        (-GKEK.generator U γ ε (fun w : ℝ × Phase d => B₂ w.2) (0, x)))).2 h1
    rwa [hmp'.map_eq] at h2
  have hbd : ∀ x ∈ frontier (e '' tube), 0 < (WithLp.ofLp (geo.chart x.q)).1 →
      (fun x => w x - M - B₁ x - B₂ x) x ≤ 0 := by
    intro x hx hq
    rw [← e.image_frontier] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    have hzcl : z ∈ closure tube := frontier_subset_closure hz
    change w (e z) - M - B₁ (e z) - B₂ (e z) ≤ 0
    rw [hB1eq, hB2eq]
    have hw1 := (hwrange (e z)).2
    have hn1 := hBparNN z hzcl
    have hn2 := hBperpNN z hzcl
    rw [hq1coord] at hq
    rcases hfront z hz with h | h | h | h
    · have := hBparFace z hzcl h
      linarith
    · have := hBperpFace z hzcl h
      linarith
    · exact absurd h hq.ne'
    · have := hM z hzcl h
      rw [hchartPt] at this
      linarith
  have hz0 := cuspCompareOnTruncatedSlab hU geo.chart hγ hε hδR hΩopen hcompΩ hΩpos hslab
    hzGrad hzcont hzEq hf hfnn hbd
  have hintube : ∀ z ∈ tube, w (chartPt z) ≤ M + Bpar z + Bperp z := by
    intro z hz
    have := hz0 (e z) ⟨z, hz, rfl⟩
    change w (e z) - M - B₁ (e z) - B₂ (e z) ≤ 0 at this
    rw [hB1eq, hB2eq] at this
    rw [hchartPt]
    linarith
  have hqnn : ∀ z ∈ closure tube, 0 ≤ (WithLp.ofLp z.1).1 := by
    intro z hz
    have hcl : IsClosed {z : Chart (d - 1) × Chart (d - 1) | 0 ≤ (WithLp.ofLp z.1).1} :=
      isClosed_le continuous_const
        (continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 ℝ _).comp continuous_fst))
    exact closure_minimal (fun z (hz : z ∈ tube) => hz.1.le) hcl hz
  have hsubIcc : closure tube ⊆ {z : Chart (d - 1) × Chart (d - 1) |
      (WithLp.ofLp z.1).1 ∈ Icc 0 δ} := fun z hz => ⟨hqnn z hz, hqle z hz⟩
  have hEIcc : ContinuousOn Ebar (Icc 0 δ) := fun t ht =>
    (hcurve t ⟨ht.1, ht.2.trans hδδ₀.le⟩).continuousAt.continuousWithinAt
  have hBparC : ContinuousOn Bpar (closure tube) :=
    (cuspLongitudinalBarrierContinuousOn (d := d) force.positive.controls hfcont
      geo.unstable_nonneg hCpar hε hθ hK0 hδ hδa hEIcc).mono hsubIcc
  have hBperpC : ContinuousOn Bperp (closure tube) :=
    (cuspTransverseBarrierContinuousOn (d := d) force.positive.controls hfcont
      geo.unstable_nonneg hWLL.continuous (C := Cperp) hε hK0 hδ hδa).mono hsubIcc
  have hwc : Continuous (fun z => w (chartPt z)) := by
    rw [hchartPt]
    exact hw.comp e.continuous
  intro z hz
  exact le_on_closure (f := fun z => w (chartPt z)) (g := fun z => M + Bpar z + Bperp z)
    hintube hwc.continuousOn ((continuousOn_const.add hBparC).add hBperpC) hz


/-- The reflected limit step in the proof of Proposition (sh:prop:branches): chart points of the
reflected chart are the reflected chart points of the original chart. -/
theorem cuspReflectedChartPhase {d : ℕ} (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (q₁ : ℝ) (y : EuclideanSpace ℝ (Fin (d - 1))) (p₁ : ℝ) (p' : EuclideanSpace ℝ (Fin (d - 1))) :
    cuspChartPhase (cuspReflectedChart Ψ) q₁ y p₁ p' = cuspChartPhase Ψ (-q₁) y (-p₁) p' := by
  have hq : (cuspReflectedChart Ψ).symm (WithLp.toLp 2 (q₁, y)) = Ψ.symm (WithLp.toLp 2 (-q₁, y)) :=
    cuspReflectedChart_symm Ψ q₁ y
  have hp : (cuspReflectedChart Ψ).linearIsometryEquiv.symm (WithLp.toLp 2 (p₁, p')) =
      Ψ.linearIsometryEquiv.symm (WithLp.toLp 2 (-p₁, p')) := by
    have h : (cuspReflectedChartFirst (m := d - 1)).symm (WithLp.toLp 2 (p₁, p')) =
        WithLp.toLp 2 (-p₁, p') := by
      rw [LinearIsometryEquiv.symm_apply_eq]
      simp [cuspReflectedChartFirst]
    change Ψ.linearIsometryEquiv.symm ((cuspReflectedChartFirst (m := d - 1)).symm
      (WithLp.toLp 2 (p₁, p'))) = _
    rw [h]
  unfold cuspChartPhase
  rw [hq, hp]

/-- The reflected limit step in the proof of Proposition (sh:prop:branches): the reflection fixes
the saddle plane, so the plane energy `Q` is unchanged. -/
theorem cuspReflectedPlaneEnergy {d : ℕ} (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (U : Pos d → ℝ) (H : ℝ) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) :
    (cuspPlaneData (cuspReflectedChart Ψ) U H (fun s => g (-s)) G).energy =
      (cuspPlaneData Ψ U H g G).energy := by
  funext y v
  simp only [cuspPlaneData, cuspRemainder, cuspReflectedChart_symm, neg_zero]

/-- Copied from the private `cuspExitProfileActionPos` of the exit flatness step in the proof of
Proposition (sh:prop:branches), with the extra conclusion `0 < f δ`. -/
theorem cuspReflProfileActionPos {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1} {U : Pos d → ℝ}
    {qa qb : Pos d} {geo : CuspGeometrySeparation hd U qa qb}
    (hsharp : Filter.Tendsto (fun t : ℝ => geo.unstable t / t ^ 2)
      (nhdsWithin 0 (Ioi 0)) atTop) {δ : ℝ} (hδ : 0 < δ) :
    0 < cuspProfileAction geo.unstable δ ∧ 0 < geo.unstable δ := by
  have hevent : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
      1 < geo.unstable t / t ^ 2 :=
    hsharp.eventually (Ioi_mem_atTop 1)
  have hδmem : Ioo (0 : ℝ) δ ∈ nhdsWithin 0 (Ioi 0) := by
    refine mem_nhdsWithin.2 ⟨Iio δ, isOpen_Iio, hδ, ?_⟩
    intro t ht
    exact ⟨ht.2, ht.1⟩
  obtain ⟨t, ht⟩ := Filter.nonempty_of_mem (Filter.inter_mem hevent hδmem)
  have htpos : 0 < t := ht.2.1
  have htlt : t < δ := ht.2.2
  have hft : 0 < geo.unstable t := by
    have hratio := ht.1
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos htpos
    have hmul : t ^ 2 < geo.unstable t := (one_lt_div ht2).1 hratio
    linarith
  have hfcont : Continuous geo.unstable :=
    continuousOn_univ.mp (geo.unstable_convex.continuousOn isOpen_univ)
  have hfsqrtcont : Continuous (fun s : ℝ => Real.sqrt (geo.unstable s)) :=
    Real.continuous_sqrt.comp hfcont
  let μ := volume.restrict (Icc (0 : ℝ) δ)
  have hfi : Integrable (fun s : ℝ => Real.sqrt (geo.unstable s)) μ := by
    change IntegrableOn (fun s : ℝ => Real.sqrt (geo.unstable s)) (Icc 0 δ) volume
    exact hfsqrtcont.continuousOn.integrableOn_compact isCompact_Icc
  have hposOn : ∀ s, t < s → 0 < geo.unstable s := by
    intro s hs
    have hspos : 0 < s := lt_trans htpos hs
    have hts : t / s ≤ 1 := (div_le_one hspos).2 (le_of_lt hs)
    have hxs : s ∈ (Set.univ : Set ℝ) := Set.mem_univ s
    have hy0 : (0 : ℝ) ∈ (Set.univ : Set ℝ) := Set.mem_univ 0
    have hwa : 0 ≤ t / s := div_nonneg (le_of_lt htpos) (le_of_lt hspos)
    have hwb : 0 ≤ 1 - t / s := sub_nonneg.mpr hts
    have hab : t / s + (1 - t / s) = 1 := by ring
    have hconv := geo.unstable_convex.2 hxs hy0 hwa hwb hab
    simp only [smul_eq_mul] at hconv
    have hinterp : t / s * s + (1 - t / s) * 0 = t := by
      field_simp [ne_of_gt hspos]
      ring
    rw [hinterp, geo.unstable_zero, mul_zero, add_zero] at hconv
    have hmult : 0 < t / s := div_pos htpos hspos
    by_contra hnot
    have hle : geo.unstable s ≤ 0 := le_of_not_gt hnot
    have hnonneg := geo.unstable_nonneg s
    have hs0 : geo.unstable s = 0 := le_antisymm hle hnonneg
    rw [hs0, mul_zero] at hconv
    linarith
  have hsub : Ioo t δ ⊆ Function.support (fun s : ℝ => Real.sqrt (geo.unstable s)) := by
    intro s hs
    simp only [Function.mem_support, ne_eq]
    exact (Real.sqrt_pos.2 (hposOn s hs.1)).ne'
  have hmeasure : 0 < μ (Function.support (fun s : ℝ => Real.sqrt (geo.unstable s))) := by
    have hmeasureIoo : 0 < μ (Ioo t δ) := by
      rw [Measure.restrict_apply measurableSet_Ioo]
      have hIoo_sub : Ioo t δ ⊆ Icc 0 δ := by
        intro s hs
        exact ⟨le_of_lt (lt_trans htpos hs.1), le_of_lt hs.2⟩
      rw [inter_eq_left.mpr hIoo_sub]
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    exact lt_of_lt_of_le hmeasureIoo (measure_mono hsub)
  have hintegral : 0 < ∫ s : ℝ, Real.sqrt (geo.unstable s) ∂μ :=
    (integral_pos_iff_support_of_nonneg (fun _ => Real.sqrt_nonneg _) hfi).2 hmeasure
  refine ⟨?_, hposOn δ htlt⟩
  change 0 < ∫ s in Icc (0 : ℝ) δ, Real.sqrt (geo.unstable s) ∂volume
  exact hintegral


set_option hygiene false in
/-- The reflected limit step in the proof of Proposition (sh:prop:branches): adapts the
`K`-calibration output of `cuspTubeGeometry` to the calibration hypotheses of the exit and barrier
lemmas (shrink `εδ` so that `ε ≤ f δ` is a uniform bound). -/
macro "cuspCalibAdapt" : tactic => `(tactic| (
    obtain ⟨δK, hδK, hδKle, hδ⟩ := hKcal K hK
    refine ⟨δK, hδK, hδKle, ?_⟩
    intro δ hδmem
    obtain ⟨εδ, hεδ, hεdata⟩ := hδ δ hδmem
    let εsmall : ℝ := min ε₀ εδ / 2
    have hminpos : 0 < min ε₀ εδ := lt_min hε₀ hεδ
    have hεsmallpos : 0 < εsmall := by dsimp [εsmall]; positivity
    have hεsmalllt : εsmall < min ε₀ εδ := by
      dsimp [εsmall]
      nlinarith [hminpos]
    have hεsmallle : εsmall ≤ min ε₀ εδ := le_of_lt hεsmalllt
    have hεsmallleεδ : εsmall ≤ εδ := le_trans hεsmallle (min_le_right ε₀ εδ)
    have hεsmallmem : εsmall ∈ Ioo 0 (min ε₀ εδ) := ⟨hεsmallpos, hεsmalllt⟩
    obtain ⟨hεf, _⟩ := hεdata εsmall hεsmallmem
    refine ⟨εsmall, hεsmallpos, hεf, ?_⟩
    intro ε hε
    have hεsource : ε ∈ Ioo 0 (min ε₀ εδ) := by
      refine ⟨hε.1, ?_⟩
      exact lt_of_lt_of_le hε.2 (min_le_min le_rfl hεsmallleεδ)
    obtain ⟨_, hbody⟩ := hεdata ε hεsource
    obtain ⟨_, _, hthetaSmall, _, _, _, _, _, _, _, _, _, _, _, _, hExitBoundary⟩ := hbody
    exact ⟨hthetaSmall, hExitBoundary⟩))

/-- The reflected limit step in the proof of Proposition (sh:prop:branches): the uniform limit of
the negative branch supremum, assuming (i) the weak gradient and homogeneous weak equation of
`1 - h_ε` for `U` off `A ∪ B` and (ii) the comparison principle `CuspTubeComparisonStatement` for
the reflected geometry. It combines the reflected tube (`cuspTubeGeometry`), the barrier
constructions, the exit estimate and `cuspExitFlatness` for the swapped terminals,
`cuspLeftFlatnessFromSwapped`, `cuspLeftExitSmall`, the entrance limits
`cuspLongitudinalEntranceLimit` and `cuspTransverseEntranceBound`, and `cuspBranchLimitExtraction`.
-/
theorem cuspReflectedSectionLimit_of_comparison {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ) (qa qb : Pos d)
    (geo : CuspGeometrySeparation hd U qa qb) (hsharp : CuspSharpProfile geo.unstable)
    (hstand : GKEK.Standing U qa qb) (lam : ℝ) (hlam : lam < geo.height)
    (A B : Set (Phase d)) (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (hlevel : GKEK.IsLevel U qa qb lam) (hAB : Disjoint A B) (γ : ℝ) (hγ : 0 < γ)
    (force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable geo.transverse
      (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y))
    (hrange : ∀ ε : ℝ, 0 < ε → ∀ x, 0 ≤ GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x ∧
      GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x ≤ 1)
    (hcont : ∀ ε : ℝ, 0 < ε → Continuous (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B))
    (hSel : ∀ ε : ℝ, 0 < ε → ∃ G, GKEK.HasWeakMomentumGradientOn Set.univ
        (fun x => 1 - GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x) G ∧
      GKEK.WeakNegativeGeneratorEquationOn .forward (A ∪ B)ᶜ U γ ε
        (fun x => 1 - GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x) 0)
    (hC : CuspTubeComparisonStatement U (cuspReflectedGeometry geo) (cuspReflectedForce geo force)
      B A γ) :
    ∀ P T : ℝ, 0 < P → 0 ≤ T →
      Tendsto (fun ε => cuspNegativeBranchSup geo.chart
        (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B)
        {y | geo.transverse y < geo.saddleRadius}
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy ε P T)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  intro P T hP hT
  classical
  have hstandR := cuspReflectedStanding hstand
  have hsharpR := cuspReflectedSharp geo hsharp
  have hlevelR := cuspReflectedIsLevel hlevel
  have hd1 : 1 ≤ d := by
    by_contra h
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos (by omega)
    subst d
    exact hstand.ne (Subsingleton.elim _ _)
  obtain ⟨δ₀, c₀, C₀, ε₀, c₂, θs, Ebar, hδ₀, hc₀, hC₀, hc₀C₀, hε₀, hc₂, hθs, hθs₂, hcurve,
    hspeed, hwidth, hexit, hKcal⟩ :=
    cuspTubeGeometry hd U qb qa (cuspReflectedGeometry geo) hstandR lam hlam hlevelR B A hB hA
      hAB.symm (cuspReflectedForce geo force) hsharpR γ P hγ hP
  have hLong := cuspLongitudinalBarrierConstruction hd U qb qa (cuspReflectedGeometry geo)
    hstandR hsharpR (cuspReflectedForce geo force) lam γ P hlam hlevelR B A hB hA hAB.symm hγ hP
    δ₀ c₀ C₀ ε₀ c₂ θs Ebar hδ₀ hc₀ hC₀ hε₀ hc₂ hθs hcurve hspeed hwidth
    ⟨hθs₂, hexit, fun K hK => ?calLong⟩
  case calLong => cuspCalibAdapt
  obtain ⟨Cpar, hCpar, hpar⟩ := hLong
  obtain ⟨Cperp, hCperp, hperp⟩ := cuspTransverseBarrierSuperSolution hd U qb qa
    (cuspReflectedGeometry geo) hstandR (cuspReflectedForce geo force) γ c₀ C₀ hγ hc₀ hC₀
  have hExitFull := cuspExitEstimate hd U qb qa (cuspReflectedGeometry geo)
    hstandR hsharpR (cuspReflectedForce geo force) lam hlam hlevelR B A hB hA hAB.symm γ P hγ hP
    δ₀ c₀ C₀ ε₀ c₂ θs Ebar hδ₀ hc₀ hC₀ hε₀ hc₂ hθs hcurve hspeed hwidth
    ⟨hθs₂, hexit, fun K hK => ?calExit⟩
  case calExit => cuspCalibAdapt
  obtain ⟨Cexit, hCexit, hExitK⟩ := hExitFull
  have hFlat := cuspExitFlatness hd U qb qa (cuspReflectedGeometry geo) hstandR hsharpR
    (cuspReflectedForce geo force) lam hlam hlevelR B A hB hA hAB.symm γ P hγ hP δ₀ c₀ C₀ ε₀ c₂
    θs Ebar hδ₀ hc₀ hC₀ hε₀ hc₂ hθs hcurve hspeed hwidth
    ⟨hθs₂, hexit, fun K hK => ?calFlat⟩ ⟨Cexit, hCexit, hExitK⟩
  case calFlat => cuspCalibAdapt
  -- entrance estimates of the equation (sh:eq:long-limit) and equation (sh:eq:trans-start)
  have hspeed' : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc 0 δ₀,
      c₀ * (ε + (cuspReflectedGeometry geo).unstable t) ≤
        2 * (Ebar ε t + (cuspReflectedGeometry geo).unstable t) ∧
      2 * (Ebar ε t + (cuspReflectedGeometry geo).unstable t) ≤
        C₀ * (ε + (cuspReflectedGeometry geo).unstable t) ∧
      0 < Real.sqrt (2 * (Ebar ε t + (cuspReflectedGeometry geo).unstable t)) := by
    intro ε hε t ht
    obtain ⟨h1, h2⟩ := hspeed ε hε t ht
    refine ⟨h1, h2, Real.sqrt_pos.2 ?_⟩
    have : 0 < c₀ * (ε + (cuspReflectedGeometry geo).unstable t) :=
      mul_pos hc₀ (add_pos_of_pos_of_nonneg hε.1 ((cuspReflectedGeometry geo).unstable_nonneg t))
    linarith
  obtain ⟨-, hlongLim⟩ := cuspLongitudinalEntranceLimit
    (cuspReflectedGeometry geo).transverseDomain (cuspReflectedGeometry geo).transverse
    (fun s y => cuspMixedRemainder (cuspReflectedGeometry geo).chart U
        (cuspReflectedGeometry geo).height (cuspReflectedGeometry geo).unstable
        (cuspReflectedGeometry geo).transverse s y)
    (cuspReflectedGeometry geo).unstable (cuspReflectedGeometry geo).unstable_convex
    (cuspReflectedGeometry geo).unstable_nonneg (cuspReflectedGeometry geo).unstable_zero hsharpR
    (cuspReflectedForce geo force).positive P γ δ₀ c₀ C₀ ε₀ θs Cpar hP hγ hδ₀ hc₀ hC₀ hε₀ hθs
    hCpar Ebar hcurve hspeed'
  have ha₁ := (cuspReflectedForce geo force).positive.controls.a₁_pos
  obtain ⟨hIlim, hperpEntrance⟩ := cuspTransverseEntranceBound
    (cuspReflectedGeometry geo).transverseDomain (cuspReflectedGeometry geo).transverse
    (cuspPlaneData (cuspReflectedGeometry geo).chart U (cuspReflectedGeometry geo).height
      (cuspReflectedGeometry geo).unstable (cuspReflectedGeometry geo).transverse).potential
    (cuspReflectedGeometry geo).unstable (cuspReflectedGeometry geo).unstable_convex
    (cuspReflectedGeometry geo).unstable_nonneg (cuspReflectedGeometry geo).unstable_zero hsharpR
    (fun s y => cuspMixedRemainder (cuspReflectedGeometry geo).chart U
        (cuspReflectedGeometry geo).height (cuspReflectedGeometry geo).unstable
        (cuspReflectedGeometry geo).transverse s y)
    (cuspReflectedForce geo force).positive
    (δ₁ := (cuspReflectedForce geo force).positive.controls.a₁ / 2) (by positivity) (by linarith)
  have hs : ∀ ε : ℝ, 0 < ε → 0 ≤ cuspNegativeBranchSup geo.chart
      (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B)
      {y | geo.transverse y < geo.saddleRadius}
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy ε P T := by
    intro ε hε
    unfold cuspNegativeBranchSup
    apply Real.sSup_nonneg
    rintro y ⟨z, -, rfl⟩
    have := hrange ε hε (cuspChartPhase geo.chart 0 z.1 (-Real.sqrt ε * P) z.2)
    linarith [this.2]
  refine cuspBranchLimitExtraction (a₁ := (cuspReflectedForce geo force).positive.controls.a₁)
    (T := T) (Cperp := Cperp) hCperp _ hs
    (fun K ε δ => cuspLongitudinalBarrier (cuspReflectedGeometry geo).unstable
      (cuspReflectedForce geo force).positive.controls.F
      (cuspReflectedForce geo force).positive.controls.k Cpar
      (cuspReflectedForce geo force).positive.controls.C_R
      (cuspReflectedForce geo force).positive.controls.b ε
      (θs * γ * cuspProfileAction (cuspReflectedGeometry geo).unstable δ /
        (cuspReflectedGeometry geo).unstable δ) K δ (Ebar ε) 0 (Real.sqrt ε * P))
    hlongLim
    (fun ε δ => ∫ t in Ioc 0 δ,
      (ε + (cuspReflectedForce geo force).positive.controls.J t ^ 2) /
        (Real.sqrt (ε + (cuspReflectedGeometry geo).unstable t) *
          (ε + (cuspReflectedForce geo force).positive.controls.k t)) ∂volume)
    hIlim ?_
  intro K hK hTK
  obtain ⟨δ1, hδ1, hδ1le, hδ1ε⟩ := hKcal K hK
  obtain ⟨δ2, hδ2, hδ2le, hδ2ε⟩ := hpar K hK
  obtain ⟨δ3, hδ3, hδ3le, hδ3ε⟩ := hFlat K hK
  refine ⟨min (min δ1 δ2) δ3, lt_min (lt_min hδ1 hδ2) hδ3, ?_, ?_⟩
  · exact le_trans (min_le_left _ _)
      (le_trans (min_le_left _ _) (le_trans hδ1le (min_le_right _ _)))
  intro δ hδ
  have hδ1' : δ ∈ Ioo 0 δ1 :=
    ⟨hδ.1, lt_of_lt_of_le hδ.2 (le_trans (min_le_left _ _) (min_le_left _ _))⟩
  have hδ2' : δ ∈ Ioo 0 δ2 :=
    ⟨hδ.1, lt_of_lt_of_le hδ.2 (le_trans (min_le_left _ _) (min_le_right _ _))⟩
  have hδ3' : δ ∈ Ioo 0 δ3 := ⟨hδ.1, lt_of_lt_of_le hδ.2 (min_le_right _ _)⟩
  have hδa : δ < (cuspReflectedForce geo force).positive.controls.a₁ :=
    lt_of_lt_of_le hδ.2 (le_trans (min_le_left _ _) (le_trans (min_le_left _ _)
      (le_trans hδ1le (min_le_right _ _))))
  have hδδ₀ : δ ≤ δ₀ :=
    le_trans hδ.2.le (le_trans (min_le_left _ _) (le_trans (min_le_left _ _)
      (le_trans hδ1le (min_le_left _ _))))
  obtain ⟨hDpos, hfpos⟩ := cuspReflProfileActionPos hsharpR hδ.1
  have hθpos : 0 < θs * γ * cuspProfileAction (cuspReflectedGeometry geo).unstable δ /
      (cuspReflectedGeometry geo).unstable δ := by positivity
  obtain ⟨εa, hεa, hεaP⟩ := hδ1ε δ hδ1'
  obtain ⟨εb, hεb, hεbf, hεbP⟩ := hδ2ε δ hδ2'
  obtain ⟨εc, Kδ, levelδ, hεc, hεcle, hKc, hKne, hKdisj, hKgeom, hmaxlevel, hlevelheight,
    hIsLevel, hKbelow, hcert, hsel⟩ := hδ3ε δ hδ3'
  obtain ⟨hKWb, Va, Vta, Vb, Vtb, hVaO, hVtaO, hVbO, hVtbO, hVaB, hVtaB, hVbB, hVtbB, hAVta,
    hBVtb, hKVb, hclVaVta, hclVbVtb, hclVtaWa, hclVtbWb, hVtaBelow, hVtbBelow, lam₀, hlam₀eq,
    hlam₀, lift, hliftS, hliftC, hliftR, hliftVta, hliftVtb, hliftKa, hliftKb, Klift, hKliftC,
    hKliftH, hKliftD, hrestcert⟩ := hcert
  obtain ⟨hexitAll, -⟩ := hrestcert
  obtain ⟨Cc, hCc, εF, hεF, hFl⟩ := cuspLeftFlatnessFromSwapped hd1 U qa qb hstand γ lam levelδ
    lam₀ hγ (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hmaxlevel))
    (cuspReflectedIsLevel hIsLevel) A B hA hB hAB Vb Vtb Va Vta ⟨hVbO, hVbB, hclVbVtb⟩
    ⟨hVaO, hVaB, hclVaVta⟩ ⟨hVtbO, hVtbB⟩ ⟨hVtaO, hVtaB⟩ hBVtb hAVta hclVtbWb hclVtaWa
    ⟨hlam₀eq, hlam₀⟩ ((levelδ - lam₀) / 4) (by linarith) (by linarith)
  have hMlim := cuspLeftExitSmall U γ A B Vb Va Kδ hrange hKne hKVb ((levelδ - lam₀) / 4) Cc εF
    (by linarith) (fun ε hε hεF' => hFl ε hε hεF')
  refine ⟨min (min ε₀ εa) (min (min ε₀ εb) (min (min ε₀ εc) εF)),
    lt_min (lt_min hε₀ hεa) (lt_min (lt_min hε₀ hεb) (lt_min (lt_min hε₀ hεc) hεF)),
    fun ε => sSup ((fun x => 1 - GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x) '' Kδ),
    hMlim.mono_left (nhdsWithin_mono 0 (Ioo_subset_Ioo_right
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))), ?_⟩
  intro ε hε
  have hε0 : 0 < ε := hε.1
  have hεa' : ε ∈ Ioo 0 (min ε₀ εa) := ⟨hε0, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
  have hεb' : ε ∈ Ioo 0 (min ε₀ εb) :=
    ⟨hε0, lt_of_lt_of_le hε.2 (le_trans (min_le_right _ _) (min_le_left _ _))⟩
  have hεc' : ε ∈ Ioo 0 (min ε₀ εc) :=
    ⟨hε0, lt_of_lt_of_le hε.2
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))⟩
  have hεε₀ : ε ∈ Ioo 0 ε₀ := ⟨hε0, lt_of_lt_of_le hεa'.2 (min_le_left _ _)⟩
  obtain ⟨hεaf, hbodyA⟩ := hεaP ε hεa'
  obtain ⟨hcompA, -, hθcA, -, -, -, -, -, -, -, -, havoidA, -, hfrontA, hentA, -⟩ := hbodyA
  obtain ⟨hθcB, hcompB, h7B, -, -, hprojB, hYdomB, hspeedB, havoidB, hnonnegB, hfaceB, hentB,
    haeB⟩ := hεbP ε hεb'
  obtain ⟨-, -, -, hexitSub, -⟩ := hexitAll ε hεc'
  have hEbar : ∀ t ∈ Icc 0 δ,
      c₀ * (ε + (cuspReflectedGeometry geo).unstable t) ≤
        2 * (Ebar ε t + (cuspReflectedGeometry geo).unstable t) ∧
      2 * (Ebar ε t + (cuspReflectedGeometry geo).unstable t) ≤
        C₀ * (ε + (cuspReflectedGeometry geo).unstable t) := fun t ht =>
    hspeed ε hεε₀ t ⟨ht.1, le_trans ht.2 hδδ₀⟩
  have hEbar' := hspeed ε hεε₀
  have hcurve' : ∀ t ∈ Icc 0 δ₀, HasDerivAt (Ebar ε)
      (γ * (ε / Real.sqrt (2 * (Ebar ε t + (cuspReflectedGeometry geo).unstable t)) -
        Real.sqrt (2 * (Ebar ε t + (cuspReflectedGeometry geo).unstable t)))) t := fun t ht =>
    (hcurve ε hεε₀).2 t ht
  obtain ⟨hnonnegC, hfaceC, haeC⟩ := hperp ε K δ
    (θs * γ * cuspProfileAction (cuspReflectedGeometry geo).unstable δ /
      (cuspReflectedGeometry geo).unstable δ) hε0 hK hδ.1 hδa hθpos hθcA (Ebar ε) hEbar
  obtain ⟨G, hG, hGeq⟩ := hSel ε hε0
  have hbddK : BddAbove ((fun x => 1 - GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x)
      '' Kδ) := ⟨1, by
    rintro y ⟨x, -, rfl⟩
    linarith [(hrange ε hε0 x).1]⟩
  have hδδ₀' : δ < δ₀ :=
    lt_of_lt_of_le hδ.2 (le_trans (min_le_left _ _) (le_trans (min_le_left _ _)
      (le_trans hδ1le (min_le_left _ _))))
  have hcmp := hC hγ ε K δ δ₀ _ Cpar Cperp c₀ C₀ (Ebar ε) hε0 hK hδ.1 hδδ₀' hδa hθpos hCpar hc₀
    hC₀ hcurve' hEbar' hcompA hspeedB havoidA hfrontA hnonnegB hfaceB haeB hnonnegC hfaceC haeC
    (fun x => 1 - GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x)
    (continuous_const.sub (hcont ε hε0)) (fun x => ⟨by linarith [(hrange ε hε0 x).2],
      by linarith [(hrange ε hε0 x).1]⟩) ⟨G, hG⟩ (by rw [Set.union_comm]; exact hGeq)
    (sSup ((fun x => 1 - GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x) '' Kδ))
    (by
      obtain ⟨x, hx⟩ := hKne
      exact le_trans (by linarith [(hrange ε hε0 x).2])
        (le_csSup hbddK (mem_image_of_mem _ hx)))
    (fun z hz hz1 => le_csSup hbddK (mem_image_of_mem _
      (hexitSub (mem_image_of_mem _ ⟨hz, hz1⟩))))
  beta_reduce
  unfold cuspNegativeBranchSup
  by_cases hne : ((fun z : EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1)) =>
      1 - GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
        (cuspChartPhase geo.chart 0 z.1 (-Real.sqrt ε * P) z.2)) ''
      {z | z.1 ∈ {y | geo.transverse y < geo.saddleRadius} ∧
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy z.1 z.2 ≤
          T * ε}).Nonempty
  · refine le_trans ?_ (le_max_right _ _)
    apply csSup_le hne
    rintro y ⟨⟨y', v⟩, ⟨hy', hQ⟩, rfl⟩
    have hpt : cuspChartPhase geo.chart 0 y' (-Real.sqrt ε * P) v =
        cuspChartPhase (cuspReflectedGeometry geo).chart 0 y' (Real.sqrt ε * P) v := by
      change _ = cuspChartPhase (cuspReflectedChart geo.chart) 0 y' (Real.sqrt ε * P) v
      rw [cuspReflectedChartPhase, neg_zero, neg_mul]
    have hQ' : (cuspPlaneData (cuspReflectedGeometry geo).chart U
        (cuspReflectedGeometry geo).height (cuspReflectedGeometry geo).unstable
        (cuspReflectedGeometry geo).transverse).energy y' v ≤ T * ε := by
      have := cuspReflectedPlaneEnergy geo.chart U geo.height geo.unstable geo.transverse
      change (cuspPlaneData (cuspReflectedChart geo.chart) U geo.height
        (fun s => geo.unstable (-s)) geo.transverse).energy y' v ≤ _
      rw [this]
      exact hQ
    obtain ⟨z, hz, hzy, hzv, hzq, hzp⟩ := hentA T hT hTK y' v hy' hQ'
    have hw := hcmp z hz
    have hBperp := hperpEntrance ε δ K Cperp T hε0 hδ.1 hδa (by linarith) hT y' v hQ'
    simp only [hzq, hzp, hzy, hzv] at hw
    beta_reduce
    rw [hpt]
    linarith [hw, hBperp]
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]
    exact le_max_left _ _


/-- The reflected limit step in the proof of Proposition (sh:prop:branches): the full target
statement, conditional on the two remaining inputs: the weak gradient and homogeneous weak equation
of the complement `1 - h_ε` for the potential `U` off `A ∪ B` (`hSel`), and the comparison principle
on the reflected tube (`hC`). Discharging `hSel` and `hC` turns this into
`GKEK.Internal.Cusp.cuspReflectedBranchLimit`. -/
theorem cuspReflectedBranchLimit_of_comparison {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ) (qa qb : Pos d)
    (geo : CuspGeometrySeparation hd U qa qb) (hsharp : CuspSharpProfile geo.unstable)
    (hstand : GKEK.Standing U qa qb) (lam : ℝ) (hlam : lam < geo.height)
    (A B : Set (Phase d)) (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (hlevel : GKEK.IsLevel U qa qb lam) (hAB : Disjoint A B) (γ : ℝ) (hγ : 0 < γ)
    (force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable geo.transverse
      (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y))
    (hSel : ∀ ε : ℝ, 0 < ε → ∃ G, GKEK.HasWeakMomentumGradientOn Set.univ
        (fun x => 1 - GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x) G ∧
      GKEK.WeakNegativeGeneratorEquationOn .forward (A ∪ B)ᶜ U γ ε
        (fun x => 1 - GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x) 0)
    (hC : CuspTubeComparisonStatement U (cuspReflectedGeometry geo) (cuspReflectedForce geo force)
      B A γ) :
    let flipQ := fun q : Pos d => geo.chart.symm (WithLp.toLp 2
      (-((WithLp.ofLp (geo.chart q)).1), (WithLp.ofLp (geo.chart q)).2))
    let flipP := fun p : Pos d => geo.chart.linearIsometryEquiv.symm (WithLp.toLp 2
      (-((WithLp.ofLp (geo.chart.linearIsometryEquiv p)).1),
        (WithLp.ofLp (geo.chart.linearIsometryEquiv p)).2))
    let S := fun x : Phase d => Phase.mk (flipQ x.q) (flipP x.p)
    let h : ℝ → Phase d → ℝ := fun ε => GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
    let hleft : ℝ → Phase d → ℝ := fun ε x => 1 - h ε (S x)
    (∀ ε, 0 < ε → Continuous (h ε) ∧ (∀ x, 0 ≤ h ε x ∧ h ε x ≤ 1) ∧ Continuous (hleft ε) ∧
        (∀ x, 0 ≤ hleft ε x ∧ hleft ε x ≤ 1)) ∧
      ∀ P T : ℝ, 0 < P → 0 ≤ T →
        (∀ ε, 0 < ε → ∀ y p',
          hleft ε (cuspChartPhase geo.chart 0 y (Real.sqrt ε * P) p') =
            1 - h ε (cuspChartPhase geo.chart 0 y (-Real.sqrt ε * P) p')) ∧
        Tendsto (fun ε => cuspNegativeBranchSup geo.chart (h ε)
          {y | geo.transverse y < geo.saddleRadius}
          (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy ε P T)
          (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  intro flipQ flipP S h hleft
  obtain ⟨hglob, hsecid⟩ :=
    cuspReflectedBranchBasics hd U qa qb geo hstand lam hlam A B hA hB hlevel hAB γ hγ
  refine ⟨hglob, fun P T hP hT => ⟨fun ε hε => hsecid P ε hε, ?_⟩⟩
  exact cuspReflectedSectionLimit_of_comparison hd U qa qb geo hsharp hstand lam hlam A B hA hB
    hlevel hAB γ hγ force (fun ε hε x => (hglob ε hε).2.1 x) (fun ε hε => (hglob ε hε).1) hSel hC
    P T hP hT

/-- The reflected limit step in the proof of Proposition (sh:prop:branches): negation of a weak
momentum gradient. -/
theorem cuspReflNegWeakGradient {d : ℕ} {D : Set (Phase d)} {u : Phase d → ℝ}
    {G : Phase d → Pos d}
    (h : GKEK.HasWeakMomentumGradientOn D u G) :
    GKEK.HasWeakMomentumGradientOn D (fun x => -u x) (fun x => -G x) := by
  obtain ⟨hD, hGm, hu, hGl, hibp⟩ := h
  refine ⟨hD, hGm.neg, ?_, ?_, ?_⟩
  · intro K hK hKD
    exact (hu K hK hKD).neg
  · intro K hK hKD
    exact (hGl K hK hKD).neg
  · intro φ hφ hφD i
    have := hibp φ hφ hφD i
    simp only [neg_mul, integral_neg, WithLp.ofLp_neg, Pi.neg_apply, neg_neg]
    rw [this, neg_neg]

/-- The reflected limit step in the proof of Proposition (sh:prop:branches): negation of a weak
generator equation. -/
theorem cuspReflNegWeakEquation {d : ℕ} {dir : GKEK.KineticOperatorDirection} {D : Set (Phase d)}
    {U : Pos d → ℝ} {γ ε : ℝ} {u h : Phase d → ℝ}
    (hh : GKEK.WeakNegativeGeneratorEquationOn dir D U γ ε u h) :
    GKEK.WeakNegativeGeneratorEquationOn dir D U γ ε (fun x => -u x) (fun x => -h x) := by
  obtain ⟨hD, hu, hhl, heq⟩ := hh
  refine ⟨hD, hu.neg, hhl.neg, ?_⟩
  intro φ hφ hφD
  have := heq φ hφ hφD
  simp only [neg_mul, integral_neg]
  rw [this]

/-- The reflected limit step in the proof of Proposition (sh:prop:branches): the weak gradient and
the homogeneous equation of the complement `1 - h` from those of `h` (the constant `1` solves the
homogeneous equation: `generatorData` for the zero function and `difference` with `M = 1`). -/
theorem cuspSelectorComplementData {d : ℕ} {U : Pos d → ℝ}
    (hU : LocallyLipschitz U) {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) {h : Phase d → ℝ}
    {A B : Set (Phase d)} (hAB : IsClosed (A ∪ B))
    (hdata : ∃ G, GKEK.HasWeakMomentumGradientOn Set.univ h G ∧
      GKEK.WeakNegativeGeneratorEquationOn .forward (A ∪ B)ᶜ U γ ε h 0) :
    ∃ G, GKEK.HasWeakMomentumGradientOn Set.univ (fun x => 1 - h x) G ∧
      GKEK.WeakNegativeGeneratorEquationOn .forward (A ∪ B)ᶜ U γ ε (fun x => 1 - h x) 0 := by
  obtain ⟨G, hG, heq⟩ := hdata
  have hgrad0 : (fun x : Phase d => GKEK.gradP
      (fun w : ℝ × Phase d => (fun _ : Phase d => (0 : ℝ)) w.2) (0, x)) = fun _ => 0 := by
    funext x
    simp [GKEK.gradP]
  obtain ⟨hz1, hz2, hz3⟩ := cuspWeakBarrierGeneratorData (V := Set.univ) isOpen_univ
    (B := fun _ : Phase d => (0 : ℝ)) (LocallyLipschitz.const 0).locallyLipschitzOn
    (fun x _ => contDiff_const)
    (by rw [hgrad0]; exact (LocallyLipschitz.const 0).locallyLipschitzOn)
    hU hγ hε
  have hgen0 : ∀ x, GKEK.generator U γ ε (fun w : ℝ × Phase d => (fun _ : Phase d => (0 : ℝ)) w.2)
      (0, x) = 0 := by
    intro x
    simp [GKEK.generator, GKEK.gradQ, GKEK.gradP, GKEK.lapP]
  obtain ⟨hdG, hdE⟩ := cuspReflDifference (Ω := (A ∪ B)ᶜ) (V := Set.univ) (D := (A ∪ B)ᶜ)
    hAB.isOpen_compl (subset_univ _) subset_rfl hU hγ hε (1 : ℝ) hG hz1 hz1 heq hz2 hz2
  have hfun : (fun x => -(h x - 1 - (fun _ : Phase d => (0 : ℝ)) x -
      (fun _ : Phase d => (0 : ℝ)) x)) = fun x => 1 - h x := by
    funext x; ring
  have hgradF := cuspReflNegWeakGradient hdG
  rw [hfun] at hgradF
  have heqF := cuspReflNegWeakEquation hdE
  have hsrc : (fun x : Phase d => -(-(-GKEK.generator U γ ε
      (fun w : ℝ × Phase d => (fun _ : Phase d => (0 : ℝ)) w.2) (0, x) +
      -GKEK.generator U γ ε (fun w : ℝ × Phase d => (fun _ : Phase d => (0 : ℝ)) w.2) (0, x)))) =
      fun _ => (0 : ℝ) := by
    funext x
    rw [hgen0 x]; simp
  rw [hfun, hsrc] at heqF
  exact ⟨_, hgradF, heqF⟩

/-- The reflected limit step in the proof of Proposition (sh:prop:branches): a terminal contains a
ball around its centre. -/
theorem cuspReflTerminalBall {d : ℕ} (U : Pos d → ℝ) (lam : ℝ) (q : Pos d) (A : Set (Phase d))
    (hA : GKEK.IsTerminal U lam q A) : ∃ r : ℝ, 0 < r ∧ Metric.ball (Phase.mk q 0) r ⊆ A := by
  rcases hA.1 with ⟨θ, R, hθ, hR, hAeq⟩
  obtain ⟨ρ, hρ, hball⟩ := cuspTiltedBall q θ R hR
  exact ⟨ρ, hρ, fun x hx => by rw [hAeq]; exact hball hx⟩

/-- The reflected limit step in the proof of Proposition (sh:prop:branches), as in the partial owner
of the weak comparison step in the proof of Proposition (sh:prop:branches): the Wells selector has a
global weak momentum gradient and the homogeneous exterior equation (`kineticContinuity`,
`energyTheorem`, `potentialSelectionCapacityIdentification`). -/
theorem cuspReflSelectorData {d : ℕ} (hd : 1 ≤ d)
    (U : Pos d → ℝ) (qa qb : Pos d) (hstand : GKEK.Standing U qa qb)
    (lam γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (A B : Set (Phase d)) (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B) (hAB : Disjoint A B) :
    ∃ G, GKEK.HasWeakMomentumGradientOn Set.univ
        (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) G ∧
      GKEK.WeakNegativeGeneratorEquationOn .forward (A ∪ B)ᶜ U γ ε
        (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) 0 := by
  classical
  obtain ⟨c, hc, C, hconf0⟩ := hstand.coercive
  let C₀ : ℝ := max C 0
  have hconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
    refine ⟨c, hc, C₀, le_max_right _ _, ?_⟩
    intro q
    have hC : C ≤ C₀ := le_max_left _ _
    dsimp [C₀]
    linarith [hconf0 q]
  have hqa_min : IsLocalMin U qa := by
    have hmem : qa ∈ {q | IsLocalMin U q} := by rw [hstand.minima]; simp
    exact hmem
  have hqb_min : IsLocalMin U qb := by
    have hmem : qb ∈ {q | IsLocalMin U q} := by rw [hstand.minima]; simp
    exact hmem
  have hminima : ∀ q, IsLocalMin U q → q = qa ∨ q = qb := by
    intro q hq
    have hmem : q ∈ ({qa, qb} : Set (Pos d)) := by
      rw [← hstand.minima]
      exact hq
    simpa using hmem
  have hconfWells : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
    refine ⟨c, C₀, hc, le_max_right _ _, ?_⟩
    intro q
    have hC : C ≤ C₀ := le_max_left _ _
    dsimp [C₀]
    linarith [hconf0 q]
  obtain ⟨hkCont, hCont, hpointCont, hstationaryCont,
      hrangeCont, hcontinuousCont, hholderCont, hExteriorCont⟩ :=
    GKEK.Internal.Capacity.kineticContinuity hd U hstand.lip hstand.nonneg hconf
      γ ε hγ hε qa qb lam A B hA hB hstand.ne hAB
  obtain ⟨A', B', hAeq, hBeq, hpack⟩ :=
    GKEK.Internal.Capacity.energyTheorem hd U hstand.lip hstand.nonneg hconf
      γ ε hγ hε qa qb lam A B hA hB hstand.ne hAB
  rcases hpack with
    ⟨hAB', hk, hkStar, h, hStar, μA, μB, ηA, ηB, G,
      hpoint, hrange, hstationary, hcontinuous, hholder,
      hfiniteA, hfiniteB, hfiniteηA, hfiniteηB,
      hfrontA, hfrontB, hfrontηA, hfrontηB,
      hpairForward, hpairAdjoint,
      hcontA, hcontB, hcontηA, hcontηB,
      hsourceMassEq, hWeakGrad, hGMem, hmassEnergy, hExterior,
      hboundaryA, hboundaryB, hpositive⟩
  obtain ⟨rA, hrA, hAball⟩ := cuspReflTerminalBall U lam qa A hA
  obtain ⟨rB, hrB, hBball⟩ := cuspReflTerminalBall U lam qb B hB
  have hA_ball : Metric.ball (Phase.mk qa 0) rA ⊆ A'.1 := by rw [hAeq]; exact hAball
  have hB_ball : Metric.ball (Phase.mk qb 0) rB ⊆ B'.1 := by rw [hBeq]; exact hBball
  have hA_well : A'.1 ⊆ GKEK.well U lam (Phase.mk qa 0) := by rw [hAeq]; exact hA.2
  have hB_well : B'.1 ⊆ GKEK.well U lam (Phase.mk qb 0) := by rw [hBeq]; exact hB.2
  have hstationaryCont' : ∀ k,
      GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε (hkCont k).1
        (fun x => k.1 * A'.1.indicator (fun _ => (1 : ℝ)) x -
          k.1 * (interior A'.1 ∪ interior B'.1).indicator (fun _ => (1 : ℝ)) x *
            (hkCont k).1 x) := by
    intro k
    simpa only [← hAeq, ← hBeq] using hstationaryCont k
  have hselected := GKEK.Internal.Wells.potentialSelectionCapacityIdentification
    (by omega : 0 < d) U hstand.lip hstand.nonneg hconfWells qa qb hqa_min hqb_min
    hstand.ne hminima γ ε lam rA rB hγ hε hrA hrB A' B' hAB' hA_ball hB_ball
    hA_well hB_well .forward hk h (fun k => (hstationary k).1)
      (fun x => (hpoint x).1)
  have hselectedCont := GKEK.Internal.Wells.potentialSelectionCapacityIdentification
    (by omega : 0 < d) U hstand.lip hstand.nonneg hconfWells qa qb hqa_min hqb_min
    hstand.ne hminima γ ε lam rA rB hγ hε hrA hrB A' B' hAB' hA_ball hB_ball
    hA_well hB_well .forward hkCont hCont hstationaryCont' hpointCont
  have hselectedEq : GKEK.Internal.Wells.selectedForwardPotential U γ ε A B = h := by
    funext x
    have hx := hselected x
    rw [← hAeq, ← hBeq]
    exact hx
  have hselectedContEq :
      GKEK.Internal.Wells.selectedForwardPotential U γ ε A B = hCont := by
    funext x
    have hx := hselectedCont x
    rw [← hAeq, ← hBeq]
    exact hx
  refine ⟨G, ?_, ?_⟩
  · simpa only [hselectedEq] using hWeakGrad
  · rw [hselectedContEq]
    change GKEK.WeakNegativeGeneratorEquationOn .forward (A ∪ B)ᶜ U γ ε hCont
      (fun _ => (0 : ℝ))
    exact hExteriorCont


/-- The reflected limit step in the proof of Proposition (sh:prop:branches): the union of the two
terminals is closed. -/
theorem cuspReflTerminalsClosed {d : ℕ} (hd1 : 1 ≤ d) (U : Pos d → ℝ) (lam : ℝ) (qa qb : Pos d)
    (A B : Set (Phase d)) (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B) :
    IsClosed (A ∪ B) := by
  have hcl : ∀ (q : Pos d) (C : Set (Phase d)), GKEK.IsTerminal U lam q C → IsClosed C := by
    intro q C hC
    rcases hC.1 with ⟨θ, R, hθ, hR, hCshape⟩
    have hdom : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure C := by
      rw [hCshape]
      exact GKEK.Internal.Capacity.tiltedEllipsoidDomainClosure hd1 q θ R hθ hR
    obtain ⟨Ω, -, hΩ⟩ := hdom
    rw [hΩ]
    exact isClosed_closure
  exact (hcl qa A hA).union (hcl qb B hB)

/-- The reflected limit step in the proof of Proposition (sh:prop:branches): the negative thermal
branch limit with the reflected complement `1 - h_ε ∘ S`. It combines the reflected geometry, the
exit flatness of the swapped terminals, the comparison principle on the tube (`cuspTubeComparison`,
assembled from the auxiliary results of the weak comparison step in the proof of Proposition
(sh:prop:branches)) and the entrance limits. -/
theorem cuspReflectedBranchLimit {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ) (qa qb : Pos d)
    (geo : CuspGeometrySeparation hd U qa qb) (hsharp : CuspSharpProfile geo.unstable)
    (hstand : GKEK.Standing U qa qb) (lam : ℝ) (hlam : lam < geo.height)
    (A B : Set (Phase d)) (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (hlevel : GKEK.IsLevel U qa qb lam) (hAB : Disjoint A B) (γ : ℝ) (hγ : 0 < γ)
    (force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable geo.transverse
      (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y)) :
    let flipQ := fun q : Pos d => geo.chart.symm (WithLp.toLp 2
      (-((WithLp.ofLp (geo.chart q)).1), (WithLp.ofLp (geo.chart q)).2))
    let flipP := fun p : Pos d => geo.chart.linearIsometryEquiv.symm (WithLp.toLp 2
      (-((WithLp.ofLp (geo.chart.linearIsometryEquiv p)).1),
        (WithLp.ofLp (geo.chart.linearIsometryEquiv p)).2))
    let S := fun x : Phase d => Phase.mk (flipQ x.q) (flipP x.p)
    let h : ℝ → Phase d → ℝ := fun ε => GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
    let hleft : ℝ → Phase d → ℝ := fun ε x => 1 - h ε (S x)
    (∀ ε, 0 < ε → Continuous (h ε) ∧ (∀ x, 0 ≤ h ε x ∧ h ε x ≤ 1) ∧ Continuous (hleft ε) ∧
        (∀ x, 0 ≤ hleft ε x ∧ hleft ε x ≤ 1)) ∧
      ∀ P T : ℝ, 0 < P → 0 ≤ T →
        (∀ ε, 0 < ε → ∀ y p',
          hleft ε (cuspChartPhase geo.chart 0 y (Real.sqrt ε * P) p') =
            1 - h ε (cuspChartPhase geo.chart 0 y (-Real.sqrt ε * P) p')) ∧
        Tendsto (fun ε => cuspNegativeBranchSup geo.chart (h ε)
          {y | geo.transverse y < geo.saddleRadius}
          (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy ε P T)
          (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hd1 : 1 ≤ d := by
    by_contra h
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos (by omega)
    subst d
    exact hstand.ne (Subsingleton.elim _ _)
  exact cuspReflectedBranchLimit_of_comparison hd U qa qb geo hsharp hstand lam hlam A B hA hB
    hlevel hAB γ hγ force
    (fun ε hε => cuspSelectorComplementData hstand.lip hγ hε
      (cuspReflTerminalsClosed hd1 U lam qa qb A B hA hB)
      (cuspReflSelectorData hd1 U qa qb hstand lam γ ε hγ hε A B hA hB hAB))
    (cuspTubeComparison U hstand.lip (cuspReflectedGeometry geo)
      (cuspReflectedForce geo force) B A γ)

end GKEK.Internal.Cusp

end
