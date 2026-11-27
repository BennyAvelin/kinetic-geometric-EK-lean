/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.ShLemComparison

/-! # Weak comparison on a truncated positive slab -/

@[expose] public section

open MeasureTheory Set Topology
open scoped ContDiff Laplacian

namespace GKEK.Internal.Cusp

private theorem cuspCompareSlabPhaseOperatorZero {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (φ : Phase d → ℝ)
    {x : Phase d} (hx : x ∉ tsupport φ) :
    GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x = 0 := by
  have hφloc : φ =ᶠ[𝓝 x] (fun _ : Phase d => (0 : ℝ)) :=
    notMem_tsupport_iff_eventuallyEq.mp hx
  have hqmap : ContinuousAt (fun q : Pos d => Phase.mk q x.p) x.q := by
    change ContinuousAt (WithLp.toLp 2 ∘ fun q : Pos d => (q, x.p)) x.q
    exact (WithLp.prod_continuous_toLp 2 (Pos d) (Pos d)).continuousAt.comp
      (continuousAt_id.prodMk continuousAt_const)
  have hpmap : ContinuousAt (fun p : Pos d => Phase.mk x.q p) x.p := by
    change ContinuousAt (WithLp.toLp 2 ∘ fun p : Pos d => (x.q, p)) x.p
    exact (WithLp.prod_continuous_toLp 2 (Pos d) (Pos d)).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)
  have hqLoc : (fun q : Pos d => φ (Phase.mk q x.p)) =ᶠ[𝓝 x.q] 0 := by
    have h := hφloc.comp_tendsto hqmap
    filter_upwards [h] with q hq
    exact hq
  have hpLoc : (fun p : Pos d => φ (Phase.mk x.q p)) =ᶠ[𝓝 x.p] 0 := by
    have h := hφloc.comp_tendsto hpmap
    filter_upwards [h] with p hp
    exact hp
  have hqGrad : GKEK.gradQ (fun z : ℝ × Phase d => φ z.2) (0, x) = 0 := by
    change gradient (fun q : Pos d => φ (Phase.mk q x.p)) x.q = 0
    simpa using hqLoc.gradient_eq
  have hpGrad : GKEK.gradP (fun z : ℝ × Phase d => φ z.2) (0, x) = 0 := by
    change gradient (fun p : Pos d => φ (Phase.mk x.q p)) x.p = 0
    simpa using hpLoc.gradient_eq
  have hIter : iteratedFDeriv ℝ 2 (fun p : Pos d => φ (Phase.mk x.q p)) x.p = 0 := by
    have h := hpLoc.iteratedFDeriv ℝ 2
    simpa using h.self_of_nhds
  have hLap : Δ (fun p : Pos d => φ (Phase.mk x.q p)) x.p = 0 := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    simp [hIter]
  have hLap' : GKEK.lapP (fun z : ℝ × Phase d => φ z.2) (0, x) = 0 := by
    change Δ (fun p : Pos d => φ (Phase.mk x.q p)) x.p = 0
    exact hLap
  have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
  simp only [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
    GKEK.spatialLebesgueAdjoint]
  simp [hqGrad, hpGrad, hLap', hφx]

private theorem cuspCompareSlabRestrictWeakEquation {d : ℕ}
    {Ω Ω' : Set (Phase d)} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hsub : Ω' ⊆ Ω) (U : Pos d → ℝ) (γ ε : ℝ)
    (z f : Phase d → ℝ) (hsource :
      GKEK.WeakNegativeGeneratorEquationOn .forward Ω U γ ε z (-f)) :
    GKEK.WeakNegativeGeneratorEquationOn .forward Ω' U γ ε z (-f) := by
  rcases hsource with ⟨_, hzloc, hfloc, hweak⟩
  refine ⟨hΩ', ?_, ?_, ?_⟩
  · exact hzloc.mono_set hsub
  · exact hfloc.mono_set hsub
  · intro φ hφ hφΩ'
    have hφΩ : tsupport φ ⊆ Ω := hφΩ'.trans hsub
    have hEquation := hweak φ hφ hφΩ
    have hleft :
        (∫ x in Ω, z x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume) =
          ∫ x in Ω', z x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume := by
      apply MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        hΩ.measurableSet hsub
      intro x hx
      have hxφ : x ∉ tsupport φ := by
        intro h
        exact hx.2 (hφΩ' h)
      rw [cuspCompareSlabPhaseOperatorZero U γ ε φ hxφ]
      simp
    have hright :
        (∫ x in Ω, (-f x) * φ x ∂volume) = ∫ x in Ω', (-f x) * φ x ∂volume := by
      apply MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        hΩ.measurableSet hsub
      intro x hx
      have hxφ : x ∉ tsupport φ := by
        intro h
        exact hx.2 (hφΩ' h)
      simp [image_eq_zero_of_notMem_tsupport hxφ]
    calc
      (∫ x in Ω', z x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume) =
          ∫ x in Ω, z x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume :=
            hleft.symm
      _ = ∫ x in Ω, (-f x) * φ x ∂volume := hEquation
      _ = ∫ x in Ω', (-f x) * φ x ∂volume := hright

/-- The weak comparison step in the proof of Proposition (sh:prop:branches); truncate away from the
zero longitudinal face before applying weak comparison. -/
theorem cuspCompareOnTruncatedSlab {d : ℕ} {U : Pos d → ℝ}
    (hU : LocallyLipschitz U) (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    {γ ε δ R : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hδR : δ < R)
    {Ω : Set (Phase d)} (hΩ : IsOpen Ω) (hcompact : IsCompact (closure Ω))
    (hΩpos : ∀ x ∈ Ω, 0 < (WithLp.ofLp (Ψ x.q)).1)
    (hslab : ∀ x ∈ closure Ω,
      (WithLp.ofLp (Ψ x.q)).1 ≤ δ ∧
        0 < (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1)
    {z f : Phase d → ℝ} {G : Phase d → Pos d}
    (hgrad : GKEK.HasWeakMomentumGradientOn
      {x | (WithLp.ofLp (Ψ x.q)).1 ∈ Ioo 0 R} z G)
    (hcont : ContinuousOn z {x | (WithLp.ofLp (Ψ x.q)).1 ∈ Ioo 0 R})
    (hsource : GKEK.WeakNegativeGeneratorEquationOn .forward Ω U γ ε z (-f))
    (hf : GKEK.LocallyMemLpOn volume Ω f)
    (hfnn : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ f x)
    (hboundary : ∀ x ∈ frontier Ω,
      0 < (WithLp.ofLp (Ψ x.q)).1 → z x ≤ 0) :
    ∀ x ∈ Ω, z x ≤ 0 := by
  let q₁ : Phase d → ℝ := fun x => (WithLp.ofLp (Ψ x.q)).1
  have hqphase : Continuous (Phase.q (d := d)) := WithLp.continuous_fst 2 _ _
  have hchartfst : Continuous (fun c : Chart (d - 1) => (WithLp.ofLp c).1) :=
    WithLp.continuous_fst 2 _ _
  have hq : Continuous q₁ := hchartfst.comp (Ψ.continuous.comp hqphase)
  have hpPhase : Continuous (Phase.p (d := d)) := WithLp.continuous_snd 2 _ _
  have hpChart : Continuous (fun c : Chart (d - 1) => (WithLp.ofLp c).1) :=
    WithLp.continuous_fst 2 _ _
  let p₁ : Phase d → ℝ := fun x => (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1
  have hp : Continuous p₁ :=
    hpChart.comp (Ψ.linearIsometryEquiv.continuous.comp hpPhase)
  let V : Set (Phase d) := {x | q₁ x ∈ Ioo 0 R}
  have hV : IsOpen V := isOpen_Ioo.preimage hq
  have hgradV : GKEK.HasWeakMomentumGradientOn V z G := by
    simpa [V, q₁] using hgrad
  have hcontV : ContinuousOn z V := by
    simpa [V, q₁] using hcont
  intro x hxΩ
  let ζ : ℝ := q₁ x / 2
  have hqpos : 0 < q₁ x := hΩpos x hxΩ
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  have hζq : ζ < q₁ x := by dsimp [ζ]; linarith
  have hζδ : ζ < δ := by
    have hxcl : x ∈ closure Ω := subset_closure hxΩ
    have hxupper := (hslab x hxcl).1
    dsimp [ζ]
    linarith
  let Ω' : Set (Phase d) := Ω ∩ {y | ζ < q₁ y}
  have hΩ' : IsOpen Ω' := by
    apply hΩ.inter
    exact isOpen_lt continuous_const hq
  have hΩ'sub : Ω' ⊆ Ω := Set.inter_subset_left
  have hΩ'compact : IsCompact (closure Ω') := by
    apply hcompact.of_isClosed_subset isClosed_closure
    exact closure_mono hΩ'sub
  have hΩ'lower : ∀ y ∈ closure Ω', ζ ≤ q₁ y := by
    apply closure_minimal ?_ (isClosed_Ici.preimage hq)
    intro y hy
    exact le_of_lt hy.2
  have hΩ'upper : ∀ y ∈ closure Ω', q₁ y ≤ δ := by
    intro y hy
    exact (hslab y ((closure_mono hΩ'sub) hy)).1
  have hΩ'p : ∀ y ∈ closure Ω', 0 < p₁ y := by
    intro y hy
    exact (hslab y ((closure_mono hΩ'sub) hy)).2
  have hclosure : closure Ω' ⊆ V := by
    intro y hy
    change q₁ y ∈ Ioo 0 R
    rw [Set.mem_Ioo]
    constructor
    · exact lt_of_lt_of_le hζ (hΩ'lower y hy)
    · exact lt_of_le_of_lt (hΩ'upper y hy) hδR
  have hslab' : ∀ y ∈ closure Ω',
      ζ ≤ q₁ y ∧ q₁ y ≤ δ ∧ 0 < p₁ y := by
    intro y hy
    exact ⟨hΩ'lower y hy, hΩ'upper y hy, hΩ'p y hy⟩
  have hsource' := cuspCompareSlabRestrictWeakEquation hΩ hΩ' hΩ'sub U γ ε z f hsource
  have hf' : GKEK.LocallyMemLpOn volume Ω' f := by
    intro K hK hKsub
    exact hf K hK (hKsub.trans hΩ'sub)
  have hfnn' : ∀ᵐ y ∂(volume.restrict Ω'), 0 ≤ f y :=
    hfnn.filter_mono (MeasureTheory.ae_mono (Measure.restrict_mono hΩ'sub le_rfl))
  have hboundary' : ∀ y ∈ frontier Ω',
      ζ < q₁ y → z y ≤ 0 := by
    intro y hyfront hyq
    rw [hΩ'.frontier_eq] at hyfront
    have hycl : y ∈ closure Ω' := hyfront.1
    have hynot : y ∉ Ω' := hyfront.2
    have hyclΩ : y ∈ closure Ω := (closure_mono hΩ'sub) hycl
    have hynotΩ : y ∉ Ω := by
      intro hyΩ
      apply hynot
      exact ⟨hyΩ, hyq⟩
    have hyfrontΩ : y ∈ frontier Ω := by
      rw [hΩ.frontier_eq]
      exact ⟨hyclΩ, hynotΩ⟩
    exact hboundary y hyfrontΩ (lt_trans hζ hyq)
  have hresult := cuspWeakComparison U hU Ψ γ ε ζ δ hγ hε hζδ Ω' V hΩ' hΩ'compact
    hV hclosure hslab' z f G hgradV hcontV hsource' hf' hfnn' hboundary'
  exact hresult x ⟨hxΩ, hζq⟩

end GKEK.Internal.Cusp

end
