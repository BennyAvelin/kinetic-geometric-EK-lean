/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs
import GeometricKineticEK.Helper.Wells.EqCauchyTimeIntegral
import GeometricKineticEK.Helper.Capacity.CaLemKineticSoftTimeAveragedEnergy
import GeometricKineticEK.Helper.Capacity.CaLemKineticSoftTimeMonotonicity
import TauCeti.Topology.EMetricSpace.Lipschitz
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-! # The stationary forward equation for the kinetic soft penalty -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Laplacian

namespace GKEK.Internal.Capacity

private theorem kineticSoftEquation_volumeAbsolutelyContinuousGibbs {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hUlip : LocallyLipschitz U) :
    (volume : Measure (GKEK.Phase d)) ≪ GKEK.gibbs U ε := by
  have hq : Continuous (fun x : GKEK.Phase d => x.q) :=
    WithLp.continuous_fst 2 _ _
  have hp : Continuous (fun x : GKEK.Phase d => x.p) :=
    WithLp.continuous_snd 2 _ _
  have hham : Continuous (GKEK.ham U) := by
    unfold GKEK.ham
    exact (hUlip.continuous.comp hq).add
      ((continuous_norm.comp hp).pow 2 |>.div_const 2)
  have hρ : AEMeasurable
      (fun x : GKEK.Phase d => ENNReal.ofReal (GKEK.gibbsDensity U ε x)) volume := by
    have hc : Continuous (GKEK.gibbsDensity U ε) := by
      unfold GKEK.gibbsDensity
      exact Real.continuous_exp.comp (hham.neg.div_const ε)
    exact (ENNReal.continuous_ofReal.comp hc).measurable.aemeasurable
  have hρpos : ∀ᵐ x ∂volume,
      ENNReal.ofReal (GKEK.gibbsDensity U ε x) ≠ 0 := by
    filter_upwards [] with x
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.exp_pos _
  simpa [GKEK.gibbs, GKEK.gibbsDensity] using
    MeasureTheory.withDensity_absolutelyContinuous' hρ hρpos

private theorem kineticSoftEquation_continuousLeOfAE {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hUlip : LocallyLipschitz U)
    (f g : GKEK.Phase d → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfg : f ≤ᵐ[GKEK.gibbs U ε] g) : ∀ x, f x ≤ g x := by
  have hVolGibbs := kineticSoftEquation_volumeAbsolutelyContinuousGibbs U ε hUlip
  have hfgVol : f ≤ᵐ[volume] g := by
    apply ae_iff.mpr
    apply hVolGibbs
    exact ae_iff.mp hfg
  have hmax : (fun x => max (f x - g x) 0) =ᵐ[volume] fun _ => 0 := by
    filter_upwards [hfgVol] with x hx
    rw [max_eq_right (sub_nonpos.mpr hx)]
  have hEq : (fun x => max (f x - g x) 0) = fun _ => (0 : ℝ) :=
    Measure.eq_of_ae_eq hmax
      (continuous_max.comp ((hf.sub hg).prodMk continuous_const)) continuous_const
  intro x
  have hle : f x - g x ≤ max (f x - g x) 0 := le_max_left _ _
  have hxEq := congrFun hEq x
  rw [hxEq] at hle
  linarith

private theorem kineticSoftEquation_globalForwardCauchy
    {d : ℕ} (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε k : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hk : 0 < k)
    (A B : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (u uStar : ℝ → GKEK.Phase d → ℝ)
    (hpen : IsKineticParabolicPenalty hd U hUlip hU0 hUconf γ ε A B hAB ⟨k, hk⟩ u uStar) :
    GKEK.Internal.Wells.kineticCauchySolution .forward U hUlip hU0
      (by rcases hUconf with ⟨c, hc, C, hC, hconf⟩; exact ⟨c, C, hc, hC, hconf⟩)
      γ hγ ε hε (fun _ => 0)
      (fun z => k * A.1.indicator (fun _ => (1 : ℝ)) z.2)
      (fun x => k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x) u := by
  classical
  let g : ℝ × GKEK.Phase d → ℝ :=
    fun z => k * A.1.indicator (fun _ => (1 : ℝ)) z.2
  let κ : GKEK.Phase d → ℝ :=
    fun x => k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x
  have hAclosed : IsClosed A.1 := by
    rcases A.2 with ⟨Ω, _, hAeq⟩
    rw [hAeq]
    exact isClosed_closure
  have hBclosed : IsClosed B.1 := by
    rcases B.2 with ⟨Ω, _, hBeq⟩
    rw [hBeq]
    exact isClosed_closure
  have hAmeas : MeasurableSet A.1 := hAclosed.measurableSet
  have hABmeas : MeasurableSet (interior A.1 ∪ interior B.1) :=
    isOpen_interior.measurableSet.union isOpen_interior.measurableSet
  have hgmeas : Measurable g := by
    dsimp [g]
    exact measurable_const.mul
      ((measurable_const.indicator hAmeas).comp measurable_snd)
  have hκmeas : Measurable κ := by
    dsimp [κ]
    exact measurable_const.mul (measurable_const.indicator hABmeas)
  have hκnonneg : ∀ x, 0 ≤ κ x := by
    intro x
    by_cases hx : x ∈ interior A.1 ∪ interior B.1
    · simpa [κ, hx] using hk.le
    · simp [κ, hx]
  have hfBound : GKEK.EssentiallyBoundedOn volume Set.univ
      (fun _ : GKEK.Phase d => (0 : ℝ)) := by
    change MemLp (fun _ : GKEK.Phase d => (0 : ℝ)) ⊤ (volume.restrict Set.univ)
    exact memLp_top_const 0
  have hgBound : GKEK.EssentiallyBoundedOn volume
      (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))) g := by
    change MemLp g ⊤
      (volume.restrict (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))))
    apply memLp_top_of_bound hgmeas.aestronglyMeasurable k
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hk]
    have hz : |A.1.indicator (fun _ => (1 : ℝ)) z.2| ≤ 1 := by
      by_cases hz : z.2 ∈ A.1
      · simp [Set.indicator_of_mem hz]
      · simp [Set.indicator_of_notMem hz]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hz hk.le
  have hκBound : GKEK.EssentiallyBoundedOn volume Set.univ κ := by
    change MemLp κ ⊤ (volume.restrict Set.univ)
    apply memLp_top_of_bound hκmeas.aestronglyMeasurable k
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hk]
    have hx : |(interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by
      by_cases hx : x ∈ interior A.1 ∪ interior B.1
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hx hk.le
  have hfmeas : GKEK.MeasurableOnDomain Set.univ (fun _ : GKEK.Phase d => (0 : ℝ)) := by
    change Measurable (fun _ : {x : GKEK.Phase d // x ∈ Set.univ} => (0 : ℝ))
    exact measurable_const
  have hgMeas : GKEK.MeasurableOnDomain
      (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))) g := by
    change Measurable (fun z : {z // z ∈ Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))} =>
      g z.1)
    exact hgmeas.comp measurable_subtype_coe
  have hκMeas : GKEK.MeasurableOnDomain Set.univ κ := by
    change Measurable (fun x : {x : GKEK.Phase d // x ∈ Set.univ} => κ x.1)
    exact hκmeas.comp measurable_subtype_coe
  refine ⟨hfmeas, hκMeas, hgMeas, hfBound, hκBound, hgBound, ?_, ?_⟩
  · filter_upwards [] with x
    exact hκnonneg x
  · intro T hT
    simpa [g, κ] using (hpen.2.2 T hT).1

private theorem kineticSoftEquation_sliceContinuous
    {d : ℕ} (v : ℝ → GKEK.Phase d → ℝ)
    (hv : ContinuousOn (Function.uncurry v)
      (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))))
    {t : ℝ} (ht : 0 < t) : Continuous (v t) := by
  apply continuousOn_univ.mp
  have hmap : ContinuousOn (fun x : GKEK.Phase d => (t, x)) Set.univ := by fun_prop
  have hmaps : MapsTo (fun x : GKEK.Phase d => (t, x)) Set.univ
      (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    intro x hx
    exact ⟨ht, Set.mem_univ _⟩
  have hcomp := hv.comp hmap hmaps
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using hcomp

private theorem kineticSoftEquation_gradientBoundOnCompact {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (K : Set (GKEK.Phase d)) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖gradient U x.q‖ ≤ C := by
  have hq : LipschitzWith 1 (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change ‖(WithLp.ofLp x).1 - (WithLp.ofLp y).1‖ ≤ 1 * ‖x - y‖
    rw [one_mul, ← WithLp.ofLp_sub (p := (2 : ℝ≥0∞))]
    exact WithLp.norm_fst_le (p := (2 : ℝ≥0∞))
      (α := GKEK.Pos d) (β := GKEK.Pos d) (x - y)
  let Q : Set (GKEK.Pos d) := GKEK.Phase.q '' K
  have hQ : IsCompact Q := hK.image hq.continuous
  obtain ⟨δ, hδ, _⟩ := hQ.exists_cthickening_subset_open isOpen_univ
    (by intro q hq; trivial)
  let Qext : Set (GKEK.Pos d) := Metric.cthickening δ Q
  have hQext : IsCompact Qext := hQ.cthickening
  obtain ⟨C, hLip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    hQext (hUlip.locallyLipschitzOn (s := Qext))
  refine ⟨C, C.2, ?_⟩
  intro x hx
  have hxQ : x.q ∈ Q := ⟨x, hx, rfl⟩
  have hxInterior : x.q ∈ interior Qext := by
    apply Metric.thickening_subset_interior_cthickening
    apply Metric.mem_thickening_iff.mpr
    refine ⟨x.q, hxQ, ?_⟩
    simpa using hδ
  have hLipInterior : LipschitzOnWith C U (interior Qext) := hLip.mono interior_subset
  have hderiv := norm_fderiv_le_of_lipschitzOn ℝ
    (isOpen_interior.mem_nhds hxInterior) hLipInterior
  calc
    ‖gradient U x.q‖ = ‖fderiv ℝ U x.q‖ := by
      rw [gradient]
      exact (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.norm_map _
    _ ≤ C := hderiv

private theorem kineticSoftEquation_differentialsZeroOffSupport {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (x : GKEK.Phase d)
    (hx : x ∉ tsupport φ) :
    GKEK.gradQ (fun z => φ z.2) (0, x) = 0 ∧
      GKEK.gradP (fun z => φ z.2) (0, x) = 0 ∧
      GKEK.lapP (fun z => φ z.2) (0, x) = 0 := by
  have hloc : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    notMem_tsupport_iff_eventuallyEq.mp hx
  let qslice : GKEK.Pos d → ℝ := fun q => φ (GKEK.Phase.mk q x.p)
  have hqcont : Continuous (fun q : GKEK.Pos d => GKEK.Phase.mk q x.p) := by
    change Continuous (fun q => WithLp.toLp 2 (q, x.p))
    fun_prop
  have hqzero : qslice =ᶠ[𝓝 x.q] fun _ => (0 : ℝ) := by
    filter_upwards [hqcont.continuousAt.eventually hloc] with q hq
    exact hq
  have hqfd : fderiv ℝ qslice x.q = 0 := by simpa using hqzero.fderiv_eq
  have hq : GKEK.gradQ (fun z => φ z.2) (0, x) = 0 := by
    change gradient qslice x.q = 0
    simp [gradient, hqfd]
  let pslice : GKEK.Pos d → ℝ := fun p => φ (GKEK.Phase.mk x.q p)
  have hpcont : Continuous (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) := by
    change Continuous (fun p => WithLp.toLp 2 (x.q, p))
    fun_prop
  have hpzero : pslice =ᶠ[𝓝 x.p] fun _ => (0 : ℝ) := by
    filter_upwards [hpcont.continuousAt.eventually hloc] with p hp
    exact hp
  have hpfd : fderiv ℝ pslice x.p = 0 := by simpa using hpzero.fderiv_eq
  have hp : GKEK.gradP (fun z => φ z.2) (0, x) = 0 := by
    change gradient pslice x.p = 0
    simp [gradient, hpfd]
  let pslice2 : GKEK.Pos d → ℝ := fun p => φ (GKEK.Phase.mk x.q p)
  have hiter : iteratedFDeriv ℝ 2 pslice2 x.p =
      iteratedFDeriv ℝ 2 (fun _ : GKEK.Pos d => (0 : ℝ)) x.p := by
    exact (hpzero.iteratedFDeriv ℝ 2).self_of_nhds
  have hlap : GKEK.lapP (fun z => φ z.2) (0, x) = 0 := by
    change Laplacian.laplacian pslice2 x.p = 0
    rw [TauCeti.laplacian_eq_traceL_iteratedFDeriv, hiter]
    simp
  exact ⟨hq, hp, hlap⟩

/-- Equation (ca:eq:kinetic-soft-equation); the forward Lebesgue formal adjoint of a compactly
supported smooth phase test is supported in the same compact test support. -/
theorem kineticSoftEquation_testAdjointSupport {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (φ : GKEK.Phase d → ℝ)
    (_hφ : GKEK.IsPhaseTest φ) :
    Function.support
      (GKEK.phaseLebesgueAdjointFor .forward U γ ε φ) ⊆ tsupport φ := by
  intro x hx
  by_contra hxφ
  have hd := kineticSoftEquation_differentialsZeroOffSupport φ x hxφ
  have hφ0 : φ x = 0 := by
    by_contra hne
    exact hxφ (subset_tsupport φ (Function.mem_support.mpr hne))
  have hzero : GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x = 0 := by
    simp [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
      GKEK.spatialLebesgueAdjoint, hd.1, hd.2.1, hd.2.2, hφ0]
  exact (Function.mem_support.mp hx) hzero


private theorem kineticSoftEquation_fderivQSlice {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : ContDiff ℝ 1 φ)
    (x : GKEK.Phase d) (q : GKEK.Pos d) :
    fderiv ℝ φ x (GKEK.Phase.mk q 0) =
      fderiv ℝ (fun y : GKEK.Pos d => φ (GKEK.Phase.mk y x.p)) x.q q := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  let iQ : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
    e.symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ (GKEK.Pos d) (GKEK.Pos d))
  have hiQ (y : GKEK.Pos d) : iQ y = GKEK.Phase.mk y 0 := by
    simp [iQ, e, GKEK.Phase.mk]
  let Q : GKEK.Pos d → GKEK.Phase d := fun y => GKEK.Phase.mk y x.p
  have hQeq : Q = fun y => iQ y + GKEK.Phase.mk 0 x.p := by
    funext y
    rw [hiQ]
    apply WithLp.ofLp_injective
    change (y, x.p) = (y, 0) + (0, x.p)
    simp
  have hQ : HasFDerivAt Q iQ x.q := by
    rw [hQeq]
    exact iQ.hasFDerivAt.add_const (GKEK.Phase.mk 0 x.p)
  have hx : GKEK.Phase.mk x.q x.p = x := by
    apply WithLp.ofLp_injective
    rfl
  have hφ' : DifferentiableAt ℝ φ x :=
    (hφ.differentiable (by norm_num)).differentiableAt
  have hcomp := hφ'.hasFDerivAt.comp x.q hQ
  have hderiv := congrArg (fun L : GKEK.Pos d →L[ℝ] ℝ => L q) hcomp.fderiv
  simpa [Q, Function.comp_def, hx, hiQ, ContinuousLinearMap.comp_apply] using hderiv.symm

private theorem kineticSoftEquation_fderivPSlice {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : ContDiff ℝ 1 φ)
    (x : GKEK.Phase d) (p : GKEK.Pos d) :
    fderiv ℝ φ x (GKEK.Phase.mk 0 p) =
      fderiv ℝ (fun y : GKEK.Pos d => φ (GKEK.Phase.mk x.q y)) x.p p := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  let iP : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
    e.symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))
  have hiP (y : GKEK.Pos d) : iP y = GKEK.Phase.mk 0 y := by
    simp [iP, e, GKEK.Phase.mk]
  let P : GKEK.Pos d → GKEK.Phase d := fun y => GKEK.Phase.mk x.q y
  have hPeq : P = fun y => iP y + GKEK.Phase.mk x.q 0 := by
    funext y
    rw [hiP]
    apply WithLp.ofLp_injective
    change (x.q, y) = (0, y) + (x.q, 0)
    simp
  have hP : HasFDerivAt P iP x.p := by
    rw [hPeq]
    exact iP.hasFDerivAt.add_const (GKEK.Phase.mk x.q 0)
  have hx : GKEK.Phase.mk x.q x.p = x := by
    apply WithLp.ofLp_injective
    rfl
  have hφ' : DifferentiableAt ℝ φ x :=
    (hφ.differentiable (by norm_num)).differentiableAt
  have hcomp := hφ'.hasFDerivAt.comp x.p hP
  have hderiv := congrArg (fun L : GKEK.Pos d →L[ℝ] ℝ => L p) hcomp.fderiv
  simpa [P, Function.comp_def, hx, hiP, ContinuousLinearMap.comp_apply] using hderiv.symm

private theorem kineticSoftEquation_phaseGradQ {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : ContDiff ℝ 1 φ) (x : GKEK.Phase d) :
    GKEK.gradQ (fun z => φ z.2) (0, x) = GKEK.Phase.q (gradient φ x) := by
  have hinner (q : GKEK.Pos d) :
      inner ℝ q (GKEK.gradQ (fun z => φ z.2) (0, x)) =
        inner ℝ (GKEK.Phase.q (gradient φ x)) q := by
    have hgrad : inner ℝ (gradient φ x) (GKEK.Phase.mk q 0) =
        fderiv ℝ φ x (GKEK.Phase.mk q 0) := inner_gradient_left
    calc
      inner ℝ q (GKEK.gradQ (fun z => φ z.2) (0, x)) =
          fderiv ℝ (fun y : GKEK.Pos d => φ (GKEK.Phase.mk y x.p)) x.q q := by
            change inner ℝ q (gradient (fun y : GKEK.Pos d =>
              φ (GKEK.Phase.mk y x.p)) x.q) = _
            rw [real_inner_comm]
            exact inner_gradient_left
      _ = fderiv ℝ φ x (GKEK.Phase.mk q 0) :=
            (kineticSoftEquation_fderivQSlice φ hφ x q).symm
      _ = inner ℝ (gradient φ x) (GKEK.Phase.mk q 0) := hgrad.symm
      _ = inner ℝ (GKEK.Phase.q (gradient φ x)) q := by
            rw [WithLp.prod_inner_apply]
            simp [GKEK.Phase.mk, GKEK.Phase.q]
  ext i
  have hi := hinner (EuclideanSpace.single i 1)
  simpa only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    map_one, one_mul, starRingEnd_apply, star_trivial] using hi

private theorem kineticSoftEquation_phaseGradP {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : ContDiff ℝ 1 φ) (x : GKEK.Phase d) :
    GKEK.gradP (fun z => φ z.2) (0, x) = GKEK.Phase.p (gradient φ x) := by
  have hinner (p : GKEK.Pos d) :
      inner ℝ p (GKEK.gradP (fun z => φ z.2) (0, x)) =
        inner ℝ (GKEK.Phase.p (gradient φ x)) p := by
    have hgrad : inner ℝ (gradient φ x) (GKEK.Phase.mk 0 p) =
        fderiv ℝ φ x (GKEK.Phase.mk 0 p) := inner_gradient_left
    calc
      inner ℝ p (GKEK.gradP (fun z => φ z.2) (0, x)) =
          fderiv ℝ (fun y : GKEK.Pos d => φ (GKEK.Phase.mk x.q y)) x.p p := by
            change inner ℝ p (gradient (fun y : GKEK.Pos d =>
              φ (GKEK.Phase.mk x.q y)) x.p) = _
            rw [real_inner_comm]
            exact inner_gradient_left
      _ = fderiv ℝ φ x (GKEK.Phase.mk 0 p) :=
            (kineticSoftEquation_fderivPSlice φ hφ x p).symm
      _ = inner ℝ (gradient φ x) (GKEK.Phase.mk 0 p) := hgrad.symm
      _ = inner ℝ (GKEK.Phase.p (gradient φ x)) p := by
            rw [WithLp.prod_inner_apply]
            simp [GKEK.Phase.mk, GKEK.Phase.p]
  ext i
  have hi := hinner (EuclideanSpace.single i 1)
  simpa only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    map_one, one_mul, starRingEnd_apply, star_trivial] using hi

private theorem kineticSoftEquation_testGradQContinuous {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    Continuous (fun x => GKEK.gradQ (fun z => φ z.2) (0, x)) := by
  rw [show (fun x : GKEK.Phase d => GKEK.gradQ (fun z => φ z.2) (0, x)) =
    fun x => GKEK.Phase.q (gradient φ x) from funext fun x =>
      kineticSoftEquation_phaseGradQ φ (hφ.of_le (by norm_num)) x]
  have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous ((Prod.fst : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d) ∘ WithLp.ofLp)
    exact continuous_fst.comp (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).continuous
  have hgrad : Continuous (gradient φ) := by
    change Continuous ((InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm ∘ fderiv ℝ φ)
    exact (InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm.continuous.comp
      (hφ.continuous_fderiv (by norm_num))
  exact hq.comp hgrad

private theorem kineticSoftEquation_testGradPContinuous {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    Continuous (fun x => GKEK.gradP (fun z => φ z.2) (0, x)) := by
  rw [show (fun x : GKEK.Phase d => GKEK.gradP (fun z => φ z.2) (0, x)) =
    fun x => GKEK.Phase.p (gradient φ x) from funext fun x =>
      kineticSoftEquation_phaseGradP φ (hφ.of_le (by norm_num)) x]
  have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous ((Prod.snd : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d) ∘ WithLp.ofLp)
    exact continuous_snd.comp (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).continuous
  have hgrad : Continuous (gradient φ) := by
    change Continuous ((InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm ∘ fderiv ℝ φ)
    exact (InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm.continuous.comp
      (hφ.continuous_fderiv (by norm_num))
  exact hp.comp hgrad

private def kineticSoftEquation_momentumInclusion {d : ℕ} :
    GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))

private theorem kineticSoftEquation_momentumInclusion_apply {d : ℕ}
    (p : GKEK.Pos d) :
    kineticSoftEquation_momentumInclusion p = GKEK.Phase.mk 0 p := by
  simp [kineticSoftEquation_momentumInclusion, GKEK.Phase.mk]

private theorem kineticSoftEquation_lapPFormula {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : ContDiff ℝ 2 φ) (x : GKEK.Phase d) :
    GKEK.lapP (fun z => φ z.2) (0, x) =
      ∑ i : Fin d, iteratedFDeriv ℝ 2 φ x
        ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
          GKEK.Phase.mk 0 (EuclideanSpace.single i 1)] := by
  classical
  let s := kineticSoftEquation_momentumInclusion (d := d)
  let c : GKEK.Phase d := GKEK.Phase.mk x.q 0
  let gc : GKEK.Phase d → ℝ := fun z => φ (c + z)
  let slice : GKEK.Pos d → ℝ := fun p => gc (s p)
  have hgc : ContDiff ℝ 2 gc := hφ.comp (by fun_prop)
  have hslice : (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) = slice := by
    funext p
    change φ (GKEK.Phase.mk x.q p) = φ (c + s p)
    congr 1
    simp [c, s, kineticSoftEquation_momentumInclusion_apply, GKEK.Phase.mk,
      ← WithLp.toLp_add]
  rw [GKEK.lapP, hslice]
  change Laplacian.laplacian slice x.p = _
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis slice
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp only [EuclideanSpace.basisFun_apply]
  change (∑ i : Fin d, iteratedFDeriv ℝ 2 slice x.p
      ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]) = _
  apply Finset.sum_congr rfl
  intro i hi
  have hcomp : iteratedFDeriv ℝ 2 slice x.p
      ![(EuclideanSpace.basisFun (Fin d) ℝ) i, (EuclideanSpace.basisFun (Fin d) ℝ) i] =
      iteratedFDeriv ℝ 2 gc (s x.p)
        ![s ((EuclideanSpace.basisFun (Fin d) ℝ) i),
          s ((EuclideanSpace.basisFun (Fin d) ℝ) i)] := by
    rw [show slice = gc ∘ s from rfl]
    rw [s.iteratedFDeriv_comp_right hgc x.p (i := 2) (by norm_num)]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      EuclideanSpace.basisFun_apply]
    congr 1
    funext j
    fin_cases j <;> rfl
  simp only [EuclideanSpace.basisFun_apply] at hcomp
  rw [hcomp, iteratedFDeriv_comp_add_left]
  congr 2
  simp only [GKEK.Phase.mk, kineticSoftEquation_momentumInclusion_apply, c, s]
  rw [← WithLp.toLp_add]
  simp only [Prod.mk_add_mk, zero_add, add_zero]
  change WithLp.toLp 2 (WithLp.ofLp x) = x
  exact WithLp.toLp_ofLp 2 x

private theorem kineticSoftEquation_testLapPContinuous {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    Continuous (fun x => GKEK.lapP (fun z => φ z.2) (0, x)) := by
  rw [show (fun x : GKEK.Phase d => GKEK.lapP (fun z => φ z.2) (0, x)) =
    fun x => ∑ i : Fin d, iteratedFDeriv ℝ 2 φ x
      ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
        GKEK.Phase.mk 0 (EuclideanSpace.single i 1)] from funext fun x =>
      kineticSoftEquation_lapPFormula φ (hφ.of_le (by norm_num)) x]
  have hiter : Continuous (iteratedFDeriv ℝ 2 φ) :=
    hφ.continuous_iteratedFDeriv (by norm_num)
  have hterm (i : Fin d) : Continuous (fun x : GKEK.Phase d =>
      iteratedFDeriv ℝ 2 φ x
        ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
          GKEK.Phase.mk 0 (EuclideanSpace.single i 1)]) := by
    let v : Fin 2 → GKEK.Phase d :=
      ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
        GKEK.Phase.mk 0 (EuclideanSpace.single i 1)]
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => GKEK.Phase d) ℝ v).continuous).comp
      hiter
  have hsum : ∀ s : Finset (Fin d), Continuous (fun x : GKEK.Phase d =>
      ∑ i ∈ s, iteratedFDeriv ℝ 2 φ x
        ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
          GKEK.Phase.mk 0 (EuclideanSpace.single i 1)]) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simpa using (continuous_const : Continuous (fun _ : GKEK.Phase d => (0 : ℝ)))
    | @insert i s hi ih =>
        apply Continuous.congr ((hterm i).add ih)
        intro x
        rw [Finset.sum_insert hi]
        simp only [Pi.add_apply]
  simpa using hsum Finset.univ

private theorem kineticSoftEquation_testAdjointBoundOnSupport {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (γ ε : ℝ)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ tsupport φ,
      ‖GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x‖ ≤ C := by
  let K := tsupport φ
  have hK : IsCompact K := hφ.2
  have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous ((Prod.fst : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d) ∘ WithLp.ofLp)
    exact continuous_fst.comp (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).continuous
  have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous ((Prod.snd : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d) ∘ WithLp.ofLp)
    exact continuous_snd.comp (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).continuous
  let Q : GKEK.Phase d → GKEK.Pos d := fun x =>
    GKEK.gradQ (fun z => φ z.2) (0, x)
  let P : GKEK.Phase d → GKEK.Pos d := fun x =>
    GKEK.gradP (fun z => φ z.2) (0, x)
  let L : GKEK.Phase d → ℝ := fun x => GKEK.lapP (fun z => φ z.2) (0, x)
  obtain ⟨Bp, hBp⟩ := hK.exists_bound_of_continuousOn
    (continuous_norm.comp hp).continuousOn
  obtain ⟨Bq, hBq⟩ := hK.exists_bound_of_continuousOn
    (continuous_norm.comp (kineticSoftEquation_testGradQContinuous φ hφ.1)).continuousOn
  obtain ⟨Br, hBr⟩ := hK.exists_bound_of_continuousOn
    (continuous_norm.comp (kineticSoftEquation_testGradPContinuous φ hφ.1)).continuousOn
  obtain ⟨Bc, hBc⟩ := hK.exists_bound_of_continuousOn
    (continuous_norm.comp (hφ.1.continuous)).continuousOn
  obtain ⟨Bl, hBl⟩ := hK.exists_bound_of_continuousOn
    (continuous_norm.comp (kineticSoftEquation_testLapPContinuous φ hφ.1)).continuousOn
  obtain ⟨Bu, hBu, hBuK⟩ := kineticSoftEquation_gradientBoundOnCompact U hUlip K hK
  let Cp := max 0 Bp
  let Cq := max 0 Bq
  let Cr := max 0 Br
  let Cc := max 0 Bc
  let Cl := max 0 Bl
  let Cu := Bu
  let C : ℝ := Cp * Cq + (Cu + |γ| * Cp) * Cr + |γ| * (d : ℝ) * Cc +
    |γ| * |ε| * Cl
  have hCp : 0 ≤ Cp := le_max_left _ _
  have hCq : 0 ≤ Cq := le_max_left _ _
  have hCr : 0 ≤ Cr := le_max_left _ _
  have hCc : 0 ≤ Cc := le_max_left _ _
  have hCl : 0 ≤ Cl := le_max_left _ _
  have hCu : 0 ≤ Cu := hBu
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    positivity
  · intro x hxK
    have hpB : ‖x.p‖ ≤ Cp := by
      have hb : ‖x.p‖ ≤ Bp := by simpa using hBp x hxK
      exact hb.trans (le_max_right 0 Bp)
    have hqB : ‖Q x‖ ≤ Cq := by
      have hb : ‖Q x‖ ≤ Bq := by simpa [Q] using hBq x hxK
      exact hb.trans (le_max_right 0 Bq)
    have hrB : ‖P x‖ ≤ Cr := by
      have hb : ‖P x‖ ≤ Br := by simpa [P] using hBr x hxK
      exact hb.trans (le_max_right 0 Br)
    have hcB : ‖φ x‖ ≤ Cc := by
      have hb : ‖φ x‖ ≤ Bc := by simpa using hBc x hxK
      exact hb.trans (le_max_right 0 Bc)
    have hlB : ‖L x‖ ≤ Cl := by
      have hb : ‖L x‖ ≤ Bl := by simpa [L] using hBl x hxK
      exact hb.trans (le_max_right 0 Bl)
    have huB : ‖gradient U x.q‖ ≤ Cu := hBuK x hxK
    have hdrift : ‖gradient U x.q + γ • x.p‖ ≤ Cu + |γ| * Cp := by
      calc
        ‖gradient U x.q + γ • x.p‖ ≤ ‖gradient U x.q‖ + ‖γ • x.p‖ := norm_add_le _ _
        _ = ‖gradient U x.q‖ + |γ| * ‖x.p‖ := by
          rw [norm_smul, Real.norm_eq_abs]
        _ ≤ Cu + |γ| * Cp := add_le_add huB
          (mul_le_mul_of_nonneg_left hpB (abs_nonneg γ))
    have hqterm : |inner ℝ x.p (Q x)| ≤ Cp * Cq := by
      calc
        |inner ℝ x.p (Q x)| ≤ ‖x.p‖ * ‖Q x‖ := abs_real_inner_le_norm _ _
        _ ≤ Cp * Cq := mul_le_mul hpB hqB (norm_nonneg _) hCp
    have hpterm : |inner ℝ (gradient U x.q + γ • x.p) (P x)| ≤
        (Cu + |γ| * Cp) * Cr := by
      calc
        |inner ℝ (gradient U x.q + γ • x.p) (P x)| ≤
            ‖gradient U x.q + γ • x.p‖ * ‖P x‖ := abs_real_inner_le_norm _ _
        _ ≤ (Cu + |γ| * Cp) * Cr :=
          mul_le_mul hdrift hrB (norm_nonneg (P x)) (by positivity)
    have hcTerm : |γ * (d : ℝ) * φ x| ≤ |γ| * (d : ℝ) * Cc := by
      have hdnonneg : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
      have hφabs : |φ x| ≤ Cc := by simpa only [Real.norm_eq_abs] using hcB
      calc
        |γ * (d : ℝ) * φ x| = |γ| * (d : ℝ) * |φ x| := by
          rw [abs_mul, abs_mul]
          rw [abs_of_nonneg hdnonneg]
        _ ≤ |γ| * (d : ℝ) * Cc :=
          mul_le_mul_of_nonneg_left hφabs (mul_nonneg (abs_nonneg γ) hdnonneg)
    have hlTerm : |γ * ε * L x| ≤ |γ| * |ε| * Cl := by
      have hLabs : |L x| ≤ Cl := by simpa only [Real.norm_eq_abs] using hlB
      calc
        |γ * ε * L x| = |γ| * |ε| * |L x| := by rw [abs_mul, abs_mul]
        _ ≤ |γ| * |ε| * Cl :=
          mul_le_mul_of_nonneg_left hLabs (mul_nonneg (abs_nonneg γ) (abs_nonneg ε))
    have hsum : |(-inner ℝ x.p (Q x)) +
        inner ℝ (gradient U x.q + γ • x.p) (P x) +
        γ * (d : ℝ) * φ x + γ * ε * L x| ≤
        |inner ℝ x.p (Q x)| +
          |inner ℝ (gradient U x.q + γ • x.p) (P x)| +
          |γ * (d : ℝ) * φ x| + |γ * ε * L x| := by
      calc
        _ ≤ |(-inner ℝ x.p (Q x)) +
            inner ℝ (gradient U x.q + γ • x.p) (P x) + γ * (d : ℝ) * φ x| +
            |γ * ε * L x| := abs_add_le _ _
        _ ≤ |(-inner ℝ x.p (Q x)) +
              inner ℝ (gradient U x.q + γ • x.p) (P x)| +
              |γ * (d : ℝ) * φ x| + |γ * ε * L x| := by
              exact add_le_add (abs_add_le _ _) le_rfl
        _ ≤ |inner ℝ x.p (Q x)| +
              |inner ℝ (gradient U x.q + γ • x.p) (P x)| +
              |γ * (d : ℝ) * φ x| + |γ * ε * L x| := by
              have hab := abs_add_le (-inner ℝ x.p (Q x))
                (inner ℝ (gradient U x.q + γ • x.p) (P x))
              simpa only [abs_neg] using
                add_le_add (add_le_add hab le_rfl) le_rfl
    change |GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x| ≤ C
    rw [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
      GKEK.spatialLebesgueAdjoint]
    have hnorm : |(-inner ℝ x.p (Q x)) +
        inner ℝ (gradient U x.q + γ • x.p) (P x) +
        γ * (d : ℝ) * φ x + γ * ε * L x| ≤ C := by
      calc
        _ ≤ |inner ℝ x.p (Q x)| +
              |inner ℝ (gradient U x.q + γ • x.p) (P x)| +
              |γ * (d : ℝ) * φ x| + |γ * ε * L x| := hsum
        _ ≤ C := by
              dsimp [C]
              linarith [hqterm, hpterm, hcTerm, hlTerm]
    simpa [Q, P, L, C, abs_neg] using hnorm

set_option linter.style.haveILetI false in
private theorem kineticSoftEquation_testAdjointIntegrable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (γ ε : ℝ)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    Integrable (GKEK.phaseLebesgueAdjointFor .forward U γ ε φ) volume := by
  let K := tsupport φ
  let Q : GKEK.Phase d → GKEK.Pos d := fun x =>
    GKEK.gradQ (fun z => φ z.2) (0, x)
  let P : GKEK.Phase d → GKEK.Pos d := fun x =>
    GKEK.gradP (fun z => φ z.2) (0, x)
  let L : GKEK.Phase d → ℝ := fun x => GKEK.lapP (fun z => φ z.2) (0, x)
  have hQ : Measurable Q := (kineticSoftEquation_testGradQContinuous φ hφ.1).measurable
  have hP : Measurable P := (kineticSoftEquation_testGradPContinuous φ hφ.1).measurable
  have hL : Measurable L := (kineticSoftEquation_testLapPContinuous φ hφ.1).measurable
  have hφm : Measurable φ := hφ.1.continuous.measurable
  have hqm : Measurable (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) :=
    (WithLp.continuous_fst 2 _ _).measurable
  have hpm : Measurable (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
    (WithLp.continuous_snd 2 _ _).measurable
  have hgrad : Measurable (gradient U) := by
    change Measurable ((InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm ∘ fderiv ℝ U)
    exact (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.continuous.measurable.comp
      (measurable_fderiv ℝ U)
  have hgradq : Measurable (fun x : GKEK.Phase d => gradient U x.q) := hgrad.comp hqm
  have hOmeas : Measurable (GKEK.phaseLebesgueAdjointFor .forward U γ ε φ) := by
    change Measurable (fun x =>
      -inner ℝ x.p (Q x) + inner ℝ (gradient U x.q + γ • x.p) (P x) +
        γ * (d : ℝ) * φ x + γ * ε * L x)
    fun_prop
  let O : GKEK.Phase d → ℝ :=
    fun x => GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x
  have hOsm : AEStronglyMeasurable O volume := by
    exact hOmeas.aestronglyMeasurable
  have hKcompact : IsCompact K := hφ.2
  obtain ⟨C, hC, hBound⟩ :=
    kineticSoftEquation_testAdjointBoundOnSupport U hUlip γ ε φ hφ
  have hOintK : IntegrableOn O K volume := by
    change Integrable O (volume.restrict K)
    letI instKineticSoftEquationTestFinite : IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa using hKcompact.measure_lt_top⟩
    have hmem : MemLp O (2 : ℝ≥0∞) (volume.restrict K) := by
      apply MemLp.of_bound hOsm.restrict C
      filter_upwards [ae_restrict_mem hKcompact.measurableSet] with x hx
      have hxK : x ∈ tsupport φ := by simpa [K] using hx
      simpa [O, norm_neg] using hBound x hxK
    exact hmem.integrable (by norm_num)
  have hOsupport : Function.support O ⊆ K := by
    intro x hx
    have hxφ : x ∈ Function.support
        (GKEK.phaseLebesgueAdjointFor .forward U γ ε φ) := by
      simpa [O, Function.mem_support] using hx
    exact kineticSoftEquation_testAdjointSupport U γ ε φ hφ hxφ
  exact (integrableOn_iff_integrable_of_support_subset hOsupport).mp hOintK

set_option linter.style.haveILetI false in
private theorem kineticSoftEquation_locallyIntegrableOfBounded {d : ℕ}
    (f : GKEK.Phase d → ℝ) (hf : AEStronglyMeasurable f volume)
    (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) :
    LocallyIntegrableOn f (Set.univ : Set (GKEK.Phase d)) volume := by
  rw [locallyIntegrableOn_iff isOpen_univ.isLocallyClosed]
  intro K hKsub hK
  letI instKineticSoftEquationLocallyFinite : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  have hmem : MemLp f (2 : ℝ≥0∞) (volume.restrict K) := by
    apply MemLp.of_bound hf.restrict C
    filter_upwards [] with x
    exact hC x
  exact hmem.integrable (by norm_num)

private theorem kineticSoftEquation_hLocallyIntegrable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hUlip : LocallyLipschitz U)
    (h : GKEK.Phase d → ℝ) (hmem : MemLp h (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (hrange : ∀ x, 0 ≤ h x ∧ h x ≤ 1) :
    LocallyIntegrableOn h (Set.univ : Set (GKEK.Phase d)) volume := by
  have hac := kineticSoftEquation_volumeAbsolutelyContinuousGibbs U ε hUlip
  have hsm : AEStronglyMeasurable h volume := hmem.aestronglyMeasurable.mono_ac hac
  apply kineticSoftEquation_locallyIntegrableOfBounded h hsm 1
  intro x
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [hrange x], (hrange x).2⟩

private theorem kineticSoftEquation_sourceLocallyIntegrable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε k : ℝ) (hUlip : LocallyLipschitz U)
    (hk : 0 < k)
    (A B : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D})
    (h : GKEK.Phase d → ℝ) (hmem : MemLp h (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (hrange : ∀ x, 0 ≤ h x ∧ h x ≤ 1) :
    LocallyIntegrableOn
      (fun x => k * A.1.indicator (fun _ => (1 : ℝ)) x -
        k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * h x)
      (Set.univ : Set (GKEK.Phase d)) volume := by
  let r : GKEK.Phase d → ℝ := fun x =>
    k * A.1.indicator (fun _ => (1 : ℝ)) x -
      k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * h x
  have hac := kineticSoftEquation_volumeAbsolutelyContinuousGibbs U ε hUlip
  have hsm : AEStronglyMeasurable h volume := hmem.aestronglyMeasurable.mono_ac hac
  have hAclosed : IsClosed A.1 := by
    rcases A.2 with ⟨Ω, _, hAeq⟩
    rw [hAeq]
    exact isClosed_closure
  have hAmeas : MeasurableSet A.1 := hAclosed.measurableSet
  have hSmeas : MeasurableSet (interior A.1 ∪ interior B.1) :=
    isOpen_interior.measurableSet.union isOpen_interior.measurableSet
  have hAind : Measurable (A.1.indicator (fun _ => (1 : ℝ))) :=
    measurable_const.indicator hAmeas
  have hSind : Measurable
      ((interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ))) :=
    measurable_const.indicator hSmeas
  have hrsm : AEStronglyMeasurable r volume := by
    apply AEStronglyMeasurable.congr (f := r)
    · fun_prop
    · filter_upwards [] with x
      rfl
  have hrbound : ∀ x, ‖r x‖ ≤ 2 * k := by
    intro x
    have hA : ‖A.1.indicator (fun _ => (1 : ℝ)) x‖ ≤ 1 := by
      by_cases hx : x ∈ A.1 <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
    have hS : ‖(interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x‖ ≤ 1 := by
      by_cases hx : x ∈ interior A.1 ∪ interior B.1 <;>
        simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
    have hh : ‖h x‖ ≤ 1 := by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [(hrange x).1], (hrange x).2⟩
    calc
      ‖r x‖ ≤ ‖k * A.1.indicator (fun _ => (1 : ℝ)) x‖ +
          ‖k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * h x‖ :=
        norm_sub_le _ _
      _ = ‖k‖ * ‖A.1.indicator (fun _ => (1 : ℝ)) x‖ +
          ‖k‖ * ‖(interior A.1 ∪ interior B.1).indicator
            (fun _ => (1 : ℝ)) x‖ * ‖h x‖ := by
        rw [norm_mul, norm_mul, norm_mul]
      _ ≤ k * 1 + k * (1 * 1) := by
        have hkN : ‖k‖ = k := by rw [Real.norm_eq_abs, abs_of_pos hk]
        rw [hkN]
        exact add_le_add
          (mul_le_mul_of_nonneg_left hA hk.le)
          (calc
            k * ‖(interior A.1 ∪ interior B.1).indicator
                (fun _ => (1 : ℝ)) x‖ * ‖h x‖ =
                k * (‖(interior A.1 ∪ interior B.1).indicator
                  (fun _ => (1 : ℝ)) x‖ * ‖h x‖) := by ring
            _ ≤ k * (1 * 1) := by
              apply mul_le_mul_of_nonneg_left _ hk.le
              exact mul_le_mul hS hh (norm_nonneg (h x)) (by norm_num))
      _ = k + k := by ring
      _ = 2 * k := by ring
  have hrLoc := kineticSoftEquation_locallyIntegrableOfBounded r hrsm (2 * k) hrbound
  simpa [r] using hrLoc

private theorem kineticSoftEquation_unitAverageBounds {d : ℕ}
    (u : ℝ → GKEK.Phase d → ℝ)
    (huMono : ∀ t s, 0 < t → 0 < s → ∀ x,
      0 ≤ u t x ∧ u t x ≤ u (t + s) x ∧ u (t + s) x ≤ 1)
    (hcont : ContinuousOn (Function.uncurry u)
      (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))))
    (T : ℝ) (hT : 0 < T) (x : GKEK.Phase d) :
    u T x ≤ (∫ t in Icc T (T + 1), u t x ∂volume) ∧
      (∫ t in Icc T (T + 1), u t x ∂volume) ≤ u (T + 1) x := by
  let f : ℝ → ℝ := fun t => u t x
  have hcontf : ContinuousOn f (Icc T (T + 1)) := by
    have hmap : ContinuousOn (fun t : ℝ => (t, x)) (Icc T (T + 1)) := by
      fun_prop
    have hmaps : MapsTo (fun t : ℝ => (t, x)) (Icc T (T + 1))
        (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
      intro t ht
      exact ⟨lt_of_lt_of_le hT ht.1, Set.mem_univ _⟩
    have hcomp := hcont.comp hmap hmaps
    convert hcomp using 1; ext t; rfl
  have hfi : IntervalIntegrable f volume T (T + 1) :=
    ContinuousOn.intervalIntegrable_of_Icc (by linarith) hcontf
  have hmonoLo : ∀ t ∈ Icc T (T + 1), f T ≤ f t := by
    intro t ht
    by_cases hEq : t = T
    · simp [f, hEq]
    · have hTt : T < t := lt_of_le_of_ne ht.1 (Ne.symm hEq)
      have hs : 0 < t - T := sub_pos.mpr hTt
      have h := (huMono T (t - T) hT hs x).2.1
      have harg : T + (t - T) = t := by ring
      simpa [f, harg] using h
  have hmonoHi : ∀ t ∈ Icc T (T + 1), f t ≤ f (T + 1) := by
    intro t ht
    by_cases hEq : t = T + 1
    · simp [f, hEq]
    · have htHi : t < T + 1 := lt_of_le_of_ne ht.2 hEq
      have htpos : 0 < t := lt_of_lt_of_le hT ht.1
      have hs : 0 < T + 1 - t := sub_pos.mpr htHi
      have h := (huMono t (T + 1 - t) htpos hs x).2.1
      have harg : t + (T + 1 - t) = T + 1 := by ring
      simpa [f, harg] using h
  have hLoConstInt : IntervalIntegrable (fun _ : ℝ => f T) volume T (T + 1) :=
    intervalIntegrable_const
  have hLoInt := intervalIntegral.integral_mono_on (μ := volume)
    (a := T) (b := T + 1) (by linarith) hLoConstInt hfi
    (fun t ht => hmonoLo t ht)
  have hHiConstInt : IntervalIntegrable (fun _ : ℝ => f (T + 1)) volume T (T + 1) :=
    intervalIntegrable_const
  have hHiInt := intervalIntegral.integral_mono_on (μ := volume)
    (a := T) (b := T + 1) (by linarith) hfi hHiConstInt
    hmonoHi
  have hLoConst : (∫ t in T..T + 1, (fun _ : ℝ => f T) t ∂volume) = f T := by
    simp
  have hHiConst : (∫ t in T..T + 1, (fun _ : ℝ => f (T + 1)) t ∂volume) = f (T + 1) := by
    simp
  have hIcc : (∫ t in Icc T (T + 1), f t ∂volume) =
      ∫ t in T..T + 1, f t ∂volume := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : T ≤ T + 1)]
  constructor
  · rw [show u T x = f T by rfl, hIcc]
    rw [← hLoConst]
    exact hLoInt
  · rw [show u (T + 1) x = f (T + 1) by rfl, hIcc]
    rw [← hHiConst]
    exact hHiInt

private theorem kineticSoftEquation_integrableOfBound {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (f : X → ℝ)
    (hf : AEStronglyMeasurable f μ) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) :
    Integrable f μ := by
  have hmem : MemLp f (2 : ℝ≥0∞) μ := by
    apply MemLp.of_bound hf C
    filter_upwards [] with x
    exact hC x
  exact hmem.integrable (by norm_num)

private theorem kineticSoftEquation_integralEqOfSupportSubset
    {X : Type*} [MeasurableSpace X] {f : X → ℝ} {K : Set X}
    (μ : Measure X) (hK : MeasurableSet K) (hfs : Function.support f ⊆ K) :
    ∫ x, f x ∂μ = ∫ x in K, f x ∂μ := by
  have hEq : f =ᵐ[μ] K.indicator f := by
    filter_upwards [] with x
    by_cases hx : x ∈ K
    · simp [hx]
    · have hxnot : x ∉ Function.support f := fun h => hx (hfs h)
      simp [Set.indicator, hx, Function.notMem_support.mp hxnot]
  rw [← MeasureTheory.integral_indicator hK]
  exact MeasureTheory.integral_congr_ae hEq

set_option linter.style.haveILetI false in
/-- Equation (ca:eq:kinetic-soft-equation), proved by unit-window integration and passage to the
limit. -/
theorem kineticSoftEquation {d : ℕ}
    (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε k : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hk : 0 < k)
    (A B : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (u uStar : ℝ → GKEK.Phase d → ℝ)
    (h : GKEK.Phase d → ℝ)
    (hpen : IsKineticParabolicPenalty hd U hUlip hU0 hUconf γ ε A B hAB ⟨k, hk⟩ u uStar)
    (hcont : ContinuousOn (Function.uncurry u)
      (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))))
    (hpoint : ∀ x, Tendsto (fun t => u t x) atTop (𝓝 (h x)))
    (hL2 : Tendsto (fun t => ∫ x, (u t x - h x) ^ 2 ∂GKEK.gibbs U ε)
      atTop (𝓝 0)) :
    GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε h
      (fun x => k * A.1.indicator (fun _ => (1 : ℝ)) x -
        k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * h x) := by
  classical
  have _hL2Used := hL2
  have hUconf' : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
    rcases hUconf with ⟨c, hc, C, hC, hconf⟩
    exact ⟨c, C, hc, hC, hconf⟩
  have hVolGibbs := kineticSoftEquation_volumeAbsolutelyContinuousGibbs U ε hUlip
  rcases kineticSoftTimeMonotonicity hd U hUlip hU0 hUconf γ ε hγ hε A B hAB
      ⟨k, hk⟩ u uStar hpen with
    ⟨uRep, uStarRep, hRep, hStar, hRepEvery, hRepCont, hStarCont,
      hRepAE, hRepMono, hRepLimits, hRepL2, hStarL2, hRepMem, hStarMem, hRepBounds⟩
  have huRepEq : ∀ t, 0 < t → uRep t = u t := by
    intro t ht
    have hEq : uRep t =ᵐ[volume] u t := hVolGibbs.ae_eq (hRepAE t ht).1
    exact Measure.eq_of_ae_eq (μ := volume) hEq
      (kineticSoftEquation_sliceContinuous uRep hRepCont ht)
      (kineticSoftEquation_sliceContinuous u hcont ht)
  let Tseq : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hTseq : Tendsto Tseq atTop atTop := by
    dsimp [Tseq]
    exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hRepEq : hRep = h := by
    funext x
    have hlimRep : Tendsto (fun n => uRep (Tseq n) x) atTop (𝓝 (hRep x)) :=
      (hRepLimits x).1.comp hTseq
    have hlimRaw : Tendsto (fun n => u (Tseq n) x) atTop (𝓝 (h x)) :=
      (hpoint x).comp hTseq
    have heq : (fun n => uRep (Tseq n) x) =ᶠ[atTop]
        (fun n => u (Tseq n) x) := by
      filter_upwards [] with n
      exact congrFun (huRepEq (Tseq n) (by dsimp [Tseq]; positivity)) x
    exact tendsto_nhds_unique (Tendsto.congr' heq hlimRep) hlimRaw
  have hmem : MemLp h (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
    rw [← hRepEq]
    exact hRepMem
  have hrange : ∀ x, 0 ≤ h x ∧ h x ≤ 1 := by
    intro x
    have hx := hRepBounds x
    rw [← hRepEq]
    exact ⟨hx.1, hx.2.1⟩
  have huRange : ∀ t, 0 < t → ∀ x, 0 ≤ u t x ∧ u t x ≤ 1 := by
    intro t ht x
    have hm := hRepMono t 1 ht one_pos x
    have heq := congrFun (huRepEq t ht) x
    rw [← heq]
    exact ⟨hm.1, hm.2.1.trans hm.2.2.1⟩
  have huMono : ∀ t s, 0 < t → 0 < s → ∀ x,
      0 ≤ u t x ∧ u t x ≤ u (t + s) x ∧ u (t + s) x ≤ 1 := by
    intro t s ht hs x
    have hm := hRepMono t s ht hs x
    have heq₁ := congrFun (huRepEq t ht) x
    have heq₂ := congrFun (huRepEq (t + s) (by linarith)) x
    rw [← heq₁, ← heq₂]
    exact ⟨hm.1, hm.2.1, hm.2.2.1⟩
  have hhLoc := kineticSoftEquation_hLocallyIntegrable U ε hUlip h hmem hrange
  have hsourceLoc := kineticSoftEquation_sourceLocallyIntegrable U ε k hUlip hk
    A B h hmem hrange
  let g : ℝ × GKEK.Phase d → ℝ := fun z =>
    k * A.1.indicator (fun _ => (1 : ℝ)) z.2
  let κ : GKEK.Phase d → ℝ := fun x =>
    k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x
  let W : ℕ → GKEK.Phase d → ℝ := fun n x =>
    ∫ t in Icc (Tseq n) (Tseq n + 1), u t x ∂volume
  have huCauchy := kineticSoftEquation_globalForwardCauchy hd U hUlip hU0
    hUconf γ ε k hγ hε hk A B hAB u uStar hpen
  have hWeakW : ∀ n, GKEK.WeakNegativeGeneratorEquationOn .forward
      Set.univ U γ ε (W n)
      (fun x => u (Tseq n) x - u (Tseq n + 1) x +
        (∫ t in Icc (Tseq n) (Tseq n + 1), g (t, x) ∂volume) - κ x * W n x) := by
    intro n
    have hT : 0 < Tseq n + 2 := by dsimp [Tseq]; positivity
    have ht₁ : 0 ≤ Tseq n := by dsimp [Tseq]; positivity
    have ht₁₂ : Tseq n < Tseq n + 1 := by linarith
    have ht₂ : Tseq n + 1 ≤ Tseq n + 2 := by linarith
    have hwindow := GKEK.Internal.Wells.cauchy_time_integral .forward U hUlip hU0
      hUconf' γ ε (Tseq n + 2) hγ hε hT (fun _ => 0) g κ u huCauchy
      (Tseq n) (Tseq n + 1) ht₁ ht₁₂ ht₂
    simpa [W] using hwindow.1
  have hsourceAverage (n : ℕ) (x : GKEK.Phase d) :
      (∫ t in Icc (Tseq n) (Tseq n + 1), g (t, x) ∂volume) =
        k * A.1.indicator (fun _ => (1 : ℝ)) x := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : Tseq n ≤ Tseq n + 1)]
    simp [g, intervalIntegral.integral_const]
  have hTseq1 : Tendsto (fun n => Tseq n + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 hTseq
  have hWpoint : ∀ x, Tendsto (fun n => W n x) atTop (𝓝 (h x)) := by
    intro x
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      ((hpoint x).comp hTseq) ((hpoint x).comp hTseq1)
    · intro n
      exact (kineticSoftEquation_unitAverageBounds u huMono hcont
        (Tseq n) (by dsimp [Tseq]; positivity) x).1
    · intro n
      exact (kineticSoftEquation_unitAverageBounds u huMono hcont
        (Tseq n) (by dsimp [Tseq]; positivity) x).2
  have hWrange : ∀ n x, 0 ≤ W n x ∧ W n x ≤ 1 := by
    intro n x
    have havg := kineticSoftEquation_unitAverageBounds u huMono hcont
      (Tseq n) (by dsimp [Tseq]; positivity) x
    have hlow := huRange (Tseq n) (by dsimp [Tseq]; positivity) x
    have hhigh := huRange (Tseq n + 1) (by dsimp [Tseq]; positivity) x
    exact ⟨hlow.1.trans havg.1, havg.2.trans hhigh.2⟩
  refine ⟨isOpen_univ, hhLoc, hsourceLoc, ?_⟩
  intro φ hφ hφD
  let K : Set (GKEK.Phase d) := tsupport φ
  let O : GKEK.Phase d → ℝ :=
    GKEK.phaseLebesgueAdjointFor .forward U γ ε φ
  let source : GKEK.Phase d → ℝ := fun x =>
    k * A.1.indicator (fun _ => (1 : ℝ)) x -
      k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * h x
  let R : ℕ → GKEK.Phase d → ℝ := fun n x =>
    u (Tseq n) x - u (Tseq n + 1) x +
      k * A.1.indicator (fun _ => (1 : ℝ)) x - κ x * W n x
  let F : ℕ → GKEK.Phase d → ℝ := fun n x =>
    W n x * (-O x) - R n x * φ x
  let Flimit : GKEK.Phase d → ℝ := fun x => h x * (-O x) - source x * φ x
  have hKcompact : IsCompact K := by simpa [K, HasCompactSupport] using hφ.2
  have hKmeas : MeasurableSet K := hKcompact.measurableSet
  obtain ⟨CO, hCO, hObound⟩ :=
    kineticSoftEquation_testAdjointBoundOnSupport U hUlip γ ε φ hφ
  obtain ⟨Cφraw, hφbound⟩ := hKcompact.exists_bound_of_continuousOn
    (continuous_norm.comp hφ.1.continuous).continuousOn
  let Cφ : ℝ := max 0 Cφraw
  have hCφ : 0 ≤ Cφ := le_max_left _ _
  have hφbound' : ∀ x ∈ K, ‖φ x‖ ≤ Cφ := by
    intro x hx
    simpa only [Function.comp_apply, norm_norm] using
      (hφbound x hx).trans (le_max_right _ _)
  let C : ℝ := CO + (2 + 2 * k) * Cφ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hAclosed : IsClosed A.1 := by
    rcases A.2 with ⟨Ω, _, hAeq⟩
    rw [hAeq]
    exact isClosed_closure
  have hAindMeas : Measurable (A.1.indicator (fun _ => (1 : ℝ))) :=
    measurable_const.indicator hAclosed.measurableSet
  have hSindMeas : Measurable
      ((interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ))) :=
    measurable_const.indicator
      (isOpen_interior.measurableSet.union isOpen_interior.measurableSet)
  have hOint := kineticSoftEquation_testAdjointIntegrable U hUlip γ ε φ hφ
  have hOsm : AEStronglyMeasurable O (volume.restrict K) := by
    dsimp [O]
    exact hOint.restrict.aestronglyMeasurable
  have hsourceSeqPoint : ∀ x, Tendsto (fun n => R n x) atTop (𝓝 (source x)) := by
    intro x
    have hleft := (hpoint x).comp hTseq
    have hmiddle := (hpoint x).comp hTseq1
    have hright := hWpoint x
    have hconstA : Tendsto (fun _ : ℕ => k * A.1.indicator (fun _ => (1 : ℝ)) x)
        atTop (𝓝 (k * A.1.indicator (fun _ => (1 : ℝ)) x)) := tendsto_const_nhds
    have hconstS : Tendsto (fun _ : ℕ => κ x) atTop (𝓝 (κ x)) := tendsto_const_nhds
    have hsum := (hleft.sub hmiddle).add hconstA
    have hlast := hconstS.mul hright
    have hfinal := hsum.sub hlast
    simpa [R, source, κ] using hfinal
  have hFpoint : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (Flimit x)) := by
    intro x
    have hleft := hWpoint x
    have hright := hsourceSeqPoint x
    have hleftMul : Tendsto (fun n => W n x * (-O x)) atTop
        (𝓝 (h x * (-O x))) := by
      simpa using hleft.mul_const (-O x)
    have hrightMul : Tendsto (fun n => R n x * φ x) atTop
        (𝓝 (source x * φ x)) := by
      simpa using hright.mul_const (φ x)
    simpa [F, Flimit] using hleftMul.sub hrightMul
  let μK : Measure (GKEK.Phase d) := volume.restrict K
  letI instKineticSoftEquationCompactTestFinite : IsFiniteMeasure μK := ⟨by
    simpa [μK] using hKcompact.measure_lt_top⟩
  have hWloc : ∀ n, LocallyIntegrableOn (W n) Set.univ volume := by
    intro n
    exact (hWeakW n).2.1
  have hWint : ∀ n, Integrable (W n) μK := by
    intro n
    exact (hWloc n).integrableOn_compact_subset (Set.subset_univ K) hKcompact
  have hWsm : ∀ n, AEStronglyMeasurable (W n) μK := fun n => (hWint n).aestronglyMeasurable
  have hφsm : AEStronglyMeasurable φ μK :=
    hφ.1.continuous.measurable.aestronglyMeasurable.restrict
  have hTsm (t : ℝ) (ht : 0 < t) : AEStronglyMeasurable (u t) μK :=
    (kineticSoftEquation_sliceContinuous u hcont ht).measurable.aestronglyMeasurable.restrict
  have hAindSm : AEStronglyMeasurable
      (A.1.indicator (fun _ => (1 : ℝ))) μK := hAindMeas.aestronglyMeasurable.restrict
  have hSindSm : AEStronglyMeasurable
      ((interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ))) μK :=
    hSindMeas.aestronglyMeasurable.restrict
  have hRsm : ∀ n, AEStronglyMeasurable (R n) μK := by
    intro n
    have ht : 0 < Tseq n := by dsimp [Tseq]; positivity
    have ht1 : 0 < Tseq n + 1 := by dsimp [Tseq]; positivity
    have hTsm₀ := hTsm (Tseq n) ht
    have hTsm₁ := hTsm (Tseq n + 1) ht1
    dsimp [R, κ]
    fun_prop
  have hFsm : ∀ n, AEStronglyMeasurable (F n) μK := by
    intro n
    dsimp [F]
    fun_prop
  have hAindRange (x : GKEK.Phase d) :
      0 ≤ A.1.indicator (fun _ => (1 : ℝ)) x ∧
        A.1.indicator (fun _ => (1 : ℝ)) x ≤ 1 := by
    by_cases hx : x ∈ A.1 <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
  have hSindRange (x : GKEK.Phase d) :
      0 ≤ (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x ∧
        (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x ≤ 1 := by
    by_cases hx : x ∈ interior A.1 ∪ interior B.1 <;>
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
  have hκWbound (n : ℕ) (x : GKEK.Phase d) : ‖κ x * W n x‖ ≤ k := by
    have hs := hSindRange x
    have hw := hWrange n x
    have hprod : 0 ≤
        (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * W n x ∧
        (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * W n x ≤ 1 := by
      constructor
      · exact mul_nonneg hs.1 hw.1
      · calc
          (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * W n x ≤
              1 * W n x := mul_le_mul_of_nonneg_right hs.2 hw.1
          _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hw.2 (by norm_num)
          _ = 1 := one_mul _
    have hkappa : κ x * W n x = k *
        ((interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * W n x) := by
      dsimp [κ]
      ring
    rw [hkappa, norm_mul, Real.norm_eq_abs, abs_of_pos hk]
    rw [Real.norm_eq_abs, abs_of_nonneg hprod.1]
    calc
      k * ((interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * W n x) ≤
          k * 1 := mul_le_mul_of_nonneg_left hprod.2 hk.le
      _ = k := mul_one _
  have hRbound (n : ℕ) (x : GKEK.Phase d) : ‖R n x‖ ≤ 2 + 2 * k := by
    have hT := huRange (Tseq n) (by dsimp [Tseq]; positivity) x
    have hT1 := huRange (Tseq n + 1) (by dsimp [Tseq]; positivity) x
    have hTnorm : ‖u (Tseq n) x‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg hT.1]
      exact hT.2
    have hT1norm : ‖u (Tseq n + 1) x‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg hT1.1]
      exact hT1.2
    have hAterm : ‖k * A.1.indicator (fun _ => (1 : ℝ)) x‖ ≤ k := by
      by_cases hx : x ∈ A.1
      · simp [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_pos hk]
      · simpa only [Set.indicator_of_notMem hx, mul_zero, norm_zero] using hk.le
    have hdiff : ‖u (Tseq n) x - u (Tseq n + 1) x‖ ≤
        ‖u (Tseq n) x‖ + ‖u (Tseq n + 1) x‖ := norm_sub_le _ _
    have hR' : ‖R n x‖ ≤
        ‖u (Tseq n) x‖ + ‖u (Tseq n + 1) x‖ +
          ‖k * A.1.indicator (fun _ => (1 : ℝ)) x‖ + ‖κ x * W n x‖ := by
      dsimp [R]
      calc
        ‖(u (Tseq n) x - u (Tseq n + 1) x +
            k * A.1.indicator (fun _ => (1 : ℝ)) x) - κ x * W n x‖ ≤
            ‖u (Tseq n) x - u (Tseq n + 1) x +
              k * A.1.indicator (fun _ => (1 : ℝ)) x‖ + ‖κ x * W n x‖ := norm_sub_le _ _
        _ ≤ (‖u (Tseq n) x - u (Tseq n + 1) x‖ +
              ‖k * A.1.indicator (fun _ => (1 : ℝ)) x‖) + ‖κ x * W n x‖ := by
              exact add_le_add (norm_add_le _ _) le_rfl
        _ ≤ (‖u (Tseq n) x‖ + ‖u (Tseq n + 1) x‖ +
              ‖k * A.1.indicator (fun _ => (1 : ℝ)) x‖) + ‖κ x * W n x‖ := by
              exact add_le_add (add_le_add hdiff le_rfl) le_rfl
    calc
      ‖R n x‖ ≤
          ‖u (Tseq n) x‖ + ‖u (Tseq n + 1) x‖ +
            ‖k * A.1.indicator (fun _ => (1 : ℝ)) x‖ + ‖κ x * W n x‖ := hR'
      _ ≤ 1 + 1 + k + k := by
        exact add_le_add (add_le_add (add_le_add hTnorm hT1norm) hAterm)
          (hκWbound n x)
      _ = 2 + 2 * k := by ring
  have hFboundOnK (n : ℕ) (x : GKEK.Phase d) (hx : x ∈ K) : ‖F n x‖ ≤ C := by
    have hWnorm : ‖W n x‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (hWrange n x).1]
      exact (hWrange n x).2
    have hOb := hObound x (by simpa [K] using hx)
    have hφb := hφbound' x hx
    calc
      ‖F n x‖ ≤ ‖W n x * (-O x)‖ + ‖R n x * φ x‖ := norm_sub_le _ _
      _ ≤ CO + (2 + 2 * k) * Cφ := by
        apply add_le_add
        · calc
            ‖W n x * (-O x)‖ = ‖W n x‖ * ‖O x‖ := by rw [norm_mul, norm_neg]
            _ ≤ 1 * CO := mul_le_mul hWnorm hOb (norm_nonneg _) (by norm_num)
            _ = CO := one_mul _
        · calc
            ‖R n x * φ x‖ = ‖R n x‖ * ‖φ x‖ := norm_mul _ _
            _ ≤ (2 + 2 * k) * Cφ := mul_le_mul (hRbound n x) hφb
              (norm_nonneg _) (by positivity)
      _ = C := by rfl
  have hFdom : ∀ n, ∀ᵐ x ∂μK, ‖F n x‖ ≤ C := by
    intro n
    filter_upwards [ae_restrict_mem hKmeas] with x hx
    exact hFboundOnK n x hx
  have hFint : ∀ n, Integrable (F n) μK := by
    intro n
    have hmemF : MemLp (F n) (2 : ℝ≥0∞) μK := by
      apply MemLp.of_bound (hFsm n) C
      filter_upwards [ae_restrict_mem hKmeas] with x hx
      exact hFboundOnK n x hx
    exact hmemF.integrable (by norm_num)
  have hOsp : Function.support O ⊆ K := by
    intro x hx
    exact kineticSoftEquation_testAdjointSupport U γ ε φ hφ
      (by simpa [O] using hx)
  have hφsp : Function.support φ ⊆ K := by
    intro x hx
    exact subset_tsupport φ hx
  have hleftSupport (a : GKEK.Phase d → ℝ) :
      Function.support (fun x => a x * (-O x)) ⊆ K := by
    intro x hx
    by_contra hxK
    have hOzero : O x = 0 := by
      apply Function.notMem_support.mp
      intro hxO
      exact hxK (hOsp hxO)
    have hzero : a x * (-O x) = 0 := by simp [hOzero]
    exact (Function.mem_support.mp hx) hzero
  have hrightSupport (a : GKEK.Phase d → ℝ) :
      Function.support (fun x => a x * φ x) ⊆ K := by
    intro x hx
    by_contra hxK
    have hφzero : φ x = 0 := by
      apply Function.notMem_support.mp
      intro hxφ
      exact hxK (hφsp hxφ)
    have hzero : a x * φ x = 0 := by simp [hφzero]
    exact (Function.mem_support.mp hx) hzero
  have hFzero : ∀ n, ∫ x, F n x ∂μK = 0 := by
    intro n
    have htest := (hWeakW n).2.2.2 φ hφ hφD
    have hsourceFun :
        (fun x => u (Tseq n) x - u (Tseq n + 1) x +
          (∫ t in Icc (Tseq n) (Tseq n + 1), g (t, x) ∂volume) - κ x * W n x) = R n := by
      funext x
      simp only [R]
      rw [hsourceAverage n x]
    rw [hsourceFun] at htest
    have hleftFull := kineticSoftEquation_integralEqOfSupportSubset volume hKmeas
      (hleftSupport (W n))
    have hrightFull := kineticSoftEquation_integralEqOfSupportSubset volume hKmeas
      (hrightSupport (R n))
    have htestFull : (∫ x, W n x * (-O x) ∂volume) =
        ∫ x, R n x * φ x ∂volume := by
      simpa only [Measure.restrict_univ] using htest
    rw [hleftFull, hrightFull] at htestFull
    have htestK : (∫ x, W n x * (-O x) ∂μK) =
        ∫ x, R n x * φ x ∂μK := by simpa [μK] using htestFull
    have hleftSm : AEStronglyMeasurable (fun x => W n x * (-O x)) μK := by
      fun_prop
    have hrightSm : AEStronglyMeasurable (fun x => R n x * φ x) μK := by
      fun_prop
    have hleftInt : Integrable (fun x => W n x * (-O x)) μK := by
      have hmemLeft : MemLp (fun x => W n x * (-O x)) (2 : ℝ≥0∞) μK := by
        apply MemLp.of_bound hleftSm CO
        filter_upwards [ae_restrict_mem hKmeas] with x hx
        have hWnorm : ‖W n x‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_of_nonneg (hWrange n x).1]
          exact (hWrange n x).2
        have hOb := hObound x (by simpa [K] using hx)
        calc
          ‖W n x * (-O x)‖ = ‖W n x‖ * ‖O x‖ := by rw [norm_mul, norm_neg]
          _ ≤ 1 * CO := mul_le_mul hWnorm hOb (norm_nonneg _) (by norm_num)
          _ = CO := one_mul _
      exact hmemLeft.integrable (by norm_num)
    have hrightInt : Integrable (fun x => R n x * φ x) μK := by
      have hmemRight : MemLp (fun x => R n x * φ x) (2 : ℝ≥0∞) μK := by
        apply MemLp.of_bound hrightSm ((2 + 2 * k) * Cφ)
        filter_upwards [ae_restrict_mem hKmeas] with x hx
        calc
          ‖R n x * φ x‖ = ‖R n x‖ * ‖φ x‖ := norm_mul _ _
          _ ≤ (2 + 2 * k) * Cφ := mul_le_mul (hRbound n x)
            (hφbound' x hx) (norm_nonneg _) (by positivity)
      exact hmemRight.integrable (by norm_num)
    rw [show F n = (fun x => W n x * (-O x) - R n x * φ x) by
      funext x; rfl]
    rw [integral_sub hleftInt hrightInt, htestK]
    simp
  have hDCT : Tendsto (fun n => ∫ x, F n x ∂μK) atTop
      (𝓝 (∫ x, Flimit x ∂μK)) := by
    apply tendsto_integral_of_dominated_convergence (F := F) (f := Flimit)
      (bound := fun _ => C)
    · exact hFsm
    · exact integrable_const C
    · exact hFdom
    · filter_upwards [] with x
      exact hFpoint x
  have hzeroSeq : Tendsto (fun n => ∫ x, F n x ∂μK) atTop (𝓝 0) := by
    have heq : (fun n => ∫ x, F n x ∂μK) =ᶠ[atTop] fun _ => (0 : ℝ) := by
      filter_upwards [] with n
      exact hFzero n
    exact Tendsto.congr' heq.symm tendsto_const_nhds
  have hlimitZero : ∫ x, Flimit x ∂μK = 0 :=
    tendsto_nhds_unique hDCT hzeroSeq
  have hhsm : AEStronglyMeasurable h μK :=
    (hmem.aestronglyMeasurable.mono_ac hVolGibbs).restrict
  have hsourceSm : AEStronglyMeasurable source μK := by
    dsimp [source]
    fun_prop
  have hleftLimitSm : AEStronglyMeasurable (fun x => h x * (-O x)) μK := by
    fun_prop
  have hrightLimitSm : AEStronglyMeasurable (fun x => source x * φ x) μK := by
    fun_prop
  have hsourceBound (x : GKEK.Phase d) : ‖source x‖ ≤ 2 * k := by
    have hAterm : ‖k * A.1.indicator (fun _ => (1 : ℝ)) x‖ ≤ k := by
      by_cases hx : x ∈ A.1
      · simp [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_pos hk]
      · simpa only [Set.indicator_of_notMem hx, mul_zero, norm_zero] using hk.le
    have hSterm : ‖k * (interior A.1 ∪ interior B.1).indicator
        (fun _ => (1 : ℝ)) x * h x‖ ≤ k := by
      by_cases hx : x ∈ interior A.1 ∪ interior B.1
      · have hh := hrange x
        rw [Set.indicator_of_mem hx]
        simp only [mul_one]
        rw [norm_mul, Real.norm_eq_abs, abs_of_pos hk]
        rw [Real.norm_eq_abs, abs_of_nonneg hh.1]
        calc
          k * h x ≤ k * 1 := mul_le_mul_of_nonneg_left hh.2 hk.le
          _ = k := mul_one _
      · simpa only [Set.indicator_of_notMem hx, mul_zero, zero_mul, norm_zero] using hk.le
    calc
      ‖source x‖ ≤ ‖k * A.1.indicator (fun _ => (1 : ℝ)) x‖ +
          ‖k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * h x‖ :=
        norm_sub_le _ _
      _ ≤ k + k := add_le_add hAterm hSterm
      _ = 2 * k := by ring
  have hleftLimitInt : Integrable (fun x => h x * (-O x)) μK := by
    have hmemLeft : MemLp (fun x => h x * (-O x)) (2 : ℝ≥0∞) μK := by
      apply MemLp.of_bound hleftLimitSm CO
      filter_upwards [ae_restrict_mem hKmeas] with x hx
      have hhNorm : ‖h x‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (hrange x).1]
        exact (hrange x).2
      have hOb := hObound x (by simpa [K] using hx)
      calc
        ‖h x * (-O x)‖ = ‖h x‖ * ‖O x‖ := by rw [norm_mul, norm_neg]
        _ ≤ 1 * CO := mul_le_mul hhNorm hOb (norm_nonneg _) (by norm_num)
        _ = CO := one_mul _
    exact hmemLeft.integrable (by norm_num)
  have hrightLimitInt : Integrable (fun x => source x * φ x) μK := by
    have hmemRight : MemLp (fun x => source x * φ x) (2 : ℝ≥0∞) μK := by
      apply MemLp.of_bound hrightLimitSm ((2 * k) * Cφ)
      filter_upwards [ae_restrict_mem hKmeas] with x hx
      calc
        ‖source x * φ x‖ = ‖source x‖ * ‖φ x‖ := norm_mul _ _
        _ ≤ (2 * k) * Cφ := mul_le_mul (hsourceBound x)
          (hφbound' x hx) (norm_nonneg _) (by positivity)
    exact hmemRight.integrable (by norm_num)
  have hlimitSplit : (∫ x, Flimit x ∂μK) =
      (∫ x, h x * (-O x) ∂μK) - (∫ x, source x * φ x ∂μK) := by
    rw [show Flimit = (fun x => h x * (-O x) - source x * φ x) by
      funext x; rfl]
    exact integral_sub hleftLimitInt hrightLimitInt
  have hlimitTest : (∫ x, h x * (-O x) ∂μK) =
      ∫ x, source x * φ x ∂μK := by
    rw [hlimitZero] at hlimitSplit
    exact sub_eq_zero.mp hlimitSplit.symm
  have hleftLimitFull := kineticSoftEquation_integralEqOfSupportSubset volume hKmeas
    (hleftSupport h)
  have hrightLimitFull := kineticSoftEquation_integralEqOfSupportSubset volume hKmeas
    (hrightSupport source)
  have htestFull : (∫ x, h x * (-O x) ∂volume) =
      ∫ x, source x * φ x ∂volume := by
    calc
      _ = ∫ x in K, h x * (-O x) ∂volume := hleftLimitFull
      _ = ∫ x in K, source x * φ x ∂volume := by simpa [μK] using hlimitTest
      _ = _ := hrightLimitFull.symm
  simpa [source, O, Measure.restrict_univ] using htestFull

end GKEK.Internal.Capacity

end

