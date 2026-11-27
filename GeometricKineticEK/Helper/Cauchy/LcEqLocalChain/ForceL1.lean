/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.LcLemChainL2ForcePairing
public import GeometricKineticEK.Helper.Cauchy.LcEqSliceBound
public import GeometricKineticEK.Helper.Cauchy.LcEqMoll.WeightedStripLocal
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra
import Mathlib.MeasureTheory.Integral.Prod

/-! # Force commutator convergence in the localized chain rule -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Convolution ENNReal

namespace GKEK.Internal.Cauchy

private theorem lionsLocalChainForceDensityMomentumContDiff {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (q : Pos d) :
    ContDiff ℝ 1 (fun p : Pos d => GKEK.gibbsDensity U ε (Phase.mk q p)) := by
  have hnorm : ContDiff ℝ 1 (fun p : Pos d => ‖p‖ ^ 2) := contDiff_norm_sq ℝ
  have hham : ContDiff ℝ 1 (fun p : Pos d => U q + ‖p‖ ^ 2 / 2) :=
    contDiff_const.add (hnorm.div_const 2)
  have hρeq : (fun p : Pos d => GKEK.gibbsDensity U ε (Phase.mk q p)) =
      fun p => Real.exp (-(U q + ‖p‖ ^ 2 / 2) / ε) := by
    funext p
    simp [GKEK.gibbsDensity, GKEK.ham, Phase.mk, Phase.q, Phase.p]
  rw [hρeq]
  exact Real.contDiff_exp.comp (hham.neg.div_const ε)

private theorem lionsLocalChainPhasePLineCoord {d : ℕ}
    (i : Fin d) (x : Phase d) (s : ℝ) :
    Phase.mk x.q (x.p + s • EuclideanSpace.single i 1) =
      x + s • Phase.mk (0 : Pos d) (EuclideanSpace.single i 1) := by
  apply WithLp.ofLp_injective
  apply Prod.ext <;>
    simp [Phase.mk, Phase.q, Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul]

private theorem lionsLocalChainForceGradientComponent {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (χ : Phase d → ℝ) (hχ : ContDiff ℝ 1 χ)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (v : ℝ × Phase d → ℝ) (t : ℝ)
    (hvt : ContDiff ℝ 1 (fun x : Phase d => v (t, x)))
    (x : Phase d) (i : Fin d) :
    GKEK.gradP
        (fun y => χ y.2 * deriv β (v y) * GKEK.gibbsDensity U ε y.2)
        (t, x) i =
      (χ x * GKEK.gibbsDensity U ε x * deriv (deriv β) (v (t, x))) *
          GKEK.gradP v (t, x) i +
        (deriv β (v (t, x)) * GKEK.gibbsDensity U ε x) *
          GKEK.gradP (fun y => χ y.2) (t, x) i -
        (ε⁻¹ * χ x * deriv β (v (t, x)) * GKEK.gibbsDensity U ε x) * x.p i := by
  let e : Pos d := EuclideanSpace.single i 1
  let g : Pos d → ℝ := fun p =>
    χ (Phase.mk x.q p) * deriv β (v (t, Phase.mk x.q p)) *
      GKEK.gibbsDensity U ε (Phase.mk x.q p)
  have hphase : ContDiff ℝ 1 (fun p : Pos d => Phase.mk x.q p) := by
    change ContDiff ℝ 1 (fun p => WithLp.toLp 2 (x.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hχp : ContDiff ℝ 1 (fun p : Pos d => χ (Phase.mk x.q p)) :=
    hχ.comp hphase
  have hβ' : ContDiff ℝ 1 (deriv β) := hβ.deriv'
  have hvp : ContDiff ℝ 1 (fun p : Pos d => v (t, Phase.mk x.q p)) :=
    hvt.comp hphase
  have hρp := lionsLocalChainForceDensityMomentumContDiff U ε x.q
  have hg : ContDiff ℝ 1 g := by
    dsimp [g]
    exact (hχp.mul (hβ'.comp hvp)).mul hρp
  have hcurve : HasDerivAt (fun s : ℝ => x.p + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.p
  have hcomp :=
    (hg.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hcurve
  have hlineActual : HasDerivAt (fun s : ℝ => g (x.p + s • e))
      (fderiv ℝ g x.p e) 0 := by
    simpa [Function.comp_def] using hcomp
  have hgrad : GKEK.gradP
      (fun y => χ y.2 * deriv β (v y) * GKEK.gibbsDensity U ε y.2)
      (t, x) i = fderiv ℝ g x.p e := by
    change (gradient g x.p) i = _
    calc
      (gradient g x.p) i = inner ℝ e (gradient g x.p) := by
        rw [EuclideanSpace.inner_single_left]
        simp
      _ = fderiv ℝ g x.p e := by
        rw [real_inner_comm]
        exact inner_gradient_left
  have hknown := lionsForcePairingMomentumLineDerivative U ε hε χ hχ β hβ
    (fun y : Phase d => v (t, y)) hvt x i
  have hknown' : HasDerivAt (fun s : ℝ => g (x.p + s • e))
      ((χ x * GKEK.gibbsDensity U ε x * deriv (deriv β) (v (t, x))) *
          GKEK.gradP v (t, x) i +
        (deriv β (v (t, x)) * GKEK.gibbsDensity U ε x) *
          GKEK.gradP (fun y => χ y.2) (t, x) i -
        (ε⁻¹ * χ x * deriv β (v (t, x)) * GKEK.gibbsDensity U ε x) * x.p i) 0 := by
    have hlineEq : (fun s : ℝ => g (x.p + s • e)) =
        (fun s : ℝ => χ (x + s • Phase.mk 0 e) *
          deriv β ((fun y : Phase d => v (t, y))
            (x + s • Phase.mk 0 e)) *
          GKEK.gibbsDensity U ε (x + s • Phase.mk 0 e)) := by
      funext s
      change χ (Phase.mk x.q (x.p + s • EuclideanSpace.single i 1)) *
          deriv β (v (t, Phase.mk x.q (x.p + s • EuclideanSpace.single i 1))) *
          GKEK.gibbsDensity U ε (Phase.mk x.q (x.p + s • EuclideanSpace.single i 1)) =
        χ (x + s • Phase.mk 0 (EuclideanSpace.single i 1)) *
          deriv β (v (t, x + s • Phase.mk 0 (EuclideanSpace.single i 1))) *
          GKEK.gibbsDensity U ε (x + s • Phase.mk 0 (EuclideanSpace.single i 1))
      rw [lionsLocalChainPhasePLineCoord i x s]
    have hgradV : GKEK.gradP
        (fun z : ℝ × Phase d => (fun y : Phase d => v (t, y)) z.2) (0, x) =
          GKEK.gradP v (t, x) := by
      rfl
    have hgradχ : GKEK.gradP (fun y => χ y.2) (0, x) =
        GKEK.gradP (fun y => χ y.2) (t, x) := by
      rfl
    rw [hgradV, hgradχ] at hknown
    exact hknown.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by
        simpa [e] using congrFun hlineEq s)
  calc
    _ = fderiv ℝ g x.p e := hgrad
    _ = _ := hlineActual.unique hknown'

private theorem lionsLocalChainForceGradientFormula {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (χ : Phase d → ℝ) (hχ : ContDiff ℝ 1 χ)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (v w : ℝ × Phase d → ℝ) (t : ℝ)
    (hvt : ContDiff ℝ 1 (fun x : Phase d => v (t, x)))
    (hvw : ∀ x, v (t, x) = w (t, x)) (x : Phase d) :
    GKEK.gradP (fun y => χ y.2 * deriv β (v y) *
        GKEK.gibbsDensity U ε y.2) (t, x) =
      (χ x * GKEK.gibbsDensity U ε x * deriv (deriv β) (v (t, x))) •
          GKEK.gradP w (t, x) +
        (deriv β (v (t, x)) * GKEK.gibbsDensity U ε x) •
          GKEK.gradP (fun y => χ y.2) (t, x) -
        (ε⁻¹ * χ x * deriv β (v (t, x)) * GKEK.gibbsDensity U ε x) • x.p := by
  ext i
  have hi := lionsLocalChainForceGradientComponent U ε hε χ hχ β hβ v t hvt x i
  rw [show GKEK.gradP v (t, x) = GKEK.gradP w (t, x) from by
    unfold GKEK.gradP
    congr 1
    funext p
    exact hvw (Phase.mk x.q p)] at hi
  simpa [smul_eq_mul] using hi

private theorem lionsLocalChainForceGradientZeroOutside {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (χ : Phase d → ℝ) (β : ℝ → ℝ)
    (v : ℝ × Phase d → ℝ) (t : ℝ) (x : Phase d)
    (hx : x ∉ tsupport χ) :
    GKEK.gradP
      (fun y => χ y.2 * deriv β (v y) * GKEK.gibbsDensity U ε y.2)
      (t, x) = 0 := by
  let g : Pos d → ℝ := fun p =>
    χ (Phase.mk x.q p) * deriv β (v (t, Phase.mk x.q p)) *
      GKEK.gibbsDensity U ε (Phase.mk x.q p)
  have hxPhase : Phase.mk x.q x.p = x := by
    apply WithLp.ofLp_injective
    rfl
  have hχzero : χ =ᶠ[𝓝 x] (fun _ : Phase d => (0 : ℝ)) := by
    rw [notMem_tsupport_iff_eventuallyEq] at hx
    exact hx
  have hphase : ContDiff ℝ 1 (fun p : Pos d => Phase.mk x.q p) := by
    change ContDiff ℝ 1 (fun p => WithLp.toLp 2 (x.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hmap : Tendsto (fun p : Pos d => Phase.mk x.q p) (𝓝 x.p) (𝓝 x) := by
    rw [← hxPhase]
    exact hphase.continuous.continuousAt
  have hχp : (fun p : Pos d => χ (Phase.mk x.q p)) =ᶠ[𝓝 x.p]
      (fun _ : Pos d => (0 : ℝ)) := by
    filter_upwards [hmap hχzero] with p hp
    exact hp
  have hgzero : g =ᶠ[𝓝 x.p] (fun _ : Pos d => (0 : ℝ)) := by
    filter_upwards [hχp] with p hp
    simp [g, hp]
  have hfd : fderiv ℝ g x.p = 0 := by
    calc
      fderiv ℝ g x.p = fderiv ℝ (fun _ : Pos d => (0 : ℝ)) x.p := hgzero.fderiv_eq
      _ = 0 := by simp
  change gradient g x.p = 0
  simp [gradient, hfd]

set_option linter.style.haveILetI false in
/-- A step in the proof of the localized initial-value chain rule: the force-commutator pairing with
the mollified chain-rule test gradient tends to zero in `L¹` over the full time slab. -/
theorem lionsLocalChainForceL1 {d : ℕ} (hd : 1 ≤ d) (U : Pos d → ℝ)
    (ε T : ℝ) (hε : 0 < ε) (hT : 0 < T) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q) (u : ℝ → Phase d → ℝ)
    (G : ℝ × Phase d → Pos d)
    (hu : MemLp (Function.uncurry u) 2
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ Set.univ) (Function.uncurry u) G)
    (hGmem : MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : ℕ → {s : ℝ // 0 < s})
    (hδ : Tendsto (fun n => (δ n).1) atTop (𝓝 0))
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) (hβ'0 : deriv β 0 = 0)
    (hβ'' : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1)
    (χ : Phase d → ℝ) (hχ : GKEK.IsPhaseTest χ)
    (v : ℕ → ℝ × Phase d → ℝ)
    (hSlice : ∀ n, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ x,
      v n (t, x) = spacetimePhaseMollify φ (δ n) (Function.uncurry u) t x) :
    let F : ℕ → ℝ × Phase d → ℝ := fun n z =>
      inner ℝ (forceCommutator U φ (δ n) (Function.uncurry u) z.1 z.2)
        (GKEK.gradP (fun y => χ y.2 * deriv β (v n y) *
          GKEK.gibbsDensity U ε y.2) z)
    Tendsto (fun n => eLpNorm (F n) 1
      ((volume.restrict (Ioo 0 T)).prod volume)) atTop (𝓝 0) := by
  classical
  let K : Set (Phase d) := tsupport χ
  let K' : Set (Phase d) := Metric.cthickening 1 K
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  let μ : Measure (ℝ × Phase d) := μt.prod volume
  let μK' : Measure (ℝ × Phase d) :=
    (volume.prod volume).restrict (Ioo 0 T ×ˢ K')
  let m : ℕ → ℝ × Phase d → ℝ := fun n z =>
    spacetimePhaseMollify φ (δ n) (Function.uncurry u) z.1 z.2
  let F : ℕ → ℝ × Phase d → ℝ := fun n z =>
    inner ℝ (forceCommutator U φ (δ n) (Function.uncurry u) z.1 z.2)
      (GKEK.gradP (fun y => χ y.2 * deriv β (v n y) *
        GKEK.gibbsDensity U ε y.2) z)
  have hχC1 : ContDiff ℝ 1 χ := hχ.1.of_le (by norm_num)
  have hK : IsCompact K := by
    dsimp [K]
    exact hχ.2
  have hK' : IsCompact K' := by
    dsimp [K']
    exact hK.cthickening
  have hKK' : K ⊆ interior K' := by
    intro x hx
    dsimp [K']
    apply Metric.thickening_subset_interior_cthickening
    apply Metric.mem_thickening_iff.mpr
    refine ⟨x, hx, ?_⟩
    simp
  obtain ⟨C, hC, hPairing⟩ :=
    lionsL2ForcePairing hd ε hε χ hχ K hK (by intro x hx; exact hx)
  obtain ⟨Q, hweakQ, hformulaQ, _hlocalQ, _hglobalQ, hpairInt, hpairLim⟩ :=
    hPairing U hLip hU0 T hT φ hφ β hβ hβ'0 hβ'' K' hK' hKK'
      u G δ hu hG hGmem hδ (by
        have hsmall : ∀ᶠ n in atTop, (δ n).1 ≤ 1 :=
          (hδ.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono
            (fun _ hn => hn.le)
        filter_upwards [hsmall] with n hn
        intro x hx
        exact (Metric.closedBall_subset_cthickening hx (δ n).1).trans
          (Metric.cthickening_mono hn K))
  letI instCauchyLcEqLocalChainForceL1TimeFst :
      QuasiMeasurePreserving Prod.fst μ μt :=
    Measure.quasiMeasurePreserving_fst
  have hloc := lionsLocallyIntegrableOn_of_gibbsMemLp U ε T hε hLip
    (Function.uncurry u) hu
  have hlocSlice := aeLocallyIntegrableOnTimeSlice (Ioo 0 T)
    (Set.univ : Set (Phase d)) isOpen_Ioo isOpen_univ
    (Function.uncurry u) hloc
  have hsliceProd (n : ℕ) : ∀ᵐ z ∂μ, v n z = m n z := by
    filter_upwards [instCauchyLcEqLocalChainForceL1TimeFst.ae (hSlice n)] with z hz
    exact hz z.2
  have hlocProd : ∀ᵐ z ∂μ, LocallyIntegrableOn
      (fun x => (Function.uncurry u) (z.1, x))
      (Set.univ : Set (Phase d)) volume := by
    filter_upwards [instCauchyLcEqLocalChainForceL1TimeFst.ae hlocSlice] with z hz
    exact hz
  have hμprodK' : μt.prod (volume.restrict K') = μK' := by
    change ((volume : Measure ℝ).restrict (Ioo 0 T)).prod
        ((volume : Measure (Phase d)).restrict K') =
      ((volume : Measure ℝ).prod (volume : Measure (Phase d))).restrict
        (Ioo 0 T ×ˢ K')
    exact Measure.prod_restrict (Ioo 0 T) K'
  have hgradEq : ∀ᶠ n in atTop, ∀ᵐ z ∂μK',
      GKEK.gradP (fun y => χ y.2 * deriv β (v n y) *
        GKEK.gibbsDensity U ε y.2) z = Q n z := by
    filter_upwards [hformulaQ] with n hformulaQn
    letI instCauchyLcEqLocalChainForceL1KTimeFst :
        QuasiMeasurePreserving Prod.fst (μt.prod (volume.restrict K')) μt :=
      Measure.quasiMeasurePreserving_fst
    have hsliceAllK : ∀ᵐ z ∂μK', ∀ x, v n (z.1, x) = m n (z.1, x) := by
      rw [← hμprodK']
      filter_upwards [instCauchyLcEqLocalChainForceL1KTimeFst.ae (hSlice n)] with z hz
      exact hz
    have hlocK : ∀ᵐ z ∂μK', LocallyIntegrableOn
        (fun x => (Function.uncurry u) (z.1, x))
        (Set.univ : Set (Phase d)) volume := by
      rw [← hμprodK']
      filter_upwards [instCauchyLcEqLocalChainForceL1KTimeFst.ae hlocSlice] with z hz
      exact hz
    filter_upwards [hsliceAllK, hlocK, hformulaQn] with z hzSlice hzLoc hzQ
    have hrawSmooth : ContDiff ℝ ∞
        (phaseMollify φ (δ n) (fun x => (Function.uncurry u) (z.1, x))) :=
      lionsSliceMollifySmooth φ hφ (δ n) (fun x => (Function.uncurry u) (z.1, x))
        (locallyIntegrableOn_univ.mp hzLoc)
    have hvSmooth : ContDiff ℝ 1 (fun x : Phase d => v n (z.1, x)) := by
      have hmSmooth : ContDiff ℝ 1
          (phaseMollify φ (δ n) (fun x => (Function.uncurry u) (z.1, x))) :=
        hrawSmooth.of_le (by norm_num)
      have heq : (fun x : Phase d => v n (z.1, x)) =
          phaseMollify φ (δ n) (fun x => (Function.uncurry u) (z.1, x)) := by
        funext x
        simpa [m, spacetimePhaseMollify] using hzSlice x
      exact heq ▸ hmSmooth
    have hpoint := lionsLocalChainForceGradientFormula U ε hε χ hχC1 β hβ
      (v n) (m n) z.1 hvSmooth (fun x => hzSlice x) z.2
    have hvz : v n (z.1, z.2) = m n (z.1, z.2) := hzSlice z.2
    rw [hvz] at hpoint
    have hpoint' : GKEK.gradP (fun y => χ y.2 * deriv β (v n y) *
        GKEK.gibbsDensity U ε y.2) z = Q n z := by
      have hzeta : z = (z.1, z.2) := by cases z; rfl
      rw [hzeta, hpoint]
      simpa [m] using hzQ.symm
    exact hpoint'
  have hpairAE : ∀ᶠ n in atTop,
      (fun z => F n z) =ᵐ[μK']
        (fun z => inner ℝ
          (forceCommutator U φ (δ n) (Function.uncurry u) z.1 z.2) (Q n z)) := by
    filter_upwards [hgradEq] with n hn
    filter_upwards [hn] with z hz
    simp [F, hz]
  have hFzero (n : ℕ) (z : ℝ × Phase d)
      (hz : z ∉ Set.univ ×ˢ K') : F n z = 0 := by
    have hzK' : z.2 ∉ K' := by
      intro hx
      exact hz ⟨Set.mem_univ _, hx⟩
    have hzK : z.2 ∉ K := by
      intro hx
      exact hzK' (interior_subset (hKK' hx))
    have hgradχSupport : tsupport (fun x : Phase d =>
        GKEK.gradP (fun y : ℝ × Phase d => χ y.2) (0, x)) ⊆ K :=
      (lionsForcePairingCutoffGradient χ hχC1).2
    have hgradzero : GKEK.gradP (fun y => χ y.2) z = 0 := by
      have hxgrad : z.2 ∉ tsupport (fun x : Phase d =>
          GKEK.gradP (fun y : ℝ × Phase d => χ y.2) (0, x)) :=
        fun hx => hzK (hgradχSupport hx)
      have hzero : (fun x : Phase d =>
          GKEK.gradP (fun y : ℝ × Phase d => χ y.2) (0, x)) z.2 = 0 :=
        @image_eq_zero_of_notMem_tsupport (Phase d) (Pos d) _ _
          (fun x => GKEK.gradP (fun y : ℝ × Phase d => χ y.2) (0, x)) z.2 hxgrad
      have htime : GKEK.gradP (fun y => χ y.2) z =
          GKEK.gradP (fun y => χ y.2) (0, z.2) := by
        ext i
        rfl
      rw [htime]
      exact hzero
    have htestgrad := lionsLocalChainForceGradientZeroOutside U ε χ β (v n) z.1 z.2 hzK
    simp [F, htestgrad]
  have hFsupport (n : ℕ) : (F n).support ⊆ Set.univ ×ˢ K' := by
    intro z hz
    change F n z ≠ 0 at hz
    by_contra hz'
    exact hz (hFzero n z hz')
  have hμrestrict : μ.restrict (Set.univ ×ˢ K') = μK' := by
    calc
      μ.restrict (Set.univ ×ˢ K') = μt.prod (volume.restrict K') := by
        dsimp [μ, μt]
        rw [← Measure.prod_restrict (μ := volume.restrict (Ioo 0 T))
          (ν := volume) Set.univ K']
        simp
      _ = μK' := hμprodK'
  have hQAEM : ∀ᶠ n in atTop, AEStronglyMeasurable (Q n) μK' := by
    have hmeasure : μ = (volume : Measure (ℝ × Phase d)).restrict
        (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) := by
      dsimp [μ, μt]
      rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod ℝ (Phase d)]
    filter_upwards [hweakQ] with n hn
    have hQfull : AEStronglyMeasurable (Q n) μ := by
      rw [hmeasure]
      exact hn.1.2.1
    rw [← hμrestrict]
    exact hQfull.restrict
  have hforceAEM (n : ℕ) : AEStronglyMeasurable
      (fun z : ℝ × Phase d => forceCommutator U φ (δ n)
        (Function.uncurry u) z.1 z.2) μK' := by
    rw [← hμprodK']
    exact lionsForcePairingCommutatorAEM U hLip T (Function.uncurry u)
      hloc φ hφ (δ n) K'
  have hpairAEM : ∀ᶠ n in atTop, AEStronglyMeasurable
      (fun z => inner ℝ
        (forceCommutator U φ (δ n) (Function.uncurry u) z.1 z.2) (Q n z)) μK' := by
    filter_upwards [hQAEM] with n hq
    exact (hforceAEM n).inner hq
  have hFmem : ∀ᶠ n in atTop, Integrable (F n) μK' := by
    filter_upwards [hpairInt, hpairAE, hpairAEM] with n hn hAE hAEM
    have hpairInt' : Integrable
        (fun z => inner ℝ
          (forceCommutator U φ (δ n) (Function.uncurry u) z.1 z.2) (Q n z)) μK' := by
      apply (integrable_norm_iff hAEM).mp
      simpa [Real.norm_eq_abs] using hn
    exact hpairInt'.congr hAE.symm
  have hFmemFull : ∀ᶠ n in atTop, Integrable (F n) μ := by
    filter_upwards [hFmem] with n hn
    have hFOn : IntegrableOn (F n) (Set.univ ×ˢ K') μ := by
      change Integrable (F n) (μ.restrict (Set.univ ×ˢ K'))
      rw [hμrestrict]
      exact hn
    exact hFOn.integrable_of_forall_notMem_eq_zero (hFzero n)
  have hnormRestricted : Tendsto (fun n => eLpNorm (F n) 1 μK')
      atTop (𝓝 0) := by
    have hpairLimK : Tendsto (fun n =>
        ∫ z, |inner ℝ
          (forceCommutator U φ (δ n) (Function.uncurry u) z.1 z.2)
          (Q n z)| ∂μK') atTop (𝓝 0) := by
      simpa [μK'] using hpairLim
    have hreal :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hpairLimK
    have hEq : (fun n => eLpNorm (F n) 1 μK') =ᶠ[atTop]
        (fun n => ENNReal.ofReal
          (∫ z, |inner ℝ
            (forceCommutator U φ (δ n) (Function.uncurry u) z.1 z.2)
            (Q n z)| ∂μK')) := by
      filter_upwards [hFmem, hpairAE] with n hn hAE
      calc
        eLpNorm (F n) 1 μK' = ∫⁻ z, ‖F n z‖ₑ ∂μK' :=
          eLpNorm_one_eq_lintegral_eNorm hn.aestronglyMeasurable
        _ = ENNReal.ofReal (∫ z, ‖F n z‖ ∂μK') :=
          (ofReal_integral_norm_eq_lintegral_eNorm hn).symm
        _ = ENNReal.ofReal
            (∫ z, |inner ℝ
              (forceCommutator U φ (δ n) (Function.uncurry u) z.1 z.2)
              (Q n z)| ∂μK') := by
          congr 1
          apply integral_congr_ae
          filter_upwards [hAE] with z hz
          simp [hz, Real.norm_eq_abs]
    simpa using hreal.congr' hEq.symm
  have hnormEq : ∀ᶠ n in atTop,
      eLpNorm (F n) 1 μK' = eLpNorm (F n) 1 μ := by
    filter_upwards [hFmemFull] with n hn
    have heq := eLpNorm_restrict_eq_of_support_subset
      (μ := μ) (p := (1 : ℝ≥0∞)) (f := F n) hn.aestronglyMeasurable (hFsupport n)
    simpa [hμrestrict] using heq
  have hnormFull : Tendsto (fun n => eLpNorm (F n) 1 μ) atTop (𝓝 0) := by
    exact hnormRestricted.congr' hnormEq
  simpa [F, μ, μt] using hnormFull

end GKEK.Internal.Cauchy

end
