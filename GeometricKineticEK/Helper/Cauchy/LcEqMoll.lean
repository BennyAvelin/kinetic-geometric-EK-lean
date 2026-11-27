/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.LcEqMollTimeRepresentative
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.LocalL1
public import GeometricKineticEK.Helper.Cauchy.LcEqMoll.WeightedStripLocal
public import GeometricKineticEK.Helper.Cauchy.LcEqMoll.PhaseSliceAgreement
public import GeometricKineticEK.Helper.Cauchy.LcEqMoll.SpatialEquation
public import GeometricKineticEK.Helper.Cauchy.LcEqMoll.GeneratorJetBound
public import GeometricKineticEK.Helper.Cauchy.LcEqMoll.CommForceBound
public import GeometricKineticEK.Helper.Cauchy.LcEqMoll.CompactMajorant
public import GeometricKineticEK.Helper.Cauchy.LcEqMoll.LowerOrderMeasurable
public import GeometricKineticEK.Helper.Cauchy.LcEqMoll.GeneratorMeasurable
public import GeometricKineticEK.Helper.Cauchy.LcEqMoll.MemLpFromMajorant
public import GeometricKineticEK.Helper.Cauchy.LcEqMoll.TestIdentity

/-!
# Mollified equation through the initial time
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Convolution ENNReal Laplacian

namespace GKEK.Internal.Cauchy

/-- The time representative needed by the mollified equation through the initial time. This is the
part supplied by the time-representative prerequisite. -/
theorem lionsMollifiedEquationTimeRepresentativePart {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (u : ℝ → Phase d → ℝ)
    (r : ℝ × Phase d → ℝ) (f : Phase d → ℝ)
    (hf : MemLp f 2 (GKEK.gibbs U ε))
    (hr : MemLp r 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hweak : GKEK.LionsWeakFormR U γ ε T f r u)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) :
    ∃ uδ Dδ : ℝ × Phase d → ℝ,
      Measurable uδ ∧ Measurable Dδ ∧
      (∀ᵐ z ∂(volume.restrict (Ioo 0 T ×ˢ Set.univ)),
        uδ z = spacetimePhaseMollify φ δ (Function.uncurry u) z.1 z.2) ∧
      (∀ t, ContDiff ℝ ∞ (fun x : Phase d => uδ (t, x))) ∧
      (∃ S : Set ℝ, S ⊆ Ioo 0 T ∧ (volume.restrict (Ioo 0 T)) Sᶜ = 0 ∧
        (∀ t ∉ S, ∀ x, Dδ (t, x) = 0) ∧
        (∀ t ∈ S, ∀ x,
          Dδ (t, x) =
            ∫ y, u t y * GKEK.phaseLebesgueAdjointFor .forward U γ ε
              (fun y0 => phaseMollifier φ δ (x - y0)) y ∂volume +
              spacetimePhaseMollify φ δ r t x ∧
          HasDerivAt (fun s => uδ (s, x)) (Dδ (t, x)) t ∧
          uδ (t, x) = phaseMollify φ δ (u t) x)) ∧
      (∀ x, MemLp (fun t => uδ (t, x)) 2 (volume.restrict (Ioo 0 T)) ∧
        MemLp (fun t => Dδ (t, x)) 2 (volume.restrict (Ioo 0 T)) ∧
        IntervalIntegrable (fun t => Dδ (t, x)) volume 0 T ∧
        ContinuousOn (fun t => uδ (t, x)) (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T,
          uδ (t, x) = phaseMollify φ δ f x +
            ∫ s in Icc (0 : ℝ) t, Dδ (s, x) ∂volume) := by
  exact lionsMollifiedTimeRepresentative hd U γ ε T hγ hε hT hLip hU0 hConf
    u r f hf hr hgraph hweak φ hφ δ


/-- The time representative in the mollified equation through the initial time has a smooth
derivative on almost every phase slice. -/
theorem lionsMollifiedEquationDerivativeSmoothPart {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (u : ℝ → Phase d → ℝ)
    (r : ℝ × Phase d → ℝ) (f : Phase d → ℝ)
    (hf : MemLp f 2 (GKEK.gibbs U ε))
    (hr : MemLp r 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hweak : GKEK.LionsWeakFormR U γ ε T f r u)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) :
    ∃ Dδ : ℝ × Phase d → ℝ,
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        ContDiff ℝ ∞ (fun x : Phase d => Dδ (t, x))) := by
  classical
  obtain ⟨_uδ, Dδ, _, _, _, _, hSData, _⟩ :=
    lionsMollifiedTimeRepresentative hd U γ ε T hγ hε hT hLip hU0 hConf
      u r f hf hr hgraph hweak φ hφ δ
  obtain ⟨Srep, hSrepSub, hSrepNull, hDzero, hRepData⟩ := hSData
  obtain ⟨G, hUmem, hGmem, hGweak⟩ := hgraph
  let R : ℝ := δ.1 + 1
  have hR : 0 < R := by dsimp [R]; linarith [δ.2]
  let K : Set (Phase d) := {0}
  let K₁ : Set (Phase d) := Metric.closedBall (0 : Phase d) R
  have hK : IsCompact K := by simp [K]
  have hK₁ : IsCompact K₁ := isCompact_closedBall 0 R
  have hK₁def : K₁ = {x | ∃ y ∈ K, dist x y ≤ R} := by
    ext x
    simp [K₁, K, Metric.mem_closedBall, dist_zero_right]
  have hδR : δ.1 ≤ R := by dsimp [R]; linarith [δ.2]
  obtain ⟨Ck, hCk, hBounds⟩ :=
    lionsSliceBoundOfRadius hd U γ ε T hγ hε hT hLip hU0 hConf φ hφ δ R K K₁
      hK hK₁ hK₁def hδR
  obtain ⟨Sbound, hSboundNull, hSboundData, hSboundEstimate, hSboundTime⟩ :=
    hBounds (Function.uncurry u) r hUmem hr
  let Dcore : ℝ → Phase d → ℝ := fun t x =>
    (∫ y, u t y * GKEK.phaseLebesgueAdjointFor .forward U γ ε
      (fun y0 => phaseMollifier φ δ (x - y0)) y ∂volume) +
      spacetimePhaseMollify φ δ r t x
  have hEq : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ∀ x, Dδ (t, x) = Dcore t x := by
    filter_upwards [ae_iff.mpr hSrepNull] with t ht
    intro x
    simpa [Dcore] using hRepData t ht x |>.1
  refine ⟨Dδ, ?_⟩
  filter_upwards [hEq, ae_iff.mpr hSboundNull] with t htEq htBound
  have hDcoreSmooth : ContDiff ℝ ∞ (Dcore t) := by
    simpa [Dcore, spacetimePhaseMollify] using (hSboundData t htBound).2.1
  have hfun : (fun x : Phase d => Dδ (t, x)) = Dcore t := by
    funext x
    exact htEq x
  rw [hfun]
  exact hDcoreSmooth

private theorem lionsMollifiedKernelContDiff {d : ℕ}
    (γ : ℝ) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) :
    ContDiff ℝ ∞ (commutatorKernel .forward γ φ δ) := by
  let ρ : Phase d → ℝ := phaseMollifier φ δ
  have hρ : ContDiff ℝ ∞ ρ := by
    have hcomp : ContDiff ℝ ∞ (fun y : Phase d => φ ((δ.1⁻¹) • y)) :=
      hφ.1.1.comp (by fun_prop)
    change ContDiff ℝ ∞
      (((δ.1⁻¹) ^ (2 * d)) • (fun y : Phase d => φ ((δ.1⁻¹) • y)))
    exact ContDiff.const_smul ((δ.1⁻¹) ^ (2 * d)) hcomp
  have hgrad : ContDiff ℝ ∞ (gradient ρ) := hρ.gradient_right (by simp)
  have hp : ContDiff ℝ ∞ (fun x : Phase d => x.p) := by
    change ContDiff ℝ ∞ ((Prod.snd : Pos d × Pos d → Pos d) ∘ WithLp.ofLp)
    exact contDiff_snd.comp WithLp.contDiff_ofLp
  have hlin : ContDiff ℝ ∞ (linearDriftDerivative (d := d) .forward γ) := by
    change ContDiff ℝ ∞ (fun x : Phase d =>
      WithLp.toLp 2 (x.p, -γ • x.p))
    exact WithLp.contDiff_toLp.comp (hp.prodMk (ContDiff.const_smul _ hp))
  unfold commutatorKernel linearDriftDerivative
  have hfirst : ContDiff ℝ ∞ (fun x : Phase d =>
      inner ℝ (linearDrift .forward γ x) (gradient ρ x)) := by
    exact ContDiff.inner ℝ hlin hgrad
  simpa [ρ] using hfirst.sub (contDiff_const.mul hρ)

private theorem lionsMollifiedKernelEven {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) (x : Phase d) :
    commutatorKernel direction γ φ δ (-x) = commutatorKernel direction γ φ δ x := by
  have heven (z : Phase d) : phaseMollifier φ δ (-z) = phaseMollifier φ δ z := by
    simp [phaseMollifier, hφ.2.2.1]
  have hgrad : gradient (phaseMollifier φ δ) (-x) =
      -gradient (phaseMollifier φ δ) x := by
    have hnegComp (f : Phase d → ℝ) (y : Phase d) :
        gradient (fun z => f (-z)) y = -gradient f (-y) := by
      have hfun : (fun z : Phase d => f (-z)) = fun z => f ((-1 : ℝ) • z) := by
        funext z
        simp
      rw [hfun, gradient, gradient, fderiv_comp_smul]
      simp
    have hfun : (fun y : Phase d => phaseMollifier φ δ (-y)) =
        phaseMollifier φ δ := funext heven
    have h := hnegComp (phaseMollifier φ δ) x
    rw [hfun] at h
    simpa using (congrArg Neg.neg h).symm
  change inner ℝ (linearDrift direction γ (-x))
      (gradient (phaseMollifier φ δ) (-x)) - γ * (d : ℝ) *
        phaseMollifier φ δ (-x) =
    inner ℝ (linearDrift direction γ x) (gradient (phaseMollifier φ δ) x) -
      γ * (d : ℝ) * phaseMollifier φ δ x
  have hlin : linearDrift direction γ (-x) = -linearDrift direction γ x := by
    apply WithLp.ofLp_injective
    cases direction
    · simp only [linearDrift, Phase.mk]
      simp [GKEK.Phase.p, WithLp.ofLp_neg, smul_neg]
    · simp only [linearDrift, Phase.mk]
      simp [GKEK.Phase.p, WithLp.ofLp_neg, smul_neg]
  rw [hlin, hgrad, heven]
  simp

set_option linter.style.haveILetI false in
private theorem lionsMollifiedLocallyIntegrableSlices {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hT : 0 < T) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (u : ℝ → Phase d → ℝ)
    (r : ℝ × Phase d → ℝ) (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hr : MemLp r 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      LocallyIntegrable (u t) volume ∧ LocallyIntegrable (fun x => r (t, x)) volume ∧
      GKEK.LocallyMemLpOn volume Set.univ (u t) ∧
      GKEK.LocallyMemLpOn volume Set.univ (fun x => r (t, x)) := by
  classical
  obtain ⟨G, hUmem, _, _⟩ := hgraph
  let K : Set (Phase d) := {0}
  have hK : IsCompact K := by simp [K]
  let R : ℕ → ℝ := fun n => δ.1 + (n : ℝ) + 1
  let K₁ : ℕ → Set (Phase d) := fun n => Metric.closedBall 0 (R n)
  have hK₁ (n : ℕ) : IsCompact (K₁ n) := isCompact_closedBall 0 (R n)
  have hK₁def (n : ℕ) : K₁ n = {x | ∃ y ∈ K, dist x y ≤ R n} := by
    ext x
    simp [K₁, K, Metric.mem_closedBall, dist_zero_right]
  have hδR (n : ℕ) : δ.1 ≤ R n := by
    dsimp [R]
    linarith
  have hGood (n : ℕ) : ∃ S : Set ℝ,
      (volume.restrict (Ioo 0 T)) Sᶜ = 0 ∧
      ∀ t ∈ S, MemLp (fun x => u t x) 2 (volume.restrict (K₁ n)) ∧
        MemLp (fun x => r (t, x)) 2 (volume.restrict (K₁ n)) := by
    obtain ⟨Ck, hCk, hBounds⟩ :=
      lionsSliceBoundOfRadius hd U γ ε T hγ hε hT hLip hU0 hConf φ hφ δ
        (R n) K (K₁ n) hK (hK₁ n) (hK₁def n) (hδR n)
    obtain ⟨S, hSnull, hSdata, _, _⟩ := hBounds (Function.uncurry u) r hUmem hr
    refine ⟨S, hSnull, ?_⟩
    intro t ht
    simpa only [Function.uncurry] using
      (⟨(hSdata t ht).2.2.1, (hSdata t ht).2.2.2⟩ :
        MemLp (fun x => (Function.uncurry u) (t, x)) 2 (volume.restrict (K₁ n)) ∧
          MemLp (fun x => r (t, x)) 2 (volume.restrict (K₁ n)))
  choose S hSnull hSdata using hGood
  have hSae : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ n : ℕ, t ∈ S n := by
    rw [ae_all_iff]
    intro n
    exact ae_iff.mpr (hSnull n)
  filter_upwards [hSae] with t ht
  have huLoc : LocallyIntegrable (u t) volume := by
    apply locallyIntegrable_iff.mpr
    intro C hC
    obtain ⟨B, hCB⟩ := hC.isBounded.subset_closedBall (0 : Phase d)
    obtain ⟨n, hn⟩ := exists_nat_gt B
    let Kn : Set (Phase d) := Metric.closedBall 0 (δ.1 + (n : ℝ) + 1)
    have hrad : B ≤ δ.1 + (n : ℝ) + 1 := by linarith [δ.2]
    have hball : Metric.closedBall (0 : Phase d) B ⊆ Kn := by
      exact Metric.closedBall_subset_closedBall hrad
    have hCKn : C ⊆ Kn := hCB.trans hball
    have hKn : IsCompact Kn := isCompact_closedBall _ _
    have hLp := hSdata n t (ht n)
    have hLp' : MemLp (u t) 2 (volume.restrict Kn) := by
      simpa [K₁, R, Kn] using hLp.1
    letI instLionsMollifiedBallFinite : IsFiniteMeasure (volume.restrict Kn) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hKn.measure_lt_top⟩
    exact (hLp'.integrable (by norm_num)).mono_measure
      (Measure.restrict_mono_set volume hCKn)
  have hrLoc : LocallyIntegrable (fun x => r (t, x)) volume := by
    apply locallyIntegrable_iff.mpr
    intro C hC
    obtain ⟨B, hCB⟩ := hC.isBounded.subset_closedBall (0 : Phase d)
    obtain ⟨n, hn⟩ := exists_nat_gt B
    let Kn : Set (Phase d) := Metric.closedBall 0 (δ.1 + (n : ℝ) + 1)
    have hrad : B ≤ δ.1 + (n : ℝ) + 1 := by linarith [δ.2]
    have hball : Metric.closedBall (0 : Phase d) B ⊆ Kn := by
      exact Metric.closedBall_subset_closedBall hrad
    have hCKn : C ⊆ Kn := hCB.trans hball
    have hKn : IsCompact Kn := isCompact_closedBall _ _
    have hLp := hSdata n t (ht n)
    have hLp' : MemLp (fun x => r (t, x)) 2 (volume.restrict Kn) := by
      simpa [K₁, R, Kn] using hLp.2
    letI instLionsMollifiedBallFinite : IsFiniteMeasure (volume.restrict Kn) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hKn.measure_lt_top⟩
    exact (hLp'.integrable (by norm_num)).mono_measure
      (Measure.restrict_mono_set volume hCKn)
  have huLpLoc : GKEK.LocallyMemLpOn volume Set.univ (u t) := by
    intro C hC hCD
    obtain ⟨B, hCB⟩ := hC.isBounded.subset_closedBall (0 : Phase d)
    obtain ⟨n, hn⟩ := exists_nat_gt B
    let Kn : Set (Phase d) := Metric.closedBall 0 (δ.1 + (n : ℝ) + 1)
    have hrad : B ≤ δ.1 + (n : ℝ) + 1 := by linarith [δ.2]
    have hball : Metric.closedBall (0 : Phase d) B ⊆ Kn :=
      Metric.closedBall_subset_closedBall hrad
    have hCKn : C ⊆ Kn := hCB.trans hball
    have hLp := hSdata n t (ht n)
    have hLp' : MemLp (u t) 2 (volume.restrict Kn) := by
      simpa [K₁, R, Kn] using hLp.1
    exact hLp'.mono_measure (Measure.restrict_mono_set volume hCKn)
  have hrLpLoc : GKEK.LocallyMemLpOn volume Set.univ (fun x => r (t, x)) := by
    intro C hC hCD
    obtain ⟨B, hCB⟩ := hC.isBounded.subset_closedBall (0 : Phase d)
    obtain ⟨n, hn⟩ := exists_nat_gt B
    let Kn : Set (Phase d) := Metric.closedBall 0 (δ.1 + (n : ℝ) + 1)
    have hrad : B ≤ δ.1 + (n : ℝ) + 1 := by linarith [δ.2]
    have hball : Metric.closedBall (0 : Phase d) B ⊆ Kn :=
      Metric.closedBall_subset_closedBall hrad
    have hCKn : C ⊆ Kn := hCB.trans hball
    have hLp := hSdata n t (ht n)
    have hLp' : MemLp (fun x => r (t, x)) 2 (volume.restrict Kn) := by
      simpa [K₁, R, Kn] using hLp.2
    exact hLp'.mono_measure (Measure.restrict_mono_set volume hCKn)
  exact ⟨huLoc, hrLoc, huLpLoc, hrLpLoc⟩

private theorem lionsMollifiedGibbsLowerOnCompact {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (K : Set (Phase d)) (hK : IsCompact K) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ K, m ≤ GKEK.gibbsDensity U ε x := by
  have hq : Continuous (fun x : Phase d => x.q) :=
    WithLp.continuous_fst 2 (Pos d) (Pos d)
  have hp : Continuous (fun x : Phase d => x.p) :=
    WithLp.continuous_snd 2 (Pos d) (Pos d)
  have hham : Continuous (GKEK.ham U) := by
    have hU : Continuous U := hLip.continuous
    unfold GKEK.ham
    have hUq : Continuous (fun x : Phase d => U x.q) := hU.comp hq
    have hkin : Continuous (fun x : Phase d => ‖x.p‖ ^ 2 / 2) :=
      ((continuous_pow 2).comp (continuous_norm.comp hp)).div_const 2
    exact hUq.add hkin
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hham.continuousOn
  let m : ℝ := Real.exp (-C / ε)
  have hm : 0 < m := by positivity
  refine ⟨m, hm, ?_⟩
  intro x hx
  dsimp [m, GKEK.gibbsDensity]
  apply Real.exp_le_exp.mpr
  apply (div_le_div_iff_of_pos_right hε).2
  have hhamx : GKEK.ham U x ≤ C := (le_abs_self _).trans (hC x hx)
  linarith

private theorem lionsMollifiedGibbsVolumeBoundOnCompact {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (K : Set (Phase d)) (hK : IsCompact K) :
    ∃ c : ℝ≥0∞, c ≠ (⊤ : ℝ≥0∞) ∧ volume.restrict K ≤ c • GKEK.gibbs U ε := by
  obtain ⟨m, hm, hρ⟩ := lionsMollifiedGibbsLowerOnCompact U ε hε hLip K hK
  let ρ : Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)
  let ρm : Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (m⁻¹) * ρ x
  have hρcont : Continuous (GKEK.gibbsDensity U ε) := by
    have hham : Continuous (GKEK.ham U) := by
      have hUq : Continuous (fun x : Phase d => U x.q) :=
        hLip.continuous.comp (WithLp.continuous_fst 2 (Pos d) (Pos d))
      have hp : Continuous (fun x : Phase d => ‖x.p‖) :=
        continuous_norm.comp (WithLp.continuous_snd 2 (Pos d) (Pos d))
      have hkin : Continuous (fun x : Phase d => ‖x.p‖ ^ 2 / 2) :=
        ((continuous_pow 2).comp hp).div_const 2
      unfold GKEK.ham
      exact hUq.add hkin
    unfold GKEK.gibbsDensity
    exact Real.continuous_exp.comp ((continuous_neg.comp hham).div_const ε)
  have hρmeas : Measurable ρ := ENNReal.measurable_ofReal.comp hρcont.measurable
  have hc : ENNReal.ofReal (m⁻¹) ≠ (⊤ : ℝ≥0∞) := by simp
  have hpoint : ∀ x, K.indicator (fun _ : Phase d => (1 : ℝ≥0∞)) x ≤ ρm x := by
    intro x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      have hreal : 1 ≤ m⁻¹ * GKEK.gibbsDensity U ε x := by
        calc
          1 = m⁻¹ * m := by field_simp [ne_of_gt hm]
          _ ≤ m⁻¹ * GKEK.gibbsDensity U ε x :=
            mul_le_mul_of_nonneg_left (hρ x hx) (inv_nonneg.mpr hm.le)
      have hnonneg : 0 ≤ m⁻¹ := inv_nonneg.mpr hm.le
      change (1 : ℝ≥0∞) ≤ ENNReal.ofReal (m⁻¹) *
        ENNReal.ofReal (GKEK.gibbsDensity U ε x)
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul hnonneg]
      exact ENNReal.ofReal_le_ofReal hreal
    · simp [Set.indicator, hx, ρm, ρ]
  have hmeasure : volume.restrict K ≤ ENNReal.ofReal (m⁻¹) • GKEK.gibbs U ε := by
    calc
      volume.restrict K = volume.withDensity (K.indicator fun _ => (1 : ℝ≥0∞)) :=
        (MeasureTheory.withDensity_indicator_one hK.measurableSet).symm
      _ ≤ volume.withDensity ρm :=
        MeasureTheory.withDensity_mono (ae_of_all _ hpoint)
      _ = ENNReal.ofReal (m⁻¹) • GKEK.gibbs U ε := by
        change volume.withDensity (ENNReal.ofReal (m⁻¹) • ρ) = _
        rw [MeasureTheory.withDensity_smul _ hρmeas]
        simp [ρ, GKEK.gibbs, GKEK.gibbsDensity]
  exact ⟨ENNReal.ofReal (m⁻¹), hc, hmeasure⟩

set_option linter.style.haveILetI false in
private theorem lionsMollifiedWeightedLocallyMemLpOn {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (f : ℝ × Phase d → ℝ)
    (hf : MemLp f 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))) :
    GKEK.LocallyMemLpOn (volume.prod volume)
      (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) f := by
  unfold GKEK.LocallyMemLpOn
  intro C hC hCD
  let K : Set (Phase d) := Prod.snd '' C
  have hK : IsCompact K := hC.image continuous_snd
  obtain ⟨c, hc, hspace⟩ :=
    lionsMollifiedGibbsVolumeBoundOnCompact U ε hε hLip K hK
  letI instLionsMollifiedGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  letI instLionsMollifiedScaledGibbsSFinite :
      SFinite (c • GKEK.gibbs U ε) := by infer_instance
  have hrect : (volume.restrict (Ioo 0 T)).prod (volume.restrict K) ≤
      c • ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
    calc
      _ ≤ (volume.restrict (Ioo 0 T)).prod (c • GKEK.gibbs U ε) :=
        MeasureTheory.Measure.prod_mono le_rfl hspace
      _ = c • ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) :=
        MeasureTheory.Measure.prod_smul_right c
  have hLpRect : MemLp f 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) :=
    hf.of_measure_le_smul hc hrect
  have hCsubset : C ⊆ Ioo 0 T ×ˢ K := by
    intro z hz
    refine ⟨(hCD hz).1, ?_⟩
    exact ⟨z, hz, rfl⟩
  have hCmeasure : (volume.prod volume).restrict C ≤
      (volume.restrict (Ioo 0 T)).prod (volume.restrict K) := by
    have hprod : (volume.restrict (Ioo 0 T)).prod (volume.restrict K) =
        (volume.prod volume).restrict (Ioo 0 T ×ˢ K) := by
      exact MeasureTheory.Measure.prod_restrict (Ioo 0 T) K
    rw [hprod]
    exact MeasureTheory.Measure.restrict_mono_set _ hCsubset
  have hLpC : MemLp f 2 ((volume.prod volume).restrict C) :=
    hLpRect.mono_measure hCmeasure
  exact hLpC

private theorem lionsMollifiedWeightedLocallyIntegrableOn {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (f : ℝ × Phase d → ℝ)
    (hf : MemLp f 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))) :
    LocallyIntegrableOn f (Ioo 0 T ×ˢ (Set.univ : Set (Phase d)))
      (volume.prod volume) := by
  exact locallyIntegrableOn_of_locallyMemLpOn (volume.prod volume)
    (Ioo 0 T ×ˢ (Set.univ : Set (Phase d)))
    (isOpen_Ioo.prod isOpen_univ) f
    (lionsMollifiedWeightedLocallyMemLpOn U ε T hε hLip f hf)

private theorem lionsMollifiedKernelSupport {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    tsupport (phaseMollifier φ δ) ⊆ Metric.closedBall 0 δ.1 := by
  let a : ℝ := δ.1⁻¹
  let c : ℝ := (δ.1⁻¹) ^ (2 * d)
  change tsupport (fun x : Phase d => c • φ (a • x)) ⊆ _
  have hcomp : Continuous (fun x : Phase d => a • x) := by fun_prop
  have hsupport : tsupport (fun x : Phase d => φ (a • x)) ⊆
      (fun x : Phase d => a • x) ⁻¹' tsupport φ :=
    tsupport_comp_subset_preimage φ hcomp
  have hscaled : tsupport (fun x : Phase d => c • φ (a • x)) ⊆
      tsupport (fun x : Phase d => φ (a • x)) := tsupport_smul_subset_right _ _
  have hnorm (x : Phase d) (hx : x ∈ tsupport (fun x : Phase d => c • φ (a • x))) :
      ‖x‖ ≤ δ.1 := by
    have hax : a • x ∈ tsupport φ := hsupport (hscaled hx)
    have hunit := Metric.mem_closedBall.mp (hφ.2.2.2.1 hax)
    have ha : 0 < a := by simp [a, δ.2]
    have hscaledNorm : a * ‖x‖ ≤ 1 := by
      simpa [norm_smul, abs_of_pos ha] using hunit
    have hcancel : δ.1 * a = 1 := by
      dsimp [a]
      field_simp [ne_of_gt δ.2]
    nlinarith [mul_le_mul_of_nonneg_left hscaledNorm δ.2.le]
  have hsub : tsupport (fun x : Phase d => c • φ (a • x)) ⊆ Metric.closedBall 0 δ.1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hnorm x hx
  exact hsub

private theorem lionsMollifiedKernelCompactSupport {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    HasCompactSupport (phaseMollifier φ δ) := by
  change IsCompact (tsupport (phaseMollifier φ δ))
  exact (isCompact_closedBall (0 : Phase d) δ.1).of_isClosed_subset
    (isClosed_tsupport _) (lionsMollifiedKernelSupport φ hφ δ)

set_option linter.style.haveILetI false in
private theorem lionsMollifiedConvolutionFDeriv {d : ℕ}
    (k : Phase d → ℝ) (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (f : Phase d → ℝ) (hf : Integrable f volume) (x v : Phase d) :
    fderiv ℝ (fun z => ∫ y, f y * k (z-y) ∂volume) x v =
      ∫ y, f y * fderiv ℝ k (x-y) v ∂volume := by
  haveI instCauchyMollifiedConvolutionBoundedSMul : IsBoundedSMul ℝ (Phase d) :=
    IsBoundedSMul.of_norm_smul_le NormedSpace.norm_smul_le
  haveI instCauchyMollifiedConvolutionContinuousSMul : ContinuousSMul ℝ (Phase d) :=
    IsBoundedSMul.continuousSMul
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hderiv := hkc.hasFDerivAt_convolution_right L hf.locallyIntegrable
    (hk.of_le (by norm_num)) x
  have hfun : (fun z => ∫ y, f y * k (z-y) ∂volume) =
      f ⋆[L, volume] k := by
    funext z
    rfl
  have hderiv' : HasFDerivAt (fun z => ∫ y, f y * k (z-y) ∂volume)
      ((f ⋆[L.precompR (Phase d), volume] fderiv ℝ k) x) x :=
    hderiv.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => (congrFun hfun z).symm)
  rw [hderiv'.fderiv]
  rw [convolution_precompR_apply L hf.locallyIntegrable (hkc.fderiv ℝ)
    (hk.continuous_fderiv (by norm_num)) x v]
  rfl

set_option linter.style.haveILetI false in
private theorem lionsMollifiedConvolutionSecondFDeriv {d : ℕ}
    (k : Phase d → ℝ) (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (f : Phase d → ℝ) (hf : Integrable f volume) (x v w : Phase d) :
    fderiv ℝ (fun y => fderiv ℝ
      (fun z => ∫ a, f a * k (z-a) ∂volume) y v) x w =
      ∫ a, f a * fderiv ℝ (fun y => fderiv ℝ k y v) (x-a) w ∂volume := by
  let k₁ : Phase d → ℝ := fun y => fderiv ℝ k y v
  have hk₁ : ContDiff ℝ ∞ k₁ := by
    exact (hk.fderiv_right (by simp)).clm_apply contDiff_const
  have hkc₁ : HasCompactSupport k₁ := by
    change IsCompact (tsupport k₁)
    have hsupport : tsupport k₁ ⊆ tsupport k := by
      change tsupport (fun y => fderiv ℝ k y v) ⊆ tsupport k
      exact tsupport_fderiv_apply_subset ℝ v
    exact hkc.isCompact.of_isClosed_subset (isClosed_tsupport k₁) hsupport
  have hfirst (y : Phase d) :
      fderiv ℝ (fun z => ∫ a, f a * k (z-a) ∂volume) y v =
        ∫ a, f a * k₁ (y-a) ∂volume := by
    exact lionsMollifiedConvolutionFDeriv k hk hkc f hf y v
  have hfun : (fun y => fderiv ℝ
      (fun z => ∫ a, f a * k (z-a) ∂volume) y v) =
      fun y => ∫ a, f a * k₁ (y-a) ∂volume := by
    funext y
    exact hfirst y
  rw [hfun]
  exact lionsMollifiedConvolutionFDeriv k₁ hk₁ hkc₁ f hf x w

private theorem lionsMollifiedIteratedFDerivTwo {d : ℕ} (g : Phase d → ℝ)
    (hg : ContDiff ℝ ∞ g) (x v : Phase d) :
    iteratedFDeriv ℝ 2 g x ![v, v] =
      fderiv ℝ (fun z => fderiv ℝ g z v) x v := by
  rw [iteratedFDeriv_two_apply]
  have hfd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (contDiff_infty_iff_fderiv.mp hg).2.differentiable (by simp) x
  have happ := fderiv_clm_apply (c := fun z : Phase d => fderiv ℝ g z)
    (u := fun _ : Phase d => v) hfd (differentiableAt_const v)
  have heval := congrArg (fun L : Phase d →L[ℝ] ℝ => L v) happ
  have hsecond :
      fderiv ℝ (fun z => fderiv ℝ g z v) x v =
        fderiv ℝ (fderiv ℝ g) x v v := by
    simpa using heval
  change fderiv ℝ (fderiv ℝ g) x v v = _
  rw [← hsecond]

set_option linter.style.haveILetI false in
private theorem lionsMollifiedTranslateFDeriv {d : ℕ} (g : Phase d → ℝ)
    (hg : ContDiff ℝ ∞ g) (x y v : Phase d) :
    fderiv ℝ (fun z => g (z-x)) y v = fderiv ℝ g (y-x) v := by
  haveI instCauchyMollifiedTranslateFirstBoundedSMul : IsBoundedSMul ℝ (Phase d) :=
    IsBoundedSMul.of_norm_smul_le NormedSpace.norm_smul_le
  haveI instCauchyMollifiedTranslateFirstContinuousSMul : ContinuousSMul ℝ (Phase d) :=
    IsBoundedSMul.continuousSMul
  have hshift (z : Phase d) : HasFDerivAt (fun w : Phase d => w-x)
      (ContinuousLinearMap.id ℝ (Phase d)) z := by
    simpa using (hasFDerivAt_id z).sub_const x
  have hcomp := (hg.differentiable (by simp)).differentiableAt.hasFDerivAt
    (x := y-x) |>.comp y (hshift y)
  change fderiv ℝ (g ∘ (fun z : Phase d => z-x)) y v = _
  simpa [hshift y] using congrArg (fun L : Phase d →L[ℝ] ℝ => L v) hcomp.fderiv

set_option linter.style.haveILetI false in
private theorem lionsMollifiedTranslateIteratedFDerivTwo {d : ℕ}
    (g : Phase d → ℝ) (hg : ContDiff ℝ ∞ g) (x y v : Phase d) :
    iteratedFDeriv ℝ 2 (fun z => g (z-x)) y ![v, v] =
      fderiv ℝ (fun z => fderiv ℝ g z v) (y-x) v := by
  haveI instCauchyMollifiedTranslateBoundedSMul : IsBoundedSMul ℝ (Phase d) :=
    IsBoundedSMul.of_norm_smul_le NormedSpace.norm_smul_le
  haveI instCauchyMollifiedTranslateContinuousSMul : ContinuousSMul ℝ (Phase d) :=
    IsBoundedSMul.continuousSMul
  have hshift (z : Phase d) : HasFDerivAt (fun w : Phase d => w-x)
      (ContinuousLinearMap.id ℝ (Phase d)) z := by
    simpa using (hasFDerivAt_id z).sub_const x
  have hfirst (z : Phase d) :
      fderiv ℝ (fun w => g (w-x)) z = fderiv ℝ g (z-x) := by
    ext v
    exact lionsMollifiedTranslateFDeriv g hg x z v
  have hG : ContDiff ℝ ∞ (fun z => fderiv ℝ g z v) :=
    (hg.fderiv_right (by simp)).clm_apply contDiff_const
  have hshiftSecond (z : Phase d) :
      fderiv ℝ (fun w => fderiv ℝ g (w-x) v) z v =
        fderiv ℝ (fun w => fderiv ℝ g w v) (z-x) v := by
    have hcomp := (hG.differentiable (by simp)).differentiableAt.hasFDerivAt
      (x := z-x) |>.comp z (hshift z)
    have h := hcomp.fderiv
    change fderiv ℝ ((fun z => fderiv ℝ g z v) ∘
      (fun w : Phase d => w-x)) z v = _
    simpa [hshift z] using congrArg (fun L : Phase d →L[ℝ] ℝ => L v) h
  calc
    iteratedFDeriv ℝ 2 (fun z => g (z-x)) y ![v, v] =
        fderiv ℝ (fun z => fderiv ℝ (fun w => g (w-x)) z v) y v :=
      lionsMollifiedIteratedFDerivTwo (fun z => g (z-x))
        (hg.comp (by fun_prop)) y v
    _ = fderiv ℝ (fun z => fderiv ℝ g (z-x) v) y v := by
      have hfun : (fun z => fderiv ℝ (fun w => g (w-x)) z v) =
          fun z => fderiv ℝ g (z-x) v := by
        funext z
        exact congrArg (fun A : Phase d →L[ℝ] ℝ => A v) (hfirst z)
      rw [hfun]
    _ = fderiv ℝ (fun z => fderiv ℝ g z v) (y-x) v := hshiftSecond y

private theorem lionsMollifiedAdjointConvolutionPairing {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (ψ : Phase d → ℝ) (hψ : GKEK.IsPhaseTest ψ) (y : Phase d) :
    ∫ x, ψ x * GKEK.phaseLebesgueAdjointFor .forward U γ ε
      (fun z => phaseMollifier φ δ (x-z)) y ∂volume =
        GKEK.phaseLebesgueAdjointFor .forward U γ ε
          (phaseMollify φ δ ψ) y := by
  classical
  let ρ : Phase d → ℝ := phaseMollifier φ δ
  let V : Phase d → ℝ := phaseMollify φ δ ψ
  have hρ : ContDiff ℝ ∞ ρ := by
    have hcomp : ContDiff ℝ ∞ (fun z : Phase d => φ ((δ.1⁻¹) • z)) :=
      hφ.1.1.comp (by fun_prop)
    change ContDiff ℝ ∞ (((δ.1⁻¹) ^ (2*d)) •
      (fun z : Phase d => φ ((δ.1⁻¹) • z)))
    exact ContDiff.const_smul (((δ.1⁻¹) ^ (2*d) : ℝ)) hcomp
  have hρc : HasCompactSupport ρ := lionsMollifiedKernelCompactSupport φ hφ δ
  have hψInt : Integrable ψ volume := hψ.1.continuous.integrable_of_hasCompactSupport hψ.2
  have hV : ContDiff ℝ ∞ V := by
    have hfun : V = ψ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ := by
      funext z
      rfl
    rw [hfun]
    exact hρc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
      hψInt.locallyIntegrable hρ
  have hEven (z : Phase d) : ρ (-z) = ρ z := by
    simp [ρ, phaseMollifier, hφ.2.2.1]
  have hKernelEven (x : Phase d) : (fun z => ρ (x-z)) = fun z => ρ (z-x) := by
    funext z
    rw [show x-z = -(z-x) by abel]
    exact hEven (z-x)
  have hKernelCD (x : Phase d) : ContDiff ℝ ∞ (fun z => ρ (x-z)) :=
    hρ.comp (by fun_prop)
  have hKernelCD1 (x : Phase d) : ContDiff ℝ 1 (fun z => ρ (x-z)) :=
    (hKernelCD x).of_le (by norm_num)
  have hKernelCD2 (x : Phase d) : ContDiff ℝ 2 (fun z => ρ (x-z)) :=
    (hKernelCD x).of_le (by norm_num)
  let qdir : Phase d := Phase.mk y.p 0
  let pdir : Phase d := Phase.mk 0 (gradient U y.q + γ • y.p)
  have hQkernel (x : Phase d) :
      inner ℝ y.p (GKEK.gradQ (fun z : ℝ × Phase d => ρ (x-z.2)) (0,y)) =
        fderiv ℝ ρ (y-x) qdir := by
    have hs := phase_fderiv_eq_inner_gradQ_add_inner_gradP
      (fun z : Phase d => ρ (x-z)) (hKernelCD1 x) y y.p 0
    have hsplit : fderiv ℝ (fun z : Phase d => ρ (x-z)) y qdir =
        inner ℝ y.p (GKEK.gradQ (fun z : ℝ × Phase d => ρ (x-z.2)) (0,y)) := by
      simpa [qdir] using hs
    calc
      _ = fderiv ℝ (fun z : Phase d => ρ (x-z)) y qdir := hsplit.symm
      _ = fderiv ℝ (fun z : Phase d => ρ (z-x)) y qdir := by
        exact congrArg (fun f : Phase d → ℝ => fderiv ℝ f y qdir) (hKernelEven x)
      _ = fderiv ℝ ρ (y-x) qdir :=
        lionsMollifiedTranslateFDeriv ρ hρ x y qdir
  have hPkernel (x : Phase d) :
      inner ℝ (gradient U y.q + γ • y.p)
          (GKEK.gradP (fun z : ℝ × Phase d => ρ (x-z.2)) (0,y)) =
        fderiv ℝ ρ (y-x) pdir := by
    have hs := phase_fderiv_eq_inner_gradQ_add_inner_gradP
      (fun z : Phase d => ρ (x-z)) (hKernelCD1 x) y 0
        (gradient U y.q + γ • y.p)
    have hsplit : fderiv ℝ (fun z : Phase d => ρ (x-z)) y pdir =
        inner ℝ (gradient U y.q + γ • y.p)
          (GKEK.gradP (fun z : ℝ × Phase d => ρ (x-z.2)) (0,y)) := by
      simpa [pdir] using hs
    calc
      _ = fderiv ℝ (fun z : Phase d => ρ (x-z)) y pdir := hsplit.symm
      _ = fderiv ℝ (fun z : Phase d => ρ (z-x)) y pdir := by
        exact congrArg (fun f : Phase d → ℝ => fderiv ℝ f y pdir) (hKernelEven x)
      _ = fderiv ℝ ρ (y-x) pdir :=
        lionsMollifiedTranslateFDeriv ρ hρ x y pdir
  have hQV : inner ℝ y.p (GKEK.gradQ (fun z => V z.2) (0,y)) =
      fderiv ℝ V y qdir := by
    have hs := phase_fderiv_eq_inner_gradQ_add_inner_gradP V
      (hV.of_le (by norm_num)) y y.p 0
    simpa [qdir] using hs.symm
  have hPV : inner ℝ (gradient U y.q + γ • y.p)
      (GKEK.gradP (fun z => V z.2) (0,y)) = fderiv ℝ V y pdir := by
    have hs := phase_fderiv_eq_inner_gradQ_add_inner_gradP V
      (hV.of_le (by norm_num)) y 0 (gradient U y.q + γ • y.p)
    simpa [pdir] using hs.symm
  have hQpair :
      ∫ x, ψ x * inner ℝ y.p
        (GKEK.gradQ (fun z : ℝ × Phase d => ρ (x-z.2)) (0,y)) ∂volume =
        inner ℝ y.p (GKEK.gradQ (fun z => V z.2) (0,y)) := by
    calc
      _ = ∫ x, ψ x * fderiv ℝ ρ (y-x) qdir ∂volume := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => congrArg (fun a : ℝ => ψ x * a) (hQkernel x)
      _ = fderiv ℝ V y qdir :=
        (lionsMollifiedConvolutionFDeriv ρ hρ hρc ψ hψInt y qdir).symm
      _ = _ := hQV.symm
  have hPpair :
      ∫ x, ψ x * inner ℝ (gradient U y.q + γ • y.p)
          (GKEK.gradP (fun z : ℝ × Phase d => ρ (x-z.2)) (0,y)) ∂volume =
        inner ℝ (gradient U y.q + γ • y.p)
          (GKEK.gradP (fun z => V z.2) (0,y)) := by
    calc
      _ = ∫ x, ψ x * fderiv ℝ ρ (y-x) pdir ∂volume := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => congrArg (fun a : ℝ => ψ x * a) (hPkernel x)
      _ = fderiv ℝ V y pdir :=
        (lionsMollifiedConvolutionFDeriv ρ hρ hρc ψ hψInt y pdir).symm
      _ = _ := hPV.symm
  have hzero : ∫ x, ψ x * ρ (x-y) ∂volume = V y := by
    change ∫ x, ψ x * ρ (x-y) ∂volume = ∫ x, ψ x * ρ (y-x) ∂volume
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change ψ x * ρ (x-y) = ψ x * ρ (y-x)
      rw [show x-y = -(y-x) by abel]
      exact congrArg (fun a : ℝ => ψ x * a) (hEven (y-x))
  let eP : Fin d → Phase d := fun i => Phase.mk 0 (EuclideanSpace.single i 1)
  have hSecondCont (i : Fin d) : ContDiff ℝ ∞
      (fun z : Phase d => fderiv ℝ (fun w => fderiv ℝ ρ w (eP i)) z (eP i)) := by
    have hρ₁ : ContDiff ℝ ∞ (fun w : Phase d => fderiv ℝ ρ w (eP i)) :=
      (hρ.fderiv_right (by simp)).clm_apply contDiff_const
    have hρ₂ : ContDiff ℝ ∞ (fderiv ℝ
        (fun w : Phase d => fderiv ℝ ρ w (eP i))) := hρ₁.fderiv_right (by simp)
    exact hρ₂.clm_apply contDiff_const
  have hSecondInt (i : Fin d) : Integrable
      (fun x => ψ x * fderiv ℝ (fun z => fderiv ℝ ρ z (eP i))
        (y-x) (eP i)) volume := by
    have hfunCont : ContDiff ℝ ∞ (fun x : Phase d =>
        fderiv ℝ (fun z => fderiv ℝ ρ z (eP i)) (y-x) (eP i)) :=
      (hSecondCont i).comp (by fun_prop)
    exact (hψ.1.continuous.mul hfunCont.continuous).integrable_of_hasCompactSupport
      hψ.2.mul_right
  have hSecondKernel (i : Fin d) (x : Phase d) :
      iteratedFDeriv ℝ 2 (fun z => ρ (x-z)) y ![eP i, eP i] =
        fderiv ℝ (fun z => fderiv ℝ ρ z (eP i)) (y-x) (eP i) := by
    calc
      _ = iteratedFDeriv ℝ 2 (fun z => ρ (z-x)) y ![eP i, eP i] := by
        exact congrArg (fun f : Phase d → ℝ => iteratedFDeriv ℝ 2 f y ![eP i, eP i])
          (hKernelEven x)
      _ = _ := lionsMollifiedTranslateIteratedFDerivTwo ρ hρ x y (eP i)
  have hSecondPair (i : Fin d) :
      ∫ x, ψ x * iteratedFDeriv ℝ 2 (fun z => ρ (x-z)) y
        ![eP i, eP i] ∂volume = iteratedFDeriv ℝ 2 V y ![eP i, eP i] := by
    calc
      _ = ∫ x, ψ x * fderiv ℝ (fun z => fderiv ℝ ρ z (eP i))
          (y-x) (eP i) ∂volume := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => congrArg (fun a : ℝ => ψ x * a) (hSecondKernel i x)
      _ = fderiv ℝ (fun z => fderiv ℝ V z (eP i)) y (eP i) :=
        (lionsMollifiedConvolutionSecondFDeriv ρ hρ hρc ψ hψInt y
          (eP i) (eP i)).symm
      _ = iteratedFDeriv ℝ 2 V y ![eP i, eP i] :=
        (lionsMollifiedIteratedFDerivTwo V hV y (eP i)).symm
  have hLapKernel (x : Phase d) :
      GKEK.lapP (fun z : ℝ × Phase d => ρ (x-z.2)) (0,y) =
      ∑ i, iteratedFDeriv ℝ 2 (fun z => ρ (x-z)) y ![eP i, eP i] := by
    simpa [eP] using GKEK.Internal.Cauchy.lapP_eq_sum_iteratedFDeriv
      (fun z => ρ (x-z)) (hKernelCD2 x) y
  have hLapV : GKEK.lapP (fun z => V z.2) (0,y) =
      ∑ i, iteratedFDeriv ℝ 2 V y ![eP i, eP i] := by
    simpa [eP] using GKEK.Internal.Cauchy.lapP_eq_sum_iteratedFDeriv V
      (hV.of_le (by norm_num)) y
  have hLapPair :
      ∫ x, ψ x * GKEK.lapP
        (fun z : ℝ × Phase d => ρ (x-z.2)) (0,y) ∂volume =
        GKEK.lapP (fun z => V z.2) (0,y) := by
    calc
      _ = ∫ x, ∑ i, ψ x * iteratedFDeriv ℝ 2 (fun z => ρ (x-z)) y
            ![eP i, eP i] ∂volume := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          change ψ x * GKEK.lapP
              (fun z : ℝ × Phase d => ρ (x-z.2)) (0,y) =
            ∑ i, ψ x * iteratedFDeriv ℝ 2 (fun z => ρ (x-z)) y
              ![eP i, eP i]
          rw [hLapKernel x]
          simp only [Finset.mul_sum]
      _ = ∑ i, ∫ x, ψ x * iteratedFDeriv ℝ 2 (fun z => ρ (x-z)) y
            ![eP i, eP i] ∂volume := by
        apply integral_finsetSum
        intro i hi
        exact (hSecondInt i).congr
          (ae_of_all _ fun x => congrArg (fun a : ℝ => ψ x * a)
            (hSecondKernel i x).symm)
      _ = ∑ i, iteratedFDeriv ℝ 2 V y ![eP i, eP i] := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hSecondPair i
      _ = _ := hLapV.symm
  let Q : Phase d → ℝ := fun x => ψ x *
    inner ℝ y.p (GKEK.gradQ (fun z : ℝ × Phase d => ρ (x-z.2)) (0,y))
  let P : Phase d → ℝ := fun x => ψ x *
    inner ℝ (gradient U y.q + γ • y.p)
      (GKEK.gradP (fun z : ℝ × Phase d => ρ (x-z.2)) (0,y))
  let Z : Phase d → ℝ := fun x => ψ x * ρ (x-y)
  let L : Phase d → ℝ := fun x => ψ x *
    GKEK.lapP (fun z : ℝ × Phase d => ρ (x-z.2)) (0,y)
  have hQderiv : Continuous (fun x : Phase d => fderiv ℝ ρ (y-x) qdir) := by
    exact ((hρ.continuous_fderiv (by norm_num)).clm_apply continuous_const).comp
      (by fun_prop)
  have hPderiv : Continuous (fun x : Phase d => fderiv ℝ ρ (y-x) pdir) := by
    exact ((hρ.continuous_fderiv (by norm_num)).clm_apply continuous_const).comp
      (by fun_prop)
  have hQbaseInt : Integrable (fun x => ψ x * fderiv ℝ ρ (y-x) qdir) volume :=
    (hψ.1.continuous.mul hQderiv).integrable_of_hasCompactSupport hψ.2.mul_right
  have hPbaseInt : Integrable (fun x => ψ x * fderiv ℝ ρ (y-x) pdir) volume :=
    (hψ.1.continuous.mul hPderiv).integrable_of_hasCompactSupport hψ.2.mul_right
  have hQInt : Integrable Q volume := by
    exact hQbaseInt.congr (ae_of_all _ fun x => by simp [Q, hQkernel x])
  have hPInt : Integrable P volume := by
    exact hPbaseInt.congr (ae_of_all _ fun x => by simp [P, hPkernel x])
  have hZInt : Integrable Z volume := by
    exact (hψ.1.continuous.mul (hρ.continuous.comp
      (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport hψ.2.mul_right
  have hLInt : Integrable L volume := by
    have hsum : Integrable (fun x => ∑ i : Fin d,
        ψ x * iteratedFDeriv ℝ 2 (fun z => ρ (x-z)) y ![eP i, eP i]) volume :=
      integrable_finsetSum Finset.univ (fun i hi => by
        apply (hSecondInt i).congr
        exact ae_of_all _ fun x => congrArg (fun a : ℝ => ψ x * a)
          (hSecondKernel i x).symm)
    apply hsum.congr
    exact ae_of_all _ fun x => by
      simp only [L, hLapKernel x, Finset.mul_sum]
  have hwhole : Integrable (fun x => -Q x + P x + (γ * (d : ℝ)) * Z x +
      (γ * ε) * L x) volume := by
    exact ((hQInt.neg.add hPInt).add (hZInt.const_mul (γ * (d : ℝ)))).add
      (hLInt.const_mul (γ * ε))
  have hrewrite (x : Phase d) :
      ψ x * GKEK.phaseLebesgueAdjointFor .forward U γ ε
          (fun z => ρ (x-z)) y = -Q x + P x +
            (γ * (d : ℝ)) * Z x + (γ * ε) * L x := by
    simp [Q, P, Z, L, ρ, GKEK.phaseLebesgueAdjointFor,
      GKEK.spatialLebesgueAdjointFor, GKEK.spatialLebesgueAdjoint]
    ring
  have hgroup : (fun x : Phase d => -Q x + P x +
      (γ * (d : ℝ)) * Z x + (γ * ε) * L x) =
      fun x => (-Q x + P x) + ((γ * (d : ℝ)) * Z x + (γ * ε) * L x) := by
    funext x
    ring
  have hsplitIntegral :
      (∫ x, (-Q x + P x) +
          ((γ * (d : ℝ)) * Z x + (γ * ε) * L x) ∂volume) =
        (∫ x, -Q x + P x ∂volume) +
          (∫ x, (γ * (d : ℝ)) * Z x + (γ * ε) * L x ∂volume) :=
    integral_add (hQInt.neg.add hPInt)
      ((hZInt.const_mul (γ * (d : ℝ))).add (hLInt.const_mul (γ * ε)))
  have hsplitLeft : (∫ x, -Q x + P x ∂volume) =
      (∫ x, -Q x ∂volume) + (∫ x, P x ∂volume) :=
    integral_add hQInt.neg hPInt
  have hsplitRight :
      (∫ x, (γ * (d : ℝ)) * Z x + (γ * ε) * L x ∂volume) =
        (∫ x, (γ * (d : ℝ)) * Z x ∂volume) +
          (∫ x, (γ * ε) * L x ∂volume) :=
    integral_add (hZInt.const_mul (γ * (d : ℝ))) (hLInt.const_mul (γ * ε))
  calc
    _ = ∫ x, -Q x + P x + (γ * (d : ℝ)) * Z x + (γ * ε) * L x ∂volume := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => hrewrite x
    _ = ∫ x, (-Q x + P x) +
          ((γ * (d : ℝ)) * Z x + (γ * ε) * L x) ∂volume := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => congrFun hgroup x
    _ = -(∫ x, Q x ∂volume) + (∫ x, P x ∂volume) +
          (γ * (d : ℝ)) * (∫ x, Z x ∂volume) +
          (γ * ε) * (∫ x, L x ∂volume) := by
      rw [hsplitIntegral, hsplitLeft, hsplitRight, integral_neg,
        integral_const_mul, integral_const_mul]
      ring
    _ = -inner ℝ y.p (GKEK.gradQ (fun z => V z.2) (0,y)) +
          inner ℝ (gradient U y.q + γ • y.p) (GKEK.gradP (fun z => V z.2) (0,y)) +
          (γ * (d : ℝ)) * V y + (γ * ε) * GKEK.lapP (fun z => V z.2) (0,y) := by
      rw [← hQpair, ← hPpair, ← hzero, ← hLapPair]
    _ = GKEK.phaseLebesgueAdjointFor .forward U γ ε V y := by
      simp [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
        GKEK.spatialLebesgueAdjoint]

private theorem lionsMollifiedIntegralLinearFDerivCompact {E ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (b : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E) (f : E → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∫ x, fderiv ℝ f x (A x) ∂volume =
      -(∑ i : ι, inner ℝ (b i) (A (b i))) * ∫ x, f x ∂volume := by
  classical
  have hdecomp (x : E) : A x = ∑ i, inner ℝ (b i) x • A (b i) := by
    calc
      A x = A (∑ i, (b.repr x).ofLp i • b i) := congrArg A (b.sum_repr x).symm
      _ = ∑ i, (b.repr x).ofLp i • A (b i) := by simp
      _ = ∑ i, inner ℝ (b i) x • A (b i) := by simp [b.repr_apply_apply]
  have hpoint (x : E) : fderiv ℝ f x (A x) =
      ∑ i, inner ℝ (b i) x * fderiv ℝ f x (A (b i)) := by
    rw [hdecomp, map_sum]
    simp only [map_smul, smul_eq_mul]
  have hfint : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hfc
  have hterm (i : ι) :
      Integrable (fun x => inner ℝ (b i) x * fderiv ℝ f x (A (b i))) volume := by
    let g : E → ℝ := fun x => fderiv ℝ f x (A (b i))
    have hgcont : Continuous g := by
      dsimp [g]
      exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const
    have hgc : HasCompactSupport g := by
      change IsCompact (tsupport g)
      exact hfc.isCompact.of_isClosed_subset (isClosed_tsupport g)
        (tsupport_fderiv_apply_subset ℝ (A (b i)))
    have hcoord : LocallyIntegrable (fun x => inner ℝ (b i) x) volume := by
      exact (by fun_prop : Continuous (fun x => inner ℝ (b i) x)).locallyIntegrable
    simpa [g, smul_eq_mul] using
      hcoord.integrable_smul_right_of_hasCompactSupport hgcont hgc
  have hsumint : Integrable
      (fun x => ∑ i : ι, inner ℝ (b i) x * fderiv ℝ f x (A (b i))) volume :=
    integrable_finsetSum Finset.univ (fun i hi => hterm i)
  have hparts (i : ι) :
      ∫ x, inner ℝ (b i) x * fderiv ℝ f x (A (b i)) ∂volume =
        -inner ℝ (b i) (A (b i)) * ∫ x, f x ∂volume := by
    let c : E → ℝ := fun x => inner ℝ (b i) x
    have hc_eq : c = innerSL ℝ (b i) := by
      funext x
      simp [c, innerSL_apply_apply]
    have hcderiv (x : E) : fderiv ℝ c x (A (b i)) = inner ℝ (b i) (A (b i)) := by
      have hcfd : fderiv ℝ c x = innerSL ℝ (b i) := by
        rw [hc_eq, ContinuousLinearMap.fderiv]
      rw [hcfd, innerSL_apply_apply]
    have hccont : Continuous c := by fun_prop
    have hcLoc : LocallyIntegrable c volume := hccont.locallyIntegrable
    have hcf : Integrable (fun x => c x * f x) volume := by
      simpa [c, smul_eq_mul] using
        hcLoc.integrable_smul_right_of_hasCompactSupport hf.continuous hfc
    have hcderivf : Integrable
        (fun x => fderiv ℝ c x (A (b i)) * f x) volume := by
      have hconst : Integrable
          (fun x => inner ℝ (b i) (A (b i)) * f x) volume := hfint.const_mul _
      apply hconst.congr
      filter_upwards with x
      simp only [hcderiv x]
    have hfderivcont : Continuous (fun x => fderiv ℝ f x (A (b i))) := by
      exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const
    have hfderivcompact : HasCompactSupport
        (fun x => fderiv ℝ f x (A (b i))) := by
      change IsCompact (tsupport (fun x => fderiv ℝ f x (A (b i))))
      exact hfc.isCompact.of_isClosed_subset (isClosed_tsupport _)
        (tsupport_fderiv_apply_subset ℝ (A (b i)))
    have hcfderiv : Integrable
        (fun x => c x * fderiv ℝ f x (A (b i))) volume := by
      simpa [c, smul_eq_mul] using
        hcLoc.integrable_smul_right_of_hasCompactSupport hfderivcont hfderivcompact
    have hbyParts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      hcderivf hcfderiv hcf
      (fun x hx => by
        rw [hc_eq]
        fun_prop)
      (fun x hx => (hf.differentiable (by simp)).differentiableAt)
    calc
      ∫ x, inner ℝ (b i) x * fderiv ℝ f x (A (b i)) ∂volume =
          ∫ x, c x * fderiv ℝ f x (A (b i)) ∂volume := by rfl
      _ = -∫ x, fderiv ℝ c x (A (b i)) * f x ∂volume := hbyParts
      _ = -inner ℝ (b i) (A (b i)) * ∫ x, f x ∂volume := by
        simp_rw [hcderiv]
        rw [integral_const_mul]
        ring
  calc
    ∫ x, fderiv ℝ f x (A x) ∂volume =
        ∫ x, ∑ i : ι, inner ℝ (b i) x * fderiv ℝ f x (A (b i)) ∂volume := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall hpoint
    _ = ∑ i : ι,
        ∫ x, inner ℝ (b i) x * fderiv ℝ f x (A (b i)) ∂volume := by
          rw [integral_finsetSum Finset.univ (fun i hi => hterm i)]
    _ = -(∑ i : ι, inner ℝ (b i) (A (b i))) * ∫ x, f x ∂volume := by
          simp_rw [hparts]
          calc
            (∑ i : ι, -inner ℝ (b i) (A (b i)) * ∫ x, f x ∂volume) =
                ∑ i, -(inner ℝ (b i) (A (b i)) * ∫ x, f x ∂volume) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
            _ = -(∑ i : ι,
                inner ℝ (b i) (A (b i)) * ∫ x, f x ∂volume) := by
              rw [Finset.sum_neg_distrib]
            _ = -(∑ i : ι, inner ℝ (b i) (A (b i))) * ∫ x, f x ∂volume := by
              rw [← Finset.sum_mul]
              ring

private def lionsMollifiedForwardDriftCLM {d : ℕ} (γ : ℝ) :
    Phase d →L[ℝ] Phase d :=
  let e : Phase d ≃L[ℝ] Pos d × Pos d :=
    WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
  let s : (Pos d × Pos d) →L[ℝ] Pos d := ContinuousLinearMap.snd ℝ (Pos d) (Pos d)
  e.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.prod s ((-γ) • s)).comp e.toContinuousLinearMap)

private theorem lionsMollifiedForwardDriftCLM_apply {d : ℕ} (γ : ℝ) (x : Phase d) :
    lionsMollifiedForwardDriftCLM γ x = linearDrift .forward γ x := by
  simp [lionsMollifiedForwardDriftCLM, linearDrift, GKEK.Phase.p, GKEK.Phase.mk]

private theorem lionsMollifiedForwardDriftTrace {d : ℕ} (γ : ℝ) :
    ∑ i : Fin d ⊕ Fin d,
      inner ℝ ((EuclideanSpace.basisFun (Fin d) ℝ).prod
        (EuclideanSpace.basisFun (Fin d) ℝ) i)
        (linearDrift .forward γ ((EuclideanSpace.basisFun (Fin d) ℝ).prod
          (EuclideanSpace.basisFun (Fin d) ℝ) i)) = -(γ * (d : ℝ)) := by
  simp [linearDrift, OrthonormalBasis.prod, GKEK.Phase.p, GKEK.Phase.mk,
    inner_smul_right]
  ring

private theorem lionsMollifiedForwardDriftIntegral {d : ℕ} (γ : ℝ)
    (f : Phase d → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∫ x, fderiv ℝ f x (linearDrift .forward γ x) ∂volume =
      γ * (d : ℝ) * ∫ x, f x ∂volume := by
  let b : OrthonormalBasis (Fin d ⊕ Fin d) ℝ (Phase d) :=
    OrthonormalBasis.prod (EuclideanSpace.basisFun (Fin d) ℝ)
      (EuclideanSpace.basisFun (Fin d) ℝ)
  have hmain := lionsMollifiedIntegralLinearFDerivCompact b
    (lionsMollifiedForwardDriftCLM γ) f hf hfc
  have htrace : ∑ i : Fin d ⊕ Fin d, inner ℝ (b i)
      (lionsMollifiedForwardDriftCLM γ (b i)) = -(γ * (d : ℝ)) := by
    simp_rw [lionsMollifiedForwardDriftCLM_apply]
    exact lionsMollifiedForwardDriftTrace γ
  have hpoint (x : Phase d) :
      fderiv ℝ f x (linearDrift .forward γ x) =
        fderiv ℝ f x (lionsMollifiedForwardDriftCLM γ x) := by
    rw [lionsMollifiedForwardDriftCLM_apply]
  rw [show (∫ x, fderiv ℝ f x (linearDrift .forward γ x) ∂volume) =
      ∫ x, fderiv ℝ f x (lionsMollifiedForwardDriftCLM γ x) ∂volume from ?_]
  · rw [hmain, htrace]
    ring
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => (hpoint x).symm

private theorem lionsMollifiedKernelMeanZero {d : ℕ} (γ : ℝ)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    ∫ x, commutatorKernel .forward γ φ δ x ∂volume = 0 := by
  let ρ : Phase d → ℝ := phaseMollifier φ δ
  have hρ : ContDiff ℝ ∞ ρ := by
    have hcomp : ContDiff ℝ ∞ (fun y : Phase d => φ ((δ.1⁻¹) • y)) :=
      hφ.1.1.comp (by fun_prop)
    change ContDiff ℝ ∞
      (((δ.1⁻¹) ^ (2 * d)) • (fun y : Phase d => φ ((δ.1⁻¹) • y)))
    exact ContDiff.const_smul ((δ.1⁻¹) ^ (2 * d)) hcomp
  have hρcompact := lionsMollifiedKernelCompactSupport φ hφ δ
  have hρint : Integrable ρ volume := hρ.continuous.integrable_of_hasCompactSupport hρcompact
  have hdrift := lionsMollifiedForwardDriftIntegral γ ρ hρ hρcompact
  have hderivInt : Integrable
      (fun x => fderiv ℝ ρ x (linearDrift .forward γ x)) volume := by
    let A : Phase d →L[ℝ] Phase d := lionsMollifiedForwardDriftCLM γ
    have hcont : Continuous (fun x => fderiv ℝ ρ x (A x)) := by
      exact (hρ.continuous_fderiv (by simp)).clm_apply (A.continuous.comp continuous_id)
    have hcompact : HasCompactSupport (fun x => fderiv ℝ ρ x (A x)) := by
      change IsCompact (tsupport (fun x => fderiv ℝ ρ x (A x)))
      apply hρcompact.isCompact.of_isClosed_subset (isClosed_tsupport _)
      change closure (Function.support (fun x => fderiv ℝ ρ x (A x))) ⊆ tsupport ρ
      apply closure_minimal _ (isClosed_tsupport ρ)
      intro x hx
      by_contra hnot
      have hfd : fderiv ℝ ρ x = 0 := fderiv_of_notMem_tsupport ℝ hnot
      exact (Function.mem_support.mp hx) (by simp [hfd])
    have hint : Integrable (fun x => fderiv ℝ ρ x (A x)) volume :=
      hcont.integrable_of_hasCompactSupport hcompact
    apply hint.congr
    filter_upwards with x
    rw [lionsMollifiedForwardDriftCLM_apply]
  have hfirstEq :
      ∫ x, inner ℝ (linearDrift .forward γ x) (gradient ρ x) ∂volume =
        ∫ x, fderiv ℝ ρ x (linearDrift .forward γ x) ∂volume := by
    apply integral_congr_ae
    filter_upwards with x
    rw [real_inner_comm, inner_gradient_left]
  have hfirstInt : Integrable
      (fun x => inner ℝ (linearDrift .forward γ x) (gradient ρ x)) volume := by
    apply hderivInt.congr
    filter_upwards with x
    have hinner : inner ℝ (linearDrift .forward γ x) (gradient ρ x) =
        fderiv ℝ ρ x (linearDrift .forward γ x) := by
      rw [real_inner_comm, inner_gradient_left]
    exact hinner.symm
  have hpoint (x : Phase d) : commutatorKernel .forward γ φ δ x =
      inner ℝ (linearDrift .forward γ x) (gradient ρ x) - γ * (d : ℝ) * ρ x := by
    simp [commutatorKernel, linearDriftDerivative, ρ]
  calc
    ∫ x, commutatorKernel .forward γ φ δ x ∂volume =
        ∫ x, (inner ℝ (linearDrift .forward γ x) (gradient ρ x) -
          γ * (d : ℝ) * ρ x) ∂volume := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hpoint
    _ = ∫ x, inner ℝ (linearDrift .forward γ x) (gradient ρ x) ∂volume -
          ∫ x, γ * (d : ℝ) * ρ x ∂volume :=
      integral_sub hfirstInt
        (hρint.const_mul (γ * (d : ℝ)))
    _ = γ * (d : ℝ) * ∫ x, ρ x ∂volume - γ * (d : ℝ) * ∫ x, ρ x ∂volume := by
      rw [hfirstEq, hdrift, integral_const_mul]
    _ = 0 := sub_self _

private theorem lionsMollifiedCommutatorKernelSupport {d : ℕ} (γ : ℝ)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    tsupport (commutatorKernel .forward γ φ δ) ⊆ Metric.closedBall 0 δ.1 := by
  let ρ : Phase d → ℝ := phaseMollifier φ δ
  have hρ : ContDiff ℝ ∞ ρ := by
    have hcomp : ContDiff ℝ ∞ (fun y : Phase d => φ ((δ.1⁻¹) • y)) :=
      hφ.1.1.comp (by fun_prop)
    change ContDiff ℝ ∞
      (((δ.1⁻¹) ^ (2 * d)) • (fun y : Phase d => φ ((δ.1⁻¹) • y)))
    exact ContDiff.const_smul ((δ.1⁻¹) ^ (2 * d)) hcomp
  have hsupport : tsupport (commutatorKernel .forward γ φ δ) ⊆ tsupport ρ := by
    change closure (Function.support (commutatorKernel .forward γ φ δ)) ⊆ tsupport ρ
    apply closure_minimal _ (isClosed_tsupport ρ)
    intro x hx
    by_contra hnot
    have hρzero : ρ x = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hnot).eq_of_nhds
    have hderiv : fderiv ℝ ρ x = 0 := fderiv_of_notMem_tsupport ℝ hnot
    have hgradzero : gradient ρ x = 0 := by simp [gradient, hderiv]
    have hkernel : commutatorKernel .forward γ φ δ x = 0 := by
      simp [commutatorKernel, linearDriftDerivative, ρ, hρzero, hgradzero]
    exact (Function.mem_support.mp hx) hkernel
  exact hsupport.trans (lionsMollifiedKernelSupport φ hφ δ)

private theorem lionsMollifiedCommutatorKernelCompactSupport {d : ℕ} (γ : ℝ)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    HasCompactSupport (commutatorKernel .forward γ φ δ) := by
  change IsCompact (tsupport (commutatorKernel .forward γ φ δ))
  exact (isCompact_closedBall (0 : Phase d) δ.1).of_isClosed_subset
    (isClosed_tsupport _) (lionsMollifiedCommutatorKernelSupport γ φ hφ δ)

private theorem lionsMollifiedCommutatorKernelConvolution {d : ℕ} (γ : ℝ)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (f : Phase d → ℝ) (hf : Integrable f volume) (x : Phase d) :
    commutator (fun z : ℝ × Phase d => f z.2) .forward γ φ δ 0 x =
      ∫ y, f y * commutatorKernel .forward γ φ δ (x - y) ∂volume := by
  let k : Phase d → ℝ := commutatorKernel .forward γ φ δ
  have hkcont : Continuous k :=
    (lionsMollifiedKernelContDiff γ φ hφ δ).continuous
  have hkcompact : HasCompactSupport k := lionsMollifiedCommutatorKernelCompactSupport γ φ hφ δ
  have hkint : Integrable k volume := hkcont.integrable_of_hasCompactSupport hkcompact
  have hkmean : ∫ y, k y ∂volume = 0 := lionsMollifiedKernelMeanZero γ φ hφ δ
  obtain ⟨Ck, hCk⟩ := hkcont.bounded_above_of_compact_support hkcompact
  have hfirst : Integrable (fun y => f y * k (x - y)) volume := by
    apply (hf.norm.const_mul Ck).mono'
    · exact hf.aestronglyMeasurable.mul
        (hkcont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · filter_upwards with y
      rw [Real.norm_eq_abs]
      calc
        |f y * k (x-y)| = |f y| * |k (x-y)| := abs_mul _ _
        _ ≤ |f y| * Ck := by gcongr; exact hCk (x-y)
        _ = Ck * ‖f y‖ := by rw [← Real.norm_eq_abs]; ring
  have hshiftfun : HasCompactSupport (fun y : Phase d => k (x-y)) := by
    let S := (fun z : Phase d => x-z) '' tsupport k
    have hS : IsCompact S := hkcompact.isCompact.image (continuous_const.sub continuous_id)
    have hsupp : tsupport (fun y : Phase d => k (x-y)) ⊆ S := by
      change closure (Function.support (fun y : Phase d => k (x-y))) ⊆ S
      apply closure_minimal _ hS.isClosed
      intro y hy
      have hky : k (x-y) ≠ 0 := Function.mem_support.mp hy
      exact ⟨x-y, subset_tsupport k hky, by abel⟩
    change IsCompact (tsupport (fun y : Phase d => k (x-y)))
    exact hS.of_isClosed_subset (isClosed_tsupport _) hsupp
  have hshiftint : Integrable (fun y : Phase d => k (x-y)) volume :=
    (hkcont.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport hshiftfun
  have hsecond : Integrable (fun y => f x * k (x-y)) volume := hshiftint.const_mul (f x)
  have hshift : ∫ y, k (x-y) ∂volume = ∫ y, k y ∂volume := by
    calc
      ∫ y, k (x-y) ∂volume = ∫ y, k (y-x) ∂volume := by
        apply integral_congr_ae
        filter_upwards with y
        calc
          k (x-y) = k (-(y-x)) := congrArg k (by abel)
          _ = k (y-x) := by
            simpa [k] using lionsMollifiedKernelEven .forward γ φ hφ δ (y-x)
      _ = ∫ y, k y ∂volume := integral_sub_right_eq_self k x
  have hsplit (y : Phase d) : (f y - f x) * k (x-y) =
      f y * k (x-y) - f x * k (x-y) := by ring
  change (∫ y, (f y - f x) * k (x-y) ∂volume) =
    ∫ y, f y * commutatorKernel .forward γ φ δ (x-y) ∂volume
  calc
    (∫ y, (f y - f x) * k (x-y) ∂volume) =
        ∫ y, (f y * k (x-y) - f x * k (x-y)) ∂volume := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall hsplit
    _ = ∫ y, f y * k (x-y) ∂volume - ∫ y, f x * k (x-y) ∂volume :=
      integral_sub hfirst hsecond
    _ = ∫ y, f y * k (x-y) ∂volume := by
      rw [integral_const_mul, hshift, hkmean]
      ring

private theorem lionsMollifiedCommutatorContDiffOfLocallyIntegrable {d : ℕ} (γ : ℝ)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (f : Phase d → ℝ) (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (commutator (fun z : ℝ × Phase d => f z.2) .forward γ φ δ 0) := by
  have hkcontDiff := lionsMollifiedKernelContDiff γ φ hφ δ
  have hkcompact := lionsMollifiedCommutatorKernelCompactSupport γ φ hφ δ
  apply contDiff_iff_contDiffAt.mpr
  intro x
  let B : Set (Phase d) := Metric.closedBall x (δ.1 + 1)
  let fB : Phase d → ℝ := B.indicator f
  have hB : IsCompact B := isCompact_closedBall _ _
  have hfBlocal : IntegrableOn f B volume := (locallyIntegrable_iff.mp hf) B hB
  have hfB : Integrable fB volume :=
    (integrable_indicator_iff hB.measurableSet).2 hfBlocal
  have hconv : ContDiff ℝ ∞
      (fun x' => ∫ y, fB y * commutatorKernel .forward γ φ δ (x'-y) ∂volume) := by
    have hconvEq : (fun x' => ∫ y, fB y * commutatorKernel .forward γ φ δ (x'-y) ∂volume) =
        fB ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] commutatorKernel .forward γ φ δ := by
      funext x'
      rfl
    rw [hconvEq]
    exact hkcompact.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
      hfB.locallyIntegrable hkcontDiff
  have hlocalEq :
      (fun x' => commutator (fun z : ℝ × Phase d => f z.2) .forward γ φ δ 0 x') =ᶠ[𝓝 x]
      (fun x' => ∫ y, fB y * commutatorKernel .forward γ φ δ (x'-y) ∂volume) := by
    filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1)] with x' hx'
    have hxB : x' ∈ B := by
      have hdist : dist x' x < 1 := Metric.mem_ball.mp hx'
      change dist x' x ≤ δ.1 + 1
      exact hdist.le.trans (by linarith [δ.2])
    rw [← lionsMollifiedCommutatorKernelConvolution γ φ hφ δ fB hfB x']
    unfold commutator
    apply integral_congr_ae
    filter_upwards with y
    by_cases hyB : y ∈ B
    · simp [fB, hxB, hyB]
    · have hkernelzero : commutatorKernel .forward γ φ δ (x'-y) = 0 := by
        by_contra hne
        have hmem : x'-y ∈ Metric.closedBall (0 : Phase d) δ.1 := by
          have hpoint := lionsMollifiedCommutatorKernelSupport γ φ hφ δ
            (subset_tsupport _ hne)
          exact hpoint
        apply hyB
        rw [Metric.mem_closedBall]
        calc
          dist y x ≤ dist y x' + dist x' x := dist_triangle y x' x
          _ = dist x' y + dist x' x := by rw [dist_comm]
          _ ≤ δ.1 + 1 := by
            have hxy := Metric.mem_closedBall.mp hmem
            have hdist : dist x' y = dist (x'-y) 0 := by
              simp only [dist_eq_norm, sub_zero]
            have hx'x : dist x' x < 1 := Metric.mem_ball.mp hx'
            rw [← hdist] at hxy
            linarith
      simp [fB, hxB, hyB, hkernelzero]
  exact hconv.contDiffAt.congr_of_eventuallyEq hlocalEq

private theorem lionsMollifiedPhaseMollifyContDiff {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (f : Phase d → ℝ) (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (phaseMollify φ δ f) := by
  have hφsmooth : ContDiff ℝ ∞ (phaseMollifier φ δ) := by
    have hcomp : ContDiff ℝ ∞ (fun y : Phase d => φ ((δ.1⁻¹) • y)) :=
      hφ.1.1.comp (by fun_prop)
    change ContDiff ℝ ∞
      (((δ.1⁻¹) ^ (2 * d)) • (fun y : Phase d => φ ((δ.1⁻¹) • y)))
    exact ContDiff.const_smul ((δ.1⁻¹) ^ (2 * d)) hcomp
  have hφcompact := lionsMollifiedKernelCompactSupport φ hφ δ
  have hconv : phaseMollify φ δ f =
      f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] phaseMollifier φ δ := by
    funext x
    rfl
  rw [hconv]
  exact hφcompact.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    hf hφsmooth

private theorem lionsMollifiedContinuousOfTestPairing {d : ℕ}
    (f g : Phase d → ℝ) (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume) (hfc : Continuous f) (hgc : Continuous g)
    (hpair : ∀ ψ : Phase d → ℝ, GKEK.IsPhaseTest ψ →
      ∫ x, ψ x * f x ∂volume = ∫ x, ψ x * g x ∂volume) :
    ∀ x, f x = g x := by
  have hae := ae_eq_of_integral_contDiff_smul_eq hf hg (by
    intro ψ hψ hψc
    simpa only [smul_eq_mul] using hpair ψ ⟨hψ, hψc⟩)
  have heq : f =ᵐ[volume] g := hae
  intro x
  exact congrFun ((hfc.ae_eq_iff_eq volume hgc).1 heq) x

/- Adapted from the coordinate-derivative regularity argument in
   `LcLemBoundsSubtractBarrier.lean`; these helpers establish smoothness in the full phase
   variable before restricting to momentum slices. -/
private theorem lionsMollifiedMomentumPartialContDiff {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (i : Fin d) :
    ContDiff ℝ ∞ (fun z => GKEK.spacetimeMomentumPartial ψ i z) := by
  let F : (ℝ × Phase d) → Pos d → ℝ := fun z p =>
    ψ (z.1, Phase.mk z.2.q p)
  have hq : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.q) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
      (WithLp.ofLp z.2).1)
    exact WithLp.contDiff_ofLp.fst.comp (by fun_prop)
  have hq' : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => z.1.2.q) := hq.comp (by fun_prop)
  have hpair : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => (z.1.2.q, z.2)) :=
    hq'.prodMk (by fun_prop)
  have hphase : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => Phase.mk z.1.2.q z.2) := by
    change ContDiff ℝ ∞ (fun z : (ℝ × Phase d) × Pos d => WithLp.toLp 2
      (z.1.2.q, z.2))
    exact WithLp.contDiff_toLp.comp hpair
  have hmap : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => (z.1.1, Phase.mk z.1.2.q z.2)) :=
    (contDiff_fst.comp contDiff_fst).prodMk hphase
  have hjoint : ContDiff ℝ ∞ (Function.uncurry F) := hψ.comp hmap
  have hp : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.p) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
      (WithLp.ofLp z.2).2)
    exact WithLp.contDiff_ofLp.snd.comp (by fun_prop)
  have hk : ContDiff ℝ ∞
      (fun _ : ℝ × Phase d => EuclideanSpace.single i (1 : ℝ)) := contDiff_const
  have hpartial := hjoint.fderiv_apply hp hk (by simp)
  simpa [GKEK.spacetimeMomentumPartial, F] using hpartial

private theorem lionsMollifiedGradientCoordinate {d : ℕ}
    (f : Pos d → ℝ) (x : Pos d) (i : Fin d) :
    fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) = gradient f x i := by
  calc
    fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) =
        inner ℝ (gradient f x) (EuclideanSpace.single i (1 : ℝ)) :=
      (inner_gradient_left (f := f) (x := x)
        (y := EuclideanSpace.single i (1 : ℝ))).symm
    _ = gradient f x i := by
      rw [EuclideanSpace.inner_single_right]
      simp

private theorem lionsMollifiedGradPSmooth {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (GKEK.gradP ψ) := by
  apply (contDiff_piLp (2 : ℝ≥0∞)).2
  intro i
  have heq : (fun z : ℝ × Phase d => GKEK.spacetimeMomentumPartial ψ i z) =
      fun z => GKEK.gradP ψ z i := by
    funext z
    exact lionsMollifiedGradientCoordinate
      (fun p => ψ (z.1, Phase.mk z.2.q p)) z.2.p i
  rw [← heq]
  exact lionsMollifiedMomentumPartialContDiff ψ hψ i

private theorem lionsMollifiedGradQSmooth {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (GKEK.gradQ ψ) := by
  apply (contDiff_piLp (2 : ℝ≥0∞)).2
  intro i
  let positionPartial (z : ℝ × Phase d) :=
    fderiv ℝ (fun q => ψ (z.1, Phase.mk q z.2.p)) z.2.q
      (EuclideanSpace.single i (1 : ℝ))
  have heq : positionPartial = fun z => GKEK.gradQ ψ z i := by
    funext z
    exact lionsMollifiedGradientCoordinate
      (fun q => ψ (z.1, Phase.mk q z.2.p)) z.2.q i
  rw [← heq]
  let F : (ℝ × Phase d) → Pos d → ℝ := fun z q =>
    ψ (z.1, Phase.mk q z.2.p)
  have hp : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.p) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
      (WithLp.ofLp z.2).2)
    exact WithLp.contDiff_ofLp.snd.comp (by fun_prop)
  have hleft : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => z.2) := by fun_prop
  have hright : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => z.1.2.p) := hp.comp (by fun_prop)
  have hpair : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => (z.2, z.1.2.p)) := hleft.prodMk hright
  have hphase : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => Phase.mk z.2 z.1.2.p) := by
    have hq : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.q) := by
      change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
        (WithLp.ofLp z.2).1)
      exact WithLp.contDiff_ofLp.fst.comp (by fun_prop)
    exact WithLp.contDiff_toLp.comp hpair
  have hmap : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => (z.1.1, Phase.mk z.2 z.1.2.p)) :=
    (contDiff_fst.comp contDiff_fst).prodMk hphase
  have hjoint : ContDiff ℝ ∞ (Function.uncurry F) := hψ.comp hmap
  have hq : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.q) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
      (WithLp.ofLp z.2).1)
    exact WithLp.contDiff_ofLp.fst.comp (by fun_prop)
  have hsingle : ContDiff ℝ ∞
      (fun _ : ℝ × Phase d => EuclideanSpace.single i (1 : ℝ)) := contDiff_const
  have hpartial := hjoint.fderiv_apply hq hsingle (by simp)
  simpa [positionPartial, F] using hpartial

private theorem lionsMollifiedLapPSum {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (z : ℝ × Phase d) :
    GKEK.lapP ψ z = ∑ i : Fin d,
      GKEK.spacetimeMomentumPartial
        (fun y => GKEK.spacetimeMomentumPartial ψ i y) i z := by
  let f : Pos d → ℝ := fun p => ψ (z.1, Phase.mk z.2.q p)
  have hmap : ContDiff ℝ ∞ (fun p : Pos d => (z.1, Phase.mk z.2.q p)) := by
    have hphase : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk z.2.q p) := by
      change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
    exact contDiff_const.prodMk hphase
  have hf : ContDiff ℝ ∞ f := hψ.comp hmap
  have hsum : Δ f z.2.p = ∑ i : Fin d,
      fderiv ℝ (fun p : Pos d => fderiv ℝ f p (EuclideanSpace.single i 1))
        z.2.p (EuclideanSpace.single i 1) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
      (EuclideanSpace.basisFun (Fin d) ℝ)]
    simp only [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]
    apply Finset.sum_congr rfl
    intro i hi
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) z.2.p :=
      (contDiff_infty_iff_fderiv.mp hf).2.differentiable (by simp) z.2.p
    rw [fderiv_clm_apply hfd (differentiableAt_const _)]
    simp
  have hpartial (i : Fin d) :
      GKEK.spacetimeMomentumPartial
          (fun y => GKEK.spacetimeMomentumPartial ψ i y) i z =
        fderiv ℝ (fun p : Pos d => fderiv ℝ f p (EuclideanSpace.single i 1))
          z.2.p (EuclideanSpace.single i 1) := by
    unfold GKEK.spacetimeMomentumPartial
    change fderiv ℝ
        (fun p : Pos d => fderiv ℝ f p (EuclideanSpace.single i 1))
        z.2.p (EuclideanSpace.single i 1) = _
    rfl
  unfold GKEK.lapP
  change Δ f z.2.p = _
  rw [hsum]
  apply Finset.sum_congr rfl
  intro i hi
  exact (hpartial i).symm

private theorem lionsMollifiedLapPSmooth {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (GKEK.lapP ψ) := by
  have hsum : ContDiff ℝ ∞ (fun z : ℝ × Phase d =>
      ∑ i : Fin d, GKEK.spacetimeMomentumPartial
        (fun y => GKEK.spacetimeMomentumPartial ψ i y) i z) := by
    simpa using (ContDiff.sum (s := Finset.univ) fun i hi =>
      lionsMollifiedMomentumPartialContDiff
        (fun y => GKEK.spacetimeMomentumPartial ψ i y)
        (lionsMollifiedMomentumPartialContDiff ψ hψ i) i)
  rw [show GKEK.lapP ψ = fun z =>
      ∑ i : Fin d, GKEK.spacetimeMomentumPartial
        (fun y => GKEK.spacetimeMomentumPartial ψ i y) i z from by
        funext z
        exact lionsMollifiedLapPSum ψ hψ z]
  exact hsum

private theorem lionsMollifiedGeneratorMomentumContDiff {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (f : ℝ × Phase d → ℝ)
    (t : ℝ) (q : Pos d)
    (hf : ContDiff ℝ ∞ (fun x : Phase d => f (t, x))) :
    ContDiff ℝ ∞ (fun p : Pos d =>
      GKEK.generator U γ ε f (t, Phase.mk q p)) := by
  let ψ : ℝ × Phase d → ℝ := fun z => f (t, z.2)
  have hψ : ContDiff ℝ ∞ ψ := hf.comp (by fun_prop)
  have hphase : ContDiff ℝ ∞ (fun p : Pos d => (t, Phase.mk q p)) := by
    have hmk : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk q p) := by
      change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (q, p))
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
    exact contDiff_const.prodMk hmk
  have hq : ContDiff ℝ ∞
      (fun p : Pos d => GKEK.gradQ ψ (t, Phase.mk q p)) :=
    (lionsMollifiedGradQSmooth ψ hψ).comp hphase
  have hp : ContDiff ℝ ∞
      (fun p : Pos d => GKEK.gradP ψ (t, Phase.mk q p)) :=
    (lionsMollifiedGradPSmooth ψ hψ).comp hphase
  have hlap : ContDiff ℝ ∞
      (fun p : Pos d => GKEK.lapP ψ (t, Phase.mk q p)) :=
    (lionsMollifiedLapPSmooth ψ hψ).comp hphase
  have hpcoord : ContDiff ℝ ∞ (fun p : Pos d => (Phase.mk q p).p) := by
    change ContDiff ℝ ∞ (fun p : Pos d => p)
    exact contDiff_id
  have hforceQ : ContDiff ℝ ∞ (fun p : Pos d => gradient U (Phase.mk q p).q) := by
    simpa [Phase.mk, Phase.q] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : Pos d => gradient U q))
  have hforce : ContDiff ℝ ∞
      (fun p : Pos d => gradient U (Phase.mk q p).q + γ • (Phase.mk q p).p) :=
    hforceQ.add (((contDiff_const : ContDiff ℝ ∞ (fun _ : Pos d => γ)).smul hpcoord))
  have hfirst : ContDiff ℝ ∞ (fun p : Pos d =>
      inner ℝ (Phase.mk q p).p (GKEK.gradQ ψ (t, Phase.mk q p))) :=
    ContDiff.inner ℝ hpcoord hq
  have hsecond : ContDiff ℝ ∞ (fun p : Pos d =>
      inner ℝ (gradient U (Phase.mk q p).q + γ • (Phase.mk q p).p)
        (GKEK.gradP ψ (t, Phase.mk q p))) := ContDiff.inner ℝ hforce hp
  have hthird : ContDiff ℝ ∞ (fun p : Pos d =>
      γ * ε * GKEK.lapP ψ (t, Phase.mk q p)) := by
    have hγε : ContDiff ℝ ∞ (fun _ : Pos d => γ * ε) := contDiff_const
    simpa using hγε.mul hlap
  have heq : (fun p : Pos d => GKEK.generator U γ ε f (t, Phase.mk q p)) =
      fun p => GKEK.generator U γ ε ψ (t, Phase.mk q p) := by
    funext p
    simp [GKEK.generator, ψ, GKEK.gradQ, GKEK.gradP, GKEK.lapP]
  rw [heq]
  unfold GKEK.generator
  exact hfirst.sub hsecond |>.add hthird

private theorem lionsMollifiedMomentumSliceContDiff {d : ℕ}
    (f : Phase d → ℝ) (hf : ContDiff ℝ ∞ f) (q : Pos d) :
    ContDiff ℝ ∞ (fun p : Pos d => f (Phase.mk q p)) := by
  have hphase : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  exact hf.comp hphase

private theorem lionsMollifiedForceDensityLocallyIntegrable {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U) (w : Phase d → ℝ)
    (hw : GKEK.LocallyMemLpOn volume Set.univ w) :
    LocallyIntegrable (fun y : Phase d => w y • gradient U y.q) volume := by
  classical
  let F : Phase d → Pos d := fun y => w y • gradient U y.q
  have hFloc : GKEK.LocallyMemLpOn volume Set.univ F := by
    intro K hK hKU
    have hwK := hw K hK hKU
    let Q : Set (Pos d) := Phase.q '' K
    have hQcompact : IsCompact Q := hK.image
      (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d)))
    obtain ⟨δQ, hδQ, hQextUniv⟩ :=
      hQcompact.exists_cthickening_subset_open isOpen_univ (by intro q hq; trivial)
    let Qext : Set (Pos d) := Metric.cthickening δQ Q
    have hQextCompact : IsCompact Qext := hQcompact.cthickening
    obtain ⟨C, hUlip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      hQextCompact (hLip.locallyLipschitzOn (s := Qext))
    have hbound : ∀ y ∈ K, ‖gradient U y.q‖ ≤ (C : ℝ) := by
      intro y hy
      have hqy : y.q ∈ Q := ⟨y, hy, rfl⟩
      have hqInterior : y.q ∈ interior Qext := by
        apply Metric.thickening_subset_interior_cthickening
        apply Metric.mem_thickening_iff.mpr
        refine ⟨y.q, hqy, ?_⟩
        simp [hδQ]
      have hUlipInterior : LipschitzOnWith C U (interior Qext) :=
        hUlip.mono interior_subset
      have hderiv := norm_fderiv_le_of_lipschitzOn ℝ
        (isOpen_interior.mem_nhds hqInterior) hUlipInterior
      calc
        ‖gradient U y.q‖ = ‖fderiv ℝ U y.q‖ := by
          rw [gradient]
          exact (InnerProductSpace.toDual ℝ (Pos d)).symm.norm_map _
        _ ≤ C := hderiv
    have hqCont : Continuous (Phase.q : Phase d → Pos d) := by
      exact continuous_fst.comp (WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d))
    have hgradMeas : Measurable (fun y : Phase d => gradient U y.q) := by
      change Measurable (fun y => (InnerProductSpace.toDual ℝ (Pos d)).symm
        (fderiv ℝ U (Phase.q y)))
      exact (InnerProductSpace.toDual ℝ (Pos d)).symm.continuous.measurable.comp
        ((measurable_fderiv ℝ U).comp hqCont.measurable)
    have hgradAEM : AEStronglyMeasurable (fun y : Phase d => gradient U y.q)
        (volume.restrict K) :=
      hgradMeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
    have hprodAEM : AEStronglyMeasurable F (volume.restrict K) := by
      exact hwK.aestronglyMeasurable.smul hgradAEM
    refine hwK.of_le_mul (c := (C : ℝ)) hprodAEM ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    dsimp [F]
    calc
      ‖w y • gradient U y.q‖ = ‖w y‖ * ‖gradient U y.q‖ := norm_smul _ _
      _ ≤ ‖w y‖ * (C : ℝ) :=
        mul_le_mul_of_nonneg_left (hbound y hy) (norm_nonneg _)
      _ = (C : ℝ) * ‖w y‖ := by ring
  exact locallyIntegrableOn_univ.mp
    (locallyIntegrableOn_of_locallyMemLpOn volume Set.univ isOpen_univ F hFloc)

private theorem lionsMollifiedForceComponentMomentumContDiff {d : ℕ}
    (U : Pos d → ℝ) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (u : ℝ → Phase d → ℝ) (t : ℝ) (q : Pos d)
    (i : Fin d) (huLoc : LocallyIntegrable (u t) volume)
    (hforceLoc : LocallyIntegrable
      (fun y : Phase d => u t y • gradient U y.q) volume) :
    ContDiff ℝ ∞ (fun p : Pos d =>
      forceCommutator U φ δ (Function.uncurry u) t (Phase.mk q p) i) ∧
      ∀ p : Pos d,
        forceCommutator U φ δ (Function.uncurry u) t (Phase.mk q p) i =
          phaseMollify φ δ (u t) (Phase.mk q p) * gradient U q i -
            phaseMollify φ δ (fun y => u t y * gradient U y.q i) (Phase.mk q p) := by
  let H : Phase d → ℝ := fun y => u t y * gradient U y.q i
  let evi : Pos d →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  have hHloc : LocallyIntegrable H volume := by
    have hcomp := evi.locallyIntegrableOn_comp
      (hforceLoc.locallyIntegrableOn Set.univ)
    change LocallyIntegrableOn (fun y : Phase d => evi (u t y • gradient U y.q))
      Set.univ volume at hcomp
    have heq : (fun y : Phase d => evi (u t y • gradient U y.q)) = H := by
      funext y
      simp [evi, H, smul_eq_mul]
    rw [heq] at hcomp
    exact locallyIntegrableOn_univ.mp hcomp
  have hsource : ContDiff ℝ ∞ (phaseMollify φ δ (u t)) :=
    lionsMollifiedPhaseMollifyContDiff φ hφ δ (u t) huLoc
  have hforceConv : ContDiff ℝ ∞ (phaseMollify φ δ H) :=
    lionsMollifiedPhaseMollifyContDiff φ hφ δ H hHloc
  have hsourceSlice : (fun p : Pos d => spacetimePhaseMollify φ δ
      (Function.uncurry u) t (Phase.mk q p)) =
      fun p => phaseMollify φ δ (u t) (Phase.mk q p) := by
    funext p
    rfl
  have hfirst : ContDiff ℝ ∞ (fun p : Pos d =>
      spacetimePhaseMollify φ δ (Function.uncurry u) t (Phase.mk q p) *
        gradient U q i) := by
    change ContDiff ℝ ∞ (fun p : Pos d =>
      phaseMollify φ δ (u t) (Phase.mk q p) * gradient U q i)
    exact (hsource.comp (by
      change ContDiff ℝ ∞ (fun p : Pos d => Phase.mk q p)
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id))).mul contDiff_const
  have hintCoord (x : Phase d) :
      evi (∫ y, (u t y * phaseMollifier φ δ (x-y)) • gradient U y.q ∂volume) =
        ∫ y, H y * phaseMollifier φ δ (x-y) ∂volume := by
    let kx : Phase d → ℝ := fun y => phaseMollifier φ δ (x-y)
    have hkCD : ContDiff ℝ ∞ (phaseMollifier φ δ) := by
      have hcomp : ContDiff ℝ ∞ (fun y : Phase d => φ ((δ.1⁻¹) • y)) :=
        hφ.1.1.comp (by fun_prop)
      change ContDiff ℝ ∞
        (((δ.1⁻¹) ^ (2 * d)) • (fun y : Phase d => φ ((δ.1⁻¹) • y)))
      exact ContDiff.const_smul ((δ.1⁻¹) ^ (2 * d)) hcomp
    have hkcont : Continuous kx := by
      exact hkCD.continuous.comp
        (by fun_prop : Continuous (fun y : Phase d => x-y))
    have hkcompact : HasCompactSupport kx := by
      apply (isCompact_closedBall x δ.1).of_isClosed_subset (isClosed_tsupport kx)
      intro y hy
      have hpre : tsupport (fun y : Phase d => phaseMollifier φ δ (x-y)) ⊆
          (fun y : Phase d => x-y) ⁻¹' tsupport (phaseMollifier φ δ) :=
        tsupport_comp_subset_preimage (phaseMollifier φ δ)
          (by fun_prop : Continuous (fun y : Phase d => x-y))
      have hpre' : tsupport kx ⊆
          (fun y : Phase d => x-y) ⁻¹' tsupport (phaseMollifier φ δ) := by
        simpa [kx] using hpre
      have hmem := lionsMollifiedKernelSupport φ hφ δ (hpre' hy)
      have hnorm : ‖x-y‖ ≤ δ.1 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hmem
      rw [Metric.mem_closedBall, dist_comm]
      simpa [dist_eq_norm] using hnorm
    have hvecInt : Integrable (fun y : Phase d =>
        kx y • (u t y • gradient U y.q)) volume :=
      hforceLoc.integrable_smul_left_of_hasCompactSupport hkcont hkcompact
    have hintegrand : (fun y : Phase d =>
        (u t y * phaseMollifier φ δ (x-y)) • gradient U y.q) =
        fun y => kx y • (u t y • gradient U y.q) := by
      funext y
      simp [kx, smul_smul, mul_comm]
    rw [hintegrand]
    calc
      evi (∫ y, kx y • (u t y • gradient U y.q) ∂volume) =
          ∫ y, evi (kx y • (u t y • gradient U y.q)) ∂volume :=
        (ContinuousLinearMap.integral_comp_comm evi hvecInt).symm
      _ = ∫ y, H y * phaseMollifier φ δ (x-y) ∂volume := by
        apply integral_congr_ae
        filter_upwards with y
        simp [evi, H, kx, smul_eq_mul, smul_smul, mul_comm]
        ring
  have hintCoord' (x : Phase d) :
      evi (∫ y, (u t y * phaseMollifier φ δ (x-y)) • gradient U y.q ∂volume) =
        ∫ y, (u t y * phaseMollifier φ δ (x-y)) * gradient U y.q i ∂volume := by
    calc
      _ = ∫ y, H y * phaseMollifier φ δ (x-y) ∂volume := hintCoord x
      _ = ∫ y, (u t y * phaseMollifier φ δ (x-y)) * gradient U y.q i ∂volume := by
        apply integral_congr_ae
        exact ae_of_all _ fun y => by dsimp [H]; ring
  have hsecondEq : (fun p : Pos d =>
      evi (∫ y, (u t y * phaseMollifier φ δ (Phase.mk q p-y)) •
        gradient U y.q ∂volume)) = fun p =>
          phaseMollify φ δ H (Phase.mk q p) := by
    funext p
    rw [hintCoord]
    rfl
  have hsecond : ContDiff ℝ ∞ (fun p : Pos d =>
      evi (∫ y, (u t y * phaseMollifier φ δ (Phase.mk q p-y)) •
        gradient U y.q ∂volume)) := by
    rw [hsecondEq]
    exact hforceConv.comp (by
      change ContDiff ℝ ∞ (fun p : Pos d => Phase.mk q p)
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id))
  have hcoordInt (p : Pos d) :
      (∫ y, (u t y * phaseMollifier φ δ (Phase.mk q p-y)) •
          gradient U y.q ∂volume).ofLp i =
        evi (∫ y, (u t y * phaseMollifier φ δ (Phase.mk q p-y)) •
          gradient U y.q ∂volume) := by
    simp [evi]
  have hforceEq : (fun p : Pos d =>
      forceCommutator U φ δ (Function.uncurry u) t (Phase.mk q p) i) =
      fun p =>
        spacetimePhaseMollify φ δ (Function.uncurry u) t (Phase.mk q p) *
          gradient U q i -
        evi (∫ y, (u t y * phaseMollifier φ δ (Phase.mk q p-y)) •
          gradient U y.q ∂volume) := by
    funext p
    simp only [forceCommutator, WithLp.ofLp_sub, Pi.sub_apply]
    rw [show (∫ y, (Function.uncurry u (t,y) *
        phaseMollifier φ δ (Phase.mk q p-y)) • gradient U y.q ∂volume).ofLp i =
      evi (∫ y, (u t y * phaseMollifier φ δ (Phase.mk q p-y)) •
        gradient U y.q ∂volume) by simpa [Function.uncurry] using hcoordInt p]
    simp [spacetimePhaseMollify, smul_eq_mul, Phase.q, Phase.mk]
  refine ⟨?_, ?_⟩
  · rw [hforceEq]
    exact hfirst.sub hsecond
  · intro p
    have h := congrFun hforceEq p
    calc
      _ = spacetimePhaseMollify φ δ (Function.uncurry u) t (Phase.mk q p) *
          gradient U q i - evi (∫ y, (u t y * phaseMollifier φ δ
            (Phase.mk q p-y)) • gradient U y.q ∂volume) := h
      _ = phaseMollify φ δ (u t) (Phase.mk q p) * gradient U q i -
          phaseMollify φ δ (fun y => u t y * gradient U y.q i) (Phase.mk q p) := by
        rw [congrFun hsourceSlice p, congrFun hsecondEq p]

private theorem lionsMollifiedGeneratorForceDivContDiff {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (u : Phase d → ℝ) (t : ℝ) (hu : LocallyIntegrable u volume)
    (hforce : LocallyIntegrable (fun y : Phase d => u y • gradient U y.q) volume) :
    ContDiff ℝ ∞ (fun x : Phase d =>
      GKEK.generator U γ ε (fun z => phaseMollify φ δ u z.2) (t, x) +
        momentumDivergence (fun z =>
          forceCommutator U φ δ (fun z => u z.2) z.1 z.2) (t, x)) := by
  classical
  let a : Phase d → ℝ := phaseMollify φ δ u
  have ha : ContDiff ℝ ∞ a := lionsMollifiedPhaseMollifyContDiff φ hφ δ u hu
  let A : ℝ × Phase d → ℝ := fun z => a z.2
  have hA : ContDiff ℝ ∞ A := ha.comp (by fun_prop)
  have hGradQ : ContDiff ℝ ∞ (GKEK.gradQ A) := lionsMollifiedGradQSmooth A hA
  have hGradP : ContDiff ℝ ∞ (GKEK.gradP A) := lionsMollifiedGradPSmooth A hA
  have hLap : ContDiff ℝ ∞ (GKEK.lapP A) := lionsMollifiedLapPSmooth A hA
  let F : ℝ × Phase d → Pos d := fun z =>
    forceCommutator U φ δ (fun z => u z.2) z.1 z.2
  let Hi : Fin d → Phase d → ℝ := fun i y =>
    phaseMollify φ δ (fun y0 => u y0 * gradient U y0.q i) y
  have hHi : ∀ i, ContDiff ℝ ∞ (Hi i) := by
    intro i
    let evi : Pos d →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have hlocal : LocallyIntegrable (fun y => u y * gradient U y.q i) volume := by
      have hcomp := evi.locallyIntegrableOn_comp (hforce.locallyIntegrableOn Set.univ)
      change LocallyIntegrableOn
        (fun y : Phase d => evi (u y • gradient U y.q)) Set.univ volume at hcomp
      have heq : (fun y : Phase d => evi (u y • gradient U y.q)) =
          fun y => u y * gradient U y.q i := by
        funext y
        simp [evi, smul_eq_mul]
      rw [heq] at hcomp
      exact locallyIntegrableOn_univ.mp hcomp
    have hsmooth := lionsMollifiedPhaseMollifyContDiff φ hφ δ
      (fun y => u y * gradient U y.q i) hlocal
    simpa [Hi] using hsmooth
  have hderiv (i : Fin d) (x : Phase d) :
      GKEK.phaseMomentumPartial (fun y => F (t, y) i) i x =
        gradient U x.q i * GKEK.phaseMomentumPartial a i x -
          GKEK.phaseMomentumPartial (Hi i) i x := by
    have hformula (p : Pos d) := (lionsMollifiedForceComponentMomentumContDiff
      U φ hφ δ (fun _ y => u y) t x.q i hu hforce).2 p
    have hformula' (p : Pos d) :
        forceCommutator U φ δ (fun z : ℝ × Phase d => u z.2) t
            (Phase.mk x.q p) i =
          phaseMollify φ δ u (Phase.mk x.q p) * gradient U x.q i -
            phaseMollify φ δ (fun y => u y * gradient U y.q i) (Phase.mk x.q p) := by
      have h := hformula p
      change forceCommutator U φ δ (fun z : ℝ × Phase d => u z.2) t
          (Phase.mk x.q p) i = _ at h
      simpa using h
    have hA' : DifferentiableAt ℝ (fun p : Pos d => a (Phase.mk x.q p)) x.p :=
      (ha.comp (by
        change ContDiff ℝ ∞ (fun p : Pos d => Phase.mk x.q p)
        exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id))).differentiable
          (by norm_num) x.p
    have hH' : DifferentiableAt ℝ (fun p : Pos d => Hi i (Phase.mk x.q p)) x.p :=
      ((hHi i).comp (by
        change ContDiff ℝ ∞ (fun p : Pos d => Phase.mk x.q p)
        exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id))).differentiable
          (by norm_num) x.p
    change fderiv ℝ (fun p : Pos d => F (t, Phase.mk x.q p) i) x.p
        (EuclideanSpace.single i 1) = _
    have hfun : (fun p : Pos d => F (t, Phase.mk x.q p) i) =
        fun p => a (Phase.mk x.q p) * gradient U x.q i - Hi i (Phase.mk x.q p) := by
      funext p
      simpa [F, Hi, a] using hformula' p
    rw [hfun]
    change fderiv ℝ ((fun p : Pos d => a (Phase.mk x.q p) *
        gradient U x.q i) - fun p : Pos d => Hi i (Phase.mk x.q p)) x.p
        (EuclideanSpace.single i 1) = _
    rw [fderiv_sub (hA'.mul_const _) hH']
    rw [fderiv_mul_const hA' _]
    simp only [sub_apply, smul_apply, phaseMomentumPartial, smul_eq_mul]
  have hdiv (x : Phase d) : momentumDivergence F (t, x) =
      (inner ℝ (gradient U x.q) (GKEK.gradP A (t, x)) -
        ∑ i : Fin d, GKEK.phaseMomentumPartial (Hi i) i x) := by
    rw [momentumDivergence]
    simp_rw [hderiv]
    have hsum := (EuclideanSpace.basisFun (Fin d) ℝ).sum_inner_mul_inner
      (gradient U x.q) (GKEK.gradP A (t, x))
    have hcoord (i : Fin d) :
        inner ℝ (gradient U x.q) (EuclideanSpace.basisFun (Fin d) ℝ i) *
          inner ℝ (EuclideanSpace.basisFun (Fin d) ℝ i) (GKEK.gradP A (t, x)) =
        gradient U x.q i * GKEK.phaseMomentumPartial a i x := by
      rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
      have hleft : inner ℝ (EuclideanSpace.single i (1 : ℝ))
          (GKEK.gradP A (t, x)) = (GKEK.gradP A (t, x)) i := by
        rw [EuclideanSpace.inner_single_left]
        simp
      have hgrad : (GKEK.gradP A (t, x)) i = GKEK.phaseMomentumPartial a i x := by
        change gradient (fun p : Pos d => a (Phase.mk x.q p)) x.p i = _
        exact (lionsMollifiedGradientCoordinate
          (fun p : Pos d => a (Phase.mk x.q p)) x.p i).symm
      rw [hleft, hgrad]
      simp
    have hsum' : ∑ i : Fin d, gradient U x.q i *
        GKEK.phaseMomentumPartial a i x =
        inner ℝ (gradient U x.q) (GKEK.gradP A (t, x)) := by
      simpa only [hcoord] using hsum
    rw [Finset.sum_sub_distrib, hsum']
  have hderivSmooth : ∀ i, ContDiff ℝ ∞ (fun z : ℝ × Phase d =>
      GKEK.spacetimeMomentumPartial A i z) := by
    intro i
    exact lionsMollifiedMomentumPartialContDiff A hA i
  have hHiSpace : ∀ i, ContDiff ℝ ∞ (fun z : ℝ × Phase d => Hi i z.2) := by
    intro i
    exact (hHi i).comp (by fun_prop)
  have hHiDeriv : ∀ i, ContDiff ℝ ∞ (fun z : ℝ × Phase d =>
      GKEK.spacetimeMomentumPartial (fun w => Hi i w.2) i z) := by
    intro i
    exact lionsMollifiedMomentumPartialContDiff (fun w => Hi i w.2) (hHiSpace i) i
  have hsumSmooth : ContDiff ℝ ∞ (fun z : ℝ × Phase d =>
      ∑ i : Fin d, GKEK.spacetimeMomentumPartial (fun w => Hi i w.2) i z) := by
    exact ContDiff.sum (s := Finset.univ) fun i _ => hHiDeriv i
  have hResidual : ContDiff ℝ ∞ (fun z : ℝ × Phase d =>
      inner ℝ z.2.p (GKEK.gradQ A z) -
        inner ℝ (γ • z.2.p) (GKEK.gradP A z) +
        γ * ε * GKEK.lapP A z -
          ∑ i : Fin d, GKEK.spacetimeMomentumPartial
            (fun w => Hi i w.2) i z) := by
    have hp : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.p) := by
      change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
        (WithLp.ofLp z.2).2)
      exact WithLp.contDiff_ofLp.snd.comp (by fun_prop)
    have h1 : ContDiff ℝ ∞ (fun z : ℝ × Phase d =>
        inner ℝ z.2.p (GKEK.gradQ A z)) := contDiff_inner.comp (hp.prodMk hGradQ)
    have h2 : ContDiff ℝ ∞ (fun z : ℝ × Phase d =>
        inner ℝ (γ • z.2.p) (GKEK.gradP A z)) :=
      contDiff_inner.comp ((ContDiff.const_smul γ hp).prodMk hGradP)
    have h3 : ContDiff ℝ ∞ (fun z : ℝ × Phase d => γ * ε * GKEK.lapP A z) :=
      ContDiff.const_smul (γ * ε) hLap
    exact ((h1.sub h2).add h3).sub hsumSmooth
  have hEq (x : Phase d) :
      GKEK.generator U γ ε A (t, x) + momentumDivergence F (t, x) =
        inner ℝ x.p (GKEK.gradQ A (t, x)) -
          inner ℝ (γ • x.p) (GKEK.gradP A (t, x)) +
          γ * ε * GKEK.lapP A (t, x) -
            ∑ i : Fin d, GKEK.phaseMomentumPartial (Hi i) i x := by
    rw [GKEK.generator, hdiv]
    simp only [inner_add_left, real_inner_smul_left]
    ring
  have hfun : (fun x : Phase d =>
      GKEK.generator U γ ε A (t, x) + momentumDivergence F (t, x)) =
      fun x => inner ℝ x.p (GKEK.gradQ A (t, x)) -
        inner ℝ (γ • x.p) (GKEK.gradP A (t, x)) + γ * ε * GKEK.lapP A (t, x) -
          ∑ i : Fin d, GKEK.phaseMomentumPartial (Hi i) i x := by
    funext x
    exact hEq x
  rw [hfun]
  exact (hResidual.comp (by fun_prop)).of_le (by simp)

private theorem lionsMollifiedMomentumDivergenceSliceContDiff {d : ℕ}
    (F : ℝ × Phase d → Pos d) (t : ℝ) (q : Pos d)
    (hF : ∀ i : Fin d, ContDiff ℝ ∞ (fun p : Pos d => F (t, Phase.mk q p) i)) :
    ContDiff ℝ ∞ (fun p : Pos d => momentumDivergence F (t, Phase.mk q p)) := by
  classical
  unfold momentumDivergence
  apply ContDiff.sum
  intro i hi
  have hcomponent := hF i
  have hpartial : ContDiff ℝ ∞ (fun p : Pos d =>
      GKEK.phaseMomentumPartial (fun x => F (t, x) i) i (Phase.mk q p)) := by
    have hcoord : ContDiff ℝ ∞ (fun p : Pos d =>
        (fun x => F (t, x) i) (Phase.mk q p)) := hcomponent
    have hfd : ContDiff ℝ ∞ (fun p : Pos d =>
        fderiv ℝ (fun p' : Pos d => F (t, Phase.mk q p') i) p) := by
      exact hcomponent.fderiv_right (by simp)
    have hderiv : ContDiff ℝ ∞ (fun p : Pos d =>
        fderiv ℝ (fun p' : Pos d => F (t, Phase.mk q p') i) p
          (EuclideanSpace.single i 1)) := hfd.clm_apply contDiff_const
    have heq : (fun p : Pos d =>
        GKEK.phaseMomentumPartial (fun x => F (t,x) i) i (Phase.mk q p)) =
        fun p => fderiv ℝ (fun p' : Pos d => F (t, Phase.mk q p') i) p
          (EuclideanSpace.single i 1) := by
      funext p
      rfl
    rw [heq]
    exact hderiv
  exact hpartial

/-- Phase convolution of the source is smooth on almost every time slice for the mollified equation
through the initial time. -/
theorem lionsMollifiedEquationSourceConvolutionSmoothPart {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hT : 0 < T) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (u : ℝ → Phase d → ℝ)
    (r : ℝ × Phase d → ℝ)
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hr : MemLp r 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ContDiff ℝ ∞ (fun x => spacetimePhaseMollify φ δ r t x) := by
  have hlocal := lionsMollifiedLocallyIntegrableSlices hd U γ ε T hγ hε hT hLip hU0
    hConf u r hgraph hr φ hφ δ
  filter_upwards [hlocal] with t ht
  simpa [spacetimePhaseMollify] using
    lionsMollifiedPhaseMollifyContDiff φ hφ δ (fun x => r (t, x)) ht.2.1

/-- The linear commutator in the mollified equation through the initial time is smooth on almost
every time slice. -/
theorem lionsMollifiedEquationCommutatorSmoothPart {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hT : 0 < T) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (u : ℝ → Phase d → ℝ)
    (r : ℝ × Phase d → ℝ)
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hr : MemLp r 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ContDiff ℝ ∞ (fun x => commutator (Function.uncurry u) .forward γ φ δ t x) := by
  have hlocal := lionsMollifiedLocallyIntegrableSlices hd U γ ε T hγ hε hT hLip hU0
    hConf u r hgraph hr φ hφ δ
  filter_upwards [hlocal] with t ht
  have hsmooth := lionsMollifiedCommutatorContDiffOfLocallyIntegrable γ φ hφ δ (u t) ht.1
  change ContDiff ℝ ∞
    (commutator (fun z : ℝ × Phase d => u t z.2) .forward γ φ δ 0)
  exact hsmooth

/-- The time representative, derivative formula, initial trace, and smoothness clauses established
for the mollified equation through the initial time share one pair of witnesses. -/
theorem lionsMollifiedEquationGoodTimeDataPart {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hT : 0 < T) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (u : ℝ → Phase d → ℝ)
    (r : ℝ × Phase d → ℝ) (f : Phase d → ℝ)
    (hf : MemLp f 2 (GKEK.gibbs U ε))
    (hr : MemLp r 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hweak : GKEK.LionsWeakFormR U γ ε T f r u)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    ∃ uδ Dδ : ℝ × Phase d → ℝ,
      Measurable uδ ∧ Measurable Dδ ∧
      (∀ᵐ z ∂(volume.restrict (Ioo 0 T ×ˢ Set.univ)),
        uδ z = spacetimePhaseMollify φ δ (Function.uncurry u) z.1 z.2) ∧
      (∀ t, ContDiff ℝ ∞ (fun x : Phase d => uδ (t, x))) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        ContDiff ℝ ∞ (fun x : Phase d => Dδ (t, x)) ∧
        ContDiff ℝ ∞ (fun x : Phase d =>
          commutator (Function.uncurry u) .forward γ φ δ t x) ∧
        ∀ x, HasDerivAt (fun s => uδ (s, x)) (Dδ (t, x)) t) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ x,
        Dδ (t, x) =
          ∫ y, u t y * GKEK.phaseLebesgueAdjointFor .forward U γ ε
            (fun y0 => phaseMollifier φ δ (x - y0)) y ∂volume +
            spacetimePhaseMollify φ δ r t x) ∧
      (∀ x, uδ (0, x) = phaseMollify φ δ f x) ∧
      (∀ x, MemLp (fun t => uδ (t, x)) 2 (volume.restrict (Ioo 0 T)) ∧
        MemLp (fun t => Dδ (t, x)) 2 (volume.restrict (Ioo 0 T)) ∧
        IntervalIntegrable (fun t => Dδ (t, x)) volume 0 T ∧
        ContinuousOn (fun t => uδ (t, x)) (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T,
          uδ (t, x) = phaseMollify φ δ f x +
            ∫ s in Icc (0 : ℝ) t, Dδ (s, x) ∂volume) := by
  obtain ⟨uδ, Dδ, huMeas, hDMeas, huAE, huSmooth, hSData, hTrace⟩ :=
    lionsMollifiedTimeRepresentative hd U γ ε T hγ hε hT hLip hU0 hConf
      u r f hf hr hgraph hweak φ hφ δ
  obtain ⟨S, hSsub, hSnull, hDzero, hSrep⟩ := hSData
  have hgraphOriginal := hgraph
  obtain ⟨G, hUmem, hGmem, hGweak⟩ := hgraph
  let R : ℝ := δ.1 + 1
  have hR : 0 < R := by dsimp [R]; linarith [δ.2]
  let K : Set (Phase d) := {0}
  let K₁ : Set (Phase d) := Metric.closedBall 0 R
  have hK : IsCompact K := by simp [K]
  have hK₁ : IsCompact K₁ := isCompact_closedBall 0 R
  have hK₁def : K₁ = {x | ∃ y ∈ K, dist x y ≤ R} := by
    ext x
    simp [K₁, K, Metric.mem_closedBall, dist_zero_right]
  have hδR : δ.1 ≤ R := by dsimp [R]; linarith [δ.2]
  obtain ⟨Ck, hCk, hBounds⟩ :=
    lionsSliceBoundOfRadius hd U γ ε T hγ hε hT hLip hU0 hConf φ hφ δ R K K₁
      hK hK₁ hK₁def hδR
  obtain ⟨Sbound, hSboundNull, hSboundData, hSboundEstimate, hSboundTime⟩ :=
    hBounds (Function.uncurry u) r hUmem hr
  have hDformulaAE : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ x,
      Dδ (t, x) =
        (∫ y, u t y * GKEK.phaseLebesgueAdjointFor .forward U γ ε
          (fun y0 => phaseMollifier φ δ (x - y0)) y ∂volume) +
          spacetimePhaseMollify φ δ r t x := by
    filter_upwards [ae_iff.mpr hSnull] with t ht
    intro x
    simpa using (hSrep t ht x).1
  have hDsmoothAE : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ContDiff ℝ ∞ (fun x : Phase d => Dδ (t, x)) := by
    filter_upwards [ae_iff.mpr hSnull, ae_iff.mpr hSboundNull] with t ht htBound
    have hDcore : ContDiff ℝ ∞ (fun x : Phase d =>
        (∫ y, u t y * GKEK.phaseLebesgueAdjointFor .forward U γ ε
          (fun y0 => phaseMollifier φ δ (x - y0)) y ∂volume) +
          spacetimePhaseMollify φ δ r t x) := by
      simpa [spacetimePhaseMollify] using (hSboundData t htBound).2.1
    have hfun : (fun x : Phase d => Dδ (t, x)) = fun x =>
        (∫ y, u t y * GKEK.phaseLebesgueAdjointFor .forward U γ ε
          (fun y0 => phaseMollifier φ δ (x - y0)) y ∂volume) +
          spacetimePhaseMollify φ δ r t x := by
      funext x
      simpa using (hSrep t ht x).1
    rw [hfun]
    exact hDcore
  have hCommAE := lionsMollifiedEquationCommutatorSmoothPart hd U γ ε T hγ hε
    hT hLip hU0 hConf u r hgraphOriginal hr φ hφ δ
  refine ⟨uδ, Dδ, huMeas, hDMeas, huAE, huSmooth, ?_, hDformulaAE, ?_, hTrace⟩
  · filter_upwards [hDsmoothAE, hCommAE, ae_iff.mpr hSnull] with t htD htComm htS
    refine ⟨htD, htComm, ?_⟩
    intro x
    exact (hSrep t htS x).2.1
  · intro x
    have h0 := (hTrace x).2.2.2.2 0 ⟨le_rfl, hT.le⟩
    simpa using h0

/-- The generator of the common mollified representative is smooth in momentum for each fixed time
and position (the whole-space construction of the kinetic Cauchy problem). -/
theorem lionsMollifiedEquationGeneratorMomentumSmoothPart {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hT : 0 < T) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (u : ℝ → Phase d → ℝ)
    (r : ℝ × Phase d → ℝ) (f : Phase d → ℝ)
    (hf : MemLp f 2 (GKEK.gibbs U ε))
    (hr : MemLp r 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hweak : GKEK.LionsWeakFormR U γ ε T f r u)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    ∃ uδ : ℝ × Phase d → ℝ,
      (∀ t, ContDiff ℝ ∞ (fun x : Phase d => uδ (t, x))) ∧
      ∀ t q, ContDiff ℝ ∞ (fun p : Pos d =>
        GKEK.generator U γ ε uδ (t, Phase.mk q p)) := by
  obtain ⟨uδ, _, _, _, _, huSmooth, _, _⟩ :=
    lionsMollifiedTimeRepresentative hd U γ ε T hγ hε hT hLip hU0 hConf
      u r f hf hr hgraph hweak φ hφ δ
  refine ⟨uδ, huSmooth, ?_⟩
  intro t q
  exact lionsMollifiedGeneratorMomentumContDiff U γ ε uδ t q (huSmooth t)

/-- The derivative, source convolution, and commutator are smooth in momentum on a common
almost-everywhere time set for the mollified equation through the initial time. -/
theorem lionsMollifiedEquationOtherMomentumSmoothPart {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hT : 0 < T) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (u : ℝ → Phase d → ℝ)
    (r : ℝ × Phase d → ℝ) (f : Phase d → ℝ)
    (hf : MemLp f 2 (GKEK.gibbs U ε))
    (hr : MemLp r 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hweak : GKEK.LionsWeakFormR U γ ε T f r u)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    ∃ Dδ : ℝ × Phase d → ℝ,
      ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ q,
        ContDiff ℝ ∞ (fun p : Pos d => Dδ (t, Phase.mk q p)) ∧
        ContDiff ℝ ∞ (fun p : Pos d =>
          spacetimePhaseMollify φ δ r t (Phase.mk q p)) ∧
        ContDiff ℝ ∞ (fun p : Pos d =>
          commutator (Function.uncurry u) .forward γ φ δ t (Phase.mk q p)) := by
  obtain ⟨_uδ, Dδ, _, _, _, _, hGoodTime, _⟩ :=
    lionsMollifiedEquationGoodTimeDataPart hd U γ ε T hγ hε hT hLip hU0 hConf
      u r f hf hr hgraph hweak φ hφ δ
  have hsource := lionsMollifiedEquationSourceConvolutionSmoothPart hd U γ ε T hγ hε
    hT hLip hU0 hConf u r hgraph hr φ hφ δ
  refine ⟨Dδ, ?_⟩
  filter_upwards [hGoodTime, hsource] with t hGood hSource
  intro q
  exact ⟨lionsMollifiedMomentumSliceContDiff (fun x => Dδ (t, x)) hGood.1 q,
    lionsMollifiedMomentumSliceContDiff
      (fun x => spacetimePhaseMollify φ δ r t x) hSource q,
    lionsMollifiedMomentumSliceContDiff
      (fun x => commutator (Function.uncurry u) .forward γ φ δ t x) hGood.2.1 q⟩

/-- Each force correction component and its momentum divergence are smooth in momentum on almost
every time slice for the mollified equation through the initial time. -/
theorem lionsMollifiedEquationForceMomentumSmoothPart {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hT : 0 < T) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (u : ℝ → Phase d → ℝ)
    (r : ℝ × Phase d → ℝ)
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hr : MemLp r 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      (∀ q i, ContDiff ℝ ∞ (fun p : Pos d =>
        forceCommutator U φ δ (Function.uncurry u) t (Phase.mk q p) i)) ∧
      ∀ q, ContDiff ℝ ∞ (fun p : Pos d =>
        momentumDivergence (fun z => forceCommutator U φ δ
          (Function.uncurry u) z.1 z.2) (t, Phase.mk q p)) := by
  have hlocal := lionsMollifiedLocallyIntegrableSlices hd U γ ε T hγ hε hT hLip hU0
    hConf u r hgraph hr φ hφ δ
  filter_upwards [hlocal] with t ht
  have hforceLoc := lionsMollifiedForceDensityLocallyIntegrable U hLip (u t) ht.2.2.1
  have hcomponents : ∀ q i, ContDiff ℝ ∞ (fun p : Pos d =>
      forceCommutator U φ δ (Function.uncurry u) t (Phase.mk q p) i) := by
    intro q i
    exact (lionsMollifiedForceComponentMomentumContDiff U φ hφ δ u t q i
      ht.1 hforceLoc).1
  refine ⟨hcomponents, ?_⟩
  intro q
  apply lionsMollifiedMomentumDivergenceSliceContDiff
  intro i
  exact hcomponents q i

private theorem lionsMollifiedGeneratorSlice {d : ℕ} (U : Pos d → ℝ)
    (γ ε : ℝ) (v : ℝ × Phase d → ℝ) (t : ℝ) (x : Phase d) :
    GKEK.generator U γ ε v (t, x) =
      GKEK.generator U γ ε (fun z => v (t, z.2)) (0, x) := by
  simp [GKEK.generator, GKEK.gradQ, GKEK.gradP, GKEK.lapP]

/-- The mollified equation through the initial time; the one common mollified representative
satisfies the pointwise equation, the compact local bounds, and the compact-test identity through
the initial trace. -/
theorem lionsMollifiedEquation {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (u : ℝ → Phase d → ℝ)
    (r : ℝ × Phase d → ℝ) (f : Phase d → ℝ)
    (hf : MemLp f 2 (GKEK.gibbs U ε))
    (hr : MemLp r 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hweak : GKEK.LionsWeakFormR U γ ε T f r u)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    ∃ uδ Dδ : ℝ × Phase d → ℝ,
      (∀ᵐ z ∂(volume.restrict (Ioo 0 T ×ˢ Set.univ)),
        uδ z = spacetimePhaseMollify φ δ (Function.uncurry u) z.1 z.2) ∧
      (∀ t, ContDiff ℝ ∞ (fun x : Phase d => uδ (t,x))) ∧
      Measurable Dδ ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        ContDiff ℝ ∞ (fun x : Phase d => Dδ (t,x)) ∧
        ContDiff ℝ ∞ (fun x : Phase d =>
          commutator (Function.uncurry u) .forward γ φ δ t x) ∧
        ∀ x, HasDerivAt (fun s => uδ (s,x)) (Dδ (t,x)) t) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ x,
        Dδ (t,x) =
          ∫ y, u t y * GKEK.phaseLebesgueAdjointFor .forward U γ ε
            (fun y0 => phaseMollifier φ δ (x-y0)) y ∂volume +
          spacetimePhaseMollify φ δ r t x) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ x,
        Dδ (t,x) = GKEK.generator U γ ε uδ (t,x) +
          spacetimePhaseMollify φ δ r t x -
          commutator (Function.uncurry u) .forward γ φ δ t x +
          momentumDivergence (fun y => forceCommutator U φ δ
            (Function.uncurry u) y.1 y.2) (t,x)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ q,
        ContDiff ℝ ∞ (fun p : Pos d => Dδ (t,Phase.mk q p))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ q,
        ContDiff ℝ ∞ (fun p : Pos d =>
          GKEK.generator U γ ε uδ (t,Phase.mk q p))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ q,
        ContDiff ℝ ∞ (fun p : Pos d =>
          spacetimePhaseMollify φ δ r t (Phase.mk q p))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ q,
        ContDiff ℝ ∞ (fun p : Pos d =>
          commutator (Function.uncurry u) .forward γ φ δ t (Phase.mk q p))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ q i,
        ContDiff ℝ ∞ (fun p : Pos d =>
          forceCommutator U φ δ (Function.uncurry u) t (Phase.mk q p) i)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ q,
        ContDiff ℝ ∞ (fun p : Pos d => momentumDivergence
          (fun y => forceCommutator U φ δ (Function.uncurry u) y.1 y.2)
          (t,Phase.mk q p))) ∧
      (∀ K : Set (Phase d), IsCompact K →
        MemLp uδ 2 (volume.restrict (Ioo 0 T ×ˢ K)) ∧
        MemLp Dδ 2 (volume.restrict (Ioo 0 T ×ˢ K)) ∧
        MemLp (fun z => GKEK.generator U γ ε uδ z) 2
          (volume.restrict (Ioo 0 T ×ˢ K)) ∧
        MemLp (fun z => phaseMollify φ δ (fun y : Phase d => r (z.1,y)) z.2) 2
          (volume.restrict (Ioo 0 T ×ˢ K)) ∧
        MemLp (fun z => commutator (Function.uncurry u) .forward γ φ δ z.1 z.2) 2
          (volume.restrict (Ioo 0 T ×ˢ K)) ∧
        MemLp (fun z => momentumDivergence (fun y => forceCommutator U φ δ
          (Function.uncurry u) y.1 y.2) z) 2 (volume.restrict (Ioo 0 T ×ˢ K)) ∧
        (∃ M_K : ℝ → ℝ,
          MemLp M_K 2 (volume.restrict (Ioo 0 T)) ∧
          ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ x ∈ K,
            0 ≤ M_K t ∧ |uδ (t,x)| ≤ M_K t ∧ |Dδ (t,x)| ≤ M_K t ∧
            |GKEK.generator U γ ε uδ (t,x)| ≤ M_K t ∧
            |spacetimePhaseMollify φ δ r t x| ≤ M_K t ∧
            |commutator (Function.uncurry u) .forward γ φ δ t x| ≤ M_K t ∧
            |momentumDivergence (fun y => forceCommutator U φ δ
              (Function.uncurry u) y.1 y.2) (t,x)| ≤ M_K t)) ∧
      (∀ ψ : ℝ × Phase d → ℝ, GKEK.IsSmoothCompactTimePhaseTest ψ →
        tsupport ψ ⊆ Ioo 0 T ×ˢ Set.univ →
        ∫ z in Ioo 0 T ×ˢ Set.univ, Dδ z * ψ z ∂(volume.prod volume) =
          ∫ z in Ioo 0 T ×ˢ Set.univ,
            (GKEK.generator U γ ε uδ z + spacetimePhaseMollify φ δ r z.1 z.2 -
              commutator (Function.uncurry u) .forward γ φ δ z.1 z.2) * ψ z
            ∂(volume.prod volume) -
          ∫ z in Ioo 0 T ×ˢ Set.univ,
            inner ℝ (forceCommutator U φ δ (Function.uncurry u) z.1 z.2)
              (gradP ψ z) ∂(volume.prod volume)) ∧
      (∀ x, uδ (0,x) = phaseMollify φ δ f x) ∧
      (∀ x, ContinuousOn (fun t => uδ (t,x)) (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T,
          uδ (t,x) = phaseMollify φ δ f x +
            ∫ s in Icc 0 t, Dδ (s,x) ∂volume) := by
  have hGraphKeep := hgraph
  obtain ⟨G, huMem, hGM, hGweak⟩ := hgraph
  obtain ⟨uδ,Dδ,huMeas,hDMeas,huAE,huSmooth,hGood,hFormula,hInitial,hTime⟩ :=
    lionsMollifiedEquationGoodTimeDataPart hd U γ ε T hγ hε hT hLip hU0 hConf
      u r f hf hr hGraphKeep hweak φ hφ δ
  have hwLocal := lionsLocallyIntegrableOn_of_gibbsMemLp U ε T hε hLip
    (Function.uncurry u) huMem
  have hrLocal := lionsLocallyIntegrableOn_of_gibbsMemLp U ε T hε hLip r hr
  have hRawSlices := lionsAe_eq_phaseMollify_slices (Ioo 0 T) isOpen_Ioo φ hφ δ
    (Function.uncurry u) uδ hwLocal (fun t => (huSmooth t).continuous) huAE
  have hSpatial := lionsAe_phaseMollify_spatialEquation U γ ε hγ hε hLip φ hφ δ
    (Ioo 0 T) isOpen_Ioo (Function.uncurry u) hwLocal
  have hEquation : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ x,
      Dδ (t,x) = GKEK.generator U γ ε uδ (t,x) +
        spacetimePhaseMollify φ δ r t x -
        commutator (Function.uncurry u) .forward γ φ δ t x +
        momentumDivergence (fun y => forceCommutator U φ δ
          (Function.uncurry u) y.1 y.2) (t,x) := by
    filter_upwards [hFormula, hSpatial, hRawSlices] with t hD hS hRaw
    intro x
    have hGen : GKEK.generator U γ ε
        (fun z => phaseMollify φ δ (fun y => u t y) z.2) (0,x) =
        GKEK.generator U γ ε uδ (t,x) := by
      calc
        _ = GKEK.generator U γ ε (fun z => uδ (t,z.2)) (0,x) := by
          congr 1
          funext z
          exact (hRaw z.2).symm
        _ = _ := (lionsMollifiedGeneratorSlice U γ ε uδ t x).symm
    calc
      Dδ (t,x) =
          (∫ y, u t y * GKEK.phaseLebesgueAdjointFor .forward U γ ε
            (fun y0 => phaseMollifier φ δ (x-y0)) y ∂volume) +
            spacetimePhaseMollify φ δ r t x := hD x
      _ = (GKEK.generator U γ ε uδ (t,x) -
          commutator (Function.uncurry u) .forward γ φ δ t x +
          momentumDivergence (fun y => forceCommutator U φ δ
            (Function.uncurry u) y.1 y.2) (t,x)) +
            spacetimePhaseMollify φ δ r t x := by
        have hS' : (∫ y, u t y * GKEK.phaseLebesgueAdjointFor .forward U γ ε
            (fun y0 => phaseMollifier φ δ (x-y0)) y ∂volume) =
            GKEK.generator U γ ε
                (fun z => phaseMollify φ δ (fun y => u t y) z.2) (0,x) -
              commutator (Function.uncurry u) .forward γ φ δ t x +
              momentumDivergence (fun y => forceCommutator U φ δ
                (Function.uncurry u) y.1 y.2) (t,x) := by
          simpa only [Function.uncurry_apply_pair] using hS x
        rw [hS', hGen]
      _ = _ := by ring
  have hSourceSmooth := lionsMollifiedEquationSourceConvolutionSmoothPart hd U γ ε T
    hγ hε hT hLip hU0 hConf u r hGraphKeep hr φ hφ δ
  have hForceSmooth := lionsMollifiedEquationForceMomentumSmoothPart hd U γ ε T
    hγ hε hT hLip hU0 hConf u r hGraphKeep hr φ hφ δ
  have hLower := lionsMollifiedLowerOrder_aestronglyMeasurable U γ hγ hLip
    (Ioo 0 T) φ hφ δ (Function.uncurry u) r hwLocal hrLocal
  have hGeneratorMeas := lionsGenerator_measurable_of_phaseSliceContDiff
    U γ ε hγ hε hLip uδ huMeas
    (fun t => (huSmooth t).of_le (by norm_num))
  have hDivEq :
      (fun z => momentumDivergence (fun y => forceCommutator U φ δ
        (Function.uncurry u) y.1 y.2) z) =ᵐ[
          (volume.restrict (Ioo 0 T)).prod volume]
        fun z => Dδ z - GKEK.generator U γ ε uδ z -
          spacetimePhaseMollify φ δ r z.1 z.2 +
          commutator (Function.uncurry u) .forward γ φ δ z.1 z.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hEquation] with z hz
    rcases z with ⟨t,x⟩
    have h : Dδ (t,x) = GKEK.generator U γ ε uδ (t,x) +
        spacetimePhaseMollify φ δ r t x -
          commutator (Function.uncurry u) .forward γ φ δ t x +
          momentumDivergence (fun y => forceCommutator U φ δ
            (Function.uncurry u) y.1 y.2) (t,x) := by
      simpa only [Prod.fst, Prod.snd] using hz x
    linear_combination -h
  have hDivAEStrongly : AEStronglyMeasurable
      (fun z => momentumDivergence (fun y => forceCommutator U φ δ
        (Function.uncurry u) y.1 y.2) z)
      ((volume.restrict (Ioo 0 T)).prod volume) := by
    let μ : Measure (ℝ × Phase d) := (volume.restrict (Ioo 0 T)).prod volume
    have hRhs : AEStronglyMeasurable
        (fun z => Dδ z - GKEK.generator U γ ε uδ z -
          spacetimePhaseMollify φ δ r z.1 z.2 +
          commutator (Function.uncurry u) .forward γ φ δ z.1 z.2) μ := by
      exact (hDMeas.aestronglyMeasurable.sub
        hGeneratorMeas.aestronglyMeasurable).sub hLower.1 |>.add hLower.2.1
    exact hRhs.congr hDivEq.symm
  have hGeneratorMomentum : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ q,
      ContDiff ℝ ∞ (fun p : Pos d =>
        GKEK.generator U γ ε uδ (t,Phase.mk q p)) := by
    filter_upwards with t
    intro q
    exact lionsMollifiedGeneratorMomentumContDiff U γ ε uδ t q (huSmooth t)
  have hDerivativeMomentum : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ q,
      ContDiff ℝ ∞ (fun p : Pos d => Dδ (t,Phase.mk q p)) := by
    filter_upwards [hGood] with t ht
    intro q
    exact lionsMollifiedMomentumSliceContDiff (fun x => Dδ (t,x)) ht.1 q
  have hSourceMomentum : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ q,
      ContDiff ℝ ∞ (fun p : Pos d =>
        spacetimePhaseMollify φ δ r t (Phase.mk q p)) := by
    filter_upwards [hSourceSmooth] with t ht
    intro q
    exact lionsMollifiedMomentumSliceContDiff
      (fun x => spacetimePhaseMollify φ δ r t x) ht q
  have hCommMomentum : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ q,
      ContDiff ℝ ∞ (fun p : Pos d =>
        commutator (Function.uncurry u) .forward γ φ δ t (Phase.mk q p)) := by
    filter_upwards [hGood] with t ht
    intro q
    exact lionsMollifiedMomentumSliceContDiff
      (fun x => commutator (Function.uncurry u) .forward γ φ δ t x) ht.2.1 q
  have hGeneratorSlice2 : ∀ t, ContDiff ℝ 2
      (fun x : Phase d => uδ (t,x)) := fun t =>
        (huSmooth t).of_le (by norm_num)
  have hGeneratorAEStrongly : AEStronglyMeasurable
      (fun z => GKEK.generator U γ ε uδ z)
      ((volume.restrict (Ioo 0 T)).prod volume) :=
    hGeneratorMeas.aestronglyMeasurable
  have hSourceAEStrongly : AEStronglyMeasurable
      (fun z => spacetimePhaseMollify φ δ r z.1 z.2)
      ((volume.restrict (Ioo 0 T)).prod volume) := hLower.1
  have hCommAEStrongly : AEStronglyMeasurable
      (fun z => commutator (Function.uncurry u) .forward γ φ δ z.1 z.2)
      ((volume.restrict (Ioo 0 T)).prod volume) := hLower.2.1
  have hForceAEStrongly : AEStronglyMeasurable
      (fun z => forceCommutator U φ δ (Function.uncurry u) z.1 z.2)
      ((volume.restrict (Ioo 0 T)).prod volume) := hLower.2.2
  have hBounds (K : Set (Phase d)) (hK : IsCompact K) :=
    lionsMollifiedEquation_compactMajorant hd U γ ε T hγ hε hT hLip hU0 hConf
      φ hφ δ (Function.uncurry u) r uδ Dδ huMem hr hRawSlices hFormula hEquation K hK
  have hCompactData : ∀ K : Set (Phase d), IsCompact K →
      MemLp uδ 2 (volume.restrict (Ioo 0 T ×ˢ K)) ∧
      MemLp Dδ 2 (volume.restrict (Ioo 0 T ×ˢ K)) ∧
      MemLp (fun z => GKEK.generator U γ ε uδ z) 2
        (volume.restrict (Ioo 0 T ×ˢ K)) ∧
      MemLp (fun z => phaseMollify φ δ (fun y : Phase d => r (z.1,y)) z.2) 2
        (volume.restrict (Ioo 0 T ×ˢ K)) ∧
      MemLp (fun z => commutator (Function.uncurry u) .forward γ φ δ z.1 z.2) 2
        (volume.restrict (Ioo 0 T ×ˢ K)) ∧
      MemLp (fun z => momentumDivergence (fun y => forceCommutator U φ δ
        (Function.uncurry u) y.1 y.2) z) 2 (volume.restrict (Ioo 0 T ×ˢ K)) ∧
      (∃ M : ℝ → ℝ, MemLp M 2 (volume.restrict (Ioo 0 T)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ x ∈ K,
          0 ≤ M t ∧ |uδ (t,x)| ≤ M t ∧ |Dδ (t,x)| ≤ M t ∧
          |GKEK.generator U γ ε uδ (t,x)| ≤ M t ∧
          |spacetimePhaseMollify φ δ r t x| ≤ M t ∧
          |commutator (Function.uncurry u) .forward γ φ δ t x| ≤ M t ∧
          |momentumDivergence (fun y => forceCommutator U φ δ
            (Function.uncurry u) y.1 y.2) (t,x)| ≤ M t) := by
    intro K hK
    obtain ⟨M,hM,hDom⟩ := hBounds K hK
    have hUbound : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ x ∈ K,
        ‖uδ (t,x)‖ ≤ M t := by
      filter_upwards [hDom] with t ht
      intro x hx
      simpa [Real.norm_eq_abs] using (ht x hx).2.1
    have hDbound : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ x ∈ K,
        ‖Dδ (t,x)‖ ≤ M t := by
      filter_upwards [hDom] with t ht
      intro x hx
      simpa [Real.norm_eq_abs] using (ht x hx).2.2.1
    have hGenBound : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ x ∈ K,
        ‖GKEK.generator U γ ε uδ (t,x)‖ ≤ M t := by
      filter_upwards [hDom] with t ht
      intro x hx
      simpa [Real.norm_eq_abs] using (ht x hx).2.2.2.1
    have hSourceBound : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ x ∈ K,
        ‖spacetimePhaseMollify φ δ r t x‖ ≤ M t := by
      filter_upwards [hDom] with t ht
      intro x hx
      simpa [Real.norm_eq_abs] using (ht x hx).2.2.2.2.1
    have hCommBound : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ x ∈ K,
        ‖commutator (Function.uncurry u) .forward γ φ δ t x‖ ≤ M t := by
      filter_upwards [hDom] with t ht
      intro x hx
      simpa [Real.norm_eq_abs] using (ht x hx).2.2.2.2.2.1
    have hDivBound : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ x ∈ K,
        ‖momentumDivergence (fun y => forceCommutator U φ δ
          (Function.uncurry u) y.1 y.2) (t,x)‖ ≤ M t := by
      filter_upwards [hDom] with t ht
      intro x hx
      simpa [Real.norm_eq_abs] using (ht x hx).2.2.2.2.2.2.1
    refine ⟨
      lionsMemLp_of_compact_timeMajorant (Ioo 0 T) K hK M hM uδ
        huMeas.aestronglyMeasurable hUbound,
      lionsMemLp_of_compact_timeMajorant (Ioo 0 T) K hK M hM Dδ
        hDMeas.aestronglyMeasurable hDbound,
      lionsMemLp_of_compact_timeMajorant (Ioo 0 T) K hK M hM
        (fun z => GKEK.generator U γ ε uδ z) hGeneratorAEStrongly hGenBound,
      lionsMemLp_of_compact_timeMajorant (Ioo 0 T) K hK M hM
        (fun z => phaseMollify φ δ (fun y : Phase d => r (z.1,y)) z.2)
        hSourceAEStrongly hSourceBound,
      lionsMemLp_of_compact_timeMajorant (Ioo 0 T) K hK M hM
        (fun z => commutator (Function.uncurry u) .forward γ φ δ z.1 z.2)
        hCommAEStrongly hCommBound,
      lionsMemLp_of_compact_timeMajorant (Ioo 0 T) K hK M hM
        (fun z => momentumDivergence (fun y => forceCommutator U φ δ
          (Function.uncurry u) y.1 y.2) z) hDivAEStrongly hDivBound,
      ⟨M, hM, ?_⟩⟩
    filter_upwards [hDom] with t ht
    intro x hx
    exact ⟨(ht x hx).1, (ht x hx).2.1, (ht x hx).2.2.1,
      (ht x hx).2.2.2.1, (ht x hx).2.2.2.2.1,
      (ht x hx).2.2.2.2.2.1, (ht x hx).2.2.2.2.2.2.1⟩
  have hForceMemLp : ∀ K : Set (Phase d), IsCompact K →
      MemLp (fun z => forceCommutator U φ δ (Function.uncurry u) z.1 z.2) 2
        (volume.restrict (Ioo 0 T ×ˢ K)) := by
    intro K hK
    obtain ⟨M,hM,hDom⟩ := hBounds K hK
    have hForceBound : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ x ∈ K,
        ‖forceCommutator U φ δ (Function.uncurry u) t x‖ ≤ M t := by
      filter_upwards [hDom] with t ht
      intro x hx
      exact (ht x hx).2.2.2.2.2.2.2
    exact lionsMemLp_of_compact_timeMajorant (Ioo 0 T) K hK M hM
      (fun z => forceCommutator U φ δ (Function.uncurry u) z.1 z.2)
      hForceAEStrongly hForceBound
  let A : ℝ × Phase d → ℝ := fun z =>
    GKEK.generator U γ ε uδ z + spacetimePhaseMollify φ δ r z.1 z.2 -
      commutator (Function.uncurry u) .forward γ φ δ z.1 z.2
  have hAMemLp (K : Set (Phase d)) (hK : IsCompact K) :
      MemLp A 2 (volume.restrict (Ioo 0 T ×ˢ K)) := by
    have hKData := hCompactData K hK
    change MemLp A 2 (volume.restrict (Ioo 0 T ×ˢ K))
    exact (hKData.2.2.1.add hKData.2.2.2.1).sub hKData.2.2.2.2.1
  have hLocal : ∀ K : Set (Phase d), IsCompact K →
      MemLp Dδ 2 (volume.restrict (Ioo 0 T ×ˢ K)) ∧
      MemLp A 2 (volume.restrict (Ioo 0 T ×ˢ K)) ∧
      MemLp (fun z => forceCommutator U φ δ (Function.uncurry u) z.1 z.2) 2
        (volume.restrict (Ioo 0 T ×ˢ K)) := by
    intro K hK
    exact ⟨(hCompactData K hK).2.1,
      hAMemLp K hK, hForceMemLp K hK⟩
  refine ⟨uδ, Dδ, huAE, huSmooth, hDMeas, hGood, hFormula, hEquation,
    hDerivativeMomentum, hGeneratorMomentum, hSourceMomentum, hCommMomentum,
    ?_, ?_, ?_, ?_, hInitial, fun x => (hTime x).2.2.2⟩
  · filter_upwards [hForceSmooth] with t ht
    intro q i
    exact ht.1 q i
  · filter_upwards [hForceSmooth] with t ht
    intro q
    exact ht.2 q
  · exact hCompactData
  · exact fun ψ hψ hψI => by
      simpa [A] using lionsMollifiedEquation_testIdentity U hLip φ hφ δ
        (Ioo 0 T) isOpen_Ioo (Function.uncurry u) hwLocal Dδ A hEquation hLocal
        ψ hψ hψI

end GKEK.Internal.Cauchy

end
