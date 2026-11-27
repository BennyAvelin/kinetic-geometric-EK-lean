/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyStationaryPairing
public import GeometricKineticEK.Helper.Cauchy.CaEqLocalPairing.WeakMomentumOfSmoothSlices
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.PhaseDensity

/-!
# Force pairing on a smooth weighted phase slice
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace GKEK.Internal.Cauchy

set_option linter.style.haveILetI false in
private theorem dualityCutoffForceLocallyMemLp {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (f : Phase d → E) (hf : Continuous f) :
    LocallyMemLpOn volume Set.univ f := by
  intro K hK _
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  letI instCauchyDualityForceSliceFiniteRestrict : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  have hbound : ∀ᵐ x ∂(volume.restrict K), ‖f x‖ ≤ C := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact hC x hx
  have htop : MemLp f (⊤ : ℝ≥0∞) (volume.restrict K) :=
    memLp_top_of_bound (hf.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
      C hbound
  exact htop.mono_exponent (by norm_num)

private theorem dualityCutoffForceFDerivMomentumSlice {d : ℕ}
    (a : Phase d → ℝ) (ha : ContDiff ℝ 1 a) (x : Phase d) (p : Pos d) :
    fderiv ℝ a x (Phase.mk 0 p) =
      fderiv ℝ (fun y => a (Phase.mk x.q y)) x.p p := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
  let iP : Pos d →L[ℝ] Phase d :=
    e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))
  have hiP (y : Pos d) : iP y = Phase.mk 0 y := by
    simp [iP, e, Phase.mk]
  let P : Pos d → Phase d := fun y => Phase.mk x.q y
  have hPeq : P = fun y => iP y + Phase.mk x.q 0 := by
    funext y
    rw [hiP]
    apply WithLp.ofLp_injective
    change (x.q, y) = (0, y) + (x.q, 0)
    simp
  have hP : HasFDerivAt P iP x.p := by
    rw [hPeq]
    exact iP.hasFDerivAt.add_const (Phase.mk x.q 0)
  have hx : Phase.mk x.q x.p = x := by
    apply WithLp.ofLp_injective
    rfl
  have hcomp := (ha.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp x.p hP
  have hderiv : (fderiv ℝ (a ∘ P) x.p) p =
      fderiv ℝ a (P x.p) (iP p) := by
    have h := congrArg (fun L : Pos d →L[ℝ] ℝ => L p) hcomp.fderiv
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply] using h
  calc
    fderiv ℝ a x (Phase.mk 0 p) = fderiv ℝ a (P x.p) (iP p) := by
      rw [← hx, ← hiP]
      rfl
    _ = fderiv ℝ (fun y => a (Phase.mk x.q y)) x.p p := by
      simpa only [P, Function.comp_def] using hderiv.symm

private theorem dualityCutoffForceGradPComponent {d : ℕ}
    (a : Phase d → ℝ) (ha : ContDiff ℝ 1 a) (x : Phase d) (i : Fin d) :
    (GKEK.gradP (fun z => a z.2) (0, x)) i =
      fderiv ℝ a x (Phase.mk 0 (EuclideanSpace.single i 1)) := by
  let e : Pos d := EuclideanSpace.single i 1
  have hgradSlice :
      inner ℝ e (gradient (fun p => a (Phase.mk x.q p)) x.p) =
        fderiv ℝ (fun p => a (Phase.mk x.q p)) x.p e := by
    rw [real_inner_comm]
    exact inner_gradient_left
  calc
    (GKEK.gradP (fun z => a z.2) (0, x)) i =
        inner ℝ e (GKEK.gradP (fun z => a z.2) (0, x)) := by
          rw [EuclideanSpace.inner_single_left]
          simp
    _ = fderiv ℝ (fun p => a (Phase.mk x.q p)) x.p e := by
          change inner ℝ e (gradient (fun p => a (Phase.mk x.q p)) x.p) = _
          exact hgradSlice
    _ = fderiv ℝ a x (Phase.mk 0 e) :=
          (dualityCutoffForceFDerivMomentumSlice a ha x e).symm

private theorem dualityCutoffForceGradPContinuous {d : ℕ}
    (a : Phase d → ℝ) (ha : ContDiff ℝ ∞ a) :
    Continuous (fun x => GKEK.gradP (fun z => a z.2) (0, x)) := by
  change Continuous (fun x : Phase d =>
    WithLp.toLp 2 (fun i : Fin d => (GKEK.gradP (fun z => a z.2) (0, x)) i))
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
    (continuous_pi fun i => by
      have hcoord : (fun x : Phase d => (GKEK.gradP (fun z => a z.2) (0, x)) i) =
          fun x => fderiv ℝ a x (Phase.mk 0 (EuclideanSpace.single i 1)) := by
        funext x
        exact dualityCutoffForceGradPComponent a (ha.of_le (by norm_num)) x i
      rw [hcoord]
      exact (ha.continuous_fderiv (by norm_num)).clm_apply continuous_const)

private theorem dualityCutoffForceGibbsDensityContinuous {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U) :
    Continuous (GKEK.gibbsDensity U ε) := by
  have hU : Continuous U := hLip.continuous
  have hUq : Continuous (fun x : Phase d => U x.q) :=
    hU.comp (WithLp.continuous_fst 2 (Pos d) (Pos d))
  have hp : Continuous (fun x : Phase d => ‖x.p‖) :=
    continuous_norm.comp (WithLp.continuous_snd 2 (Pos d) (Pos d))
  have hkin : Continuous (fun x : Phase d => ‖x.p‖ ^ 2 / 2) :=
    ((continuous_pow 2).comp hp).div_const 2
  have hham : Continuous (fun x : Phase d => U x.q + ‖x.p‖ ^ 2 / 2) := hUq.add hkin
  change Continuous (fun x : Phase d => Real.exp (-(U x.q + ‖x.p‖ ^ 2 / 2) / ε))
  exact Real.continuous_exp.comp ((continuous_neg.div_const ε).comp hham)

set_option linter.style.haveILetI false in
private theorem dualityCutoffForceIntegrableOn {d : ℕ}
    {K : Set (Phase d)} (hK : IsCompact K) {f g : Phase d → ℝ}
    (hf : MemLp f 2 (volume.restrict K)) (hg : Continuous g) :
    Integrable (fun x => f x * g x) (volume.restrict K) := by
  letI instCauchyDualityForceSliceFiniteRestrict : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  have hbound : ∀ᵐ x ∂(volume.restrict K), ‖g x‖ ≤ C := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact hC x hx
  have hg2 : MemLp g 2 (volume.restrict K) :=
    (memLp_top_of_bound (hg.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
      C hbound).mono_exponent (by norm_num)
  have hfg : Integrable (fun x => f x * g x) (volume.restrict K) := hf.integrable_mul hg2
  exact hfg

/-- The reversed time cutoff step in the proof of Lemma (ca:lem:duality); the smooth weighted
force-divergence pairing on a compact cutoff support is the negative Lebesgue force flux. -/
theorem dualityCutoffForceSlicePairing {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {a : ℝ // 0 < a})
    (χ a w : Phase d → ℝ) (hχ : IsPhaseTest χ) (ha : ContDiff ℝ ∞ a)
    (hw : LocallyMemLpOn volume univ w) :
    let K := tsupport χ
    let F := fun x => forceCommutator U φ δ (fun z => w z.2) 0 x
    let ρ := gibbsDensity U ε
    let Q := fun x => (χ x * ρ x) • gradP (fun z => a z.2) (0,x) +
      a x • (ρ x • gradP (fun z => χ z.2) (0,x) -
        (ε⁻¹ * χ x * ρ x) • x.p)
    Integrable (fun x => χ x * a x * momentumDivergence
      (fun z => F z.2) (0,x)) (gibbs U ε) ∧
      (∫ x, χ x * a x * momentumDivergence (fun z => F z.2) (0,x) ∂gibbs U ε) =
        -(∫ x in K, inner ℝ (F x) (Q x) ∂volume) := by
  classical
  let K : Set (Phase d) := tsupport χ
  let μK : Measure (Phase d) := volume.restrict K
  let A : Phase d → Pos d := fun x => GKEK.gradP (fun z => a z.2) (0, x)
  let ρ : Phase d → ℝ := GKEK.gibbsDensity U ε
  let F : Phase d → Pos d := fun x =>
    forceCommutator U φ δ (fun z => w z.2) 0 x
  let D : Phase d → ℝ := fun x =>
    momentumDivergence (fun z : ℝ × Phase d => F z.2) (0, x)
  let q : Phase d → ℝ := fun x => χ x * a x * D x
  let Q : Phase d → Pos d := fun x =>
    (χ x * ρ x) • A x + a x • (ρ x • GKEK.gradP (fun z => χ z.2) (0, x) -
      (ε⁻¹ * χ x * ρ x) • x.p)
  let Q₀ : Phase d → Pos d := fun x =>
    (χ x * ρ x) • A x + (a x * ρ x) • GKEK.gradP (fun z => χ z.2) (0, x) -
      (ε⁻¹ * χ x * a x * ρ x) • x.p
  have hK : IsCompact K := by
    simpa [K] using hχ.2.isCompact
  have hχzero (x : Phase d) (hx : x ∉ K) : χ x = 0 := by
    exact image_eq_zero_of_notMem_tsupport (by simpa [K] using hx)
  have hqzero (x : Phase d) (hx : x ∉ K) : q x = 0 := by
    simp [q, hχzero x hx]
  have hUproj : GKEK.projQ (Set.univ : Set (Phase d)) = Set.univ := by
    ext q
    simp only [GKEK.projQ, Set.mem_image, Set.mem_univ, true_and]
    constructor
    · intro _
      trivial
    · intro _
      exact ⟨Phase.mk q 0, rfl⟩
  have hU : LocallyLipschitzOn (GKEK.projQ (Set.univ : Set (Phase d))) U := by
    rw [hUproj]
    exact locallyLipschitzOn_univ.mpr hLip
  have haLoc : LocallyMemLpOn volume Set.univ a :=
    dualityCutoffForceLocallyMemLp a ha.continuous
  have hAcont : Continuous A := by
    exact dualityCutoffForceGradPContinuous a ha
  have hALoc : LocallyMemLpOn volume Set.univ A :=
    dualityCutoffForceLocallyMemLp A hAcont
  have hAsmooth : ∀ x : Phase d,
      DifferentiableAt ℝ (fun p : Pos d => a (Phase.mk x.q p)) x.p := by
    intro x
    have hmap : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk x.q p) := by
      change ContDiff ℝ ∞ (fun p : Pos d => WithLp.toLp 2 (x.q, p))
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
    have hmapAt : DifferentiableAt ℝ (fun p : Pos d => Phase.mk x.q p) x.p :=
      (hmap.differentiable (by norm_num)).differentiableAt
    exact (ha.differentiable (by norm_num)).differentiableAt.comp x.p hmapAt
  have hphaseWeak := localPairing_weakMomentum_of_smoothSlices a haLoc hALoc hAsmooth
  have hAweak : HasWeakMomentumGradientOn Set.univ a A := by
    refine ⟨isOpen_univ, hAcont.measurable.aestronglyMeasurable.mono_measure
      Measure.restrict_le_self, haLoc, hALoc, ?_⟩
    intro ψ hψ _ i
    simpa only [Measure.restrict_univ] using hphaseWeak ψ hψ i
  have hguard : ∀ x ∈ K, Metric.closedBall x δ.1 ⊆ (Set.univ : Set (Phase d)) := by
    intro x hx y hy
    exact Set.mem_univ y
  have hstat := forceEnergyStationaryPairing U ε hε Set.univ isOpen_univ hU
    χ hχ.1 K hK (by intro x hx; exact hx) φ hφ δ hguard a A w hAweak hw
  have hdiv : MemLp D 2 μK := by
    simpa [D, F, μK] using hstat.2.2.1
  have hcoefCont : Continuous (fun x : Phase d => χ x * a x) :=
    hχ.1.continuous.mul ha.continuous
  have hqK : Integrable q μK := by
    have hprod := dualityCutoffForceIntegrableOn hK hdiv hcoefCont
    exact hprod.congr (ae_of_all _ (by intro x; simp [q, D, mul_assoc, mul_comm]))
  have hρcont : Continuous ρ := dualityCutoffForceGibbsDensityContinuous U ε hLip
  obtain ⟨Cρ₀, hCρ₀⟩ := hK.exists_bound_of_continuousOn hρcont.continuousOn
  let Cρ : ℝ := max Cρ₀ 0
  have hρbound : ∀ᵐ x ∂μK, ‖ρ x‖ ≤ Cρ := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact (hCρ₀ x hx).trans (le_max_left _ _)
  have hρqK : Integrable (fun x => ρ x * q x) μK := by
    exact hqK.bdd_mul (c := Cρ) (hρcont.measurable.aestronglyMeasurable.restrict) hρbound
  let ρₑ : Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)
  have hqDensity := weightedTestsEquivalencePhaseDensityOnCompact U ε hε Set.univ
    (by simpa [hUproj] using hLip.continuous.continuousOn) K hK
    (by intro x hx; exact Set.mem_univ x)
  have hρtop : ∀ᵐ x ∂μK, ρₑ x < (⊤ : ℝ≥0∞) := by
    filter_upwards with x
    exact ENNReal.ofReal_lt_top
  have hqWithDensity : Integrable q (μK.withDensity ρₑ) := by
    rw [integrable_withDensity_iff_integrable_smul₀' hqDensity.1 hρtop]
    have hmul : (fun x => (ρₑ x).toReal • q x) = fun x => ρ x * q x := by
      funext x
      change (ENNReal.ofReal (ρ x)).toReal * q x = ρ x * q x
      have hρpos : 0 ≤ ρ x := by
        dsimp [ρ, GKEK.gibbsDensity]
        exact le_of_lt (Real.exp_pos _)
      rw [ENNReal.toReal_ofReal hρpos]
    rw [hmul]
    exact hρqK
  have hρmeasure : (GKEK.gibbs U ε).restrict K = μK.withDensity ρₑ := by
    simpa [μK, ρₑ] using hqDensity.2
  have hqRestrict : Integrable q ((GKEK.gibbs U ε).restrict K) := by
    rw [hρmeasure]
    exact hqWithDensity
  have hqGibbs : Integrable q (GKEK.gibbs U ε) := by
    have hqInd : Integrable (K.indicator q) (GKEK.gibbs U ε) :=
      (integrable_indicator_iff hK.measurableSet).2 hqRestrict
    have hIndEq : K.indicator q = q := by
      funext x
      by_cases hx : x ∈ K
      · simp [Set.indicator, hx]
      · simp [Set.indicator, hx, hqzero x hx]
    rw [hIndEq] at hqInd
    exact hqInd
  have hsetDensity : (∫ x in K, q x ∂GKEK.gibbs U ε) =
      ∫ x in K, ρ x * q x ∂volume := by
    calc
      (∫ x in K, q x ∂GKEK.gibbs U ε) =
          ∫ x, q x ∂((GKEK.gibbs U ε).restrict K) := rfl
      _ = ∫ x, q x ∂(μK.withDensity ρₑ) := by rw [hρmeasure]
      _ = ∫ x, (ρₑ x).toReal • q x ∂μK :=
        integral_withDensity_eq_integral_toReal_smul₀ hqDensity.1 hρtop q
      _ = ∫ x in K, ρ x * q x ∂volume := by
        apply integral_congr_ae
        filter_upwards with x
        change (ENNReal.ofReal (ρ x)).toReal * q x = _
        have hρpos : 0 ≤ ρ x := by
          dsimp [ρ, GKEK.gibbsDensity]
          exact le_of_lt (Real.exp_pos _)
        rw [ENNReal.toReal_ofReal hρpos]
  have hpair₀ : (∫ x in K, χ x * a x * ρ x * D x ∂volume) =
      -(∫ x in K, inner ℝ (F x) (Q₀ x) ∂volume) := by
    simpa [K, F, ρ, D, Q₀, A] using hstat.2.2.2.2.2.2
  have hQeq (x : Phase d) : Q x = Q₀ x := by
    dsimp [Q, Q₀, A]
    rw [smul_sub, smul_smul, smul_smul]
    have hcoeff : a x * (ε⁻¹ * χ x * ρ x) = ε⁻¹ * χ x * a x * ρ x := by ring
    rw [hcoeff]
    abel
  have hpair : (∫ x in K, χ x * a x * ρ x * D x ∂volume) =
      -(∫ x in K, inner ℝ (F x) (Q x) ∂volume) := by
    calc
      _ = -(∫ x in K, inner ℝ (F x) (Q₀ x) ∂volume) := hpair₀
      _ = -(∫ x in K, inner ℝ (F x) (Q x) ∂volume) := by
        congr 1
        apply setIntegral_congr_fun hK.measurableSet
        intro x hx
        exact congrArg (fun v => inner ℝ (F x) v) (hQeq x).symm
  have hreduce : (∫ x, q x ∂GKEK.gibbs U ε) = ∫ x in K, q x ∂GKEK.gibbs U ε := by
    have hIndEq : K.indicator q = q := by
      funext x
      by_cases hx : x ∈ K
      · simp [Set.indicator, hx]
      · simp [Set.indicator, hx, hqzero x hx]
    calc
      (∫ x, q x ∂GKEK.gibbs U ε) = ∫ x, K.indicator q x ∂GKEK.gibbs U ε := by
        rw [hIndEq]
      _ = ∫ x in K, q x ∂GKEK.gibbs U ε := integral_indicator hK.measurableSet
  refine ⟨hqGibbs, ?_⟩
  change (∫ x, q x ∂GKEK.gibbs U ε) =
    -(∫ x in K, inner ℝ (F x) (Q x) ∂volume)
  calc
    (∫ x, q x ∂GKEK.gibbs U ε) = ∫ x in K, q x ∂GKEK.gibbs U ε := hreduce
    _ = ∫ x in K, ρ x * q x ∂volume := hsetDensity
    _ = ∫ x in K, χ x * a x * ρ x * D x ∂volume := by
      apply setIntegral_congr_fun hK.measurableSet
      intro x hx
      dsimp [q, D]
      ring
    _ = -(∫ x in K, inner ℝ (F x) (Q x) ∂volume) := hpair

end GKEK.Internal.Cauchy

end
