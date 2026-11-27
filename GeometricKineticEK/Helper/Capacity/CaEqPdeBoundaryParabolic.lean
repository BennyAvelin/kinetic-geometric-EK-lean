/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.tiltedEllipsoid
import GeometricKineticEK.Helper.Capacity.CaEqPdeBoundarySubsolutions
import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesAdmissibleTruncations
import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution
import GeometricKineticEK.Helper.Wells.EqThermalRescaled.TestDerivatives

/-! # Artificial-time zero-source subsolutions -/

@[expose] public noncomputable section

open MeasureTheory Set Topology Filter
open scoped ENNReal ContDiff

namespace GKEK.Internal.Capacity

/-! ### Configuration reflection -/

private abbrev pbpRefl {d : ℕ} (x : GKEK.Phase d) : GKEK.Phase d :=
  GKEK.Internal.Cauchy.configurationReflection x

private def pbpReflIso (d : ℕ) : GKEK.Phase d ≃ₗᵢ[ℝ] GKEK.Phase d :=
  LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.neg ℝ)
    (LinearIsometryEquiv.refl ℝ (GKEK.Pos d))

private theorem pbpReflIso_apply {d : ℕ} (x : GKEK.Phase d) :
    pbpReflIso d x = pbpRefl x := by
  unfold pbpReflIso pbpRefl GKEK.Internal.Cauchy.configurationReflection
  rw [LinearIsometryEquiv.withLpProdCongr_apply]
  rfl

private theorem pbpRefl_invol {d : ℕ} (x : GKEK.Phase d) : pbpRefl (pbpRefl x) = x := by
  simp only [pbpRefl, GKEK.Internal.Cauchy.configurationReflection, GKEK.Phase.mk,
    GKEK.Phase.q, GKEK.Phase.p, neg_neg]

private theorem pbpRefl_continuous (d : ℕ) : Continuous (pbpRefl : GKEK.Phase d → GKEK.Phase d) :=
  (pbpReflIso d).continuous.congr (fun x => pbpReflIso_apply x)

private theorem pbpRefl_measurePreserving (d : ℕ) :
    MeasurePreserving (pbpRefl : GKEK.Phase d → GKEK.Phase d) volume volume := by
  have h := LinearIsometryEquiv.measurePreserving (pbpReflIso d)
  convert h using 1
  exact funext fun x => (pbpReflIso_apply x).symm

private theorem pbpRefl_image_eq_preimage {d : ℕ} (V : Set (GKEK.Phase d)) :
    pbpRefl '' V = pbpRefl ⁻¹' V := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [pbpRefl_invol] using hy
  · intro hx
    exact ⟨pbpRefl x, hx, pbpRefl_invol x⟩

/-! ### Comparison of Lebesgue and Gibbs measure -/

private theorem pbpGibbs_le_volume {d : ℕ} (U : GKEK.Pos d → ℝ) (hU0 : ∀ q, 0 ≤ U q)
    {ε : ℝ} (hε : 0 < ε) : GKEK.gibbs U ε ≤ volume := by
  unfold GKEK.gibbs
  calc volume.withDensity (fun x : GKEK.Phase d => ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε)))
      ≤ volume.withDensity (fun _ => (1 : ℝ≥0∞)) := by
        refine withDensity_mono (Filter.Eventually.of_forall fun x => ?_)
        refine ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 ?_)
        refine div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ?_) hε.le
        unfold GKEK.ham
        have := hU0 x.q
        positivity
    _ = volume := withDensity_one

private theorem pbpGibbs_finite {d : ℕ} (U : GKEK.Pos d → ℝ) (hU0 : ∀ q, 0 ≤ U q)
    {ε : ℝ} (hε : 0 < ε) (V : Set (GKEK.Phase d)) (hVb : Bornology.IsBounded V) :
    IsFiniteMeasure ((GKEK.gibbs U ε).restrict V) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  exact lt_of_le_of_lt (pbpGibbs_le_volume U hU0 hε V) hVb.measure_lt_top

private theorem pbpVolume_le_gibbs {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (ε : ℝ)
    (V : Set (GKEK.Phase d)) (hVmeas : MeasurableSet V)
    (hVbounded : Bornology.IsBounded V) (z : GKEK.Phase d) (hzV : z ∈ V) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ volume.restrict V ≤ c • (GKEK.gibbs U ε).restrict V := by
  have hUcont : Continuous U := hUlip.continuous
  have hUq : Continuous (fun x : GKEK.Phase d => U x.q) :=
    hUcont.comp (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d))
  have hp : Continuous (fun x : GKEK.Phase d => ‖x.p‖) :=
    continuous_norm.comp (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d))
  have hρcont : Continuous (GKEK.gibbsDensity U ε) := by
    change Continuous (fun x : GKEK.Phase d =>
      Real.exp (-(U x.q + ‖x.p‖ ^ 2 / 2) / ε))
    exact Real.continuous_exp.comp (hUq.add ((continuous_pow 2).comp hp |>.div_const 2)
      |>.neg.div_const ε)
  have hK : IsCompact (closure V) := hVbounded.isCompact_closure
  obtain ⟨x, hxK, hmin⟩ := hK.exists_isMinOn
    ⟨z, subset_closure hzV⟩ hρcont.continuousOn
  let c : ℝ≥0∞ := ENNReal.ofReal (GKEK.gibbsDensity U ε x)
  have hρx : 0 < GKEK.gibbsDensity U ε x := by
    simp [GKEK.gibbsDensity, Real.exp_pos]
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr hρx).ne'
  have hcTop : c ≠ (⊤ : ℝ≥0∞) := by simp [c]
  have hρmeas : Measurable (fun y : GKEK.Phase d =>
      ENNReal.ofReal (GKEK.gibbsDensity U ε y)) := hρcont.measurable.ennreal_ofReal
  have hfactor : ∀ᵐ y ∂volume.restrict V, 1 ≤ c⁻¹ *
      ENNReal.ofReal (GKEK.gibbsDensity U ε y) := by
    filter_upwards [ae_restrict_mem hVmeas] with y hy
    calc
      1 = c⁻¹ * c := by rw [ENNReal.inv_mul_cancel hc0 hcTop]
      _ ≤ c⁻¹ * ENNReal.ofReal (GKEK.gibbsDensity U ε y) := by
        gcongr
        exact ENNReal.ofReal_le_ofReal (hmin (subset_closure hy))
  refine ⟨c⁻¹, ENNReal.inv_ne_top.2 hc0, ?_⟩
  calc
    volume.restrict V = (volume.restrict V).withDensity (fun _ => 1) :=
      (withDensity_one).symm
    _ ≤ (volume.restrict V).withDensity
        (fun y => c⁻¹ * ENNReal.ofReal (GKEK.gibbsDensity U ε y)) :=
      withDensity_mono hfactor
    _ = c⁻¹ • ((volume.restrict V).withDensity
        (fun y => ENNReal.ofReal (GKEK.gibbsDensity U ε y))) := by
      rw [← withDensity_smul c⁻¹ hρmeas]
      congr 1
    _ = c⁻¹ • (GKEK.gibbs U ε).restrict V := by
      rw [show (GKEK.gibbs U ε).restrict V =
        (volume.restrict V).withDensity
          (fun y => ENNReal.ofReal (GKEK.gibbsDensity U ε y)) from by
        change (volume.withDensity
          (fun y => ENNReal.ofReal (GKEK.gibbsDensity U ε y))).restrict V = _
        exact restrict_withDensity hVmeas _]

/-! ### Restriction of the local equation to a subdomain

Copied from `kinetic_soft_absorption_cylinder`. -/

private theorem pbpPartialZeroOutside
    {d : ℕ} (ψ : ℝ × GKEK.Phase d → ℝ)
    (i : Fin d) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport ψ) : GKEK.spacetimeMomentumPartial ψ i z = 0 := by
  let f : GKEK.Pos d → ℝ := fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)
  have hmap : Continuous (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) := by
    change Continuous (fun p => (z.1, WithLp.toLp 2 (z.2.q, p)))
    exact continuous_const.prodMk <|
      (WithLp.prod_continuous_toLp (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d)).comp
        (continuous_const.prodMk continuous_id)
  have hslice : z.2.p ∉ tsupport f := by
    intro hp
    have hpull : z.2.p ∈
        (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) ⁻¹' tsupport ψ :=
      tsupport_comp_subset_preimage ψ hmap hp
    have hmk : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
      apply WithLp.ofLp_injective
      rfl
    exact hz (by simpa [f, hmk] using hpull)
  change fderiv ℝ f z.2.p (EuclideanSpace.single i 1) = 0
  rw [fderiv_of_notMem_tsupport ℝ hslice]
  simp

private theorem pbpRestrictWeakGradient
    {d : ℕ} (D E : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D) (hE : IsOpen E)
    (hsub : D ⊆ E) (u : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn E u G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn D u G := by
  rcases hweak with ⟨_, hGsm, huLoc, hGLoc, hIBP⟩
  have hle : volume.restrict D ≤ volume.restrict E := Measure.restrict_mono_set volume hsub
  refine ⟨hD, hGsm.mono_measure hle, ?_, ?_, ?_⟩
  · intro K hK hKD
    exact huLoc K hK (fun z hz => hsub (hKD hz))
  · intro K hK hKD
    exact hGLoc K hK (fun z hz => hsub (hKD hz))
  · intro φ hφ hφD i
    have hleft :
        ∫ z in E, u z * GKEK.spacetimeMomentumPartial φ i z ∂volume =
          ∫ z in D, u z * GKEK.spacetimeMomentumPartial φ i z ∂volume := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hE.measurableSet hsub
      intro z hz
      have hzφ : z ∉ tsupport φ := fun hts => hz.2 (hφD hts)
      simp [pbpPartialZeroOutside φ i z hzφ]
    have hright : ∫ z in E, G z i * φ z ∂volume =
        ∫ z in D, G z i * φ z ∂volume := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hE.measurableSet hsub
      intro z hz
      have hzφ : z ∉ tsupport φ := fun hts => hz.2 (hφD hts)
      simp [image_eq_zero_of_notMem_tsupport hzφ]
    rw [← hleft, ← hright]
    exact hIBP φ hφ (hφD.trans hsub) i

private theorem pbpTransportZeroOutside
    {d : ℕ} (ψ : ℝ × GKEK.Phase d → ℝ)
    (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ) {z : ℝ × GKEK.Phase d}
    (hz : z ∉ tsupport ψ) : GKEK.kineticTransport ψ z = 0 := by
  have hderiv := GKEK.Internal.Wells.thermal_test_derivatives ψ hψ.1
  have hψz : ψ z = 0 := by
    by_contra hne
    exact hz (subset_tsupport ψ (Function.mem_support.mpr hne))
  have hdt : GKEK.dT ψ z = 0 := by
    have hz' : z ∉ tsupport (GKEK.dT ψ) := fun h => hz (hderiv.1.2 h)
    by_contra hne
    exact hz' (subset_tsupport _ (Function.mem_support.mpr hne))
  have hq : GKEK.gradQ ψ z = 0 := by
    have hz' : z ∉ tsupport (GKEK.gradQ ψ) := fun h => hz (hderiv.2.1.2 h)
    by_contra hne
    exact hz' (subset_tsupport _ (Function.mem_support.mpr hne))
  simp [GKEK.kineticTransport, hdt, hq]

private theorem pbpRestrictLocalEquation
    {d : ℕ} (D E : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D)
    (hE : IsOpen E) (hsub : D ⊆ E) (γ ε : ℝ)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (s u : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hEq : GKEK.KineticLocalWeakEquation E γ ε B s u G) :
    GKEK.KineticLocalWeakEquation D γ ε B s u G := by
  rcases hEq with ⟨hgrad, hBG, hs, hweak⟩
  refine ⟨pbpRestrictWeakGradient D E hD hE hsub u G hgrad,
    hBG.mono_set hsub, hs.mono_set hsub, ?_⟩
  intro ψ hψ hψD
  have hψE : tsupport ψ ⊆ E := hψD.trans hsub
  have htransport :
      ∫ z in E, u z * GKEK.kineticTransport ψ z ∂volume =
        ∫ z in D, u z * GKEK.kineticTransport ψ z ∂volume := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hE.measurableSet hsub
    intro z hz
    have hzψ : z ∉ tsupport ψ := fun hts => hz.2 (hψD hts)
    simp [pbpTransportZeroOutside ψ hψ hzψ]
  have hdiffusion :
      ∫ z in E, inner ℝ (G z) (GKEK.gradP ψ z) ∂volume =
        ∫ z in D, inner ℝ (G z) (GKEK.gradP ψ z) ∂volume := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hE.measurableSet hsub
    intro z hz
    have hderiv := GKEK.Internal.Wells.thermal_test_derivatives ψ hψ.1
    have hzψ : z ∉ tsupport ψ := fun hts => hz.2 (hψD hts)
    have hzgrad : z ∉ tsupport (GKEK.gradP ψ) := fun hts => hzψ (hderiv.2.2.1.2 hts)
    have hzero : GKEK.gradP ψ z = 0 := by
      by_contra hne
      exact hzgrad (subset_tsupport _ (Function.mem_support.mpr hne))
    simp [hzero]
  have hsource :
      ∫ z in E, (inner ℝ (B z) (G z) + s z) * ψ z ∂volume =
        ∫ z in D, (inner ℝ (B z) (G z) + s z) * ψ z ∂volume := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hE.measurableSet hsub
    intro z hz
    have hzψ : z ∉ tsupport ψ := fun hts => hz.2 (hψD hts)
    have hzero : ψ z = 0 := by
      by_contra hne
      exact hzψ (subset_tsupport ψ (Function.mem_support.mpr hne))
    simp [hzero]
  rw [← htransport, ← hdiffusion, ← hsource]
  exact hweak ψ hψ hψE


/- The open kinetic cylinder has the usual four strict coordinate inequalities. -/
private theorem pbpOpenCylinder_isOpen
    {d : ℕ} (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    IsOpen (GKEK.kineticOpenCylinder r hr z₀) := by
  have hqphase : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => (WithLp.ofLp z.2).1)
    exact continuous_fst.comp
      ((WithLp.prod_continuous_ofLp 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd)
  have hpphase : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => (WithLp.ofLp z.2).2)
    exact continuous_snd.comp
      ((WithLp.prod_continuous_ofLp 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd)
  let Fq : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p
  let Fp : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => z.2.p - z₀.2.p
  have hFq : Continuous Fq := by
    dsimp [Fq]
    exact (hqphase.sub continuous_const).sub
      ((continuous_fst.sub continuous_const).smul continuous_const)
  have hFp : Continuous Fp := by
    dsimp [Fp]
    exact hpphase.sub continuous_const
  have htimeLo : IsOpen {z : ℝ × GKEK.Phase d | z₀.1 - r ^ 2 < z.1} :=
    isOpen_lt continuous_const continuous_fst
  have htimeHi : IsOpen {z : ℝ × GKEK.Phase d | z.1 < z₀.1} :=
    isOpen_lt continuous_fst continuous_const
  have hq : IsOpen {z : ℝ × GKEK.Phase d | ‖Fq z‖ < r ^ 3} :=
    isOpen_lt (continuous_norm.comp hFq) continuous_const
  have hp : IsOpen {z : ℝ × GKEK.Phase d | ‖Fp z‖ < r} :=
    isOpen_lt (continuous_norm.comp hFp) continuous_const
  simpa only [GKEK.kineticOpenCylinder, Fq, Fp, Set.ofPred_and] using
    htimeLo.inter (htimeHi.inter (hq.inter hp))

/-! ### The reflected local equation on a kinetic cylinder -/

private theorem pbpOperatorSubstitution {d : ℕ} (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) :
    ∀ D : Set (GKEK.Phase d), IsOpen D → LocallyLipschitzOn (GKEK.projQ D) U →
      ∀ (w r : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d),
        GKEK.HasWeakMomentumGradientOn D w G →
        GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε w r →
        ∀ I : Set ℝ, IsOpen I →
          GKEK.KineticLocalWeakEquation (I ×ˢ (pbpRefl '' D)) γ ε
            (fun z => -gradient U (-z.2.q) - γ • z.2.p)
            (fun z => r (pbpRefl z.2)) (fun z => w (pbpRefl z.2))
            (fun z => G (pbpRefl z.2)) := by
  intro D hD hL w r G hG hE I hI
  have h := GKEK.Internal.Cauchy.kineticLocalEstimatesOperatorSubstitution U γ ε hγ hε
  have h0 : LocallyIntegrableOn (fun _ : GKEK.Phase d => (0 : ℝ)) D volume :=
    (locallyIntegrable_const (0 : ℝ)).locallyIntegrableOn D
  have h7 := h.2.2.2.2.2.2.1 D hD hL (fun _ => 0) (fun _ => 0) h0 h0
  exact h7.2.2.2.2.1 D hD hL w r G hG hE I hI

private theorem pbpReflImage_bounded {d : ℕ} (V : Set (GKEK.Phase d))
    (hV : Bornology.IsBounded V) : Bornology.IsBounded (pbpRefl '' V) := by
  have hfun : (pbpReflIso d : GKEK.Phase d → GKEK.Phase d) = pbpRefl :=
    funext fun x => pbpReflIso_apply x
  rw [← hfun]
  exact (pbpReflIso d).isometry.lipschitzWith.isBounded_image hV

private theorem pbpRefl_measurable (d : ℕ) :
    Measurable (pbpRefl : GKEK.Phase d → GKEK.Phase d) :=
  (pbpRefl_continuous d).measurable

private theorem pbpMemLp_cylinder {d : ℕ} (a b : ℝ) (S : Set (GKEK.Phase d))
    (g : GKEK.Phase d → GKEK.Pos d)
    (hg : MemLp g 2 (volume.restrict S)) :
    MemLp (fun z : ℝ × GKEK.Phase d => g z.2) 2 (volume.restrict (Ioc a b ×ˢ S)) := by
  have hprod : (volume : Measure (ℝ × GKEK.Phase d)).restrict (Ioc a b ×ˢ S) =
      (volume.restrict (Ioc a b)).prod (volume.restrict S) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  rw [hprod]
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by simp⟩
  exact hg.comp_snd _

/-- The kinetic-cylinder subsolution property of the reflected function, for a single
finite-penalty error. -/
private theorem pbpSubsolution {d : ℕ} (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ ε k : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hk : 0 < k) (D V : Set (GKEK.Phase d))
    (hVopen : IsOpen V) (hVb : Bornology.IsBounded V)
    (u : GKEK.Phase d → ℝ) (hucont : Continuous u) (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (Gu : GKEK.Phase d → GKEK.Pos d) (hGu : GKEK.HasWeakMomentumGradientOn V u Gu)
    (hGuMem : MemLp Gu 2 (volume.restrict V))
    (heq : GKEK.WeakNegativeGeneratorEquationOn .forward V U γ ε u
      (fun x => -k * (interior D).indicator (fun _ => (1 : ℝ)) x * u x))
    (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d)
    (hcyl : ∀ w ∈ GKEK.kineticCylinder r hr z₀, pbpRefl w.2 ∈ V) :
    GKEK.IsKineticCylinderUpperBoundSubsolution r hr z₀ γ ε
      (fun w => -gradient U (-GKEK.Phase.q w.2) - γ • GKEK.Phase.p w.2)
      (fun w => u (GKEK.Phase.mk (-w.2.q) w.2.p)) := by
  classical
  let Q := GKEK.kineticCylinder r hr z₀
  let O := GKEK.kineticOpenCylinder r hr z₀
  let B : ℝ × GKEK.Phase d → GKEK.Pos d := fun w => -gradient U (-w.2.q) - γ • w.2.p
  let E : Set (ℝ × GKEK.Phase d) := Set.univ ×ˢ (pbpRefl '' V)
  let w : ℝ × GKEK.Phase d → ℝ := fun z => u (pbpRefl z.2)
  let c : ℝ × GKEK.Phase d → ℝ := fun z =>
    k * (interior D).indicator (fun _ => (1 : ℝ)) (pbpRefl z.2)
  have hUlipAll : LocallyLipschitzOn (Set.univ : Set (GKEK.Pos d)) U :=
    locallyLipschitzOn_univ.2 hUlip
  have hVLip : LocallyLipschitzOn (GKEK.projQ V) U := hUlipAll.mono (Set.subset_univ _)
  have hRopen : IsOpen (pbpRefl '' V) := by
    rw [pbpRefl_image_eq_preimage]
    exact hVopen.preimage (pbpRefl_continuous d)
  have hEopen : IsOpen E := isOpen_univ.prod hRopen
  have hEqE := pbpOperatorSubstitution U γ ε hγ hε V hVopen hVLip u _ Gu hGu heq univ
    isOpen_univ
  have hOopen : IsOpen O := pbpOpenCylinder_isOpen r hr z₀
  have hOQ : O ⊆ Q := by
    intro z hz
    exact ⟨hz.1, le_of_lt hz.2.1, hz.2.2.1, hz.2.2.2⟩
  have hQE : Q ⊆ E := fun z hz => ⟨trivial, ⟨pbpRefl z.2, hcyl z hz, pbpRefl_invol z.2⟩⟩
  have hsrc : (fun z : ℝ × GKEK.Phase d =>
      -k * (interior D).indicator (fun _ => (1 : ℝ)) (pbpRefl z.2) * u (pbpRefl z.2)) =
      fun z => -c z * w z := by
    funext z
    simp only [c, w]
    ring
  have hEqO : GKEK.KineticLocalWeakEquation O γ ε B (fun z => -c z * w z) w
      (fun z => Gu (pbpRefl z.2)) := by
    have := pbpRestrictLocalEquation O E hOopen hEopen (hOQ.trans hQE) γ ε B _ w _ hEqE
    rwa [hsrc] at this
  have hw0 : ∀ z, 0 ≤ w z := fun z => (hu01 _).1
  have hwcont : Continuous w := hucont.comp ((pbpRefl_continuous d).comp continuous_snd)
  have hwBound : GKEK.EssentiallyBoundedOn volume Q w := by
    refine memLp_top_of_bound hwcont.aestronglyMeasurable 1 ?_
    refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hw0 z)]
    exact (hu01 _).2
  have hind : Measurable (fun x : GKEK.Phase d =>
      (interior D).indicator (fun _ => (1 : ℝ)) x) :=
    measurable_const.indicator isOpen_interior.measurableSet
  have hcmeas : Measurable c :=
    measurable_const.mul (hind.comp ((pbpRefl_measurable d).comp measurable_snd))
  have hcnn : ∀ z, 0 ≤ c z := fun z =>
    mul_nonneg hk.le (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have hcle : ∀ z, c z ≤ k := by
    intro z
    simp only [c]
    by_cases h : pbpRefl z.2 ∈ interior D <;> simp [h, hk.le]
  have hcQ : GKEK.EssentiallyBoundedOn volume Q c := by
    refine memLp_top_of_bound hcmeas.aestronglyMeasurable k ?_
    refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hcnn z)]
    exact hcle z
  have hQsub : Q ⊆ Ioc (z₀.1 - r ^ 2) z₀.1 ×ˢ (pbpRefl '' V) := fun z hz =>
    ⟨⟨hz.1, hz.2.1⟩, ⟨pbpRefl z.2, hcyl z hz, pbpRefl_invol z.2⟩⟩
  have hRG :=
    GKEK.Internal.Cauchy.kineticLocalEstimatesOperatorSubstitution_phaseWeakGradientReflection
      V u Gu hGu hGuMem
  have hGmem : MemLp (fun z : ℝ × GKEK.Phase d => Gu (pbpRefl z.2)) 2 (volume.restrict Q) :=
    (pbpMemLp_cylinder _ _ _ _ hRG.2).mono_measure (Measure.restrict_mono_set volume hQsub)
  have hKb : Bornology.IsBounded (Ioc (z₀.1 - r ^ 2) z₀.1 ×ˢ (pbpRefl '' V)) :=
    (Metric.isBounded_Ioc _ _).prod (pbpReflImage_bounded V hVb)
  have hKc := hKb.isCompact_closure
  have hUlipProj : LocallyLipschitzOn
      (GKEK.Phase.q '' (Prod.snd '' (Set.univ : Set (ℝ × GKEK.Phase d)))) U :=
    hUlipAll.mono (Set.subset_univ _)
  have hDrift :=
    GKEK.Internal.Cauchy.kineticLocalEstimatesOperatorSubstitution_compactDriftBounds
      (Set.univ : Set (ℝ × GKEK.Phase d)) isOpen_univ U γ hUlipProj
  have hBK : GKEK.EssentiallyBoundedVectorOn volume
      (closure (Ioc (z₀.1 - r ^ 2) z₀.1 ×ˢ (pbpRefl '' V))) B := by
    refine hDrift.1 _ hKc ?_
    intro x _
    refine ⟨(x.1, pbpRefl x.2), Set.mem_univ _, ?_⟩
    exact Prod.ext rfl (pbpRefl_invol x.2)
  have hB : GKEK.EssentiallyBoundedVectorOn volume Q B :=
    hBK.mono_measure (Measure.restrict_mono_set volume (hQsub.trans subset_closure))
  have hBform : B = fun z => if GKEK.KineticOperatorDirection.forward = .forward then
      -gradient U (-z.2.q) - γ • z.2.p else gradient U z.2.q - γ • z.2.p := by
    funext z
    simp [B]
  have hUloc : LocallyLipschitzOn
      (GKEK.projQ ((fun x : GKEK.Phase d => GKEK.Phase.mk (-x.q) x.p) ''
        (Prod.snd '' O))) U := hUlipAll.mono (Set.subset_univ _)
  have htrunc := GKEK.Internal.Cauchy.kineticLocalEstimatesAdmissibleTruncations
    r hr z₀ U γ ε hγ hε .forward B hBform hUloc hB
  have hpos := htrunc.1 c w _ hEqO hcQ (ae_restrict_of_ae (Filter.Eventually.of_forall hcnn))
    (ae_restrict_of_ae (Filter.Eventually.of_forall hw0)) hwBound hGmem
  rcases hpos with ⟨⟨G₀, hG₀, hG₀mem, _⟩, hlevels⟩
  have hwmax : (fun z => max (w z) 0) = w := funext fun z => max_eq_left (hw0 z)
  rw [hwmax] at hG₀
  refine ⟨ae_restrict_of_ae (Filter.Eventually.of_forall hw0), G₀, hG₀, hwBound, hG₀mem, hB, ?_⟩
  intro C hC
  rcases hlevels C hC with ⟨G_C, hGC, hGCmem, _⟩
  exact ⟨G_C, hGC, hGCmem⟩

/-! ### Local `L²` convergence on the cylinder -/

private theorem pbpCylinder_integral_le {d : ℕ} (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q) {ε : ℝ} (hε : 0 < ε) (V : Set (GKEK.Phase d)) (hVopen : IsOpen V)
    (hVb : Bornology.IsBounded V) (x₀ : GKEK.Phase d) (hx₀ : x₀ ∈ V)
    (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d)
    (hcyl : ∀ w ∈ GKEK.kineticCylinder r hr z₀, pbpRefl w.2 ∈ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : GKEK.Phase d → ℝ, Measurable F → (∀ x, 0 ≤ F x ∧ F x ≤ 1) →
      ∫ w in GKEK.kineticCylinder r hr z₀, F (pbpRefl w.2) ∂volume ≤
        C * ∫ x in V, F x ∂GKEK.gibbs U ε := by
  obtain ⟨c, hc, hvol⟩ := pbpVolume_le_gibbs U hUlip ε V hVopen.measurableSet hVb x₀ hx₀
  have hfin := pbpGibbs_finite U hU0 hε V hVb
  refine ⟨r ^ 2 * c.toReal, by positivity, fun F hF hF01 => ?_⟩
  set Q := GKEK.kineticCylinder r hr z₀ with hQ
  have hQsub : Q ⊆ Ioc (z₀.1 - r ^ 2) z₀.1 ×ˢ (pbpRefl ⁻¹' V) := fun z hz =>
    ⟨⟨hz.1, hz.2.1⟩, hcyl z hz⟩
  have hVmeas : MeasurableSet V := hVopen.measurableSet
  have hFR : Measurable (fun z : ℝ × GKEK.Phase d => F (pbpRefl z.2)) :=
    hF.comp ((pbpRefl_measurable d).comp measurable_snd)
  have hnn : ∀ x, 0 ≤ F x := fun x => (hF01 x).1
  -- real integral as a lintegral
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun z => hnn _)
    hFR.aestronglyMeasurable]
  have hFint : Integrable F ((GKEK.gibbs U ε).restrict V) := by
    refine Integrable.of_bound hF.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn x)]
    exact (hF01 x).2
  have hGint : ∫⁻ x in V, ENNReal.ofReal (F x) ∂GKEK.gibbs U ε =
      ENNReal.ofReal (∫ x in V, F x ∂GKEK.gibbs U ε) :=
    (ofReal_integral_eq_lintegral_ofReal hFint (Filter.Eventually.of_forall hnn)).symm
  have hmain : ∫⁻ z in Q, ENNReal.ofReal (F (pbpRefl z.2)) ∂volume ≤
      ENNReal.ofReal (r ^ 2) * (c * ENNReal.ofReal (∫ x in V, F x ∂GKEK.gibbs U ε)) := by
    calc ∫⁻ z in Q, ENNReal.ofReal (F (pbpRefl z.2)) ∂volume
        ≤ ∫⁻ z in Ioc (z₀.1 - r ^ 2) z₀.1 ×ˢ (pbpRefl ⁻¹' V),
            ENNReal.ofReal (F (pbpRefl z.2)) ∂volume :=
          lintegral_mono_set hQsub
      _ = ∫⁻ z, ENNReal.ofReal (F (pbpRefl z.2))
            ∂((volume.restrict (Ioc (z₀.1 - r ^ 2) z₀.1)).prod
              (volume.restrict (pbpRefl ⁻¹' V))) := by
          rw [Measure.volume_eq_prod, Measure.prod_restrict]
      _ = ENNReal.ofReal (r ^ 2) *
            ∫⁻ y in pbpRefl ⁻¹' V, ENNReal.ofReal (F (pbpRefl y)) ∂volume := by
          rw [lintegral_prod _ (hFR.ennreal_ofReal.aemeasurable)]
          simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
          rw [show z₀.1 - (z₀.1 - r ^ 2) = r ^ 2 by ring, mul_comm]
      _ = ENNReal.ofReal (r ^ 2) * ∫⁻ y in V, ENNReal.ofReal (F y) ∂volume := by
          rw [(pbpRefl_measurePreserving d).setLIntegral_comp_preimage hVmeas
            hF.ennreal_ofReal]
      _ ≤ ENNReal.ofReal (r ^ 2) * (c * ∫⁻ y in V, ENNReal.ofReal (F y) ∂GKEK.gibbs U ε) := by
          gcongr
          calc ∫⁻ y in V, ENNReal.ofReal (F y) ∂volume
              ≤ ∫⁻ y, ENNReal.ofReal (F y) ∂(c • (GKEK.gibbs U ε).restrict V) :=
                lintegral_mono' hvol le_rfl
            _ = c * ∫⁻ y in V, ENNReal.ofReal (F y) ∂GKEK.gibbs U ε := by
                rw [lintegral_smul_measure]
                rfl
      _ = ENNReal.ofReal (r ^ 2) * (c * ENNReal.ofReal (∫ x in V, F x ∂GKEK.gibbs U ε)) := by
          rw [hGint]
  have hG0 : 0 ≤ ∫ x in V, F x ∂GKEK.gibbs U ε := integral_nonneg hnn
  calc (∫⁻ z in Q, ENNReal.ofReal (F (pbpRefl z.2)) ∂volume).toReal
      ≤ (ENNReal.ofReal (r ^ 2) * (c * ENNReal.ofReal (∫ x in V, F x ∂GKEK.gibbs U ε))).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top)) hmain
    _ = r ^ 2 * c.toReal * ∫ x in V, F x ∂GKEK.gibbs U ε := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
          ENNReal.toReal_ofReal hG0]
        ring

/-- Equation (ca:eq:pde-boundary-parabolic). For the finite-penalty errors `u_k` (`1 - h_k` near
`∂A`, `h_k` near `∂B`), the artificial-time lifts `f_k(t, y, p) = u_k(-y, p)` satisfy the
zero-source kinetic subsolution inequality with drift `-∇U(-y) - γ p` on the kinetic cylinder
centred at `(0, -q_z, p_z)`, and converge to `f(t, y, p) = u(-y, p)` pointwise and in `L²` on that
cylinder. -/
theorem pdeBoundaryParabolic {d : ℕ} (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (qa qb : GKEK.Pos d) (lam θA θB rA rB : ℝ)
    (hθA : 0 < θA) (hθB : 0 < θB) (hrA : 0 < rA) (hrB : 0 < rB)
    (A B : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hA : A.1 = GKEK.tiltedEllipsoid qa θA rA) (hB : B.1 = GKEK.tiltedEllipsoid qb θB rB)
    (hAterm : GKEK.IsTerminal U lam qa A.1) (hBterm : GKEK.IsTerminal U lam qb B.1)
    (hqab : qa ≠ qb) (hAB : Disjoint A.1 B.1) (D : Set (GKEK.Phase d))
    (hD : D = A.1 ∨ D = B.1) (V : Set (GKEK.Phase d)) (hVopen : IsOpen V)
    (hVbounded : Bornology.IsBounded V) (hVA : D = A.1 → Disjoint V B.1)
    (hVB : D = B.1 → Disjoint V A.1) (k : {r : ℝ // 0 < r} → {r : ℝ // 0 < r})
    (hk : {r : ℝ // 0 < r} → C(GKEK.Phase d, ℝ))
    (hstationary : ∀ j, GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε (hk j).1
      (fun x => (k j).1 * A.1.indicator (fun _ => (1 : ℝ)) x -
        (k j).1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * (hk j).1 x))
    (hrange : ∀ j x, 0 ≤ (hk j).1 x ∧ (hk j).1 x ≤ 1)
    (hgrad : ∀ j, ∃ G, GKEK.HasWeakMomentumGradientOn Set.univ (hk j).1 G ∧
      MemLp G (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (uFamily : {r : ℝ // 0 < r} → GKEK.Phase d → ℝ)
    (huA : ∀ j x, D = A.1 → uFamily j x = 1 - (hk j).1 x)
    (huB : ∀ j x, D = B.1 → uFamily j x = (hk j).1 x) (u : GKEK.Phase d → ℝ)
    (hpoint : ∀ x, Tendsto (fun j => uFamily j x) atTop (𝓝 (u x)))
    (hL2 : Tendsto (fun j => ∫ x in V, (uFamily j x - u x) ^ 2 ∂GKEK.gibbs U ε) atTop (𝓝 0))
    (ell : ℝ) (hell : 0 < ell) (z : GKEK.Phase d) (hz : z ∈ frontier D)
    (hCylV : ∀ w ∈ GKEK.kineticCylinder ell hell (0, GKEK.Phase.mk (-z.q) z.p),
      GKEK.Phase.mk (-w.2.q) w.2.p ∈ V) :
    (∀ j, GKEK.IsKineticCylinderUpperBoundSubsolution ell hell (0, GKEK.Phase.mk (-z.q) z.p) γ ε
      (fun w => -gradient U (-GKEK.Phase.q w.2) - γ • GKEK.Phase.p w.2)
      (fun w => uFamily j (GKEK.Phase.mk (-w.2.q) w.2.p))) ∧
    (∀ w : ℝ × GKEK.Phase d, Tendsto (fun j => uFamily j (GKEK.Phase.mk (-w.2.q) w.2.p)) atTop
      (𝓝 (u (GKEK.Phase.mk (-w.2.q) w.2.p)))) ∧
    Tendsto (fun j => ∫ w in GKEK.kineticCylinder ell hell (0, GKEK.Phase.mk (-z.q) z.p),
      (uFamily j (GKEK.Phase.mk (-w.2.q) w.2.p) - u (GKEK.Phase.mk (-w.2.q) w.2.p)) ^ 2
      ∂volume) atTop (𝓝 0) := by
  classical
  let z₀ : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk (-z.q) z.p)
  have hcenter : z₀ ∈ GKEK.kineticCylinder ell hell z₀ := by
    have h3 : 0 < ell ^ 3 := by positivity
    have h2 : 0 < ell ^ 2 := by positivity
    refine ⟨by simp [z₀, h2], le_rfl, ?_, ?_⟩ <;> simpa [z₀] using (by assumption)
  have hzV : z ∈ V := by
    have h : pbpRefl z₀.2 ∈ V := hCylV z₀ hcenter
    rwa [show pbpRefl z₀.2 = z from pbpRefl_invol z] at h
  have hucont : ∀ j, Continuous (uFamily j) := by
    intro j
    rcases hD with hDA | hDB
    · have : uFamily j = fun x => 1 - (hk j).1 x := funext fun x => huA j x hDA
      rw [this]
      exact continuous_const.sub (hk j).continuous
    · have : uFamily j = fun x => (hk j).1 x := funext fun x => huB j x hDB
      rw [this]
      exact (hk j).continuous
  have hu01 : ∀ j x, 0 ≤ uFamily j x ∧ uFamily j x ≤ 1 := by
    intro j x
    rcases hD with hDA | hDB
    · rw [huA j x hDA]
      constructor <;> linarith [(hrange j x).1, (hrange j x).2]
    · rw [huB j x hDB]
      exact hrange j x
  have hlim01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1 := fun x =>
    ⟨ge_of_tendsto' (hpoint x) fun j => (hu01 j x).1,
      le_of_tendsto' (hpoint x) fun j => (hu01 j x).2⟩
  have humeas : Measurable u := by
    let seq : ℕ → {r : ℝ // 0 < r} := fun n => ⟨(n : ℝ) + 1, by positivity⟩
    have hseq : Tendsto seq atTop atTop := by
      refine Filter.tendsto_atTop_atTop.2 fun b => ⟨⌈b.1⌉₊, fun n hn => ?_⟩
      change b.1 ≤ (n : ℝ) + 1
      have h1 : b.1 ≤ (⌈b.1⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈b.1⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    exact measurable_of_tendsto_metrizable (fun n => (hucont (seq n)).measurable)
      (tendsto_pi_nhds.2 fun x => (hpoint x).comp hseq)
  have hclosedA : IsClosed A.1 := by
    rcases A.2 with ⟨Ω, _, hAeq⟩
    rw [hAeq]
    exact isClosed_closure
  have hclosedB : IsClosed B.1 := by
    rcases B.2 with ⟨Ω, _, hBeq⟩
    rw [hBeq]
    exact isClosed_closure
  have hInterior : interior (A.1 ∪ B.1) = interior A.1 ∪ interior B.1 :=
    interior_union_of_disjoint_closure (by
      simpa only [hclosedA.closure_eq, hclosedB.closure_eq] using hAB)
  refine ⟨fun j => ?_, fun w => hpoint _, ?_⟩
  · obtain ⟨G, hG, hGmem⟩ := hgrad j
    let hj : C(GKEK.Phase d, ℝ) := hk j
    let uj : C(GKEK.Phase d, ℝ) := ⟨uFamily j, hucont j⟩
    have heq : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε hj.1
        (fun x => (k j).1 * A.1.indicator (fun _ => (1 : ℝ)) x -
          (k j).1 * (interior (A.1 ∪ B.1)).indicator (fun _ => (1 : ℝ)) x * hj.1 x) := by
      rw [hInterior]
      exact hstationary j
    obtain ⟨Gu, hGu, hGuVol, heqLocal, -, -, -⟩ :=
      pdeBoundarySubsolutionsWithVolumeGradient hd U hUlip hU0 hUconf γ ε (k j).1
        (max 0 (GKEK.kineticEnergy U γ ε G +
          (k j).1 * (∫ x in A.1, (1 - hj.1 x) ^ 2 ∂GKEK.gibbs U ε) +
          (k j).1 * (∫ x in B.1, (hj.1 x) ^ 2 ∂GKEK.gibbs U ε)))
        hγ hε (k j).2 (le_max_left _ _) qa qb lam θA θB rA rB hθA hθB hrA hrB A B hA hB
        hAterm hBterm hqab hAB D hD z hz V hVopen hVbounded hzV hVA hVB hj uj
        (fun h x => huA j x h) (fun h x => huB j x h) G hG hGmem heq (le_max_right _ _)
        (hrange j)
    exact pbpSubsolution U hUlip γ ε (k j).1 hγ hε (k j).2 D V hVopen hVbounded
      (uFamily j) (hucont j) (hu01 j) Gu hGu hGuVol heqLocal ell hell z₀ hCylV
  · obtain ⟨C, hC0, hCle⟩ := pbpCylinder_integral_le U hUlip hU0 hε V hVopen hVbounded z hzV
      ell hell z₀ hCylV
    have hF : ∀ j, Measurable (fun x => (uFamily j x - u x) ^ 2) := fun j =>
      ((hucont j).measurable.sub humeas).pow_const 2
    have hF01 : ∀ j x, 0 ≤ (uFamily j x - u x) ^ 2 ∧ (uFamily j x - u x) ^ 2 ≤ 1 := by
      intro j x
      have h1 := hu01 j x
      have h2 := hlim01 x
      exact ⟨sq_nonneg _, by nlinarith⟩
    refine squeeze_zero (fun j => integral_nonneg fun w => sq_nonneg _)
      (fun j => hCle (fun x => (uFamily j x - u x) ^ 2) (hF j) (hF01 j)) ?_
    simpa using hL2.const_mul C

end GKEK.Internal.Capacity

end
