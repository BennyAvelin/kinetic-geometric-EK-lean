/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrSecSettingCylinders
public import GeometricKineticEK.Helper.Regularity.KrSecSettingWeakSpace
public import GeometricKineticEK.Helper.Regularity.KrDefWeak
public import GeometricKineticEK.Helper.Regularity.KrSecSettingPullback

/-! # Rescaled local-holder inputs -/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace GKEK.Internal.Regularity

/-- The Hölder estimate on strict cylinder pairs, using the local equation and the weak solution
convention, : an equality in the kinetic flux form gives the corresponding isotropic weak solution.
-/
private theorem rescaledInputsEquationToWeakSolution {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (γ ε : ℝ)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (s f : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hEq : GKEK.KineticLocalWeakEquation U γ ε B s f G) :
    GKEK.IsWeakSolution U
      (fun _ => (γ * ε) • ContinuousLinearMap.id ℝ (GKEK.Pos d)) B s f := by
  rcases hEq with ⟨hGrad, _hDrift, _hSource, hTest⟩
  refine ⟨⟨G, hGrad, ?_⟩, ⟨G, hGrad, ?_⟩⟩
  all_goals
    intro φ hφ hφsupport hφnonneg
    have hIdentity := hTest φ hφ hφsupport
    have hDiffusion :
        (∫ z in U, inner ℝ
          (((γ * ε) • ContinuousLinearMap.id ℝ (GKEK.Pos d)) (G z))
          (GKEK.gradP φ z) ∂volume) =
          (γ * ε) * ∫ z in U, inner ℝ (G z) (GKEK.gradP φ z) ∂volume := by
      calc
        _ = ∫ z in U, (γ * ε) * inner ℝ (G z) (GKEK.gradP φ z) ∂volume := by
          congr 1
          funext z
          simp [inner_smul_left]
        _ = _ := by rw [integral_const_mul]
    have hEq' :
        -∫ z in U, f z * GKEK.kineticTransport φ z ∂volume =
          -∫ z in U, inner ℝ
              (((γ * ε) • ContinuousLinearMap.id ℝ (GKEK.Pos d)) (G z))
              (GKEK.gradP φ z) ∂volume +
            ∫ z in U, (inner ℝ (B z) (G z) + s z) * φ z ∂volume := by
      calc
        _ = -γ * ε *
              (∫ z in U, inner ℝ (G z) (GKEK.gradP φ z) ∂volume) +
              ∫ z in U, (inner ℝ (B z) (G z) + s z) * φ z ∂volume := hIdentity
        _ = -((γ * ε) *
              (∫ z in U, inner ℝ (G z) (GKEK.gradP φ z) ∂volume)) +
              ∫ z in U, (inner ℝ (B z) (G z) + s z) * φ z ∂volume := by ring
        _ = _ := by rw [hDiffusion]
    first
    | exact le_of_eq hEq'
    | exact le_of_eq hEq'.symm

/-- Helper for the Hölder estimate on strict cylinder pairs, using the local equation: changing the
drift and source on a null set of the open domain preserves the flux identity and its local
integrability clauses. -/
private theorem rescaledInputsEquationCongrCoefficients {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (γ ε : ℝ)
    (B B' : ℝ × GKEK.Phase d → GKEK.Pos d)
    (s s' f : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hB : B =ᵐ[volume.restrict U] B')
    (hs : s =ᵐ[volume.restrict U] s')
    (hEq : GKEK.KineticLocalWeakEquation U γ ε B s f G) :
    GKEK.KineticLocalWeakEquation U γ ε B' s' f G := by
  rcases hEq with ⟨hGrad, hDrift, hSource, hTest⟩
  have hInner : (fun z => inner ℝ (B z) (G z)) =ᵐ[volume.restrict U]
      fun z => inner ℝ (B' z) (G z) := by
    filter_upwards [hB] with z hz
    simp [hz]
  refine ⟨hGrad, LocallyIntegrableOn.congr hInner hDrift,
    LocallyIntegrableOn.congr hs hSource, ?_⟩
  intro φ hφ hφU
  have hPair : (fun z => (inner ℝ (B z) (G z) + s z) * φ z) =ᵐ[volume.restrict U]
      fun z => (inner ℝ (B' z) (G z) + s' z) * φ z := by
    filter_upwards [hInner, hs] with z hIz hsz
    simp [hIz, hsz]
  have h := hTest φ hφ hφU
  rw [integral_congr_ae hPair] at h
  exact h

private theorem localHolderPartialZeroOutside {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d)
    (hz : z ∉ tsupport φ) : GKEK.spacetimeMomentumPartial φ i z = 0 := by
  let slice : GKEK.Pos d → ℝ := fun p => φ (z.1, GKEK.Phase.mk z.2.q p)
  have hpair : ContDiff ℝ ∞ (fun p : GKEK.Pos d => (z.2.q, p)) :=
    contDiff_const.prodMk contDiff_id
  have hphase : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
    exact WithLp.contDiff_toLp.comp hpair
  have hmap : Continuous (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) :=
    continuous_const.prodMk hphase.continuous
  have hslice : z.2.p ∉ tsupport slice := by
    intro hp
    have hpull : z.2.p ∈
        (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) ⁻¹' tsupport φ :=
      tsupport_comp_subset_preimage φ hmap hp
    have hmk : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
      apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
      apply Prod.ext
      · simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
          WithLp.equiv_apply, WithLp.ofLp_fst]
      · simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
          WithLp.equiv_apply, WithLp.ofLp_snd]
    exact hz (by simpa [hmk] using hpull)
  change fderiv ℝ slice z.2.p (EuclideanSpace.single i 1) = 0
  rw [fderiv_of_notMem_tsupport ℝ hslice]
  simp

private theorem localHolderTestZeroOutside {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport φ) : φ z = 0 := by
  by_contra hne
  exact hz (subset_tsupport _ (by simpa [Function.mem_support] using hne))

private theorem localHolderGradPZeroOutside {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport φ) : GKEK.gradP φ z = 0 := by
  ext i
  rw [show GKEK.gradP φ z i = GKEK.spacetimeMomentumPartial φ i z by
    unfold GKEK.gradP GKEK.spacetimeMomentumPartial
    change (gradient (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p) i = _
    calc
      _ = inner ℝ
          (gradient (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p)
          (EuclideanSpace.single i 1) := by
            rw [EuclideanSpace.inner_single_right]
            simp
      _ = fderiv ℝ (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p))
          z.2.p (EuclideanSpace.single i 1) := inner_gradient_left]
  exact localHolderPartialZeroOutside φ z i hz

private theorem localHolderGradQZeroOutside {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport φ) : GKEK.gradQ φ z = 0 := by
  ext i
  unfold GKEK.gradQ
  change (gradient (fun q : GKEK.Pos d => φ (z.1, GKEK.Phase.mk q z.2.p)) z.2.q) i = 0
  let slice : GKEK.Pos d → ℝ := fun q => φ (z.1, GKEK.Phase.mk q z.2.p)
  have hpair : ContDiff ℝ ∞ (fun q : GKEK.Pos d => (q, z.2.p)) :=
    contDiff_id.prodMk contDiff_const
  have hphase : ContDiff ℝ ∞ (fun q : GKEK.Pos d => GKEK.Phase.mk q z.2.p) := by
    change ContDiff ℝ ∞ (fun q => WithLp.toLp 2 (q, z.2.p))
    exact WithLp.contDiff_toLp.comp hpair
  have hmap : Continuous (fun q : GKEK.Pos d => (z.1, GKEK.Phase.mk q z.2.p)) :=
    continuous_const.prodMk hphase.continuous
  have hslice : z.2.q ∉ tsupport slice := by
    intro hq
    have hpull : z.2.q ∈
        (fun q : GKEK.Pos d => (z.1, GKEK.Phase.mk q z.2.p)) ⁻¹' tsupport φ :=
      tsupport_comp_subset_preimage φ hmap hq
    have hmk : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
      apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
      apply Prod.ext
      · simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
          WithLp.equiv_apply, WithLp.ofLp_fst]
      · simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
          WithLp.equiv_apply, WithLp.ofLp_snd]
    exact hz (by simpa [hmk] using hpull)
  rw [show (gradient slice z.2.q) i =
      inner ℝ (gradient slice z.2.q) (EuclideanSpace.single i 1) by
        rw [EuclideanSpace.inner_single_right]
        simp]
  rw [inner_gradient_left, fderiv_of_notMem_tsupport ℝ hslice]
  simp

private theorem localHolderDTZeroOutside {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport φ) : GKEK.dT φ z = 0 := by
  let slice : ℝ → ℝ := fun t => φ (t, z.2)
  have hmap : Continuous (fun t : ℝ => (t, z.2)) := continuous_id.prodMk continuous_const
  have hslice : z.1 ∉ tsupport slice := by
    intro ht
    have hpull : z.1 ∈ (fun t : ℝ => (t, z.2)) ⁻¹' tsupport φ :=
      tsupport_comp_subset_preimage φ hmap ht
    exact hz (by simpa using hpull)
  change deriv slice z.1 = 0
  rw [deriv_of_notMem_tsupport hslice]

private theorem localHolderTransportZeroOutside {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport φ) : GKEK.kineticTransport φ z = 0 := by
  rw [GKEK.kineticTransport, localHolderDTZeroOutside φ z hz,
    localHolderGradQZeroOutside φ z hz]
  simp

private theorem localHolderSetIntegralRestrict
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {U V : Set α}
    (hU : MeasurableSet U) (hVU : V ⊆ U) (g : α → ℝ)
    (hg : ∀ x ∈ U \ V, g x = 0) :
    ∫ x in U, g x ∂μ = ∫ x in V, g x ∂μ :=
  setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU hVU hg

private theorem localHolderWeakGradientRestrict {d : ℕ}
    {U V : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) (f : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn U f G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn V f G := by
  rcases hG with ⟨_, hGmeas, hfLoc, hGLoc, htest⟩
  refine ⟨hV, hGmeas.mono_measure (Measure.restrict_mono_set volume hVU), ?_, ?_, ?_⟩
  · intro K hK hKV
    exact hfLoc K hK (hKV.trans hVU)
  · intro K hK hKV
    exact hGLoc K hK (hKV.trans hVU)
  · intro φ hφ hφV i
    have hφU : tsupport φ ⊆ U := hφV.trans hVU
    have heq := htest φ hφ hφU i
    have hleft := localHolderSetIntegralRestrict (μ := volume) hU.measurableSet hVU
      (fun z => f z * GKEK.spacetimeMomentumPartial φ i z) (by
        intro z hz
        have hzφ : z ∉ tsupport φ := fun hz' => hz.2 (hφV hz')
        rw [localHolderPartialZeroOutside φ z i hzφ, mul_zero])
    have hright := localHolderSetIntegralRestrict (μ := volume) hU.measurableSet hVU
      (fun z => G z i * φ z) (by
        intro z hz
        rw [localHolderTestZeroOutside φ z (fun hz' => hz.2 (hφV hz')), mul_zero])
    calc
      ∫ z in V, f z * GKEK.spacetimeMomentumPartial φ i z ∂volume =
          ∫ z in U, f z * GKEK.spacetimeMomentumPartial φ i z ∂volume := hleft.symm
      _ = -∫ z in U, G z i * φ z ∂volume := heq
      _ = -∫ z in V, G z i * φ z ∂volume := by rw [hright]

private theorem localHolderWeakSubsolutionRestrict {d : ℕ}
    {U V : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hsub : GKEK.WeakSubsolutionWithGradient U A B S f G) :
    GKEK.WeakSubsolutionWithGradient V A B S f G := by
  rcases hsub with ⟨hG, hineq⟩
  refine ⟨localHolderWeakGradientRestrict hU hV hVU f G hG, ?_⟩
  intro φ hφ hφV hφnonneg
  have hφU : tsupport φ ⊆ U := hφV.trans hVU
  have hineqU := hineq φ hφ hφU hφnonneg
  have htransport := localHolderSetIntegralRestrict (μ := volume) hU.measurableSet hVU
    (fun z => f z * GKEK.kineticTransport φ z) (by
      intro z hz
      have hzφ : z ∉ tsupport φ := fun hz' => hz.2 (hφV hz')
      rw [localHolderTransportZeroOutside φ z hzφ, mul_zero])
  have hdiffusion := localHolderSetIntegralRestrict (μ := volume) hU.measurableSet hVU
    (fun z => inner ℝ (A z (G z)) (GKEK.gradP φ z)) (by
      intro z hz
      rw [localHolderGradPZeroOutside φ z
        (fun hz' => hz.2 (hφV hz')), inner_zero_right])
  have hsource := localHolderSetIntegralRestrict (μ := volume) hU.measurableSet hVU
    (fun z => (inner ℝ (B z) (G z) + S z) * φ z) (by
      intro z hz
      rw [localHolderTestZeroOutside φ z (fun hz' => hz.2 (hφV hz')), mul_zero])
  calc
    -∫ z in V, f z * GKEK.kineticTransport φ z ∂volume =
        -∫ z in U, f z * GKEK.kineticTransport φ z ∂volume := by rw [htransport]
    _ ≤ -∫ z in U, inner ℝ (A z (G z)) (GKEK.gradP φ z) ∂volume +
        ∫ z in U, (inner ℝ (B z) (G z) + S z) * φ z ∂volume := hineqU
    _ = -∫ z in V, inner ℝ (A z (G z)) (GKEK.gradP φ z) ∂volume +
        ∫ z in V, (inner ℝ (B z) (G z) + S z) * φ z ∂volume := by
          rw [hdiffusion, hsource]


/-- Helper for the Hölder estimate on strict cylinder pairs, using the bounded drift and source
hypotheses : choose measurable globally bounded representatives of local `L∞` data while preserving
their values almost everywhere on the source cylinder. -/
private theorem rescaledInputsCoefficientExtensions {d : ℕ}
    (Q : Set (ℝ × GKEK.Phase d))
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (s : ℝ × GKEK.Phase d → ℝ)
    (hB : MemLp B ⊤ (volume.restrict Q))
    (hs : MemLp s ⊤ (volume.restrict Q))
    (M : ℝ) (hM : 0 ≤ M)
    (hBbound : ∀ᵐ z ∂volume.restrict Q, ‖B z‖ ≤ M) :
    ∃ B' s', Measurable B' ∧ Measurable s' ∧
      B =ᵐ[volume.restrict Q] B' ∧ s =ᵐ[volume.restrict Q] s' ∧
      (∀ z, ‖B' z‖ ≤ M) ∧
      GKEK.EssentiallyBoundedOn volume Set.univ s' := by
  let bRep := hB.aestronglyMeasurable.mk B
  let sRep := hs.aestronglyMeasurable.mk s
  let B' : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    if ‖bRep z‖ ≤ M then bRep z else 0
  let S' : ℝ × GKEK.Phase d → ℝ := fun z =>
    if ‖sRep z‖ ≤ (eLpNormEssSup s (volume.restrict Q)).toReal
      then sRep z else 0
  have hbRepMeas : Measurable bRep := hB.aestronglyMeasurable.measurable_mk
  have hsRepMeas : Measurable sRep := hs.aestronglyMeasurable.measurable_mk
  have hbRepEq : B =ᵐ[volume.restrict Q] bRep :=
    hB.aestronglyMeasurable.ae_eq_mk
  have hsRepEq : s =ᵐ[volume.restrict Q] sRep :=
    hs.aestronglyMeasurable.ae_eq_mk
  have hbSet : MeasurableSet {z | ‖bRep z‖ ≤ M} := by
    exact measurableSet_le (continuous_norm.measurable.comp hbRepMeas) measurable_const
  have hsSet : MeasurableSet
      {z | ‖sRep z‖ ≤ (eLpNormEssSup s (volume.restrict Q)).toReal} := by
    exact measurableSet_le (continuous_norm.measurable.comp hsRepMeas) measurable_const
  have hB'meas : Measurable B' := by
    dsimp [B']
    exact Measurable.ite hbSet hbRepMeas measurable_const
  have hS'meas : Measurable S' := by
    dsimp [S']
    exact Measurable.ite hsSet hsRepMeas measurable_const
  have hB'bound : ∀ z, ‖B' z‖ ≤ M := by
    intro z
    by_cases hz : ‖bRep z‖ ≤ M
    · simp [B', hz]
    · simp [B', hz, hM]
  have hSfinite : eLpNormEssSup s (volume.restrict Q) < ⊤ := by
    rw [← eLpNorm_exponent_top hs.aestronglyMeasurable]
    exact hs.eLpNorm_lt_top
  have hsRepBound : ∀ᵐ z ∂volume.restrict Q,
      ‖sRep z‖ ≤ (eLpNormEssSup s (volume.restrict Q)).toReal := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup (f := s) (μ := volume.restrict Q),
      hsRepEq] with z hz hrep
    have hz' := ENNReal.toReal_mono hSfinite.ne hz
    simpa [hrep] using hz'
  have hB'eq : B =ᵐ[volume.restrict Q] B' := by
    filter_upwards [hbRepEq, hBbound] with z hrep hbound
    have hbound' : ‖bRep z‖ ≤ M := by simpa [hrep] using hbound
    simp [B', hbound', hrep]
  have hS'eq : s =ᵐ[volume.restrict Q] S' := by
    filter_upwards [hsRepEq, hsRepBound] with z hrep hbound
    have hboundAbs : |sRep z| ≤
        (eLpNormEssSup s (volume.restrict Q)).toReal := by simpa using hbound
    calc
      s z = sRep z := hrep
      _ = S' z := by
        change sRep z =
          (if ‖sRep z‖ ≤ (eLpNormEssSup s (volume.restrict Q)).toReal
            then sRep z else 0)
        simp [hboundAbs]
  have hS'bound : ∀ z, ‖S' z‖ ≤ (eLpNormEssSup s (volume.restrict Q)).toReal := by
    intro z
    by_cases hz : ‖sRep z‖ ≤ (eLpNormEssSup s (volume.restrict Q)).toReal
    · change ‖if ‖sRep z‖ ≤ (eLpNormEssSup s (volume.restrict Q)).toReal
          then sRep z else 0‖ ≤ _
      split_ifs
      simp_all
    · have hK : 0 ≤ (eLpNormEssSup s (volume.restrict Q)).toReal := ENNReal.toReal_nonneg
      change ‖if ‖sRep z‖ ≤ (eLpNormEssSup s (volume.restrict Q)).toReal
          then sRep z else 0‖ ≤ _
      split_ifs
      simp_all
  have hS'ess : eLpNormEssSup S' volume < ⊤ :=
    eLpNormEssSup_lt_top_of_ae_bound (ae_of_all volume hS'bound)
  have hS'top : MemLp S' ⊤ volume := by
    rw [MemLp, eLpNorm_exponent_top hS'meas.aestronglyMeasurable]
    exact hS'ess
  exact ⟨B', S', hB'meas, hS'meas, hB'eq, hS'eq, hB'bound,
    by simpa [GKEK.EssentiallyBoundedOn] using hS'top⟩

private theorem rescaledInputsUnitCylinderBounded {d : ℕ} :
    Bornology.IsBounded
      (GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)) := by
  have hball : Bornology.IsBounded
      (Metric.closedBall (0 : ℝ × GKEK.Phase d) 3) := Metric.isBounded_closedBall
  apply hball.subset
  intro z hz
  simp only [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
    GKEK.Phase.mk, Set.mem_ofPred_eq] at hz
  rcases hz with ⟨ht, htop, hq, hp⟩
  have hq' : ‖z.2.q‖ ≤ (1 : ℝ) ^ 3 := by
    simpa [GKEK.Phase.q] using hq.le
  have hp' : ‖z.2.p‖ ≤ (1 : ℝ) := by
    simpa [GKEK.Phase.p] using hp.le
  change dist z (0 : ℝ × GKEK.Phase d) ≤ 3
  rw [dist_zero_right]
  change ‖z‖ ≤ 3
  rw [norm_prod_le_iff]
  constructor
  · change |z.1| ≤ 3
    rw [abs_le]
    constructor <;> linarith
  · have hadd : GKEK.Phase.mk z.2.q 0 + GKEK.Phase.mk 0 z.2.p =
        GKEK.Phase.mk z.2.q z.2.p := by
      change WithLp.toLp 2 (z.2.q, 0) + WithLp.toLp 2 (0, z.2.p) =
        WithLp.toLp 2 (z.2.q, z.2.p)
      rw [← WithLp.toLp_add]
      congr 1
      ext <;> simp
    have hphase : z.2 = GKEK.Phase.mk z.2.q 0 + GKEK.Phase.mk 0 z.2.p := by
      rw [hadd]
      change z.2 = WithLp.toLp 2 (WithLp.ofLp z.2)
      exact (WithLp.toLp_ofLp 2 z.2).symm
    rw [hphase]
    calc
      ‖GKEK.Phase.mk z.2.q 0 + GKEK.Phase.mk 0 z.2.p‖ ≤
          ‖GKEK.Phase.mk z.2.q 0‖ + ‖GKEK.Phase.mk 0 z.2.p‖ := norm_add_le _ _
      _ = ‖z.2.q‖ + ‖z.2.p‖ := by simp [GKEK.Phase.mk]
      _ ≤ 3 := by norm_num at hq' hp' ⊢; linarith

/-- Helper for the Hölder estimate on strict cylinder pairs, : local boundedness of the solution and
square integrability of its weak momentum gradient imply the cylinder `H` hypothesis required by
Theorem B. -/
private theorem rescaledInputsCylinderH {d : ℕ}
    (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) (γ ε : ℝ)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (s f : ℝ × GKEK.Phase d → ℝ)
    (hlocal : GKEK.IsKineticCylinderLocalWeakSolution r hr z₀ γ ε B s f) :
    GKEK.IsKineticCylinderH r hr z₀ f := by
  rcases hlocal with ⟨G, hEq, hfBound, hGmem, _hBBound, _hsBound⟩
  rcases hEq with ⟨hGrad, _hDrift, _hSource, _hTest⟩
  have hunit : volume
      (GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)) < ⊤ :=
    rescaledInputsUnitCylinderBounded.measure_lt_top
  have hQfinite : volume (GKEK.kineticCylinder r hr z₀) < ⊤ := by
    rw [(GKEK.Internal.Regularity.cylinders r hr z₀).2.2.2]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hunit
  set_option linter.style.haveILetI false in
  letI instRegularityLocalHolderRescaledInputsCylinderFinite :
      IsFiniteMeasure (volume.restrict (GKEK.kineticCylinder r hr z₀)) :=
    (isFiniteMeasure_restrict).2 hQfinite.ne
  have hfTop : MemLp f ⊤ (volume.restrict (GKEK.kineticCylinder r hr z₀)) := by
    simpa [GKEK.EssentiallyBoundedOn] using hfBound
  have hfTwo : MemLp f 2 (volume.restrict (GKEK.kineticCylinder r hr z₀)) :=
    hfTop.mono_exponent (by norm_num)
  exact ⟨G, hfTwo, hGmem, hGrad⟩

private theorem rescaledInputsCoefficientClass {d : ℕ} (lam Λ : ℝ)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (S : ℝ × GKEK.Phase d → ℝ)
    (hlam : 0 < lam) (hlamΛ : lam ≤ Λ)
    (hBmeas : Measurable B) (hSmeas : Measurable S)
    (hBbound : ∀ z, ‖B z‖ ≤ Λ)
    (hSbound : GKEK.EssentiallyBoundedOn volume Set.univ S) :
    GKEK.Internal.Regularity.CoefficientClass lam Λ
      (fun _ => lam • ContinuousLinearMap.id ℝ (GKEK.Pos d)) B S := by
  refine ⟨hlam, hlamΛ, measurable_const, hBmeas, hSmeas, ?_, hSbound⟩
  filter_upwards with z
  refine ⟨?_, ⟨?_, hBbound z⟩⟩
  · intro ξ η
    simp [inner_smul_left, inner_smul_right]
  · intro ξ
    have hinner : inner ℝ ((lam • ContinuousLinearMap.id ℝ (GKEK.Pos d)) ξ) ξ =
        lam * ‖ξ‖ ^ 2 := by
      simp [ContinuousLinearMap.id_apply, inner_smul_left]
    rw [hinner]
    exact ⟨le_rfl, mul_le_mul_of_nonneg_right hlamΛ (sq_nonneg ‖ξ‖)⟩

private theorem rescaledInputsCoefficientClassNeg {d : ℕ} {lam Λ : ℝ}
    {A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d}
    {B : ℝ × GKEK.Phase d → GKEK.Pos d}
    {S : ℝ × GKEK.Phase d → ℝ}
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S) :
    GKEK.Internal.Regularity.CoefficientClass lam Λ A B (fun z => -S z) := by
  rcases hcoef with ⟨hlam, hlamΛ, hA, hB, hS, hbounds, hSBound⟩
  have hStop : MemLp S ⊤ volume := by
    simpa [GKEK.EssentiallyBoundedOn] using hSBound
  have hSneg : GKEK.EssentiallyBoundedOn volume Set.univ (fun z => -S z) := by
    have hneg : MemLp (-S) ⊤ volume := hStop.neg
    change MemLp (fun z => -S z) ⊤ (volume.restrict Set.univ)
    rw [Measure.restrict_univ]
    convert hneg using 1
  exact ⟨hlam, hlamΛ, hA, hB, hS.neg, hbounds, hSneg⟩

private def localHolderMap {d : ℕ} (h : ℝ) (hh : 0 < h)
    (a : ℝ × GKEK.Phase d) : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d :=
  fun z => GKEK.kolmogorovMul a (GKEK.kineticDilation h hh z)

private theorem localHolderDilationComp {d : ℕ} (h : ℝ) (hh : 0 < h)
    (z : ℝ × GKEK.Phase d) :
    GKEK.kineticDilation h hh
      (GKEK.kineticDilation 2 (by norm_num) z) =
    GKEK.kineticDilation (2 * h) (by positivity) z := by
  ext
  · simp only [GKEK.kineticDilation]
    ring
  · apply WithLp.ofLp_injective 2
    simp only [GKEK.kineticDilation, GKEK.Phase.mk, GKEK.Phase.q,
      GKEK.Phase.p, WithLp.ofLp_toLp]
    apply Prod.ext
    · change h ^ 3 • (2 ^ 3 • WithLp.fst z.2) = (2 * h) ^ 3 • WithLp.fst z.2
      rw [smul_smul]
      congr 1
      ring
    · change h • (2 • WithLp.snd z.2) = (2 * h) • WithLp.snd z.2
      rw [smul_smul]
      congr 1
      ring

private theorem localHolderChartImage {d : ℕ} (h : ℝ) (hh : 0 < h)
    (a : ℝ × GKEK.Phase d) :
    GKEK.kineticCylinder (2 * h) (by positivity) a =
      localHolderMap h hh a ''
        GKEK.kineticCylinder (d := d) 2 (by norm_num)
          (0, GKEK.Phase.mk 0 0) := by
  let zero : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 0)
  let Q₁ : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 1 (by norm_num) zero
  let Q₂ : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 2 (by norm_num) zero
  have hzero : GKEK.kolmogorovLeftTranslate zero = id := by
    funext z
    apply Prod.ext
    · simp [zero, GKEK.kolmogorovLeftTranslate, GKEK.kolmogorovMul]
    · apply WithLp.ofLp_injective 2
      simp only [GKEK.kolmogorovLeftTranslate, GKEK.kolmogorovMul, zero,
        GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, zero_add, add_zero, smul_zero]
      exact Prod.eta z.2.ofLp
  have hunit := (GKEK.Internal.Regularity.cylinders (d := d) 2 (by norm_num) zero).2.2.1
  have hunit' : Q₂ = GKEK.kineticDilation 2 (by norm_num) '' Q₁ := by
    simpa [Q₁, Q₂, hzero] using hunit
  have houter := (GKEK.Internal.Regularity.cylinders (d := d) (2 * h)
    (by positivity) a).2.2.1
  have hcomp : ∀ z, localHolderMap h hh a
      (GKEK.kineticDilation 2 (by norm_num) z) =
        GKEK.kolmogorovLeftTranslate a
          (GKEK.kineticDilation (2 * h) (by positivity) z) := by
    intro z
    simp only [localHolderMap, GKEK.kolmogorovLeftTranslate]
    rw [localHolderDilationComp h hh z]
  calc
    GKEK.kineticCylinder (2 * h) (by positivity) a =
        GKEK.kolmogorovLeftTranslate a ''
          (GKEK.kineticDilation (2 * h) (by positivity) '' Q₁) := houter
    _ = (fun z => GKEK.kolmogorovLeftTranslate a
          (GKEK.kineticDilation (2 * h) (by positivity) z)) '' Q₁ :=
            Set.image_image _ _ _
    _ = localHolderMap h hh a '' Q₂ := by
          rw [hunit', Set.image_image]
          apply Set.image_congr
          intro z hz
          exact (hcomp z).symm

private theorem localHolderOpenCylinderIsOpen {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) :
    IsOpen (GKEK.kineticOpenCylinder r hr z₀) := by
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Continuous (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.fst z.2)
    exact (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.snd z.2)
    exact (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have htime : Continuous (fun z : ℝ × GKEK.Phase d => z.1 - z₀.1) :=
    continuous_fst.sub continuous_const
  have hqbase : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q - z₀.2.q) :=
    hq.sub continuous_const
  have hqshear : Continuous (fun z : ℝ × GKEK.Phase d =>
      z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p) := by
    exact hqbase.sub (htime.smul continuous_const)
  have hpmom : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p - z₀.2.p) :=
    hp.sub continuous_const
  simp only [GKEK.kineticOpenCylinder, Set.ofPred_and]
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt (continuous_norm.comp hqshear) continuous_const).inter
        (isOpen_lt (continuous_norm.comp hpmom) continuous_const)))

private theorem localHolderCylinderMeasurableSet {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) :
    MeasurableSet (GKEK.kineticCylinder r hr z₀) := by
  simp only [GKEK.kineticCylinder, Set.ofPred_and]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt (by fun_prop [GKEK.Phase.q]) measurable_const).inter
        (measurableSet_lt (by fun_prop [GKEK.Phase.p]) measurable_const)))


private theorem localHolderOpenCylinderSubsetClosed {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) :
    GKEK.kineticOpenCylinder r hr z₀ ⊆ GKEK.kineticCylinder r hr z₀ := by
  intro z hz
  simp only [GKEK.kineticOpenCylinder, GKEK.kineticCylinder,
    Set.mem_ofPred_eq] at hz ⊢
  rcases hz with ⟨ht, htop, hq, hp⟩
  exact ⟨ht, le_of_lt htop, hq, hp⟩


private theorem rescaledInputsOpenChartSubset {d : ℕ} (r h : ℝ)
    (hr : 0 < r) (hh : 0 < h) (z₀ a : ℝ × GKEK.Phase d)
    (hchart : GKEK.kineticCylinder (2 * h) (by positivity) a ⊆
      GKEK.kineticCylinder r hr z₀) :
    ∀ z ∈ GKEK.kineticOpenCylinder (d := d) 2 (by norm_num)
        (0, GKEK.Phase.mk 0 0),
      localHolderMap h hh a z ∈ GKEK.kineticOpenCylinder r hr z₀ := by
  intro z hz
  have hzClosed : z ∈ GKEK.kineticCylinder (d := d) 2 (by norm_num)
      (0, GKEK.Phase.mk 0 0) := by
    simp only [GKEK.kineticCylinder, GKEK.kineticOpenCylinder,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, Set.mem_ofPred_eq] at hz ⊢
    rcases hz with ⟨ht, htop, hq, hp⟩
    exact ⟨ht, le_of_lt htop, hq, hp⟩
  have himage : localHolderMap h hh a z ∈
      GKEK.kineticCylinder (2 * h) (by positivity) a := by
    rw [localHolderChartImage h hh a]
    exact ⟨z, hzClosed, rfl⟩
  have hclosed := hchart himage
  have haChart : a ∈ GKEK.kineticCylinder (2 * h) (by positivity) a := by
    simp only [GKEK.kineticCylinder, Set.mem_ofPred_eq]
    constructor
    · nlinarith [sq_pos_of_pos hh]
    · refine ⟨le_rfl, ?_, ?_⟩ <;> simp [hh]
  have haOuter := hchart haChart
  simp only [GKEK.kineticCylinder, GKEK.kineticOpenCylinder,
    Set.mem_ofPred_eq] at hclosed haOuter ⊢
  rcases hclosed with ⟨hbottom, htop, hq, hp⟩
  rcases haOuter with ⟨_, haTop, _, _⟩
  refine ⟨hbottom, ?_, hq, hp⟩
  have htimeMap : (localHolderMap h hh a z).1 = a.1 + h ^ 2 * z.1 := by
    simp [localHolderMap, GKEK.kolmogorovMul, GKEK.kineticDilation]
  rw [htimeMap]
  have hzTop : z.1 < 0 := by
    simpa [GKEK.kineticOpenCylinder, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p] using hz.2.1
  have hshift : h ^ 2 * z.1 < 0 := mul_neg_of_pos_of_neg (sq_pos_of_pos hh) hzTop
  linarith

/-- A step in the proof of the Hölder estimate on strict cylinder pairs, using the local-holder
argument and the kinetic pullback: a contained chart rescales the local solution to a fixed-cylinder
weak solution and controls its input norm. -/
theorem localHolderRescaledInputs {d : ℕ}
    (r h γ ε M_B : ℝ) (hr : 0 < r) (hh : 0 < h) (hh₁ : h ≤ 1)
    (hdiff : 0 < γ * ε) (hMB : 0 ≤ M_B)
    (z₀ a : ℝ × GKEK.Phase d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (s f : ℝ × GKEK.Phase d → ℝ)
    (hlocal : GKEK.IsKineticCylinderLocalWeakSolution r hr z₀ γ ε B s f)
    (hB : ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r hr z₀),
      ‖B z‖ ≤ M_B)
    (hchart : GKEK.kineticCylinder (2 * h) (by positivity) a ⊆
      GKEK.kineticCylinder r hr z₀) :
    let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
      GKEK.kolmogorovMul a (GKEK.kineticDilation h hh z)
    let u : ℝ × GKEK.Phase d → ℝ := fun z => f (Φ z)
    let A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d :=
      fun _ => (γ * ε) • ContinuousLinearMap.id ℝ (GKEK.Pos d)
    let Q₂ := GKEK.kineticCylinder (d := d) 2 (by norm_num)
      (0, GKEK.Phase.mk 0 0)
    let Q := GKEK.kineticCylinder r hr z₀
    ∃ (B' : ℝ × GKEK.Phase d → GKEK.Pos d)
      (S' : ℝ × GKEK.Phase d → ℝ),
      GKEK.Internal.Regularity.CoefficientClass (γ * ε) (max (γ * ε) M_B)
        A B' S' ∧
      GKEK.IsWeakSolution
        (GKEK.kineticOpenCylinder (d := d) 2 (by norm_num)
          (0, GKEK.Phase.mk 0 0)) A B' S' u ∧
      GKEK.IsKineticCylinderH (d := d) 2 (by norm_num)
        (0, GKEK.Phase.mk 0 0) u ∧
      (eLpNorm u 2 (volume.restrict Q₂)).toReal +
        (eLpNorm S' ⊤ (volume.restrict Q₂)).toReal ≤
          h ^ (-(2 * (d : ℝ) + 1)) *
            ((eLpNorm f 2 (volume.restrict Q)).toReal +
              (eLpNorm s ⊤ (volume.restrict Q)).toReal) := by
  classical
  dsimp only
  let Q := GKEK.kineticCylinder r hr z₀
  let U := GKEK.kineticOpenCylinder r hr z₀
  let Q₂ := GKEK.kineticCylinder (d := d) 2 (by norm_num)
    (0, GKEK.Phase.mk 0 0)
  let U₂ := GKEK.kineticOpenCylinder (d := d) 2 (by norm_num)
    (0, GKEK.Phase.mk 0 0)
  let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := localHolderMap h hh a
  let lam : ℝ := γ * ε
  let Λ : ℝ := max lam M_B
  let A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d :=
    fun _ => lam • ContinuousLinearMap.id ℝ (GKEK.Pos d)
  have hlam : 0 < lam := by dsimp [lam]; exact hdiff
  have hlamΛ : lam ≤ Λ := le_max_left _ _
  have hΛ : 0 ≤ Λ := le_trans (le_of_lt hlam) (le_max_left _ _)
  have hhΛ : h * Λ ≤ Λ := by
    calc
      h * Λ ≤ 1 * Λ := mul_le_mul_of_nonneg_right hh₁ hΛ
      _ = Λ := one_mul _
  have hmax : max Λ (h * Λ) = Λ := max_eq_left hhΛ
  have hUopen : IsOpen U := localHolderOpenCylinderIsOpen r hr z₀
  have hU₂open : IsOpen U₂ := localHolderOpenCylinderIsOpen 2 (by norm_num)
    (0, GKEK.Phase.mk 0 0)
  have hQmeas : MeasurableSet Q := localHolderCylinderMeasurableSet r hr z₀
  have hQ₂meas : MeasurableSet Q₂ := localHolderCylinderMeasurableSet
    2 (by norm_num) (0, GKEK.Phase.mk 0 0)
  have hPhysicalH := rescaledInputsCylinderH r hr z₀ γ ε B s f hlocal
  rcases hlocal with ⟨G, hEq, hfBound, hGmem, hBmem, hsBound⟩
  change MemLp B ⊤ (volume.restrict Q) at hBmem
  change MemLp s ⊤ (volume.restrict Q) at hsBound
  obtain ⟨B₀, S₀, hB₀meas, hS₀meas, hB₀aeQ, hS₀aeQ,
      hB₀bound, hS₀bound⟩ :=
    rescaledInputsCoefficientExtensions Q B s hBmem hsBound M_B hMB hB
  have hUsubQ : U ⊆ Q := localHolderOpenCylinderSubsetClosed r hr z₀
  have hB₀aeU : B =ᵐ[volume.restrict U] B₀ :=
    MeasureTheory.ae_mono (Measure.restrict_mono hUsubQ le_rfl) hB₀aeQ
  have hS₀aeU : s =ᵐ[volume.restrict U] S₀ :=
    MeasureTheory.ae_mono (Measure.restrict_mono hUsubQ le_rfl) hS₀aeQ
  have hEq' := rescaledInputsEquationCongrCoefficients U γ ε B B₀ s S₀ f G
    hB₀aeU hS₀aeU hEq
  have hWeak := rescaledInputsEquationToWeakSolution U γ ε B₀ S₀ f G hEq'
  have hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B₀ S₀ := by
    apply rescaledInputsCoefficientClass lam Λ B₀ S₀ hlam hlamΛ hB₀meas hS₀meas
    · intro z
      exact le_trans (hB₀bound z) (le_max_right _ _)
    · exact hS₀bound
  rcases hPhysicalH with ⟨_, hfPhysical, _, _⟩
  have hfHspace : f ∈ GKEK.HSpace U := by
    change GKEK.MomentumSobolevSpacetimeOn U f
    exact ⟨G, hEq.1⟩
  have hweakClasses := weakClasses U hUopen lam Λ A B₀ S₀ hcoef
  have hWeakNeg := (hweakClasses.2.1 f hfHspace).mp hWeak.2
  have hcoefNeg := rescaledInputsCoefficientClassNeg hcoef
  have hΦcont : Continuous Φ := by
    change Continuous (fun z => GKEK.kolmogorovMul a
      (GKEK.kineticDilation h hh z))
    fun_prop [GKEK.kolmogorovMul, GKEK.kineticDilation,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  let Uρ := Φ ⁻¹' U
  have hUρopen : IsOpen Uρ := hUopen.preimage hΦcont
  have hU₂subset : U₂ ⊆ Uρ := by
    intro z hz
    exact (rescaledInputsOpenChartSubset r h hr hh z₀ a hchart z hz)
  have hsubρ : ∃ Gρ, GKEK.WeakSubsolutionWithGradient Uρ
      (fun z => A (Φ z)) (fun z => h • B₀ (Φ z))
      (fun z => h ^ 2 * S₀ (Φ z)) (fun z => f (Φ z)) Gρ := by
    rcases hWeak.1 with ⟨G₀, hsub⟩
    exact ⟨fun z => h • G₀ (Φ z),
      pullbackWeakSubsolutionOn h hh a U lam Λ A B₀ S₀ f hcoef G₀ hsub⟩
  have hsub₂ : GKEK.IsWeakSubsolution U₂ (fun z => A (Φ z))
      (fun z => h • B₀ (Φ z)) (fun z => h ^ 2 * S₀ (Φ z))
      (fun z => f (Φ z)) := by
    rcases hsubρ with ⟨Gρ, hsubρ⟩
    exact ⟨Gρ, localHolderWeakSubsolutionRestrict hUρopen hU₂open
      hU₂subset (fun z => A (Φ z)) (fun z => h • B₀ (Φ z))
      (fun z => h ^ 2 * S₀ (Φ z)) (fun z => f (Φ z)) Gρ hsubρ⟩
  have hsubNegρ : ∃ Gρ, GKEK.WeakSubsolutionWithGradient Uρ
      (fun z => A (Φ z)) (fun z => h • B₀ (Φ z))
      (fun z => h ^ 2 * (-S₀ (Φ z))) (fun z => -(f (Φ z))) Gρ := by
    rcases hWeakNeg with ⟨G₀, hsub⟩
    exact ⟨fun z => h • G₀ (Φ z),
      pullbackWeakSubsolutionOn h hh a U lam Λ A B₀ (fun z => -S₀ z)
        (fun z => -f z) hcoefNeg G₀ hsub⟩
  have hcoeffNormNeg : (fun z => h ^ 2 * (-S₀ (Φ z))) =
      fun z => -(h ^ 2 * S₀ (Φ z)) := by
    funext z
    ring
  have hsubNeg₂ : GKEK.IsWeakSubsolution U₂ (fun z => A (Φ z))
      (fun z => h • B₀ (Φ z)) (fun z => h ^ 2 * (-S₀ (Φ z)))
      (fun z => -(f (Φ z))) := by
    rcases hsubNegρ with ⟨Gρ, hsubρ⟩
    exact ⟨Gρ, localHolderWeakSubsolutionRestrict hUρopen hU₂open
      hU₂subset (fun z => A (Φ z)) (fun z => h • B₀ (Φ z))
      (fun z => h ^ 2 * (-S₀ (Φ z))) (fun z => -(f (Φ z))) Gρ hsubρ⟩
  have hmapVolEq : Measure.map Φ volume =
      ENNReal.ofReal (h⁻¹ ^ (4 * d + 2)) • volume := by
    change Measure.map (fun z => GKEK.kolmogorovMul a
      (GKEK.kineticDilation h hh z)) volume = _
    exact pullbackMapVolume h hh a
  have hfglobal : MemLp (Q.indicator f) 2 volume :=
    (memLp_indicator_iff_restrict hQmeas.nullMeasurableSet).2 hfPhysical
  have hfmap : MemLp (Q.indicator f) 2 (Measure.map Φ volume) := by
    rw [hmapVolEq]
    exact hfglobal.smul_measure (by finiteness)
  have hfcomp : MemLp (fun z => Q.indicator f (Φ z)) 2 volume :=
    hfmap.comp_of_map hΦcont.measurable.aemeasurable
  have hf₂' : MemLp (fun z => Q.indicator f (Φ z)) 2 (volume.restrict Q₂) :=
    hfcomp.restrict Q₂
  have hfAgree : (fun z => Q.indicator f (Φ z)) =ᵐ[volume.restrict Q₂]
      (fun z => f (Φ z)) := by
    filter_upwards [ae_restrict_mem hQ₂meas] with z hz
    have hΦQ : Φ z ∈ Q := by
      exact hchart ((by
        rw [localHolderChartImage h hh a]
        exact ⟨z, hz, rfl⟩))
    simp [Set.indicator_of_mem, hΦQ]
  have hf₂ : MemLp (fun z => f (Φ z)) 2 (volume.restrict Q₂) :=
    hf₂'.congr_eNorm (hf₂'.aestronglyMeasurable.congr hfAgree) (by
      filter_upwards [hfAgree] with z hz
      simp [hz])
  have hGglobal : MemLp (Q.indicator G) 2 volume :=
    (memLp_indicator_iff_restrict hQmeas.nullMeasurableSet).2 hGmem
  have hGmap : MemLp (Q.indicator G) 2 (Measure.map Φ volume) := by
    rw [hmapVolEq]
    exact hGglobal.smul_measure (by finiteness)
  have hGcomp : MemLp (fun z => Q.indicator G (Φ z)) 2 volume :=
    hGmap.comp_of_map hΦcont.measurable.aemeasurable
  have hG₂' : MemLp (fun z => Q.indicator G (Φ z)) 2 (volume.restrict Q₂) :=
    hGcomp.restrict Q₂
  have hGAgree : (fun z => Q.indicator G (Φ z)) =ᵐ[volume.restrict Q₂]
      (fun z => G (Φ z)) := by
    filter_upwards [ae_restrict_mem hQ₂meas] with z hz
    have hΦQ : Φ z ∈ Q := by
      exact hchart ((by
        rw [localHolderChartImage h hh a]
        exact ⟨z, hz, rfl⟩))
    simp [Set.indicator_of_mem, hΦQ]
  have hG₂ : MemLp (fun z => G (Φ z)) 2 (volume.restrict Q₂) :=
    hG₂'.congr_eNorm (hG₂'.aestronglyMeasurable.congr hGAgree) (by
      filter_upwards [hGAgree] with z hz
      simp [hz])
  have hGscaled₂ : MemLp (fun z => h • G (Φ z)) 2
      (volume.restrict Q₂) := hG₂.const_smul h
  have hGradρ := pullbackWeakMomentumGradientOn h hh a U f G hEq.1
  have hGradρ₂ : GKEK.HasWeakMomentumGradientSpacetimeOn U₂
      (fun z => f (Φ z)) (fun z => h • G (Φ z)) := by
    exact localHolderWeakGradientRestrict hUρopen hU₂open hU₂subset
      (fun z => f (Φ z)) (fun z => h • G (Φ z)) (by
        simpa [Uρ, U, U₂, Φ, localHolderMap, GKEK.kineticOpenCylinder,
          GKEK.kineticDilation] using hGradρ)
  have hHρ : GKEK.IsKineticCylinderH (d := d) 2 (by norm_num)
      (0, GKEK.Phase.mk 0 0) (fun z => f (Φ z)) :=
    ⟨fun z => h • G (Φ z), hf₂, hGscaled₂, hGradρ₂⟩
  have hcoefρ := pullbackCoefficientClass lam Λ h hh a A B₀ S₀ hcoef
  have hcoefρ' : GKEK.Internal.Regularity.CoefficientClass lam
      (max Λ (h * Λ)) (fun z => A (Φ z))
      (fun z => h • B₀ (Φ z)) (fun z => h ^ 2 * S₀ (Φ z)) := by
    simpa [Φ, localHolderMap] using hcoefρ
  have hcoefScaled : GKEK.Internal.Regularity.CoefficientClass lam Λ
      (fun _ => lam • ContinuousLinearMap.id ℝ (GKEK.Pos d))
      (fun z => h • B₀ (Φ z)) (fun z => h ^ 2 * S₀ (Φ z)) := by
    simpa [A, lam, hmax] using hcoefρ'
  have hcoefNegρ := pullbackCoefficientClass lam Λ h hh a A B₀
    (fun z => -S₀ z) hcoefNeg
  have hcoefNegρ' : GKEK.Internal.Regularity.CoefficientClass lam
      (max Λ (h * Λ)) (fun z => A (Φ z))
      (fun z => h • B₀ (Φ z)) (fun z => h ^ 2 * (-S₀ (Φ z))) := by
    simpa [Φ, localHolderMap] using hcoefNegρ
  have hcoefNegScaled : GKEK.Internal.Regularity.CoefficientClass lam Λ
      (fun _ => lam • ContinuousLinearMap.id ℝ (GKEK.Pos d))
      (fun z => h • B₀ (Φ z)) (fun z => -(h ^ 2 * S₀ (Φ z))) := by
    simpa [A, lam, hmax, hcoeffNormNeg] using hcoefNegρ'
  let Bρ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => h • B₀ (Φ z)
  let Sρ : ℝ × GKEK.Phase d → ℝ := fun z => h ^ 2 * S₀ (Φ z)
  have hweakNorm := weakClasses U₂ hU₂open lam Λ
    (fun _ => lam • ContinuousLinearMap.id ℝ (GKEK.Pos d)) Bρ Sρ hcoefScaled
  have hHspaceρ : (fun z => f (Φ z)) ∈ GKEK.HSpace U₂ := by
    change GKEK.MomentumSobolevSpacetimeOn U₂ (fun z => f (Φ z))
    exact ⟨fun z => h • G (Φ z), hGradρ₂⟩
  have hsuper₂ : GKEK.IsWeakSupersolution U₂
      (fun _ => lam • ContinuousLinearMap.id ℝ (GKEK.Pos d)) Bρ Sρ
      (fun z => f (Φ z)) := by
    apply (hweakNorm.2.1 (fun z => f (Φ z)) hHspaceρ).mpr
    simpa [Sρ, hcoeffNormNeg] using hsubNeg₂
  have hweak₂ : GKEK.IsWeakSolution U₂
      (fun _ => lam • ContinuousLinearMap.id ℝ (GKEK.Pos d)) Bρ Sρ
      (fun z => f (Φ z)) := by
    exact (hweakNorm.2.2 (fun z => f (Φ z)) hHspaceρ).mpr
      ⟨hsub₂, hsuper₂⟩
  have hFpull := pullbackL2Norm h hh a Q hQmeas f hfPhysical
  have hFpreMem : MemLp (fun z => f (Φ z)) 2
      (volume.restrict (Φ ⁻¹' Q)) := by
    have hFglobal : MemLp (Q.indicator f) 2 volume :=
      (memLp_indicator_iff_restrict hQmeas.nullMeasurableSet).2 hfPhysical
    have hFmap : MemLp (Q.indicator f) 2 (Measure.map Φ volume) := by
      rw [hmapVolEq]
      exact hFglobal.smul_measure (by finiteness)
    have hFcomp : MemLp (fun z => Q.indicator f (Φ z)) 2 volume :=
      hFmap.comp_of_map hΦcont.measurable.aemeasurable
    have hFpreIndicator : MemLp (fun z => Q.indicator f (Φ z)) 2
        (volume.restrict (Φ ⁻¹' Q)) := hFcomp.restrict (Φ ⁻¹' Q)
    have hPremeas : MeasurableSet (Φ ⁻¹' Q) := hΦcont.measurable hQmeas
    have hFpreAgree : (fun z => Q.indicator f (Φ z)) =ᵐ[
        volume.restrict (Φ ⁻¹' Q)] (fun z => f (Φ z)) := by
      filter_upwards [ae_restrict_mem hPremeas] with z hz
      have hzQ : Φ z ∈ Q := by change z ∈ Φ ⁻¹' Q at hz; exact hz
      simp [Set.indicator_of_mem, hzQ]
    exact (memLp_congr_ae hFpreAgree).1 hFpreIndicator
  have hQpre : Q₂ ⊆ Φ ⁻¹' Q := by
    intro z hz
    have hΦQ : Φ z ∈ Q := by
      exact hchart ((by
        rw [localHolderChartImage h hh a]
        exact ⟨z, hz, rfl⟩))
    exact hΦQ
  have hFrestrict : eLpNorm (fun z => f (Φ z)) 2 (volume.restrict Q₂) ≤
      eLpNorm (fun z => f (Φ z)) 2 (volume.restrict (Φ ⁻¹' Q)) :=
    eLpNorm_mono_measure _ (Measure.restrict_mono hQpre le_rfl)
  have hFnorm :
      (eLpNorm (fun z => f (Φ z)) 2 (volume.restrict Q₂)).toReal ≤
        h ^ (-(2 * (d : ℝ) + 1)) *
          (eLpNorm f 2 (volume.restrict Q)).toReal := by
    calc
      _ ≤ (eLpNorm (fun z => f (Φ z)) 2
          (volume.restrict (Φ ⁻¹' Q))).toReal :=
            ENNReal.toReal_mono hFpreMem.eLpNorm_lt_top.ne hFrestrict
      _ = _ := hFpull
  rcases hcoef with ⟨_, _, _, _, _, _, hSglobal⟩
  change MemLp S₀ ⊤ (volume.restrict Set.univ) at hSglobal
  have hSglobal' : MemLp S₀ ⊤ volume := by
    simpa only [Measure.restrict_univ] using hSglobal
  have hSpull := pullbackScaledTopNorm h hh a Q hQmeas S₀ hSglobal'
  have hSpreMem := hSpull.2.1
  have hSrestrict : eLpNorm (fun z => h ^ 2 * S₀ (Φ z)) ⊤
      (volume.restrict Q₂) ≤ eLpNorm (fun z => h ^ 2 * S₀ (Φ z)) ⊤
        (volume.restrict (Φ ⁻¹' Q)) :=
    eLpNorm_mono_measure _ (Measure.restrict_mono hQpre le_rfl)
  have hSaeNorm : eLpNorm S₀ ⊤ (volume.restrict Q) =
      eLpNorm s ⊤ (volume.restrict Q) := eLpNorm_congr_ae hS₀aeQ.symm
  have hSnorm :
      (eLpNorm (fun z => h ^ 2 * S₀ (Φ z)) ⊤
        (volume.restrict Q₂)).toReal ≤ h ^ 2 *
          (eLpNorm s ⊤ (volume.restrict Q)).toReal := by
    calc
      _ ≤ (eLpNorm (fun z => h ^ 2 * S₀ (Φ z)) ⊤
          (volume.restrict (Φ ⁻¹' Q))).toReal :=
            ENNReal.toReal_mono hSpreMem.eLpNorm_lt_top.ne hSrestrict
      _ = h ^ 2 * (eLpNorm S₀ ⊤ (volume.restrict Q)).toReal := hSpull.2.2
      _ = _ := by rw [hSaeNorm]
  let fac : ℝ := h ^ (-(2 * (d : ℝ) + 1))
  have hfac : 1 ≤ fac := by
    dsimp [fac]
    have hdreal : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
    have hexp : -(2 * (d : ℝ) + 1) ≤ 0 := by nlinarith
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh hh₁ hexp
  have hhSq : h ^ 2 ≤ 1 := by nlinarith
  have hFfac :
      (eLpNorm (fun z => f (Φ z)) 2 (volume.restrict Q₂)).toReal ≤
        fac * (eLpNorm f 2 (volume.restrict Q)).toReal := by
    simpa [fac] using hFnorm
  have hSfac :
      (eLpNorm (fun z => h ^ 2 * S₀ (Φ z)) ⊤
        (volume.restrict Q₂)).toReal ≤
          fac * (eLpNorm s ⊤ (volume.restrict Q)).toReal := by
    exact le_trans hSnorm (mul_le_mul_of_nonneg_right
      (le_trans hhSq hfac) (by positivity))
  have hsum :
      (eLpNorm (fun z => f (Φ z)) 2 (volume.restrict Q₂)).toReal +
        (eLpNorm (fun z => h ^ 2 * S₀ (Φ z)) ⊤
          (volume.restrict Q₂)).toReal ≤
        fac * ((eLpNorm f 2 (volume.restrict Q)).toReal +
          (eLpNorm s ⊤ (volume.restrict Q)).toReal) := by
    calc
      _ ≤ fac * (eLpNorm f 2 (volume.restrict Q)).toReal +
          fac * (eLpNorm s ⊤ (volume.restrict Q)).toReal :=
        add_le_add hFfac hSfac
      _ = _ := by ring
  refine ⟨Bρ, Sρ, ?_, hweak₂, hHρ, ?_⟩
  · simpa [Bρ, Sρ, A, lam] using hcoefScaled
  · simpa [Bρ, Sρ, fac, Φ, localHolderMap] using hsum

end GKEK.Internal.Regularity

end
