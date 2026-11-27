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
public import GeometricKineticEK.Helper.Regularity.KrThmB
public import GeometricKineticEK.Helper.Regularity.KrSecInterfaceLocalHolder.ChartRadius
public import GeometricKineticEK.Helper.Regularity.KrSecInterfaceLocalHolder.UniformChartBounds
public import GeometricKineticEK.Helper.Regularity.KrSecInterfaceLocalHolder.GlueCharts
public import GeometricKineticEK.Helper.Regularity.KrSecInterfaceLocalHolder.NearbyPairChart
public import GeometricKineticEK.Helper.Regularity.KrSecInterfaceLocalHolder.BoundsOfNearbyPairs

/-! # Euclidean Hölder estimate on a strict pair of kinetic cylinders -/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace GKEK.Internal.Regularity

/-- The Hölder estimate on strict cylinder pairs, using the local equation and the weak solution
convention, : an equality in the kinetic flux form gives the corresponding isotropic weak solution.
-/
theorem localEquationToWeakSolution {d : ℕ}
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
theorem localEquationCongrCoefficients {d : ℕ}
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

private theorem localHolderEquationRestrict {d : ℕ}
    {U V : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) (γ ε : ℝ)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (s f : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hEq : GKEK.KineticLocalWeakEquation U γ ε B s f G) :
    GKEK.KineticLocalWeakEquation V γ ε B s f G := by
  rcases hEq with ⟨hGrad, hDrift, hSource, hTest⟩
  refine ⟨localHolderWeakGradientRestrict hU hV hVU f G hGrad, ?_, ?_, ?_⟩
  · exact hDrift.mono_set hVU
  · exact hSource.mono_set hVU
  · intro φ hφ hφV
    have hφU : tsupport φ ⊆ U := hφV.trans hVU
    have heq := hTest φ hφ hφU
    have hleft := localHolderSetIntegralRestrict (μ := volume) hU.measurableSet hVU
      (fun z => f z * GKEK.kineticTransport φ z) (by
        intro z hz
        have hzφ : z ∉ tsupport φ := fun hz' => hz.2 (hφV hz')
        rw [localHolderTransportZeroOutside φ z hzφ, mul_zero])
    have hdiffusion := localHolderSetIntegralRestrict (μ := volume)
      hU.measurableSet hVU
      (fun z => inner ℝ (G z) (GKEK.gradP φ z)) (by
        intro z hz
        rw [localHolderGradPZeroOutside φ z
          (fun hz' => hz.2 (hφV hz')), inner_zero_right])
    have hsource' := localHolderSetIntegralRestrict (μ := volume)
      hU.measurableSet hVU
      (fun z => (inner ℝ (B z) (G z) + s z) * φ z) (by
        intro z hz
        rw [localHolderTestZeroOutside φ z (fun hz' => hz.2 (hφV hz')), mul_zero])
    calc
      -∫ z in V, f z * GKEK.kineticTransport φ z ∂volume =
          -∫ z in U, f z * GKEK.kineticTransport φ z ∂volume := by rw [hleft]
      _ = -γ * ε * ∫ z in U, inner ℝ
            (G z) (GKEK.gradP φ z) ∂volume +
          ∫ z in U, (inner ℝ (B z) (G z) + s z) * φ z ∂volume := heq
      _ = -γ * ε * ∫ z in V, inner ℝ (G z) (GKEK.gradP φ z) ∂volume +
          ∫ z in V, (inner ℝ (B z) (G z) + s z) * φ z ∂volume := by
            rw [hdiffusion, hsource']

/-- Helper for the Hölder estimate on strict cylinder pairs, using the bounded drift and source
hypotheses : choose measurable globally bounded representatives of local `L∞` data while preserving
their values almost everywhere on the source cylinder. -/
theorem localCoefficientExtensions {d : ℕ}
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

private theorem localHolderUnitCylinderBounded {d : ℕ} :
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
theorem localSolutionCylinderH {d : ℕ}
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
    localHolderUnitCylinderBounded.measure_lt_top
  have hQfinite : volume (GKEK.kineticCylinder r hr z₀) < ⊤ := by
    rw [(GKEK.Internal.Regularity.cylinders r hr z₀).2.2.2]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hunit
  set_option linter.style.haveILetI false in
  letI instKrSecInterfaceLocalHolderCylinderFinite :
      IsFiniteMeasure (volume.restrict (GKEK.kineticCylinder r hr z₀)) :=
    (isFiniteMeasure_restrict).2 hQfinite.ne
  have hfTop : MemLp f ⊤ (volume.restrict (GKEK.kineticCylinder r hr z₀)) := by
    simpa [GKEK.EssentiallyBoundedOn] using hfBound
  have hfTwo : MemLp f 2 (volume.restrict (GKEK.kineticCylinder r hr z₀)) :=
    hfTop.mono_exponent (by norm_num)
  exact ⟨G, hfTwo, hGmem, hGrad⟩

/-! The Hölder estimate on strict cylinder pairs, and the source obligation. -/
theorem localHolderInterface {d : ℕ} (hd : 0 < d)
    (r₁ r₀ γ ε M_B : ℝ) (hr₁ : 0 < r₁) (hr : r₁ < r₀)
    (hdiff : 0 < γ * ε) (hMB : 0 ≤ M_B) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 < C ∧
      ∀ (z₀ : ℝ × GKEK.Phase d)
        (B : ℝ × GKEK.Phase d → GKEK.Pos d)
        (s f : ℝ × GKEK.Phase d → ℝ),
        GKEK.IsKineticCylinderLocalWeakSolution r₀ (lt_trans hr₁ hr) z₀ γ ε B s f →
        (∀ᵐ z ∂volume.restrict
          (GKEK.kineticCylinder r₀ (lt_trans hr₁ hr) z₀), ‖B z‖ ≤ M_B) →
        ∃ g : ℝ × GKEK.Phase d → ℝ,
          ContinuousOn g (GKEK.kineticCylinder r₁ hr₁ z₀) ∧
          (∀ᵐ z ∂volume.restrict
            (GKEK.kineticCylinder r₁ hr₁ z₀), g z = f z) ∧
          (∀ z ∈ GKEK.kineticCylinder r₁ hr₁ z₀,
            |g z| ≤ C * (1 + ‖z₀.2.p‖) ^ α *
              ((eLpNorm f 2 (volume.restrict
                  (GKEK.kineticCylinder r₀ (lt_trans hr₁ hr) z₀))).toReal +
                (eLpNorm s ⊤ (volume.restrict
                  (GKEK.kineticCylinder r₀ (lt_trans hr₁ hr) z₀))).toReal)) ∧
          ∀ z ∈ GKEK.kineticCylinder r₁ hr₁ z₀,
            ∀ z' ∈ GKEK.kineticCylinder r₁ hr₁ z₀,
              |g z - g z'| ≤ C * (1 + ‖z₀.2.p‖) ^ α *
                ((eLpNorm f 2 (volume.restrict
                    (GKEK.kineticCylinder r₀ (lt_trans hr₁ hr) z₀))).toReal +
                  (eLpNorm s ⊤ (volume.restrict
                    (GKEK.kineticCylinder r₀ (lt_trans hr₁ hr) z₀))).toReal) *
                dist z z' ^ α := by
  classical
  have hr₀ : 0 < r₀ := lt_trans hr₁ hr
  obtain ⟨h, hh, hh₁, hChartRadius⟩ :=
    GKEK.Internal.Regularity.localHolderChartRadius r₁ r₀ hr₁ hr
  obtain ⟨α, K, hαpos, hαlt, hKpos, hUniform⟩ :=
    GKEK.Internal.Regularity.localHolderUniformChartBounds
      (d := d) hd r₁ r₀ h γ ε M_B hr₁ hr₀ hh hh₁ hdiff hMB
  obtain ⟨L, hLpos, hNearby⟩ :=
    GKEK.Internal.Regularity.localHolderNearbyPairChart r₁ h hr₁ hh
  -- This maximum is fixed before the center, coefficients, and solution are introduced.
  let C : ℝ := max K (2 * K * L ^ α)
  have hCpos : 0 < C := by
    dsimp [C]
    exact lt_of_lt_of_le hKpos (le_max_left _ _)
  refine ⟨α, C, hαpos, hαlt, hCpos, ?_⟩
  intro z₀ B s f hlocal hB
  let Q₀ : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder r₀ hr₀ z₀
  let Q₁ : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder r₁ hr₁ z₀
  let N : ℝ := (eLpNorm f 2 (volume.restrict Q₀)).toReal +
    (eLpNorm s ⊤ (volume.restrict Q₀)).toReal
  let P : ℝ := 1 + ‖z₀.2.p‖
  have hN : 0 ≤ N := by
    dsimp [N]
    positivity
  have hP : 1 ≤ P := by
    dsimp [P]
    exact le_add_of_nonneg_right (norm_nonneg _)
  have hRepExists (a : Q₁) :
      ∃ ga : ℝ × GKEK.Phase d → ℝ,
        ContinuousOn ga (GKEK.kineticCylinder h hh a.1) ∧
        ga =ᵐ[volume.restrict (GKEK.kineticCylinder h hh a.1)] f ∧
        (∀ z ∈ GKEK.kineticCylinder h hh a.1, |ga z| ≤ K * N) ∧
        ∀ z ∈ GKEK.kineticCylinder h hh a.1,
          ∀ z' ∈ GKEK.kineticCylinder h hh a.1,
            |ga z - ga z'| ≤ K * P ^ α * N * dist z z' ^ α := by
    have hchart : GKEK.kineticCylinder (2 * h) (by positivity) a.1 ⊆ Q₀ := by
      simpa only [Q₀] using hChartRadius z₀ a.1 a.2
    simpa only [Q₀, N, P] using
      hUniform z₀ B s f hlocal hB a.1 a.2 hchart
  let gChart : Q₁ → (ℝ × GKEK.Phase d → ℝ) := fun a =>
    Classical.choose (hRepExists a)
  have hChartSpec (a : Q₁) := Classical.choose_spec (hRepExists a)
  have hChartCont (a : Q₁) :
      ContinuousOn (gChart a) (GKEK.kineticCylinder h hh a.1) := by
    simpa only [gChart] using hChartSpec a |>.1
  have hChartAE (a : Q₁) :
      gChart a =ᵐ[volume.restrict (GKEK.kineticCylinder h hh a.1)] f := by
    simpa only [gChart] using hChartSpec a |>.2.1
  obtain ⟨g, hgAE, hgChart⟩ :=
    GKEK.Internal.Regularity.localHolderGlueCharts r₁ h hr₁ hh z₀ f
      gChart hChartCont hChartAE
  have hSelf (z : ℝ × GKEK.Phase d) :
      z ∈ GKEK.kineticCylinder h hh z := by
    simp only [GKEK.kineticCylinder, Set.mem_ofPred_eq]
    refine ⟨?_, le_rfl, ?_, ?_⟩
    · have ht := pow_pos hh 2
      linarith
    · simpa using pow_pos hh 3
    · simpa using hh
  have hsup : ∀ z ∈ Q₁, |g z| ≤ K * N := by
    intro z hz
    let a : Q₁ := ⟨z, hz⟩
    have heq : g z = gChart a z := hgChart a ⟨hz, hSelf z⟩
    rw [heq]
    exact (hChartSpec a).2.2.1 z (hSelf z)
  have hnear : ∀ z ∈ Q₁, ∀ z' ∈ Q₁,
      L * P * dist z z' < 1 →
        |g z - g z'| ≤ K * P ^ α * N * dist z z' ^ α := by
    intro z hz z' hz' hsmall
    have hsmall' : L * (1 + ‖z₀.2.p‖) * dist z z' < 1 := by
      simpa only [P] using hsmall
    obtain ⟨a, ha, hzChart, hz'Chart⟩ :=
      hNearby z₀ z hz z' hz' hsmall'
    let ac : Q₁ := ⟨a, ha⟩
    have heq : g z = gChart ac z := hgChart ac ⟨hz, hzChart⟩
    have heq' : g z' = gChart ac z' := hgChart ac ⟨hz', hz'Chart⟩
    calc
      |g z - g z'| = |gChart ac z - gChart ac z'| := by rw [heq, heq']
      _ ≤ K * P ^ α * N * dist z z' ^ α := by
        simpa only [P] using (hChartSpec ac).2.2.2 z hzChart z' hz'Chart
  have hKnonneg : 0 ≤ K := le_of_lt hKpos
  have hBounds := GKEK.Internal.Regularity.holderBoundsOfNearbyPairs
    Q₁ g α K L P N hαpos hKnonneg hLpos.le hP hN hsup hnear
  rcases hBounds with ⟨hgCont, hGlobalSup, hGlobalHolder⟩
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · simpa only [Q₁] using hgCont
  · change g =ᵐ[volume.restrict Q₁] f
    exact hgAE
  · simpa only [Q₁, N, P, C] using hGlobalSup
  · simpa only [Q₁, N, P, C] using hGlobalHolder


end GKEK.Internal.Regularity

end
