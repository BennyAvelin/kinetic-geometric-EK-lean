/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.LemThermalRescaling
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.PhaseOperatorBounds

/-! # Thermal equation under a centered pullback -/

@[expose] public section

open MeasureTheory Set Topology
open scoped ContDiff ENNReal

namespace GKEK.Internal.Wells

private theorem poissonCenteredSetIntegralEqOfZeroOff
    {α : Type*} [MeasurableSpace α] (μ : Measure α) {s t K : Set α}
    {g : α → ℝ} (hKs : K ⊆ s) (hKt : K ⊆ t)
    (hzero : ∀ x, x ∉ K → g x = 0) :
    (∫ x in s, g x ∂μ) = ∫ x in t, g x ∂μ := by
  have hs : (∫ x in s, g x ∂μ) = ∫ x in K, g x ∂μ := by
    calc
      (∫ x in s, g x ∂μ) = ∫ x, g x ∂(μ.restrict s) := rfl
      _ = ∫ x in K, g x ∂(μ.restrict s) :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero
          (μ := μ.restrict s) hzero).symm
      _ = ∫ x in K, g x ∂μ := by rw [Measure.restrict_restrict_of_subset hKs]
  have ht : (∫ x in t, g x ∂μ) = ∫ x in K, g x ∂μ := by
    calc
      (∫ x in t, g x ∂μ) = ∫ x, g x ∂(μ.restrict t) := rfl
      _ = ∫ x in K, g x ∂(μ.restrict t) :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero
          (μ := μ.restrict t) hzero).symm
      _ = ∫ x in K, g x ∂μ := by rw [Measure.restrict_restrict_of_subset hKt]
  exact hs.trans ht.symm

private theorem poissonCenteredPhaseMomentumPartialZeroOutside {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (i : Fin d) (x : GKEK.Phase d)
    (hx : x ∉ tsupport φ) : GKEK.phaseMomentumPartial φ i x = 0 := by
  let m : GKEK.Pos d → GKEK.Phase d := fun p => GKEK.Phase.mk x.q p
  let f : GKEK.Pos d → ℝ := fun p => φ (m p)
  have hmCD : ContDiff ℝ ∞ m := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (x.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hsupport : tsupport f ⊆ m ⁻¹' tsupport φ :=
    tsupport_comp_subset_preimage φ hmCD.continuous
  have hxphase : GKEK.Phase.mk x.q x.p = x := by
    apply WithLp.ofLp_injective
    rfl
  have hpx : x.p ∉ tsupport f := by
    intro hpx
    have hpre : m x.p ∈ tsupport φ := hsupport hpx
    exact hx (by simpa only [m, hxphase] using hpre)
  change fderiv ℝ f x.p (EuclideanSpace.single i 1) = 0
  rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) hpx]
  simp

private theorem poissonCenteredRestrictMomentumSobolev {d : ℕ}
    (D V : Set (GKEK.Phase d)) (hVopen : IsOpen V) (hVD : V ⊆ D)
    (f : GKEK.Phase d → ℝ) (hSob : GKEK.MomentumSobolevOn D f) :
    GKEK.MomentumSobolevOn V f := by
  obtain ⟨G, hG⟩ := hSob
  refine ⟨G, hVopen, ?_, ?_, ?_, ?_⟩
  · exact hG.2.1.mono_measure (Measure.restrict_mono_set volume hVD)
  · intro K hK hKV
    exact hG.2.2.1 K hK (hKV.trans hVD)
  · intro K hK hKV
    exact hG.2.2.2.1 K hK (hKV.trans hVD)
  · intro φ hφ hφV i
    have hweak := hG.2.2.2.2 φ hφ (hφV.trans hVD) i
    have hleft := poissonCenteredSetIntegralEqOfZeroOff volume hφV (hφV.trans hVD)
      (g := fun x => f x * GKEK.phaseMomentumPartial φ i x)
      (fun x hx => by
        rw [poissonCenteredPhaseMomentumPartialZeroOutside φ i x hx, mul_zero])
    have hright := poissonCenteredSetIntegralEqOfZeroOff volume hφV (hφV.trans hVD)
      (g := fun x => G x i * φ x)
      (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (f := φ) hx, mul_zero])
    calc
      (∫ x in V, f x * GKEK.phaseMomentumPartial φ i x ∂volume) =
          ∫ x in D, f x * GKEK.phaseMomentumPartial φ i x ∂volume := hleft
      _ = -∫ x in D, G x i * φ x ∂volume := hweak
      _ = -∫ x in V, G x i * φ x ∂volume := by rw [hright]

private theorem poissonCenteredRestrictWeakEquation {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (D V : Set (GKEK.Phase d)) (hVopen : IsOpen V) (hVD : V ⊆ D)
    (hUlip : LocallyLipschitz U) (f : GKEK.Phase d → ℝ) (c : ℝ)
    (hEq : GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε f (fun _ => c)) :
    GKEK.WeakNegativeGeneratorEquationOn .forward V U γ ε f (fun _ => c) := by
  have hUloc : LocallyLipschitzOn (GKEK.Phase.q '' D) U := by
    exact hUlip.locallyLipschitzOn.mono (Set.subset_univ _)
  refine ⟨hVopen, hEq.2.1.mono_set hVD, hEq.2.2.1.mono_set hVD, ?_⟩
  intro φ hφ hφV
  have hφD : tsupport φ ⊆ D := hφV.trans hVD
  have hdata := GKEK.Internal.Cauchy.weightedTestsEquivalencePhaseOperatorData
    U γ ε hγ hε D hEq.1 hUloc .forward φ hφ hφD
  dsimp only at hdata
  rcases hdata with ⟨_, _, _, hoperatorSupport, _⟩
  have hweak := hEq.2.2.2 φ hφ hφD
  have hleft := poissonCenteredSetIntegralEqOfZeroOff volume hφD hφV
    (g := fun x => f x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x))
    (fun x hx => by
      have hnot : x ∉ tsupport (fun y =>
          -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ y) := by
        intro hmem
        exact hx (hoperatorSupport hmem)
      have hzero := image_eq_zero_of_notMem_tsupport hnot
      change f x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) = 0
      rw [hzero]
      simp)
  have hright := poissonCenteredSetIntegralEqOfZeroOff volume hφD hφV
    (g := fun x => c * φ x)
    (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (f := φ) hx, mul_zero])
  calc
    (∫ x in V, f x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume) =
        ∫ x in D, f x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume :=
          hleft.symm
    _ = ∫ x in D, (fun _ : GKEK.Phase d => c) x * φ x ∂volume := hweak
    _ = ∫ x in V, c * φ x ∂volume := by rw [hright]

set_option linter.style.haveILetI false in
private theorem poissonCenteredConstantLocallyEssentiallyBounded {d : ℕ}
    (V : Set (GKEK.Phase d)) (c : ℝ) :
    GKEK.LocallyEssentiallyBoundedOn volume V (fun _ : GKEK.Phase d => c) := by
  intro K hK _
  change MemLp (fun _ : GKEK.Phase d => c) ⊤ (volume.restrict K)
  have hKfinite : volume K < ⊤ := hK.measure_lt_top
  letI poissonCenteredFiniteRestrict : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hKfinite.ne
  exact memLp_const c

/-- **The centered subsolutions step in the proof of Theorem (thm:poisson-flatness).** Uniformly for
centers in the compact set, small-temperature pullbacks of a local stationary Poisson solution
satisfy the normalized kinetic weak equation on the bounded open thermal domain. -/
theorem poisson_centered_thermal_equation {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (γ : ℝ) (hγ : 0 < γ)
    (K V' D : Set (GKEK.Phase d)) (hK : IsCompact K) (hKV' : K ⊆ V')
    (hV'_open : IsOpen V') (hV'D : V' ⊆ D)
    (O : Set (ℝ × GKEK.Phase d)) (hO : IsOpen O) (hOb : Bornology.IsBounded O) :
    ∃ Bstar : ℝ, 0 ≤ Bstar ∧ ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∃ hε₁le : ε₁ ≤ 1,
      ∀ (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < ε₁), ∀ xbar ∈ K,
        let Φ := GKEK.Internal.Wells.thermalRescaling xbar (-1) ε (Or.inr rfl) hε
          (le_trans (le_of_lt hε₁) hε₁le)
        let B : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
          -gradient U (Φ z).2.q - γ • (Φ z).2.p
        (∀ z ∈ O, (Φ z).2 ∈ V') ∧ Measurable B ∧
          (∀ᵐ z ∂(volume.restrict O), ‖B z‖ ≤ Bstar) ∧
          ∀ (f : GKEK.Phase d → ℝ) (c : ℝ), ContinuousOn f D →
            GKEK.MomentumSobolevOn D f →
            GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε f (fun _ => c) →
            let Z : ℝ × GKEK.Phase d → ℝ := fun z => f (Φ z).2
            ContinuousOn Z O ∧ ∃ G : ℝ × GKEK.Phase d → GKEK.Pos d,
              GKEK.KineticLocalWeakEquation O γ 1 B (fun _ => ε * c) Z G := by
  classical
  obtain ⟨Rt, hRtpos, hOtimeBall⟩ := hOb.image_fst.subset_ball_lt 0 (0 : ℝ)
  let ℓ : ℝ := 2 * Rt + 1
  have hℓ : 0 < ℓ := by dsimp [ℓ]; linarith
  have htimeSub : Prod.fst '' O ⊆ Set.Icc (-Rt) Rt := by
    intro t ht
    have htball := hOtimeBall ht
    have htabs : |t| < Rt := by
      simpa [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] using htball
    exact abs_le.mp htabs.le
  have htime : volume (Prod.fst '' O) ≤ ENNReal.ofReal ℓ := by
    calc
      volume (Prod.fst '' O) ≤ volume (Set.Icc (-Rt) Rt) := measure_mono htimeSub
      _ = ENNReal.ofReal (2 * Rt) := by
        rw [Real.volume_Icc]
        congr 1
        ring
      _ ≤ ENNReal.ofReal ℓ := by
        apply ENNReal.ofReal_le_ofReal
        dsimp [ℓ]
        linarith
  obtain ⟨K', hK'compact, hK'D, ε₁, hε₁pos, hε₁le, Bstar, hBstar, hgeometry⟩ :=
    GKEK.Internal.Wells.thermal_rescaled_equation U hU_lip γ hγ K V' hK hKV'
      hV'_open O hO hOb ℓ hℓ htime
  refine ⟨Bstar, hBstar, ε₁, hε₁pos, hε₁le, ?_⟩
  intro ε hε hεsmall xbar hxbar
  let Φ := GKEK.Internal.Wells.thermalRescaling xbar (-1) ε (Or.inr rfl) hε
    (le_trans (le_of_lt hεsmall) hε₁le)
  let B : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    -gradient U (Φ z).2.q - γ • (Φ z).2.p
  have hεle : ε ≤ ε₁ := le_of_lt hεsmall
  have hgeometryHere := hgeometry xbar hxbar .forward (-1) (Or.inr rfl)
    (Or.inl ⟨rfl, rfl⟩) ε hε hεle
  have hphaseQcontinuous : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) :=
    (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hphasePcontinuous : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) :=
    (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hΦcontinuous : Continuous (fun z : ℝ × GKEK.Phase d => (Φ z).2) := by
    dsimp [Φ, GKEK.Internal.Wells.thermalRescaling]
    have hq : Continuous (fun z : ℝ × GKEK.Phase d =>
        xbar.q + ((-1 : ℝ) * ε * z.1) • xbar.p + ((-1 : ℝ) * ε ^ 2) • z.2.q) := by
      fun_prop
    have hp : Continuous (fun z : ℝ × GKEK.Phase d => xbar.p + ε • z.2.p) := by
      fun_prop
    change Continuous (WithLp.toLp 2 ∘ fun z => (_, _))
    exact (WithLp.prod_continuous_toLp 2 (GKEK.Pos d) (GKEK.Pos d)).comp
      (hq.prodMk hp)
  have hΦqcontinuous : Continuous (fun z : ℝ × GKEK.Phase d => (Φ z).2.q) :=
    (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).comp hΦcontinuous
  have hΦpcontinuous : Continuous (fun z : ℝ × GKEK.Phase d => (Φ z).2.p) :=
    (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).comp hΦcontinuous
  have hBmeas : Measurable B := by
    have hgrad : Measurable (fun z : ℝ × GKEK.Phase d =>
        gradient U ((Φ z).2.q)) :=
      (TauCeti.measurable_gradient U).comp hΦqcontinuous.measurable
    change Measurable (fun z => -gradient U ((Φ z).2.q) - γ • (Φ z).2.p)
    have hfriction : Measurable (fun z : ℝ × GKEK.Phase d => γ • (Φ z).2.p) :=
      (measurable_const : Measurable (fun _ : ℝ × GKEK.Phase d => γ)).smul
        hΦpcontinuous.measurable
    exact hgrad.neg.sub hfriction
  refine ⟨?_, hBmeas, ?_, ?_⟩
  · intro z hz
    exact hK'D (hgeometryHere.1 z hz)
  · simpa [B] using hgeometryHere.2.1
  · intro f c hfcont hfSob hfEq
    have hSobV' := poissonCenteredRestrictMomentumSobolev D V' hV'_open hV'D f hfSob
    have hEqV' := poissonCenteredRestrictWeakEquation U γ ε hγ hε D V'
      hV'_open hV'D hU_lip f c hfEq
    have hbounded : GKEK.LocallyEssentiallyBoundedOn volume V'
        (fun _ : GKEK.Phase d => c) :=
      poissonCenteredConstantLocallyEssentiallyBounded V' c
    have hphaseInD : ∀ z ∈ O, (Φ z).2 ∈ D := fun z hz =>
      hV'D (hK'D (hgeometryHere.1 z hz))
    have hZcontinuous : ContinuousOn (fun z : ℝ × GKEK.Phase d => f (Φ z).2) O := by
      exact hfcont.comp hΦcontinuous.continuousOn hphaseInD
    have hthermal := hgeometryHere.2.2.1 f (fun _ => c) hSobV' hbounded hEqV'
    rcases hthermal with ⟨G, _, _, hkinetic⟩
    refine ⟨hZcontinuous, ⟨G, ?_⟩⟩
    simpa [B, Φ] using hkinetic

end GKEK.Internal.Wells
