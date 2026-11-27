/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.DensityContinuous
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.PhaseDensity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Limits of initial trace pairings
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

namespace GKEK.Internal.Cauchy

private theorem weightedTestsEquivalenceInitialTraceIntegralRestrict {d : ℕ}
    (K : Set (Phase d)) (hK : MeasurableSet K) (F : Phase d → ℝ)
    (hF : ∀ x, x ∉ K → F x = 0) :
    ∫ x, F x ∂volume = ∫ x, F x ∂(volume.restrict K) := by
  have hF' : K.indicator F = F := by
    funext x
    by_cases hx : x ∈ K
    · simp [hx]
    · simp [hx, hF x hx]
  calc
    ∫ x, F x ∂volume = ∫ x, K.indicator F x ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact (congrFun hF' x).symm
    _ = ∫ x in K, F x ∂volume := integral_indicator hK
    _ = ∫ x, F x ∂(volume.restrict K) := rfl

/-- A step in the proof of item (item:weighted-tests-equivalence): uniform approximations of a
compactly supported test have convergent weighted and ordinary pairings at the initial time. -/
theorem weightedTestsEquivalenceInitialTraceTestLimits {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (f : Phase d → ℝ) (hf : LocallyIntegrableOn f Set.univ (gibbs U ε))
    (ψ : ℝ × Phase d → ℝ) (hψ : IsSmoothCompactTimePhaseTest ψ)
    (vPlus vMinus : ℕ → ℝ × Phase d → ℝ)
    (hc : ∀ j, Continuous (vPlus j) ∧ Continuous (vMinus j))
    (hs : ∀ j, tsupport (vPlus j) ⊆ tsupport ψ ∧
      tsupport (vMinus j) ⊆ tsupport ψ)
    (hp : TendstoUniformly vPlus (fun z => ψ z / gibbsDensity U ε z.2) atTop)
    (hm : TendstoUniformly vMinus (fun z => ψ z * gibbsDensity U ε z.2) atTop) :
    Tendsto (fun j => ∫ x, f x * vPlus j (0,x) ∂gibbs U ε) atTop
      (𝓝 (∫ x, f x * ψ (0,x) ∂volume)) ∧
    Tendsto (fun j => ∫ x, f x * vMinus j (0,x) ∂volume) atTop
      (𝓝 (∫ x, f x * ψ (0,x) ∂gibbs U ε)) := by
  classical
  let ρ : Phase d → ℝ := gibbsDensity U ε
  let K : Set (Phase d) := Prod.snd '' tsupport ψ
  have hψsmooth : ContDiff ℝ ∞ ψ := hψ.1
  have hψcompact : IsCompact (tsupport ψ) := hψ.2
  have hK : IsCompact K := by
    exact hψcompact.image continuous_snd
  have hKmeas : MeasurableSet K := hK.measurableSet
  have hKsubset (z : ℝ × Phase d) (hz : z ∈ tsupport ψ) : z.2 ∈ K :=
    ⟨z, hz, rfl⟩
  have hψtraceZero (x : Phase d) (hx : x ∉ K) : ψ (0, x) = 0 := by
    by_contra hne
    exact hx (hKsubset (0, x)
      (subset_tsupport ψ (Function.mem_support.mpr hne)))
  have hvPlusZero (j : ℕ) (x : Phase d) (hx : x ∉ K) :
      vPlus j (0, x) = 0 := by
    by_contra hne
    exact hx (hKsubset (0, x)
      ((hs j).1 (subset_tsupport (vPlus j)
        (Function.mem_support.mpr hne))))
  have hvMinusZero (j : ℕ) (x : Phase d) (hx : x ∉ K) :
      vMinus j (0, x) = 0 := by
    by_contra hne
    exact hx (hKsubset (0, x)
      ((hs j).2 (subset_tsupport (vMinus j)
        (Function.mem_support.mpr hne))))
  -- Continuity identifies the compact Gibbs density used in both changes of measure.
  have hUcont : Continuous U := hLip.continuous
  have hqsurj : Phase.q '' (Set.univ : Set (Phase d)) = Set.univ := by
    ext q
    constructor
    · intro _
      exact Set.mem_univ q
    · intro _
      refine ⟨Phase.mk q 0, Set.mem_univ _, ?_⟩
      simp [Phase.q, Phase.mk]
  have hUq : ContinuousOn U (Phase.q '' (Set.univ : Set (Phase d))) := by
    rw [hqsurj]
    exact hUcont.continuousOn
  have hρdata := weightedTestsEquivalenceDensityContinuousOn U ε hε
    Set.univ hUq
  have hρcontOn : ContinuousOn ρ Set.univ := by
    simpa [ρ] using hρdata.1
  have hρcont : Continuous ρ := continuousOn_univ.mp hρcontOn
  have hρpos (x : Phase d) : 0 < ρ x := by
    simpa [ρ] using hρdata.2 x
  have hρne (x : Phase d) : ρ x ≠ 0 := ne_of_gt (hρpos x)
  have hρGibbs : volume.withDensity (fun x => ENNReal.ofReal (ρ x)) = gibbs U ε := by
    simp [gibbs, ρ, gibbsDensity]
  -- The compact phase density converts Gibbs integrability to a weighted Lebesgue pairing.
  have hphaseDensity := weightedTestsEquivalencePhaseDensityOnCompact U ε hε
    (Set.univ : Set (Phase d)) hUq K hK (Set.subset_univ K)
  have hρaemeas : AEMeasurable (fun x : Phase d => ENNReal.ofReal (ρ x))
      (volume.restrict K) := by
    simpa [ρ] using hphaseDensity.1
  have hρmeasure : (gibbs U ε).restrict K =
      (volume.restrict K).withDensity (fun x => ENNReal.ofReal (ρ x)) := by
    simpa [ρ] using hphaseDensity.2
  have hfGibbsK : Integrable f ((gibbs U ε).restrict K) :=
    hf.integrableOn_compact_subset (Set.subset_univ K) hK
  have hfWithDensity : Integrable f
      ((volume.restrict K).withDensity (fun x => ENNReal.ofReal (ρ x))) := by
    rw [← hρmeasure]
    exact hfGibbsK
  have hρlt : ∀ᵐ x ∂(volume.restrict K), ENNReal.ofReal (ρ x) < ⊤ := by
    filter_upwards [] with x
    exact ENNReal.ofReal_lt_top
  have hweightedScalar : Integrable
      (fun x => (ENNReal.ofReal (ρ x)).toReal • f x) (volume.restrict K) :=
    (integrable_withDensity_iff_integrable_smul₀' hρaemeas hρlt).1 hfWithDensity
  have hweighted : Integrable (fun x => f x * ρ x) (volume.restrict K) := by
    convert hweightedScalar using 1
    ext x
    simp [smul_eq_mul, ENNReal.toReal_ofReal (le_of_lt (hρpos x)), mul_comm]
  -- Positivity and compactness bound the reciprocal density and recover Lebesgue integrability.
  have hrecipCont : Continuous (fun x : Phase d => (ρ x)⁻¹) :=
    hρcont.inv₀ hρne
  obtain ⟨Bρ, hBρ⟩ := hK.exists_bound_of_continuousOn hρcont.continuousOn
  let Cρ : ℝ := |Bρ| + 1
  have hCρ : 0 < Cρ := by positivity
  have hρbound (x : Phase d) (hx : x ∈ K) : |ρ x| ≤ Cρ := by
    calc
      |ρ x| ≤ Bρ := hBρ x hx
      _ ≤ |Bρ| := le_abs_self Bρ
      _ ≤ Cρ := by simp [Cρ]
  obtain ⟨Binv, hBinv⟩ := hK.exists_bound_of_continuousOn hrecipCont.continuousOn
  let Cinv : ℝ := |Binv| + 1
  have hCinv : 0 < Cinv := by positivity
  have hinvbound (x : Phase d) (hx : x ∈ K) : |(ρ x)⁻¹| ≤ Cinv := by
    calc
      |(ρ x)⁻¹| ≤ Binv := hBinv x hx
      _ ≤ |Binv| := le_abs_self Binv
      _ ≤ Cinv := by simp [Cinv]
  have hfVolume : Integrable f (volume.restrict K) := by
    have hmeas : AEStronglyMeasurable f (volume.restrict K) := by
      have heq : f = fun x => (f x * ρ x) * (ρ x)⁻¹ := by
        funext x
        field_simp [hρne x]
      rw [heq]
      exact hweighted.aestronglyMeasurable.mul hrecipCont.aestronglyMeasurable
    have hdom : Integrable (fun x => Cinv * ‖f x * ρ x‖) (volume.restrict K) := by
      simpa [smul_eq_mul, mul_comm] using hweighted.norm.const_mul Cinv
    apply hdom.mono' hmeas
    filter_upwards [ae_restrict_mem hKmeas] with x hx
    rw [Real.norm_eq_abs]
    calc
      |f x| = |(f x * ρ x) * (ρ x)⁻¹| := by
        congr 1
        field_simp [hρne x]
      _ = |f x * ρ x| * |(ρ x)⁻¹| := abs_mul _ _
      _ ≤ |f x * ρ x| * Cinv :=
        mul_le_mul_of_nonneg_left (hinvbound x hx) (abs_nonneg _)
      _ = Cinv * |f x * ρ x| := by ring
  -- Uniform bounds on the target traces provide integrable dominators.
  have hψtraceCont : Continuous (fun x : Phase d => ψ (0, x)) :=
    hψsmooth.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨Bψ, hBψ⟩ := hK.exists_bound_of_continuousOn hψtraceCont.continuousOn
  let Cψ : ℝ := |Bψ| + 1
  have hψbound (x : Phase d) (hx : x ∈ K) : |ψ (0, x)| ≤ Cψ := by
    calc
      |ψ (0, x)| ≤ Bψ := hBψ x hx
      _ ≤ |Bψ| := le_abs_self Bψ
      _ ≤ Cψ := by simp [Cψ]
  -- The plus family is reweighted by the Gibbs density; the minus family is not.
  let Fplus : ℕ → Phase d → ℝ := fun j x => f x * (ρ x * vPlus j (0, x))
  let Gplus : Phase d → ℝ := fun x => f x * ψ (0, x)
  let Fminus : ℕ → Phase d → ℝ := fun j x => f x * vMinus j (0, x)
  let Gminus : Phase d → ℝ := fun x => f x * (ψ (0, x) * ρ x)

  have hplusCoeffBound : ∀ᶠ j in atTop, ∀ x ∈ K,
      |ρ x * vPlus j (0, x)| ≤ Cψ + 1 := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      ((Metric.tendstoUniformly_iff.mp hp) (1 / Cρ) (by positivity))
    filter_upwards [Filter.eventually_ge_atTop N] with j hj x hx
    have hclose := hN j hj (0, x)
    have hclose' : |vPlus j (0, x) - ψ (0, x) / ρ x| < 1 / Cρ := by
      simpa [Real.dist_eq, abs_sub_comm] using hclose
    have hsum : ρ x * vPlus j (0, x) =
        ρ x * (vPlus j (0, x) - ψ (0, x) / ρ x) + ψ (0, x) := by
      field_simp [hρne x]; ring
    calc
      |ρ x * vPlus j (0, x)|
          ≤ |ρ x * (vPlus j (0, x) - ψ (0, x) / ρ x)| +
              |ψ (0, x)| := by rw [hsum]; exact abs_add_le _ _
      _ = |ρ x| * |vPlus j (0, x) - ψ (0, x) / ρ x| +
            |ψ (0, x)| := by rw [abs_mul]
      _ ≤ Cρ * (1 / Cρ) + |ψ (0, x)| := by
        apply add_le_add
        · calc
            |ρ x| * |vPlus j (0, x) - ψ (0, x) / ρ x|
                ≤ Cρ * |vPlus j (0, x) - ψ (0, x) / ρ x| :=
                  mul_le_mul_of_nonneg_right (hρbound x hx) (abs_nonneg _)
            _ ≤ Cρ * (1 / Cρ) :=
              mul_le_mul_of_nonneg_left hclose'.le (le_of_lt hCρ)
        · exact le_rfl
      _ = 1 + |ψ (0, x)| := by field_simp [ne_of_gt hCρ]
      _ ≤ 1 + Cψ := by
        simpa [add_comm] using add_le_add_right (hψbound x hx) 1
      _ = Cψ + 1 := by ring
  -- The minus trace limit is continuous and bounded on the compact trace support.
  have hminusTargetCont : Continuous (fun x : Phase d => ψ (0, x) * ρ x) :=
    hψtraceCont.mul hρcont
  obtain ⟨Bm, hBm⟩ := hK.exists_bound_of_continuousOn hminusTargetCont.continuousOn
  let Cm : ℝ := |Bm| + 1
  have hminusTargetBound (x : Phase d) (hx : x ∈ K) :
      |ψ (0, x) * ρ x| ≤ Cm := by
    calc
      |ψ (0, x) * ρ x| ≤ Bm := hBm x hx
      _ ≤ |Bm| := le_abs_self Bm
      _ ≤ Cm := by simp [Cm]
  have hminusCoeffBound : ∀ᶠ j in atTop, ∀ x ∈ K,
      |vMinus j (0, x)| ≤ Cm + 1 := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      ((Metric.tendstoUniformly_iff.mp hm) 1 (by norm_num))
    filter_upwards [Filter.eventually_ge_atTop N] with j hj x hx
    have hclose := hN j hj (0, x)
    have hclose' : |vMinus j (0, x) - ψ (0, x) * ρ x| < 1 := by
      simpa [Real.dist_eq, abs_sub_comm] using hclose
    calc
      |vMinus j (0, x)| ≤ |vMinus j (0, x) - ψ (0, x) * ρ x| +
          |ψ (0, x) * ρ x| := by
        calc
          |vMinus j (0, x)| =
              |(vMinus j (0, x) - ψ (0, x) * ρ x) + ψ (0, x) * ρ x| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
      _ ≤ 1 + Cm := add_le_add hclose'.le (hminusTargetBound x hx)
      _ = Cm + 1 := by ring

  have hFplusInt (j : ℕ) : Integrable (Fplus j) (volume.restrict K) := by
    have hv : Continuous (fun x : Phase d => vPlus j (0, x)) :=
      (hc j).1.comp (continuous_const.prodMk continuous_id)
    have hfVolumeOn : IntegrableOn f K volume := hfVolume
    exact IntegrableOn.mul_continuousOn hfVolumeOn (hρcont.mul hv).continuousOn hK
  have hFminusInt (j : ℕ) : Integrable (Fminus j) (volume.restrict K) := by
    have hv : Continuous (fun x : Phase d => vMinus j (0, x)) :=
      (hc j).2.comp (continuous_const.prodMk continuous_id)
    have hfVolumeOn : IntegrableOn f K volume := hfVolume
    exact IntegrableOn.mul_continuousOn hfVolumeOn hv.continuousOn hK
  -- Uniform convergence gives eventual bounds by the continuous limit coefficients.
  have hplusBound : ∀ᶠ j in atTop, ∀ᵐ x ∂(volume.restrict K),
      ‖Fplus j x‖ ≤ (Cψ + 1) * ‖f x‖ := by
    filter_upwards [hplusCoeffBound] with j hj
    filter_upwards [ae_restrict_mem hKmeas] with x hx
    change ‖f x * (ρ x * vPlus j (0, x))‖ ≤ _
    rw [Real.norm_eq_abs]
    calc
      |f x * (ρ x * vPlus j (0, x))| = |f x| * |ρ x * vPlus j (0, x)| := abs_mul _ _
      _ ≤ |f x| * (Cψ + 1) :=
        mul_le_mul_of_nonneg_left (hj x hx) (abs_nonneg _)
      _ = (Cψ + 1) * |f x| := by ring
  have hminusBound : ∀ᶠ j in atTop, ∀ᵐ x ∂(volume.restrict K),
      ‖Fminus j x‖ ≤ (Cm + 1) * ‖f x‖ := by
    filter_upwards [hminusCoeffBound] with j hj
    filter_upwards [ae_restrict_mem hKmeas] with x hx
    change ‖f x * vMinus j (0, x)‖ ≤ _
    rw [Real.norm_eq_abs]
    calc
      |f x * vMinus j (0, x)| = |f x| * |vMinus j (0, x)| := abs_mul _ _
      _ ≤ |f x| * (Cm + 1) :=
        mul_le_mul_of_nonneg_left (hj x hx) (abs_nonneg _)
      _ = (Cm + 1) * |f x| := by ring
  -- Restrict the uniform convergence statements to time zero for pointwise convergence.
  have hplusPoint (x : Phase d) :
      Tendsto (fun j => ρ x * vPlus j (0, x)) atTop (𝓝 (ψ (0, x))) := by
    have hv : Tendsto (fun j => vPlus j (0, x)) atTop
        (𝓝 (ψ (0, x) / ρ x)) := by
      apply Metric.tendsto_nhds.mpr
      intro δ hδ
      filter_upwards [(Metric.tendstoUniformly_iff.mp hp) δ hδ] with j hj
      simpa [Real.dist_eq, abs_sub_comm] using hj (0, x)
    have hmul : Tendsto (fun j => ρ x * vPlus j (0, x)) atTop
        (𝓝 (ρ x * (ψ (0, x) / ρ x))) := tendsto_const_nhds.mul hv
    have hcancel : ρ x * (ψ (0, x) / ρ x) = ψ (0, x) := by
      field_simp [hρne x]
    simpa only [hcancel] using hmul
  have hminusPoint (x : Phase d) :
      Tendsto (fun j => vMinus j (0, x)) atTop (𝓝 (ψ (0, x) * ρ x)) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [(Metric.tendstoUniformly_iff.mp hm) δ hδ] with j hj
    simpa [Real.dist_eq, abs_sub_comm] using hj (0, x)
  have hplusLimit : ∀ᵐ x ∂(volume.restrict K),
      Tendsto (fun j => Fplus j x) atTop (𝓝 (Gplus x)) := by
    filter_upwards [] with x
    simpa [Fplus, Gplus] using tendsto_const_nhds.mul (hplusPoint x)
  have hminusLimit : ∀ᵐ x ∂(volume.restrict K),
      Tendsto (fun j => Fminus j x) atTop (𝓝 (Gminus x)) := by
    filter_upwards [] with x
    simpa [Fminus, Gminus] using tendsto_const_nhds.mul (hminusPoint x)
  -- Apply dominated convergence on K with Lebesgue measure.
  have hplusDCT : Tendsto
      (fun j => ∫ x, Fplus j x ∂(volume.restrict K)) atTop
      (𝓝 (∫ x, Gplus x ∂(volume.restrict K))) :=
    tendsto_integral_filter_of_dominated_convergence
      (fun x => (Cψ + 1) * ‖f x‖)
      (Filter.Eventually.of_forall fun j => (hFplusInt j).aestronglyMeasurable) hplusBound
      (by simpa [smul_eq_mul, mul_comm] using hfVolume.norm.const_mul (Cψ + 1))
      hplusLimit
  have hminusDCT : Tendsto
      (fun j => ∫ x, Fminus j x ∂(volume.restrict K)) atTop
      (𝓝 (∫ x, Gminus x ∂(volume.restrict K))) :=
    tendsto_integral_filter_of_dominated_convergence
      (fun x => (Cm + 1) * ‖f x‖)
      (Filter.Eventually.of_forall fun j => (hFminusInt j).aestronglyMeasurable) hminusBound
      (by simpa [smul_eq_mul, mul_comm] using hfVolume.norm.const_mul (Cm + 1))
      hminusLimit
  -- Rewrite weighted integrals using the Gibbs density formula.
  have hplusReweight (j : ℕ) :
      ∫ x, f x * vPlus j (0, x) ∂gibbs U ε = ∫ x, Fplus j x ∂volume := by
    have h := integral_withDensity_eq_integral_toReal_smul (μ := volume)
      ((ENNReal.continuous_ofReal.comp hρcont).measurable)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))
      (fun x => f x * vPlus j (0, x))
    calc
      ∫ x, f x * vPlus j (0, x) ∂gibbs U ε =
          ∫ x, f x * vPlus j (0, x) ∂volume.withDensity
            (fun x => ENNReal.ofReal (ρ x)) := by rw [← hρGibbs]
      _ = ∫ x, (ENNReal.ofReal (ρ x)).toReal • (f x * vPlus j (0, x)) ∂volume := h
      _ = ∫ x, Fplus j x ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with x
        simp [Fplus, smul_eq_mul, ENNReal.toReal_ofReal (le_of_lt (hρpos x))]
        ring
  have hminusReweight :
      ∫ x, Gminus x ∂volume = ∫ x, f x * ψ (0, x) ∂gibbs U ε := by
    have h := integral_withDensity_eq_integral_toReal_smul (μ := volume)
      ((ENNReal.continuous_ofReal.comp hρcont).measurable)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))
      (fun x => f x * ψ (0, x))
    calc
      ∫ x, Gminus x ∂volume =
          ∫ x, (ENNReal.ofReal (ρ x)).toReal • (f x * ψ (0, x)) ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with x
        simp [Gminus, smul_eq_mul, ENNReal.toReal_ofReal (le_of_lt (hρpos x))]
        ring
      _ = ∫ x, f x * ψ (0, x) ∂gibbs U ε := by
        symm
        rw [← hρGibbs]
        exact h
  -- The support hypotheses reduce each trace integral to K.
  have hplusTraceRewrite (j : ℕ) :
      ∫ x, f x * vPlus j (0, x) ∂gibbs U ε =
        ∫ x, Fplus j x ∂(volume.restrict K) := by
    rw [hplusReweight]
    exact weightedTestsEquivalenceInitialTraceIntegralRestrict K hKmeas
      (Fplus j) (by intro x hx; simp [Fplus, hvPlusZero j x hx])
  have hminusTraceRewrite (j : ℕ) :
      ∫ x, f x * vMinus j (0, x) ∂volume =
        ∫ x, Fminus j x ∂(volume.restrict K) := by
    exact weightedTestsEquivalenceInitialTraceIntegralRestrict K hKmeas
      (Fminus j) (by intro x hx; simp [Fminus, hvMinusZero j x hx])
  have hplusTarget :
      ∫ x, Gplus x ∂(volume.restrict K) = ∫ x, f x * ψ (0, x) ∂volume := by
    symm
    exact weightedTestsEquivalenceInitialTraceIntegralRestrict K hKmeas
      Gplus (by intro x hx; simp [Gplus, hψtraceZero x hx])
  have hminusTarget :
      ∫ x, Gminus x ∂(volume.restrict K) =
        ∫ x, f x * ψ (0, x) ∂gibbs U ε := by
    calc
      ∫ x, Gminus x ∂(volume.restrict K) = ∫ x, Gminus x ∂volume := by
        symm
        exact weightedTestsEquivalenceInitialTraceIntegralRestrict K hKmeas
          Gminus (by intro x hx; simp [Gminus, hψtraceZero x hx])
      _ = ∫ x, f x * ψ (0, x) ∂gibbs U ε := hminusReweight
  -- Assemble the two limits with their full-space endpoint integrals.
  constructor
  · rw [show (fun j => ∫ x, f x * vPlus j (0, x) ∂gibbs U ε) =
        (fun j => ∫ x, Fplus j x ∂(volume.restrict K)) from funext hplusTraceRewrite]
    rw [← hplusTarget]
    exact hplusDCT
  · rw [show (fun j => ∫ x, f x * vMinus j (0, x) ∂volume) =
        (fun j => ∫ x, Fminus j x ∂(volume.restrict K)) from funext hminusTraceRewrite]
    rw [← hminusTarget]
    exact hminusDCT

end GKEK.Internal.Cauchy

end
