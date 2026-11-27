/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRule.RawMollifiedBalance
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRule.RenormalizedIntegrability
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRule.IntegralMulLimit
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleNonlinearLimit
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleNonlinearLimit.GibbsTestData
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.ParabolicOperatorBounds

/-! # The weighted local chain rule on a product domain -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

namespace GKEK.Internal.Cauchy

private theorem localChainWeightedProduct_integral_eq_of_supportedOn
    {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (μ : Measure α) (A K : Set α) (hA : MeasurableSet A) (hKA : K ⊆ A)
    (f g : α → ℝ) (hSupport : tsupport g ⊆ K) :
    (∫ x in A, f x * g x ∂μ) = ∫ x in K, f x * g x ∂μ := by
  have hzero : ∀ x ∈ A \ (A ∩ K), f x * g x = 0 := by
    intro x hx
    have hxK : x ∉ K := fun hK => hx.2 ⟨hx.1, hK⟩
    have hnot : x ∉ tsupport g := fun h => hxK (hSupport h)
    have hg : g x = 0 := image_eq_zero_of_notMem_tsupport hnot
    simp [hg]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hA
    (by intro x hx; exact hx.1) hzero]
  rw [inter_eq_right.mpr hKA]

private theorem localChainWeightedProduct_shrinkingRadii {d : ℕ}
    (D : Set (Phase d)) (hD : IsOpen D)
    (K : Set (ℝ × Phase d)) (hK : IsCompact K)
    (hKD : Prod.snd '' K ⊆ D) :
    ∃ δ : ℕ → {r : ℝ // 0 < r},
      Tendsto (fun n => (δ n).1) atTop (𝓝 0) ∧
        ∀ n, ∀ z ∈ K, Metric.closedBall z.2 (δ n).1 ⊆ D := by
  let P : Set (Phase d) := Prod.snd '' K
  have hP : IsCompact P := hK.image continuous_snd
  obtain ⟨ρ, hρ, hρD⟩ := hP.exists_cthickening_subset_open hD hKD
  let δ : ℕ → {r : ℝ // 0 < r} := fun n =>
    ⟨ρ / (n + 1), div_pos hρ (by positivity)⟩
  have hlim : Tendsto (fun n => (δ n).1) atTop (𝓝 0) := by
    convert tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ρ using 1 <;>
      simp [δ, div_eq_mul_inv]
  refine ⟨δ, hlim, ?_⟩
  intro n z hz x hx
  apply hρD
  apply Metric.mem_cthickening_of_dist_le x z.2 ρ P ⟨z, hz, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have hle : (δ n).1 ≤ ρ := by
    dsimp [δ]
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 n
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    nlinarith [hρ]
  exact le_trans hx hle

private theorem localChainWeightedProduct_compactNeighborhood {d : ℕ}
    (I : Set ℝ) (D : Set (Phase d)) (hI : IsOpen I) (hD : IsOpen D)
    (K : Set (ℝ × Phase d)) (hK : IsCompact K) (hKO : K ⊆ I ×ˢ D) :
    ∃ K₁ : Set (ℝ × Phase d), IsCompact K₁ ∧ K ⊆ interior K₁ ∧
      K₁ ⊆ I ×ˢ D ∧
      ∃ δ : ℕ → {r : ℝ // 0 < r},
        Tendsto (fun n => (δ n).1) atTop (𝓝 0) ∧
          ∀ n, ∀ z ∈ K₁, Metric.closedBall z.2 (δ n).1 ⊆ D := by
  have hO : IsOpen (I ×ˢ D) := hI.prod hD
  obtain ⟨r, hr, hrsub⟩ := hK.exists_cthickening_subset_open hO hKO
  let K₁ : Set (ℝ × Phase d) := Metric.cthickening (r / 2) K
  have hK₁compact : IsCompact K₁ := hK.cthickening
  have hK₁inside : K₁ ⊆ I ×ˢ D := by
    exact (Metric.cthickening_mono (by linarith) K).trans hrsub
  have hKinterior : K ⊆ interior K₁ := by
    have hself : K ⊆ Metric.thickening (r / 4) K :=
      Metric.self_subset_thickening (by positivity) K
    have hthick : Metric.thickening (r / 4) K ⊆ interior K₁ := by
      exact (Metric.thickening_subset_interior_cthickening (r / 4) K).trans
        (interior_mono (Metric.cthickening_mono (by linarith) K))
    exact hself.trans hthick
  have hP : Prod.snd '' K₁ ⊆ D := by
    rintro x ⟨z, hz, rfl⟩
    exact (hK₁inside hz).2
  obtain ⟨δ, hδlim, hδ⟩ :=
    localChainWeightedProduct_shrinkingRadii D hD K₁ hK₁compact hP
  exact ⟨K₁, hK₁compact, hKinterior, hK₁inside, δ, hδlim, hδ⟩

/-- A step in the proof of Lemma (ca:lem:local-chain-rule): the Gibbs-weighted parabolic chain rule
on an open product domain. -/
theorem local_chain_weighted_product {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (direction : KineticOperatorDirection)
    (I : Set ℝ) (D : Set (Phase d)) (hI : IsOpen I) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (projQ D) U)
    (u s : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hEq : ∀ ψ, IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ I ×ˢ D →
      OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε u ψ =
        ∫ z in I ×ˢ D, s z * ψ z ∂(volume.prod volume))
    (hbounded : LocallyEssentiallyBoundedOn (volume.prod volume) (I ×ˢ D) u)
    (hs : LocallyMemLpOn (volume.prod volume) (I ×ˢ D) s)
    (hG : HasWeakMomentumGradientSpacetimeOn (I ×ˢ D) u G)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (ψ : ℝ × Phase d → ℝ) (hψ : IsSmoothCompactTimePhaseTest ψ)
    (hψD : tsupport ψ ⊆ I ×ˢ D) :
    GibbsWeightedParabolicTestPairing direction (I ×ˢ D) U γ ε
        (fun z => β (u z)) ψ =
      ∫ z in I ×ˢ D,
        (deriv β (u z) * s z - γ * ε * deriv (deriv β) (u z) * ‖G z‖ ^ 2) * ψ z
          ∂(volume.prod (gibbs U ε)) := by
  classical
  let K : Set (ℝ × Phase d) := tsupport ψ
  have hK : IsCompact K := hψ.2
  have hKK : K ⊆ I ×ˢ D := hψD
  obtain ⟨K₁, hK₁, hKK₁, hK₁D, δ, hδlim, hδ⟩ :=
    localChainWeightedProduct_compactNeighborhood I D hI hD K hK hKK
  have hKsubsetK₁ : K ⊆ K₁ := hKK₁.trans interior_subset
  have hUlocSpacetime :
      LocallyLipschitzOn (Phase.q '' (Prod.snd '' (I ×ˢ D))) U := by
    apply hUloc.mono
    rintro q ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z.2, hz.2, rfl⟩
  have hδK : ∀ᶠ n in atTop, ∀ z ∈ K,
      Metric.closedBall z.2 (δ n).1 ⊆ {x : Phase d | (z.1, x) ∈ I ×ˢ D} := by
    filter_upwards [] with n
    intro z hz x hx
    exact ⟨(hKK hz).1, (hδ n z (hKsubsetK₁ hz)) hx⟩
  have hboundedNL : LocallyEssentiallyBoundedOn volume (I ×ˢ D) u := by
    simpa only [Measure.volume_eq_prod] using hbounded
  have hgraph :
      LocallyMemLpOn (volume.prod volume) (I ×ˢ D) u ∧
        LocallyMemLpOn (volume.prod volume) (I ×ˢ D) s ∧
        LocallyMemLpOn (volume.prod volume) (I ×ˢ D) G := by
    refine ⟨?_, hs, ?_⟩
    · simpa only [Measure.volume_eq_prod] using hG.2.2.1
    · simpa only [Measure.volume_eq_prod] using hG.2.2.2.1
  let v : ℕ → ℝ × Phase d → ℝ := fun n z =>
    spacetimePhaseMollify φ (δ n) u z.1 z.2
  let sδ : ℕ → ℝ × Phase d → ℝ := fun n z =>
    spacetimePhaseMollify φ (δ n) s z.1 z.2
  let cδ : ℕ → ℝ × Phase d → ℝ := fun n z =>
    commutator u direction γ φ (δ n) z.1 z.2
  let gδ : ℕ → ℝ × Phase d → Pos d := fun n z =>
    GKEK.gradP (v n) z
  let sourceδ : ℕ → ℝ × Phase d → ℝ := fun n z =>
    deriv β (v n z) * sδ n z
  let energyδ : ℕ → ℝ × Phase d → ℝ := fun n z =>
    deriv (deriv β) (v n z) * ‖gδ n z‖ ^ 2
  let source : ℝ × Phase d → ℝ := fun z => deriv β (u z) * s z
  let energy : ℝ × Phase d → ℝ := fun z =>
    deriv (deriv β) (u z) * ‖G z‖ ^ 2
  let op : ℝ × Phase d → ℝ := fun z =>
    -dT ψ z - gibbsAdjointTestOperator direction U γ ε ψ z
  let μK : Measure (ℝ × Phase d) := (volume.prod volume).restrict K
  let νK : Measure (ℝ × Phase d) := (volume.prod (gibbs U ε)).restrict K
  let lhsSeq : ℕ → ℝ := fun n =>
    ∫ z in K, β (v n z) * op z ∂(volume.prod (gibbs U ε))
  let energySeq : ℕ → ℝ := fun n =>
    ∫ z in K, ψ z * deriv (deriv β) (v n z) * ‖gδ n z‖ ^ 2
      ∂(volume.prod (gibbs U ε))
  let sourceSeq : ℕ → ℝ := fun n => ∫ z, ψ z * sourceδ n z ∂νK
  let sourceRawSeq : ℕ → ℝ := fun n => ∫ z,
    ψ z * deriv β (v n z) * (sδ n z - cδ n z) ∂νK
  let commSeq : ℕ → ℝ := fun n => ∫ z,
    ψ z * deriv β (v n z) * cδ n z ∂νK
  let forceSeq : ℕ → ℝ := fun n => ∫ z in K,
    inner ℝ (forceCommutator U φ (δ n) u z.1 z.2)
      (GKEK.gradP (fun y => ψ y * deriv β (v n y) * gibbsDensity U ε y.2) z)
      ∂(volume.prod volume)
  have hNL := localChainRuleNonlinearLimit U γ ε hγ hε direction (I ×ˢ D)
    (hI.prod hD) hUlocSpacetime K hK hKK u s G hboundedNL hEq hgraph hG β hβ
    φ hφ δ hδlim hδK
  rcases hNL with ⟨huConvNL, hsConvNL, hcConvNL, hforceL2ConvNL, hEventuallyMemNL,
    huMemNL, hGMemNL, hNLtail⟩
  rcases hNLtail with ⟨hGradConvNL, henergyConvNL, hsourceConvNL,
    hcommNL, hforceNL, hlhsNL⟩
  have hvConv : Tendsto (fun n => eLpNorm (v n - u) 2 (volume.restrict K))
      atTop (𝓝 0) := by
    simpa [v] using huConvNL
  have hsδConv : Tendsto (fun n => eLpNorm (sδ n - s) 2 (volume.restrict K))
      atTop (𝓝 0) := by
    simpa [sδ] using hsConvNL
  have hcConv : Tendsto (fun n => eLpNorm (cδ n) 2 (volume.restrict K))
      atTop (𝓝 0) := by
    simpa [cδ] using hcConvNL
  have henergyConv : Tendsto (fun n => eLpNorm (energyδ n - energy) 1
      (volume.restrict K)) atTop (𝓝 0) := by
    change Tendsto (fun n => eLpNorm (fun z =>
      deriv (deriv β) (v n z) * ‖gδ n z‖ ^ 2 - energy z) 1
      (volume.restrict K)) atTop (𝓝 0)
    simpa [energyδ, energy, gδ, v] using henergyConvNL
  have hsourceConv : Tendsto (fun n => eLpNorm (sourceδ n - source) 1
      (volume.restrict K)) atTop (𝓝 0) := by
    change Tendsto (fun n => eLpNorm (fun z =>
      deriv β (v n z) * sδ n z - source z) 1
      (volume.restrict K)) atTop (𝓝 0)
    simpa [sourceδ, source, sδ, v] using hsourceConvNL
  have hcommConv : Tendsto (fun n => ∫ z in K,
      ψ z * deriv β (v n z) * gibbsDensity U ε z.2 * cδ n z
        ∂(volume.prod volume)) atTop (𝓝 0) := by
    simpa [v, cδ] using hcommNL ψ hψ subset_rfl
  have hforceConv : Tendsto forceSeq atTop (𝓝 0) := by
    simpa [forceSeq, v] using hforceNL ψ hψ subset_rfl
  have hlhsConv : Tendsto lhsSeq atTop
      (𝓝 (∫ z in K, β (u z) * op z ∂(volume.prod (gibbs U ε)))) := by
    simpa [lhsSeq, op, v] using hlhsNL ψ hψ subset_rfl
  let instCauchyLocalChainWeightedProductFiniteLebesgue : IsFiniteMeasure μK := by
    refine ⟨?_⟩
    simpa [μK] using hK.measure_lt_top
  have hψboundAux := hK.exists_bound_of_continuousOn hψ.1.continuous.continuousOn
  obtain ⟨Bψ, hBψ⟩ := hψboundAux
  have hψAEM : AEStronglyMeasurable ψ μK := by
    exact hψ.1.continuous.measurable.aestronglyMeasurable.mono_measure
      (Measure.restrict_le_self : μK ≤ volume.prod volume)
  have hψbound : ∀ᵐ z ∂μK, ‖ψ z‖ ≤ Bψ := by
    apply (ae_restrict_iff' hK.measurableSet).2
    exact Filter.Eventually.of_forall (fun z hz => hBψ z hz)
  have hψTop : MemLp ψ (⊤ : ℝ≥0∞) μK :=
    memLp_top_of_bound hψAEM Bψ hψbound
  have hUcont : ContinuousOn U (Phase.q '' (Prod.snd '' K)) := by
    apply hUloc.continuousOn.mono
    rintro q ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z.2, (hKK hz).2, rfl⟩
  have hDensity := local_chain_compact_gibbs_density U ε hε K hK hUcont
  let ρENN : ℝ × Phase d → ℝ≥0∞ := fun z => ENNReal.ofReal (gibbsDensity U ε z.2)
  have hρENNmeas : AEMeasurable ρENN μK := by
    simpa [ρENN, μK] using hDensity.1
  have hDensityMeasure : νK = μK.withDensity ρENN := by
    simpa [μK, νK, ρENN, Measure.volume_eq_prod] using hDensity.2
  have hρfinite : ∀ᵐ z ∂μK, ρENN z < ⊤ :=
    Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top
  have hρtoReal (z : ℝ × Phase d) : (ρENN z).toReal = gibbsDensity U ε z.2 := by
    exact ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _))
  have hData := localChainNonlinearLimit_gibbsTestData U γ ε hγ hε direction
    (I ×ˢ D) (hI.prod hD) hUlocSpacetime K hK hKK ψ hψ hψD
  have hData' : (∃ C : NNReal, νK ≤ (C : ℝ≥0∞) • μK) ∧ MemLp op 2 νK := by
    simpa [νK, μK, op, Measure.volume_eq_prod] using hData
  obtain ⟨C, hdom⟩ := hData'.1
  have hCfinite : (C : ℝ≥0∞) ≠ ⊤ := by simp
  have hrenorm := local_chain_renormalized_locallyIntegrable
    (volume.prod volume) (I ×ˢ D) (hI.prod hD) u s G hbounded hs hG.2.2.2.1 β hβ
  have hsourceK : Integrable source μK := by
    change IntegrableOn source K (volume.prod volume)
    exact hrenorm.2.1.integrableOn_compact_subset hKK hK
  have henergyK : Integrable energy μK := by
    change IntegrableOn energy K (volume.prod volume)
    exact hrenorm.2.2.integrableOn_compact_subset hKK hK
  have hsourceWeighted : Integrable (fun z => ψ z * source z) νK := by
    have hsourceLeb : Integrable (fun z => ψ z * source z) μK := by
      simpa [mul_comm] using hsourceK.bdd_mul hψAEM hψbound
    exact hsourceLeb.of_measure_le_smul hCfinite hdom
  have henergyWeighted : Integrable (fun z => ψ z * energy z) νK := by
    have henergyLeb : Integrable (fun z => ψ z * energy z) μK := by
      simpa [mul_comm] using henergyK.bdd_mul hψAEM hψbound
    exact henergyLeb.of_measure_le_smul hCfinite hdom
  have hsourceSeqMem : ∀ᶠ n in atTop, Integrable (sourceδ n) μK := by
    have hsmall : ∀ᶠ n in atTop, eLpNorm (sourceδ n - source) 1 μK < 1 :=
      hsourceConv.eventually (Iio_mem_nhds (by norm_num))
    filter_upwards [hsmall] with n hn
    have hdiff : Integrable (sourceδ n - source) μK := by
      rw [← memLp_one_iff_integrable, memLp_iff]
      exact hn.trans ENNReal.one_lt_top
    have hsum := hdiff.add hsourceK
    simpa [sourceδ, source] using hsum
  have henergySeqMem : ∀ᶠ n in atTop, Integrable (energyδ n) μK := by
    have hsmall : ∀ᶠ n in atTop, eLpNorm (energyδ n - energy) 1 μK < 1 :=
      henergyConv.eventually (Iio_mem_nhds (by norm_num))
    filter_upwards [hsmall] with n hn
    have hdiff : Integrable (energyδ n - energy) μK := by
      rw [← memLp_one_iff_integrable, memLp_iff]
      exact hn.trans ENNReal.one_lt_top
    have hsum := hdiff.add henergyK
    simpa [energyδ, energy] using hsum
  have hsourceSeqWeightedInt : ∀ᶠ n in atTop,
      Integrable (fun z => ψ z * sourceδ n z) νK := by
    filter_upwards [hsourceSeqMem] with n hn
    have hLeb : Integrable (fun z => ψ z * sourceδ n z) μK := by
      simpa [mul_comm] using hn.bdd_mul hψAEM hψbound
    exact hLeb.of_measure_le_smul hCfinite hdom
  have henergySeqWeightedInt : ∀ᶠ n in atTop,
      Integrable (fun z => ψ z * energyδ n z) νK := by
    filter_upwards [henergySeqMem] with n hn
    have hLeb : Integrable (fun z => ψ z * energyδ n z) μK := by
      simpa [mul_comm] using hn.bdd_mul hψAEM hψbound
    exact hLeb.of_measure_le_smul hCfinite hdom
  have hsourceIntegralConv := local_chain_integral_mul_tendsto_of_eLpNorm
    μK νK C hdom ψ source sourceδ hψTop hsourceWeighted hsourceConv
  have henergyIntegralConv := local_chain_integral_mul_tendsto_of_eLpNorm
    μK νK C hdom ψ energy energyδ hψTop henergyWeighted henergyConv
  have hMollBound := localChainRuleNonlinearLimit_mollificationBound
    (I ×ˢ D) (hI.prod hD) K hK hKK u hgraph.1 hbounded φ hφ δ hδlim
  obtain ⟨M, hM, hMollBound⟩ := hMollBound
  have hβ' : Continuous (deriv β) := hβ.continuous_deriv (by norm_num)
  have hIcc : IsCompact (Icc (-M) M) := isCompact_Icc
  obtain ⟨Bβ, hBβ⟩ := hIcc.exists_bound_of_continuousOn hβ'.norm.continuousOn
  have hβvTop : ∀ᶠ n in atTop,
      MemLp (fun z => deriv β (v n z)) (⊤ : ℝ≥0∞) μK := by
    filter_upwards [hMollBound] with n hn
    have hmeas : AEStronglyMeasurable (fun z => deriv β (v n z)) μK :=
      hβ'.comp_aestronglyMeasurable hn.2.aestronglyMeasurable
    have hbound : ∀ᵐ z ∂μK, ‖deriv β (v n z)‖ ≤ max Bβ 0 := by
      filter_upwards [hn.1] with z hz
      have hvIcc : v n z ∈ Icc (-M) M := by
        rw [mem_Icc]
        have habs : |v n z| ≤ M := by simpa only [Real.norm_eq_abs] using hz
        exact abs_le.mp habs
      have hloc := hBβ (v n z) hvIcc
      simpa only [norm_norm] using hloc.trans (le_max_left Bβ 0)
    exact memLp_top_of_bound hmeas (max Bβ 0) hbound
  have hplainCoeffTop : ∀ᶠ n in atTop,
      MemLp (fun z => ψ z * deriv β (v n z)) (⊤ : ℝ≥0∞) μK := by
    filter_upwards [hβvTop] with n hn
    exact hψTop.mul hn
  have hcMem : ∀ᶠ n in atTop, MemLp (cδ n) 2 μK := by
    have hsmall : ∀ᶠ n in atTop, eLpNorm (cδ n) 2 μK < 1 :=
      hcConv.eventually (Iio_mem_nhds (by norm_num))
    filter_upwards [hsmall] with n hn
    rw [memLp_iff]
    exact hn.trans ENNReal.one_lt_top
  have hcommPlainInt : ∀ᶠ n in atTop,
      Integrable (fun z => ψ z * deriv β (v n z) * cδ n z) νK := by
    filter_upwards [hplainCoeffTop, hcMem] with n ha hc
    have hcInt : Integrable (cδ n) μK := hc.integrable (by norm_num)
    have haBound := ae_le_lpNorm_exponent_top ha
    have hLeb := hcInt.bdd_mul ha.aestronglyMeasurable haBound
    have hLeb' : Integrable (fun z => ψ z * deriv β (v n z) * cδ n z) μK := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using hLeb
    exact hLeb'.of_measure_le_smul hCfinite hdom
  have hcommReweight (n : ℕ) :
      commSeq n = ∫ z,
        ψ z * deriv β (v n z) * gibbsDensity U ε z.2 * cδ n z
          ∂μK := by
    change (∫ z, ψ z * deriv β (v n z) * cδ n z ∂νK) = _
    rw [hDensityMeasure, integral_withDensity_eq_integral_toReal_smul₀
      hρENNmeas hρfinite]
    apply integral_congr_ae
    filter_upwards [] with z
    simp only [smul_eq_mul, hρtoReal]
    ring
  have hcommSeqConv : Tendsto commSeq atTop (𝓝 0) := by
    apply hcommConv.congr'
    filter_upwards [] with n
    exact (hcommReweight n).symm
  have hraw (n : ℕ) : lhsSeq n + γ * ε * energySeq n =
      sourceRawSeq n - (if direction = .forward then 1 else -1) *
        (∫ z in K,
          inner ℝ (forceCommutator U φ (δ n) u z.1 z.2)
            (GKEK.gradP (fun y => ψ y * deriv β (v n y) * gibbsDensity U ε y.2) z)
          ∂(volume.prod volume)) := by
    by_cases hdir : direction = .forward
    · have hh := local_chain_raw_mollified_balance U γ ε hγ hε direction I D hI hD hUloc
        K K₁ hK hK₁ hKK₁ hK₁D u s G hEq hbounded hs hG φ hφ (δ n) (hδ n)
        β hβ ψ hψ subset_rfl
      simpa [lhsSeq, energySeq, sourceRawSeq, νK, op, v, sδ, cδ, gδ, energyδ,
        forceSeq, hdir] using hh
    · have hh := local_chain_raw_mollified_balance U γ ε hγ hε direction I D hI hD hUloc
        K K₁ hK hK₁ hKK₁ hK₁D u s G hEq hbounded hs hG φ hφ (δ n) (hδ n)
        β hβ ψ hψ subset_rfl
      simpa [lhsSeq, energySeq, sourceRawSeq, νK, op, v, sδ, cδ, gδ, energyδ,
        forceSeq, hdir] using hh
  have hsourceRawEq : ∀ᶠ n in atTop,
      sourceRawSeq n = sourceSeq n - commSeq n := by
    filter_upwards [hsourceSeqWeightedInt, hcommPlainInt] with n hsrc hcomm
    dsimp [sourceRawSeq, sourceSeq, commSeq, sourceδ]
    change (∫ z, ψ z * deriv β (v n z) * (sδ n z - cδ n z) ∂νK) =
      (∫ z, ψ z * sourceδ n z ∂νK) -
        (∫ z, ψ z * deriv β (v n z) * cδ n z ∂νK)
    rw [← integral_sub hsrc hcomm]
    apply integral_congr_ae
    filter_upwards [] with z
    simp [sourceδ]
    ring
  have hsourceRawConv : Tendsto sourceRawSeq atTop
      (𝓝 (∫ z, ψ z * source z ∂νK)) := by
    have h := hsourceIntegralConv.sub hcommSeqConv
    have hEq : (fun n => sourceSeq n - commSeq n) =ᶠ[atTop] sourceRawSeq := by
      filter_upwards [hsourceRawEq] with n hn
      exact hn.symm
    have hh := h.congr' hEq
    simpa using hh
  have henergySeqConv : Tendsto energySeq atTop
      (𝓝 (∫ z, ψ z * energy z ∂νK)) := by
    have hseqEq (n : ℕ) : energySeq n =
        ∫ z, ψ z * energyδ n z ∂νK := by
      dsimp [energySeq, energyδ, gδ, v, νK]
      apply integral_congr_ae
      filter_upwards [] with z
      ring
    have hEq : (fun n => ∫ z, ψ z * energyδ n z ∂νK) =ᶠ[atTop] energySeq := by
      filter_upwards [] with n
      exact (hseqEq n).symm
    exact henergyIntegralConv.congr' hEq
  have hrawLeftConv : Tendsto (fun n => lhsSeq n + γ * ε * energySeq n)
      atTop (𝓝 ((∫ z in K, β (u z) * op z ∂(volume.prod (gibbs U ε))) +
        γ * ε * (∫ z, ψ z * energy z ∂νK))) := by
    have hγε : Tendsto (fun _ : ℕ => γ * ε) atTop (𝓝 (γ * ε)) := tendsto_const_nhds
    have hh := hlhsConv.add (hγε.mul henergySeqConv)
    exact hh
  have hforceRawConv : Tendsto
      (fun n => (if direction = .forward then 1 else -1) * forceSeq n)
      atTop (𝓝 0) := by
    convert hforceConv.const_mul (if direction = .forward then 1 else -1) using 1;
      simp [mul_comm]
  have hrawRightConv : Tendsto (fun n => sourceSeq n - commSeq n -
      (if direction = .forward then 1 else -1) * forceSeq n)
      atTop (𝓝 (∫ z, ψ z * source z ∂νK)) := by
    have h := (hsourceIntegralConv.sub hcommSeqConv).sub hforceRawConv
    simpa using h
  have hrawRightEq : ∀ᶠ n in atTop,
      lhsSeq n + γ * ε * energySeq n =
        sourceSeq n - commSeq n -
          (if direction = .forward then 1 else -1) * forceSeq n := by
    filter_upwards [hsourceRawEq] with n hn
    have hrawn := hraw n
    rw [hn] at hrawn
    simpa [forceSeq] using hrawn
  have hrawLeftConv' : Tendsto (fun n => lhsSeq n + γ * ε * energySeq n)
      atTop (𝓝 (∫ z, ψ z * source z ∂νK)) := by
    apply hrawRightConv.congr'
    filter_upwards [hrawRightEq] with n hn
    exact hn.symm
  have hlimitEq := tendsto_nhds_unique hrawLeftConv' hrawLeftConv
  have hcompactEq :
      (∫ z in K, β (u z) * op z ∂(volume.prod (gibbs U ε))) =
        ∫ z in K, (source z - γ * ε * energy z) * ψ z
          ∂(volume.prod (gibbs U ε)) := by
    have hsrc : Integrable (fun z => ψ z * source z) νK := hsourceWeighted
    have hene : Integrable (fun z => ψ z * energy z) νK := henergyWeighted
    have hscalar :
        (∫ z, ψ z * source z ∂νK) -
          γ * ε * (∫ z, ψ z * energy z ∂νK) =
          ∫ z, (source z - γ * ε * energy z) * ψ z ∂νK := by
      calc
        _ = (∫ z, ψ z * source z ∂νK) -
            ∫ z, (γ * ε) * (ψ z * energy z) ∂νK := by rw [integral_const_mul]
        _ = ∫ z, ψ z * source z - (γ * ε) * (ψ z * energy z) ∂νK := by
            rw [← integral_sub hsrc (hene.const_mul (γ * ε))]
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [] with z
          ring
    have hlim := hlimitEq
    have hleft :
        (∫ z, ψ z * source z ∂νK) - γ * ε *
          (∫ z, ψ z * energy z ∂νK) =
        ∫ z, (source z - γ * ε * energy z) * ψ z ∂νK := hscalar
    have hlim' :
        (∫ z in K, β (u z) * op z ∂(volume.prod (gibbs U ε))) +
          γ * ε * (∫ z, ψ z * energy z ∂νK) =
        ∫ z, ψ z * source z ∂νK := by
      simpa [νK] using hlimitEq.symm
    have :
        ∫ z in K, β (u z) * op z ∂(volume.prod (gibbs U ε)) =
          ∫ z, (source z - γ * ε * energy z) * ψ z ∂νK := by
      linarith
    simpa [νK] using this
  have hOpData := weightedTestsEquivalenceParabolicOperatorData U γ ε hγ hε
    (I ×ˢ D) (hI.prod hD) hUlocSpacetime direction ψ hψ hψD
  have hOpSupport : tsupport op ⊆ K := by
    exact hOpData.2.2.1
  have hLhsDomain :
      GibbsWeightedParabolicTestPairing direction (I ×ˢ D) U γ ε
        (fun z => β (u z)) ψ =
          ∫ z in K, β (u z) * op z ∂(volume.prod (gibbs U ε)) := by
    change (∫ z in I ×ˢ D, β (u z) * op z
      ∂(volume.prod (gibbs U ε))) = _
    exact localChainWeightedProduct_integral_eq_of_supportedOn
      (volume.prod (gibbs U ε)) (I ×ˢ D) K (hI.prod hD).measurableSet hKK
      (fun z => β (u z)) op hOpSupport
  have hRhsDomain :
      (∫ z in I ×ˢ D,
        (deriv β (u z) * s z - γ * ε * deriv (deriv β) (u z) * ‖G z‖ ^ 2) * ψ z
        ∂(volume.prod (gibbs U ε))) =
          ∫ z in K,
            (deriv β (u z) * s z - γ * ε * deriv (deriv β) (u z) * ‖G z‖ ^ 2) * ψ z
            ∂(volume.prod (gibbs U ε)) := by
    exact localChainWeightedProduct_integral_eq_of_supportedOn
      (volume.prod (gibbs U ε)) (I ×ˢ D) K (hI.prod hD).measurableSet hKK
      (fun z => deriv β (u z) * s z -
        γ * ε * deriv (deriv β) (u z) * ‖G z‖ ^ 2) ψ (by exact subset_rfl)
  have hcompactEq' :
      (∫ z in K, β (u z) * op z ∂(volume.prod (gibbs U ε))) =
        ∫ z in K,
          (deriv β (u z) * s z - γ * ε * deriv (deriv β) (u z) * ‖G z‖ ^ 2) * ψ z
            ∂(volume.prod (gibbs U ε)) := by
    rw [hcompactEq]
    apply integral_congr_ae
    filter_upwards [] with z
    dsimp [source, energy]
    ring
  change GibbsWeightedParabolicTestPairing direction (I ×ˢ D) U γ ε
      (fun z => β (u z)) ψ =
        ∫ z in I ×ˢ D,
          (deriv β (u z) * s z - γ * ε * deriv (deriv β) (u z) * ‖G z‖ ^ 2) * ψ z
          ∂(volume.prod (gibbs U ε))
  rw [hLhsDomain, hRhsDomain]
  exact hcompactEq'

end GKEK.Internal.Cauchy

end
