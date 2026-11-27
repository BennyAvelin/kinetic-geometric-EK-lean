/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyGibbsMultiplier
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyMomentumCutoff
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyParabolicRegularity
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyWeightedEstimates
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleNonlinearLimit.ForceTestGradient

/-! # Force pairing in the nonlinear local chain rule limit -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

namespace GKEK.Internal.Cauchy

set_option linter.style.haveILetI false in
private theorem localChainNonlinearLimit_memLpToPseudoTopology
    {α : Type*} [MeasurableSpace α] {d : ℕ}
    (f : α → Pos d) (μ : Measure α)
    (hf : @MemLp α (Pos d) _ _ (PiLp.topologicalSpace 2 (fun _ : Fin d => ℝ)) f 2 μ) :
    @MemLp α (Pos d) _ _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace f 2 μ ∧
      @eLpNorm α (Pos d) _ (PiLp.topologicalSpace 2 (fun _ : Fin d => ℝ)) _ f 2 μ =
        @eLpNorm α (Pos d) _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ f 2 μ := by
  letI cauchyForcePairingSourcePiTopology : TopologicalSpace (Pos d) :=
    PiLp.topologicalSpace 2 (fun _ : Fin d => ℝ)
  have hsmPi : AEStronglyMeasurable f μ := hf.aestronglyMeasurable
  have haem : AEMeasurable f μ := hsmPi.aemeasurable
  have hnormPi : @eLpNorm α (Pos d) _
      (PiLp.topologicalSpace 2 (fun _ : Fin d => ℝ)) _ f 2 μ = eLpNorm' f 2 μ := by
    simpa using eLpNorm_eq_eLpNorm'
      (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞)) hsmPi
  letI cauchyForcePairingTargetPseudoTopology : TopologicalSpace (Pos d) :=
    PseudoMetricSpace.toUniformSpace.toTopologicalSpace
  have hsmPseudo : AEStronglyMeasurable f μ := by
    rw [aestronglyMeasurable_iff_aemeasurable_separable]
    refine ⟨haem, Set.univ, TopologicalSpace.isSeparable_univ_iff.mpr inferInstance, ?_⟩
    filter_upwards with x
    exact Set.mem_univ (f x)
  have hnormPseudo : @eLpNorm α (Pos d) _
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ f 2 μ = eLpNorm' f 2 μ := by
    simpa using eLpNorm_eq_eLpNorm'
      (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞)) hsmPseudo
  constructor
  · rw [memLp_iff, hnormPseudo, ← hnormPi]
    exact hf
  · calc
      @eLpNorm α (Pos d) _ (PiLp.topologicalSpace 2 (fun _ : Fin d => ℝ)) _ f 2 μ =
          eLpNorm' f 2 μ := hnormPi
      _ = @eLpNorm α (Pos d) _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ f 2 μ :=
          hnormPseudo.symm

set_option linter.style.haveILetI false in
private theorem localChainNonlinearLimit_memLpToPiTopology
    {α : Type*} [MeasurableSpace α] {d : ℕ}
    (f : α → Pos d) (μ : Measure α)
    (hf : @MemLp α (Pos d) _ _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace f 2 μ) :
    @MemLp α (Pos d) _ _ (PiLp.topologicalSpace 2 (fun _ : Fin d => ℝ)) f 2 μ ∧
      @eLpNorm α (Pos d) _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ f 2 μ =
        @eLpNorm α (Pos d) _ (PiLp.topologicalSpace 2 (fun _ : Fin d => ℝ)) _ f 2 μ := by
  letI cauchyForcePairingSourcePseudoTopology : TopologicalSpace (Pos d) :=
    PseudoMetricSpace.toUniformSpace.toTopologicalSpace
  have hsmPseudo : AEStronglyMeasurable f μ := hf.aestronglyMeasurable
  have haem : AEMeasurable f μ := hsmPseudo.aemeasurable
  have hnormPseudo : @eLpNorm α (Pos d) _
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ f 2 μ = eLpNorm' f 2 μ := by
    simpa using eLpNorm_eq_eLpNorm'
      (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞)) hsmPseudo
  letI cauchyForcePairingTargetPiTopology : TopologicalSpace (Pos d) :=
    PiLp.topologicalSpace 2 (fun _ : Fin d => ℝ)
  have hsmPi : AEStronglyMeasurable f μ := by
    rw [aestronglyMeasurable_iff_aemeasurable_separable]
    refine ⟨haem, Set.univ, TopologicalSpace.isSeparable_univ_iff.mpr inferInstance, ?_⟩
    filter_upwards with x
    exact Set.mem_univ (f x)
  have hnormPi : @eLpNorm α (Pos d) _
      (PiLp.topologicalSpace 2 (fun _ : Fin d => ℝ)) _ f 2 μ = eLpNorm' f 2 μ := by
    simpa using eLpNorm_eq_eLpNorm'
      (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞)) hsmPi
  constructor
  · rw [memLp_iff, hnormPi, ← hnormPseudo]
    exact hf
  · calc
      @eLpNorm α (Pos d) _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ f 2 μ =
          eLpNorm' f 2 μ := hnormPseudo
      _ = @eLpNorm α (Pos d) _ (PiLp.topologicalSpace 2 (fun _ : Fin d => ℝ)) _ f 2 μ :=
          hnormPi.symm

set_option linter.style.haveILetI false in
/-- The nonlinear limit step in the proof of Lemma (ca:lem:local-chain-rule), from the proof of the
nonlinear limit step in the proof of Lemma (ca:lem:local-chain-rule). The force commutator vanishes
when paired with the momentum gradient of the nonlinear Gibbs test. -/
theorem localChainNonlinearLimit_forcePairing {d : ℕ} (U : Pos d → ℝ) (ε : ℝ)
    (hε : 0 < ε) (D : Set (ℝ × Phase d)) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U)
    (K : Set (ℝ × Phase d)) (hK : IsCompact K)
    (u : ℝ × Phase d → ℝ)
    (hu : LocallyMemLpOn (volume.prod volume) D u)
    (G : ℝ × Phase d → Pos d) (hG : MemLp G 2 (volume.restrict K))
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : ℕ → {δ : ℝ // 0 < δ})
    (hguard : ∀ᶠ n in atTop, ∀ z ∈ K,
      Metric.closedBall z.2 (δ n).1 ⊆ {x : Phase d | (z.1, x) ∈ D})
    (M : ℝ)
    (hbound : ∀ᶠ n in atTop,
      (∀ᵐ z ∂(volume.restrict K),
        ‖spacetimePhaseMollify φ (δ n) u z.1 z.2‖ ≤ M) ∧
      AEStronglyMeasurable
        (fun z => spacetimePhaseMollify φ (δ n) u z.1 z.2) (volume.restrict K))
    (hgradConv : Tendsto
      (fun n => eLpNorm
        (fun z => gradP (fun y => spacetimePhaseMollify φ (δ n) u y.1 y.2) z - G z)
        2 (volume.restrict K)) atTop (𝓝 0))
    (hforceConv : Tendsto
      (fun n => eLpNorm
        (fun z => forceCommutator U φ (δ n) u z.1 z.2) 2 (volume.restrict K))
      atTop (𝓝 0)) :
    let v : ℕ → ℝ × Phase d → ℝ :=
      fun n z => spacetimePhaseMollify φ (δ n) u z.1 z.2
    Tendsto
      (fun n => ∫ z in K,
        inner ℝ (forceCommutator U φ (δ n) u z.1 z.2)
          (gradP (fun y => ψ y * deriv β (v n y) * gibbsDensity U ε y.2) z)
        ∂(volume.prod volume)) atTop (𝓝 0) := by
  classical
  let μ : Measure (ℝ × Phase d) := (volume.prod volume).restrict K
  let v : ℕ → ℝ × Phase d → ℝ :=
    fun n z => spacetimePhaseMollify φ (δ n) u z.1 z.2
  let ρ : ℝ × Phase d → ℝ := fun z => gibbsDensity U ε z.2
  let V : ℕ → ℝ × Phase d → Pos d := fun n z =>
    gradP (fun y => spacetimePhaseMollify φ (δ n) u y.1 y.2) z
  let a : ℕ → ℝ × Phase d → ℝ := fun n z => deriv β (v n z)
  let c : ℕ → ℝ × Phase d → ℝ := fun n z => deriv (deriv β) (v n z)
  let W : ℕ → ℝ × Phase d → Pos d := fun n => c n • V n
  let Q : ℕ → ℝ × Phase d → Pos d := fun n z =>
    (ψ z * ρ z) • W n z + (a n z * ρ z) • gradP ψ z -
      (ε⁻¹ * ψ z * a n z * ρ z) • z.2.p
  let F : ℕ → ℝ × Phase d → Pos d := fun n z =>
    forceCommutator U φ (δ n) u z.1 z.2
  let I : ℕ → ℝ := fun n =>
    ∫ z in K, inner ℝ (F n z)
      (gradP (fun y => ψ y * deriv β (v n y) * ρ y) z)
      ∂(volume.prod volume)
  have hGμ : MemLp G 2 μ := by
    change MemLp G 2 ((volume.prod volume).restrict K)
    simpa only [Measure.volume_eq_prod] using hG
  have hGpseudo := localChainNonlinearLimit_memLpToPseudoTopology G μ hGμ
  have hguardExists : ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ K,
      Metric.closedBall z.2 (δ n).1 ⊆ {x : Phase d | (z.1, x) ∈ D} :=
    Filter.eventually_atTop.1 hguard
  obtain ⟨N, hN⟩ := hguardExists
  have hKD : K ⊆ D := by
    intro z hz
    have hball := hN N le_rfl z hz
    have hcenter : z.2 ∈ Metric.closedBall z.2 (δ N).1 := by
      rw [Metric.mem_closedBall, dist_self]
      exact (δ N).2.le
    exact hball hcenter
  have hU : LocallyLipschitzOn (GKEK.projQ (Prod.snd '' D)) U := by
    simpa [GKEK.projQ] using hUloc
  have hρcont : ContinuousOn ρ D := by
    simpa [ρ] using
      (forceEnergyGibbsMultiplier U ε hε D hD hU ψ hψ).1
  have hρKcont : ContinuousOn ρ K := hρcont.mono hKD
  have hρsm : AEStronglyMeasurable ρ μ := by
    change AEStronglyMeasurable ρ ((volume.prod volume).restrict K)
    exact hρKcont.aestronglyMeasurable_of_isCompact hK hK.measurableSet
  obtain ⟨Bρ, hBρ⟩ := hK.exists_bound_of_continuousOn
    (continuous_norm.comp_continuousOn hρKcont)
  let Mρ : ℝ := max Bρ 0
  have hMρ : 0 ≤ Mρ := by dsimp [Mρ]; positivity
  have hρbound : ∀ᵐ z ∂μ, 0 ≤ ρ z ∧ ρ z ≤ Mρ := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    have hnorm : ‖ρ z‖ ≤ Mρ := by
      calc
        ‖ρ z‖ = ‖‖ρ z‖‖ := by simp
        _ ≤ Bρ := hBρ z hz
        _ ≤ Mρ := by dsimp [Mρ]; exact le_max_left _ _
    have hnonneg : 0 ≤ ρ z := by
      dsimp [ρ]
      exact le_of_lt (Real.exp_pos _)
    exact ⟨hnonneg, (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hnorm)⟩
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hgradψ : Continuous (gradP ψ) :=
    (forceEnergyMomentumCutoff ψ hψ).1
  have hmomentum : Continuous (fun z : ℝ × Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × Phase d => (WithLp.ofLp z.2).2)
    exact (WithLp.contDiff_ofLp.snd.comp
      (contDiff_snd : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2))).continuous
  have hψcont : Continuous ψ := hψ.continuous
  let R : ℝ := max M 0
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hβ1 : ContDiff ℝ 1 β := hβ.of_le (by norm_num)
  have hβderivCont : Continuous (deriv β) := hβ1.continuous_deriv_one
  have hβ2 : ContDiff ℝ 1 (deriv β) := hβ.deriv'
  have hβ2derivCont : Continuous (deriv (deriv β)) :=
    hβ2.continuous_deriv (by norm_num)
  obtain ⟨B₁₀, hB₁₀⟩ := (isCompact_Icc : IsCompact (Icc (-R) R)).exists_bound_of_continuousOn
    (continuous_norm.comp_continuousOn hβderivCont.continuousOn)
  obtain ⟨B₂₀, hB₂₀⟩ := (isCompact_Icc : IsCompact (Icc (-R) R)).exists_bound_of_continuousOn
    (continuous_norm.comp_continuousOn hβ2derivCont.continuousOn)
  let B₁ : ℝ := max B₁₀ 0
  let B₂ : ℝ := max B₂₀ 0
  have hB₁ : 0 ≤ B₁ := by dsimp [B₁]; positivity
  have hB₂ : 0 ≤ B₂ := by dsimp [B₂]; positivity
  have hβ'bound : ∀ x ∈ Icc (-R) R, ‖deriv β x‖ ≤ B₁ := by
    intro x hx
    calc
      ‖deriv β x‖ = ‖‖deriv β x‖‖ := by simp
      _ ≤ B₁₀ := hB₁₀ x hx
      _ ≤ B₁ := by dsimp [B₁]; exact le_max_left _ _
  have hβ''bound : ∀ x ∈ Icc (-R) R, ‖deriv (deriv β) x‖ ≤ B₂ := by
    intro x hx
    calc
      ‖deriv (deriv β) x‖ = ‖‖deriv (deriv β) x‖‖ := by simp
      _ ≤ B₂₀ := hB₂₀ x hx
      _ ≤ B₂ := by dsimp [B₂]; exact le_max_left _ _
  obtain ⟨C, hC, hweighted⟩ :=
    forceEnergyWeightedEstimates (volume.prod volume) K hK 1 ε one_pos hε ψ hψ.continuous
      (gradP ψ) (fun z : ℝ × Phase d => z.2.p) hgradψ hmomentum Mρ hMρ
  have hgradSmall : ∀ᶠ n in atTop,
      eLpNorm (V n - G) 2 (volume.restrict K) < 1 := by
    have hsmall := hgradConv.eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
    filter_upwards [hsmall] with n hn
    have heq : (fun z => gradP (fun y => spacetimePhaseMollify φ (δ n) u y.1 y.2) z - G z) =
        V n - G := by
      funext z
      rfl
    rw [heq] at hn
    exact hn
  have hfactorBound : ∀ᶠ n in atTop,
      (eLpNorm (a n) (⊤ : ℝ≥0∞) μ).toReal + (eLpNorm (W n) 2 μ).toReal ≤
        B₁ + B₂ * ((eLpNorm G 2 μ).toReal + 1) ∧
        MemLp (a n) (⊤ : ℝ≥0∞) μ ∧ MemLp (W n) 2 μ := by
    filter_upwards [hbound, hgradSmall] with n hn hbgrad
    have hvAEM : AEStronglyMeasurable (v n) μ := by
      simpa [μ, v, Measure.volume_eq_prod] using hn.2
    have hvbound : ∀ᵐ z ∂μ, ‖v n z‖ ≤ M := by
      simpa [μ, v, Measure.volume_eq_prod] using hn.1
    have hrange : ∀ᵐ z ∂μ, v n z ∈ Icc (-R) R := by
      filter_upwards [hvbound] with z hz
      apply abs_le.mp
      calc
        |v n z| = ‖v n z‖ := (Real.norm_eq_abs _).symm
        _ ≤ M := hz
        _ ≤ R := le_max_left _ _
    have haAEM : AEStronglyMeasurable (a n) μ :=
      hβderivCont.comp_aestronglyMeasurable hvAEM
    have hcAEM : AEStronglyMeasurable (c n) μ :=
      hβ2derivCont.comp_aestronglyMeasurable hvAEM
    have haBound : ∀ᵐ z ∂μ, ‖a n z‖ ≤ B₁ := by
      filter_upwards [hrange] with z hz
      exact hβ'bound (v n z) hz
    have hcBound : ∀ᵐ z ∂μ, ‖c n z‖ ≤ B₂ := by
      filter_upwards [hrange] with z hz
      exact hβ''bound (v n z) hz
    have haTop : MemLp (a n) (⊤ : ℝ≥0∞) μ := memLp_top_of_bound haAEM B₁ haBound
    have haTopNorm : eLpNorm (a n) (⊤ : ℝ≥0∞) μ ≤ ENNReal.ofReal B₁ := by
      simpa using (eLpNorm_le_of_ae_bound (p := (⊤ : ℝ≥0∞))
        haTop.aestronglyMeasurable haBound)
    have hdiffPi : @MemLp (ℝ × Phase d) (Pos d) _ _
        (PiLp.topologicalSpace 2 (fun _ : Fin d => ℝ)) (V n - G) 2 μ := by
      rw [memLp_iff]
      have hbgradμ : eLpNorm (V n - G) 2 μ < 1 := by
        simpa [μ, Measure.volume_eq_prod] using hbgrad
      exact lt_trans hbgradμ (by norm_num : (1 : ℝ≥0∞) < (∞ : ℝ≥0∞))
    have hVmemPi : @MemLp (ℝ × Phase d) (Pos d) _ _
        (PiLp.topologicalSpace 2 (fun _ : Fin d => ℝ)) (V n) 2 μ := by
      have hadd := hGμ.add hdiffPi
      have heq : (fun z => G z + (V n z - G z)) = V n := by
        funext z
        simp
      exact heq ▸ hadd
    have hVmemPseudo := localChainNonlinearLimit_memLpToPseudoTopology
      (V n) μ hVmemPi
    have hVnorm : eLpNorm (V n) 2 μ ≤ eLpNorm G 2 μ + 1 := by
      calc
        eLpNorm (V n) 2 μ = eLpNorm (fun z => G z + (V n z - G z)) 2 μ := by
          apply eLpNorm_congr_ae
          filter_upwards with z
          simp
        _ ≤ eLpNorm G 2 μ + eLpNorm (V n - G) 2 μ :=
          eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        _ ≤ eLpNorm G 2 μ + 1 := by
          gcongr
          exact hbgrad.le
    have hcTop : MemLp (c n) (⊤ : ℝ≥0∞) μ := memLp_top_of_bound hcAEM B₂ hcBound
    have hVmemPseudo' : @MemLp (ℝ × Phase d) (Pos d) _ _
        PseudoMetricSpace.toUniformSpace.toTopologicalSpace (V n) 2 μ := hVmemPseudo.1
    have hWmemPseudo : @MemLp (ℝ × Phase d) (Pos d) _ _
        PseudoMetricSpace.toUniformSpace.toTopologicalSpace (W n) 2 μ := by
      letI cauchyForcePairingFactorPseudoTopology : TopologicalSpace (Pos d) :=
        PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      simpa [W] using MemLp.smul hcTop hVmemPseudo'
    have hWmemPi := localChainNonlinearLimit_memLpToPiTopology (W n) μ hWmemPseudo
    have hVnormPseudo : @eLpNorm (ℝ × Phase d) (Pos d) _
        PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ (V n) 2 μ ≤
        @eLpNorm (ℝ × Phase d) (Pos d) _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace _
          G 2 μ + 1 := by
      calc
        @eLpNorm (ℝ × Phase d) (Pos d) _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace _
            (V n) 2 μ = eLpNorm (V n) 2 μ := hVmemPseudo.2.symm
        _ ≤ eLpNorm G 2 μ + 1 := hVnorm
        _ = @eLpNorm (ℝ × Phase d) (Pos d) _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace _
            G 2 μ + 1 := by rw [hGpseudo.2]
    have hWnormPseudo : @eLpNorm (ℝ × Phase d) (Pos d) _
        PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ (W n) 2 μ ≤
        eLpNorm (c n) (⊤ : ℝ≥0∞) μ *
          @eLpNorm (ℝ × Phase d) (Pos d) _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace _
            (V n) 2 μ := by
      letI cauchyForcePairingNormPseudoTopology : TopologicalSpace (Pos d) :=
        PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      simpa [W] using
        eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos
        (2 : ℝ≥0∞) (by norm_num)
    have hWnorm : eLpNorm (W n) 2 μ ≤
        eLpNorm (c n) (⊤ : ℝ≥0∞) μ * eLpNorm (V n) 2 μ := by
      calc
        eLpNorm (W n) 2 μ =
            @eLpNorm (ℝ × Phase d) (Pos d) _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace _
              (W n) 2 μ := hWmemPi.2.symm
        _ ≤ eLpNorm (c n) (⊤ : ℝ≥0∞) μ *
            @eLpNorm (ℝ × Phase d) (Pos d) _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace _
              (V n) 2 μ := hWnormPseudo
        _ = eLpNorm (c n) (⊤ : ℝ≥0∞) μ * eLpNorm (V n) 2 μ := by
          rw [hVmemPseudo.2.symm]
    have hcTopNorm : eLpNorm (c n) (⊤ : ℝ≥0∞) μ ≤ ENNReal.ofReal B₂ := by
      simpa using (eLpNorm_le_of_ae_bound (p := (⊤ : ℝ≥0∞))
        hcTop.aestronglyMeasurable hcBound)
    have hfiniteG : eLpNorm G 2 μ ≠ (∞ : ℝ≥0∞) := by
      exact hGμ.eLpNorm_ne_top
    have hfiniteSum : eLpNorm G 2 μ + 1 < (∞ : ℝ≥0∞) :=
      lt_top_iff_ne_top.mpr (ENNReal.add_ne_top.mpr ⟨hfiniteG, ENNReal.one_ne_top⟩)
    have hfiniteProd : ENNReal.ofReal B₂ * (eLpNorm G 2 μ + 1) < (∞ : ℝ≥0∞) :=
      lt_top_iff_ne_top.mpr
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfiniteSum.ne)
    have hWnorm' : eLpNorm (W n) 2 μ ≤ ENNReal.ofReal B₂ * (eLpNorm G 2 μ + 1) := by
      calc
        eLpNorm (W n) 2 μ ≤
            eLpNorm (c n) (⊤ : ℝ≥0∞) μ * eLpNorm (V n) 2 μ := hWnorm
        _ ≤ ENNReal.ofReal B₂ * (eLpNorm G 2 μ + 1) := by gcongr
    have hWnormReal : (eLpNorm (W n) 2 μ).toReal ≤
        B₂ * ((eLpNorm G 2 μ).toReal + 1) := by
      calc
        (eLpNorm (W n) 2 μ).toReal ≤
            (ENNReal.ofReal B₂ * (eLpNorm G 2 μ + 1)).toReal :=
          ENNReal.toReal_mono hfiniteProd.ne hWnorm'
        _ = B₂ * ((eLpNorm G 2 μ).toReal + 1) := by
          simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB₂,
            ENNReal.toReal_add hfiniteG ENNReal.one_ne_top]
    have haTopReal : (eLpNorm (a n) (⊤ : ℝ≥0∞) μ).toReal ≤ B₁ := by
      calc
        (eLpNorm (a n) ⊤ μ).toReal ≤ (ENNReal.ofReal B₁).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top haTopNorm
        _ = B₁ := ENNReal.toReal_ofReal hB₁
    exact ⟨add_le_add haTopReal hWnormReal, haTop, hWmemPi.1⟩
  have hpairBound : ∀ᶠ n in atTop,
      |I n| ≤ C * (eLpNorm (F n) 2 μ).toReal *
        (B₁ + B₂ * ((eLpNorm G 2 μ).toReal + 1)) := by
    filter_upwards [hguard, hfactorBound] with n hnGuard hfactorN
    have hreg := forceEnergyParabolicRegularity U D hD hU K hK φ hφ (δ n)
      hnGuard u hu
    rcases hreg with ⟨O, hO, hKO, hOD, hFloc, _hpartials, _hsmooth⟩
    have hFmem : MemLp (F n) 2 μ := by
      change MemLp (F n) 2 ((volume.prod volume).restrict K)
      simpa [F] using hFloc K hK hKO
    have hform := localChainNonlinearLimit_forceTestGradient U ε hε D hD K hK u hu
      β hβ ψ hψ1 φ hφ (δ n) hnGuard
    have hform' : ∀ᵐ z ∂μ,
        gradP (fun y => ψ y * deriv β (v n y) * ρ y) z = Q n z := by
      simpa [μ, v, ρ, Q, W, a, c, V, mul_assoc, Measure.volume_eq_prod] using hform
    have hIeq : I n = ∫ z in K, inner ℝ (F n z) (Q n z) ∂(volume.prod volume) := by
      dsimp [I]
      apply integral_congr_ae
      filter_upwards [hform'] with z hz
      rw [hz]
    have hweighted := hweighted ρ (a n) (W n) (F n) hρsm hρbound
      hfactorN.2.1 hfactorN.2.2 hFmem
    have hpair : |I n| ≤ C * (eLpNorm (F n) 2 μ).toReal *
        ((eLpNorm (a n) (⊤ : ℝ≥0∞) μ).toReal + (eLpNorm (W n) 2 μ).toReal) := by
      rw [hIeq]
      simpa [μ, ρ, W, a, c, V, Q, mul_assoc] using hweighted.1
    have hnonneg : 0 ≤ C * (eLpNorm (F n) 2 μ).toReal := by positivity
    exact hpair.trans (mul_le_mul_of_nonneg_left hfactorN.1 hnonneg)
  have hforceReal : Tendsto (fun n => (eLpNorm (F n) 2 μ).toReal) atTop (𝓝 0) := by
    have hconv : Tendsto (fun n => eLpNorm (F n) 2 μ) atTop (𝓝 0) := by
      simpa [F, μ, Measure.volume_eq_prod] using hforceConv
    exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hconv
  have hupper : Tendsto
      (fun n => C * (eLpNorm (F n) 2 μ).toReal *
        (B₁ + B₂ * ((eLpNorm G 2 μ).toReal + 1))) atTop (𝓝 0) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      hforceReal.const_mul
        (C * (B₁ + B₂ * ((eLpNorm G 2 μ).toReal + 1)))
  have hnorm : Tendsto (fun n => ‖I n‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.Eventually.of_forall fun n => norm_nonneg (I n))
      (hpairBound.mono fun n hn => by simpa [Real.norm_eq_abs] using hn)
  change Tendsto I atTop (𝓝 0)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
end GKEK.Internal.Cauchy

end
