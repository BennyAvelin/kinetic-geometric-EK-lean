/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs
public import GeometricKineticEK.Helper.Capacity.CaLemKineticWeakCapacityFullPenaltyCauchy
public import GeometricKineticEK.Helper.Capacity.CaLemKineticWeakCapacityGradientAndAeValues
public import GeometricKineticEK.Helper.Capacity.CaLemKineticWeakCapacityPointwiseTerminalInteriors
public import GeometricKineticEK.Helper.Capacity.CaLemKineticWeakCapacityExteriorHolder
public import GeometricKineticEK.Helper.Capacity.CaEqKineticEquilibrium
public import GeometricKineticEK.Helper.Capacity.CaEqKineticWeakCapacity
public import GeometricKineticEK.Helper.Capacity.CaLemKineticWeakCapacityC2Tests
public import GeometricKineticEK.Helper.Capacity.CaEqKineticReversal
public import GeometricKineticEK.Helper.Capacity.CaLemKineticSelectedFamilyIdentification
public import GeometricKineticEK.Helper.Capacity.CaLemKineticSelectedFamily
public import GeometricKineticEK.Helper.Capacity.CaLemKineticSoftTerminalBoundariesNull
public import GeometricKineticEK.Helper.Capacity.CaEqKineticSoftMassEquality
public import GeometricKineticEK.Helper.Capacity.CaReflectionDomainClosure
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticAdjointTransfer

/-! # Whole-space equilibrium potentials and weak capacity -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Capacity

private theorem kineticWeakCapacitySourceDensityIntegral {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (ε : ℝ) (_hε : 0 < ε)
    (f : GKEK.Phase d → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (φ : GKEK.Phase d → ℝ) :
    ∫ x, φ x / GKEK.gibbsDensity U ε x ∂
        (GKEK.gibbs U ε).withDensity (fun x => ENNReal.ofReal (f x)) =
      ∫ x, f x * φ x ∂volume := by
  let ρ : GKEK.Phase d → ℝ := GKEK.gibbsDensity U ε
  have hρpos (x : GKEK.Phase d) : 0 < ρ x := by
    simp [ρ, GKEK.gibbsDensity, Real.exp_pos]
  have hρcont : Continuous ρ := by
    have hUcont : Continuous U := hUlip.continuous
    have hq : Continuous (fun x : GKEK.Phase d => x.q) :=
      WithLp.continuous_fst 2 _ _
    have hp : Continuous (fun x : GKEK.Phase d => x.p) :=
      WithLp.continuous_snd 2 _ _
    have hham : Continuous (GKEK.ham U) := by
      change Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
      exact (hUcont.comp hq).add (((continuous_norm.comp hp).pow 2).div_const 2)
    dsimp [ρ, GKEK.gibbsDensity]
    exact Real.continuous_exp.comp (hham.neg.div_const ε)
  have hfdensity : Measurable (fun x => ENNReal.ofReal (f x)) :=
    ENNReal.measurable_ofReal.comp hf
  have hρdensity : Measurable (fun x => ENNReal.ofReal (ρ x)) :=
    ENNReal.measurable_ofReal.comp hρcont.measurable
  have hsoftInt :
      ∫ x, φ x / ρ x ∂(GKEK.gibbs U ε).withDensity (fun x => ENNReal.ofReal (f x)) =
        ∫ x, (ENNReal.ofReal (f x)).toReal • (φ x / ρ x) ∂GKEK.gibbs U ε :=
    integral_withDensity_eq_integral_toReal_smul₀ (μ := GKEK.gibbs U ε)
      hfdensity.aemeasurable (ae_of_all _ fun x => ENNReal.ofReal_lt_top) (fun x => φ x / ρ x)
  have hgibbs : GKEK.gibbs U ε = volume.withDensity (fun x => ENNReal.ofReal (ρ x)) := rfl
  have hbaseInt :
      ∫ x, (ENNReal.ofReal (f x)).toReal * (φ x / ρ x) ∂volume.withDensity
          (fun x => ENNReal.ofReal (ρ x)) =
        ∫ x, (ENNReal.ofReal (ρ x)).toReal •
          ((ENNReal.ofReal (f x)).toReal * (φ x / ρ x)) ∂volume :=
    integral_withDensity_eq_integral_toReal_smul₀ (μ := volume)
      hρdensity.aemeasurable (ae_of_all _ fun x => ENNReal.ofReal_lt_top)
      (fun x => (ENNReal.ofReal (f x)).toReal * (φ x / ρ x))
  calc
    _ = ∫ x, (ENNReal.ofReal (f x)).toReal * (φ x / ρ x) ∂GKEK.gibbs U ε := by
      simpa [smul_eq_mul] using hsoftInt
    _ = ∫ x, (ENNReal.ofReal (ρ x)).toReal *
          ((ENNReal.ofReal (f x)).toReal * (φ x / ρ x)) ∂volume := by
      simpa [smul_eq_mul, hgibbs] using hbaseInt
    _ = ∫ x, f x * φ x ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [ENNReal.toReal_ofReal (hf0 x), ENNReal.toReal_ofReal (le_of_lt (hρpos x))]
      have hρne : ρ x ≠ 0 := (hρpos x).ne'
      calc
        ρ x * (f x * (φ x / ρ x)) = (ρ x * (ρ x)⁻¹) * (f x * φ x) := by ring
        _ = f x * φ x := by rw [mul_inv_cancel₀ hρne, one_mul]

set_option linter.style.haveILetI false in
private theorem kineticWeakCapacityIntegrableTestProduct {d : ℕ}
    (f : GKEK.Phase d → ℝ) (hf : Measurable f) (C : ℝ)
    (hbound : ∀ x, ‖f x‖ ≤ C) (φ : GKEK.Phase d → ℝ)
    (hφ : GKEK.IsPhaseTest φ) : Integrable (fun x => f x * φ x) volume := by
  let K := tsupport φ
  have hK : IsCompact K := hφ.2
  letI instKineticWeakCapacityTestRestrictFinite :
      IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hfK : MemLp f 2 (volume.restrict K) := by
    exact MemLp.of_bound hf.aestronglyMeasurable C
      (ae_restrict_mem hK.measurableSet |>.mono fun x hx => hbound x)
  obtain ⟨Cφ, hCφ⟩ := hK.exists_bound_of_continuousOn hφ.1.continuous.continuousOn
  have hφK : MemLp φ 2 (volume.restrict K) := by
    exact MemLp.of_bound hφ.1.continuous.measurable.aestronglyMeasurable Cφ
      (ae_restrict_mem hK.measurableSet |>.mono fun x hx => hCφ x hx)
  have hprodK : Integrable (fun x => f x * φ x) (volume.restrict K) :=
    hfK.integrable_mul hφK
  have hprodOn : IntegrableOn (fun x => f x * φ x) K volume := by
    simpa [IntegrableOn] using hprodK
  have hsupport : Function.support (fun x => f x * φ x) ⊆ K := by
    intro x hx
    by_contra hxK
    have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport hxK
    simp [Function.mem_support, hφx] at hx
  exact (integrableOn_iff_integrable_of_support_subset hsupport).mp hprodOn

private theorem kineticWeakCapacityWithDensityCompl {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : Set α) (hS : MeasurableSet S) (f : α → ℝ≥0∞)
    (hf : ∀ x, x ∉ S → f x = 0) : μ.withDensity f Sᶜ = 0 := by
  rw [withDensity_apply _ hS.compl]
  calc
    ∫⁻ x in Sᶜ, f x ∂μ = ∫⁻ _ in Sᶜ, 0 ∂μ :=
      setLIntegral_congr_fun hS.compl (fun x hx => hf x hx)
    _ = 0 := lintegral_zero

set_option linter.style.haveILetI false in
private theorem kineticWeakCapacityFiniteRatePairing {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (A B : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (j : {r : ℝ // 0 < r})
    (u : C(GKEK.Phase d, ℝ)) (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (μplus μminus : Measure (GKEK.Phase d))
    (hplusDensity : μplus = (GKEK.gibbs U ε).withDensity (fun x => ENNReal.ofReal
      (j.1 * A.1.indicator (fun _ => (1 : ℝ)) x * (1 - u x))))
    (hminusDensity : μminus = (GKEK.gibbs U ε).withDensity (fun x => ENNReal.ofReal
      (j.1 * B.1.indicator (fun _ => (1 : ℝ)) x * u x)))
    (hplusFinite : IsFiniteMeasure μplus) (hminusFinite : IsFiniteMeasure μminus)
    (hplusCarry : μplus A.1ᶜ = 0) (hminusCarry : μminus B.1ᶜ = 0)
    (hAae : A.1.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) =ᵐ[volume]
      (interior A.1).indicator (fun _ => (1 : ℝ)))
    (hBae : B.1.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) =ᵐ[volume]
      (interior B.1).indicator (fun _ => (1 : ℝ)))
    (direction : GKEK.KineticOperatorDirection)
    (hweak : GKEK.WeakNegativeGeneratorEquationOn direction Set.univ U γ ε u
      (fun x => j.1 * A.1.indicator (fun _ => (1 : ℝ)) x -
        j.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * u x)) :
    ∀ φ, GKEK.IsPhaseTest φ →
      GKEK.GibbsWeightedPhaseTestPairing direction Set.univ U γ ε u φ =
        ∫ x, φ x ∂μplus - ∫ x, φ x ∂μminus := by
  classical
  let fplus : GKEK.Phase d → ℝ := fun x =>
    j.1 * A.1.indicator (fun _ => (1 : ℝ)) x * (1 - u x)
  let fminus : GKEK.Phase d → ℝ := fun x =>
    j.1 * B.1.indicator (fun _ => (1 : ℝ)) x * u x
  obtain ⟨ΩA, hΩA, hAcl⟩ := A.2
  obtain ⟨ΩB, hΩB, hBcl⟩ := B.2
  have hAclosed : IsClosed A.1 := by rw [hAcl]; exact isClosed_closure
  have hBclosed : IsClosed B.1 := by rw [hBcl]; exact isClosed_closure
  have hfplusmeas : Measurable fplus := by
    dsimp [fplus]
    exact (measurable_const.mul (measurable_const.indicator hAclosed.measurableSet)).mul
      (measurable_const.sub u.continuous.measurable)
  have hfminusmeas : Measurable fminus := by
    dsimp [fminus]
    exact (measurable_const.mul (measurable_const.indicator hBclosed.measurableSet)).mul
      u.continuous.measurable
  have hfplusnonneg (x : GKEK.Phase d) : 0 ≤ fplus x := by
    dsimp [fplus]
    have hAind : 0 ≤ A.1.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x := by
      by_cases hx : x ∈ A.1 <;> simp [Set.indicator, hx]
    exact mul_nonneg (mul_nonneg j.2.le hAind) (by linarith [(hu x).2])
  have hfminusnonneg (x : GKEK.Phase d) : 0 ≤ fminus x := by
    dsimp [fminus]
    have hBind : 0 ≤ B.1.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x := by
      by_cases hx : x ∈ B.1 <;> simp [Set.indicator, hx]
    exact mul_nonneg (mul_nonneg j.2.le hBind) (hu x).1
  have hfplusBound (x : GKEK.Phase d) : ‖fplus x‖ ≤ j.1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hfplusnonneg x)]
    dsimp [fplus]
    have hAi : A.1.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x ≤ 1 := by
      by_cases hx : x ∈ A.1 <;> simp [Set.indicator, hx]
    have hfactor : A.1.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x * (1 - u x) ≤ 1 := by
      calc
        _ ≤ 1 * (1 - u x) := mul_le_mul_of_nonneg_right hAi (by linarith [(hu x).2])
        _ ≤ 1 := by simpa only [one_mul] using (sub_le_self 1 (hu x).1)
    nlinarith [j.2]
  have hfminusBound (x : GKEK.Phase d) : ‖fminus x‖ ≤ j.1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hfminusnonneg x)]
    dsimp [fminus]
    have hBi : B.1.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x ≤ 1 := by
      by_cases hx : x ∈ B.1 <;> simp [Set.indicator, hx]
    have hfactor : B.1.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x * u x ≤ 1 := by
      calc
        _ ≤ 1 * u x := mul_le_mul_of_nonneg_right hBi (hu x).1
        _ ≤ 1 := by simpa only [one_mul] using (hu x).2
    nlinarith [j.2]
  have hAmeas : MeasurableSet A.1 := hAclosed.measurableSet
  have hsing : μplus ⟂ₘ μminus := by
    have hsub : A.1 ⊆ B.1ᶜ := by
      intro x hxA hxB
      exact (Set.disjoint_left.mp hAB hxA hxB)
    have hminusA : μminus A.1 = 0 := measure_mono_null hsub hminusCarry
    exact ⟨A.1ᶜ, hAmeas.compl, hplusCarry, by simpa using hminusA⟩
  letI instCaLemKineticWeakCapacityPlusFinite : IsFiniteMeasure μplus := hplusFinite
  letI instCaLemKineticWeakCapacityMinusFinite : IsFiniteMeasure μminus := hminusFinite
  let e : GKEK.Phase d ≃ₜ {x // x ∈ (Set.univ : Set (GKEK.Phase d))} :=
    (Homeomorph.Set.univ _).symm
  let σ : GKEK.SignedRadonMeasureOn (Set.univ : Set (GKEK.Phase d)) :=
    ⟨Measure.map e μplus, Measure.map e μminus,
      Measure.Regular.map e, Measure.Regular.map e,
      e.measurableEmbedding.mutuallySingular_map hsing⟩
  have hmap (ψ : GKEK.Phase d → ℝ) :
      (∫ x : {x // x ∈ (Set.univ : Set (GKEK.Phase d))}, ψ x.1 ∂Measure.map e μplus) =
        ∫ x, ψ x ∂μplus := by
    simpa [e] using integral_map_equiv e.toMeasurableEquiv (fun x => ψ x.1)
  have hmapMinus (ψ : GKEK.Phase d → ℝ) :
      (∫ x : {x // x ∈ (Set.univ : Set (GKEK.Phase d))}, ψ x.1 ∂Measure.map e μminus) =
        ∫ x, ψ x ∂μminus := by
    simpa [e] using integral_map_equiv e.toMeasurableEquiv (fun x => ψ x.1)
  have hsigned (ψ : GKEK.Phase d → ℝ) :
      GKEK.signedRadonPairing σ ψ = ∫ x, ψ x ∂μplus - ∫ x, ψ x ∂μminus := by
    simp [GKEK.signedRadonPairing, σ, hmap, hmapMinus]
  have hplusSource (φ : GKEK.Phase d → ℝ) :
      ∫ x, φ x / GKEK.gibbsDensity U ε x ∂μplus = ∫ x, fplus x * φ x ∂volume := by
    rw [hplusDensity]
    exact kineticWeakCapacitySourceDensityIntegral U hUlip ε hε fplus hfplusmeas
      hfplusnonneg φ
  have hminusSource (φ : GKEK.Phase d → ℝ) :
      ∫ x, φ x / GKEK.gibbsDensity U ε x ∂μminus = ∫ x, fminus x * φ x ∂volume := by
    rw [hminusDensity]
    exact kineticWeakCapacitySourceDensityIntegral U hUlip ε hε fminus hfminusmeas
      hfminusnonneg φ
  have hInteriorUnion (x : GKEK.Phase d) :
      (interior A.1 ∪ interior B.1).indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x =
        (interior A.1).indicator (fun _ => (1 : ℝ)) x +
          (interior B.1).indicator (fun _ => (1 : ℝ)) x := by
    rw [Set.indicator_union_of_disjoint]
    exact hAB.mono interior_subset interior_subset
  have hsourceAE (φ : GKEK.Phase d → ℝ) :
      (fun x => fplus x * φ x - fminus x * φ x) =ᵐ[volume]
        (fun x => (j.1 * A.1.indicator (fun _ => (1 : ℝ)) x -
          j.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * u x) * φ x) := by
    filter_upwards [hAae, hBae] with x hxA hxB
    rw [hInteriorUnion x, ← hxA, ← hxB]
    dsimp [fplus, fminus]
    ring
  have hUloc : LocallyLipschitzOn (GKEK.Phase.q '' (Set.univ : Set (GKEK.Phase d))) U := by
    simpa [GKEK.projQ] using hUlip.locallyLipschitzOn
  have hord : GKEK.OrdinaryDistributionEquationOn direction Set.univ U γ ε u σ := by
    refine ⟨isOpen_univ, hweak.2.1, ?_⟩
    intro φ hφ hφsupport
    have hfiniteSource :
        GKEK.signedRadonPairing σ (fun x => φ x / GKEK.gibbsDensity U ε x) =
          ∫ x, (j.1 * A.1.indicator (fun _ => (1 : ℝ)) x -
            j.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * u x) * φ x
            ∂volume := by
      rw [hsigned, hplusSource, hminusSource]
      rw [← integral_sub
        (kineticWeakCapacityIntegrableTestProduct fplus hfplusmeas j.1 hfplusBound
          φ hφ)
        (kineticWeakCapacityIntegrableTestProduct fminus hfminusmeas j.1 hfminusBound
          φ hφ)]
      exact integral_congr_ae (hsourceAE φ)
    have htest := hweak.2.2.2 φ hφ hφsupport
    have hsource :
        (∫ x in Set.univ, (j.1 * A.1.indicator (fun _ => (1 : ℝ)) x -
          j.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * u x) * φ x
          ∂volume) = GKEK.signedRadonPairing σ (fun x => φ x / GKEK.gibbsDensity U ε x) := by
      simpa [GKEK.OrdinaryPhaseSourcePairing, Measure.restrict_univ] using hfiniteSource.symm
    simpa [GKEK.OrdinaryPhaseTestPairing, GKEK.OrdinaryPhaseSourcePairing] using
      htest.trans hsource
  have hUequiv := (GKEK.Internal.Cauchy.weightedTestsEquivalence U γ ε hγ hε).1
    direction Set.univ isOpen_univ hUloc u hweak.2.1 σ
  have hweighted := hUequiv.1.mpr hord
  intro φ hφ
  have h := hweighted.2.2 φ hφ (by simp)
  calc
    GKEK.GibbsWeightedPhaseTestPairing direction Set.univ U γ ε u φ =
        GKEK.signedRadonPairing σ φ := h
    _ = ∫ x, φ x ∂μplus - ∫ x, φ x ∂μminus := hsigned φ

/-- Lemma (ca:lem:kinetic-weak-capacity). -/
theorem kineticWeakCapacity {d : ℕ} (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hUlip :
  LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q) (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀
  q, c * ‖q‖ ^ 2 - C ≤ U q) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (A B : {D : Set
  (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D}) (hAB :
  Disjoint A.1 B.1) : ∃ hk hkStar : {r : ℝ // 0 < r} → {f : C(GKEK.Phase d, ℝ) // ∀ x, 0 ≤
  f x ∧ f x ≤ 1}, ∃ Gk GStarK : {r : ℝ // 0 < r} → GKEK.Phase d → GKEK.Pos d, (∀ j,
  GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε (hk j).1 (fun x => j.1 *
  A.1.indicator (fun _ => (1:ℝ)) x - j.1 * (interior A.1 ∪ interior B.1).indicator (fun _
  => (1:ℝ)) x * (hk j).1 x) ∧ GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε
  (hkStar j).1 (fun x => j.1 * A.1.indicator (fun _ => (1:ℝ)) x - j.1 * (interior A.1 ∪
  interior B.1).indicator (fun _ => (1:ℝ)) x * (hkStar j).1 x)) ∧ (∀ j,
  GKEK.HasWeakMomentumGradientOn Set.univ (hk j).1 (Gk j) ∧ MemLp (Gk j) (2 : ℝ≥0∞)
  (GKEK.gibbs U ε) ∧ GKEK.HasWeakMomentumGradientOn Set.univ (hkStar j).1 (GStarK j) ∧
  MemLp (GStarK j) (2 : ℝ≥0∞) (GKEK.gibbs U ε)) ∧ (∀ j,
  (GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB j
  (hk j) (hkStar j)).1 A.1 = (GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0
  hUconf γ hγ ε hε A B hAB j (hk j) (hkStar j)).2.2.1 A.1) ∧ (∀ j φ, GKEK.IsPhaseTest φ →
  GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε (hk j).1 φ = ∫ x, φ x
  ∂(GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB j
  (hk j) (hkStar j)).1 - ∫ x, φ x ∂(GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip
  hU0 hUconf γ hγ ε hε A B hAB j (hk j) (hkStar j)).2.1) ∧ (∀ j φ, GKEK.IsPhaseTest φ →
  GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε (hkStar j).1 φ = ∫ x, φ x
  ∂(GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB j
  (hk j) (hkStar j)).2.2.1 - ∫ x, φ x ∂(GKEK.Internal.Capacity.kineticSoftMeasures hd U
  hUlip hU0 hUconf γ hγ ε hε A B hAB j (hk j) (hkStar j)).2.2.2) ∧ (∃ Cε : ℝ, 0 ≤ Cε ∧ ∀
  j, GKEK.kineticEnergy U γ ε (Gk j) + j.1 * (∫ x in A.1, (1 - (hk j).1 x)^2 ∂GKEK.gibbs U
  ε) + j.1 * (∫ x in B.1, ((hk j).1 x)^2 ∂GKEK.gibbs U ε) ≤ Cε ∧ GKEK.kineticEnergy U γ ε
  (GStarK j) + j.1 * (∫ x in A.1, (1 - (hkStar j).1 x)^2 ∂GKEK.gibbs U ε) + j.1 * (∫ x in
  B.1, ((hkStar j).1 x)^2 ∂GKEK.gibbs U ε) ≤ Cε) ∧ (∃ CεMass : ℝ, 0 ≤ CεMass ∧ ∀ j,
  (GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB j
  (hk j) (hkStar j)).1 Set.univ ≤ ENNReal.ofReal CεMass ∧
  (GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB j
  (hk j) (hkStar j)).2.1 Set.univ ≤ ENNReal.ofReal CεMass ∧
  (GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB j
  (hk j) (hkStar j)).2.2.1 Set.univ ≤ ENNReal.ofReal CεMass ∧
  (GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB j
  (hk j) (hkStar j)).2.2.2 Set.univ ≤ ENNReal.ofReal CεMass) ∧ ∃ u uStar : {r : ℝ // 0 <
  r} → ℝ → GKEK.Phase d → ℝ, (∀ j T, 0 < T → IsKineticCauchySolution .forward U γ ε T (fun
  _ => 0) (fun z => j.1 * A.1.indicator (fun _ => (1:ℝ)) z.2) (fun x => j.1 * (interior
  A.1 ∪ interior B.1).indicator (fun _ => (1:ℝ)) x) (fun t => u j t) ∧
  IsKineticCauchySolution .adjoint U γ ε T (fun _ => 0) (fun z => j.1 * A.1.indicator (fun
  _ => (1:ℝ)) z.2) (fun x => j.1 * (interior A.1 ∪ interior B.1).indicator (fun _ =>
  (1:ℝ)) x) (fun t => uStar j t)) ∧ (∀ j, ContinuousOn (Function.uncurry (u j)) (Ioi 0 ×ˢ
  (Set.univ : Set (GKEK.Phase d))) ∧ ContinuousOn (Function.uncurry (uStar j)) (Ioi 0 ×ˢ
  (Set.univ : Set (GKEK.Phase d)))) ∧ (∀ j x, Tendsto (fun T => u j T x) atTop (𝓝 ((hk
  j).1 x)) ∧ Tendsto (fun T => uStar j T x) atTop (𝓝 ((hkStar j).1 x))) ∧ (∃ h hStar :
  GKEK.Phase d → ℝ, ∃ ARef BRef : {D : Set (GKEK.Phase d) //
  GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D}, ARef.1 =
  GKEK.momentumReflection ⁻¹' A.1 ∧ BRef.1 = GKEK.momentumReflection ⁻¹' B.1 ∧ ∃ hkRef :
  {r : ℝ // 0 < r} → {f : C(GKEK.Phase d, ℝ) // ∀ x, 0 ≤ f x ∧ f x ≤ 1}, ∃ hRef :
  GKEK.Phase d → ℝ, ∃ uRef : {r : ℝ // 0 < r} → ℝ → GKEK.Phase d → ℝ, (∀ j x, (hkRef j).1
  x = (hkStar j).1 (GKEK.momentumReflection x)) ∧ (∀ j T, 0 < T → ∀ x, uRef j T x = uStar
  j T (GKEK.momentumReflection x)) ∧ (∀ j T, 0 < T → IsKineticCauchySolution .forward U γ
  ε T (fun _ => 0) (fun z => j.1 * ARef.1.indicator (fun _ => (1:ℝ)) z.2) (fun x => j.1 *
  (interior ARef.1 ∪ interior BRef.1).indicator (fun _ => (1:ℝ)) x) (uRef j)) ∧ (∀ j,
  ContinuousOn (Function.uncurry (uRef j)) (Ioi 0 ×ˢ Set.univ)) ∧ (∀ j x, Tendsto (fun T
  => uRef j T x) atTop (𝓝 ((hkRef j).1 x))) ∧ (∀ x, Tendsto (fun j => (hkRef j).1 x) atTop
  (𝓝 (hRef x))) ∧ (∀ x, hRef x = hStar (GKEK.momentumReflection x)) ∧ (∀ x, Tendsto (fun j
  => (hk j).1 x) atTop (𝓝 (h x)) ∧ Tendsto (fun j => (hkStar j).1 x) atTop (𝓝 (hStar x)))
  ∧ Tendsto (fun j => ∫ x, ((hk j).1 x-h x)^2 ∂GKEK.gibbs U ε) atTop (𝓝 0) ∧ Tendsto (fun
  j => ∫ x, ((hkStar j).1 x-hStar x)^2 ∂GKEK.gibbs U ε) atTop (𝓝 0) ∧ (∀ x, 0 ≤ h x ∧ h x
  ≤ 1 ∧ 0 ≤ hStar x ∧ hStar x ≤ 1) ∧ (∃ G GStar, GKEK.HasWeakMomentumGradientOn Set.univ h
  G ∧ GKEK.HasWeakMomentumGradientOn Set.univ hStar GStar ∧ MemLp G (2 : ℝ≥0∞) (GKEK.gibbs
  U ε) ∧ MemLp GStar (2 : ℝ≥0∞) (GKEK.gibbs U ε)) ∧ (∀ x ∈ interior A.1, h x = 1) ∧ (∀ x ∈
  interior B.1, h x = 0) ∧ (∀ x ∈ interior A.1, hStar x = 1) ∧ (∀ x ∈ interior B.1, hStar
  x = 0) ∧ (∀ K, IsCompact K → K ⊆ (A.1 ∪ B.1)ᶜ → ∃ C α : ℝ, 0 < α ∧ (∀ x y, x ∈ K → y ∈ K
  → |h x-h y|≤C*dist x y^α) ∧ ∀ x y, x ∈ K → y ∈ K → |hStar x-hStar y|≤C*dist x y^α) ∧ ∃
  μA μB ηA ηB : Measure (GKEK.Phase d), IsFiniteMeasure μA ∧ IsFiniteMeasure μB ∧
  IsFiniteMeasure ηA ∧ IsFiniteMeasure ηB ∧ (∀ φ, GKEK.IsPhaseTest φ → Tendsto (fun j => ∫
  x, φ x ∂((GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B
  hAB j (hk j) (hkStar j)).1)) atTop (𝓝 (∫ x, φ x ∂μA))) ∧ (∀ φ, GKEK.IsPhaseTest φ →
  Tendsto (fun j => ∫ x, φ x ∂((GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0
  hUconf γ hγ ε hε A B hAB j (hk j) (hkStar j)).2.1)) atTop (𝓝 (∫ x, φ x ∂μB))) ∧ (∀ φ,
  GKEK.IsPhaseTest φ → Tendsto (fun j => ∫ x, φ x
  ∂((GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB j
  (hk j) (hkStar j)).2.2.1)) atTop (𝓝 (∫ x, φ x ∂ηA))) ∧ (∀ φ, GKEK.IsPhaseTest φ →
  Tendsto (fun j => ∫ x, φ x ∂((GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0
  hUconf γ hγ ε hε A B hAB j (hk j) (hkStar j)).2.2.2)) atTop (𝓝 (∫ x, φ x ∂ηB))) ∧ (∀ (f
  : GKEK.Phase d → ℝ), Continuous f → Tendsto (fun j => ∫ x, f x
  ∂(GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB j
  (hk j) (hkStar j)).1) atTop (𝓝 (∫ x, f x ∂μA))) ∧ (∀ (f : GKEK.Phase d → ℝ), Continuous
  f → Tendsto (fun j => ∫ x, f x ∂(GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip
  hU0 hUconf γ hγ ε hε A B hAB j (hk j) (hkStar j)).2.1) atTop (𝓝 (∫ x, f x ∂μB))) ∧ (∀ (f
  : GKEK.Phase d → ℝ), Continuous f → Tendsto (fun j => ∫ x, f x
  ∂(GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB j
  (hk j) (hkStar j)).2.2.1) atTop (𝓝 (∫ x, f x ∂ηA))) ∧ (∀ (f : GKEK.Phase d → ℝ),
  Continuous f → Tendsto (fun j => ∫ x, f x ∂(GKEK.Internal.Capacity.kineticSoftMeasures
  hd U hUlip hU0 hUconf γ hγ ε hε A B hAB j (hk j) (hkStar j)).2.2.2) atTop (𝓝 (∫ x, f x
  ∂ηB)))∧ μA (frontier A.1)ᶜ = 0 ∧ μB (frontier B.1)ᶜ = 0 ∧ ηA (frontier A.1)ᶜ = 0 ∧ ηB
  (frontier B.1)ᶜ = 0 ∧ (∀ φ, GKEK.IsPhaseC2Test φ → GKEK.GibbsWeightedPhaseTestPairing
  .forward Set.univ U γ ε h φ = ∫ x, φ x ∂μA - ∫ x, φ x ∂μB) ∧ (∀ φ, GKEK.IsPhaseC2Test φ
  → GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε hStar φ = ∫ x, φ x ∂ηA - ∫
  x, φ x ∂ηB) ∧ GKEK.Internal.Assembly.sourceCapacityMass A.1 μA =
  GKEK.Internal.Assembly.sourceCapacityMass A.1 ηA ∧ (∀ f,
  GKEK.Internal.Capacity.IsKineticBoundaryC2Lifting A.1 B.1 f → ENNReal.toReal
  (GKEK.Internal.Assembly.sourceCapacityMass A.1 μA) = GKEK.GibbsWeightedPhaseTestPairing
  .forward Set.univ U γ ε h f ∧ ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass
  A.1 ηA) = GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε hStar f) ∧ (∀ j x,
  (hkStar j).1 x = (hkRef j).1 (GKEK.momentumReflection x)) ∧ ∀ x, hStar x = hRef
  (GKEK.momentumReflection x)) := by
  classical
  obtain ⟨hk, hkStar, Gk, GStarK, h, hStar, G, GStar, μA, μB, ηA, ηB,
    hstationary, hgrad, hpoint, hL2, hL2Star, hrange, hmem, hStarMem,
    hG, hGStar, hGmem, hGStarMem, hAeA, hAeB, hAeAStar, hAeBStar,
    ⟨Cε, hCε, henergy⟩, ⟨CεMass, hCεMass, hmass⟩,
    hfinA, hfinB, hfinηA, hfinηB,
    hcarryA, hcarryB, hcarryηA, hcarryηB,
    hcontA, hcontB, hcontηA, hcontηB, heqHardF, heqHardStar,
    hfrontA, hfrontB, hfrontηA, hfrontηB⟩ :=
      kineticEquilibrium hd U hUlip hU0 hUconf γ ε hγ hε A B hAB
  rcases kineticSelectedFamily hd U hUlip hU0 hUconf γ ε hγ hε A B hAB with
    ⟨f, hf, hf01, hkSel, hkStarSel, GkSel, GStarKSel, u, uStar, hSel, hStarSel, hpackage⟩
  rcases hpackage with ⟨hstripSel, hcontSel, hstationSel, hgradSel, htimeSel, htimeL2Sel,
    hhardSel, hhardL2Sel, hhardL2StarSel, hmemSel, hmemStarSel, henergyPackage, hmassPackage⟩
  rcases henergyPackage with ⟨CεSel, hCεSel, henergySel⟩
  rcases hmassPackage with ⟨CMassSel, hCMassSel, hmassSel⟩
  have hIdentF := kineticSelectedFamilyPointwiseIdentification hd U hUlip hU0 hUconf
    γ ε hγ hε A B hAB .forward hk hkSel h hSel
    (fun j => (hstationary j).1) (fun j => (hstationSel j).1)
    (fun x => (hpoint x).1) (fun x => (hhardSel x).1)
  have hIdentStar := kineticSelectedFamilyPointwiseIdentification hd U hUlip hU0 hUconf
    γ ε hγ hε A B hAB .adjoint hkStar hkStarSel hStar hStarSel
    (fun j => (hstationary j).2) (fun j => (hstationSel j).2)
    (fun x => (hpoint x).2) (fun x => (hhardSel x).2)
  have hterminalEstimate := kineticWeakCapacityPointwiseTerminalInteriors
    hd U hUlip hU0 hUconf γ ε Cε hγ hε hCε A B hAB
    (fun j => (hk j).1) (fun j => (hkStar j).1) Gk GStarK hgrad
    hstationary (fun j x => ⟨((hk j).2 x).1, ((hk j).2 x).2,
      ((hkStar j).2 x).1, ((hkStar j).2 x).2⟩) henergy
  have henergySimple : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ j,
      GKEK.kineticEnergy U γ ε (Gk j) ≤ C₀ ∧
      GKEK.kineticEnergy U γ ε (GStarK j) ≤ C₀ := by
    refine ⟨Cε, hCε, ?_⟩
    intro j
    have hA : 0 ≤ j.1 * (∫ x in A.1, (1 - (hk j).1 x)^2 ∂GKEK.gibbs U ε) :=
      mul_nonneg j.2.le (integral_nonneg_of_ae (ae_of_all _ fun x => sq_nonneg _))
    have hB : 0 ≤ j.1 * (∫ x in B.1, ((hk j).1 x)^2 ∂GKEK.gibbs U ε) :=
      mul_nonneg j.2.le (integral_nonneg_of_ae (ae_of_all _ fun x => sq_nonneg _))
    have hAStar : 0 ≤ j.1 * (∫ x in A.1, (1 - (hkStar j).1 x)^2 ∂GKEK.gibbs U ε) :=
      mul_nonneg j.2.le (integral_nonneg_of_ae (ae_of_all _ fun x => sq_nonneg _))
    have hBStar : 0 ≤ j.1 * (∫ x in B.1, ((hkStar j).1 x)^2 ∂GKEK.gibbs U ε) :=
      mul_nonneg j.2.le (integral_nonneg_of_ae (ae_of_all _ fun x => sq_nonneg _))
    constructor
    · have := (henergy j).1
      linarith
    · have := (henergy j).2
      linarith
  have hholder := kineticWeakCapacityExteriorHolder hd U hUlip hU0 hUconf γ ε hγ hε
    A B hAB hk hkStar Gk GStarK
    (fun r => ⟨(hgrad r).1, (hgrad r).2.2.1, (hgrad r).2.1, (hgrad r).2.2.2⟩)
    hstationary henergySimple h hStar hpoint
  let ARef : {D : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D} :=
    ⟨GKEK.momentumReflection ⁻¹' A.1,
      momentumReflectionDomainClosure A.1 A.2⟩
  let BRef : {D : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D} :=
    ⟨GKEK.momentumReflection ⁻¹' B.1,
      momentumReflectionDomainClosure B.1 B.2⟩
  have hABRef : Disjoint ARef.1 BRef.1 := by
    apply Set.disjoint_left.mpr
    intro x hxA hxB
    exact (Set.disjoint_left.mp hAB) hxA hxB
  rcases kineticSelectedFamily hd U hUlip hU0 hUconf γ ε hγ hε ARef BRef hABRef with
    ⟨fRef, hfRef, hfRef01, hkRef, hkStarRef, GRef, GStarRef,
      uRef, uStarRef, hRef, hStarRef, hpackageRef⟩
  rcases hpackageRef with ⟨hstripRef, hcontRef, hstationRef, hgradRef, htimeRef,
    htimeL2Ref, hhardRef, hhardL2Ref, hhardL2StarRef, hmemRef, hmemStarRef,
    henergyRef, hmassRef⟩
  have hJinf : Tendsto (fun j : {r : ℝ // 0 < r} => j.1) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    let a : {r : ℝ // 0 < r} := ⟨max (b + 1) 1, by positivity⟩
    filter_upwards [Filter.eventually_ge_atTop a] with j hj
    change max (b + 1) 1 ≤ j.1 at hj
    exact le_trans (le_add_of_nonneg_right (by norm_num)) (le_trans (le_max_left _ _) hj)
  have hreverse := kineticReversal hd U hUlip hU0 hUconf γ ε hγ hε
    (fun j : {r : ℝ // 0 < r} => j) hJinf A B hAB ARef BRef rfl rfl
    uStar uRef (fun j => (hkStarSel j).1) (fun j => (hkRef j).1) hStarSel hRef
    (fun j T hT => (hstripSel j T hT).2)
    (fun j T hT => (hstripRef j T hT).1)
    (fun j => (hcontSel j).2) (fun j => (hcontRef j).1)
    (fun j x => (htimeSel j x).2) (fun j x => (htimeRef j x).1)
    (fun x => (hhardSel x).2) (fun x => (hhardRef x).1)
  have hroot : Tendsto (fun j : {r : ℝ // 0 < r} => Real.sqrt (Cε / j.1))
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun j : {r : ℝ // 0 < r} => j.1⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hJinf
    have harg : Tendsto (fun j : {r : ℝ // 0 < r} => Cε / j.1) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hinv.const_mul Cε
    simpa [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp harg)
  have htermA : ∀ x ∈ interior A.1, h x = 1 := by
    intro x hx
    obtain ⟨Cx, hCx, hbound⟩ := hterminalEstimate.1 {x} isCompact_singleton
      (by simpa using hx)
    have hupper : Tendsto (fun j : {r : ℝ // 0 < r} => Cx * Real.sqrt (Cε / j.1))
        atTop (𝓝 0) := by simpa using hroot.const_mul Cx
    have herr : Tendsto (fun j : {r : ℝ // 0 < r} => |1 - (hk j).1 x|)
        atTop (𝓝 0) :=
      squeeze_zero (fun j => abs_nonneg _) (fun j => (hbound j x (by simp)).1) hupper
    have hlim : Tendsto (fun j : {r : ℝ // 0 < r} => |1 - (hk j).1 x|)
        atTop (𝓝 |1 - h x|) :=
      continuous_abs.continuousAt.tendsto.comp (tendsto_const_nhds.sub (hpoint x).1)
    have habs : |1 - h x| = 0 := tendsto_nhds_unique hlim herr
    have := abs_eq_zero.mp habs
    linarith
  have htermB : ∀ x ∈ interior B.1, h x = 0 := by
    intro x hx
    obtain ⟨Cx, hCx, hbound⟩ := hterminalEstimate.2 {x} isCompact_singleton
      (by simpa using hx)
    have hupper : Tendsto (fun j : {r : ℝ // 0 < r} => Cx * Real.sqrt (Cε / j.1))
        atTop (𝓝 0) := by simpa using hroot.const_mul Cx
    have herr : Tendsto (fun j : {r : ℝ // 0 < r} => |(hk j).1 x|)
        atTop (𝓝 0) :=
      squeeze_zero (fun j => abs_nonneg _) (fun j => (hbound j x (by simp)).1) hupper
    have hlim : Tendsto (fun j : {r : ℝ // 0 < r} => |(hk j).1 x|)
        atTop (𝓝 |h x|) :=
      continuous_abs.continuousAt.tendsto.comp (hpoint x).1
    have habs : |h x| = 0 := tendsto_nhds_unique hlim herr
    exact abs_eq_zero.mp habs
  have htermAStar : ∀ x ∈ interior A.1, hStar x = 1 := by
    intro x hx
    obtain ⟨Cx, hCx, hbound⟩ := hterminalEstimate.1 {x} isCompact_singleton
      (by simpa using hx)
    have hupper : Tendsto (fun j : {r : ℝ // 0 < r} => Cx * Real.sqrt (Cε / j.1))
        atTop (𝓝 0) := by simpa using hroot.const_mul Cx
    have herr : Tendsto (fun j : {r : ℝ // 0 < r} => |1 - (hkStar j).1 x|)
        atTop (𝓝 0) :=
      squeeze_zero (fun j => abs_nonneg _) (fun j => (hbound j x (by simp)).2) hupper
    have hlim : Tendsto (fun j : {r : ℝ // 0 < r} => |1 - (hkStar j).1 x|)
        atTop (𝓝 |1 - hStar x|) :=
      continuous_abs.continuousAt.tendsto.comp (tendsto_const_nhds.sub (hpoint x).2)
    have habs : |1 - hStar x| = 0 := tendsto_nhds_unique hlim herr
    have := abs_eq_zero.mp habs
    linarith
  have htermBStar : ∀ x ∈ interior B.1, hStar x = 0 := by
    intro x hx
    obtain ⟨Cx, hCx, hbound⟩ := hterminalEstimate.2 {x} isCompact_singleton
      (by simpa using hx)
    have hupper : Tendsto (fun j : {r : ℝ // 0 < r} => Cx * Real.sqrt (Cε / j.1))
        atTop (𝓝 0) := by simpa using hroot.const_mul Cx
    have herr : Tendsto (fun j : {r : ℝ // 0 < r} => |(hkStar j).1 x|)
        atTop (𝓝 0) :=
      squeeze_zero (fun j => abs_nonneg _) (fun j => (hbound j x (by simp)).2) hupper
    have hlim : Tendsto (fun j : {r : ℝ // 0 < r} => |(hkStar j).1 x|)
        atTop (𝓝 |hStar x|) :=
      continuous_abs.continuousAt.tendsto.comp (hpoint x).2
    have habs : |hStar x| = 0 := tendsto_nhds_unique hlim herr
    exact abs_eq_zero.mp habs
  obtain ⟨_, _, _, _, hAae, hBae, _, _⟩ :=
    kineticSoftTerminalBoundariesNull hd U hUlip hU0 hUconf γ ε hγ hε A.1 B.1 A.2 B.2
  have hAclosed : IsClosed A.1 := by
    obtain ⟨Ω, _, hAeq⟩ := A.2
    rw [hAeq]
    exact isClosed_closure
  have hBclosed : IsClosed B.1 := by
    obtain ⟨Ω, _, hBeq⟩ := B.2
    rw [hBeq]
    exact isClosed_closure
  have hsoftMass (j : {r : ℝ // 0 < r}) :=
    kineticSoftMassEquality hd U hUlip hU0 hUconf γ ε j.1 hγ hε j.2 A B hAB
      (hk j) (hkStar j) (Gk j) (GStarK j)
      (hgrad j).1 (hgrad j).2.2.1 (hgrad j).2.1 (hgrad j).2.2.2
      (hstationary j).1 (hstationary j).2
  have hplusDensity (j : {r : ℝ // 0 < r}) :
      ((GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε
        A B hAB j (hk j) (hkStar j)).1) =
        (GKEK.gibbs U ε).withDensity (fun x => ENNReal.ofReal
          (j.1 * A.1.indicator (fun _ => (1 : ℝ)) x * (1 - (hk j).1 x))) := rfl
  have hminusDensity (j : {r : ℝ // 0 < r}) :
      ((GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε
        A B hAB j (hk j) (hkStar j)).2.1) =
        (GKEK.gibbs U ε).withDensity (fun x => ENNReal.ofReal
          (j.1 * B.1.indicator (fun _ => (1 : ℝ)) x * (hk j).1 x)) := rfl
  have hetaPlusDensity (j : {r : ℝ // 0 < r}) :
      ((GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε
        A B hAB j (hk j) (hkStar j)).2.2.1) =
        (GKEK.gibbs U ε).withDensity (fun x => ENNReal.ofReal
          (j.1 * A.1.indicator (fun _ => (1 : ℝ)) x * (1 - (hkStar j).1 x))) := rfl
  have hetaMinusDensity (j : {r : ℝ // 0 < r}) :
      ((GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε
        A B hAB j (hk j) (hkStar j)).2.2.2) =
        (GKEK.gibbs U ε).withDensity (fun x => ENNReal.ofReal
          (j.1 * B.1.indicator (fun _ => (1 : ℝ)) x * (hkStar j).1 x)) := rfl
  have hfiniteA (j : {r : ℝ // 0 < r}) : IsFiniteMeasure
      ((GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε
        A B hAB j (hk j) (hkStar j)).1) := by
    refine ⟨?_⟩
    calc
      _ ≤ ENNReal.ofReal CεMass := (hmass j).1
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hfiniteB (j : {r : ℝ // 0 < r}) : IsFiniteMeasure
      ((GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε
        A B hAB j (hk j) (hkStar j)).2.1) := by
    refine ⟨?_⟩
    calc
      _ ≤ ENNReal.ofReal CεMass := (hmass j).2.1
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hfiniteηA (j : {r : ℝ // 0 < r}) : IsFiniteMeasure
      ((GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε
        A B hAB j (hk j) (hkStar j)).2.2.1) := by
    refine ⟨?_⟩
    calc
      _ ≤ ENNReal.ofReal CεMass := (hmass j).2.2.1
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hfiniteηB (j : {r : ℝ // 0 < r}) : IsFiniteMeasure
      ((GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε
        A B hAB j (hk j) (hkStar j)).2.2.2) := by
    refine ⟨?_⟩
    calc
      _ ≤ ENNReal.ofReal CεMass := (hmass j).2.2.2
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hcarryA (j : {r : ℝ // 0 < r}) :
      (GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε
        A B hAB j (hk j) (hkStar j)).1 A.1ᶜ = 0 := by
    rw [hplusDensity j]
    exact kineticWeakCapacityWithDensityCompl _ _ hAclosed.measurableSet _
      (fun x hx => by simp [Set.indicator_of_notMem hx])
  have hcarryB (j : {r : ℝ // 0 < r}) :
      (GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε
        A B hAB j (hk j) (hkStar j)).2.1 B.1ᶜ = 0 := by
    rw [hminusDensity j]
    exact kineticWeakCapacityWithDensityCompl _ _ hBclosed.measurableSet _
      (fun x hx => by simp [Set.indicator_of_notMem hx])
  have hcarryηA (j : {r : ℝ // 0 < r}) :
      (GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε
        A B hAB j (hk j) (hkStar j)).2.2.1 A.1ᶜ = 0 := by
    rw [hetaPlusDensity j]
    exact kineticWeakCapacityWithDensityCompl _ _ hAclosed.measurableSet _
      (fun x hx => by simp [Set.indicator_of_notMem hx])
  have hcarryηB (j : {r : ℝ // 0 < r}) :
      (GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε
        A B hAB j (hk j) (hkStar j)).2.2.2 B.1ᶜ = 0 := by
    rw [hetaMinusDensity j]
    exact kineticWeakCapacityWithDensityCompl _ _ hBclosed.measurableSet _
      (fun x hx => by simp [Set.indicator_of_notMem hx])
  have hpairF (j : {r : ℝ // 0 < r}) :=
    kineticWeakCapacityFiniteRatePairing U hUlip γ ε hγ hε A B hAB j (hk j).1
      ((hk j).2) ((GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf
        γ hγ ε hε A B hAB j (hk j) (hkStar j)).1)
      ((GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf
        γ hγ ε hε A B hAB j (hk j) (hkStar j)).2.1)
      (hplusDensity j) (hminusDensity j) (hfiniteA j) (hfiniteB j)
      (hcarryA j) (hcarryB j) hAae hBae .forward (hstationary j).1
  have hpairStar (j : {r : ℝ // 0 < r}) :=
    kineticWeakCapacityFiniteRatePairing U hUlip γ ε hγ hε A B hAB j (hkStar j).1
      ((hkStar j).2)
      ((GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf
        γ hγ ε hε A B hAB j (hk j) (hkStar j)).2.2.1)
      ((GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf
        γ hγ ε hε A B hAB j (hk j) (hkStar j)).2.2.2)
      (hetaPlusDensity j) (hetaMinusDensity j) (hfiniteηA j) (hfiniteηB j)
      (hcarryηA j) (hcarryηB j) hAae hBae .adjoint (hstationary j).2
  let kseq : ℕ → {r : ℝ // 0 < r} := fun n => ⟨(n : ℝ) + 1, by positivity⟩
  have hkseqInf : Tendsto (fun n => (kseq n).1) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt b
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp [kseq]
    linarith
  have hkseqSub : Tendsto kseq atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro a
    have hevent := (Filter.tendsto_atTop.1 hkseqInf) a.1
    filter_upwards [hevent] with n hn
    change a.1 ≤ (kseq n).1
    exact hn
  let μAseq : ℕ → Measure (GKEK.Phase d) := fun n =>
    (GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε
      A B hAB (kseq n) (hk (kseq n)) (hkStar (kseq n))).1
  let μBseq : ℕ → Measure (GKEK.Phase d) := fun n =>
    (GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε
      A B hAB (kseq n) (hk (kseq n)) (hkStar (kseq n))).2.1
  let ηAseq : ℕ → Measure (GKEK.Phase d) := fun n =>
    (GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε
      A B hAB (kseq n) (hk (kseq n)) (hkStar (kseq n))).2.2.1
  let ηBseq : ℕ → Measure (GKEK.Phase d) := fun n =>
    (GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε
      A B hAB (kseq n) (hk (kseq n)) (hkStar (kseq n))).2.2.2
  have hfiniteRateEq (n : ℕ) :
      (∀ φ, GKEK.IsPhaseTest φ →
        GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε
          (hk (kseq n)).1 φ = ∫ x, φ x ∂μAseq n - ∫ x, φ x ∂μBseq n) ∧
      (∀ φ, GKEK.IsPhaseTest φ →
        GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε
          (hkStar (kseq n)).1 φ = ∫ x, φ x ∂ηAseq n - ∫ x, φ x ∂ηBseq n) := by
    exact ⟨fun φ hφ => hpairF (kseq n) φ hφ, fun φ hφ => hpairStar (kseq n) φ hφ⟩
  have hfiniteMassSeq (n : ℕ) : IsFiniteMeasure (μAseq n) ∧ IsFiniteMeasure (μBseq n) ∧
      IsFiniteMeasure (ηAseq n) ∧ IsFiniteMeasure (ηBseq n) ∧ μAseq n A.1 = ηAseq n A.1 := by
    exact ⟨hfiniteA (kseq n), hfiniteB (kseq n), hfiniteηA (kseq n), hfiniteηB (kseq n),
      hsoftMass (kseq n)⟩
  have hweakTests (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
      Tendsto (fun n => ∫ x, φ x ∂μAseq n) atTop (𝓝 (∫ x, φ x ∂μA)) ∧
      Tendsto (fun n => ∫ x, φ x ∂μBseq n) atTop (𝓝 (∫ x, φ x ∂μB)) ∧
      Tendsto (fun n => ∫ x, φ x ∂ηAseq n) atTop (𝓝 (∫ x, φ x ∂ηA)) ∧
      Tendsto (fun n => ∫ x, φ x ∂ηBseq n) atTop (𝓝 (∫ x, φ x ∂ηB)) := by
    exact ⟨(by simpa [μAseq, Function.comp_def] using
        (hcontA φ hφ.1.continuous).comp hkseqSub),
      (by simpa [μBseq, Function.comp_def] using
        (hcontB φ hφ.1.continuous).comp hkseqSub),
      (by simpa [ηAseq, Function.comp_def] using
        (hcontηA φ hφ.1.continuous).comp hkseqSub),
      (by simpa [ηBseq, Function.comp_def] using
        (hcontηB φ hφ.1.continuous).comp hkseqSub)⟩
  have hpairings := kineticWeakCapacityPairings hd U hUlip hU0 hUconf γ ε hγ hε
    A B hAB kseq hkseqInf (fun n => hk (kseq n)) (fun n => hkStar (kseq n)) h hStar
    (fun x => ⟨((hpoint x).1.comp hkseqSub), ((hpoint x).2.comp hkseqSub)⟩)
    ⟨hL2.comp hkseqSub, hL2Star.comp hkseqSub⟩
    μAseq μBseq ηAseq ηBseq (fun n => by simp [μAseq, μBseq, ηAseq, ηBseq])
    hfiniteRateEq hfiniteMassSeq
    μA μB ηA ηB ⟨hfinA, hfinB, hfinηA, hfinηB⟩
    ⟨hfrontA, hfrontB, hfrontηA, hfrontηB⟩ hweakTests f hf
  have hC2F : ∀ φ, GKEK.IsPhaseC2Test φ →
      GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε h φ =
        ∫ x, φ x ∂μA - ∫ x, φ x ∂μB := by
    intro φ hφ
    obtain ⟨_, _, _, _, _, hF, _, _⟩ := kineticWeakCapacityC2Tests hd U hUlip hU0 hUconf
      γ ε hγ hε A B hAB h hStar hrange ⟨hmem, hStarMem⟩ μA μB ηA ηB
      ⟨hfinA, hfinB, hfinηA, hfinηB⟩ ⟨hfrontA, hfrontB, hfrontηA, hfrontηB⟩
      hpairings.1 hpairings.2.1 φ hφ
    exact hF
  have hC2Star : ∀ φ, GKEK.IsPhaseC2Test φ →
      GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε hStar φ =
        ∫ x, φ x ∂ηA - ∫ x, φ x ∂ηB := by
    intro φ hφ
    obtain ⟨_, _, _, _, _, _, hS, _⟩ := kineticWeakCapacityC2Tests hd U hUlip hU0 hUconf
      γ ε hγ hε A B hAB h hStar hrange ⟨hmem, hStarMem⟩ μA μB ηA ηB
      ⟨hfinA, hfinB, hfinηA, hfinηB⟩ ⟨hfrontA, hfrontB, hfrontηA, hfrontηB⟩
      hpairings.1 hpairings.2.1 φ hφ
    exact hS
  have hzeroC2 : GKEK.IsPhaseC2Test (fun _ : GKEK.Phase d => (0 : ℝ)) := by
    constructor
    · fun_prop
    · simp [HasCompactSupport]
  obtain ⟨_, _, _, _, _, _, _, hC2Lift⟩ := kineticWeakCapacityC2Tests hd U hUlip hU0 hUconf
    γ ε hγ hε A B hAB h hStar hrange ⟨hmem, hStarMem⟩ μA μB ηA ηB
    ⟨hfinA, hfinB, hfinηA, hfinηB⟩ ⟨hfrontA, hfrontB, hfrontηA, hfrontηB⟩
    hpairings.1 hpairings.2.1 (fun _ => 0) hzeroC2
  have hRinv (x : GKEK.Phase d) : GKEK.momentumReflection (GKEK.momentumReflection x) = x := by
    simp only [GKEK.momentumReflection, GKEK.Phase.mk, GKEK.Phase.q,
      GKEK.Phase.p, neg_neg]
  have htimeEq : ∀ j x,
      Tendsto (fun T => u j T x) atTop (𝓝 ((hk j).1 x)) ∧
      Tendsto (fun T => uStar j T x) atTop (𝓝 ((hkStar j).1 x)) := by
    intro j x
    exact ⟨by simpa only [hIdentF.1 j x] using (htimeSel j x).1,
      by simpa only [hIdentStar.1 j x] using (htimeSel j x).2⟩
  have hRefPoint : ∀ j x, (hkRef j).1 x = (hkStar j).1 (GKEK.momentumReflection x) := by
    intro j x
    calc
      (hkRef j).1 x = (hkStarSel j).1 (GKEK.momentumReflection x) := by
        simpa only [hRinv x] using (hreverse.2.1 j (GKEK.momentumReflection x)).symm
      _ = (hkStar j).1 (GKEK.momentumReflection x) := (hIdentStar.1 j _).symm
  have huRefReflect : ∀ j T, 0 < T → ∀ x,
      uRef j T x = uStar j T (GKEK.momentumReflection x) := by
    intro j T hT x
    calc
      uRef j T x = uRef j T (GKEK.momentumReflection (GKEK.momentumReflection x)) := by
        rw [hRinv]
      _ = uStar j T (GKEK.momentumReflection x) := (hreverse.1 j T hT _).symm
  have hRefHard : ∀ x, hRef x = hStar (GKEK.momentumReflection x) := by
    intro x
    calc
      hRef x = hStarSel (GKEK.momentumReflection x) := by
        simpa only [hRinv x] using (hreverse.2.2 (GKEK.momentumReflection x)).symm
      _ = hStar (GKEK.momentumReflection x) := (hIdentStar.2 _).symm
  have hStarRefHard : ∀ x, hStar x = hRef (GKEK.momentumReflection x) := by
    intro x
    calc
      hStar x = hStarSel x := hIdentStar.2 x
      _ = hRef (GKEK.momentumReflection x) := hreverse.2.2 x
  have hholderHard : ∀ K, IsCompact K → K ⊆ (A.1 ∪ B.1)ᶜ →
      ∃ C α : ℝ, 0 < α ∧
        (∀ x y, x ∈ K → y ∈ K → |h x - h y| ≤ C * dist x y ^ α) ∧
        (∀ x y, x ∈ K → y ∈ K → |hStar x - hStar y| ≤ C * dist x y ^ α) := by
    intro K hK hKext
    obtain ⟨C, α, hα, _, _, hh, hhStar⟩ := hholder K hK hKext
    exact ⟨C, α, hα, hh, hhStar⟩
  refine ⟨hk, hkStar, Gk, GStarK, hstationary, hgrad, hsoftMass, hpairF, hpairStar,
    ⟨Cε, hCε, henergy⟩, ⟨CεMass, hCεMass, hmass⟩,
    u, uStar, hstripSel, hcontSel, htimeEq, ?_⟩
  refine ⟨h, hStar, ARef, BRef, rfl, rfl, ?_⟩
  refine ⟨hkRef, hRef, uRef, hRefPoint, huRefReflect,
    (fun j T hT => (hstripRef j T hT).1), (fun j => (hcontRef j).1),
    (fun j x => (htimeRef j x).1), (fun x => (hhardRef x).1), hRefHard,
    hpoint, hL2, hL2Star, hrange,
    ⟨G, GStar, hG, hGStar, hGmem, hGStarMem⟩,
    htermA, htermB, htermAStar, htermBStar, hholderHard, ?_⟩
  refine ⟨μA, μB, ηA, ηB, hfinA, hfinB, hfinηA, hfinηB, ?_⟩
  refine ⟨(fun φ hφ => hcontA φ hφ.1.continuous),
    (fun φ hφ => hcontB φ hφ.1.continuous),
    (fun φ hφ => hcontηA φ hφ.1.continuous),
    (fun φ hφ => hcontηB φ hφ.1.continuous),
    hcontA, hcontB, hcontηA, hcontηB,
    hfrontA, hfrontB, hfrontηA, hfrontηB,
    hC2F, hC2Star, hpairings.2.2.1, hC2Lift,
    (fun j x => by
      calc
        (hkStar j).1 x = (hkStarSel j).1 x := hIdentStar.1 j x
        _ = (hkRef j).1 (GKEK.momentumReflection x) := hreverse.2.1 j x),
    hStarRefHard⟩

end GKEK.Internal.Capacity

end
