/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrEqDefect
public import GeometricKineticEK.Helper.Regularity.KrLemGroup
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Pointwise equation after group smoothing -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace GKEK.Internal.Regularity

set_option linter.style.haveILetI false in
private theorem krEqSmoothEqLocallyMemLpToIntegrableOn {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set (ℝ × GKEK.Phase d)) (hU : IsOpen U)
    (f : ℝ × GKEK.Phase d → F)
    (hf : GKEK.LocallyMemLpOn volume U f) : LocallyIntegrableOn f U volume := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed]
  intro K hKU hK
  have hmem := hf K hK hKU
  have hKfinite : volume K < (∞ : ℝ≥0∞) := hK.measure_lt_top
  letI instKrEqSmoothEqFiniteMeasureOnCompact : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hKfinite⟩
  exact hmem.integrable (by norm_num)

set_option linter.style.haveILetI false in
private theorem krEqSmoothEqWeakGradientUnique {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U)
    {f : ℝ × GKEK.Phase d → ℝ}
    {g₁ g₂ : ℝ × GKEK.Phase d → GKEK.Pos d}
    (h₁ : GKEK.HasWeakMomentumGradientSpacetimeOn U f g₁)
    (h₂ : GKEK.HasWeakMomentumGradientSpacetimeOn U f g₂) :
    g₁ =ᵐ[volume.restrict U] g₂ := by
  have hg₁loc : LocallyIntegrableOn g₁ U volume :=
    krEqSmoothEqLocallyMemLpToIntegrableOn U hU g₁ h₁.2.2.2.1
  have hg₂loc : LocallyIntegrableOn g₂ U volume :=
    krEqSmoothEqLocallyMemLpToIntegrableOn U hU g₂ h₂.2.2.2.1
  have hcomponent (i : Fin d) :
      ∀ᵐ z ∂volume, z ∈ U → g₁ z i = g₂ z i := by
    have hlocCoord (g : ℝ × GKEK.Phase d → GKEK.Pos d)
        (hg : GKEK.LocallyMemLpOn volume U g) :
        LocallyIntegrableOn (fun z => g z i) U volume := by
      rw [locallyIntegrableOn_iff hU.isLocallyClosed]
      intro K hKU hK
      have hKmem := hg K hK hKU
      have hKfinite : volume K < (∞ : ℝ≥0∞) := hK.measure_lt_top
      letI instKrEqSmoothEqComponentFiniteMeasureOnCompact :
          IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hKfinite⟩
      have hKcoord : MemLp (fun z => g z i) 2 (volume.restrict K) := by
        change MemLp (fun z => EuclideanSpace.proj (𝕜 := ℝ) i (g z))
          2 (volume.restrict K)
        exact hKmem.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
      exact hKcoord.integrable (by norm_num)
    have hloc : LocallyIntegrableOn (fun z => g₁ z i - g₂ z i) U volume :=
      (hlocCoord g₁ h₁.2.2.2.1).sub (hlocCoord g₂ h₂.2.2.2.1)
    have hdiff : ∀ᵐ z ∂volume, z ∈ U → g₁ z i - g₂ z i = 0 :=
      hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (by
    intro ψ hψsmooth hψcompact hψsupport
    have hprod (g : ℝ × GKEK.Phase d → GKEK.Pos d)
        (hg : LocallyIntegrableOn (fun z => g z i) U volume) :
        Integrable (fun z => g z i * ψ z) volume := by
      have hlocprod : LocallyIntegrableOn (fun z => g z i * ψ z) U volume :=
        hg.mul_continuousOn hψsmooth.continuous.continuousOn hU.isLocallyClosed
      have hprodK : IntegrableOn (fun z => g z i * ψ z) (tsupport ψ) volume :=
        hlocprod.integrableOn_compact_subset hψsupport hψcompact
      have hsupp : Function.support (fun z => g z i * ψ z) ⊆ tsupport ψ := by
        intro z hz
        apply subset_tsupport ψ
        apply Function.mem_support.mpr
        intro hψz
        apply hz
        simp [hψz]
      exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hprodK
    have hg₁i : LocallyIntegrableOn (fun z => g₁ z i) U volume := hlocCoord g₁ h₁.2.2.2.1
    have hg₂i : LocallyIntegrableOn (fun z => g₂ z i) U volume := hlocCoord g₂ h₂.2.2.2.1
    have hprod₁ := hprod g₁ hg₁i
    have hprod₂ := hprod g₂ hg₂i
    have hEq₁ := h₁.2.2.2.2 ψ ⟨hψsmooth, hψcompact⟩ hψsupport i
    have hEq₂ := h₂.2.2.2.2 ψ ⟨hψsmooth, hψcompact⟩ hψsupport i
    have hzero : ∫ z, ψ z • (g₁ z i - g₂ z i) ∂volume = 0 := by
      have hset : ∫ z in U, (g₁ z i - g₂ z i) * ψ z ∂volume = 0 := by
        rw [show (fun z => (g₁ z i - g₂ z i) * ψ z) =
          (fun z => g₁ z i * ψ z - g₂ z i * ψ z) by funext z; ring]
        rw [integral_sub hprod₁.integrableOn hprod₂.integrableOn]
        have hEq₁' : (∫ z in U, g₁ z i * ψ z ∂volume) =
            -(∫ z in U, f z * GKEK.spacetimeMomentumPartial ψ i z ∂volume) := by
          linarith [hEq₁]
        have hEq₂' : (∫ z in U, g₂ z i * ψ z ∂volume) =
            -(∫ z in U, f z * GKEK.spacetimeMomentumPartial ψ i z ∂volume) := by
          linarith [hEq₂]
        rw [hEq₁', hEq₂']
        ring
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)]
      · simpa [smul_eq_mul, mul_comm] using hset
      · intro z hz
        have hψz : ψ z = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hz (hψsupport hs))
        simp [hψz]
    exact hzero)
    filter_upwards [hdiff] with z hz
    intro hzU
    exact sub_eq_zero.mp (hz hzU)
  have hAll : ∀ᵐ z ∂volume, ∀ i, z ∈ U → g₁ z i = g₂ z i :=
    ae_all_iff.2 hcomponent
  apply (ae_restrict_iff' hU.measurableSet).2
  filter_upwards [hAll] with z hz
  intro hzU
  ext i
  exact hz i hzU

/-- The smoothed defect identity. This exports the common weak-gradient representative and its
regular finite-on-compacts defect measure used by the full mollified equation below. -/
theorem mollifiedDefectEquation_defectWitness {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (hU : IsOpen U) (lam Λ : ℝ)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (S f : ℝ × GKEK.Phase d → ℝ)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (hfH : f ∈ GKEK.HSpace U) (hf : GKEK.IsWeakSubsolution U A B S f) :
    ∃ g : ℝ × GKEK.Phase d → GKEK.Pos d,
    ∃ m : Measure {z : ℝ × GKEK.Phase d // z ∈ U},
      GKEK.WeakSubsolutionWithGradient U A B S f g ∧ Measure.Regular m ∧
      IsFiniteMeasureOnCompacts m ∧
      ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ U →
        -∫ z in U, f z * GKEK.kineticTransport φ z ∂volume =
          -∫ z in U, inner ℝ (A z (g z)) (GKEK.gradP φ z) ∂volume +
            ∫ z in U, (inner ℝ (B z) (g z) + S z) * φ z ∂volume -
              ∫ z : {z : ℝ × GKEK.Phase d // z ∈ U}, φ z.1 ∂m := by
  obtain ⟨g₀, hsub⟩ := hf
  obtain ⟨g, m, hgrad, hmregular, hmfinite, hequation⟩ :=
    weakSubsolutionDefectMeasure U hU lam Λ A B S f hcoef hfH ⟨g₀, hsub⟩
  have hgradAE := krEqSmoothEqWeakGradientUnique hU hgrad hsub.1
  have hweak : GKEK.WeakSubsolutionWithGradient U A B S f g := by
    refine ⟨hgrad, ?_⟩
    intro φ hφ hφsupport hφnonneg
    have hineq := hsub.2 φ hφ hφsupport hφnonneg
    have hflux :
        ∫ z in U, inner ℝ (A z (g z)) (GKEK.gradP φ z) ∂volume =
          ∫ z in U, inner ℝ (A z (g₀ z)) (GKEK.gradP φ z) ∂volume := by
      apply integral_congr_ae
      filter_upwards [hgradAE] with z hz
      simp [hz]
    have hsource :
        ∫ z in U, (inner ℝ (B z) (g z) + S z) * φ z ∂volume =
          ∫ z in U, (inner ℝ (B z) (g₀ z) + S z) * φ z ∂volume := by
      apply integral_congr_ae
      filter_upwards [hgradAE] with z hz
      simp [hz]
    rw [← hflux, ← hsource] at hineq
    exact hineq
  exact ⟨g, m, hweak, hmregular, hmfinite,
    fun φ hφ hs => (hequation φ hφ hs).2.2.2.2⟩

private def krEqSmoothEqDilationFormula {d : ℕ} (r : ℝ)
    (z : ℝ × GKEK.Phase d) : ℝ × GKEK.Phase d :=
  (r ^ 2 * z.1, GKEK.Phase.mk (r ^ 3 • z.2.q) (r • z.2.p))

private theorem krEqSmoothEq_phaseMk_continuous {d : ℕ} :
    Continuous (fun p : GKEK.Pos d × GKEK.Pos d =>
      GKEK.Phase.mk p.1 p.2) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  change Continuous e.symm
  exact e.symm.continuous

private theorem krEqSmoothEq_dilationFormula_continuous {d : ℕ} :
    Continuous (Function.uncurry (krEqSmoothEqDilationFormula (d := d))) := by
  change Continuous (fun p : ℝ × (ℝ × GKEK.Phase d) =>
    (p.1 ^ 2 * p.2.1,
      GKEK.Phase.mk (p.1 ^ 3 • p.2.2.q) (p.1 • p.2.2.p)))
  have hq : Continuous (fun p : ℝ × (ℝ × GKEK.Phase d) => p.2.2.q) := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
    change Continuous (fun p : ℝ × (ℝ × GKEK.Phase d) => (e p.2.2).1)
    fun_prop
  have hp : Continuous (fun p : ℝ × (ℝ × GKEK.Phase d) => p.2.2.p) := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
    change Continuous (fun p : ℝ × (ℝ × GKEK.Phase d) => (e p.2.2).2)
    fun_prop
  have hqscale : Continuous (fun p : ℝ × (ℝ × GKEK.Phase d) =>
      p.1 ^ 3 • p.2.2.q) :=
    continuous_smul.comp ((by fun_prop : Continuous (fun p : ℝ ×
      (ℝ × GKEK.Phase d) => p.1 ^ 3)).prodMk hq)
  have hpscale : Continuous (fun p : ℝ × (ℝ × GKEK.Phase d) =>
      p.1 • p.2.2.p) :=
    continuous_smul.comp (continuous_fst.prodMk hp)
  have hphase : Continuous (fun p : ℝ × (ℝ × GKEK.Phase d) =>
      (p.1 ^ 3 • p.2.2.q, p.1 • p.2.2.p)) :=
    Continuous.prodMk hqscale hpscale
  exact Continuous.prodMk (by fun_prop : Continuous (fun p : ℝ × (ℝ × GKEK.Phase d) =>
      p.1 ^ 2 * p.2.1)) (krEqSmoothEq_phaseMk_continuous.comp hphase)

private theorem krEqSmoothEq_dilationFormula_eq {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z : ℝ × GKEK.Phase d) :
    krEqSmoothEqDilationFormula r z = GKEK.kineticDilation r hr z := by
  rfl

private theorem krEqSmoothEq_dilation_inverse {d : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (z : ℝ × GKEK.Phase d) :
    GKEK.kineticDilation δ hδ
        (GKEK.kineticDilation δ⁻¹ (by positivity) z) = z := by
  apply Prod.ext
  · simp only [GKEK.kineticDilation]
    have hpow : δ ^ 2 * δ⁻¹ ^ 2 = 1 := by field_simp [hδ.ne']
    rw [← mul_assoc, hpow, one_mul]
  · apply WithLp.ofLp_injective 2
    simp only [GKEK.kineticDilation, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_toLp]
    apply Prod.ext
    · rw [smul_smul]
      have hpow : δ ^ 3 * δ⁻¹ ^ 3 = 1 := by field_simp [hδ.ne']
      rw [hpow, one_smul]
    · simp [smul_smul, mul_inv_cancel₀ hδ.ne']

private theorem krEqSmoothEq_scaledSupport {d : ℕ}
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρc : HasCompactSupport ρ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ a : ℝ × GKEK.Phase d,
      a ∈ tsupport (fun z => Real.rpow δ (-(4 * (d : ℝ) + 2)) *
        ρ (GKEK.kineticDilation δ⁻¹ (by positivity) z)) →
      ∃ s ∈ tsupport ρ, a = GKEK.kineticDilation δ hδ s := by
  let ρδ : ℝ × GKEK.Phase d → ℝ := fun z =>
    Real.rpow δ (-(4 * (d : ℝ) + 2)) *
      ρ (GKEK.kineticDilation δ⁻¹ (by positivity) z)
  let D : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d :=
    fun s => GKEK.kineticDilation δ hδ s
  have hDc : Continuous D := by
    rw [show D = krEqSmoothEqDilationFormula δ by
      funext s
      exact (krEqSmoothEq_dilationFormula_eq δ hδ s).symm]
    exact (krEqSmoothEq_dilationFormula_continuous (d := d)).comp
      (continuous_const.prodMk continuous_id)
  have hImage : IsCompact (D '' tsupport ρ) := hρc.image hDc
  have hSupport : Function.support ρδ ⊆ D '' tsupport ρ := by
    intro a ha
    have hρa : ρ (GKEK.kineticDilation δ⁻¹ (by positivity) a) ≠ 0 := by
      have hne : ρδ a ≠ 0 := Function.mem_support.mp ha
      exact (mul_ne_zero_iff.mp hne).2
    have hs : GKEK.kineticDilation δ⁻¹ (by positivity) a ∈ tsupport ρ :=
      subset_closure (Function.mem_support.mpr hρa)
    refine ⟨GKEK.kineticDilation δ⁻¹ (by positivity) a, hs, ?_⟩
    change GKEK.kineticDilation δ hδ
      (GKEK.kineticDilation δ⁻¹ (by positivity) a) = a
    exact krEqSmoothEq_dilation_inverse δ hδ a
  change ∀ a : ℝ × GKEK.Phase d,
    a ∈ tsupport ρδ → ∃ s ∈ tsupport ρ, a = GKEK.kineticDilation δ hδ s
  intro a ha
  change a ∈ closure (Function.support ρδ) at ha
  have haImage : a ∈ D '' tsupport ρ :=
    closure_minimal hSupport hImage.isClosed ha
  rcases haImage with ⟨s, hs, hsa⟩
  refine ⟨s, hs, ?_⟩
  simpa [D] using hsa.symm

private theorem krEqSmoothEq_groupInvContDiff {d : ℕ} :
    ContDiff ℝ ∞ (GKEK.kolmogorovInv (d := d)) := by
  obtain ⟨⟨_, _, _, _, _, hinv, _⟩, _, _⟩ :=
    GKEK.Internal.Regularity.group (0, GKEK.Phase.mk (d := d) 0 0)
      (fun _ => 1) (fun _ => 1) measurable_const measurable_const
      (fun _ => 0) contDiff_const
  exact hinv

private theorem krEqSmoothEq_smallDilation {d : ℕ}
    (K : Set (ℝ × GKEK.Phase d)) (hK : IsCompact K)
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρc : HasCompactSupport ρ)
    (η : ℝ) (hη : 0 < η) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ : ℝ, (hδ : 0 < δ) → δ < δ₀ →
        ∀ s ∈ tsupport ρ, ∀ z ∈ K,
          dist (GKEK.kolmogorovMul
            (GKEK.kolmogorovInv
              (GKEK.kineticDilation δ hδ s)) z) z < η := by
  let D : ℝ × ((ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d)) →
      ℝ × GKEK.Phase d :=
    fun x => GKEK.kolmogorovMul
      (GKEK.kolmogorovInv (krEqSmoothEqDilationFormula x.1 x.2.1)) x.2.2
  let C : Set (ℝ × (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d)) :=
    Set.Icc 0 1 ×ˢ (tsupport ρ ×ˢ K)
  have hC : IsCompact C :=
    (isCompact_Icc.prod (hρc.isCompact.prod hK))
  have hDcontinuous : Continuous D := by
    have hmul : Continuous (fun x : (ℝ × GKEK.Phase d) ×
        (ℝ × GKEK.Phase d) => GKEK.kolmogorovMul x.1 x.2) := by
      let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
      have hq0 : Continuous (fun x : (ℝ × GKEK.Phase d) ×
          (ℝ × GKEK.Phase d) => x.1.2.q) := by
        change Continuous (fun x : (ℝ × GKEK.Phase d) ×
          (ℝ × GKEK.Phase d) => (e x.1.2).1)
        exact continuous_fst.comp (e.continuous.comp (continuous_snd.comp continuous_fst))
      have hp0 : Continuous (fun x : (ℝ × GKEK.Phase d) ×
          (ℝ × GKEK.Phase d) => x.1.2.p) := by
        change Continuous (fun x : (ℝ × GKEK.Phase d) ×
          (ℝ × GKEK.Phase d) => (e x.1.2).2)
        exact continuous_snd.comp (e.continuous.comp (continuous_snd.comp continuous_fst))
      have hq1 : Continuous (fun x : (ℝ × GKEK.Phase d) ×
          (ℝ × GKEK.Phase d) => x.2.2.q) := by
        change Continuous (fun x : (ℝ × GKEK.Phase d) ×
          (ℝ × GKEK.Phase d) => (e x.2.2).1)
        exact continuous_fst.comp (e.continuous.comp (continuous_snd.comp continuous_snd))
      have hp1 : Continuous (fun x : (ℝ × GKEK.Phase d) ×
          (ℝ × GKEK.Phase d) => x.2.2.p) := by
        change Continuous (fun x : (ℝ × GKEK.Phase d) ×
          (ℝ × GKEK.Phase d) => (e x.2.2).2)
        exact continuous_snd.comp (e.continuous.comp (continuous_snd.comp continuous_snd))
      have ht0 : Continuous (fun x : (ℝ × GKEK.Phase d) ×
          (ℝ × GKEK.Phase d) => x.1.1) := continuous_fst.comp continuous_fst
      have ht1 : Continuous (fun x : (ℝ × GKEK.Phase d) ×
          (ℝ × GKEK.Phase d) => x.2.1) := continuous_fst.comp continuous_snd
      have hq : Continuous (fun x : (ℝ × GKEK.Phase d) ×
          (ℝ × GKEK.Phase d) => x.1.2.q + x.2.2.q + x.2.1 • x.1.2.p) := by
        fun_prop
      have hp : Continuous (fun x : (ℝ × GKEK.Phase d) ×
          (ℝ × GKEK.Phase d) => x.1.2.p + x.2.2.p) := by fun_prop
      have hphase : Continuous (fun x : (ℝ × GKEK.Phase d) ×
          (ℝ × GKEK.Phase d) =>
          GKEK.Phase.mk (x.1.2.q + x.2.2.q + x.2.1 • x.1.2.p)
            (x.1.2.p + x.2.2.p)) := by
        exact krEqSmoothEq_phaseMk_continuous.comp (hq.prodMk hp)
      exact ht0.add ht1 |>.prodMk hphase
    have hinv : Continuous (GKEK.kolmogorovInv (d := d)) := by
      exact (krEqSmoothEq_groupInvContDiff (d := d)).continuous
    have hformula := krEqSmoothEq_dilationFormula_continuous (d := d)
    have hfirst : Continuous (fun x : ℝ × ((ℝ × GKEK.Phase d) ×
        (ℝ × GKEK.Phase d)) =>
        GKEK.kolmogorovInv
          (krEqSmoothEqDilationFormula x.1 x.2.1)) := by
      exact hinv.comp (hformula.comp (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd)))
    have hpair : Continuous (fun x : ℝ × ((ℝ × GKEK.Phase d) ×
        (ℝ × GKEK.Phase d)) =>
        (GKEK.kolmogorovInv
          (krEqSmoothEqDilationFormula x.1 x.2.1), x.2.2)) :=
      hfirst.prodMk (continuous_snd.comp continuous_snd)
    exact hmul.comp hpair
  have hUC : UniformContinuousOn D C :=
    hC.uniformContinuousOn_of_continuous hDcontinuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hUC
  obtain ⟨r₀, hr₀, hmod⟩ := hUC η hη
  refine ⟨min r₀ 1, lt_min hr₀ (by norm_num), min_le_right .., ?_⟩
  intro δ hδ hδ₀ s hs z hz
  have hδ1 : δ ≤ 1 := (lt_of_lt_of_le hδ₀ (min_le_right ..)).le
  have hx : (δ, (s, z)) ∈ C := by
    simp only [C, Set.mem_prod, Set.mem_Icc]
    exact ⟨⟨le_of_lt hδ, hδ1⟩, hs, hz⟩
  have hy : (0, (s, z)) ∈ C := by
    simp [C, hs, hz]
  have hdist : dist (δ, (s, z)) (0, (s, z)) < r₀ := by
    rw [dist_prod_same_right, Real.dist_eq, sub_zero, abs_of_pos hδ]
    exact lt_of_lt_of_le hδ₀ (min_le_left ..)
  have hclose := hmod (δ, (s, z)) hx (0, (s, z)) hy hdist
  have hzero : krEqSmoothEqDilationFormula 0 s = 0 := by
    ext
    · simp [krEqSmoothEqDilationFormula]
    · apply WithLp.ofLp_injective 2
      simp [krEqSmoothEqDilationFormula, GKEK.Phase.mk,
        GKEK.Phase.q, GKEK.Phase.p]
  have hDδ : krEqSmoothEqDilationFormula δ s =
      GKEK.kineticDilation δ hδ s :=
    krEqSmoothEq_dilationFormula_eq δ hδ s
  have hpointδ : D (δ, (s, z)) = GKEK.kolmogorovMul
      (GKEK.kolmogorovInv (GKEK.kineticDilation δ hδ s)) z := by
    simp [D, hDδ]
  have hpoint0 : D (0, (s, z)) = z := by
    change GKEK.kolmogorovMul
      (GKEK.kolmogorovInv (krEqSmoothEqDilationFormula 0 s)) z = z
    rw [hzero]
    apply Prod.ext
    · simp [GKEK.kolmogorovMul, GKEK.kolmogorovInv]
    · apply WithLp.ofLp_injective 2
      simp [GKEK.kolmogorovMul, GKEK.kolmogorovInv,
        GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
      rfl
  rw [hpointδ, hpoint0] at hclose
  exact hclose

private theorem krEqSmoothEq_smallKernel_inside {d : ℕ}
    (K : Set (ℝ × GKEK.Phase d)) (hK : IsCompact K)
    (η : ℝ) (hη : 0 < η)
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρc : HasCompactSupport ρ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, (hδ : 0 < δ) → δ < δ₀ →
        ∀ a ∈ tsupport (fun z => Real.rpow δ (-(4 * (d : ℝ) + 2)) *
          ρ (GKEK.kineticDilation δ⁻¹ (by exact inv_pos.mpr hδ) z)),
          ∀ z ∈ K, GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z ∈
            Metric.cthickening η K := by
  obtain ⟨δ₀, hδ₀, hδ₀one, hsmall⟩ :=
    krEqSmoothEq_smallDilation K hK ρ hρc η hη
  refine ⟨δ₀, hδ₀, fun δ hδ hδlt => ?_⟩
  intro a ha z hz
  rcases krEqSmoothEq_scaledSupport ρ hρc δ hδ a ha with ⟨s, hs, rfl⟩
  have hdist := hsmall δ hδ hδlt s hs z hz
  have hthick : GKEK.kolmogorovMul
      (GKEK.kolmogorovInv (GKEK.kineticDilation δ hδ s)) z ∈
        Metric.thickening η K :=
    (Metric.mem_thickening_iff).2 ⟨z, hz, hdist⟩
  have hcthick : GKEK.kolmogorovMul
      (GKEK.kolmogorovInv (GKEK.kineticDilation δ hδ s)) z ∈
        Metric.cthickening η K :=
    Metric.thickening_subset_cthickening_of_le le_rfl K hthick
  simpa using hcthick

private theorem krEqSmoothEq_coefficientOpNormBound {d : ℕ} {lam Λ : ℝ}
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ)
    (T : GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (hsym : ∀ x y, inner ℝ (T x) y = inner ℝ x (T y))
    (hquad : ∀ x, lam * ‖x‖ ^ 2 ≤ inner ℝ (T x) x ∧
      inner ℝ (T x) x ≤ Λ * ‖x‖ ^ 2) : ‖T‖ ≤ Λ := by
  have hSym : (T : GKEK.Pos d →ₗ[ℝ] GKEK.Pos d).IsSymmetric := hsym
  rw [T.norm_eq_iSup_rayleighQuotient hSym]
  refine ciSup_le fun x => ?_
  by_cases hx : x = 0
  · simpa [hx] using hΛ
  have hxnorm : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hq : T.rayleighQuotient x = inner ℝ (T x) x / ‖x‖ ^ 2 := by
    simp [ContinuousLinearMap.rayleighQuotient,
      ContinuousLinearMap.reApplyInnerSelf_apply]
  rw [hq]
  apply abs_le.mpr
  constructor
  · have hnonneg : 0 ≤ inner ℝ (T x) x / ‖x‖ ^ 2 :=
      div_nonneg (by nlinarith [(hquad x).1]) (le_of_lt hxnorm)
    nlinarith [hnonneg]
  · exact (div_le_iff₀ hxnorm).2 (hquad x).2

private theorem krEqSmoothEq_fluxLocallyMemLp {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (lam Λ : ℝ)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S : ℝ × GKEK.Phase d → ℝ)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (g : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hg : GKEK.LocallyMemLpOn volume U g) :
    GKEK.LocallyMemLpOn volume U (fun z => A z (g z)) := by
  rcases hcoef with ⟨hlam, hlamΛ, hAmeas, _hBmeas, _hSmeas, hcoeffAE, _hSbound⟩
  have hΛ0 : 0 ≤ Λ := (le_of_lt hlam).trans hlamΛ
  have hbound : ∀ᵐ z ∂volume, ‖A z‖ ≤ Λ := by
    filter_upwards [hcoeffAE] with z hz
    exact krEqSmoothEq_coefficientOpNormBound hlam hΛ0 (A z) hz.1
      (fun x => hz.2.1 x)
  intro K hK hKU
  have hgK : MemLp g 2 (volume.restrict K) := hg K hK hKU
  have hboundK : ∀ᵐ z ∂(volume.restrict K), ‖A z‖ ≤ Λ :=
    (ae_restrict_iff' hK.measurableSet).2 (hbound.mono fun z hz _ => hz)
  have hAMem : MemLp A ⊤ (volume.restrict K) :=
    memLp_top_of_bound hAmeas.aestronglyMeasurable Λ hboundK
  have hmeas : AEStronglyMeasurable (fun z => A z (g z)) (volume.restrict K) := by
    exact (ContinuousLinearMap.apply ℝ (GKEK.Pos d)).flip.aestronglyMeasurable_comp₂
      hAMem.aestronglyMeasurable hgK.aestronglyMeasurable
  have hnorm : MemLp (fun z => ‖A z‖ * ‖g z‖) 2 (volume.restrict K) :=
    hAMem.norm.mul hgK.norm
  apply hnorm.of_le hmeas
  filter_upwards with z
  simpa only [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using
    ContinuousLinearMap.le_opNorm (A z) (g z)

set_option linter.style.haveILetI false in
private theorem krEqSmoothEq_lowerLocallyMemLp {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (lam Λ : ℝ)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S : ℝ × GKEK.Phase d → ℝ)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (g : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hg : GKEK.LocallyMemLpOn volume U g) :
    GKEK.LocallyMemLpOn volume U (fun z => inner ℝ (B z) (g z) + S z) := by
  rcases hcoef with ⟨hlam, hlamΛ, _hAmeas, hBmeas, _hSmeas, hcoeffAE, hSbound⟩
  have hΛ0 : 0 ≤ Λ := (le_of_lt hlam).trans hlamΛ
  have hBbound : ∀ᵐ z ∂volume, ‖B z‖ ≤ Λ := by
    filter_upwards [hcoeffAE] with z hz
    exact hz.2.2
  have hSlp : GKEK.LocallyMemLpOn volume U S := by
    have hSvol : MemLp S ⊤ volume := by
      change MemLp S ⊤ (volume.restrict Set.univ) at hSbound
      simpa using hSbound
    intro K hK hKU
    have hSK : MemLp S ⊤ (volume.restrict K) :=
      hSvol.mono_measure Measure.restrict_le_self
    have hKfinite : volume K < (∞ : ℝ≥0∞) := hK.measure_lt_top
    letI instKrEqSmoothEqLowerFiniteMeasureOnCompact :
        IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hKfinite⟩
    exact hSK.mono_exponent (by norm_num)
  intro K hK hKU
  have hgK : MemLp g 2 (volume.restrict K) := hg K hK hKU
  have hBboundK : ∀ᵐ z ∂(volume.restrict K), ‖B z‖ ≤ Λ :=
    (ae_restrict_iff' hK.measurableSet).2 (hBbound.mono fun z hz _ => hz)
  have hBMem : MemLp B ⊤ (volume.restrict K) :=
    memLp_top_of_bound hBmeas.aestronglyMeasurable Λ hBboundK
  have hBG : MemLp (fun z => inner ℝ (B z) (g z)) 2 (volume.restrict K) := by
    apply MemLp.of_bilin (inner ℝ) 1 hBMem hgK continuous_inner
    filter_upwards with z
    simpa using nnNorm_inner_le_nnNorm (B z) (g z)
  exact hBG.add (hSlp K hK hKU)

private theorem krEqSmoothEq_phaseMk_contDiff {d : ℕ} :
    ContDiff ℝ ∞ (fun p : GKEK.Pos d × GKEK.Pos d =>
      GKEK.Phase.mk p.1 p.2) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  change ContDiff ℝ ∞ e.symm
  exact e.symm.contDiff

private theorem krEqSmoothEq_dilationFormula_contDiff {d : ℕ} :
    ContDiff ℝ ∞ (Function.uncurry (krEqSmoothEqDilationFormula (d := d))) := by
  change ContDiff ℝ ∞ (fun p : ℝ × (ℝ × GKEK.Phase d) =>
    (p.1 ^ 2 * p.2.1,
      GKEK.Phase.mk (p.1 ^ 3 • p.2.2.q) (p.1 • p.2.2.p)))
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  have hq : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × GKEK.Phase d) =>
      p.1 ^ 3 • p.2.2.q) := by
    change ContDiff ℝ ∞ (fun p : ℝ × (ℝ × GKEK.Phase d) =>
      p.1 ^ 3 • (e p.2.2).1)
    fun_prop
  have hp : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × GKEK.Phase d) =>
      p.1 • p.2.2.p) := by
    change ContDiff ℝ ∞ (fun p : ℝ × (ℝ × GKEK.Phase d) =>
      p.1 • (e p.2.2).2)
    fun_prop
  exact (by fun_prop : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × GKEK.Phase d) =>
      p.1 ^ 2 * p.2.1)).prodMk
    (krEqSmoothEq_phaseMk_contDiff.comp (hq.prodMk hp))

private theorem krEqSmoothEq_kineticDilationContDiff {d : ℕ} (r : ℝ) (hr : 0 < r) :
    ContDiff ℝ ∞ (GKEK.kineticDilation (d := d) r hr) := by
  rw [show GKEK.kineticDilation r hr = krEqSmoothEqDilationFormula r by
    funext z
    exact (krEqSmoothEq_dilationFormula_eq r hr z).symm]
  exact (krEqSmoothEq_dilationFormula_contDiff (d := d)).comp
    (contDiff_const.prodMk contDiff_id)

private theorem krEqSmoothEq_scaledKernelContDiff {d : ℕ}
    (δ : ℝ) (hδ : 0 < δ) (ρ : ℝ × GKEK.Phase d → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (fun z => Real.rpow δ (-(4 * (d : ℝ) + 2)) *
      ρ (GKEK.kineticDilation δ⁻¹ (by positivity) z)) := by
  have hδinv : 0 < δ⁻¹ := inv_pos.mpr hδ
  exact contDiff_const.mul (hρ.comp
    (krEqSmoothEq_kineticDilationContDiff δ⁻¹ hδinv))

private theorem krEqSmoothEq_groupMul_contDiff {d : ℕ} :
    ContDiff ℝ ∞ (Function.uncurry (GKEK.kolmogorovMul (d := d))) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  have hq0 : ContDiff ℝ ∞ (fun x : (ℝ × GKEK.Phase d) ×
      (ℝ × GKEK.Phase d) => x.1.2.q) := by
    change ContDiff ℝ ∞ (fun x : (ℝ × GKEK.Phase d) ×
      (ℝ × GKEK.Phase d) => (e x.1.2).1)
    fun_prop
  have hp0 : ContDiff ℝ ∞ (fun x : (ℝ × GKEK.Phase d) ×
      (ℝ × GKEK.Phase d) => x.1.2.p) := by
    change ContDiff ℝ ∞ (fun x : (ℝ × GKEK.Phase d) ×
      (ℝ × GKEK.Phase d) => (e x.1.2).2)
    fun_prop
  have hq1 : ContDiff ℝ ∞ (fun x : (ℝ × GKEK.Phase d) ×
      (ℝ × GKEK.Phase d) => x.2.2.q) := by
    change ContDiff ℝ ∞ (fun x : (ℝ × GKEK.Phase d) ×
      (ℝ × GKEK.Phase d) => (e x.2.2).1)
    fun_prop
  have hp1 : ContDiff ℝ ∞ (fun x : (ℝ × GKEK.Phase d) ×
      (ℝ × GKEK.Phase d) => x.2.2.p) := by
    change ContDiff ℝ ∞ (fun x : (ℝ × GKEK.Phase d) ×
      (ℝ × GKEK.Phase d) => (e x.2.2).2)
    fun_prop
  have htime0 : ContDiff ℝ ∞ (fun x : (ℝ × GKEK.Phase d) ×
      (ℝ × GKEK.Phase d) => x.1.1) := contDiff_fst.comp contDiff_fst
  have htime1 : ContDiff ℝ ∞ (fun x : (ℝ × GKEK.Phase d) ×
      (ℝ × GKEK.Phase d) => x.2.1) := contDiff_fst.comp contDiff_snd
  have hq : ContDiff ℝ ∞ (fun x : (ℝ × GKEK.Phase d) ×
      (ℝ × GKEK.Phase d) => x.1.2.q + x.2.2.q + x.2.1 • x.1.2.p) := by
    fun_prop
  have hp : ContDiff ℝ ∞ (fun x : (ℝ × GKEK.Phase d) ×
      (ℝ × GKEK.Phase d) => x.1.2.p + x.2.2.p) := by fun_prop
  have hphase : ContDiff ℝ ∞ (fun x : (ℝ × GKEK.Phase d) ×
      (ℝ × GKEK.Phase d) => GKEK.Phase.mk
        (x.1.2.q + x.2.2.q + x.2.1 • x.1.2.p) (x.1.2.p + x.2.2.p)) :=
    krEqSmoothEq_phaseMk_contDiff.comp (hq.prodMk hp)
  change ContDiff ℝ ∞ (fun x : (ℝ × GKEK.Phase d) ×
    (ℝ × GKEK.Phase d) => (x.1.1 + x.2.1,
      GKEK.Phase.mk (x.1.2.q + x.2.2.q + x.2.1 • x.1.2.p)
        (x.1.2.p + x.2.2.p)))
  exact (htime0.add htime1).prodMk hphase

private theorem krEqSmoothEq_groupMulInv_contDiff {d : ℕ} :
    ContDiff ℝ ∞ (Function.uncurry (fun z w : ℝ × GKEK.Phase d =>
      GKEK.kolmogorovMul z (GKEK.kolmogorovInv w))) := by
  have hinv : ContDiff ℝ ∞ (GKEK.kolmogorovInv (d := d)) := by
    exact krEqSmoothEq_groupInvContDiff
  exact krEqSmoothEq_groupMul_contDiff.comp
    (contDiff_fst.prodMk (hinv.comp contDiff_snd))

private theorem krEqSmoothEq_invMulMeasurePreserving {d : ℕ}
    (z : ℝ × GKEK.Phase d) :
    MeasurePreserving (fun a : ℝ × GKEK.Phase d =>
      GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) volume volume := by
  have hinv : ContDiff ℝ ∞ (GKEK.kolmogorovInv (d := d)) := by
    exact krEqSmoothEq_groupInvContDiff
  have hmapCD : ContDiff ℝ ∞ (fun a : ℝ × GKEK.Phase d =>
      GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) := by
    exact krEqSmoothEq_groupMul_contDiff.comp
      ((hinv.prodMk contDiff_const))
  have hmapMeas : Measurable (fun a : ℝ × GKEK.Phase d =>
      GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) := hmapCD.continuous.measurable
  refine ⟨hmapMeas, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hmapMeas hs]
  let k : (ℝ × GKEK.Phase d) → ℝ≥0∞ := s.indicator fun _ => (1 : ℝ≥0∞)
  have hk : Measurable k := measurable_const.indicator hs
  have hgroup := GKEK.Internal.Regularity.group
    (a := (0, GKEK.Phase.mk 0 0)) k (fun _ => 1) hk measurable_const
    (fun _ => 0) (contDiff_const :
      ContDiff ℝ (2 : ℕ∞ω) (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)))
  rcases hgroup with ⟨_, ⟨_, hright⟩, _⟩
  have h := hright z
  calc
    volume ((fun a : ℝ × GKEK.Phase d =>
        GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) ⁻¹' s) =
        ∫⁻ a, k (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) ∂volume := by
      simpa [k] using
        (lintegral_indicator_const_comp hmapMeas hs (1 : ℝ≥0∞)).symm
    _ = ∫⁻ a, k a ∂volume := h
    _ = volume s := by
      convert (lintegral_indicator_one (μ := volume) hs) using 1

private theorem krEqSmoothEq_mulInvMul {d : ℕ}
    (z w : ℝ × GKEK.Phase d) :
    GKEK.kolmogorovMul
      (GKEK.kolmogorovInv (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w))) z = w := by
  apply Prod.ext
  · simp [GKEK.kolmogorovMul, GKEK.kolmogorovInv]
  · apply WithLp.ofLp_injective 2
    apply Prod.ext
    · ext i
      simp only [GKEK.kolmogorovMul, GKEK.kolmogorovInv,
        GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
        WithLp.ofLp_toLp, PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply]
      ring
    · ext i
      simp only [GKEK.kolmogorovMul, GKEK.kolmogorovInv,
        GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
        WithLp.ofLp_toLp, PiLp.add_apply, PiLp.neg_apply]
      ring

private theorem krEqSmoothEq_mulInvLeft {d : ℕ}
    (a z : ℝ × GKEK.Phase d) :
    GKEK.kolmogorovMul z
      (GKEK.kolmogorovInv (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)) = a := by
  apply Prod.ext
  · simp [GKEK.kolmogorovMul, GKEK.kolmogorovInv]
  · apply WithLp.ofLp_injective 2
    apply Prod.ext
    · ext i
      simp only [GKEK.kolmogorovMul, GKEK.kolmogorovInv,
        GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
        WithLp.ofLp_toLp, PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply]
      ring
    · ext i
      simp only [GKEK.kolmogorovMul, GKEK.kolmogorovInv,
        GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
        WithLp.ofLp_toLp, PiLp.add_apply, PiLp.neg_apply]
      ring

set_option linter.style.haveILetI false in
private theorem krEqSmoothEq_measureKernelContDiff {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d))
    (m : Measure {w : ℝ × GKEK.Phase d // w ∈ U})
    (hm : IsFiniteMeasureOnCompacts m)
    (K C : Set (ℝ × GKEK.Phase d))
    (hC : IsCompact C) (hCU : C ⊆ U)
    (ρδ : ℝ × GKEK.Phase d → ℝ) (hρδ : ContDiff ℝ ∞ ρδ)
    (hsupport : ∀ a ∈ tsupport ρδ, ∀ z ∈ K,
      GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z ∈ C) :
    ContDiffOn ℝ ∞ (fun z => ∫ w : {w : ℝ × GKEK.Phase d // w ∈ U},
      ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w.1)) ∂m) K := by
  let incl : C → {w : ℝ × GKEK.Phase d // w ∈ U} :=
    fun x => ⟨x.1, hCU x.2⟩
  have hincl : Continuous incl := by fun_prop
  letI instKrEqSmoothEqCompactCarrier : CompactSpace C :=
    isCompact_iff_compactSpace.mp hC
  let V : Set {w : ℝ × GKEK.Phase d // w ∈ U} := incl '' Set.univ
  have hVcompact : IsCompact V := isCompact_univ.image hincl
  have hVeq : V = (fun w : {w : ℝ × GKEK.Phase d // w ∈ U} => w.1) ⁻¹' C := by
    ext w
    constructor
    · rintro ⟨x, -, rfl⟩
      exact x.2
    · intro hw
      refine ⟨⟨w.1, hw⟩, Set.mem_univ _, ?_⟩
      exact Subtype.ext rfl
  have hkernel : ContDiff ℝ ∞ (Function.uncurry (fun z w :
      ℝ × GKEK.Phase d => ρδ (GKEK.kolmogorovMul z
        (GKEK.kolmogorovInv w)))) :=
    hρδ.comp krEqSmoothEq_groupMulInv_contDiff
  let μ : Measure (ℝ × GKEK.Phase d) := Measure.map Subtype.val m
  have hvalMeas : Measurable (Subtype.val :
      {w : ℝ × GKEK.Phase d // w ∈ U} → ℝ × GKEK.Phase d) := continuous_subtype_val.measurable
  have hμC : μ C < (∞ : ℝ≥0∞) := by
    change (Measure.map Subtype.val m) C < (∞ : ℝ≥0∞)
    rw [Measure.map_apply hvalMeas hC.isClosed.measurableSet, ← hVeq]
    exact hm.lt_top_of_isCompact hVcompact
  have hparam : ContDiff ℝ ∞ (fun z => ∫ w in C,
      ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂μ) :=
    ContDiff.parametric_integral hC subset_rfl hμC.ne hkernel
  have hzero (z : ℝ × GKEK.Phase d) (hz : z ∈ K)
      (w : ℝ × GKEK.Phase d) (hw : w ∉ C) :
      ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) = 0 := by
    by_contra hne
    have ha : GKEK.kolmogorovMul z (GKEK.kolmogorovInv w) ∈ tsupport ρδ :=
      subset_closure (Function.mem_support.mpr hne)
    have hwC := hsupport _ ha z hz
    have halgebra := krEqSmoothEq_mulInvMul z w
    exact hw (halgebra ▸ hwC)
  have heq (z : ℝ × GKEK.Phase d) (hz : z ∈ K) :
      (∫ w : {w : ℝ × GKEK.Phase d // w ∈ U},
        ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w.1)) ∂m) =
      ∫ w in C, ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂μ := by
    calc
      _ = ∫ w, ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂μ := by
        symm
        exact integral_map hvalMeas.aemeasurable
          ((hkernel.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      _ = ∫ w in C, ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂μ := by
        symm
        exact setIntegral_eq_integral_of_forall_compl_eq_zero (hzero z hz)
  refine hparam.contDiffOn.congr ?_
  intro z hz
  exact heq z hz

private theorem krEqSmoothEq_indicatorLocallyIntegrable {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set (ℝ × GKEK.Phase d))
    (f : ℝ × GKEK.Phase d → F) (hf : LocallyIntegrableOn f U volume)
    (C : Set (ℝ × GKEK.Phase d)) (hC : IsCompact C) (hCU : C ⊆ U) :
    Integrable (C.indicator f) volume := by
  classical
  have hCint : IntegrableOn f C volume := hf.integrableOn_compact_subset hCU hC
  have hcutOn : IntegrableOn (C.indicator f) C volume := by
    apply hCint.congr_fun ?_ hC.measurableSet
    intro z hz
    change f z = if z ∈ C then f z else 0
    simp [hz]
  exact hcutOn.integrable_of_forall_notMem_eq_zero (by
    intro z hz
    simp [Set.indicator, hz])

private theorem krEqSmoothEq_indicatorHasCompactSupport {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (C : Set (ℝ × GKEK.Phase d)) (hC : IsCompact C)
    (f : ℝ × GKEK.Phase d → F) : HasCompactSupport (C.indicator f) := by
  classical
  have hsupport : Function.support (C.indicator f) ⊆ C := by
    intro z hz
    by_contra hzC
    apply hz
    simp [Set.indicator, hzC]
  have htsupport : tsupport (C.indicator f) ⊆ C :=
    closure_minimal hsupport hC.isClosed
  exact hC.of_isClosed_subset
    (isClosed_tsupport (f := C.indicator f)) htsupport

private theorem krEqSmoothEq_kernelHasCompactSupport {d : ℕ}
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρc : HasCompactSupport ρ)
    (z : ℝ × GKEK.Phase d) :
    HasCompactSupport (fun w =>
      ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w))) := by
  let D : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Phase d) := fun a =>
    GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z
  have hinv : ContDiff ℝ ∞ (GKEK.kolmogorovInv (d := d)) := by
    exact krEqSmoothEq_groupInvContDiff
  have hDc : Continuous D := by
    change Continuous (fun a => GKEK.kolmogorovMul
      (GKEK.kolmogorovInv a) z)
    exact krEqSmoothEq_groupMul_contDiff.continuous.comp
      (hinv.continuous.prodMk continuous_const)
  have hImage : IsCompact (D '' tsupport ρ) := hρc.isCompact.image hDc
  have hsupport : Function.support (fun w =>
      ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w))) ⊆ D '' tsupport ρ := by
    intro w hw
    let a := GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)
    have ha : a ∈ tsupport ρ :=
      subset_closure (Function.mem_support.mpr (by simpa [a] using
        (Function.mem_support.mp hw)))
    refine ⟨a, ha, ?_⟩
    exact krEqSmoothEq_mulInvMul z w
  have htsupport : tsupport (fun w =>
      ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w))) ⊆ D '' tsupport ρ :=
    closure_minimal hsupport hImage.isClosed
  exact hImage.of_isClosed_subset
    (isClosed_tsupport (f := fun w =>
      ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)))) htsupport

private theorem krEqSmoothEq_mollifyVectorChange {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U K C : Set (ℝ × GKEK.Phase d)) (hCU : C ⊆ U)
    (f f₀ : ℝ × GKEK.Phase d → F) (ρδ : ℝ × GKEK.Phase d → ℝ)
    (hρδ : ContDiff ℝ ∞ ρδ)
    (hf₀ : ∀ z, z ∈ U → f₀ z = f z)
    (hinside : ∀ a ∈ tsupport ρδ, ∀ z ∈ K,
      GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z ∈ C)
    (hfC : Integrable (C.indicator f)) :
    ∀ z ∈ K,
      (∫ a, ρδ a • f₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) ∂volume) =
        ∫ w, ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) •
          (C.indicator f) w ∂volume := by
  classical
  intro z hz
  let T : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Phase d) := fun a =>
    GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z
  have hmp := krEqSmoothEq_invMulMeasurePreserving z
  let g : (ℝ × GKEK.Phase d) → F := fun w =>
    ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) • (C.indicator f) w
  have hkernelCont : Continuous (fun w : ℝ × GKEK.Phase d =>
      ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w))) := by
    exact hρδ.continuous.comp
      (krEqSmoothEq_groupMulInv_contDiff.continuous.comp
        (continuous_const.prodMk continuous_id))
  have hgMeas : AEStronglyMeasurable g volume := by
    exact hkernelCont.aestronglyMeasurable.smul hfC.aestronglyMeasurable
  have hpoint (a : ℝ × GKEK.Phase d) :
      ρδ a • f₀ (T a) = g (T a) := by
    by_cases ha : ρδ a = 0
    · have halgebra := krEqSmoothEq_mulInvLeft a z
      simp [g, T, ha, halgebra]
    · have haSupport : a ∈ tsupport ρδ :=
        subset_closure (Function.mem_support.mpr ha)
      have haC := hinside a haSupport z hz
      have haU := hCU haC
      have haCT : T a ∈ C := haC
      have hvalue₀ := hf₀ (T a) haU
      have hvalueC : (C.indicator f) (T a) = f (T a) := by
        change (if T a ∈ C then f (T a) else 0) = f (T a)
        simp [haCT]
      have halgebra := krEqSmoothEq_mulInvLeft a z
      dsimp [g, T]
      rw [hvalue₀, hvalueC, halgebra]
  calc
    _ = ∫ a, g (T a) ∂volume := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hpoint
    _ = ∫ w, g w ∂volume := by
      have hgmap : AEStronglyMeasurable g (Measure.map T volume) := by
        rw [hmp.map_eq]
        exact hgMeas
      have hchange := (integral_map hmp.measurable.aemeasurable hgmap).symm
      rw [hmp.map_eq] at hchange
      exact hchange

private theorem krEqSmoothEq_mollifyScalarChange {d : ℕ}
    (U K C : Set (ℝ × GKEK.Phase d)) (hCU : C ⊆ U)
    (f f₀ : ℝ × GKEK.Phase d → ℝ) (ρδ : ℝ × GKEK.Phase d → ℝ)
    (hρδ : ContDiff ℝ ∞ ρδ)
    (hf₀ : ∀ z, z ∈ U → f₀ z = f z)
    (hinside : ∀ a ∈ tsupport ρδ, ∀ z ∈ K,
      GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z ∈ C)
    (hfC : Integrable (C.indicator f)) :
    ∀ z ∈ K,
      (∫ a, f₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) * ρδ a ∂volume) =
        ∫ w, (C.indicator f) w *
          ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂volume := by
  simpa [smul_eq_mul, mul_comm] using
    krEqSmoothEq_mollifyVectorChange U K C hCU f f₀ ρδ hρδ hf₀ hinside hfC

private theorem krEqSmoothEq_scaledKernelHasCompactSupport {d : ℕ}
    (δ : ℝ) (hδ : 0 < δ) (ρ : ℝ × GKEK.Phase d → ℝ)
    (hρc : HasCompactSupport ρ) :
    HasCompactSupport (fun z => Real.rpow δ (-(4 * (d : ℝ) + 2)) *
      ρ (GKEK.kineticDilation δ⁻¹ (by positivity) z)) := by
  let ρδ : ℝ × GKEK.Phase d → ℝ := fun z =>
    Real.rpow δ (-(4 * (d : ℝ) + 2)) *
      ρ (GKEK.kineticDilation δ⁻¹ (by positivity) z)
  let D : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Phase d) :=
    GKEK.kineticDilation δ hδ
  have hDcont : Continuous D := by
    rw [show D = krEqSmoothEqDilationFormula δ by
      funext z
      exact (krEqSmoothEq_dilationFormula_eq δ hδ z).symm]
    exact (krEqSmoothEq_dilationFormula_continuous (d := d)).comp
      (continuous_const.prodMk continuous_id)
  have himage : IsCompact (D '' tsupport ρ) := hρc.isCompact.image hDcont
  have hsupport : tsupport ρδ ⊆ D '' tsupport ρ := by
    intro z hz
    rcases krEqSmoothEq_scaledSupport ρ hρc δ hδ z hz with ⟨s, hs, hsz⟩
    exact ⟨s, hs, hsz.symm⟩
  have hcompact : IsCompact (tsupport ρδ) :=
    himage.of_isClosed_subset (isClosed_tsupport (f := ρδ)) hsupport
  exact hcompact

set_option linter.style.haveILetI false in
private theorem krEqSmoothEq_scalarKernelContDiff {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (hf : Integrable f)
    (hfc : HasCompactSupport f)
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) :
    ContDiff ℝ ∞ (fun z =>
      ∫ w, f w * ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂volume) := by
  let k : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Phase d) → ℝ :=
    fun z w => ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w))
  let fM : ℝ × GKEK.Phase d → ℝ := hf.aestronglyMeasurable.mk f
  have hfM : Integrable fM := hf.congr hf.aestronglyMeasurable.ae_eq_mk
  have hfMf : fM =ᵐ[volume] f := hf.aestronglyMeasurable.ae_eq_mk.symm
  let fplus : ℝ × GKEK.Phase d → ℝ := fun w => max (fM w) 0
  let fminus : ℝ × GKEK.Phase d → ℝ := fun w => max (-fM w) 0
  let qplusDensity : ℝ × GKEK.Phase d → ℝ≥0∞ := fun w => ENNReal.ofReal (fplus w)
  let qminusDensity : ℝ × GKEK.Phase d → ℝ≥0∞ := fun w => ENNReal.ofReal (fminus w)
  let qplus : Measure (ℝ × GKEK.Phase d) := volume.withDensity qplusDensity
  let qminus : Measure (ℝ × GKEK.Phase d) := volume.withDensity qminusDensity
  have hqplusDensity : Measurable qplusDensity := by
    exact ENNReal.measurable_ofReal.comp (Measurable.max
      hf.aestronglyMeasurable.measurable_mk measurable_const)
  have hqminusDensity : Measurable qminusDensity := by
    exact ENNReal.measurable_ofReal.comp (Measurable.max
      (measurable_neg.comp hf.aestronglyMeasurable.measurable_mk) measurable_const)
  have hqplusTop : (∫⁻ w, qplusDensity w ∂volume) ≠ (∞ : ℝ≥0∞) := by
    apply (lt_top_iff_ne_top).mp
    calc
      ∫⁻ w, qplusDensity w ∂volume ≤ ∫⁻ w, ENNReal.ofReal ‖fM w‖ ∂volume := by
        apply lintegral_mono
        intro w
        apply ENNReal.ofReal_le_ofReal
        dsimp [qplusDensity, fplus]
        exact (max_le_iff.mpr ⟨le_abs_self _, abs_nonneg _⟩)
      _ < (∞ : ℝ≥0∞) := by
        exact (hasFiniteIntegral_iff_norm fM).mp hfM.hasFiniteIntegral
  have hqminusTop : (∫⁻ w, qminusDensity w ∂volume) ≠ (∞ : ℝ≥0∞) := by
    apply (lt_top_iff_ne_top).mp
    calc
      ∫⁻ w, qminusDensity w ∂volume ≤ ∫⁻ w, ENNReal.ofReal ‖fM w‖ ∂volume := by
        apply lintegral_mono
        intro w
        apply ENNReal.ofReal_le_ofReal
        dsimp [qminusDensity, fminus]
        exact (max_le_iff.mpr
          ⟨by simpa [abs_neg] using (le_abs_self (-fM w)), abs_nonneg _⟩)
      _ < (∞ : ℝ≥0∞) := by
        exact (hasFiniteIntegral_iff_norm fM).mp hfM.hasFiniteIntegral
  have hplusAEMeas : AEStronglyMeasurable fplus volume := by
    exact ((hfM.pos_part).aestronglyMeasurable)
  have hminusAEMeas : AEStronglyMeasurable fminus volume := by
    exact (hfM.neg_part).aestronglyMeasurable
  have hplusAE : ∀ᵐ w ∂qplus, w ∈ tsupport f := by
    rw [ae_withDensity_iff hqplusDensity]
    filter_upwards [hfMf] with w hw
    intro hne
    apply subset_closure (Function.mem_support.mpr ?_)
    intro hfw
    apply hne
    dsimp [qplusDensity, fplus]
    rw [hw, hfw]
    simp
  have hminusAE : ∀ᵐ w ∂qminus, w ∈ tsupport f := by
    rw [ae_withDensity_iff hqminusDensity]
    filter_upwards [hfMf] with w hw
    intro hne
    apply subset_closure (Function.mem_support.mpr ?_)
    intro hfw
    apply hne
    dsimp [qminusDensity, fminus]
    rw [hw, hfw]
    simp
  have hqplusComp : IsCompact qplus.support :=
    hfc.isCompact.of_isClosed_subset qplus.isClosed_support
      (Measure.support_subset_of_isClosed hfc.isCompact.isClosed hplusAE)
  have hqminusComp : IsCompact qminus.support :=
    hfc.isCompact.of_isClosed_subset qminus.isClosed_support
      (Measure.support_subset_of_isClosed hfc.isCompact.isClosed hminusAE)
  letI instKrEqSmoothEqPositiveDensityFinite : IsFiniteMeasure qplus :=
    isFiniteMeasure_withDensity hqplusTop
  letI instKrEqSmoothEqNegativeDensityFinite : IsFiniteMeasure qminus :=
    isFiniteMeasure_withDensity hqminusTop
  have hk : ContDiff ℝ ∞ (Function.uncurry k) :=
    hρ.comp krEqSmoothEq_groupMulInv_contDiff
  have hparamPlus : ContDiff ℝ ∞ (fun z =>
      ∫ w in qplus.support, k z w ∂qplus) :=
    ContDiff.parametric_integral hqplusComp subset_rfl
      (measure_ne_top qplus qplus.support) hk
  have hparamMinus : ContDiff ℝ ∞ (fun z =>
      ∫ w in qminus.support, k z w ∂qminus) :=
    ContDiff.parametric_integral hqminusComp subset_rfl
      (measure_ne_top qminus qminus.support) hk
  have hplusFull : (fun z => ∫ w, k z w ∂qplus) =
      (fun z => ∫ w in qplus.support, k z w ∂qplus) := by
    funext z
    exact integral_eq_setIntegral (s := qplus.support) Measure.support_mem_ae _
  have hminusFull : (fun z => ∫ w, k z w ∂qminus) =
      (fun z => ∫ w in qminus.support, k z w ∂qminus) := by
    funext z
    exact integral_eq_setIntegral (s := qminus.support) Measure.support_mem_ae _
  have hρbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖ρ x‖ ≤ C := by
    obtain ⟨C, hC⟩ := hρc.bddAbove_image hρ.continuous.norm.continuousOn
    refine ⟨max C 0, le_max_right .., ?_⟩
    intro x
    by_cases hx : x ∈ tsupport ρ
    · exact (hC ⟨x, hx, rfl⟩).trans (le_max_left ..)
    · have hx0 : ρ x = 0 := by
        by_contra hn
        exact hx (subset_closure (Function.mem_support.mpr hn))
      simp [hx0]
  rcases hρbound with ⟨Cρ, hCρ0, hCρ⟩
  have hkbound (z : ℝ × GKEK.Phase d) (w : ℝ × GKEK.Phase d) :
      ‖k z w‖ ≤ Cρ := hCρ _
  have hkmeas (z : ℝ × GKEK.Phase d) : AEStronglyMeasurable (k z) volume := by
    exact ((hk.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  have hplusMul (z : ℝ × GKEK.Phase d) :
      Integrable (fun w => fplus w * k z w) volume :=
    (hfM.pos_part).mul_bdd (hkmeas z) (Filter.Eventually.of_forall fun w => hkbound z w)
  have hminusMul (z : ℝ × GKEK.Phase d) :
      Integrable (fun w => fminus w * k z w) volume :=
    (hfM.neg_part).mul_bdd (hkmeas z) (Filter.Eventually.of_forall fun w => hkbound z w)
  have hplusRep (z : ℝ × GKEK.Phase d) :
      ∫ w, k z w ∂qplus = ∫ w, fplus w * k z w ∂volume := by
    rw [show qplus = volume.withDensity qplusDensity by rfl,
      integral_withDensity_eq_integral_toReal_smul hqplusDensity
        (Filter.Eventually.of_forall fun w => by simp [qplusDensity])]
    apply integral_congr_ae
    filter_upwards with w
    simp only [qplusDensity, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (le_max_right (fM w) 0)]
  have hminusRep (z : ℝ × GKEK.Phase d) :
      ∫ w, k z w ∂qminus = ∫ w, fminus w * k z w ∂volume := by
    rw [show qminus = volume.withDensity qminusDensity by rfl,
      integral_withDensity_eq_integral_toReal_smul hqminusDensity
        (Filter.Eventually.of_forall fun w => by simp [qminusDensity])]
    apply integral_congr_ae
    filter_upwards with w
    simp only [qminusDensity, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (le_max_right (-fM w) 0)]
  have hdecomp (w : ℝ × GKEK.Phase d) : fM w = fplus w - fminus w := by
    by_cases h : 0 ≤ fM w
    · simp [fplus, fminus, max_eq_left h, max_eq_right (by linarith : -fM w ≤ 0)]
    · have h' : fM w ≤ 0 := le_of_not_ge h
      simp [fplus, fminus, max_eq_right h', max_eq_left (by linarith : 0 ≤ -fM w)]
  have hresult (z : ℝ × GKEK.Phase d) :
      ∫ w, f w * k z w ∂volume = (∫ w, k z w ∂qplus) - ∫ w, k z w ∂qminus := by
    calc
      ∫ w, f w * k z w ∂volume = ∫ w, fM w * k z w ∂volume := by
        apply integral_congr_ae
        filter_upwards [hfMf] with w hw
        rw [hw]
      _ = ∫ w, (fplus w - fminus w) * k z w ∂volume := by
        apply integral_congr_ae
        filter_upwards with w
        rw [hdecomp]
      _ = (∫ w, fplus w * k z w ∂volume) - ∫ w, fminus w * k z w ∂volume := by
        calc
          _ = ∫ w, fplus w * k z w - fminus w * k z w ∂volume := by
            apply integral_congr_ae
            filter_upwards with w
            ring
          _ = _ := integral_sub (hplusMul z) (hminusMul z)
      _ = (∫ w, k z w ∂qplus) - ∫ w, k z w ∂qminus := by
        rw [← hplusRep z, ← hminusRep z]
  have hfull : (fun z => ∫ w, f w * k z w ∂volume) =
      (fun z => ∫ w, k z w ∂qplus) - fun z => ∫ w, k z w ∂qminus := by
    funext z
    exact hresult z
  rw [hfull, hplusFull, hminusFull]
  exact hparamPlus.sub hparamMinus

private theorem krEqSmoothEq_derivShear {d : ℕ}
    (f : ℝ × GKEK.Pos d → ℝ) (t : ℝ) (q c : GKEK.Pos d)
    (hf : DifferentiableAt ℝ f (t, q)) :
    deriv (fun s => f (s, q + (s - t) • c)) t =
      deriv (fun s => f (s, q)) t +
        inner ℝ c (gradient (fun y => f (t, y)) q) := by
  have hcurve : HasDerivAt (fun s : ℝ => (s, q + (s - t) • c)) (1, c) t := by
    have ht := hasDerivAt_id t
    have hshift : HasDerivAt (fun s : ℝ => s - t) 1 t := by simpa using ht.sub_const t
    have hq : HasDerivAt (fun s : ℝ => q + (s - t) • c) c t := by
      convert (hshift.smul_const c).const_add q using 1
      simp
    exact ht.prodMk hq
  have htotal : HasDerivAt (fun s => f (s, q + (s - t) • c))
      (fderiv ℝ f (t, q) (1, c)) t := by
    have hpoint : (t, q + (t - t) • c) = (t, q) := by simp
    have hfCurve : DifferentiableAt ℝ f (t, q + (t - t) • c) := hpoint ▸ hf
    convert hfCurve.hasFDerivAt.comp_hasDerivAt t hcurve using 1 <;>
      simp [Function.comp_def]
  have htimeCurve : HasDerivAt (fun s : ℝ => (s, q)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t q)
  have htime := hf.hasFDerivAt.comp_hasDerivAt t htimeCurve
  have htime' : deriv (fun s => f (s, q)) t = fderiv ℝ f (t, q) (1, 0) := by
    simpa [Function.comp_def] using htime.deriv
  have hqCurve : HasFDerivAt (fun y : GKEK.Pos d => (t, y))
      (ContinuousLinearMap.prod (0 : GKEK.Pos d →L[ℝ] ℝ)
        (ContinuousLinearMap.id ℝ (GKEK.Pos d))) q :=
    (hasFDerivAt_const t q).prodMk (hasFDerivAt_id q)
  have hq := HasFDerivAt.comp q hf.hasFDerivAt hqCurve
  have hqFD : fderiv ℝ (fun y : GKEK.Pos d => f (t, y)) q =
      fderiv ℝ f (t, q) ∘SL
        ContinuousLinearMap.prod (0 : GKEK.Pos d →L[ℝ] ℝ)
          (ContinuousLinearMap.id ℝ (GKEK.Pos d)) := by
    simpa [Function.comp_def] using hq.fderiv
  have hgrad : inner ℝ c (gradient (fun y => f (t, y)) q) =
      fderiv ℝ f (t, q) (0, c) := by
    rw [real_inner_comm, inner_gradient_left, hqFD]
    simp [ContinuousLinearMap.comp_apply]
  calc
    deriv (fun s => f (s, q + (s - t) • c)) t =
        fderiv ℝ f (t, q) (1, c) := by simpa using htotal.deriv
    _ = fderiv ℝ f (t, q) (1, 0) + fderiv ℝ f (t, q) (0, c) := by
      rw [show ((1 : ℝ), c) = (1, 0) + (0, c) by ext <;> simp, map_add]
    _ = deriv (fun s => f (s, q)) t +
        inner ℝ c (gradient (fun y => f (t, y)) q) := by rw [← htime', ← hgrad]

private theorem krEqSmoothEq_transportLine_hasDerivAt {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hφ : DifferentiableAt ℝ φ z) :
    HasDerivAt (fun r : ℝ => φ (z.1 + r,
      GKEK.Phase.mk (z.2.q + r • z.2.p) z.2.p))
      (GKEK.kineticTransport φ z) 0 := by
  let F : ℝ × GKEK.Pos d → ℝ := fun x => φ (x.1, GKEK.Phase.mk x.2 z.2.p)
  have hphaseMap : ContDiff ℝ 1
      (fun x : ℝ × GKEK.Pos d => GKEK.Phase.mk x.2 z.2.p) := by
    have hmk : ContDiff ℝ 1
        (fun pq : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk pq.1 pq.2) :=
      krEqSmoothEq_phaseMk_contDiff.of_le (by norm_num)
    exact hmk.comp (contDiff_snd.prodMk contDiff_const)
  have hmap : DifferentiableAt ℝ
      (fun x : ℝ × GKEK.Pos d => (x.1, GKEK.Phase.mk x.2 z.2.p))
      (z.1, z.2.q) := by
    exact (contDiff_fst.prodMk hphaseMap).differentiable (by norm_num) _
  have hphase : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
    apply WithLp.ofLp_injective 2
    rfl
  have hφ' : DifferentiableAt ℝ φ (z.1, GKEK.Phase.mk z.2.q z.2.p) := by
    rw [hphase]
    exact hφ
  have hF : DifferentiableAt ℝ F (z.1, z.2.q) :=
    hφ'.comp (z.1, z.2.q) hmap
  have hderiv := krEqSmoothEq_derivShear F z.1 z.2.q z.2.p hF
  have hline : HasDerivAt (fun s : ℝ => F (s, z.2.q + (s - z.1) • z.2.p))
      (GKEK.kineticTransport φ z) z.1 := by
    have htarget : deriv (fun s : ℝ => F (s, z.2.q + (s - z.1) • z.2.p)) z.1 =
        GKEK.kineticTransport φ z := by
      simpa [F, GKEK.kineticTransport, GKEK.dT, GKEK.gradQ, hphase] using hderiv
    have hpoint : (z.1, z.2.q + (z.1 - z.1) • z.2.p) = (z.1, z.2.q) := by simp
    have hcurve : DifferentiableAt ℝ
        (fun s : ℝ => (s, z.2.q + (s - z.1) • z.2.p)) z.1 := by fun_prop
    have hFcurve : DifferentiableAt ℝ F
        (z.1, z.2.q + (z.1 - z.1) • z.2.p) := by simpa [hpoint] using hF
    have hdifferentiable := hFcurve.comp z.1 hcurve
    convert hdifferentiable.hasDerivAt using 1
    · funext s
      rfl
    · exact htarget.symm
  have hshift := hline.comp_of_eq 0 (hasDerivAt_id 0 |>.const_add z.1) (by simp)
  have hshift' : HasDerivAt ((fun s : ℝ => F (s, z.2.q + (s - z.1) • z.2.p)) ∘
      fun r => z.1 + r) (GKEK.kineticTransport φ z) 0 := by simpa using hshift
  apply hshift'.congr_of_eventuallyEq
  filter_upwards with r
  simp [F, add_comm, sub_eq_add_neg]

private def krEqSmoothEq_kernel {d : ℕ}
    (ρ : ℝ × GKEK.Phase d → ℝ)
    (z w : ℝ × GKEK.Phase d) : ℝ :=
  ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w))

private def krEqSmoothEq_transportPoint {d : ℕ}
    (z : ℝ × GKEK.Phase d) (r : ℝ) : ℝ × GKEK.Phase d :=
  (z.1 + r, GKEK.Phase.mk (z.2.q + r • z.2.p) z.2.p)

private theorem krEqSmoothEq_kernelArgTransport {d : ℕ}
    (z w : ℝ × GKEK.Phase d) (r : ℝ) :
    GKEK.kolmogorovMul (krEqSmoothEq_transportPoint z r)
        (GKEK.kolmogorovInv w) =
      GKEK.kolmogorovMul z
        (GKEK.kolmogorovInv (krEqSmoothEq_transportPoint w (-r))) := by
  apply Prod.ext
  · simp [krEqSmoothEq_transportPoint, GKEK.kolmogorovMul,
      GKEK.kolmogorovInv, add_comm, add_left_comm, add_assoc]
  · apply WithLp.ofLp_injective 2
    simp only [krEqSmoothEq_transportPoint, GKEK.kolmogorovMul,
      GKEK.kolmogorovInv, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
      WithLp.ofLp_toLp]
    apply Prod.ext <;> module

private theorem krEqSmoothEq_kernelJointContDiff {d : ℕ}
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (Function.uncurry (krEqSmoothEq_kernel ρ)) := by
  exact hρ.comp krEqSmoothEq_groupMulInv_contDiff

private theorem krEqSmoothEq_kernelSliceFirstContDiff {d : ℕ}
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (w : ℝ × GKEK.Phase d) :
    ContDiff ℝ 1 (fun z => krEqSmoothEq_kernel ρ z w) := by
  have hjoint := (krEqSmoothEq_kernelJointContDiff ρ hρ).of_le
    (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hmap : ContDiff ℝ 1
      (fun z : ℝ × GKEK.Phase d => (z, w)) := contDiff_id.prodMk contDiff_const
  exact hjoint.comp hmap

private theorem krEqSmoothEq_kernelSliceSecondContDiff {d : ℕ}
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (z : ℝ × GKEK.Phase d) :
    ContDiff ℝ 1 (fun w => krEqSmoothEq_kernel ρ z w) := by
  have hjoint := (krEqSmoothEq_kernelJointContDiff ρ hρ).of_le
    (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hmap : ContDiff ℝ 1
      (fun w : ℝ × GKEK.Phase d => (z, w)) := contDiff_const.prodMk contDiff_id
  exact hjoint.comp hmap

private theorem krEqSmoothEq_kernelTransportIdentity {d : ℕ}
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (z w : ℝ × GKEK.Phase d) :
    GKEK.kineticTransport (fun a => krEqSmoothEq_kernel ρ a w) z =
      -GKEK.kineticTransport (fun b => krEqSmoothEq_kernel ρ z b) w := by
  let left := fun r : ℝ =>
    krEqSmoothEq_kernel ρ (krEqSmoothEq_transportPoint z r) w
  let right := fun r : ℝ =>
    krEqSmoothEq_kernel ρ z (krEqSmoothEq_transportPoint w r)
  have hleft := krEqSmoothEq_transportLine_hasDerivAt
    (fun a => krEqSmoothEq_kernel ρ a w) z
    ((krEqSmoothEq_kernelSliceFirstContDiff ρ hρ w).differentiable (by norm_num) z)
  have hright := krEqSmoothEq_transportLine_hasDerivAt
    (fun b => krEqSmoothEq_kernel ρ z b) w
    ((krEqSmoothEq_kernelSliceSecondContDiff ρ hρ z).differentiable (by norm_num) w)
  have hpath : left = fun r => right (-r) := by
    funext r
    change ρ (GKEK.kolmogorovMul (krEqSmoothEq_transportPoint z r)
        (GKEK.kolmogorovInv w)) =
      ρ (GKEK.kolmogorovMul z
        (GKEK.kolmogorovInv (krEqSmoothEq_transportPoint w (-r))))
    rw [krEqSmoothEq_kernelArgTransport]
  have hneg := hright.comp_of_eq 0 (hasDerivAt_neg 0) (by simp)
  calc
    GKEK.kineticTransport (fun a => krEqSmoothEq_kernel ρ a w) z =
        deriv left 0 := hleft.deriv.symm
    _ = deriv (fun r => right (-r)) 0 := by rw [hpath]
    _ = GKEK.kineticTransport (fun b => krEqSmoothEq_kernel ρ z b) w * (-1) :=
      hneg.deriv
    _ = _ := by ring

private theorem krEqSmoothEq_kernelArgMomentum {d : ℕ}
    (z w : ℝ × GKEK.Phase d) (v : GKEK.Pos d) :
    GKEK.kolmogorovMul z (GKEK.kolmogorovInv (w.1, GKEK.Phase.mk w.2.q v)) =
      GKEK.kolmogorovMul
        (z.1, GKEK.Phase.mk z.2.q (z.2.p + w.2.p - v))
        (GKEK.kolmogorovInv w) := by
  apply Prod.ext
  · simp [GKEK.kolmogorovMul, GKEK.kolmogorovInv]
  · apply WithLp.ofLp_injective 2
    simp only [GKEK.kolmogorovMul, GKEK.kolmogorovInv,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_toLp]
    apply Prod.ext <;> module

private theorem krEqSmoothEq_gradientReflection {d : ℕ}
    (A : GKEK.Pos d → ℝ) (hA : ContDiff ℝ 1 A)
    (c y : GKEK.Pos d) :
    gradient A (c - y) = -gradient (fun v => A (c - v)) y := by
  ext i
  have hgradCoord (f : GKEK.Pos d → ℝ) (x : GKEK.Pos d) :
      gradient f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
    calc
      gradient f x i = inner ℝ (gradient f x) (EuclideanSpace.single i 1) := by
        rw [EuclideanSpace.inner_single_right]
        simp
      _ = fderiv ℝ f x (EuclideanSpace.single i 1) := inner_gradient_left
  let L : GKEK.Pos d → GKEK.Pos d := fun v => c - v
  have hL : HasFDerivAt L (-ContinuousLinearMap.id ℝ (GKEK.Pos d)) y := by
    have hneg : HasFDerivAt (fun v : GKEK.Pos d => -v)
        (-ContinuousLinearMap.id ℝ (GKEK.Pos d)) y := by
      fun_prop
    simpa [L, sub_eq_add_neg, add_comm] using hneg.const_add c
  have hcomp := (hA.differentiable (by norm_num) (c - y)).hasFDerivAt.comp y hL
  have hfd : fderiv ℝ (fun v => A (c - v)) y =
      fderiv ℝ A (c - y) ∘L (-ContinuousLinearMap.id ℝ (GKEK.Pos d)) := by
    simpa [L, Function.comp_def] using hcomp.fderiv
  rw [hgradCoord A]
  simp only [PiLp.neg_apply]
  rw [hgradCoord (fun v => A (c - v))]
  change fderiv ℝ A (c - y) (EuclideanSpace.single i 1) =
    -fderiv ℝ (fun v => A (c - v)) y (EuclideanSpace.single i 1)
  rw [hfd]
  simp only [ContinuousLinearMap.comp_apply]
  simp

private theorem krEqSmoothEq_kernelMomentumIdentity {d : ℕ}
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (z w : ℝ × GKEK.Phase d) :
    GKEK.gradP (fun a => krEqSmoothEq_kernel ρ a w) z =
      -GKEK.gradP (fun b => krEqSmoothEq_kernel ρ z b) w := by
  let A : GKEK.Pos d → ℝ := fun p =>
    krEqSmoothEq_kernel ρ (z.1, GKEK.Phase.mk z.2.q p) w
  let B : GKEK.Pos d → ℝ := fun v =>
    krEqSmoothEq_kernel ρ z (w.1, GKEK.Phase.mk w.2.q v)
  let c := z.2.p + w.2.p
  have hA : ContDiff ℝ 1 A := by
    have hjoint := (krEqSmoothEq_kernelJointContDiff ρ hρ).of_le
      (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    have hphase : ContDiff ℝ 1 (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
      have hmk : ContDiff ℝ 1
          (fun pq : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk pq.1 pq.2) :=
        krEqSmoothEq_phaseMk_contDiff.of_le
          (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
      exact hmk.comp (contDiff_const.prodMk contDiff_id)
    exact hjoint.comp ((contDiff_const.prodMk hphase).prodMk contDiff_const)
  have hslice : B = fun v => A (c - v) := by
    funext v
    dsimp [A, B, c, krEqSmoothEq_kernel]
    rw [krEqSmoothEq_kernelArgMomentum]
  have hpoint : c - w.2.p = z.2.p := by dsimp [c]; module
  change gradient A z.2.p = -gradient B w.2.p
  rw [hslice, ← hpoint]
  exact krEqSmoothEq_gradientReflection A hA c w.2.p

private theorem krEqSmoothEq_coordinateIntegrable {d : ℕ}
    (F : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hF : Integrable F) (i : Fin d) :
    Integrable (fun z => F z i) := by
  change Integrable (fun z => EuclideanSpace.proj (𝕜 := ℝ) i (F z))
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hF

private theorem krEqSmoothEq_coordinateHasCompactSupport {d : ℕ}
    (F : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hFc : HasCompactSupport F) (i : Fin d) :
    HasCompactSupport (fun z => F z i) := by
  apply HasCompactSupport.of_support_subset_isCompact hFc
  intro z hz
  apply subset_closure
  apply Function.mem_support.mpr
  intro hzero
  apply hz
  simp [hzero]

private theorem krEqSmoothEq_weightedIntegralHasFDerivAt
    {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : ℝ × GKEK.Phase d → ℝ) (hf : Integrable f)
    (hfc : HasCompactSupport f) (k : E → (ℝ × GKEK.Phase d) → ℝ)
    (hk : ContDiff ℝ 1 (Function.uncurry k))
    (hfunc : ∀ y, Integrable (fun w => f w * k y w)) (x : E) :
    Integrable (fun w => f w • fderiv ℝ (fun y => k y w) x) ∧
      HasFDerivAt (fun y => ∫ w, f w * k y w ∂volume)
        (∫ w, f w • fderiv ℝ (fun y => k y w) x ∂volume) x := by
  let K := tsupport f
  let D : E → (ℝ × GKEK.Phase d) → E →L[ℝ] ℝ := fun y w =>
    f w • fderiv ℝ (fun v => k v w) y
  have hJ : Continuous (fun p : E × (ℝ × GKEK.Phase d) =>
      fderiv ℝ (fun y => k y p.2) p.1) := by
    have hC1 : ContDiffOn ℝ 1 (Function.uncurry k) Set.univ := hk.contDiffOn
    have hC1' : ContDiffOn ℝ (0 + 1) k.uncurry (Set.univ ×ˢ Set.univ) := by
      simpa using hC1
    have hpartial := hC1'.fderiv_left isOpen_univ
    exact continuousOn_univ.mp (by simpa using hpartial.continuousOn_zero)
  have hDmeas : AEStronglyMeasurable (D x) volume := by
    have hJslice : Continuous (fun w => fderiv ℝ (fun y => k y w) x) :=
      hJ.comp (continuous_const.prodMk continuous_id)
    exact hf.aestronglyMeasurable.smul hJslice.aestronglyMeasurable
  have hKcompact : IsCompact K := by change IsCompact (tsupport f); exact hfc
  have hcompact : IsCompact (Metric.closedBall x 1 ×ˢ K) :=
    IsCompact.prod (isCompact_closedBall x 1) hKcompact
  have hboundExists : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Metric.closedBall x 1,
      ∀ w ∈ K, ‖fderiv ℝ (fun y => k y w) y‖ ≤ M := by
    obtain ⟨M, hM⟩ := hcompact.bddAbove_image hJ.norm.continuousOn
    refine ⟨max M 0, le_max_right .., ?_⟩
    intro y hy w hw
    exact (hM ⟨(y, w), ⟨hy, hw⟩, rfl⟩).trans (le_max_left ..)
  obtain ⟨M, hM0, hM⟩ := hboundExists
  have hbound : ∀ᵐ w ∂volume, ∀ y ∈ Metric.ball x 1, ‖D y w‖ ≤ ‖f w‖ * M := by
    filter_upwards with w
    intro y hy
    by_cases hw : w ∈ K
    · calc
        ‖D y w‖ = ‖f w‖ * ‖fderiv ℝ (fun v => k v w) y‖ := by
            simp [D, norm_smul]
        _ ≤ ‖f w‖ * M :=
          mul_le_mul_of_nonneg_left (hM y (Metric.mem_closedBall.mpr (le_of_lt hy)) w hw)
            (norm_nonneg _)
    · have hfw : f w = 0 := by
        by_contra hn
        exact hw (subset_closure (Function.mem_support.mpr hn))
      simp [D, hfw]
  have hboundInt : Integrable (fun w => ‖f w‖ * M) volume := by
    simpa [mul_comm] using hf.norm.const_mul M
  have hdiff : ∀ᵐ w ∂volume, ∀ y ∈ Metric.ball x 1,
      HasFDerivAt (fun y => f w * k y w) (D y w) y := by
    filter_upwards with w y hy
    have hkw : ContDiff ℝ 1 (fun y => k y w) :=
      hk.comp (contDiff_id.prodMk contDiff_const)
    simpa [D, smul_eq_mul] using
      ((hkw.differentiable (by norm_num) y).hasFDerivAt.const_mul (f w))
  have hboundX : ∀ᵐ w ∂volume, ‖D x w‖ ≤ ‖f w‖ * M := by
    filter_upwards [hbound] with w hw
    exact hw x (Metric.mem_ball_self zero_lt_one)
  have hDint : Integrable (D x) volume :=
    Integrable.mono' hboundInt hDmeas hboundX
  refine ⟨hDint, ?_⟩
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (bound := fun w => ‖f w‖ * M) (F' := D)
    (Metric.ball_mem_nhds x zero_lt_one)
    (Filter.Eventually.of_forall fun y =>
      hf.aestronglyMeasurable.mul
        ((hk.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable))
    (hfunc x) hDmeas hbound hboundInt hdiff

private theorem krEqSmoothEq_transportPointContDiff {d : ℕ}
    (z : ℝ × GKEK.Phase d) :
    ContDiff ℝ ∞ (krEqSmoothEq_transportPoint z) := by
  have hphaseInput : ContDiff ℝ ∞ (fun r : ℝ =>
      (z.2.q + r • z.2.p, z.2.p)) := by fun_prop
  have hphase := krEqSmoothEq_phaseMk_contDiff.comp hphaseInput
  exact (contDiff_const.add contDiff_id).prodMk hphase

private theorem krEqSmoothEq_phaseMkEta {d : ℕ} (z : GKEK.Phase d) :
    GKEK.Phase.mk z.q z.p = z := by
  apply WithLp.ofLp_injective 2
  rfl

private theorem krEqSmoothEq_transportPoint_zero {d : ℕ}
    (z : ℝ × GKEK.Phase d) : krEqSmoothEq_transportPoint z 0 = z := by
  apply Prod.ext
  · simp [krEqSmoothEq_transportPoint]
  · simpa [krEqSmoothEq_transportPoint] using krEqSmoothEq_phaseMkEta z.2

private theorem krEqSmoothEq_kineticTransport_zero_of_notMem_tsupport {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (z : ℝ × GKEK.Phase d) (hz : z ∉ tsupport φ) :
    GKEK.kineticTransport φ z = 0 := by
  have hpoint := krEqSmoothEq_transportPoint_zero z
  have hcurve : ContinuousAt (krEqSmoothEq_transportPoint z) 0 :=
    (krEqSmoothEq_transportPointContDiff z).continuous.continuousAt
  have houtside : (tsupport φ)ᶜ ∈ 𝓝 (krEqSmoothEq_transportPoint z 0) := by
    simpa [hpoint] using (isClosed_tsupport φ).isOpen_compl.mem_nhds hz
  have hnear := hcurve.eventually houtside
  have hzero : (fun r => φ (krEqSmoothEq_transportPoint z r)) =ᶠ[𝓝 0]
      fun _ => 0 := by
    filter_upwards [hnear] with r hr
    exact image_eq_zero_of_notMem_tsupport hr
  have hline := krEqSmoothEq_transportLine_hasDerivAt φ z
    (hφ.differentiable (by norm_num) z)
  have hline' : HasDerivAt (fun r => φ (krEqSmoothEq_transportPoint z r))
      (GKEK.kineticTransport φ z) 0 := by
    simpa [krEqSmoothEq_transportPoint] using hline
  have hlineZero := hline'.congr_of_eventuallyEq hzero.symm
  simpa using hlineZero.deriv.symm

private theorem krEqSmoothEq_gradP_zero_of_notMem_tsupport {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport φ) : GKEK.gradP φ z = 0 := by
  let ψ : GKEK.Pos d → ℝ := fun p => φ (z.1, GKEK.Phase.mk z.2.q p)
  let m : GKEK.Pos d → ℝ × GKEK.Phase d :=
    fun p => (z.1, GKEK.Phase.mk z.2.q p)
  have hphase : Continuous (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) :=
    krEqSmoothEq_phaseMk_continuous.comp (continuous_const.prodMk continuous_id)
  have hm : Continuous m := continuous_const.prodMk hphase
  have hpoint : m z.2.p = z := by
    apply Prod.ext
    · rfl
    · exact krEqSmoothEq_phaseMkEta z.2
  have hpreclosed : IsClosed (m ⁻¹' tsupport φ) := (isClosed_tsupport φ).preimage hm
  have hsupport : Function.support ψ ⊆ m ⁻¹' tsupport φ := by
    intro p hp
    change m p ∈ tsupport φ
    exact subset_closure (Function.mem_support.mpr (Function.mem_support.mp hp))
  have hts : tsupport ψ ⊆ m ⁻¹' tsupport φ := by
    change closure (Function.support ψ) ⊆ m ⁻¹' tsupport φ
    exact closure_minimal hsupport hpreclosed
  have hnot : z.2.p ∉ tsupport ψ := by
    intro hp
    have hz' := hts hp
    exact hz (hpoint ▸ hz')
  ext i
  change gradient ψ z.2.p i = 0
  have hcoord : gradient ψ z.2.p i =
      fderiv ℝ ψ z.2.p (EuclideanSpace.single i 1) := by
    calc
      gradient ψ z.2.p i =
          inner ℝ (gradient ψ z.2.p) (EuclideanSpace.single i 1) := by
            rw [EuclideanSpace.inner_single_right]
            simp
      _ = fderiv ℝ ψ z.2.p (EuclideanSpace.single i 1) := inner_gradient_left
  rw [hcoord, fderiv_of_notMem_tsupport ℝ hnot]
  simp

private theorem krEqSmoothEq_kernelIntegralTransport {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (hf : Integrable f)
    (hfc : HasCompactSupport f) (ρ : ℝ × GKEK.Phase d → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (z : ℝ × GKEK.Phase d) :
    GKEK.kineticTransport
        (fun x => ∫ w, f w * krEqSmoothEq_kernel ρ x w ∂volume) z =
      -∫ w, f w * GKEK.kineticTransport
        (fun x => krEqSmoothEq_kernel ρ z x) w ∂volume := by
  classical
  let I : ℝ × GKEK.Phase d → ℝ := fun x =>
    ∫ w, f w * krEqSmoothEq_kernel ρ x w ∂volume
  let k : ℝ → (ℝ × GKEK.Phase d) → ℝ := fun r w =>
    krEqSmoothEq_kernel ρ (krEqSmoothEq_transportPoint z r) w
  have hI : ContDiff ℝ ∞ I :=
    krEqSmoothEq_scalarKernelContDiff f hf hfc ρ hρ hρc
  have hpath : ContDiff ℝ ∞ (krEqSmoothEq_transportPoint z) :=
    krEqSmoothEq_transportPointContDiff z
  have hjoint : ContDiff ℝ 1 (Function.uncurry k) := by
    have hkernel := (krEqSmoothEq_kernelJointContDiff ρ hρ).of_le
      (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    have hmap : ContDiff ℝ 1 (fun p : ℝ × (ℝ × GKEK.Phase d) =>
        (krEqSmoothEq_transportPoint z p.1, p.2)) :=
      (hpath.of_le (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp contDiff_fst |>.prodMk
        contDiff_snd
    exact hkernel.comp hmap
  obtain ⟨M, hM⟩ := hρc.bddAbove_image hρ.continuous.norm.continuousOn
  have hfunc (r : ℝ) : Integrable (fun w => f w * k r w) volume := by
    have hkw : Continuous (fun w => k r w) := by
      have hmap : Continuous (fun w : ℝ × GKEK.Phase d =>
          (krEqSmoothEq_transportPoint z r, w)) :=
        continuous_const.prodMk continuous_id
      exact (krEqSmoothEq_kernelJointContDiff ρ hρ).continuous.comp hmap
    have hbound (w : ℝ × GKEK.Phase d) : ‖k r w‖ ≤ max M 0 := by
      by_cases ha : GKEK.kolmogorovMul
          (krEqSmoothEq_transportPoint z r) (GKEK.kolmogorovInv w) ∈ tsupport ρ
      · exact (hM ⟨_, ha, rfl⟩).trans (le_max_left ..)
      · have hzero : k r w = 0 := by
          by_contra hn
          exact ha (subset_closure (Function.mem_support.mpr hn))
        rw [hzero]
        simp
    have hweighted : Integrable (fun w => k r w • f w) volume :=
      hf.bdd_smul (max M 0) hkw.aestronglyMeasurable
        (Filter.Eventually.of_forall hbound)
    apply hweighted.congr
    filter_upwards with w
    simp [smul_eq_mul, mul_comm]
  have hparamData := krEqSmoothEq_weightedIntegralHasFDerivAt
    (E := ℝ) f hf hfc k hjoint hfunc 0
  have hparam : HasFDerivAt
      (fun r : ℝ => ∫ w, f w * k r w ∂volume)
      (∫ w, f w • fderiv ℝ (fun r => k r w) 0 ∂volume) 0 := by
    simpa [smul_eq_mul] using hparamData.2
  have hline := krEqSmoothEq_transportLine_hasDerivAt I z
    (hI.differentiable (by norm_num) z)
  have hsame : (fun r : ℝ => I (krEqSmoothEq_transportPoint z r)) =
      fun r => ∫ w, f w * k r w ∂volume := by
    funext r
    rfl
  have hkernelLine (w : ℝ × GKEK.Phase d) :
      HasDerivAt (fun s : ℝ => k s w)
        (GKEK.kineticTransport (fun x => krEqSmoothEq_kernel ρ x w) z) 0 := by
    simpa [k, krEqSmoothEq_transportPoint] using
      krEqSmoothEq_transportLine_hasDerivAt
        (fun x => krEqSmoothEq_kernel ρ x w) z
        ((krEqSmoothEq_kernelSliceFirstContDiff ρ hρ w).differentiable
          (by norm_num) z)
  have htrans :
      (∫ w, f w * GKEK.kineticTransport
          (fun x => krEqSmoothEq_kernel ρ x w) z ∂volume) =
        -∫ w, f w * GKEK.kineticTransport
          (fun x => krEqSmoothEq_kernel ρ z x) w ∂volume := by
    calc
      _ = ∫ w, -(f w * GKEK.kineticTransport
          (fun x => krEqSmoothEq_kernel ρ z x) w) ∂volume := by
            apply integral_congr_ae
            filter_upwards with w
            have hk := krEqSmoothEq_kernelTransportIdentity ρ hρ z w
            rw [hk]
            ring
      _ = _ := integral_neg _
  have hfirst : GKEK.kineticTransport I z =
      ∫ w, f w * GKEK.kineticTransport
        (fun x => krEqSmoothEq_kernel ρ x w) z ∂volume := by
    calc
      GKEK.kineticTransport I z =
          deriv (fun r => I (krEqSmoothEq_transportPoint z r)) 0 := by
            simpa [krEqSmoothEq_transportPoint] using hline.deriv.symm
      _ = deriv (fun r => ∫ w, f w * k r w ∂volume) 0 := by rw [hsame]
      _ = (∫ w, f w • fderiv ℝ (fun r => k r w) 0 ∂volume) 1 :=
            hparam.hasDerivAt.deriv
      _ = ∫ w, f w * GKEK.kineticTransport
            (fun x => krEqSmoothEq_kernel ρ x w) z ∂volume := by
            rw [ContinuousLinearMap.integral_apply hparamData.1 1]
            apply integral_congr_ae
            filter_upwards with w
            change f w * (fderiv ℝ (fun r => k r w) 0) 1 = _
            rw [fderiv_apply_one_eq_deriv, (hkernelLine w).deriv]
  exact hfirst.trans htrans

private theorem krEqSmoothEq_kernelIntegralDivergence {d : ℕ}
    (F : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hF : Integrable F) (hFc : HasCompactSupport F)
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) (z : ℝ × GKEK.Phase d) :
    let H : ℝ × GKEK.Phase d → GKEK.Pos d := fun x =>
      ∫ w, krEqSmoothEq_kernel ρ x w • F w ∂volume
    ∑ i : Fin d,
      fderiv ℝ (fun p : GKEK.Pos d =>
        H (z.1, GKEK.Phase.mk z.2.q p) i) z.2.p (EuclideanSpace.single i 1) =
      ∫ w, inner ℝ (F w)
        (GKEK.gradP (fun x => krEqSmoothEq_kernel ρ x w) z) ∂volume := by
  classical
  let k := krEqSmoothEq_kernel ρ
  let H : ℝ × GKEK.Phase d → GKEK.Pos d := fun x =>
    ∫ w, k x w • F w ∂volume
  let g : ℝ × GKEK.Phase d → GKEK.Pos d := fun w => GKEK.gradP (fun x => k x w) z
  have hcoord : ∀ i : Fin d,
      Integrable (fun w => (F w i) * (g w i)) volume ∧
      fderiv ℝ (fun p : GKEK.Pos d => H (z.1, GKEK.Phase.mk z.2.q p) i)
        z.2.p (EuclideanSpace.single i 1) =
        ∫ w, (F w i) * (g w i) ∂volume := by
    intro i
    let fi : ℝ × GKEK.Phase d → ℝ := fun w => F w i
    let ki : GKEK.Pos d → (ℝ × GKEK.Phase d) → ℝ := fun p w =>
      k (z.1, GKEK.Phase.mk z.2.q p) w
    have hfi := krEqSmoothEq_coordinateIntegrable F hF i
    have hfci := krEqSmoothEq_coordinateHasCompactSupport F hFc i
    have hki : ContDiff ℝ 1 (Function.uncurry ki) := by
      have hjoint := (krEqSmoothEq_kernelJointContDiff ρ hρ).of_le
        (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
      have hphase : ContDiff ℝ 1
          (fun p : GKEK.Pos d × (ℝ × GKEK.Phase d) =>
            GKEK.Phase.mk z.2.q p.1) := by
        have hmk : ContDiff ℝ 1
            (fun pq : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk pq.1 pq.2) :=
          krEqSmoothEq_phaseMk_contDiff.of_le
            (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
        exact hmk.comp ((contDiff_const.prodMk contDiff_id).comp contDiff_fst)
      have hfirst : ContDiff ℝ 1
          (fun p : GKEK.Pos d × (ℝ × GKEK.Phase d) =>
            (z.1, GKEK.Phase.mk z.2.q p.1)) := contDiff_const.prodMk hphase
      exact hjoint.comp (hfirst.prodMk contDiff_snd)
    let D : (ℝ × GKEK.Phase d) → (GKEK.Pos d →L[ℝ] ℝ) := fun w =>
      fi w • fderiv ℝ (fun p => ki p w) z.2.p
    have hkernelBound (p : GKEK.Pos d) :
        ∃ M : ℝ, 0 ≤ M ∧ ∀ w, ‖ki p w‖ ≤ M := by
      have hcompact : HasCompactSupport (ki p) := by
        change HasCompactSupport (fun w =>
          ρ (GKEK.kolmogorovMul (z.1, GKEK.Phase.mk z.2.q p)
            (GKEK.kolmogorovInv w)))
        exact krEqSmoothEq_kernelHasCompactSupport ρ hρc
          (z.1, GKEK.Phase.mk z.2.q p)
      have hcont : Continuous (ki p) := by
        exact ((hki.continuous.comp (continuous_const.prodMk continuous_id)))
      obtain ⟨M, hM⟩ := hcompact.bddAbove_image hcont.norm.continuousOn
      refine ⟨max M 0, le_max_right .., ?_⟩
      intro w
      by_cases hw : w ∈ tsupport (ki p)
      · exact (hM ⟨w, hw, rfl⟩).trans (le_max_left ..)
      · have hzero : ki p w = 0 := by
          by_contra hn
          exact hw (subset_closure (Function.mem_support.mpr hn))
        simp [hzero]
    have hweighted (p : GKEK.Pos d) :
        Integrable (fun w => ki p w • F w) volume := by
      obtain ⟨M, hM0, hM⟩ := hkernelBound p
      have hkcont : Continuous (ki p) := hki.continuous.comp
        (continuous_const.prodMk continuous_id)
      exact hF.bdd_smul M hkcont.aestronglyMeasurable
        (Filter.Eventually.of_forall hM)
    have hfunc (p : GKEK.Pos d) : Integrable (fun w => fi w * ki p w) := by
      have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (hweighted p)
      apply hproj.congr
      filter_upwards with w
      simp [fi, smul_eq_mul, mul_comm]
    obtain ⟨hD, hderiv⟩ := krEqSmoothEq_weightedIntegralHasFDerivAt
      fi hfi hfci ki hki hfunc z.2.p
    have hD' : HasFDerivAt (fun p : GKEK.Pos d =>
        ∫ w, fi w * ki p w ∂volume) (∫ w, D w ∂volume) z.2.p := by
      simpa [D, smul_eq_mul] using hderiv
    have hcoordIntegral (p : GKEK.Pos d) :
        H (z.1, GKEK.Phase.mk z.2.q p) i =
          ∫ w, fi w * ki p w ∂volume := by
      let pr : GKEK.Pos d →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
      calc
        H (z.1, GKEK.Phase.mk z.2.q p) i =
            pr (∫ w, ki p w • F w ∂volume) := rfl
        _ = ∫ w, pr (ki p w • F w) ∂volume :=
          (pr.integral_comp_comm (hweighted p)).symm
        _ = ∫ w, fi w * ki p w ∂volume := by
          apply integral_congr_ae
          filter_upwards with w
          simp [pr, fi, smul_eq_mul, mul_comm]
    have hfun : (fun p : GKEK.Pos d => H (z.1, GKEK.Phase.mk z.2.q p) i) =
        fun p => ∫ w, fi w * ki p w ∂volume := by
      funext p
      exact hcoordIntegral p
    have hfd : fderiv ℝ
        (fun p : GKEK.Pos d => H (z.1, GKEK.Phase.mk z.2.q p) i) z.2.p =
          ∫ w, D w ∂volume := by
      rw [hfun]
      exact hD'.fderiv
    have hgradient (w : ℝ × GKEK.Phase d) (i : Fin d) :
        fderiv ℝ (fun p : GKEK.Pos d => ki p w) z.2.p
          (EuclideanSpace.single i 1) = g w i := by
      change fderiv ℝ (fun p : GKEK.Pos d =>
        k (z.1, GKEK.Phase.mk z.2.q p) w) z.2.p
          (EuclideanSpace.single i 1) =
        (gradient (fun p : GKEK.Pos d =>
          k (z.1, GKEK.Phase.mk z.2.q p) w) z.2.p) i
      rw [← inner_gradient_left]
      rw [EuclideanSpace.inner_single_right]
      simp
    have hprod : Integrable (fun w => fi w * g w i) volume := by
      let eval : (GKEK.Pos d →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ (E' := GKEK.Pos d) ℝ (EuclideanSpace.single i 1)
      have hEval := eval.integrable_comp hD
      have heq : (fun w => eval (D w)) = fun w => fi w * g w i := by
        funext w
        simp [eval, D, hgradient w i, smul_eq_mul]
      exact heq ▸ hEval
    have hEval := ContinuousLinearMap.integral_apply hD (EuclideanSpace.single i 1)
    have hcomponent : fderiv ℝ
        (fun p : GKEK.Pos d => H (z.1, GKEK.Phase.mk z.2.q p) i)
        z.2.p (EuclideanSpace.single i 1) = ∫ w, fi w * g w i ∂volume := by
      calc
        _ = (∫ w, D w ∂volume) (EuclideanSpace.single i 1) := by rw [hfd]
        _ = ∫ w, D w (EuclideanSpace.single i 1) ∂volume := hEval
        _ = ∫ w, fi w * g w i ∂volume := by
          apply integral_congr_ae
          filter_upwards with w
          simp [D, hgradient w i, smul_eq_mul]
    exact ⟨hprod, hcomponent⟩
  have hinner : Integrable (fun w => inner ℝ (F w) (g w)) volume := by
    have hsum : Integrable (fun w => ∑ i : Fin d, F w i * g w i) volume := by
      apply integrable_finsetSum Finset.univ
      intro i hi
      exact (hcoord i).1
    apply hsum.congr
    filter_upwards with w
    rw [PiLp.inner_apply]
    simp [mul_comm]
  calc
    (∑ i : Fin d, fderiv ℝ
        (fun p : GKEK.Pos d => H (z.1, GKEK.Phase.mk z.2.q p) i) z.2.p
        (EuclideanSpace.single i 1)) =
      ∑ i : Fin d, ∫ w, F w i * g w i ∂volume := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (hcoord i).2
    _ = ∫ w, ∑ i : Fin d, F w i * g w i ∂volume := by
        symm
        exact integral_finsetSum Finset.univ (fun i hi => (hcoord i).1)
    _ = ∫ w, inner ℝ (F w) (g w) ∂volume := by
        apply integral_congr_ae
        filter_upwards with w
        rw [PiLp.inner_apply]
        simp [mul_comm]

noncomputable section

local instance instKrEqSmoothEqDecidableProp (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- The smoothed defect identity. It fixes one defect pair and proves the smoothing conclusions for
every relatively compact open subdomain of `U`. -/
theorem mollifiedDefectEquation_allSubdomains {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (hU : IsOpen U)
    (lam Λ : ℝ)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (S f : ℝ × GKEK.Phase d → ℝ)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (hfH : f ∈ GKEK.HSpace U)
    (hf : GKEK.IsWeakSubsolution U A B S f)
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρsmooth : ContDiff ℝ ∞ ρ)
    (hρcompact : HasCompactSupport ρ) (_hρnonneg : ∀ z, 0 ≤ ρ z)
    (_hρmass : ∫ z, ρ z ∂volume = 1) :
    ∃ g : ℝ × GKEK.Phase d → GKEK.Pos d,
    ∃ m : Measure {z : ℝ × GKEK.Phase d // z ∈ U},
      GKEK.WeakSubsolutionWithGradient U A B S f g ∧
      Measure.Regular m ∧ IsFiniteMeasureOnCompacts m ∧
      (∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ U →
        -∫ z in U, f z * GKEK.kineticTransport φ z ∂volume =
          -∫ z in U, inner ℝ (A z (g z)) (GKEK.gradP φ z) ∂volume +
            ∫ z in U, (inner ℝ (B z) (g z) + S z) * φ z ∂volume -
              ∫ z : {z : ℝ × GKEK.Phase d // z ∈ U}, φ z.1 ∂m) ∧
      ∀ (U' : Set (ℝ × GKEK.Phase d)), IsOpen U' →
        IsCompact (closure U') → closure U' ⊆ U →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧
        ∀ δ : ℝ, (hδ : 0 < δ) → δ < δ₀ →
          let ρδ : ℝ × GKEK.Phase d → ℝ := fun z =>
            Real.rpow δ (-(4 * (d : ℝ) + 2)) *
              ρ (GKEK.kineticDilation δ⁻¹ (by exact inv_pos.mpr hδ) z)
          let f₀ : ℝ × GKEK.Phase d → ℝ := fun z => if z ∈ U then f z else 0
          let F₀ : ℝ × GKEK.Phase d → GKEK.Pos d :=
            fun z => if z ∈ U then A z (g z) else 0
          let G₀ : ℝ × GKEK.Phase d → ℝ :=
            fun z => if z ∈ U then inner ℝ (B z) (g z) + S z else 0
          let fδ : ℝ × GKEK.Phase d → ℝ := fun z =>
            ∫ z', f₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρδ z' ∂volume
          let Fδ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
            ∫ z', ρδ z' • F₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂volume
          let Gδ : ℝ × GKEK.Phase d → ℝ := fun z =>
            ∫ z', G₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρδ z' ∂volume
          let mδ : ℝ × GKEK.Phase d → ℝ := fun z =>
            ∫ w : {w : ℝ × GKEK.Phase d // w ∈ U},
              ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w.1)) ∂m
          let divFδ : ℝ × GKEK.Phase d → ℝ := fun z =>
            ∑ i : Fin d,
              fderiv ℝ (fun p : GKEK.Pos d =>
                Fδ (z.1, GKEK.Phase.mk z.2.q p) i) z.2.p
                  (EuclideanSpace.single i 1)
      ContDiffOn ℝ ∞ fδ U' ∧ ContDiffOn ℝ ∞ Fδ U' ∧
        ContDiffOn ℝ ∞ Gδ U' ∧ ContDiffOn ℝ ∞ mδ U' ∧
          ∀ z, z ∈ U' →
            GKEK.kineticTransport fδ z = divFδ z + Gδ z - mδ z := by
  obtain ⟨g, m, hweak, hmregular, hmfinite, hequation⟩ :=
    mollifiedDefectEquation_defectWitness U hU lam Λ A B S f hcoef hfH hf
  refine ⟨g, m, hweak, hmregular, hmfinite, hequation, ?_⟩
  intro U' hU' hcompact hclosure
  let K : Set (ℝ × GKEK.Phase d) := closure U'
  obtain ⟨η₁, hη₁, hη₁U⟩ := hcompact.exists_cthickening_subset_open hU hclosure
  obtain ⟨η₂, hη₂, hη₂compact⟩ := hcompact.exists_isCompact_cthickening
  let η : ℝ := min η₁ η₂
  have hη : 0 < η := lt_min hη₁ hη₂
  let C : Set (ℝ × GKEK.Phase d) := Metric.cthickening η K
  have hCU : C ⊆ U := by
    exact (Metric.cthickening_mono (min_le_left η₁ η₂) K).trans hη₁U
  have hCcompact : IsCompact C := by
    exact hη₂compact.of_isClosed_subset Metric.isClosed_cthickening
      (Metric.cthickening_mono (min_le_right η₁ η₂) K)
  obtain ⟨δ₀, hδ₀, hinside⟩ :=
    krEqSmoothEq_smallKernel_inside K hcompact η hη ρ hρcompact
  have hgrad := hweak.1
  have hfLocal : GKEK.LocallyMemLpOn volume U f := hgrad.2.2.1
  have hgLocal : GKEK.LocallyMemLpOn volume U g := hgrad.2.2.2.1
  have hFLocal := krEqSmoothEq_fluxLocallyMemLp U lam Λ A B S hcoef g hgLocal
  have hGLowerLocal := krEqSmoothEq_lowerLocallyMemLp U lam Λ A B S hcoef g hgLocal
  have hfLocalInt := krEqSmoothEqLocallyMemLpToIntegrableOn U hU f hfLocal
  have hFLocalInt := krEqSmoothEqLocallyMemLpToIntegrableOn U hU
    (fun z => A z (g z)) hFLocal
  have hGLowerLocalInt := krEqSmoothEqLocallyMemLpToIntegrableOn U hU
    (fun z => inner ℝ (B z) (g z) + S z) hGLowerLocal
  have hfCutInt := krEqSmoothEq_indicatorLocallyIntegrable U f hfLocalInt C hCcompact hCU
  have hFCutInt := krEqSmoothEq_indicatorLocallyIntegrable U
    (fun z => A z (g z)) hFLocalInt C hCcompact hCU
  have hGCutInt := krEqSmoothEq_indicatorLocallyIntegrable U
    (fun z => inner ℝ (B z) (g z) + S z) hGLowerLocalInt C hCcompact hCU
  have hFCutCompact := krEqSmoothEq_indicatorHasCompactSupport C hCcompact
    (fun z => A z (g z))
  have hGCutCompact := krEqSmoothEq_indicatorHasCompactSupport C hCcompact
    (fun z => inner ℝ (B z) (g z) + S z)
  refine ⟨δ₀, hδ₀, ?_⟩
  intro δ hδ hδlt
  let ρδ : ℝ × GKEK.Phase d → ℝ := fun z =>
    Real.rpow δ (-(4 * (d : ℝ) + 2)) *
      ρ (GKEK.kineticDilation δ⁻¹ (by exact inv_pos.mpr hδ) z)
  let f₀ : ℝ × GKEK.Phase d → ℝ := fun z => if z ∈ U then f z else 0
  let F₀ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    if z ∈ U then A z (g z) else 0
  let G₀ : ℝ × GKEK.Phase d → ℝ := fun z =>
    if z ∈ U then inner ℝ (B z) (g z) + S z else 0
  let fδ : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∫ z', f₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρδ z' ∂volume
  let Fδ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    ∫ z', ρδ z' • F₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂volume
  let Gδ : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∫ z', G₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρδ z' ∂volume
  let mδ : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∫ w : {w : ℝ × GKEK.Phase d // w ∈ U},
      ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w.1)) ∂m
  let divFδ : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∑ i : Fin d,
      fderiv ℝ (fun p : GKEK.Pos d =>
        Fδ (z.1, GKEK.Phase.mk z.2.q p) i) z.2.p
          (EuclideanSpace.single i 1)
  change ContDiffOn ℝ ∞ fδ U' ∧ ContDiffOn ℝ ∞ Fδ U' ∧
    ContDiffOn ℝ ∞ Gδ U' ∧ ContDiffOn ℝ ∞ mδ U' ∧
      ∀ z, z ∈ U' →
        GKEK.kineticTransport fδ z = divFδ z + Gδ z - mδ z
  have hρδsmooth : ContDiff ℝ ∞ ρδ := by
    exact krEqSmoothEq_scaledKernelContDiff δ hδ ρ hρsmooth
  have hρδcompact : HasCompactSupport ρδ := by
    exact krEqSmoothEq_scaledKernelHasCompactSupport δ hδ ρ hρcompact
  have hsmallδ := hinside δ hδ hδlt
  have hf₀agree : ∀ z, z ∈ U → f₀ z = f z := by
    intro z hz
    simp [f₀, hz]
  have hF₀agree : ∀ z, z ∈ U → F₀ z = A z (g z) := by
    intro z hz
    simp [F₀, hz]
  have hG₀agree : ∀ z, z ∈ U → G₀ z = inner ℝ (B z) (g z) + S z := by
    intro z hz
    simp [G₀, hz]
  have hfKernel : ContDiff ℝ ∞ (fun z =>
      ∫ w, (C.indicator f) w *
        ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂volume) :=
    krEqSmoothEq_scalarKernelContDiff (C.indicator f) hfCutInt
      (krEqSmoothEq_indicatorHasCompactSupport C hCcompact f)
      ρδ hρδsmooth hρδcompact
  have hGKernel : ContDiff ℝ ∞ (fun z =>
      ∫ w, (C.indicator (fun w => inner ℝ (B w) (g w) + S w)) w *
        ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂volume) :=
    krEqSmoothEq_scalarKernelContDiff
      (C.indicator (fun w => inner ℝ (B w) (g w) + S w)) hGCutInt hGCutCompact
      ρδ hρδsmooth hρδcompact
  have hFKernel : ContDiff ℝ ∞ (fun z =>
      ∫ w, ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) •
        (C.indicator (fun w => A w (g w))) w ∂volume) := by
    let V : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
      ∫ w, ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) •
        (C.indicator (fun w => A w (g w))) w ∂volume
    apply contDiff_piLp' (p := (2 : ℝ≥0∞))
    intro i
    let pr : GKEK.Pos d →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
    let fi : ℝ × GKEK.Phase d → ℝ := fun w => pr ((C.indicator (fun w => A w (g w))) w)
    have hfiInt : Integrable fi volume := pr.integrable_comp hFCutInt
    have hfiCompact : HasCompactSupport fi := by
      apply HasCompactSupport.of_support_subset_isCompact hFCutCompact
      intro w hw
      have hfi : fi w ≠ 0 := Function.mem_support.mp hw
      have hvec : (C.indicator (fun w => A w (g w))) w ≠ 0 := by
        intro hv
        apply hfi
        simp [fi, hv]
      exact subset_closure (Function.mem_support.mpr hvec)
    have heqCoord (z : ℝ × GKEK.Phase d) : pr (V z) =
        ∫ w, fi w * ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂volume := by
      dsimp [V]
      have hkernelCont : Continuous (fun w : ℝ × GKEK.Phase d =>
          ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w))) :=
        hρδsmooth.continuous.comp
          (krEqSmoothEq_groupMulInv_contDiff.continuous.comp
            (continuous_const.prodMk continuous_id))
      obtain ⟨M, hM⟩ := hρδcompact.bddAbove_image hρδsmooth.continuous.norm.continuousOn
      have hkernelBound (w : ℝ × GKEK.Phase d) :
          ‖ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w))‖ ≤ max M 0 := by
        by_cases hw : GKEK.kolmogorovMul z (GKEK.kolmogorovInv w) ∈ tsupport ρδ
        · exact (hM ⟨_, hw, rfl⟩).trans (le_max_left ..)
        · have hzero : ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) = 0 := by
            by_contra hn
            exact hw (subset_closure (Function.mem_support.mpr hn))
          simp [hzero]
      have hweighted : Integrable (fun w =>
          ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) •
            (C.indicator (fun w => A w (g w))) w) volume := by
        exact hFCutInt.bdd_smul (max M 0) hkernelCont.aestronglyMeasurable
          (Filter.Eventually.of_forall fun w => hkernelBound w)
      calc
        pr (∫ w, ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) •
            (C.indicator (fun w => A w (g w))) w ∂volume)
            = ∫ w, pr (ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) •
                (C.indicator (fun w => A w (g w))) w) ∂volume :=
                  (pr.integral_comp_comm hweighted).symm
        _ = ∫ w, fi w * ρδ
              (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂volume := by
                apply integral_congr_ae
                filter_upwards with w
                simp [fi, pr, smul_eq_mul, mul_comm]
    have hfiKernel : ContDiff ℝ ∞ (fun z =>
        ∫ w, fi w * ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂volume) :=
      krEqSmoothEq_scalarKernelContDiff fi hfiInt hfiCompact ρδ hρδsmooth hρδcompact
    have heq : (fun z => pr (V z)) =
        fun z => ∫ w, fi w * ρδ
          (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂volume := by
      funext z
      exact heqCoord z
    change ContDiff ℝ ∞ (fun z => pr (V z))
    rw [heq]
    exact hfiKernel
  have hfChange := krEqSmoothEq_mollifyScalarChange U K C hCU f f₀ ρδ hρδsmooth
    hf₀agree hsmallδ hfCutInt
  have hGChange := krEqSmoothEq_mollifyScalarChange U K C hCU
    (fun w => inner ℝ (B w) (g w) + S w) G₀ ρδ hρδsmooth
    hG₀agree hsmallδ hGCutInt
  have hFChange := krEqSmoothEq_mollifyVectorChange U K C hCU
    (fun w => A w (g w)) F₀ ρδ hρδsmooth hF₀agree hsmallδ hFCutInt
  have hfSmooth : ContDiffOn ℝ ∞ fδ U' := by
    apply hfKernel.contDiffOn.congr
    intro z hz
    have hzK : z ∈ K := subset_closure hz
    have hEq := hfChange z hzK
    dsimp [fδ]
    exact hEq
  have hGSmooth : ContDiffOn ℝ ∞ Gδ U' := by
    apply hGKernel.contDiffOn.congr
    intro z hz
    have hzK : z ∈ K := subset_closure hz
    have hEq := hGChange z hzK
    dsimp [Gδ]
    exact hEq
  have hMSmoothK : ContDiffOn ℝ ∞ mδ K := by
    apply krEqSmoothEq_measureKernelContDiff U m hmfinite K C
      hCcompact hCU ρδ hρδsmooth ?_
    intro a ha z hz
    exact hsmallδ a ha z hz
  have hMSmooth : ContDiffOn ℝ ∞ mδ U' :=
    hMSmoothK.mono (fun z hz => subset_closure hz)
  have hFSmooth : ContDiffOn ℝ ∞ Fδ U' := by
    apply hFKernel.contDiffOn.congr
    intro z hz
    have hzK : z ∈ K := subset_closure hz
    have hEq := hFChange z hzK
    dsimp [Fδ]
    exact hEq
  refine ⟨hfSmooth, hFSmooth, hGSmooth, hMSmooth, ?_⟩
  intro z hz
  let φ : ℝ × GKEK.Phase d → ℝ := fun w => krEqSmoothEq_kernel ρδ z w
  let fc : ℝ × GKEK.Phase d → ℝ := C.indicator f
  let Fc : ℝ × GKEK.Phase d → GKEK.Pos d := C.indicator (fun w => A w (g w))
  let Gc : ℝ × GKEK.Phase d → ℝ :=
    C.indicator (fun w => inner ℝ (B w) (g w) + S w)
  let I : ℝ × GKEK.Phase d → ℝ := fun x =>
    ∫ w, fc w * krEqSmoothEq_kernel ρδ x w ∂volume
  let H : ℝ × GKEK.Phase d → GKEK.Pos d := fun x =>
    ∫ w, krEqSmoothEq_kernel ρδ x w • Fc w ∂volume
  have hzK : z ∈ K := subset_closure hz
  have hφsmooth : ContDiff ℝ ∞ φ := by
    have hmap : ContDiff ℝ ∞ (fun w : ℝ × GKEK.Phase d => (z, w)) :=
      contDiff_const.prodMk contDiff_id
    exact (krEqSmoothEq_kernelJointContDiff ρδ hρδsmooth).comp hmap
  have hφcompact : HasCompactSupport φ :=
    krEqSmoothEq_kernelHasCompactSupport ρδ hρδcompact z
  have hφtsupportC : tsupport φ ⊆ C := by
    apply closure_minimal ?_ hCcompact.isClosed
    intro w hw
    have hwne : φ w ≠ 0 := Function.mem_support.mp hw
    have ha : GKEK.kolmogorovMul z (GKEK.kolmogorovInv w) ∈ tsupport ρδ :=
      subset_closure (Function.mem_support.mpr (by simpa [φ, krEqSmoothEq_kernel] using hwne))
    have hc := hsmallδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ha z hzK
    rw [krEqSmoothEq_mulInvMul z w] at hc
    exact hc
  have hφsupport : tsupport φ ⊆ U := hφtsupportC.trans hCU
  have hφtest : GKEK.IsSmoothCompactTimePhaseTest φ := ⟨hφsmooth, hφcompact⟩
  have htestEq := hequation φ hφtest hφsupport
  have hpoint := krEqSmoothEq_transportPoint_zero z
  have hpathCont : ContinuousAt (krEqSmoothEq_transportPoint z) 0 :=
    (krEqSmoothEq_transportPointContDiff z).continuous.continuousAt
  have hpathU : ∀ᶠ r in 𝓝 0, krEqSmoothEq_transportPoint z r ∈ U' :=
    hpathCont.eventually (by simpa [hpoint] using hU'.mem_nhds hz)
  have hlineEq :
      (fun r => fδ (krEqSmoothEq_transportPoint z r)) =ᶠ[𝓝 0]
        fun r => I (krEqSmoothEq_transportPoint z r) := by
    filter_upwards [hpathU] with r hr
    have hEq := hfChange (krEqSmoothEq_transportPoint z r) (subset_closure hr)
    simpa [fδ, I, fc, krEqSmoothEq_kernel] using hEq
  have hdf : DifferentiableAt ℝ fδ z :=
    (hfSmooth.differentiableOn (by norm_num) z hz).differentiableAt
      (hU'.mem_nhds hz)
  have hdi : DifferentiableAt ℝ I z := by
    have hI : ContDiff ℝ ∞ I := by
      simpa [I, fc, krEqSmoothEq_kernel] using hfKernel
    exact hI.differentiable (by norm_num) z
  have hlineF := krEqSmoothEq_transportLine_hasDerivAt fδ z hdf
  have hlineI := krEqSmoothEq_transportLine_hasDerivAt I z hdi
  have hlineI' := hlineI.congr_of_eventuallyEq
    (by simpa [krEqSmoothEq_transportPoint] using hlineEq)
  have htransportEq : GKEK.kineticTransport fδ z = GKEK.kineticTransport I z := by
    calc
      _ = deriv (fun r => fδ (krEqSmoothEq_transportPoint z r)) 0 := hlineF.deriv.symm
      _ = GKEK.kineticTransport I z := hlineI'.deriv
  have htransportKernel := krEqSmoothEq_kernelIntegralTransport
    fc hfCutInt (krEqSmoothEq_indicatorHasCompactSupport C hCcompact f)
    ρδ hρδsmooth hρδcompact z
  have htransport : GKEK.kineticTransport fδ z =
      -∫ w, fc w * GKEK.kineticTransport (fun x => krEqSmoothEq_kernel ρδ z x) w
        ∂volume := by
    calc
      _ = GKEK.kineticTransport I z := htransportEq
      _ = _ := by simpa [I, fc, krEqSmoothEq_kernel] using htransportKernel
  have hTzero : ∀ w, w ∉ C → GKEK.kineticTransport φ w = 0 := by
    intro w hw
    apply krEqSmoothEq_kineticTransport_zero_of_notMem_tsupport φ hφsmooth w
    intro hs
    exact hw (hφtsupportC hs)
  have hgradZero : ∀ w, w ∉ C → GKEK.gradP φ w = 0 := by
    intro w hw
    apply krEqSmoothEq_gradP_zero_of_notMem_tsupport φ w
    intro hs
    exact hw (hφtsupportC hs)
  have htransportSet :
      ∫ w in U, f w * GKEK.kineticTransport φ w ∂volume =
        ∫ w, fc w * GKEK.kineticTransport φ w ∂volume := by
    calc
      _ = ∫ w, f w * GKEK.kineticTransport φ w ∂volume :=
        setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (by
          intro w hw
          have hwC : w ∉ C := fun hc => hw (hCU hc)
          simp [hTzero w hwC])
      _ = ∫ w, fc w * GKEK.kineticTransport φ w ∂volume := by
        apply integral_congr_ae
        filter_upwards with w
        by_cases hw : w ∈ C
        · simp [fc, hw]
        · simp [fc, hw, hTzero w hw]
  have htransportWeak :
      -∫ w in U, f w * GKEK.kineticTransport φ w ∂volume =
        GKEK.kineticTransport fδ z := by
    rw [htransportSet]
    exact htransport.symm
  have hfluxSet :
      ∫ w in U, inner ℝ (A w (g w)) (GKEK.gradP φ w) ∂volume =
        ∫ w, inner ℝ (Fc w) (GKEK.gradP φ w) ∂volume := by
    calc
      _ = ∫ w, inner ℝ (A w (g w)) (GKEK.gradP φ w) ∂volume :=
        setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (by
          intro w hw
          have hwC : w ∉ C := fun hc => hw (hCU hc)
          simp [hgradZero w hwC])
      _ = ∫ w, inner ℝ (Fc w) (GKEK.gradP φ w) ∂volume := by
        apply integral_congr_ae
        filter_upwards with w
        by_cases hw : w ∈ C
        · simp [Fc, hw]
        · simp [Fc, hw, hgradZero w hw]
  have hfluxWeak :
      -∫ w in U, inner ℝ (A w (g w)) (GKEK.gradP φ w) ∂volume = divFδ z := by
    have hmap : Continuous (fun p : GKEK.Pos d =>
        (z.1, GKEK.Phase.mk z.2.q p)) :=
      continuous_const.prodMk
        (krEqSmoothEq_phaseMk_continuous.comp (continuous_const.prodMk continuous_id))
    have hpointP : (fun p : GKEK.Pos d =>
        (z.1, GKEK.Phase.mk z.2.q p)) z.2.p = z := by
      apply Prod.ext
      · rfl
      · exact krEqSmoothEq_phaseMkEta z.2
    have hnearP : ∀ᶠ p in 𝓝 z.2.p,
        (z.1, GKEK.Phase.mk z.2.q p) ∈ U' :=
      hmap.continuousAt.eventually (by simpa [hpointP] using hU'.mem_nhds hz)
    have hsliceEq (i : Fin d) :
        (fun p : GKEK.Pos d => Fδ (z.1, GKEK.Phase.mk z.2.q p) i) =ᶠ[𝓝 z.2.p]
          fun p => H (z.1, GKEK.Phase.mk z.2.q p) i := by
      filter_upwards [hnearP] with p hp
      have hEq := hFChange (z.1, GKEK.Phase.mk z.2.q p) (subset_closure hp)
      simpa [Fδ, H, Fc, krEqSmoothEq_kernel] using
        congrArg (fun v : GKEK.Pos d => v i) hEq
    have hsum : divFδ z =
        ∑ i : Fin d, fderiv ℝ
          (fun p : GKEK.Pos d => H (z.1, GKEK.Phase.mk z.2.q p) i) z.2.p
            (EuclideanSpace.single i 1) := by
      dsimp [divFδ]
      apply Finset.sum_congr rfl
      intro i hi
      exact congrArg (fun L : GKEK.Pos d →L[ℝ] ℝ => L (EuclideanSpace.single i 1))
        (hsliceEq i).fderiv_eq
    have hdivKernel := krEqSmoothEq_kernelIntegralDivergence
      Fc hFCutInt hFCutCompact ρδ hρδsmooth hρδcompact z
    have hdivKernel' :
        (∑ i : Fin d, fderiv ℝ
          (fun p : GKEK.Pos d => H (z.1, GKEK.Phase.mk z.2.q p) i) z.2.p
            (EuclideanSpace.single i 1)) =
          ∫ w, inner ℝ (Fc w)
            (GKEK.gradP (fun x => krEqSmoothEq_kernel ρδ x w) z) ∂volume := by
      simpa [H, krEqSmoothEq_kernel] using hdivKernel
    have hdiv : divFδ z =
        -∫ w, inner ℝ (Fc w) (GKEK.gradP φ w) ∂volume := by
      calc
        _ = ∑ i : Fin d, fderiv ℝ
            (fun p : GKEK.Pos d => H (z.1, GKEK.Phase.mk z.2.q p) i) z.2.p
              (EuclideanSpace.single i 1) := hsum
        _ = ∫ w, inner ℝ (Fc w)
            (GKEK.gradP (fun x => krEqSmoothEq_kernel ρδ x w) z) ∂volume := hdivKernel'
        _ = -∫ w, inner ℝ (Fc w) (GKEK.gradP φ w) ∂volume := by
          calc
            _ = ∫ w, inner ℝ (Fc w) (-GKEK.gradP φ w) ∂volume := by
              apply integral_congr_ae
              filter_upwards with w
              simpa [φ, krEqSmoothEq_kernel] using
                congrArg (fun v : GKEK.Pos d => inner ℝ (Fc w) v)
                  (krEqSmoothEq_kernelMomentumIdentity ρδ hρδsmooth z w)
            _ = _ := by simp [inner_neg_right, integral_neg]
    rw [hfluxSet, hdiv]
  have hGset :
      ∫ w in U, (inner ℝ (B w) (g w) + S w) * φ w ∂volume =
        ∫ w, Gc w * φ w ∂volume := by
    calc
      _ = ∫ w, (inner ℝ (B w) (g w) + S w) * φ w ∂volume :=
        setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (by
          intro w hw
          have hwC : w ∉ C := fun hc => hw (hCU hc)
          have hzφ : φ w = 0 := image_eq_zero_of_notMem_tsupport
            (fun hs => hwC (hφtsupportC hs))
          simp [hzφ])
      _ = ∫ w, Gc w * φ w ∂volume := by
        apply integral_congr_ae
        filter_upwards with w
        by_cases hw : w ∈ C
        · simp [Gc, hw]
        · have hzφ : φ w = 0 := image_eq_zero_of_notMem_tsupport
            (fun hs => hw (hφtsupportC hs))
          simp [Gc, hw, hzφ]
  have hGδ : Gδ z = ∫ w, Gc w * φ w ∂volume := by
    have hEq := hGChange z hzK
    simpa [Gδ, Gc, φ, krEqSmoothEq_kernel] using hEq
  have hGWeak :
      ∫ w in U, (inner ℝ (B w) (g w) + S w) * φ w ∂volume = Gδ z :=
    hGset.trans hGδ.symm
  have hmEq :
      (∫ w : {w : ℝ × GKEK.Phase d // w ∈ U}, φ w.1 ∂m) = mδ z := by
    rfl
  rw [htransportWeak, hfluxWeak, hGWeak, hmEq] at htestEq
  exact htestEq

/-- The smoothed defect identity, statement. This is the frozen single-subdomain interface; its
witness is chosen once by `mollifiedDefectEquation_allSubdomains` and then used for this `U'`. -/
theorem mollifiedDefectEquation {d : ℕ}
    (U U' : Set (ℝ × GKEK.Phase d)) (hU : IsOpen U) (hU' : IsOpen U')
    (hcompact : IsCompact (closure U')) (hclosure : closure U' ⊆ U)
    (lam Λ : ℝ)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (S f : ℝ × GKEK.Phase d → ℝ)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (hfH : f ∈ GKEK.HSpace U)
    (hf : GKEK.IsWeakSubsolution U A B S f)
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρsmooth : ContDiff ℝ ∞ ρ)
    (hρcompact : HasCompactSupport ρ) (_hρnonneg : ∀ z, 0 ≤ ρ z)
    (_hρmass : ∫ z, ρ z ∂volume = 1) :
    ∃ g : ℝ × GKEK.Phase d → GKEK.Pos d,
    ∃ m : Measure {z : ℝ × GKEK.Phase d // z ∈ U},
      GKEK.WeakSubsolutionWithGradient U A B S f g ∧
      Measure.Regular m ∧ IsFiniteMeasureOnCompacts m ∧
      (∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ U →
        -∫ z in U, f z * GKEK.kineticTransport φ z ∂volume =
          -∫ z in U, inner ℝ (A z (g z)) (GKEK.gradP φ z) ∂volume +
            ∫ z in U, (inner ℝ (B z) (g z) + S z) * φ z ∂volume -
              ∫ z : {z : ℝ × GKEK.Phase d // z ∈ U}, φ z.1 ∂m) ∧
      ∃ δ₀ : ℝ, 0 < δ₀ ∧
        ∀ δ : ℝ, (hδ : 0 < δ) → δ < δ₀ →
          let ρδ : ℝ × GKEK.Phase d → ℝ := fun z =>
            Real.rpow δ (-(4 * (d : ℝ) + 2)) *
              ρ (GKEK.kineticDilation δ⁻¹ (by exact inv_pos.mpr hδ) z)
          let f₀ : ℝ × GKEK.Phase d → ℝ := fun z => if z ∈ U then f z else 0
          let F₀ : ℝ × GKEK.Phase d → GKEK.Pos d :=
            fun z => if z ∈ U then A z (g z) else 0
          let G₀ : ℝ × GKEK.Phase d → ℝ :=
            fun z => if z ∈ U then inner ℝ (B z) (g z) + S z else 0
          let fδ : ℝ × GKEK.Phase d → ℝ := fun z =>
            ∫ z', f₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρδ z' ∂volume
          let Fδ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
            ∫ z', ρδ z' • F₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂volume
          let Gδ : ℝ × GKEK.Phase d → ℝ := fun z =>
            ∫ z', G₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρδ z' ∂volume
          let mδ : ℝ × GKEK.Phase d → ℝ := fun z =>
            ∫ w : {w : ℝ × GKEK.Phase d // w ∈ U},
              ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w.1)) ∂m
          let divFδ : ℝ × GKEK.Phase d → ℝ := fun z =>
            ∑ i : Fin d,
              fderiv ℝ (fun p : GKEK.Pos d =>
                Fδ (z.1, GKEK.Phase.mk z.2.q p) i) z.2.p
                  (EuclideanSpace.single i 1)
      ContDiffOn ℝ ∞ fδ U' ∧ ContDiffOn ℝ ∞ Fδ U' ∧
        ContDiffOn ℝ ∞ Gδ U' ∧ ContDiffOn ℝ ∞ mδ U' ∧
          ∀ z, z ∈ U' →
            GKEK.kineticTransport fδ z = divFδ z + Gδ z - mδ z := by
  obtain ⟨g, m, hweak, hmregular, hmfinite, hequation, hsmooth⟩ :=
    mollifiedDefectEquation_allSubdomains U hU lam Λ A B S f hcoef hfH hf
      ρ hρsmooth hρcompact _hρnonneg _hρmass
  exact ⟨g, m, hweak, hmregular, hmfinite, hequation,
    hsmooth U' hU' hcompact hclosure⟩

end


end GKEK.Internal.Regularity

end
