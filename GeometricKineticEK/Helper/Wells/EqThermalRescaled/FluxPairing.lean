/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs
public import GeometricKineticEK.Helper.Wells.EqThermalRescaled.DistributionPairing
public import GeometricKineticEK.Helper.Wells.EqThermalRescaled.WeakDiffusion
public import GeometricKineticEK.Helper.Wells.EqThermalRescaled.AffineDrift
public import TauCeti.Analysis.Calculus.Gradient
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Flux pairing after thermal rescaling
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff

set_option linter.style.haveILetI false

namespace GKEK.Internal.Wells

private theorem thermalFluxPairing_gradientBound {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU : LocallyLipschitz U) (K : Set (GKEK.Pos d))
    (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖gradient U x‖ ≤ C := by
  classical
  have hcover : ∀ i : K, ∃ c : ℝ≥0, ∃ V : Set (GKEK.Pos d), IsOpen V ∧
      i.1 ∈ V ∧ LipschitzOnWith c U V := by
    intro i
    obtain ⟨c, t, ht, hLip⟩ := hU i.1
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ht
    exact ⟨c, Metric.ball i.1 r, Metric.isOpen_ball, Metric.mem_ball_self hr,
      hLip.mono hball⟩
  choose c V hVopen hxV hLip using hcover
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hVopen (by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
  let C : ℝ := ∑ i ∈ s, (c i).val
  refine ⟨C, ?_, ?_⟩
  · exact Finset.sum_nonneg fun i _ => (c i).2
  · intro x hx
    have hxcover : x ∈ ⋃ y ∈ s, V y := hs hx
    simp only [mem_iUnion, mem_iUnion] at hxcover
    obtain ⟨y, hy, hxy⟩ := hxcover
    have hgrad : ‖gradient U x‖ ≤ (c y : ℝ) := by
      rw [TauCeti.norm_gradient_eq_norm_fderiv]
      exact norm_fderiv_le_of_lipschitzOn ℝ ((hVopen y).mem_nhds hxy) (hLip y)
    have hle : (c y : ℝ) ≤ C := by
      dsimp [C]
      exact Finset.single_le_sum (fun z hz => (c z).2) hy
    exact hgrad.trans hle

private theorem thermalFluxPairing_integrableOn_of_memLp_on_support
    {d : ℕ} (O K : Set (ℝ × GKEK.Phase d)) (_hK : IsCompact K)
    (f : ℝ × GKEK.Phase d → ℝ) (hf : MemLp f 1 (volume.restrict K))
    (hsupport : Function.support f ⊆ K) : IntegrableOn f O volume := by
  have hKint : Integrable f (volume.restrict K) := memLp_one_iff_integrable.mp hf
  have hglobal : Integrable f volume :=
    (integrableOn_iff_integrable_of_support_subset hsupport).mp hKint
  exact hglobal.integrableOn

private theorem thermalFluxPairing_inner_memLp {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure α}
    {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r] (f g : α → E)
    (hf : MemLp f p μ) (hg : MemLp g q μ) :
    MemLp (fun x => inner ℝ (f x) (g x)) r μ := by
  have hnorm : MemLp (fun x => ‖f x‖ * ‖g x‖) r μ := hf.norm.mul hg.norm
  apply hnorm.of_le (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
  filter_upwards with x
  simpa only [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    using abs_real_inner_le_norm (f x) (g x)

/-- A step in the proof of equation (eq:thermal-rescaled). The rescaled distribution pairing is the
kinetic flux identity after applying the weak momentum-gradient formulas for diffusion and affine
drift. -/
theorem thermal_rescaled_flux_pairing {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU : LocallyLipschitz U) (γ : ℝ) (hγ : 0 < γ)
    (x₀ : GKEK.Phase d) (direction : GKEK.KineticOperatorDirection)
    (σ ε : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hdir : (direction = .forward ∧ σ = -1) ∨
      (direction = .adjoint ∧ σ = 1))
    (hε : 0 < ε) (hε_le : ε ≤ 1)
    (Q O : Set (ℝ × GKEK.Phase d)) (hO : IsOpen O)
    (w g : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hw : GKEK.LocallyMemLpOn volume O w)
    (hg : GKEK.LocallyEssentiallyBoundedOn volume O g)
    (φ : ℝ × GKEK.Phase d → ℝ)
    (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) (hφQ : tsupport φ ⊆ Q)
    (c : ℝ≥0∞) (hc : 0 < c.toReal) :
    let Φ := GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le
    let ψ : ℝ × GKEK.Phase d → ℝ := fun y => φ (Φ.symm y)
    let Z : ℝ × GKEK.Phase d → ℝ := fun z => w (Φ z)
    let B : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
      σ • gradient U (Φ z).2.q - γ • (Φ z).2.p
    GKEK.HasWeakMomentumGradientSpacetimeOn Q Z G → Measurable Φ →
      GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ = Φ '' tsupport φ →
      tsupport ψ ⊆ O →
      Measure.map Φ (volume.restrict (tsupport φ)) =
        c • volume.restrict (Φ '' tsupport φ) →
      (ε * c.toReal) *
        ((∫ y in O, w y * (-GKEK.dT ψ y -
          GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ y) ∂volume) -
          (∫ y in O, g y * ψ y ∂volume)) =
        -(∫ z in Q, Z z * GKEK.kineticTransport φ z ∂volume) +
          γ * (∫ z in Q, inner ℝ (G z) (GKEK.gradP φ z) ∂volume) -
          (∫ z in Q,
            (inner ℝ (B z) (G z) + ε * g (Φ z)) * φ z ∂volume) := by
  classical
  dsimp only
  intro hweak hΦ hψ hsupport hψO hmap
  let Φ := GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le
  let ψ : ℝ × GKEK.Phase d → ℝ := fun y => φ (Φ.symm y)
  let Z : ℝ × GKEK.Phase d → ℝ := fun z => w (Φ z)
  let B : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    σ • gradient U (Φ z).2.q - γ • (Φ z).2.p
  have hQopen : IsOpen Q := hweak.1
  have hpair := thermal_rescaled_distribution_pairing U hU γ hγ x₀ direction σ ε
    hσ hdir hε hε_le Q O hQopen.measurableSet hO.measurableSet w g hw hg
    φ hφ hφQ c hc hΦ hψ hsupport hψO hmap
  have hsource : IntegrableOn (fun z => (ε * g (Φ z)) * φ z) Q volume := hpair.1
  let a : ℝ × GKEK.Pos d → GKEK.Pos d := fun y =>
    σ • gradient U
      (x₀.q + (σ * ε * y.1) • x₀.p + (σ * ε ^ 2) • y.2) - γ • x₀.p
  have hqphase : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Continuous (fun z : ℝ × GKEK.Phase d =>
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d) z.2).1)
    fun_prop
  have hpphase : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × GKEK.Phase d =>
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d) z.2).2)
    fun_prop
  have hqmap : Continuous (fun y : ℝ × GKEK.Pos d =>
      x₀.q + (σ * ε * y.1) • x₀.p + (σ * ε ^ 2) • y.2) := by
    fun_prop
  have ha : Measurable a := by
    have hforce := (TauCeti.measurable_gradient U).comp hqmap.measurable
    change Measurable (fun y : ℝ × GKEK.Pos d =>
      σ • gradient U
        (x₀.q + (σ * ε * y.1) • x₀.p + (σ * ε ^ 2) • y.2) - γ • x₀.p)
    exact (hforce.const_smul σ).sub measurable_const
  have haBound : GKEK.LocallyEssentiallyBoundedOn volume Q
      (fun z => ‖a (z.1, z.2.q)‖) := by
    intro K hK hKQ
    let qmap : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
      x₀.q + (σ * ε * z.1) • x₀.p + (σ * ε ^ 2) • z.2.q
    have hqmapPhase : Continuous qmap := by
      dsimp [qmap]
      fun_prop
    let Kq : Set (GKEK.Pos d) := qmap '' K
    have hKq : IsCompact Kq := hK.image hqmapPhase
    obtain ⟨Cforce, hCforce, hforce⟩ :=
      thermalFluxPairing_gradientBound U hU Kq hKq
    let bound : ℝ := Cforce + ‖γ • x₀.p‖
    have hbound_nonneg : 0 ≤ bound := by positivity
    have hσnorm : |σ| = 1 := by
      rcases hσ with hσ | hσ <;> simp [hσ]
    have hpoint : ∀ z ∈ K, ‖a (z.1, z.2.q)‖ ≤ bound := by
      intro z hz
      have hgrad := hforce (qmap z) ⟨z, hz, rfl⟩
      calc
        ‖a (z.1, z.2.q)‖ ≤
            ‖σ • gradient U (qmap z)‖ + ‖γ • x₀.p‖ := norm_sub_le _ _
        _ = ‖gradient U (qmap z)‖ + ‖γ • x₀.p‖ := by
          rw [norm_smul, Real.norm_eq_abs, hσnorm, one_mul]
        _ ≤ bound := by
          dsimp [bound]
          nlinarith [hgrad]
    have harg : Measurable (fun z : ℝ × GKEK.Phase d => (z.1, z.2.q)) := by
      have hfst : Measurable (fun z : ℝ × GKEK.Phase d => z.1) := measurable_fst
      have hq : Measurable (fun z : ℝ × GKEK.Phase d => z.2.q) := hqphase.measurable
      exact hfst.prodMk hq
    have hnormMeas : Measurable (fun z : ℝ × GKEK.Phase d =>
        ‖a (z.1, z.2.q)‖) :=
      continuous_norm.measurable.comp (ha.comp harg)
    have hboundAE : ∀ᵐ z ∂(volume.restrict K),
        ‖‖a (z.1, z.2.q)‖‖ ≤ bound := by
      filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hpoint z hz
    exact MeasureTheory.memLp_top_of_bound hnormMeas.aestronglyMeasurable
      bound hboundAE
  have hΦq (z : ℝ × GKEK.Phase d) : (Φ z).2.q =
      x₀.q + (σ * ε * z.1) • x₀.p + (σ * ε ^ 2) • z.2.q := by
    change (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)
      (WithLp.toLp 2
        (x₀.q + (σ * ε * z.1) • x₀.p + (σ * ε ^ 2) • z.2.q,
          x₀.p + ε • z.2.p))).1 = _
    rfl
  have hΦp (z : ℝ × GKEK.Phase d) : (Φ z).2.p = x₀.p + ε • z.2.p := by
    change (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)
      (WithLp.toLp 2
        (x₀.q + (σ * ε * z.1) • x₀.p + (σ * ε ^ 2) • z.2.q,
          x₀.p + ε • z.2.p))).2 = _
    rfl
  have hBmeas : Measurable B := by
    have hqΦ : Measurable (fun z => (Φ z).2.q) := hqphase.measurable.comp hΦ
    have hpΦ : Measurable (fun z => (Φ z).2.p) := hpphase.measurable.comp hΦ
    have hforce := (TauCeti.measurable_gradient U).comp hqΦ
    change Measurable (fun z => σ • gradient U ((Φ z).2.q) - γ • ((Φ z).2.p))
    exact (hforce.const_smul σ).sub (hpΦ.const_smul γ)
  have hScompact : IsCompact (tsupport φ) := by
    simpa [HasCompactSupport] using hφ.2
  have hSQ : tsupport φ ⊆ Q := hφQ
  let μS : Measure (ℝ × GKEK.Phase d) := volume.restrict (tsupport φ)
  letI instThermalFluxPairingFiniteSupport : IsFiniteMeasure μS := by
    refine ⟨?_⟩
    simpa [μS] using hScompact.measure_lt_top
  have hZs : MemLp Z (2 : ℝ≥0∞) μS :=
    hweak.2.2.1 (tsupport φ) hScompact hSQ
  have hGs : MemLp G (2 : ℝ≥0∞) μS :=
    hweak.2.2.2.1 (tsupport φ) hScompact hSQ
  have hφGlobal : MemLp φ ⊤ volume :=
    hφ.1.continuous.memLp_of_hasCompactSupport hφ.2
  have hφs : MemLp φ ⊤ μS := by
    simpa [μS] using hφGlobal.restrict (tsupport φ)
  have hderivs := thermal_test_derivatives φ hφ.1
  have hgradPcompact : HasCompactSupport (GKEK.gradP φ) :=
    HasCompactSupport.of_support_subset_isCompact hScompact
      ((subset_tsupport _).trans hderivs.2.2.1.2)
  have hgradPGlobal : MemLp (GKEK.gradP φ) ⊤ volume :=
    hderivs.2.2.1.1.continuous.memLp_of_hasCompactSupport hgradPcompact
  have hgradPs : MemLp (GKEK.gradP φ) ⊤ μS := by
    simpa [μS] using hgradPGlobal.restrict (tsupport φ)
  have hlapCompact : HasCompactSupport (GKEK.lapP φ) :=
    HasCompactSupport.of_support_subset_isCompact hScompact
      ((subset_tsupport _).trans hderivs.2.2.2.2)
  have hlapGlobal : MemLp (GKEK.lapP φ) ⊤ volume :=
    hderivs.2.2.2.1.memLp_of_hasCompactSupport hlapCompact
  have hlaps : MemLp (GKEK.lapP φ) ⊤ μS := by
    simpa [μS] using hlapGlobal.restrict (tsupport φ)
  have hpcont : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := hpphase
  have htransportCont : Continuous (GKEK.kineticTransport φ) := by
    change Continuous (fun z => GKEK.dT φ z +
      inner ℝ z.2.p (GKEK.gradQ φ z))
    exact hderivs.1.1.continuous.add
      (hpcont.inner hderivs.2.1.1.continuous)
  have htransportZero : ∀ z, z ∉ tsupport φ →
      GKEK.kineticTransport φ z = 0 := by
    intro z hz
    have hdt : GKEK.dT φ z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hz (hderivs.1.2 h))
    have hgradQ : GKEK.gradQ φ z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hz (hderivs.2.1.2 h))
    simp [GKEK.kineticTransport, hdt, hgradQ]
  have htransportSupport : Function.support (GKEK.kineticTransport φ) ⊆
      tsupport φ := by
    apply Function.support_subset_iff'.mpr
    exact htransportZero
  have htransportCompact : HasCompactSupport (GKEK.kineticTransport φ) :=
    HasCompactSupport.of_support_subset_isCompact hScompact htransportSupport
  have htransportGlobal : MemLp (GKEK.kineticTransport φ) ⊤ volume :=
    htransportCont.memLp_of_hasCompactSupport htransportCompact
  have htransports : MemLp (GKEK.kineticTransport φ) ⊤ μS := by
    simpa [μS] using htransportGlobal.restrict (tsupport φ)
  let qmap : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    x₀.q + (σ * ε * z.1) • x₀.p + (σ * ε ^ 2) • z.2.q
  let pmap : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => x₀.p + ε • z.2.p
  have hqmapPhase : Continuous qmap := by
    change Continuous (fun z : ℝ × GKEK.Phase d =>
      x₀.q + (σ * ε * z.1) • x₀.p +
      (σ * ε ^ 2) • z.2.q)
    fun_prop
  have hpmap : Continuous pmap := by
    dsimp [pmap]
    fun_prop
  have hKq : IsCompact (qmap '' tsupport φ) := hScompact.image hqmapPhase
  obtain ⟨Cforce, hCforce, hforce⟩ :=
    thermalFluxPairing_gradientBound U hU (qmap '' tsupport φ) hKq
  obtain ⟨Cp0, hp0⟩ := hScompact.exists_bound_of_continuousOn hpmap.continuousOn
  let Cp : ℝ := max Cp0 0
  have hCp : 0 ≤ Cp := le_max_right _ _
  have hpBound : ∀ z ∈ tsupport φ, ‖pmap z‖ ≤ Cp := by
    intro z hz
    exact (hp0 z hz).trans (le_max_left _ _)
  let Baff : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    a (z.1, z.2.q) - (γ * ε) • z.2.p
  have hBaff : Baff = B := by
    funext z
    dsimp [Baff, B, a]
    rw [hΦq z, hΦp z]
    module
  let boundB : ℝ := Cforce + |γ| * Cp
  have hboundB : 0 ≤ boundB := by positivity
  have hBpoint : ∀ z ∈ tsupport φ, ‖B z‖ ≤ boundB := by
    intro z hz
    have hgrad := hforce (qmap z) ⟨z, hz, rfl⟩
    have hp : ‖(Φ z).2.p‖ ≤ Cp := by
      simpa [pmap, hΦp] using hpBound z hz
    calc
      ‖B z‖ ≤ ‖σ • gradient U (qmap z)‖ +
          ‖γ • (Φ z).2.p‖ := norm_sub_le _ _
      _ = ‖gradient U (qmap z)‖ + |γ| * ‖(Φ z).2.p‖ := by
        rw [norm_smul]
        have hσnorm : |σ| = 1 := by
          rcases hσ with hσ | hσ <;> simp [hσ]
        rw [Real.norm_eq_abs, hσnorm, one_mul, norm_smul, Real.norm_eq_abs]
      _ ≤ boundB := by
        dsimp [boundB]
        exact add_le_add hgrad (mul_le_mul_of_nonneg_left hp (abs_nonneg γ))
  obtain ⟨Cφ0, hφ0⟩ := hScompact.exists_bound_of_continuousOn
    hφ.1.continuous.continuousOn
  let Cφ : ℝ := max Cφ0 0
  have hCφ : 0 ≤ Cφ := le_max_right _ _
  have hφpoint : ∀ z ∈ tsupport φ, ‖φ z‖ ≤ Cφ := by
    intro z hz
    exact (hφ0 z hz).trans (le_max_left _ _)
  obtain ⟨Cgp0, hgp0⟩ := hScompact.exists_bound_of_continuousOn
    hderivs.2.2.1.1.continuous.continuousOn
  let Cgp : ℝ := max Cgp0 0
  have hCgp : 0 ≤ Cgp := le_max_right _ _
  have hgradPpoint : ∀ z ∈ tsupport φ, ‖GKEK.gradP φ z‖ ≤ Cgp := by
    intro z hz
    exact (hgp0 z hz).trans (le_max_left _ _)
  let driftConst : ℝ := (γ * ε) * (d : ℝ)
  let driftBound : ℝ := boundB * Cgp + |driftConst| * Cφ
  have hdriftBoundNonneg : 0 ≤ driftBound := by positivity
  have hdriftPoint : ∀ z ∈ tsupport φ,
      ‖inner ℝ (B z) (GKEK.gradP φ z) - driftConst * φ z‖ ≤ driftBound := by
    intro z hz
    have hinner : ‖inner ℝ (B z) (GKEK.gradP φ z)‖ ≤ boundB * Cgp := by
      rw [Real.norm_eq_abs]
      calc
        |inner ℝ (B z) (GKEK.gradP φ z)| ≤
            ‖B z‖ * ‖GKEK.gradP φ z‖ := abs_real_inner_le_norm _ _
        _ ≤ boundB * ‖GKEK.gradP φ z‖ :=
          mul_le_mul_of_nonneg_right (hBpoint z hz) (norm_nonneg _)
        _ ≤ boundB * Cgp :=
          mul_le_mul_of_nonneg_left (hgradPpoint z hz) hboundB
    have hscalar : ‖driftConst * φ z‖ ≤ |driftConst| * Cφ := by
      rw [Real.norm_eq_abs, abs_mul]
      calc
        |driftConst| * |φ z| = |driftConst| * ‖φ z‖ := by
          rw [Real.norm_eq_abs]
        _ ≤ |driftConst| * Cφ :=
          mul_le_mul_of_nonneg_left (hφpoint z hz) (abs_nonneg driftConst)
    calc
      ‖inner ℝ (B z) (GKEK.gradP φ z) - driftConst * φ z‖ ≤
          ‖inner ℝ (B z) (GKEK.gradP φ z)‖ + ‖driftConst * φ z‖ := norm_sub_le _ _
      _ ≤ driftBound := by
        exact add_le_add hinner hscalar
  have hBboundAE : ∀ᵐ z ∂μS, ‖B z‖ ≤ boundB := by
    filter_upwards
      [ae_restrict_mem (show MeasurableSet (tsupport φ) from hScompact.measurableSet)]
      with z hz
    exact hBpoint z hz
  have hBs : MemLp B ⊤ μS :=
    MeasureTheory.memLp_top_of_bound hBmeas.aestronglyMeasurable
      boundB hBboundAE
  have hkineticIntOn : IntegrableOn
      (fun z => Z z * GKEK.kineticTransport φ z) Q volume := by
    have hmem2 : MemLp (fun z => Z z * GKEK.kineticTransport φ z)
        (2 : ℝ≥0∞) μS := hZs.mul htransports
    have hmem1 : MemLp (fun z => Z z * GKEK.kineticTransport φ z)
        1 μS := hmem2.mono_exponent (by norm_num)
    have hsupp : Function.support
        (fun z => Z z * GKEK.kineticTransport φ z) ⊆ tsupport φ := by
      apply Function.support_subset_iff'.mpr
      intro z hz
      simp [htransportZero z hz]
    exact thermalFluxPairing_integrableOn_of_memLp_on_support Q
      (tsupport φ) hScompact _ hmem1 hsupp
  have hdriftCoef : MemLp
      (fun z => inner ℝ (B z) (GKEK.gradP φ z) -
        (γ * ε) * (d : ℝ) * φ z) ⊤ μS := by
    have hgradPmeas : Measurable (GKEK.gradP φ) :=
      hderivs.2.2.1.1.continuous.measurable
    have hinnerMeas : Measurable
        (fun z => inner ℝ (B z) (GKEK.gradP φ z)) :=
      continuous_inner.measurable.comp (Measurable.prodMk hBmeas hgradPmeas)
    have hcoeffMeas : Measurable
        (fun z => inner ℝ (B z) (GKEK.gradP φ z) - driftConst * φ z) := by
      exact hinnerMeas.sub (measurable_const.mul hφ.1.continuous.measurable)
    have hcoeffAE : ∀ᵐ z ∂μS,
        ‖inner ℝ (B z) (GKEK.gradP φ z) - driftConst * φ z‖ ≤ driftBound := by
      filter_upwards
        [ae_restrict_mem (show MeasurableSet (tsupport φ) from hScompact.measurableSet)]
        with z hz
      exact hdriftPoint z hz
    simpa only [driftConst] using
      MeasureTheory.memLp_top_of_bound hcoeffMeas.aestronglyMeasurable
        driftBound hcoeffAE
  have hdriftLeftIntOn : IntegrableOn
      (fun z => Z z * (inner ℝ (B z) (GKEK.gradP φ z) -
        (γ * ε) * (d : ℝ) * φ z)) Q volume := by
    have hmem2 : MemLp
        (fun z => Z z * (inner ℝ (B z) (GKEK.gradP φ z) -
          (γ * ε) * (d : ℝ) * φ z)) (2 : ℝ≥0∞) μS := hZs.mul hdriftCoef
    have hmem1 : MemLp
        (fun z => Z z * (inner ℝ (B z) (GKEK.gradP φ z) -
          (γ * ε) * (d : ℝ) * φ z)) 1 μS := hmem2.mono_exponent (by norm_num)
    have hsupp : Function.support
        (fun z => Z z * (inner ℝ (B z) (GKEK.gradP φ z) -
          (γ * ε) * (d : ℝ) * φ z)) ⊆ tsupport φ := by
      apply Function.support_subset_iff'.mpr
      intro z hz
      have hφ0 : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
      have hgradP0 : GKEK.gradP φ z = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hz (hderivs.2.2.1.2 h))
      simp [hφ0, hgradP0]
    exact thermalFluxPairing_integrableOn_of_memLp_on_support Q
      (tsupport φ) hScompact _ hmem1 hsupp
  have hlapLeftIntOn : IntegrableOn
      (fun z => Z z * GKEK.lapP φ z) Q volume := by
    have hmem2 : MemLp (fun z => Z z * GKEK.lapP φ z)
        (2 : ℝ≥0∞) μS := hZs.mul hlaps
    have hmem1 : MemLp (fun z => Z z * GKEK.lapP φ z) 1 μS :=
      hmem2.mono_exponent (by norm_num)
    have hsupp : Function.support (fun z => Z z * GKEK.lapP φ z) ⊆ tsupport φ := by
      apply Function.support_subset_iff'.mpr
      intro z hz
      simp [image_eq_zero_of_notMem_tsupport
        (show z ∉ tsupport (GKEK.lapP φ) from fun h => hz (hderivs.2.2.2.2 h))]
    exact thermalFluxPairing_integrableOn_of_memLp_on_support Q
      (tsupport φ) hScompact _ hmem1 hsupp
  have hdriftRightIntOn : IntegrableOn
      (fun z => inner ℝ (B z) (G z) * φ z) Q volume := by
    have hinner : MemLp (fun z => inner ℝ (B z) (G z))
        (2 : ℝ≥0∞) μS :=
      thermalFluxPairing_inner_memLp (p := ⊤) (q := 2) (r := 2) B G hBs hGs
    have hmem2 : MemLp (fun z => inner ℝ (B z) (G z) * φ z)
        (2 : ℝ≥0∞) μS := hinner.mul hφs
    have hmem1 : MemLp (fun z => inner ℝ (B z) (G z) * φ z) 1 μS :=
      hmem2.mono_exponent (by norm_num)
    have hsupp : Function.support (fun z => inner ℝ (B z) (G z) * φ z) ⊆
        tsupport φ := by
      apply Function.support_subset_iff'.mpr
      intro z hz
      simp [image_eq_zero_of_notMem_tsupport hz]
    exact thermalFluxPairing_integrableOn_of_memLp_on_support Q
      (tsupport φ) hScompact _ hmem1 hsupp
  have hdiffRightIntOn : IntegrableOn
      (fun z => inner ℝ (G z) (GKEK.gradP φ z)) Q volume := by
    have hinner : MemLp (fun z => inner ℝ (G z) (GKEK.gradP φ z))
        (2 : ℝ≥0∞) μS :=
      thermalFluxPairing_inner_memLp (p := 2) (q := ⊤) (r := 2)
        G (GKEK.gradP φ) hGs hgradPs
    have hmem1 : MemLp (fun z => inner ℝ (G z) (GKEK.gradP φ z))
        1 μS := hinner.mono_exponent (by norm_num)
    have hsupp : Function.support
        (fun z => inner ℝ (G z) (GKEK.gradP φ z)) ⊆ tsupport φ := by
      apply Function.support_subset_iff'.mpr
      intro z hz
      simp [image_eq_zero_of_notMem_tsupport
        (show z ∉ tsupport (GKEK.gradP φ) from fun h => hz (hderivs.2.2.1.2 h))]
    exact thermalFluxPairing_integrableOn_of_memLp_on_support Q
      (tsupport φ) hScompact _ hmem1 hsupp
  have hdiff := thermal_weak_momentum_diffusion Q Z G hweak φ hφ hφQ
  have haffine := thermal_weak_momentum_affine_drift Q Z G hweak a ha haBound
    (γ * ε) φ hφ hφQ
  have hAffineIdentity :
      (∫ z in Q, Z z * (inner ℝ (B z) (GKEK.gradP φ z) -
        (γ * ε) * (d : ℝ) * φ z) ∂volume) =
      -(∫ z in Q, inner ℝ (B z) (G z) * φ z ∂volume) := by
    rw [← hBaff]
    exact haffine
  have hDiffIdentity :
      (∫ z in Q, Z z * GKEK.lapP φ z ∂volume) =
      -(∫ z in Q, inner ℝ (G z) (GKEK.gradP φ z) ∂volume) := hdiff
  have hsplit :
      (∫ z in Q, Z z * (-GKEK.kineticTransport φ z +
        (inner ℝ (B z) (GKEK.gradP φ z) -
          (γ * ε) * (d : ℝ) * φ z) - γ * GKEK.lapP φ z) ∂volume) =
      -(∫ z in Q, Z z * GKEK.kineticTransport φ z ∂volume) +
        (∫ z in Q, Z z * (inner ℝ (B z) (GKEK.gradP φ z) -
          (γ * ε) * (d : ℝ) * φ z) ∂volume) -
        γ * (∫ z in Q, Z z * GKEK.lapP φ z ∂volume) := by
    have hpoint :
        (fun z => Z z * (-GKEK.kineticTransport φ z +
          (inner ℝ (B z) (GKEK.gradP φ z) -
            (γ * ε) * (d : ℝ) * φ z) - γ * GKEK.lapP φ z)) =
        fun z => -(Z z * GKEK.kineticTransport φ z) +
          Z z * (inner ℝ (B z) (GKEK.gradP φ z) -
            (γ * ε) * (d : ℝ) * φ z) - γ * (Z z * GKEK.lapP φ z) := by
      funext z
      ring
    calc
      _ = ∫ z in Q, (-(Z z * GKEK.kineticTransport φ z) +
          Z z * (inner ℝ (B z) (GKEK.gradP φ z) -
            (γ * ε) * (d : ℝ) * φ z) - γ * (Z z * GKEK.lapP φ z)) ∂volume := by
        rw [hpoint]
      _ = (∫ z in Q, -(Z z * GKEK.kineticTransport φ z) +
          Z z * (inner ℝ (B z) (GKEK.gradP φ z) -
            (γ * ε) * (d : ℝ) * φ z) ∂volume) -
          ∫ z in Q, γ * (Z z * GKEK.lapP φ z) ∂volume := by
        exact integral_sub (hkineticIntOn.neg.add hdriftLeftIntOn)
          (hlapLeftIntOn.const_mul γ)
      _ = ((∫ z in Q, -(Z z * GKEK.kineticTransport φ z) ∂volume) +
          (∫ z in Q, Z z * (inner ℝ (B z) (GKEK.gradP φ z) -
            (γ * ε) * (d : ℝ) * φ z) ∂volume)) -
          ∫ z in Q, γ * (Z z * GKEK.lapP φ z) ∂volume := by
        simpa only [Pi.neg_apply] using
          congrArg (fun x => x - ∫ z in Q, γ * (Z z * GKEK.lapP φ z) ∂volume)
            (integral_add hkineticIntOn.neg hdriftLeftIntOn)
      _ = _ := by rw [integral_neg, integral_const_mul]
  have hcombo :
      (∫ z in Q,
        (inner ℝ (B z) (G z) + ε * g (Φ z)) * φ z ∂volume) =
        (∫ z in Q, inner ℝ (B z) (G z) * φ z ∂volume) +
        (∫ z in Q, (ε * g (Φ z)) * φ z ∂volume) := by
    calc
      _ = ∫ z in Q, (inner ℝ (B z) (G z) * φ z +
          (ε * g (Φ z)) * φ z) ∂volume := by
        congr 1
        funext z
        ring
      _ = _ := integral_add hdriftRightIntOn hsource
  calc
    _ = (∫ z in Q, Z z * (-GKEK.kineticTransport φ z +
          (inner ℝ (B z) (GKEK.gradP φ z) -
            (γ * ε) * (d : ℝ) * φ z) - γ * GKEK.lapP φ z) ∂volume) -
        (∫ z in Q, (ε * g (Φ z)) * φ z ∂volume) := hpair.2
    _ = -(∫ z in Q, Z z * GKEK.kineticTransport φ z ∂volume) +
          (∫ z in Q, Z z * (inner ℝ (B z) (GKEK.gradP φ z) -
            (γ * ε) * (d : ℝ) * φ z) ∂volume) -
          γ * (∫ z in Q, Z z * GKEK.lapP φ z ∂volume) -
          (∫ z in Q, (ε * g (Φ z)) * φ z ∂volume) := by rw [hsplit]
    _ = -(∫ z in Q, Z z * GKEK.kineticTransport φ z ∂volume) +
          γ * (∫ z in Q, inner ℝ (G z) (GKEK.gradP φ z) ∂volume) -
          ((∫ z in Q, inner ℝ (B z) (G z) * φ z ∂volume) +
            (∫ z in Q, (ε * g (Φ z)) * φ z ∂volume)) := by
      rw [hAffineIdentity, hDiffIdentity]
      ring
    _ = _ := by rw [hcombo]

end GKEK.Internal.Wells

end
