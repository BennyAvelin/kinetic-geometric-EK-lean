/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqWeightedControlHeight
public import GeometricKineticEK.Helper.Wells.LemLocalMoment

/-!
# Unweighted oscillation on the fixed cubes in the weighted-control chains
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff Laplacian
set_option linter.style.haveILetI false

namespace GKEK.Internal.Wells

private theorem weightedControlCoordinateContinuous {d : ℕ} (i : Fin d) :
    Continuous (fun q : GKEK.Pos d => q i) := by
  change Continuous (fun q : PiLp 2 (fun _ : Fin d => ℝ) => q i)
  exact (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ))

private theorem weightedControlPositionCubeClosureCompact {d : ℕ} (c : GKEK.Pos d)
    (r : ℝ) : IsCompact (closure {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r}) := by
  let ePos : GKEK.Pos d ≃ₜ (Fin d → ℝ) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  let K : Set (Fin d → ℝ) :=
    {q | ∀ i : Fin d, q i ∈ Set.Icc (c i - r) (c i + r)}
  have hK : IsCompact K := by
    simpa [K, Set.mem_Icc] using
      (isCompact_pi_infinite fun i : Fin d =>
        (isCompact_Icc : IsCompact (Set.Icc (c i - r) (c i + r))))
  have hKpos : IsCompact (ePos ⁻¹' K) := ePos.isCompact_preimage.mpr hK
  have hcube : {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r} ⊆ ePos ⁻¹' K := by
    intro q hq
    change ∀ i : Fin d, (ePos q) i ∈ Set.Icc (c i - r) (c i + r)
    intro i
    have hi := abs_lt.mp (hq i)
    simpa [ePos] using (show c i - r ≤ q i ∧ q i ≤ c i + r by constructor <;> linarith)
  have hclosure : closure {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r} ⊆ ePos ⁻¹' K :=
    closure_minimal hcube hKpos.isClosed
  exact hKpos.of_isClosed_subset isClosed_closure hclosure

private theorem weightedControlPhaseCubeOpen {d : ℕ} (x₀ : GKEK.Phase d)
    (r_q r_p : ℝ) : IsOpen (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p) := by
  have hpos (c : GKEK.Pos d) (r : ℝ) :
      IsOpen {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt
      (continuous_abs.comp ((weightedControlCoordinateContinuous i).sub continuous_const))
      continuous_const
  change IsOpen {x : GKEK.Phase d |
    (∀ i : Fin d, |x.q i - x₀.q i| < r_q) ∧
      ∀ i : Fin d, |x.p i - x₀.p i| < r_p}
  have hq : Continuous (fun x : GKEK.Phase d => x.q) :=
    WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)
  have hp : Continuous (fun x : GKEK.Phase d => x.p) :=
    WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
  exact (hpos x₀.q r_q).preimage hq |>.inter ((hpos x₀.p r_p).preimage hp)

private theorem weightedControlPhaseCubeClosureCompact {d : ℕ} (x₀ : GKEK.Phase d)
    (r_q r_p : ℝ) :
    IsCompact (closure (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p)) := by
  let ePhase : GKEK.Phase d ≃ₜ (GKEK.Pos d × GKEK.Pos d) :=
    WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)
  let Qq : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - x₀.q i| < r_q}
  let Qp : Set (GKEK.Pos d) := {p | ∀ i : Fin d, |p i - x₀.p i| < r_p}
  let K : Set (GKEK.Phase d) := ePhase ⁻¹' (closure Qq ×ˢ closure Qp)
  have hK : IsCompact K := by
    apply ePhase.isCompact_preimage.mpr
    exact (weightedControlPositionCubeClosureCompact x₀.q r_q).prod
      (weightedControlPositionCubeClosureCompact x₀.p r_p)
  have hsubset : GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p ⊆ K := by
    intro x hx
    change (x.q, x.p) ∈ closure Qq ×ˢ closure Qp
    rcases (GKEK.Internal.Wells.mem_phaseProductCube x₀ x r_q r_p).mp hx with ⟨hq, hp⟩
    exact ⟨subset_closure hq, subset_closure hp⟩
  have hclosure : closure (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p) ⊆ K :=
    closure_minimal hsubset hK.isClosed
  exact hK.of_isClosed_subset isClosed_closure hclosure

private theorem weightedControlGibbsDensityContinuous {d : ℕ} (U : GKEK.Pos d → ℝ)
    (ε : ℝ) (hU_lip : LocallyLipschitz U) :
    Continuous (GKEK.gibbsDensity U ε) := by
  have hU : Continuous U := hU_lip.continuous
  have hUq : Continuous (fun x : GKEK.Phase d => U x.q) :=
    hU.comp (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d))
  have hp : Continuous (fun x : GKEK.Phase d => ‖x.p‖) :=
    continuous_norm.comp (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d))
  have hkin : Continuous (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) :=
    ((continuous_pow 2).comp hp).div_const 2
  have hham : Continuous (GKEK.ham U) := by
    change Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    exact hUq.add hkin
  change Continuous (fun x : GKEK.Phase d => Real.exp (-GKEK.ham U x / ε))
  fun_prop

private theorem weightedControlGibbsDensityHasPositiveMinimum {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hU_lip : LocallyLipschitz U)
    (Q : Set (GKEK.Phase d)) (hQcompact : IsCompact (closure Q)) (hQne : Q.Nonempty) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ Q, m ≤ GKEK.gibbsDensity U ε x := by
  have hρ : Continuous (GKEK.gibbsDensity U ε) :=
    weightedControlGibbsDensityContinuous U ε hU_lip
  have hclosureNe : (closure Q).Nonempty := hQne.mono subset_closure
  obtain ⟨x, hx, hmin⟩ := hQcompact.exists_isMinOn hclosureNe hρ.continuousOn
  refine ⟨GKEK.gibbsDensity U ε x, Real.exp_pos _, ?_⟩
  intro y hy
  exact hmin (subset_closure hy)

private theorem weightedControlLebesgueMeasureLeGibbs {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε m : ℝ) (hm : 0 < m)
    (Q : Set (GKEK.Phase d)) (hQmeas : MeasurableSet Q)
    (hρ : ∀ x ∈ Q, m ≤ GKEK.gibbsDensity U ε x) :
    ∃ c : ℝ≥0∞, c ≠ (∞ : ℝ≥0∞) ∧
      volume.restrict Q ≤ c • (GKEK.gibbs U ε).restrict Q := by
  let c : ℝ≥0∞ := (ENNReal.ofReal m)⁻¹
  have hc : c ≠ (∞ : ℝ≥0∞) := by
    dsimp [c]
    exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hm).ne'
  have hspace : volume.restrict Q ≤ c • (GKEK.gibbs U ε).restrict Q := by
    let ρ : GKEK.Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)
    have hpoint : (fun _ : GKEK.Phase d => (1 : ℝ≥0∞)) ≤ᵐ[volume.restrict Q]
        (fun x => c * ρ x) := by
      filter_upwards [ae_restrict_mem hQmeas] with x hx
      have hmr : ENNReal.ofReal m ≤ ENNReal.ofReal (GKEK.gibbsDensity U ε x) :=
        ENNReal.ofReal_le_ofReal (hρ x hx)
      dsimp [c, ρ]
      calc
        1 = ENNReal.ofReal m * (ENNReal.ofReal m)⁻¹ := by
          rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hm).ne'
            ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal (GKEK.gibbsDensity U ε x) * (ENNReal.ofReal m)⁻¹ := by
          gcongr
        _ = (ENNReal.ofReal m)⁻¹ * ENNReal.ofReal (GKEK.gibbsDensity U ε x) := by
          rw [mul_comm]
    have hwith := withDensity_mono (μ := volume.restrict Q) hpoint
    have hwith' : volume.restrict Q ≤
        (volume.restrict Q).withDensity (fun x => c * ρ x) := by
      simpa using hwith
    have hscale := withDensity_smul' (μ := volume.restrict Q) c ρ
      (by simpa [c] using hc)
    rw [show (fun x => c * ρ x) = c • ρ by rfl, hscale] at hwith'
    have hrestrict : (volume.restrict Q).withDensity ρ = (GKEK.gibbs U ε).restrict Q := by
      dsimp [ρ, GKEK.gibbs, GKEK.gibbsDensity]
      rw [restrict_withDensity hQmeas]
    rw [hrestrict] at hwith'
    simpa [c] using hwith'
  exact ⟨c, hc, hspace⟩

private theorem weightedControlMemLpLebesgueFromGibbs {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (U : GKEK.Pos d → ℝ) (ε : ℝ)
    (Q : Set (GKEK.Phase d)) (c : ℝ≥0∞) (hc : c ≠ (∞ : ℝ≥0∞))
    (hmeasure : volume.restrict Q ≤ c • (GKEK.gibbs U ε).restrict Q)
    (f : GKEK.Phase d → E) (hf : MemLp f 2 (GKEK.gibbs U ε)) :
    MemLp f 2 (volume.restrict Q) := by
  have hrestrict : MemLp f 2 ((GKEK.gibbs U ε).restrict Q) :=
    hf.mono_measure Measure.restrict_le_self
  exact hrestrict.of_measure_le_smul hc hmeasure

private theorem weightedControlPhaseMomentumPartialZeroOutside {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (_hφ : ContDiff ℝ ∞ φ) (i : Fin d)
    (x : GKEK.Phase d) (hx : x ∉ tsupport φ) :
    GKEK.phaseMomentumPartial φ i x = 0 := by
  let F : GKEK.Pos d → GKEK.Phase d := fun p => GKEK.Phase.mk x.q p
  have hF : ContDiff ℝ ∞ F := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (x.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hnear : (fun p => φ (F p)) =ᶠ[𝓝 x.p] fun _ => 0 := by
    have hopen : IsOpen (tsupport φ)ᶜ := isOpen_compl_iff.mpr (isClosed_tsupport φ)
    have hxopen : x ∈ (tsupport φ)ᶜ := hx
    filter_upwards [hF.continuous.continuousAt.preimage_mem_nhds
      (hopen.mem_nhds hxopen)] with p hp
    have hzero : φ (F p) = 0 := by
      by_contra hne
      exact hp (subset_tsupport φ (Function.mem_support.mpr hne))
    exact hzero
  have hderiv : fderiv ℝ (fun p => φ (F p)) x.p = 0 := by
    rw [hnear.fderiv_eq]
    simp
  change fderiv ℝ (fun p => φ (GKEK.Phase.mk x.q p)) x.p
      (EuclideanSpace.single i 1) = 0
  rw [hderiv]
  simp

private theorem weightedControlSpatialAdjointZeroOutside {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (φ : GKEK.Phase d → ℝ)
    (_hφ : GKEK.IsPhaseTest φ) (x : GKEK.Phase d) (hx : x ∉ tsupport φ) :
    GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x = 0 := by
  let Fq : GKEK.Pos d → GKEK.Phase d := fun q => GKEK.Phase.mk q x.p
  let Fp : GKEK.Pos d → GKEK.Phase d := fun p => GKEK.Phase.mk x.q p
  have hFq : ContDiff ℝ ∞ Fq := by
    change ContDiff ℝ ∞ (fun q => WithLp.toLp 2 (q, x.p))
    exact WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const)
  have hFp : ContDiff ℝ ∞ Fp := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (x.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hqnear : (fun q => φ (Fq q)) =ᶠ[𝓝 x.q] fun _ => 0 := by
    have hopen : IsOpen (tsupport φ)ᶜ := isOpen_compl_iff.mpr (isClosed_tsupport φ)
    filter_upwards [hFq.continuous.continuousAt.preimage_mem_nhds
      (hopen.mem_nhds hx)] with q hq
    have hzero : φ (Fq q) = 0 := by
      by_contra hne
      exact hq (subset_tsupport φ (Function.mem_support.mpr hne))
    exact hzero
  have hpnear : (fun p => φ (Fp p)) =ᶠ[𝓝 x.p] fun _ => 0 := by
    have hopen : IsOpen (tsupport φ)ᶜ := isOpen_compl_iff.mpr (isClosed_tsupport φ)
    filter_upwards [hFp.continuous.continuousAt.preimage_mem_nhds
      (hopen.mem_nhds hx)] with p hp
    have hzero : φ (Fp p) = 0 := by
      by_contra hne
      exact hp (subset_tsupport φ (Function.mem_support.mpr hne))
    exact hzero
  have hgradQ : GKEK.gradQ (fun z => φ z.2) (0, x) = 0 := by
    change gradient (fun q => φ (GKEK.Phase.mk q x.p)) x.q = 0
    have hderiv : fderiv ℝ (fun q => φ (Fq q)) x.q = 0 := by
      rw [hqnear.fderiv_eq]
      simp
    simp [gradient, Fq, hderiv]
  have hgradP : GKEK.gradP (fun z => φ z.2) (0, x) = 0 := by
    change gradient (fun p => φ (GKEK.Phase.mk x.q p)) x.p = 0
    have hderiv : fderiv ℝ (fun p => φ (Fp p)) x.p = 0 := by
      rw [hpnear.fderiv_eq]
      simp
    simp [gradient, Fp, hderiv]
  have hlap : GKEK.lapP (fun z => φ z.2) (0, x) = 0 := by
    change Laplacian.laplacian (fun p => φ (GKEK.Phase.mk x.q p)) x.p = 0
    have hlap := InnerProductSpace.laplacian_congr_nhds hpnear
    simpa using hlap.self_of_nhds
  have hφx : φ x = 0 := by
    by_contra hne
    exact hx (subset_tsupport φ (Function.mem_support.mpr hne))
  simp [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
    GKEK.spatialLebesgueAdjoint, hgradQ, hgradP, hlap, hφx]

private theorem weightedControlIntegralRestrictEq {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {D : Set α}
    (hD : MeasurableSet D) (f : α → E) (hzero : ∀ x, x ∉ D → f x = 0) :
    ∫ x in D, f x ∂μ = ∫ x, f x ∂μ := by
  rw [← integral_indicator hD]
  congr 1
  funext x
  by_cases hx : x ∈ D
  · simp [hx]
  · simp [hx, hzero x hx]

private theorem weightedControlRestrictWeakMomentumGradient {d : ℕ}
    (D : Set (GKEK.Phase d)) (hDopen : IsOpen D) (hDmeas : MeasurableSet D)
    (u : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d)
    (hu : MemLp u 2 (volume.restrict D)) (hG : MemLp G 2 (volume.restrict D))
    (hweak : GKEK.HasWeakMomentumGradientOn Set.univ u G) :
    GKEK.HasWeakMomentumGradientOn D u G := by
  refine ⟨hDopen, hG.aestronglyMeasurable, ?_, ?_, ?_⟩
  · intro K hK hKD
    exact hu.mono_measure (Measure.restrict_mono hKD le_rfl)
  · intro K hK hKD
    exact hG.mono_measure (Measure.restrict_mono hKD le_rfl)
  · intro φ hφ hφD i
    have hglobal := hweak.2.2.2.2 φ hφ (hφD.trans (subset_univ D)) i
    have hleft : ∀ x, x ∉ D → u x * GKEK.phaseMomentumPartial φ i x = 0 := by
      intro x hx
      have hpartial := weightedControlPhaseMomentumPartialZeroOutside φ hφ.1 i x
        (fun hs => hx (hφD hs))
      simp [hpartial]
    have hright : ∀ x, x ∉ D → G x i * φ x = 0 := by
      intro x hx
      have hφx : φ x = 0 := by
        by_contra hne
        exact hx (hφD (subset_tsupport φ (Function.mem_support.mpr hne)))
      simp [hφx]
    rw [weightedControlIntegralRestrictEq hDmeas _ hleft,
      weightedControlIntegralRestrictEq hDmeas _ hright]
    simpa using hglobal

private theorem weightedControlRestrictWeakEquation {d : ℕ}
    (D : Set (GKEK.Phase d)) (hDopen : IsOpen D) (hDmeas : MeasurableSet D)
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (u r : GKEK.Phase d → ℝ)
    (hEq : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε u r) :
    GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε u r := by
  rcases hEq with ⟨_, hu, hr, htest⟩
  refine ⟨hDopen, hu.mono_set (subset_univ D), hr.mono_set (subset_univ D), ?_⟩
  intro φ hφ hφD
  have hglobal := htest φ hφ (hφD.trans (subset_univ D))
  have hleft : ∀ x, x ∉ D → u x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) = 0 := by
    intro x hx
    have hzero := weightedControlSpatialAdjointZeroOutside U γ ε φ hφ x
      (fun hs => hx (hφD hs))
    simp [hzero]
  have hright : ∀ x, x ∉ D → r x * φ x = 0 := by
    intro x hx
    have hφx : φ x = 0 := by
      by_contra hne
      exact hx (hφD (subset_tsupport φ (Function.mem_support.mpr hne)))
    simp [hφx]
  rw [weightedControlIntegralRestrictEq hDmeas _ hleft,
    weightedControlIntegralRestrictEq hDmeas _ hright]
  simpa using hglobal

private theorem weightedControlENormTwoToRealSq {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {f : α → E}
    (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hpow := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num)
    hf.aestronglyMeasurable
  have hpow' : eLpNorm f 2 μ ^ (2 : ℝ) =
      ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
    convert hpow using 1 <;> norm_num
  have hlin : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ := by
    apply lintegral_congr
    intro x
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    congr 1
    rw [Real.rpow_two]
  have hENN : eLpNorm f 2 μ ^ (2 : ℝ) =
      ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
    rw [hpow', hlin]
    exact (ofReal_integral_eq_lintegral_ofReal (hf.integrable_norm_pow (by norm_num))
      (Eventually.of_forall fun _ => sq_nonneg _)).symm
  have h := congrArg ENNReal.toReal hENN
  rw [← ENNReal.toReal_rpow] at h
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae
    (Eventually.of_forall fun x => sq_nonneg ‖f x‖))] at h
  simpa only [ENNReal.toReal_ofReal (integral_nonneg_of_ae
    (Eventually.of_forall fun x => sq_nonneg ‖f x‖)), Real.rpow_two] using h

private theorem weightedControlMeanMinimizesSq {d : ℕ}
    (Q : Set (GKEK.Phase d)) (hQfinite : IsFiniteMeasure (volume.restrict Q))
    (hQpos : 0 < volume Q) (u : GKEK.Phase d → ℝ)
    (hu : MemLp u 2 (volume.restrict Q)) (c : ℝ) :
    ∫ x in Q, (u x - (volume Q).toReal⁻¹ * ∫ y in Q, u y ∂volume) ^ 2 ∂volume ≤
      ∫ x in Q, (u x - c) ^ 2 ∂volume := by
  let μ : Measure (GKEK.Phase d) := volume.restrict Q
  letI instWellsWeightedControlMeanFiniteMeasure : IsFiniteMeasure μ := hQfinite
  let avg : ℝ := (μ Set.univ).toReal⁻¹ * ∫ x, u x ∂μ
  have hmass : (μ Set.univ).toReal = (volume Q).toReal := by simp [μ]
  have hmasspos : 0 < (μ Set.univ).toReal := by
    rw [hmass]
    have hQtop : volume Q < (∞ : ℝ≥0∞) := by simpa using hQfinite.measure_univ_lt_top
    exact ENNReal.toReal_pos hQpos.ne' hQtop.ne
  have huInt : Integrable u μ := hu.integrable (by norm_num)
  have hmean : avg * (μ Set.univ).toReal = ∫ x, u x ∂μ := by
    dsimp [avg]
    field_simp
  have hconst (a : ℝ) : ∫ x, (fun _ : GKEK.Phase d => a) x ∂μ =
      a * (μ Set.univ).toReal := by
    rw [integral_const]
    simp [Measure.real, smul_eq_mul, mul_comm]
  have hcenterInt : Integrable (fun x => u x - avg) μ :=
    huInt.sub (integrable_const avg)
  have hcenterSq : Integrable (fun x => (u x - avg) ^ 2) μ :=
    (hu.sub (memLp_const avg)).integrable_sq
  have hdiffSq : Integrable (fun x => (u x - c) ^ 2) μ :=
    (hu.sub (memLp_const c)).integrable_sq
  have hmeanZero : ∫ x, (u x - avg) ∂μ = 0 := by
    rw [integral_sub huInt (integrable_const avg), hconst]
    rw [hmean]
    ring
  have hcross : Integrable (fun x => (2 * (avg - c)) * (u x - avg)) μ :=
    hcenterInt.const_mul _
  have hconstSq : Integrable (fun _ : GKEK.Phase d => (avg - c) ^ 2) μ :=
    integrable_const _
  have hexpand : ∫ x, (u x - c) ^ 2 ∂μ =
      (∫ x, (u x - avg) ^ 2 ∂μ) +
        (∫ x, (2 * (avg - c)) * (u x - avg) ∂μ) +
        (∫ x, (fun _ : GKEK.Phase d => (avg - c) ^ 2) x ∂μ) := by
    calc
      ∫ x, (u x - c) ^ 2 ∂μ =
          ∫ x, ((u x - avg) ^ 2 +
            ((2 * (avg - c)) * (u x - avg) + (avg - c) ^ 2)) ∂μ := by
              apply integral_congr_ae
              filter_upwards with x
              ring
      _ = (∫ x, (u x - avg) ^ 2 ∂μ) +
          ∫ x, ((2 * (avg - c)) * (u x - avg) + (avg - c) ^ 2) ∂μ :=
            integral_add hcenterSq (hcross.add hconstSq)
      _ = (∫ x, (u x - avg) ^ 2 ∂μ) +
          (∫ x, (2 * (avg - c)) * (u x - avg) ∂μ) +
          (∫ x, (fun _ : GKEK.Phase d => (avg - c) ^ 2) x ∂μ) := by
            rw [integral_add hcross hconstSq]
            ring
  have hcrosszero : ∫ x, (2 * (avg - c)) * (u x - avg) ∂μ = 0 := by
    rw [integral_const_mul, hmeanZero]
    ring
  have hlast : 0 ≤ ∫ x, (fun _ : GKEK.Phase d => (avg - c) ^ 2) x ∂μ := by
    rw [integral_const]
    positivity
  have hmin : ∫ x, (u x - avg) ^ 2 ∂μ ≤ ∫ x, (u x - c) ^ 2 ∂μ := by
    rw [hexpand, hcrosszero]
    linarith
  simpa [μ, avg, hmass] using hmin

/-! The main result is stated with all of the chain geometry fixed before the Gibbs parameter.
The source and dependency references are recorded in the export docstring. -/

set_option linter.unusedVariables false in
set_option maxHeartbeats 800000 in
-- The frozen target repeats the cube family through several dependent binders, so declaration
-- elaboration needs a larger budget than the proof body itself.
/-- Unweighted oscillation on every fixed cube in the weighted-control chains (the cube oscillation
step in the proof of Proposition (prop:weighted-control)). -/
theorem weighted_control_cube_oscillation {d N : ℕ} (hd : 0 < d)
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (q_a q_b : GKEK.Pos d) (hStanding : GKEK.Standing U q_a q_b)
    (γ lam R η : ℝ) (hγ : 0 < γ) (hη : 0 < η)
    (hlam : max (U q_a) (U q_b) < lam ∧
      lam < GKEK.Raw.commHeight U (GKEK.Phase.mk q_a 0) (GKEK.Phase.mk q_b 0))
    (hR : max (U q_a) (U q_b) < R)
    (A B : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (r_a r_b : ℝ) (hra : 0 < r_a) (hrb : 0 < r_b)
    (hAball : Metric.ball (GKEK.Phase.mk q_a 0) r_a ⊆ A.1)
    (hBball : Metric.ball (GKEK.Phase.mk q_b 0) r_b ⊆ B.1)
    (hAwell : A.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_a 0))
    (hBwell : B.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_b 0))
    (coverCenters : Fin N → GKEK.Phase d)
    (radiiQ radiiP pathRadii : Fin N → ℝ)
    (hr : ∀ j, 0 < radiiQ j ∧ 0 < radiiP j ∧ 0 < pathRadii j)
    (lengths : Fin N → ℕ)
    (chainCenters : ∀ j, Fin (lengths j + 1) → GKEK.Phase d)
    (forceBound : ℝ) (hforceBound : 0 ≤ forceBound) :
    let I := fun j : Fin N => Option (Fin (lengths j + 1))
    let center : (j : Fin N) → I j → GKEK.Phase d :=
      fun j k => k.elim (coverCenters j) (chainCenters j)
    let rq : (j : Fin N) → I j → ℝ := fun j k => k.elim (radiiQ j) (fun _ => pathRadii j)
    let rp : (j : Fin N) → I j → ℝ := fun j k => k.elim (radiiP j) (fun _ => pathRadii j)
    let Qq : (j : Fin N) → I j → Set (GKEK.Pos d) :=
      fun j k => {q | ∀ a : Fin d, |q a - (center j k).q a| < rq j k}
    let Q : (j : Fin N) → I j → Set (GKEK.Phase d) :=
      fun j k => GKEK.Internal.Wells.phaseProductCube (center j k) (rq j k) (rp j k)
    (∀ j k, ∀ᵐ q ∂(volume.restrict (Qq j k)),
      ‖gradient U q‖ ≤ forceBound) →
    ∃ Cη : ℝ, 0 ≤ Cη ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (u r : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d),
        MemLp u 2 (GKEK.gibbs U ε) → MemLp G 2 (GKEK.gibbs U ε) →
        MemLp r 2 (GKEK.gibbs U ε) →
        GKEK.HasWeakMomentumGradientOn Set.univ u G →
        GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε u r →
        ∀ j k, MemLp u 2 (volume.restrict (Q j k)) ∧
          MemLp G 2 (volume.restrict (Q j k)) ∧
          MemLp r 2 (volume.restrict (Q j k)) ∧
          (∫ x in Q j k,
            (u x - (volume (Q j k)).toReal⁻¹ * ∫ y in Q j k, u y ∂volume) ^ 2 ∂volume ≤
            Cη * ∫ x in Q j k, (‖G x‖ ^ 2 + r x ^ 2) ∂volume) := by
  classical
  dsimp only
  intro hforce
  let I : Fin N → Type := fun j => Option (Fin (lengths j + 1))
  let center : (j : Fin N) → I j → GKEK.Phase d :=
    fun j k => k.elim (coverCenters j) (chainCenters j)
  let rq : (j : Fin N) → I j → ℝ := fun j k => k.elim (radiiQ j) (fun _ => pathRadii j)
  let rp : (j : Fin N) → I j → ℝ := fun j k => k.elim (radiiP j) (fun _ => pathRadii j)
  let Qq : (j : Fin N) → I j → Set (GKEK.Pos d) :=
    fun j k => {q | ∀ a : Fin d, |q a - (center j k).q a| < rq j k}
  let Q : (j : Fin N) → I j → Set (GKEK.Phase d) :=
    fun j k => GKEK.Internal.Wells.phaseProductCube (center j k) (rq j k) (rp j k)
  have hradii : ∀ j k, 0 < rq j k ∧ 0 < rp j k := by
    intro j k
    cases k with
    | none => simpa [rq, rp] using And.intro (hr j).1 (hr j).2.1
    | some k => exact ⟨(hr j).2.2, (hr j).2.2⟩
  let hmomentSpec : ∀ j k, ∃ Cq : ℝ, 0 ≤ Cq ∧
      ∀ (U' : GKEK.Pos d → ℝ) (hU'lip : LocallyLipschitz U')
        (hU'grad : ∀ᵐ q ∂(volume.restrict (Qq j k)), ‖gradient U' q‖ ≤ forceBound)
        (ε' : ℝ), 0 < ε' → ε' ≤ 1 →
        ∀ (u' : GKEK.Phase d → ℝ) (G' : GKEK.Phase d → GKEK.Pos d)
          (r' : GKEK.Phase d → ℝ),
          MemLp u' 2 (volume.restrict (Q j k)) →
          MemLp G' 2 (volume.restrict (Q j k)) →
          GKEK.HasWeakMomentumGradientOn (Q j k) u' G' →
          MemLp r' 2 (volume.restrict (Q j k)) →
          GKEK.WeakNegativeGeneratorEquationOn .forward (Q j k) U' γ ε' u' r' →
          ∃ c : ℝ, (eLpNorm (fun x => u' x - c) 2 (volume.restrict (Q j k))).toReal ≤
            Cq * ((eLpNorm G' 2 (volume.restrict (Q j k))).toReal +
              (eLpNorm r' 2 (volume.restrict (Q j k))).toReal) := by
    intro j k
    exact GKEK.Internal.Wells.local_moment hd (center j k) (rq j k) (rp j k)
      γ forceBound (hradii j k).1 (hradii j k).2 hγ hforceBound
  let Cq : (j : Fin N) → I j → ℝ := fun j k => Classical.choose (hmomentSpec j k)
  have hCq : ∀ j k, 0 ≤ Cq j k := by
    intro j k
    exact (Classical.choose_spec (hmomentSpec j k)).1
  let Cη : ℝ := ∑ j : Fin N, ∑ k : I j, 2 * (Cq j k) ^ 2
  have hCη : 0 ≤ Cη := by
    dsimp [Cη]
    apply Finset.sum_nonneg
    intro j hj
    apply Finset.sum_nonneg
    intro k hk
    positivity [hCq j k]
  have hCqLe : ∀ j k, 2 * (Cq j k) ^ 2 ≤ Cη := by
    intro j k
    dsimp [Cη]
    calc
      2 * (Cq j k) ^ 2 ≤ ∑ k' : I j, 2 * (Cq j k') ^ 2 :=
        Finset.single_le_sum (s := Finset.univ)
          (f := fun k' : I j => 2 * (Cq j k') ^ 2)
          (fun k' _ => by positivity [hCq j k']) (Finset.mem_univ k)
      _ ≤ ∑ j' : Fin N, ∑ k' : I j', 2 * (Cq j' k') ^ 2 :=
        Finset.single_le_sum (s := Finset.univ)
          (f := fun j' : Fin N => ∑ k' : I j', 2 * (Cq j' k') ^ 2)
          (fun j' _ => Finset.sum_nonneg fun k' _ => by positivity [hCq j' k'])
          (Finset.mem_univ j)
  refine ⟨Cη, hCη, ?_⟩
  intro ε hε hεle u r G hu hG hr hweak hEq j k
  let Qjk : Set (GKEK.Phase d) := Q j k
  have hQopen : IsOpen Qjk := by
    dsimp [Qjk, Q]
    exact weightedControlPhaseCubeOpen (center j k) (rq j k) (rp j k)
  have hQmeas : MeasurableSet Qjk := hQopen.measurableSet
  have hQnonempty : Qjk.Nonempty := by
    refine ⟨center j k, ?_⟩
    rw [GKEK.Internal.Wells.mem_phaseProductCube]
    exact ⟨fun i => by simpa using (hradii j k).1,
      fun i => by simpa using (hradii j k).2⟩
  have hQcompact : IsCompact (closure Qjk) := by
    dsimp [Qjk, Q]
    exact weightedControlPhaseCubeClosureCompact (center j k) (rq j k) (rp j k)
  have hQfinite : IsFiniteMeasure (volume.restrict Qjk) := by
    apply isFiniteMeasure_restrict.mpr
    apply ne_of_lt
    exact lt_of_le_of_lt (measure_mono subset_closure) hQcompact.measure_lt_top
  have hQpos : 0 < volume Qjk := hQopen.measure_pos volume hQnonempty
  obtain ⟨m, hm, hρ⟩ := weightedControlGibbsDensityHasPositiveMinimum
    U ε hU_lip Qjk hQcompact hQnonempty
  obtain ⟨cμ, hcμ, hmeasure⟩ := weightedControlLebesgueMeasureLeGibbs
    U ε m hm Qjk hQmeas hρ
  have huQ : MemLp u 2 (volume.restrict Qjk) :=
    weightedControlMemLpLebesgueFromGibbs U ε Qjk cμ hcμ hmeasure u hu
  have hGQ : MemLp G 2 (volume.restrict Qjk) :=
    weightedControlMemLpLebesgueFromGibbs U ε Qjk cμ hcμ hmeasure G hG
  have hrQ : MemLp r 2 (volume.restrict Qjk) :=
    weightedControlMemLpLebesgueFromGibbs U ε Qjk cμ hcμ hmeasure r hr
  have hQqmeas : MeasurableSet (Qq j k) := by
    have hposcube : IsOpen (Qq j k) := by
      dsimp [Qq]
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt
        (continuous_abs.comp ((weightedControlCoordinateContinuous i).sub continuous_const))
        continuous_const
    exact hposcube.measurableSet
  have hforcejk := hforce j k
  have hweakQ := weightedControlRestrictWeakMomentumGradient Qjk hQopen hQmeas
    u G huQ hGQ hweak
  have hEqQ := weightedControlRestrictWeakEquation Qjk hQopen hQmeas U γ ε u r hEq
  have hlocalMoment := (Classical.choose_spec (hmomentSpec j k)).2
  obtain ⟨c, hmomentBound⟩ :=
    hlocalMoment U hU_lip hforcejk ε hε hεle u G r huQ hGQ hweakQ hrQ hEqQ
  have hdiffmem : MemLp (fun x => u x - c) 2 (volume.restrict Qjk) :=
    huQ.sub (memLp_const c)
  have hgnormmem : MemLp (fun x => ‖G x‖) 2 (volume.restrict Qjk) := hGQ.norm
  have hmeanBound := weightedControlMeanMinimizesSq Qjk hQfinite hQpos u huQ c
  have hmomentSq :
      ∫ x in Qjk, (u x - (volume Qjk).toReal⁻¹ * ∫ y in Qjk, u y ∂volume) ^ 2 ∂volume ≤
        (eLpNorm (fun x => u x - c) 2 (volume.restrict Qjk)).toReal ^ 2 := by
    calc
      ∫ x in Qjk, (u x - (volume Qjk).toReal⁻¹ * ∫ y in Qjk, u y ∂volume) ^ 2 ∂volume ≤
          ∫ x in Qjk, (u x - c) ^ 2 ∂volume := hmeanBound
      _ = (eLpNorm (fun x => u x - c) 2 (volume.restrict Qjk)).toReal ^ 2 := by
        symm
        simpa [Real.norm_eq_abs, sq_abs] using
          (weightedControlENormTwoToRealSq hdiffmem)
  have hgradSq :
      (eLpNorm G 2 (volume.restrict Qjk)).toReal ^ 2 =
        ∫ x in Qjk, ‖G x‖ ^ 2 ∂volume := by
    simpa using weightedControlENormTwoToRealSq hGQ
  have hrSq :
      (eLpNorm r 2 (volume.restrict Qjk)).toReal ^ 2 =
        ∫ x in Qjk, r x ^ 2 ∂volume := by
    simpa [Real.norm_eq_abs, sq_abs] using weightedControlENormTwoToRealSq hrQ
  have hnormNonnegG : 0 ≤ (eLpNorm G 2 (volume.restrict Qjk)).toReal := ENNReal.toReal_nonneg
  have hnormNonnegR : 0 ≤ (eLpNorm r 2 (volume.restrict Qjk)).toReal := ENNReal.toReal_nonneg
  have hmomentFinal :
      ∫ x in Qjk, (u x - (volume Qjk).toReal⁻¹ * ∫ y in Qjk, u y ∂volume) ^ 2 ∂volume ≤
        (2 * (Cq j k) ^ 2) *
          (∫ x in Qjk, ‖G x‖ ^ 2 ∂volume + ∫ x in Qjk, r x ^ 2 ∂volume) := by
    calc
      _ ≤ (eLpNorm (fun x => u x - c) 2 (volume.restrict Qjk)).toReal ^ 2 := hmomentSq
      _ ≤ (Cq j k * ((eLpNorm G 2 (volume.restrict Qjk)).toReal +
            (eLpNorm r 2 (volume.restrict Qjk)).toReal)) ^ 2 := by
          apply (sq_le_sq₀ (a := (eLpNorm (fun x => u x - c)
              2 (volume.restrict Qjk)).toReal)
            (b := Cq j k * ((eLpNorm G 2 (volume.restrict Qjk)).toReal +
              (eLpNorm r 2 (volume.restrict Qjk)).toReal))
            ENNReal.toReal_nonneg
            (mul_nonneg (hCq j k)
              (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))).2
          exact hmomentBound
      _ ≤ (2 * (Cq j k) ^ 2) *
          ((eLpNorm G 2 (volume.restrict Qjk)).toReal ^ 2 +
            (eLpNorm r 2 (volume.restrict Qjk)).toReal ^ 2) := by
          nlinarith [sq_nonneg ((eLpNorm G 2 (volume.restrict Qjk)).toReal -
            (eLpNorm r 2 (volume.restrict Qjk)).toReal)]
      _ = (2 * (Cq j k) ^ 2) *
          (∫ x in Qjk, ‖G x‖ ^ 2 ∂volume + ∫ x in Qjk, r x ^ 2 ∂volume) := by
          rw [hgradSq, hrSq]
  refine ⟨huQ, hGQ, hrQ, ?_⟩
  calc
    ∫ x in Q j k,
        (u x - (volume (Q j k)).toReal⁻¹ * ∫ y in Q j k, u y ∂volume) ^ 2 ∂volume =
      ∫ x in Qjk,
        (u x - (volume Qjk).toReal⁻¹ * ∫ y in Qjk, u y ∂volume) ^ 2 ∂volume := by
          rfl
    _ ≤ (2 * (Cq j k) ^ 2) *
        (∫ x in Qjk, ‖G x‖ ^ 2 ∂volume + ∫ x in Qjk, r x ^ 2 ∂volume) := hmomentFinal
    _ ≤ Cη * ∫ x in Qjk, (‖G x‖ ^ 2 + r x ^ 2) ∂volume := by
      have hsum : 0 ≤ ∫ x in Qjk, ‖G x‖ ^ 2 ∂volume + ∫ x in Qjk, r x ^ 2 ∂volume := by
        positivity
      have hcoeff := hCqLe j k
      calc
        _ ≤ Cη * (∫ x in Qjk, ‖G x‖ ^ 2 ∂volume + ∫ x in Qjk, r x ^ 2 ∂volume) :=
          mul_le_mul_of_nonneg_right hcoeff hsum
        _ = Cη * ∫ x in Qjk, (‖G x‖ ^ 2 + r x ^ 2) ∂volume := by
          congr 1
          rw [integral_add (hGQ.integrable_norm_pow (by norm_num))
            (hrQ.integrable_sq)]

end GKEK.Internal.Wells

end
