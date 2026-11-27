/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs
public import GeometricKineticEK.Helper.Wells.ItemThermalProjection
public import GeometricKineticEK.Helper.Wells.LemThermalRescaling
public import GeometricKineticEK.Helper.Wells.EqThermalRescaled
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessContinuity
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessGeometricMean
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessStationaryWeakClass
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRule
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessCenteredSubsolutions.UnitNeighborhood
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessCenteredSubsolutions.ThermalEquation
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessCenteredSubsolutions.AffineEquation
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessCenteredSubsolutions.PositivePartEquation
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessCenteredSubsolutions.RestrictFlux
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessCenteredSubsolutions.CylinderTruncations
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessCenteredSubsolutions.NormalizerIntegrability

/-! # Centered parabolic truncations of the normalized Poisson solution -/

@[expose] public section

open MeasureTheory Set Topology
open scoped ENNReal

namespace GKEK.Internal.Wells

private def poissonCenteredSubsolutionsLargeBox {d : ℕ} :
    Set (ℝ × GKEK.Phase d) :=
  {z | -4 < z.1 ∧ z.1 < 1 / 4 ∧ ‖z.2.q‖ < 9 ∧ ‖z.2.p‖ < 3}

private theorem poissonCenteredSubsolutionsLargeBox_open {d : ℕ} :
    IsOpen (poissonCenteredSubsolutionsLargeBox (d := d)) := by
  dsimp [poissonCenteredSubsolutionsLargeBox]
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.q‖) := by
    fun_prop [GKEK.Phase.q]
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.p‖) := by
    fun_prop [GKEK.Phase.p]
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt hq continuous_const).inter (isOpen_lt hp continuous_const)))

private theorem poissonCenteredSubsolutionsLargeBox_bounded {d : ℕ} :
    Bornology.IsBounded (poissonCenteredSubsolutionsLargeBox (d := d)) := by
  have hsub : poissonCenteredSubsolutionsLargeBox (d := d) ⊆
      Metric.closedBall (0 : ℝ × GKEK.Phase d) 12 := by
    intro z hz
    change dist z 0 ≤ 12
    rw [dist_zero_right, Prod.norm_mk]
    have ht : ‖z.1‖ ≤ 4 := by
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · change -4 ≤ z.1
        linarith [hz.1]
      · change z.1 ≤ 4
        linarith [hz.2.1]
    have hx : ‖z.2‖ ≤ 12 := by
      calc
        ‖z.2‖ = ‖GKEK.Phase.mk z.2.q 0 + GKEK.Phase.mk 0 z.2.p‖ := by
          congr 1
          calc
            z.2 = GKEK.Phase.mk z.2.q z.2.p := by
              apply WithLp.ofLp_injective 2
              change WithLp.ofLp z.2 =
                ((WithLp.ofLp z.2).1, (WithLp.ofLp z.2).2)
              exact (Prod.eta _).symm
            _ = GKEK.Phase.mk z.2.q 0 + GKEK.Phase.mk 0 z.2.p := by
              apply WithLp.ofLp_injective 2
              simp only [GKEK.Phase.mk, WithLp.ofLp_add, WithLp.ofLp_toLp]
              exact Prod.ext (by simp) (by simp)
        _ ≤ ‖GKEK.Phase.mk z.2.q 0‖ + ‖GKEK.Phase.mk 0 z.2.p‖ := norm_add_le _ _
        _ = ‖z.2.q‖ + ‖z.2.p‖ := by
          simp [GKEK.Phase.mk, WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]
        _ ≤ 12 := by
          have hq := hz.2.2.1
          have hp := hz.2.2.2
          linarith
    exact max_le (ht.trans (by norm_num)) hx
  exact Metric.isBounded_closedBall.subset hsub

private theorem poissonCenteredSubsolutionsLargeBox_timeMeasure_le {d : ℕ} :
    volume (Prod.fst '' poissonCenteredSubsolutionsLargeBox (d := d)) ≤
      ENNReal.ofReal 5 := by
  have himage : Prod.fst '' poissonCenteredSubsolutionsLargeBox (d := d) ⊆
      Set.Ioo (-4 : ℝ) (1 / 4) := by
    rintro t ⟨z, hz, rfl⟩
    exact ⟨hz.1, hz.2.1⟩
  calc
    volume (Prod.fst '' poissonCenteredSubsolutionsLargeBox (d := d)) ≤
        volume (Set.Ioo (-4 : ℝ) (1 / 4)) := measure_mono himage
    _ ≤ ENNReal.ofReal 5 := by
      rw [Real.volume_Ioo]
      norm_num

private theorem poissonCenteredSubsolutionsClosedCylinder_subset_largeBox {d : ℕ} :
    GKEK.kineticCylinder 1 (by norm_num) (1 / 8, (0 : GKEK.Phase d)) ⊆
      poissonCenteredSubsolutionsLargeBox (d := d) := by
  intro z hz
  change 1 / 8 - (1 : ℝ) ^ 2 < z.1 ∧ z.1 ≤ 1 / 8 ∧
      ‖z.2.q - 0 - (z.1 - 1 / 8) • (0 : GKEK.Phase d).p‖ < (1 : ℝ) ^ 3 ∧
      ‖z.2.p - (0 : GKEK.Phase d).p‖ < 1 at hz
  change -4 < z.1 ∧ z.1 < 1 / 4 ∧ ‖z.2.q‖ < 9 ∧ ‖z.2.p‖ < 3
  rcases hz with ⟨htlo, hthi, hq, hp⟩
  have hq' : ‖z.2.q‖ < 1 := by simpa [GKEK.Phase.q, GKEK.Phase.p] using hq
  have hp' : ‖z.2.p‖ < 1 := by simpa [GKEK.Phase.q, GKEK.Phase.p] using hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith

private theorem poissonCenteredSubsolutionsClosedCylinder_measurableSet {d : ℕ} :
    MeasurableSet
      (GKEK.kineticCylinder 1 (by norm_num) (1 / 8, (0 : GKEK.Phase d))) := by
  dsimp [GKEK.kineticCylinder]
  have hset :
      {z : ℝ × GKEK.Phase d | 1 / 8 - (1 : ℝ) ^ 2 < z.1 ∧ z.1 ≤ 1 / 8 ∧
        ‖z.2.q - GKEK.Phase.q 0 - (z.1 - 1 / 8) • GKEK.Phase.p 0‖ < (1 : ℝ) ^ 3 ∧
        ‖z.2.p - GKEK.Phase.p 0‖ < 1} =
      {z | 1 / 8 - (1 : ℝ) ^ 2 < z.1} ∩
        ({z | z.1 ≤ 1 / 8} ∩
          ({z | ‖z.2.q - GKEK.Phase.q 0 -
              (z.1 - 1 / 8) • GKEK.Phase.p 0‖ < (1 : ℝ) ^ 3} ∩
            {z | ‖z.2.p - GKEK.Phase.p 0‖ < 1})) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  rw [hset]
  have hq : Continuous (fun z : ℝ × GKEK.Phase d =>
      ‖z.2.q - GKEK.Phase.q 0 - (z.1 - 1 / 8) • GKEK.Phase.p 0‖) := by
    fun_prop [GKEK.Phase.q, GKEK.Phase.p]
  have hp : Continuous (fun z : ℝ × GKEK.Phase d =>
      ‖z.2.p - GKEK.Phase.p 0‖) := by
    fun_prop [GKEK.Phase.p]
  exact (measurableSet_lt measurable_const continuous_fst.measurable).inter
    ((measurableSet_le continuous_fst.measurable measurable_const).inter
      ((measurableSet_lt hq.measurable measurable_const).inter
        (measurableSet_lt hp.measurable measurable_const)))

private theorem poissonCenteredSubsolutions_memLp_congr {α β : Type*}
    [MeasurableSpace α] [NormedAddCommGroup β] [NormedSpace ℝ β]
    {μ : Measure α} {K : Set α} {u v : α → β}
    (hu : MemLp u (2 : ℝ≥0∞) (μ.restrict K))
    (huv : u =ᵐ[μ.restrict K] v) :
    MemLp v (2 : ℝ≥0∞) (μ.restrict K) :=
  (memLp_congr_ae huv).1 hu

private theorem poissonCenteredSubsolutions_momentumSobolev_congr {d : ℕ}
    {D : Set (GKEK.Phase d)} {u v : GKEK.Phase d → ℝ}
    (hu : GKEK.MomentumSobolevOn D u)
    (huv : u =ᵐ[volume.restrict D] v) :
    GKEK.MomentumSobolevOn D v := by
  rcases hu with ⟨G, hG⟩
  dsimp [GKEK.HasWeakMomentumGradientOn] at hG ⊢
  rcases hG with ⟨hD, hGsm, huLoc, hGLoc, hweak⟩
  refine ⟨G, hD, hGsm, ?_, hGLoc, ?_⟩
  · intro K hK hKD
    have huvK : u =ᵐ[volume.restrict K] v :=
      huv.filter_mono (ae_mono (Measure.restrict_mono hKD le_rfl))
    exact poissonCenteredSubsolutions_memLp_congr (huLoc K hK hKD) huvK
  · intro φ hφ hφD i
    have hmul : (fun x => v x * GKEK.phaseMomentumPartial φ i x) =ᵐ[
        volume.restrict D] fun x => u x * GKEK.phaseMomentumPartial φ i x := by
      filter_upwards [huv] with x hx
      simp [hx]
    rw [integral_congr_ae hmul]
    exact hweak φ hφ hφD i

private theorem poissonCenteredSubsolutions_weakEquation_congr {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (D : Set (GKEK.Phase d))
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (u v h : GKEK.Phase d → ℝ)
    (hu : GKEK.WeakNegativeGeneratorEquationOn direction D U γ ε u h)
    (huv : u =ᵐ[volume.restrict D] v) :
    GKEK.WeakNegativeGeneratorEquationOn direction D U γ ε v h := by
  rcases hu with ⟨hD, huLI, hhLI, hweak⟩
  refine ⟨hD, huLI.congr huv, hhLI, ?_⟩
  intro φ hφ hφD
  have hmul : (fun x => v x *
      (-GKEK.phaseLebesgueAdjointFor direction U γ ε φ x)) =ᵐ[
        volume.restrict D] fun x => u x *
          (-GKEK.phaseLebesgueAdjointFor direction U γ ε φ x) := by
    filter_upwards [huv] with x hx
    simp [hx]
  rw [integral_congr_ae hmul]
  exact hweak φ hφ hφD

private theorem poissonCenteredSubsolutions_localPoisson_congr {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (D : Set (GKEK.Phase d))
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (u v h : GKEK.Phase d → ℝ)
    (huSob : GKEK.MomentumSobolevOn D u)
    (huEq : GKEK.WeakNegativeGeneratorEquationOn direction D U γ ε u h)
    (huv : u =ᵐ[volume.restrict D] v) :
    GKEK.MomentumSobolevOn D v ∧
      GKEK.WeakNegativeGeneratorEquationOn direction D U γ ε v h :=
  ⟨poissonCenteredSubsolutions_momentumSobolev_congr huSob huv,
    poissonCenteredSubsolutions_weakEquation_congr direction D U γ ε u v h huEq huv⟩

private theorem poissonCenteredSubsolutions_continuousRepresentative_localPoisson
    {d : ℕ}
    (D : Set (GKEK.Phase d)) (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (T T' : GKEK.Phase d → ℝ) (hT : GKEK.IsLocalPoissonSolution D U γ ε T)
    (hT'T : T' =ᵐ[volume.restrict D] T) :
    GKEK.MomentumSobolevOn D T' ∧
      GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε T' (fun _ => 1) := by
  have h := poissonCenteredSubsolutions_localPoisson_congr .forward D U γ ε T T'
    (fun _ => 1) hT.1 hT.2 hT'T.symm
  exact h

/-- **The centered subsolutions step in the proof of Theorem (thm:poisson-flatness).** Choose one
temperature threshold and drift bound, and keep the entire closed unit cylinder inside the phase
projection of the same larger thermal box, uniformly over centers in `closure V`. -/
theorem poisson_flatness_centered_subsolutions_geometry {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (γ : ℝ) (hγ : 0 < γ) (V V' : Set (GKEK.Phase d))
    (hV'_bounded : Bornology.IsBounded V') (hV'_open : IsOpen V')
    (hVclosure : closure V ⊆ V') :
    ∃ Bstar : ℝ, 0 ≤ Bstar ∧ ∃ ε₀ : ℝ, ∃ hε₀ : 0 < ε₀,
      ∃ hε₀le : ε₀ ≤ 1,
      ∀ ε : ℝ, ∀ hε : 0 < ε, ∀ hεsmall : ε < ε₀,
        ∀ xbar ∈ closure V,
        let Φ := GKEK.Internal.Wells.thermalRescaling xbar (-1) ε
          (Or.inr rfl) hε (le_trans (le_of_lt hεsmall) hε₀le)
        (∀ z ∈ GKEK.kineticCylinder 1 (by norm_num)
          (1 / 8, (0 : GKEK.Phase d)), (Φ z).2 ∈ V') ∧
        (∀ᵐ z ∂(volume.restrict (GKEK.kineticCylinder 1 (by norm_num)
          (1 / 8, (0 : GKEK.Phase d)))),
          ‖-gradient U (Φ z).2.q - γ • (Φ z).2.p‖ ≤ Bstar) := by
  let K : Set (GKEK.Phase d) := closure V
  have hK : IsCompact K := by
    apply (Metric.isCompact_iff_isClosed_bounded).2
    exact ⟨isClosed_closure, hV'_bounded.subset hVclosure⟩
  have hKD : K ⊆ V' := by
    exact hVclosure
  obtain ⟨K', hK'compact, hK'V', ε₀, hε₀, hε₀le, Bstar, hBstar, hthermal⟩ :=
    GKEK.Internal.Wells.thermal_rescaled_geometry U hU_lip γ hγ K V' hK hKD
      hV'_open (poissonCenteredSubsolutionsLargeBox (d := d))
      poissonCenteredSubsolutionsLargeBox_open poissonCenteredSubsolutionsLargeBox_bounded
      5 (by norm_num) poissonCenteredSubsolutionsLargeBox_timeMeasure_le
  refine ⟨Bstar, hBstar, ε₀, hε₀, hε₀le, ?_⟩
  intro ε hε hεsmall xbar hxbar
  have hεsmall' : ε ≤ ε₀ := le_of_lt hεsmall
  have hgeom := hthermal xbar hxbar (-1) (Or.inr rfl) ε hε hεsmall'
  have hpoint : ∀ z ∈ GKEK.kineticCylinder 1 (by norm_num)
      (1 / 8, (0 : GKEK.Phase d)),
      (GKEK.Internal.Wells.thermalRescaling xbar (-1) ε (Or.inr rfl) hε
        (le_trans hεsmall' hε₀le) z).2 ∈ V' := by
    intro z hz
    exact hK'V' ((hgeom z (poissonCenteredSubsolutionsClosedCylinder_subset_largeBox hz)).1)
  have hboundPoint : ∀ z ∈ GKEK.kineticCylinder 1 (by norm_num)
      (1 / 8, (0 : GKEK.Phase d)),
      ‖-gradient U (GKEK.Internal.Wells.thermalRescaling xbar (-1) ε
        (Or.inr rfl) hε (le_trans hεsmall' hε₀le) z).2.q -
        γ • (GKEK.Internal.Wells.thermalRescaling xbar (-1) ε
        (Or.inr rfl) hε (le_trans hεsmall' hε₀le) z).2.p‖ ≤ Bstar := by
    intro z hz
    have hh := (hgeom z (poissonCenteredSubsolutionsClosedCylinder_subset_largeBox hz)).2
    simpa using hh
  constructor
  · simpa using hpoint
  · filter_upwards [ae_restrict_mem
      poissonCenteredSubsolutionsClosedCylinder_measurableSet] with z hz
    exact hboundPoint z hz

/-- **The centered subsolutions step in the proof of Theorem (thm:poisson-flatness).** Choose the
continuous representative and promote its almost-everywhere nonnegativity to pointwise nonnegativity
on the open domain. -/
theorem poisson_flatness_centered_subsolutions_continuous_nonneg {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (D : Set (GKEK.Phase d)) (hD_open : IsOpen D)
    (T : GKEK.Phase d → ℝ) (hT : GKEK.IsLocalPoissonSolution D U γ ε T)
    (hT_nonneg : ∀ᵐ x ∂(volume.restrict D), 0 ≤ T x) :
    ∃ T' : GKEK.Phase d → ℝ,
      ContinuousOn T' D ∧ (∀ᵐ x ∂(volume.restrict D), T' x = T x) ∧
      (∀ x ∈ D, 0 ≤ T' x) ∧
      ∀ K, IsCompact K → K ⊆ D → Bornology.IsBounded (T' '' K) := by
  obtain ⟨T', hT'continuous, hT'ae, hT'bounded⟩ :=
    GKEK.Internal.Wells.poisson_flatness_continuity U hU_lip γ ε hγ hε D T hT
  have hTnonnegGlobal : ∀ᵐ x ∂volume, x ∈ D → 0 ≤ T x :=
    (ae_restrict_iff' hD_open.measurableSet).mp hT_nonneg
  have hTaeGlobal : ∀ᵐ x ∂volume, x ∈ D → T' x = T x :=
    (ae_restrict_iff' hD_open.measurableSet).mp hT'ae
  have hT'nonneg : ∀ x ∈ D, 0 ≤ T' x := by
    intro x hx
    by_contra hnot
    have hnegative : T' x < 0 := lt_of_not_ge hnot
    have hcontAt : ContinuousAt T' x :=
      hT'continuous.continuousAt (hD_open.mem_nhds hx)
    have hnegativeNhds : {y | T' y < 0} ∈ 𝓝 x :=
      hcontAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hnegative)
    have hbothNhds : D ∩ {y | T' y < 0} ∈ 𝓝 x :=
      Filter.inter_mem (hD_open.mem_nhds hx) hnegativeNhds
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hbothNhds
    have hballD : Metric.ball x r ⊆ D := fun y hy => (hball hy).1
    have hballnegative : ∀ y ∈ Metric.ball x r, T' y < 0 :=
      fun y hy => (hball hy).2
    have hnonnegBall : ∀ᵐ y ∂(volume.restrict (Metric.ball x r)),
        0 ≤ T' y := by
      apply (ae_restrict_iff' measurableSet_ball).2
      filter_upwards [hTnonnegGlobal, hTaeGlobal] with y hy hEq
      intro hyball
      have hyD := hballD hyball
      rw [hEq hyD]
      exact hy hyD
    have hfalse : ∀ᵐ y ∂(volume.restrict (Metric.ball x r)), False := by
      filter_upwards [hnonnegBall, ae_restrict_mem measurableSet_ball] with y hy hyball
      exact (not_le_of_gt (hballnegative y hyball)) hy
    have hballZero : volume (Metric.ball x r) = 0 := by
      have hzero : (volume.restrict (Metric.ball x r)) Set.univ = 0 := by
        have h := hfalse
        rw [ae_iff] at h
        simpa using h
      simpa [Measure.restrict_apply_univ] using hzero
    exact (ne_of_gt (Metric.measure_ball_pos volume x hr)) hballZero
  exact ⟨T', hT'continuous, hT'ae, hT'nonneg, hT'bounded⟩

private theorem poissonCenteredSubsolutions_normalizedRepresentative
    {d : ℕ} (hd : 0 < d) (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (D : Set (GKEK.Phase d)) (hD_open : IsOpen D)
    (T T' : GKEK.Phase d → ℝ) (hT : GKEK.IsLocalPoissonSolution D U γ ε T)
    (hT_nonneg : ∀ᵐ x ∂(volume.restrict D), 0 ≤ T x)
    (x₀ : GKEK.Phase d) (r_q r_p : ℝ) (hrq : 0 < r_q) (hrp : 0 < r_p)
    (hQcompact : IsCompact
      (closure (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p)))
    (hQsub : closure (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p) ⊆ D)
    (δ : ℝ) (hδ : 0 < δ) (hT'T : T' =ᵐ[volume.restrict D] T) :
    let Q := GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p
    let Mδ : ℝ := Real.exp ((volume Q).toReal⁻¹ *
      ∫ x in Q, Real.log (T x + δ) ∂volume)
    let fδ' : GKEK.Phase d → ℝ := fun x => (T' x + δ) / Mδ
    0 < Mδ ∧ (∀ᵐ x ∂(volume.restrict D), 0 ≤ fδ' x) ∧
      GKEK.MomentumSobolevOn D fδ' ∧
      GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε fδ'
        (fun _ => Mδ⁻¹) := by
  let Q : Set (GKEK.Phase d) := GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p
  let Mδ : ℝ := Real.exp ((volume Q).toReal⁻¹ *
    ∫ x in Q, Real.log (T x + δ) ∂volume)
  let fδ : GKEK.Phase d → ℝ := fun x => (T x + δ) / Mδ
  let fδ' : GKEK.Phase d → ℝ := fun x => (T' x + δ) / Mδ
  obtain ⟨_, _, hMpos, hnonneg, hfSob, hfEq⟩ :=
    GKEK.Internal.Wells.poisson_flatness_geometric_mean hd U hU_lip γ ε hγ hε
      D hD_open T hT hT_nonneg x₀ r_q r_p hrq hrp hQcompact hQsub δ hδ
  have hff' : fδ =ᵐ[volume.restrict D] fδ' := by
    filter_upwards [hT'T] with x hx
    simp [fδ, fδ', hx]
  have htrans := poissonCenteredSubsolutions_localPoisson_congr .forward D U γ ε
    fδ fδ' (fun _ => Mδ⁻¹) hfSob hfEq hff'
  have hnonneg' : ∀ᵐ x ∂(volume.restrict D), 0 ≤ fδ' x := by
    filter_upwards [hnonneg, hff'] with x hx hEq
    rw [← hEq]
    exact hx
  refine ⟨hMpos, hnonneg', htrans.1, htrans.2⟩

set_option linter.style.haveILetI false in
private theorem poissonCenteredSubsolutions_positiveDimension {d : ℕ}
    (D : Set (GKEK.Phase d))
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (T : GKEK.Phase d → ℝ) (hT : GKEK.IsLocalPoissonSolution D U γ ε T)
    (xQ : GKEK.Phase d) (Q : Set (GKEK.Phase d)) (r_q r_p : ℝ)
    (hQeq : Q = GKEK.Internal.Wells.phaseProductCube xQ r_q r_p)
    (hQsub : closure Q ⊆ D) : 0 < d := by
  by_contra hnot
  have hd0 : d = 0 := Nat.eq_zero_of_not_pos hnot
  subst d
  letI poissonCenteredSubsolutionsPos0Subsingleton : Subsingleton (GKEK.Pos 0) :=
    ⟨fun x y => by
      ext i
      exact Fin.elim0 i⟩
  letI poissonCenteredSubsolutionsPhase0Subsingleton :
      Subsingleton (GKEK.Phase 0) :=
    ⟨fun x y => by
      apply WithLp.ofLp_injective 2
      exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  have hxQ : xQ ∈ Q := by
    rw [hQeq]
    simp [GKEK.Internal.Wells.phaseProductCube]
  have hxD : xQ ∈ D := hQsub (subset_closure hxQ)
  have hDuniv : D = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    simpa only [Subsingleton.elim x xQ] using hxD
  have hphase0Finite : (Set.univ : Set (GKEK.Phase 0)).Finite := by
    have hEq : (Set.univ : Set (GKEK.Phase 0)) = {xQ} := by
      ext x
      simp [Subsingleton.elim x xQ]
    rw [hEq]
    exact Set.finite_singleton xQ
  have hDmeasureFinite : volume D < ⊤ := by
    rw [hDuniv]
    exact hphase0Finite.isCompact.measure_lt_top
  letI poissonCenteredSubsolutionsFiniteDomain :
      IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDmeasureFinite.ne
  have hφ : GKEK.IsPhaseTest (fun _ : GKEK.Phase 0 => (1 : ℝ)) := by
    constructor
    · fun_prop
    · change IsCompact (tsupport (fun _ : GKEK.Phase 0 => (1 : ℝ)))
      have htsupp : tsupport (fun _ : GKEK.Phase 0 => (1 : ℝ)) = Set.univ := by
        ext x
        simp [tsupport, Function.support]
      rw [htsupp]
      exact hphase0Finite.isCompact
  have hφD : tsupport (fun _ : GKEK.Phase 0 => (1 : ℝ)) ⊆ D := by
    rw [hDuniv]
    exact Set.subset_univ _
  rcases hT with ⟨_, hweak⟩
  rcases hweak with ⟨_, _, _, hweakTest⟩
  have hoperator : ∀ x : GKEK.Phase 0,
      GKEK.phaseLebesgueAdjointFor .forward U γ ε
        (fun _ : GKEK.Phase 0 => (1 : ℝ)) x = 0 := by
    intro x
    have hxP : x.p = 0 := Subsingleton.elim _ _
    have hgradU : gradient U x.q = 0 := Subsingleton.elim _ _
    have hgradQ : GKEK.gradQ (fun z => (fun _ : GKEK.Phase 0 => (1 : ℝ)) z.2)
        (0, x) = 0 := Subsingleton.elim _ _
    have hgradP : GKEK.gradP (fun z => (fun _ : GKEK.Phase 0 => (1 : ℝ)) z.2)
        (0, x) = 0 := Subsingleton.elim _ _
    have hlap : GKEK.lapP (fun z => (fun _ : GKEK.Phase 0 => (1 : ℝ)) z.2)
        (0, x) = 0 := by
      simp [GKEK.lapP]
    simp [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
      GKEK.spatialLebesgueAdjoint, hxP, hgradU, hgradQ, hgradP, hlap]
  have htest := hweakTest (fun _ : GKEK.Phase 0 => (1 : ℝ)) hφ hφD
  simp only [hoperator, neg_zero, mul_zero, integral_zero] at htest
  have htest' : 0 = ∫ x in D, (1 : ℝ) ∂volume := by
    simpa only [one_mul] using htest
  have hDpos : 0 < volume D := by
    have hball : Metric.ball xQ 1 ⊆ D := by
      rw [hDuniv]
      exact Set.subset_univ _
    exact (Metric.measure_ball_pos volume xQ (by norm_num)).trans_le
      (measure_mono hball)
  have hconstInt : Integrable (fun _ : GKEK.Phase 0 => (1 : ℝ))
      (volume.restrict D) := integrable_const _
  have hconstNonneg : 0 ≤ᵐ[volume.restrict D]
      (fun _ : GKEK.Phase 0 => (1 : ℝ)) := ae_of_all _ fun _ => by norm_num
  have hsupport : 0 < (volume.restrict D)
      (Function.support (fun _ : GKEK.Phase 0 => (1 : ℝ))) := by
    have htsupp : Function.support (fun _ : GKEK.Phase 0 => (1 : ℝ)) = Set.univ := by
      ext x
      simp
    rw [htsupp, Measure.restrict_apply_univ]
    exact hDpos
  have hintegralPos :=
    (integral_pos_iff_support_of_nonneg_ae hconstNonneg hconstInt).2 hsupport
  exact (ne_of_gt hintegralPos) htest'.symm

/-- **The centered subsolutions step in the proof of Theorem (thm:poisson-flatness).** The uniform
thermal geometry is available, and every admissible Poisson solution has a continuous nonnegative
representative whose geometric-mean normalization preserves the weak equation with its exact
constant. -/
theorem poisson_flatness_centered_subsolutions_preliminaries {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (γ : ℝ) (hγ : 0 < γ) (D Q V V' : Set (GKEK.Phase d)) (hD_open : IsOpen D)
    (hV'_bounded : Bornology.IsBounded V') (hV'_open : IsOpen V')
    (hVclosure : closure V ⊆ V')
    (hQcompact : IsCompact (closure Q)) (hQD : closure Q ⊆ D)
    (r_q r_p : ℝ)
    (xQ : GKEK.Phase d) (hQeq : Q = GKEK.Internal.Wells.phaseProductCube xQ r_q r_p)
    (hrq : 0 < r_q) (hrp : 0 < r_p) :
    ∃ Bstar : ℝ, 0 ≤ Bstar ∧ ∃ ε₀ : ℝ, ∃ _hε₀ : 0 < ε₀,
      ∃ hε₀le : ε₀ ≤ 1,
        (∀ ε : ℝ, ∀ hε : 0 < ε, ∀ hεsmall : ε < ε₀,
          ∀ xbar ∈ closure V,
            let Φ := GKEK.Internal.Wells.thermalRescaling xbar (-1) ε
              (Or.inr rfl) hε (le_trans (le_of_lt hεsmall) hε₀le)
            (∀ z ∈ GKEK.kineticCylinder 1 (by norm_num)
              (1 / 8, (0 : GKEK.Phase d)), (Φ z).2 ∈ V') ∧
            (∀ᵐ z ∂(volume.restrict (GKEK.kineticCylinder 1 (by norm_num)
              (1 / 8, (0 : GKEK.Phase d)))),
              ‖-gradient U (Φ z).2.q - γ • (Φ z).2.p‖ ≤ Bstar)) ∧
        ∀ ε : ℝ, ∀ _hε : 0 < ε, ∀ _hεsmall : ε < ε₀,
          ∀ T : GKEK.Phase d → ℝ,
          GKEK.IsLocalPoissonSolution D U γ ε T →
          (∀ᵐ x ∂(volume.restrict D), 0 ≤ T x) →
          ∃ T' : GKEK.Phase d → ℝ,
            ContinuousOn T' D ∧
            (∀ᵐ x ∂(volume.restrict D), T' x = T x) ∧
            (∀ x ∈ D, 0 ≤ T' x) ∧
            (∀ K, IsCompact K → K ⊆ D → Bornology.IsBounded (T' '' K)) ∧
            (∀ δ : ℝ, 0 < δ →
              0 < Real.exp ((volume Q).toReal⁻¹ *
                ∫ x in Q, Real.log (T x + δ) ∂volume) ∧
                (∀ᵐ x ∂(volume.restrict D),
                  0 ≤ (T' x + δ) /
                    Real.exp ((volume Q).toReal⁻¹ *
                      ∫ x in Q, Real.log (T x + δ) ∂volume)) ∧
                GKEK.MomentumSobolevOn D
                  (fun x => (T' x + δ) /
                    Real.exp ((volume Q).toReal⁻¹ *
                      ∫ x in Q, Real.log (T x + δ) ∂volume)) ∧
                GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε
                  (fun x => (T' x + δ) /
                    Real.exp ((volume Q).toReal⁻¹ *
                      ∫ x in Q, Real.log (T x + δ) ∂volume))
                  (fun _ => (Real.exp ((volume Q).toReal⁻¹ *
                    ∫ x in Q, Real.log (T x + δ) ∂volume))⁻¹)) := by
  obtain ⟨Bstar, hBstar, ε₀, hε₀, hε₀le, hgeometry⟩ :=
    poisson_flatness_centered_subsolutions_geometry U hU_lip γ hγ V V'
      hV'_bounded hV'_open hVclosure
  refine ⟨Bstar, hBstar, ε₀, hε₀, hε₀le, hgeometry, ?_⟩
  intro ε hε hεsmall T hT hT_nonneg
  obtain ⟨T', hT'continuous, hT'ae, hT'nonneg, hT'bounded⟩ :=
    poisson_flatness_centered_subsolutions_continuous_nonneg U hU_lip γ ε hγ hε
      D hD_open T hT hT_nonneg
  have hd : 0 < d := poissonCenteredSubsolutions_positiveDimension D U γ ε
    T hT xQ Q r_q r_p hQeq hQD
  refine ⟨T', hT'continuous, hT'ae, hT'nonneg, hT'bounded, ?_⟩
  intro δ hδ
  have hnormalized := poissonCenteredSubsolutions_normalizedRepresentative hd U hU_lip
    γ ε hγ hε D hD_open T T' hT hT_nonneg xQ r_q r_p hrq hrp
    (by simpa [hQeq] using hQcompact) (by simpa [hQeq] using hQD) δ hδ hT'ae
  simpa [hQeq] using hnormalized

/-- **The centered subsolutions step in the proof of Theorem (thm:poisson-flatness).** The common
thermal drift bound and temperature threshold control both centered zero-source positive parts,
including all level truncations in the frozen upper-subsolution class. -/
theorem poisson_flatness_centered_subsolutions {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (γ : ℝ) (hγ : 0 < γ) (D Q V V' : Set (GKEK.Phase d)) (hD_open : IsOpen D)
    (q₀ : GKEK.Pos d) (x₀ : GKEK.Phase d) (_hx₀ : x₀ = GKEK.Phase.mk q₀ 0)
    (hV'_bounded : Bornology.IsBounded V') (hV'_open : IsOpen V')
    (hVclosure : closure V ⊆ V') (hV'Q : closure V' ⊆ Q)
    (hQcompact : IsCompact (closure Q)) (hQD : closure Q ⊆ D)
    (b₁ b₂ b₃ r_q r_p : ℝ)
    (_hlevels : GKEK.ham U x₀ < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃)
    (xQ : GKEK.Phase d) (hQeq : Q = GKEK.Internal.Wells.phaseProductCube xQ r_q r_p)
    (hrq : 0 < r_q) (hrp : 0 < r_p)
    (_hQbelow : closure Q ⊆ {x | GKEK.ham U x < b₁}) :
    ∃ Bstar : ℝ, 0 ≤ Bstar ∧ ∃ ε₀ : ℝ, ∃ hε₀ : 0 < ε₀,
      ∃ hε₀le : ε₀ ≤ 1,
        (∀ ε : ℝ, ∀ hε : 0 < ε, ∀ hεsmall : ε < ε₀,
          ∀ xbar ∈ closure V,
            let Φ := GKEK.Internal.Wells.thermalRescaling xbar (-1) ε
              (Or.inr rfl) hε (le_trans (le_of_lt hεsmall) hε₀le)
            (∀ z ∈ GKEK.kineticCylinder 1 (by norm_num)
              (1 / 8, (0 : GKEK.Phase d)), (Φ z).2 ∈ V') ∧
            (∀ᵐ z ∂(volume.restrict (GKEK.kineticCylinder 1 (by norm_num)
              (1 / 8, (0 : GKEK.Phase d)))),
              ‖-gradient U (Φ z).2.q - γ • (Φ z).2.p‖ ≤ Bstar)) ∧
        ∀ ε : ℝ, ∀ hε : 0 < ε, ∀ hεsmall : ε < ε₀,
          ∀ T : GKEK.Phase d → ℝ,
          GKEK.IsLocalPoissonSolution D U γ ε T →
          (∀ᵐ x ∂(volume.restrict D), 0 ≤ T x) →
          ∃ T' : GKEK.Phase d → ℝ,
            ContinuousOn T' D ∧
            (∀ᵐ x ∂(volume.restrict D), T' x = T x) ∧
            (∀ x ∈ D, 0 ≤ T' x) ∧
            ∀ δ : ℝ, 0 < δ → ∀ xbar ∈ closure V,
              let Mδ : ℝ := Real.exp ((volume Q).toReal⁻¹ *
                ∫ x in Q, Real.log (T' x + δ) ∂volume);
              let fδ : GKEK.Phase d → ℝ := fun x => (T' x + δ) / Mδ;
              let Φ := GKEK.Internal.Wells.thermalRescaling xbar (-1) ε
                (Or.inr rfl) hε (le_trans (le_of_lt hεsmall) hε₀le);
              let Z : ℝ × GKEK.Phase d → ℝ := fun z => fδ (Φ z).2;
              let B : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
                -gradient U (Φ z).2.q - γ • (Φ z).2.p;
              GKEK.IsKineticCylinderUpperBoundSubsolution 1 (by norm_num)
                (1 / 8, (0 : GKEK.Phase d)) γ 1 B
                (fun z => max (Z z - 1 - ε * Mδ⁻¹ * z.1) 0) ∧
              GKEK.IsKineticCylinderUpperBoundSubsolution 1 (by norm_num)
                (1 / 8, (0 : GKEK.Phase d)) γ 1 B
                (fun z => max (1 - Z z) 0) := by
  obtain ⟨Bpre, hBpre, εpre, hεpre, hεprele, _hpreGeometry, hpreSolutions⟩ :=
    poisson_flatness_centered_subsolutions_preliminaries U hU_lip γ hγ D Q V V'
      hD_open hV'_bounded hV'_open hVclosure hQcompact hQD r_q r_p xQ hQeq hrq hrp
  let Kphase : Set (GKEK.Phase d) := closure V
  have hKphase : IsCompact Kphase := by
    apply (Metric.isCompact_iff_isClosed_bounded).2
    exact ⟨isClosed_closure, hV'_bounded.subset hVclosure⟩
  have hKV' : Kphase ⊆ V' := hVclosure
  have hV'D : V' ⊆ D := by
    intro x hx
    exact hQD (subset_closure (hV'Q (subset_closure hx)))
  obtain ⟨O, hOopen, hObounded, hCcompact, hCclosureO⟩ :=
    poisson_centered_unit_neighborhood (d := d)
  let C : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder 1 (by norm_num) (1 / 8, (0 : GKEK.Phase d))
  obtain ⟨Bstar, hBstar, εth, hεth, hεthle, hthermal⟩ :=
    poisson_centered_thermal_equation U hU_lip γ hγ Kphase V' D hKphase hKV'
      hV'_open hV'D O hOopen hObounded
  let ε₀ : ℝ := min εpre εth
  have hε₀ : 0 < ε₀ := lt_min hεpre hεth
  have hε₀le : ε₀ ≤ 1 := le_trans (min_le_left _ _) hεprele
  refine ⟨Bstar, hBstar, ε₀, hε₀, hε₀le, ?_, ?_⟩
  · intro ε hε hεsmall xbar hxbar
    have hεsmallTh : ε < εth := lt_of_lt_of_le hεsmall (min_le_right _ _)
    let Φ := GKEK.Internal.Wells.thermalRescaling xbar (-1) ε
      (Or.inr rfl) hε (le_trans (le_of_lt hεsmall) hε₀le)
    have hAt := hthermal ε hε hεsmallTh xbar hxbar
    rcases hAt with ⟨hprojection, _hBmeas, hBbound, _happly⟩
    have hCsubset : C ⊆ O := fun z hz => hCclosureO (subset_closure hz)
    refine ⟨?_, ?_⟩
    · intro z hz
      have hzO : z ∈ O := hCsubset hz
      simpa [Φ] using hprojection z hzO
    · have hBboundC : ∀ᵐ z ∂(volume.restrict C),
          ‖-gradient U (Φ z).2.q - γ • (Φ z).2.p‖ ≤ Bstar := by
        exact hBbound.filter_mono
          (ae_mono (Measure.restrict_mono hCsubset le_rfl))
      simpa [Φ, C] using hBboundC
  · intro ε hε hεsmall T hT hTnonneg
    have hεsmallPre : ε < εpre := lt_of_lt_of_le hεsmall (min_le_left _ _)
    obtain ⟨T', hT'cont, hT'ae, hT'nonneg, hT'bounded, hdelta⟩ :=
      hpreSolutions ε hε hεsmallPre T hT hTnonneg
    refine ⟨T', hT'cont, hT'ae, hT'nonneg, ?_⟩
    intro δ hδ xbar hxbar
    have hQcompact' : IsCompact
        (closure (GKEK.Internal.Wells.phaseProductCube xQ r_q r_p)) := by
      simpa [hQeq] using hQcompact
    have hQD' :
        closure (GKEK.Internal.Wells.phaseProductCube xQ r_q r_p) ⊆ D := by
      simpa [hQeq] using hQD
    have hnormalizer := poisson_centered_normalizer_integrability D T T'
      hT'cont hT'nonneg hT'ae xQ r_q r_p hrq hrp hQcompact' hQD' δ hδ
    have hlogEq :
        (∫ x in Q, Real.log (T x + δ) ∂volume) =
          ∫ x in Q, Real.log (T' x + δ) ∂volume := by
      simpa [hQeq] using hnormalizer.2.2.2.2
    let Mδ : ℝ := Real.exp ((volume Q).toReal⁻¹ *
      ∫ x in Q, Real.log (T' x + δ) ∂volume)
    have hMδpos : 0 < Mδ := Real.exp_pos _
    have hMrawEq : Real.exp ((volume Q).toReal⁻¹ *
        ∫ x in Q, Real.log (T x + δ) ∂volume) = Mδ := by
      simp [Mδ, hlogEq]
    let fδ : GKEK.Phase d → ℝ := fun x => (T' x + δ) / Mδ
    let fraw : GKEK.Phase d → ℝ := fun x =>
      (T' x + δ) / Real.exp ((volume Q).toReal⁻¹ *
        ∫ x in Q, Real.log (T x + δ) ∂volume)
    have hfraw : fraw = fδ := by
      funext x
      simp [fraw, fδ, hMrawEq]
    have hfcont : ContinuousOn fδ D := by
      dsimp [fδ]
      fun_prop
    have hnormdata := hdelta δ hδ
    have hfsob : GKEK.MomentumSobolevOn D fδ := by
      simpa [fraw, fδ, hMrawEq] using hnormdata.2.2.1
    have hfweak : GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε fδ
        (fun _ => Mδ⁻¹) := by
      simpa [fraw, fδ, hMrawEq] using hnormdata.2.2.2
    have hεsmallTh : ε < εth := lt_of_lt_of_le hεsmall (min_le_right _ _)
    have hAt := hthermal ε hε hεsmallTh xbar hxbar
    rcases hAt with ⟨_hprojection, hBmeas, hBbound, happly⟩
    let Φ := GKEK.Internal.Wells.thermalRescaling xbar (-1) ε
      (Or.inr rfl) hε (le_trans (le_of_lt hεsmall) hε₀le)
    let Z : ℝ × GKEK.Phase d → ℝ := fun z => fδ (Φ z).2
    let B : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
      -gradient U (Φ z).2.q - γ • (Φ z).2.p
    have hZcont : ContinuousOn Z O := by
      simpa [Z, Φ] using (happly fδ Mδ⁻¹ hfcont hfsob hfweak).1
    obtain ⟨G, hZeq⟩ := (happly fδ Mδ⁻¹ hfcont hfsob hfweak).2
    have hZeq' : GKEK.KineticLocalWeakEquation O γ 1 B
        (fun _ => ε * Mδ⁻¹) Z G := by
      simpa [Z, Φ, B] using hZeq
    let s : ℝ := ε * Mδ⁻¹
    have hs : 0 < s := by
      dsimp [s]
      exact mul_pos hε (inv_pos.mpr hMδpos)
    let u₁ : ℝ × GKEK.Phase d → ℝ := fun z => Z z - 1 - s * z.1
    let u₂ : ℝ × GKEK.Phase d → ℝ := fun z => 1 - Z z
    have hu₁cont : ContinuousOn u₁ O := by
      dsimp [u₁]
      fun_prop
    have hu₂cont : ContinuousOn u₂ O := by
      dsimp [u₂]
      fun_prop
    have hEq₁ : GKEK.KineticLocalWeakEquation O γ 1 B (fun _ => 0) u₁ G := by
      simpa [u₁, s, sub_eq_add_neg, add_assoc] using
        (poisson_centered_affine_equation O γ B Z G s 1 (-1) (-s) hZeq')
    have hEq₂ : GKEK.KineticLocalWeakEquation O γ 1 B (fun _ => -s) u₂
        ((-1 : ℝ) • G) := by
      convert poisson_centered_affine_equation O γ B Z G s (-1) 1 0 hZeq' using 1
      all_goals
        ext z
        simp [u₂, sub_eq_add_neg, add_comm]
    have hCcompact : IsCompact (closure C) := by
      simpa [C] using hCcompact
    have hCclosureO : closure C ⊆ O := by
      simpa [C] using hCclosureO
    have hUpper₁ := poisson_centered_cylinder_truncations 1 (by norm_num)
      (1 / 8, (0 : GKEK.Phase d)) O hCcompact hCclosureO γ hγ B hBmeas Bstar
      hBbound u₁ hu₁cont G 0 (by norm_num) hEq₁
    have hUpper₂ := poisson_centered_cylinder_truncations 1 (by norm_num)
      (1 / 8, (0 : GKEK.Phase d)) O hCcompact hCclosureO γ hγ B hBmeas Bstar
      hBbound u₂ hu₂cont ((-1 : ℝ) • G) (-s) (neg_nonpos.mpr hs.le) hEq₂
    change
      GKEK.IsKineticCylinderUpperBoundSubsolution 1 (by norm_num)
        (1 / 8, (0 : GKEK.Phase d)) γ 1 B
        (fun z => max (Z z - 1 - ε * Mδ⁻¹ * z.1) 0) ∧
      GKEK.IsKineticCylinderUpperBoundSubsolution 1 (by norm_num)
        (1 / 8, (0 : GKEK.Phase d)) γ 1 B
        (fun z => max (1 - Z z) 0)
    constructor
    · simpa [u₁, s] using hUpper₁
    · simpa [u₂] using hUpper₂

end GKEK.Internal.Wells
