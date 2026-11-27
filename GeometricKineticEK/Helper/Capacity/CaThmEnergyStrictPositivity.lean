/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs
public import GeometricKineticEK.Helper.Assembly.Defs
public import GeometricKineticEK.Frozen.Defs.IsTerminal
import GeometricKineticEK.Helper.Cauchy.CaLemPositionConstant

/-! # Strict positivity of capacity -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Laplacian

namespace GKEK.Internal.Capacity

private theorem energyStrictPositivity_phaseLebesgueAdjointZeroOutside {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (φ : GKEK.Phase d → ℝ)
    (_hφ : GKEK.IsPhaseTest φ) {x : GKEK.Phase d}
    (hx : x ∉ tsupport φ) :
    GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x = 0 := by
  have hev : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  have hmapQ : Continuous (fun q : GKEK.Pos d => GKEK.Phase.mk q x.p) := by
    change Continuous (fun q : GKEK.Pos d => WithLp.toLp 2 (q, x.p))
    exact (WithLp.prod_continuous_toLp 2 _ _).comp
      (continuous_id.prodMk continuous_const)
  have hmapP : Continuous (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) := by
    change Continuous (fun p : GKEK.Pos d => WithLp.toLp 2 (x.q, p))
    exact (WithLp.prod_continuous_toLp 2 _ _).comp
      (continuous_const.prodMk continuous_id)
  have hevQ : (fun q : GKEK.Pos d => φ (GKEK.Phase.mk q x.p)) =ᶠ[𝓝 x.q] fun _ => 0 := by
    exact (hmapQ.tendsto x.q).eventually hev
  have hevP : (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) =ᶠ[𝓝 x.p] fun _ => 0 := by
    exact (hmapP.tendsto x.p).eventually hev
  have hq0 : GKEK.gradQ (fun z => φ z.2) (0, x) = 0 := by
    change gradient (fun q : GKEK.Pos d => φ (GKEK.Phase.mk q x.p)) x.q = 0
    rw [hevQ.gradient_eq]
    simp
  have hp0 : GKEK.gradP (fun z => φ z.2) (0, x) = 0 := by
    change gradient (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p = 0
    rw [hevP.gradient_eq]
    simp
  have hl0 : GKEK.lapP (fun z => φ z.2) (0, x) = 0 := by
    change Δ (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p = 0
    rw [(InnerProductSpace.laplacian_congr_nhds hevP).eq_of_nhds]
    simp
  have hφ0 : φ x = 0 := by
    have : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := hev
    exact this.self_of_nhds
  simp [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
    GKEK.spatialLebesgueAdjoint, hq0, hp0, hl0, hφ0]

private theorem energyStrictPositivity_integralEqSetOfZeroOff
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {S : Set α} {f : α → ℝ}
    (hf : ∀ x ∉ S, f x = 0) :
    ∫ x in S, f x ∂μ = ∫ x, f x ∂μ := by
  calc
    ∫ x in S, f x ∂μ = ∫ x in Set.univ, f x ∂μ :=
      (MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := μ)
        MeasurableSet.univ (subset_univ S) (fun x hx => hf x hx.2)).symm
    _ = ∫ x, f x ∂μ := by simp

private theorem energyStrictPositivity_volumeAbsolutelyContinuousGibbs
    {d : ℕ} (U : GKEK.Pos d → ℝ) (ε : ℝ) (hUlip : LocallyLipschitz U) :
    volume ≪ GKEK.gibbs U ε := by
  have hq : Continuous (fun x : GKEK.Phase d => x.q) :=
    WithLp.continuous_fst 2 _ _
  have hp : Continuous (fun x : GKEK.Phase d => x.p) :=
    WithLp.continuous_snd 2 _ _
  have hham : Continuous (GKEK.ham U) := by
    unfold GKEK.ham
    exact (hUlip.continuous.comp hq).add
      ((continuous_norm.comp hp).pow 2 |>.div_const 2)
  have hρ : AEMeasurable
      (fun x : GKEK.Phase d => ENNReal.ofReal (GKEK.gibbsDensity U ε x)) volume := by
    have hρc : Continuous (GKEK.gibbsDensity U ε) := by
      unfold GKEK.gibbsDensity
      exact Real.continuous_exp.comp (hham.neg.div_const ε)
    exact (ENNReal.continuous_ofReal.comp hρc).measurable.aemeasurable
  have hρpos : ∀ᵐ x ∂volume,
      ENNReal.ofReal (GKEK.gibbsDensity U ε x) ≠ 0 := by
    filter_upwards [] with x
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le, GKEK.gibbsDensity]
    exact Real.exp_pos _
  simpa [GKEK.gibbs, GKEK.gibbsDensity] using
    MeasureTheory.withDensity_absolutelyContinuous' hρ hρpos

/-- **The strict positivity step in the proof of Theorem (ca:thm:energy)**. Under the energy
identity for the supplied forward equilibrium potential and its weak momentum gradient, the boundary
capacity mass is strictly positive. -/
theorem energyStrictPositivity {d : ℕ} (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (_hU0 : ∀ q, 0 ≤ U q)
    (_hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (qa qb : GKEK.Pos d)
    (lam : ℝ) (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (_hqab : qa ≠ qb) (_hdisj : Disjoint A B)
    (h : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d)
    (μA : Measure (GKEK.Phase d)) (_hfinite : IsFiniteMeasure μA)
    (_hsupport : μA (frontier A)ᶜ = 0)
    (hgrad : GKEK.HasWeakMomentumGradientOn Set.univ h G)
    (hGmem : MemLp G (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (henergy : ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A μA) =
      GKEK.kineticEnergy U γ ε G)
    (hboundary : (∀ x ∈ A, h x = 1) ∧ ∀ x ∈ B, h x = 0)
    (hcontinuous : Continuous h)
    (hhomogeneous : GKEK.WeakNegativeGeneratorEquationOn .forward (A ∪ B)ᶜ
      U γ ε h (fun _ => 0))
    (_hExteriorEnergy : GKEK.kineticEnergy U γ ε G =
      γ * ε * ∫ x in (A ∪ B)ᶜ, ‖G x‖ ^ 2 * GKEK.gibbsDensity U ε x ∂volume) :
    0 < ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A μA) := by
  classical
  have henergyNonneg : 0 ≤ GKEK.kineticEnergy U γ ε G := by
    unfold GKEK.kineticEnergy
    exact mul_nonneg (mul_nonneg hγ.le hε.le)
      (integral_nonneg fun x => sq_nonneg ‖G x‖)
  have hmassNonneg : 0 ≤ ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A μA) := by
    rw [henergy]
    exact henergyNonneg
  by_contra hnot
  have hmassLe : ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A μA) ≤ 0 :=
    le_of_not_gt hnot
  have hmassZero : ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A μA) = 0 :=
    le_antisymm hmassLe hmassNonneg
  have hEzero : GKEK.kineticEnergy U γ ε G = 0 := by rw [← henergy, hmassZero]
  have hGibbsEnergyZero : ∫ x, ‖G x‖ ^ 2 ∂GKEK.gibbs U ε = 0 := by
    unfold GKEK.kineticEnergy at hEzero
    exact (mul_eq_zero.mp hEzero).resolve_left (ne_of_gt (mul_pos hγ hε))
  have hGibbsSqInt : Integrable (fun x => ‖G x‖ ^ 2) (GKEK.gibbs U ε) :=
    hGmem.norm.integrable_sq
  have hGzeroGibbs : G =ᵐ[GKEK.gibbs U ε] fun _ => (0 : GKEK.Pos d) := by
    have hsq := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => sq_nonneg ‖G x‖) hGibbsSqInt).mp hGibbsEnergyZero
    filter_upwards [hsq] with x hx
    have hmul : ‖G x‖ * ‖G x‖ = 0 := by simpa [pow_two] using hx
    rcases mul_eq_zero.mp hmul with hn | hn
    · exact norm_eq_zero.mp hn
    · exact norm_eq_zero.mp hn
  have hGzeroVolume : G =ᵐ[volume] fun _ => (0 : GKEK.Pos d) :=
    (energyStrictPositivity_volumeAbsolutelyContinuousGibbs U ε hUlip).ae_le hGzeroGibbs
  have hweakDerivative : GKEK.Internal.Cauchy.HasWeakMomentumDerivativeL1On
      Set.univ h (fun _ => (0 : GKEK.Pos d)) := by
    refine ⟨(hcontinuous.locallyIntegrable).locallyIntegrableOn Set.univ,
      (locallyIntegrable_const (0 : GKEK.Pos d)).locallyIntegrableOn Set.univ, ?_⟩
    intro φ hφ hφsupport i
    have hIBP := hgrad.2.2.2.2 φ hφ hφsupport i
    have hIBP' : ∫ x, h x * GKEK.phaseMomentumPartial φ i x ∂volume =
        -∫ x, G x i * φ x ∂volume := by
      simpa only [MeasureTheory.setIntegral_univ] using hIBP
    have hzero : ∫ x, G x i * φ x ∂volume = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hGzeroVolume] with x hx
      simp [hx]
    calc
      ∫ x, h x * GKEK.phaseMomentumPartial φ i x ∂volume =
          -∫ x, G x i * φ x ∂volume := hIBP'
      _ = -∫ x, (0 : GKEK.Pos d) i * φ x ∂volume := by rw [hzero]; simp
      _ = -∫ x, (fun _ : GKEK.Phase d => (0 : GKEK.Pos d)) x i * φ x ∂volume := rfl
  obtain ⟨θA, rA, hθA, hrA, hAeq⟩ := hA.1
  obtain ⟨θB, rB, hθB, hrB, hBeq⟩ := hB.1
  let RA : ℝ := (1 + θA) * rA
  let RB : ℝ := (1 + θB) * rB
  let R : ℝ := max RA RB + 1
  have hApmom : ∀ x ∈ A, ‖x.p‖ ≤ RA := by
    intro x hx
    have hxell : ‖x.q - qa‖ ^ 2 + ‖x.p + θA • (x.q - qa)‖ ^ 2 ≤ rA ^ 2 := by
      simpa [GKEK.tiltedEllipsoid, hAeq] using hx
    have hq : ‖x.q - qa‖ ≤ rA :=
      (sq_le_sq₀ (norm_nonneg _) hrA.le).mp
        (le_trans (le_add_of_nonneg_right (sq_nonneg _)) hxell)
    have hp : ‖x.p + θA • (x.q - qa)‖ ≤ rA :=
      (sq_le_sq₀ (norm_nonneg _) hrA.le).mp
        (le_trans (le_add_of_nonneg_left (sq_nonneg _)) hxell)
    have htilt : ‖θA • (x.q - qa)‖ ≤ θA * rA := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hθA]
      exact mul_le_mul_of_nonneg_left hq hθA.le
    calc
      ‖x.p‖ = ‖(x.p + θA • (x.q - qa)) - θA • (x.q - qa)‖ := by congr 1; module
      _ ≤ ‖x.p + θA • (x.q - qa)‖ + ‖θA • (x.q - qa)‖ := norm_sub_le _ _
      _ ≤ rA + θA * rA := add_le_add hp htilt
      _ = RA := by dsimp [RA]; ring
  have hBpmom : ∀ x ∈ B, ‖x.p‖ ≤ RB := by
    intro x hx
    have hxell : ‖x.q - qb‖ ^ 2 + ‖x.p + θB • (x.q - qb)‖ ^ 2 ≤ rB ^ 2 := by
      simpa [GKEK.tiltedEllipsoid, hBeq] using hx
    have hq : ‖x.q - qb‖ ≤ rB :=
      (sq_le_sq₀ (norm_nonneg _) hrB.le).mp
        (le_trans (le_add_of_nonneg_right (sq_nonneg _)) hxell)
    have hp : ‖x.p + θB • (x.q - qb)‖ ≤ rB :=
      (sq_le_sq₀ (norm_nonneg _) hrB.le).mp
        (le_trans (le_add_of_nonneg_left (sq_nonneg _)) hxell)
    have htilt : ‖θB • (x.q - qb)‖ ≤ θB * rB := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hθB]
      exact mul_le_mul_of_nonneg_left hq hθB.le
    calc
      ‖x.p‖ = ‖(x.p + θB • (x.q - qb)) - θB • (x.q - qb)‖ := by congr 1; module
      _ ≤ ‖x.p + θB • (x.q - qb)‖ + ‖θB • (x.q - qb)‖ := norm_sub_le _ _
      _ ≤ rB + θB * rB := add_le_add hp htilt
      _ = RB := by dsimp [RB]; ring
  have hRpos : 0 < R := by
    dsimp [R, RA, RB]
    have : 0 < max ((1 + θA) * rA) ((1 + θB) * rB) + 1 := by positivity
    exact this
  have hmaxR : max RA RB < R := by
    dsimp [R]
    exact lt_add_of_pos_right _ zero_lt_one
  have hRAbound : RA < R := lt_of_le_of_lt (le_max_left _ _) hmaxR
  have hRBbound : RB < R := lt_of_le_of_lt (le_max_right _ _) hmaxR
  let V : Set (GKEK.Pos d) := {p | R < ‖p‖}
  have hVopen : IsOpen V := isOpen_Ioi.preimage continuous_norm
  have hVnonempty : V.Nonempty := by
    let i : Fin d := ⟨0, by omega⟩
    let p : GKEK.Pos d := (R + 1) • EuclideanSpace.single i 1
    have hp : ‖p‖ = R + 1 := by
      simp [p, norm_smul, abs_of_pos (by linarith : 0 < R + 1)]
    exact ⟨p, by dsimp [V]; rw [hp]; linarith⟩
  have hVext : {x : GKEK.Phase d | x.p ∈ V} ⊆ (A ∪ B)ᶜ := by
    intro x hx hxAB
    change R < ‖x.p‖ at hx
    rcases hxAB with hxA | hxB
    · have hbound := hApmom x hxA
      have hlt : ‖x.p‖ < R := lt_of_le_of_lt hbound hRAbound
      exact (not_lt_of_ge hlt.le) hx
    · have hbound := hBpmom x hxB
      have hlt : ‖x.p‖ < R := lt_of_le_of_lt hbound hRBbound
      exact (not_lt_of_ge hlt.le) hx
  let D : Set (GKEK.Phase d) := {x | x.p ∈ V}
  have hDopen : IsOpen D := hVopen.preimage (WithLp.continuous_snd 2 _ _)
  have hlocal : LocallyIntegrableOn h D volume :=
    hhomogeneous.2.1.mono_set hVext
  have hstat : GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε h (fun _ => 0) := by
    refine ⟨hDopen, hlocal, locallyIntegrableOn_const 0, ?_⟩
    intro φ hφ hφD
    have hφext : tsupport φ ⊆ (A ∪ B)ᶜ := hφD.trans hVext
    have hEq := hhomogeneous.2.2.2 φ hφ hφext
    have hleftD : ∫ x in D,
        h x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume =
        ∫ x, h x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume :=
      energyStrictPositivity_integralEqSetOfZeroOff (μ := volume) (S := D) fun x hx => by
        have hxφ : x ∉ tsupport φ := fun hs => hx (hφD hs)
        simp [energyStrictPositivity_phaseLebesgueAdjointZeroOutside U γ ε φ hφ hxφ]
    have hleftExt : ∫ x in (A ∪ B)ᶜ,
        h x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume =
        ∫ x, h x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume :=
      energyStrictPositivity_integralEqSetOfZeroOff (μ := volume) (S := (A ∪ B)ᶜ)
        fun x hx => by
          have hxAB : x ∈ A ∪ B := by
            by_contra hn
            exact hx (by simpa using hn)
          have hxφ : x ∉ tsupport φ := fun hs => hφext hs hxAB
          simp [energyStrictPositivity_phaseLebesgueAdjointZeroOutside U γ ε φ hφ hxφ]
    calc
      ∫ x in D, h x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume =
          ∫ x in (A ∪ B)ᶜ,
            h x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume := by
              rw [hleftD, hleftExt]
      _ = ∫ x in (A ∪ B)ᶜ, (0 : ℝ) * φ x ∂volume := hEq
      _ = ∫ x in D, (0 : ℝ) * φ x ∂volume := by simp
  obtain ⟨c, hc⟩ := GKEK.Internal.Cauchy.positionConstant U γ ε hγ hε hUlip
    V hVopen hVnonempty h (hcontinuous.locallyIntegrable.locallyIntegrableOn Set.univ)
    hweakDerivative .forward hstat
  have hpoint : ∀ x, h x = c := by
    have hfun : h = fun _ => c :=
      (hcontinuous.ae_eq_iff_eq volume continuous_const).mp hc
    exact fun x => congrFun hfun x
  have hqaA : GKEK.Phase.mk qa 0 ∈ A := by
    rw [hAeq]
    simpa [GKEK.tiltedEllipsoid, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
      using (sq_nonneg rA)
  have hqbB : GKEK.Phase.mk qb 0 ∈ B := by
    rw [hBeq]
    simpa [GKEK.tiltedEllipsoid, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
      using (sq_nonneg rB)
  have hone : h (GKEK.Phase.mk qa 0) = 1 := hboundary.1 _ hqaA
  have hzero : h (GKEK.Phase.mk qb 0) = 0 := hboundary.2 _ hqbB
  have hc1 : c = 1 := (hpoint _).symm.trans hone
  have hc0 : c = 0 := (hpoint _).symm.trans hzero
  rw [hc0] at hc1
  norm_num at hc1

end GKEK.Internal.Capacity

end
