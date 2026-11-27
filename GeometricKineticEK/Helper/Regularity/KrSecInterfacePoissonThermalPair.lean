/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrThmC
public import GeometricKineticEK.Helper.Regularity.KrSecSettingPullback
public import GeometricKineticEK.Helper.Regularity.KrSecInterfacePoissonThermalPair.AeLowerBoundsBddAbove
public import GeometricKineticEK.Helper.Regularity.KrSecInterfacePoissonThermalPair.LeOfAeRestrictOfContinuousOn
public import GeometricKineticEK.Helper.Wells.Defs
public import GeometricKineticEK.Helper.Wells.EqThermalRescaled

/-! # Thermal-scale strong Harnack interface for the Poisson equation -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Regularity

private theorem poissonThermalTopFaceNull {d : ℕ} (t : ℝ) :
    volume {z : ℝ × GKEK.Phase d | z.1 = t} = 0 := by
  rw [Measure.volume_eq_prod]
  rw [show {z : ℝ × GKEK.Phase d | z.1 = t} = ({t} : Set ℝ) ×ˢ Set.univ by
    ext z
    simp]
  rw [Measure.prod_prod]
  simp

private theorem poissonThermalOpenClosedCylinderAe {d : ℕ} (r : ℝ)
    (hr : 0 < r) (t : ℝ) :
    volume.restrict (GKEK.kineticCylinder r hr (t, (0 : GKEK.Phase d))) =
      volume.restrict (GKEK.kineticOpenCylinder r hr (t, (0 : GKEK.Phase d))) := by
  have hnot : ∀ᵐ z : ℝ × GKEK.Phase d ∂volume, z.1 ≠ t := by
    rw [ae_iff]
    simpa using poissonThermalTopFaceNull (d := d) t
  apply Measure.restrict_congr_set
  filter_upwards [hnot] with z hz
  simp only [GKEK.kineticCylinder, GKEK.kineticOpenCylinder,
    GKEK.Phase.q, GKEK.Phase.p, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hlo, hhi, hq, hp⟩
    exact ⟨hlo, lt_of_le_of_ne hhi hz, hq, hp⟩
  · rintro ⟨hlo, hhi, hq, hp⟩
    exact ⟨hlo, hhi.le, hq, hp⟩

private theorem poissonThermalClosedCylinderMeasureEq {d : ℕ}
    (Q : Set (ℝ × GKEK.Phase d)) (r : ℝ) (hr : 0 < r) (t : ℝ)
    (hQeq : Q = GKEK.kineticOpenCylinder r hr
      (t, GKEK.Phase.mk 0 0)) :
    volume.restrict (GKEK.kineticCylinder r hr
      (t, GKEK.Phase.mk 0 0)) = volume.restrict Q := by
  have hphaseZero : GKEK.Phase.mk 0 0 = (0 : GKEK.Phase d) := by
    simp [GKEK.Phase.mk]
  calc
    volume.restrict (GKEK.kineticCylinder r hr
        (t, GKEK.Phase.mk 0 0)) =
      volume.restrict (GKEK.kineticOpenCylinder r hr
        (t, (0 : GKEK.Phase d))) :=
      poissonThermalOpenClosedCylinderAe r hr t
    _ = volume.restrict Q := by rw [hQeq, ← hphaseZero]

private theorem poissonThermalOpenCylinderIsOpen {d : ℕ} (r : ℝ)
    (hr : 0 < r) (t : ℝ) :
    IsOpen (GKEK.kineticOpenCylinder r hr (t, (0 : GKEK.Phase d))) := by
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.fst z.2)
    fun_prop
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.snd z.2)
    fun_prop
  have hqexpr : Continuous (fun z : ℝ × GKEK.Phase d =>
      z.2.q - (0 : GKEK.Pos d) - (z.1 - t) • (0 : GKEK.Pos d)) := by
    exact hq.sub continuous_const |>.sub
      ((continuous_fst.sub continuous_const).smul continuous_const)
  have hpexpr : Continuous (fun z : ℝ × GKEK.Phase d =>
      z.2.p - (0 : GKEK.Pos d)) := hp.sub continuous_const
  simp only [GKEK.kineticOpenCylinder, Set.ofPred_and]
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt (continuous_norm.comp hqexpr) continuous_const).inter
        (isOpen_lt (continuous_norm.comp hpexpr) continuous_const)))

private theorem poissonThermalClosedCylinderInClosureOpen {d : ℕ} {r : ℝ}
    (hr : 0 < r) (t : ℝ) :
    GKEK.kineticCylinder r hr (t, (0 : GKEK.Phase d)) ⊆
      closure (GKEK.kineticOpenCylinder r hr (t, (0 : GKEK.Phase d))) := by
  intro z hz
  rw [Metric.mem_closure_iff]
  intro η hη
  let gap := z.1 - (t - r ^ 2)
  let δ := min (η / 2) (gap / 2)
  let z' : ℝ × GKEK.Phase d := (z.1 - δ, z.2)
  have hzForm : t - r ^ 2 < z.1 ∧ z.1 ≤ t ∧
      ‖z.2.q‖ < r ^ 3 ∧ ‖z.2.p‖ < r := by
    simpa [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p] using hz
  have hgap : 0 < gap := by
    rcases hzForm with ⟨hlo, _, _, _⟩
    dsimp [gap]
    linarith
  have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδη : δ < η := (min_lt_iff).2 (Or.inl (by linarith))
  have hδgap : δ < gap := (min_lt_iff).2 (Or.inr (by linarith))
  have hz' : z' ∈ GKEK.kineticOpenCylinder r hr
      (t, (0 : GKEK.Phase d)) := by
    have hq : ‖z'.2.q‖ < r ^ 3 := by simpa [z'] using hzForm.2.2.1
    have hp : ‖z'.2.p‖ < r := by simpa [z'] using hzForm.2.2.2
    have hlo' : t - r ^ 2 < z'.1 := by
      dsimp [z', gap] at hδgap ⊢
      linarith
    have hhi' : z'.1 < t := by
      dsimp [z']
      linarith [hzForm.2.1, hδpos]
    simpa [GKEK.kineticOpenCylinder, GKEK.Phase.q,
      GKEK.Phase.p, GKEK.Phase.mk] using ⟨hlo', hhi', hq, hp⟩
  refine ⟨z', hz', ?_⟩
  have hδnonneg : 0 ≤ δ := hδpos.le
  have hdist : dist z' z = δ := by
    simp [z', dist_eq_norm, Prod.norm_def, abs_of_pos hδpos, hδnonneg]
  calc
    dist z z' = dist z' z := dist_comm _ _
    _ = δ := hdist
    _ < η := hδη

private theorem poissonThermalCylinderVolumePositive {d : ℕ} {r t : ℝ}
    (hr : 0 < r) :
    0 < volume (GKEK.kineticCylinder (d := d) r hr
      (t, GKEK.Phase.mk (0 : GKEK.Pos d) 0)) := by
  let U := GKEK.kineticOpenCylinder (d := d) r hr
    (t, GKEK.Phase.mk (0 : GKEK.Pos d) 0)
  have hUopen : IsOpen U := poissonThermalOpenCylinderIsOpen r hr t
  have hpoint :
      (t - r ^ 2 / 2, GKEK.Phase.mk (0 : GKEK.Pos d) 0) ∈ U := by
    dsimp [U, GKEK.kineticOpenCylinder]
    simp only [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
      sub_zero, smul_zero, norm_zero]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_pos_of_pos hr]
  have hUpos : 0 < volume U := hUopen.measure_pos volume ⟨_, hpoint⟩
  exact lt_of_lt_of_le hUpos
    (measure_mono (by
      intro z hz
      simp only [GKEK.kineticCylinder, Set.mem_ofPred_eq] at hz ⊢
      exact ⟨hz.1, hz.2.1.le, hz.2.2.1, hz.2.2.2⟩))

private theorem poissonThermalClosedCylinderMeasurable {d : ℕ} (r : ℝ)
    (hr : 0 < r) (t : ℝ) :
    MeasurableSet (GKEK.kineticCylinder r hr (t, (0 : GKEK.Phase d))) := by
  have hq : Measurable (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Measurable (fun z : ℝ × GKEK.Phase d => WithLp.fst z.2)
    fun_prop
  have hp : Measurable (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Measurable (fun z : ℝ × GKEK.Phase d => WithLp.snd z.2)
    fun_prop
  have hqexpr : Measurable (fun z : ℝ × GKEK.Phase d =>
      z.2.q - (0 : GKEK.Pos d) - (z.1 - t) • (0 : GKEK.Pos d)) := by
    exact hq.sub measurable_const |>.sub
      ((measurable_fst.sub measurable_const).smul measurable_const)
  have hpexpr : Measurable (fun z : ℝ × GKEK.Phase d =>
      z.2.p - (0 : GKEK.Pos d)) := hp.sub measurable_const
  simp only [GKEK.kineticCylinder, Set.ofPred_and]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt (measurable_norm.comp hqexpr) measurable_const).inter
        (measurableSet_lt (measurable_norm.comp hpexpr) measurable_const)))

private theorem poissonThermalTimeTranslatePreserving {d : ℕ} (t : ℝ) :
    MeasurePreserving (fun z : ℝ × GKEK.Phase d => (t + z.1, z.2)) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (measurePreserving_add_left (volume : Measure ℝ) t).prod
    (MeasurePreserving.id (volume : Measure (GKEK.Phase d)))

private theorem poissonThermalWeakSolutionOfEquation {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (γ : ℝ)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (S f : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hEq : GKEK.KineticLocalWeakEquation U γ 1 B S f G) :
    GKEK.IsWeakSolution U
      (fun _ => γ • ContinuousLinearMap.id ℝ (GKEK.Pos d)) B S f := by
  refine ⟨⟨G, hEq.1, ?_⟩, ⟨G, hEq.1, ?_⟩⟩
  · intro φ hφ hφU hφnonneg
    have hflux := hEq.2.2.2 φ hφ hφU
    rw [hflux]
    simp [real_inner_smul_left, integral_const_mul]
  · intro φ hφ hφU hφnonneg
    have hflux := hEq.2.2.2 φ hφ hφU
    rw [hflux]
    simp [real_inner_smul_left, integral_const_mul]

private theorem poissonThermalEquationChangeDrift {d : ℕ}
    (Q : Set (ℝ × GKEK.Phase d)) (γ : ℝ)
    (B B' : ℝ × GKEK.Phase d → GKEK.Pos d)
    (S u : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hEq : GKEK.KineticLocalWeakEquation Q γ 1 B S u G)
    (hB : ∀ z ∈ Q, B' z = B z)
    (hQopen : IsOpen Q) :
    GKEK.KineticLocalWeakEquation Q γ 1 B' S u G := by
  rcases hEq with ⟨hgrad, hBG, hS, hformula⟩
  refine ⟨hgrad, ?_, hS, ?_⟩
  · apply LocallyIntegrableOn.congr ?_ hBG
    filter_upwards [ae_restrict_mem hQopen.measurableSet] with z hz
    rw [hB z hz]
  · intro φ hφ hφQ
    have hEqIntegral :
        ∫ z, (inner ℝ (B' z) (G z) + S z) * φ z ∂(volume.restrict Q) =
          ∫ z, (inner ℝ (B z) (G z) + S z) * φ z ∂(volume.restrict Q) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hQopen.measurableSet] with z hz
      rw [hB z hz]
    rw [hEqIntegral]
    exact hformula φ hφ hφQ

private theorem poissonThermalCoefficientClass {d : ℕ}
    (γ Bstar c : ℝ) (hγ : 0 < γ)
    (Bc : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hBcmeas : Measurable Bc)
    (hBbound : ∀ᵐ z ∂volume, ‖Bc z‖ ≤ Bstar) :
    let Λ := max γ Bstar
    GKEK.Internal.Regularity.CoefficientClass γ Λ
      (fun _ => γ • ContinuousLinearMap.id ℝ (GKEK.Pos d))
      Bc (fun _ => c) := by
  dsimp
  classical
  let Λ : ℝ := max γ Bstar
  let S : ℝ × GKEK.Phase d → ℝ := fun _ => c
  have hγΛ : γ ≤ Λ := le_max_left _ _
  have hBcae : ∀ᵐ z ∂volume, ‖Bc z‖ ≤ Λ := by
    filter_upwards [hBbound] with z hz
    exact le_trans hz (le_max_right γ Bstar)
  have hSbound : GKEK.EssentiallyBoundedOn volume Set.univ S := by
    unfold GKEK.EssentiallyBoundedOn
    change MemLp (fun _ : ℝ × GKEK.Phase d => c) ⊤
      (volume.restrict (Set.univ : Set (ℝ × GKEK.Phase d)))
    rw [Measure.restrict_univ]
    apply memLp_top_of_bound measurable_const.aestronglyMeasurable |c|
    filter_upwards with z
    simp
  refine ⟨hγ, hγΛ, measurable_const, hBcmeas, measurable_const, ?_, hSbound⟩
  filter_upwards [hBcae] with z hz
  refine ⟨?_, ⟨?_, hz⟩⟩
  · intro ξ η
    simp [real_inner_smul_left, real_inner_smul_right]
  · intro ξ
    simp only [smul_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    refine ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg ‖ξ‖]

private theorem poissonThermalCoefficientReplaceSource {d : ℕ}
    (lam Λ : ℝ) (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (S S' : ℝ × GKEK.Phase d → ℝ)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (hS'meas : Measurable S')
    (hS'bound : GKEK.EssentiallyBoundedOn volume Set.univ S') :
    GKEK.Internal.Regularity.CoefficientClass lam Λ A B S' := by
  rcases hcoef with ⟨hlam, hlamΛ, hAmeas, hBmeas, _, hcoefAE, _⟩
  exact ⟨hlam, hlamΛ, hAmeas, hBmeas, hS'meas, hcoefAE, hS'bound⟩

private theorem poissonThermalSubsolutionPairings {d : ℕ}
    (lam Λ : ℝ)
    (Q : Set (ℝ × GKEK.Phase d))
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (S f : ℝ × GKEK.Phase d → ℝ)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hweak : GKEK.WeakSubsolutionWithGradient Q A B S f G) :
    ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ Q →
      IntegrableOn (fun z => f z * GKEK.kineticTransport φ z) Q volume ∧
      IntegrableOn (fun z => inner ℝ (A z (G z)) (GKEK.gradP φ z)) Q volume ∧
      IntegrableOn (fun z => (inner ℝ (B z) (G z) + S z) * φ z) Q volume := by
  intro φ hφ hφQ
  rcases hweak.1 with ⟨_, _, hfLp, hGLp, _⟩
  have hf : MemLp f (2 : ℝ≥0∞) (volume.restrict (tsupport φ)) :=
    hfLp (tsupport φ) hφ.2 hφQ
  have hG' : MemLp G (2 : ℝ≥0∞) (volume.restrict (tsupport φ)) :=
    hGLp (tsupport φ) hφ.2 hφQ
  have htransport :=
    GKEK.Internal.Regularity.subsolutionTransportPairingIntegrable f φ hφ hf
  have hflux := GKEK.Internal.Regularity.subsolutionPairingsIntegrableOn
    lam Λ A B S hcoef G φ hφ hG'
  exact ⟨htransport.integrableOn, hflux.1.integrableOn, hflux.2.integrableOn⟩

private theorem poissonThermalAffineWeakSubsolution {d : ℕ}
    (lam Λ : ℝ)
    (Q : Set (ℝ × GKEK.Phase d))
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (S f : ℝ × GKEK.Phase d → ℝ)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (hS : LocallyIntegrableOn S Q volume)
    (hsub : GKEK.IsWeakSubsolution Q A B S f)
    (c a : ℝ) (ha : 0 < a) :
    GKEK.IsWeakSubsolution Q A B
      (fun z => a * S z) (fun z => a * (f z + c)) := by
  obtain ⟨G, hweak⟩ := hsub
  have hpair : ∀ G, GKEK.WeakSubsolutionWithGradient Q A B S f G →
      ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ Q →
        IntegrableOn (fun z => f z * GKEK.kineticTransport φ z) Q volume ∧
        IntegrableOn (fun z => inner ℝ (A z (G z)) (GKEK.gradP φ z)) Q volume ∧
        IntegrableOn (fun z => (inner ℝ (B z) (G z) + S z) * φ z) Q volume := by
    intro G hweak φ hφ hφQ
    exact poissonThermalSubsolutionPairings lam Λ Q A B S f hcoef G hweak φ hφ hφQ
  have hshift := GKEK.Internal.Regularity.fluxOperations Q A B S f
    ⟨G, hweak⟩ hpair (fun _ => c) contDiff_const 1 (by norm_num)
    S hS (by filter_upwards with z; exact le_rfl)
  have hshift' : GKEK.IsWeakSubsolution Q A B S (fun z => f z + c) := by
    simpa [deriv_const] using hshift.1
  obtain ⟨G', hweak'⟩ := hshift'
  have hpair' : ∀ G, GKEK.WeakSubsolutionWithGradient Q A B S
      (fun z => f z + c) G → ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ →
      tsupport φ ⊆ Q →
      IntegrableOn (fun z => (f z + c) * GKEK.kineticTransport φ z) Q volume ∧
      IntegrableOn (fun z => inner ℝ (A z (G z)) (GKEK.gradP φ z)) Q volume ∧
      IntegrableOn (fun z => (inner ℝ (B z) (G z) + S z) * φ z) Q volume := by
    intro G hG φ hφ hφQ
    exact poissonThermalSubsolutionPairings lam Λ Q A B S
      (fun z => f z + c) hcoef G hG φ hφ hφQ
  have hscale := GKEK.Internal.Regularity.fluxOperations Q A B S
    (fun z => f z + c) ⟨G', hweak'⟩
    hpair' (fun _ => 0) contDiff_const a ha
    S hS (by filter_upwards with z; exact le_rfl)
  simpa [deriv_const] using hscale.2.1

private theorem poissonThermalAffineWeakSolution {d : ℕ}
    (Q : Set (ℝ × GKEK.Phase d)) (hQopen : IsOpen Q)
    (lam Λ : ℝ)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (S f : ℝ × GKEK.Phase d → ℝ)
    (c a : ℝ) (ha : 0 < a)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (hcoefNeg : GKEK.Internal.Regularity.CoefficientClass lam Λ A B (fun z => -S z))
    (hcoefScaled : GKEK.Internal.Regularity.CoefficientClass lam Λ A B (fun z => a * S z))
    (hS : LocallyIntegrableOn S Q volume)
    (hsol : GKEK.IsWeakSolution Q A B S f)
    (hfH : f ∈ GKEK.HSpace Q) :
    GKEK.IsWeakSolution Q A B (fun z => a * S z)
      (fun z => a * (f z + c)) := by
  have hsub := poissonThermalAffineWeakSubsolution lam Λ Q A B S f hcoef hS
    hsol.1 c a ha
  obtain ⟨Gf, hweakf⟩ := hsub
  have hfinalH : (fun z => a * (f z + c)) ∈ GKEK.HSpace Q := ⟨Gf, hweakf.1⟩
  have hclasses := GKEK.Internal.Regularity.weakClasses Q hQopen lam Λ A B S hcoef
  have hnegSub : GKEK.IsWeakSubsolution Q A B (fun z => -S z) (fun z => -f z) :=
    (hclasses.2.1 f hfH).mp hsol.2
  have hSneg : LocallyIntegrableOn (fun z => -S z) Q volume := hS.neg
  have hsubNeg := poissonThermalAffineWeakSubsolution lam Λ Q A B
    (fun z => -S z) (fun z => -f z) hcoefNeg hSneg hnegSub (-c) a ha
  have hclassesScaled := GKEK.Internal.Regularity.weakClasses Q hQopen lam Λ A B
    (fun z => a * S z) hcoefScaled
  have hsuper : GKEK.IsWeakSupersolution Q A B (fun z => a * S z)
      (fun z => a * (f z + c)) := by
    apply (hclassesScaled.2.1 _ hfinalH).mpr
    convert hsubNeg using 1 <;> funext z <;> ring
  exact ⟨⟨Gf, hweakf⟩, hsuper⟩

private theorem poissonThermalWeakSolutionChangeDrift {d : ℕ}
    (Q : Set (ℝ × GKEK.Phase d)) (hQopen : IsOpen Q)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B B' : ℝ × GKEK.Phase d → GKEK.Pos d)
    (S f : ℝ × GKEK.Phase d → ℝ)
    (hB : ∀ z ∈ Q, B z = B' z)
    (hsol : GKEK.IsWeakSolution Q A B S f) :
    GKEK.IsWeakSolution Q A B' S f := by
  rcases hsol with ⟨⟨G, hsub⟩, ⟨G', hsuper⟩⟩
  have hsub' : GKEK.WeakSubsolutionWithGradient Q A B' S f G := by
    refine ⟨hsub.1, ?_⟩
    intro φ hφ hφQ hφnonneg
    have hpair : ∫ z in Q, (inner ℝ (B' z) (G z) + S z) * φ z ∂volume =
        ∫ z in Q, (inner ℝ (B z) (G z) + S z) * φ z ∂volume := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hQopen.measurableSet] with z hz
      rw [hB z hz]
    rw [hpair]
    exact hsub.2 φ hφ hφQ hφnonneg
  have hsuper' : GKEK.HasWeakMomentumGradientSpacetimeOn Q f G' ∧
      ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ Q →
        (∀ z, 0 ≤ φ z) →
        -∫ z in Q, f z * GKEK.kineticTransport φ z ∂volume ≥
          -∫ z in Q, inner ℝ (A z (G' z)) (GKEK.gradP φ z) ∂volume +
            ∫ z in Q, (inner ℝ (B' z) (G' z) + S z) * φ z ∂volume := by
    refine ⟨hsuper.1, ?_⟩
    intro φ hφ hφQ hφnonneg
    have hpair : ∫ z in Q, (inner ℝ (B' z) (G' z) + S z) * φ z ∂volume =
        ∫ z in Q, (inner ℝ (B z) (G' z) + S z) * φ z ∂volume := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hQopen.measurableSet] with z hz
      rw [hB z hz]
    rw [hpair]
    exact hsuper.2 φ hφ hφQ hφnonneg
  exact ⟨⟨G, hsub'⟩, ⟨G', hsuper'⟩⟩

/-- The translated strong Harnack pair containing the thermal origin: the thermal rescaling equation
gives one uniform thermal radius and drift bound, and compactness of the phase projection extends
the chart inclusion from `Q` to `closure Q`. -/
theorem poissonThermalUniformChartAndDrift {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (γ : ℝ) (hγ : 0 < γ)
    (K D : Set (GKEK.Phase d)) (hK : IsCompact K) (hKD : K ⊆ D)
    (hDopen : IsOpen D) (Q : Set (ℝ × GKEK.Phase d)) (hQopen : IsOpen Q)
    (hQbounded : Bornology.IsBounded Q) (hQtime : volume (Prod.fst '' Q) ≤ ENNReal.ofReal 1) :
    ∃ ε₁ : ℝ, ∃ hε₁le : ε₁ ≤ 1, 0 < ε₁ ∧ ∃ Bstar : ℝ, 0 ≤ Bstar ∧
      ∀ x₀ ∈ K, ∀ ε : ℝ, (hε : 0 < ε) → (hεle : ε ≤ ε₁) →
        let Φ := GKEK.Internal.Wells.thermalRescaling x₀ (-1) ε (Or.inr rfl) hε
          (le_trans hεle hε₁le)
        Set.image Φ (closure Q) ⊆ {z : ℝ × GKEK.Phase d | z.2 ∈ D} ∧
          ∀ᵐ z ∂volume.restrict Q,
            ‖-gradient U (Φ z).2.q - γ • (Φ z).2.p‖ ≤ Bstar := by
  obtain ⟨K', hK'compact, hK'D, ε₁, hε₁pos, hε₁le, Bstar, hBstar, hcore⟩ :=
    GKEK.Internal.Wells.thermal_rescaled_equation U hUlip γ hγ K D hK hKD hDopen
      Q hQopen hQbounded 1 (by norm_num) hQtime
  refine ⟨ε₁, hε₁le, hε₁pos, Bstar, hBstar, ?_⟩
  intro x₀ hx₀ ε hε hεle
  let Φ := GKEK.Internal.Wells.thermalRescaling x₀ (-1) ε (Or.inr rfl) hε
    (le_trans hεle hε₁le)
  have hselected := hcore x₀ hx₀ .forward (-1) (Or.inr rfl)
    (by exact Or.inl ⟨rfl, rfl⟩) ε hε hεle
  have hphase : (fun z : ℝ × GKEK.Phase d => (Φ z).2) '' Q ⊆ K' := by
    rintro y ⟨z, hz, rfl⟩
    exact hselected.1 z hz
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.fst z.2)
    fun_prop
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.snd z.2)
    fun_prop
  have hQexpr : Continuous (fun z : ℝ × GKEK.Phase d =>
      x₀.q + (-1 * ε * z.1) • x₀.p + (-1 * ε ^ 2) • z.2.q) := by
    exact ((continuous_const : Continuous (fun _ : ℝ × GKEK.Phase d => x₀.q)).add
      (((continuous_const : Continuous (fun _ : ℝ × GKEK.Phase d => (-1 * ε : ℝ))).mul
        continuous_fst).smul
          (continuous_const : Continuous (fun _ : ℝ × GKEK.Phase d => x₀.p)))).add
      ((continuous_const : Continuous (fun _ : ℝ × GKEK.Phase d => (-1 * ε ^ 2 : ℝ))).smul hq)
  have hPexpr : Continuous (fun z : ℝ × GKEK.Phase d => x₀.p + ε • z.2.p) := by
    exact (continuous_const : Continuous (fun _ : ℝ × GKEK.Phase d => x₀.p)).add
      ((continuous_const : Continuous (fun _ : ℝ × GKEK.Phase d => ε)).smul hp)
  have hphaseMap : Continuous (fun z : ℝ × GKEK.Phase d =>
      GKEK.Phase.mk
        (x₀.q + (-1 * ε * z.1) • x₀.p + (-1 * ε ^ 2) • z.2.q)
        (x₀.p + ε • z.2.p)) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.toLp 2
      (x₀.q + (-1 * ε * z.1) • x₀.p + (-1 * ε ^ 2) • z.2.q,
        x₀.p + ε • z.2.p))
    exact (WithLp.prod_continuous_toLp 2 _ _).comp (hQexpr.prodMk hPexpr)
  have hcont : Continuous (fun z : ℝ × GKEK.Phase d => (Φ z).2) := by
    simpa [Φ, GKEK.Internal.Wells.thermalRescaling] using hphaseMap
  have hphaseClosure : (fun z : ℝ × GKEK.Phase d => (Φ z).2) '' closure Q ⊆ K' := by
    exact (image_closure_subset_closure_image hcont).trans
      (closure_minimal hphase hK'compact.isClosed)
  refine ⟨?_, ?_⟩
  · rintro z ⟨y, hy, rfl⟩
    exact hK'D (hphaseClosure ⟨y, hy, rfl⟩)
  · simpa [Φ] using hselected.2.1

set_option maxHeartbeats 400000 in -- This interface composes thermal norm transfer, pullback,
-- and two continuity upgrades in one source-faithful theorem.
set_option linter.style.haveILetI false in
/-- The translated strong Harnack pair containing the thermal origin: the thermal chart, normalized
weak solution, Harnack estimate, and pointwise representative conclusion. -/
theorem poissonThermalPair {d : ℕ} (hd : 0 < d) (γ : ℝ) (hγ : 0 < γ)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (K D : Set (GKEK.Phase d)) (hK : IsCompact K) (hKD : K ⊆ D)
    (hDopen : IsOpen D) (Q : Set (ℝ × GKEK.Phase d)) (hQopen : IsOpen Q)
    (hQbounded : Bornology.IsBounded Q) (hQcompact : IsCompact (closure Q))
    (hQeq : Q = GKEK.kineticOpenCylinder 1 (by norm_num)
      ((19 / 8 + 1 / 32 : ℝ) * (1 / 20 : ℝ) ^ 2, GKEK.Phase.mk 0 0))
    (hQtime : volume (Set.image Prod.fst Q) ≤ ENNReal.ofReal 1) :
    ∃ ε₁ : ℝ, ∃ hε₁ : ε₁ ≤ 1, 0 < ε₁ ∧ ∃ Bstar C : ℝ,
      0 ≤ Bstar ∧ 0 < C ∧ ∀ x₀ ∈ K, ∀ ε : ℝ,
        (hε : 0 < ε) → (hεle : ε ≤ ε₁) →
        let Φ := GKEK.Internal.Wells.thermalRescaling x₀ (-1) ε (Or.inr rfl) hε
          (le_trans hεle hε₁)
        Set.image Φ (closure Q) ⊆ {z : ℝ × GKEK.Phase d | z.2 ∈ D} ∧
        ∀ T : GKEK.Phase d → ℝ, ∀ Tcont : GKEK.Phase d → ℝ,
          ContinuousOn Tcont D →
          (∀ᵐ x ∂volume.restrict D, Tcont x = T x) →
          ∀ Tε : GKEK.Phase d → ℝ,
            GKEK.MomentumSobolevOn D Tε →
            GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε Tε (fun _ => 1) →
            (∀ᵐ x ∂volume.restrict D, 0 ≤ Tε x) →
            (∀ᵐ x ∂volume.restrict D, Tcont x = Tε x) →
            ∀ δ Mδ : ℝ, (hδ : 0 < δ) → (hMδ : 0 < Mδ) →
              let fδ : ℝ × GKEK.Phase d → ℝ :=
                fun z => (Tε (Φ z).2 + δ) / Mδ
              let Bε : ℝ × GKEK.Phase d → GKEK.Pos d :=
                fun z => -gradient U (Φ z).2.q - γ • (Φ z).2.p
              let r₀ : ℝ := 1 / 20
              let tMinus : ℝ := (1 / 32 : ℝ) * r₀ ^ 2
              let tPlus : ℝ := (19 / 8 + 1 / 32 : ℝ) * r₀ ^ 2
              let Qminus : Set (ℝ × GKEK.Phase d) :=
                GKEK.kineticCylinder (r₀ / 4) (by norm_num [r₀])
                  (tMinus, GKEK.Phase.mk 0 0)
              let Qplus : Set (ℝ × GKEK.Phase d) :=
                GKEK.kineticCylinder (r₀ / 4) (by norm_num [r₀])
                  (tPlus, GKEK.Phase.mk 0 0)
              (∀ᵐ z ∂volume.restrict Q, ‖Bε z‖ ≤ Bstar) ∧
              GKEK.IsWeakSolution Q
                (fun _ => γ • ContinuousLinearMap.id ℝ (GKEK.Pos d))
                Bε (fun _ => ε / Mδ) fδ ∧
              GKEK.IsKineticCylinderH 1 (by norm_num)
                (tPlus, GKEK.Phase.mk 0 0) fδ ∧
              (0, GKEK.Phase.mk 0 0) ∈ interior Qminus ∧
              Qminus ⊆ closure Q ∧ Qplus ⊆ closure Q ∧
              sInf {a : ℝ | ∀ᵐ z ∂volume.restrict Qminus, fδ z ≤ a} ≤
                C * (sSup {a : ℝ | ∀ᵐ z ∂volume.restrict Qplus, a ≤ fδ z} + ε / Mδ) ∧
              |Tcont x₀| ≤
                Mδ * C * (sSup {a : ℝ | ∀ᵐ z ∂volume.restrict Qplus, a ≤ fδ z} +
                  ε / Mδ) + δ := by
  classical
  obtain ⟨K', hK'compact, hK'D, ε₁, hε₁pos, hε₁le, Bstar, hBstar, hcore⟩ :=
    GKEK.Internal.Wells.thermal_rescaled_equation U hUlip γ hγ K D hK hKD hDopen
      Q hQopen hQbounded 1 (by norm_num) hQtime
  let Λ : ℝ := max γ Bstar
  obtain ⟨ζ, C, hζ, hζle, hCpos, hHarnack⟩ :=
    GKEK.Internal.Regularity.weakHarnackTheorem hd γ Λ
  refine ⟨ε₁, hε₁le, hε₁pos, Bstar, C, hBstar, hCpos, ?_⟩
  intro x₀ hx₀ ε hε hεle
  let Φ := GKEK.Internal.Wells.thermalRescaling x₀ (-1) ε (Or.inr rfl) hε
    (le_trans hεle hε₁le)
  have hselected := hcore x₀ hx₀ .forward (-1) (Or.inr rfl)
    (by exact Or.inl ⟨rfl, rfl⟩) ε hε hεle
  have hphase : (fun z : ℝ × GKEK.Phase d => (Φ z).2) '' Q ⊆ K' := by
    rintro y ⟨z, hz, rfl⟩
    exact hselected.1 z hz
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.fst z.2)
    fun_prop
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.snd z.2)
    fun_prop
  have hQexpr : Continuous (fun z : ℝ × GKEK.Phase d =>
      x₀.q + (-1 * ε * z.1) • x₀.p + (-1 * ε ^ 2) • z.2.q) := by
    exact ((continuous_const : Continuous (fun _ : ℝ × GKEK.Phase d => x₀.q)).add
      (((continuous_const : Continuous (fun _ : ℝ × GKEK.Phase d => (-1 * ε : ℝ))).mul
        continuous_fst).smul
          (continuous_const : Continuous (fun _ : ℝ × GKEK.Phase d => x₀.p)))).add
      ((continuous_const : Continuous (fun _ : ℝ × GKEK.Phase d => (-1 * ε ^ 2 : ℝ))).smul hq)
  have hPexpr : Continuous (fun z : ℝ × GKEK.Phase d => x₀.p + ε • z.2.p) := by
    exact (continuous_const : Continuous (fun _ : ℝ × GKEK.Phase d => x₀.p)).add
      ((continuous_const : Continuous (fun _ : ℝ × GKEK.Phase d => ε)).smul hp)
  have hphaseMap : Continuous (fun z : ℝ × GKEK.Phase d =>
      GKEK.Phase.mk
        (x₀.q + (-1 * ε * z.1) • x₀.p + (-1 * ε ^ 2) • z.2.q)
        (x₀.p + ε • z.2.p)) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.toLp 2
      (x₀.q + (-1 * ε * z.1) • x₀.p + (-1 * ε ^ 2) • z.2.q,
        x₀.p + ε • z.2.p))
    exact (WithLp.prod_continuous_toLp 2 _ _).comp (hQexpr.prodMk hPexpr)
  have hcont : Continuous (fun z : ℝ × GKEK.Phase d => (Φ z).2) := by
    simpa [Φ, GKEK.Internal.Wells.thermalRescaling] using hphaseMap
  have hphaseClosure : (fun z : ℝ × GKEK.Phase d => (Φ z).2) '' closure Q ⊆ K' := by
    exact (image_closure_subset_closure_image hcont).trans
      (closure_minimal hphase hK'compact.isClosed)
  have himage : Set.image Φ (closure Q) ⊆ {z : ℝ × GKEK.Phase d | z.2 ∈ D} := by
    rintro z ⟨y, hy, rfl⟩
    exact hK'D (hphaseClosure ⟨y, hy, rfl⟩)
  refine ⟨himage, ?_⟩
  intro T Tcont hTcont hTae Tε hSob hWeak hTnonneg hTtie δ Mδ hδ hMδ
  dsimp only
  let fδ : ℝ × GKEK.Phase d → ℝ := fun z => (Tε (Φ z).2 + δ) / Mδ
  let Bε : ℝ × GKEK.Phase d → GKEK.Pos d :=
    fun z => -gradient U (Φ z).2.q - γ • (Φ z).2.p
  let r₀ : ℝ := 1 / 20
  let tMinus : ℝ := (1 / 32 : ℝ) * r₀ ^ 2
  let tPlus : ℝ := (19 / 8 + 1 / 32 : ℝ) * r₀ ^ 2
  let Qminus : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (r₀ / 4) (by norm_num [r₀])
      (tMinus, GKEK.Phase.mk 0 0)
  let Qplus : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (r₀ / 4) (by norm_num [r₀])
      (tPlus, GKEK.Phase.mk 0 0)
  have hQopenEq : Q = GKEK.kineticOpenCylinder 1 (by norm_num)
      (tPlus, GKEK.Phase.mk 0 0) := by
    simpa [tPlus, r₀] using hQeq
  have hclosedMeasure : volume.restrict
      (GKEK.kineticCylinder 1 (by norm_num)
        (tPlus, GKEK.Phase.mk 0 0)) = volume.restrict Q :=
    poissonThermalClosedCylinderMeasureEq Q 1 (by norm_num) tPlus hQopenEq
  have hSobKeep : GKEK.MomentumSobolevOn D Tε := hSob
  obtain ⟨Gphase, hSobG⟩ := hSobKeep
  have hTmemK : MemLp Tε (2 : ℝ≥0∞) (volume.restrict K') :=
    hSobG.2.2.1 K' hK'compact hK'D
  have hTaeK : AEMeasurable Tε (volume.restrict K') :=
    hTmemK.aestronglyMeasurable.aemeasurable
  let negativeTest : ℝ → ℝ≥0∞ := fun x => if x < 0 then 1 else 0
  have hnegativeTestMeas : Measurable negativeTest := by
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const
  let negativeIndicator : GKEK.Phase d → ℝ≥0∞ := negativeTest ∘ Tε
  have hnegativeIndicatorAe : AEMeasurable negativeIndicator
      (volume.restrict K') := hnegativeTestMeas.comp_aemeasurable hTaeK
  have hnonnegK : ∀ᵐ y ∂volume.restrict K', 0 ≤ Tε y :=
    ae_mono (Measure.restrict_mono_set volume hK'D) hTnonneg
  have hnegativeIndicatorZero : negativeIndicator =ᵐ[volume.restrict K'] 0 := by
    filter_upwards [hnonnegK] with y hy
    simp [negativeIndicator, negativeTest, not_lt_of_ge hy]
  have hnegativeIntegralZero :
      ∫⁻ y, negativeIndicator y ∂volume.restrict K' = 0 := by
    calc
      ∫⁻ y, negativeIndicator y ∂volume.restrict K' =
          ∫⁻ y, (0 : ℝ≥0∞) ∂volume.restrict K' :=
        lintegral_congr_ae hnegativeIndicatorZero
      _ = 0 := by simp
  let F : ℝ × GKEK.Phase d → GKEK.Phase d := fun z => (Φ z).2
  have hFmeas : Measurable F := by
    change Measurable (fun z : ℝ × GKEK.Phase d => (Φ z).2)
    exact hcont.measurable
  let μ : Measure (GKEK.Phase d) := Measure.map F (volume.restrict Q)
  have hFac : μ ≪ volume.restrict K' := by
    intro A hA0
    let A' : Set (GKEK.Phase d) := toMeasurable (volume.restrict K') A
    have hA'meas : MeasurableSet A' := measurableSet_toMeasurable _ _
    have hAsub : A ⊆ A' := subset_toMeasurable _ _
    have hA'zero : volume.restrict K' A' = 0 := by
      rw [measure_toMeasurable]
      exact hA0
    let indicator : GKEK.Phase d → ℝ≥0∞ := A'.indicator 1
    have hindicatorMeas : Measurable indicator := Measurable.indicator
      measurable_const hA'meas
    have hindicatorIntegral :
        ∫⁻ y, indicator y ∂volume.restrict K' = 0 := by
      calc
        ∫⁻ y, indicator y ∂volume.restrict K' =
            volume.restrict K' A' := by
          simpa [indicator] using
            (lintegral_indicator_one₀
              (μ := volume.restrict K') hA'meas.nullMeasurableSet)
        _ = 0 := hA'zero
    have hthermal := GKEK.Internal.Wells.thermal_norm x₀ (-1) ε 1
      (Or.inr rfl) hε (le_trans hεle hε₁le) (by norm_num) Q hQopen hQbounded
      hQtime K' (by
        intro z hz
        exact hselected.1 z hz) indicator hindicatorMeas.aemeasurable
    have hleft : ∫⁻ z, indicator (F z) ∂volume.restrict Q ≤ 0 := by
      simpa [hindicatorIntegral] using hthermal
    have hmap : ∫⁻ z, indicator (F z) ∂volume.restrict Q = μ A' := by
      rw [← lintegral_map' hindicatorMeas.aemeasurable hFmeas.aemeasurable]
      simpa [indicator] using
        (lintegral_indicator_one₀ (μ := μ) hA'meas.nullMeasurableSet)
    rw [hmap] at hleft
    have hA'μzero : μ A' = 0 := le_antisymm hleft (by positivity)
    exact le_antisymm (le_trans (measure_mono hAsub) (le_of_eq hA'μzero))
      (by positivity)
  have hnegativeIndicatorMap : AEMeasurable negativeIndicator μ :=
    hnegativeIndicatorAe.mono_ac hFac
  have hnegativePullBound := GKEK.Internal.Wells.thermal_norm x₀ (-1) ε 1
    (Or.inr rfl) hε (le_trans hεle hε₁le) (by norm_num) Q hQopen hQbounded
    hQtime K' (by
      intro z hz
      exact hselected.1 z hz) negativeIndicator hnegativeIndicatorAe
  have hnegativePullMeas : AEMeasurable
      (fun z : ℝ × GKEK.Phase d => negativeIndicator (Φ z).2)
      (volume.restrict Q) :=
    hnegativeIndicatorMap.comp_aemeasurable hFmeas.aemeasurable
  have hnegativePullZero : ∀ᵐ z ∂volume.restrict Q,
      negativeIndicator (Φ z).2 = 0 := by
    have hzero : ∫⁻ z, negativeIndicator (Φ z).2 ∂volume.restrict Q = 0 := by
      have hle : ∫⁻ z, negativeIndicator (Φ z).2 ∂volume.restrict Q ≤ 0 := by
        simpa [hnegativeIntegralZero] using hnegativePullBound
      exact le_antisymm hle (by positivity)
    exact (lintegral_eq_zero_iff' hnegativePullMeas).mp hzero
  have hTnonnegPull : ∀ᵐ z ∂volume.restrict Q, 0 ≤ Tε (Φ z).2 := by
    filter_upwards [hnegativePullZero] with z hz
    by_contra hnot
    have hneg : Tε (Φ z).2 < 0 := lt_of_not_ge hnot
    have hone : negativeIndicator (Φ z).2 = 1 := by
      simp [negativeIndicator, negativeTest, hneg]
    rw [hz] at hone
    norm_num at hone
  have hTnonnegClosed : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder 1 (by norm_num)
        (tPlus, GKEK.Phase.mk 0 0)), 0 ≤ Tε (Φ z).2 := by
    rw [hclosedMeasure]
    exact hTnonnegPull
  have hnormNonneg : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder 1 (by norm_num)
        (tPlus, GKEK.Phase.mk 0 0)), 0 ≤ fδ z := by
    filter_upwards [hTnonnegClosed] with z hz
    dsimp [fδ]
    positivity
  let A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d :=
    fun _ => γ • ContinuousLinearMap.id ℝ (GKEK.Pos d)
  let B0 : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => if z ∈ Q then Bε z else 0
  let S0 : ℝ × GKEK.Phase d → ℝ := fun _ => ε
  let u : ℝ × GKEK.Phase d → ℝ := fun z => Tε (Φ z).2
  let a : ℝ := Mδ⁻¹
  have hgradMeas : Measurable (gradient U) := by
    unfold gradient
    fun_prop
  have hBmeas : Measurable Bε := by
    change Measurable (fun z : ℝ × GKEK.Phase d =>
      -gradient U ((Φ z).2.q) - γ • (Φ z).2.p)
    have hqPhase : Continuous (fun x : GKEK.Phase d => WithLp.fst x) := by fun_prop
    have hpPhase : Continuous (fun x : GKEK.Phase d => WithLp.snd x) := by fun_prop
    exact (hgradMeas.comp (hqPhase.measurable.comp hcont.measurable)).neg |>.sub
      ((hpPhase.measurable.comp hcont.measurable).const_smul γ)
  have hB0meas : Measurable B0 := by
    dsimp [B0]
    exact Measurable.ite hQopen.measurableSet hBmeas measurable_const
  have hB0on : ∀ᵐ z ∂volume.restrict Q, ‖Bε z‖ ≤ Bstar := by
    simpa [Φ] using hselected.2.1
  have hB0bound : ∀ᵐ z ∂volume, ‖B0 z‖ ≤ Bstar := by
    have hB0on' : ∀ᵐ z ∂volume, z ∈ Q → ‖Bε z‖ ≤ Bstar :=
      (ae_restrict_iff' hQopen.measurableSet).1 hB0on
    filter_upwards [hB0on'] with z hz
    by_cases hzQ : z ∈ Q
    · simpa [B0, hzQ] using hz hzQ
    · simp [B0, hzQ, hBstar]
  have hcoef0 : GKEK.Internal.Regularity.CoefficientClass γ Λ A B0 S0 := by
    exact poissonThermalCoefficientClass γ Bstar ε hγ B0 hB0meas hB0bound
  have hcoefNeg : GKEK.Internal.Regularity.CoefficientClass γ Λ A B0
      (fun z => -S0 z) := by
    simpa [S0] using poissonThermalCoefficientClass γ Bstar (-ε) hγ B0 hB0meas hB0bound
  have hcoefScaled : GKEK.Internal.Regularity.CoefficientClass γ Λ A B0
      (fun z => a * S0 z) := by
    simpa [S0] using poissonThermalCoefficientClass γ Bstar (a * ε) hγ B0 hB0meas hB0bound
  have h1LEB : GKEK.LocallyEssentiallyBoundedOn volume D (fun _ => (1 : ℝ)) := by
    intro J hJ hJD
    change GKEK.EssentiallyBoundedOn volume J (fun _ => (1 : ℝ))
    unfold GKEK.EssentiallyBoundedOn
    change MemLp (fun _ : GKEK.Phase d => (1 : ℝ)) ⊤ (volume.restrict J)
    letI poissonThermalFiniteJ : IsFiniteMeasure (volume.restrict J) :=
      ⟨by simpa using hJ.measure_lt_top⟩
    exact memLp_const 1
  rcases hselected.2.2.1 Tε (fun _ => (1 : ℝ)) hSob h1LEB hWeak with
    ⟨G, huLp, hGLp, hEq⟩
  have hEq' : GKEK.KineticLocalWeakEquation Q γ 1 Bε S0 u G := by
    simpa [Bε, S0, u, Φ, GKEK.Internal.Wells.thermalRescaling] using hEq
  have hB0eq : ∀ z ∈ Q, B0 z = Bε z := by
    intro z hz
    simp [B0, hz]
  have hEq0 : GKEK.KineticLocalWeakEquation Q γ 1 B0 S0 u G :=
    poissonThermalEquationChangeDrift Q γ Bε B0 S0 u G hEq' (by
      intro z hz
      exact hB0eq z hz) hQopen
  have hsol0 : GKEK.IsWeakSolution Q A B0 S0 u :=
    poissonThermalWeakSolutionOfEquation Q γ B0 S0 u G hEq0
  have hspace0 : u ∈ GKEK.HSpace Q := ⟨G, hEq0.1⟩
  have hS0 : LocallyIntegrableOn S0 Q volume := locallyIntegrableOn_const ε
  have ha : 0 < a := by dsimp [a]; exact inv_pos.mpr hMδ
  have hsolShift : GKEK.IsWeakSolution Q A B0 (fun z => a * S0 z)
      (fun z => a * (u z + δ)) :=
    poissonThermalAffineWeakSolution Q hQopen γ Λ A B0 S0 u δ a ha
      hcoef0 hcoefNeg hcoefScaled hS0 hsol0 hspace0
  have hsolShiftBε := poissonThermalWeakSolutionChangeDrift Q hQopen A B0 Bε
    (fun z => a * S0 z) (fun z => a * (u z + δ)) hB0eq hsolShift
  have hsolutionNorm : GKEK.IsWeakSolution Q A Bε
      (fun _ => ε / Mδ) fδ := by
    convert hsolShiftBε using 1 <;> ext z <;> dsimp [a, S0, u, fδ] <;> ring
  let β : ℝ → ℝ := fun x => a * (x + δ)
  have hβ : ContDiff ℝ 2 β := by fun_prop
  have hβderiv : ∀ x, deriv β x = a := by
    intro x
    have h := ((hasDerivAt_id x).add_const δ).const_mul a
    have h' : HasDerivAt β a x := by simpa [β] using h
    exact h'.deriv
  have hβbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv β x| ≤ C := by
    refine ⟨|a|, abs_nonneg a, ?_⟩
    intro x
    rw [hβderiv]
  have hgradβ := GKEK.Internal.Regularity.smoothConvexWeakMomentumGradient
    hQopen hEq.1 hβ hβbound
  have hgradF : GKEK.HasWeakMomentumGradientSpacetimeOn Q fδ
      (fun z => a • G z) := by
    convert hgradβ using 1
    all_goals
      ext z
      simp [β, a, fδ, hβderiv]
    ring
  have hQfinite : volume Q < ⊤ :=
    lt_of_le_of_lt (measure_mono subset_closure) hQcompact.measure_lt_top
  letI poissonThermalFiniteQ : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by simpa using hQfinite⟩
  have hvalueLp : MemLp fδ (2 : ℝ≥0∞) (volume.restrict Q) := by
    have hshift : MemLp (fun z => u z + δ) (2 : ℝ≥0∞)
        (volume.restrict Q) := huLp.add (memLp_const δ)
    convert hshift.const_mul a using 1
    ext z
    dsimp [a, fδ]
    ring
  have hgradLp : MemLp (fun z => a • G z) (2 : ℝ≥0∞)
      (volume.restrict Q) := hGLp.const_smul a
  have hHfinal : GKEK.IsKineticCylinderH 1 (by norm_num)
      (tPlus, GKEK.Phase.mk 0 0) fδ := by
    refine ⟨fun z => a • G z, ?_, ?_, ?_⟩
    · simpa [hclosedMeasure] using hvalueLp
    · simpa [hclosedMeasure] using hgradLp
    · simpa [hQopenEq] using hgradF
  have hQminusSub : Qminus ⊆ Q := by
    rw [hQopenEq]
    intro z hz
    have hzsmall : tMinus - (r₀ / 4) ^ 2 < z.1 ∧ z.1 ≤ tMinus ∧
        ‖z.2.q‖ < (r₀ / 4) ^ 3 ∧ ‖z.2.p‖ < r₀ / 4 := by
      simpa [Qminus, GKEK.kineticCylinder, GKEK.Phase.q,
        GKEK.Phase.p, GKEK.Phase.mk] using hz
    have hlo : tPlus - 1 < z.1 := by
      exact (by norm_num [tPlus, tMinus, r₀] :
        tPlus - 1 < tMinus - (r₀ / 4) ^ 2).trans hzsmall.1
    have hhi : z.1 < tPlus :=
      lt_of_le_of_lt hzsmall.2.1 (by norm_num [tPlus, tMinus, r₀])
    have hq : ‖z.2.q‖ < (1 : ℝ) :=
      lt_trans hzsmall.2.2.1 (by norm_num [r₀])
    have hp : ‖z.2.p‖ < (1 : ℝ) :=
      lt_trans hzsmall.2.2.2 (by norm_num [r₀])
    simpa [GKEK.kineticOpenCylinder, GKEK.Phase.q,
      GKEK.Phase.p, GKEK.Phase.mk] using ⟨hlo, hhi, hq, hp⟩
  have hQplusSub : Qplus ⊆ closure Q := by
    rw [hQopenEq]
    have hsmallInLarge : Qplus ⊆ GKEK.kineticCylinder 1 (by norm_num)
        (tPlus, (0 : GKEK.Phase d)) := by
      intro z hz
      have hzsmall : tPlus - (r₀ / 4) ^ 2 < z.1 ∧ z.1 ≤ tPlus ∧
          ‖z.2.q‖ < (r₀ / 4) ^ 3 ∧ ‖z.2.p‖ < r₀ / 4 := by
        simpa [Qplus, GKEK.kineticCylinder, GKEK.Phase.q,
          GKEK.Phase.p, GKEK.Phase.mk] using hz
      have hlo : tPlus - 1 < z.1 :=
        lt_trans (by norm_num [r₀]) hzsmall.1
      have hq : ‖z.2.q‖ < (1 : ℝ) :=
        lt_trans hzsmall.2.2.1 (by norm_num [r₀])
      have hp : ‖z.2.p‖ < (1 : ℝ) :=
        lt_trans hzsmall.2.2.2 (by norm_num [r₀])
      simpa [GKEK.kineticCylinder, GKEK.Phase.q,
        GKEK.Phase.p, GKEK.Phase.mk] using
        ⟨hlo, hzsmall.2.1, hq, hp⟩
    exact hsmallInLarge.trans
      (poissonThermalClosedCylinderInClosureOpen (d := d) (by norm_num) tPlus)
  let Uminus := GKEK.kineticOpenCylinder (r₀ / 4) (by norm_num [r₀])
    (tMinus, (0 : GKEK.Phase d))
  have hUminusOpen : IsOpen Uminus :=
    poissonThermalOpenCylinderIsOpen (r₀ / 4) (by norm_num [r₀]) tMinus
  have hUminusSub : Uminus ⊆ Qminus := by
    intro z hz
    have hz' : tMinus - (r₀ / 4) ^ 2 < z.1 ∧ z.1 < tMinus ∧
        ‖z.2.q‖ < (r₀ / 4) ^ 3 ∧ ‖z.2.p‖ < r₀ / 4 := by
      simpa [Uminus, GKEK.kineticOpenCylinder, GKEK.Phase.q,
        GKEK.Phase.p, GKEK.Phase.mk] using hz
    simpa [Qminus, GKEK.kineticCylinder, GKEK.Phase.q,
      GKEK.Phase.p, GKEK.Phase.mk] using
      ⟨hz'.1, hz'.2.1.le, hz'.2.2.1, hz'.2.2.2⟩
  have hzeroOpen : (0, GKEK.Phase.mk 0 0) ∈ Uminus := by
    norm_num [Uminus, GKEK.kineticOpenCylinder, GKEK.Phase.q,
      GKEK.Phase.p, GKEK.Phase.mk, tMinus, r₀]
  have hzeroInterior : (0, GKEK.Phase.mk 0 0) ∈ interior Qminus := by
    apply (mem_interior_iff_mem_nhds).2
    exact Filter.mem_of_superset (hUminusOpen.mem_nhds hzeroOpen) hUminusSub
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Bε, Φ, GKEK.Internal.Wells.thermalRescaling] using hselected.2.1
  · exact hsolutionNorm
  · exact hHfinal
  · exact hzeroInterior
  · exact hQminusSub.trans subset_closure
  · exact hQplusSub
  · -- Pull the normalized Harnack estimate back to the translated earlier
    -- cylinder, then use the positivity on the ambient cylinder to bound its infimum.
    let zc : ℝ × GKEK.Phase d := (tPlus, GKEK.Phase.mk 0 0)
    let Ψ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
      GKEK.kolmogorovMul zc (GKEK.kineticDilation 1 (by norm_num) z)
    let A₁ := fun z => A (Ψ z)
    let B₁ := fun z => 1 • B0 (Ψ z)
    let S₁ : ℝ × GKEK.Phase d → ℝ := fun _ => a * ε
    let f₁ := fun z => a * (u (Ψ z) + δ)
    have hsolOpen : GKEK.IsWeakSolution
        (GKEK.kineticOpenCylinder 1 (by norm_num) zc) A B0
        (fun z => a * S0 z) (fun z => a * (u z + δ)) := by
      simpa [hQopenEq] using hsolShift
    have hscale : (fun z => a * (u z + δ)) = fδ := by
      funext z
      dsimp [a, u, fδ]
      field_simp
    have hscalePoint (z : ℝ × GKEK.Phase d) :
        a * (u z + δ) = fδ z := congrFun hscale z
    have hpullH : GKEK.IsKineticCylinderH 1 (by norm_num) zc
        (fun z => a * (u z + δ)) := by
      simpa only [← hscale] using hHfinal
    have hpull := GKEK.Internal.Regularity.kineticPullback
      γ Λ 1 (by norm_num) zc A B0 (fun z => a * S0 z)
      (fun z => a * (u z + δ))
      hcoefScaled hpullH
    rcases hpull with ⟨_, _, hcoefPull, _, _, hsolPull, hHunit, _, _, _, _, _, _, _, hsmall⟩
    have hcoefUnit : GKEK.Internal.Regularity.CoefficientClass γ Λ A₁ B₁ S₁ := by
      simpa [A₁, B₁, S₁, Ψ, GKEK.kolmogorovMul,
        GKEK.kineticDilation, one_mul, max_self] using hcoefPull
    have hsolUnit : GKEK.IsWeakSolution
        (GKEK.kineticOpenCylinder 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)) A₁ B₁ S₁ f₁ := by
      have h := hsolPull.mp hsolOpen
      simpa [A₁, B₁, S₁, f₁, Ψ, GKEK.kolmogorovMul,
        GKEK.kineticDilation, max_self, A, S0] using h
    have hunitMeas : MeasurableSet (GKEK.kineticCylinder (d := d) 1
        (by norm_num) (tPlus, GKEK.Phase.mk 0 0)) :=
      poissonThermalClosedCylinderMeasurable 1 (by norm_num) tPlus
    have hunit0Meas : MeasurableSet (GKEK.kineticCylinder (d := d) 1
        (by norm_num) (0, GKEK.Phase.mk 0 0)) :=
      poissonThermalClosedCylinderMeasurable 1 (by norm_num) 0
    have hnonnegGlobal : ∀ᵐ z : ℝ × GKEK.Phase d ∂volume,
        z ∈ GKEK.kineticCylinder 1 (by norm_num) zc → 0 ≤ fδ z :=
      (ae_restrict_iff' hunitMeas).1 hnormNonneg
    have htranslateNonneg : ∀ᵐ z : ℝ × GKEK.Phase d ∂volume,
        (tPlus + z.1, z.2) ∈ GKEK.kineticCylinder 1 (by norm_num) zc →
          0 ≤ fδ (tPlus + z.1, z.2) := by
      exact (poissonThermalTimeTranslatePreserving (d := d) tPlus).quasiMeasurePreserving.ae
        hnonnegGlobal
    have hnonnegUnit : ∀ᵐ z ∂volume.restrict
        (GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)), 0 ≤ f₁ z := by
      apply (ae_restrict_iff' hunit0Meas).2
      filter_upwards [htranslateNonneg] with z hz hzmem
      have hmem : (tPlus + z.1, z.2) ∈
          GKEK.kineticCylinder 1 (by norm_num) zc := by
        have hform : -1 < z.1 ∧ z.1 ≤ 0 ∧
            ‖z.2.q‖ < 1 ∧ ‖z.2.p‖ < 1 := by
          simpa [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
            GKEK.Phase.mk, zc] using hzmem
        simpa [GKEK.kineticCylinder, GKEK.Phase.q,
          GKEK.Phase.p, GKEK.Phase.mk, zc] using
          (show tPlus - 1 < tPlus + z.1 ∧ tPlus + z.1 ≤ tPlus ∧
              ‖z.2.q‖ < 1 ∧ ‖z.2.p‖ < 1 from by
            constructor
            · linarith [hform.1]
            · constructor
              · linarith [hform.2.1]
              · exact ⟨hform.2.2.1, hform.2.2.2⟩)
      have hΨ : Ψ z = (tPlus + z.1, z.2) := by
        apply Prod.ext
        · simp [Ψ, zc, GKEK.kolmogorovMul, GKEK.kineticDilation]
        · apply WithLp.ofLp_injective
          simp [Ψ, zc, GKEK.kolmogorovMul, GKEK.kineticDilation,
            GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]; rfl
      have hpos := hz hmem
      have hpos' : 0 ≤ a * (u (tPlus + z.1, z.2) + δ) := by
        rw [hscalePoint]
        exact hpos
      change 0 ≤ a * (u (Ψ z) + δ)
      rw [hΨ]
      exact hpos'
    have hstrong0 := (hHarnack A₁ B₁ S₁ f₁ hcoefUnit).2 hsolUnit hHunit hnonnegUnit
    have hunitVol : 0 < volume (GKEK.kineticCylinder (d := d) 1
        (by norm_num) (0, GKEK.Phase.mk 0 0)) :=
      poissonThermalCylinderVolumePositive (d := d) (r := 1) (t := 0) (by norm_num)
    have hunitRestrictNe : volume.restrict (GKEK.kineticCylinder (d := d) 1
        (by norm_num) (0, GKEK.Phase.mk 0 0)) ≠ 0 := by
      intro hz
      have hz' := congrArg (fun μ : Measure (ℝ × GKEK.Phase d) => μ Set.univ) hz
      have hzero : volume (GKEK.kineticCylinder (d := d) 1
          (by norm_num) (0, GKEK.Phase.mk 0 0)) = 0 := by
        simpa using hz'
      exact (ne_of_gt hunitVol) hzero
    have hSNorm : (eLpNorm S₁ ⊤ (volume.restrict
        (GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)))).toReal = ε / Mδ := by
      have hconst : S₁ = fun _ : ℝ × GKEK.Phase d => a * ε := by
        funext z
        rfl
      rw [hconst, eLpNorm_const (a * ε) (by norm_num) hunitRestrictNe]
      have habs : |a| * |ε| = ε / Mδ := by
        rw [abs_of_pos ha, abs_of_pos hε]
        dsimp [a]
        field_simp
      simp [habs]
    let R : ℝ := C * (sSup {b : ℝ | ∀ᵐ z ∂volume.restrict Qplus, b ≤ fδ z} +
      ε / Mδ)
    have hsmallOut := hsmall (r₀ / 4) (by positivity) (by norm_num [r₀])
    rcases hsmallOut with ⟨_, _, _, _, _, _, _, hbound⟩
    have hplusEquiv : ∀ b : ℝ,
        ((∀ᵐ z ∂volume.restrict Qplus, b ≤ fδ z) ↔
          (∀ᵐ z ∂volume.restrict
            (GKEK.kineticCylinder (d := d) (r₀ / 4) (by positivity)
              (0, GKEK.Phase.mk 0 0)), b ≤ f₁ z)) := by
      intro b
      simpa only [Qplus, zc, f₁, Ψ, GKEK.kolmogorovMul,
        GKEK.kineticDilation, div_one, ← hscalePoint] using (hbound b).2 b
    have hsupEq : sSup {b : ℝ | ∀ᵐ z ∂volume.restrict Qplus, b ≤ fδ z} =
        sSup {b : ℝ | ∀ᵐ z ∂volume.restrict
          (GKEK.kineticCylinder (d := d) (r₀ / 4) (by positivity)
            (0, GKEK.Phase.mk 0 0)), b ≤ f₁ z} := by
      congr 1
      ext b
      exact hplusEquiv b
    have hstrong : ∀ᵐ z ∂volume.restrict
        (GKEK.kineticCylinder (d := d) (r₀ / 4) (by positivity)
          (-19 / 8 * r₀ ^ 2, GKEK.Phase.mk 0 0)), f₁ z ≤ R := by
      simpa [r₀, R, hsupEq, hSNorm] using hstrong0
    have hpastMeas : MeasurableSet (GKEK.kineticCylinder (d := d) (r₀ / 4)
        (by positivity) (-19 / 8 * r₀ ^ 2, GKEK.Phase.mk 0 0)) :=
      poissonThermalClosedCylinderMeasurable (r₀ / 4) (by positivity)
        (-19 / 8 * r₀ ^ 2)
    have hQminusMeas : MeasurableSet Qminus :=
      poissonThermalClosedCylinderMeasurable (r₀ / 4) (by norm_num [r₀]) tMinus
    have hstrongGlobal : ∀ᵐ z : ℝ × GKEK.Phase d ∂volume,
        z ∈ GKEK.kineticCylinder (d := d) (r₀ / 4) (by positivity)
          (-19 / 8 * r₀ ^ 2, GKEK.Phase.mk 0 0) → f₁ z ≤ R :=
      (ae_restrict_iff' hpastMeas).1 hstrong
    have htranslateStrong : ∀ᵐ z : ℝ × GKEK.Phase d ∂volume,
        (-tPlus + z.1, z.2) ∈
          GKEK.kineticCylinder (d := d) (r₀ / 4) (by positivity)
            (-19 / 8 * r₀ ^ 2, GKEK.Phase.mk 0 0) →
          f₁ (-tPlus + z.1, z.2) ≤ R := by
      exact (poissonThermalTimeTranslatePreserving (d := d) (-tPlus)).quasiMeasurePreserving.ae
        hstrongGlobal
    have hstrongMinus : ∀ᵐ z ∂volume.restrict Qminus, fδ z ≤ R := by
      apply (ae_restrict_iff' hQminusMeas).2
      filter_upwards [htranslateStrong] with z hz hzmem
      have hmem : (-tPlus + z.1, z.2) ∈
          GKEK.kineticCylinder (d := d) (r₀ / 4) (by positivity)
            (-19 / 8 * r₀ ^ 2, GKEK.Phase.mk 0 0) := by
        have hform : tMinus - (r₀ / 4) ^ 2 < z.1 ∧ z.1 ≤ tMinus ∧
            ‖z.2.q‖ < (r₀ / 4) ^ 3 ∧ ‖z.2.p‖ < r₀ / 4 := by
          simpa [Qminus, GKEK.kineticCylinder, GKEK.Phase.q,
            GKEK.Phase.p, GKEK.Phase.mk] using hzmem
        have hshift : tMinus - tPlus = -19 / 8 * r₀ ^ 2 := by
          dsimp [tMinus, tPlus]
          ring
        have hlo : tPlus + (-19 / 8 * r₀ ^ 2 - (r₀ / 4) ^ 2) < z.1 := by
          rw [← hshift]
          linarith [hform.1]
        have hhi : z.1 ≤ tPlus + (-19 / 8 * r₀ ^ 2) := by
          rw [← hshift]
          linarith [hform.2.1]
        simpa [GKEK.kineticCylinder, GKEK.Phase.q,
          GKEK.Phase.p, GKEK.Phase.mk, hshift] using
          ⟨hlo, hhi, hform.2.2.1, hform.2.2.2⟩
      have hΨ : Ψ (-tPlus + z.1, z.2) = z := by
        apply Prod.ext
        · simp [Ψ, zc, GKEK.kolmogorovMul, GKEK.kineticDilation]
        · apply WithLp.ofLp_injective
          simp [Ψ, zc, GKEK.kolmogorovMul, GKEK.kineticDilation,
            GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]; rfl
      have hboundz := hz hmem
      change a * (u (Ψ (-tPlus + z.1, z.2)) + δ) ≤ R at hboundz
      rw [hΨ] at hboundz
      have hboundz' : fδ z ≤ R := by
        rw [← hscalePoint z]
        exact hboundz
      exact hboundz'
    have hQminusVol : 0 < volume Qminus :=
      poissonThermalCylinderVolumePositive (d := d) (r := r₀ / 4)
        (t := tMinus) (by norm_num [r₀])
    have hnonnegMinus : ∀ᵐ z ∂volume.restrict Qminus, 0 ≤ fδ z := by
      have hnonnegQ : ∀ᵐ z ∂volume.restrict Q, 0 ≤ fδ z := by
        rw [← hclosedMeasure]
        exact hnormNonneg
      exact ae_mono (Measure.restrict_mono_set volume hQminusSub) hnonnegQ
    have hBddBelow : BddBelow
        {b : ℝ | ∀ᵐ z ∂volume.restrict Qminus, fδ z ≤ b} := by
      refine ⟨0, ?_⟩
      intro b hb
      by_contra hnot
      have hbneg : b < 0 := lt_of_not_ge hnot
      have hfalse : ∀ᵐ z ∂volume.restrict Qminus, False := by
        filter_upwards [hnonnegMinus, hb] with z hnonneg hz
        have h0b : 0 ≤ b := le_trans hnonneg hz
        exact (not_lt_of_ge h0b) hbneg
      have hzero : volume Qminus = 0 := by
        have := (ae_iff).1 hfalse
        simpa using this
      exact (ne_of_gt hQminusVol) hzero
    refine ⟨csInf_le hBddBelow hstrongMinus, ?_⟩
    have hQplusInUnit : Qplus ⊆ GKEK.kineticCylinder 1 (by norm_num)
        (tPlus, (0 : GKEK.Phase d)) := by
      intro z hz
      have hzsmall : tPlus - (r₀ / 4) ^ 2 < z.1 ∧ z.1 ≤ tPlus ∧
          ‖z.2.q‖ < (r₀ / 4) ^ 3 ∧ ‖z.2.p‖ < r₀ / 4 := by
        simpa [Qplus, GKEK.kineticCylinder, GKEK.Phase.q,
          GKEK.Phase.p, GKEK.Phase.mk] using hz
      have hlo : tPlus - 1 < z.1 := lt_trans (by norm_num [r₀]) hzsmall.1
      have hq : ‖z.2.q‖ < (1 : ℝ) := lt_trans hzsmall.2.2.1 (by norm_num [r₀])
      have hp : ‖z.2.p‖ < (1 : ℝ) := lt_trans hzsmall.2.2.2 (by norm_num [r₀])
      simpa [GKEK.kineticCylinder, GKEK.Phase.q,
        GKEK.Phase.p, GKEK.Phase.mk] using ⟨hlo, hzsmall.2.1, hq, hp⟩
    have hQplusVol : 0 < volume Qplus :=
      poissonThermalCylinderVolumePositive (d := d) (r := r₀ / 4)
        (t := tPlus) (by norm_num [r₀])
    have hQplusRestrictNe : volume.restrict Qplus ≠ 0 := by
      intro hz
      have hz' := congrArg (fun μ : Measure (ℝ × GKEK.Phase d) => μ Set.univ) hz
      have hzero : volume Qplus = 0 := by simpa using hz'
      exact (ne_of_gt hQplusVol) hzero
    have hLaterBdd : BddAbove
        {b : ℝ | ∀ᵐ z ∂volume.restrict Qplus, b ≤ fδ z} :=
      GKEK.Internal.Regularity.ae_lowerBounds_bddAbove hQplusRestrictNe fδ
    have hnonnegUnitPlus : ∀ᵐ z ∂volume.restrict
        (GKEK.kineticCylinder 1 (by norm_num)
          (tPlus, GKEK.Phase.mk 0 0)), 0 ≤ fδ z := by
      exact hnormNonneg
    have hnonnegPlus : ∀ᵐ z ∂volume.restrict Qplus, 0 ≤ fδ z :=
      ae_mono (Measure.restrict_mono_set volume hQplusInUnit) hnonnegUnitPlus
    have hzeroLower : (0 : ℝ) ∈
        {b : ℝ | ∀ᵐ z ∂volume.restrict Qplus, b ≤ fδ z} := hnonnegPlus
    have hSupNonneg : 0 ≤
        sSup {b : ℝ | ∀ᵐ z ∂volume.restrict Qplus, b ≤ fδ z} :=
      le_csSup hLaterBdd hzeroLower
    have hRnonneg : 0 ≤ R := by
      dsimp [R]
      positivity
    let repErr : GKEK.Phase d → ℝ≥0∞ :=
      fun y => ENNReal.ofReal |Tcont y - Tε y|
    have hTcontK : AEStronglyMeasurable Tcont (volume.restrict K') :=
      (hTcont.mono hK'D).aestronglyMeasurable hK'compact.measurableSet
    have hTtieK : Tcont =ᵐ[volume.restrict K'] Tε :=
      ae_mono (Measure.restrict_mono_set volume hK'D) hTtie
    have hdiffK : AEStronglyMeasurable (fun y => Tcont y - Tε y)
        (volume.restrict K') := hTcontK.sub hTmemK.aestronglyMeasurable
    have hrepErrMeas : AEMeasurable repErr (volume.restrict K') := by
      have hnormMeas : AEStronglyMeasurable
          (fun y => ‖Tcont y - Tε y‖) (volume.restrict K') := hdiffK.norm
      have hmeas : AEMeasurable
          (fun y => ENNReal.ofReal ‖Tcont y - Tε y‖) (volume.restrict K') :=
        ENNReal.measurable_ofReal.comp_aemeasurable hnormMeas.aemeasurable
      simpa [repErr, Real.norm_eq_abs] using hmeas
    have hrepErrZero : repErr =ᵐ[volume.restrict K'] 0 := by
      filter_upwards [hTtieK] with y hy
      simp [repErr, hy]
    have hrepErrIntegralZero :
        ∫⁻ y, repErr y ∂volume.restrict K' = 0 := by
      calc
        ∫⁻ y, repErr y ∂volume.restrict K' =
            ∫⁻ y, (0 : ℝ≥0∞) ∂volume.restrict K' :=
          lintegral_congr_ae hrepErrZero
        _ = 0 := by simp
    have hrepErrThermal := GKEK.Internal.Wells.thermal_norm x₀ (-1) ε 1
      (Or.inr rfl) hε (le_trans hεle hε₁le) (by norm_num) Q hQopen hQbounded
      hQtime K' (by
        intro z hz
        exact hselected.1 z hz) repErr hrepErrMeas
    have hrepErrPullLe :
        ∫⁻ z, repErr (F z) ∂volume.restrict Q ≤ 0 := by
      have hthermal' := hrepErrThermal
      rw [hrepErrIntegralZero] at hthermal'
      simpa only [F, Φ, mul_zero] using hthermal'
    have hrepErrPullMeas : AEMeasurable
        (fun z : ℝ × GKEK.Phase d => repErr (F z)) (volume.restrict Q) :=
      (hrepErrMeas.mono_ac hFac).comp_aemeasurable hFmeas.aemeasurable
    have hrepErrPullZero : ∀ᵐ z ∂volume.restrict Q, repErr (F z) = 0 := by
      have hzero : ∫⁻ z, repErr (F z) ∂volume.restrict Q = 0 :=
        le_antisymm hrepErrPullLe (by positivity)
      exact (lintegral_eq_zero_iff' hrepErrPullMeas).mp hzero
    have hTtiePull : ∀ᵐ z ∂volume.restrict Q, Tcont (F z) = Tε (F z) := by
      filter_upwards [hrepErrPullZero] with z hz
      have hz' : ENNReal.ofReal |Tcont (F z) - Tε (F z)| = 0 := by
        simpa only [repErr] using hz
      have habs : |Tcont (F z) - Tε (F z)| = 0 := by
        apply le_antisymm (ENNReal.ofReal_eq_zero.mp hz')
        exact abs_nonneg _
      exact sub_eq_zero.mp (abs_eq_zero.mp habs)
    have hTcontNonnegQ : ∀ᵐ z ∂volume.restrict Q, 0 ≤ Tcont (F z) := by
      filter_upwards [hTtiePull, hTnonnegPull] with z hEq hnonneg
      rw [hEq]
      exact hnonneg
    have hUminusToQ : Uminus ⊆ Q := hUminusSub.trans hQminusSub
    have hUminusToClosure : Uminus ⊆ closure Q :=
      hUminusToQ.trans subset_closure
    have hFtoD : ∀ z ∈ Uminus, F z ∈ D := by
      intro z hz
      exact himage ⟨z, hUminusToClosure hz, rfl⟩
    have hchartCont : ContinuousOn (fun z => Tcont (F z)) Uminus :=
      hTcont.comp hcont.continuousOn hFtoD
    let gRep : ℝ × GKEK.Phase d → ℝ := fun z => Tcont (F z)
    let gNorm : ℝ × GKEK.Phase d → ℝ := fun z => (gRep z + δ) / Mδ
    have hgNormCont : ContinuousOn gNorm Uminus := by
      dsimp [gNorm, gRep]
      exact (hchartCont.add continuousOn_const).div_const Mδ
    have hnonnegUminus : ∀ᵐ z ∂volume.restrict Uminus, 0 ≤ gRep z :=
      ae_mono (Measure.restrict_mono_set volume hUminusToQ) hTcontNonnegQ
    have hEqMinus : ∀ᵐ z ∂volume.restrict Qminus, gNorm z = fδ z := by
      have hEqOnMinus : ∀ᵐ z ∂volume.restrict Qminus,
          Tcont (F z) = Tε (F z) :=
        ae_mono (Measure.restrict_mono_set volume hQminusSub) hTtiePull
      filter_upwards [hEqOnMinus] with z hz
      simp [gNorm, gRep, fδ, F, hz]
    have hgNormLeMinus : ∀ᵐ z ∂volume.restrict Qminus, gNorm z ≤ R := by
      filter_upwards [hEqMinus, hstrongMinus] with z heq hle
      rw [heq]
      simpa [gNorm, fδ] using hle
    have hgNormLeUminus : ∀ᵐ z ∂volume.restrict Uminus, gNorm z ≤ R :=
      ae_mono (Measure.restrict_mono_set volume hUminusSub) hgNormLeMinus
    have hpointUpper :=
      GKEK.Internal.Regularity.le_of_ae_restrict_of_continuousOn
        hUminusOpen hgNormCont continuousOn_const hgNormLeUminus
        (0, GKEK.Phase.mk 0 0) hzeroOpen
    have hpointNonneg :=
      GKEK.Internal.Regularity.le_of_ae_restrict_of_continuousOn
        hUminusOpen continuousOn_const hchartCont hnonnegUminus
        (0, GKEK.Phase.mk 0 0) hzeroOpen
    have hFzero : F (0, GKEK.Phase.mk 0 0) = x₀ := by
      apply WithLp.ofLp_injective
      simp only [F, Φ, GKEK.Internal.Wells.thermalRescaling,
        GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
        Equiv.coe_fn_mk, WithLp.ofLp_toLp,
        mul_zero, smul_zero, zero_smul, add_zero]
    have hpointUpper' : (Tcont x₀ + δ) / Mδ ≤ R := by
      simpa [gNorm, gRep, hFzero] using hpointUpper
    have hpointNonneg' : 0 ≤ Tcont x₀ := by
      simpa [gRep, hFzero] using hpointNonneg
    have hscaledPoint : Tcont x₀ + δ ≤ R * Mδ :=
      (div_le_iff₀ hMδ).mp hpointUpper'
    calc
      |Tcont x₀| = Tcont x₀ := abs_of_nonneg hpointNonneg'
      _ ≤ Mδ * C *
          (sSup {a : ℝ | ∀ᵐ z ∂volume.restrict Qplus, a ≤ fδ z} + ε / Mδ) + δ := by
        dsimp [R] at hscaledPoint
        nlinarith [hscaledPoint, hRnonneg, hδ]

end GKEK.Internal.Regularity

end
