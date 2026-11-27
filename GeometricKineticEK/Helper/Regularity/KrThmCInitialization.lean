/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrThmCParameters
public import GeometricKineticEK.Helper.Regularity.KrLemExpand

/-! # Initialization of the weak Harnack level estimate -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace GKEK.Internal.Regularity

private theorem cInitializationLowerBoundsBddAbove {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (Q : Set α) (hQ : 0 < μ Q) (f : α → ℝ) :
    BddAbove {a : ℝ | ∀ᵐ z ∂μ.restrict Q, a ≤ f z} := by
  classical
  let T : ℕ → Set α := fun n => Q ∩ {z | f z ≤ (n : ℝ)}
  have hUnion : (⋃ n, T n) = Q := by
    ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      exact hn.1
    · intro hz
      obtain ⟨n, hn⟩ := exists_nat_gt (f z)
      exact ⟨n, hz, hn.le⟩
  have hUnionPos : 0 < μ (⋃ n, T n) := by rw [hUnion]; exact hQ
  obtain ⟨N, hN⟩ := exists_measure_pos_of_not_measure_iUnion_null
    (μ := μ) (s := T) (ne_of_gt hUnionPos)
  refine ⟨(N : ℝ), ?_⟩
  intro a ha
  by_contra hna
  have hNa : (N : ℝ) < a := lt_of_not_ge hna
  have hbad : (μ.restrict Q) {z | ¬ a ≤ f z} = 0 := ae_iff.mp ha
  have hTbad : T N ⊆ {z | ¬ a ≤ f z} := by
    intro z hz
    exact not_le_of_gt (lt_of_le_of_lt hz.2 hNa)
  have hTzero : (μ.restrict Q) (T N) = 0 := measure_mono_null hTbad hbad
  have hTsub : T N ⊆ Q := fun _ hz => hz.1
  have hTle : μ (T N) ≤ (μ.restrict Q) (T N) := by
    calc
      μ (T N) = μ (T N ∩ Q) := congrArg μ (Set.inter_eq_left.mpr hTsub).symm
      _ ≤ (μ.restrict Q) (T N) := Measure.le_restrict_apply Q (T N)
  have hTmeasure : μ (T N) = 0 := le_antisymm (by simpa [hTzero] using hTle) bot_le
  exact (ne_of_gt hN) hTmeasure

set_option linter.unusedVariables false in
/-- The initialization step in the proof of the weak and strong kinetic Harnack inequalities.
Initialize the level-set estimate by applying expansion of positivity at radius `1/20`. -/
theorem weakHarnackInitialization {d : ℕ} (hd : 0 < d) (lam Λ δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    let hD := GKEK.Internal.Regularity.measureToPointwiseTheorem (d := d) hd lam Λ
    let hDspec := Classical.choose_spec hD
    let hDδ := hDspec.2 δ hδ hδ1
    let μ : ℝ := Classical.choose hDδ
    let hμ := Classical.choose_spec hDδ
    0 < μ ∧ μ < 1 ∧
      ∀ M : ℝ, 2 ≤ M → 1 / μ < M →
        ∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
          (B : ℝ × GKEK.Phase d → GKEK.Pos d)
          (h : ℝ × GKEK.Phase d → ℝ),
          GKEK.Internal.Regularity.CoefficientClass lam Λ A B (fun _ => 0) →
          GKEK.IsKineticCylinderH (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0) h →
          GKEK.IsWeakSupersolution
            (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
              (0, GKEK.Phase.mk 0 0)) A B (fun _ => 0) h →
          (∀ᵐ z ∂volume.restrict
            (GKEK.kineticCylinder (d := d) 1 (by norm_num)
              (0, GKEK.Phase.mk 0 0)), 0 ≤ h z) →
          sSup {a : ℝ | ∀ᵐ z ∂volume.restrict
            (GKEK.kineticCylinder (d := d) (1 / 40) (by norm_num)
              (0, GKEK.Phase.mk 0 0)), a ≤ h z} < 1 →
          volume ({z | z ∈ GKEK.kineticCylinder (d := d) (1 / 20) (by norm_num)
            (-2 * (1 / 20 : ℝ) ^ 2, GKEK.Phase.mk 0 0) ∧ M ≤ h z}) ≤
            ENNReal.ofReal δ * volume (GKEK.kineticCylinder (d := d) (1 / 20)
              (by norm_num) (-2 * (1 / 20 : ℝ) ^ 2, GKEK.Phase.mk 0 0)) := by
  dsimp only
  rcases expansionOfPositivity (d := d) hd lam Λ δ hδ hδ1 with
    ⟨hμpos, hμlt, hexpand⟩
  refine ⟨hμpos, hμlt, ?_⟩
  intro M hM hMμ A B h hcoef hH hsuper hnonneg hessinf
  let Qpast : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) (1 / 20) (by norm_num)
      (-2 * (1 / 20 : ℝ) ^ 2, GKEK.Phase.mk 0 0)
  let Qlater : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) (1 / 40) (by norm_num)
      (0, GKEK.Phase.mk 0 0)
  let E : Set (ℝ × GKEK.Phase d) := {z | z ∈ Qpast ∧ M ≤ h z}
  by_contra hnot
  have hgt : ENNReal.ofReal δ * volume Qpast < volume E := lt_of_not_ge hnot
  have hEeq : E = {z | M ≤ h z} ∩ Qpast := by
    ext z
    simp [E, and_comm]
  have hdensity :
      volume ({z | M ≤ h z} ∩ Qpast) ≥ ENNReal.ofReal δ * volume Qpast := by
    rw [← hEeq]
    exact le_of_lt hgt
  have hH' : GKEK.IsKineticCylinderH (20 * (1 / 20)) (by positivity)
      (0, GKEK.Phase.mk 0 0) h := by simpa using hH
  have hsuper' : GKEK.IsWeakSupersolution
      (GKEK.kineticOpenCylinder (d := d) (20 * (1 / 20)) (by positivity)
        (0, GKEK.Phase.mk 0 0)) A B (fun _ => 0) h := by simpa using hsuper
  have hnonneg' : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder (d := d) (20 * (1 / 20)) (by positivity)
        (0, GKEK.Phase.mk 0 0)), 0 ≤ h z := by simpa using hnonneg
  have hexpandResult := hexpand M (1 / 20) hMμ (by norm_num) (by norm_num)
    A B h (0, GKEK.Phase.mk 0 0) hcoef hH' hsuper' hnonneg' (by
      simpa [Qpast, GKEK.kolmogorovMul, GKEK.Phase.mk,
        GKEK.Phase.q, GKEK.Phase.p] using hdensity)
  have hstrict : ∀ᵐ z ∂volume.restrict Qlater, 1 < h z := by
    convert hexpandResult using 1
    norm_num [Qlater]
  have hone : (1 : ℝ) ∈ {a : ℝ | ∀ᵐ z ∂volume.restrict Qlater, a ≤ h z} := by
    filter_upwards [hstrict] with z hz
    exact le_of_lt hz
  have hQlaterPos : 0 < volume Qlater := by
    let r : ℝ := 1 / 40
    let R : ℝ := r ^ 3 / 4
    let c : ℝ × GKEK.Phase d := (-r ^ 2 / 2, GKEK.Phase.mk 0 0)
    have hR : 0 < R := by norm_num [r, R]
    have hRtime : R < r ^ 2 / 2 := by norm_num [r, R]
    have hRpos : R < r ^ 3 := by norm_num [r, R]
    have hRvel : R < r := by norm_num [r, R]
    have hball : Metric.ball c R ⊆ Qlater := by
      intro z hz
      have hnorm : ‖z - c‖ < R := by
        simpa [Metric.mem_ball, dist_eq_norm] using hz
      have htime' : |z.1 - c.1| < R := by
        have h := (norm_fst_le (z - c)).trans_lt hnorm
        simpa [Real.norm_eq_abs] using h
      have hc : z.1 - c.1 = z.1 + r ^ 2 / 2 := by
        simp [c]
        ring
      have htime : |z.1 + r ^ 2 / 2| < R := by rw [← hc]; exact htime'
      have hphase' : ‖(z - c).2‖ < R := by
        have h := (norm_snd_le (z - c)).trans_lt hnorm
        exact h
      have hcphase : c.2 = 0 := by
        apply WithLp.toLp_injective 2
        simp [c, GKEK.Phase.mk]
      have hphase : ‖z.2‖ < R := by
        have heq : (z - c).2 = z.2 := by simp [hcphase]
        rw [heq] at hphase'
        exact hphase'
      have hq : ‖z.2.ofLp.1‖ < R := by
        calc
          ‖z.2.ofLp.1‖ = ‖WithLp.fst z.2‖ := rfl
          _ ≤ ‖z.2‖ := WithLp.norm_fst_le (x := z.2)
          _ < R := hphase
      have hp : ‖z.2.ofLp.2‖ < R := by
        calc
          ‖z.2.ofLp.2‖ = ‖WithLp.snd z.2‖ := rfl
          _ ≤ ‖z.2‖ := WithLp.norm_snd_le (x := z.2)
          _ < R := hphase
      have htlo : -r ^ 2 < z.1 := by
        rcases abs_lt.mp htime with ⟨hlo, _⟩
        have hstep : -r ^ 2 < -R - r ^ 2 / 2 := by linarith
        have hstep' : -R - r ^ 2 / 2 < z.1 := by linarith
        exact hstep.trans hstep'
      have hthi : z.1 ≤ 0 := by
        rcases abs_lt.mp htime with ⟨_, hhi⟩
        linarith
      simp only [Qlater, GKEK.kineticCylinder, sub_zero]
      refine ⟨?_, hthi, ?_, ?_⟩
      · simpa [r] using htlo
      · simpa only [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
          sub_zero, smul_zero, r] using
          lt_trans hq hRpos
      · simpa only [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
          sub_zero, smul_zero, r] using
          lt_trans hp hRvel
    have hballPos : 0 < volume (Metric.ball c R) :=
      Metric.isOpen_ball.measure_pos volume ⟨c, Metric.mem_ball_self hR⟩
    exact hballPos.trans_le (measure_mono hball)
  have hLowerBdd : BddAbove
      {a : ℝ | ∀ᵐ z ∂volume.restrict Qlater, a ≤ h z} :=
    cInitializationLowerBoundsBddAbove volume Qlater hQlaterPos h
  have h1le : (1 : ℝ) ≤ sSup {a : ℝ | ∀ᵐ z ∂volume.restrict Qlater, a ≤ h z} :=
    le_csSup hLowerBdd hone
  exact (not_lt_of_ge h1le) (by simpa [Qlater] using hessinf)

end GKEK.Internal.Regularity

end
