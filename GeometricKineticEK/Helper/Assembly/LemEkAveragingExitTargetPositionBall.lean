/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.Defs

/-!
# Escape from a tilted target

The finite-time geometric path construction used in the kinetic averaging argument.
-/

@[expose] public noncomputable section

open MeasureTheory Set Topology

namespace GKEK.Internal.Assembly

private def exitControl {d : ℕ} (w₀ e : GKEK.Pos d) (K tSwitch t : ℝ) : GKEK.Pos d :=
  w₀ + (K * min t tSwitch) • e

private def exitPosition {d : ℕ} (r₀ w₀ e : GKEK.Pos d) (θ K tSwitch : ℝ) (t : ℝ) :
    GKEK.Pos d :=
  Real.exp (θ * t) •
    (r₀ + ∫ s in (0 : ℝ)..t, Real.exp (-θ * s) • exitControl w₀ e K tSwitch s)

private def exitMomentum {d : ℕ} (r₀ w₀ e : GKEK.Pos d) (θ K tSwitch : ℝ) (t : ℝ) :
    GKEK.Pos d :=
  exitControl w₀ e K tSwitch t + θ • exitPosition r₀ w₀ e θ K tSwitch t

private def exitRampVelocity {d : ℕ} (w₀ e : GKEK.Pos d) (K t : ℝ) : GKEK.Pos d :=
  w₀ + (K * t) • e

private def exitRampEnergy {d : ℕ} (r₀ w₀ e : GKEK.Pos d) (θ K tSwitch t : ℝ) : ℝ :=
  ‖exitPosition r₀ w₀ e θ K tSwitch t‖ ^ 2 + ‖exitRampVelocity w₀ e K t‖ ^ 2

private theorem exitControl_continuous {d : ℕ} (w₀ e : GKEK.Pos d) (K tSwitch : ℝ) :
    Continuous (exitControl w₀ e K tSwitch) := by
  fun_prop [exitControl]

private theorem exitPosition_hasDerivAt {d : ℕ} (r₀ w₀ e : GKEK.Pos d)
    (θ K tSwitch t : ℝ) :
    HasDerivAt (exitPosition r₀ w₀ e θ K tSwitch)
      (exitMomentum r₀ w₀ e θ K tSwitch t) t := by
  have hwcont := exitControl_continuous w₀ e K tSwitch
  have hintegrand : Continuous (fun s : ℝ =>
      Real.exp (-θ * s) • exitControl w₀ e K tSwitch s) := by
    fun_prop
  have hF := intervalIntegral.integral_hasDerivAt_right
    (hintegrand.intervalIntegrable 0 t)
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_univ
      (fun _ _ => hintegrand.continuousAt) t (mem_univ t))
    hintegrand.continuousAt
  have hinner : HasDerivAt
      (fun u : ℝ => r₀ + ∫ s in (0 : ℝ)..u,
        Real.exp (-θ * s) • exitControl w₀ e K tSwitch s)
      (Real.exp (-θ * t) • exitControl w₀ e K tSwitch t) t := by
    simpa using hF.add_const r₀
  have harg : HasDerivAt (fun u : ℝ => θ * u) θ t := by
    simpa using (hasDerivAt_id t).const_mul θ
  have hexp : HasDerivAt (fun u : ℝ => Real.exp (θ * u))
      (θ * Real.exp (θ * t)) t := by
    convert (Real.hasDerivAt_exp (θ * t)).comp t harg using 1 <;>
      simp [Function.comp_def, mul_comm]
  have hprod := hexp.smul hinner
  convert hprod using 1
  · rfl
  · have hexpneg : Real.exp (θ * t) * Real.exp (-θ * t) = 1 := by
      rw [← Real.exp_add]
      simp
    have hcancel : Real.exp (θ * t) •
        (Real.exp (-θ * t) • exitControl w₀ e K tSwitch t) =
          exitControl w₀ e K tSwitch t := by
      rw [smul_smul, hexpneg, one_smul]
    have hscale : (θ * Real.exp (θ * t)) •
        (r₀ + ∫ s in (0 : ℝ)..t,
          Real.exp (-θ * s) • exitControl w₀ e K tSwitch s) =
        θ • (Real.exp (θ * t) • (r₀ + ∫ s in (0 : ℝ)..t,
          Real.exp (-θ * s) • exitControl w₀ e K tSwitch s)) := by
      rw [← smul_smul]
    simp only [exitPosition, exitMomentum]
    rw [hcancel, hscale]

private theorem exitRampEnergy_hasDerivAt {d : ℕ} (r₀ w₀ e : GKEK.Pos d)
    (θ K tSwitch t : ℝ) (ht : t ≤ tSwitch) :
    HasDerivAt (exitRampEnergy r₀ w₀ e θ K tSwitch)
      (2 * inner ℝ (exitPosition r₀ w₀ e θ K tSwitch t)
          (exitRampVelocity w₀ e K t + θ • exitPosition r₀ w₀ e θ K tSwitch t) +
        2 * inner ℝ (exitRampVelocity w₀ e K t) (K • e)) t := by
  have hpos := exitPosition_hasDerivAt r₀ w₀ e θ K tSwitch t
  have hpos' : HasDerivAt (exitPosition r₀ w₀ e θ K tSwitch)
      (exitRampVelocity w₀ e K t + θ • exitPosition r₀ w₀ e θ K tSwitch t) t := by
    simpa [exitMomentum, exitControl, exitRampVelocity, min_eq_left ht] using hpos
  have hvel : HasDerivAt (exitRampVelocity w₀ e K) (K • e) t := by
    change HasDerivAt (fun u : ℝ => w₀ + (K * u) • e) (K • e) t
    have hlinear : HasDerivAt (fun u : ℝ => K * u) K t := by
      simpa [mul_comm] using (hasDerivAt_id t).const_mul K
    exact (hlinear.smul_const e).const_add w₀
  have hE := (hpos'.norm_sq).add (hvel.norm_sq)
  change HasDerivAt (fun u => ‖exitPosition r₀ w₀ e θ K tSwitch u‖ ^ 2 +
    ‖exitRampVelocity w₀ e K u‖ ^ 2) _ _
  exact hE

private theorem exitRampEnergy_continuous {d : ℕ} (r₀ w₀ e : GKEK.Pos d)
    (θ K tSwitch : ℝ) : Continuous (exitRampEnergy r₀ w₀ e θ K tSwitch) := by
  have hpos : Continuous (exitPosition r₀ w₀ e θ K tSwitch) := by
    apply continuous_iff_continuousAt.2
    intro t
    exact (exitPosition_hasDerivAt r₀ w₀ e θ K tSwitch t).continuousAt
  have hvel : Continuous (exitRampVelocity w₀ e K) := by
    fun_prop [exitRampVelocity]
  fun_prop [exitRampEnergy]

private theorem exitRampEnergy_deriv_pos {d : ℕ} (r₀ w₀ e : GKEK.Pos d)
    (θ K tSwitch t E₀ : ℝ) (ht : t ≤ tSwitch) (ht0 : 0 ≤ t)
    (he : ‖e‖ = 1) (hw₀ : w₀ = ‖w₀‖ • e)
    (hK : 0 < K)
    (hKlarge : (|θ| + 1) * (E₀ + 1) < K * ‖w₀‖)
    (hE : exitRampEnergy r₀ w₀ e θ K tSwitch t ≤ E₀ + 1) :
    0 < deriv (exitRampEnergy r₀ w₀ e θ K tSwitch) t := by
  have hderiv := exitRampEnergy_hasDerivAt r₀ w₀ e θ K tSwitch t ht
  rw [hderiv.deriv]
  have hw : exitRampVelocity w₀ e K t = (‖w₀‖ + K * t) • e := by
    rw [exitRampVelocity, hw₀, ← add_smul]
    simp [norm_smul, he]
  have hinner : inner ℝ (exitRampVelocity w₀ e K t) (K • e) =
      K * (‖w₀‖ + K * t) := by
    rw [hw]
    simp [inner_smul_left, inner_smul_right, he]
  have hab : ‖exitPosition r₀ w₀ e θ K tSwitch t‖ *
      ‖exitRampVelocity w₀ e K t‖ ≤
      (‖exitPosition r₀ w₀ e θ K tSwitch t‖ ^ 2 +
        ‖exitRampVelocity w₀ e K t‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖exitPosition r₀ w₀ e θ K tSwitch t‖ -
      ‖exitRampVelocity w₀ e K t‖)]
  have hinnerLower : - (‖exitPosition r₀ w₀ e θ K tSwitch t‖ *
      ‖exitRampVelocity w₀ e K t‖) ≤
        inner ℝ (exitPosition r₀ w₀ e θ K tSwitch t)
          (exitRampVelocity w₀ e K t) := by
    have h := abs_real_inner_le_norm (exitPosition r₀ w₀ e θ K tSwitch t)
      (exitRampVelocity w₀ e K t)
    rw [abs_le] at h
    exact h.1
  have hKterm : K * ‖w₀‖ ≤ K * (‖w₀‖ + K * t) := by
    exact mul_le_mul_of_nonneg_left (by nlinarith) (le_of_lt hK)
  have hinnerR : inner ℝ (exitPosition r₀ w₀ e θ K tSwitch t)
      (exitRampVelocity w₀ e K t + θ • exitPosition r₀ w₀ e θ K tSwitch t) =
      inner ℝ (exitPosition r₀ w₀ e θ K tSwitch t) (exitRampVelocity w₀ e K t) +
        θ * ‖exitPosition r₀ w₀ e θ K tSwitch t‖ ^ 2 := by
    simp [inner_add_right, inner_smul_right]
  have hθlower : -|θ| * ‖exitPosition r₀ w₀ e θ K tSwitch t‖ ^ 2 ≤
      θ * ‖exitPosition r₀ w₀ e θ K tSwitch t‖ ^ 2 := by
    exact mul_le_mul_of_nonneg_right (neg_abs_le θ) (sq_nonneg _)
  have hEbound : ‖exitPosition r₀ w₀ e θ K tSwitch t‖ ^ 2 +
      ‖exitRampVelocity w₀ e K t‖ ^ 2 ≤ E₀ + 1 := by
    simpa [exitRampEnergy] using hE
  rw [hinnerR, hinner]
  have hθnonneg : 0 ≤ |θ| := abs_nonneg θ
  have hEbase : 0 ≤ E₀ + 1 := by
    have := sq_nonneg (‖exitPosition r₀ w₀ e θ K tSwitch t‖)
    nlinarith [sq_nonneg (‖exitRampVelocity w₀ e K t‖)]
  have hfactor : (|θ| + 1 / 2) * (E₀ + 1) ≤
      (|θ| + 1) * (E₀ + 1) := by
    gcongr
    norm_num
  have henergyFactor : (|θ| + 1 / 2) *
      (‖exitPosition r₀ w₀ e θ K tSwitch t‖ ^ 2 +
        ‖exitRampVelocity w₀ e K t‖ ^ 2) ≤ (|θ| + 1 / 2) * (E₀ + 1) := by
    exact mul_le_mul_of_nonneg_left hEbound (by positivity)
  nlinarith [hinnerLower, hθlower, hab, hKterm, hKlarge, ht0]

private theorem exitPosition_continuous {d : ℕ} (r₀ w₀ e : GKEK.Pos d)
    (θ K tSwitch : ℝ) : Continuous (exitPosition r₀ w₀ e θ K tSwitch) := by
  apply continuous_iff_continuousAt.2
  intro t
  exact (exitPosition_hasDerivAt r₀ w₀ e θ K tSwitch t).continuousAt

private theorem exitMomentum_continuous {d : ℕ} (r₀ w₀ e : GKEK.Pos d)
    (θ K tSwitch : ℝ) : Continuous (exitMomentum r₀ w₀ e θ K tSwitch) := by
  have h₁ := exitControl_continuous w₀ e K tSwitch
  have h₂ := exitPosition_continuous r₀ w₀ e θ K tSwitch
  change Continuous (exitControl w₀ e K tSwitch + θ • exitPosition r₀ w₀ e θ K tSwitch)
  exact h₁.add (h₂.const_smul θ)

private theorem exitPosition_lipschitzOn {d : ℕ} (r₀ w₀ e : GKEK.Pos d)
    (θ K tSwitch T : ℝ) (hT : 0 ≤ T) :
    ∃ C : NNReal, LipschitzOnWith C (exitPosition r₀ w₀ e θ K tSwitch)
      (Set.Icc (0 : ℝ) T) := by
  let p := exitMomentum r₀ w₀ e θ K tSwitch
  have hpcont : Continuous p := exitMomentum_continuous r₀ w₀ e θ K tSwitch
  have hnorm : ContinuousOn (fun t : ℝ => ‖p t‖) (Set.Icc (0 : ℝ) T) :=
    continuous_norm.comp_continuousOn hpcont.continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hnorm
  have hCnonneg : 0 ≤ C := by
    have hmem : ‖p 0‖ ∈ (fun t : ℝ => ‖p t‖) '' Set.Icc (0 : ℝ) T := by
      exact ⟨0, ⟨le_rfl, hT⟩, rfl⟩
    exact (norm_nonneg (p 0)).trans (hC hmem)
  refine ⟨Real.toNNReal C, ?_⟩
  apply Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc (0 : ℝ) T)
  · intro t ht
    exact (exitPosition_hasDerivAt r₀ w₀ e θ K tSwitch t).hasDerivWithinAt
  · intro t ht
    apply NNReal.coe_le_coe.mp
    rw [Real.toNNReal_of_nonneg hCnonneg]
    exact hC ⟨t, ht, rfl⟩

private theorem exitMomentum_lipschitzOn {d : ℕ} (r₀ w₀ e : GKEK.Pos d)
    (θ K tSwitch T : ℝ) (hT : 0 ≤ T) :
    ∃ C : NNReal, LipschitzOnWith C (exitMomentum r₀ w₀ e θ K tSwitch)
      (Set.Icc (0 : ℝ) T) := by
  obtain ⟨Cpos, hpos⟩ := exitPosition_lipschitzOn r₀ w₀ e θ K tSwitch T hT
  have hmin : LipschitzWith 1 (fun t : ℝ => min t tSwitch) :=
    LipschitzWith.id.min_const tSwitch
  have hcontrol : LipschitzOnWith (‖K‖₊ * ‖e‖₊)
      (exitControl w₀ e K tSwitch) (Set.Icc (0 : ℝ) T) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht s hs
    have hmin_dist := hmin.dist_le_mul t s
    have hmin_norm : ‖min t tSwitch - min s tSwitch‖ ≤ ‖t - s‖ := by
      simpa [dist_eq_norm, Real.norm_eq_abs] using hmin_dist
    have hmin_abs : |min t tSwitch - min s tSwitch| ≤ ‖t - s‖ := by
      rw [← Real.norm_eq_abs]
      exact hmin_norm
    rw [dist_eq_norm]
    have hdiff : exitControl w₀ e K tSwitch t - exitControl w₀ e K tSwitch s =
        (K * (min t tSwitch - min s tSwitch)) • e := by
      simp [exitControl]
      module
    rw [hdiff, norm_smul, norm_mul]
    calc
          |K| * |min t tSwitch - min s tSwitch| * ‖e‖ ≤
          |K| * ‖t - s‖ * ‖e‖ := by
            gcongr
      _ = (‖K‖₊ * ‖e‖₊ : ℝ) * ‖t - s‖ := by
            simp [Real.norm_eq_abs, mul_assoc, mul_left_comm, mul_comm]
  have hθpos := (lipschitzWith_smul θ).comp_lipschitzOnWith hpos
  refine ⟨(‖K‖₊ * ‖e‖₊) + (‖θ‖₊ * Cpos), ?_⟩
  change LipschitzOnWith ((‖K‖₊ * ‖e‖₊) + ‖θ‖₊ * Cpos)
    (fun t => exitControl w₀ e K tSwitch t + θ • exitPosition r₀ w₀ e θ K tSwitch t)
    (Set.Icc (0 : ℝ) T)
  exact hcontrol.add hθpos

private noncomputable def exitKineticPath {d : ℕ} (r₀ w₀ e : GKEK.Pos d)
    (θ K tSwitch T : ℝ) (hT : 0 ≤ T) : KineticPath (d := d) T := by
  let h := exitMomentum_lipschitzOn r₀ w₀ e θ K tSwitch T hT
  let L := Classical.choose h
  have hL := Classical.choose_spec h
  refine ⟨exitPosition r₀ w₀ e θ K tSwitch,
    exitMomentum r₀ w₀ e θ K tSwitch, L, hL, ?_, ?_⟩
  · exact (exitPosition_continuous r₀ w₀ e θ K tSwitch).continuousOn
  · intro t ht
    exact exitPosition_hasDerivAt r₀ w₀ e θ K tSwitch t

private theorem exitPosition_zero {d : ℕ} (r₀ w₀ e : GKEK.Pos d)
    (θ K tSwitch : ℝ) : exitPosition r₀ w₀ e θ K tSwitch 0 = r₀ := by
  simp [exitPosition]

private theorem exitControl_ramp {d : ℕ} (w₀ e : GKEK.Pos d)
    (K tSwitch t : ℝ) (ht : t ≤ tSwitch) :
    exitControl w₀ e K tSwitch t = exitRampVelocity w₀ e K t := by
  simp [exitControl, exitRampVelocity, min_eq_left ht]

private theorem exitControl_hold {d : ℕ} (w₀ e : GKEK.Pos d)
    (K tSwitch t : ℝ) (ht : tSwitch ≤ t) :
    exitControl w₀ e K tSwitch t = exitControl w₀ e K tSwitch tSwitch := by
  simp [exitControl, min_eq_right ht]

private theorem exitRampEnergy_gt {d : ℕ} (r₀ w₀ e : GKEK.Pos d)
    (θ K tSwitch E₀ R : ℝ) (htSwitch : 0 < tSwitch)
    (he : ‖e‖ = 1) (hw₀ : w₀ = ‖w₀‖ • e) (hK : 0 < K)
    (hKlarge : (|θ| + 1) * (E₀ + 1) < K * ‖w₀‖)
    (hE₀ : E₀ = ‖r₀‖ ^ 2 + ‖w₀‖ ^ 2) (hinit : R ^ 2 < E₀) :
    ∀ t ∈ Set.Icc (0 : ℝ) tSwitch,
      R ^ 2 < exitRampEnergy r₀ w₀ e θ K tSwitch t := by
  have hcontinuous := exitRampEnergy_continuous r₀ w₀ e θ K tSwitch
  have hzero : exitRampEnergy r₀ w₀ e θ K tSwitch 0 = E₀ := by
    rw [hE₀]
    simp [exitRampEnergy, exitRampVelocity, exitPosition_zero]
  intro t ht
  have hEge : E₀ ≤ exitRampEnergy r₀ w₀ e θ K tSwitch t := by
    by_contra hnot
    have hEt : exitRampEnergy r₀ w₀ e θ K tSwitch t < E₀ := lt_of_not_ge hnot
    obtain ⟨tmin, htmin, hmin⟩ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := tSwitch)).exists_isMinOn
        (Set.nonempty_Icc.mpr (le_of_lt htSwitch))
        hcontinuous.continuousOn
    have hminLt : exitRampEnergy r₀ w₀ e θ K tSwitch tmin < E₀ :=
      lt_of_le_of_lt (hmin ht) hEt
    have htminPos : 0 < tmin := by
      have hmin0 := hmin (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) tSwitch from
        ⟨le_rfl, le_of_lt htSwitch⟩)
      by_contra hpos
      have hEq : tmin = 0 := le_antisymm (le_of_not_gt hpos) htmin.1
      subst tmin
      rw [hzero] at hminLt
      exact (lt_irrefl E₀) hminLt
    have hminLocal := hmin.isLocalMinOn
    have hderiv := exitRampEnergy_hasDerivAt r₀ w₀ e θ K tSwitch tmin htmin.2
    have hderivPos := exitRampEnergy_deriv_pos r₀ w₀ e θ K tSwitch tmin E₀
      htmin.2 (le_of_lt htminPos) he hw₀ hK hKlarge (by linarith [hminLt])
    have hdir : (0 : ℝ) - tmin ∈
        posTangentConeAt (Set.Icc (0 : ℝ) tSwitch) tmin := by
      apply sub_mem_posTangentConeAt_of_segment_subset
      rw [segment_symm, segment_eq_Icc (le_of_lt htminPos)]
      exact Set.Icc_subset_Icc le_rfl htmin.2
    have hnonneg := hminLocal.hasFDerivWithinAt_nonneg
      hderiv.hasFDerivAt.hasFDerivWithinAt hdir
    rw [ContinuousLinearMap.toSpanSingleton_apply] at hnonneg
    rw [← hderiv.deriv] at hnonneg
    have hbad : 0 ≤ (0 - tmin) * deriv (exitRampEnergy r₀ w₀ e θ K tSwitch) tmin := by
      simpa [smul_eq_mul] using hnonneg
    nlinarith
  exact lt_of_lt_of_le hinit hEge

private theorem exitHoldTime {d : ℕ} (r₀ w₀ e : GKEK.Pos d)
    (θ K tSwitch M R : ℝ) (hR : 0 < R)
    (he : ‖e‖ = 1) (hw₀ : w₀ = ‖w₀‖ • e)
    (hM : M = ‖w₀‖ + K * tSwitch)
    (hMlarge : R + |θ| * R + 1 < M) :
    ∃ tHold : ℝ, 0 < tHold ∧
      R < ‖exitPosition r₀ w₀ e θ K tSwitch (tSwitch + tHold)‖ := by
  let r : ℝ → GKEK.Pos d := fun s => exitPosition r₀ w₀ e θ K tSwitch (tSwitch + s)
  have hrcont : Continuous r :=
    (exitPosition_continuous r₀ w₀ e θ K tSwitch).comp
      (continuous_const.add continuous_id)
  by_cases hstart : R < ‖r 0‖
  · have htargetOpen : IsOpen {x : GKEK.Pos d | R < ‖x‖} :=
      isOpen_lt continuous_const continuous_norm
    have hnear : {s : ℝ | R < ‖r s‖} ∈ 𝓝 (0 : ℝ) :=
      (htargetOpen.preimage hrcont).mem_nhds hstart
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
    refine ⟨δ / 2, by positivity, ?_⟩
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [sub_zero, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < δ / 2)]
    linarith
  · have hstartle : ‖r 0‖ ≤ R := le_of_not_gt hstart
    let L : ℝ := 2 * R + 2
    have hL : 0 < L := by dsimp [L]; linarith
    have hcontrol (s : ℝ) (hs : 0 ≤ s) :
        exitControl w₀ e K tSwitch (tSwitch + s) = M • e := by
      rw [exitControl_hold w₀ e K tSwitch (tSwitch + s) (by linarith)]
      have hswitch : w₀ + (K * tSwitch) • e = M • e := by
        rw [hw₀, ← add_smul, hM]
      simpa [exitControl] using hswitch
    let g : ℝ → ℝ := fun s => inner ℝ e (r s)
    let q : ℝ → ℝ := g - id
    have hgcont : Continuous g := by
      change Continuous (fun s => inner ℝ e (r s))
      fun_prop
    have hqcont : Continuous q := by
      exact hgcont.sub continuous_id
    by_contra hNoExists
    have hNoExit : ∀ s ∈ Set.Icc (0 : ℝ) L, ‖r s‖ ≤ R := by
      intro s hs
      by_cases hs0 : s = 0
      · subst s
        exact hstartle
      · have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
        exact le_of_not_gt (fun hsout => hNoExists ⟨s, hspos, hsout⟩)
    have hderivPos : ∀ s ∈ interior (Set.Icc (0 : ℝ) L), 0 < deriv q s := by
      intro s hs
      have hs' : s ∈ Set.Ioo (0 : ℝ) L := by simpa [interior_Icc] using hs
      have hs0 : 0 < s := hs'.1
      have hsL : s ≤ L := le_of_lt hs'.2
      have hposarg : HasDerivAt (fun u : ℝ => tSwitch + u) 1 s := by
        simpa using (hasDerivAt_id s).const_add tSwitch
      have hpos0 := (exitPosition_hasDerivAt r₀ w₀ e θ K tSwitch (tSwitch + s)).hasFDerivAt
        |>.comp_hasDerivAt s hposarg
      have hmom : exitMomentum r₀ w₀ e θ K tSwitch (tSwitch + s) =
          M • e + θ • r s := by
        simp [exitMomentum, r, hcontrol s (le_of_lt hs0)]
      have hg : HasDerivAt g (inner ℝ e (M • e + θ • r s)) s := by
        have hg0 := HasDerivAt.inner ℝ (hasDerivAt_const s e) hpos0
        simpa [g, r, Function.comp_def, hmom] using hg0
      have hq : HasDerivAt q (inner ℝ e (M • e + θ • r s) - 1) s := by
        change HasDerivAt (g - id) _ _
        exact hg.sub (hasDerivAt_id s)
      rw [hq.deriv]
      have hrbound := hNoExit s ⟨le_of_lt hs0, hsL⟩
      have hgLower : -R ≤ g s := by
        have habs : |inner ℝ e (r s)| ≤ ‖e‖ * ‖r s‖ := abs_real_inner_le_norm e (r s)
        rw [he] at habs
        rw [abs_le] at habs
        calc
          -R ≤ -‖r s‖ := neg_le_neg hrbound
          _ ≤ inner ℝ e (r s) := by simpa using habs.1
      have hgθ : -(|θ| * R) ≤ θ * g s := by
        have habs : |θ * g s| ≤ |θ| * R := by
          calc
            |θ * g s| = |θ| * |g s| := abs_mul θ (g s)
            _ ≤ |θ| * R := by
              gcongr
              have hupper : g s ≤ R := by
                calc
                  g s = inner ℝ e (r s) := rfl
                  _ ≤ ‖e‖ * ‖r s‖ := real_inner_le_norm e (r s)
                  _ = ‖r s‖ := by rw [he]; ring
                  _ ≤ R := hrbound
              exact abs_le.mpr ⟨hgLower, hupper⟩
        exact (neg_le_neg habs).trans (neg_abs_le (θ * g s))
      have hqformula : inner ℝ e (M • e + θ • r s) - 1 =
          M + θ * g s - 1 := by
        simp [g, inner_add_right, inner_smul_right, he]
      rw [hqformula]
      nlinarith [hMlarge]
    have hstrict : StrictMonoOn q (Set.Icc (0 : ℝ) L) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 L) hqcont.continuousOn hderivPos
    have hstrictEnd := hstrict
      (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) L from ⟨le_rfl, le_of_lt hL⟩)
      (show L ∈ Set.Icc (0 : ℝ) L from ⟨le_of_lt hL, le_rfl⟩) hL
    have hg0 : -R ≤ g 0 := by
      have habs := abs_real_inner_le_norm e (r 0)
      rw [he, abs_le] at habs
      calc
        -R ≤ -‖r 0‖ := neg_le_neg hstartle
        _ ≤ inner ℝ e (r 0) := by simpa using habs.1
    have hgL : g L ≤ R := by
      have habs := abs_real_inner_le_norm e (r L)
      rw [he, abs_le] at habs
      have hrL := hNoExit L ⟨le_of_lt hL, le_rfl⟩
      calc
        g L = inner ℝ e (r L) := rfl
        _ ≤ ‖r L‖ := by simpa using habs.2
        _ ≤ R := hrL
    dsimp [q] at hstrictEnd
    linarith

end GKEK.Internal.Assembly

end

@[expose] public noncomputable section

namespace GKEK.Internal.Assembly

private theorem exitTargetOutside {d : ℕ} (r₀ p₀ : GKEK.Pos d) (θ R : ℝ)
    (hR : 0 < R) (houtPos : R < ‖r₀‖) :
    ∃ T : ℝ, 0 < T ∧ ∃ c : KineticPath (d := d) T,
      ContinuousOn c.position (Set.Icc 0 T) ∧ c.position 0 = r₀ ∧
      c.momentum 0 = p₀ ∧ R < ‖c.position T‖ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        R ^ 2 < ‖c.position t‖ ^ 2 + ‖c.momentum t - θ • c.position t‖ ^ 2 := by
  let T : ℝ := (‖r₀‖ - R) / (2 * (‖p₀‖ + 1))
  have hT : 0 < T := by
    dsimp [T]
    positivity
  let x : ℝ → GKEK.Pos d := fun t => r₀ + t • p₀
  let c : KineticPath (d := d) T :=
    { position := x
      momentum := fun _ => p₀
      momentumLipschitz := 0
      momentum_lipschitz := by
        exact (LipschitzWith.const p₀).lipschitzOnWith
      position_continuous := by
        change ContinuousOn (fun t : ℝ => r₀ + t • p₀) (Set.Icc 0 T)
        fun_prop
      position_deriv := by
        intro t ht
        have hlin : HasDerivAt (fun u : ℝ => u • p₀) p₀ t := by
          simpa using (hasDerivAt_id t).smul_const p₀
        change HasDerivAt x p₀ t
        simpa [x] using hlin.const_add r₀ }
  have hTidentity : T * (‖p₀‖ + 1) = (‖r₀‖ - R) / 2 := by
    dsimp [T]
    field_simp
  have hdisp : T * ‖p₀‖ < (‖r₀‖ - R) / 2 := by
    have hn := norm_nonneg p₀
    have hmul : T * ‖p₀‖ < T * (‖p₀‖ + 1) := by
      nlinarith [hT]
    rw [hTidentity] at hmul
    exact hmul
  have hpos : ∀ t ∈ Set.Icc (0 : ℝ) T, R < ‖x t‖ := by
    intro t ht
    have ht0 := ht.1
    have htT := ht.2
    have htp : t * ‖p₀‖ ≤ T * ‖p₀‖ :=
      mul_le_mul_of_nonneg_right htT (norm_nonneg p₀)
    have hdispT : t * ‖p₀‖ < (‖r₀‖ - R) / 2 := lt_of_le_of_lt htp hdisp
    have hnormp : ‖t • p₀‖ = t * ‖p₀‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    have htriangle : ‖r₀‖ ≤ ‖x t‖ + ‖t • p₀‖ := by
      calc
        ‖r₀‖ = ‖(r₀ + t • p₀) - t • p₀‖ := by congr 1; abel
        _ ≤ ‖r₀ + t • p₀‖ + ‖t • p₀‖ := norm_sub_le _ _
    rw [hnormp] at htriangle
    dsimp [x] at htriangle ⊢
    nlinarith [htriangle, hdispT]
  refine ⟨T, hT, c, c.position_continuous, ?_, ?_, ?_, ?_⟩
  · simp [c, x]
  · simp [c]
  · simpa [c, x] using hpos T ⟨le_of_lt hT, le_rfl⟩
  · intro t ht
    have hpt := hpos t ht
    have hnorm : ‖c.position t‖ = ‖x t‖ := by simp [c]
    rw [hnorm]
    nlinarith [hpt, sq_nonneg ‖c.momentum t - θ • c.position t‖]

end GKEK.Internal.Assembly

end

@[expose] public noncomputable section

namespace GKEK.Internal.Assembly

private theorem exitTargetInside {d : ℕ} (r₀ p₀ : GKEK.Pos d) (θ R : ℝ)
    (hR : 0 < R) (hinside : ‖r₀‖ ≤ R)
    (hout : R ^ 2 < ‖r₀‖ ^ 2 + ‖p₀ - θ • r₀‖ ^ 2) :
    ∃ T : ℝ, 0 < T ∧ ∃ c : KineticPath (d := d) T,
      ContinuousOn c.position (Set.Icc 0 T) ∧ c.position 0 = r₀ ∧
      c.momentum 0 = p₀ ∧ R < ‖c.position T‖ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        R ^ 2 < ‖c.position t‖ ^ 2 + ‖c.momentum t - θ • c.position t‖ ^ 2 ∧
        ∃ e : GKEK.Pos d, ∃ M K tSwitch : ℝ,
          ‖e‖ = 1 ∧ p₀ - θ • r₀ = ‖p₀ - θ • r₀‖ • e ∧
          ‖p₀ - θ • r₀‖ < M ∧ R + |θ| * R + 1 < M ∧ 0 < K ∧
          tSwitch = (M - ‖p₀ - θ • r₀‖) / K ∧ 0 < tSwitch ∧ tSwitch < T ∧
          (∀ s ∈ Set.Icc (0 : ℝ) tSwitch,
            c.momentum s - θ • c.position s = (p₀ - θ • r₀) + (K * s) • e) ∧
          (∀ s ∈ Set.Icc tSwitch T, c.momentum s - θ • c.position s = M • e) := by
  let w₀ : GKEK.Pos d := p₀ - θ • r₀
  have hw₀ne : w₀ ≠ 0 := by
    intro hwzero
    have hbad : R ^ 2 < ‖r₀‖ ^ 2 := by simpa [w₀, hwzero] using hout
    nlinarith [norm_nonneg r₀, hinside]
  have hw₀pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀ne
  let e : GKEK.Pos d := ‖w₀‖⁻¹ • w₀
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw₀pos)]
    exact inv_mul_cancel₀ hw₀pos.ne'
  have hw₀dir : w₀ = ‖w₀‖ • e := by
    dsimp [e]
    rw [smul_smul]
    simp [hw₀pos.ne']
  let E₀ : ℝ := ‖r₀‖ ^ 2 + ‖w₀‖ ^ 2
  have hE₀ : E₀ = ‖r₀‖ ^ 2 + ‖w₀‖ ^ 2 := rfl
  have hinit : R ^ 2 < E₀ := by simpa [E₀, w₀] using hout
  let M : ℝ := max ‖w₀‖ (R + |θ| * R + 1) + 1
  have hw₀M : ‖w₀‖ < M := by
    dsimp [M]
    have := le_max_left ‖w₀‖ (R + |θ| * R + 1)
    linarith
  have hRM : R + |θ| * R + 1 < M := by
    dsimp [M]
    have := le_max_right ‖w₀‖ (R + |θ| * R + 1)
    linarith
  let K : ℝ := ((|θ| + 1) * (E₀ + 1) + 1) / ‖w₀‖
  have hK : 0 < K := by
    dsimp [K]
    positivity
  have hKlarge : (|θ| + 1) * (E₀ + 1) < K * ‖w₀‖ := by
    dsimp [K]
    field_simp [hw₀pos.ne']
    ring_nf
    linarith [norm_nonneg r₀, norm_nonneg w₀, abs_nonneg θ]
  let tSwitch : ℝ := (M - ‖w₀‖) / K
  have htSwitch : 0 < tSwitch := by
    dsimp [tSwitch]
    positivity
  have htSwitchEq : tSwitch = (M - ‖w₀‖) / K := rfl
  have hMswitch : M = ‖w₀‖ + K * tSwitch := by
    dsimp [tSwitch]
    field_simp [hK.ne']
    ring
  obtain ⟨tHold, htHold, hExit⟩ :=
    exitHoldTime r₀ w₀ e θ K tSwitch M R hR he hw₀dir hMswitch hRM
  let T : ℝ := tSwitch + tHold
  have hT : 0 < T := by dsimp [T]; linarith
  let c : KineticPath (d := d) T :=
    exitKineticPath r₀ w₀ e θ K tSwitch T (le_of_lt hT)
  have hcpos (t : ℝ) : c.position t = exitPosition r₀ w₀ e θ K tSwitch t := rfl
  have hcmom (t : ℝ) : c.momentum t = exitMomentum r₀ w₀ e θ K tSwitch t := rfl
  have hswitch : w₀ + (K * tSwitch) • e = M • e := by
    rw [hw₀dir, ← add_smul, hMswitch]
  have hcurveStart : c.position 0 = r₀ := by
    rw [hcpos, exitPosition_zero]
  have hmomentumStart : c.momentum 0 = p₀ := by
    rw [hcmom, exitMomentum, exitPosition_zero]
    simp [exitControl, min_eq_left (le_of_lt htSwitch), w₀]
  have hRamp := exitRampEnergy_gt r₀ w₀ e θ K tSwitch E₀ R htSwitch he hw₀dir
    hK hKlarge hE₀ hinit
  refine ⟨T, hT, c, c.position_continuous, hcurveStart, hmomentumStart, ?_, ?_⟩
  · simpa [T, hcpos] using hExit
  · intro t ht
    have htpos : 0 ≤ t := ht.1
    have hctrl : c.momentum t - θ • c.position t = exitControl w₀ e K tSwitch t := by
      rw [hcmom, hcpos, exitMomentum]
      abel
    constructor
    · by_cases htramp : t ≤ tSwitch
      · have henergy := hRamp t ⟨htpos, htramp⟩
        have hctrlRamp := exitControl_ramp w₀ e K tSwitch t htramp
        have hctrl' : c.momentum t - θ • exitPosition r₀ w₀ e θ K tSwitch t =
            exitRampVelocity w₀ e K t := by
          rw [← hcpos t, hctrl, hctrlRamp]
        rw [exitRampEnergy] at henergy
        rw [hcpos t, hctrl']
        exact henergy
      · have htHold' : tSwitch ≤ t := le_of_not_ge htramp
        have hctrlHold := exitControl_hold w₀ e K tSwitch t htHold'
        have hctrlM : exitControl w₀ e K tSwitch t = M • e := by
          rw [hctrlHold]
          simpa [exitControl] using hswitch
        have hθR : 0 ≤ |θ| * R := mul_nonneg (abs_nonneg θ) (le_of_lt hR)
        have hMgtR : R < M := by linarith [hRM, hθR]
        have hsq : R ^ 2 < M ^ 2 := by
          have hprod : 0 < (M - R) * (M + R) :=
            mul_pos (by linarith) (by linarith [hR])
          nlinarith [hprod]
        rw [hctrl, hctrlM]
        have hnormM : ‖M • e‖ = M := by
          rw [norm_smul, he]
          simp [Real.norm_eq_abs, abs_of_pos (by linarith : 0 < M)]
        rw [hnormM]
        nlinarith [sq_nonneg ‖c.position t‖, hsq]
    have hswitchLT : tSwitch < T := by dsimp [T]; linarith
    · refine ⟨e, M, K, tSwitch, he, ?_, hw₀M, hRM, hK, htSwitchEq,
        htSwitch, hswitchLT, ?_, ?_⟩
      · simpa [w₀] using hw₀dir
      · intro s hs
        have hsctrl := exitControl_ramp w₀ e K tSwitch s hs.2
        rw [hcmom, hcpos, exitMomentum, hsctrl]
        dsimp [exitRampVelocity, w₀]
        abel
      · intro s hs
        have hsctrl := exitControl_hold w₀ e K tSwitch s hs.1
        rw [hcmom, hcpos, exitMomentum, hsctrl]
        simpa [exitControl] using hswitch

end GKEK.Internal.Assembly

end

@[expose] public noncomputable section

namespace GKEK.Internal.Assembly

/-- The exit target position ball step in the proof of Proposition (lem:ek-averaging); manuscript,
with the ramp and hold construction. -/
theorem exitTargetPositionBall {d : ℕ} (hd : 0 < d) (qb : GKEK.Pos d)
    (θ R : ℝ) (hR : 0 < R) (r₀ p₀ : GKEK.Pos d)
    (hout : R ^ 2 < ‖r₀‖ ^ 2 + ‖p₀ - θ • r₀‖ ^ 2) :
    ∃ T : ℝ, 0 < T ∧ ∃ c : KineticPath (d := d) T,
      ContinuousOn c.position (Set.Icc 0 T) ∧ c.position 0 = r₀ ∧
      c.momentum 0 = p₀ ∧ R < ‖c.position T‖ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        R ^ 2 < ‖c.position t‖ ^ 2 + ‖c.momentum t - θ • c.position t‖ ^ 2 ∧
        (‖r₀‖ ≤ R → ∃ e : GKEK.Pos d, ∃ M K tSwitch : ℝ,
          ‖e‖ = 1 ∧ p₀ - θ • r₀ = ‖p₀ - θ • r₀‖ • e ∧
          ‖p₀ - θ • r₀‖ < M ∧ R + |θ| * R + 1 < M ∧ 0 < K ∧
          tSwitch = (M - ‖p₀ - θ • r₀‖) / K ∧ 0 < tSwitch ∧ tSwitch < T ∧
          (∀ s ∈ Set.Icc (0 : ℝ) tSwitch,
            c.momentum s - θ • c.position s = (p₀ - θ • r₀) + (K * s) • e) ∧
          (∀ s ∈ Set.Icc tSwitch T, c.momentum s - θ • c.position s = M • e)) := by
  let _dimensionWitness := hd
  let _basePointWitness := qb
  by_cases houtside : R < ‖r₀‖
  · obtain ⟨T, hT, c, hcont, hstart, hmomentum, hexit, henergy⟩ :=
      exitTargetOutside r₀ p₀ θ R hR houtside
    refine ⟨T, hT, c, hcont, hstart, hmomentum, hexit, ?_⟩
    intro t ht
    refine ⟨henergy t ht, ?_⟩
    intro hinside
    exact False.elim ((not_le_of_gt houtside) hinside)
  · have hinside : ‖r₀‖ ≤ R := le_of_not_gt houtside
    obtain ⟨T, hT, c, hcont, hstart, hmomentum, hexit, henergy⟩ :=
      exitTargetInside r₀ p₀ θ R hR hinside hout
    refine ⟨T, hT, c, hcont, hstart, hmomentum, hexit, ?_⟩
    intro t ht
    obtain ⟨henergy_t, hwitness⟩ := henergy t ht
    exact ⟨henergy_t, fun _ => hwitness⟩

end GKEK.Internal.Assembly

end
