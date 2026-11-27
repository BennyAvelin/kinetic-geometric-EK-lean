/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.Defs
public import GeometricKineticEK.Helper.Assembly.EqEkInhomogeneousHarnack
public import GeometricKineticEK.Helper.Assembly.LemEkAveragingAdmissibleExteriorCurves
public import GeometricKineticEK.Helper.Assembly.LemEkAveragingStationaryHarnackClass
public import GeometricKineticEK.Helper.Regularity.KrSecInterfaceAveragingChainWindows

/-! # Iterated kinetic Harnack along an exterior path -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GKEK.Internal.Assembly

private def iterationKineticHarnackClamp (L t : ℝ) : ℝ := max 0 (min t L)

private theorem iterationKineticHarnackClamp_lipschitz (L : ℝ) :
    LipschitzWith 1 (iterationKineticHarnackClamp L) := by
  change LipschitzWith 1 (fun t => max 0 (min t L))
  exact (LipschitzWith.id.min_const L).const_max 0

private theorem iterationKineticHarnackClamp_mem {L t : ℝ} (hL : 0 < L) :
    iterationKineticHarnackClamp L t ∈ Set.Icc 0 L := by
  change 0 ≤ max 0 (min t L) ∧ max 0 (min t L) ≤ L
  exact ⟨le_max_left _ _, max_le hL.le (min_le_right _ _)⟩

private noncomputable def iterationKineticHarnackExtendedMomentum {d : ℕ} {L : ℝ}
    (cpath : KineticPath (d := d) L) (t : ℝ) : GKEK.Pos d :=
  cpath.momentum (iterationKineticHarnackClamp L t)

private theorem iterationKineticHarnackExtendedMomentum_lipschitz {d : ℕ} {L : ℝ}
    (hL : 0 < L) (cpath : KineticPath (d := d) L) :
    LipschitzWith cpath.momentumLipschitz
      (iterationKineticHarnackExtendedMomentum cpath) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  have hpath := (lipschitzOnWith_iff_dist_le_mul.mp cpath.momentum_lipschitz)
    (iterationKineticHarnackClamp L s) (iterationKineticHarnackClamp_mem hL)
    (iterationKineticHarnackClamp L t) (iterationKineticHarnackClamp_mem hL)
  have hclamp := (iterationKineticHarnackClamp_lipschitz L).dist_le_mul s t
  have hclamp' : dist (iterationKineticHarnackClamp L s)
      (iterationKineticHarnackClamp L t) ≤ dist s t := by
    simpa using hclamp
  change dist (cpath.momentum (iterationKineticHarnackClamp L s))
      (cpath.momentum (iterationKineticHarnackClamp L t)) ≤ _
  exact hpath.trans (mul_le_mul_of_nonneg_left hclamp' (NNReal.coe_nonneg _))

private noncomputable def iterationKineticHarnackExtendedPosition {d : ℕ} {L : ℝ}
    (cpath : KineticPath (d := d) L) (t : ℝ) : GKEK.Pos d :=
  cpath.position 0 + ∫ s in (0 : ℝ)..t, iterationKineticHarnackExtendedMomentum cpath s

private theorem iterationKineticHarnackExtendedPosition_deriv {d : ℕ} {L : ℝ}
    (hL : 0 < L) (cpath : KineticPath (d := d) L) (t : ℝ) :
    HasDerivAt (iterationKineticHarnackExtendedPosition cpath)
      (iterationKineticHarnackExtendedMomentum cpath t) t := by
  unfold iterationKineticHarnackExtendedPosition
  have hpcont : Continuous (iterationKineticHarnackExtendedMomentum cpath) :=
    (iterationKineticHarnackExtendedMomentum_lipschitz hL cpath).continuous
  have hpint : IntervalIntegrable (iterationKineticHarnackExtendedMomentum cpath)
      volume 0 t := hpcont.intervalIntegrable _ _
  exact (intervalIntegral.integral_hasDerivAt_right hpint
    (hpcont.stronglyMeasurableAtFilter volume (𝓝 t)) (hpcont.continuousAt)).const_add _

private theorem iterationKineticHarnackExtendedPosition_eq {d : ℕ} {L t : ℝ}
    (_hL : 0 < L) (cpath : KineticPath (d := d) L) (ht : t ∈ Set.Icc 0 L) :
    iterationKineticHarnackExtendedPosition cpath t = cpath.position t := by
  have hcont : ContinuousOn cpath.position (Set.Icc 0 t) :=
    cpath.position_continuous.mono (Set.Icc_subset_Icc_right ht.2)
  have hderiv : ∀ s ∈ Set.Ioo 0 t,
      HasDerivAt cpath.position (cpath.momentum s) s := by
    intro s hs
    exact cpath.position_deriv s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
  have hMomCont : ContinuousOn cpath.momentum (Set.Icc 0 t) :=
    cpath.momentum_lipschitz.continuousOn.mono
      (Set.Icc_subset_Icc_right ht.2)
  have hint : IntervalIntegrable cpath.momentum volume 0 t :=
    hMomCont.intervalIntegrable_of_Icc ht.1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont hderiv hint
  have hchange : ∫ s in (0 : ℝ)..t, iterationKineticHarnackExtendedMomentum cpath s =
      ∫ s in (0 : ℝ)..t, cpath.momentum s := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hsIcc0t : s ∈ Set.Icc 0 t := by
      simpa [Set.uIcc_of_le ht.1] using hs
    have hsIcc : s ∈ Set.Icc 0 L := ⟨hsIcc0t.1, le_trans hsIcc0t.2 ht.2⟩
    simp [iterationKineticHarnackExtendedMomentum, iterationKineticHarnackClamp,
      max_eq_right hsIcc.1, min_eq_left hsIcc.2]
  unfold iterationKineticHarnackExtendedPosition
  rw [hchange, hFTC]
  simp

private def iterationKineticHarnackCenter {d : ℕ} (z : ℝ × GKEK.Phase d)
    (τ r : ℝ) : ℝ × GKEK.Phase d :=
  (z.1 + τ * r ^ 2, GKEK.Phase.mk (z.2.q + (τ * r ^ 2) • z.2.p) z.2.p)

private theorem iterationKineticHarnack_phaseMk_norm_le {d : ℕ}
    (q p : GKEK.Pos d) : ‖GKEK.Phase.mk q p‖ ≤ ‖q‖ + ‖p‖ := by
  have hdecomp : GKEK.Phase.mk q p = GKEK.Phase.mk q 0 + GKEK.Phase.mk 0 p := by
    apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
    simp [GKEK.Phase.mk, WithLp.equiv_apply]
  rw [hdecomp]
  calc
    ‖GKEK.Phase.mk q 0 + GKEK.Phase.mk 0 p‖ ≤
        ‖GKEK.Phase.mk q 0‖ + ‖GKEK.Phase.mk 0 p‖ := norm_add_le _ _
    _ = ‖q‖ + ‖p‖ := by
      simp [GKEK.Phase.mk, PiLp.norm_eq_of_L2]

private theorem iterationKineticHarnack_phase_sub_mk {d : ℕ}
    (x y : GKEK.Phase d) :
    x - y = GKEK.Phase.mk (x.q - y.q) (x.p - y.p) := by
  apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
  apply Prod.ext <;> rfl

private theorem iterationKineticHarnack_openCylinder_isOpen {d : ℕ}
    (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    IsOpen (GKEK.kineticOpenCylinder r hr z₀) := by
  have htime₁ : IsOpen {z : ℝ × GKEK.Phase d | z₀.1 - r ^ 2 < z.1} :=
    isOpen_lt continuous_const continuous_fst
  have htime₂ : IsOpen {z : ℝ × GKEK.Phase d | z.1 < z₀.1} :=
    isOpen_lt continuous_fst continuous_const
  have hq : Continuous fun z : ℝ × GKEK.Phase d => z.2.q := by
    exact (WithLp.continuous_fst 2 _ _).comp continuous_snd
  have hp : Continuous fun z : ℝ × GKEK.Phase d => z.2.p := by
    exact (WithLp.continuous_snd 2 _ _).comp continuous_snd
  have hposVec : Continuous fun z : ℝ × GKEK.Phase d =>
      z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p := by
    exact hq.sub continuous_const |>.sub
      ((continuous_fst.sub continuous_const).smul continuous_const)
  have hpos : Continuous fun z : ℝ × GKEK.Phase d =>
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ := continuous_norm.comp hposVec
  have hvelVec : Continuous fun z : ℝ × GKEK.Phase d => z.2.p - z₀.2.p :=
    hp.sub continuous_const
  have hvel : Continuous fun z : ℝ × GKEK.Phase d => ‖z.2.p - z₀.2.p‖ :=
    continuous_norm.comp hvelVec
  simp only [GKEK.kineticOpenCylinder, Set.ofPred_and]
  exact htime₁.inter (htime₂.inter
    ((isOpen_lt hpos continuous_const).inter (isOpen_lt hvel continuous_const)))

private theorem iterationKineticHarnack_openCylinder_subset_cylinder {d : ℕ}
    (r : ℝ) (hr : 0 < r) (z : ℝ × GKEK.Phase d) :
    GKEK.kineticOpenCylinder r hr z ⊆ GKEK.kineticCylinder r hr z := by
  intro x hx
  simp only [GKEK.kineticOpenCylinder, GKEK.kineticCylinder,
    Set.mem_ofPred_eq] at hx ⊢
  exact ⟨hx.1, le_of_lt hx.2.1, hx.2.2.1, hx.2.2.2⟩

private theorem iterationKineticHarnack_base_in_openCylinder {d : ℕ}
    (τ r : ℝ) (z : ℝ × GKEK.Phase d)
    (hτ : 0 < τ) (hτ1 : τ < 1) (hr : 0 < r) :
    z ∈ GKEK.kineticOpenCylinder r hr (iterationKineticHarnackCenter z τ r) := by
  change z.1 + τ * r ^ 2 - r ^ 2 < z.1 ∧ z.1 < z.1 + τ * r ^ 2 ∧
    ‖z.2.q - (z.2.q + (τ * r ^ 2) • z.2.p) -
      (z.1 - (z.1 + τ * r ^ 2)) • z.2.p‖ < r ^ 3 ∧
    ‖z.2.p - z.2.p‖ < r
  have hq : z.2.q - (z.2.q + (τ * r ^ 2) • z.2.p) -
      (z.1 - (z.1 + τ * r ^ 2)) • z.2.p = 0 := by module
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [sq_pos_of_pos hr, mul_pos hτ (sq_pos_of_pos hr)]
  · nlinarith [mul_pos hτ (sq_pos_of_pos hr)]
  · rw [hq]
    simpa using (show 0 < r ^ 3 by positivity)
  · simp [hr]

private theorem iterationKineticHarnack_smallBase_in_openCentered
    {d : ℕ} {τ r s : ℝ} (z x : ℝ × GKEK.Phase d)
    (hτ : 0 < τ) (hr : 0 < r) (hs : 0 < s)
    (hrsmall : r < s)
    (hmargin : r ^ 2 < (1 - τ) * s ^ 2)
    (hx : x ∈ GKEK.kineticCylinder r hr z) :
    x ∈ GKEK.kineticOpenCylinder s hs (iterationKineticHarnackCenter z τ s) := by
  simp only [GKEK.kineticCylinder, Set.mem_ofPred_eq] at hx
  simp only [GKEK.kineticOpenCylinder, Set.mem_ofPred_eq]
  dsimp only [iterationKineticHarnackCenter]
  simp only [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk, WithLp.ofLp_toLp]
  rcases hx with ⟨htlow, hthigh, hq, hp⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hshift : z.1 + τ * s ^ 2 - s ^ 2 < z.1 - r ^ 2 := by
      nlinarith [hmargin]
    exact hshift.trans htlow
  · have htop : z.1 < z.1 + τ * s ^ 2 := by
      nlinarith [mul_pos hτ (sq_pos_of_pos hs)]
    exact lt_of_le_of_lt hthigh htop
  · have hcancel :
        x.2.ofLp.1 - (z.2.ofLp.1 + (τ * s ^ 2) • z.2.ofLp.2) -
          (x.1 - (z.1 + τ * s ^ 2)) • z.2.ofLp.2 =
            x.2.ofLp.1 - z.2.ofLp.1 - (x.1 - z.1) • z.2.ofLp.2 := by module
    rw [hcancel]
    calc
      ‖x.2.q - z.2.q - (x.1 - z.1) • z.2.p‖ < r ^ 3 := hq
      _ < s ^ 3 := by
        have hfactor : 0 < (s - r) * (s ^ 2 + s * r + r ^ 2) :=
          mul_pos (sub_pos.mpr hrsmall) (by positivity)
        have hcube : s ^ 3 - r ^ 3 = (s - r) * (s ^ 2 + s * r + r ^ 2) := by ring
        linarith [hfactor, hcube]
  · exact lt_trans hp hrsmall

private theorem iterationKineticHarnack_cylinder_near_base {d : ℕ}
    (τ r R : ℝ) (z x : ℝ × GKEK.Phase d)
    (hτ : 0 ≤ τ) (hτ1 : τ < 1) (hR : 0 ≤ R) (hp : ‖z.2.p‖ ≤ R)
    (hr : 0 < r) (hr1 : r ≤ 1)
    (hx : x ∈ GKEK.kineticCylinder r hr
      (iterationKineticHarnackCenter z τ r)) :
    dist x z ≤ (R + 2) * r := by
  simp only [GKEK.kineticCylinder, iterationKineticHarnackCenter,
    GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_toLp,
    Set.mem_ofPred_eq] at hx
  rcases hx with ⟨htlo, hthi, hqerr, hperr⟩
  have htimeLo : -r ^ 2 ≤ x.1 - z.1 := by nlinarith
  have htimeHi : x.1 - z.1 ≤ r ^ 2 := by nlinarith
  have htime : |x.1 - z.1| ≤ r ^ 2 := abs_le.mpr ⟨htimeLo, htimeHi⟩
  have htimeNorm : ‖x.1 - z.1‖ ≤ r ^ 2 := by simpa [Real.norm_eq_abs] using htime
  have hqeq : x.2.q - z.2.q =
      (x.2.q - (z.2.q + (τ * r ^ 2) • z.2.p) -
        (x.1 - (z.1 + τ * r ^ 2)) • z.2.p) + (x.1 - z.1) • z.2.p := by
    module
  have hqbound : ‖x.2.q - z.2.q‖ ≤ r ^ 3 + r ^ 2 * R := by
    rw [hqeq]
    calc
      _ ≤ ‖x.2.q - (z.2.q + (τ * r ^ 2) • z.2.p) -
          (x.1 - (z.1 + τ * r ^ 2)) • z.2.p‖ +
            ‖(x.1 - z.1) • z.2.p‖ := norm_add_le _ _
      _ ≤ r ^ 3 + r ^ 2 * R := by
        have hsmul : ‖(x.1 - z.1) • z.2.p‖ ≤ r ^ 2 * R := by
          rw [norm_smul]
          exact mul_le_mul htimeNorm hp (norm_nonneg _)
            (sq_nonneg r)
        exact add_le_add hqerr.le hsmul
  have hphase : ‖x.2 - z.2‖ ≤ (R + 2) * r := by
    rw [iterationKineticHarnack_phase_sub_mk]
    calc
      _ ≤ ‖x.2.q - z.2.q‖ + ‖x.2.p - z.2.p‖ :=
        iterationKineticHarnack_phaseMk_norm_le _ _
      _ ≤ r ^ 3 + r ^ 2 * R + r := add_le_add hqbound hperr.le
      _ ≤ (R + 2) * r := by
        have hr0 : 0 ≤ r := le_of_lt hr
        have hr2 : r ^ 2 ≤ r := by
          nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr1)]
        have hr3 : r ^ 3 ≤ r := by
          have hrSq : r ^ 2 ≤ 1 := by
            nlinarith [mul_nonneg (sub_nonneg.mpr hr1) (by positivity : 0 ≤ 1 + r)]
          calc
            r ^ 3 = r ^ 2 * r := by ring
            _ ≤ 1 * r := mul_le_mul_of_nonneg_right hrSq hr0
            _ = r := by ring
        have hRr : r ^ 2 * R ≤ r * R := mul_le_mul_of_nonneg_right hr2 hR
        nlinarith [hr3, hRr]
  rw [dist_eq_norm, Prod.norm_def]
  change max ‖x.1 - z.1‖ ‖x.2 - z.2‖ ≤ (R + 2) * r
  apply max_le
  · calc
      ‖x.1 - z.1‖ = |x.1 - z.1| := Real.norm_eq_abs _
      _ ≤ r ^ 2 := htime
      _ ≤ (R + 2) * r := by
        have hr0 : 0 ≤ r := le_of_lt hr
        have hr2 : r ^ 2 ≤ r := by
          nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr1)]
        nlinarith [mul_nonneg (show 0 ≤ R + 1 by linarith) hr0]
  · exact hphase

private def iterationKineticHarnackReflection {d : ℕ} (x : GKEK.Phase d) :
    GKEK.Phase d := GKEK.Phase.mk (-x.q) x.p

private theorem iterationKineticHarnack_reflection_continuous {d : ℕ} :
    Continuous (iterationKineticHarnackReflection (d := d)) := by
  have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) :=
    WithLp.continuous_fst 2 _ _
  have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
    WithLp.continuous_snd 2 _ _
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm.continuous.comp
    ((continuous_neg.comp hq).prodMk hp)

private theorem iterationKineticHarnack_terminal_closed {d : ℕ}
    (U : GKEK.Pos d → ℝ) (lam : ℝ) (qb : GKEK.Pos d)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B) : IsClosed B := by
  rcases hB.1 with ⟨θ, r, hθ, hr, rfl⟩
  rw [GKEK.tiltedEllipsoid]
  have hq : Continuous (fun x : GKEK.Phase d => x.q) := WithLp.continuous_fst 2 _ _
  have hp : Continuous (fun x : GKEK.Phase d => ‖x.p‖) := by
    exact continuous_norm.comp (WithLp.continuous_snd 2 _ _)
  have hq' : Continuous fun x : GKEK.Phase d => x.q - qb := hq.sub continuous_const
  have hp' : Continuous fun x : GKEK.Phase d => x.p + θ • (x.q - qb) := by
    exact (WithLp.continuous_snd 2 _ _).add
      ((continuous_const : Continuous fun _ : GKEK.Phase d => θ).smul hq')
  have hsum : Continuous fun x : GKEK.Phase d =>
      ‖x.q - qb‖ ^ 2 + ‖x.p + θ • (x.q - qb)‖ ^ 2 := by
    exact ((continuous_norm.comp hq').pow 2).add ((continuous_norm.comp hp').pow 2)
  exact isClosed_le hsum continuous_const

private theorem iterationKineticHarnack_sum_shift (C : ℝ) (N : ℕ) :
    C + C * (∑ j ∈ Finset.Icc 1 N, C ^ j) =
      ∑ j ∈ Finset.Icc 1 (N + 1), C ^ j := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hsumN : ∑ j ∈ Finset.Icc 1 (N + 1), C ^ j =
          (∑ j ∈ Finset.Icc 1 N, C ^ j) + C ^ (N + 1) :=
        Finset.sum_Icc_succ_top (a := 1) (b := N) (by omega) (fun j => C ^ j)
      have hsumN' : ∑ j ∈ Finset.Icc 1 (N + 2), C ^ j =
          (∑ j ∈ Finset.Icc 1 (N + 1), C ^ j) + C ^ (N + 2) :=
        Finset.sum_Icc_succ_top (a := 1) (b := N + 1) (by omega) (fun j => C ^ j)
      rw [hsumN] at ih
      calc
        C + C * (∑ j ∈ Finset.Icc 1 (N + 1), C ^ j) =
            C + C * ((∑ j ∈ Finset.Icc 1 N, C ^ j) + C ^ (N + 1)) := by rw [hsumN]
        _ = (C + C * (∑ j ∈ Finset.Icc 1 N, C ^ j)) + C ^ (N + 1) * C := by
              rw [pow_succ]
              ring
        _ = ((∑ j ∈ Finset.Icc 1 N, C ^ j) + C ^ (N + 1)) + C ^ (N + 1) * C := by
          rw [ih]
        _ = (∑ j ∈ Finset.Icc 1 (N + 1), C ^ j) + C ^ (N + 2) := by
          rw [← hsumN]
          simp only [pow_succ]
        _ = ∑ j ∈ Finset.Icc 1 (N + 2), C ^ j := hsumN'.symm

private theorem iterationKineticHarnack_iterate {C e : ℝ} (hC : 0 ≤ C)
    (N : ℕ) (a : ℕ → ℝ)
    (hstep : ∀ j, j < N → a j ≤ C * (a (j + 1) + e)) :
    a 0 ≤ C ^ N * a N + e * (∑ j ∈ Finset.Icc 1 N, C ^ j) := by
  induction N generalizing a with
  | zero => simp
  | succ N ih =>
      have hfirst := hstep 0 (by omega)
      have htail := ih (fun j => a (j + 1)) (fun j hj => hstep (j + 1) (by omega))
      have hmul := mul_le_mul_of_nonneg_left htail hC
      calc
        a 0 ≤ C * (a 1 + e) := hfirst
        _ = C * a 1 + C * e := by ring
        _ ≤ C * (C ^ N * a (N + 1) + e *
            (∑ j ∈ Finset.Icc 1 N, C ^ j)) + C * e :=
          add_le_add hmul le_rfl
        _ = C ^ (N + 1) * a (N + 1) +
            e * (C * (∑ j ∈ Finset.Icc 1 N, C ^ j) + C) := by
          rw [pow_succ]
          ring
        _ = C ^ (N + 1) * a (N + 1) +
            e * (∑ j ∈ Finset.Icc 1 (N + 1), C ^ j) := by
          rw [show C * (∑ j ∈ Finset.Icc 1 N, C ^ j) + C =
            C + C * (∑ j ∈ Finset.Icc 1 N, C ^ j) by ring,
            iterationKineticHarnack_sum_shift]

set_option maxHeartbeats 400000 in
-- The bounded increase is needed for the explicit cylinder coordinate reductions below.
/-- The iterate kinetic harnack step in the proof of Proposition (lem:ek-averaging). -/
theorem iterateKineticHarnack {d : ℕ} (U : GKEK.Pos d → ℝ)
    (qa qb : GKEK.Pos d) (hU : GKEK.Standing U qa qb) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (lam : ℝ)
    (hlevel : GKEK.IsLevel U qa qb lam) (B : Set (GKEK.Phase d))
    (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k))
    (L : ℝ) (hL : 0 < L) (cpath : KineticPath (d := d) L)
    (hExterior : ∀ t ∈ Set.Icc (0 : ℝ) L,
      GKEK.Phase.mk (qb - cpath.position t) (cpath.momentum t) ∉ B) :
    let r0 : ℝ := 1 / 20
    let τ₀ : ℝ := (19 / 8 : ℝ) * r0 ^ 2
    ∃ ellD C c ell₀ : ℝ, ∃ N₀ : ℕ,
      0 < ellD ∧ 0 < C ∧ 0 < c ∧ 0 < ell₀ ∧ ell₀ ≤ ellD ∧
      ∀ N : ℕ, N₀ ≤ N → (hN : 0 < N) →
        let h : ℝ := L / N
        let ℓ : ℝ := Real.sqrt (h / τ₀)
        ℓ < ell₀ → ∀ T : ℝ, 0 < T →
          let wε := GKEK.Internal.Assembly.selectedKilledEvolution w ε
          let uT := GKEK.Internal.Assembly.killedTimeIntegral wε T
          let fT : ℝ × GKEK.Phase d → ℝ :=
            fun z => uT (GKEK.Phase.mk (-z.2.q) z.2.p)
          fT (0, GKEK.Phase.mk (cpath.position 0 - qb) (cpath.momentum 0)) ≤
              C ^ N * fT (L, GKEK.Phase.mk (cpath.position L - qb) (cpath.momentum L)) +
                ℓ ^ 2 * ∑ j ∈ Finset.Icc 1 N, C ^ j ∧
            ∀ x ∈ GKEK.kineticCylinder (r0 * ℓ / 4) (by positivity)
                (0, GKEK.Phase.mk (cpath.position 0 - qb) (cpath.momentum 0)),
              fT x ≤ C ^ (N + 1) *
                fT (L, GKEK.Phase.mk (cpath.position L - qb) (cpath.momentum L)) +
                  ℓ ^ 2 * ∑ j ∈ Finset.Icc 1 (N + 1), C ^ j := by
  classical
  dsimp only
  have hd : 0 < d := by
    by_contra hnot
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos hnot
    subst d
    exact hU.ne (Subsingleton.elim _ _)
  have hBclosed := iterationKineticHarnack_terminal_closed U lam qb B hB
  let y : ℝ → GKEK.Pos d := fun t =>
    iterationKineticHarnackExtendedPosition cpath t - qb
  let p : ℝ → GKEK.Pos d := iterationKineticHarnackExtendedMomentum cpath
  let E : Set (GKEK.Phase d) := {x | iterationKineticHarnackReflection x ∉ B}
  let O : Set (ℝ × GKEK.Phase d) := Set.univ ×ˢ E
  have hEopen : IsOpen E := by
    have hpre : IsClosed {x : GKEK.Phase d |
        iterationKineticHarnackReflection x ∈ B} :=
      hBclosed.preimage iterationKineticHarnack_reflection_continuous
    change IsOpen {x : GKEK.Phase d |
      iterationKineticHarnackReflection x ∈ B}ᶜ
    exact hpre.isOpen_compl
  have hOopen : IsOpen O := isOpen_univ.prod hEopen
  have hyderiv : ∀ t, HasDerivAt y (p t) t := by
    intro t
    exact (iterationKineticHarnackExtendedPosition_deriv hL cpath t).sub_const qb
  have hpEq : ∀ t ∈ Set.Icc (0 : ℝ) L, p t = cpath.momentum t := by
    intro t ht
    change cpath.momentum (iterationKineticHarnackClamp L t) = cpath.momentum t
    rw [iterationKineticHarnackClamp, min_eq_left ht.2, max_eq_right ht.1]
  have hyEq : ∀ t ∈ Set.Icc (0 : ℝ) L,
      y t = cpath.position t - qb := by
    intro t ht
    simp [y, iterationKineticHarnackExtendedPosition_eq hL cpath ht]
  let pathFn : Set.Icc (0 : ℝ) L → ℝ × GKEK.Phase d := fun t =>
    (t.1, GKEK.Phase.mk (y t.1) (p t.1))
  let K : Set (ℝ × GKEK.Phase d) := Set.range pathFn
  have hPosSub : Continuous (fun t : Set.Icc (0 : ℝ) L => cpath.position t.1) :=
    cpath.position_continuous.comp_continuous continuous_subtype_val (fun t => t.2)
  have hMomCont : ContinuousOn cpath.momentum (Set.Icc (0 : ℝ) L) :=
    cpath.momentum_lipschitz.continuousOn
  have hMomSub : Continuous (fun t : Set.Icc (0 : ℝ) L => cpath.momentum t.1) :=
    hMomCont.comp_continuous continuous_subtype_val (fun t => t.2)
  have hySub : Continuous (fun t : Set.Icc (0 : ℝ) L => y t.1) := by
    have hbase : Continuous (fun t : Set.Icc (0 : ℝ) L => cpath.position t.1 - qb) :=
      hPosSub.sub continuous_const
    exact hbase.congr fun t => (hyEq t.1 t.2).symm
  have hpSub : Continuous (fun t : Set.Icc (0 : ℝ) L => p t.1) :=
    hMomSub.congr fun t => (hpEq t.1 t.2).symm
  have hpathFn : Continuous pathFn := by
    have hphase : Continuous fun t : Set.Icc (0 : ℝ) L =>
        GKEK.Phase.mk (y t.1) (p t.1) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm.continuous.comp
        (hySub.prodMk hpSub)
    exact continuous_subtype_val.prodMk hphase
  have hKcompact : IsCompact K := by
    dsimp [K]
    simpa using (isCompact_univ.image hpathFn)
  have hKsubsetO : K ⊆ O := by
    rintro z ⟨t, rfl⟩
    refine ⟨Set.mem_univ _, ?_⟩
    change iterationKineticHarnackReflection
      (GKEK.Phase.mk (y t.1) (p t.1)) ∉ B
    have hreflect : iterationKineticHarnackReflection
        (GKEK.Phase.mk (y t.1) (p t.1)) =
          GKEK.Phase.mk (qb - cpath.position t.1) (cpath.momentum t.1) := by
      apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
      have hy0 := hyEq t.1 t.2
      have hp0 := hpEq t.1 t.2
      simp only [iterationKineticHarnackReflection, GKEK.Phase.mk,
        GKEK.Phase.q, GKEK.Phase.p, WithLp.equiv_apply]
      rw [hy0, hp0]
      congr 1; abel
    rw [hreflect]
    exact hExterior t.1 t.2
  obtain ⟨δ, hδ, hδO⟩ := hKcompact.exists_thickening_subset_open hOopen hKsubsetO
  obtain ⟨R, hRball⟩ :=
    (Metric.isBounded_iff_subset_ball (0 : ℝ × GKEK.Phase d)).mp hKcompact.isBounded
  have ht0 : (0 : ℝ) ∈ Set.Icc 0 L := ⟨le_rfl, hL.le⟩
  have z0K : ((0, GKEK.Phase.mk (y 0) (p 0)) : ℝ × GKEK.Phase d) ∈ K :=
    ⟨⟨0, ht0⟩, rfl⟩
  have hRpos : 0 < R := by
    have hball := hRball z0K
    have hnorm : ‖((0 : ℝ), GKEK.Phase.mk (y 0) (p 0))‖ < R := by
      simpa [Metric.mem_ball, dist_eq_norm, Prod.norm_def] using hball
    exact lt_of_le_of_lt (norm_nonneg _) hnorm
  have hKmom : ∀ z ∈ K, ‖z.2.p‖ ≤ R := by
    intro z hz
    have hball := hRball hz
    have hnorm : ‖z‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hball
    have hphase : ‖z.2‖ ≤ ‖z‖ := by
      rw [Prod.norm_def]
      exact le_max_right _ _
    exact (WithLp.norm_snd_le (p := 2) (α := GKEK.Pos d) (β := GKEK.Pos d) z.2).trans
      (hphase.trans hnorm.le)
  let ellD : ℝ := min 1 (δ / (2 * (R + 2)))
  have hellD : 0 < ellD := by
    dsimp [ellD]
    positivity
  have hellD1 : ellD ≤ 1 := by dsimp [ellD]; exact min_le_left _ _
  have hellDδ : ellD ≤ δ / (2 * (R + 2)) := by
    dsimp [ellD]
    exact min_le_right _ _
  let Ktube : Set (ℝ × GKEK.Phase d) := Metric.cthickening (δ / 2) K
  have hKtube : IsCompact Ktube := by
    exact hKcompact.cthickening
  have hKtubeO : Ktube ⊆ O := by
    exact (Metric.cthickening_subset_thickening' (by positivity : 0 < δ)
      (by linarith : δ / 2 < δ) K).trans hδO
  have hCylinderTube : ∀ z ∈ K, ∀ r (hr : 0 < r), r ≤ ellD →
      GKEK.kineticCylinder r hr
        (iterationKineticHarnackCenter z ((19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2) r) ⊆ Ktube := by
    intro z hz r hr hrD x hx
    have hpz := hKmom z hz
    have hnear := iterationKineticHarnack_cylinder_near_base
      ((19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2) r R z x (by norm_num) (by norm_num)
      (le_of_lt hRpos) hpz hr (hrD.trans hellD1) hx
    have hcoef : 0 ≤ R + 2 := by linarith
    have hdist : dist x z ≤ δ / 2 := by
      calc
        dist x z ≤ (R + 2) * r := hnear
        _ ≤ (R + 2) * ellD := mul_le_mul_of_nonneg_left hrD hcoef
        _ ≤ (R + 2) * (δ / (2 * (R + 2))) :=
          mul_le_mul_of_nonneg_left hellDδ hcoef
        _ = δ / 2 := by field_simp [ne_of_gt (by linarith : 0 < R + 2)]
    have hball : x ∈ Metric.closedBall z (δ / 2) := by
      simpa [Metric.mem_closedBall, dist_comm] using hdist
    have hsingleton : Metric.closedBall z (δ / 2) ⊆ Metric.cthickening (δ / 2) ({z} : Set _) :=
      Metric.closedBall_subset_cthickening_singleton z (δ / 2)
    exact Metric.cthickening_subset_of_subset (δ / 2)
      (Set.singleton_subset_iff.mpr hz) (hsingleton hball)
  have hcover : ∀ z ∈ K, ∀ r (hr : 0 < r), r ≤ ellD →
      GKEK.kineticCylinder r hr
        (iterationKineticHarnackCenter z ((19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2) r) ⊆ O :=
    fun z hz r hr hrD => (hCylinderTube z hz r hr hrD).trans hKtubeO
  let hDriftFn : ℝ × GKEK.Phase d → GKEK.Pos d :=
    fun z => -gradient U (-z.2.q) - γ • z.2.p
  have hclass := stationaryHarnackClass U qa qb hU γ ε hγ hε lam hlevel B hB w hw
  dsimp only at hclass
  obtain ⟨hClassDrift, hClassT⟩ := hclass
  obtain ⟨Mdrift, hMdrift, hDriftAE⟩ := hClassDrift Ktube hKtube hKtubeO
  have hBbound : ∀ z ∈ K, ∀ r (hr : 0 < r), r ≤ ellD →
      ∀ᵐ x ∂(volume.restrict
        (GKEK.kineticCylinder r hr
          (iterationKineticHarnackCenter z ((19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2) r))),
        ‖hDriftFn x‖ ≤ Mdrift := by
    intro z hz r hr hrD
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (hCylinderTube z hz r hr hrD) hDriftAE] with x hx
    simpa [hDriftFn] using hx
  have hHarnack := inhomogeneousHarnack hd γ ε ellD hγ hε hellD O hOopen K hKcompact
    hKsubsetO hDriftFn Mdrift hMdrift hcover hBbound
  dsimp only at hHarnack
  obtain ⟨Cbase, c, ellH, hCbase, hc, hellH, hellHD, hclimit, hHarnackAll⟩ := hHarnack
  let C : ℝ := max Cbase 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hC1 : 1 ≤ C := by dsimp [C]; exact le_max_right _ _
  have hCbaseC : Cbase ≤ C := by dsimp [C]; exact le_max_left _ _
  let tau : ℝ := (19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2
  have htau : 0 < tau := by dsimp [tau]; norm_num
  have htau1 : tau < 1 := by dsimp [tau]; norm_num
  let Mpath : ℝ := cpath.momentumLipschitz
  have hMpath : 0 ≤ Mpath := by dsimp [Mpath]; positivity
  have hpLip0 : LipschitzOnWith cpath.momentumLipschitz p (Set.Icc 0 L) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro s hs t ht
    rw [hpEq s hs, hpEq t ht]
    exact (lipschitzOnWith_iff_dist_le_mul.mp cpath.momentum_lipschitz) s hs t ht
  have hpLip : LipschitzOnWith (Real.toNNReal Mpath) p (Set.Icc 0 L) := by
    simpa [Mpath] using hpLip0
  have hPathInO : ∀ t ∈ Set.Icc (0 : ℝ) L,
      (t, GKEK.Phase.mk (y t) (p t)) ∈ O := by
    intro t ht
    exact hKsubsetO ⟨⟨t, ht⟩, rfl⟩
  obtain ⟨N₀, hChainN⟩ := GKEK.Internal.Regularity.averagingChainWindows
    L tau Mpath hL htau rfl hMpath O hOopen y p hyderiv hpLip hKcompact hPathInO
  refine ⟨ellD, C, c, ellH, N₀, hellD, hC, hc, hellH, hellHD, ?_⟩
  intro N hN hNpos hEll T hT
  let h : ℝ := L / (N : ℝ)
  let ell : ℝ := Real.sqrt (h / tau)
  have hNreal : 0 < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hhpos : 0 < h := div_pos hL hNreal
  have hhN : (N : ℝ) * h = L := by
    dsimp [h]
    field_simp
  have hell : 0 < ell := Real.sqrt_pos.2 (div_pos hhpos htau)
  have hell_sq : h = tau * ell ^ 2 := by
    dsimp [ell]
    rw [Real.sq_sqrt (le_of_lt (div_pos hhpos htau))]
    field_simp
  have hell_lt : ell < ellH := by
    simpa [ell, h, tau] using hEll
  have hell_leD : ell ≤ ellD := hell_lt.le.trans hellHD
  have hWindows := hChainN N hN hNpos
  rcases hClassT T hT with ⟨hfTcont, hfSob, hfTnonneg, hSrange, hlocalT⟩
  let S : ℝ × GKEK.Phase d → ℝ := fun z =>
    1 - (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T
      (GKEK.Phase.mk (-z.2.q) z.2.p)
  have hS : ∀ z ∈ O, 0 ≤ S z ∧ S z ≤ 1 := by
    intro z hz
    exact hSrange z
  have hsol : ∀ z ∈ K, ∀ r (hr : 0 < r), r ≤ ellD →
      GKEK.IsKineticCylinderLocalWeakSolution r hr
        (iterationKineticHarnackCenter z tau r) γ ε hDriftFn S
        (fun z => GKEK.Internal.Assembly.killedTimeIntegral
          (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T
          (GKEK.Phase.mk (-z.2.q) z.2.p)) := by
    intro z hz r hr hrD
    exact hlocalT r hr (iterationKineticHarnackCenter z tau r)
      (hcover z hz r hr hrD)
  let fT : ℝ × GKEK.Phase d → ℝ := fun z =>
    GKEK.Internal.Assembly.killedTimeIntegral
      (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T
      (GKEK.Phase.mk (-z.2.q) z.2.p)
  have hf0 : ∀ᵐ z ∂(volume.restrict O), 0 ≤ fT z :=
    Filter.Eventually.of_forall hfTnonneg
  have hH := hHarnackAll S hS fT hsol hf0
  rcases hH with ⟨fCont, hRest⟩
  rcases hRest with ⟨hfCont, hRest⟩
  rcases hRest with ⟨hfAE, hRest⟩
  have hcomp := hRest
  let s : ℝ := (ell + ellH) / 2
  have hs : ell < s := by dsimp [s]; linarith
  have hsH : s < ellH := by dsimp [s]; linarith
  have hspos : 0 < s := lt_trans hell hs
  have hsD : s ≤ ellD := hsH.le.trans hellHD
  have hLinks : ∀ j, j < N →
      fT ((j : ℝ) * h, GKEK.Phase.mk (y ((j : ℝ) * h)) (p ((j : ℝ) * h))) ≤
        C * (fT (((j : ℝ) + 1) * h,
          GKEK.Phase.mk (y (((j : ℝ) + 1) * h)) (p (((j : ℝ) + 1) * h))) + ell ^ 2) ∧
        (∀ x, x ∈ GKEK.kineticCylinder (1 / 20 * ell / 4) (by positivity)
          ((j : ℝ) * h, GKEK.Phase.mk (y ((j : ℝ) * h)) (p ((j : ℝ) * h))) →
            fCont x = fT x) ∧
        fCont (((j : ℝ) + 1) * h,
          GKEK.Phase.mk (y (((j : ℝ) + 1) * h)) (p (((j : ℝ) + 1) * h))) =
            fT (((j : ℝ) + 1) * h,
              GKEK.Phase.mk (y (((j : ℝ) + 1) * h)) (p (((j : ℝ) + 1) * h))) ∧
        (((j : ℝ) + 1) * h,
          GKEK.Phase.mk (y (((j : ℝ) + 1) * h)) (p (((j : ℝ) + 1) * h))) ∈
            GKEK.kineticCylinder (1 / 20 * ell / 4) (by positivity)
              (iterationKineticHarnackCenter
                ((j : ℝ) * h, GKEK.Phase.mk (y ((j : ℝ) * h)) (p ((j : ℝ) * h)))
                tau ell) := by
    intro j hj
    have hjR : (j : ℝ) < (N : ℝ) := by exact_mod_cast hj
    have hj1R' : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hj)
    have hj1R : (j : ℝ) + 1 ≤ (N : ℝ) := by simpa using hj1R'
    have htj : j * h ∈ Set.Icc (0 : ℝ) L := by
      constructor
      · positivity
      · calc
          (j : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right hjR.le hhpos.le
          _ = L := hhN
    have htj1 : ((j : ℝ) + 1) * h ∈ Set.Icc (0 : ℝ) L := by
      constructor
      · positivity
      · calc
          ((j : ℝ) + 1) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right hj1R hhpos.le
          _ = L := hhN
    let zj : ℝ × GKEK.Phase d :=
      ((j : ℝ) * h, GKEK.Phase.mk (y ((j : ℝ) * h)) (p ((j : ℝ) * h)))
    let zNext : ℝ × GKEK.Phase d :=
      (((j : ℝ) + 1) * h,
        GKEK.Phase.mk (y (((j : ℝ) + 1) * h)) (p (((j : ℝ) + 1) * h)))
    have hzjK : zj ∈ K := ⟨⟨j * h, htj⟩, rfl⟩
    have hwin := hWindows j hj
    dsimp only at hwin
    rcases hwin with ⟨hvelBound, hposBound, hvelSmall, hposSmall,
      ⟨hAmbientO, hminus, hplus, hNextPlus⟩⟩
    have hvelBound' :
        ‖p (((j : ℝ) + 1) * h) - p ((j : ℝ) * h)‖ ≤ Mpath * h := by
      simpa [h] using hvelBound
    have hposBound' :
        ‖y (((j : ℝ) + 1) * h) - y ((j : ℝ) * h) - h • p ((j : ℝ) * h)‖ ≤ Mpath * h ^ 2 := by
      simpa [h] using hposBound
    have hvelSmall' : Mpath * h < (1 / 20 : ℝ) * ell / 4 := by
      simpa [h, ell] using hvelSmall
    have hposSmall' : Mpath * h ^ 2 < ((1 / 20 : ℝ) * ell / 4) ^ 3 := by
      simpa [h, ell] using hposSmall
    have hzplus : GKEK.kolmogorovMul zj (h, GKEK.Phase.mk 0 0) =
        iterationKineticHarnackCenter zj tau ell := by
      have hzero : (0 : GKEK.Phase d) = GKEK.Phase.mk 0 0 := by
        apply WithLp.ofLp_injective
        rfl
      rw [← hzero]
      apply Prod.ext
      · dsimp [GKEK.kolmogorovMul, iterationKineticHarnackCenter]
        rw [hell_sq]
      · apply WithLp.ofLp_injective
        simp [GKEK.kolmogorovMul, iterationKineticHarnackCenter,
          GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk, WithLp.ofLp_toLp, hell_sq]
    obtain ⟨hpt, _⟩ := hcomp zj hzjK ell hell hell_lt
    have hzjminus : zj ∈ GKEK.kineticCylinder (1 / 20 * ell / 4) (by positivity) zj := by
      change zj.1 - (1 / 20 * ell / 4) ^ 2 < zj.1 ∧ zj.1 ≤ zj.1 ∧
        ‖zj.2.q - zj.2.q - (zj.1 - zj.1) • zj.2.p‖ < (1 / 20 * ell / 4) ^ 3 ∧
        ‖zj.2.p - zj.2.p‖ < 1 / 20 * ell / 4
      refine ⟨?_, le_rfl, ?_, ?_⟩
      · have hr : 0 < 1 / 20 * ell / 4 := by positivity
        nlinarith [sq_pos_of_pos hr]
      · have hzero : zj.2.q - zj.2.q - (zj.1 - zj.1) • zj.2.p = 0 := by module
        rw [hzero, norm_zero]
        exact (show 0 < (1 / 20 * ell / 4) ^ 3 by positivity)
      · have hr : 0 < 1 / 20 * ell / 4 := by positivity
        rw [show zj.2.p - zj.2.p = 0 by abel, norm_zero]
        exact hr
    have hNextPlus' : zNext ∈ GKEK.kineticCylinder (1 / 20 * ell / 4)
        (by positivity) (GKEK.kolmogorovMul zj (h, GKEK.Phase.mk 0 0)) := by
      simpa only [zj, zNext, h] using hNextPlus
    have hzNextPlus : zNext ∈ GKEK.kineticCylinder (1 / 20 * ell / 4)
        (by positivity) (iterationKineticHarnackCenter zj tau ell) := by
      rw [← hzplus]
      exact hNextPlus'
    let rsmall : ℝ := (1 / 20 : ℝ) * ell / 4
    have hsmall : rsmall < s := by
      have hcoef1 : (1 / 20 : ℝ) / 4 < 1 := by norm_num
      calc
        rsmall = ((1 / 20 : ℝ) / 4) * ell := by dsimp [rsmall]; ring
        _ < 1 * ell := mul_lt_mul_of_pos_right hcoef1 hell
        _ = ell := one_mul _
        _ < s := hs
    have hrsmall : 0 < rsmall := by positivity
    have hrhalf : rsmall < s / 2 := by
      dsimp [rsmall]
      nlinarith [hell, hs]
    have hrsmallSq : rsmall ^ 2 < s ^ 2 / 4 := by
      calc
        rsmall ^ 2 = rsmall * rsmall := by ring
        _ < (s / 2) * rsmall := mul_lt_mul_of_pos_right hrhalf hrsmall
        _ < (s / 2) * (s / 2) := mul_lt_mul_of_pos_left hrhalf (by positivity)
        _ = s ^ 2 / 4 := by ring
    have hcoeff : (1 / 4 : ℝ) < 1 - tau := by norm_num [tau]
    have hmargin : rsmall ^ 2 < (1 - tau) * s ^ 2 := by
      calc
        rsmall ^ 2 < s ^ 2 / 4 := hrsmallSq
        _ = (1 / 4 : ℝ) * s ^ 2 := by ring
        _ < (1 - tau) * s ^ 2 := mul_lt_mul_of_pos_right hcoeff (sq_pos_of_pos hspos)
    have htimeStep : h < tau * s ^ 2 := by
      have hdiff := mul_pos htau (mul_pos (sub_pos.mpr hs) (by positivity : 0 < s + ell))
      nlinarith [hell_sq, hdiff]
    have htimeLower :
        zj.1 + tau * s ^ 2 - s ^ 2 < zNext.1 := by
      have hneg : tau * s ^ 2 - s ^ 2 < 0 := by
        have hτneg : tau - 1 < 0 := sub_neg.mpr htau1
        have hsSq : 0 < s ^ 2 := sq_pos_of_pos hspos
        have hprod := mul_neg_of_pos_of_neg hsSq hτneg
        calc
          tau * s ^ 2 - s ^ 2 = s ^ 2 * (tau - 1) := by ring
          _ < 0 := hprod
      dsimp [zj, zNext]
      ring_nf at ⊢
      linarith [hhpos, hneg]
    have htimeUpper : zNext.1 < zj.1 + tau * s ^ 2 := by
      dsimp [zj, zNext]
      ring_nf at ⊢
      linarith [htimeStep]
    have hvelNext : ‖p (((j : ℝ) + 1) * h) - p ((j : ℝ) * h)‖ < s := by
      calc
        ‖p (((j : ℝ) + 1) * h) - p ((j : ℝ) * h)‖ ≤ Mpath * h := hvelBound'
        _ < rsmall := by simpa [rsmall] using hvelSmall'
        _ < s := hsmall
    have hposNext : ‖y (((j : ℝ) + 1) * h) - y ((j : ℝ) * h) - h • p ((j : ℝ) * h)‖ < s ^ 3 := by
      have hfactor : 0 < (s - rsmall) * (s ^ 2 + s * rsmall + rsmall ^ 2) :=
        mul_pos (sub_pos.mpr hsmall) (by positivity)
      have hdiff3 : s ^ 3 - rsmall ^ 3 =
          (s - rsmall) * (s ^ 2 + s * rsmall + rsmall ^ 2) := by ring
      have hsmall3 : rsmall ^ 3 < s ^ 3 := by linarith [hdiff3, hfactor]
      exact lt_of_le_of_lt hposBound' (lt_trans
        (by simpa [rsmall] using hposSmall') hsmall3)
    have hzNextW : zNext ∈ GKEK.kineticOpenCylinder s hspos
        (iterationKineticHarnackCenter zj tau s) := by
      simp only [GKEK.kineticOpenCylinder, Set.mem_ofPred_eq,
        iterationKineticHarnackCenter, GKEK.Phase.q, GKEK.Phase.p,
        GKEK.Phase.mk, WithLp.ofLp_toLp]
      dsimp only [zj, zNext]
      refine ⟨htimeLower, htimeUpper, ?_, hvelNext⟩
      have hcancel :
          (GKEK.Phase.mk (y (((j : ℝ) + 1) * h)) (p (((j : ℝ) + 1) * h))).ofLp.1 -
            ((GKEK.Phase.mk (y ((j : ℝ) * h)) (p ((j : ℝ) * h))).ofLp.1 +
              (tau * s ^ 2) • (GKEK.Phase.mk (y ((j : ℝ) * h)) (p ((j : ℝ) * h))).ofLp.2) -
            ((((j : ℝ) + 1) * h - ((j : ℝ) * h + tau * s ^ 2)) •
              (GKEK.Phase.mk (y ((j : ℝ) * h)) (p ((j : ℝ) * h))).ofLp.2) =
              y (((j : ℝ) + 1) * h) - y ((j : ℝ) * h) - h • p ((j : ℝ) * h) := by
        simp only [GKEK.Phase.mk, WithLp.ofLp_toLp]
        have htimeScalar : ((j : ℝ) + 1) * h - ((j : ℝ) * h + tau * s ^ 2) =
            h - tau * s ^ 2 := by ring
        rw [htimeScalar]
        module
      rw [hcancel]
      exact hposNext
    have hzjW : zj ∈ GKEK.kineticOpenCylinder s hspos
        (iterationKineticHarnackCenter zj tau s) :=
      iterationKineticHarnack_base_in_openCylinder tau s zj htau htau1 hspos
    have hWopen := iterationKineticHarnack_openCylinder_isOpen s hspos
      (iterationKineticHarnackCenter zj tau s)
    have hcoverW : GKEK.kineticCylinder s hspos
        (iterationKineticHarnackCenter zj tau s) ⊆ O := by
      simpa [tau] using hcover zj hzjK s hspos hsD
    have hWO : GKEK.kineticOpenCylinder s hspos
        (iterationKineticHarnackCenter zj tau s) ⊆ O :=
      (iterationKineticHarnack_openCylinder_subset_cylinder s hspos
        (iterationKineticHarnackCenter zj tau s)).trans hcoverW
    have hWD₀ : GKEK.kineticOpenCylinder s hspos
        (iterationKineticHarnackCenter zj tau s) ⊆
          (⋃ z ∈ K, ⋃ r : {r : ℝ // 0 < r ∧ r < ellH},
            GKEK.kineticCylinder r.1 r.2.1 (iterationKineticHarnackCenter z tau r.1)) := by
      intro x hx
      apply Set.mem_iUnion₂.2
      refine ⟨zj, hzjK, Set.mem_iUnion.2 ⟨⟨s, hspos, hsH⟩, ?_⟩⟩
      exact iterationKineticHarnack_openCylinder_subset_cylinder s hspos
        (iterationKineticHarnackCenter zj tau s) hx
    have hEqW := Measure.eqOn_open_of_ae_eq
      (ae_restrict_of_ae_restrict_of_subset hWD₀ hfAE) hWopen
      (hfCont.mono hWD₀) (hfTcont.mono hWO)
    have hpt' := hpt zj hzjminus zNext hzNextPlus
    have hfzj : fCont zj = fT zj := hEqW hzjW
    have hfNext : fCont zNext = fT zNext := hEqW hzNextW
    have hbase := hpt'
    have hbase' : fT zj ≤ Cbase * (fT zNext + ell ^ 2) := by
      simpa [hfzj, hfNext] using hbase
    have hnonneg : 0 ≤ fT zNext + ell ^ 2 := by
      exact add_nonneg (hfTnonneg zNext) (sq_nonneg ell)
    have hlink : fT zj ≤ C * (fT zNext + ell ^ 2) := by
      calc
        fT zj ≤ Cbase * (fT zNext + ell ^ 2) := hbase'
        _ ≤ C * (fT zNext + ell ^ 2) :=
          mul_le_mul_of_nonneg_right hCbaseC hnonneg
    have hEqSmall : ∀ x, x ∈ GKEK.kineticCylinder rsmall (by positivity) zj →
        fCont x = fT x := by
      intro x hx
      have hxW := iterationKineticHarnack_smallBase_in_openCentered
        zj x htau hrsmall hspos hsmall hmargin hx
      exact hEqW hxW
    exact ⟨hlink, (by simpa [zj, rsmall] using hEqSmall), hfNext, hzNextPlus⟩
  let zseq : ℕ → ℝ × GKEK.Phase d := fun m =>
    ((m : ℝ) * h, GKEK.Phase.mk (y ((m : ℝ) * h)) (p ((m : ℝ) * h)))
  have hstepSeq : ∀ j, j < N →
      fT (zseq j) ≤ C * (fT (zseq (j + 1)) + ell ^ 2) := by
    intro j hj
    simpa [zseq] using (hLinks j hj).1
  have hiter := iterationKineticHarnack_iterate (le_of_lt hC) N
    (fun j => fT (zseq j)) hstepSeq
  have hzseq0 : zseq 0 =
      (0, GKEK.Phase.mk (cpath.position 0 - qb) (cpath.momentum 0)) := by
    apply Prod.ext
    · simp [zseq]
    · apply WithLp.ofLp_injective
      simp only [zseq, GKEK.Phase.mk, WithLp.ofLp_toLp]
      norm_num
      exact ⟨hyEq 0 ht0, hpEq 0 ht0⟩
  have htN : (N : ℝ) * h ∈ Set.Icc (0 : ℝ) L := by
    rw [hhN]
    exact ⟨le_of_lt hL, le_rfl⟩
  have hzseqN : zseq N =
      (L, GKEK.Phase.mk (cpath.position L - qb) (cpath.momentum L)) := by
    apply Prod.ext
    · change (N : ℝ) * h = L
      exact hhN
    · apply WithLp.ofLp_injective
      simp only [zseq, GKEK.Phase.mk, WithLp.ofLp_toLp]
      rw [hyEq ((N : ℝ) * h) htN, hpEq ((N : ℝ) * h) htN, hhN]
  have hEnd :
      fT (0, GKEK.Phase.mk (cpath.position 0 - qb) (cpath.momentum 0)) ≤
        C ^ N * fT (L, GKEK.Phase.mk (cpath.position L - qb) (cpath.momentum L)) +
          ell ^ 2 * ∑ j ∈ Finset.Icc 1 N, C ^ j := by
    simpa [hzseq0, hzseqN] using hiter
  have hNearby : ∀ x ∈ GKEK.kineticCylinder (1 / 20 * ell / 4) (by positivity)
      (0, GKEK.Phase.mk (cpath.position 0 - qb) (cpath.momentum 0)),
      fT x ≤ C ^ (N + 1) *
        fT (L, GKEK.Phase.mk (cpath.position L - qb) (cpath.momentum L)) +
          ell ^ 2 * ∑ j ∈ Finset.Icc 1 (N + 1), C ^ j := by
    intro x hx
    rcases hLinks 0 (by omega) with ⟨_, hEqX, hEqNext, hzNextPlus⟩
    have hx0 : x ∈ GKEK.kineticCylinder (1 / 20 * ell / 4) (by positivity)
        (zseq 0) := by
      simpa [zseq, hzseq0] using hx
    have hz0K : zseq 0 ∈ K := by simpa [zseq] using z0K
    obtain ⟨hpt0, _⟩ := hcomp (zseq 0) hz0K ell hell hell_lt
    have hz1plus : zseq 1 ∈ GKEK.kineticCylinder (1 / 20 * ell / 4)
        (by positivity) (iterationKineticHarnackCenter (zseq 0) tau ell) := by
      simpa [zseq] using hzNextPlus
    have hEqNext' : fCont (zseq 1) = fT (zseq 1) := by
      simpa [zseq] using hEqNext
    have hfx : fCont x = fT x := hEqX x hx0
    have hptval := hpt0 x hx0 (zseq 1) hz1plus
    have hbase : fT x ≤ Cbase * (fT (zseq 1) + ell ^ 2) := by
      simpa [hfx, hEqNext'] using hptval
    have hfirst : fT x ≤ C * (fT (zseq 1) + ell ^ 2) := by
      have hnonneg : 0 ≤ fT (zseq 1) + ell ^ 2 :=
        add_nonneg (hfTnonneg (zseq 1)) (sq_nonneg ell)
      calc
        fT x ≤ Cbase * (fT (zseq 1) + ell ^ 2) := hbase
        _ ≤ C * (fT (zseq 1) + ell ^ 2) :=
          mul_le_mul_of_nonneg_right hCbaseC hnonneg
    have hself : fT (zseq N) ≤ C * (fT (zseq N) + ell ^ 2) := by
      have hval : 0 ≤ fT (zseq N) := hfTnonneg (zseq N)
      calc
        fT (zseq N) = 1 * fT (zseq N) := by rw [one_mul]
        _ ≤ C * fT (zseq N) := mul_le_mul_of_nonneg_right hC1 hval
        _ ≤ C * (fT (zseq N) + ell ^ 2) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg ell)) hC.le
    let a : ℕ → ℝ := fun j =>
      if j = 0 then fT x else if j ≤ N then fT (zseq j) else fT (zseq N)
    have hstepA : ∀ j, j < N + 1 → a j ≤ C * (a (j + 1) + ell ^ 2) := by
      intro j hj
      by_cases hj0 : j = 0
      · subst j
        have h1N : 1 ≤ N := by omega
        simpa [a, h1N] using hfirst
      · by_cases hjN : j < N
        · have hj1N : j + 1 ≤ N := Nat.succ_le_of_lt hjN
          simpa [a, hj0, hjN.le, hj1N, zseq] using (hLinks j hjN).1
        · have hjEq : j = N := by omega
          subst j
          have hN1gt : ¬ N + 1 ≤ N := by omega
          have hNne : N ≠ 0 := Nat.ne_of_gt hNpos
          simpa [a, Nat.le_refl N, hN1gt, hNne] using hself
    have hiterNear := iterationKineticHarnack_iterate (le_of_lt hC) (N + 1) a hstepA
    have hnearEnd : fT x ≤ C ^ (N + 1) * fT
        (L, GKEK.Phase.mk (cpath.position L - qb) (cpath.momentum L)) +
          ell ^ 2 * ∑ j ∈ Finset.Icc 1 (N + 1), C ^ j := by
      have hN1gt : ¬ N + 1 ≤ N := by omega
      simpa [a, hN1gt, hzseqN] using hiterNear
    exact hnearEnd
  exact ⟨hEnd, hNearby⟩

end GKEK.Internal.Assembly

end
