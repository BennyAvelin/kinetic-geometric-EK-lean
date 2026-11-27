/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrPropTranslShiftBound.IntegratedSegment

/-! # Translation estimate for a split truncated kernel -/

@[expose] public section

open MeasureTheory
open scoped ContDiff

set_option linter.style.haveILetI false

namespace GKEK.Internal.Regularity

set_option linter.unusedVariables false in
/-- The shift bound step in the proof of the whole-space translation estimate. Split a
time-truncated kernel into short and long parts, estimating the first by translation invariance and
the second by the integrated position derivative. The positive-ε guard is part of the exact target,
although the estimate only needs the scalar multiplier to be measurable and bounded. -/
theorem integral_norm_truncatedKernel_positionShift_le {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (τ ε : ℝ) (hε : 0 < ε) (a : GKEK.Pos d) (χ : ℝ → ℝ)
    (hχ : Measurable χ) (hχrange : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1)
    (k : ℝ × GKEK.Phase d → E)
    (hk : ContDiffOn ℝ 1 k {z | 0 < z.1}) :
    let K : ℝ × GKEK.Phase d → E := fun z =>
      if 0 < z.1 ∧ z.1 ≤ τ then k z else 0
    let short : ℝ × GKEK.Phase d → E := fun z => χ (z.1 / ε) • K z
    let long : ℝ × GKEK.Phase d → E := fun z => (1 - χ (z.1 / ε)) • K z
    let D : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] E := fun z =>
      fderiv ℝ (fun q : GKEK.Pos d => long (z.1, GKEK.Phase.mk q z.2.p)) z.2.q
    Integrable K volume → Measurable (fun z => ‖D z‖) →
      Integrable (fun z => ‖D z‖) volume →
      (∫ z, ‖K (z.1, GKEK.Phase.mk (z.2.q + a) z.2.p) - K z‖ ∂volume) ≤
        2 * (∫ z, ‖short z‖ ∂volume) +
          ‖a‖ * (∫ z, ‖D z‖ ∂volume) := by
  classical
  intro K short long D hK hDmeas hDint
  let shift : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d :=
    fun z => z + (0, GKEK.Phase.mk a 0)
  have hshift_apply (z : ℝ × GKEK.Phase d) :
      shift z = (z.1, GKEK.Phase.mk (z.2.q + a) z.2.p) := by
    rcases z with ⟨t, x⟩
    apply Prod.ext
    · simp [shift]
    · apply WithLp.ofLp_injective
      change x.ofLp + (a, 0) = (WithLp.fst x + a, WithLp.snd x)
      have hx : x.ofLp = (WithLp.fst x, WithLp.snd x) := by
        apply Prod.ext <;> rfl
      rw [hx]
      simp
  have instSplitShiftAddHaar :
      Measure.IsAddHaarMeasure (volume : Measure (ℝ × GKEK.Phase d)) := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  letI instSplitShiftAddHaarLocal := instSplitShiftAddHaar
  have hpres : MeasurePreserving shift volume volume := by
    change MeasurePreserving
      (fun z : ℝ × GKEK.Phase d => z + (0, GKEK.Phase.mk a 0)) volume volume
    exact measurePreserving_add_right volume (0, GKEK.Phase.mk a 0)
  have hχmeas : Measurable (fun z : ℝ × GKEK.Phase d => χ (z.1 / ε)) :=
    hχ.comp (measurable_fst.div_const ε)
  have hχnorm : ∀ z : ℝ × GKEK.Phase d,
      ‖χ (z.1 / ε)‖ ≤ 1 := by
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (hχrange (z.1 / ε)).1]
    exact (hχrange (z.1 / ε)).2
  have hlongScalarNorm : ∀ z : ℝ × GKEK.Phase d,
      ‖1 - χ (z.1 / ε)‖ ≤ 1 := by
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hχrange (z.1 / ε)).2])]
    linarith [(hχrange (z.1 / ε)).1]
  have hshortInt : Integrable short volume := by
    change Integrable (fun z => χ (z.1 / ε) • K z) volume
    exact hK.bdd_smul 1 hχmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall hχnorm)
  have hlongInt : Integrable long volume := by
    have hlongScalarMeas :
        Measurable (fun z : ℝ × GKEK.Phase d => 1 - χ (z.1 / ε)) :=
      measurable_const.sub hχmeas
    change Integrable (fun z => (1 - χ (z.1 / ε)) • K z) volume
    exact hK.bdd_smul 1 hlongScalarMeas.aestronglyMeasurable
      (Filter.Eventually.of_forall hlongScalarNorm)
  have hshortShiftInt : Integrable (fun z => short (shift z)) volume := by
    change Integrable (fun z => short (z + (0, GKEK.Phase.mk a 0))) volume
    exact hpres.integrable_comp_of_integrable hshortInt
  have hlongShiftInt : Integrable (fun z => long (shift z)) volume := by
    change Integrable (fun z => long (z + (0, GKEK.Phase.mk a 0))) volume
    exact hpres.integrable_comp_of_integrable hlongInt
  have hKShiftInt : Integrable (fun z => K (shift z)) volume := by
    change Integrable (fun z => K (z + (0, GKEK.Phase.mk a 0))) volume
    exact hpres.integrable_comp_of_integrable hK
  have hshortDiffInt : Integrable
      (fun z => short (shift z) - short z) volume := hshortShiftInt.sub hshortInt
  have hlongDiffInt : Integrable
      (fun z => long (shift z) - long z) volume := hlongShiftInt.sub hlongInt
  have hKDiffInt : Integrable (fun z => K (shift z) - K z) volume :=
    hKShiftInt.sub hK
  have hshortNormShift :
      (∫ z, ‖short (shift z)‖ ∂volume) = ∫ z, ‖short z‖ ∂volume := by
    change (∫ z, (fun z => ‖short z‖) (z + (0, GKEK.Phase.mk a 0)) ∂volume) = _
    exact integral_add_right_eq_self (μ := volume) (fun z => ‖short z‖)
      (0, GKEK.Phase.mk a 0)
  have hshortBound :
      (∫ z, ‖short (shift z) - short z‖ ∂volume) ≤
        2 * (∫ z, ‖short z‖ ∂volume) := by
    calc
      (∫ z, ‖short (shift z) - short z‖ ∂volume) ≤
          ∫ z, (‖short (shift z)‖ + ‖short z‖) ∂volume := by
        apply integral_mono_ae hshortDiffInt.norm
          (hshortShiftInt.norm.add hshortInt.norm)
        filter_upwards with z
        exact norm_sub_le _ _
      _ = (∫ z, ‖short (shift z)‖ ∂volume) +
          ∫ z, ‖short z‖ ∂volume := integral_add hshortShiftInt.norm hshortInt.norm
      _ = 2 * (∫ z, ‖short z‖ ∂volume) := by rw [hshortNormShift]; ring
  have hlongSlice : ∀ (t : ℝ) (p : GKEK.Pos d),
      ContDiff ℝ 1 (fun q : GKEK.Pos d => long (t, GKEK.Phase.mk q p)) := by
    intro t p
    by_cases ht : 0 < t
    · by_cases htτ : t ≤ τ
      · have hkslice :
            ContDiff ℝ 1 (fun q : GKEK.Pos d => k (t, GKEK.Phase.mk q p)) := by
          apply contDiff_iff_contDiffAt.mpr
          intro q
          have hmap : ContDiff ℝ 1
              (fun x : GKEK.Pos d => (t, GKEK.Phase.mk x p)) := by
            have hmk : ContDiff ℝ ∞
                (fun x : GKEK.Pos d × GKEK.Pos d =>
                  GKEK.Phase.mk x.1 x.2) := by
              change ContDiff ℝ ∞ (WithLp.toLp 2 :
                GKEK.Pos d × GKEK.Pos d → GKEK.Phase d)
              exact (WithLp.prodContinuousLinearEquiv 2 ℝ
                (GKEK.Pos d) (GKEK.Pos d)).symm.contDiff
            have hmk1 : ContDiff ℝ 1
                (fun x : GKEK.Pos d × GKEK.Pos d =>
                  GKEK.Phase.mk x.1 x.2) :=
              hmk.of_le (WithTop.coe_le_coe.mpr
                (le_top : (1 : ℕ∞) ≤ ⊤))
            have hslice : ContDiff ℝ 1
                (fun x : GKEK.Pos d => GKEK.Phase.mk x p) := by
              exact hmk1.comp (contDiff_id.prodMk contDiff_const)
            exact contDiff_const.prodMk hslice
          have hposOpen : IsOpen {z : ℝ × GKEK.Phase d | 0 < z.1} :=
            isOpen_Ioi.preimage continuous_fst
          have hkAt : ContDiffAt ℝ 1 k (t, GKEK.Phase.mk q p) :=
            (hk (t, GKEK.Phase.mk q p) ht).contDiffAt
              (hposOpen.mem_nhds ht)
          have hmapAt : ContDiffAt ℝ 1
              (fun x : GKEK.Pos d => (t, GKEK.Phase.mk x p)) q :=
            hmap.contDiffAt
          exact hkAt.comp q hmapAt
        have hEq : (fun q : GKEK.Pos d => long (t, GKEK.Phase.mk q p)) =
            fun q => (1 - χ (t / ε)) • k (t, GKEK.Phase.mk q p) := by
          funext q
          simp [long, K, ht, htτ]
        rw [hEq]
        exact hkslice.const_smul _
      · have hEq : (fun q : GKEK.Pos d => long (t, GKEK.Phase.mk q p)) =
            fun _ => (0 : E) := by
          funext q
          simp [long, K, ht, htτ]
        rw [hEq]
        exact contDiff_const
    · have hEq : (fun q : GKEK.Pos d => long (t, GKEK.Phase.mk q p)) =
          fun _ => (0 : E) := by
        funext q
        simp [long, K, ht]
      rw [hEq]
      exact contDiff_const
  have hlongDerivativeBound :=
    integral_norm_positionShift_le_integral_fderiv a long hlongInt hlongSlice
      hDmeas hDint
  have hsplit (z : ℝ × GKEK.Phase d) : K z = short z + long z := by
    dsimp [short, long]
    calc
      K z = (1 : ℝ) • K z := (one_smul ℝ (K z)).symm
      _ = (χ (z.1 / ε) + (1 - χ (z.1 / ε))) • K z := by
        exact congrArg (fun r : ℝ => r • K z) (by ring)
      _ = χ (z.1 / ε) • K z + (1 - χ (z.1 / ε)) • K z := add_smul _ _ _
  have hpointwise (z : ℝ × GKEK.Phase d) :
      ‖K (shift z) - K z‖ ≤
        ‖short (shift z) - short z‖ + ‖long (shift z) - long z‖ := by
    rw [hsplit (shift z), hsplit z]
    have hrewrite :
        (short (shift z) + long (shift z)) - (short z + long z) =
          (short (shift z) - short z) + (long (shift z) - long z) := by
      abel
    rw [hrewrite]
    exact norm_add_le _ _
  have hlongBound :
      (∫ z, ‖long (shift z) - long z‖ ∂volume) ≤
        ‖a‖ * (∫ z, ‖D z‖ ∂volume) := by
    convert hlongDerivativeBound using 1
    · apply MeasureTheory.integral_congr_ae
      filter_upwards with z
      rw [hshift_apply]
  calc
    (∫ z, ‖K (z.1, GKEK.Phase.mk (z.2.q + a) z.2.p) - K z‖ ∂volume) =
        ∫ z, ‖K (shift z) - K z‖ ∂volume := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards with z
          rw [hshift_apply]
    _ ≤ ∫ z, (‖short (shift z) - short z‖ +
          ‖long (shift z) - long z‖) ∂volume := by
      apply integral_mono_ae hKDiffInt.norm
        (hshortDiffInt.norm.add hlongDiffInt.norm)
      filter_upwards with z
      exact hpointwise z
    _ = (∫ z, ‖short (shift z) - short z‖ ∂volume) +
          ∫ z, ‖long (shift z) - long z‖ ∂volume :=
        integral_add hshortDiffInt.norm hlongDiffInt.norm
    _ ≤ 2 * (∫ z, ‖short z‖ ∂volume) +
          ‖a‖ * (∫ z, ‖D z‖ ∂volume) := add_le_add hshortBound hlongBound

end GKEK.Internal.Regularity

end
