/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Phase
public import TauCeti.MeasureTheory.Function.Lp.Convolution
public import TauCeti.MeasureTheory.Measure.Haar.Prod

/-!
# L² convergence for signed spacetime kernels
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal Convolution

namespace GKEK.Internal.Cauchy

private instance instCauchySignedKernelLimitFactTwo : Fact (1 ≤ (2 : ℝ≥0∞)) :=
  ⟨by norm_num⟩

private instance instCauchySignedKernelLimitVolumeNegInvariant {d : ℕ} :
    Measure.IsNegInvariant (volume : Measure (ℝ × Phase d)) := by
  refine ⟨?_⟩
  change Measure.map Neg.neg (volume : Measure (ℝ × Phase d)) = volume
  have hmap := Measure.map_addHaar_smul (volume : Measure (ℝ × Phase d))
    (r := (-1 : ℝ)) (by norm_num)
  have hfun : (fun z : ℝ × Phase d => (-1 : ℝ) • z) = Neg.neg := by
    funext z
    simp
  rw [← hfun, hmap]
  simp

private theorem comparisonSignedKernelLimit_convolution_ae
    {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (f : ℝ × Phase d → F) (hf : MemLp f 2 volume)
    (k : ℝ × Phase d → ℝ) (hk : Integrable k) :
    TauCeti.convolutionLp (F := F) (p := (2 : ℝ≥0∞)) (by norm_num) k volume
        (hf.toLp f) =ᵐ[volume]
      fun z => ∫ y, k (z - y) • f y := by
  have hconv := TauCeti.convolutionLp_ae_eq_convolution
    (F := F) (p := (2 : ℝ≥0∞)) (by norm_num) hk hf
  filter_upwards [hconv] with z hz
  rw [hz]
  exact convolution_lsmul_swap (f := k) (g := f)

/-- The L² norm of convolution by signed kernels of fixed mass converges to that mass times the
input. This is the translation-continuity part of the comparison step in the proof of Lemma
(ca:lem:pde-kinetic-evolution). -/
theorem comparisonSignedKernelLimit {d : ℕ} {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (f : ℝ × Phase d → F) (hf : MemLp f 2 volume)
    (k : ℕ → ℝ × Phase d → ℝ) (a : ℕ → ℝ) (m C : ℝ)
    (hk : ∀ n, Integrable (k n)) (hm : ∀ n, (∫ y, k n y) = m)
    (hC : ∀ n, (∫ y, ‖k n y‖) ≤ C)
    (hsmall : ∀ n, Function.support (k n) ⊆ Metric.closedBall 0 (a n))
    (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun z => (∫ y, k n (z - y) • f y) - m • f z) 2 volume)
      atTop (𝓝 0) := by
  let u : MeasureTheory.Lp F 2 volume := hf.toLp f
  have htransCont : Continuous
      (fun y : ℝ × Phase d => ‖volume.translateLp 2 (-y) u - u‖) := by
    exact (((Measure.continuous_translateLp (mu := volume) (p := (2 : ℝ≥0∞))
      (by norm_num) u).comp continuous_neg).sub continuous_const).norm
  have htrans : Tendsto (fun y : ℝ × Phase d => ‖volume.translateLp 2 (-y) u - u‖)
      (𝓝 0) (𝓝 0) := by
    simpa using htransCont.tendsto 0
  have hCnonneg : 0 ≤ C := le_trans
    (integral_nonneg (fun y : ℝ × Phase d => norm_nonneg (k 0 y))) (hC 0)
  let v : ℕ → MeasureTheory.Lp F 2 volume := fun n =>
    TauCeti.convolutionLp (F := F) (p := (2 : ℝ≥0∞)) (by norm_num) (k n) volume u - m • u
  have hnorm : Tendsto (fun n => ‖v n‖) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    let b : ℝ := η / (C + 1)
    have hb : 0 < b := by dsimp [b]; positivity
    have hnear : ∀ᶠ y : ℝ × Phase d in 𝓝 (0 : ℝ × Phase d),
        ‖volume.translateLp 2 (-y) u - u‖ < b := by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using
        (Metric.tendsto_nhds.mp htrans b hb)
    have hnearSet : {y : ℝ × Phase d |
        ‖volume.translateLp 2 (-y) u - u‖ < b} ∈ 𝓝 (0 : ℝ × Phase d) := by
      filter_upwards [hnear] with y hy
      exact hy
    obtain ⟨δ, hδpos, hδsub⟩ := Metric.mem_nhds_iff.mp hnearSet
    have hsmallTrans (y : ℝ × Phase d) (hy : ‖y‖ < δ) :
        ‖volume.translateLp 2 (-y) u - u‖ < b := by
      apply hδsub
      simpa [Metric.mem_ball, dist_eq_norm] using hy
    have haevent : ∀ᶠ n : ℕ in atTop, a n ∈ Metric.ball (0 : ℝ) δ :=
      ha.eventually (Metric.ball_mem_nhds 0 hδpos)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 haevent
    have hbound (n : ℕ) (hn : N ≤ n) : ‖v n‖ ≤ b * C := by
      have han : a n < δ := by
        have hmem := hN n hn
        rw [Metric.mem_ball, Real.dist_eq] at hmem
        simpa using (abs_lt.mp hmem).2
      have htransPoint (y : ℝ × Phase d) :
          ‖k n y • (volume.translateLp 2 (-y) u - u)‖ ≤ b * ‖k n y‖ := by
        by_cases hyk : k n y = 0
        · simp [hyk]
        have hySupport : y ∈ Function.support (k n) := Function.mem_support.mpr hyk
        have hyClosed : y ∈ Metric.closedBall 0 (a n) := hsmall n hySupport
        have hyNorm : ‖y‖ ≤ a n := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hyClosed
        have hyTrans : ‖y‖ < δ := lt_of_le_of_lt hyNorm han
        have hinc := hsmallTrans y hyTrans
        calc
          ‖k n y • (volume.translateLp 2 (-y) u - u)‖ =
              ‖k n y‖ * ‖volume.translateLp 2 (-y) u - u‖ := by
                rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ‖k n y‖ * b := mul_le_mul_of_nonneg_left hinc.le (norm_nonneg _)
          _ = b * ‖k n y‖ := by ring
      have hmajor : Integrable (fun y : ℝ × Phase d => b * ‖k n y‖) := by
        simpa [mul_comm] using (hk n).norm.const_mul b
      have hconvInt : Integrable
          (fun y : ℝ × Phase d => k n y • volume.translateLp 2 (-y) u) :=
        TauCeti.integrable_smul_translateLp (F := F) (p := (2 : ℝ≥0∞)) (by norm_num)
          (hk n) u
      have hconstInt : Integrable (fun y : ℝ × Phase d => k n y • u) := (hk n).smul_const u
      have hrepr : v n = ∫ y, k n y • (volume.translateLp 2 (-y) u - u) := by
        dsimp [v]
        rw [TauCeti.convolutionLp_apply (F := F) (p := (2 : ℝ≥0∞)) (by norm_num)
          (hk n) u, ← hm n, ← integral_smul_const (k n) u,
          ← integral_sub hconvInt hconstInt]
        congr 1
        ext y
        rw [smul_sub]
      rw [hrepr]
      calc
        ‖∫ y, k n y • (volume.translateLp 2 (-y) u - u)‖ ≤
            ∫ y, b * ‖k n y‖ := norm_integral_le_of_norm_le hmajor
              (ae_of_all _ htransPoint)
        _ = b * ∫ y, ‖k n y‖ := by rw [integral_const_mul]
        _ ≤ b * C := mul_le_mul_of_nonneg_left (hC n) hb.le
    have hevent : ∀ᶠ n : ℕ in atTop, ‖v n‖ < η := by
      filter_upwards [Filter.eventually_atTop.2 ⟨N, fun n hn => hbound n hn⟩] with n hn
      have hratio : C / (C + 1) < 1 := (div_lt_one (by linarith [hCnonneg])).2 (by linarith)
      have hbC : b * C < η := by
        calc
          b * C = η * (C / (C + 1)) := by dsimp [b]; ring
          _ < η * 1 := mul_lt_mul_of_pos_left hratio hη
          _ = η := by ring
      exact lt_of_le_of_lt hn hbC
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hevent
  have htarget (n : ℕ) :
      eLpNorm (fun z : ℝ × Phase d => (∫ y, k n (z - y) • f y) - m • f z)
        2 volume = ENNReal.ofReal ‖v n‖ := by
    have hrepr := comparisonSignedKernelLimit_convolution_ae (f := f) hf (k n) (hk n)
    have hrepr' : TauCeti.convolutionLp (F := F) (p := (2 : ℝ≥0∞)) (by norm_num)
        (k n) volume u =ᵐ[volume] fun z => ∫ y, k n (z - y) • f y := by
      simpa [u] using hrepr
    have hfae : ⇑u =ᵐ[volume] f := by
      simpa [u] using (MemLp.coeFn_toLp hf)
    have hdiff : (fun z : ℝ × Phase d => (∫ y, k n (z - y) • f y) - m • f z) =ᵐ[volume]
        (v n : ℝ × Phase d → F) := by
      have hsmul : (↑(m • u) : ℝ × Phase d → F) =ᵐ[volume] fun z => m • f z :=
        (Lp.coeFn_smul m u).trans (hfae.const_smul m)
      have hsub := Lp.coeFn_sub
        (TauCeti.convolutionLp (F := F) (p := (2 : ℝ≥0∞)) (by norm_num)
          (k n) volume u) (m • u)
      have hclass : (v n : ℝ × Phase d → F) =ᵐ[volume]
          fun z => (∫ y, k n (z - y) • f y) - m • f z := by
        filter_upwards [hsub, hrepr', hsmul] with z hsubz hreprz hsmulz
        calc
          (v n : ℝ × Phase d → F) z =
              ((↑(TauCeti.convolutionLp (F := F) (p := (2 : ℝ≥0∞)) (by norm_num)
                (k n) volume u) : ℝ × Phase d → F) - ↑(m • u)) z := hsubz
          _ = (↑(TauCeti.convolutionLp (F := F) (p := (2 : ℝ≥0∞)) (by norm_num)
                (k n) volume u) : ℝ × Phase d → F) z - (↑(m • u) : ℝ × Phase d → F) z := by
                  rfl
          _ = (∫ y, k n (z - y) • f y) - m • f z := by
                  rw [hreprz, hsmulz]
      exact hclass.symm
    rw [eLpNorm_congr_ae hdiff]
    rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (v n)), Lp.norm_def]
  have hfinal : Tendsto (fun n => ENNReal.ofReal ‖v n‖) atTop (𝓝 (ENNReal.ofReal 0)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm
  have hfinal' : Tendsto (fun n => ENNReal.ofReal ‖v n‖) atTop (𝓝 0) := by
    simpa using hfinal
  exact Tendsto.congr' (Filter.Eventually.of_forall fun n => (htarget n).symm) hfinal'

end GKEK.Internal.Cauchy
