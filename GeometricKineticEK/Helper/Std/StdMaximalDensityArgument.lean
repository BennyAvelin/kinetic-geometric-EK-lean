/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Covering.Differentiation
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Differentiation from a weak maximal estimate
-/

@[expose] public noncomputable section

namespace GKEK.Internal.Std

open Set MeasureTheory
open Filter Metric
open scoped ENNReal Topology

private def stdAverageAbs {n : ℕ}
    (Cyl : EuclideanSpace ℝ (Fin n) → ℝ → Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (z : EuclideanSpace ℝ (Fin n)) (s : ℝ) : ℝ :=
  (∫ x in Cyl z s, |f x| ∂volume) / (volume (Cyl z s)).toReal

private def stdAverageOscillation {n : ℕ}
    (Cyl : EuclideanSpace ℝ (Fin n) → ℝ → Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (z : EuclideanSpace ℝ (Fin n)) (s : ℝ) : ℝ :=
  (∫ x in Cyl z s, |f x - f z| ∂volume) / (volume (Cyl z s)).toReal

private theorem stdAverageOscillation_nonneg {n : ℕ}
    (Cyl : EuclideanSpace ℝ (Fin n) → ℝ → Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (z : EuclideanSpace ℝ (Fin n)) (s : ℝ)
    (hvol : 0 < (volume (Cyl z s)).toReal) :
    0 ≤ stdAverageOscillation Cyl f z s := by
  unfold stdAverageOscillation
  exact div_nonneg (integral_nonneg_of_ae (ae_of_all _ fun _ => abs_nonneg _)) hvol.le

private theorem stdAverageOscillation_continuous_tendsto {n : ℕ}
    (Cyl : EuclideanSpace ℝ (Fin n) → ℝ → Set (EuclideanSpace ℝ (Fin n)))
    (hCmeas : ∀ z s, 0 < s → MeasurableSet (Cyl z s))
    (hCvol : ∀ z s, 0 < s → 0 < volume (Cyl z s) ∧ volume (Cyl z s) < ∞)
    (hCshrink : ∀ z (V : Set (EuclideanSpace ℝ (Fin n))), IsOpen V → z ∈ V →
      ∃ δ > 0, ∀ s, 0 < s → s < δ → Cyl z s ⊆ V)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (hg : Continuous g)
    (hgInt : Integrable g volume) (z : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun s => stdAverageOscillation Cyl g z s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε hε
  have hgAt : ContinuousAt g z := Continuous.continuousAt (x := z) hg
  obtain ⟨δg, hδg, hgsmall⟩ := Metric.continuousAt_iff.mp hgAt
    (ε / 2) (by positivity)
  obtain ⟨δc, hδc, hsubset⟩ := hCshrink z (ball z δg) isOpen_ball
    (Metric.mem_ball_self hδg)
  refine ⟨min δc 1, lt_min hδc zero_lt_one, ?_⟩
  intro s hs hdist
  have hspos : 0 < s := hs
  have hdist' : s < min δc 1 := by
    simpa [Real.dist_eq, abs_of_pos hspos] using hdist
  have hsδ : s < δc := (lt_min_iff.mp hdist').1
  have hs1 : s ≤ 1 := (lt_min_iff.mp hdist').2.le
  have hvol := hCvol z s hspos
  have hden : 0 < (volume (Cyl z s)).toReal :=
    ENNReal.toReal_pos (ne_of_gt hvol.1) hvol.2.ne
  have hmeas := hCvol z s hspos
  have hsmallOn : ∀ x ∈ Cyl z s, |g x - g z| < ε / 2 := by
    intro x hx
    have hxball : x ∈ ball z δg := hsubset s hspos hsδ hx
    have hxdist : dist x z < δg := Metric.mem_ball.mp hxball
    simpa [Real.dist_eq] using hgsmall hxdist
  have hdiffInt : IntegrableOn (fun x => |g x - g z|) (Cyl z s) volume := by
    exact (hgInt.integrableOn.sub (integrableOn_const hvol.2.ne)).norm
  have hconstInt : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) => ε / 2)
      (Cyl z s) volume := integrableOn_const hvol.2.ne
  have hIle : (∫ x in Cyl z s, |g x - g z| ∂volume) ≤
      ∫ x in Cyl z s, ε / 2 ∂volume :=
    setIntegral_mono_on hdiffInt hconstInt (hCmeas z s hspos)
      (fun x hx => (hsmallOn x hx).le)
  have hIle' : (∫ x in Cyl z s, |g x - g z| ∂volume) ≤
      (volume (Cyl z s)).toReal * (ε / 2) := by
    calc
      _ ≤ ∫ x in Cyl z s, ε / 2 ∂volume := hIle
      _ = (volume (Cyl z s)).toReal * (ε / 2) := by
        simp [smul_eq_mul, measureReal_def]
  have hratio : stdAverageOscillation Cyl g z s < ε := by
    unfold stdAverageOscillation
    rw [div_lt_iff₀ hden]
    calc
      _ ≤ (volume (Cyl z s)).toReal * (ε / 2) := hIle'
      _ = (ε / 2) * (volume (Cyl z s)).toReal := by ring
      _ < ε * (volume (Cyl z s)).toReal := by
        nlinarith [mul_pos hden (show 0 < ε / 2 by positivity)]
  have hnonneg := stdAverageOscillation_nonneg Cyl g z s hden
  simpa [Real.dist_eq, abs_of_nonneg hnonneg] using hratio

private theorem stdAverageOscillation_triangle {n : ℕ}
    (Cyl : EuclideanSpace ℝ (Fin n) → ℝ → Set (EuclideanSpace ℝ (Fin n)))
    (hCvol : ∀ z s, 0 < s → 0 < volume (Cyl z s) ∧ volume (Cyl z s) < ∞)
    (u g : EuclideanSpace ℝ (Fin n) → ℝ)
    (huInt : Integrable u volume) (hgInt : Integrable g volume)
    (z : EuclideanSpace ℝ (Fin n)) (s : ℝ) (hs : 0 < s) :
    stdAverageOscillation Cyl u z s ≤
      stdAverageAbs Cyl (fun x => u x - g x) z s +
        stdAverageOscillation Cyl g z s + |u z - g z| := by
  let C := Cyl z s
  have hvol := hCvol z s hs
  have hden : 0 < (volume C).toReal := ENNReal.toReal_pos (ne_of_gt hvol.1) hvol.2.ne
  have huC : IntegrableOn u C volume := huInt.integrableOn
  have hgC : IntegrableOn g C volume := hgInt.integrableOn
  have huconst : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) => u z) C volume :=
    integrableOn_const hvol.2.ne
  have hgconst : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) => g z) C volume :=
    integrableOn_const hvol.2.ne
  have herrC : IntegrableOn (fun x => |u x - g x|) C volume :=
    (huInt.sub hgInt).norm.integrableOn
  have hoscC : IntegrableOn (fun x => |g x - g z|) C volume :=
    (hgC.sub hgconst).norm
  have hpointC : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) => |g z - u z|) C volume :=
    integrableOn_const hvol.2.ne
  have hsumC : IntegrableOn
      (fun x => (|u x - g x| + |g x - g z|) + |g z - u z|) C volume :=
    (herrC.add hoscC).add hpointC
  have hpointwise : ∀ x, |u x - u z| ≤
      (|u x - g x| + |g x - g z|) + |g z - u z| := by
    intro x
    have heq : u x - u z = (u x - g x) + (g x - g z) + (g z - u z) := by ring
    rw [heq]
    calc
      |(u x - g x) + (g x - g z) + (g z - u z)| ≤
          |(u x - g x) + (g x - g z)| + |g z - u z| := abs_add_le _ _
      _ ≤ |u x - g x| + |g x - g z| + |g z - u z| := by
        nlinarith [abs_add_le (u x - g x) (g x - g z)]
  have hIle : (∫ x in C, |u x - u z| ∂volume) ≤
      ∫ x in C, (|u x - g x| + |g x - g z|) + |g z - u z| ∂volume := by
    simpa [Real.norm_eq_abs] using
      (setIntegral_mono_ae (huC.sub huconst).norm hsumC (ae_of_all _ hpointwise))
  have hsumIntegral :
      (∫ x in C, ((fun x => |u x - g x|) + (fun x => |g x - g z|)) x +
        (fun _ => |g z - u z|) x ∂volume) =
        (∫ x in C, |u x - g x| ∂volume) +
          (∫ x in C, |g x - g z| ∂volume) +
            (volume C).toReal * |g z - u z| := by
    calc
      _ = (∫ x in C, |u x - g x| + |g x - g z| ∂volume) +
          (∫ x in C, |g z - u z| ∂volume) := by
        simpa only [Pi.add_apply] using
          (integral_add (herrC.add hoscC).integrable hpointC.integrable)
      _ = ((∫ x in C, |u x - g x| ∂volume) +
          (∫ x in C, |g x - g z| ∂volume)) +
          (∫ x in C, |g z - u z| ∂volume) := by
        congr 1
        simpa only [Pi.add_apply] using
          (integral_add herrC.integrable hoscC.integrable)
      _ = _ := by
        simp [smul_eq_mul, measureReal_def]
  have hnumerator :
      (∫ x in C, |u x - u z| ∂volume) ≤
        (∫ x in C, |u x - g x| ∂volume) +
          (∫ x in C, |g x - g z| ∂volume) +
            (volume C).toReal * |u z - g z| := by
    calc
      _ ≤ ∫ x in C, (|u x - g x| + |g x - g z|) + |g z - u z| ∂volume := hIle
      _ = _ := by simpa [abs_sub_comm] using hsumIntegral
  unfold stdAverageOscillation stdAverageAbs
  change (∫ x in C, |u x - u z| ∂volume) / (volume C).toReal ≤ _
  rw [div_le_iff₀ hden]
  have hnumerator' :
      (∫ x in C, |u x - u z| ∂volume) ≤
        (∫ x in C, |u x - g x| ∂volume) +
          (∫ x in C, |g x - g z| ∂volume) +
            (volume C).toReal * |u z - g z| := by
    have hnum := hIle.trans_eq hsumIntegral
    simpa [C, abs_sub_comm] using hnum
  have hEq :
      ((∫ x in C, |u x - g x| ∂volume) / (volume C).toReal +
        (∫ x in C, |g x - g z| ∂volume) / (volume C).toReal + |u z - g z|) *
          (volume C).toReal =
        (∫ x in C, |u x - g x| ∂volume) +
          (∫ x in C, |g x - g z| ∂volume) +
            (volume C).toReal * |u z - g z| := by
    field_simp [ne_of_gt hden]
  rw [hEq]
  exact hnumerator'

private theorem maximalDensityArgument_on_ball {n : ℕ}
    (Cyl : EuclideanSpace ℝ (Fin n) → ℝ → Set (EuclideanSpace ℝ (Fin n)))
    (hCmeas : ∀ z s, 0 < s → MeasurableSet (Cyl z s))
    (hCvol : ∀ z s, 0 < s → 0 < volume (Cyl z s) ∧ volume (Cyl z s) < ∞)
    (hCshrink : ∀ z (V : Set (EuclideanSpace ℝ (Fin n))), IsOpen V → z ∈ V →
      ∃ δ > 0, ∀ s, 0 < s → s < δ → Cyl z s ⊆ V)
    (hweak : ∃ C : ℝ, 0 ≤ C ∧ ∀ g : EuclideanSpace ℝ (Fin n) → ℝ,
      Integrable g volume → ∀ B : Set (EuclideanSpace ℝ (Fin n)), Bornology.IsBounded B →
      ∀ lam : ℝ, 0 < lam →
        (volume.toOuterMeasure {z | z ∈ B ∧ ∃ s ∈ Ioc (0 : ℝ) 1,
          (∫ x in Cyl z s, |g x| ∂volume) / (volume (Cyl z s)).toReal > lam}) ≤
          ENNReal.ofReal (C * (∫ x, |g x| ∂volume) / lam))
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (hLoc : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
      MemLp h 1 (volume.restrict K))
    (m : ℕ) (η : ℝ) (hη : 0 < η) :
    volume {z | z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (m : ℝ) ∧
      ¬∀ᶠ s in 𝓝[>] (0 : ℝ), stdAverageOscillation Cyl h z s < η} = 0 := by
  classical
  let B := closedBall (0 : EuclideanSpace ℝ (Fin n)) (m : ℝ)
  let K := closedBall (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1)
  let u := K.indicator h
  have hK : IsCompact K := by
    simpa [K] using isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1)
  have hKmeas : MeasurableSet K := hK.measurableSet
  have huInt : Integrable u volume := by
    rw [integrable_indicator_iff hKmeas]
    exact memLp_one_iff_integrable.mp (hLoc K hK)
  rcases hweak with ⟨C, hC, hweak'⟩
  have hC1 : 0 < C + 1 := by linarith
  have hBbounded : Bornology.IsBounded B := isBounded_closedBall
  apply le_antisymm
  · apply ENNReal.le_of_forall_pos_le_add
    intro ε hε htop
    let lam : ℝ := η / 4
    have hlam : 0 < lam := by dsimp [lam]; positivity
    let errTol : ℝ := ε.toReal * lam / (C + 1)
    have hErrTol : 0 < errTol := by dsimp [errTol]; positivity
    obtain ⟨g, hgerr, hgInt⟩ :=
      huInt.exists_boundedContinuous_integral_sub_le hErrTol
    let err : EuclideanSpace ℝ (Fin n) → ℝ := fun x => u x - g x
    have herrInt : Integrable err volume := by
      exact huInt.sub hgInt
    have hL : (∫ x, |err x| ∂volume) ≤ errTol := by
      simpa [err, Real.norm_eq_abs] using hgerr
    let M : Set (EuclideanSpace ℝ (Fin n)) := {z | z ∈ B ∧
      ∃ s ∈ Ioc (0 : ℝ) 1, stdAverageAbs Cyl err z s > lam}
    let P : Set (EuclideanSpace ℝ (Fin n)) := {z | z ∈ B ∧ lam < |err z|}
    have hMbound : volume.toOuterMeasure M ≤
        ENNReal.ofReal (C * (∫ x, |err x| ∂volume) / lam) := by
      simpa [M, stdAverageAbs, err] using hweak' err herrInt B hBbounded lam hlam
    have hPbound : volume.toOuterMeasure P ≤
        ENNReal.ofReal ((∫ x, |err x| ∂volume) / lam) := by
      have hMarkov := meas_ge_le_lintegral_div
        (f := fun z => ‖err z‖ₑ) (herrInt.eNorm.aemeasurable)
        (ε := ENNReal.ofReal lam)
        (by positivity) ENNReal.ofReal_ne_top
      have hsub : P ⊆ {z | ENNReal.ofReal lam ≤ ‖err z‖ₑ} := by
        intro z hz
        change z ∈ B ∧ lam < |err z| at hz
        change ENNReal.ofReal lam ≤ ‖err z‖ₑ
        rw [Real.eNorm_eq_ofReal_abs]
        exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).2 (le_of_lt hz.2)
      calc
        volume.toOuterMeasure P ≤
            volume.toOuterMeasure {z | ENNReal.ofReal lam ≤ ‖err z‖ₑ} :=
          measure_mono hsub
        _ ≤ (∫⁻ z, ‖err z‖ₑ ∂volume) / ENNReal.ofReal lam := by
          simpa only [Measure.toOuterMeasure_apply] using hMarkov
        _ = ENNReal.ofReal ((∫ x, |err x| ∂volume) / lam) := by
          rw [← ofReal_integral_norm_eq_lintegral_eNorm herrInt,
            ← ENNReal.ofReal_div_of_pos hlam]
          simp [Real.norm_eq_abs]
    have hbadSubset :
        {z | z ∈ B ∧ ¬∀ᶠ s in 𝓝[>] (0 : ℝ),
          stdAverageOscillation Cyl h z s < η} ⊆ M ∪ P := by
      intro z hz
      by_contra hznot
      have hzM : z ∉ M := by
        intro hzM
        exact hznot (Or.inl hzM)
      have hzP : z ∉ P := by
        intro hzP
        exact hznot (Or.inr hzP)
      have hzBall : z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1) := by
        apply Metric.mem_ball.mpr
        have hzNorm : ‖z‖ ≤ (m : ℝ) := by
          simpa [B, Metric.mem_closedBall, dist_zero_right] using hz.1
        simpa [dist_zero_right] using lt_of_le_of_lt hzNorm (by exact_mod_cast Nat.lt_succ_self m)
      have hzK : z ∈ K := ball_subset_closedBall hzBall
      obtain ⟨δloc, hδloc, hsubset⟩ := hCshrink z
        (ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1)) isOpen_ball hzBall
      have hgtend := stdAverageOscillation_continuous_tendsto Cyl hCmeas hCvol hCshrink
        g g.continuous hgInt z
      obtain ⟨δg, hδg, hgsmall⟩ :=
        Metric.tendsto_nhdsWithin_nhds.mp hgtend (η / 2) (by positivity)
      have hrad : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < min δloc 1 := by
        have hmem : Iio (min δloc 1) ∈ 𝓝 (0 : ℝ) :=
          Iio_mem_nhds (lt_min hδloc zero_lt_one)
        exact nhdsWithin_le_nhds hmem
      have hgoodMax : ∀ s, s ∈ Ioc (0 : ℝ) 1 → stdAverageAbs Cyl err z s ≤ lam := by
        intro s hs
        by_contra hnotle
        have hgt : stdAverageAbs Cyl err z s > lam := lt_of_not_ge hnotle
        apply hzM
        exact ⟨hz.1, s, hs, by simpa [M] using hgt⟩
      have hgoodPoint : |err z| ≤ lam := by
        by_contra hnotle
        have hgt : lam < |err z| := lt_of_not_ge hnotle
        apply hzP
        exact ⟨hz.1, hgt⟩
      have htarget : ∀ᶠ s in 𝓝[>] (0 : ℝ),
          stdAverageOscillation Cyl h z s < η := by
        filter_upwards [self_mem_nhdsWithin, hrad,
          hgtend.eventually (Metric.ball_mem_nhds (0 : ℝ)
            (show 0 < η / 2 by positivity))] with s hs hsrad hsg
        have hsδ : s < δloc := lt_of_lt_of_le hsrad (min_le_left _ _)
        have hs1 : s ≤ 1 := le_of_lt (lt_of_lt_of_le hsrad (min_le_right _ _))
        have hCsubset : Cyl z s ⊆ K := (hsubset s hs hsδ).trans ball_subset_closedBall
        have haverageEq : stdAverageOscillation Cyl h z s =
            stdAverageOscillation Cyl u z s := by
          unfold stdAverageOscillation
          congr 1
          apply setIntegral_congr_fun (hCmeas z s hs)
          intro x hx
          have hxK : x ∈ K := hCsubset hx
          simp [u, hxK, hzK]
        have hmaxavg := hgoodMax s ⟨hs, hs1⟩
        have htri := stdAverageOscillation_triangle Cyl hCvol u g huInt hgInt z s hs
        have hgnonneg := stdAverageOscillation_nonneg Cyl g z s
          (ENNReal.toReal_pos (ne_of_gt (hCvol z s hs).1) (hCvol z s hs).2.ne)
        have hGsmall : stdAverageOscillation Cyl g z s < η / 2 := by
          simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg hgnonneg] using hsg
        have hcenter : |u z - g z| ≤ lam := by
          simpa [err] using hgoodPoint
        have htriBound : stdAverageOscillation Cyl u z s ≤
            lam + stdAverageOscillation Cyl g z s + lam := by
          have herravg : stdAverageAbs Cyl (fun x => u x - g x) z s ≤ lam := by
            simpa [stdAverageAbs, err] using hmaxavg
          exact htri.trans (add_le_add (add_le_add herravg le_rfl) hcenter)
        have hbound : stdAverageOscillation Cyl u z s < η := by
          calc
            _ ≤ lam + stdAverageOscillation Cyl g z s + lam := htriBound
            _ < η := by dsimp [lam]; linarith
        rw [haverageEq]
        exact hbound
      exact hz.2 htarget
    have hEbound : volume.toOuterMeasure (M ∪ P) ≤
        ENNReal.ofReal ((C + 1) * (∫ x, |err x| ∂volume) / lam) := by
      have hLnonneg : 0 ≤ ∫ x, |err x| ∂volume :=
        integral_nonneg_of_ae (ae_of_all _ fun x => abs_nonneg _)
      calc
        volume.toOuterMeasure (M ∪ P) ≤ volume.toOuterMeasure M + volume.toOuterMeasure P :=
          measure_union_le M P
        _ ≤ ENNReal.ofReal (C * (∫ x, |err x| ∂volume) / lam) +
            ENNReal.ofReal ((∫ x, |err x| ∂volume) / lam) := add_le_add hMbound hPbound
        _ = ENNReal.ofReal
            (C * (∫ x, |err x| ∂volume) / lam + (∫ x, |err x| ∂volume) / lam) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        _ = ENNReal.ofReal ((C + 1) * (∫ x, |err x| ∂volume) / lam) := by
          congr 1
          ring
    have hscaled : (C + 1) * (∫ x, |err x| ∂volume) / lam ≤ ε.toReal := by
      calc
        _ ≤ (C + 1) * errTol / lam :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL (le_of_lt hC1)) hlam.le
        _ = ε.toReal := by
          dsimp [errTol]
          field_simp
    have houterε : volume.toOuterMeasure
        {z | z ∈ B ∧ ¬∀ᶠ s in 𝓝[>] (0 : ℝ),
          stdAverageOscillation Cyl h z s < η} ≤ ε := by
      calc
        _ ≤ volume.toOuterMeasure (M ∪ P) := measure_mono hbadSubset
        _ ≤ ENNReal.ofReal ((C + 1) * (∫ x, |err x| ∂volume) / lam) := hEbound
        _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal hscaled
        _ = ε := by
          change ENNReal.ofReal ((ε : ℝ≥0∞).toReal) = (ε : ℝ≥0∞)
          exact ENNReal.ofReal_toReal ENNReal.coe_ne_top
    simpa [B] using houterε
  · exact bot_le

/-! The next theorem is the standard differentiation theorem via a weak (1,1) maximal bound. -/

/-- Differentiation via a weak (1,1) maximal bound. Differentiation follows from shrinking, local
integrability, and the assumed local weak-(1,1) estimate. -/
theorem maximalDensityArgument {n : ℕ}
    (Cyl : EuclideanSpace ℝ (Fin n) → ℝ → Set (EuclideanSpace ℝ (Fin n)))
    (hCmeas : ∀ z s, 0 < s → MeasurableSet (Cyl z s))
    (hCvol : ∀ z s, 0 < s → 0 < volume (Cyl z s) ∧ volume (Cyl z s) < ∞)
    (hCshrink : ∀ z (V : Set (EuclideanSpace ℝ (Fin n))), IsOpen V → z ∈ V →
      ∃ δ > 0, ∀ s, 0 < s → s < δ → Cyl z s ⊆ V)
    (hmax : ∃ C : ℝ, 0 ≤ C ∧ ∀ g : EuclideanSpace ℝ (Fin n) → ℝ,
      Integrable g volume → ∀ B : Set (EuclideanSpace ℝ (Fin n)), Bornology.IsBounded B →
      ∀ lam : ℝ, 0 < lam →
        (volume.toOuterMeasure {z | z ∈ B ∧ ∃ s ∈ Ioc (0 : ℝ) 1,
          (∫ x in Cyl z s, |g x| ∂volume) / (volume (Cyl z s)).toReal > lam}) ≤
          ENNReal.ofReal (C * (∫ x, |g x| ∂volume) / lam))
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (hLoc : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
      MemLp h 1 (volume.restrict K)) :
    ∀ᵐ z ∂volume, Tendsto
      (fun s : ℝ => (∫ x in Cyl z s, |h x - h z| ∂volume) /
        (volume (Cyl z s)).toReal) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  have hbad (m : ℕ) (j : ℕ) :
      volume {z | z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (m : ℝ) ∧
        ¬∀ᶠ s in 𝓝[>] (0 : ℝ),
          stdAverageOscillation Cyl h z s < (1 / ((j : ℝ) + 1))} = 0 := by
    exact maximalDensityArgument_on_ball Cyl hCmeas hCvol hCshrink hmax h hLoc m
      (1 / ((j : ℝ) + 1)) (by positivity)
  have hnull : volume {z | ¬∀ (m j : ℕ),
      z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (m : ℝ) →
        ∀ᶠ s in 𝓝[>] (0 : ℝ),
          stdAverageOscillation Cyl h z s < (1 / ((j : ℝ) + 1))} = 0 := by
    rw [show {z | ¬∀ (m j : ℕ),
        z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (m : ℝ) →
          ∀ᶠ s in 𝓝[>] (0 : ℝ),
            stdAverageOscillation Cyl h z s < (1 / ((j : ℝ) + 1))} =
        ⋃ m : ℕ, ⋃ j : ℕ,
          {z | z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (m : ℝ) ∧
            ¬∀ᶠ s in 𝓝[>] (0 : ℝ),
              stdAverageOscillation Cyl h z s < (1 / ((j : ℝ) + 1))} by
      ext z
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_forall]
      constructor
      · rintro ⟨m, j, hz, hnot⟩
        exact ⟨m, j, hz, hnot⟩
      · rintro ⟨m, j, hz, hnot⟩
        exact ⟨m, j, hz, hnot⟩]
    exact measure_iUnion_null fun m => measure_iUnion_null fun j => hbad m j
  have hae : ∀ᵐ z ∂volume, ∀ (m j : ℕ),
      z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (m : ℝ) →
        ∀ᶠ s in 𝓝[>] (0 : ℝ),
          stdAverageOscillation Cyl h z s < (1 / ((j : ℝ) + 1)) := by
    rw [ae_iff]
    exact hnull
  filter_upwards [hae] with z hz
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / ε)
  have hεpos : 0 < ε := hε
  have hsmall : 1 / ((j : ℝ) + 1) < ε := by
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1)).2
    have hj' : 1 / ε < (j : ℝ) + 1 := by
      exact lt_of_lt_of_le hj (by exact_mod_cast Nat.le_succ j)
    simpa [mul_comm] using (div_lt_iff₀ hεpos).1 hj'
  obtain ⟨m, hm⟩ : ∃ m : ℕ, z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (m : ℝ) := by
    obtain ⟨m, hm⟩ := exists_nat_gt ‖z‖
    refine ⟨m, ?_⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hm.le
  have hEventually := hz m j hm
  filter_upwards [self_mem_nhdsWithin, hEventually] with s hspos hs
  have hsvol := hCvol z s hspos
  have hsden : 0 < (volume (Cyl z s)).toReal :=
    ENNReal.toReal_pos (ne_of_gt hsvol.1) hsvol.2.ne
  have hsnonneg := stdAverageOscillation_nonneg Cyl h z s hsden
  have hdist : dist (stdAverageOscillation Cyl h z s) 0 < ε := by
    simpa [Real.dist_eq, abs_of_nonneg hsnonneg] using hs.trans hsmall
  exact hdist

end GKEK.Internal.Std
