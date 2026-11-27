/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

/-!
# Bounded kernel fields for the mollified Cauchy evolution
-/

@[expose] public noncomputable section

open MeasureTheory Set
open Filter Topology

namespace GKEK.Internal.Cauchy

private theorem mollifiedEndpointsBoundedKernelField_majorant {d : ℕ}
    (v : ℝ × Phase d → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hv : Measurable v)
    (hvbound : ∀ t y, ‖v (t, y)‖ ≤ B)
    (k : Phase d × Phase d → ℝ) (hk : Measurable k)
    (r : ℝ)
    (hksupp : ∀ x y, r < dist x y → k (x, y) = 0)
    (n : ℕ) (C : ℝ)
    (hkbound : ∀ x ∈ Metric.closedBall (0 : Phase d) (n : ℝ),
      ∀ y, ‖k (x, y)‖ ≤ C)
    (t : ℝ) (x : Phase d) (hx : x ∈ Metric.closedBall 0 (n : ℝ)) :
    Integrable ((Metric.closedBall (0 : Phase d) ((n : ℝ) + r)).indicator
        (fun _ => B * C)) volume ∧
      (∀ y, ‖v (t, y) * k (x, y)‖ ≤
        (Metric.closedBall (0 : Phase d) ((n : ℝ) + r)).indicator
          (fun _ => B * C) y) ∧
      ‖∫ y, v (t, y) * k (x, y) ∂volume‖ ≤
        B * C * volume.real (Metric.closedBall (0 : Phase d) ((n : ℝ) + r)) := by
  let s : Set (Phase d) := Metric.closedBall 0 ((n : ℝ) + r)
  let m : Phase d → ℝ := s.indicator (fun _ => B * C)
  have hs : IsCompact s := by
    dsimp [s]
    exact isCompact_closedBall _ _
  have hm : Integrable m volume := by
    have hconst : IntegrableOn (fun _ : Phase d => B * C) s volume :=
      integrableOn_const hs.measure_ne_top
    exact hconst.integrable_indicator hs.measurableSet
  have hpoint : ∀ y, ‖v (t, y) * k (x, y)‖ ≤ m y := by
    intro y
    by_cases hy : y ∈ s
    · simp only [m, Set.indicator_of_mem hy, norm_mul]
      exact mul_le_mul (hvbound t y) (hkbound x hx y) (norm_nonneg _) hB
    · have hkzero : k (x, y) = 0 := by
        by_contra hkne
        have hdist : dist x y ≤ r := by
          by_contra hnot
          exact hkne (hksupp x y (lt_of_not_ge hnot))
        apply hy
        apply Metric.mem_closedBall.mpr
        have hxy : dist x 0 ≤ n := Metric.mem_closedBall.mp hx
        calc
          dist y 0 ≤ dist y x + dist x 0 := dist_triangle _ _ _
          _ = dist x y + dist x 0 := by rw [dist_comm]
          _ ≤ r + n := add_le_add hdist hxy
          _ = n + r := by ring
      simp [m, s, hy, hkzero]
  have hsliceMeas : Measurable (fun y => v (t, y) * k (x, y)) := by
    have hty : Measurable (fun y : Phase d => (t, y)) :=
      measurable_const.prodMk measurable_id
    have hxy : Measurable (fun y : Phase d => (x, y)) :=
      measurable_const.prodMk measurable_id
    exact (hv.comp hty).mul (hk.comp hxy)
  have hsliceInt : Integrable (fun y => v (t, y) * k (x, y)) volume :=
    hm.mono' hsliceMeas.aestronglyMeasurable (ae_of_all _ hpoint)
  refine ⟨hm, hpoint, ?_⟩
  calc
    ‖∫ y, v (t, y) * k (x, y) ∂volume‖ ≤
        ∫ y, ‖v (t, y) * k (x, y)‖ ∂volume := norm_integral_le_integral_norm _
    _ ≤ ∫ y, m y ∂volume := integral_mono hsliceInt.norm hm hpoint
    _ = B * C * volume.real s := by
      rw [integral_indicator hs.measurableSet, setIntegral_const]
      simp only [smul_eq_mul]
      ring

/-- For a measurable kernel supported in a fixed neighborhood of the diagonal, convolution against
an essentially bounded spacetime function has one measurable, spatially continuous representative
with locally uniform bounds and integrable time slices (the mollified endpoints step in the proof of
Lemma (ca:lem:pde-kinetic-evolution)). -/
theorem mollifiedEndpointsBoundedKernelField {d : ℕ} (T : ℝ) (hT : 0 < T)
    (w : ℝ × Phase d → ℝ)
    (hw : MemLp w ⊤ ((volume.restrict (Ioo 0 T)).prod volume))
    (k : Phase d × Phase d → ℝ) (hk : Measurable k)
    (hkcont : ∀ y, Continuous (fun x => k (x, y)))
    (r : ℝ) (hr : 0 < r)
    (hksupp : ∀ x y, r < dist x y → k (x, y) = 0)
    (hkbound : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ Metric.closedBall (0 : Phase d) (n : ℝ), ∀ y, ‖k (x, y)‖ ≤ C) :
    ∃ D : ℝ × Phase d → ℝ,
      Measurable D ∧
      (∀ t, Continuous (fun x => D (t, x))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ x,
        D (t, x) = ∫ y, w (t, y) * k (x, y) ∂volume) ∧
      (∀ x, IntervalIntegrable (fun t => D (t, x)) volume 0 T) ∧
      ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ t x, x ∈ Metric.closedBall (0 : Phase d) (n : ℝ) →
          ‖D (t, x)‖ ≤ (Ioo (0 : ℝ) T).indicator (fun _ => C) t := by
  classical
  let μ : Measure (ℝ × Phase d) := (volume.restrict (Ioo 0 T)).prod volume
  let v : ℝ × Phase d → ℝ := hw.aestronglyMeasurable.mk w
  let B : ℝ := lpNorm w ⊤ μ
  let vclip : ℝ × Phase d → ℝ := fun z => if ‖v z‖ ≤ B then v z else 0
  let F : (ℝ × Phase d) × Phase d → ℝ := fun z =>
    vclip (z.1.1, z.2) * k (z.1.2, z.2)
  let J : ℝ × Phase d → ℝ := fun z => ∫ y, F (z, y) ∂volume
  let D : ℝ × Phase d → ℝ := fun z => if z.1 ∈ Ioo 0 T then J z else 0
  have hB : 0 ≤ B := lpNorm_nonneg
  have hvSM : StronglyMeasurable v := by
    dsimp [v]
    exact hw.aestronglyMeasurable.stronglyMeasurable_mk
  have hvM : Measurable v := hvSM.measurable
  have hwbound : ∀ᵐ z ∂μ, ‖w z‖ ≤ B := by
    dsimp [B, μ]
    exact ae_le_lpNorm_exponent_top hw
  have hwEqv : w =ᵐ[μ] v := by
    dsimp [v]
    exact hw.aestronglyMeasurable.ae_eq_mk
  have hvbound : ∀ᵐ z ∂μ, ‖v z‖ ≤ B := by
    filter_upwards [hwbound, hwEqv] with z hz heq
    simpa [heq] using hz
  have hvclipM : Measurable vclip := by
    apply Measurable.ite
    · exact measurableSet_le (continuous_norm.measurable.comp hvM) measurable_const
    · exact hvM
    · exact measurable_const
  have hvclipBound : ∀ t y, ‖vclip (t, y)‖ ≤ B := by
    intro t y
    change ‖if ‖v (t, y)‖ ≤ B then v (t, y) else 0‖ ≤ B
    split_ifs with h
    · exact h
    · simpa using hB
  have hvclipEqv : vclip =ᵐ[μ] v := by
    filter_upwards [hvbound] with z hz
    change (if ‖v z‖ ≤ B then v z else 0) = v z
    split_ifs
    simp_all
  have hvclipEqw : vclip =ᵐ[μ] w := hvclipEqv.trans hwEqv.symm
  have hFmeas : Measurable F := by
    dsimp [F]
    have hty : Measurable
        (fun z : (ℝ × Phase d) × Phase d => (z.1.1, z.2)) := by fun_prop
    have hxy : Measurable
        (fun z : (ℝ × Phase d) × Phase d => (z.1.2, z.2)) := by fun_prop
    exact (hvclipM.comp hty).mul (hk.comp hxy)
  have hJmeas : Measurable J := by
    dsimp [J]
    exact hFmeas.stronglyMeasurable.integral_prod_right'.measurable
  have htimeMeas : MeasurableSet {z : ℝ × Phase d | z.1 ∈ Ioo 0 T} := by
    exact measurableSet_Ioo.preimage measurable_fst
  have hDmeas : Measurable D := by
    dsimp [D]
    exact Measurable.ite htimeMeas hJmeas measurable_const
  have hformula :
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ x,
        D (t, x) = ∫ y, w (t, y) * k (x, y) ∂volume := by
    have hsections := Measure.ae_ae_of_ae_prod hvclipEqw
    filter_upwards [hsections, ae_restrict_mem measurableSet_Ioo]
      with t hsection ht
    intro x
    have hslice :
        (fun y => vclip (t, y) * k (x, y)) =ᵐ[volume]
          fun y => w (t, y) * k (x, y) := by
      filter_upwards [hsection] with y hy
      rw [hy]
    have hi := integral_congr_ae hslice
    have ht' : 0 < t ∧ t < T := Set.mem_Ioo.mp ht
    have hD : D (t, x) = J (t, x) := by
      change (if 0 < t ∧ t < T then J (t, x) else 0) = J (t, x)
      simp [ht'.1, ht'.2]
    rw [hD]
    change ∫ y, vclip (t, y) * k (x, y) ∂volume = _
    exact hi
  have hcontinuous : ∀ t, Continuous (fun x => D (t, x)) := by
    intro t
    apply continuous_iff_continuousAt.mpr
    intro x₀
    by_cases ht : t ∈ Ioo 0 T
    · obtain ⟨n, hn⟩ := exists_nat_gt (‖x₀‖ + 1 + r)
      have ht' : 0 < t ∧ t < T := Set.mem_Ioo.mp ht
      have hnormlt : ‖x₀‖ < (n : ℝ) := by linarith
      have hx₀ball : x₀ ∈ Metric.ball (0 : Phase d) (n : ℝ) := by
        simpa [Metric.mem_ball] using hnormlt
      have hx₀closed : x₀ ∈ Metric.closedBall (0 : Phase d) (n : ℝ) :=
        Metric.ball_subset_closedBall hx₀ball
      obtain ⟨C, hC, hCbound⟩ := hkbound n
      let s : Set (Phase d) := Metric.closedBall 0 ((n : ℝ) + r)
      let bound : Phase d → ℝ := s.indicator (fun _ => B * C)
      have hbase := mollifiedEndpointsBoundedKernelField_majorant
        vclip B hB hvclipM hvclipBound k hk r hksupp n C hCbound t x₀ hx₀closed
      have hboundIntegrable : Integrable bound volume := by
        simpa [bound, s] using hbase.1
      have hFsliceMeas (x : Phase d) :
          Measurable (fun y => F ((t, x), y)) := by
        dsimp [F]
        have hty : Measurable (fun y : Phase d => (t, y)) :=
          measurable_const.prodMk measurable_id
        have hxy : Measurable (fun y : Phase d => (x, y)) :=
          measurable_const.prodMk measurable_id
        exact (hvclipM.comp hty).mul (hk.comp hxy)
      have hFmeasAt :
          ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (fun y => F ((t, x), y)) volume := by
        filter_upwards with x
        exact (hFsliceMeas x).aestronglyMeasurable
      have hdom :
          ∀ᶠ x in 𝓝 x₀, ∀ᵐ y ∂volume,
            ‖F ((t, x), y)‖ ≤ bound y := by
        filter_upwards [Metric.closedBall_mem_nhds_of_mem hx₀ball] with x hx
        have hlocal := mollifiedEndpointsBoundedKernelField_majorant
          vclip B hB hvclipM hvclipBound k hk r hksupp n C hCbound t x hx
        filter_upwards with y
        simpa [F, bound, s] using hlocal.2.1 y
      have hcont :
          ∀ᵐ y ∂volume, ContinuousAt (fun x => F ((t, x), y)) x₀ := by
        filter_upwards with y
        dsimp [F]
        exact continuousAt_const.mul (hkcont y).continuousAt
      have hJcont : ContinuousAt (fun x => J (t, x)) x₀ := by
        have h := continuousAt_of_dominated
          (μ := volume) hFmeasAt hdom hboundIntegrable hcont
        simpa [J] using h
      have hD : (fun x => D (t, x)) = fun x => J (t, x) := by
        funext x
        change (if 0 < t ∧ t < T then J (t, x) else 0) = J (t, x)
        simp [ht'.1, ht'.2]
      rw [hD]
      exact hJcont
    · have ht' : ¬ (0 < t ∧ t < T) := by
        simpa only [Set.mem_Ioo] using ht
      have hD : (fun x => D (t, x)) = fun _ => 0 := by
        funext x
        change (if 0 < t ∧ t < T then J (t, x) else 0) = 0
        simp [ht']
      rw [hD]
      exact continuousAt_const
  have htimeIntegrable : ∀ x, IntervalIntegrable (fun t => D (t, x)) volume 0 T := by
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    have hx : x ∈ Metric.closedBall (0 : Phase d) (n : ℝ) := by
      apply Metric.mem_closedBall.mpr
      simpa using hn.le
    obtain ⟨C, hC, hCbound⟩ := hkbound n
    let A : ℝ := B * C * volume.real (Metric.closedBall (0 : Phase d) ((n : ℝ) + r))
    have hDbound : ∀ t, ‖D (t, x)‖ ≤ (Ioo (0 : ℝ) T).indicator (fun _ => A) t := by
      intro t
      by_cases ht : t ∈ Ioo 0 T
      · have hlocal := mollifiedEndpointsBoundedKernelField_majorant
          vclip B hB hvclipM hvclipBound k hk r hksupp n C hCbound t x hx
        have ht' : 0 < t ∧ t < T := Set.mem_Ioo.mp ht
        have hD : D (t, x) = J (t, x) := by
          change (if 0 < t ∧ t < T then J (t, x) else 0) = J (t, x)
          simp [ht'.1, ht'.2]
        rw [hD, Set.indicator_of_mem ht]
        simpa [J, F, A] using hlocal.2.2
      · have ht' : ¬ (0 < t ∧ t < T) := by
          simpa only [Set.mem_Ioo] using ht
        have hD : D (t, x) = 0 := by
          change (if 0 < t ∧ t < T then J (t, x) else 0) = 0
          simp [ht']
        rw [hD, Set.indicator_of_notMem ht]
        simp
    have hAintOn : IntegrableOn (fun _ : ℝ => A) (Ioo 0 T) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp intervalIntegrable_const
    have hAint : Integrable ((Ioo (0 : ℝ) T).indicator (fun _ => A)) volume :=
      hAintOn.integrable_indicator measurableSet_Ioo
    have hDsliceMeas : Measurable (fun t : ℝ => D (t, x)) := by
      exact hDmeas.comp (by fun_prop)
    have hDint : Integrable (fun t : ℝ => D (t, x)) volume :=
      hAint.mono' hDsliceMeas.aestronglyMeasurable (ae_of_all _ hDbound)
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hDint.integrableOn
  have hlocalBound : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t x, x ∈ Metric.closedBall (0 : Phase d) (n : ℝ) →
        ‖D (t, x)‖ ≤ (Ioo (0 : ℝ) T).indicator (fun _ => C) t := by
    intro n
    obtain ⟨C, hC, hCbound⟩ := hkbound n
    let A : ℝ := B * C * volume.real (Metric.closedBall (0 : Phase d) ((n : ℝ) + r))
    have hAnonneg : 0 ≤ A := by
      dsimp [A]
      positivity
    refine ⟨A, hAnonneg, ?_⟩
    intro t x hx
    by_cases ht : t ∈ Ioo 0 T
    · have hlocal := mollifiedEndpointsBoundedKernelField_majorant
        vclip B hB hvclipM hvclipBound k hk r hksupp n C hCbound t x hx
      have ht' : 0 < t ∧ t < T := Set.mem_Ioo.mp ht
      have hD : D (t, x) = J (t, x) := by
        change (if 0 < t ∧ t < T then J (t, x) else 0) = J (t, x)
        simp [ht'.1, ht'.2]
      rw [hD, Set.indicator_of_mem ht]
      simpa [J, F, A] using hlocal.2.2
    · have ht' : ¬ (0 < t ∧ t < T) := by
        simpa only [Set.mem_Ioo] using ht
      have hD : D (t, x) = 0 := by
        change (if 0 < t ∧ t < T then J (t, x) else 0) = 0
        simp [ht']
      rw [hD, Set.indicator_of_notMem ht]
      simp
  exact ⟨D, hDmeas, hcontinuous, hformula, htimeIntegrable, hlocalBound⟩

end GKEK.Internal.Cauchy
