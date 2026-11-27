/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.MomentumSobolev
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionStationaryLocalGradient.PhaseTestMomentumPartial
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionStationaryLocalGradient.WeakGradientCompatibility

/-!
# Gluing local momentum gradients on an exhausting family of balls
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace GKEK.Internal.Cauchy

private def stationaryGradientBall {d : ℕ} (n : ℕ) : Set (Phase d) :=
  Metric.ball 0 ((n : ℝ) + 1)

private theorem stationaryGradientBall_cover {d : ℕ} (x : Phase d) :
    ∃ n : ℕ, x ∈ stationaryGradientBall n := by
  have hx : x ∈ (⋃ n : ℕ, Metric.ball (0 : Phase d) ((n : ℝ) + 1)) := by
    rw [Metric.iUnion_ball_nat_succ (0 : Phase d)]
    exact mem_univ x
  exact mem_iUnion.mp (by simpa only [stationaryGradientBall] using hx)

private noncomputable def stationaryGradientBallIndex {d : ℕ} (x : Phase d) : ℕ :=
  by
    classical
    exact Nat.find (stationaryGradientBall_cover x)

private theorem stationaryGradientBallIndex_mem {d : ℕ} (x : Phase d) :
    x ∈ stationaryGradientBall (stationaryGradientBallIndex x) :=
  by
    classical
    exact Nat.find_spec (stationaryGradientBall_cover x)

private theorem stationaryGradientBallIndex_le {d : ℕ} (x : Phase d) (n : ℕ)
    (hx : x ∈ stationaryGradientBall n) : stationaryGradientBallIndex x ≤ n := by
  classical
  exact Nat.find_min' (stationaryGradientBall_cover x) hx

private noncomputable def stationaryGradientGlue {d : ℕ}
    (G : ℕ → Phase d → Pos d) (x : Phase d) : Pos d :=
  G (stationaryGradientBallIndex x) x

private theorem stationaryGradientGlue_ae_on_ball {d : ℕ}
    (G : ℕ → Phase d → Pos d)
    (hcompat : ∀ k n, k ≤ n → G k =ᵐ[volume.restrict (stationaryGradientBall k)] G n)
    (n : ℕ) :
    stationaryGradientGlue G =ᵐ[volume.restrict (stationaryGradientBall n)] G n := by
  have hcompat_on_volume (k : ℕ) :
      ∀ᵐ x ∂volume, k ≤ n → x ∈ stationaryGradientBall k → G k x = G n x := by
    by_cases hkn : k ≤ n
    · have hkn_ae : ∀ᵐ x ∂volume, x ∈ stationaryGradientBall k → G k x = G n x :=
        (ae_restrict_iff' (Metric.isOpen_ball.measurableSet)).mp (hcompat k n hkn)
      filter_upwards [hkn_ae] with x hx
      intro _ hxk
      exact hx hxk
    · exact ae_of_all _ (fun _ hkn' => (hkn hkn').elim)
  have hcompat_all :
      ∀ᵐ x ∂volume, ∀ k, k ≤ n → x ∈ stationaryGradientBall k → G k x = G n x :=
    ae_all_iff.2 hcompat_on_volume
  apply (ae_restrict_iff' (Metric.isOpen_ball.measurableSet)).2
  filter_upwards [hcompat_all] with x hxall
  intro hxn
  have hindex : stationaryGradientBallIndex x ≤ n :=
    stationaryGradientBallIndex_le x n hxn
  have hxindex := hxall (stationaryGradientBallIndex x) hindex
    (stationaryGradientBallIndex_mem x)
  exact hxindex

private theorem stationaryCompact_subset_gradientBall {d : ℕ} {K : Set (Phase d)}
    (hK : IsCompact K) : ∃ n : ℕ, K ⊆ stationaryGradientBall n := by
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_ball (0 : Phase d)
  obtain ⟨n, hn⟩ := exists_nat_gt R
  refine ⟨n, hKR.trans ?_⟩
  apply Metric.ball_subset_ball
  linarith

/-- The stationary local gradient step in the proof of Lemma (ca:lem:pde-kinetic-evolution), :
compatible weak momentum gradients on the exhausting open balls glue to one weak momentum gradient
on the whole phase space. -/
theorem stationary_momentum_sobolev_on_univ_of_balls {d : ℕ}
    (w : Phase d → ℝ)
    (hballs : ∀ n : ℕ,
      MomentumSobolevOn (Metric.ball (0 : Phase d) ((n : ℝ) + 1)) w) :
    MomentumSobolevOn (Set.univ : Set (Phase d)) w := by
  classical
  let Gₙ : ℕ → Phase d → Pos d := fun n => Classical.choose (hballs n)
  have hGₙ (n : ℕ) :
      HasWeakMomentumGradientOn (Metric.ball (0 : Phase d) ((n : ℝ) + 1)) w (Gₙ n) :=
    Classical.choose_spec (hballs n)
  have hcompat (k n : ℕ) (hkn : k ≤ n) :
      Gₙ k =ᵐ[volume.restrict (stationaryGradientBall k)] Gₙ n := by
    have hr : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      linarith [(Nat.cast_le.mpr hkn : (k : ℝ) ≤ n)]
    exact stationary_weak_gradients_ae_eq_on (Metric.ball_subset_ball hr)
      (hGₙ k) (hGₙ n)
  let G : Phase d → Pos d := stationaryGradientGlue Gₙ
  have hcover : (⋃ n : ℕ, stationaryGradientBall (d := d) n) =
      (Set.univ : Set (Phase d)) := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    exact stationaryGradientBall_cover x
  have hGmeas : AEStronglyMeasurable G (volume.restrict Set.univ) := by
    rw [← hcover, aestronglyMeasurable_iUnion_iff]
    intro n
    exact (hGₙ n).2.1.congr (stationaryGradientGlue_ae_on_ball Gₙ hcompat n).symm
  change ∃ H : Phase d → Pos d, HasWeakMomentumGradientOn Set.univ w H
  refine ⟨G, isOpen_univ, hGmeas, ?_, ?_, ?_⟩
  · intro K hK hKuniv
    obtain ⟨n, hKn⟩ := stationaryCompact_subset_gradientBall hK
    have hKnBall : K ⊆ Metric.ball (0 : Phase d) ((n : ℝ) + 1) := by
      simpa [stationaryGradientBall] using hKn
    exact (hGₙ n).2.2.1 K hK hKnBall
  · intro K hK hKuniv
    obtain ⟨n, hKn⟩ := stationaryCompact_subset_gradientBall hK
    have hKnBall : K ⊆ Metric.ball (0 : Phase d) ((n : ℝ) + 1) := by
      simpa [stationaryGradientBall] using hKn
    have hGnMem : MemLp (Gₙ n) 2 (volume.restrict K) :=
      (hGₙ n).2.2.2.1 K hK hKnBall
    have hGlueK : G =ᵐ[volume.restrict K] Gₙ n := by
      have hGlueBall : ∀ᵐ x ∂volume,
          x ∈ stationaryGradientBall n → G x = Gₙ n x :=
        (ae_restrict_iff' (Metric.isOpen_ball.measurableSet)).mp
          (stationaryGradientGlue_ae_on_ball Gₙ hcompat n)
      apply (ae_restrict_iff' hK.measurableSet).2
      filter_upwards [hGlueBall] with x hx
      intro hxK
      exact hx (hKn hxK)
    exact (memLp_congr_ae hGlueK).2 hGnMem
  · intro φ hφ hφuniv i
    obtain ⟨n, hφn⟩ := stationaryCompact_subset_gradientBall hφ.2
    have hφball : tsupport φ ⊆ Metric.ball (0 : Phase d) ((n : ℝ) + 1) := by
      simpa [stationaryGradientBall] using hφn
    have hpartial := stationary_phase_test_momentum_partial φ hφ i
    have hpartialn : tsupport (phaseMomentumPartial φ i) ⊆ stationaryGradientBall n :=
      hpartial.2.trans hφn
    have hleft :
        (∫ x in Set.univ, w x * phaseMomentumPartial φ i x ∂volume) =
          ∫ x in stationaryGradientBall n, w x * phaseMomentumPartial φ i x ∂volume := by
      calc
        _ = ∫ x, w x * phaseMomentumPartial φ i x ∂volume := by simp
        _ = ∫ x in stationaryGradientBall n,
            w x * phaseMomentumPartial φ i x ∂volume :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero (s := stationaryGradientBall n)
            (fun x hx => by
              have hzero : phaseMomentumPartial φ i x = 0 :=
                image_eq_zero_of_notMem_tsupport (fun hs => hx (hpartialn hs))
              simp [hzero])).symm
    have hright :
        (∫ x in Set.univ, G x i * φ x ∂volume) =
          ∫ x in stationaryGradientBall n, Gₙ n x i * φ x ∂volume := by
      calc
        _ = ∫ x, G x i * φ x ∂volume := by simp
        _ = ∫ x in stationaryGradientBall n, G x i * φ x ∂volume := by
          exact (setIntegral_eq_integral_of_forall_compl_eq_zero
            (s := stationaryGradientBall n)
            (fun x hx => by
              have hzero : φ x = 0 :=
                image_eq_zero_of_notMem_tsupport (fun hs => hx (hφn hs))
              simp [hzero])).symm
        _ = ∫ x in stationaryGradientBall n, Gₙ n x i * φ x ∂volume := by
          apply integral_congr_ae
          filter_upwards [stationaryGradientGlue_ae_on_ball Gₙ hcompat n] with x hx
          have hx' : G x = Gₙ n x := by
            change stationaryGradientGlue Gₙ x = Gₙ n x
            exact hx
          have hxi : G x i = Gₙ n x i := congrArg (fun v : Pos d => v i) hx'
          simp only [hxi]
    rw [hleft, hright]
    exact (hGₙ n).2.2.2.2 φ hφ hφball i

end GKEK.Internal.Cauchy

end
