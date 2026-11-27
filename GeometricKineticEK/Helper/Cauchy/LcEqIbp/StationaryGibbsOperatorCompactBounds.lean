/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticDivergenceFiniteWeight
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseFDeriv
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseHessian

import TauCeti.Analysis.Calculus.Gradient

/-!
# Compact bounds for the stationary Gibbs operator
-/

@[expose] public noncomputable section

open MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace GKEK.Internal.Cauchy

private theorem stationaryPhaseQ_lipschitz {d : ℕ} :
    LipschitzWith 1 (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change ‖(WithLp.ofLp x).1 - (WithLp.ofLp y).1‖ ≤ 1 * ‖x - y‖
  rw [one_mul, ← WithLp.ofLp_sub (p := (2 : ℝ≥0∞))]
  exact WithLp.norm_fst_le (p := (2 : ℝ≥0∞))
    (α := GKEK.Pos d) (β := GKEK.Pos d) (x - y)

private theorem stationaryPhaseGradP_eq_phaseP_gradient {d : ℕ}
    (f : GKEK.Phase d → ℝ) (hf : ContDiff ℝ 1 f) (x : GKEK.Phase d) :
    GKEK.gradP (fun z => f z.2) (0, x) = GKEK.Phase.p (gradient f x) := by
  have hinner (p : GKEK.Pos d) :
      inner ℝ p (GKEK.gradP (fun z => f z.2) (0, x)) =
        inner ℝ (GKEK.Phase.p (gradient f x)) p := by
    have hsplit := phase_fderiv_eq_inner_gradQ_add_inner_gradP f hf x 0 p
    have hgrad : inner ℝ (gradient f x) (GKEK.Phase.mk 0 p) =
        fderiv ℝ f x (GKEK.Phase.mk 0 p) := inner_gradient_left
    calc
      inner ℝ p (GKEK.gradP (fun z => f z.2) (0, x)) =
          fderiv ℝ f x (GKEK.Phase.mk 0 p) := by simpa using hsplit.symm
      _ = inner ℝ (gradient f x) (GKEK.Phase.mk 0 p) := hgrad.symm
      _ = inner ℝ (GKEK.Phase.p (gradient f x)) p := by
        rw [WithLp.prod_inner_apply]
        simp [GKEK.Phase.mk, GKEK.Phase.p]
  let v := GKEK.gradP (fun z => f z.2) (0, x)
  let w := GKEK.Phase.p (gradient f x)
  have hinner' (p : GKEK.Pos d) : inner ℝ p v = inner ℝ w p := by
    simpa [v, w] using hinner p
  have hself : inner ℝ (v - w) (v - w) = 0 := by
    simp only [inner_sub_left, inner_sub_right]
    have hv := hinner' v
    have hw := hinner' w
    have hsym := real_inner_comm v w
    nlinarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

private theorem stationaryPhaseGradQ_eq_phaseQ_gradient {d : ℕ}
    (f : GKEK.Phase d → ℝ) (hf : ContDiff ℝ 1 f) (x : GKEK.Phase d) :
    GKEK.gradQ (fun z => f z.2) (0, x) = GKEK.Phase.q (gradient f x) := by
  have hinner (q : GKEK.Pos d) :
      inner ℝ q (GKEK.gradQ (fun z => f z.2) (0, x)) =
        inner ℝ (GKEK.Phase.q (gradient f x)) q := by
    have hsplit := phase_fderiv_eq_inner_gradQ_add_inner_gradP f hf x q 0
    have hgrad : inner ℝ (gradient f x) (GKEK.Phase.mk q 0) =
        fderiv ℝ f x (GKEK.Phase.mk q 0) := inner_gradient_left
    calc
      inner ℝ q (GKEK.gradQ (fun z => f z.2) (0, x)) =
          fderiv ℝ f x (GKEK.Phase.mk q 0) := by simpa using hsplit.symm
      _ = inner ℝ (gradient f x) (GKEK.Phase.mk q 0) := hgrad.symm
      _ = inner ℝ (GKEK.Phase.q (gradient f x)) q := by
        rw [WithLp.prod_inner_apply]
        simp [GKEK.Phase.mk, GKEK.Phase.q]
  let v := GKEK.gradQ (fun z => f z.2) (0, x)
  let w := GKEK.Phase.q (gradient f x)
  have hinner' (q : GKEK.Pos d) : inner ℝ q v = inner ℝ w q := by
    simpa [v, w] using hinner q
  have hself : inner ℝ (v - w) (v - w) = 0 := by
    simp only [inner_sub_left, inner_sub_right]
    have hv := hinner' v
    have hw := hinner' w
    have hsym := real_inner_comm v w
    nlinarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

private theorem stationaryPhaseLapP_continuous {d : ℕ}
    (f : GKEK.Phase d → ℝ) (hf : ContDiff ℝ 2 f) :
    Continuous (fun x => GKEK.lapP (fun z => f z.2) (0, x)) := by
  have hiter : Continuous (iteratedFDeriv ℝ 2 f) :=
    hf.continuous_iteratedFDeriv (by norm_num)
  have heq : (fun x : GKEK.Phase d => GKEK.lapP (fun z => f z.2) (0, x)) =
      fun x => ∑ i : Fin d, iteratedFDeriv ℝ 2 f x
        ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
          GKEK.Phase.mk 0 (EuclideanSpace.single i 1)] := by
    funext x
    exact lapP_eq_sum_iteratedFDeriv f hf x
  rw [heq]
  have hterm (i : Fin d) : Continuous (fun x : GKEK.Phase d =>
      iteratedFDeriv ℝ 2 f x
        ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
          GKEK.Phase.mk 0 (EuclideanSpace.single i 1)]) := by
    let v : Fin 2 → GKEK.Phase d :=
      ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
        GKEK.Phase.mk 0 (EuclideanSpace.single i 1)]
    exact
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => GKEK.Phase d) ℝ v).continuous).comp
        hiter
  have hsum : ∀ s : Finset (Fin d), Continuous (fun x : GKEK.Phase d =>
      ∑ i ∈ s, iteratedFDeriv ℝ 2 f x
        ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
          GKEK.Phase.mk 0 (EuclideanSpace.single i 1)]) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (continuous_const : Continuous (fun _ : GKEK.Phase d => (0 : ℝ)))
    | @insert i s hi ih =>
        apply Continuous.congr ((hterm i).add ih)
        intro x
        rw [Finset.sum_insert hi]
        simp only [Pi.add_apply]
  simpa using hsum Finset.univ

private theorem stationaryGradientNormBoundOnCompact {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hLip : LocallyLipschitz U)
    {K : Set (GKEK.Phase d)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖gradient U x.q‖ ≤ C := by
  let Q : Set (GKEK.Pos d) := GKEK.Phase.q '' K
  have hQcompact : IsCompact Q := hK.image stationaryPhaseQ_lipschitz.continuous
  obtain ⟨δ, hδ, _hQext⟩ :=
    hQcompact.exists_cthickening_subset_open isOpen_univ (by intro q hq; trivial)
  let Qext : Set (GKEK.Pos d) := Metric.cthickening δ Q
  have hQextCompact : IsCompact Qext := hQcompact.cthickening
  obtain ⟨C, hUlip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    hQextCompact (hLip.locallyLipschitzOn (s := Qext))
  refine ⟨C, C.2, ?_⟩
  intro x hx
  have hqx : x.q ∈ Q := ⟨x, hx, rfl⟩
  have hqInterior : x.q ∈ interior Qext := by
    apply Metric.thickening_subset_interior_cthickening
    apply Metric.mem_thickening_iff.mpr
    refine ⟨x.q, hqx, ?_⟩
    simpa using hδ
  have hUlipInterior : LipschitzOnWith C U (interior Qext) :=
    hUlip.mono interior_subset
  have hderiv := norm_fderiv_le_of_lipschitzOn ℝ
    (isOpen_interior.mem_nhds hqInterior) hUlipInterior
  calc
    ‖gradient U x.q‖ = ‖fderiv ℝ U x.q‖ := by
      rw [gradient]
      exact (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.norm_map _
    _ ≤ C := hderiv

private theorem stationaryNormBoundOnCompact {α β : Type*} [TopologicalSpace α]
    [T2Space α] [NormedAddCommGroup β] [NormedSpace ℝ β]
    {K : Set α} (hK : IsCompact K) (f : α → β)
    (hf : Continuous f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨R, hR⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : β)).mp (hK.image hf).isBounded
  refine ⟨max R 0, le_max_right _ _, ?_⟩
  intro x hx
  have hxf : f x ∈ Metric.closedBall (0 : β) R := hR ⟨x, hx, rfl⟩
  have hdist : dist (f x) 0 ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hxf
  simpa [dist_zero_right] using le_trans hdist (le_max_left R 0)

private theorem stationaryGibbsFiniteOnCompact {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (K : Set (GKEK.Phase d)) (hK : IsCompact K) :
    GKEK.gibbs U ε K < ⊤ := by
  obtain ⟨_a, b, ha, hab, hb⟩ :=
    gibbsDensityLocalBounds U ε hε hLip K hK
  have hlintegral :
      (∫⁻ x in K, ENNReal.ofReal (GKEK.gibbsDensity U ε x) ∂volume) ≤
        ENNReal.ofReal b * volume K := by
    calc
      (∫⁻ x in K, ENNReal.ofReal (GKEK.gibbsDensity U ε x) ∂volume) ≤
          ∫⁻ x in K, ENNReal.ofReal b ∂volume := by
            apply setLIntegral_mono measurable_const
            intro x hx
            exact ENNReal.ofReal_le_ofReal (hb x hx).2
      _ = ENNReal.ofReal b * volume K := by simp
  rw [GKEK.gibbs, withDensity_apply _ hK.measurableSet]
  exact lt_of_le_of_lt hlintegral
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top)

private theorem stationaryLapP_norm_bound {d : ℕ}
    (f : GKEK.Phase d → ℝ) (hf : ContDiff ℝ 2 f) (x : GKEK.Phase d) :
    ‖GKEK.lapP (fun z => f z.2) (0, x)‖ ≤
      (d : ℝ) * ‖iteratedFDeriv ℝ 2 f x‖ := by
  classical
  rw [lapP_eq_sum_iteratedFDeriv f hf x]
  calc
    ‖∑ i : Fin d, iteratedFDeriv ℝ 2 f x
        ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
          GKEK.Phase.mk 0 (EuclideanSpace.single i 1)]‖ ≤
        ∑ i : Fin d, ‖iteratedFDeriv ℝ 2 f x
          ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
            GKEK.Phase.mk 0 (EuclideanSpace.single i 1)]‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, ‖iteratedFDeriv ℝ 2 f x‖ := by
      apply Finset.sum_le_sum
      intro i hi
      let v : GKEK.Phase d := GKEK.Phase.mk 0 (EuclideanSpace.single i 1)
      have hv : ‖v‖ = 1 := by simp [v, GKEK.Phase.mk]
      calc
        ‖iteratedFDeriv ℝ 2 f x ![v, v]‖ ≤
            ‖iteratedFDeriv ℝ 2 f x‖ * (‖v‖ * ‖v‖) := by
              simpa using ContinuousMultilinearMap.le_opNorm
                (iteratedFDeriv ℝ 2 f x) ![v, v]
        _ = ‖iteratedFDeriv ℝ 2 f x‖ := by rw [hv]; ring
    _ = (d : ℝ) * ‖iteratedFDeriv ℝ 2 f x‖ := by simp

private theorem stationaryGradientBoundsForTest {d : ℕ}
    (f : GKEK.Phase d → ℝ) (hf : ContDiff ℝ 2 f) (x : GKEK.Phase d) :
    ‖GKEK.gradQ (fun z => f z.2) (0, x)‖ ≤ ‖fderiv ℝ f x‖ ∧
      ‖GKEK.gradP (fun z => f z.2) (0, x)‖ ≤ ‖fderiv ℝ f x‖ := by
  have h1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  constructor
  · rw [stationaryPhaseGradQ_eq_phaseQ_gradient f h1 x]
    calc
      ‖GKEK.Phase.q (gradient f x)‖ ≤ ‖gradient f x‖ :=
        WithLp.norm_fst_le (p := (2 : ℝ≥0∞)) (x := gradient f x)
      _ = ‖fderiv ℝ f x‖ := by
        rw [gradient]
        exact (InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm.norm_map _
  · rw [stationaryPhaseGradP_eq_phaseP_gradient f h1 x]
    calc
      ‖GKEK.Phase.p (gradient f x)‖ ≤ ‖gradient f x‖ :=
        WithLp.norm_snd_le (p := (2 : ℝ≥0∞)) (x := gradient f x)
      _ = ‖fderiv ℝ f x‖ := by
        rw [gradient]
        exact (InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm.norm_map _

private theorem stationary_norm_add_three (a b c : ℝ) :
    ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
  calc
    ‖a + b + c‖ ≤ ‖a + b‖ + ‖c‖ := norm_add_le _ _
    _ ≤ (‖a‖ + ‖b‖) + ‖c‖ := add_le_add (norm_add_le _ _) le_rfl
    _ = ‖a‖ + ‖b‖ + ‖c‖ := rfl

private theorem stationary_norm_sub_add_three (a b c : ℝ) :
    ‖a - b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
  calc
    ‖a - b + c‖ ≤ ‖a - b‖ + ‖c‖ := norm_add_le _ _
    _ ≤ (‖a‖ + ‖b‖) + ‖c‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ = ‖a‖ + ‖b‖ + ‖c‖ := rfl

private theorem stationaryOperator_pointwise_bound {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (K : Set (GKEK.Phase d))
    (hK : IsCompact K) (hLip : LocallyLipschitz U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (dir : GKEK.KineticOperatorDirection)
      (f : GKEK.Phase d → ℝ) (_hf : ContDiff ℝ 2 f) (x : GKEK.Phase d),
      x ∈ K →
        ‖GKEK.gibbsAdjointTestOperator dir U γ ε (fun z => f z.2) (0, x)‖ ≤
          C * (‖fderiv ℝ f x‖ + ‖iteratedFDeriv ℝ 2 f x‖) := by
  have hpcont : Continuous (fun x : GKEK.Phase d => x.p) :=
    WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
  obtain ⟨P, hPnonneg, hP⟩ := stationaryNormBoundOnCompact hK _ hpcont
  obtain ⟨G, hGnonneg, hG⟩ := stationaryGradientNormBoundOnCompact U hLip hK
  let A : ℝ := P + G + |γ| * P
  let B : ℝ := |γ * ε| * (d : ℝ)
  let C : ℝ := A + B
  have hAnonneg : 0 ≤ A := by dsimp [A]; positivity
  have hBnonneg : 0 ≤ B := by dsimp [B]; positivity
  have hCnonneg : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hCnonneg, ?_⟩
  intro dir f hf x hx
  have hgrad := stationaryGradientBoundsForTest f hf x
  have hlap := stationaryLapP_norm_bound f hf x
  have hforce : ‖gradient U x.q‖ ≤ G := hG x hx
  have hmomentum : ‖x.p‖ ≤ P := hP x hx
  have hdriftMinus : ‖gradient U x.q - γ • x.p‖ ≤ G + |γ| * P := by
    calc
      ‖gradient U x.q - γ • x.p‖ ≤ ‖gradient U x.q‖ + ‖γ • x.p‖ := norm_sub_le _ _
      _ = ‖gradient U x.q‖ + |γ| * ‖x.p‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ G + |γ| * P := add_le_add hforce
        (mul_le_mul_of_nonneg_left hmomentum (abs_nonneg γ))
  have hdriftPlus : ‖gradient U x.q + γ • x.p‖ ≤ G + |γ| * P := by
    calc
      ‖gradient U x.q + γ • x.p‖ ≤ ‖gradient U x.q‖ + ‖γ • x.p‖ := norm_add_le _ _
      _ = ‖gradient U x.q‖ + |γ| * ‖x.p‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ G + |γ| * P := add_le_add hforce
        (mul_le_mul_of_nonneg_left hmomentum (abs_nonneg γ))
  have hoperator :
      ‖GKEK.gibbsAdjointTestOperator dir U γ ε (fun z => f z.2) (0, x)‖ ≤
        A * ‖fderiv ℝ f x‖ + B * ‖iteratedFDeriv ℝ 2 f x‖ := by
    cases dir with
    | forward =>
        simp only [GKEK.gibbsAdjointTestOperator, GKEK.adjOp]
        calc
          ‖-inner ℝ x.p (GKEK.gradQ (fun z => f z.2) (0, x)) +
              inner ℝ (gradient U x.q - γ • x.p)
                (GKEK.gradP (fun z => f z.2) (0, x)) +
              γ * ε * GKEK.lapP (fun z => f z.2) (0, x)‖ ≤
              ‖inner ℝ x.p (GKEK.gradQ (fun z => f z.2) (0, x))‖ +
                ‖inner ℝ (gradient U x.q - γ • x.p)
                  (GKEK.gradP (fun z => f z.2) (0, x))‖ +
                ‖γ * ε * GKEK.lapP (fun z => f z.2) (0, x)‖ := by
                  simpa only [norm_neg] using stationary_norm_add_three
                    (-inner ℝ x.p (GKEK.gradQ (fun z => f z.2) (0, x)))
                    (inner ℝ (gradient U x.q - γ • x.p)
                      (GKEK.gradP (fun z => f z.2) (0, x)))
                    (γ * ε * GKEK.lapP (fun z => f z.2) (0, x))
          _ ≤ A * ‖fderiv ℝ f x‖ + B * ‖iteratedFDeriv ℝ 2 f x‖ := by
              have hfirst :
                  ‖inner ℝ x.p (GKEK.gradQ (fun z => f z.2) (0, x))‖ ≤
                    P * ‖fderiv ℝ f x‖ := by
                calc
                  _ = |inner ℝ x.p (GKEK.gradQ (fun z => f z.2) (0, x))| := by
                    rw [Real.norm_eq_abs]
                  _ ≤ ‖x.p‖ * ‖GKEK.gradQ (fun z => f z.2) (0, x)‖ :=
                    abs_real_inner_le_norm _ _
                  _ ≤ P * ‖fderiv ℝ f x‖ :=
                    mul_le_mul hmomentum hgrad.1 (norm_nonneg _) hPnonneg
              have hsecond :
                  ‖inner ℝ (gradient U x.q - γ • x.p)
                    (GKEK.gradP (fun z => f z.2) (0, x))‖ ≤
                    (G + |γ| * P) * ‖fderiv ℝ f x‖ := by
                calc
                  _ = |inner ℝ (gradient U x.q - γ • x.p)
                      (GKEK.gradP (fun z => f z.2) (0, x))| := by
                    rw [Real.norm_eq_abs]
                  _ ≤ ‖gradient U x.q - γ • x.p‖ *
                      ‖GKEK.gradP (fun z => f z.2) (0, x)‖ := abs_real_inner_le_norm _ _
                  _ ≤ (G + |γ| * P) * ‖fderiv ℝ f x‖ :=
                    mul_le_mul hdriftMinus hgrad.2 (norm_nonneg _) (by positivity)
              have hlap' : ‖γ * ε * GKEK.lapP (fun z => f z.2) (0, x)‖ ≤
                  B * ‖iteratedFDeriv ℝ 2 f x‖ := by
                calc
                  ‖γ * ε * GKEK.lapP (fun z => f z.2) (0, x)‖ =
                      |γ * ε| * ‖GKEK.lapP (fun z => f z.2) (0, x)‖ := by
                        rw [norm_mul, Real.norm_eq_abs]
                  _ ≤ |γ * ε| * ((d : ℝ) * ‖iteratedFDeriv ℝ 2 f x‖) :=
                    mul_le_mul_of_nonneg_left hlap (abs_nonneg _)
                  _ = B * ‖iteratedFDeriv ℝ 2 f x‖ := by simp [B, mul_assoc]
              calc
                _ ≤ P * ‖fderiv ℝ f x‖ +
                    (G + |γ| * P) * ‖fderiv ℝ f x‖ +
                    B * ‖iteratedFDeriv ℝ 2 f x‖ :=
                  add_le_add (add_le_add hfirst hsecond) hlap'
                _ = A * ‖fderiv ℝ f x‖ + B * ‖iteratedFDeriv ℝ 2 f x‖ := by
                  dsimp [A]
                  ring
    | adjoint =>
        simp only [GKEK.gibbsAdjointTestOperator, GKEK.generator]
        calc
          ‖inner ℝ x.p (GKEK.gradQ (fun z => f z.2) (0, x)) -
              inner ℝ (gradient U x.q + γ • x.p)
                (GKEK.gradP (fun z => f z.2) (0, x)) +
              γ * ε * GKEK.lapP (fun z => f z.2) (0, x)‖ ≤
              ‖inner ℝ x.p (GKEK.gradQ (fun z => f z.2) (0, x))‖ +
                ‖inner ℝ (gradient U x.q + γ • x.p)
                  (GKEK.gradP (fun z => f z.2) (0, x))‖ +
                ‖γ * ε * GKEK.lapP (fun z => f z.2) (0, x)‖ := by
                  exact stationary_norm_sub_add_three
                    (inner ℝ x.p (GKEK.gradQ (fun z => f z.2) (0, x)))
                    (inner ℝ (gradient U x.q + γ • x.p)
                      (GKEK.gradP (fun z => f z.2) (0, x)))
                    (γ * ε * GKEK.lapP (fun z => f z.2) (0, x))
          _ ≤ A * ‖fderiv ℝ f x‖ + B * ‖iteratedFDeriv ℝ 2 f x‖ := by
              have hfirst :
                  ‖inner ℝ x.p (GKEK.gradQ (fun z => f z.2) (0, x))‖ ≤
                    P * ‖fderiv ℝ f x‖ := by
                calc
                  _ = |inner ℝ x.p (GKEK.gradQ (fun z => f z.2) (0, x))| := by
                    rw [Real.norm_eq_abs]
                  _ ≤ ‖x.p‖ * ‖GKEK.gradQ (fun z => f z.2) (0, x)‖ :=
                    abs_real_inner_le_norm _ _
                  _ ≤ P * ‖fderiv ℝ f x‖ :=
                    mul_le_mul hmomentum hgrad.1 (norm_nonneg _) hPnonneg
              have hsecond :
                  ‖inner ℝ (gradient U x.q + γ • x.p)
                    (GKEK.gradP (fun z => f z.2) (0, x))‖ ≤
                    (G + |γ| * P) * ‖fderiv ℝ f x‖ := by
                calc
                  _ = |inner ℝ (gradient U x.q + γ • x.p)
                      (GKEK.gradP (fun z => f z.2) (0, x))| := by
                    rw [Real.norm_eq_abs]
                  _ ≤ ‖gradient U x.q + γ • x.p‖ *
                      ‖GKEK.gradP (fun z => f z.2) (0, x)‖ := abs_real_inner_le_norm _ _
                  _ ≤ (G + |γ| * P) * ‖fderiv ℝ f x‖ :=
                    mul_le_mul hdriftPlus hgrad.2 (norm_nonneg _) (by positivity)
              have hlap' : ‖γ * ε * GKEK.lapP (fun z => f z.2) (0, x)‖ ≤
                  B * ‖iteratedFDeriv ℝ 2 f x‖ := by
                calc
                  ‖γ * ε * GKEK.lapP (fun z => f z.2) (0, x)‖ =
                      |γ * ε| * ‖GKEK.lapP (fun z => f z.2) (0, x)‖ := by
                        rw [norm_mul, Real.norm_eq_abs]
                  _ ≤ |γ * ε| * ((d : ℝ) * ‖iteratedFDeriv ℝ 2 f x‖) :=
                    mul_le_mul_of_nonneg_left hlap (abs_nonneg _)
                  _ = B * ‖iteratedFDeriv ℝ 2 f x‖ := by simp [B, mul_assoc]
              calc
                _ ≤ P * ‖fderiv ℝ f x‖ +
                    (G + |γ| * P) * ‖fderiv ℝ f x‖ +
                    B * ‖iteratedFDeriv ℝ 2 f x‖ :=
                  add_le_add (add_le_add hfirst hsecond) hlap'
                _ = A * ‖fderiv ℝ f x‖ + B * ‖iteratedFDeriv ℝ 2 f x‖ := by
                  dsimp [A]
                  ring
  have hcombine :
      A * ‖fderiv ℝ f x‖ + B * ‖iteratedFDeriv ℝ 2 f x‖ ≤
        C * (‖fderiv ℝ f x‖ + ‖iteratedFDeriv ℝ 2 f x‖) := by
    dsimp [C]
    nlinarith [mul_nonneg hAnonneg (norm_nonneg (iteratedFDeriv ℝ 2 f x)),
      mul_nonneg hBnonneg (norm_nonneg (fderiv ℝ f x))]
  exact hoperator.trans hcombine

private theorem stationaryGradientU_measurable {d : ℕ} (U : GKEK.Pos d → ℝ) :
    Measurable (gradient U) := by
  change Measurable (fun q : GKEK.Pos d =>
    (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm (fderiv ℝ U q))
  exact (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.continuous.measurable.comp
    (measurable_fderiv ℝ U)

private theorem stationaryOperator_measurable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (_hLip : LocallyLipschitz U)
    (dir : GKEK.KineticOperatorDirection) (f : GKEK.Phase d → ℝ)
    (hf : ContDiff ℝ 2 f) :
    Measurable (fun x : GKEK.Phase d =>
      GKEK.gibbsAdjointTestOperator dir U γ ε (fun z => f z.2) (0, x)) := by
  have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous ((Prod.fst : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d) ∘ WithLp.ofLp)
    exact continuous_fst.comp (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).continuous
  have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous ((Prod.snd : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d) ∘ WithLp.ofLp)
    exact continuous_snd.comp (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).continuous
  have hgradU : Measurable (gradient U) := stationaryGradientU_measurable U
  have hforce : Measurable (fun x : GKEK.Phase d => gradient U x.q) :=
    hgradU.comp hq.measurable
  have hgradf : Continuous (gradient f) := by
    change Continuous (fun x : GKEK.Phase d =>
      (InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm (fderiv ℝ f x))
    exact (InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm.continuous.comp
      (hf.continuous_fderiv (by norm_num))
  have hgradQ : Continuous (fun x : GKEK.Phase d =>
      GKEK.gradQ (fun z => f z.2) (0, x)) := by
    have heq : (fun x : GKEK.Phase d => GKEK.gradQ (fun z => f z.2) (0, x)) =
        fun x => GKEK.Phase.q (gradient f x) := by
      funext x
      exact stationaryPhaseGradQ_eq_phaseQ_gradient f (hf.of_le (by norm_num)) x
    rw [heq]
    exact hq.comp hgradf
  have hgradP : Continuous (fun x : GKEK.Phase d =>
      GKEK.gradP (fun z => f z.2) (0, x)) := by
    have heq : (fun x : GKEK.Phase d => GKEK.gradP (fun z => f z.2) (0, x)) =
        fun x => GKEK.Phase.p (gradient f x) := by
      funext x
      exact stationaryPhaseGradP_eq_phaseP_gradient f (hf.of_le (by norm_num)) x
    rw [heq]
    exact hp.comp hgradf
  have hlap : Continuous (fun x : GKEK.Phase d =>
      GKEK.lapP (fun z => f z.2) (0, x)) := stationaryPhaseLapP_continuous f hf
  have hfirst : Measurable (fun x : GKEK.Phase d =>
      inner ℝ x.p (GKEK.gradQ (fun z => f z.2) (0, x))) :=
    hp.measurable.inner hgradQ.measurable
  have hforceMinus : Measurable (fun x : GKEK.Phase d =>
      gradient U x.q - γ • x.p) := hforce.sub (hp.measurable.const_smul γ)
  have hforcePlus : Measurable (fun x : GKEK.Phase d =>
      gradient U x.q + γ • x.p) := hforce.add (hp.measurable.const_smul γ)
  have hsecondMinus : Measurable (fun x : GKEK.Phase d =>
      inner ℝ (gradient U x.q - γ • x.p) (GKEK.gradP (fun z => f z.2) (0, x))) :=
    hforceMinus.inner hgradP.measurable
  have hsecondPlus : Measurable (fun x : GKEK.Phase d =>
      inner ℝ (gradient U x.q + γ • x.p) (GKEK.gradP (fun z => f z.2) (0, x))) :=
    hforcePlus.inner hgradP.measurable
  cases dir with
  | forward =>
      change Measurable (fun x : GKEK.Phase d =>
        -inner ℝ x.p (GKEK.gradQ (fun z => f z.2) (0, x)) +
          inner ℝ (gradient U x.q - γ • x.p)
            (GKEK.gradP (fun z => f z.2) (0, x)) +
          γ * ε * GKEK.lapP (fun z => f z.2) (0, x))
      exact (hfirst.neg.add hsecondMinus).add (hlap.measurable.const_mul (γ * ε))
  | adjoint =>
      change Measurable (fun x : GKEK.Phase d =>
        inner ℝ x.p (GKEK.gradQ (fun z => f z.2) (0, x)) -
          inner ℝ (gradient U x.q + γ • x.p)
            (GKEK.gradP (fun z => f z.2) (0, x)) +
          γ * ε * GKEK.lapP (fun z => f z.2) (0, x))
      exact (hfirst.sub hsecondPlus).add (hlap.measurable.const_mul (γ * ε))

private theorem stationaryPairing_integrable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (K : Set (GKEK.Phase d)) (hK : IsCompact K)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ (dir : GKEK.KineticOperatorDirection) (f : GKEK.Phase d → ℝ)
      (_hf : ContDiff ℝ 2 f) (x : GKEK.Phase d), x ∈ K →
      ‖GKEK.gibbsAdjointTestOperator dir U γ ε (fun z => f z.2) (0, x)‖ ≤
        C * (‖fderiv ℝ f x‖ + ‖iteratedFDeriv ℝ 2 f x‖))
    (dir : GKEK.KineticOperatorDirection) (f b : GKEK.Phase d → ℝ)
    (hf : ContDiff ℝ 2 f) (hb : Continuous b)
    (hsupport : Function.support b ⊆ K ∨
      Function.support (fun x =>
        GKEK.gibbsAdjointTestOperator dir U γ ε (fun z => f z.2) (0, x)) ⊆ K) :
    Integrable (fun x => b x *
      GKEK.gibbsAdjointTestOperator dir U γ ε (fun z => f z.2) (0, x))
      (GKEK.gibbs U ε) := by
  let Lf : GKEK.Phase d → ℝ := fun x =>
    GKEK.gibbsAdjointTestOperator dir U γ ε (fun z => f z.2) (0, x)
  have hLf : Measurable Lf := by
    exact stationaryOperator_measurable U γ ε hLip dir f hf
  obtain ⟨B, hBnonneg, hB⟩ := stationaryNormBoundOnCompact hK b hb
  have hfderivCont : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  obtain ⟨D₁, hD₁nonneg, hD₁⟩ := stationaryNormBoundOnCompact hK
    (fderiv ℝ f) hfderivCont
  have hiterCont : Continuous (iteratedFDeriv ℝ 2 f) :=
    hf.continuous_iteratedFDeriv (by norm_num)
  obtain ⟨D₂, hD₂nonneg, hD₂⟩ := stationaryNormBoundOnCompact hK
    (iteratedFDeriv ℝ 2 f) hiterCont
  have hsupp : Function.support (fun x => b x * Lf x) ⊆ K := by
    intro x hx
    rcases hsupport with hbSupport | hLfSupport
    · by_contra hxK
      have hxNotB : x ∉ Function.support b := fun hxB => hxK (hbSupport hxB)
      have hbzero : b x = 0 := by
        by_contra hne
        exact hxNotB (by simpa only [Function.mem_support] using hne)
      simp [hbzero] at hx
    · by_contra hxK
      have hxNotLf : x ∉ Function.support Lf := fun hxLf => hxK (hLfSupport hxLf)
      have hLfzero : Lf x = 0 := by
        by_contra hne
        exact hxNotLf (by simpa only [Function.mem_support] using hne)
      simp [hLfzero] at hx
  have hfinite : GKEK.gibbs U ε K < ⊤ :=
    stationaryGibbsFiniteOnCompact U ε hε hLip K hK
  have hproductMeas : Measurable (fun x => b x * Lf x) := hb.measurable.mul hLf
  have hproductOn : IntegrableOn (fun x => b x * Lf x) K (GKEK.gibbs U ε) := by
    refine IntegrableOn.of_bound hfinite hproductMeas.aestronglyMeasurable
      (B * (C * (D₁ + D₂))) ?_
    exact (ae_restrict_iff' hK.measurableSet).2
      (Filter.Eventually.of_forall fun x hx => by
        calc
          ‖b x * Lf x‖ = ‖b x‖ * ‖Lf x‖ := norm_mul _ _
          _ ≤ B * (C * (‖fderiv ℝ f x‖ + ‖iteratedFDeriv ℝ 2 f x‖)) :=
            mul_le_mul (hB x hx) (hbound dir f hf x hx)
              (norm_nonneg _) hBnonneg
          _ ≤ B * (C * (D₁ + D₂)) := by
            calc
              B * (C * (‖fderiv ℝ f x‖ + ‖iteratedFDeriv ℝ 2 f x‖)) =
                  (B * C) * (‖fderiv ℝ f x‖ + ‖iteratedFDeriv ℝ 2 f x‖) := by ring
              _ ≤ (B * C) * (D₁ + D₂) :=
                mul_le_mul_of_nonneg_left (add_le_add (hD₁ x hx) (hD₂ x hx))
                  (mul_nonneg hBnonneg hC)
              _ = B * (C * (D₁ + D₂)) := by ring)
  exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hproductOn

/-- A step in the proof of the localized weighted integration by parts; compact Gibbs mass and a
common local derivative bound for both stationary Gibbs operators. -/
theorem lionsStationaryGibbsOperator_compactBounds {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (K : Set (GKEK.Phase d)) (hK : IsCompact K) :
    GKEK.gibbs U ε K < (⊤ : ℝ≥0∞) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (dir : GKEK.KineticOperatorDirection) (f : GKEK.Phase d → ℝ)
          (_hf : ContDiff ℝ 2 f),
          let Lf : GKEK.Phase d → ℝ := fun x =>
            GKEK.gibbsAdjointTestOperator dir U γ ε (fun z => f z.2) (0, x)
          Measurable Lf ∧
            (∀ x ∈ K, ‖Lf x‖ ≤
              C * (‖fderiv ℝ f x‖ + ‖iteratedFDeriv ℝ 2 f x‖)) ∧
            ∀ (b : GKEK.Phase d → ℝ), Continuous b →
              (Function.support b ⊆ K ∨ Function.support Lf ⊆ K) →
              Integrable (fun x => b x * Lf x) (GKEK.gibbs U ε) := by
  have _hγ : 0 < γ := hγ
  refine ⟨stationaryGibbsFiniteOnCompact U ε hε hLip K hK, ?_⟩
  obtain ⟨C, hC, hbound⟩ := stationaryOperator_pointwise_bound U γ ε K hK hLip
  refine ⟨C, hC, ?_⟩
  intro dir f hf
  let Lf : GKEK.Phase d → ℝ := fun x =>
    GKEK.gibbsAdjointTestOperator dir U γ ε (fun z => f z.2) (0, x)
  refine ⟨stationaryOperator_measurable U γ ε hLip dir f hf, ?_, ?_⟩
  · exact fun x hx => hbound dir f hf x hx
  · intro b hb hsupport
    exact stationaryPairing_integrable U γ ε hε hLip K hK C hC hbound
      dir f b hf hb (by simpa [Lf] using hsupport)

end GKEK.Internal.Cauchy

end
