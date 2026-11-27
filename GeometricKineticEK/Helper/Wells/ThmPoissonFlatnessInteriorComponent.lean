/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs
public import GeometricKineticEK.Helper.Std.StdOpenConnectedPolygonal

/-!
# The low-energy component stays inside the ball
-/

@[expose] public noncomputable section

set_option linter.style.haveILetI false

open Set Topology

namespace GKEK.Internal.Wells

private def poissonFlatnessInteriorPositionCoordinateLinear {d : ℕ} (i : Fin d) :
    GKEK.Phase d →ₗ[ℝ] ℝ :=
  (EuclideanSpace.projₗ i).comp <|
    (LinearMap.fst ℝ (GKEK.Pos d) (GKEK.Pos d)).comp
      (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).toLinearMap

private def poissonFlatnessInteriorMomentumCoordinateLinear {d : ℕ} (i : Fin d) :
    GKEK.Phase d →ₗ[ℝ] ℝ :=
  (EuclideanSpace.projₗ i).comp <|
    (LinearMap.snd ℝ (GKEK.Pos d) (GKEK.Pos d)).comp
      (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).toLinearMap

@[simp] private theorem poissonFlatnessInteriorPositionCoordinateLinear_apply {d : ℕ}
    (i : Fin d) (x : GKEK.Phase d) :
    poissonFlatnessInteriorPositionCoordinateLinear i x = x.q i := rfl

@[simp] private theorem poissonFlatnessInteriorMomentumCoordinateLinear_apply {d : ℕ}
    (i : Fin d) (x : GKEK.Phase d) :
    poissonFlatnessInteriorMomentumCoordinateLinear i x = x.p i := rfl

private theorem poissonFlatnessInterior_phaseProductCube_convex {d : ℕ}
    (xQ : GKEK.Phase d) (r_q r_p : ℝ) :
    Convex ℝ (phaseProductCube xQ r_q r_p) := by
  intro x hx y hy a b ha hb hab
  rw [mem_phaseProductCube] at hx hy ⊢
  constructor
  · intro i
    have hxI :
        poissonFlatnessInteriorPositionCoordinateLinear i x -
          poissonFlatnessInteriorPositionCoordinateLinear i xQ ∈ Set.Ioo (-r_q) r_q := by
      simpa [Set.mem_Ioo, abs_lt] using hx.1 i
    have hyI :
        poissonFlatnessInteriorPositionCoordinateLinear i y -
          poissonFlatnessInteriorPositionCoordinateLinear i xQ ∈ Set.Ioo (-r_q) r_q := by
      simpa [Set.mem_Ioo, abs_lt] using hy.1 i
    have hcomb := (convex_Ioo (-r_q) r_q) hxI hyI ha hb hab
    have hmap :
        poissonFlatnessInteriorPositionCoordinateLinear i (a • x + b • y) -
            poissonFlatnessInteriorPositionCoordinateLinear i xQ =
          a * (poissonFlatnessInteriorPositionCoordinateLinear i x -
            poissonFlatnessInteriorPositionCoordinateLinear i xQ) +
          b * (poissonFlatnessInteriorPositionCoordinateLinear i y -
            poissonFlatnessInteriorPositionCoordinateLinear i xQ) := by
      calc
        _ = a * poissonFlatnessInteriorPositionCoordinateLinear i x +
              b * poissonFlatnessInteriorPositionCoordinateLinear i y -
              (a + b) * poissonFlatnessInteriorPositionCoordinateLinear i xQ := by
                simp only [map_add, map_smul, smul_eq_mul]
                rw [hab]
                ring
        _ = _ := by ring
    have hval :
        poissonFlatnessInteriorPositionCoordinateLinear i (a • x + b • y) -
          poissonFlatnessInteriorPositionCoordinateLinear i xQ ∈ Set.Ioo (-r_q) r_q := by
      rw [hmap]
      simpa only [smul_eq_mul] using hcomb
    have habs :
        |poissonFlatnessInteriorPositionCoordinateLinear i (a • x + b • y) -
          poissonFlatnessInteriorPositionCoordinateLinear i xQ| < r_q :=
      abs_lt.mpr (by simpa only [Set.mem_Ioo] using hval)
    simpa only [poissonFlatnessInteriorPositionCoordinateLinear_apply] using habs
  · intro i
    have hxI :
        poissonFlatnessInteriorMomentumCoordinateLinear i x -
          poissonFlatnessInteriorMomentumCoordinateLinear i xQ ∈ Set.Ioo (-r_p) r_p := by
      simpa [Set.mem_Ioo, abs_lt] using hx.2 i
    have hyI :
        poissonFlatnessInteriorMomentumCoordinateLinear i y -
          poissonFlatnessInteriorMomentumCoordinateLinear i xQ ∈ Set.Ioo (-r_p) r_p := by
      simpa [Set.mem_Ioo, abs_lt] using hy.2 i
    have hcomb := (convex_Ioo (-r_p) r_p) hxI hyI ha hb hab
    have hmap :
        poissonFlatnessInteriorMomentumCoordinateLinear i (a • x + b • y) -
            poissonFlatnessInteriorMomentumCoordinateLinear i xQ =
          a * (poissonFlatnessInteriorMomentumCoordinateLinear i x -
            poissonFlatnessInteriorMomentumCoordinateLinear i xQ) +
          b * (poissonFlatnessInteriorMomentumCoordinateLinear i y -
            poissonFlatnessInteriorMomentumCoordinateLinear i xQ) := by
      calc
        _ = a * poissonFlatnessInteriorMomentumCoordinateLinear i x +
              b * poissonFlatnessInteriorMomentumCoordinateLinear i y -
              (a + b) * poissonFlatnessInteriorMomentumCoordinateLinear i xQ := by
                simp only [map_add, map_smul, smul_eq_mul]
                rw [hab]
                ring
        _ = _ := by ring
    have hval :
        poissonFlatnessInteriorMomentumCoordinateLinear i (a • x + b • y) -
          poissonFlatnessInteriorMomentumCoordinateLinear i xQ ∈ Set.Ioo (-r_p) r_p := by
      rw [hmap]
      simpa only [smul_eq_mul] using hcomb
    have habs :
        |poissonFlatnessInteriorMomentumCoordinateLinear i (a • x + b • y) -
          poissonFlatnessInteriorMomentumCoordinateLinear i xQ| < r_p :=
      abs_lt.mpr (by simpa only [Set.mem_Ioo] using hval)
    simpa only [poissonFlatnessInteriorMomentumCoordinateLinear_apply] using habs

set_option linter.unusedVariables false in
/-- The interior component step in the proof of Theorem (thm:poisson-flatness): the component of the
strict Hamiltonian sublevel containing `(q₀,0)` contains the cube closure, has frontier on the level
`b₃`, and its closure lies inside the prescribed ball. -/
theorem poisson_flatness_interior_component {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (γ : ℝ) (hγ : 0 < γ) (q₀ : GKEK.Pos d)
    (hU_strict : ∃ r : ℝ, 0 < r ∧ ∀ q, ‖q - q₀‖ < r → q ≠ q₀ → U q₀ < U q)
    (ϱ : ℝ) (hϱ : 0 < ϱ) (D : Set (GKEK.Phase d)) (hD_open : IsOpen D)
    (hx₀D : GKEK.Phase.mk q₀ 0 ∈ D)
    (hballD : Metric.closedBall (GKEK.Phase.mk q₀ 0) ϱ ⊆ D)
    (hbarrier : ∀ x ∈ Metric.closedBall (GKEK.Phase.mk q₀ 0) ϱ,
      x ≠ GKEK.Phase.mk q₀ 0 →
        GKEK.ham U (GKEK.Phase.mk q₀ 0) < GKEK.ham U x)
    (b₁ b₂ b₃ r_q r_p : ℝ) (xQ : GKEK.Phase d)
    (hlevels : GKEK.ham U (GKEK.Phase.mk q₀ 0) < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧
      ∀ x, dist x (GKEK.Phase.mk q₀ 0) = ϱ → b₃ < GKEK.ham U x)
    (h_rq : 0 < r_q) (h_rp : 0 < r_p) (Q V : Set (GKEK.Phase d))
    (hQ : Q = phaseProductCube xQ r_q r_p) (hQ_open : IsOpen Q)
    (hx₀Q : GKEK.Phase.mk q₀ 0 ∈ Q)
    (hQsub : closure Q ⊆ {x | GKEK.ham U x < b₁})
    (hV_open : IsOpen V) (hx₀V : GKEK.Phase.mk q₀ 0 ∈ V)
    (hVQ : closure V ⊆ Q)
    (hΔ : 0 < b₁ - sSup (Set.image (GKEK.ham U) Q)) :
    let W := connectedComponentIn {x | GKEK.ham U x < b₃}
      (GKEK.Phase.mk q₀ 0)
    closure Q ⊆ W ∧ frontier W ⊆ {x | GKEK.ham U x = b₃} ∧
      closure W ⊆ Metric.ball (GKEK.Phase.mk q₀ 0) ϱ := by
  let x₀ : GKEK.Phase d := GKEK.Phase.mk q₀ 0
  let H : GKEK.Phase d → ℝ := GKEK.ham U
  let O : Set (GKEK.Phase d) := {x | H x < b₃}
  let W : Set (GKEK.Phase d) := connectedComponentIn O x₀
  letI instWellsPoissonFlatnessInteriorComponentPhaseContinuousSMul :
      ContinuousSMul ℝ (GKEK.Phase d) := IsBoundedSMul.continuousSMul
  change closure Q ⊆ W ∧ frontier W ⊆ {x | H x = b₃} ∧
    closure W ⊆ Metric.ball x₀ ϱ
  rcases hlevels with ⟨h₀b₁, hb₁b₂, hb₂b₃, hSphere⟩
  have hUcont : Continuous U := hU_lip.continuous
  have hPhaseQ : Continuous (GKEK.Phase.q (d := d)) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.fst x)
    exact WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)
  have hPhaseP : Continuous (GKEK.Phase.p (d := d)) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.snd x)
    exact WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
  have hHamCont : Continuous H := by
    change Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    have hkin : Continuous (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) := by
      have hnorm : Continuous (fun x : GKEK.Phase d => ‖x.p‖) :=
        continuous_norm.comp hPhaseP
      fun_prop
    exact (hUcont.comp hPhaseQ).add hkin
  have hx₀O : x₀ ∈ O := lt_trans h₀b₁ (lt_trans hb₁b₂ hb₂b₃)
  have hOopen : IsOpen O := isOpen_lt hHamCont continuous_const
  have hWopen : IsOpen W := hOopen.connectedComponentIn
  have hWconnected : IsConnected W := isConnected_connectedComponentIn_iff.mpr hx₀O
  have hWsub : W ⊆ O := connectedComponentIn_subset O x₀
  have hQconvex : Convex ℝ Q := by
    rw [hQ]
    exact poissonFlatnessInterior_phaseProductCube_convex xQ r_q r_p
  have hQconnected : IsConnected Q := hQconvex.isConnected ⟨x₀, hx₀Q⟩
  have hQclosureO : closure Q ⊆ O := by
    intro x hx
    exact lt_trans (hQsub hx) (lt_trans hb₁b₂ hb₂b₃)
  have hx₀closureQ : x₀ ∈ closure Q := subset_closure hx₀Q
  have hclosureQW : closure Q ⊆ W :=
    hQconnected.closure.isPreconnected.subset_connectedComponentIn hx₀closureQ hQclosureO
  have hsublevelClosed : IsClosed {x | H x ≤ b₃} :=
    isClosed_le hHamCont continuous_const
  have hclosureWlevel : closure W ⊆ {x | H x ≤ b₃} := by
    apply closure_minimal ?_ hsublevelClosed
    intro x hx
    have hxlt : H x < b₃ := hWsub hx
    exact le_of_lt hxlt
  have hfrontierW : frontier W ⊆ {x | H x = b₃} := by
    intro z hz
    have hzle : H z ≤ b₃ := hclosureWlevel (frontier_subset_closure hz)
    rcases lt_or_eq_of_le hzle with hzlt | hzeq
    · have hzO : z ∈ O := hzlt
      have hznotW : z ∉ W := by
        intro hzW
        have hzint : z ∈ interior W := by
          simpa only [hWopen.interior_eq] using hzW
        exact hz.2 hzint
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hOopen z hzO
      obtain ⟨y, hyball, hyW⟩ :=
        (mem_closure_iff_nhds.mp (frontier_subset_closure hz)) _
          (Metric.ball_mem_nhds z hδ)
      have hWeq : W = connectedComponentIn O y := connectedComponentIn_eq hyW
      have hballConnected : IsConnected (Metric.ball z δ) :=
        (convex_ball z δ).isConnected ⟨z, Metric.mem_ball_self hδ⟩
      have hballW : Metric.ball z δ ⊆ W := by
        rw [hWeq]
        exact hballConnected.isPreconnected.subset_connectedComponentIn hyball hball
      exact (hznotW (hballW (Metric.mem_ball_self hδ))).elim
    · exact hzeq
  have hWball : W ⊆ Metric.ball x₀ ϱ := by
    intro x hxW
    by_contra hxball
    have hxge : ϱ ≤ dist x x₀ := by
      simpa [Metric.mem_ball] using hxball
    obtain ⟨N, v, hv0, hvN, hsegments⟩ :=
      GKEK.Internal.Std.openConnectedPolygonal W hWopen hWconnected
        (mem_connectedComponentIn hx₀O) hxW
    let P : ℕ → Prop := fun i => ϱ ≤ dist (v i) x₀
    have hPN : P N := by
      simpa [P, hvN] using hxge
    let i := Nat.find ⟨N, hPN⟩
    have hiP : P i := Nat.find_spec ⟨N, hPN⟩
    have hi_le_N : i ≤ N := Nat.find_le (h := ⟨N, hPN⟩) hPN
    have hi_pos : 0 < i := by
      by_contra h
      have hi0 : i = 0 := Nat.eq_zero_of_not_pos h
      have hbad : ϱ ≤ 0 := by simpa [P, hi0, hv0] using hiP
      exact (not_le_of_gt hϱ) hbad
    have hj_lt_i : i - 1 < i := by omega
    have hj_notP : ¬ P (i - 1) := Nat.find_min ⟨N, hPN⟩ hj_lt_i
    have hjlt : dist (v (i - 1)) x₀ < ϱ := lt_of_not_ge hj_notP
    have hindex : i - 1 < N := lt_of_lt_of_le hj_lt_i hi_le_N
    let f : ℝ → ℝ := fun t => dist (AffineMap.lineMap (v (i - 1)) (v i) t) x₀
    have hfcont : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
      have hline : Continuous (fun t : ℝ => AffineMap.lineMap (v (i - 1)) (v i) t) := by
        fun_prop
      dsimp [f]
      exact (continuous_dist.comp₂ hline continuous_const).continuousOn
    have hf0 : f 0 ≤ ϱ := by
      dsimp [f]
      rw [AffineMap.lineMap_apply_zero]
      exact le_of_lt hjlt
    have hf1 : ϱ ≤ f 1 := by
      dsimp [f]
      rw [AffineMap.lineMap_apply_one]
      simpa [P] using hiP
    have hcrossMem : ϱ ∈ f '' Set.Icc (0 : ℝ) 1 :=
      intermediate_value_Icc (by norm_num) hfcont ⟨hf0, hf1⟩
    obtain ⟨t, ht, hdist⟩ := hcrossMem
    let y : GKEK.Phase d := AffineMap.lineMap (v (i - 1)) (v i) t
    have hyW : y ∈ W := by
      have hpred : i - 1 + 1 = i := by omega
      have hyseg' : y ∈ segment ℝ (v (i - 1)) (v i) := by
        change AffineMap.lineMap (v (i - 1)) (v i) t ∈
          segment ℝ (v (i - 1)) (v i)
        rw [segment_eq_image_lineMap]
        exact ⟨t, ht, rfl⟩
      have hyseg : y ∈ segment ℝ (v (i - 1)) (v (i - 1 + 1)) := by
        simpa [hpred] using hyseg'
      exact hsegments (i - 1) hindex hyseg
    have hySphere : dist y x₀ = ϱ := by simpa [f, y] using hdist
    have hyHigh : b₃ < H y := hSphere y (by simpa [y] using hySphere)
    have hyLow : H y < b₃ := hWsub hyW
    exact (not_lt_of_ge hyHigh.le) hyLow
  have hclosureClosedBall : closure W ⊆ Metric.closedBall x₀ ϱ := by
    apply closure_minimal (hWball.trans Metric.ball_subset_closedBall)
    change IsClosed {x : GKEK.Phase d | dist x x₀ ≤ ϱ}
    exact isClosed_le (continuous_dist.comp₂ continuous_id continuous_const) continuous_const
  have hclosureWball : closure W ⊆ Metric.ball x₀ ϱ := by
    intro z hz
    have hzclosed : dist z x₀ ≤ ϱ := hclosureClosedBall hz
    by_contra hzball
    have hzge : ϱ ≤ dist z x₀ := by
      simpa [Metric.mem_ball] using hzball
    have hzeq : dist z x₀ = ϱ := le_antisymm hzclosed hzge
    have hznotW : z ∉ W := by
      intro hzW
      exact hzball (hWball hzW)
    have hzfrontier : z ∈ frontier W := by
      rw [frontier_eq_closure_inter_closure]
      exact ⟨hz, subset_closure hznotW⟩
    have hzlevel : H z = b₃ := hfrontierW hzfrontier
    have hzSphereHigh : b₃ < H z := hSphere z (by simpa [dist_comm] using hzeq)
    exact (not_lt_of_ge hzlevel.le) hzSphereHigh
  exact ⟨hclosureQW, hfrontierW, hclosureWball⟩

end GKEK.Internal.Wells

end
