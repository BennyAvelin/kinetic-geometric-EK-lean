/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Phase_q
public import GeometricKineticEK.Frozen.Defs.Phase_p

/-!
# Strict energy gap in a compact well
-/

@[expose] public noncomputable section

namespace GKEK.Internal.Wells

open Filter Set Topology

private theorem wellEnergyGap_phaseQ_continuous {d : ℕ} :
    Continuous (fun x : GKEK.Phase d => x.q) := by
  change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
    (WithLp.ofLp x).1)
  fun_prop

private theorem wellEnergyGap_phaseP_continuous {d : ℕ} :
    Continuous (fun x : GKEK.Phase d => x.p) := by
  change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
    (WithLp.ofLp x).2)
  fun_prop

private theorem wellEnergyGap_phase_dist_le {d : ℕ} (x y : GKEK.Phase d) :
    dist x y ≤ dist x.fst y.fst + dist x.snd y.snd := by
  rw [WithLp.prod_dist_eq_of_L2]
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · nlinarith [mul_nonneg (dist_nonneg : 0 ≤ dist x.fst y.fst)
      (dist_nonneg : 0 ≤ dist x.snd y.snd)]

private theorem wellEnergyGap_component_mem_nhds {d : ℕ}
    (H : GKEK.Phase d → ℝ) (hH_continuous : Continuous H) (lam : ℝ)
    (x₀ y : GKEK.Phase d)
    (hy : y ∈ connectedComponentIn {z | H z ≤ lam} x₀)
    (hy_lt : H y < lam) : connectedComponentIn {z | H z ≤ lam} x₀ ∈ 𝓝 y := by
  have hstrict_open : IsOpen {z | H z < lam} := isOpen_lt hH_continuous continuous_const
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hstrict_open y hy_lt
  have hy_ball : y ∈ Metric.ball y δ := Metric.mem_ball_self hδ
  have hball_connected : IsConnected (Metric.ball y δ) :=
    (convex_ball y δ).isConnected ⟨y, hy_ball⟩
  have hball_sub : Metric.ball y δ ⊆ {z | H z ≤ lam} := by
    intro z hz
    change H z ≤ lam
    exact le_of_lt (hball hz)
  have hcomponent_eq : connectedComponentIn {z | H z ≤ lam} x₀ =
      connectedComponentIn {z | H z ≤ lam} y := connectedComponentIn_eq hy
  have hball_component : Metric.ball y δ ⊆ connectedComponentIn {z | H z ≤ lam} x₀ := by
    rw [hcomponent_eq]
    exact hball_connected.isPreconnected.subset_connectedComponentIn hy_ball hball_sub
  exact Filter.mem_of_superset (Metric.ball_mem_nhds y hδ) hball_component

private theorem wellEnergyGap_unique_minimum {d : ℕ}
    (H : GKEK.Phase d → ℝ) (hH_continuous : Continuous H) (lam : ℝ)
    (x_a x_b : GKEK.Phase d) (hxa_lt : H x_a < lam) (hxb_lt : H x_b < lam)
    (honly : ∀ x, IsLocalMin H x → x = x_a ∨ x = x_b)
    (K_a K_b : Set (GKEK.Phase d))
    (hKa : K_a = connectedComponentIn {x | H x ≤ lam} x_a)
    (hKb : K_b = connectedComponentIn {x | H x ≤ lam} x_b)
    (hKa_compact : IsCompact K_a) (hxab_disjoint : Disjoint K_a K_b) :
    ∀ x ∈ K_a, H x_a ≤ H x ∧ (H x = H x_a → x = x_a) := by
  have hxa_in : x_a ∈ K_a := by
    rw [hKa]
    exact mem_connectedComponentIn (le_of_lt hxa_lt)
  have hxb_not : x_b ∉ K_a := by
    intro hxb_Ka
    have hxb_Kb : x_b ∈ K_b := by
      rw [hKb]
      exact mem_connectedComponentIn (le_of_lt hxb_lt)
    exact (Set.disjoint_left.mp hxab_disjoint) hxb_Ka hxb_Kb
  obtain ⟨y, hy_in, hy_min⟩ :=
    hKa_compact.exists_isMinOn ⟨x_a, hxa_in⟩ hH_continuous.continuousOn
  have hy_lt : H y < lam := (hy_min hxa_in).trans_lt hxa_lt
  have hy_component : y ∈ connectedComponentIn {z | H z ≤ lam} x_a := by
    rw [← hKa]
    exact hy_in
  have hy_nhds : K_a ∈ 𝓝 y := by
    rw [hKa]
    exact wellEnergyGap_component_mem_nhds H hH_continuous lam x_a y hy_component hy_lt
  have hy_local : IsLocalMin H y :=
    hy_min.isLocalMin hy_nhds
  have hy_eq : y = x_a := by
    rcases honly y hy_local with h | h
    · exact h
    · subst y
      exact (hxb_not hy_in).elim
  intro x hx_in
  constructor
  · calc
      H x_a = H y := by rw [hy_eq]
      _ ≤ H x := hy_min hx_in
  · intro hvalue
    have hx_lt : H x < lam := by
      have hx_le : H x ≤ lam := by
        rw [hKa] at hx_in
        exact connectedComponentIn_subset _ _ hx_in
      exact hvalue.trans_lt hxa_lt
    have hx_component : x ∈ connectedComponentIn {z | H z ≤ lam} x_a := by
      rw [← hKa]
      exact hx_in
    have hx_nhds : K_a ∈ 𝓝 x := by
      rw [hKa]
      exact wellEnergyGap_component_mem_nhds H hH_continuous lam x_a x hx_component hx_lt
    have hx_min : IsMinOn H K_a x := by
      rw [isMinOn_iff]
      intro z hz
      calc
        H x = H x_a := hvalue
        _ ≤ H z := by rw [← hy_eq]; exact hy_min hz
    have hx_local : IsLocalMin H x :=
      hx_min.isLocalMin hx_nhds
    rcases honly x hx_local with h | h
    · exact h
    · subst x
      exact (hxb_not hx_in).elim

-- The frozen source signature retains minimum and second-component compactness premises that
-- are redundant once the minimum classification and the first component compactness are given.
set_option linter.unusedVariables false
/-- The well energy gap step in the proof of Theorem (thm:well-mass): the well center uniquely
minimizes the energy on its compact component, and every sufficiently small product ball lies inside
the strict sublevel and has a positive energy gap on the rest of the well. -/
theorem well_energy_gap {d : ℕ} (H : GKEK.Phase d → ℝ) (hH_continuous : Continuous H)
    (lam : ℝ) (x_a x_b : GKEK.Phase d) (hxa_lt : H x_a < lam) (hxb_lt : H x_b < lam)
    (hxa_min : IsLocalMin H x_a) (hxb_min : IsLocalMin H x_b) (hxab : x_a ≠ x_b)
    (honly : ∀ x, IsLocalMin H x → x = x_a ∨ x = x_b)
    (K_a K_b : Set (GKEK.Phase d))
    (hKa : K_a = connectedComponentIn {x | H x ≤ lam} x_a)
    (hKb : K_b = connectedComponentIn {x | H x ≤ lam} x_b)
    (hKa_compact : IsCompact K_a) (hKb_compact : IsCompact K_b)
    (hxab_disjoint : Disjoint K_a K_b) :
    (∀ x ∈ K_a, H x_a ≤ H x ∧ (H x = H x_a → x = x_a)) ∧
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
        closure {x : GKEK.Phase d | ‖x.q - x_a.q‖ < r ∧ ‖x.p - x_a.p‖ < r} ⊆
          {x | H x < lam} ∩ K_a ∧
            ∃ δ_r : ℝ, 0 < δ_r ∧ ∀ x ∈ K_a,
              x ∉ {y : GKEK.Phase d | ‖y.q - x_a.q‖ < r ∧ ‖y.p - x_a.p‖ < r} →
                H x_a + δ_r ≤ H x := by
  have hminimum := wellEnergyGap_unique_minimum H hH_continuous lam x_a x_b
    hxa_lt hxb_lt honly K_a K_b hKa hKb hKa_compact hxab_disjoint
  obtain ⟨ρ, hρ, hρball⟩ :=
    Metric.isOpen_iff.mp (isOpen_lt hH_continuous continuous_const) x_a hxa_lt
  let r₀ : ℝ := ρ / 3
  have hr₀ : 0 < r₀ := by dsimp [r₀]; linarith
  refine ⟨hminimum, r₀, hr₀, ?_⟩
  intro r hr hrle
  let D : Set (GKEK.Phase d) :=
    {x | ‖x.q - x_a.q‖ < r ∧ ‖x.p - x_a.p‖ < r}
  have hq_cont : Continuous (fun x : GKEK.Phase d => ‖x.q - x_a.q‖) := by
    exact continuous_norm.comp (wellEnergyGap_phaseQ_continuous.sub continuous_const)
  have hp_cont : Continuous (fun x : GKEK.Phase d => ‖x.p - x_a.p‖) := by
    exact continuous_norm.comp (wellEnergyGap_phaseP_continuous.sub continuous_const)
  have hD_open : IsOpen D := by
    exact (isOpen_lt hq_cont continuous_const).inter (isOpen_lt hp_cont continuous_const)
  have hD_closedbox : IsClosed {x : GKEK.Phase d |
      ‖x.q - x_a.q‖ ≤ r ∧ ‖x.p - x_a.p‖ ≤ r} := by
    exact (isClosed_le hq_cont continuous_const).inter (isClosed_le hp_cont continuous_const)
  have hDclosure : closure D ⊆ {x : GKEK.Phase d |
      ‖x.q - x_a.q‖ ≤ r ∧ ‖x.p - x_a.p‖ ≤ r} := by
    apply closure_minimal ?_ hD_closedbox
    intro x hx
    exact ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  have hballKa : Metric.ball x_a ρ ⊆ K_a := by
    rw [hKa]
    have hball_connected : IsConnected (Metric.ball x_a ρ) :=
      (convex_ball x_a ρ).isConnected ⟨x_a, Metric.mem_ball_self hρ⟩
    have hball_sub : Metric.ball x_a ρ ⊆ {x | H x ≤ lam} := by
      intro x hx
      change H x ≤ lam
      exact le_of_lt (hρball hx)
    exact hball_connected.isPreconnected.subset_connectedComponentIn
      (Metric.mem_ball_self hρ) hball_sub
  have hclosure_sub : closure D ⊆ {x | H x < lam} ∩ K_a := by
    intro x hx
    have hxbox := hDclosure hx
    have hdist : dist x x_a ≤ r + r := by
      calc
        dist x x_a ≤ dist x.q x_a.q + dist x.p x_a.p := wellEnergyGap_phase_dist_le x x_a
        _ ≤ r + r := by
          rw [dist_eq_norm, dist_eq_norm]
          exact add_le_add hxbox.1 hxbox.2
    have hxball : x ∈ Metric.ball x_a ρ := by
      change dist x x_a < ρ
      have hrle' : r ≤ ρ / 3 := by simpa [r₀] using hrle
      calc
        dist x x_a ≤ r + r := hdist
        _ ≤ ρ / 3 + ρ / 3 := add_le_add hrle' hrle'
        _ < ρ := by linarith [hρ]
    exact ⟨hρball hxball, hballKa hxball⟩
  obtain ⟨m, hm_lt, hm_le⟩ :=
    (hKa_compact.diff hD_open).exists_forall_le' hH_continuous.continuousOn
      (by
        intro x hx
        have hminx := hminimum x hx.1
        have hstrict : H x_a < H x := by
          rcases lt_or_eq_of_le hminx.1 with hlt | heq
          · exact hlt
          · have hx_eq : x = x_a := hminx.2 heq.symm
            have hxaD : x_a ∈ D := by
              dsimp [D]
              simp [hr]
            exact False.elim (hx.2 (hx_eq ▸ hxaD))
        exact hstrict)
  refine ⟨hclosure_sub, ?_⟩
  refine ⟨m - H x_a, sub_pos.mpr hm_lt, ?_⟩
  intro x hxKa hxnotD
  have hxm := hm_le x ⟨hxKa, hxnotD⟩
  linarith

set_option linter.unusedVariables true

end GKEK.Internal.Wells

end
