/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrSecSettingCylinders

/-!
# Open chart cover for the local Hölder argument
-/

@[expose] public section

open Set Topology

namespace GKEK.Internal.Regularity

private theorem localHolderOpenCylinderIsOpen {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) :
    IsOpen (GKEK.kineticOpenCylinder r hr z₀) := by
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Continuous (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.fst z.2)
    exact (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.snd z.2)
    exact (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have htime : Continuous (fun z : ℝ × GKEK.Phase d => z.1 - z₀.1) :=
    continuous_fst.sub continuous_const
  have hqbase : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q - z₀.2.q) :=
    hq.sub continuous_const
  have hqshear : Continuous (fun z : ℝ × GKEK.Phase d =>
      z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p) := by
    exact hqbase.sub (htime.smul continuous_const)
  have hpmom : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p - z₀.2.p) :=
    hp.sub continuous_const
  simp only [GKEK.kineticOpenCylinder, Set.ofPred_and]
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt (continuous_norm.comp hqshear) continuous_const).inter
        (isOpen_lt (continuous_norm.comp hpmom) continuous_const)))

private theorem localHolderOpenCylinderSubsetClosed {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) :
    GKEK.kineticOpenCylinder r hr z₀ ⊆ GKEK.kineticCylinder r hr z₀ := by
  intro z hz
  simp only [GKEK.kineticOpenCylinder, GKEK.kineticCylinder,
    Set.mem_ofPred_eq] at hz ⊢
  rcases hz with ⟨ht, htop, hq, hp⟩
  exact ⟨ht, le_of_lt htop, hq, hp⟩

/-- The open inner cylinder is covered by open charts centered in its closed cylinder (a step in the
proof of the Hölder estimate on strict cylinder pairs, ; cylinder convention). -/
theorem localHolderOpenChartCover {d : ℕ} (r h : ℝ) (hr : 0 < r) (hh : 0 < h)
    (z₀ : ℝ × GKEK.Phase d) :
    ∀ x ∈ GKEK.kineticOpenCylinder r hr z₀,
      ∃ a ∈ GKEK.kineticCylinder r hr z₀,
        x ∈ GKEK.kineticOpenCylinder h hh a := by
  intro x hx
  let c : ℝ → ℝ × GKEK.Phase d := fun η =>
    (x.1 + η, GKEK.Phase.mk (x.2.q + η • x.2.p) x.2.p)
  have hc : Continuous c := by
    change Continuous (fun η : ℝ =>
      (x.1 + η, GKEK.Phase.mk (x.2.q + η • x.2.p) x.2.p))
    fun_prop [GKEK.Phase.mk]
  let W : Set ℝ := {η | c η ∈ GKEK.kineticOpenCylinder r hr z₀}
  have hW : IsOpen W := (localHolderOpenCylinderIsOpen r hr z₀).preimage hc
  have hzero : 0 ∈ W := by
    change c 0 ∈ GKEK.kineticOpenCylinder r hr z₀
    have hphase : GKEK.Phase.mk x.2.q x.2.p = x.2 := by
      apply WithLp.ofLp_injective 2
      simp only [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
    simpa [c, hphase] using hx
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hzero)
  let η : ℝ := min δ (h ^ 2) / 2
  have hη : 0 < η := by
    dsimp [η]
    positivity
  have hηδ : η < δ := by
    dsimp [η]
    nlinarith [min_le_left δ (h ^ 2)]
  have hηh : η < h ^ 2 := by
    dsimp [η]
    nlinarith [min_le_right δ (h ^ 2)]
  have hηball : η ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball]
    simpa [Real.dist_eq, abs_of_pos hη] using hηδ
  have hcenterOpen : c η ∈ GKEK.kineticOpenCylinder r hr z₀ := hball hηball
  have hcenter : c η ∈ GKEK.kineticCylinder r hr z₀ :=
    localHolderOpenCylinderSubsetClosed r hr z₀ hcenterOpen
  refine ⟨c η, hcenter, ?_⟩
  simp only [GKEK.kineticOpenCylinder, Set.mem_ofPred_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change x.1 + η - h ^ 2 < x.1
    linarith
  · change x.1 < x.1 + η
    linarith
  · have hshear :
        x.2.q - (c η).2.q - (x.1 - (c η).1) • (c η).2.p = 0 := by
      simp [c, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
    rw [hshear]
    simpa using pow_pos hh 3
  · change ‖x.2.p - x.2.p‖ < h
    simpa using hh

end GKEK.Internal.Regularity

end
