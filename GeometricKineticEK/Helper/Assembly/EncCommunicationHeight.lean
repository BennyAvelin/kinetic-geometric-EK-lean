/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.IsLevel

/-!
# Assembly communication height

Attainment of pathwise maxima and the endpoint-path bounds for the frozen communication height.
-/

@[expose] public noncomputable section

open Set Topology

namespace GKEK.Internal.Assembly

private abbrev EndpointPaths {d : ℕ} (xa xb : GKEK.Phase d) :=
  {σ : C(unitInterval, GKEK.Phase d) // σ 0 = xa ∧ σ 1 = xb}

private def pathHeight {d : ℕ} (U : GKEK.Pos d → ℝ)
    (σ : C(unitInterval, GKEK.Phase d)) : ℝ :=
  ⨆ t : unitInterval, GKEK.ham U (σ t)

private theorem ham_continuous {d : ℕ} (U : GKEK.Pos d → ℝ) (hU : Continuous U) :
    Continuous (GKEK.ham U) := by
  change Continuous (fun x : GKEK.Phase d =>
    U ((WithLp.ofLp x).1) + ‖(WithLp.ofLp x).2‖ ^ 2 / 2)
  fun_prop

private theorem path_has_maximum {d : ℕ} (U : GKEK.Pos d → ℝ) (hU : Continuous U)
    (σ : C(unitInterval, GKEK.Phase d)) :
    ∃ t : unitInterval, ∀ s : unitInterval, GKEK.ham U (σ s) ≤ GKEK.ham U (σ t) := by
  have hcontinuous : Continuous fun t : unitInterval => GKEK.ham U (σ t) :=
    (ham_continuous U hU).comp σ.continuous
  obtain ⟨t, ht, hmax⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty hcontinuous.continuousOn
  exact ⟨t, fun s => hmax (Set.mem_univ s)⟩

private theorem path_values_bddAbove {d : ℕ} (U : GKEK.Pos d → ℝ) (hU : Continuous U)
    (σ : C(unitInterval, GKEK.Phase d)) :
    BddAbove (Set.range fun t : unitInterval => GKEK.ham U (σ t)) := by
  obtain ⟨t, hmax⟩ := path_has_maximum U hU σ
  refine ⟨GKEK.ham U (σ t), ?_⟩
  rintro y ⟨s, rfl⟩
  exact hmax s

private theorem pathHeight_endpoints {d : ℕ} (U : GKEK.Pos d → ℝ) (hU : Continuous U)
    {xa xb : GKEK.Phase d} (σ : EndpointPaths xa xb) :
    max (GKEK.ham U xa) (GKEK.ham U xb) ≤ pathHeight U σ.1 := by
  unfold pathHeight
  have hzero : GKEK.ham U (σ.1 0) = GKEK.ham U xa := congrArg (GKEK.ham U) σ.2.1
  have hone : GKEK.ham U (σ.1 1) = GKEK.ham U xb := congrArg (GKEK.ham U) σ.2.2
  apply max_le
  · calc
      GKEK.ham U xa = GKEK.ham U (σ.1 0) := hzero.symm
      _ ≤ ⨆ t : unitInterval, GKEK.ham U (σ.1 t) :=
        le_ciSup (path_values_bddAbove U hU σ.1) 0
  · calc
      GKEK.ham U xb = GKEK.ham U (σ.1 1) := hone.symm
      _ ≤ ⨆ t : unitInterval, GKEK.ham U (σ.1 t) :=
        le_ciSup (path_values_bddAbove U hU σ.1) 1

private def straightPath {d : ℕ} (xa xb : GKEK.Phase d) :
    C(unitInterval, GKEK.Phase d) :=
  ⟨fun t => GKEK.Phase.mk
      (AffineMap.lineMap xa.q xb.q (t : ℝ))
      (AffineMap.lineMap xa.p xb.p (t : ℝ)), by
    change Continuous (fun t : unitInterval =>
      WithLp.toLp 2
        (AffineMap.lineMap xa.q xb.q (t : ℝ), AffineMap.lineMap xa.p xb.p (t : ℝ)))
    fun_prop⟩

private theorem straightPath_zero {d : ℕ} (xa xb : GKEK.Phase d) :
    straightPath xa xb 0 = xa := by
  apply WithLp.ofLp_injective
  simp only [straightPath, ContinuousMap.coe_mk, Set.Icc.coe_zero,
    AffineMap.lineMap_apply_zero,
    GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_toLp]

private theorem straightPath_one {d : ℕ} (xa xb : GKEK.Phase d) :
    straightPath xa xb 1 = xb := by
  apply WithLp.ofLp_injective
  simp only [straightPath, ContinuousMap.coe_mk, Set.Icc.coe_one,
    AffineMap.lineMap_apply_one,
    GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_toLp]

/-- The attained path maxima and the level characterization bridge the frozen communication height
to the source definition. -/
theorem communicationHeight_path_maximum {d : ℕ} (U : GKEK.Pos d → ℝ) (hU : Continuous U)
    (xa xb : GKEK.Phase d) :
    (∀ σ : {σ : C(unitInterval, GKEK.Phase d) // σ 0 = xa ∧ σ 1 = xb},
      ∃ t : unitInterval, ∀ s : unitInterval,
        GKEK.ham U (σ.1 s) ≤ GKEK.ham U (σ.1 t)) ∧
    max (GKEK.ham U xa) (GKEK.ham U xb) ≤ GKEK.Raw.commHeight U xa xb ∧
    (∃ σ : C(unitInterval, GKEK.Phase d), σ 0 = xa ∧ σ 1 = xb ∧
      GKEK.Raw.commHeight U xa xb ≤ ⨆ t : unitInterval, GKEK.ham U (σ t)) ∧
    (∀ qa qb : GKEK.Pos d, ∀ lam : ℝ,
      GKEK.IsLevel U qa qb lam ↔
        max (U qa) (U qb) < lam ∧
          lam < GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)) := by
  let path : EndpointPaths xa xb :=
    ⟨straightPath xa xb, straightPath_zero xa xb, straightPath_one xa xb⟩
  have hHeightBddBelow :
      BddBelow (Set.range fun σ : EndpointPaths xa xb => pathHeight U σ.1) := by
    refine ⟨max (GKEK.ham U xa) (GKEK.ham U xb), ?_⟩
    rintro y ⟨σ, rfl⟩
    exact pathHeight_endpoints U hU σ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ
    exact path_has_maximum U hU σ.1
  · change max (GKEK.ham U xa) (GKEK.ham U xb) ≤
      sInf (Set.range fun σ : EndpointPaths xa xb => pathHeight U σ.1)
    apply le_csInf
    · exact ⟨pathHeight U path.1, ⟨path, rfl⟩⟩
    · intro y hy
      rcases hy with ⟨σ, rfl⟩
      exact pathHeight_endpoints U hU σ
  · refine ⟨path.1, path.2.1, path.2.2, ?_⟩
    change sInf (Set.range fun σ : EndpointPaths xa xb => pathHeight U σ.1) ≤
      pathHeight U path.1
    exact csInf_le hHeightBddBelow ⟨path, rfl⟩
  · intro qa qb lam
    rfl

end GKEK.Internal.Assembly

end
