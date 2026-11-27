/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.distP

/-!
# Diffusive path distance encoding
-/

@[expose] public section

namespace GKEK.Internal.Assembly

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

private def chartPath {d : ℕ} (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (σ : ℝ → GKEK.Phase d) : ℝ → GKEK.Chart (2 * d - 1) :=
  fun t => P.symm (σ t - z)

private def phasePath {d : ℕ} (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (τ : ℝ → GKEK.Chart (2 * d - 1)) : ℝ → GKEK.Phase d :=
  fun t => z + P (τ t)

private noncomputable def constantExtension {X : Type*} [AddGroup X] (f : ℝ → X) : ℝ → X :=
  fun t => if t ≤ 0 then f 0 else if t ≥ 1 then f 1 else f t

private theorem chartAffine_lipschitz {d : ℕ} (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) :
    LipschitzWith ‖P.symm.toContinuousLinearMap‖₊
      (fun x : GKEK.Phase d => P.symm (x - z)) := by
  refine LipschitzWith.of_dist_le_mul ?_
  intro x y
  have h := P.symm.toContinuousLinearMap.lipschitzWith.dist_le_mul (x - z) (y - z)
  simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.coe_coe, dist_sub_right] using h

private theorem phaseAffine_lipschitz {d : ℕ} (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) :
    LipschitzWith ‖P.toContinuousLinearMap‖₊
      (fun x : GKEK.Chart (2 * d - 1) => z + P x) := by
  refine LipschitzWith.of_dist_le_mul ?_
  intro x y
  have h := P.toContinuousLinearMap.lipschitzWith.dist_le_mul x y
  simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.coe_coe, dist_add_left] using h

private theorem chartPath_ac {d : ℕ} (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (σ : ℝ → GKEK.Phase d) (hσ : AbsolutelyContinuousOnInterval σ 0 1) :
    AbsolutelyContinuousOnInterval (chartPath z P σ) 0 1 := by
  have h := (chartAffine_lipschitz z P).comp_absolutelyContinuousOnInterval hσ
  change AbsolutelyContinuousOnInterval ((fun x : GKEK.Phase d => P.symm (x - z)) ∘ σ) 0 1
  exact h

private theorem phasePath_ac {d : ℕ} (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (τ : ℝ → GKEK.Chart (2 * d - 1)) (hτ : AbsolutelyContinuousOnInterval τ 0 1) :
    AbsolutelyContinuousOnInterval (phasePath z P τ) 0 1 := by
  have h := (phaseAffine_lipschitz z P).comp_absolutelyContinuousOnInterval hτ
  change AbsolutelyContinuousOnInterval ((fun x : GKEK.Chart (2 * d - 1) => z + P x) ∘ τ) 0 1
  exact h

private theorem deriv_clmEquiv_comp {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X ≃L[ℝ] Y) (f : ℝ → X) (t : ℝ) :
    deriv (fun s => e (f s)) t = e (deriv f t) := by
  by_cases hf : DifferentiableAt ℝ f t
  · have h := ContinuousLinearMap.fderiv_comp_left e.toContinuousLinearMap hf
    calc
      deriv (fun s => e (f s)) t = (fderiv ℝ (⇑e.toContinuousLinearMap ∘ f) t) 1 := rfl
      _ = (e.toContinuousLinearMap.comp (fderiv ℝ f t)) 1 :=
        congrArg (fun L : ℝ →L[ℝ] Y => L 1) h
      _ = e (deriv f t) := by simp
  · have hnot : ¬ DifferentiableAt ℝ (fun s => e (f s)) t := by
      intro h
      have h' := e.symm.toContinuousLinearMap.comp_differentiableAt h
      apply hf
      simpa [Function.comp_def, e.symm_apply_apply] using h'
    rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hf]
    simp

private theorem deriv_chartPath {d : ℕ} (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (σ : ℝ → GKEK.Phase d) (t : ℝ) :
    deriv (chartPath z P σ) t = P.symm (deriv σ t) := by
  change deriv (fun s => P.symm (σ s - z)) t = _
  rw [deriv_clmEquiv_comp]
  rw [deriv_sub_const]

private theorem deriv_phasePath {d : ℕ} (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (τ : ℝ → GKEK.Chart (2 * d - 1)) (t : ℝ) :
    deriv (phasePath z P τ) t = P (deriv τ t) := by
  change deriv (fun s => z + P (τ s)) t = _
  rw [deriv_const_add, deriv_clmEquiv_comp]

private theorem constantExtension_eqOn {X : Type*} [AddGroup X] (f : ℝ → X) :
    Set.EqOn (constantExtension f) f (Set.Icc (0 : ℝ) 1) := by
  intro t ht
  rcases ht with ⟨h0, h1⟩
  by_cases hleft : t ≤ 0
  · have ht0 : t = 0 := le_antisymm hleft h0
    simp [constantExtension, ht0]
  · by_cases hright : 1 ≤ t
    · have ht1 : t = 1 := le_antisymm h1 hright
      simp [constantExtension, ht1]
    · simp [constantExtension, not_le.mpr (lt_of_not_ge hleft), not_le.mpr (lt_of_not_ge hright)]

private theorem constantExtension_ac {X : Type*} [PseudoMetricSpace X] [AddGroup X]
    (f : ℝ → X) (hf : AbsolutelyContinuousOnInterval f 0 1) :
    AbsolutelyContinuousOnInterval (constantExtension f) 0 1 := by
  apply hf.congr
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact (constantExtension_eqOn f).symm

private theorem constantExtension_eq_left {X : Type*} [AddGroup X] (f : ℝ → X) {t : ℝ}
    (ht : t ≤ 0) : constantExtension f t = f 0 := by
  simp [constantExtension, ht]

private theorem constantExtension_eq_right {X : Type*} [AddGroup X] (f : ℝ → X) {t : ℝ}
    (ht : 1 ≤ t) : constantExtension f t = f 1 := by
  have hnot : ¬ t ≤ 0 := by linarith
  simp [constantExtension, hnot, ht]

private theorem constantExtension_deriv_eq {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (f : ℝ → X) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    deriv (constantExtension f) t = deriv f t := by
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  have heq : constantExtension f =ᶠ[𝓝 t] f := by
    filter_upwards [hmem] with s hs
    simp [constantExtension, not_le.mpr hs.1, not_le.mpr hs.2]
  exact heq.deriv_eq

private theorem constantExtension_deriv_ae {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (f : ℝ → X) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      deriv (constantExtension f) t = deriv f t := by
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with t ht
  exact constantExtension_deriv_eq f ht

private theorem ham_continuous {d : ℕ} (U : GKEK.Pos d → ℝ) (hU : Continuous U) :
    Continuous (GKEK.ham U) := by
  unfold GKEK.ham
  have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
    unfold GKEK.Phase.q
    exact continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)
  have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
    unfold GKEK.Phase.p
    exact continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)
  have hnorm : Continuous (fun x : GKEK.Phase d => ‖x.p‖) := continuous_norm.comp hp
  exact (hU.comp hq).add ((hnorm.pow 2).div_const 2)

private def physicalPathClass {d : ℕ} (A B : Set (GKEK.Phase d)) :=
  {σ : ℝ → GKEK.Phase d // AbsolutelyContinuousOnInterval σ 0 1 ∧ σ 0 ∈ A ∧ σ 1 ∈ B}

private def chartPathClass {d : ℕ} (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (A B : Set (GKEK.Phase d)) :=
  {τ : ℝ → GKEK.Chart (2 * d - 1) //
    AbsolutelyContinuousOnInterval τ 0 1 ∧ z + P (τ 0) ∈ A ∧ z + P (τ 1) ∈ B}

private noncomputable def phasePathCost {d : ℕ} (U : GKEK.Pos d → ℝ) (ε : ℝ)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (σ : ℝ → GKEK.Phase d) : ℝ≥0∞ :=
  ∫⁻ t in Set.Icc (0 : ℝ) 1,
    ENNReal.ofReal (Real.exp (GKEK.ham U (σ t) / ε)) * ‖P.symm (deriv σ t)‖ₑ

private noncomputable def chartPathCost {d : ℕ} (U : GKEK.Pos d → ℝ) (ε : ℝ)
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (τ : ℝ → GKEK.Chart (2 * d - 1)) : ℝ≥0∞ :=
  ∫⁻ t in Set.Icc (0 : ℝ) 1,
    ENNReal.ofReal (Real.exp (GKEK.ham U (z + P (τ t)) / ε)) *
      ENNReal.ofReal (‖deriv τ t‖)

private theorem phasePathCost_eq_chartPathCost {d : ℕ} (U : GKEK.Pos d → ℝ)
    (ε : ℝ) (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (σ : ℝ → GKEK.Phase d) :
    phasePathCost U ε P σ = chartPathCost U ε z P (chartPath z P σ) := by
  unfold phasePathCost chartPathCost
  apply MeasureTheory.setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  simp [chartPath, deriv_chartPath]

private theorem chartPathCost_eq_phasePathCost {d : ℕ} (U : GKEK.Pos d → ℝ)
    (ε : ℝ) (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (τ : ℝ → GKEK.Chart (2 * d - 1)) :
    chartPathCost U ε z P τ = phasePathCost U ε P (phasePath z P τ) := by
  unfold chartPathCost phasePathCost
  apply MeasureTheory.setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  simp [phasePath, deriv_phasePath]

private theorem pathInf_eq_chartPathInf {d : ℕ} (U : GKEK.Pos d → ℝ) (ε : ℝ)
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (A B : Set (GKEK.Phase d)) :
    (⨅ σ : physicalPathClass A B, phasePathCost U ε P σ.1) =
      (⨅ τ : chartPathClass z P A B, chartPathCost U ε z P τ.1) := by
  apply le_antisymm
  · refine le_iInf fun τ => ?_
    let σp : physicalPathClass A B :=
      ⟨phasePath z P τ.1, phasePath_ac z P τ.1 τ.2.1, τ.2.2.1, τ.2.2.2⟩
    calc
      (⨅ σ : physicalPathClass A B, phasePathCost U ε P σ.1) ≤
          phasePathCost U ε P σp.1 :=
        iInf_le (fun σ : physicalPathClass A B => phasePathCost U ε P σ.1) σp
      _ = chartPathCost U ε z P τ.1 :=
        (chartPathCost_eq_phasePathCost U ε z P τ.1).symm
  · refine le_iInf fun σ => ?_
    let τc : chartPathClass z P A B :=
      ⟨chartPath z P σ.1, chartPath_ac z P σ.1 σ.2.1,
        by simpa [chartPath] using σ.2.2.1,
        by simpa [chartPath] using σ.2.2.2⟩
    calc
      (⨅ τ : chartPathClass z P A B, chartPathCost U ε z P τ.1) ≤
          chartPathCost U ε z P τc.1 :=
        iInf_le (fun τ : chartPathClass z P A B => chartPathCost U ε z P τ.1) τc
      _ = phasePathCost U ε P σ.1 := (phasePathCost_eq_chartPathCost U ε z P σ.1).symm


/-- The comparison of whole-line paths with the chart distance, matching the chart path distance and
whole-line path extension in the Eyring--Kramers geometry (frozen anchor
`GeometricKineticEK/Frozen/Thm/ek_diffusive.lean`). -/
theorem diffusivePathDistance {d : ℕ}
    (U : GKEK.Pos d → ℝ)
    (hU : Continuous U)
    (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (A B : Set (GKEK.Phase d))
    (ε : ℝ)
    (_hε : 0 < ε)
    : GKEK.Raw.distP U P.symm A B ε =
      (⨅ σ : {σ : ℝ → GKEK.Chart (2 * d - 1) //
          AbsolutelyContinuousOnInterval σ 0 1 ∧
          z + P (σ 0) ∈ A ∧
          z + P (σ 1) ∈ B},
          ∫⁻ t in Set.Icc (0 : ℝ) 1,
            ENNReal.ofReal (Real.exp (GKEK.ham U (z + P (σ.1 t)) / ε)) *
              ENNReal.ofReal (‖(deriv σ.1 t : GKEK.Chart (2 * d - 1))‖)) ∧
        (∀ σ : ℝ → GKEK.Phase d, AbsolutelyContinuousOnInterval σ 0 1 →
          σ 0 ∈ A →
          σ 1 ∈ B →
          ∃ τ : ℝ → GKEK.Chart (2 * d - 1), AbsolutelyContinuousOnInterval τ 0 1 ∧
          τ 0 = P.symm (σ 0 - z) ∧
          τ 1 = P.symm (σ 1 - z) ∧
          (∀ t, z + P (τ t) = σ t) ∧
          (∃ τext : ℝ → GKEK.Chart (2 * d - 1), AbsolutelyContinuousOnInterval τext 0 1 ∧
            (∀ t ∈ Set.Icc (0 : ℝ) 1, τext t = τ t) ∧
            (∀ t ≤ 0, τext t = τ 0) ∧
            (∀ t ≥ 1, τext t = τ 1) ∧
            (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 1)),
              (deriv τext t : GKEK.Chart (2 * d - 1)) = deriv τ t)) ∧
          (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 1)),
            (deriv τ t : GKEK.Chart (2 * d - 1)) = P.symm (deriv σ t)) ∧
          ContinuousOn (fun t => GKEK.ham U (σ t)) (Set.Icc 0 1) ∧
          ∫⁻ t in Set.Icc (0 : ℝ) 1,
            ENNReal.ofReal (Real.exp (GKEK.ham U (σ t) / ε)) *
              ENNReal.ofReal (‖(P.symm (deriv σ t) : GKEK.Chart (2 * d - 1))‖)
          = ∫⁻ t in Set.Icc (0 : ℝ) 1,
              ENNReal.ofReal (Real.exp (GKEK.ham U (z + P (τ t)) / ε)) *
                ENNReal.ofReal (‖(deriv τ t : GKEK.Chart (2 * d - 1))‖)) ∧
        (∀ τ : ℝ → GKEK.Chart (2 * d - 1), AbsolutelyContinuousOnInterval τ 0 1 →
          z + P (τ 0) ∈ A →
          z + P (τ 1) ∈ B →
          ∃ σ : ℝ → GKEK.Phase d, AbsolutelyContinuousOnInterval σ 0 1 ∧
          σ 0 ∈ A ∧
          σ 1 ∈ B ∧
          (∀ t, σ t = z + P (τ t)) ∧
          (∃ σext : ℝ → GKEK.Phase d, AbsolutelyContinuousOnInterval σext 0 1 ∧
            (∀ t ∈ Set.Icc (0 : ℝ) 1, σext t = σ t) ∧
            (∀ t ≤ 0, σext t = σ 0) ∧
            (∀ t ≥ 1, σext t = σ 1) ∧
            (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 1)),
              (deriv σext t : GKEK.Phase d) = deriv σ t)) ∧
          (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 1)),
            (deriv σ t : GKEK.Phase d) = P (deriv τ t)) ∧
          ContinuousOn (fun t => GKEK.ham U (σ t)) (Set.Icc 0 1)) := by
  classical
  constructor
  · simpa [GKEK.Raw.distP, phasePathCost, chartPathCost, physicalPathClass,
      chartPathClass, ← ofReal_norm] using
      pathInf_eq_chartPathInf U ε z P A B
  constructor
  · intro σ hσ hA hB
    let τ := chartPath z P σ
    have hτ : AbsolutelyContinuousOnInterval τ 0 1 := by
      exact chartPath_ac z P σ hσ
    refine ⟨τ, hτ, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rfl
    · rfl
    · intro t
      simp [τ, chartPath]
    · refine ⟨constantExtension τ, constantExtension_ac τ hτ, ?_, ?_, ?_,
        constantExtension_deriv_ae τ⟩
      · exact constantExtension_eqOn τ
      · intro t ht
        exact constantExtension_eq_left τ ht
      · intro t ht
        exact constantExtension_eq_right τ ht
    · exact Filter.Eventually.of_forall (fun t => deriv_chartPath z P σ t)
    · constructor
      · simpa only [Function.comp_def, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
          (ham_continuous U hU).comp_continuousOn hσ.continuousOn
      · simpa [phasePathCost, chartPathCost, ← ofReal_norm] using
          phasePathCost_eq_chartPathCost U ε z P σ
  · intro τ hτ hA hB
    let σ := phasePath z P τ
    have hσ : AbsolutelyContinuousOnInterval σ 0 1 := by
      exact phasePath_ac z P τ hτ
    refine ⟨σ, hσ, hA, hB, ?_, ?_, ?_, ?_⟩
    · intro t
      rfl
    · refine ⟨constantExtension σ, constantExtension_ac σ hσ, ?_, ?_, ?_,
        constantExtension_deriv_ae σ⟩
      · exact constantExtension_eqOn σ
      · intro t ht
        exact constantExtension_eq_left σ ht
      · intro t ht
        exact constantExtension_eq_right σ ht
    · exact Filter.Eventually.of_forall (fun t => deriv_phasePath z P τ t)
    · simpa only [Function.comp_def, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
        (ham_continuous U hU).comp_continuousOn hσ.continuousOn

end GKEK.Internal.Assembly
