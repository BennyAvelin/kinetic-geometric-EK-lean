/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseFDeriv
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseHessian
public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution.CompactForceBound

/-!
# A compact jet bound for the kinetic generator
-/

@[expose] public noncomputable section

open Set Topology
open scoped ContDiff Laplacian

namespace GKEK.Internal.Cauchy

private theorem compact_norm_bound {α β : Type*} [TopologicalSpace α]
    [SeminormedAddGroup β] {K : Set α} (hK : IsCompact K) (g : α → β)
    (hg : ContinuousOn g K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖g x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x hx
  exact (hC x hx).trans (le_max_left C 0)

private theorem phaseP_continuous {d : ℕ} :
    Continuous (fun x : Phase d => x.p) := by
  change Continuous (Prod.snd ∘ WithLp.ofLp)
  exact continuous_snd.comp
    (WithLp.prod_continuous_ofLp (2 : ENNReal) (Pos d) (Pos d))

private theorem phaseQ_continuous {d : ℕ} :
    Continuous (fun x : Phase d => x.q) := by
  change Continuous (Prod.fst ∘ WithLp.ofLp)
  exact continuous_fst.comp
    (WithLp.prod_continuous_ofLp (2 : ENNReal) (Pos d) (Pos d))

/-- A step in the proof of the mollified equation through the initial time; this is the compact
coefficient estimate for the generator in the mollified equation. -/
theorem lionsGenerator_bound_of_phaseJets {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (K : Set (Phase d)) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Phase d → ℝ), ContDiff ℝ 2 v → ∀ x ∈ K,
      |GKEK.generator U γ ε (fun z => v z.2) (0, x)| ≤
        C * (‖fderiv ℝ v x‖ + ‖iteratedFDeriv ℝ 2 v x‖) := by
  let Kq : Set (Pos d) := (fun x : Phase d => x.q) '' K
  have hKq : IsCompact Kq := hK.image phaseQ_continuous
  obtain ⟨G, hG⟩ :=
    exists_norm_gradient_le_on_compact U Set.univ Kq isOpen_univ hKq
      (subset_univ Kq) ((locallyLipschitzOn_univ).2 hLip)
  have hG0 : 0 ≤ (G : ℝ) := G.property
  obtain ⟨P, hP0, hP⟩ := compact_norm_bound hK (fun x : Phase d => x.p)
    phaseP_continuous.continuousOn
  let B₁ : ℝ := P + (G : ℝ) + |γ| * P
  let B₂ : ℝ := |γ * ε| * (d : ℝ)
  let C : ℝ := max B₁ B₂
  have hB₁ : 0 ≤ B₁ := by
    dsimp [B₁]
    positivity
  have hB₂ : 0 ≤ B₂ := by
    dsimp [B₂]
    positivity
  refine ⟨C, le_max_of_le_left hB₁, ?_⟩
  intro v hv x hx
  have hGrad : ‖gradient U x.q‖ ≤ (G : ℝ) := by
    have hxq : x.q ∈ Kq := ⟨x, hx, rfl⟩
    exact_mod_cast hG x.q hxq
  have hp : ‖x.p‖ ≤ P := hP x hx
  let A : Pos d := gradient U x.q + γ • x.p
  have hA : ‖A‖ ≤ (G : ℝ) + |γ| * P := by
    dsimp [A]
    calc
      ‖gradient U x.q + γ • x.p‖ ≤ ‖gradient U x.q‖ + ‖γ • x.p‖ := norm_add_le _ _
      _ ≤ (G : ℝ) + |γ| * P := by
        rw [norm_smul]
        exact add_le_add hGrad (mul_le_mul_of_nonneg_left hp (abs_nonneg γ))
  let e : Fin d → Phase d := fun i => Phase.mk 0 (EuclideanSpace.single i 1)
  have he (i : Fin d) : ‖e i‖ = 1 := by
    simp [e, Phase.mk]
  have hdirQ :
      |fderiv ℝ v x (Phase.mk x.p 0)| ≤ ‖fderiv ℝ v x‖ * ‖x.p‖ := by
    calc
      |fderiv ℝ v x (Phase.mk x.p 0)| =
          ‖fderiv ℝ v x (Phase.mk x.p 0)‖ := by rw [Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ v x‖ * ‖Phase.mk x.p 0‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ v x‖ * ‖x.p‖ := by simp [Phase.mk]
  have hdirP :
      |fderiv ℝ v x (Phase.mk 0 (-A))| ≤ ‖fderiv ℝ v x‖ * ‖A‖ := by
    calc
      |fderiv ℝ v x (Phase.mk 0 (-A))| =
          ‖fderiv ℝ v x (Phase.mk 0 (-A))‖ := by rw [Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ v x‖ * ‖Phase.mk 0 (-A)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ v x‖ * ‖A‖ := by simp [Phase.mk]
  have hessTerm (i : Fin d) :
      |iteratedFDeriv ℝ 2 v x ![e i, e i]| ≤ ‖iteratedFDeriv ℝ 2 v x‖ := by
    rw [← Real.norm_eq_abs]
    calc
      ‖iteratedFDeriv ℝ 2 v x ![e i, e i]‖ ≤
          ‖iteratedFDeriv ℝ 2 v x‖ * ∏ j : Fin 2, ‖![e i, e i] j‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 2 v x‖ := by simp [he i]
  have hlap :
      |GKEK.lapP (fun z => v z.2) (0, x)| ≤
        (d : ℝ) * ‖iteratedFDeriv ℝ 2 v x‖ := by
    rw [lapP_eq_sum_iteratedFDeriv v hv x]
    calc
      |∑ i : Fin d,
          iteratedFDeriv ℝ 2 v x
            ![Phase.mk 0 (EuclideanSpace.single i 1),
              Phase.mk 0 (EuclideanSpace.single i 1)]|
          ≤ ∑ i : Fin d,
              |iteratedFDeriv ℝ 2 v x
                ![Phase.mk 0 (EuclideanSpace.single i 1),
                  Phase.mk 0 (EuclideanSpace.single i 1)]| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, ‖iteratedFDeriv ℝ 2 v x‖ := by
            apply Finset.sum_le_sum
            intro i hi
            exact hessTerm i
      _ = (d : ℝ) * ‖iteratedFDeriv ℝ 2 v x‖ := by simp
  have hderivQ :
      fderiv ℝ v x (Phase.mk x.p 0) =
        inner ℝ x.p (GKEK.gradQ (fun z => v z.2) (0, x)) := by
    rw [phase_fderiv_eq_inner_gradQ_add_inner_gradP v (hv.of_le (by norm_num)) x x.p 0]
    simp
  have hderivP :
      fderiv ℝ v x (Phase.mk 0 (-A)) =
        -inner ℝ A (GKEK.gradP (fun z => v z.2) (0, x)) := by
    rw [phase_fderiv_eq_inner_gradQ_add_inner_gradP v (hv.of_le (by norm_num)) x 0 (-A)]
    simp [inner_neg_left]
  have hgenerator :
      GKEK.generator U γ ε (fun z => v z.2) (0, x) =
        fderiv ℝ v x (Phase.mk x.p 0) + fderiv ℝ v x (Phase.mk 0 (-A)) +
          γ * ε * GKEK.lapP (fun z => v z.2) (0, x) := by
    have hderivP' :
        fderiv ℝ v x (Phase.mk 0 (-A)) =
          -inner ℝ (gradient U x.q + γ • x.p)
            (GKEK.gradP (fun z => v z.2) (0, x)) := by
      simpa [A] using hderivP
    change inner ℝ x.p (GKEK.gradQ (fun z => v z.2) (0, x)) -
        inner ℝ (gradient U x.q + γ • x.p)
          (GKEK.gradP (fun z => v z.2) (0, x)) +
        γ * ε * GKEK.lapP (fun z => v z.2) (0, x) = _
    rw [← hderivQ, sub_eq_add_neg, hderivP'.symm]
  have hFnonneg : 0 ≤ ‖fderiv ℝ v x‖ := norm_nonneg _
  have hHnonneg : 0 ≤ ‖iteratedFDeriv ℝ 2 v x‖ := norm_nonneg _
  have hfirst :
      |fderiv ℝ v x (Phase.mk x.p 0)| ≤ ‖fderiv ℝ v x‖ * P := by
    exact hdirQ.trans (mul_le_mul_of_nonneg_left hp hFnonneg)
  have hsecond :
      |fderiv ℝ v x (Phase.mk 0 (-A))| ≤
        ‖fderiv ℝ v x‖ * ((G : ℝ) + |γ| * P) := by
    exact hdirP.trans (mul_le_mul_of_nonneg_left hA hFnonneg)
  have hlap' :
      |γ * ε * GKEK.lapP (fun z => v z.2) (0, x)| ≤ B₂ *
        ‖iteratedFDeriv ℝ 2 v x‖ := by
    calc
      |γ * ε * GKEK.lapP (fun z => v z.2) (0, x)| =
          |γ * ε| * |GKEK.lapP (fun z => v z.2) (0, x)| := abs_mul _ _
      _ ≤ |γ * ε| * ((d : ℝ) * ‖iteratedFDeriv ℝ 2 v x‖) :=
        mul_le_mul_of_nonneg_left hlap (abs_nonneg _)
      _ = B₂ * ‖iteratedFDeriv ℝ 2 v x‖ := by ring
  have hB₁F :
      (P + ((G : ℝ) + |γ| * P)) * ‖fderiv ℝ v x‖ ≤
        C * ‖fderiv ℝ v x‖ :=
    calc
      (P + ((G : ℝ) + |γ| * P)) * ‖fderiv ℝ v x‖ =
          B₁ * ‖fderiv ℝ v x‖ := by dsimp [B₁]; ring
      _ ≤ C * ‖fderiv ℝ v x‖ :=
        mul_le_mul_of_nonneg_right (le_max_left B₁ B₂) hFnonneg
  have hB₂H : B₂ * ‖iteratedFDeriv ℝ 2 v x‖ ≤
      C * ‖iteratedFDeriv ℝ 2 v x‖ :=
    mul_le_mul_of_nonneg_right (le_max_right B₁ B₂) hHnonneg
  calc
    |GKEK.generator U γ ε (fun z => v z.2) (0, x)| =
        |fderiv ℝ v x (Phase.mk x.p 0) +
          fderiv ℝ v x (Phase.mk 0 (-A)) +
          γ * ε * GKEK.lapP (fun z => v z.2) (0, x)| := by rw [hgenerator]
    _ ≤ |fderiv ℝ v x (Phase.mk x.p 0)| +
        |fderiv ℝ v x (Phase.mk 0 (-A))| +
        |γ * ε * GKEK.lapP (fun z => v z.2) (0, x)| := by
      calc
        _ ≤ |fderiv ℝ v x (Phase.mk x.p 0) +
            fderiv ℝ v x (Phase.mk 0 (-A))| +
            |γ * ε * GKEK.lapP (fun z => v z.2) (0, x)| := abs_add_le _ _
        _ ≤ _ := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ ‖fderiv ℝ v x‖ * P +
        ‖fderiv ℝ v x‖ * ((G : ℝ) + |γ| * P) +
        B₂ * ‖iteratedFDeriv ℝ 2 v x‖ := by
      gcongr
    _ ≤ C * ‖fderiv ℝ v x‖ +
        C * ‖iteratedFDeriv ℝ 2 v x‖ := by
      have hsum :
          ‖fderiv ℝ v x‖ * P +
            ‖fderiv ℝ v x‖ * ((G : ℝ) + |γ| * P) =
            (P + ((G : ℝ) + |γ| * P)) * ‖fderiv ℝ v x‖ := by ring
      rw [hsum]
      exact add_le_add hB₁F hB₂H
    _ = C * (‖fderiv ℝ v x‖ + ‖iteratedFDeriv ℝ 2 v x‖) := by ring

end GKEK.Internal.Cauchy

end
