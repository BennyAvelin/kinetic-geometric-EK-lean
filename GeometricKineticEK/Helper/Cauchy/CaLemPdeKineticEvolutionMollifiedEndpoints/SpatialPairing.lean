/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.LocalPhaseAdjoint
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.TestOperatorData
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseFDeriv
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseHessian
public import GeometricKineticEK.Helper.Cauchy.LcEqMoll.GeneratorJetBound
public import GeometricKineticEK.Helper.Cauchy.LcEqMoll.GeneratorMeasurable
public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution.CompactForceBound

/-!
# Compact spatial pairing for mollified kinetic evolution
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Laplacian

namespace GKEK.Internal.Cauchy

private theorem mollifiedEndpointsSupportOfZeroOutside {α : Type*}
    [TopologicalSpace α] [T2Space α] {β : Type*} [Zero β]
    (f : α → β) (K : Set α) (hK : IsClosed K)
    (hzero : ∀ x, x ∉ K → f x = 0) : tsupport f ⊆ K := by
  change closure (Function.support f) ⊆ K
  apply closure_minimal
  · intro x hx
    by_contra hnot
    have hfx := hzero x hnot
    have hne : f x ≠ 0 := by simpa [Function.mem_support] using hx
    exact hne hfx
  · exact hK

private theorem mollifiedEndpointsCompactNormBound {α β : Type*} [TopologicalSpace α]
    [SeminormedAddGroup β] {K : Set α} (hK : IsCompact K) (g : α → β)
    (hg : ContinuousOn g K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖g x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x hx
  exact (hC x hx).trans (le_max_left C 0)

private theorem mollifiedEndpointsAdjOpMeasurable {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (v : ℝ × Phase d → ℝ)
    (hv : Measurable v) (hSmooth : ∀ t, ContDiff ℝ 2 (fun x : Phase d => v (t, x))) :
    Measurable (GKEK.adjOp U γ ε v) := by
  classical
  let J₁ := fun z : ℝ × Phase d =>
    iteratedFDeriv ℝ 1 (fun x : Phase d => v (z.1, x)) z.2
  let J₂ := fun z : ℝ × Phase d =>
    iteratedFDeriv ℝ 2 (fun x : Phase d => v (z.1, x)) z.2
  have hJ₁ : StronglyMeasurable J₁ := by
    change StronglyMeasurable (fun z : ℝ × Phase d =>
      iteratedFDeriv ℝ 1 (fun x : Phase d => v (z.1, x)) z.2)
    exact GKEK.Internal.Cauchy.lionsStronglyMeasurable_phaseSliceIteratedFDeriv
      v hv 1 (fun t => (hSmooth t).of_le (by norm_num))
  have hJ₂ : StronglyMeasurable J₂ := by
    change StronglyMeasurable (fun z : ℝ × Phase d =>
      iteratedFDeriv ℝ 2 (fun x : Phase d => v (z.1, x)) z.2)
    exact GKEK.Internal.Cauchy.lionsStronglyMeasurable_phaseSliceIteratedFDeriv
      v hv 2 hSmooth
  have hphaseP : Continuous (Phase.p : Phase d → Pos d) := by
    change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).2)
    exact continuous_snd.comp (WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d))
  have hphaseQ : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).1)
    exact continuous_fst.comp (WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d))
  have hpC : Continuous (fun z : ℝ × Phase d => z.2.p) := by
    exact hphaseP.comp continuous_snd
  have hq : Measurable (fun z : ℝ × Phase d => z.2.q) := by
    exact (hphaseQ.comp continuous_snd).measurable
  have hp : Measurable (fun z : ℝ × Phase d => z.2.p) := hpC.measurable
  have hgradU : Measurable (fun z : ℝ × Phase d => gradient U z.2.q) :=
    (TauCeti.measurable_gradient U).comp hq
  have hforceP : Measurable (fun z : ℝ × Phase d => gradient U z.2.q - γ • z.2.p) :=
    hgradU.sub (hp.const_smul γ)
  have hforce : Measurable (fun z : ℝ × Phase d => Phase.mk 0
      (gradient U z.2.q - γ • z.2.p)) := by
    have hpair : Measurable (fun z : ℝ × Phase d =>
        ((0 : Pos d), gradient U z.2.q - γ • z.2.p)) := measurable_const.prodMk hforceP
    have hmk : Continuous (fun x : Pos d × Pos d => Phase.mk x.1 x.2) := by
      change Continuous (fun x => WithLp.toLp 2 x)
      exact WithLp.prod_continuous_toLp 2 (Pos d) (Pos d)
    exact hmk.measurable.comp hpair
  have hQdir : Measurable (fun z : ℝ × Phase d => Phase.mk z.2.p 0) := by
    have hpair : Measurable (fun z : ℝ × Phase d => (z.2.p, (0 : Pos d))) :=
      hp.prodMk measurable_const
    have hmk : Continuous (fun x : Pos d × Pos d => Phase.mk x.1 x.2) := by
      change Continuous (fun x => WithLp.toLp 2 x)
      exact WithLp.prod_continuous_toLp 2 (Pos d) (Pos d)
    exact hmk.measurable.comp hpair
  have hQtuple : Measurable (fun z : ℝ × Phase d => ![Phase.mk z.2.p 0]) := by
    exact measurable_pi_iff.mpr (fun i => by fin_cases i; simpa using hQdir)
  have hPtuple : Measurable (fun z : ℝ × Phase d =>
      ![Phase.mk 0 (gradient U z.2.q - γ • z.2.p)]) := by
    exact measurable_pi_iff.mpr (fun i => by fin_cases i; simpa using hforce)
  have hJ₁Q : Measurable (fun z : ℝ × Phase d => J₁ z ![Phase.mk z.2.p 0]) := by
    exact (ContinuousEval.continuous_eval).comp_stronglyMeasurable
      (hJ₁.prodMk hQtuple.stronglyMeasurable) |>.measurable
  have hJ₁P : Measurable (fun z : ℝ × Phase d => J₁ z
      ![Phase.mk 0 (gradient U z.2.q - γ • z.2.p)]) := by
    exact (ContinuousEval.continuous_eval).comp_stronglyMeasurable
      (hJ₁.prodMk hPtuple.stronglyMeasurable) |>.measurable
  have hJ₂diag (i : Fin d) : Measurable (fun z : ℝ × Phase d =>
      J₂ z ![Phase.mk 0 (EuclideanSpace.single i 1),
        Phase.mk 0 (EuclideanSpace.single i 1)]) := by
    have hdirs : Measurable (fun _ : ℝ × Phase d =>
        ![Phase.mk 0 (EuclideanSpace.single i 1),
          Phase.mk 0 (EuclideanSpace.single i 1)]) := measurable_const
    exact (ContinuousEval.continuous_eval).comp_stronglyMeasurable
      (hJ₂.prodMk hdirs.stronglyMeasurable) |>.measurable
  have hLap : Measurable (fun z : ℝ × Phase d =>
      ∑ i : Fin d, J₂ z ![Phase.mk 0 (EuclideanSpace.single i 1),
        Phase.mk 0 (EuclideanSpace.single i 1)]) := by
    exact Finset.measurable_fun_sum Finset.univ (fun i hi => hJ₂diag i)
  have hQformula (z : ℝ × Phase d) :
      inner ℝ z.2.p (GKEK.gradQ v z) = J₁ z ![Phase.mk z.2.p 0] := by
    let g : Phase d → ℝ := fun x => v (z.1, x)
    have h := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
      g ((hSmooth z.1).of_le (by norm_num)) z.2 z.2.p 0
    simpa [J₁, g, GKEK.gradQ, iteratedFDeriv_one_apply] using h.symm
  have hPformula (z : ℝ × Phase d) :
      inner ℝ (gradient U z.2.q - γ • z.2.p) (GKEK.gradP v z) =
        J₁ z ![Phase.mk 0 (gradient U z.2.q - γ • z.2.p)] := by
    let g : Phase d → ℝ := fun x => v (z.1, x)
    have h := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
      g ((hSmooth z.1).of_le (by norm_num)) z.2 0
      (gradient U z.2.q - γ • z.2.p)
    simpa [J₁, g, GKEK.gradP, iteratedFDeriv_one_apply] using h.symm
  have hLapFormula (z : ℝ × Phase d) :
      GKEK.lapP v z = ∑ i : Fin d, J₂ z
        ![Phase.mk 0 (EuclideanSpace.single i 1),
          Phase.mk 0 (EuclideanSpace.single i 1)] := by
    simpa [J₂, GKEK.lapP] using GKEK.Internal.Cauchy.lapP_eq_sum_iteratedFDeriv
      (fun x => v (z.1, x)) (hSmooth z.1) z.2
  have hFormula (z : ℝ × Phase d) : GKEK.adjOp U γ ε v z =
      -J₁ z ![Phase.mk z.2.p 0] +
        J₁ z ![Phase.mk 0 (gradient U z.2.q - γ • z.2.p)] +
        γ * ε * ∑ i : Fin d, J₂ z
          ![Phase.mk 0 (EuclideanSpace.single i 1),
            Phase.mk 0 (EuclideanSpace.single i 1)] := by
    rw [GKEK.adjOp, hQformula, hPformula, hLapFormula]
  rw [show GKEK.adjOp U γ ε v = fun z =>
      -J₁ z ![Phase.mk z.2.p 0] +
        J₁ z ![Phase.mk 0 (gradient U z.2.q - γ • z.2.p)] +
        γ * ε * ∑ i : Fin d, J₂ z
          ![Phase.mk 0 (EuclideanSpace.single i 1),
            Phase.mk 0 (EuclideanSpace.single i 1)] from funext hFormula]
  exact hJ₁Q.neg.add hJ₁P |>.add (hLap.const_mul (γ * ε))

private theorem mollifiedEndpointsAdjOpBoundOfPhaseJets {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hLip : LocallyLipschitz U)
    (K : Set (Phase d)) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Phase d → ℝ), ContDiff ℝ 2 v → ∀ x ∈ K,
      |GKEK.adjOp U γ ε (fun z => v z.2) (0, x)| ≤
        C * (‖fderiv ℝ v x‖ + ‖iteratedFDeriv ℝ 2 v x‖) := by
  let Kq : Set (Pos d) := (fun x : Phase d => x.q) '' K
  have hphaseQ : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).1)
    exact continuous_fst.comp (WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d))
  have hphaseP : Continuous (Phase.p : Phase d → Pos d) := by
    change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).2)
    exact continuous_snd.comp (WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d))
  obtain ⟨G, hG⟩ := exists_norm_gradient_le_on_compact U Set.univ Kq isOpen_univ
    (hK.image hphaseQ) (subset_univ Kq) ((locallyLipschitzOn_univ).2 hLip)
  obtain ⟨P₀, hP₀, hP⟩ := mollifiedEndpointsCompactNormBound hK
    (fun x : Phase d => x.p) hphaseP.continuousOn
  let G₀ : ℝ := (G : ℝ)
  let C₁ : ℝ := P₀ + G₀ + |γ| * P₀
  let C₂ : ℝ := |γ * ε| * (d : ℝ)
  let C : ℝ := max C₁ C₂
  have hG₀ : 0 ≤ G₀ := G.property
  have hC₁ : 0 ≤ C₁ := by positivity [C₁]
  have hC₂ : 0 ≤ C₂ := by positivity [C₂]
  refine ⟨C, le_max_of_le_left hC₁, ?_⟩
  intro v hv x hx
  have hgrad : ‖gradient U x.q‖ ≤ G₀ := by
    exact_mod_cast hG x.q ⟨x, hx, rfl⟩
  have hp : ‖x.p‖ ≤ P₀ := hP x hx
  have hforce : ‖gradient U x.q - γ • x.p‖ ≤ G₀ + |γ| * P₀ := by
    calc
      ‖gradient U x.q - γ • x.p‖ ≤ ‖gradient U x.q‖ + ‖γ • x.p‖ := norm_sub_le _ _
      _ ≤ G₀ + |γ| * P₀ := by
        rw [norm_smul]
        exact add_le_add hgrad (mul_le_mul_of_nonneg_left hp (abs_nonneg γ))
  have hderivQ :
      fderiv ℝ v x (Phase.mk x.p 0) =
        inner ℝ x.p (GKEK.gradQ (fun z => v z.2) (0, x)) := by
    rw [GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
      v (hv.of_le (by norm_num)) x x.p 0]
    simp
  have hderivP :
      fderiv ℝ v x (Phase.mk 0 (gradient U x.q - γ • x.p)) =
        inner ℝ (gradient U x.q - γ • x.p)
          (GKEK.gradP (fun z => v z.2) (0, x)) := by
    rw [GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
      v (hv.of_le (by norm_num)) x 0 (gradient U x.q - γ • x.p)]
    simp
  have hlap := GKEK.Internal.Cauchy.lapP_eq_sum_iteratedFDeriv v hv x
  have hfirst : |fderiv ℝ v x (Phase.mk x.p 0)| ≤ ‖fderiv ℝ v x‖ * P₀ := by
    calc
      |fderiv ℝ v x (Phase.mk x.p 0)| =
          ‖fderiv ℝ v x (Phase.mk x.p 0)‖ := by rw [Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ v x‖ * ‖Phase.mk x.p 0‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ v x‖ * ‖x.p‖ := by simp [Phase.mk]
      _ ≤ ‖fderiv ℝ v x‖ * P₀ := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
  have hsecond :
      |fderiv ℝ v x (Phase.mk 0 (gradient U x.q - γ • x.p))| ≤
        ‖fderiv ℝ v x‖ * (G₀ + |γ| * P₀) := by
    calc
      |fderiv ℝ v x (Phase.mk 0 (gradient U x.q - γ • x.p))| =
          ‖fderiv ℝ v x (Phase.mk 0 (gradient U x.q - γ • x.p))‖ := by
            rw [Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ v x‖ *
          ‖Phase.mk 0 (gradient U x.q - γ • x.p)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ v x‖ * ‖gradient U x.q - γ • x.p‖ := by simp [Phase.mk]
      _ ≤ ‖fderiv ℝ v x‖ * (G₀ + |γ| * P₀) :=
          mul_le_mul_of_nonneg_left hforce (norm_nonneg _)
  have hdiag (i : Fin d) :
      |iteratedFDeriv ℝ 2 v x
          ![Phase.mk 0 (EuclideanSpace.single i 1),
            Phase.mk 0 (EuclideanSpace.single i 1)]| ≤
        ‖iteratedFDeriv ℝ 2 v x‖ := by
    rw [← Real.norm_eq_abs]
    calc
      ‖iteratedFDeriv ℝ 2 v x ![Phase.mk 0 (EuclideanSpace.single i 1),
          Phase.mk 0 (EuclideanSpace.single i 1)]‖ ≤
        ‖iteratedFDeriv ℝ 2 v x‖ *
          ∏ j : Fin 2, ‖![Phase.mk 0 (EuclideanSpace.single i 1),
            Phase.mk 0 (EuclideanSpace.single i 1)] j‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 2 v x‖ := by simp [Phase.mk]
  have hlapBound :
      |GKEK.lapP (fun z => v z.2) (0, x)| ≤ (d : ℝ) * ‖iteratedFDeriv ℝ 2 v x‖ := by
    rw [hlap]
    calc
      |∑ i : Fin d, iteratedFDeriv ℝ 2 v x
          ![Phase.mk 0 (EuclideanSpace.single i 1),
            Phase.mk 0 (EuclideanSpace.single i 1)]|
          ≤ ∑ i : Fin d, |iteratedFDeriv ℝ 2 v x
            ![Phase.mk 0 (EuclideanSpace.single i 1),
              Phase.mk 0 (EuclideanSpace.single i 1)]| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, ‖iteratedFDeriv ℝ 2 v x‖ := by
        apply Finset.sum_le_sum
        intro i hi
        exact hdiag i
      _ = (d : ℝ) * ‖iteratedFDeriv ℝ 2 v x‖ := by simp
  have hfirstsecond :
      |-fderiv ℝ v x (Phase.mk x.p 0) +
        fderiv ℝ v x (Phase.mk 0 (gradient U x.q - γ • x.p))| ≤
        C * ‖fderiv ℝ v x‖ := by
    have hcoeff : P₀ + (G₀ + |γ| * P₀) = C₁ := by dsimp [C₁]; ring
    calc
      |-fderiv ℝ v x (Phase.mk x.p 0) +
          fderiv ℝ v x (Phase.mk 0 (gradient U x.q - γ • x.p))|
          ≤ |fderiv ℝ v x (Phase.mk x.p 0)| +
            |fderiv ℝ v x (Phase.mk 0 (gradient U x.q - γ • x.p))| := by
              calc
                _ ≤ |-fderiv ℝ v x (Phase.mk x.p 0)| +
                    |fderiv ℝ v x (Phase.mk 0 (gradient U x.q - γ • x.p))| :=
                      abs_add_le _ _
                _ = _ := by rw [abs_neg]
      _ ≤ ‖fderiv ℝ v x‖ * P₀ +
          ‖fderiv ℝ v x‖ * (G₀ + |γ| * P₀) := add_le_add hfirst hsecond
      _ = C₁ * ‖fderiv ℝ v x‖ := by
        calc
          _ = ‖fderiv ℝ v x‖ * (P₀ + (G₀ + |γ| * P₀)) := by ring
          _ = C₁ * ‖fderiv ℝ v x‖ := by rw [hcoeff]; ring
      _ ≤ C * ‖fderiv ℝ v x‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have hlap' : |γ * ε * GKEK.lapP (fun z => v z.2) (0, x)| ≤
      C * ‖iteratedFDeriv ℝ 2 v x‖ := by
    calc
      |γ * ε * GKEK.lapP (fun z => v z.2) (0, x)| =
          |γ * ε| * |GKEK.lapP (fun z => v z.2) (0, x)| := abs_mul _ _
      _ ≤ |γ * ε| * ((d : ℝ) * ‖iteratedFDeriv ℝ 2 v x‖) :=
          mul_le_mul_of_nonneg_left hlapBound (abs_nonneg _)
      _ = C₂ * ‖iteratedFDeriv ℝ 2 v x‖ := by ring
      _ ≤ C * ‖iteratedFDeriv ℝ 2 v x‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  have hformula : GKEK.adjOp U γ ε (fun z => v z.2) (0, x) =
      -fderiv ℝ v x (Phase.mk x.p 0) +
        fderiv ℝ v x (Phase.mk 0 (gradient U x.q - γ • x.p)) +
        γ * ε * GKEK.lapP (fun z => v z.2) (0, x) := by
    rw [GKEK.adjOp, ← hderivQ, ← hderivP]
  rw [hformula]
  calc
    |-fderiv ℝ v x (Phase.mk x.p 0) +
        fderiv ℝ v x (Phase.mk 0 (gradient U x.q - γ • x.p)) +
        γ * ε * GKEK.lapP (fun z => v z.2) (0, x)|
        ≤ |-fderiv ℝ v x (Phase.mk x.p 0) +
            fderiv ℝ v x (Phase.mk 0 (gradient U x.q - γ • x.p))| +
            |γ * ε * GKEK.lapP (fun z => v z.2) (0, x)| := abs_add_le _ _
    _ ≤ C * ‖fderiv ℝ v x‖ + C * ‖iteratedFDeriv ℝ 2 v x‖ :=
      add_le_add hfirstsecond hlap'
    _ = C * (‖fderiv ℝ v x‖ + ‖iteratedFDeriv ℝ 2 v x‖) := by ring

/-- The mollified endpoints step in the proof of Lemma (ca:lem:pde-kinetic-evolution); the spatial
Lebesgue pairing of a smooth compact spacetime test agrees with the selected kinetic operator. -/
theorem mollifiedEndpointsSpatialPairing {d : ℕ}
    (U : Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (direction : GKEK.KineticOperatorDirection)
    (K : Set (Phase d)) (hK : IsCompact K) (v : ℝ × Phase d → ℝ)
    (hv : Measurable v)
    (hvmem : MemLp v 2 (volume.restrict (Ioo 0 T ×ˢ K)))
    (hvsmooth : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x : Phase d => v (t,x)))
    (hjets : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ x ∈ K, ‖fderiv ℝ (fun y => v (t,y)) x‖ +
        ‖iteratedFDeriv ℝ 2 (fun y => v (t,y)) x‖ ≤ C)
    (ψ : ℝ × Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hs : tsupport ψ ⊆ Ioo 0 T ×ˢ K) :
    IntegrableOn (fun z => v z * (-GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ z))
      (Ioo 0 T ×ˢ K) (volume.prod volume) ∧
      (∫ z in Ioo 0 T ×ˢ K,
        v z * (-GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ z)
          ∂(volume.prod volume)) =
      -(∫ z in Ioo 0 T ×ˢ K,
        (if direction = .forward then GKEK.generator U γ ε v z
          else GKEK.adjOp U γ ε v z) * ψ z ∂(volume.prod volume)) := by
  classical
  let I : Set ℝ := Ioo 0 T
  let R : Set (ℝ × Phase d) := I ×ˢ K
  let μI : Measure ℝ := volume.restrict I
  let μK : Measure (Phase d) := volume.restrict K
  let μ : Measure (ℝ × Phase d) := μI.prod μK
  let S : ℝ × Phase d → ℝ := GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ
  let vExt : ℝ × Phase d → ℝ := fun z => if z.1 ∈ I then v z else 0
  have hImeas : MeasurableSet I := measurableSet_Ioo
  have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
  have hprojUniv : GKEK.projQ (Set.univ : Set (Phase d)) = Set.univ := by
    ext q
    constructor
    · intro _
      trivial
    · intro _
      exact ⟨Phase.mk q 0, by simp [GKEK.Phase.q, GKEK.Phase.mk]⟩
  have hLipProj : LocallyLipschitzOn (GKEK.projQ (Set.univ : Set (Phase d))) U := by
    rw [hprojUniv]
    exact (locallyLipschitzOn_univ).2 hLip
  have hμIfinite : IsFiniteMeasure μI :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hμKfinite : IsFiniteMeasure μK :=
    isFiniteMeasure_restrict.2 hK.measure_ne_top
  set_option linter.style.haveILetI false in
  haveI instCauchySpatialPairingFiniteTime : IsFiniteMeasure μI := hμIfinite
  set_option linter.style.haveILetI false in
  haveI instCauchySpatialPairingFinitePhase : IsFiniteMeasure μK := hμKfinite
  set_option linter.style.haveILetI false in
  haveI instCauchySpatialPairingFiniteProduct : IsFiniteMeasure μ := inferInstance
  have hμeq : μ = (volume : Measure (ℝ × Phase d)).restrict R := by
    simp [μ, μI, μK, R, I, Measure.volume_eq_prod, Measure.prod_restrict]
  have hvmem' : MemLp v 2 μ := by
    rw [hμeq]
    simpa [R, I] using hvmem
  have hvint : Integrable v μ :=
    @MeasureTheory.MemLp.integrable (ℝ × Phase d) ℝ _ _ inferInstance inferInstance
      2 (by norm_num) v instCauchySpatialPairingFiniteProduct hvmem'
  have hdata := GKEK.Internal.Cauchy.parabolicLebesgueTestOperators_compactData
    U γ ε hγ hε direction Set.univ isOpen_univ hLipProj ψ hψ (by simp)
  rcases hdata with ⟨hSstrong, _, hSsupport, _, ⟨Bψadj, hBψadj⟩⟩
  have hψbound : ∃ B : ℝ, 0 ≤ B ∧ ∀ z, ‖ψ z‖ ≤ B := by
    obtain ⟨B, hB0, hB⟩ := mollifiedEndpointsCompactNormBound hψ.2.isCompact ψ
      hψ.1.continuous.continuousOn
    refine ⟨B, hB0, ?_⟩
    intro z
    by_cases hz : z ∈ tsupport ψ
    · exact hB z hz
    · have hzero : ψ z = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        exact hz
      simp [hzero, hB0]
  obtain ⟨Bψ, hBψ0, hBψ⟩ := hψbound
  have hSbound : ∀ z, ‖S z‖ ≤ max Bψadj 0 := by
    intro z
    exact (hBψadj z).1.trans (le_max_left _ _)
  have hSzero (t : ℝ) (ht : t ∈ I) (x : Phase d) (hx : x ∉ K) :
      S (t,x) = 0 := by
    have hnot : (t,x) ∉ tsupport S := by
      intro hsx
      exact hx (by simpa using (hs (hSsupport hsx)).2)
    exact image_eq_zero_of_notMem_tsupport hnot
  have hSstrongμ : AEStronglyMeasurable (-S) μ := by
    rw [hμeq]
    exact hSstrong.neg.aestronglyMeasurable.restrict
  have hLeftInt : Integrable (fun z : ℝ × Phase d => v z * (-S z)) μ := by
    exact hvint.mul_bdd hSstrongμ (c := max Bψadj 0) (by
      filter_upwards [] with z
      change ‖-(S z)‖ ≤ _
      rw [norm_neg]
      exact hSbound z)
  have hvExtMeas : Measurable vExt := by
    have htime : MeasurableSet {z : ℝ × Phase d | z.1 ∈ I} :=
      hImeas.preimage measurable_fst
    exact Measurable.ite htime hv measurable_const
  have hvExtSmoothInf (t : ℝ) : ContDiff ℝ ∞ (fun x : Phase d => vExt (t,x)) := by
    by_cases ht : t ∈ I
    · have ht' : t ∈ Ioo (0 : ℝ) T := by simpa [I] using ht
      have hslice : (fun x : Phase d => vExt (t,x)) = fun x => v (t,x) := by
        funext x
        simp [vExt, ht]
      rw [hslice]
      exact hvsmooth t ht'
    · have hzero : (fun x : Phase d => vExt (t,x)) = fun _ => (0 : ℝ) := by
        funext x
        simp [vExt, ht]
      rw [hzero]
      exact contDiff_const
  have hvExtSmooth (t : ℝ) : ContDiff ℝ 2 (fun x : Phase d => vExt (t,x)) := by
    exact (hvExtSmoothInf t).of_le (by simp)
  have hGenMeas := GKEK.Internal.Cauchy.lionsGenerator_measurable_of_phaseSliceContDiff
    U γ ε hγ hε hLip vExt hvExtMeas hvExtSmooth
  have hAdjMeas := mollifiedEndpointsAdjOpMeasurable U γ ε vExt hvExtMeas hvExtSmooth
  let opExt : ℝ × Phase d → ℝ := fun z =>
    if direction = .forward then GKEK.generator U γ ε vExt z
      else GKEK.adjOp U γ ε vExt z
  have hopExtMeas : Measurable opExt := by
    by_cases hdir : direction = .forward
    · simpa [opExt, hdir] using hGenMeas
    · simpa [opExt, hdir] using hAdjMeas
  obtain ⟨Cjets, hCjets0, hCjets⟩ := hjets
  obtain ⟨Cgen, hCgen0, hCgen⟩ :=
    GKEK.Internal.Cauchy.lionsGenerator_bound_of_phaseJets U γ ε hγ hε hLip K hK
  obtain ⟨Cadj, hCadj0, hCadj⟩ :=
    mollifiedEndpointsAdjOpBoundOfPhaseJets U γ ε hLip K hK
  let Cop : ℝ := max Cgen Cadj
  have hCop0 : 0 ≤ Cop := le_max_of_le_left hCgen0
  let jetsBound : ℝ × Phase d → ℝ := fun z =>
    ‖fderiv ℝ (fun y => vExt (z.1,y)) z.2‖ +
      ‖iteratedFDeriv ℝ 2 (fun y => vExt (z.1,y)) z.2‖
  let J₁ := fun z : ℝ × Phase d =>
    iteratedFDeriv ℝ 1 (fun y => vExt (z.1,y)) z.2
  let J₂ := fun z : ℝ × Phase d =>
    iteratedFDeriv ℝ 2 (fun y => vExt (z.1,y)) z.2
  have hJ₁ : StronglyMeasurable J₁ := by
    change StronglyMeasurable (fun z : ℝ × Phase d =>
      iteratedFDeriv ℝ 1 (fun y => vExt (z.1,y)) z.2)
    exact GKEK.Internal.Cauchy.lionsStronglyMeasurable_phaseSliceIteratedFDeriv
      vExt hvExtMeas 1 (fun t => (hvExtSmooth t).of_le (by norm_num))
  have hJ₂ : StronglyMeasurable J₂ := by
    change StronglyMeasurable (fun z : ℝ × Phase d =>
      iteratedFDeriv ℝ 2 (fun y => vExt (z.1,y)) z.2)
    exact GKEK.Internal.Cauchy.lionsStronglyMeasurable_phaseSliceIteratedFDeriv
      vExt hvExtMeas 2 hvExtSmooth
  have hJ₁norm : Measurable (fun z => ‖J₁ z‖) := hJ₁.norm.measurable
  have hJ₂norm : Measurable (fun z => ‖J₂ z‖) := hJ₂.norm.measurable
  have hjetMeas : Measurable jetsBound := by
    have hnorm1 (z : ℝ × Phase d) :
        ‖J₁ z‖ = ‖fderiv ℝ (fun y => vExt (z.1,y)) z.2‖ := by
      simp [J₁]
    have hsum := hJ₁norm.add hJ₂norm
    have hrepr : jetsBound = fun z => ‖J₁ z‖ + ‖J₂ z‖ := by
      funext z
      simp [jetsBound, J₁, J₂, hnorm1 z]
    rw [hrepr]
    exact hsum
  have htimePhaseSnd : Measurable (Prod.snd : ℝ × Phase d → Phase d) := measurable_snd
  have hjetGoodMeas : MeasurableSet {z : ℝ × Phase d | z.2 ∈ K → jetsBound z ≤ Cjets} := by
    have hEq : {z : ℝ × Phase d | z.2 ∈ K → jetsBound z ≤ Cjets} =
        (Prod.snd ⁻¹' K)ᶜ ∪ jetsBound ⁻¹' Set.Iic Cjets := by
      ext z
      by_cases hz : z.2 ∈ K <;> simp [hz]
    rw [hEq]
    exact (hKmeas.preimage htimePhaseSnd).compl.union (hjetMeas measurableSet_Iic)
  have hjetGood : ∀ᵐ z ∂μ, z.2 ∈ K → jetsBound z ≤ Cjets := by
    rw [Measure.ae_prod_iff_ae_ae hjetGoodMeas]
    filter_upwards [hCjets, ae_restrict_mem hImeas] with t ht htime
    filter_upwards [ae_restrict_mem hKmeas] with x hx
    intro _
    have htime' : t ∈ Ioo (0 : ℝ) T := by simpa [I] using htime
    have hslice : (fun y => vExt (t,y)) = fun y => v (t,y) := by
      funext y
      simp [vExt, htime]
    simpa [jetsBound, J₁, J₂, hslice, iteratedFDeriv_one_apply] using ht x hx
  have hμR : ∀ᵐ z ∂μ, z ∈ R := by
    rw [hμeq]
    exact ae_restrict_mem (hImeas.prod hKmeas)
  have hopBound : ∀ᵐ z ∂μ, z.2 ∈ K → |opExt z| ≤ Cop * jetsBound z := by
    filter_upwards [hjetGood, hμR] with z hz hzR
    intro hxK
    have ht : z.1 ∈ I := hzR.1
    have htime' : z.1 ∈ Ioo (0 : ℝ) T := by simpa [I] using ht
    have hslice : (fun y => vExt (z.1,y)) = fun y => v (z.1,y) := by
      funext y
      simp [vExt, ht]
    have hjetsz :
        ‖fderiv ℝ (fun y => vExt (z.1,y)) z.2‖ +
          ‖iteratedFDeriv ℝ 2 (fun y => vExt (z.1,y)) z.2‖ ≤ Cjets := by
      simpa [jetsBound, J₁, J₂, hslice, iteratedFDeriv_one_apply] using hz hxK
    by_cases hdir : direction = .forward
    · have hmax : Cgen * jetsBound z ≤ Cop * jetsBound z :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have hpoint := hCgen (fun y => vExt (z.1,y))
        ((hvExtSmooth z.1).of_le (by norm_num)) z.2 hxK
      have hGenSlice : GKEK.generator U γ ε
          (fun w : ℝ × Phase d => vExt (z.1,w.2)) (0,z.2) =
          GKEK.generator U γ ε vExt z := by
        simp [GKEK.generator, GKEK.gradQ, GKEK.gradP, GKEK.lapP]
      have hpoint' : |GKEK.generator U γ ε vExt z| ≤ Cgen * jetsBound z := by
        rw [← hGenSlice]
        simpa [jetsBound, hslice] using hpoint
      calc
        |opExt z| = |GKEK.generator U γ ε vExt z| := by simp [opExt, hdir]
        _ ≤ Cgen * jetsBound z := hpoint'
        _ ≤ Cop * jetsBound z := hmax
    · have hmax : Cadj * jetsBound z ≤ Cop * jetsBound z :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      have hpoint := hCadj (fun y => vExt (z.1,y))
        ((hvExtSmooth z.1).of_le (by norm_num)) z.2 hxK
      have hAdjSlice : GKEK.adjOp U γ ε
          (fun w : ℝ × Phase d => vExt (z.1,w.2)) (0,z.2) =
          GKEK.adjOp U γ ε vExt z := by
        simp [GKEK.adjOp, GKEK.gradQ, GKEK.gradP, GKEK.lapP]
      have hpoint' : |GKEK.adjOp U γ ε vExt z| ≤ Cadj * jetsBound z := by
        rw [← hAdjSlice]
        simpa [jetsBound, hslice] using hpoint
      calc
        |opExt z| = |GKEK.adjOp U γ ε vExt z| := by simp [opExt, hdir]
        _ ≤ Cadj * jetsBound z := hpoint'
        _ ≤ Cop * jetsBound z := hmax
  have hopψMeas : AEStronglyMeasurable (fun z => opExt z * ψ z) μ :=
    (hopExtMeas.mul hψ.1.continuous.measurable).aestronglyMeasurable
  have hopψBound : ∀ᵐ z ∂μ, ‖opExt z * ψ z‖ ≤ Cop * Cjets * Bψ := by
    filter_upwards [hopBound, hjetGood, hμR] with z hz hjet hzR
    have hxK : z.2 ∈ K := hzR.2
    have hjetsz := hz hxK
    have hψz := hBψ z
    calc
      ‖opExt z * ψ z‖ = |opExt z| * ‖ψ z‖ := by
        rw [norm_mul, Real.norm_eq_abs]
      _ ≤ (Cop * jetsBound z) * Bψ := mul_le_mul hjetsz hψz
        (abs_nonneg _) (by positivity)
      _ ≤ Cop * Cjets * Bψ := by
        have hboundz : jetsBound z ≤ Cjets := hjet hxK
        have h₁ : Cop * jetsBound z ≤ Cop * Cjets :=
          mul_le_mul_of_nonneg_left hboundz hCop0
        exact mul_le_mul_of_nonneg_right h₁ hBψ0
  have hopψMem : MemLp (fun z => opExt z * ψ z) ⊤ μ :=
    MemLp.of_bound hopψMeas (Cop * Cjets * Bψ) hopψBound
  have hopψInt : Integrable (fun z => opExt z * ψ z) μ :=
    @MeasureTheory.MemLp.integrable (ℝ × Phase d) ℝ _ _ inferInstance inferInstance
      ⊤ (by simp) (fun z => opExt z * ψ z) instCauchySpatialPairingFiniteProduct hopψMem
  have hsliceSupport (t : ℝ) (ht : t ∈ I) :
      GKEK.IsPhaseTest (fun x => ψ (t,x)) := by
    have hzero (x : Phase d) (hx : x ∉ K) : ψ (t,x) = 0 := by
      have hnot : (t,x) ∉ tsupport ψ := by
        intro hts
        exact hx (by simpa using (hs hts).2)
      apply image_eq_zero_of_notMem_tsupport
      exact hnot
    have hts : tsupport (fun x => ψ (t,x)) ⊆ K :=
      mollifiedEndpointsSupportOfZeroOutside _ K hK.isClosed hzero
    refine ⟨?_, ?_⟩
    · have hmap : ContDiff ℝ ∞ (fun x : Phase d => (t,x)) := by fun_prop
      exact hψ.1.comp hmap
    · exact hK.of_isClosed_subset (isClosed_tsupport (f := fun x => ψ (t,x))) hts
  have hslicePair (t : ℝ) (ht : t ∈ I) :
      (∫ x, v (t,x) * (-S (t,x)) ∂volume) =
        -(∫ x, opExt (t,x) * ψ (t,x) ∂volume) := by
    let ψt : Phase d → ℝ := fun x => ψ (t,x)
    have hψt := hsliceSupport t ht
    have hp := GKEK.Internal.Cauchy.phaseLebesgueAdjoint_pairing_of_contDiffOn
      U γ ε hγ hε direction Set.univ isOpen_univ
      hLipProj (fun x => vExt (t,x)) (hvExtSmoothInf t).contDiffOn ψt hψt (by simp)
    have hleftTrim :
        (∫ x, v (t,x) * (-S (t,x)) ∂volume) =
          ∫ x, v (t,x) * (-S (t,x)) ∂volume := rfl
    have hSslice (x : Phase d) : S (t,x) =
        GKEK.phaseLebesgueAdjointFor direction U γ ε ψt x := by
      rfl
    have hOpSlice (x : Phase d) :
        (if direction = .forward then
          GKEK.generator U γ ε (fun z => vExt (t,z.2)) (0,x)
        else GKEK.adjOp U γ ε (fun z => vExt (t,z.2)) (0,x)) = opExt (t,x) := by
      rfl
    have hpair := hp
    have hpair' :
        (∫ x, vExt (t,x) *
          (-GKEK.phaseLebesgueAdjointFor direction U γ ε ψt x) ∂volume) =
          -(∫ x, ψt x * (if direction = .forward then
            GKEK.generator U γ ε (fun z => vExt (t,z.2)) (0,x)
          else GKEK.adjOp U γ ε (fun z => vExt (t,z.2)) (0,x)) ∂volume) := by
      simpa [GKEK.OrdinaryPhaseTestPairing, ψt] using hpair
    have hleft :
        (∫ x, v (t,x) * (-S (t,x)) ∂volume) =
          ∫ x, vExt (t,x) *
            (-GKEK.phaseLebesgueAdjointFor direction U γ ε ψt x) ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [hSslice x]
      simp [vExt, ht]
    have hright :
        (∫ x, opExt (t,x) * ψ (t,x) ∂volume) =
          ∫ x, (if direction = .forward then
            GKEK.generator U γ ε (fun z => vExt (t,z.2)) (0,x)
          else GKEK.adjOp U γ ε (fun z => vExt (t,z.2)) (0,x)) * ψt x ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [hOpSlice]
    calc
      _ = ∫ x, vExt (t,x) *
          (-GKEK.phaseLebesgueAdjointFor direction U γ ε ψt x) ∂volume := hleft
      _ = -(∫ x, ψt x *
          (if direction = .forward then
            GKEK.generator U γ ε (fun z => vExt (t,z.2)) (0,x)
          else GKEK.adjOp U γ ε (fun z => vExt (t,z.2)) (0,x)) ∂volume) := by
            exact hpair'
      _ = -(∫ x, opExt (t,x) * ψ (t,x) ∂volume) := by
            rw [hright]
            congr 1
            apply integral_congr_ae
            filter_upwards [] with x
            ring
  have hinnerEq : ∀ᵐ t ∂μI,
      (∫ x, v (t,x) * (-S (t,x)) ∂μK) =
        -(∫ x, opExt (t,x) * ψ (t,x) ∂μK) := by
    filter_upwards [ae_restrict_mem hImeas] with t ht
    have hpair := hslicePair t ht
    have hleftRestrict :
        (∫ x, v (t,x) * (-S (t,x)) ∂μK) =
          ∫ x, v (t,x) * (-S (t,x)) ∂volume := by
      change (∫ x in K, v (t,x) * (-S (t,x)) ∂volume) = _
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [hSzero t ht x hx]
      simp
    have hrightRestrict :
        (∫ x, opExt (t,x) * ψ (t,x) ∂μK) =
          ∫ x, opExt (t,x) * ψ (t,x) ∂volume := by
      change (∫ x in K, opExt (t,x) * ψ (t,x) ∂volume) = _
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hψzero : ψ (t,x) = 0 := by
        have hnot : (t,x) ∉ tsupport ψ := by
          intro hts
          exact hx (by simpa using (hs hts).2)
        exact image_eq_zero_of_notMem_tsupport hnot
      simp [hψzero]
    rw [← hleftRestrict, ← hrightRestrict] at hpair
    exact hpair
  have hμintegralEq :
      (∫ z, v z * (-S z) ∂μ) = -(∫ z, opExt z * ψ z ∂μ) := by
    calc
      (∫ z, v z * (-S z) ∂μ) =
          ∫ t, (∫ x, v (t,x) * (-S (t,x)) ∂μK) ∂μI :=
            integral_prod _ hLeftInt
      _ = -(∫ t, (∫ x, opExt (t,x) * ψ (t,x) ∂μK) ∂μI) := by
            rw [← integral_neg]
            exact integral_congr_ae hinnerEq
      _ = -(∫ z, opExt z * ψ z ∂μ) := by
            congr 1
            exact (integral_prod _ hopψInt).symm
  have htargetOpAE : ∀ᵐ z ∂μ,
      (if direction = .forward then GKEK.generator U γ ε v z
        else GKEK.adjOp U γ ε v z) * ψ z = opExt z * ψ z := by
    filter_upwards [hμR] with z hz
    have htime : z.1 ∈ I := hz.1
    have hslice : (fun y => vExt (z.1,y)) = fun y => v (z.1,y) := by
      funext y
      change (if z.1 ∈ I then v (z.1,y) else 0) = v (z.1,y)
      simp [htime]
    have hsliceQ : (fun q : Pos d => v (z.1, Phase.mk q z.2.p)) =
        fun q => vExt (z.1, Phase.mk q z.2.p) := by
      funext q
      exact (congrFun hslice (Phase.mk q z.2.p)).symm
    have hsliceP : (fun p : Pos d => v (z.1, Phase.mk z.2.q p)) =
        fun p => vExt (z.1, Phase.mk z.2.q p) := by
      funext p
      exact (congrFun hslice (Phase.mk z.2.q p)).symm
    by_cases hdir : direction = .forward
    · simp [opExt, hdir, GKEK.generator, GKEK.gradQ, GKEK.gradP, GKEK.lapP,
        hsliceQ, hsliceP]
    · simp [opExt, hdir, GKEK.adjOp, GKEK.gradQ, GKEK.gradP, GKEK.lapP,
        hsliceQ, hsliceP]
  have htargetOpAERev : ∀ᵐ z ∂μ,
      opExt z * ψ z =
        (if direction = .forward then GKEK.generator U γ ε v z
          else GKEK.adjOp U γ ε v z) * ψ z := by
    filter_upwards [htargetOpAE] with z hz
    exact hz.symm
  have htargetInt : Integrable (fun z =>
      (if direction = .forward then GKEK.generator U γ ε v z
        else GKEK.adjOp U γ ε v z) * ψ z) μ :=
    hopψInt.congr htargetOpAERev
  have hleftOn : IntegrableOn (fun z => v z * (-S z)) R
      (volume.prod volume) := by
    change Integrable (fun z => v z * (-S z))
      ((volume : Measure (ℝ × Phase d)).restrict R)
    rw [← hμeq]
    exact hLeftInt
  have hfinal :
      (∫ z in R, v z * (-S z) ∂(volume.prod volume)) =
        -(∫ z in R,
          (if direction = .forward then GKEK.generator U γ ε v z
            else GKEK.adjOp U γ ε v z) * ψ z ∂(volume.prod volume)) := by
    have hL : (∫ z in R, v z * (-S z) ∂(volume.prod volume)) =
        ∫ z, v z * (-S z) ∂μ := by
      change (∫ z, v z * (-S z) ∂((volume : Measure (ℝ × Phase d)).restrict R)) = _
      rw [hμeq]
    have hR : (∫ z in R,
        (if direction = .forward then GKEK.generator U γ ε v z
          else GKEK.adjOp U γ ε v z) * ψ z ∂(volume.prod volume)) =
        ∫ z, (if direction = .forward then GKEK.generator U γ ε v z
          else GKEK.adjOp U γ ε v z) * ψ z ∂μ := by
      change (∫ z, (if direction = .forward then GKEK.generator U γ ε v z
          else GKEK.adjOp U γ ε v z) * ψ z ∂((volume : Measure (ℝ × Phase d)).restrict R)) = _
      rw [hμeq]
    rw [hL, hR, integral_congr_ae htargetOpAE]
    exact hμintegralEq
  have hleftFinal : IntegrableOn (fun z => v z *
      (-GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ z)) R
      (volume.prod volume) := by
    simpa [S] using hleftOn
  exact ⟨by simpa [R, I] using hleftFinal, by simpa [R, I, S] using hfinal⟩

end GKEK.Internal.Cauchy

end
