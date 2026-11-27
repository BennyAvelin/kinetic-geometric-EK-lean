/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs
import GeometricKineticEK.Helper.Capacity.CaLemKineticSoft
import GeometricKineticEK.Helper.Capacity.CaEqPdeLiftingSelection
import GeometricKineticEK.Helper.Capacity.CaLemKineticWeakCapacityFullPenaltyCauchy
import GeometricKineticEK.Helper.Capacity.CaLemKineticWeakCapacitySplitLiftingSource
import GeometricKineticEK.Helper.Cauchy.CaEqKineticDivergenceFiniteWeight
import GeometricKineticEK.Helper.Wells.ItemCauchyExistenceGlobalEvolution
import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseFDeriv
import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseHessian

/-! # Selected finite-penalty family for kinetic weak capacity -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Manifold

namespace GKEK.Internal.Capacity

private theorem kineticSelectedFamilyClosed {d : ℕ}
    (A : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D}) :
    IsClosed A.1 := by
  rcases A.2 with ⟨Ω, _, hAeq⟩
  rw [hAeq]
  exact isClosed_closure

private theorem kineticSelectedFamilyCompact {d : ℕ}
    (A : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D}) :
    IsCompact A.1 := by
  rcases A.2 with ⟨Ω, hΩ, hAeq⟩
  rw [hAeq]
  exact hΩ.1.isCompact_closure

/-- The boundary lifting of the smooth separation of disjoint compact sets, with its `[0,1]` bound.
-/
private theorem kineticSelectedFamilyLifting {d : ℕ}
    (A B : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) :
    ∃ f : GKEK.Phase d → ℝ, IsKineticBoundaryLifting A.1 B.1 f ∧
      ∀ x, 0 ≤ f x ∧ f x ≤ 1 := by
  have hAclosed := kineticSelectedFamilyClosed A
  have hBclosed := kineticSelectedFamilyClosed B
  have hAcompact := kineticSelectedFamilyCompact A
  have hBcompact := kineticSelectedFamilyCompact B
  have hABc : A.1 ⊆ B.1ᶜ := by
    intro x hxA hxB
    exact (Set.disjoint_left.mp hAB) hxA hxB
  obtain ⟨L, hLcompact, hLclosed, hAL, hLBc⟩ :=
    exists_compact_closed_between hAcompact hBclosed.isOpen_compl hABc
  obtain ⟨g, hgOne, hgZero, hgRange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior
      (I := 𝓘(ℝ, GKEK.Phase d)) (M := GKEK.Phase d)
      (n := (⊤ : ℕ∞)) hAclosed hAL
  let f : GKEK.Phase d → ℝ := g
  have hfContDiff : ContDiff ℝ ∞ f := by
    change ContDiff ℝ ∞ (g : GKEK.Phase d → ℝ)
    exact ContMDiff.contDiff g.contMDiff
  have hfSupport : Function.support f ⊆ L := by
    intro x hx
    by_contra hxL
    exact hx (by simpa [f] using hgZero x hxL)
  have hfCompact : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact hLcompact hfSupport
  let OA : Set (GKEK.Phase d) := interior {x | f x = 1}
  let OB : Set (GKEK.Phase d) := Lᶜ
  have hgOne' : {x | f x = 1} ∈ nhdsSet A.1 := by
    change {x | g x = 1} ∈ nhdsSet A.1
    exact hgOne
  have hAneighborhood : A.1 ⊆ OA := by
    intro x hxA
    rw [mem_interior_iff_mem_nhds]
    exact (mem_nhdsSet_iff_forall.mp hgOne') x hxA
  have hBneighborhood : B.1 ⊆ OB := by
    intro x hxB hxL
    exact hLBc hxL hxB
  have hdisj : Disjoint OA OB := by
    apply Set.disjoint_left.mpr
    intro x hxOA hxOB
    have hone : f x = 1 := interior_subset hxOA
    have hzero : f x = 0 := by
      simpa [OB] using hgZero x hxOB
    linarith
  refine ⟨f, ⟨⟨hfContDiff, hfCompact⟩, OA, OB, isOpen_interior,
    hLclosed.isOpen_compl, hAneighborhood, hBneighborhood, hdisj, ?_, ?_⟩, ?_⟩
  · intro x hx
    exact interior_subset hx
  · intro x hx
    exact hgZero x hx
  · intro x
    exact hgRange x


private theorem kineticSelectedFamilyNormLe {E : Type*} [NormedAddCommGroup E]
    (v : E) (c : ℝ) (hc : 0 ≤ c) (h : ‖v‖ ^ 2 ≤ c * ‖v‖) : ‖v‖ ≤ c := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hpos : 0 < ‖v‖ := lt_of_le_of_lt hc hlt
  nlinarith

private theorem kineticSelectedFamilyPhaseMkNorm {d : ℕ} (q p : GKEK.Pos d) :
    ‖GKEK.Phase.mk q p‖ = Real.sqrt (‖q‖ ^ 2 + ‖p‖ ^ 2) := by
  change ‖WithLp.toLp 2 (q, p)‖ = _
  rw [WithLp.prod_norm_eq_of_L2]
  simp

private theorem kineticSelectedFamilyGradQNorm {d : ℕ} (g : GKEK.Phase d → ℝ)
    (hg : ContDiff ℝ 1 g) (x : GKEK.Phase d) :
    ‖GKEK.gradQ (fun z => g z.2) (0, x)‖ ≤ ‖fderiv ℝ g x‖ := by
  set v := GKEK.gradQ (fun z => g z.2) (0, x) with hv
  have h := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP g hg x v 0
  have hnorm : ‖GKEK.Phase.mk v 0‖ = ‖v‖ := by
    rw [kineticSelectedFamilyPhaseMkNorm]
    simp [Real.sqrt_sq (norm_nonneg v)]
  apply kineticSelectedFamilyNormLe v _ (norm_nonneg _)
  have h2 : fderiv ℝ g x (GKEK.Phase.mk v 0) = ‖v‖ ^ 2 := by
    rw [h, ← hv]; simp
  calc ‖v‖ ^ 2 = fderiv ℝ g x (GKEK.Phase.mk v 0) := h2.symm
    _ ≤ ‖fderiv ℝ g x (GKEK.Phase.mk v 0)‖ := Real.le_norm_self _
    _ ≤ ‖fderiv ℝ g x‖ * ‖GKEK.Phase.mk v 0‖ := (fderiv ℝ g x).le_opNorm _
    _ = ‖fderiv ℝ g x‖ * ‖v‖ := by rw [hnorm]

private theorem kineticSelectedFamilyGradPNorm {d : ℕ} (g : GKEK.Phase d → ℝ)
    (hg : ContDiff ℝ 1 g) (x : GKEK.Phase d) :
    ‖GKEK.gradP (fun z => g z.2) (0, x)‖ ≤ ‖fderiv ℝ g x‖ := by
  set v := GKEK.gradP (fun z => g z.2) (0, x) with hv
  have h := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP g hg x 0 v
  have hnorm : ‖GKEK.Phase.mk 0 v‖ = ‖v‖ := by
    rw [kineticSelectedFamilyPhaseMkNorm]
    simp [Real.sqrt_sq (norm_nonneg v)]
  apply kineticSelectedFamilyNormLe v _ (norm_nonneg _)
  have h2 : fderiv ℝ g x (GKEK.Phase.mk 0 v) = ‖v‖ ^ 2 := by
    rw [h, ← hv]; simp
  calc ‖v‖ ^ 2 = fderiv ℝ g x (GKEK.Phase.mk 0 v) := h2.symm
    _ ≤ ‖fderiv ℝ g x (GKEK.Phase.mk 0 v)‖ := Real.le_norm_self _
    _ ≤ ‖fderiv ℝ g x‖ * ‖GKEK.Phase.mk 0 v‖ := (fderiv ℝ g x).le_opNorm _
    _ = ‖fderiv ℝ g x‖ * ‖v‖ := by rw [hnorm]

private theorem kineticSelectedFamilyLapPNorm {d : ℕ} (g : GKEK.Phase d → ℝ)
    (hg : ContDiff ℝ 2 g) (x : GKEK.Phase d) :
    |GKEK.lapP (fun z => g z.2) (0, x)| ≤ (d : ℝ) * ‖iteratedFDeriv ℝ 2 g x‖ := by
  rw [GKEK.Internal.Cauchy.lapP_eq_sum_iteratedFDeriv g hg x]
  calc |∑ i : Fin d, iteratedFDeriv ℝ 2 g x
        ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
          GKEK.Phase.mk 0 (EuclideanSpace.single i 1)]|
      ≤ ∑ i : Fin d, |iteratedFDeriv ℝ 2 g x
        ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
          GKEK.Phase.mk 0 (EuclideanSpace.single i 1)]| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, ‖iteratedFDeriv ℝ 2 g x‖ := by
        apply Finset.sum_le_sum
        intro i _
        have h := (iteratedFDeriv ℝ 2 g x).le_opNorm
          ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
            GKEK.Phase.mk 0 (EuclideanSpace.single i 1)]
        have hn : ‖GKEK.Phase.mk (0 : GKEK.Pos d) (EuclideanSpace.single i (1 : ℝ))‖ = 1 := by
          rw [kineticSelectedFamilyPhaseMkNorm]
          simp
        simpa [Fin.prod_univ_two, hn, Real.norm_eq_abs] using h
    _ = (d : ℝ) * ‖iteratedFDeriv ℝ 2 g x‖ := by simp


/-- The pointwise (Rademacher) gradient of a locally Lipschitz potential is bounded on compact
sets (adapted from `ksleGradientNormBoundOnCompact` in `CaEqKineticSmoothLocalEnergy`). -/
private theorem kineticSelectedFamilyGradientBound {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hLip : LocallyLipschitz U)
    {K : Set (GKEK.Phase d)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖gradient U x.q‖ ≤ C := by
  have hqLip : LipschitzWith 1 (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change ‖(WithLp.ofLp x).1 - (WithLp.ofLp y).1‖ ≤ 1 * ‖x - y‖
    rw [one_mul, ← WithLp.ofLp_sub (p := (2 : ℝ≥0∞))]
    exact WithLp.norm_fst_le (p := (2 : ℝ≥0∞))
      (α := GKEK.Pos d) (β := GKEK.Pos d) (x - y)
  let Q : Set (GKEK.Pos d) := GKEK.Phase.q '' K
  have hQcompact : IsCompact Q := hK.image hqLip.continuous
  obtain ⟨δ, hδ, hQextUniv⟩ :=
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
    simp [hδ]
  have hUlipInterior : LipschitzOnWith C U (interior Qext) :=
    hUlip.mono interior_subset
  have hderiv := norm_fderiv_le_of_lipschitzOn ℝ
    (isOpen_interior.mem_nhds hqInterior) hUlipInterior
  calc
    ‖gradient U x.q‖ = ‖fderiv ℝ U x.q‖ := by
      rw [gradient]
      exact (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.norm_map _
    _ ≤ C := hderiv

private theorem kineticSelectedFamilyOperatorBound {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hLip : LocallyLipschitz U) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (f : GKEK.Phase d → ℝ) (hf : GKEK.IsPhaseTest f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
      |GKEK.generator U γ ε (fun z => f z.2) (0, x)| ≤ C ∧
      |GKEK.adjOp U γ ε (fun z => f z.2) (0, x)| ≤ C := by
  obtain ⟨hfs, hfc⟩ := hf
  have hK : IsCompact (tsupport f) := hfc.isCompact
  have hfd : Continuous (fderiv ℝ f) := hfs.continuous_fderiv (by norm_num)
  obtain ⟨Cfd, hCfd⟩ := hfd.bounded_above_of_compact_support (hfc.fderiv (𝕜 := ℝ))
  have hit : Continuous (iteratedFDeriv ℝ 2 f) := hfs.continuous_iteratedFDeriv (by norm_num)
  obtain ⟨Citer, hCiter⟩ := hit.bounded_above_of_compact_support (hfc.iteratedFDeriv (𝕜 := ℝ) 2)
  have hCfd0 : 0 ≤ Cfd := (norm_nonneg _).trans (hCfd 0)
  have hCiter0 : 0 ≤ Citer := (norm_nonneg _).trans (hCiter 0)
  have hpCont : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous (fun x : GKEK.Phase d =>
      (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d) x).2)
    exact continuous_snd.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous
  obtain ⟨Cp, hCp⟩ := (hK.image hpCont.norm).bddAbove
  obtain ⟨CU, hCU0, hCU⟩ := kineticSelectedFamilyGradientBound U hLip hK
  have hCp' : ∀ x ∈ tsupport f, ‖x.p‖ ≤ max Cp 0 :=
    fun x hx => (hCp ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  set Cp' := max Cp 0 with hCp'def
  have hCp0 : 0 ≤ Cp' := le_max_right _ _
  let B : ℝ := Cp' * Cfd + (CU + γ * Cp') * Cfd + γ * ε * ((d : ℝ) * Citer)
  have hB : 0 ≤ B := by positivity
  refine ⟨B, hB, fun x => ?_⟩
  have hq := kineticSelectedFamilyGradQNorm f (hfs.of_le (by norm_num)) x
  have hp := kineticSelectedFamilyGradPNorm f (hfs.of_le (by norm_num)) x
  have hl := kineticSelectedFamilyLapPNorm f (hfs.of_le (by norm_num)) x
  by_cases hx : x ∈ tsupport f
  · have hq' : ‖GKEK.gradQ (fun z => f z.2) (0, x)‖ ≤ Cfd := hq.trans (hCfd x)
    have hp' : ‖GKEK.gradP (fun z => f z.2) (0, x)‖ ≤ Cfd := hp.trans (hCfd x)
    have hl' : |GKEK.lapP (fun z => f z.2) (0, x)| ≤ (d : ℝ) * Citer :=
      hl.trans (mul_le_mul_of_nonneg_left (hCiter x) (by positivity))
    have hforceP : ‖gradient U x.q + γ • x.p‖ ≤ CU + γ * Cp' := by
      calc ‖gradient U x.q + γ • x.p‖ ≤ ‖gradient U x.q‖ + ‖γ • x.p‖ := norm_add_le _ _
        _ = ‖gradient U x.q‖ + γ * ‖x.p‖ := by rw [norm_smul]; simp [abs_of_pos hγ]
        _ ≤ CU + γ * Cp' :=
          add_le_add (hCU x hx) (mul_le_mul_of_nonneg_left (hCp' x hx) hγ.le)
    have hforceM : ‖gradient U x.q - γ • x.p‖ ≤ CU + γ * Cp' := by
      calc ‖gradient U x.q - γ • x.p‖ ≤ ‖gradient U x.q‖ + ‖γ • x.p‖ := norm_sub_le _ _
        _ = ‖gradient U x.q‖ + γ * ‖x.p‖ := by rw [norm_smul]; simp [abs_of_pos hγ]
        _ ≤ CU + γ * Cp' :=
          add_le_add (hCU x hx) (mul_le_mul_of_nonneg_left (hCp' x hx) hγ.le)
    have t1 : |inner ℝ x.p (GKEK.gradQ (fun z => f z.2) (0, x))| ≤ Cp' * Cfd := by
      rw [← Real.norm_eq_abs]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul (hCp' x hx) hq' (norm_nonneg _) hCp0)
    have t2 : |inner ℝ (gradient U x.q + γ • x.p) (GKEK.gradP (fun z => f z.2) (0, x))| ≤
        (CU + γ * Cp') * Cfd := by
      rw [← Real.norm_eq_abs]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul hforceP hp' (norm_nonneg _) (by positivity))
    have t2' : |inner ℝ (gradient U x.q - γ • x.p) (GKEK.gradP (fun z => f z.2) (0, x))| ≤
        (CU + γ * Cp') * Cfd := by
      rw [← Real.norm_eq_abs]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul hforceM hp' (norm_nonneg _) (by positivity))
    have t3 : |γ * ε * GKEK.lapP (fun z => f z.2) (0, x)| ≤ γ * ε * ((d : ℝ) * Citer) := by
      rw [abs_mul, abs_of_pos (mul_pos hγ hε)]
      exact mul_le_mul_of_nonneg_left hl' (by positivity)
    constructor
    · unfold GKEK.generator
      calc _ ≤ |inner ℝ x.p (GKEK.gradQ (fun z => f z.2) (0, x)) -
              inner ℝ (gradient U x.q + γ • x.p) (GKEK.gradP (fun z => f z.2) (0, x))| +
            |γ * ε * GKEK.lapP (fun z => f z.2) (0, x)| := abs_add_le _ _
        _ ≤ (|inner ℝ x.p (GKEK.gradQ (fun z => f z.2) (0, x))| +
              |inner ℝ (gradient U x.q + γ • x.p) (GKEK.gradP (fun z => f z.2) (0, x))|) +
            |γ * ε * GKEK.lapP (fun z => f z.2) (0, x)| := by
          gcongr; exact abs_sub _ _
        _ ≤ B := by dsimp [B]; linarith
    · unfold GKEK.adjOp
      calc _ ≤ |-inner ℝ x.p (GKEK.gradQ (fun z => f z.2) (0, x)) +
              inner ℝ (gradient U x.q - γ • x.p) (GKEK.gradP (fun z => f z.2) (0, x))| +
            |γ * ε * GKEK.lapP (fun z => f z.2) (0, x)| := abs_add_le _ _
        _ ≤ (|-inner ℝ x.p (GKEK.gradQ (fun z => f z.2) (0, x))| +
              |inner ℝ (gradient U x.q - γ • x.p) (GKEK.gradP (fun z => f z.2) (0, x))|) +
            |γ * ε * GKEK.lapP (fun z => f z.2) (0, x)| := by
          gcongr; exact abs_add_le _ _
        _ ≤ B := by rw [abs_neg]; dsimp [B]; linarith
  · have hfd0 : fderiv ℝ f x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hx' => hx (tsupport_fderiv_subset ℝ hx'))
    have hit0 : iteratedFDeriv ℝ 2 f x = 0 :=
      image_eq_zero_of_notMem_tsupport
        (fun hx' => hx (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) 2 hx'))
    have hq0 : GKEK.gradQ (fun z => f z.2) (0, x) = 0 := by
      have := hq; rw [hfd0, norm_zero] at this; exact norm_le_zero_iff.mp this
    have hp0 : GKEK.gradP (fun z => f z.2) (0, x) = 0 := by
      have := hp; rw [hfd0, norm_zero] at this; exact norm_le_zero_iff.mp this
    have hl0 : GKEK.lapP (fun z => f z.2) (0, x) = 0 := by
      have := hl; rw [hit0, norm_zero, mul_zero] at this; exact abs_nonpos_iff.mp this
    constructor
    · simp [GKEK.generator, hq0, hp0, hl0, hB]
    · simp [GKEK.adjOp, hq0, hp0, hl0, hB]


private theorem kineticSelectedFamilyIndicatorMeasurable {d : ℕ} {S : Set (GKEK.Phase d)}
    (hS : MeasurableSet S) (c : ℝ) :
    Measurable (fun x : GKEK.Phase d => c * S.indicator (fun _ => (1 : ℝ)) x) :=
  (measurable_const.indicator hS).const_mul c

private theorem kineticSelectedFamilyIndicatorBound {d : ℕ} (S : Set (GKEK.Phase d))
    (c : ℝ) (hc : 0 ≤ c) (x : GKEK.Phase d) :
    ‖c * S.indicator (fun _ => (1 : ℝ)) x‖ ≤ c := by
  by_cases hx : x ∈ S <;>
    simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx, abs_of_nonneg hc, hc]

/-- One global zero-datum Cauchy evolution for the penalty data of rate `k`, for either direction
(the global evolution step in the proof of item (item:cauchy-existence)). -/
private theorem kineticSelectedFamilyGlobalEvolution {d : ℕ} (hd : 1 ≤ d)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (A B : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D})
    (k : {r : ℝ // 0 < r}) (direction : GKEK.KineticOperatorDirection) :
    ∃ u : ℝ → GKEK.Phase d → ℝ, ∀ T, 0 < T →
      GKEK.IsKineticCauchySolution direction U γ ε T (fun _ => 0)
        (fun z => k.1 * A.1.indicator (fun _ => (1 : ℝ)) z.2)
        (fun x => k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x) u := by
  obtain ⟨c, hc, C, hC, hconf⟩ := hUconf
  have hAm : MeasurableSet A.1 := (kineticSelectedFamilyClosed A).measurableSet
  have hOm : MeasurableSet (interior A.1 ∪ interior B.1) :=
    (isOpen_interior.union isOpen_interior).measurableSet
  have hgm : Measurable (fun z : ℝ × GKEK.Phase d =>
      k.1 * A.1.indicator (fun _ => (1 : ℝ)) z.2) :=
    (kineticSelectedFamilyIndicatorMeasurable hAm k.1).comp measurable_snd
  have hκm := kineticSelectedFamilyIndicatorMeasurable hOm k.1
  have hg_bound : GKEK.EssentiallyBoundedOn volume
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)))
      (fun z : ℝ × GKEK.Phase d => k.1 * A.1.indicator (fun _ => (1 : ℝ)) z.2) := by
    refine memLp_top_of_bound hgm.aestronglyMeasurable k.1 (Filter.Eventually.of_forall ?_)
    intro z
    exact kineticSelectedFamilyIndicatorBound A.1 k.1 k.2.le z.2
  have hκ_bound : GKEK.EssentiallyBoundedOn volume (Set.univ : Set (GKEK.Phase d))
      (fun x => k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x) := by
    refine memLp_top_of_bound hκm.aestronglyMeasurable k.1 (Filter.Eventually.of_forall ?_)
    intro x
    exact kineticSelectedFamilyIndicatorBound _ k.1 k.2.le x
  obtain ⟨u, hu, _⟩ := GKEK.Internal.Wells.cauchy_global_evolution (d := d) hd direction U
    hUlip hU0 ⟨c, C, hc, hC, hconf⟩ γ ε hγ hε (fun _ => 0)
    (fun z => k.1 * A.1.indicator (fun _ => (1 : ℝ)) z.2)
    (fun x => k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x)
    (measurable_const.comp measurable_subtype_coe) (hgm.comp measurable_subtype_coe)
    (hκm.comp measurable_subtype_coe)
    (by exact memLp_top_of_bound aestronglyMeasurable_const 0 (Filter.Eventually.of_forall
        (fun _ => by simp)))
    hg_bound hκ_bound
    (Filter.Eventually.of_forall fun x => by
      by_cases hx : x ∈ interior A.1 ∪ interior B.1
      · simp [Set.indicator_of_mem hx, k.2.le]
      · simp [Set.indicator_of_notMem hx])
  exact ⟨u, hu.2.2.2.2.2.2.2⟩


private theorem kineticSelectedFamilyMemLp {d : ℕ} (μ : Measure (GKEK.Phase d))
    [IsFiniteMeasure μ] (hk : {r : ℝ // 0 < r} → C(GKEK.Phase d, ℝ))
    (h : GKEK.Phase d → ℝ)
    (hlim : ∀ x, Tendsto (fun k : {r : ℝ // 0 < r} => (hk k).1 x) atTop (𝓝 (h x)))
    (hb : ∀ x, 0 ≤ h x ∧ h x ≤ 1) : MemLp h (2 : ℝ≥0∞) μ := by
  let s : ℕ → {r : ℝ // 0 < r} := fun n => ⟨(n : ℝ) + 1, by positivity⟩
  have hs : Tendsto s atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b => ⟨⌈b.1⌉₊, fun a ha => ?_⟩
    change b.1 ≤ (a : ℝ) + 1
    have h1 : b.1 ≤ (⌈b.1⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈b.1⌉₊ : ℝ) ≤ a := by exact_mod_cast ha
    linarith
  have hmeas : Measurable h :=
    measurable_of_tendsto_metrizable (fun n => (hk (s n)).continuous.measurable)
      (tendsto_pi_nhds.mpr fun x => (hlim x).comp hs)
  refine MemLp.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]
  exact (hb x).2

private theorem kineticSelectedFamilyWithDensityUnivEq {d : ℕ} (μ : Measure (GKEK.Phase d))
    {S : Set (GKEK.Phase d)} (hS : MeasurableSet S) (c : ℝ) (φ : GKEK.Phase d → ℝ) :
    (μ.withDensity fun x => ENNReal.ofReal (c * S.indicator (fun _ => (1 : ℝ)) x * φ x))
        Set.univ =
      (μ.withDensity fun x => ENNReal.ofReal (c * S.indicator (fun _ => (1 : ℝ)) x * φ x)) S := by
  rw [withDensity_apply _ MeasurableSet.univ, withDensity_apply _ hS, Measure.restrict_univ]
  apply (setLIntegral_eq_of_support_subset ?_).symm
  intro x hx
  by_contra hxS
  apply hx
  simp [Set.indicator_of_notMem hxS]

/-- The selected family step in the proof of Lemma (ca:lem:kinetic-weak-capacity) (with the penalty
family of and the lifting of): one shared selected package of finite-penalty stationary solutions,
built from the global zero-datum Cauchy evolutions of the global evolution step in the proof of item
(item:cauchy-existence), with the full-rate limits of the full penalty cauchy step in the proof of
Lemma (ca:lem:kinetic-weak-capacity), finite energy and soft-mass bounds. -/
theorem kineticSelectedFamily {d : ℕ} (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hUlip :
    LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q) (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ q, c *
    ‖q‖ ^ 2 - C ≤ U q) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (A B : {D : Set (GKEK.Phase d) //
    GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D}) (hAB : Disjoint A.1 B.1) : ∃ (f :
    GKEK.Phase d → ℝ), GKEK.Internal.Capacity.IsKineticBoundaryLifting A.1 B.1 f ∧ (∀ x, 0 ≤ f x ∧ f
    x ≤ 1) ∧ ∃ (hk hkStar : {r : ℝ // 0 < r} → {f : C(GKEK.Phase d, ℝ) // ∀ x, 0 ≤ f x ∧ f x ≤ 1}),
    ∃ (Gk GStarK : {r : ℝ // 0 < r} → GKEK.Phase d → GKEK.Pos d), ∃ (u uStar : {r : ℝ // 0 < r} → ℝ
    → GKEK.Phase d → ℝ), ∃ (h hStar : GKEK.Phase d → ℝ), (∀ k T, 0 < T →
    GKEK.IsKineticCauchySolution .forward U γ ε T (fun _ => 0) (fun z => k.1 * A.1.indicator (fun _
    => (1:ℝ)) z.2) (fun x => k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1:ℝ)) x) (u k)
    ∧ GKEK.IsKineticCauchySolution .adjoint U γ ε T (fun _ => 0) (fun z => k.1 * A.1.indicator (fun
    _ => (1:ℝ)) z.2) (fun x => k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1:ℝ)) x)
    (uStar k)) ∧ (∀ k, ContinuousOn (Function.uncurry (u k)) (Ioi 0 ×ˢ Set.univ) ∧ ContinuousOn
    (Function.uncurry (uStar k)) (Ioi 0 ×ˢ Set.univ)) ∧ (∀ k, GKEK.WeakNegativeGeneratorEquationOn
    .forward Set.univ U γ ε (hk k).1 (fun x => k.1 * A.1.indicator (fun _ => (1:ℝ)) x - k.1 *
    (interior A.1 ∪ interior B.1).indicator (fun _ => (1:ℝ)) x * (hk k).1 x) ∧
    GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε (hkStar k).1 (fun x => k.1 *
    A.1.indicator (fun _ => (1:ℝ)) x - k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ =>
    (1:ℝ)) x * (hkStar k).1 x)) ∧ (∀ k, GKEK.HasWeakMomentumGradientOn Set.univ (hk k).1 (Gk k) ∧
    MemLp (Gk k) (2 : ℝ≥0∞) (GKEK.gibbs U ε) ∧ GKEK.HasWeakMomentumGradientOn Set.univ (hkStar k).1
    (GStarK k) ∧ MemLp (GStarK k) (2 : ℝ≥0∞) (GKEK.gibbs U ε)) ∧ (∀ k x, Tendsto (fun t => u k t x)
    atTop (𝓝 ((hk k).1 x)) ∧ Tendsto (fun t => uStar k t x) atTop (𝓝 ((hkStar k).1 x))) ∧ (∀ k,
    Tendsto (fun t => ∫ x, (u k t x-(hk k).1 x)^2 ∂GKEK.gibbs U ε) atTop (𝓝 0) ∧ Tendsto (fun t => ∫
    x, (uStar k t x-(hkStar k).1 x)^2 ∂GKEK.gibbs U ε) atTop (𝓝 0)) ∧ (∀ x, Tendsto (fun k => (hk
    k).1 x) atTop (𝓝 (h x)) ∧ Tendsto (fun k => (hkStar k).1 x) atTop (𝓝 (hStar x))) ∧ Tendsto (fun
    k => ∫ x, ((hk k).1 x-h x)^2 ∂GKEK.gibbs U ε) atTop (𝓝 0) ∧ Tendsto (fun k => ∫ x, ((hkStar k).1
    x-hStar x)^2 ∂GKEK.gibbs U ε) atTop (𝓝 0) ∧ MemLp h (2 : ℝ≥0∞) (GKEK.gibbs U ε) ∧ MemLp hStar (2
    : ℝ≥0∞) (GKEK.gibbs U ε) ∧ (∃ Cε : ℝ, 0 ≤ Cε ∧ ∀ k, GKEK.kineticEnergy U γ ε (Gk k) + k.1 * (∫ x
    in A.1, (1-(hk k).1 x)^2 ∂GKEK.gibbs U ε) + k.1 * (∫ x in B.1, ((hk k).1 x)^2 ∂GKEK.gibbs U ε) ≤
    Cε ∧ GKEK.kineticEnergy U γ ε (GStarK k) + k.1 * (∫ x in A.1, (1-(hkStar k).1 x)^2 ∂GKEK.gibbs U
    ε) + k.1 * (∫ x in B.1, ((hkStar k).1 x)^2 ∂GKEK.gibbs U ε) ≤ Cε) ∧ (∃ M : ℝ, 0 ≤ M ∧ ∀ k,
    (GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB k (hk k)
    (hkStar k)).1 Set.univ ≤ ENNReal.ofReal M ∧ (GKEK.Internal.Capacity.kineticSoftMeasures hd U
    hUlip hU0 hUconf γ hγ ε hε A B hAB k (hk k) (hkStar k)).2.1 Set.univ ≤ ENNReal.ofReal M ∧
    (GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB k (hk k)
    (hkStar k)).2.2.1 Set.univ ≤ ENNReal.ofReal M ∧ (GKEK.Internal.Capacity.kineticSoftMeasures hd U
    hUlip hU0 hUconf γ hγ ε hε A B hAB k (hk k) (hkStar k)).2.2.2 Set.univ ≤ ENNReal.ofReal M) := by
  classical
  obtain ⟨f, hf, hf01⟩ := kineticSelectedFamilyLifting A B hAB
  choose u hu using fun k : {r : ℝ // 0 < r} =>
    kineticSelectedFamilyGlobalEvolution hd U hUlip hU0 hUconf γ ε hγ hε A B k .forward
  choose uStar huStar using fun k : {r : ℝ // 0 < r} =>
    kineticSelectedFamilyGlobalEvolution hd U hUlip hU0 hUconf γ ε hγ hε A B k .adjoint
  have hpen : ∀ k, IsKineticParabolicPenalty hd U hUlip hU0 hUconf γ ε A B hAB k (u k)
      (uStar k) := fun k => ⟨hγ, hε, fun T hT => ⟨hu k T hT, huStar k T hT⟩⟩
  obtain ⟨Cε, Cmass, hCε0, -, hCmass0, hk, hkStar, uRep, uStarRep, Gk, GStarK, hcauchy,
    hcont, -, -, hlim, hl2, heq, hgrad, -, -, -, hmass⟩ :=
    kineticSoft hd U hUlip hU0 hUconf γ ε hγ hε A B hAB f hf u uStar hpen
  have hGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) := by
    obtain ⟨c, hc, C₀, hC₀, hconf⟩ := hUconf
    have hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U := ⟨c, C₀, hc, hC₀, hconf⟩
    refine ⟨?_⟩
    simpa [GKEK.gibbsTotalMass] using
      (GKEK.Internal.Cauchy.kineticDivergenceFiniteWeight hd U ε hε hUlip hU0 hConf).1
  -- the operator bounds for the lifting
  obtain ⟨Cop, hCop0, hCop⟩ :=
    kineticSelectedFamilyOperatorBound U hUlip γ ε hγ hε f hf.1
  obtain ⟨wPlus, wMinus, wPlusStar, wMinusStar, hw, hSplitCont, hbarrier, -, hW⟩ :=
    kineticWeakCapacitySplitLiftingSource hd U hUlip hU0 hUconf γ ε hγ hε A B hAB f hf hf01
      Cop Cop (fun x => (hCop x).1) (fun x => (hCop x).2)
  choose! WPlus WMinus WPlusStar WMinusStar hWlim using hW
  obtain ⟨varpi, varpiStar, hvarsol, -, -, hvarL2, hvarcompact, -, hvarLift⟩ :=
    pdeLiftingSelection hd U hUlip hU0 hUconf γ ε hγ hε A B hAB f hf hf01
      (fun k => (hk k).1) (fun k => (hkStar k).1)
      (fun j x => ⟨((hk j).2 x).1, ((hk j).2 x).2, ((hkStar j).2 x).1, ((hkStar j).2 x).2⟩)
      (fun k => (heq k).1) (fun k => (heq k).2) wPlus wMinus wPlusStar wMinusStar
      (fun j T hT => hw j.1 T j.2 hT) hSplitCont
  obtain ⟨h, hStar, hpt, hL2, hL2Star, hh01, hhStar01⟩ :=
    kineticWeakCapacityFullPenaltyCauchy hd U hUlip hU0 hUconf γ ε hγ hε A B hAB f
      (fun k => (hk k).1) (fun k => (hkStar k).1)
      (fun k x => (hk k).2 x) (fun k x => (hkStar k).2 x)
      wPlus wMinus wPlusStar wMinusStar varpi varpiStar Cop Cop
      (fun k T hk0 hT x => hbarrier k T x hk0 hT)
      WPlus WMinus WPlusStar WMinusStar
      (fun T hT x => (hWlim T hT).1 x)
      (fun T hT => ⟨(hWlim T hT).2.1, (hWlim T hT).2.2.1, (hWlim T hT).2.2.2.1,
        (hWlim T hT).2.2.2.2⟩)
      hSplitCont
      (fun j k hj hjk T hT x => by
        have h1 := hvarLift ⟨j, hj⟩ k T hj hjk hT x
        exact ⟨h1.1, h1.2.2.1, h1.2.1, h1.2.2.2⟩)
      (fun j hj K hK δ hδ => by
        obtain ⟨h1, h2⟩ := hvarcompact j hj K hK δ hδ
        obtain ⟨T1, hT1⟩ := eventually_atTop.mp h1
        obtain ⟨T2, hT2⟩ := eventually_atTop.mp h2
        exact ⟨max T1 T2, fun T hT x hx =>
          ⟨hT1 T (le_trans (le_max_left _ _) hT) x hx,
            hT2 T (le_trans (le_max_right _ _) hT) x hx⟩⟩)
      (fun j hj T hT =>
        ⟨(hvarsol j hj T hT).1.slice_L2 T ⟨hT.le, le_rfl⟩,
          (hvarsol j hj T hT).2.slice_L2 T ⟨hT.le, le_rfl⟩,
          (hvarL2 j hj).1, (hvarL2 j hj).2⟩)
  have hAm : MeasurableSet A.1 := (kineticSelectedFamilyClosed A).measurableSet
  have hBm : MeasurableSet B.1 := (kineticSelectedFamilyClosed B).measurableSet
  refine ⟨f, hf, hf01, hk, hkStar, Gk, GStarK, uRep, uStarRep, h, hStar, hcauchy, hcont,
    heq, hgrad, fun k x => ⟨(hlim k x).2.2.1, (hlim k x).2.2.2⟩, hl2, hpt, hL2, hL2Star,
    kineticSelectedFamilyMemLp (GKEK.gibbs U ε) (fun k => (hk k).1) h
      (fun x => (hpt x).1) hh01,
    kineticSelectedFamilyMemLp (GKEK.gibbs U ε) (fun k => (hkStar k).1) hStar
      (fun x => (hpt x).2) hhStar01,
    ⟨Cε, hCε0, fun k => ⟨(hmass k).2.2.2.1, (hmass k).2.2.2.2.1⟩⟩,
    ⟨Cmass, hCmass0, fun k => ?_⟩⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, hmA, hmB, hmAS, hmBS⟩ := hmass k
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (kineticSelectedFamilyWithDensityUnivEq (GKEK.gibbs U ε) hAm k.1
      (fun x => 1 - (hk k).1 x)).le.trans hmA
  · exact (kineticSelectedFamilyWithDensityUnivEq (GKEK.gibbs U ε) hBm k.1
      (fun x => (hk k).1 x)).le.trans hmB
  · exact (kineticSelectedFamilyWithDensityUnivEq (GKEK.gibbs U ε) hAm k.1
      (fun x => 1 - (hkStar k).1 x)).le.trans hmAS
  · exact (kineticSelectedFamilyWithDensityUnivEq (GKEK.gibbs U ε) hBm k.1
      (fun x => (hkStar k).1 x)).le.trans hmBS

end GKEK.Internal.Capacity

end
