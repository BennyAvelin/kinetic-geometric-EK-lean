/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.LcLemBounds
public import GeometricKineticEK.Helper.Std.StdSobolevIntervalChainRule
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Topology.Bases
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Dense smooth test family for Lions' weak representative -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal ContDiff Laplacian

set_option linter.style.haveILetI false

namespace GKEK.Internal.Cauchy

private theorem densePart_gibbsLeVolume {d : ℕ} (U : Pos d → ℝ) (ε : ℝ)
    (hε : 0 < ε) (hU0 : ∀ q, 0 ≤ U q) : gibbs U ε ≤ volume := by
  change volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-ham U x / ε))) ≤ volume
  calc
    volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-ham U x / ε))) ≤
        volume.withDensity (fun _ : Phase d => (1 : ℝ≥0∞)) := by
      apply withDensity_mono
      filter_upwards with x
      apply ENNReal.ofReal_le_one.mpr
      rw [Real.exp_le_one_iff]
      have hham : 0 ≤ ham U x := by
        dsimp [ham]
        exact add_nonneg (hU0 x.q) (by positivity)
      have hquot : 0 ≤ ham U x / ε := div_nonneg hham hε.le
      have hneg : -ham U x / ε = -(ham U x / ε) := by ring
      rw [hneg]
      linarith
    _ = volume := by
      change volume.withDensity (1 : Phase d → ℝ≥0∞) = volume
      exact withDensity_one

private theorem densePairing_tensorSupport {d : ℕ} (θ : ℝ → ℝ)
    (φ : Phase d → ℝ) :
    tsupport (fun z : ℝ × Phase d => θ z.1 * φ z.2) ⊆
      tsupport θ ×ˢ tsupport φ := by
  intro z hz
  have ht := tsupport_mul_subset_left hz
  have hx := tsupport_mul_subset_right hz
  constructor
  · have hpull := tsupport_comp_subset_preimage
      (f := fun y : ℝ × Phase d => y.1) θ (by fun_prop) ht
    simpa using hpull
  · have hpull := tsupport_comp_subset_preimage
      (f := fun y : ℝ × Phase d => y.2) φ (by fun_prop) hx
    simpa using hpull

private theorem densePairing_tensorSmooth {d : ℕ} (θ : ℝ → ℝ)
    (φ : Phase d → ℝ) (hθ : ContDiff ℝ ∞ θ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun z : ℝ × Phase d => θ z.1 * φ z.2) := by
  exact (hθ.comp contDiff_fst).mul (hφ.comp contDiff_snd)

private theorem densePairing_tensorCompact {d : ℕ} (θ : ℝ → ℝ)
    (φ : Phase d → ℝ) (hθ : HasCompactSupport θ) (hφ : HasCompactSupport φ) :
    HasCompactSupport (fun z : ℝ × Phase d => θ z.1 * φ z.2) := by
  change IsCompact (tsupport (fun z : ℝ × Phase d => θ z.1 * φ z.2))
  exact (hθ.isCompact.prod hφ.isCompact).of_isClosed_subset
    (isClosed_tsupport _) (densePairing_tensorSupport θ φ)

private theorem densePairing_dT_tensor {d : ℕ} (θ : ℝ → ℝ)
    (φ : Phase d → ℝ) (t : ℝ) (x : Phase d) :
    dT (fun z : ℝ × Phase d => θ z.1 * φ z.2) (t, x) =
      deriv θ t * φ x := by
  simp [dT]

private theorem densePairing_adjOp_tensor {d : ℕ} (U : Pos d → ℝ)
    (γ ε : ℝ) (θ : ℝ → ℝ) (φ : Phase d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (t : ℝ) (x : Phase d) :
    adjOp U γ ε (fun z : ℝ × Phase d => θ z.1 * φ z.2) (t, x) =
      θ t * adjOp U γ ε (fun z : ℝ × Phase d => φ z.2) (t, x) := by
  let Fq : Pos d → ℝ := fun q => φ (Phase.mk q x.p)
  let Fp : Pos d → ℝ := fun p => φ (Phase.mk x.q p)
  have hqSmooth : ContDiff ℝ ∞ Fq := by
    have hphase : ContDiff ℝ ∞ (fun q : Pos d => Phase.mk q x.p) := by
      change ContDiff ℝ ∞ (fun q : Pos d => WithLp.toLp 2 (q, x.p))
      exact WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const)
    exact hφ.comp hphase
  have hpSmooth : ContDiff ℝ ∞ Fp := by
    have hphase : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk x.q p) := by
      change ContDiff ℝ ∞ (fun p : Pos d => WithLp.toLp 2 (x.q, p))
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
    exact hφ.comp hphase
  have hqsmul : (fun q : Pos d => θ t * φ (Phase.mk q x.p)) = θ t • Fq := by
    funext q
    simp [Fq, smul_eq_mul]
  have hpsmul : (fun p : Pos d => θ t * φ (Phase.mk x.q p)) = θ t • Fp := by
    funext p
    simp [Fp, smul_eq_mul]
  have hgradQ : gradQ (fun z : ℝ × Phase d => θ z.1 * φ z.2) (t, x) =
      θ t • gradQ (fun z : ℝ × Phase d => φ z.2) (t, x) := by
    change gradient (fun q : Pos d => θ t * φ (Phase.mk q x.p)) x.q =
      θ t • gradient (fun q : Pos d => φ (Phase.mk q x.p)) x.q
    rw [hqsmul, TauCeti.gradient_const_smul]
    simp [Fq]
  have hgradP : gradP (fun z : ℝ × Phase d => θ z.1 * φ z.2) (t, x) =
      θ t • gradP (fun z : ℝ × Phase d => φ z.2) (t, x) := by
    change gradient (fun p : Pos d => θ t * φ (Phase.mk x.q p)) x.p =
      θ t • gradient (fun p : Pos d => φ (Phase.mk x.q p)) x.p
    rw [hpsmul, TauCeti.gradient_const_smul]
    simp [Fp]
  have hφpAt : ContDiffAt ℝ 2 Fp x.p := hpSmooth.contDiffAt.of_le (by simp)
  have hlap : lapP (fun z : ℝ × Phase d => θ z.1 * φ z.2) (t, x) =
      θ t * lapP (fun z : ℝ × Phase d => φ z.2) (t, x) := by
    change Δ (fun p : Pos d => θ t * φ (Phase.mk x.q p)) x.p = _
    rw [hpsmul]
    simpa [Fp, lapP, smul_eq_mul] using
      (InnerProductSpace.laplacian_smul (𝕜 := ℝ) (f := Fp) (x := x.p) (θ t)
        hφpAt)
  simp only [adjOp, hgradQ, hgradP, hlap, inner_smul_right]
  ring

private theorem densePairing_tensorFiniteStripTest {d : ℕ} (T : ℝ)
    (θ : ℝ → ℝ) (φ : Phase d → ℝ)
    (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hθT : tsupport θ ⊆ Iio T)
    (hφ : IsPhaseTest φ) :
    IsFiniteStripCauchyTest T (fun z : ℝ × Phase d => θ z.1 * φ z.2) := by
  refine ⟨⟨densePairing_tensorSmooth θ φ hθ hφ.1,
    densePairing_tensorCompact θ φ hθc hφ.2⟩, ?_⟩
  apply Set.disjoint_left.mpr
  intro z hz hzT
  have ht : z.1 ∈ tsupport θ :=
    (densePairing_tensorSupport θ φ hz).1
  have htT := hθT ht
  have hzEq : z.1 = T := by simpa using hzT.1
  rw [hzEq] at htT
  exact (lt_irrefl T htT)

private theorem densePairingPhaseQLipschitz {d : ℕ} :
    LipschitzWith 1 (Phase.q : Phase d → Pos d) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change ‖(WithLp.ofLp x).1 - (WithLp.ofLp y).1‖ ≤ 1 * ‖x - y‖
  rw [one_mul, ← WithLp.ofLp_sub (p := (2 : ℝ≥0∞))]
  exact WithLp.norm_fst_le (p := (2 : ℝ≥0∞)) (α := Pos d) (β := Pos d) (x - y)

private theorem densePairingGradientNormBoundOnCompact {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U)
    {K : Set (Phase d)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ K, ‖gradient U x.q‖ ≤ C := by
  let Q : Set (Pos d) := Phase.q '' K
  have hQcompact : IsCompact Q := hK.image densePairingPhaseQLipschitz.continuous
  obtain ⟨δ, hδ, _⟩ := hQcompact.exists_cthickening_subset_open isOpen_univ
    (by intro q hq; trivial)
  let Qext : Set (Pos d) := Metric.cthickening δ Q
  have hQextCompact : IsCompact Qext := hQcompact.cthickening
  obtain ⟨C, hUlip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    hQextCompact (hLip.locallyLipschitzOn (s := Qext))
  refine ⟨C, C.2, ?_⟩
  intro x hx
  have hqx : x.q ∈ Q := ⟨x, hx, rfl⟩
  have hqInterior : x.q ∈ interior Qext := by
    apply Metric.thickening_subset_interior_cthickening
    exact Metric.mem_thickening_iff.mpr ⟨x.q, hqx, by simpa using hδ⟩
  have hUlipInterior : LipschitzOnWith C U (interior Qext) :=
    hUlip.mono interior_subset
  by_cases hdiff : DifferentiableAt ℝ U x.q
  · have hderivBound := hdiff.hasFDerivAt.le_of_lipschitzOn
      (isOpen_interior.mem_nhds hqInterior) hUlipInterior
    calc
      ‖gradient U x.q‖ = ‖fderiv ℝ U x.q‖ := by
        rw [gradient]
        exact (InnerProductSpace.toDual ℝ (Pos d)).symm.norm_map _
      _ ≤ C := hderivBound
  · rw [gradient, fderiv_zero_of_not_differentiableAt hdiff]
    simp

private theorem densePairingStationaryGradQ_eq_phaseQ_gradient {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ 1 φ) (x : Phase d) :
    gradQ (fun z => φ z.2) (0, x) = Phase.q (gradient φ x) := by
  have hinner (q : Pos d) :
      inner ℝ q (gradQ (fun z => φ z.2) (0, x)) =
        inner ℝ (Phase.q (gradient φ x)) q := by
    have hsplit := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
      φ hφ x q 0
    have hgrad : inner ℝ (gradient φ x) (Phase.mk q 0) = fderiv ℝ φ x (Phase.mk q 0) :=
      inner_gradient_left
    calc
      inner ℝ q (gradQ (fun z => φ z.2) (0, x)) = fderiv ℝ φ x (Phase.mk q 0) := by
        simpa using hsplit.symm
      _ = inner ℝ (gradient φ x) (Phase.mk q 0) := hgrad.symm
      _ = inner ℝ (Phase.q (gradient φ x)) q := by
        rw [WithLp.prod_inner_apply]
        simp [Phase.mk, Phase.q]
  ext i
  have hi := hinner (EuclideanSpace.single i 1)
  simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using hi

private theorem densePairingStationaryGradP_eq_phaseP_gradient {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ 1 φ) (x : Phase d) :
    gradP (fun z => φ z.2) (0, x) = Phase.p (gradient φ x) := by
  have hinner (p : Pos d) :
      inner ℝ p (gradP (fun z => φ z.2) (0, x)) =
        inner ℝ (Phase.p (gradient φ x)) p := by
    have hsplit := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
      φ hφ x 0 p
    have hgrad : inner ℝ (gradient φ x) (Phase.mk 0 p) = fderiv ℝ φ x (Phase.mk 0 p) :=
      inner_gradient_left
    calc
      inner ℝ p (gradP (fun z => φ z.2) (0, x)) = fderiv ℝ φ x (Phase.mk 0 p) := by
        simpa using hsplit.symm
      _ = inner ℝ (gradient φ x) (Phase.mk 0 p) := hgrad.symm
      _ = inner ℝ (Phase.p (gradient φ x)) p := by
        rw [WithLp.prod_inner_apply]
        simp [Phase.mk, Phase.p]
  ext i
  have hi := hinner (EuclideanSpace.single i 1)
  simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using hi

private theorem densePairingStationaryGradientBoundsForTest {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ 2 φ) (x : Phase d) :
    ‖gradQ (fun z => φ z.2) (0, x)‖ ≤ ‖fderiv ℝ φ x‖ ∧
      ‖gradP (fun z => φ z.2) (0, x)‖ ≤ ‖fderiv ℝ φ x‖ := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  constructor
  · rw [densePairingStationaryGradQ_eq_phaseQ_gradient φ hφ1 x]
    calc
      ‖Phase.q (gradient φ x)‖ ≤ ‖gradient φ x‖ :=
        WithLp.norm_fst_le (p := (2 : ℝ≥0∞)) (x := gradient φ x)
      _ = ‖fderiv ℝ φ x‖ := by
        rw [gradient]
        exact (InnerProductSpace.toDual ℝ (Phase d)).symm.norm_map _
  · rw [densePairingStationaryGradP_eq_phaseP_gradient φ hφ1 x]
    calc
      ‖Phase.p (gradient φ x)‖ ≤ ‖gradient φ x‖ :=
        WithLp.norm_snd_le (p := (2 : ℝ≥0∞)) (x := gradient φ x)
      _ = ‖fderiv ℝ φ x‖ := by
        rw [gradient]
        exact (InnerProductSpace.toDual ℝ (Phase d)).symm.norm_map _

private theorem densePairingStationaryLapPBound {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ 2 φ) (x : Phase d) :
    ‖lapP (fun z => φ z.2) (0, x)‖ ≤
      (d : ℝ) * ‖iteratedFDeriv ℝ 2 φ x‖ := by
  classical
  rw [GKEK.Internal.Cauchy.lapP_eq_sum_iteratedFDeriv φ hφ x]
  calc
    ‖∑ i : Fin d, iteratedFDeriv ℝ 2 φ x
        ![Phase.mk 0 (EuclideanSpace.single i 1),
          Phase.mk 0 (EuclideanSpace.single i 1)]‖ ≤
        ∑ i : Fin d, ‖iteratedFDeriv ℝ 2 φ x
          ![Phase.mk 0 (EuclideanSpace.single i 1),
            Phase.mk 0 (EuclideanSpace.single i 1)]‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, ‖iteratedFDeriv ℝ 2 φ x‖ := by
      apply Finset.sum_le_sum
      intro i hi
      let v : Phase d := Phase.mk 0 (EuclideanSpace.single i 1)
      have hv : ‖v‖ = 1 := by simp [v, Phase.mk]
      calc
        ‖iteratedFDeriv ℝ 2 φ x ![v, v]‖ ≤
            ‖iteratedFDeriv ℝ 2 φ x‖ * (‖v‖ * ‖v‖) := by
              simpa using ContinuousMultilinearMap.le_opNorm
                (iteratedFDeriv ℝ 2 φ x) ![v, v]
        _ = ‖iteratedFDeriv ℝ 2 φ x‖ := by rw [hv]; ring
    _ = (d : ℝ) * ‖iteratedFDeriv ℝ 2 φ x‖ := by simp

private theorem densePairingPhaseGradientZeroOutside {d : ℕ}
    (φ : Phase d → ℝ) (x : Phase d) (hx : x ∉ tsupport φ) :
    gradient φ x = 0 := by
  rw [gradient, fderiv_of_notMem_tsupport ℝ hx]
  simp

private theorem densePairingStationaryLapPZeroOutside {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ 2 φ) (x : Phase d)
    (hx : x ∉ tsupport φ) : lapP (fun z => φ z.2) (0, x) = 0 := by
  have hIter : iteratedFDeriv ℝ 2 φ x = 0 := by
    by_contra hne
    have hnot : x ∉ tsupport (iteratedFDeriv ℝ 2 φ) := fun h =>
      hx (tsupport_iteratedFDeriv_subset 2 h)
    exact hnot (subset_tsupport _ (by simpa [Function.mem_support] using hne))
  rw [GKEK.Internal.Cauchy.lapP_eq_sum_iteratedFDeriv φ hφ x]
  simp [hIter]

private theorem densePairingStationaryAdjOpZeroOutside {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (φ : Phase d → ℝ)
    (hφ : IsPhaseTest φ) (x : Phase d) (hx : x ∉ tsupport φ) :
    adjOp U γ ε (fun z => φ z.2) (0, x) = 0 := by
  have hφ2 : ContDiff ℝ 2 φ := hφ.1.of_le (by norm_num)
  have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by norm_num)
  rw [adjOp, densePairingStationaryGradQ_eq_phaseQ_gradient φ hφ1 x,
    densePairingStationaryGradP_eq_phaseP_gradient φ hφ1 x,
    densePairingStationaryLapPZeroOutside φ hφ2 x hx,
    densePairingPhaseGradientZeroOutside φ x hx]
  simp [Phase.q, Phase.p]

private theorem densePairingContinuousNormBoundOnCompact {α E : Type*}
    [TopologicalSpace α] [PseudoMetricSpace α] [NormedAddCommGroup E]
    {K : Set α} (hK : IsCompact K) (f : α → E) (hf : Continuous f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hK.image hf.norm).bddAbove
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x hx
  exact (hC ⟨x, hx, rfl⟩).trans (le_max_left _ _)

private theorem densePairingStationaryLapPContinuous {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ 2 φ) :
    Continuous (fun x => lapP (fun z => φ z.2) (0, x)) := by
  have hiter : Continuous (iteratedFDeriv ℝ 2 φ) :=
    hφ.continuous_iteratedFDeriv (by norm_num)
  have heq : (fun x : Phase d => lapP (fun z => φ z.2) (0, x)) =
      fun x => ∑ i : Fin d, iteratedFDeriv ℝ 2 φ x
        ![Phase.mk 0 (EuclideanSpace.single i 1),
          Phase.mk 0 (EuclideanSpace.single i 1)] := by
    funext x
    exact GKEK.Internal.Cauchy.lapP_eq_sum_iteratedFDeriv φ hφ x
  rw [heq]
  apply continuous_finsetSum
  intro i hi
  let v : Fin 2 → Phase d :=
    ![Phase.mk 0 (EuclideanSpace.single i 1),
      Phase.mk 0 (EuclideanSpace.single i 1)]
  exact
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Phase d) ℝ v).continuous).comp
      hiter

private theorem densePairingStationaryAdjOpBound {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (φ : Phase d → ℝ) (hφ : IsPhaseTest φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖adjOp U γ ε (fun z => φ z.2) (0, x)‖ ≤ C := by
  let K : Set (Phase d) := tsupport φ
  have hK : IsCompact K := by dsimp [K]; exact hφ.2.isCompact
  have hφCont : Continuous φ := hφ.1.continuous
  obtain ⟨Cφ, hCφ0, hCφ⟩ := densePairingContinuousNormBoundOnCompact hK φ hφCont
  have hpCont : Continuous (Phase.p : Phase d → Pos d) := by
    change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).2)
    fun_prop
  obtain ⟨Cp, hCp0, hCp⟩ := densePairingContinuousNormBoundOnCompact hK Phase.p hpCont
  have hφfd : Continuous (fderiv ℝ φ) := hφ.1.continuous_fderiv (by norm_num)
  obtain ⟨Cfd, hCfd0, hCfd⟩ :=
    densePairingContinuousNormBoundOnCompact hK (fderiv ℝ φ) hφfd
  have hφiter : Continuous (iteratedFDeriv ℝ 2 φ) :=
    hφ.1.continuous_iteratedFDeriv (by norm_num)
  obtain ⟨Citer, hCiter0, hCiter⟩ :=
    densePairingContinuousNormBoundOnCompact hK (iteratedFDeriv ℝ 2 φ) hφiter
  obtain ⟨CU, hCU0, hCU⟩ := densePairingGradientNormBoundOnCompact U hLip hK
  let Cop : ℝ := Cp * Cfd + (CU + γ * Cp) * Cfd + γ * ε * ((d : ℝ) * Citer)
  have hCop0 : 0 ≤ Cop := by
    dsimp [Cop]
    positivity
  refine ⟨Cop, hCop0, ?_⟩
  intro x
  by_cases hx : x ∈ K
  · have hgrad := densePairingStationaryGradientBoundsForTest φ
      (hφ.1.of_le (by norm_num)) x
    have hq : ‖gradQ (fun z => φ z.2) (0, x)‖ ≤ Cfd := by
      calc
        _ ≤ ‖fderiv ℝ φ x‖ := hgrad.1
        _ ≤ Cfd := hCfd x hx
    have hp' : ‖gradP (fun z => φ z.2) (0, x)‖ ≤ Cfd := by
      calc
        _ ≤ ‖fderiv ℝ φ x‖ := hgrad.2
        _ ≤ Cfd := hCfd x hx
    have hforce : ‖gradient U x.q - γ • x.p‖ ≤ CU + γ * Cp := by
      calc
        ‖gradient U x.q - γ • x.p‖ ≤ ‖gradient U x.q‖ + ‖γ • x.p‖ := norm_sub_le _ _
        _ = ‖gradient U x.q‖ + γ * ‖x.p‖ := by rw [norm_smul]; simp [abs_of_pos hγ]
        _ ≤ CU + γ * Cp := by
          exact add_le_add (hCU x hx) (mul_le_mul_of_nonneg_left (hCp x hx) hγ.le)
    have hterm₁ : ‖inner ℝ x.p (gradQ (fun z => φ z.2) (0, x))‖ ≤ Cp * Cfd := by
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul (hCp x hx) hq (norm_nonneg _) hCp0)
    have hterm₂ : ‖inner ℝ (gradient U x.q - γ • x.p)
          (gradP (fun z => φ z.2) (0, x))‖ ≤ (CU + γ * Cp) * Cfd := by
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul hforce hp' (norm_nonneg _) (by positivity))
    have hterm₃ : ‖γ * ε * lapP (fun z => φ z.2) (0, x)‖ ≤
        γ * ε * ((d : ℝ) * Citer) := by
      calc
        _ = γ * ε * ‖lapP (fun z => φ z.2) (0, x)‖ := by
          simp [Real.norm_eq_abs, abs_of_pos hγ, abs_of_pos hε]
        _ ≤ γ * ε * ((d : ℝ) * Citer) :=
          mul_le_mul_of_nonneg_left
            (densePairingStationaryLapPBound φ (hφ.1.of_le (by norm_num)) x |>.trans
              (mul_le_mul_of_nonneg_left (hCiter x hx) (by positivity))) (by positivity)
    have hadd : ‖-inner ℝ x.p (gradQ (fun z => φ z.2) (0, x)) +
          inner ℝ (gradient U x.q - γ • x.p) (gradP (fun z => φ z.2) (0, x)) +
          γ * ε * lapP (fun z => φ z.2) (0, x)‖ ≤
        Cp * Cfd + (CU + γ * Cp) * Cfd + γ * ε * ((d : ℝ) * Citer) := by
      calc
        _ ≤ ‖-inner ℝ x.p (gradQ (fun z => φ z.2) (0, x))‖ +
            ‖inner ℝ (gradient U x.q - γ • x.p) (gradP (fun z => φ z.2) (0, x))‖ +
            ‖γ * ε * lapP (fun z => φ z.2) (0, x)‖ := by
          calc
            _ ≤ ‖-inner ℝ x.p (gradQ (fun z => φ z.2) (0, x)) +
                inner ℝ (gradient U x.q - γ • x.p) (gradP (fun z => φ z.2) (0, x))‖ +
                ‖γ * ε * lapP (fun z => φ z.2) (0, x)‖ := norm_add_le _ _
            _ ≤ _ := add_le_add (norm_add_le _ _) (le_refl _)
        _ ≤ _ := by rw [norm_neg]; exact add_le_add (add_le_add hterm₁ hterm₂) hterm₃
    simpa [adjOp, Cop] using hadd
  · rw [densePairingStationaryAdjOpZeroOutside U γ ε φ hφ x (by simpa [K] using hx)]
    simp [Cop, hCop0]

private theorem densePairingPhaseFunctionZeroOutside {d : ℕ}
    (φ : Phase d → ℝ) (x : Phase d) (hx : x ∉ tsupport φ) : φ x = 0 := by
  by_contra hne
  exact hx (subset_tsupport _ (by simpa [Function.mem_support] using hne))

private noncomputable def densePairingScalarCoefficient {d : ℕ} (U : Pos d → ℝ)
    (γ ε : ℝ) (κ : Phase d → ℝ) (φ : Phase d → ℝ) (x : Phase d) : ℝ :=
  adjOp U γ ε (fun z => φ z.2) (0, x) - κ x * φ x

private theorem densePairingMemLpTopBound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f : α → ℝ) (hf : MemLp f ⊤ μ) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ (eLpNorm f ⊤ μ).toReal := by
  have htop : eLpNorm f ⊤ μ = eLpNormEssSup f μ :=
    eLpNorm_exponent_top hf.aestronglyMeasurable
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  have hreal := ENNReal.toReal_mono
    (ne_of_lt (by rw [← htop]; exact hf.eLpNorm_lt_top)) hx
  rw [← htop] at hreal
  simpa using hreal

private theorem densePairingStationaryCoefficientBound {d : ℕ}
    (_hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (_hConf : QuadraticallyConfined U) (κ : Phase d → ℝ)
    (hκ : MemLp κ ⊤ volume) (φ : Phase d → ℝ) (hφ : IsPhaseTest φ) :
    ∃ C : ℝ, 0 ≤ C ∧
      AEStronglyMeasurable (densePairingScalarCoefficient U γ ε κ φ) (gibbs U ε) ∧
      ∀ᵐ x ∂gibbs U ε,
        ‖densePairingScalarCoefficient U γ ε κ φ x‖ ≤ C := by
  let μ : Measure (Phase d) := gibbs U ε
  have hμle : μ ≤ volume := densePart_gibbsLeVolume U ε hε hU0
  letI instDensePairingCoefficientGibbsFinite : IsFiniteMeasure μ :=
    ⟨by
      have hmass := kineticDivergenceFiniteWeight _hd U ε hε hLip hU0 _hConf
      simpa [μ, GKEK.gibbsTotalMass] using hmass.1⟩
  let K : Set (Phase d) := tsupport φ
  have hK : IsCompact K := by dsimp [K]; exact hφ.2.isCompact
  obtain ⟨Cop, hCop0, hOpBound⟩ := densePairingStationaryAdjOpBound U γ ε hγ hε hLip φ hφ
  obtain ⟨Cφ, hCφ0, hCφ⟩ := densePairingContinuousNormBoundOnCompact hK φ hφ.1.continuous
  have hφBound : ∀ x, ‖φ x‖ ≤ Cφ := by
    intro x
    by_cases hx : x ∈ K
    · exact hCφ x hx
    · rw [densePairingPhaseFunctionZeroOutside φ x (by simpa [K] using hx)]
      simpa using hCφ0
  have hκBound := densePairingMemLpTopBound κ hκ
  let Cκ : ℝ := (eLpNorm κ ⊤ volume).toReal
  let C : ℝ := Cop + Cκ * Cφ
  have hC0 : 0 ≤ C := by
    dsimp [C, Cκ]
    positivity
  have hOmeas : Measurable (fun x : Phase d => adjOp U γ ε (fun z => φ z.2) (0, x)) := by
    have hGradU0 : Measurable (gradient U) := by
      change Measurable (fun q => (InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ U q))
      exact (InnerProductSpace.toDual ℝ (Pos d)).symm.continuous.measurable.comp
        (measurable_fderiv ℝ U)
    have hqφ : Continuous (fun x : Phase d => Phase.q (gradient φ x)) := by
      have hgradφ : Continuous (gradient φ) := by
        change Continuous (fun x => (InnerProductSpace.toDual ℝ (Phase d)).symm
          (fderiv ℝ φ x))
        exact (InnerProductSpace.toDual ℝ (Phase d)).symm.continuous.comp
          (hφ.1.continuous_fderiv (by norm_num))
      have hq : Continuous (Phase.q : Phase d → Pos d) := by
        change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).1)
        fun_prop
      exact hq.comp hgradφ
    have hpφ : Continuous (fun x : Phase d => Phase.p (gradient φ x)) := by
      have hgradφ : Continuous (gradient φ) := by
        change Continuous (fun x => (InnerProductSpace.toDual ℝ (Phase d)).symm
          (fderiv ℝ φ x))
        exact (InnerProductSpace.toDual ℝ (Phase d)).symm.continuous.comp
          (hφ.1.continuous_fderiv (by norm_num))
      have hp : Continuous (Phase.p : Phase d → Pos d) := by
        change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).2)
        fun_prop
      exact hp.comp hgradφ
    have hgradU : Measurable (fun x : Phase d => gradient U x.q) := by
      have hq : Measurable (Phase.q : Phase d → Pos d) := by
        change Measurable (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).1)
        exact (continuous_fst.comp (WithLp.prod_continuous_ofLp (2 : ℝ≥0∞)
          (Pos d) (Pos d))).measurable
      exact hGradU0.comp hq
    have hQ : Measurable (fun x : Phase d => gradQ (fun z => φ z.2) (0, x)) := by
      convert hqφ.measurable using 1
      funext x
      exact densePairingStationaryGradQ_eq_phaseQ_gradient φ
        (hφ.1.of_le (by norm_num)) x
    have hP : Measurable (fun x : Phase d => gradP (fun z => φ z.2) (0, x)) := by
      convert hpφ.measurable using 1
      funext x
      exact densePairingStationaryGradP_eq_phaseP_gradient φ
        (hφ.1.of_le (by norm_num)) x
    have hLap := (densePairingStationaryLapPContinuous φ (hφ.1.of_le (by norm_num))).measurable
    have hp : Measurable (fun x : Phase d => x.p) := by
      change Measurable (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).2)
      exact (continuous_snd.comp (WithLp.prod_continuous_ofLp (2 : ℝ≥0∞)
        (Pos d) (Pos d))).measurable
    change Measurable (fun x =>
      -inner ℝ x.p (gradQ (fun z => φ z.2) (0, x)) +
        inner ℝ (gradient U x.q - γ • x.p) (gradP (fun z => φ z.2) (0, x)) +
        γ * ε * lapP (fun z => φ z.2) (0, x))
    fun_prop
  have hBmeas : AEStronglyMeasurable (densePairingScalarCoefficient U γ ε κ φ) μ := by
    have hκμ : AEStronglyMeasurable κ μ := hκ.aestronglyMeasurable.mono_measure hμle
    have hOpμ : AEStronglyMeasurable
        (fun x => adjOp U γ ε (fun z => φ z.2) (0, x)) μ :=
      hOmeas.aestronglyMeasurable.mono_measure hμle
    have hφμ : AEStronglyMeasurable φ μ := hφ.1.continuous.aestronglyMeasurable
    change AEStronglyMeasurable
      (fun x => adjOp U γ ε (fun z => φ z.2) (0, x) - κ x * φ x) μ
    exact hOpμ.sub (hκμ.mul hφμ)
  have hκBoundμ : ∀ᵐ x ∂μ, ‖κ x‖ ≤ (eLpNorm κ ⊤ volume).toReal :=
    (Measure.absolutelyContinuous_of_le hμle) hκBound
  have hBbound : ∀ᵐ x ∂μ,
      ‖densePairingScalarCoefficient U γ ε κ φ x‖ ≤ C := by
    filter_upwards [hκBoundμ] with x hκx
    by_cases hx : x ∈ K
    · have hmul : ‖κ x * φ x‖ ≤ Cκ * Cφ := by
        rw [norm_mul]
        exact mul_le_mul hκx (hφBound x) (norm_nonneg _) (by dsimp [Cκ]; positivity)
      change ‖adjOp U γ ε (fun z => φ z.2) (0, x) - κ x * φ x‖ ≤ C
      calc
        _ ≤ ‖adjOp U γ ε (fun z => φ z.2) (0, x)‖ + ‖κ x * φ x‖ := norm_sub_le _ _
        _ ≤ Cop + Cκ * Cφ := add_le_add (hOpBound x) hmul
        _ = C := rfl
    · have hφx : φ x = 0 := densePairingPhaseFunctionZeroOutside φ x (by simpa [K] using hx)
      have hOx : adjOp U γ ε (fun z => φ z.2) (0, x) = 0 :=
        densePairingStationaryAdjOpZeroOutside U γ ε φ hφ x (by simpa [K] using hx)
      change ‖adjOp U γ ε (fun z => φ z.2) (0, x) - κ x * φ x‖ ≤ C
      simpa [hOx, hφx, C, Cκ] using hC0
  refine ⟨C, hC0, hBmeas, ?_⟩
  simpa [μ] using hBbound

private theorem densePairingTensorWeakIdentity {d : ℕ}
    (U : Pos d → ℝ) (γ ε T : ℝ) (f : Phase d → ℝ)
    (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ) (u : ℝ → Phase d → ℝ)
    (hT : 0 < T) (hweak : LionsWeakForm U γ ε T f g κ u)
    (hGibbsFinite : IsFiniteMeasure (gibbs U ε))
    (φ : Phase d → ℝ) (hφ : IsPhaseTest φ)
    (F C E : ℝ → ℝ)
    (hF : IntervalIntegrable F volume 0 T)
    (hC : IntervalIntegrable C volume 0 T)
    (hE : IntervalIntegrable E volume 0 T)
    (hFprod : Integrable (fun z : ℝ × Phase d => u z.1 z.2 * φ z.2)
      ((volume.restrict (Ioo 0 T)).prod (gibbs U ε)))
    (hCprod : Integrable (fun z : ℝ × Phase d =>
      u z.1 z.2 * densePairingScalarCoefficient U γ ε κ φ z.2)
      ((volume.restrict (Ioo 0 T)).prod (gibbs U ε)))
    (hEprod : Integrable (fun z : ℝ × Phase d => g z * φ z.2)
      ((volume.restrict (Ioo 0 T)).prod (gibbs U ε)))
    (hFae : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      F t = ∫ x, u t x * φ x ∂gibbs U ε)
    (hCae : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      C t = ∫ x, u t x * densePairingScalarCoefficient U γ ε κ φ x ∂gibbs U ε)
    (hEae : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      E t = ∫ x, g (t, x) * φ x ∂gibbs U ε)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hθT : tsupport θ ⊆ Iio T) :
    (∫ t in (0 : ℝ)..T, -F t * deriv θ t) =
      (∫ t in (0 : ℝ)..T, (C t + E t) * θ t) +
        (∫ x, f x * φ x ∂gibbs U ε) * θ 0 := by
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  let μx : Measure (Phase d) := gibbs U ε
  letI instDensePairingTensorGibbsFinite : IsFiniteMeasure μx := by
    simpa [μx] using hGibbsFinite
  have hFslice := (integrable_prod_iff hFprod.aestronglyMeasurable).mp hFprod
  have hCslice := (integrable_prod_iff hCprod.aestronglyMeasurable).mp hCprod
  have hEslice := (integrable_prod_iff hEprod.aestronglyMeasurable).mp hEprod
  have htest : IsFiniteStripCauchyTest T
      (fun z : ℝ × Phase d => θ z.1 * φ z.2) :=
    densePairing_tensorFiniteStripTest T θ φ hθ hθc hθT hφ
  have hweakθ := hweak (fun z : ℝ × Phase d => θ z.1 * φ z.2) htest
  simp only [gibbsAdjointTestOperator] at hweakθ
  have hscalarIntegrand :
      ∀ᵐ t ∂μt,
        (∫ x, u t x * (-dT (fun z : ℝ × Phase d => θ z.1 * φ z.2) (t, x) -
          adjOp U γ ε (fun z => θ z.1 * φ z.2) (t, x) +
          κ x * (θ t * φ x)) ∂μx) =
          -deriv θ t * F t - θ t * C t := by
    filter_upwards [hFae, hCae, hFslice.1, hCslice.1] with t hFt hCt hFti hCti
    have hpoint : ∀ x,
        u t x * (-dT (fun z : ℝ × Phase d => θ z.1 * φ z.2) (t, x) -
          adjOp U γ ε (fun z => θ z.1 * φ z.2) (t, x) +
          κ x * (θ t * φ x)) =
          (-deriv θ t) * (u t x * φ x) -
            θ t * (u t x * densePairingScalarCoefficient U γ ε κ φ x) := by
      intro x
      rw [densePairing_dT_tensor θ φ t x,
        densePairing_adjOp_tensor U γ ε θ φ hφ.1 t x]
      have hstat : adjOp U γ ε (fun z => φ z.2) (t, x) =
          adjOp U γ ε (fun z => φ z.2) (0, x) := by
        simp [adjOp, gradQ, gradP, lapP]
      rw [hstat]
      dsimp [densePairingScalarCoefficient]
      ring
    calc
      _ = ∫ x, (-deriv θ t) * (u t x * φ x) -
            θ t * (u t x * densePairingScalarCoefficient U γ ε κ φ x) ∂μx := by
              apply integral_congr_ae
              filter_upwards with x
              exact hpoint x
      _ = -deriv θ t * (∫ x, u t x * φ x ∂μx) -
            θ t * (∫ x, u t x * densePairingScalarCoefficient U γ ε κ φ x ∂μx) := by
              rw [integral_sub (hFti.const_mul _) (hCti.const_mul _),
                integral_const_mul, integral_const_mul]
      _ = -deriv θ t * F t - θ t * C t := by rw [← hFt, ← hCt]
  have hsourceIntegrand :
      ∀ᵐ t ∂μt,
        (∫ x, g (t, x) * (θ t * φ x) ∂μx) = θ t * E t := by
    filter_upwards [hEae, hEslice.1] with t hEt hEti
    calc
      _ = ∫ x, θ t * (g (t, x) * φ x) ∂μx := by
        apply integral_congr_ae
        filter_upwards with x
        ring
      _ = θ t * (∫ x, g (t, x) * φ x ∂μx) := integral_const_mul _ _
      _ = θ t * E t := by rw [← hEt]
  have htimeWeak :
      (∫ t in (0 : ℝ)..T, (-deriv θ t * F t - θ t * C t)) =
        (∫ t in (0 : ℝ)..T, θ t * E t) +
          (∫ x, f x * φ x ∂μx) * θ 0 := by
    have hleft : (∫ t in Ioo 0 T, ∫ x,
        u t x * (-dT (fun z : ℝ × Phase d => θ z.1 * φ z.2) (t, x) -
          adjOp U γ ε (fun z => θ z.1 * φ z.2) (t, x) + κ x * (θ t * φ x)) ∂μx ∂volume) =
        ∫ t in (0 : ℝ)..T, (-deriv θ t * F t - θ t * C t) := by
      rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
      apply integral_congr_ae
      filter_upwards [hscalarIntegrand] with t ht
      exact ht
    have hright : (∫ t in Ioo 0 T, ∫ x, g (t, x) * (θ t * φ x) ∂μx ∂volume) =
        ∫ t in (0 : ℝ)..T, θ t * E t := by
      rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
      apply integral_congr_ae
      filter_upwards [hsourceIntegrand] with t ht
      exact ht
    have htraceFactor :
        (∫ x, f x * (θ (0, x).1 * φ (0, x).2) ∂μx) =
          (∫ x, f x * φ x ∂μx) * θ 0 := by
      calc
        _ = ∫ x, θ 0 * (f x * φ x) ∂μx := by
          apply integral_congr_ae
          filter_upwards with x
          ring
        _ = θ 0 * (∫ x, f x * φ x ∂μx) := integral_const_mul _ _
        _ = _ := by ring
    have hweak' := hweakθ
    rw [hleft, hright, htraceFactor] at hweak'
    exact hweak'
  have hFactor :
      (∫ t in (0 : ℝ)..T, -F t * deriv θ t) =
        (∫ t in (0 : ℝ)..T, (C t + E t) * θ t) +
          (∫ x, f x * φ x ∂μx) * θ 0 := by
    have hleftint : IntervalIntegrable (fun t => F t * deriv θ t) volume 0 T :=
      hF.mul_continuousOn (hθ.continuous_deriv (by norm_num)).continuousOn
    have hCθ : IntervalIntegrable (fun t => θ t * C t) volume 0 T :=
      hC.continuousOn_mul hθ.continuous.continuousOn
    have hEθ : IntervalIntegrable (fun t => θ t * E t) volume 0 T :=
      hE.continuousOn_mul hθ.continuous.continuousOn
    have hsumSplit : (∫ t in (0 : ℝ)..T, (C t + E t) * θ t) =
        (∫ t in (0 : ℝ)..T, θ t * C t) + (∫ t in (0 : ℝ)..T, θ t * E t) := by
      rw [show (fun t => (C t + E t) * θ t) =
        (fun t => θ t * C t + θ t * E t) by funext t; ring]
      rw [intervalIntegral.integral_add hCθ hEθ]
    have hweak'' := htimeWeak
    rw [show (fun t => -deriv θ t * F t - θ t * C t) =
      (fun t => -F t * deriv θ t - θ t * C t) by funext t; ring] at hweak''
    rw [show (fun t => -F t * deriv θ t - θ t * C t) =
      (fun t => -(F t * deriv θ t) - θ t * C t) by funext t; ring] at hweak''
    have hleftSplit : (∫ t in (0 : ℝ)..T, -(F t * deriv θ t) - θ t * C t) =
        (∫ t in (0 : ℝ)..T, -(F t * deriv θ t)) -
          (∫ t in (0 : ℝ)..T, θ t * C t) :=
      intervalIntegral.integral_sub hleftint.neg hCθ
    rw [hleftSplit] at hweak''
    rw [show (fun t => -F t * deriv θ t) =
      (fun t => -(F t * deriv θ t)) by funext t; ring]
    linarith [hweak'', hsumSplit]
  exact hFactor


private theorem densePairingLocallyMemLpToIntegrableOn {d : ℕ}
    {D : Set (ℝ × Phase d)} (hD : IsOpen D)
    (f : ℝ × Phase d → Pos d)
    (hf : GKEK.LocallyMemLpOn volume D f) : LocallyIntegrableOn f D volume := by
  rw [locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  have hmem := hf K hK hKD
  have hKfinite : volume K < (∞ : ℝ≥0∞) := hK.measure_lt_top
  letI instDensePairingGradientFiniteOnCompact : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hKfinite⟩
  exact hmem.integrable (by norm_num)

private theorem densePairingWeakGradientUnique {d : ℕ}
    {D : Set (ℝ × Phase d)} (hD : IsOpen D)
    {u : ℝ × Phase d → ℝ} {G₁ G₂ : ℝ × Phase d → Pos d}
    (h₁ : HasWeakMomentumGradientSpacetimeOn D u G₁)
    (h₂ : HasWeakMomentumGradientSpacetimeOn D u G₂) :
    G₁ =ᵐ[volume.restrict D] G₂ := by
  have hcomponent (i : Fin d) :
      ∀ᵐ z ∂volume, z ∈ D → G₁ z i = G₂ z i := by
    have hlocCoord (G : ℝ × Phase d → Pos d)
        (hG : GKEK.LocallyMemLpOn volume D G) :
        LocallyIntegrableOn (fun z => G z i) D volume := by
      rw [locallyIntegrableOn_iff hD.isLocallyClosed]
      intro K hKD hK
      have hKmem := hG K hK hKD
      have hKfinite : volume K < (∞ : ℝ≥0∞) := hK.measure_lt_top
      letI instDensePairingComponentFiniteOnCompact : IsFiniteMeasure (volume.restrict K) :=
        ⟨by simpa using hKfinite⟩
      have hKcoord : MemLp (fun z => G z i) 2 (volume.restrict K) := by
        change MemLp (fun z => EuclideanSpace.proj (𝕜 := ℝ) i (G z))
          2 (volume.restrict K)
        exact hKmem.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
      exact hKcoord.integrable (by norm_num)
    have hloc : LocallyIntegrableOn (fun z => G₁ z i - G₂ z i) D volume :=
      (hlocCoord G₁ h₁.2.2.2.1).sub (hlocCoord G₂ h₂.2.2.2.1)
    have hdiff : ∀ᵐ z ∂volume, z ∈ D → G₁ z i - G₂ z i = 0 :=
      hD.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (by
        intro ψ hψsmooth hψcompact hψsupport
        have hprod (G : ℝ × Phase d → Pos d)
            (hG : LocallyIntegrableOn (fun z => G z i) D volume) :
            Integrable (fun z => G z i * ψ z) volume := by
          have hlocprod : LocallyIntegrableOn (fun z => G z i * ψ z) D volume :=
            hG.mul_continuousOn hψsmooth.continuous.continuousOn hD.isLocallyClosed
          have hprodK : IntegrableOn (fun z => G z i * ψ z) (tsupport ψ) volume :=
            hlocprod.integrableOn_compact_subset hψsupport hψcompact
          have hsupp : Function.support (fun z => G z i * ψ z) ⊆ tsupport ψ := by
            intro z hz
            apply subset_tsupport ψ
            apply Function.mem_support.mpr
            intro hψz
            apply hz
            simp [hψz]
          exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hprodK
        have hG₁i : LocallyIntegrableOn (fun z => G₁ z i) D volume :=
          hlocCoord G₁ h₁.2.2.2.1
        have hG₂i : LocallyIntegrableOn (fun z => G₂ z i) D volume :=
          hlocCoord G₂ h₂.2.2.2.1
        have hprod₁ := hprod G₁ hG₁i
        have hprod₂ := hprod G₂ hG₂i
        have hEq₁ := h₁.2.2.2.2 ψ ⟨hψsmooth, hψcompact⟩ hψsupport i
        have hEq₂ := h₂.2.2.2.2 ψ ⟨hψsmooth, hψcompact⟩ hψsupport i
        have hzero : ∫ z, ψ z • (G₁ z i - G₂ z i) ∂volume = 0 := by
          have hset : ∫ z in D, (G₁ z i - G₂ z i) * ψ z ∂volume = 0 := by
            rw [show (fun z => (G₁ z i - G₂ z i) * ψ z) =
              (fun z => G₁ z i * ψ z - G₂ z i * ψ z) by funext z; ring]
            rw [integral_sub hprod₁.integrableOn hprod₂.integrableOn]
            have hEq₁' : (∫ z in D, G₁ z i * ψ z ∂volume) =
                -(∫ z in D, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume) := by
              linarith [hEq₁]
            have hEq₂' : (∫ z in D, G₂ z i * ψ z ∂volume) =
                -(∫ z in D, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume) := by
              linarith [hEq₂]
            rw [hEq₁', hEq₂']
            ring
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)]
          · simpa [smul_eq_mul, mul_comm] using hset
          · intro z hz
            have hψz : ψ z = 0 :=
              image_eq_zero_of_notMem_tsupport (fun hs => hz (hψsupport hs))
            simp [hψz]
        exact hzero)
    filter_upwards [hdiff] with z hz
    intro hzD
    exact sub_eq_zero.mp (hz hzD)
  have hAll : ∀ᵐ z ∂volume, ∀ i, z ∈ D → G₁ z i = G₂ z i :=
    ae_all_iff.2 hcomponent
  apply (ae_restrict_iff' hD.measurableSet).2
  filter_upwards [hAll] with z hz
  intro hzD
  ext i
  exact hz i hzD

private theorem densePairingGibbsFinite {d : ℕ} (hd : 1 ≤ d)
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q) (hConf : QuadraticallyConfined U) :
    IsFiniteMeasure (gibbs U ε) := by
  have hmass := kineticDivergenceFiniteWeight hd U ε hε hLip hU0 hConf
  refine ⟨?_⟩
  simpa [GKEK.gibbsTotalMass] using hmass.1

private theorem densePairingGibbsStripLeVolume {d : ℕ}
    (T : ℝ) (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hU0 : ∀ q, 0 ≤ U q) :
    (volume.restrict (Ioo 0 T)).prod (gibbs U ε) ≤
      volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) := by
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  let μx : Measure (Phase d) := gibbs U ε
  let D : Set (ℝ × Phase d) := Ioo 0 T ×ˢ Set.univ
  have hμxle : μx ≤ volume := densePart_gibbsLeVolume U ε hε hU0
  have hνeq : μt.prod (volume : Measure (Phase d)) = volume.restrict D := by
    dsimp [μt, D]
    rw [Measure.restrict_prod_eq_prod_univ, Measure.volume_eq_prod]
  calc
    μt.prod μx ≤ μt.prod (volume : Measure (Phase d)) :=
      Measure.prod_mono le_rfl hμxle
    _ = volume.restrict D := hνeq

set_option linter.style.haveILetI false in
/-- The dense test pairings step in the proof of the weakly continuous representative with strong
initial trace: assemble the bound and energy identity with the graph-space gradient, using
uniqueness of the weak momentum gradient to keep one gradient witness for both conclusions. -/
theorem lionsDenseTestPairingBoundsEnergy {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U)
    (u : ℝ → Phase d → ℝ) (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ)
    (κ : Phase d → ℝ) (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hweak : GKEK.LionsWeakForm U γ ε T f g κ u) :
    ∃ S₀ : Set ℝ, S₀ ⊆ Ioo 0 T ∧
      (volume.restrict (Ioo 0 T)) S₀ᶜ = 0 ∧
      ∃ G : ℝ × Phase d → Pos d,
        MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (gibbs U ε)) ∧
        HasWeakMomentumGradientSpacetimeOn (Ioo 0 T ×ˢ Set.univ)
          (Function.uncurry u) G ∧
        ∀ t : ℝ, t ∈ S₀ →
          MemLp (u t) 2 (gibbs U ε) ∧
          (∀ᵐ x ∂gibbs U ε,
            |u t x| ≤ (eLpNorm f ⊤ volume).toReal +
              t * (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal) ∧
          (1 / 2) * ∫ x, (u t x) ^ 2 ∂gibbs U ε +
              ∫ s in Ioo 0 t,
                (γ * ε * ∫ x, ‖G (s, x)‖ ^ 2 ∂gibbs U ε +
                  ∫ x, κ x * (u s x) ^ 2 ∂gibbs U ε) ∂volume =
            (1 / 2) * ∫ x, f x ^ 2 ∂gibbs U ε +
              ∫ s in Ioo 0 t, ∫ x, g (s, x) * u s x ∂gibbs U ε ∂volume := by
  obtain ⟨hbound, G₀, hG₀weak, henergy⟩ :=
    lionsBounds hd U γ ε T hγ hε hT hLip hU0 hConf f g κ u hdata hgraph hweak
  obtain ⟨G₁, huMem, hG₁mem, hG₁weak⟩ := hgraph
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  let μx : Measure (Phase d) := gibbs U ε
  let μst : Measure (ℝ × Phase d) := μt.prod μx
  let D : Set (ℝ × Phase d) := Ioo 0 T ×ˢ Set.univ
  have hD : IsOpen D := by
    dsimp [D]
    exact isOpen_Ioo.prod isOpen_univ
  have hμxle : μx ≤ volume := densePart_gibbsLeVolume U ε hε hU0
  have hνeq : μt.prod (volume : Measure (Phase d)) = volume.restrict D := by
    dsimp [μt, D]
    rw [Measure.restrict_prod_eq_prod_univ, Measure.volume_eq_prod]
  have hμstle : μst ≤ volume.restrict D := by
    dsimp [μst]
    calc
      μt.prod μx ≤ μt.prod (volume : Measure (Phase d)) :=
        Measure.prod_mono le_rfl hμxle
      _ = volume.restrict D := hνeq
  have hG₀eqG₁ : G₀ =ᵐ[volume.restrict D] G₁ :=
    densePairingWeakGradientUnique hD hG₀weak hG₁weak
  have hG₀eqG₁st : G₀ =ᵐ[μst] G₁ :=
    hG₀eqG₁.filter_mono (MeasureTheory.ae_mono hμstle)
  have hG₀mem : MemLp G₀ 2 μst :=
    (MeasureTheory.memLp_congr_ae hG₀eqG₁st).2 hG₁mem
  have hG₀weakD : HasWeakMomentumGradientSpacetimeOn D (Function.uncurry u) G₀ := by
    simpa [D] using hG₀weak
  have hG₁weakD : HasWeakMomentumGradientSpacetimeOn D (Function.uncurry u) G₁ := by
    simpa [D] using hG₁weak
  have hG₁mem' : MemLp G₁ 2 μst := by simpa [μst, μt, μx] using hG₁mem
  have hG₀mem' : MemLp G₀ 2 μst := by simpa [μst, μt, μx] using hG₀mem
  have hboundProd : ∀ᵐ z ∂(μt.prod volume),
      |u z.1 z.2| ≤ (eLpNorm f ⊤ volume).toReal +
        z.1 * (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal := by
    exact Filter.Eventually.filter_mono
      (MeasureTheory.ae_mono (le_of_eq hνeq)) hbound
  have hboundSlice : ∀ᵐ t ∂μt, ∀ᵐ x ∂volume,
      |u t x| ≤ (eLpNorm f ⊤ volume).toReal +
        t * (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal :=
    MeasureTheory.Measure.ae_ae_of_ae_prod hboundProd
  have hmeasSlice : ∀ᵐ t ∂μt, AEStronglyMeasurable (u t) μx := by
    letI instDensePairingGibbsSFinite : SFinite μx := by
      dsimp [μx, GKEK.gibbs]
      infer_instance
    have h := huMem.aestronglyMeasurable.prodMk_left
    simpa [μt, μx, Function.uncurry] using h
  letI instDensePairingGibbsFinite : IsFiniteMeasure μx :=
    densePairingGibbsFinite hd U ε hε hLip hU0 hConf
  let S₀ : Set ℝ := {t |
    t ∈ Ioo 0 T ∧
      (∀ᵐ x ∂μx,
        |u t x| ≤ (eLpNorm f ⊤ volume).toReal +
          t * (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal) ∧
      (1 / 2) * ∫ x, (u t x) ^ 2 ∂μx +
          ∫ s in Ioo 0 t,
            (γ * ε * ∫ x, ‖G₀ (s, x)‖ ^ 2 ∂μx +
              ∫ x, κ x * (u s x) ^ 2 ∂μx) ∂volume =
        (1 / 2) * ∫ x, f x ^ 2 ∂μx +
          ∫ s in Ioo 0 t, ∫ x, g (s, x) * u s x ∂μx ∂volume ∧
      AEStronglyMeasurable (u t) μx}
  have hS₀ae : ∀ᵐ t ∂μt, t ∈ S₀ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hboundSlice, henergy,
      hmeasSlice] with t htI htbound hten htm
    refine ⟨htI, ?_, hten, htm⟩
    exact htbound.filter_mono (ae_mono hμxle)
  refine ⟨S₀, ?_, ?_, ⟨G₀, ?_, ?_, ?_⟩⟩
  · intro t ht
    exact ht.1
  · have hzero : μt S₀ᶜ = 0 := by
      exact ae_iff.mp hS₀ae
    simpa [μt, Measure.restrict_apply] using hzero
  · simpa [μst, μt, μx] using hG₀mem
  · simpa [D] using hG₀weak
  · intro t ht
    rcases ht with ⟨htI, htu, hten, htm⟩
    have hboundNorm : ∀ᵐ x ∂μx,
        ‖u t x‖ ≤ (eLpNorm f ⊤ volume).toReal +
          t * (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal := by
      filter_upwards [htu] with x hx
      simpa [Real.norm_eq_abs] using hx
    refine ⟨MemLp.of_bound htm _ hboundNorm, htu, hten⟩

/-- The dense test pairings step in the proof of the weakly continuous representative with strong
initial trace (smooth-family argument): construct one countable family of smooth compactly supported
phase tests that is dense in weighted Gibbs `L²`. -/
theorem lionsDenseTestPairingSmoothFamily {d : ℕ} (U : Pos d → ℝ)
    (ε : ℝ) (hε : 0 < ε) (hU0 : ∀ q, 0 ≤ U q) :
    ∃ D : Set (Phase d → ℝ), D.Countable ∧
      (∀ φ ∈ D, IsPhaseTest φ) ∧
      (∀ ψ : Lp ℝ 2 (gibbs U ε), ∀ η : ℝ, 0 < η →
        ∃ φ ∈ D, eLpNorm (fun x => ψ x - φ x) 2 (gibbs U ε) < ENNReal.ofReal η) := by
  let μ : Measure (Phase d) := gibbs U ε
  have hμle : μ ≤ volume := by
    dsimp [μ]
    exact densePart_gibbsLeVolume U ε hε hU0
  have hμloc : IsFiniteMeasureOnCompacts μ := by
    refine ⟨?_⟩
    intro K hK
    exact lt_of_le_of_lt (hμle K) hK.measure_lt_top
  letI instDensePhaseTestsFiniteOnCompacts : IsFiniteMeasureOnCompacts μ := hμloc
  letI instDensePhaseTestsOneLeTwo : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  letI instDensePhaseTestsTwoNeTop : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have hSmooth : Dense {y : Lp ℝ 2 μ | ∃ φ : Phase d → ℝ,
      y =ᵐ[μ] φ ∧ HasCompactSupport φ ∧ ContDiff ℝ ∞ φ} := by
    exact Lp.dense_hasCompactSupport_contDiff (E := Phase d) (F := ℝ) (μ := μ)
      (p := (2 : ℝ≥0∞)) (by simp)
  letI instDensePhaseTestsLpSecondCountable : SecondCountableTopology (Lp ℝ 2 μ) :=
    Lp.SecondCountableTopology
  obtain ⟨D₀, hD₀sub, hD₀count, hD₀dense⟩ := hSmooth.exists_countable_dense_subset
  letI instDensePhaseTestsSubtypeCountable : Countable {y : Lp ℝ 2 μ // y ∈ D₀} :=
    hD₀count.to_subtype
  let rep : {y : Lp ℝ 2 μ // y ∈ D₀} → Phase d → ℝ := fun y =>
    Classical.choose (hD₀sub y.2)
  have hrep (y : {y : Lp ℝ 2 μ // y ∈ D₀}) :
      y.1 =ᵐ[μ] rep y ∧ HasCompactSupport (rep y) ∧ ContDiff ℝ ∞ (rep y) :=
    Classical.choose_spec (hD₀sub y.2)
  let D : Set (Phase d → ℝ) := Set.range rep
  have hDcount : D.Countable := by
    exact Set.countable_range rep
  have hDtests : ∀ φ ∈ D, IsPhaseTest φ := by
    rintro φ ⟨y, rfl⟩
    exact ⟨(hrep y).2.2, (hrep y).2.1⟩
  have hDdense : ∀ ψ : Lp ℝ 2 μ, ∀ η : ℝ, 0 < η →
      ∃ φ ∈ D, eLpNorm (fun x => ψ x - φ x) 2 μ < ENNReal.ofReal η := by
    intro ψ η hη
    obtain ⟨y, hy, hydist⟩ := hD₀dense.exists_dist_lt ψ hη
    let y' : {y : Lp ℝ 2 μ // y ∈ D₀} := ⟨y, hy⟩
    refine ⟨rep y', ⟨y', rfl⟩, ?_⟩
    have hclass : y =ᵐ[μ] rep y' := (hrep y').1
    have hdiff : eLpNorm (fun x => ψ x - rep y' x) 2 μ =
        eLpNorm ((ψ : Lp ℝ 2 μ) - y) 2 μ := by
      calc
        eLpNorm (fun x => ψ x - rep y' x) 2 μ =
            eLpNorm (fun x => ψ x - y x) 2 μ := by
          apply eLpNorm_congr_ae
          filter_upwards [hclass] with x hx
          rw [← hx]
        _ = eLpNorm ((ψ : Lp ℝ 2 μ) - y) 2 μ :=
          eLpNorm_congr_ae (Lp.coeFn_sub ψ y).symm
    rw [hdiff]
    have hmem : MemLp ((ψ : Lp ℝ 2 μ) - y) 2 μ := Lp.memLp _
    have htop : eLpNorm ((ψ : Lp ℝ 2 μ) - y) 2 μ ≠ ⊤ := hmem.eLpNorm_ne_top
    have htopR : ENNReal.ofReal η ≠ ⊤ := ENNReal.ofReal_ne_top
    have hdiffLp : eLpNorm (fun x => ψ x - y x) 2 μ =
        eLpNorm ((ψ : Lp ℝ 2 μ) - y) 2 μ :=
      eLpNorm_congr_ae (Lp.coeFn_sub ψ y).symm
    have hrealFun : (eLpNorm (fun x => ψ x - y x) 2 μ).toReal < η := by
      have h' := hydist
      rw [Lp.dist_def] at h'
      change (eLpNorm ((ψ : Phase d → ℝ) - (y : Phase d → ℝ)) 2 μ).toReal < η
      exact h'
    have hrealLp :
        (eLpNorm ((ψ : Lp ℝ 2 μ) - y) 2 μ).toReal <
          (ENNReal.ofReal η).toReal := by
      rw [ENNReal.toReal_ofReal hη.le, ← hdiffLp]
      exact hrealFun
    exact (ENNReal.toReal_lt_toReal htop htopR).mp hrealLp
  exact ⟨D, hDcount, hDtests, hDdense⟩

/-- The dense test pairings step in the proof of the weakly continuous representative with strong
initial trace: the scalar Sobolev step turns an interior weak time derivative and its initial trace
into one Lipschitz representative on the closed strip. -/
theorem lionsDenseTestPairingScalarRepresentative {T M a₀ : ℝ}
    (hT : 0 < T) (hM : 0 ≤ M) (F A : ℝ → ℝ)
    (hF : IntervalIntegrable F volume 0 T)
    (hA : IntervalIntegrable A volume 0 T)
    (hInterior : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo 0 T →
      (∫ t in (0 : ℝ)..T, -F t * deriv θ t) =
        (∫ t in (0 : ℝ)..T, A t * θ t))
    (hBoundary : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      tsupport θ ⊆ Iio T →
      (∫ t in (0 : ℝ)..T, -F t * deriv θ t) =
        (∫ t in (0 : ℝ)..T, A t * θ t) + a₀ * θ 0)
    (hAbound : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), |A t| ≤ M) :
    ∃ FRep : ℝ → ℝ,
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), FRep t = F t) ∧
      FRep 0 = a₀ ∧
      ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        |FRep s - FRep t| ≤ M * |s - t| := by
  obtain ⟨FRep, _, hRep, _, _, hLip, hTrace, _⟩ :=
    GKEK.Internal.Std.sobolevIntervalChainRule (show (0 : ℝ) < T from hT)
      F A hF hA hInterior
  refine ⟨FRep, hRep, hTrace a₀ hBoundary, ?_⟩
  exact hLip M hM hAbound

private theorem densePairingScalarRepresentativesFromWeak {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U)
    (u : ℝ → Phase d → ℝ) (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ)
    (κ : Phase d → ℝ) (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hweak : GKEK.LionsWeakForm U γ ε T f g κ u) :
    ∀ φ : Phase d → ℝ, IsPhaseTest φ →
      ∃ FRep : ℝ → ℝ,
        (∀ᵐ t ∂volume.restrict (Ioo 0 T),
          FRep t = ∫ x, u t x * φ x ∂gibbs U ε) ∧
        FRep 0 = ∫ x, f x * φ x ∂gibbs U ε ∧
        ∃ L : ℝ, 0 ≤ L ∧
          ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
            |FRep s - FRep t| ≤ L * |s - t| := by
  intro φ hφ
  classical
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  let μx : Measure (Phase d) := gibbs U ε
  let μst : Measure (ℝ × Phase d) := μt.prod μx
  let D : Set (ℝ × Phase d) := Ioo 0 T ×ˢ Set.univ
  have hμtTop : μt Set.univ < ⊤ := by
    rw [show μt Set.univ = volume (Ioo 0 T) by
      simp [μt, Measure.restrict_apply]]
    exact measure_Ioo_lt_top
  letI instDensePairingScalarTimeFinite : IsFiniteMeasure μt := ⟨hμtTop⟩
  letI instDensePairingScalarSpaceFinite : IsFiniteMeasure μx :=
    densePairingGibbsFinite hd U ε hε hLip hU0 hConf
  letI instDensePairingScalarProductFinite : IsFiniteMeasure μst := inferInstance
  have hμstle : μst ≤ volume.restrict D := by
    dsimp [μst, μt, μx, D]
    exact densePairingGibbsStripLeVolume T U ε hε hU0
  have hboundU :=
    (lionsBounds hd U γ ε T hγ hε hT hLip hU0 hConf f g κ u hdata hgraph hweak).1
  have hgraphCopy := hgraph
  obtain ⟨Ggraph, huMem, _, _⟩ := hgraphCopy
  have huMeas : AEStronglyMeasurable (Function.uncurry u) μst := by
    simpa only [μst, μt, μx] using huMem.aestronglyMeasurable
  have hboundUst : ∀ᵐ z ∂μst,
      |u z.1 z.2| ≤ (eLpNorm f ⊤ volume).toReal +
        z.1 * (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal := by
    exact hboundU.filter_mono (MeasureTheory.ae_mono hμstle)
  have hTimeMem : ∀ᵐ z ∂μst, z.1 ∈ Ioo 0 T := by
    have hDmem : ∀ᵐ z ∂(volume.restrict D), z ∈ D :=
      ae_restrict_mem (by dsimp [D]; exact measurableSet_Ioo.prod MeasurableSet.univ)
    filter_upwards [hDmem.filter_mono (MeasureTheory.ae_mono hμstle)] with z hz
    exact hz.1
  let Cu : ℝ := (eLpNorm f ⊤ volume).toReal +
    T * (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal
  have hCu0 : 0 ≤ Cu := by
    dsimp [Cu]
    positivity
  have huBound : ∀ᵐ z ∂μst, ‖u z.1 z.2‖ ≤ Cu := by
    filter_upwards [hboundUst, hTimeMem] with z hz hzTime
    rw [Real.norm_eq_abs]
    calc
      |u z.1 z.2| ≤ (eLpNorm f ⊤ volume).toReal +
          z.1 * (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal := hz
      _ ≤ Cu := by
        dsimp [Cu]
        have htime : z.1 ≤ T := (le_of_lt hzTime.2)
        have hnorm : 0 ≤ (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal :=
          ENNReal.toReal_nonneg
        calc
          _ = z.1 * (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal +
              (eLpNorm f ⊤ volume).toReal := by ring
          _ ≤ T * (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal +
              (eLpNorm f ⊤ volume).toReal := by
            nlinarith [mul_le_mul_of_nonneg_right htime hnorm]
          _ = _ := by ring
  have hκ : MemLp κ ⊤ volume := by
    simpa [EssentiallyBoundedOn] using hdata.2.2.1
  obtain ⟨Cφ, hCφ0, hCφ⟩ :=
    densePairingContinuousNormBoundOnCompact hφ.2.isCompact φ hφ.1.continuous
  have hφBound : ∀ x, ‖φ x‖ ≤ Cφ := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · exact hCφ x hx
    · rw [densePairingPhaseFunctionZeroOutside φ x hx]
      simpa using hCφ0
  obtain ⟨CB, hCB0, hBMeas, hBBound⟩ :=
    densePairingStationaryCoefficientBound hd U γ ε hγ hε hLip hU0 hConf κ hκ φ hφ
  let B : Phase d → ℝ := densePairingScalarCoefficient U γ ε κ φ
  have hBtop : MemLp B ⊤ μx := by
    exact MemLp.of_bound hBMeas CB (by simpa [B] using hBBound)
  have hBtopst : MemLp (fun z : ℝ × Phase d => B z.2) ⊤ μst := by
    exact hBtop.comp_snd μt
  let CBst : ℝ := (eLpNorm (fun z : ℝ × Phase d => B z.2) ⊤ μst).toReal
  have hCBst0 : 0 ≤ CBst := by dsimp [CBst]; positivity
  have hBboundst := densePairingMemLpTopBound (fun z : ℝ × Phase d => B z.2) hBtopst
  have hgTop : MemLp g ⊤ (volume.restrict D) := by
    simpa [EssentiallyBoundedOn] using hdata.2.1
  have hgTopst : MemLp g ⊤ μst := hgTop.mono_measure hμstle
  let Cgst : ℝ := (eLpNorm g ⊤ μst).toReal
  have hCgst0 : 0 ≤ Cgst := by dsimp [Cgst]; positivity
  have hgBoundst := densePairingMemLpTopBound g hgTopst
  have hφMeas : AEStronglyMeasurable
      (fun z : ℝ × Phase d => φ z.2) μst := by
    exact (hφ.1.continuous.measurable.comp measurable_snd).aestronglyMeasurable
  have hBMeasst : AEStronglyMeasurable
      (fun z : ℝ × Phase d => B z.2) μst := hBtopst.aestronglyMeasurable
  have hgMeasst : AEStronglyMeasurable g μst := hgTopst.aestronglyMeasurable
  have hFprodMeas : AEStronglyMeasurable
      (fun z : ℝ × Phase d => u z.1 z.2 * φ z.2) μst := by
    exact (aestronglyMeasurable_congr
      (Filter.Eventually.of_forall fun z => (Function.uncurry_def u).symm ▸ rfl)).2
        (huMeas.mul hφMeas)
  have hCprodMeas : AEStronglyMeasurable
      (fun z : ℝ × Phase d => u z.1 z.2 * B z.2) μst := by
    exact (aestronglyMeasurable_congr
      (Filter.Eventually.of_forall fun z => (Function.uncurry_def u).symm ▸ rfl)).2
        (huMeas.mul hBMeasst)
  have hEprodMeas : AEStronglyMeasurable
      (fun z : ℝ × Phase d => g z * φ z.2) μst := hgMeasst.mul hφMeas
  have hFprod : Integrable
      (fun z : ℝ × Phase d => u z.1 z.2 * φ z.2) μst := by
    have hbound : ∀ᵐ z ∂μst, ‖u z.1 z.2 * φ z.2‖ ≤ Cu * Cφ := by
      filter_upwards [huBound] with z hz
      rw [norm_mul]
      exact mul_le_mul hz (hφBound z.2) (norm_nonneg _) (by positivity)
    have hmem : MemLp (fun z : ℝ × Phase d => u z.1 z.2 * φ z.2)
        (1 : ℝ≥0∞) μst := MemLp.of_bound hFprodMeas (Cu * Cφ) hbound
    exact hmem.integrable (by norm_num)
  have hCprod : Integrable
      (fun z : ℝ × Phase d => u z.1 z.2 * B z.2) μst := by
    have hbound : ∀ᵐ z ∂μst, ‖u z.1 z.2 * B z.2‖ ≤ Cu * CBst := by
      filter_upwards [huBound, hBboundst] with z hzU hzB
      rw [norm_mul]
      exact mul_le_mul hzU hzB (norm_nonneg _) (by positivity)
    have hmem : MemLp (fun z : ℝ × Phase d => u z.1 z.2 * B z.2)
        (1 : ℝ≥0∞) μst := MemLp.of_bound hCprodMeas (Cu * CBst) hbound
    exact hmem.integrable (by norm_num)
  have hEprod : Integrable
      (fun z : ℝ × Phase d => g z * φ z.2) μst := by
    have hbound : ∀ᵐ z ∂μst, ‖g z * φ z.2‖ ≤ Cgst * Cφ := by
      filter_upwards [hgBoundst] with z hz
      rw [norm_mul]
      exact mul_le_mul hz (hφBound z.2) (norm_nonneg _) (by positivity)
    have hmem : MemLp (fun z : ℝ × Phase d => g z * φ z.2)
        (1 : ℝ≥0∞) μst := MemLp.of_bound hEprodMeas (Cgst * Cφ) hbound
    exact hmem.integrable (by norm_num)
  let F : ℝ → ℝ := fun t => ∫ x, u t x * φ x ∂μx
  let C : ℝ → ℝ := fun t => ∫ x, u t x * B x ∂μx
  let E : ℝ → ℝ := fun t => ∫ x, g (t, x) * φ x ∂μx
  have hFprodInt := (integrable_prod_iff hFprod.aestronglyMeasurable).mp hFprod
  have hCprodInt := (integrable_prod_iff hCprod.aestronglyMeasurable).mp hCprod
  have hEprodInt := (integrable_prod_iff hEprod.aestronglyMeasurable).mp hEprod
  have hFint : IntervalIntegrable F volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
    simpa [F, μt, IntegrableOn] using hFprod.integral_prod_left
  have hCint : IntervalIntegrable C volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
    simpa [C, μt, IntegrableOn] using hCprod.integral_prod_left
  have hEint : IntervalIntegrable E volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
    simpa [E, μt, IntegrableOn] using hEprod.integral_prod_left
  have hFae : ∀ᵐ t ∂μt, F t = ∫ x, u t x * φ x ∂μx := by
    exact Filter.Eventually.of_forall fun _ => rfl
  have hCae : ∀ᵐ t ∂μt, C t = ∫ x, u t x * B x ∂μx := by
    exact Filter.Eventually.of_forall fun _ => rfl
  have hEae : ∀ᵐ t ∂μt, E t = ∫ x, g (t, x) * φ x ∂μx := by
    exact Filter.Eventually.of_forall fun _ => rfl
  let M : ℝ := (Cu * CBst + Cgst * Cφ) * (μx.real Set.univ)
  have hM0 : 0 ≤ M := by
    dsimp [M]
    positivity
  have hUiter := Measure.ae_ae_of_ae_prod huBound
  have hBiter := Measure.ae_ae_of_ae_prod hBboundst
  have hGiter := Measure.ae_ae_of_ae_prod hgBoundst
  have hAbound : ∀ᵐ t ∂μt, |C t + E t| ≤ M := by
    filter_upwards [hUiter, hBiter, hGiter, hCprodInt.1, hEprodInt.1]
      with t hUt hBt hGt hCtInt hEtInt
    have hEbound : ∀ᵐ x ∂μx, ‖g (t, x) * φ x‖ ≤ Cgst * Cφ := by
      filter_upwards [hGt] with x hx
      rw [norm_mul]
      exact mul_le_mul hx (hφBound x) (norm_nonneg _) (by positivity)
    have hEintSlice : Integrable (fun x => g (t, x) * φ x) μx := by
      simpa using hEtInt
    have hEabs : |E t| ≤ Cgst * Cφ * μx.real Set.univ := by
      rw [← Real.norm_eq_abs]
      change ‖∫ x, g (t, x) * φ x ∂μx‖ ≤ _
      calc
        _ ≤ ∫ x, ‖g (t, x) * φ x‖ ∂μx := norm_integral_le_integral_norm _
        _ ≤ ∫ _x, Cgst * Cφ ∂μx := integral_mono_ae hEintSlice.norm
          (integrable_const _) hEbound
        _ = Cgst * Cφ * μx.real Set.univ := by
          simp [Measure.real_def, smul_eq_mul, mul_comm]
    have hCbound : ∀ᵐ x ∂μx, ‖u t x * B x‖ ≤ Cu * CBst := by
      filter_upwards [hUt, hBt] with x hxU hxB
      rw [norm_mul]
      exact mul_le_mul hxU hxB (norm_nonneg _) (by positivity)
    have hCintSlice : Integrable (fun x => u t x * B x) μx := by
      simpa using hCtInt
    have hCabs : |C t| ≤ Cu * CBst * μx.real Set.univ := by
      rw [← Real.norm_eq_abs]
      change ‖∫ x, u t x * B x ∂μx‖ ≤ _
      calc
        _ ≤ ∫ x, ‖u t x * B x‖ ∂μx := norm_integral_le_integral_norm _
        _ ≤ ∫ _x, Cu * CBst ∂μx := integral_mono_ae hCintSlice.norm
          (integrable_const _) hCbound
        _ = Cu * CBst * μx.real Set.univ := by
          simp [Measure.real_def, smul_eq_mul, mul_comm]
    calc
      |C t + E t| ≤ |C t| + |E t| := abs_add_le _ _
      _ ≤ (Cu * CBst + Cgst * Cφ) * μx.real Set.univ := by
        calc
          _ ≤ Cu * CBst * μx.real Set.univ + Cgst * Cφ * μx.real Set.univ :=
            add_le_add hCabs hEabs
          _ = _ := by ring
      _ = M := rfl
  have hTensor (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
      (hθT : tsupport θ ⊆ Iio T) :
      (∫ t in (0 : ℝ)..T, -F t * deriv θ t) =
        (∫ t in (0 : ℝ)..T, (C t + E t) * θ t) +
          (∫ x, f x * φ x ∂μx) * θ 0 := by
    exact densePairingTensorWeakIdentity U γ ε T f g κ u hT hweak
      (by simpa [μx] using instDensePairingScalarSpaceFinite) φ hφ F C E
      hFint hCint hEint hFprod hCprod hEprod hFae hCae hEae θ hθ hθc hθT
  have hboundary (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ)
      (hθc : HasCompactSupport θ) (hθT : tsupport θ ⊆ Iio T) :=
    hTensor θ hθ hθc hθT
  have hinterior (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ)
      (hθc : HasCompactSupport θ) (hθT : tsupport θ ⊆ Ioo 0 T) :
      (∫ t in (0 : ℝ)..T, -F t * deriv θ t) =
        (∫ t in (0 : ℝ)..T, (C t + E t) * θ t) := by
    have hθT' : tsupport θ ⊆ Iio T := hθT.trans (by intro t ht; exact ht.2)
    have hθ0 : θ 0 = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hzero
      exact (not_lt_of_ge le_rfl) (hθT hzero).1
    rw [hboundary θ hθ hθc hθT', hθ0, mul_zero, add_zero]
  obtain ⟨FRep, hRep, hTrace, hLipRep⟩ :=
    lionsDenseTestPairingScalarRepresentative hT hM0 F (C + E) hFint
      (hCint.add hEint) hinterior hboundary hAbound
  refine ⟨FRep, ?_, hTrace, ?_⟩
  · simpa [μt, μx] using hRep
  · exact ⟨M, hM0, hLipRep⟩

private theorem densePairingAssembleFromScalarRepresentatives {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U)
    (u : ℝ → Phase d → ℝ) (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ)
    (κ : Phase d → ℝ) (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hweak : GKEK.LionsWeakForm U γ ε T f g κ u)
    (hScalar : ∀ φ : Phase d → ℝ, IsPhaseTest φ →
      ∃ FRep : ℝ → ℝ,
        (∀ᵐ t ∂volume.restrict (Ioo 0 T),
          FRep t = ∫ x, u t x * φ x ∂gibbs U ε) ∧
        FRep 0 = ∫ x, f x * φ x ∂gibbs U ε ∧
        ∃ L : ℝ, 0 ≤ L ∧
          ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
            |FRep s - FRep t| ≤ L * |s - t|) :
    ∃ D : Set (Phase d → ℝ), D.Countable ∧
      (∀ φ ∈ D, IsPhaseTest φ) ∧
      (∀ ψ : Lp ℝ 2 (gibbs U ε), ∀ η : ℝ, 0 < η →
        ∃ φ ∈ D,
          eLpNorm (fun x => ψ x - φ x) 2 (gibbs U ε) < ENNReal.ofReal η) ∧
      ∃ m : (Phase d → ℝ) → ℝ → ℝ,
        (∀ φ : Phase d → ℝ, IsPhaseTest φ →
          ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T,
            |m φ x - m φ y| ≤ L * |x - y|) ∧
        (∀ φ : Phase d → ℝ, IsPhaseTest φ →
          m φ 0 = ∫ x, f x * φ x ∂gibbs U ε) ∧
        ∃ S₀ : Set ℝ, S₀ ⊆ Ioo 0 T ∧
          (volume.restrict (Ioo 0 T)) S₀ᶜ = 0 ∧
          ∃ G : ℝ × Phase d → Pos d,
            MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (gibbs U ε)) ∧
            HasWeakMomentumGradientSpacetimeOn (Ioo 0 T ×ˢ Set.univ)
              (Function.uncurry u) G ∧
            (∀ φ : Phase d → ℝ, IsPhaseTest φ →
              ∀ᵐ t ∂volume.restrict (Ioo 0 T),
                m φ t = ∫ x, u t x * φ x ∂gibbs U ε) ∧
            (∀ t : ℝ, t ∈ S₀ →
              MemLp (u t) 2 (gibbs U ε) ∧
              (∀ φ ∈ D, m φ t = ∫ x, u t x * φ x ∂gibbs U ε) ∧
              ∀ᵐ x ∂gibbs U ε,
                |u t x| ≤ (eLpNorm f ⊤ volume).toReal +
                  t * (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal) ∧
            ∀ t : ℝ, t ∈ S₀ →
              (1 / 2) * ∫ x, (u t x) ^ 2 ∂gibbs U ε +
                  ∫ s in Ioo 0 t,
                    (γ * ε * ∫ x, ‖G (s, x)‖ ^ 2 ∂gibbs U ε +
                      ∫ x, κ x * (u s x) ^ 2 ∂gibbs U ε) ∂volume =
                (1 / 2) * ∫ x, f x ^ 2 ∂gibbs U ε +
                  ∫ s in Ioo 0 t,
                    ∫ x, g (s, x) * u s x ∂gibbs U ε ∂volume := by
  classical
  obtain ⟨D, hDcount, hDtests, hDdense⟩ :=
    lionsDenseTestPairingSmoothFamily U ε hε hU0
  let m : (Phase d → ℝ) → ℝ → ℝ := fun φ =>
    if hφ : IsPhaseTest φ then Classical.choose (hScalar φ hφ) else fun _ => 0
  have hmSpec (φ : Phase d → ℝ) (hφ : IsPhaseTest φ) :
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        m φ t = ∫ x, u t x * φ x ∂gibbs U ε) ∧
      m φ 0 = ∫ x, f x * φ x ∂gibbs U ε ∧
      ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        |m φ s - m φ t| ≤ L * |s - t| := by
    have hchosen := Classical.choose_spec (hScalar φ hφ)
    simpa only [m, dite_eq_left hφ] using hchosen
  obtain ⟨Sbase, hSbaseSub, hSbaseNull, G, hGmem, hGweak, hSbase⟩ :=
    lionsDenseTestPairingBoundsEnergy hd U γ ε T hγ hε hT hLip hU0 hConf
      u f g κ hdata hgraph hweak
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  let S₀ : Set ℝ := {t | t ∈ Sbase ∧ ∀ φ ∈ D,
    m φ t = ∫ x, u t x * φ x ∂gibbs U ε}
  letI instDensePairingDCountable : Countable {φ : Phase d → ℝ // φ ∈ D} :=
    hDcount.to_subtype
  have hDpairAll : ∀ᵐ t ∂μt,
      ∀ φ : {φ : Phase d → ℝ // φ ∈ D},
        m φ.1 t = ∫ x, u t x * φ.1 x ∂gibbs U ε := by
    apply ae_all_iff.2
    intro φ
    exact (hmSpec φ.1 (hDtests φ.1 φ.2)).1
  have hSbaseAE : ∀ᵐ t ∂μt, t ∈ Sbase := by
    rw [ae_iff]
    change μt {t | ¬ t ∈ Sbase} = 0
    have hset : {t | ¬ t ∈ Sbase} = Sbaseᶜ := rfl
    rw [hset]
    simpa [μt, Measure.restrict_apply] using hSbaseNull
  have hS₀AE : ∀ᵐ t ∂μt, t ∈ S₀ := by
    filter_upwards [hSbaseAE, hDpairAll] with t htS htPair
    refine ⟨htS, ?_⟩
    intro φ hφD
    exact htPair ⟨φ, hφD⟩
  refine ⟨D, hDcount, hDtests, hDdense, m, ?_, ?_, ?_⟩
  · intro φ hφ
    obtain ⟨_, _, ⟨L, hL, hLipM⟩⟩ := hmSpec φ hφ
    exact ⟨L, hL, hLipM⟩
  · intro φ hφ
    exact (hmSpec φ hφ).2.1
  · refine ⟨S₀, ?_, ?_, G, hGmem, hGweak, ?_, ?_, ?_⟩
    · intro t ht
      exact hSbaseSub ht.1
    · have hzero : μt S₀ᶜ = 0 := ae_iff.mp hS₀AE
      simpa [μt] using hzero
    · intro φ hφ
      exact (hmSpec φ hφ).1
    · intro t ht
      rcases ht with ⟨htbase, htPair⟩
      obtain ⟨hMem, hbound, _⟩ := hSbase t htbase
      refine ⟨hMem, ?_, hbound⟩
      intro φ hφD
      exact htPair φ hφD
    · intro t ht
      exact (hSbase t ht.1).2.2

/-- The dense test pairings step in the proof of the weakly continuous representative with strong
initial trace: choose one countable dense smooth family, compatible Lipschitz representatives for
all phase tests, and a single full-measure set carrying the slice bound and energy identity. -/
theorem lionsDenseTestPairings {d : ℕ} (hd : 1 ≤ d) (U : Pos d → ℝ)
    (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U)
    (u : ℝ → Phase d → ℝ) (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ)
    (κ : Phase d → ℝ) (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hweak : GKEK.LionsWeakForm U γ ε T f g κ u) :
    ∃ D : Set (Phase d → ℝ), D.Countable ∧
      (∀ φ ∈ D, IsPhaseTest φ) ∧
      (∀ ψ : Lp ℝ 2 (gibbs U ε), ∀ η : ℝ, 0 < η →
        ∃ φ ∈ D,
          eLpNorm (fun x => ψ x - φ x) 2 (gibbs U ε) < ENNReal.ofReal η) ∧
      ∃ m : (Phase d → ℝ) → ℝ → ℝ,
        (∀ φ : Phase d → ℝ, IsPhaseTest φ →
          ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T,
            |m φ x - m φ y| ≤ L * |x - y|) ∧
        (∀ φ : Phase d → ℝ, IsPhaseTest φ →
          m φ 0 = ∫ x, f x * φ x ∂gibbs U ε) ∧
        ∃ S₀ : Set ℝ, S₀ ⊆ Ioo 0 T ∧
          (volume.restrict (Ioo 0 T)) S₀ᶜ = 0 ∧
          ∃ G : ℝ × Phase d → Pos d,
            MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (gibbs U ε)) ∧
            HasWeakMomentumGradientSpacetimeOn (Ioo 0 T ×ˢ Set.univ)
              (Function.uncurry u) G ∧
            (∀ φ : Phase d → ℝ, IsPhaseTest φ →
              ∀ᵐ t ∂volume.restrict (Ioo 0 T),
                m φ t = ∫ x, u t x * φ x ∂gibbs U ε) ∧
            (∀ t : ℝ, t ∈ S₀ →
              MemLp (u t) 2 (gibbs U ε) ∧
              (∀ φ ∈ D, m φ t = ∫ x, u t x * φ x ∂gibbs U ε) ∧
              ∀ᵐ x ∂gibbs U ε,
                |u t x| ≤ (eLpNorm f ⊤ volume).toReal +
                  t * (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal) ∧
            ∀ t : ℝ, t ∈ S₀ →
              (1 / 2) * ∫ x, (u t x) ^ 2 ∂gibbs U ε +
                  ∫ s in Ioo 0 t,
                    (γ * ε * ∫ x, ‖G (s, x)‖ ^ 2 ∂gibbs U ε +
                      ∫ x, κ x * (u s x) ^ 2 ∂gibbs U ε) ∂volume =
                (1 / 2) * ∫ x, f x ^ 2 ∂gibbs U ε +
                  ∫ s in Ioo 0 t,
                    ∫ x, g (s, x) * u s x ∂gibbs U ε ∂volume := by
  exact densePairingAssembleFromScalarRepresentatives hd U γ ε T hγ hε hT hLip hU0 hConf
    u f g κ hdata hgraph hweak
    (densePairingScalarRepresentativesFromWeak hd U γ ε T hγ hε hT hLip hU0 hConf
      u f g κ hdata hgraph hweak)


end GKEK.Internal.Cauchy
