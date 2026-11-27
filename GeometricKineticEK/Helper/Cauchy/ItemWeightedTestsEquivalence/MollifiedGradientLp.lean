/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsConvergence
public import TauCeti.Analysis.Calculus.Rademacher

/-!
# Local `L¹` convergence of mollified gradients
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Convolution

namespace GKEK.Internal.Cauchy

private theorem weightedTestsEquivalenceGradientsAgreeOnCompactAe {d : ℕ}
    (U W : GKEK.Pos d → ℝ) (Ω Q : Set (GKEK.Pos d))
    (hΩ : IsOpen Ω) (hQΩ : Q ⊆ Ω)
    (hU : LocallyLipschitzOn Ω U) {L : NNReal} (hW : LipschitzWith L W)
    (hUW : EqOn U W Q) (S : Set (GKEK.Phase d)) (hS : IsCompact S)
    (hQnhds : ∀ x ∈ S, Q ∈ 𝓝 x.q)
    (hSq : ∀ x ∈ S, x.q ∈ Q) :
    ∀ᵐ x ∂(volume.restrict S), gradient U x.q = gradient W x.q := by
  classical
  have hUdiff : ∀ᵐ q ∂volume, q ∈ Ω → DifferentiableAt ℝ U q :=
    hU.ae_differentiableAt_of_mem hΩ
  have hWdiff' : ∀ᵐ q ∂volume, q ∈ (Set.univ : Set (GKEK.Pos d)) →
      DifferentiableAt ℝ W q :=
    hW.locallyLipschitz.locallyLipschitzOn.ae_differentiableAt_of_mem isOpen_univ
  have hWdiff : ∀ᵐ q ∂volume, DifferentiableAt ℝ W q := by
    filter_upwards [hWdiff'] with q hq
    exact hq (Set.mem_univ q)
  let e : GKEK.Phase d ≃ₜ GKEK.Pos d × GKEK.Pos d :=
    (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).trans
      (Homeomorph.prodComm (GKEK.Pos d) (GKEK.Pos d))
  have he (x : GKEK.Phase d) : e x = (x.p, x.q) := rfl
  have hePres : MeasurePreserving e volume (volume.prod volume) := by
    change MeasurePreserving
      (fun x : GKEK.Phase d => ((WithLp.ofLp x).2, (WithLp.ofLp x).1))
      volume (volume.prod volume)
    exact MeasureTheory.Measure.measurePreserving_swap.comp
      (WithLp.volume_preserving_ofLp (GKEK.Pos d) (GKEK.Pos d))
  let P : GKEK.Pos d × GKEK.Pos d → Prop := fun z =>
    (z.2 ∈ Ω → DifferentiableAt ℝ U z.2) ∧ DifferentiableAt ℝ W z.2
  have hPmeas : MeasurableSet {z : GKEK.Pos d × GKEK.Pos d | P z} := by
    have hUmeasSet : {q : GKEK.Pos d |
        q ∈ Ω → DifferentiableAt ℝ U q} =
        Ωᶜ ∪ {q : GKEK.Pos d | DifferentiableAt ℝ U q} := by
      ext q
      by_cases hq : q ∈ Ω <;> simp [hq]
    have hUmeas : MeasurableSet {q : GKEK.Pos d |
        q ∈ Ω → DifferentiableAt ℝ U q} := by
      rw [hUmeasSet]
      exact hΩ.measurableSet.compl.union (measurableSet_of_differentiableAt ℝ U)
    have hWmeas : MeasurableSet {q : GKEK.Pos d | DifferentiableAt ℝ W q} :=
      measurableSet_of_differentiableAt ℝ W
    change MeasurableSet
      ((Prod.snd : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d) ⁻¹'
          {q : GKEK.Pos d | q ∈ Ω → DifferentiableAt ℝ U q} ∩
        (Prod.snd : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d) ⁻¹'
          {q : GKEK.Pos d | DifferentiableAt ℝ W q})
    exact (hUmeas.preimage measurable_snd).inter (hWmeas.preimage measurable_snd)
  have hPae : ∀ᵐ z : GKEK.Pos d × GKEK.Pos d ∂(volume.prod volume), P z := by
    rw [Measure.ae_prod_iff_ae_ae hPmeas]
    filter_upwards [] with p
    filter_upwards [hUdiff, hWdiff] with q hUq hWq
    exact ⟨hUq, hWq⟩
  have hphase : ∀ᵐ x : GKEK.Phase d ∂volume,
      (x.q ∈ Ω → DifferentiableAt ℝ U x.q) ∧ DifferentiableAt ℝ W x.q := by
    have hcomp := hePres.quasiMeasurePreserving.ae hPae
    filter_upwards [hcomp] with x hx
    simpa [P, he] using hx
  have hphaseS : ∀ᵐ x ∂(volume.restrict S),
      (x.q ∈ Ω → DifferentiableAt ℝ U x.q) ∧ DifferentiableAt ℝ W x.q :=
    (ae_restrict_iff' hS.measurableSet).2 (hphase.mono fun x hx _ => hx)
  filter_upwards [hphaseS, ae_restrict_mem hS.measurableSet] with x hx hxS
  have hUqx : DifferentiableAt ℝ U x.q := hx.1 (hQΩ (hSq x hxS))
  have hWqx : DifferentiableAt ℝ W x.q := hx.2
  have hEqNhd : U =ᶠ[𝓝 x.q] W := by
    filter_upwards [hQnhds x hxS] with q hq
    exact hUW hq
  have hFDeriv : fderiv ℝ U x.q = fderiv ℝ W x.q :=
    ((hWqx.hasFDerivAt.congr_of_eventuallyEq hEqNhd).unique
      hUqx.hasFDerivAt).symm
  rw [gradient, gradient, hFDeriv]

/-- A step in the proof of item (item:weighted-tests-equivalence): configuration mollification
gradients converge in local `L¹` on every compact phase-space subset of the open domain. -/
theorem weightedTestsEquivalenceMollifiedGradientLp {d : ℕ}
    (U : Pos d → ℝ) (D : Set (Phase d)) (hD : IsOpen D)
    (hLip : LocallyLipschitzOn (Phase.q '' D) U)
    (K : Set (Phase d)) (hK : IsCompact K) (hKD : K ⊆ D)
    (ϑ : Pos d → ℝ)
    (hϑ : ContDiff ℝ ∞ ϑ ∧ HasCompactSupport ϑ ∧ (∀ q, 0 ≤ ϑ q) ∧
      (∀ q, ϑ (-q) = ϑ q) ∧ tsupport ϑ ⊆ Metric.closedBall 0 1 ∧
      (∫ q, ϑ q ∂volume) = 1) :
    Tendsto
      (fun j : ℕ => eLpNorm
        (fun x => gradient (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) x.q -
          gradient U x.q)
        (1 : ℝ≥0∞) (volume.restrict K)) atTop (𝓝 0) := by
  classical
  let Kq : Set (Pos d) := Phase.q '' K
  have hKq : IsCompact Kq :=
    hK.image (WithLp.continuous_fst 2 (Pos d) (Pos d))
  have hKqΩ : Kq ⊆ Phase.q '' D := by
    rintro q ⟨x, hx, rfl⟩
    exact ⟨x, hKD hx, rfl⟩
  have hΩ : IsOpen (Phase.q '' D) := weightedTestsConfigurationProjectionOpen D hD
  obtain ⟨δ, hδ, hQΩ⟩ := hKq.exists_cthickening_subset_open hΩ hKqΩ
  let Q : Set (Pos d) := Metric.cthickening δ Kq
  have hQcompact : IsCompact Q := by
    dsimp [Q]
    exact hKq.cthickening
  have hQQ : Q ⊆ Phase.q '' D := by
    dsimp [Q]
    exact hQΩ
  obtain ⟨W, L, hWlip, hWUQ, hlocalEvent⟩ :=
    weightedTests_localizePotential U (Phase.q '' D) Q hΩ hQcompact hQQ
      hLip ϑ hϑ.1.continuous hϑ.2.2.2.2.1
  have hQnhds : ∀ q ∈ Kq, Q ∈ 𝓝 q := by
    intro q hq
    have hball : Metric.ball q δ ⊆ Q := by
      intro y hy
      have hdist : dist y q ≤ δ := hy.le
      exact Metric.mem_cthickening_of_dist_le y q δ Kq hq hdist
    exact Filter.mem_of_superset (Metric.ball_mem_nhds q hδ) hball
  have hgradUeqW : ∀ᵐ x ∂(volume.restrict K),
      gradient U x.q = gradient W x.q :=
    weightedTestsEquivalenceGradientsAgreeOnCompactAe U W (Phase.q '' D) Q
      hΩ hQQ hLip hWlip hWUQ K hK
      (by intro x hx; exact hQnhds x.q ⟨x, hx, rfl⟩)
      (by intro x hx; exact Metric.self_subset_cthickening (δ := δ) Kq ⟨x, hx, rfl⟩)
  let Wj : ℕ → Pos d → ℝ := fun j => smoothedPotential ϑ W
    ⟨j + 1, Nat.succ_pos j⟩
  have hWjDiff : ∀ j q, DifferentiableAt ℝ (Wj j) q := by
    intro j q
    let ηj : Pos d → ℝ := fun y =>
      ((j : ℝ) + 1) ^ d * ϑ (((j : ℝ) + 1) • y)
    have hdata : ContDiff ℝ ∞ ηj ∧ HasCompactSupport ηj ∧
        (∀ y, 0 ≤ ηj y) ∧ (∫ y, ηj y ∂volume) = 1 ∧
          tsupport ηj ⊆ Metric.closedBall 0 (((j : ℝ) + 1)⁻¹) := by
      simpa [ηj] using weightedTestsConvergenceKernel ϑ hϑ j
    have hconv := hasGradientAt_lipschitzPotential_convolution W hWlip
      ηj hdata.1 hdata.2.1 q
    have hEq : (fun x : Pos d => ∫ y, ηj y * W (x - y) ∂volume) = Wj j := by
      funext x
      simp [ηj, Wj, smoothedPotential, mul_comm, mul_left_comm, mul_assoc]
    have hgrad : HasGradientAt (Wj j)
        (∫ y, ηj y • gradient W (q - y) ∂volume) q := by
      simpa only [hEq] using hconv
    exact hgrad.differentiableAt
  let η : ℕ → Pos d → ℝ := fun j y =>
    ((j : ℝ) + 1) ^ d * ϑ (((j : ℝ) + 1) • y)
  let a : ℕ → ℝ := fun j => ((j : ℝ) + 1)⁻¹
  have hkernel (j : ℕ) : ContDiff ℝ ∞ (η j) ∧ HasCompactSupport (η j) ∧
      (∀ y, 0 ≤ η j y) ∧ (∫ y, η j y ∂volume) = 1 ∧
        tsupport (η j) ⊆ Metric.closedBall 0 (a j) := by
    simpa [η, a] using weightedTestsConvergenceKernel ϑ hϑ j
  have hηsmooth : ∀ j, ContDiff ℝ ∞ (η j) := fun j => (hkernel j).1
  have hηnonneg : ∀ j y, 0 ≤ η j y := fun j => (hkernel j).2.2.1
  have hηmass : ∀ j, (∫ y, η j y ∂volume) = 1 := fun j => (hkernel j).2.2.2.1
  have hηsupport : ∀ j, tsupport (η j) ⊆ Metric.closedBall 0 (a j) :=
    fun j => (hkernel j).2.2.2.2
  have hapos : ∀ j, 0 < a j := by
    intro j
    dsimp [a]
    positivity
  have ha : Tendsto a atTop (𝓝 0) := by
    have hbase : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop := by
      exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    simpa [a, Function.comp_def] using tendsto_inv_atTop_zero.comp hbase
  have hgradBound (q : Pos d) : ‖gradient W q‖ ≤ (L : ℝ) := by
    calc
      ‖gradient W q‖ = ‖fderiv ℝ W q‖ := by
        rw [gradient]
        exact (InnerProductSpace.toDual ℝ (Pos d)).symm.norm_map _
      _ ≤ L := norm_fderiv_le_of_lipschitz ℝ hWlip
  have hgradPotential (j : ℕ) (q : Pos d) :
      gradient (Wj j) q = ∫ y, η j y • gradient W (q - y) ∂volume := by
    have hconv := hasGradientAt_lipschitzPotential_convolution W hWlip
      (η j) (hηsmooth j) (hkernel j).2.1 q
    have hfun : (fun x : Pos d => ∫ y, η j y * W (x - y) ∂volume) = Wj j := by
      funext x
      simp [Wj, η, smoothedPotential, mul_comm, mul_left_comm, mul_assoc]
    have hgrad : HasGradientAt (Wj j)
        (∫ y, η j y • gradient W (q - y) ∂volume) q := by
      simpa only [hfun] using hconv
    have hderiv : fderiv ℝ (Wj j) q =
        (InnerProductSpace.toDual ℝ (Pos d))
          (∫ y, η j y • gradient W (q - y) ∂volume) :=
      hgrad.hasFDerivAt.fderiv
    calc
      gradient (Wj j) q = (InnerProductSpace.toDual ℝ (Pos d)).symm
          (fderiv ℝ (Wj j) q) := rfl
      _ = (InnerProductSpace.toDual ℝ (Pos d)).symm
          ((InnerProductSpace.toDual ℝ (Pos d))
            (∫ y, η j y • gradient W (q - y) ∂volume)) := by rw [hderiv]
      _ = ∫ y, η j y • gradient W (q - y) ∂volume := by simp
  have hgradLp : Tendsto
      (fun j : ℕ => eLpNorm
        (fun x : Phase d => gradient (Wj j) x.q - gradient W x.q)
        (1 : ℝ≥0∞) (volume.restrict K)) atTop (𝓝 0) := by
    have hconv := configurationConvolution_tendsto_phase_eLpNorm
      K hK (gradient W) (TauCeti.measurable_gradient W) (L : ℝ) hgradBound
      η a hηsmooth hηnonneg hηmass hηsupport hapos ha
      (1 : ℝ≥0∞) (by norm_num) (by norm_num)
    have heq : (fun j : ℕ => eLpNorm
        (fun x : Phase d => gradient (Wj j) x.q - gradient W x.q)
        (1 : ℝ≥0∞) (volume.restrict K)) =ᶠ[atTop]
      (fun j : ℕ => eLpNorm
        (fun x : Phase d =>
          (∫ y, η j y • gradient W (x.q - y) ∂volume) - gradient W x.q)
        (1 : ℝ≥0∞) (volume.restrict K)) := by
      filter_upwards [] with j
      congr 1
      funext x
      rw [hgradPotential]
    exact hconv.congr' heq.symm
  obtain ⟨Nlocal, hlocal⟩ := Filter.eventually_atTop.1 hlocalEvent
  have hgradEq : ∀ᶠ j : ℕ in atTop, ∀ x ∈ K,
      gradient (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) x.q =
        gradient (Wj j) x.q := by
    filter_upwards [Filter.eventually_ge_atTop Nlocal] with j hj x hxK
    have hxq : x.q ∈ Kq := ⟨x, hxK, rfl⟩
    have hxQ : x.q ∈ Q := by
      dsimp [Q]
      exact Metric.self_subset_cthickening (δ := δ) Kq hxq
    have hpot : smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩ =ᶠ[𝓝 x.q] Wj j := by
      filter_upwards [hQnhds x.q hxq] with q hq
      exact hlocal j hj hq
    have hWderiv := hWjDiff j x.q
    have hUHas : HasFDerivAt
        (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩)
        (fderiv ℝ (Wj j) x.q) x.q :=
      hWderiv.hasFDerivAt.congr_of_eventuallyEq hpot
    have hFDeriv : fderiv ℝ
        (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) x.q =
        fderiv ℝ (Wj j) x.q := by
      rw [hUHas.fderiv]
    rw [gradient, gradient, hFDeriv]
  have hLp : Tendsto
      (fun j : ℕ => eLpNorm
        (fun x : Phase d =>
          gradient (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) x.q -
            gradient U x.q)
        (1 : ℝ≥0∞) (volume.restrict K)) atTop (𝓝 0) := by
    have heq : (fun j : ℕ => eLpNorm
        (fun x : Phase d =>
          gradient (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) x.q -
            gradient U x.q)
        (1 : ℝ≥0∞) (volume.restrict K)) =ᶠ[atTop]
      (fun j : ℕ => eLpNorm
        (fun x : Phase d => gradient (Wj j) x.q - gradient W x.q)
        (1 : ℝ≥0∞) (volume.restrict K)) := by
      filter_upwards [hgradEq] with j hj
      apply eLpNorm_congr_ae
      filter_upwards [hgradUeqW, ae_restrict_mem hK.measurableSet] with x hgrad hxK
      rw [hj x hxK, hgrad]
    exact hgradLp.congr' heq.symm
  exact hLp

end GKEK.Internal.Cauchy

end
