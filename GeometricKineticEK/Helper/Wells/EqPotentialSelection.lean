/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs
public import GeometricKineticEK.Helper.Wells.EqAdjointPenaltyEvolution
public import GeometricKineticEK.Helper.Capacity.CaLemKineticSoft
public import GeometricKineticEK.Helper.Capacity.CaLemKineticWeakCapacity

/-! # Shared selection of the equilibrium potentials -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

-- Local measure instances are named explicitly; keep their names stable.
set_option linter.style.haveILetI false

namespace GKEK.Internal.Wells

private theorem potentialSelection_eLpNorm_tendsto_of_integral_sq
    {ι α : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι}
    (f : ι → α → ℝ)
    (hmem : ∀ i, MemLp (f i) (2 : ℝ≥0∞) μ)
    (hsq : Tendsto (fun i => ∫ x, (f i x) ^ 2 ∂μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (f i) (2 : ℝ≥0∞) μ) l (𝓝 0) := by
  have hformula (i : ι) : eLpNorm (f i) (2 : ℝ≥0∞) μ =
      ENNReal.ofReal (Real.sqrt (∫ x, (f i x) ^ 2 ∂μ)) := by
    rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp) (hmem i)]
    congr 1
    rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]
    have hnorm : ∀ x, ‖f i x‖ ^ (2 : ℝ) = (f i x) ^ 2 := by
      intro x
      simp [Real.norm_eq_abs, sq_abs]
    simp_rw [hnorm]
    rw [Real.sqrt_eq_rpow]
    congr 1
    norm_num
  have hsqrt : Tendsto (fun i => Real.sqrt (∫ x, (f i x) ^ 2 ∂μ)) l (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)
  have hofReal : Tendsto
      (fun i => ENNReal.ofReal (Real.sqrt (∫ x, (f i x) ^ 2 ∂μ))) l (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsqrt)
  have hfun : (fun i => eLpNorm (f i) (2 : ℝ≥0∞) μ) =
      fun i => ENNReal.ofReal (Real.sqrt (∫ x, (f i x) ^ 2 ∂μ)) :=
    funext hformula
  rw [hfun]
  exact hofReal

private theorem potentialSelection_eq_of_gibbs_ae {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (ε : ℝ)
    {f g : GKEK.Phase d → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : f =ᵐ[GKEK.gibbs U ε] g) : f = g := by
  let ρ : GKEK.Phase d → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)
  have hρmeas : Measurable ρ := by
    change Measurable (fun x => ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε)))
    have hUcont : Continuous U := hUlip.continuous
    have hqcont : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
      change Continuous (fun x : GKEK.Phase d =>
        (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d) x).1)
      exact continuous_fst.comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous
    have hpcont : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
      change Continuous (fun x : GKEK.Phase d =>
        (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d) x).2)
      exact continuous_snd.comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous
    have hham : Continuous (GKEK.ham U) := by
      change Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
      exact (hUcont.comp hqcont).add ((hpcont.norm.pow 2).div_const 2)
    exact ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (hham.measurable.neg.div_const ε))
  have hρne : ∀ x, ρ x ≠ 0 := by
    intro x
    apply ne_of_gt
    change 0 < ENNReal.ofReal (GKEK.gibbsDensity U ε x)
    rw [GKEK.gibbsDensity]
    exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hfe : f =ᵐ[volume] g := by
    change ∀ᵐ x ∂volume.withDensity ρ, f x = g x at hfg
    rw [ae_withDensity_iff hρmeas] at hfg
    filter_upwards [hfg] with x hx
    exact hx (hρne x)
  ext x
  exact congrFun (Measure.eq_of_ae_eq hfe hf hg) x

private theorem potentialSelection_continuousOn_of_compactHolder
    {X : Type*} [MetricSpace X] [ProperSpace X] (E : Set X) (f : X → ℝ)
    (hEopen : IsOpen E)
    (hholder : ∀ K, IsCompact K → K ⊆ E → ∃ C α : ℝ, 0 < α ∧
      (∀ x y, x ∈ K → y ∈ K → |f x - f y| ≤ C * dist x y ^ α)) :
    ContinuousOn f E := by
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hEopen x hx
  let K : Set X := Metric.closedBall x (r / 2)
  have hKcompact : IsCompact K := isCompact_closedBall x (r / 2)
  have hKsub : K ⊆ E := by
    intro y hy
    apply hball
    apply Metric.mem_ball.mpr
    have hy' : dist y x ≤ r / 2 := Metric.mem_closedBall.mp hy
    exact lt_of_le_of_lt hy' (half_lt_self hr)
  obtain ⟨C, α, hα, hbound⟩ := hholder K hKcompact hKsub
  have hxK : x ∈ K := by
    change x ∈ Metric.closedBall x (r / 2)
    apply Metric.mem_closedBall.mpr
    simp only [dist_self]
    positivity
  have hpowCont : ContinuousAt (fun y => max C 0 * dist y x ^ α) x := by
    have hdist : ContinuousAt (fun y => dist y x) x :=
      continuousAt_id.dist continuousAt_const
    exact continuousAt_const.mul ((Real.continuous_rpow_const hα.le).continuousAt.comp hdist)
  have hpowZero : (max C 0) * dist x x ^ α = 0 := by
    simp [Real.zero_rpow hα.ne']
  have hsmall (η : ℝ) (hη : 0 < η) :
      ∀ᶠ y in 𝓝 x, max C 0 * dist y x ^ α < η := by
    have hAt : max C 0 * dist x x ^ α < η := by
      rw [hpowZero]
      exact hη
    have h := hpowCont.eventually (Iio_mem_nhds hAt)
    filter_upwards [h] with y hy
    simpa only [hpowZero] using hy
  rw [Metric.continuousWithinAt_iff]
  intro η hη
  obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.mp (hsmall η hη)
  refine ⟨min δ (r / 2), lt_min hδ (half_pos hr), ?_⟩
  intro y hyE hyDist
  have hyBall : y ∈ Metric.ball x (r / 2) :=
    Metric.mem_ball.mpr (lt_of_lt_of_le hyDist (min_le_right _ _))
  have hySmall : max C 0 * dist y x ^ α < η :=
    hδball (Metric.mem_ball.mpr (lt_of_lt_of_le hyDist (min_le_left _ _)))
  have hyK : y ∈ K := by
    change y ∈ Metric.closedBall x (r / 2)
    exact le_of_lt (Metric.mem_ball.mp hyBall)
  have hdistpow : 0 ≤ dist x y ^ α := Real.rpow_nonneg (dist_nonneg) _
  calc
    dist (f y) (f x) = |f x - f y| := by rw [Real.dist_eq, abs_sub_comm]
    _ ≤ C * dist x y ^ α := hbound x y hxK hyK
    _ ≤ max C 0 * dist x y ^ α := mul_le_mul_of_nonneg_right (le_max_left C 0) hdistpow
    _ < η := by simpa [dist_comm] using hySmall

private theorem potentialSelection_finiteFamily_eq {d : ℕ}
    (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (A B : {D : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (k : {r : ℝ // 0 < r})
    (hk₁ hk₂ : {r : ℝ // 0 < r} →
      {f : C(GKEK.Phase d, ℝ) // ∀ x, 0 ≤ f x ∧ f x ≤ 1})
    (direction : GKEK.KineticOperatorDirection)
    (hstationary₁ : ∀ k,
      GKEK.WeakNegativeGeneratorEquationOn direction Set.univ U γ ε
        (hk₁ k).1 (fun x => k.1 * A.1.indicator (fun _ => (1 : ℝ)) x -
          k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * (hk₁ k).1 x))
    (hstationary₂ : ∀ k,
      GKEK.WeakNegativeGeneratorEquationOn direction Set.univ U γ ε
        (hk₂ k).1 (fun x => k.1 * A.1.indicator (fun _ => (1 : ℝ)) x -
          k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * (hk₂ k).1 x)) :
    (hk₁ k).1 = (hk₂ k).1 := by
  have hAclosed : IsClosed A.1 := by
    rcases A.2 with ⟨Ω, _, hAeq⟩
    rw [hAeq]
    exact isClosed_closure
  have hBclosed : IsClosed B.1 := by
    rcases B.2 with ⟨Ω, _, hBeq⟩
    rw [hBeq]
    exact isClosed_closure
  have hinteriorUnion : interior (A.1 ∪ B.1) = interior A.1 ∪ interior B.1 := by
    apply interior_union_of_disjoint_closure
    rw [hAclosed.closure_eq, hBclosed.closure_eq]
    exact hAB
  let f₁ : GKEK.Phase d → ℝ := (hk₁ k).1
  let f₂ : GKEK.Phase d → ℝ := (hk₂ k).1
  let r₁ : GKEK.Phase d → ℝ := fun x =>
    k.1 * A.1.indicator (fun _ => (1 : ℝ)) x -
      k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * f₁ x
  let r₂ : GKEK.Phase d → ℝ := fun x =>
    k.1 * A.1.indicator (fun _ => (1 : ℝ)) x -
      k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * f₂ x
  have hr : ∀ x, r₁ x - r₂ x =
      -k.1 * (interior (A.1 ∪ B.1)).indicator (fun _ => (1 : ℝ)) x *
        (f₁ x - f₂ x) := by
    intro x
    dsimp [r₁, r₂]
    rw [← hinteriorUnion]
    ring
  have heq₁ : GKEK.WeakNegativeGeneratorEquationOn direction Set.univ U γ ε f₁ r₁ := by
    simpa [f₁, r₁] using hstationary₁ k
  have heq₂ : GKEK.WeakNegativeGeneratorEquationOn direction Set.univ U γ ε f₂ r₂ := by
    simpa [f₂, r₂] using hstationary₂ k
  have hbounded : ∃ C : ℝ, ∀ x, |f₁ x| ≤ C ∧ |f₂ x| ≤ C := by
    refine ⟨1, ?_⟩
    intro x
    have h₁ : 0 ≤ f₁ x ∧ f₁ x ≤ 1 := by simpa [f₁] using (hk₁ k).2 x
    have h₂ : 0 ≤ f₂ x ∧ f₂ x ≤ 1 := by simpa [f₂] using (hk₂ k).2 x
    exact ⟨by rw [abs_of_nonneg h₁.1]; exact h₁.2,
      by rw [abs_of_nonneg h₂.1]; exact h₂.2⟩
  obtain ⟨_, _, _, _, _, hae⟩ :=
    GKEK.Internal.Capacity.kineticSoftStationaryUniqueness hd U hUlip hU0
      hUconf γ ε k.1 hγ hε k.2 A B hAB direction f₁ f₂ r₁ r₂ heq₁ heq₂ hr hbounded
  have hEq : ⇑(hk₁ k).1 = ⇑(hk₂ k).1 :=
    potentialSelection_eq_of_gibbs_ae U hUlip ε
      (hk₁ k).1.continuous (hk₂ k).1.continuous hae
  ext x
  exact congrFun hEq x

private theorem potentialSelectionData_evolutions_ae {d : ℕ}
    {U : GKEK.Pos d → ℝ} {γ ε : ℝ} {A B : Set (GKEK.Phase d)}
    (D₁ D₂ : PotentialSelectionData U γ ε A B) :
    ∀ k t, 0 ≤ t →
      D₁.ustar k t =ᵐ[GKEK.gibbs U ε] D₂.ustar k t ∧
      D₁.u k t =ᵐ[GKEK.gibbs U ε] D₂.u k t := by
  intro k t ht
  let g : ℝ × GKEK.Phase d → ℝ :=
    fun z => k.1 * (Set.indicator D₁.Adata.1 (fun _ => (1 : ℝ))) z.2
  let κ : GKEK.Phase d → ℝ :=
    fun x => k.1 * (Set.indicator (interior D₁.Adata.1 ∪ interior D₁.Bdata.1)
      (fun _ => (1 : ℝ))) x
  rcases D₁.hustar k with
    ⟨hfM, hκM, hgM, hfB, hκB, hgB, hκnonneg, hsolAll⟩
  have hsol₁ : kineticCauchySolution .adjoint U D₁.hU_lip D₁.hU_nonneg
      D₁.hU_confined γ D₁.hγ ε D₁.hε (fun _ => 0) g κ (D₁.ustar k) := by
    exact ⟨hfM, hκM, hgM, hfB, hκB, hgB, hκnonneg, hsolAll⟩
  obtain ⟨_u₀, _hu₀, huniq, _⟩ := cauchy_existence D₁.hd .adjoint U D₁.hU_lip
    D₁.hU_nonneg D₁.hU_confined γ ε D₁.hγ D₁.hε (fun _ => 0) g κ
    hfM hgM hκM hfB hgB hκB hκnonneg
  have hsol₂ : kineticCauchySolution .adjoint U D₁.hU_lip D₁.hU_nonneg
      D₁.hU_confined γ D₁.hγ ε D₁.hε (fun _ => 0) g κ (D₂.ustar k) := by
    simpa [g, κ, D₁.hAeq, D₁.hBeq, D₂.hAeq, D₂.hBeq] using D₂.hustar k
  have hstar₁ := huniq (D₁.ustar k) hsol₁ t ht
  have hstar₂ := huniq (D₂.ustar k) hsol₂ t ht
  rcases D₁.hu k with ⟨hfM', hκM', hgM', hfB', hκB', hgB', hκnonneg', hsolForwardAll⟩
  have hsolForward₁ : kineticCauchySolution .forward U D₁.hU_lip D₁.hU_nonneg
      D₁.hU_confined γ D₁.hγ ε D₁.hε (fun _ => 0) g κ (D₁.u k) := by
    exact ⟨hfM', hκM', hgM', hfB', hκB', hgB', hκnonneg', hsolForwardAll⟩
  obtain ⟨_u₁, _hu₁, huniqForward, _⟩ := cauchy_existence D₁.hd .forward U D₁.hU_lip
    D₁.hU_nonneg D₁.hU_confined γ ε D₁.hγ D₁.hε (fun _ => 0) g κ
    hfM' hgM' hκM' hfB' hgB' hκB' hκnonneg'
  have hsolForward₂ : kineticCauchySolution .forward U D₁.hU_lip D₁.hU_nonneg
      D₁.hU_confined γ D₁.hγ ε D₁.hε (fun _ => 0) g κ (D₂.u k) := by
    simpa [g, κ, D₁.hAeq, D₁.hBeq, D₂.hAeq, D₂.hBeq] using D₂.hu k
  have hforward₁ := huniqForward (D₁.u k) hsolForward₁ t ht
  have hforward₂ := huniqForward (D₂.u k) hsolForward₂ t ht
  exact ⟨hstar₁.symm.trans hstar₂, hforward₁.symm.trans hforward₂⟩

private theorem potentialSelection_continuousSlice {d : ℕ}
    (v : {k : ℝ // 0 < k} → ℝ → GKEK.Phase d → ℝ)
    (k : {k : ℝ // 0 < k}) (t : ℝ) (ht : 0 < t)
    (hv : ContinuousOn (fun z : ℝ × GKEK.Phase d => v k z.1 z.2)
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)))) :
    Continuous (v k t) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hpoint : ContinuousAt (fun z : ℝ × GKEK.Phase d => v k z.1 z.2) (t, x) :=
    hv.continuousAt (x := (t, x)) <|
      IsOpen.mem_nhds (isOpen_Ioi.prod isOpen_univ) (by exact ⟨ht, Set.mem_univ x⟩)
  have hmap : ContinuousAt (fun y : GKEK.Phase d => (t, y)) x :=
    continuousAt_const.prodMk continuousAt_id
  simpa only [Function.comp_def] using hpoint.comp hmap

private theorem potentialSelectionData_unique {d : ℕ}
    {U : GKEK.Pos d → ℝ} {γ ε : ℝ} {A B : Set (GKEK.Phase d)}
    (D₁ D₂ : PotentialSelectionData U γ ε A B) :
    (∀ k t x, 0 < t → D₁.ustarRep k t x = D₂.ustarRep k t x) ∧
    (∀ k t x, 0 < t → D₁.uRep k t x = D₂.uRep k t x) ∧
    (∀ k x, D₁.hstar k x = D₂.hstar k x ∧ D₁.h k x = D₂.h k x) ∧
    (∀ x, D₁.hStarInf x = D₂.hStarInf x ∧ D₁.hInf x = D₂.hInf x) := by
  rcases D₁.fullSpecification with
    ⟨hStarRep₁, hRep₁, hTimeStar₁, hTime₁, _, _, hPenalty₁, _, _, _, _, _, _, _⟩
  rcases D₂.fullSpecification with
    ⟨hStarRep₂, hRep₂, hTimeStar₂, hTime₂, _, _, hPenalty₂, _, _, _, _, _, _, _⟩
  have hRepStarEq : ∀ k t x, 0 < t → D₁.ustarRep k t x = D₂.ustarRep k t x := by
    intro k t x ht
    have hEv := potentialSelectionData_evolutions_ae D₁ D₂ k t (le_of_lt ht)
    have hAE : (D₁.ustarRep k t) =ᵐ[GKEK.gibbs U ε] (D₂.ustarRep k t) := by
      exact ((hStarRep₁ k).2.1 t ht).trans (hEv.1.trans ((hStarRep₂ k).2.1 t ht).symm)
    have hCont₁ := potentialSelection_continuousSlice D₁.ustarRep k t ht
      (hStarRep₁ k).1
    have hCont₂ := potentialSelection_continuousSlice D₂.ustarRep k t ht
      (hStarRep₂ k).1
    exact congrArg (fun f : GKEK.Phase d → ℝ => f x)
      (potentialSelection_eq_of_gibbs_ae U D₁.hU_lip ε hCont₁ hCont₂ hAE)
  have hRepForwardEq : ∀ k t x, 0 < t → D₁.uRep k t x = D₂.uRep k t x := by
    intro k t x ht
    have hEv := potentialSelectionData_evolutions_ae D₁ D₂ k t (le_of_lt ht)
    have hAE : (D₁.uRep k t) =ᵐ[GKEK.gibbs U ε] (D₂.uRep k t) := by
      exact ((hRep₁ k).2.1 t ht).trans (hEv.2.trans ((hRep₂ k).2.1 t ht).symm)
    have hCont₁ := potentialSelection_continuousSlice D₁.uRep k t ht (hRep₁ k).1
    have hCont₂ := potentialSelection_continuousSlice D₂.uRep k t ht (hRep₂ k).1
    exact congrArg (fun f : GKEK.Phase d → ℝ => f x)
      (potentialSelection_eq_of_gibbs_ae U D₁.hU_lip ε hCont₁ hCont₂ hAE)
  have hFiniteEq : ∀ k x, D₁.hstar k x = D₂.hstar k x ∧
      D₁.h k x = D₂.h k x := by
    intro k x
    have hStarSeq : ∀ᶠ t in atTop, D₁.ustarRep k t x = D₂.ustarRep k t x := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      exact hRepStarEq k t x ht
    have hSeqStar : Tendsto (fun t => D₂.ustarRep k t x) atTop
        (𝓝 (D₁.hstar k x)) := (hTimeStar₁ k x).2.congr' hStarSeq
    have hStar := tendsto_nhds_unique hSeqStar (hTimeStar₂ k x).2
    have hForwardSeq : ∀ᶠ t in atTop, D₁.uRep k t x = D₂.uRep k t x := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      exact hRepForwardEq k t x ht
    have hSeqForward : Tendsto (fun t => D₂.uRep k t x) atTop
        (𝓝 (D₁.h k x)) := (hTime₁ k x).2.congr' hForwardSeq
    have hForward := tendsto_nhds_unique hSeqForward (hTime₂ k x).2
    exact ⟨hStar, hForward⟩
  have hHardEq : ∀ x, D₁.hStarInf x = D₂.hStarInf x ∧
      D₁.hInf x = D₂.hInf x := by
    intro x
    have hStarSeq : ∀ᶠ k in atTop, D₁.hstar k x = D₂.hstar k x :=
      Filter.Eventually.of_forall fun k => (hFiniteEq k x).1
    have hForwardSeq : ∀ᶠ k in atTop, D₁.h k x = D₂.h k x :=
      Filter.Eventually.of_forall fun k => (hFiniteEq k x).2
    have hStar := tendsto_nhds_unique ((hPenalty₁ x).1.congr' hStarSeq) (hPenalty₂ x).1
    have hForward := tendsto_nhds_unique ((hPenalty₁ x).2.congr' hForwardSeq) (hPenalty₂ x).2
    exact ⟨hStar, hForward⟩
  exact ⟨hRepStarEq, hRepForwardEq, hFiniteEq, hHardEq⟩

/-- Equation (eq:potential-selection). -/
theorem potential_selection {d : ℕ} (hd : 0 < d) (U : GKEK.Pos d → ℝ) (hU_lip :
  LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q) (hU_confined : ∃ c C : ℝ, 0 < c
  ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q) (q_a q_b : GKEK.Pos d) (hqa_min :
  IsLocalMin U q_a) (hqb_min : IsLocalMin U q_b) (hqab : q_a ≠ q_b) (hminima : ∀ q,
  IsLocalMin U q → q = q_a ∨ q = q_b) (γ ε lam r_a r_b : ℝ) (hγ : 0 < γ) (hε :
  0 < ε) (hra : 0 < r_a) (hrb : 0 < r_b) (A B : {D : Set (GKEK.Phase d) //
  GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D}) (hAB : Disjoint A.1 B.1)
  (hA_ball : Metric.ball (GKEK.Phase.mk q_a 0) r_a ⊆ A.1) (hB_ball : Metric.ball
  (GKEK.Phase.mk q_b 0) r_b ⊆ B.1) (hA_well : A.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_a
  0)) (hB_well : B.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_b 0)) (ustar u : {k : ℝ // 0 <
  k} → ℝ → GKEK.Phase d → ℝ) (hustar : ∀ k,
  GKEK.Internal.Wells.kineticCauchySolution .adjoint U hU_lip hU_nonneg hU_confined γ hγ
  ε hε (fun _ => 0) (fun z => k.1 * Set.indicator A.1 (fun _ => (1 : ℝ)) z.2) (fun x
  => k.1 * Set.indicator (interior A.1 ∪ interior B.1) (fun _ => (1 : ℝ)) x) (ustar
  k)) (hu : ∀ k, GKEK.Internal.Wells.kineticCauchySolution .forward U hU_lip hU_nonneg
  hU_confined γ hγ ε hε (fun _ => 0) (fun z => k.1 * Set.indicator A.1 (fun _ => (1 :
  ℝ)) z.2) (fun x => k.1 * Set.indicator (interior A.1 ∪ interior B.1) (fun _ => (1 :
  ℝ)) x) (u k)) : ∃ ustarRep uRep : {k : ℝ // 0 < k} → ℝ → GKEK.Phase d →
  ℝ, ∃ hstar h : {k : ℝ // 0 < k} → GKEK.Phase d → ℝ, ∃ hStarInf hInf :
  GKEK.Phase d → ℝ, (∀ k, ContinuousOn (fun z : ℝ × GKEK.Phase d => ustarRep k
  z.1 z.2) (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) ∧ (∀ t, 0 < t → ustarRep
  k t =ᵐ[GKEK.gibbs U ε] ustar k t) ∧ (∀ x, ustarRep k 0 x = 0)) ∧ (∀ k,
  ContinuousOn (fun z : ℝ × GKEK.Phase d => uRep k z.1 z.2) (Set.Ioi 0 ×ˢ (Set.univ :
  Set (GKEK.Phase d))) ∧ (∀ t, 0 < t → uRep k t =ᵐ[GKEK.gibbs U ε] u k t) ∧
  (∀ x, uRep k 0 x = 0)) ∧ (∀ k x, MonotoneOn (fun t => ustarRep k t x) (Set.Ici 0)
  ∧ Filter.Tendsto (fun t => ustarRep k t x) Filter.atTop (𝓝 (hstar k x))) ∧ (∀ k
  x, MonotoneOn (fun t => uRep k t x) (Set.Ici 0) ∧ Filter.Tendsto (fun t => uRep k t x)
  Filter.atTop (𝓝 (h k x))) ∧ (∀ k x, Continuous (hstar k) ∧ Continuous (h k) ∧
  0 ≤ hstar k x ∧ hstar k x ≤ 1 ∧ 0 ≤ h k x ∧ h k x ≤ 1) ∧ (∀ k,
  Filter.Tendsto (fun t => eLpNorm (fun x => ustarRep k t x - hstar k x) 2 (GKEK.gibbs U
  ε)) Filter.atTop (𝓝 0) ∧ Filter.Tendsto (fun t => eLpNorm (fun x => uRep k t x - h
  k x) 2 (GKEK.gibbs U ε)) Filter.atTop (𝓝 0)) ∧ (∀ x, Filter.Tendsto (fun k =>
  hstar k x) Filter.atTop (𝓝 (hStarInf x)) ∧ Filter.Tendsto (fun k => h k x)
  Filter.atTop (𝓝 (hInf x))) ∧ (∀ x, 0 ≤ hStarInf x ∧ hStarInf x ≤ 1 ∧ 0
  ≤ hInf x ∧ hInf x ≤ 1) ∧ Filter.Tendsto (fun k => eLpNorm (fun x => hstar k x -
  hStarInf x) 2 (GKEK.gibbs U ε)) Filter.atTop (𝓝 0) ∧ Filter.Tendsto (fun k =>
  eLpNorm (fun x => h k x - hInf x) 2 (GKEK.gibbs U ε)) Filter.atTop (𝓝 0) ∧
  ContinuousOn hStarInf ((A.1 ∪ B.1)ᶜ) ∧ ContinuousOn hInf ((A.1 ∪ B.1)ᶜ) ∧
  (∀ x ∈ interior A.1, hInf x = 1 ∧ hStarInf x = 1) ∧ (∀ x ∈ interior B.1,
  hInf x = 0 ∧ hStarInf x = 0) ∧ (∀ x, GKEK.Internal.Wells.selectedForwardPotential
  U γ ε A.1 B.1 x = hInf x) ∧ (∀ x, GKEK.Internal.Wells.selectedAdjointPotential U
  γ ε A.1 B.1 x = hStarInf x) ∧ (∀ (k : {k : ℝ // 0 < k}) x,
  GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k.1 A.1 B.1 x = hstar k x) := by
  classical
  have hd' : 1 ≤ d := Nat.succ_le_iff.mpr hd
  obtain ⟨c, C, hc, hC, hconf⟩ := hU_confined
  have hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := ⟨c, hc, C, hC, hconf⟩
  obtain ⟨f, hf, _⟩ := GKEK.Internal.Capacity.kineticSelectedFamily
    hd' U hU_lip hU_nonneg hUconf γ ε hγ hε A B hAB
  let hpen : ∀ k, GKEK.Internal.Capacity.IsKineticParabolicPenalty
      hd' U hU_lip hU_nonneg hUconf γ ε A B hAB k (u k) (ustar k) := by
    intro k
    refine ⟨hγ, hε, ?_⟩
    intro T hT
    exact ⟨(hu k).2.2.2.2.2.2.2 T hT,
      (hustar k).2.2.2.2.2.2.2 T hT⟩
  obtain ⟨_, _, _, _, _, hkSoft, hkStarSoft, uRepRaw, uStarRepRaw, _, _,
      hstripSoft, hcontSoft, haeSoft, hmonoSoft, hlimSoft, hl2Soft,
      hstationSoft, _, _, _, _, _⟩ :=
    GKEK.Internal.Capacity.kineticSoft hd' U hU_lip hU_nonneg hUconf γ ε
      hγ hε A B hAB f hf (fun k => u k) (fun k => ustar k) hpen
  rcases GKEK.Internal.Capacity.kineticSelectedFamily hd' U hU_lip hU_nonneg
      hUconf γ ε hγ hε A B hAB with
    ⟨_, _, _, hkSel, hkStarSel, _, _, _, _, hInfSel, hStarInfSel, hpackageSel⟩
  rcases hpackageSel with ⟨hstripSel, hcontSel, hstationSel, hgradSel, htimeSel,
    htimeL2Sel, hhardSel, hhardL2Sel, hhardL2StarSel, hmemSel, hmemStarSel,
    henergySel, hmassSel⟩
  rcases GKEK.Internal.Capacity.kineticWeakCapacity hd' U hU_lip hU_nonneg
      hUconf γ ε hγ hε A B hAB with
    ⟨hkWeak, hkStarWeak, _, _, hweak⟩
  rcases hweak with ⟨hstationWeak, _, _, _, _, _, _, hweakTime⟩
  rcases hweakTime with ⟨_, _, _, _, _, hweakHard⟩
  rcases hweakHard with ⟨hInfWeak, hStarInfWeak, _, _, _, _, hweakTail⟩
  rcases hweakTail with ⟨_, _, _, _, _, _, _, _, _, _, hpointWeak,
    _, _, hrangeWeak, _, htermAWeak, htermBWeak, htermAStarWeak,
    htermBStarWeak, hholderWeak, _⟩
  let hstar : {k : ℝ // 0 < k} → GKEK.Phase d → ℝ := fun k => (hkStarSoft k).1
  let h : {k : ℝ // 0 < k} → GKEK.Phase d → ℝ := fun k => (hkSoft k).1
  let hStarInf : GKEK.Phase d → ℝ := hStarInfSel
  let hInf : GKEK.Phase d → ℝ := hInfSel
  let ustarRep : {k : ℝ // 0 < k} → ℝ → GKEK.Phase d → ℝ :=
    fun k t x => if ht : 0 < t then uStarRepRaw k t x else 0
  let uRep : {k : ℝ // 0 < k} → ℝ → GKEK.Phase d → ℝ :=
    fun k t x => if ht : 0 < t then uRepRaw k t x else 0
  have hfiniteFWeak (k : {k : ℝ // 0 < k}) : (hkSoft k).1 = (hkWeak k).1 :=
    potentialSelection_finiteFamily_eq hd' U hU_lip hU_nonneg hUconf γ ε hγ hε
      A B hAB k hkSoft hkWeak .forward (fun j => (hstationSoft j).1)
      (fun j => (hstationWeak j).1)
  have hfiniteStarWeak (k : {k : ℝ // 0 < k}) : (hkStarSoft k).1 = (hkStarWeak k).1 :=
    potentialSelection_finiteFamily_eq hd' U hU_lip hU_nonneg hUconf γ ε hγ hε
      A B hAB k hkStarSoft hkStarWeak .adjoint (fun j => (hstationSoft j).2)
      (fun j => (hstationWeak j).2)
  have hfiniteFSel (k : {k : ℝ // 0 < k}) : (hkSoft k).1 = (hkSel k).1 :=
    potentialSelection_finiteFamily_eq hd' U hU_lip hU_nonneg hUconf γ ε hγ hε
      A B hAB k hkSoft hkSel .forward (fun j => (hstationSoft j).1)
      (fun j => (hstationSel j).1)
  have hfiniteStarSel (k : {k : ℝ // 0 < k}) : (hkStarSoft k).1 = (hkStarSel k).1 :=
    potentialSelection_finiteFamily_eq hd' U hU_lip hU_nonneg hUconf γ ε hγ hε
      A B hAB k hkStarSoft hkStarSel .adjoint (fun j => (hstationSoft j).2)
      (fun j => (hstationSel j).2)
  have hhardEq : ∀ x, hInfSel x = hInfWeak x ∧ hStarInfSel x = hStarInfWeak x := by
    intro x
    have hforwardSeq : ∀ᶠ k : {k : ℝ // 0 < k} in atTop,
        (hkWeak k).1 x = (hkSel k).1 x :=
      Filter.Eventually.of_forall fun k => by
        exact congrArg (fun F : C(GKEK.Phase d, ℝ) => F x)
          ((hfiniteFWeak k).symm.trans (hfiniteFSel k))
    have hstarSeq : ∀ᶠ k : {k : ℝ // 0 < k} in atTop,
        (hkStarWeak k).1 x = (hkStarSel k).1 x :=
      Filter.Eventually.of_forall fun k => by
        exact congrArg (fun F : C(GKEK.Phase d, ℝ) => F x)
          ((hfiniteStarWeak k).symm.trans (hfiniteStarSel k))
    have hfwd : Tendsto (fun k => (hkSel k).1 x) atTop (𝓝 (hInfWeak x)) :=
      Tendsto.congr' hforwardSeq (hpointWeak x).1
    have hstar : Tendsto (fun k => (hkStarSel k).1 x) atTop
        (𝓝 (hStarInfWeak x)) := Tendsto.congr' hstarSeq (hpointWeak x).2
    exact ⟨tendsto_nhds_unique (hhardSel x).1 hfwd,
      tendsto_nhds_unique (hhardSel x).2 hstar⟩
  have hGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) := by
    let hconf' : GKEK.Internal.Cauchy.QuadraticallyConfined U :=
      ⟨c, C, hc, hC, hconf⟩
    refine ⟨?_⟩
    simpa [GKEK.gibbsTotalMass] using
      (GKEK.Internal.Cauchy.kineticDivergenceFiniteWeight hd' U ε hε
        hU_lip hU_nonneg hconf').1
  haveI gkePotentialSelectionGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) :=
    hGibbsFinite
  have hrepStarAE : ∀ k t, 0 < t → ustarRep k t =ᵐ[GKEK.gibbs U ε] ustar k t := by
    intro k t ht
    simpa [ustarRep, ht] using (haeSoft k t ht).2
  have hrepAE : ∀ k t, 0 < t → uRep k t =ᵐ[GKEK.gibbs U ε] u k t := by
    intro k t ht
    simpa [uRep, ht] using (haeSoft k t ht).1
  have hrepStarCont : ∀ k, ContinuousOn
      (fun z : ℝ × GKEK.Phase d => ustarRep k z.1 z.2)
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    intro k
    apply ContinuousOn.congr (hcontSoft k).2
    intro z hz
    have ht : 0 < z.1 := by simpa using hz.1
    simp [ustarRep, ht, Function.uncurry]
  have hrepCont : ∀ k, ContinuousOn
      (fun z : ℝ × GKEK.Phase d => uRep k z.1 z.2)
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    intro k
    apply ContinuousOn.congr (hcontSoft k).1
    intro z hz
    have ht : 0 < z.1 := by simpa using hz.1
    simp [uRep, ht, Function.uncurry]
  have hrepStarZero : ∀ k x, ustarRep k 0 x = 0 := by
    intro k x
    simp [ustarRep]
  have hrepZero : ∀ k x, uRep k 0 x = 0 := by
    intro k x
    simp [uRep]
  have hpositiveBounds : ∀ k t, 0 < t → ∀ x,
      0 ≤ uRep k t x ∧ uRep k t x ≤ 1 ∧
      0 ≤ ustarRep k t x ∧ ustarRep k t x ≤ 1 := by
    intro k t ht x
    have h := hmonoSoft k t 1 ht one_pos x
    constructor
    · simpa [uRep, ht] using h.1
    constructor
    · simpa [uRep, ht] using le_trans h.2.1 h.2.2.1
    constructor
    · simpa [ustarRep, ht] using h.2.2.2.1
    · simpa [ustarRep, ht] using le_trans h.2.2.2.2.1 h.2.2.2.2.2
  have hmonoStar : ∀ k x, MonotoneOn (fun t => ustarRep k t x) (Set.Ici 0) := by
    intro k x a ha b hb hab
    by_cases ha0 : a = 0
    · subst a
      by_cases hb0 : b = 0
      · simp [ustarRep, hb0]
      · have hbt : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        simpa [ustarRep, hbt] using (hpositiveBounds k b hbt x).2.2.1
    · have hat : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      by_cases habEq : a = b
      · simp [habEq]
      · have hlt : a < b := lt_of_le_of_ne hab habEq
        have hs : 0 < b - a := sub_pos.mpr hlt
        have hbt : 0 < b := lt_trans hat hlt
        have h := (hmonoSoft k a (b - a) hat hs x).2.2.2.2.1
        simpa [ustarRep, hat, hbt, add_sub_cancel_left] using h
  have hmonoForward : ∀ k x, MonotoneOn (fun t => uRep k t x) (Set.Ici 0) := by
    intro k x a ha b hb hab
    by_cases ha0 : a = 0
    · subst a
      by_cases hb0 : b = 0
      · simp [uRep, hb0]
      · have hbt : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        simpa [uRep, hbt] using (hpositiveBounds k b hbt x).1
    · have hat : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      by_cases habEq : a = b
      · simp [habEq]
      · have hlt : a < b := lt_of_le_of_ne hab habEq
        have hs : 0 < b - a := sub_pos.mpr hlt
        have hbt : 0 < b := lt_trans hat hlt
        have h := (hmonoSoft k a (b - a) hat hs x).2.1
        simpa [uRep, hat, hbt, add_sub_cancel_left] using h
  have htimeStar : ∀ k x, Tendsto (fun t => ustarRep k t x) atTop
      (𝓝 (hstar k x)) := by
    intro k x
    have heq : (fun t => uStarRepRaw k t x) =ᶠ[atTop]
        (fun t => ustarRep k t x) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      simp [ustarRep, ht]
    have hraw := (hlimSoft k x).2.2.2
    exact (Tendsto.congr' heq hraw)
  have htimeForward : ∀ k x, Tendsto (fun t => uRep k t x) atTop
      (𝓝 (h k x)) := by
    intro k x
    have heq : (fun t => uRepRaw k t x) =ᶠ[atTop]
        (fun t => uRep k t x) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      simp [uRep, ht]
    have hraw := (hlimSoft k x).2.2.1
    exact Tendsto.congr' heq hraw
  have htimeSqStar : ∀ k, Tendsto
      (fun t => ∫ x, (ustarRep k t x - hstar k x) ^ 2 ∂GKEK.gibbs U ε)
      atTop (𝓝 0) := by
    intro k
    have heq : (fun t => ∫ x, (uStarRepRaw k t x - (hkStarSoft k).1 x) ^ 2
        ∂GKEK.gibbs U ε) =ᶠ[atTop]
        (fun t => ∫ x, (ustarRep k t x - hstar k x) ^ 2 ∂GKEK.gibbs U ε) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      simp [ustarRep, hstar, ht]
    exact Tendsto.congr' heq (hl2Soft k).2
  have htimeSqForward : ∀ k, Tendsto
      (fun t => ∫ x, (uRep k t x - h k x) ^ 2 ∂GKEK.gibbs U ε)
      atTop (𝓝 0) := by
    intro k
    have heq : (fun t => ∫ x, (uRepRaw k t x - (hkSoft k).1 x) ^ 2
        ∂GKEK.gibbs U ε) =ᶠ[atTop]
        (fun t => ∫ x, (uRep k t x - h k x) ^ 2 ∂GKEK.gibbs U ε) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      simp [uRep, h, ht]
    exact Tendsto.congr' heq (hl2Soft k).1
  have hpenStarTendsto : ∀ x, Tendsto (fun k => hstar k x) atTop
      (𝓝 (hStarInf x)) := by
    intro x
    have heq : (fun k => hstar k x) =ᶠ[atTop]
        (fun k => (hkStarSel k).1 x) :=
      Filter.Eventually.of_forall fun k =>
        congrArg (fun F : C(GKEK.Phase d, ℝ) => F x) (hfiniteStarSel k)
    have h := Tendsto.congr' heq.symm (hhardSel x).2
    simpa [hstar, hStarInf] using h
  have hpenForwardTendsto : ∀ x, Tendsto (fun k => h k x) atTop
      (𝓝 (hInf x)) := by
    intro x
    have heq : (fun k => h k x) =ᶠ[atTop]
        (fun k => (hkSel k).1 x) :=
      Filter.Eventually.of_forall fun k =>
        congrArg (fun F : C(GKEK.Phase d, ℝ) => F x) (hfiniteFSel k)
    have h := Tendsto.congr' heq.symm (hhardSel x).1
    simpa [hInf] using h
  have hhardSqStar : Tendsto
      (fun k => ∫ x, (hstar k x - hStarInf x) ^ 2 ∂GKEK.gibbs U ε)
      atTop (𝓝 0) := by
    have heq : (fun k => ∫ x, ((hkStarSel k).1 x - hStarInfSel x) ^ 2
        ∂GKEK.gibbs U ε) =ᶠ[atTop]
        (fun k => ∫ x, (hstar k x - hStarInf x) ^ 2 ∂GKEK.gibbs U ε) := by
      filter_upwards [Filter.Eventually.of_forall fun k => True.intro] with k _
      simp [hstar, hStarInf, hfiniteStarSel k]
    exact Tendsto.congr' heq hhardL2StarSel
  have hhardSqForward : Tendsto
      (fun k => ∫ x, (h k x - hInf x) ^ 2 ∂GKEK.gibbs U ε)
      atTop (𝓝 0) := by
    have heq : (fun k => ∫ x, ((hkSel k).1 x - hInfSel x) ^ 2
        ∂GKEK.gibbs U ε) =ᶠ[atTop]
        (fun k => ∫ x, (h k x - hInf x) ^ 2 ∂GKEK.gibbs U ε) := by
      filter_upwards [Filter.Eventually.of_forall fun k => True.intro] with k _
      simp [h, hInf, hfiniteFSel k]
    exact Tendsto.congr' heq hhardL2Sel
  have hHardMemStar : ∀ k, MemLp (fun x => hstar k x - hStarInf x)
      (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
    intro k
    have hfinite : MemLp (hstar k) (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
      have hbound : ∀ x, ‖hstar k x‖ ≤ (1 : ℝ) := by
        intro x
        rw [Real.norm_eq_abs, abs_of_nonneg ((hkStarSoft k).2 x).1]
        exact (hkStarSoft k).2 x |>.2
      exact MemLp.of_bound ((hkStarSoft k).1.continuous.aestronglyMeasurable)
        1 (Filter.Eventually.of_forall hbound)
    exact hfinite.sub hmemStarSel
  have hHardMemForward : ∀ k, MemLp (fun x => h k x - hInf x)
      (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
    intro k
    have hfinite : MemLp (h k) (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
      have hbound : ∀ x, ‖h k x‖ ≤ (1 : ℝ) := by
        intro x
        rw [Real.norm_eq_abs, abs_of_nonneg ((hkSoft k).2 x).1]
        exact (hkSoft k).2 x |>.2
      exact MemLp.of_bound ((hkSoft k).1.continuous.aestronglyMeasurable)
        1 (Filter.Eventually.of_forall hbound)
    exact hfinite.sub hmemSel
  have hTimeMemStar : ∀ k t, MemLp (fun x => ustarRep k t x - hstar k x)
      (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
    intro k t
    have hcont : Continuous (fun x => ustarRep k t x - hstar k x) := by
      have hslice : Continuous (ustarRep k t) := by
        by_cases ht : 0 < t
        · exact potentialSelection_continuousSlice ustarRep k t ht (hrepStarCont k)
        · simpa [ustarRep, ht] using continuous_const
      exact hslice.sub (hkStarSoft k).1.continuous
    have hbound : ∀ x, ‖ustarRep k t x - hstar k x‖ ≤ (1 : ℝ) := by
      intro x
      have hr : 0 ≤ ustarRep k t x ∧ ustarRep k t x ≤ 1 := by
        by_cases ht : 0 < t
        · exact (hpositiveBounds k t ht x).2.2
        · simp [ustarRep, ht]
      have hh := (hkStarSoft k).2 x
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hr.1, hh.2], by linarith [hr.2, hh.1]⟩
    exact MemLp.of_bound hcont.aestronglyMeasurable 1
      (Filter.Eventually.of_forall hbound)
  have hTimeMemForward : ∀ k t, MemLp (fun x => uRep k t x - h k x)
      (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
    intro k t
    have hcont : Continuous (fun x => uRep k t x - h k x) := by
      have hslice : Continuous (uRep k t) := by
        by_cases ht : 0 < t
        · exact potentialSelection_continuousSlice uRep k t ht (hrepCont k)
        · simpa [uRep, ht] using continuous_const
      exact hslice.sub (hkSoft k).1.continuous
    have hbound : ∀ x, ‖uRep k t x - h k x‖ ≤ (1 : ℝ) := by
      intro x
      have hr : 0 ≤ uRep k t x ∧ uRep k t x ≤ 1 := by
        by_cases ht : 0 < t
        · exact ⟨(hpositiveBounds k t ht x).1, (hpositiveBounds k t ht x).2.1⟩
        · simp [uRep, ht]
      have hh := (hkSoft k).2 x
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hr.1, hh.2], by linarith [hr.2, hh.1]⟩
    exact MemLp.of_bound hcont.aestronglyMeasurable 1
      (Filter.Eventually.of_forall hbound)
  have htimeENormStar : ∀ k, Tendsto
      (fun t => eLpNorm (fun x => ustarRep k t x - hstar k x)
        (2 : ℝ≥0∞) (GKEK.gibbs U ε)) atTop (𝓝 0) := by
    intro k
    exact potentialSelection_eLpNorm_tendsto_of_integral_sq
      (fun t x => ustarRep k t x - hstar k x) (hTimeMemStar k) (htimeSqStar k)
  have htimeENormForward : ∀ k, Tendsto
      (fun t => eLpNorm (fun x => uRep k t x - h k x)
        (2 : ℝ≥0∞) (GKEK.gibbs U ε)) atTop (𝓝 0) := by
    intro k
    exact potentialSelection_eLpNorm_tendsto_of_integral_sq
      (fun t x => uRep k t x - h k x) (hTimeMemForward k) (htimeSqForward k)
  have hhardENormStar : Tendsto
      (fun k => eLpNorm (fun x => hstar k x - hStarInf x)
        (2 : ℝ≥0∞) (GKEK.gibbs U ε)) atTop (𝓝 0) :=
    potentialSelection_eLpNorm_tendsto_of_integral_sq
      (fun k x => hstar k x - hStarInf x) hHardMemStar hhardSqStar
  have hhardENormForward : Tendsto
      (fun k => eLpNorm (fun x => h k x - hInf x)
        (2 : ℝ≥0∞) (GKEK.gibbs U ε)) atTop (𝓝 0) :=
    potentialSelection_eLpNorm_tendsto_of_integral_sq
      (fun k x => h k x - hInf x) hHardMemForward hhardSqForward
  have hAclosed : IsClosed A.1 := by
    rcases A.2 with ⟨Ω, _, hAeq⟩
    rw [hAeq]
    exact isClosed_closure
  have hBclosed : IsClosed B.1 := by
    rcases B.2 with ⟨Ω, _, hBeq⟩
    rw [hBeq]
    exact isClosed_closure
  have hEopen : IsOpen ((A.1 ∪ B.1)ᶜ) := (hAclosed.union hBclosed).isOpen_compl
  have hholderInf : ∀ K, IsCompact K → K ⊆ (A.1 ∪ B.1)ᶜ →
      ∃ C α : ℝ, 0 < α ∧ ∀ x y, x ∈ K → y ∈ K →
        |hInf x - hInf y| ≤ C * dist x y ^ α := by
    intro K hK hKext
    obtain ⟨C₀, α, hα, hbound, _⟩ := hholderWeak K hK hKext
    refine ⟨C₀, α, hα, ?_⟩
    intro x y hx hy
    simpa [hInf, (hhardEq x).1, (hhardEq y).1] using hbound x y hx hy
  have hholderStarInf : ∀ K, IsCompact K → K ⊆ (A.1 ∪ B.1)ᶜ →
      ∃ C α : ℝ, 0 < α ∧ ∀ x y, x ∈ K → y ∈ K →
        |hStarInf x - hStarInf y| ≤ C * dist x y ^ α := by
    intro K hK hKext
    obtain ⟨C₀, α, hα, _, hbound⟩ := hholderWeak K hK hKext
    refine ⟨C₀, α, hα, ?_⟩
    intro x y hx hy
    simpa [hStarInf, (hhardEq x).2, (hhardEq y).2] using hbound x y hx hy
  have hcontInf : ContinuousOn hInf ((A.1 ∪ B.1)ᶜ) :=
    potentialSelection_continuousOn_of_compactHolder ((A.1 ∪ B.1)ᶜ)
      hInf hEopen hholderInf
  have hcontStarInf : ContinuousOn hStarInf ((A.1 ∪ B.1)ᶜ) :=
    potentialSelection_continuousOn_of_compactHolder ((A.1 ∪ B.1)ᶜ)
      hStarInf hEopen hholderStarInf
  have hrangeHard : ∀ x, 0 ≤ hStarInf x ∧ hStarInf x ≤ 1 ∧
      0 ≤ hInf x ∧ hInf x ≤ 1 := by
    intro x
    rcases hrangeWeak x with ⟨hfw0, hfw1, hstar0, hstar1⟩
    exact ⟨by simpa [hStarInf, (hhardEq x).2] using hstar0,
      by simpa [hStarInf, (hhardEq x).2] using hstar1,
      by simpa [hInf, (hhardEq x).1] using hfw0,
      by simpa [hInf, (hhardEq x).1] using hfw1⟩
  have htermA : ∀ x ∈ interior A.1, hInf x = 1 ∧ hStarInf x = 1 := by
    intro x hx
    constructor
    · simpa [hInf, (hhardEq x).1] using htermAWeak x hx
    · simpa [hStarInf, (hhardEq x).2] using htermAStarWeak x hx
  have htermB : ∀ x ∈ interior B.1, hInf x = 0 ∧ hStarInf x = 0 := by
    intro x hx
    constructor
    · simpa [hInf, (hhardEq x).1] using htermBWeak x hx
    · simpa [hStarInf, (hhardEq x).2] using htermBStarWeak x hx
  have hfull :
      (∀ k, ContinuousOn (fun z : ℝ × GKEK.Phase d => ustarRep k z.1 z.2)
        (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) ∧
        (∀ t, 0 < t → ustarRep k t =ᵐ[GKEK.gibbs U ε] ustar k t) ∧
        (∀ x, ustarRep k 0 x = 0)) ∧
      (∀ k, ContinuousOn (fun z : ℝ × GKEK.Phase d => uRep k z.1 z.2)
        (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) ∧
        (∀ t, 0 < t → uRep k t =ᵐ[GKEK.gibbs U ε] u k t) ∧
        (∀ x, uRep k 0 x = 0)) ∧
      (∀ k x, MonotoneOn (fun t => ustarRep k t x) (Set.Ici 0) ∧
        Tendsto (fun t => ustarRep k t x) atTop (𝓝 (hstar k x))) ∧
      (∀ k x, MonotoneOn (fun t => uRep k t x) (Set.Ici 0) ∧
        Tendsto (fun t => uRep k t x) atTop (𝓝 (h k x))) ∧
      (∀ k x, Continuous (hstar k) ∧ Continuous (h k) ∧ 0 ≤ hstar k x ∧
        hstar k x ≤ 1 ∧ 0 ≤ h k x ∧ h k x ≤ 1) ∧
      (∀ k, Tendsto (fun t => eLpNorm (fun x => ustarRep k t x - hstar k x)
          2 (GKEK.gibbs U ε)) atTop (𝓝 0) ∧
        Tendsto (fun t => eLpNorm (fun x => uRep k t x - h k x)
          2 (GKEK.gibbs U ε)) atTop (𝓝 0)) ∧
      (∀ x, Tendsto (fun k => hstar k x) atTop (𝓝 (hStarInf x)) ∧
        Tendsto (fun k => h k x) atTop (𝓝 (hInf x))) ∧
      (∀ x, 0 ≤ hStarInf x ∧ hStarInf x ≤ 1 ∧ 0 ≤ hInf x ∧ hInf x ≤ 1) ∧
      Tendsto (fun k => eLpNorm (fun x => hstar k x - hStarInf x)
        2 (GKEK.gibbs U ε)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun x => h k x - hInf x)
        2 (GKEK.gibbs U ε)) atTop (𝓝 0) ∧
      ContinuousOn hStarInf ((A.1 ∪ B.1)ᶜ) ∧ ContinuousOn hInf ((A.1 ∪ B.1)ᶜ) ∧
      (∀ x ∈ interior A.1, hInf x = 1 ∧ hStarInf x = 1) ∧
      (∀ x ∈ interior B.1, hInf x = 0 ∧ hStarInf x = 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, htermA, htermB⟩
    · intro k
      exact ⟨hrepStarCont k, hrepStarAE k, hrepStarZero k⟩
    · intro k
      exact ⟨hrepCont k, hrepAE k, hrepZero k⟩
    · intro k x
      exact ⟨hmonoStar k x, htimeStar k x⟩
    · intro k x
      exact ⟨hmonoForward k x, htimeForward k x⟩
    · intro k x
      exact ⟨(hkStarSoft k).1.continuous, (hkSoft k).1.continuous,
        ((hkStarSoft k).2 x).1, ((hkStarSoft k).2 x).2,
        ((hkSoft k).2 x).1, ((hkSoft k).2 x).2⟩
    · intro k
      exact ⟨htimeENormStar k, htimeENormForward k⟩
    · intro x
      exact ⟨hpenStarTendsto x, hpenForwardTendsto x⟩
    · exact hrangeHard
    · exact hhardENormStar
    · exact hhardENormForward
    · exact hcontStarInf
    · exact hcontInf
  let D : PotentialSelectionData U γ ε A.1 B.1 := {
    hd := hd
    hU_lip := hU_lip
    hU_nonneg := hU_nonneg
    hU_confined := ⟨c, C, hc, hC, hconf⟩
    q_a := q_a
    q_b := q_b
    hqa_min := hqa_min
    hqb_min := hqb_min
    hqab := hqab
    hminima := hminima
    lam := lam
    r_a := r_a
    r_b := r_b
    hγ := hγ
    hε := hε
    hra := hra
    hrb := hrb
    Adata := A
    Bdata := B
    hAeq := rfl
    hBeq := rfl
    hAB := hAB
    hA_ball := hA_ball
    hB_ball := hB_ball
    hA_well := hA_well
    hB_well := hB_well
    ustar := ustar
    u := u
    hustar := hustar
    hu := hu
    ustarRep := ustarRep
    uRep := uRep
    hstar := hstar
    h := h
    hStarInf := hStarInf
    hInf := hInf
    fullSpecification := hfull }
  have hdataNonempty : Nonempty (PotentialSelectionData U γ ε A.1 B.1) := ⟨D⟩
  let chosen : PotentialSelectionData U γ ε A.1 B.1 := Classical.choice hdataNonempty
  have hchosen : chosenPotentialSelectionData U γ ε A.1 B.1 = some chosen := by
    simp [chosenPotentialSelectionData, hdataNonempty, chosen]
  have hdataUnique := potentialSelectionData_unique chosen D
  have hselectedForward : ∀ x,
      GKEK.Internal.Wells.selectedForwardPotential U γ ε A.1 B.1 x = hInf x := by
    intro x
    simp [GKEK.Internal.Wells.selectedForwardPotential, hchosen]
    simpa [hInf] using (hdataUnique.2.2.2 x).2
  have hselectedAdjoint : ∀ x,
      GKEK.Internal.Wells.selectedAdjointPotential U γ ε A.1 B.1 x = hStarInf x := by
    intro x
    simp [GKEK.Internal.Wells.selectedAdjointPotential, hchosen]
    simpa [hStarInf] using (hdataUnique.2.2.2 x).1
  have hselectedFinite : ∀ k x,
      GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k.1 A.1 B.1 x = hstar k x := by
    intro k x
    simp [GKEK.Internal.Wells.penalizedAdjointPotential, k.2, hchosen]
    simpa [hstar] using (hdataUnique.2.2.1 k x).1
  rcases hfull with ⟨hrepStarOut, hrepOut, hmonoStarOut, hmonoOut,
    hfiniteOut, htimeENormOut, hpenTendOut, hrangeOut, hhardENormStarOut,
    hhardENormOut, hcontStarOut, hcontOut, htermAOut, htermBOut⟩
  exact ⟨ustarRep, uRep, hstar, h, hStarInf, hInf,
    hrepStarOut, hrepOut, hmonoStarOut, hmonoOut, hfiniteOut, htimeENormOut,
    hpenTendOut, hrangeOut, hhardENormStarOut, hhardENormOut,
    hcontStarOut, hcontOut, htermAOut, htermBOut,
    hselectedForward, hselectedAdjoint, hselectedFinite⟩

end GKEK.Internal.Wells

end
