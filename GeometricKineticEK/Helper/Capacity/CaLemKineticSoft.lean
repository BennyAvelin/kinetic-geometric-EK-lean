/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs
import GeometricKineticEK.Helper.Capacity.CaLemKineticSoftTimeMonotonicity
import GeometricKineticEK.Helper.Capacity.CaLemKineticSoftTimeLimitPointwise
import GeometricKineticEK.Helper.Capacity.CaLemKineticSoftTimeAveragedEnergy
import GeometricKineticEK.Helper.Capacity.CaEqKineticSoftEquation
import GeometricKineticEK.Helper.Capacity.CaEqKineticSoftAdjointEquation
import GeometricKineticEK.Helper.Capacity.CaLemKineticSoftStationaryHolder
import GeometricKineticEK.Helper.Capacity.CaLemKineticSoftStationaryUniqueness
import GeometricKineticEK.Helper.Capacity.CaEqKineticMassBounds
import GeometricKineticEK.Helper.Capacity.CaEqKineticAdjointMassBounds
import GeometricKineticEK.Helper.Capacity.CaEqKineticSoftMassEquality
import GeometricKineticEK.Helper.Capacity.CaEqPdeSoftEnergy
import GeometricKineticEK.Helper.Cauchy.CaEqKineticDivergenceFiniteWeight

/-! # Finite-penalty equilibrium potentials -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Manifold

namespace GKEK.Internal.Capacity

private theorem kineticSoftAuxiliaryBoundaryLifting {d : ℕ}
    (A B : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) :
    ∃ fB, IsKineticBoundaryLifting B.1 A.1 fB := by
  classical
  have hAclosed : IsClosed A.1 := by
    rcases A.2 with ⟨Ω, _, hAeq⟩
    rw [hAeq]
    exact isClosed_closure
  have hAcompact : IsCompact A.1 := by
    rcases A.2 with ⟨Ω, hΩ, hAeq⟩
    rw [hAeq]
    exact hΩ.1.isCompact_closure
  have hBclosed : IsClosed B.1 := by
    rcases B.2 with ⟨Ω, _, hBeq⟩
    rw [hBeq]
    exact isClosed_closure
  have hBcompact : IsCompact B.1 := by
    rcases B.2 with ⟨Ω, hΩ, hBeq⟩
    rw [hBeq]
    exact hΩ.1.isCompact_closure
  have hBAc : B.1 ⊆ A.1ᶜ := by
    intro x hxB hxA
    exact (Set.disjoint_left.mp hAB) hxA hxB
  obtain ⟨L, hLcompact, hLclosed, hBL, hLAc⟩ :=
    exists_compact_closed_between hBcompact hAclosed.isOpen_compl hBAc
  obtain ⟨g, hgOne, hgZero, _hgRange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior
      (I := 𝓘(ℝ, GKEK.Phase d)) (M := GKEK.Phase d)
      (n := (⊤ : ℕ∞)) hBclosed hBL
  let fB : GKEK.Phase d → ℝ := g
  have hfBContDiff : ContDiff ℝ ∞ fB := by
    change ContDiff ℝ ∞ (g : GKEK.Phase d → ℝ)
    exact ContMDiff.contDiff g.contMDiff
  have hfBSupport : Function.support fB ⊆ L := by
    intro x hx
    by_contra hxL
    exact hx (by simpa [fB] using hgZero x hxL)
  have hfBCompact : HasCompactSupport fB :=
    HasCompactSupport.of_support_subset_isCompact hLcompact hfBSupport
  let OA : Set (GKEK.Phase d) := interior {x | fB x = 1}
  let OB : Set (GKEK.Phase d) := Lᶜ
  have hgOne' : {x | fB x = 1} ∈ nhdsSet B.1 := by
    change {x | g x = 1} ∈ nhdsSet B.1
    exact hgOne
  have hBneighborhood : B.1 ⊆ OA := by
    intro x hxB
    rw [mem_interior_iff_mem_nhds]
    exact (mem_nhdsSet_iff_forall.mp hgOne') x hxB
  have hAneighborhood : A.1 ⊆ OB := by
    intro x hxA hxL
    exact hLAc hxL hxA
  have hdisj : Disjoint OA OB := by
    apply Set.disjoint_left.mpr
    intro x hxOA hxOB
    have hone : fB x = 1 := interior_subset hxOA
    have hzero : fB x = 0 := by
      simpa [OB] using hgZero x hxOB
    linarith
  refine ⟨fB, ?_⟩
  refine ⟨⟨hfBContDiff, hfBCompact⟩, OA, OB, isOpen_interior,
    hLclosed.isOpen_compl, hBneighborhood, hAneighborhood, hdisj, ?_, ?_⟩
  · intro x hx
    exact interior_subset hx
  · intro x hx
    exact hgZero x hx

private theorem kineticSoftVolumeAbsolutelyContinuousGibbs {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hUlip : LocallyLipschitz U) :
    (volume : Measure (GKEK.Phase d)) ≪ GKEK.gibbs U ε := by
  have hq : Continuous (fun x : GKEK.Phase d => x.q) := WithLp.continuous_fst 2 _ _
  have hp : Continuous (fun x : GKEK.Phase d => x.p) := WithLp.continuous_snd 2 _ _
  have hham : Continuous (GKEK.ham U) := by
    unfold GKEK.ham
    exact (hUlip.continuous.comp hq).add
      ((continuous_norm.comp hp).pow 2 |>.div_const 2)
  have hρ : AEMeasurable
      (fun x : GKEK.Phase d => ENNReal.ofReal (GKEK.gibbsDensity U ε x)) volume := by
    have hc : Continuous (GKEK.gibbsDensity U ε) := by
      unfold GKEK.gibbsDensity
      exact Real.continuous_exp.comp (hham.neg.div_const ε)
    exact (ENNReal.continuous_ofReal.comp hc).measurable.aemeasurable
  have hρpos : ∀ᵐ x ∂volume,
      ENNReal.ofReal (GKEK.gibbsDensity U ε x) ≠ 0 := by
    filter_upwards [] with x
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.exp_pos _
  simpa [GKEK.gibbs, GKEK.gibbsDensity] using
    MeasureTheory.withDensity_absolutelyContinuous' hρ hρpos

private theorem kineticSoftWeakGradientCongr {d : ℕ}
    {v w : GKEK.Phase d → ℝ} {G : GKEK.Phase d → GKEK.Pos d}
    (hvw : v =ᵐ[volume] w)
    (hw : GKEK.HasWeakMomentumGradientOn Set.univ w G) :
    GKEK.HasWeakMomentumGradientOn Set.univ v G := by
  rcases hw with ⟨hD, hGsm, hwLoc, hGLoc, hweak⟩
  refine ⟨hD, hGsm, ?_, hGLoc, ?_⟩
  · intro K hK hKU
    have hvwK : v =ᵐ[volume.restrict K] w :=
      hvw.filter_mono (ae_mono Measure.restrict_le_self)
    exact (MeasureTheory.memLp_congr_ae hvwK).mpr (hwLoc K hK hKU)
  · intro φ hφ hφD i
    have hvwU : v =ᵐ[volume.restrict (Set.univ : Set (GKEK.Phase d))] w := by
      simpa using hvw
    calc
      ∫ x in Set.univ, v x * GKEK.phaseMomentumPartial φ i x ∂volume =
          ∫ x in Set.univ, w x * GKEK.phaseMomentumPartial φ i x ∂volume := by
        apply integral_congr_ae
        filter_upwards [hvwU] with x hx
        rw [hx]
      _ = -∫ x in Set.univ, G x i * φ x ∂volume := hweak φ hφ hφD i

private structure KineticSoftRateData {d : ℕ}
    (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (A B : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1)
    (u uStar : {r : ℝ // 0 < r} → ℝ → GKEK.Phase d → ℝ)
    (k : {r : ℝ // 0 < r})
    (hpen : IsKineticParabolicPenalty hd U hUlip hU0 hUconf γ ε A B hAB k
      (u k) (uStar k)) where
  h : {g : C(GKEK.Phase d, ℝ) // ∀ x, 0 ≤ g x ∧ g x ≤ 1}
  hStar : {g : C(GKEK.Phase d, ℝ) // ∀ x, 0 ≤ g x ∧ g x ≤ 1}
  uRep : ℝ → GKEK.Phase d → ℝ
  uStarRep : ℝ → GKEK.Phase d → ℝ
  G : GKEK.Phase d → GKEK.Pos d
  GStar : GKEK.Phase d → GKEK.Pos d
  cauchy : ∀ T, 0 < T →
    IsKineticCauchySolution .forward U γ ε T (fun _ => 0)
      (fun z => k.1 * A.1.indicator (fun _ => (1 : ℝ)) z.2)
      (fun x => k.1 * (interior A.1 ∪ interior B.1).indicator
        (fun _ => (1 : ℝ)) x) uRep ∧
    IsKineticCauchySolution .adjoint U γ ε T (fun _ => 0)
      (fun z => k.1 * A.1.indicator (fun _ => (1 : ℝ)) z.2)
      (fun x => k.1 * (interior A.1 ∪ interior B.1).indicator
        (fun _ => (1 : ℝ)) x) uStarRep
  continuous :
    ContinuousOn (Function.uncurry uRep) (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) ∧
    ContinuousOn (Function.uncurry uStarRep) (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)))
  agrees : ∀ t, 0 < t →
    uRep t =ᵐ[GKEK.gibbs U ε] u k t ∧
    uStarRep t =ᵐ[GKEK.gibbs U ε] uStar k t
  monotone : ∀ t s, 0 < t → 0 < s → ∀ x,
    0 ≤ uRep t x ∧ uRep t x ≤ uRep (t + s) x ∧ uRep (t + s) x ≤ 1 ∧
    0 ≤ uStarRep t x ∧ uStarRep t x ≤ uStarRep (t + s) x ∧
    uStarRep (t + s) x ≤ 1
  limits : ∀ x,
    h.1 x = ⨆ t : {t : ℝ // 0 < t}, uRep t.1 x ∧
    hStar.1 x = ⨆ t : {t : ℝ // 0 < t}, uStarRep t.1 x ∧
    Tendsto (fun t => uRep t x) atTop (𝓝 (h.1 x)) ∧
    Tendsto (fun t => uStarRep t x) atTop (𝓝 (hStar.1 x))
  l2Limits :
    Tendsto (fun t => ∫ x, (uRep t x - h.1 x) ^ 2 ∂GKEK.gibbs U ε) atTop (𝓝 0) ∧
    Tendsto (fun t => ∫ x, (uStarRep t x - hStar.1 x) ^ 2 ∂GKEK.gibbs U ε)
      atTop (𝓝 0)
  equations :
    GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε h.1
      (fun x => k.1 * A.1.indicator (fun _ => (1 : ℝ)) x -
        k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * h.1 x) ∧
    GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε hStar.1
      (fun x => k.1 * A.1.indicator (fun _ => (1 : ℝ)) x -
        k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * hStar.1 x)
  gradients :
    GKEK.HasWeakMomentumGradientOn Set.univ h.1 G ∧
    MemLp G (2 : ℝ≥0∞) (GKEK.gibbs U ε) ∧
    GKEK.HasWeakMomentumGradientOn Set.univ hStar.1 GStar ∧
    MemLp GStar (2 : ℝ≥0∞) (GKEK.gibbs U ε)
  holder : ∀ K, IsCompact K →
    ∃ C α : ℝ, 0 < α ∧
      (∀ x y, x ∈ K → y ∈ K → |h.1 x - h.1 y| ≤ C * dist x y ^ α) ∧
      ∀ x y, x ∈ K → y ∈ K → |hStar.1 x - hStar.1 y| ≤ C * dist x y ^ α
  uniqueForward : ∀ v,
    (∃ Cv : ℝ, 0 ≤ Cv ∧ ∀ x, |v x| ≤ Cv) →
    GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε v
      (fun x => k.1 * A.1.indicator (fun _ => (1 : ℝ)) x -
        k.1 * (interior A.1 ∪ interior B.1).indicator
          (fun _ => (1 : ℝ)) x * v x) →
    v =ᵐ[GKEK.gibbs U ε] h.1
  uniqueAdjoint : ∀ v,
    (∃ Cv : ℝ, 0 ≤ Cv ∧ ∀ x, |v x| ≤ Cv) →
    GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε v
      (fun x => k.1 * A.1.indicator (fun _ => (1 : ℝ)) x -
        k.1 * (interior A.1 ∪ interior B.1).indicator
          (fun _ => (1 : ℝ)) x * v x) →
    v =ᵐ[GKEK.gibbs U ε] hStar.1

private theorem kineticSoftCombineHolder {X : Type*} [PseudoMetricSpace X]
    (f g : X → ℝ)
    (hf : ∀ K, IsCompact K → ∃ C α : ℝ, 0 < α ∧
      ∀ x y, x ∈ K → y ∈ K → |f x - f y| ≤ C * dist x y ^ α)
    (hg : ∀ K, IsCompact K → ∃ C α : ℝ, 0 < α ∧
      ∀ x y, x ∈ K → y ∈ K → |g x - g y| ≤ C * dist x y ^ α) :
    ∀ K, IsCompact K → ∃ C α : ℝ, 0 < α ∧
      (∀ x y, x ∈ K → y ∈ K → |f x - f y| ≤ C * dist x y ^ α) ∧
      ∀ x y, x ∈ K → y ∈ K → |g x - g y| ≤ C * dist x y ^ α := by
  intro K hK
  rcases hf K hK with ⟨Cf, αf, hαf, hf⟩
  rcases hg K hK with ⟨Cg, αg, hαg, hg⟩
  let D : ℝ := max 1 (Metric.diam K)
  let α : ℝ := min αf αg
  let Cf' : ℝ := max Cf 0
  let Cg' : ℝ := max Cg 0
  let C : ℝ := max (Cf' * D ^ αf) (Cg' * D ^ αg)
  have hD : 1 ≤ D := le_max_left _ _
  have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hα : 0 < α := lt_min hαf hαg
  have hCf' : 0 ≤ Cf' := le_max_right _ _
  have hCg' : 0 ≤ Cg' := le_max_right _ _
  have hC : 0 ≤ C :=
    le_trans (mul_nonneg hCf' (Real.rpow_nonneg hDpos.le _)) (le_max_left _ _)
  have hdist (x y : X) (hx : x ∈ K) (hy : y ∈ K) : dist x y ≤ D := by
    exact (Metric.dist_le_diam_of_mem hK.isBounded hx hy).trans (le_max_right _ _)
  have hDαf : 1 ≤ D ^ αf := Real.one_le_rpow hD hαf.le
  have hDαg : 1 ≤ D ^ αg := Real.one_le_rpow hD hαg.le
  refine ⟨C, α, hα, ?_, ?_⟩
  · intro x y hx hy
    have hr0 : 0 ≤ dist x y := dist_nonneg
    have hrD := hdist x y hx hy
    have hpow : (dist x y) ^ αf ≤ D ^ αf * (dist x y) ^ α := by
      by_cases hr1 : dist x y ≤ 1
      · calc
          (dist x y) ^ αf ≤ (dist x y) ^ α :=
            Real.rpow_le_rpow_of_exponent_ge' hr0 hr1 hα.le (min_le_left _ _)
          _ ≤ D ^ αf * (dist x y) ^ α :=
            le_mul_of_one_le_left (Real.rpow_nonneg hr0 _) hDαf
      · have hlarge : 1 ≤ dist x y := le_of_not_ge hr1
        calc
          (dist x y) ^ αf ≤ D ^ αf :=
            Real.rpow_le_rpow hr0 hrD hαf.le
          _ ≤ D ^ αf * (dist x y) ^ α :=
            le_mul_of_one_le_right (Real.rpow_nonneg hDpos.le _) (Real.one_le_rpow hlarge hα.le)
    calc
      |f x - f y| ≤ Cf * (dist x y) ^ αf := hf x y hx hy
      _ ≤ Cf' * (dist x y) ^ αf :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr0 _)
      _ ≤ Cf' * (D ^ αf * (dist x y) ^ α) :=
        mul_le_mul_of_nonneg_left hpow hCf'
      _ = (Cf' * D ^ αf) * (dist x y) ^ α := by ring
      _ ≤ C * (dist x y) ^ α :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr0 _)
  · intro x y hx hy
    have hr0 : 0 ≤ dist x y := dist_nonneg
    have hrD := hdist x y hx hy
    have hpow : (dist x y) ^ αg ≤ D ^ αg * (dist x y) ^ α := by
      by_cases hr1 : dist x y ≤ 1
      · calc
          (dist x y) ^ αg ≤ (dist x y) ^ α :=
            Real.rpow_le_rpow_of_exponent_ge' hr0 hr1 hα.le (min_le_right _ _)
          _ ≤ D ^ αg * (dist x y) ^ α :=
            le_mul_of_one_le_left (Real.rpow_nonneg hr0 _) hDαg
      · have hlarge : 1 ≤ dist x y := le_of_not_ge hr1
        calc
          (dist x y) ^ αg ≤ D ^ αg :=
            Real.rpow_le_rpow hr0 hrD hαg.le
          _ ≤ D ^ αg * (dist x y) ^ α :=
            le_mul_of_one_le_right (Real.rpow_nonneg hDpos.le _) (Real.one_le_rpow hlarge hα.le)
    calc
      |g x - g y| ≤ Cg * (dist x y) ^ αg := hg x y hx hy
      _ ≤ Cg' * (dist x y) ^ αg :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr0 _)
      _ ≤ Cg' * (D ^ αg * (dist x y) ^ α) :=
        mul_le_mul_of_nonneg_left hpow hCg'
      _ = (Cg' * D ^ αg) * (dist x y) ^ α := by ring
      _ ≤ C * (dist x y) ^ α :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr0 _)

private theorem kineticSoftInteriorUnion {X : Type*} [TopologicalSpace X]
    (A B : Set X) (hA : IsClosed A) (hB : IsClosed B)
    (hAB : Disjoint A B) : interior (A ∪ B) = interior A ∪ interior B := by
  have hclosure : Disjoint (closure A) (closure B) := by
    simpa [hA.closure_eq, hB.closure_eq] using hAB
  exact interior_union_of_disjoint_closure hclosure

private theorem kineticSoftRateData_exists {d : ℕ}
    (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (A B : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1)
    (u uStar : {r : ℝ // 0 < r} → ℝ → GKEK.Phase d → ℝ)
    (k : {r : ℝ // 0 < r})
    (hpen : IsKineticParabolicPenalty hd U hUlip hU0 hUconf γ ε A B hAB k
      (u k) (uStar k)) :
    Nonempty (KineticSoftRateData hd U hUlip hU0 hUconf γ ε hγ hε A B hAB
      u uStar k hpen) := by
  classical
  obtain ⟨urep, ustarep, hraw, hrawStar, hCauchy, hcont, hcontStar, hae,
      hmono, hlimits, hl2, hl2Star, hmem, hmemStar, hbounds⟩ :=
    kineticSoftTimeMonotonicity hd U hUlip hU0 hUconf γ ε hγ hε A B hAB k
      (u k) (uStar k) hpen
  have hpenRep : IsKineticParabolicPenalty hd U hUlip hU0 hUconf γ ε A B hAB k
      urep ustarep := ⟨hγ, hε, hCauchy⟩
  have hlimitsForward : ∀ x, Tendsto (fun t => urep t x) atTop (𝓝 (hraw x)) :=
    fun x => (hlimits x).1
  have hlimitsAdjoint : ∀ x, Tendsto (fun t => ustarep t x) atTop (𝓝 (hrawStar x)) :=
    fun x => (hlimits x).2
  have hmonoForward : ∀ t s, 0 < t → 0 < s → ∀ x,
      0 ≤ urep t x ∧ urep t x ≤ urep (t + s) x ∧ urep (t + s) x ≤ 1 := by
    intro t s ht hs x
    exact ⟨(hmono t s ht hs x).1, (hmono t s ht hs x).2.1,
      (hmono t s ht hs x).2.2.1⟩
  have hForwardEqRaw := kineticSoftEquation hd U hUlip hU0 hUconf γ ε k.1 hγ hε k.2
    A B hAB urep ustarep hraw hpenRep hcont hlimitsForward hl2
  obtain ⟨Gsp, hGspWeak, hGspMem, Graw, hGrawWeak, hGrawMem, _⟩ :=
    kineticSoftTimeAveragedEnergy hd U hUlip hU0 hUconf γ ε hγ hε A B hAB k
      urep ustarep hraw hpenRep hcont hmonoForward hlimitsForward hl2 hmem
  let r : GKEK.Phase d → ℝ := fun x =>
    k.1 * A.1.indicator (fun _ => (1 : ℝ)) x -
      k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * hraw x
  have hrawBound : ∀ x, 0 ≤ hraw x ∧ hraw x ≤ 1 := by
    intro x
    exact ⟨(hbounds x).1, (hbounds x).2.1⟩
  have hrBound : ∀ x, |r x| ≤ k.1 := by
    intro x
    by_cases hxA : x ∈ A.1
    · have hxBI : x ∉ interior B.1 := fun hx =>
        (Set.disjoint_left.mp hAB) hxA (interior_subset hx)
      by_cases hxAI : x ∈ interior A.1
      · have hxUnion : x ∈ interior A.1 ∪ interior B.1 := Or.inl hxAI
        have hcalc : r x = k.1 * (1 - hraw x) := by
          simp [r, Set.indicator_of_mem hxA,
            Set.indicator_of_mem hxUnion]
          ring
        rw [hcalc, abs_of_nonneg (mul_nonneg k.2.le (by linarith [hrawBound x]))]
        nlinarith [hrawBound x, k.2.le]
      · have hxUnion : x ∉ interior A.1 ∪ interior B.1 := by
          simp [hxAI, hxBI]
        simp [r, Set.indicator_of_mem hxA, Set.indicator_of_notMem hxUnion,
          abs_of_pos k.2]
    · have hxAI : x ∉ interior A.1 := fun hx => hxA (interior_subset hx)
      by_cases hxBI : x ∈ interior B.1
      · have hxUnion : x ∈ interior A.1 ∪ interior B.1 := Or.inr hxBI
        have hcalc : r x = -(k.1 * hraw x) := by
          simp [r, Set.indicator_of_notMem hxA,
            Set.indicator_of_mem hxUnion]
        rw [hcalc, abs_neg, abs_of_nonneg (mul_nonneg k.2.le (hrawBound x).1)]
        nlinarith [hrawBound x, k.2.le]
      · have hxUnion : x ∉ interior A.1 ∪ interior B.1 := by
          simp [hxAI, hxBI]
        simpa only [r, Set.indicator_of_notMem hxA,
          Set.indicator_of_notMem hxUnion, mul_zero, zero_mul, zero_sub, neg_zero,
          abs_zero]
          using k.2.le
  have hUconfOrig := hUconf
  obtain ⟨c, hc, C₀, hC₀, hconf⟩ := hUconf
  let hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U :=
    ⟨c, C₀, hc, hC₀, hconf⟩
  obtain ⟨hRep, hRepAE, hRepHolder⟩ := kineticSoftStationaryHolder
    hd U hUlip hU0 hUconfOrig γ ε k.1 hγ hε k.2 hraw r Graw hForwardEqRaw
    hGrawWeak hGrawMem hrawBound hrBound
  have hVolGibbs : volume ≪ GKEK.gibbs U ε :=
    kineticSoftVolumeAbsolutelyContinuousGibbs U ε hUlip
  have hRepVolAE : hRep.1 =ᵐ[volume] hraw := hVolGibbs.ae_eq hRepAE
  let rRep : GKEK.Phase d → ℝ := fun x =>
    k.1 * A.1.indicator (fun _ => (1 : ℝ)) x -
      k.1 * (interior A.1 ∪ interior B.1).indicator
        (fun _ => (1 : ℝ)) x * hRep.1 x
  let rRaw : GKEK.Phase d → ℝ := fun x =>
    k.1 * A.1.indicator (fun _ => (1 : ℝ)) x -
      k.1 * (interior A.1 ∪ interior B.1).indicator
        (fun _ => (1 : ℝ)) x * hraw x
  have hSourceAE : rRep =ᵐ[volume] rRaw := by
    filter_upwards [hRepVolAE] with x hx
    simp only [rRep, rRaw]
    rw [hx]
  have hSourceAEUniv : rRep =ᵐ[volume.restrict (Set.univ : Set (GKEK.Phase d))] rRaw :=
    hSourceAE.filter_mono (ae_mono Measure.restrict_le_self)
  have hAclosed : IsClosed A.1 := by
    rcases A.2 with ⟨Ω, _, hAeq⟩
    rw [hAeq]
    exact isClosed_closure
  have hSourceMeas : Measurable rRep := by
    have hAmeas : MeasurableSet A.1 := hAclosed.measurableSet
    have hABmeas : MeasurableSet (interior A.1 ∪ interior B.1) :=
      isOpen_interior.measurableSet.union isOpen_interior.measurableSet
    dsimp [rRep]
    exact (measurable_const.mul (measurable_const.indicator hAmeas)).sub
      ((measurable_const.mul (measurable_const.indicator hABmeas)).mul
        hRep.continuous.measurable)
  have hSourceLoc : LocallyIntegrableOn rRep Set.univ volume :=
    hForwardEqRaw.2.2.1.mono_eNorm hSourceMeas.aestronglyMeasurable (by
      filter_upwards [hSourceAE] with x hx
      rw [hx])
  have hRepLoc : LocallyIntegrableOn hRep.1 Set.univ volume :=
    hRep.2.locallyIntegrable.locallyIntegrableOn Set.univ
  have hForwardEqRep : GKEK.WeakNegativeGeneratorEquationOn .forward
      Set.univ U γ ε hraw rRep := by
    refine ⟨isOpen_univ, hForwardEqRaw.2.1, hSourceLoc, ?_⟩
    intro φ hφ hφD
    have hrawTest := hForwardEqRaw.2.2.2 φ hφ hφD
    calc
      ∫ x in Set.univ,
          hraw x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume =
        ∫ x in Set.univ, rRaw x * φ x ∂volume := hrawTest
      _ = ∫ x in Set.univ, rRep x * φ x ∂volume := by
            apply integral_congr_ae
            filter_upwards [hSourceAEUniv] with x hx
            rw [hx]
  have hGradRep := kineticSoftWeakGradientCongr hRepVolAE hGrawWeak
  have hMemRep : MemLp hRep.1 (2 : ℝ≥0∞) (GKEK.gibbs U ε) :=
    (MeasureTheory.memLp_congr_ae hRepAE).mpr hmem
  have hL2Rep : Tendsto
      (fun t => ∫ x, (urep t x - hRep.1 x) ^ 2 ∂GKEK.gibbs U ε)
      atTop (𝓝 0) := by
    have hfun : (fun t => ∫ x, (urep t x - hRep.1 x) ^ 2
        ∂GKEK.gibbs U ε) = fun t => ∫ x, (urep t x - hraw x) ^ 2
        ∂GKEK.gibbs U ε := by
      funext t
      apply integral_congr_ae
      filter_upwards [hRepAE] with x hx
      rw [hx]
    simpa only [hfun] using hl2
  have hPoint := kineticSoftTimeLimitPointwise hd U hUlip hU0 hUconfOrig γ ε k.1
    hγ hε k.2 A B hAB urep ustarep hRep hraw Graw
    ⟨hGradRep, hGrawMem⟩ hMemRep hpenRep hcont
    hmonoForward
    hForwardEqRep hRepAE hL2Rep
  have hRange : ∀ x, 0 ≤ hRep.1 x ∧ hRep.1 x ≤ 1 := by
    intro x
    rw [hPoint.2.1 x]
    have hBdd : BddAbove
        (Set.range fun t : {t : ℝ // 0 < t} => urep t.1 x) := by
      refine ⟨1, ?_⟩
      rintro y ⟨t, rfl⟩
      exact ((hmono t.1 1 t.2 one_pos x).2.1).trans
        ((hmono t.1 1 t.2 one_pos x).2.2.1)
    constructor
    · exact ((hmono 1 1 one_pos one_pos x).1).trans
        (le_ciSup hBdd ⟨1, one_pos⟩)
    · exact ciSup_le fun t =>
        ((hmono t.1 1 t.2 one_pos x).2.1).trans
          ((hmono t.1 1 t.2 one_pos x).2.2.1)
  let h : {g : C(GKEK.Phase d, ℝ) // ∀ x, 0 ≤ g x ∧ g x ≤ 1} :=
    ⟨hRep, hRange⟩
  have hForwardEq := kineticSoftEquation hd U hUlip hU0 hUconfOrig γ ε k.1
    hγ hε k.2 A B hAB urep ustarep h.1 hpenRep hcont
    (hPoint.2.2.1) hL2Rep
  obtain ⟨hStar, hStarEq, ⟨GStar, hGStar, hGStarMem⟩, hStarMono,
      hStarLimits, hStarL2, hStarUnique, hStarHolder⟩ :=
    kineticSoftAdjointEquation hd U hUlip hU0 hUconfOrig γ ε k.1 hγ hε k.2
      A B hAB urep ustarep hpenRep hcontStar
  have hHolder := kineticSoftCombineHolder h.1 hStar.1 hRepHolder hStarHolder
  have hUniqueForward : ∀ v,
      (∃ Cv : ℝ, 0 ≤ Cv ∧ ∀ x, |v x| ≤ Cv) →
      GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε v
        (fun x => k.1 * A.1.indicator (fun _ => (1 : ℝ)) x -
          k.1 * (interior A.1 ∪ interior B.1).indicator
            (fun _ => (1 : ℝ)) x * v x) →
      v =ᵐ[GKEK.gibbs U ε] h.1 := by
    intro v hvbound hveq
    rcases hvbound with ⟨Cv, hCv, hvbound⟩
    let rV : GKEK.Phase d → ℝ := fun x =>
      k.1 * A.1.indicator (fun _ => (1 : ℝ)) x -
        k.1 * (interior A.1 ∪ interior B.1).indicator
          (fun _ => (1 : ℝ)) x * v x
    let rH : GKEK.Phase d → ℝ := fun x =>
      k.1 * A.1.indicator (fun _ => (1 : ℝ)) x -
        k.1 * (interior A.1 ∪ interior B.1).indicator
          (fun _ => (1 : ℝ)) x * h.1 x
    have hr : ∀ x, rV x - rH x =
        -k.1 * (interior (A.1 ∪ B.1)).indicator (fun _ => (1 : ℝ)) x *
          (v x - h.1 x) := by
      intro x
      dsimp [rV, rH]
      rw [kineticSoftInteriorUnion A.1 B.1
        (by rcases A.2 with ⟨Ω, _, hA⟩; rw [hA]; exact isClosed_closure)
        (by rcases B.2 with ⟨Ω, _, hB⟩; rw [hB]; exact isClosed_closure) hAB]
      ring
    have hbound : ∃ C : ℝ, ∀ x, |v x| ≤ C ∧ |h.1 x| ≤ C := by
      refine ⟨max Cv 1, ?_⟩
      intro x
      constructor
      · exact (hvbound x).trans (le_max_left _ _)
      · have hh := h.2 x
        rw [abs_of_nonneg hh.1]
        exact hh.2.trans (le_max_right _ _)
    obtain ⟨Gdiff, huniq⟩ := kineticSoftStationaryUniqueness hd U hUlip hU0
      hUconfOrig γ ε k.1 hγ hε k.2 A B hAB .forward v h.1 rV rH hveq
      hForwardEq hr hbound
    exact huniq.2.2.2.2
  have hUniqueAdjoint : ∀ v,
      (∃ Cv : ℝ, 0 ≤ Cv ∧ ∀ x, |v x| ≤ Cv) →
      GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε v
        (fun x => k.1 * A.1.indicator (fun _ => (1 : ℝ)) x -
          k.1 * (interior A.1 ∪ interior B.1).indicator
            (fun _ => (1 : ℝ)) x * v x) →
      v =ᵐ[GKEK.gibbs U ε] hStar.1 := by
    intro v hvbound hveq
    rcases hvbound with ⟨Cv, _, hvbound⟩
    exact hStarUnique v ⟨Cv, hvbound⟩ hveq
  refine ⟨⟨h, hStar, urep, ustarep, Graw, GStar, hCauchy,
    ⟨hcont, hcontStar⟩, hae,
    (fun t s ht hs x => hmono t s ht hs x), ?_,
    ⟨hL2Rep, hStarL2⟩, ⟨hForwardEq, hStarEq⟩,
    ⟨hPoint.1.1, hPoint.1.2, hGStar, hGStarMem⟩,
    hHolder, hUniqueForward, hUniqueAdjoint⟩⟩
  · intro x
    exact ⟨(hPoint.2.1 x), (hStarLimits x).2,
      (hPoint.2.2.1 x), (hStarLimits x).1⟩

private theorem kineticSoftWithDensityFinite {d : ℕ}
    (μ : Measure (GKEK.Phase d)) (hμ : IsFiniteMeasure μ)
    (f : GKEK.Phase d → ℝ) (C : ℝ) (_hC : 0 ≤ C)
    (hf : ∀ x, f x ≤ C) :
    IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (f x)) := by
  have hbound : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal C * μ Set.univ := by
    calc
      ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ∫⁻ _ : GKEK.Phase d, ENNReal.ofReal C ∂μ :=
        lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (hf x))
      _ = ENNReal.ofReal C * μ Set.univ := by simp
  apply isFiniteMeasure_withDensity
  exact ne_of_lt (lt_of_le_of_lt hbound (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (hμ.measure_univ_lt_top)))

/-- Lemma (ca:lem:kinetic-soft), proved from the assembly: canonical forward and adjoint
finite-penalty equilibrium potentials. -/
theorem kineticSoft {d : ℕ} (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
      (hU0 : ∀ q, 0 ≤ U q) (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C
      ≤ U q) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (A B : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D}) (hAB : Disjoint A.1 B.1) (f
      : GKEK.Phase d → ℝ) (hf : GKEK.Internal.Capacity.IsKineticBoundaryLifting A.1 B.1 f)
      (u uStar : {r : ℝ // 0 < r} → ℝ → GKEK.Phase d → ℝ) (hpen : ∀ k,
      GKEK.Internal.Capacity.IsKineticParabolicPenalty hd U hUlip hU0 hUconf γ ε A B hAB k
      (u k) (uStar k)) : ∃ Cε Cmass : ℝ, 0 ≤ Cε ∧ Cε = ∫ x, |GKEK.adjOp U γ ε (fun z => f
      z.2) (0,x)| ∂GKEK.gibbs U ε ∧ 0 ≤ Cmass ∧ ∃ hk hkStar : {r : ℝ // 0 < r} → {g :
      C(GKEK.Phase d, ℝ) // ∀ x, 0 ≤ g x ∧ g x ≤ 1}, ∃ uRep uStarRep : {r : ℝ // 0 < r} → ℝ
      → GKEK.Phase d → ℝ, ∃ Gk GStarK : {r : ℝ // 0 < r} → GKEK.Phase d → GKEK.Pos d, (∀ k
      T, 0 < T → IsKineticCauchySolution .forward U γ ε T (fun _ => 0) (fun z => k.1 *
      A.1.indicator (fun _ => (1:ℝ)) z.2) (fun x => k.1 * (interior A.1 ∪ interior
      B.1).indicator (fun _ => (1:ℝ)) x) (uRep k) ∧ IsKineticCauchySolution .adjoint U γ ε T
      (fun _ => 0) (fun z => k.1 * A.1.indicator (fun _ => (1:ℝ)) z.2) (fun x => k.1 *
      (interior A.1 ∪ interior B.1).indicator (fun _ => (1:ℝ)) x) (uStarRep k)) ∧ (∀ k,
      ContinuousOn (Function.uncurry (uRep k)) (Ioi 0 ×ˢ Set.univ) ∧ ContinuousOn
      (Function.uncurry (uStarRep k)) (Ioi 0 ×ˢ Set.univ)) ∧ (∀ k t, 0 < t → uRep k t
      =ᵐ[GKEK.gibbs U ε] u k t ∧ uStarRep k t =ᵐ[GKEK.gibbs U ε] uStar k t) ∧ (∀ k t s, 0 <
      t → 0 < s → ∀ x, 0 ≤ uRep k t x ∧ uRep k t x ≤ uRep k (t+s) x ∧ uRep k (t+s) x ≤ 1 ∧ 0
      ≤ uStarRep k t x ∧ uStarRep k t x ≤ uStarRep k (t+s) x ∧ uStarRep k (t+s) x ≤ 1) ∧ (∀
      k x, (hk k).1 x = ⨆ t : {t : ℝ // 0 < t}, uRep k t.1 x ∧ (hkStar k).1 x = ⨆ t : {t : ℝ
      // 0 < t}, uStarRep k t.1 x ∧ Tendsto (fun t => uRep k t x) atTop (𝓝 ((hk k).1 x)) ∧
      Tendsto (fun t => uStarRep k t x) atTop (𝓝 ((hkStar k).1 x))) ∧ (∀ k, Tendsto (fun t
      => ∫ x, (uRep k t x-(hk k).1 x)^2 ∂GKEK.gibbs U ε) atTop (𝓝 0) ∧ Tendsto (fun t => ∫
      x, (uStarRep k t x-(hkStar k).1 x)^2 ∂GKEK.gibbs U ε) atTop (𝓝 0)) ∧ (∀ k,
      GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε (hk k).1 (fun x => k.1 *
      A.1.indicator (fun _ => (1:ℝ)) x - k.1 * (interior A.1 ∪ interior B.1).indicator (fun
      _ => (1:ℝ)) x * (hk k).1 x) ∧ GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U
      γ ε (hkStar k).1 (fun x => k.1 * A.1.indicator (fun _ => (1:ℝ)) x - k.1 * (interior
      A.1 ∪ interior B.1).indicator (fun _ => (1:ℝ)) x * (hkStar k).1 x)) ∧ (∀ k,
      GKEK.HasWeakMomentumGradientOn Set.univ (hk k).1 (Gk k) ∧ MemLp (Gk k) (2 : ℝ≥0∞)
      (GKEK.gibbs U ε) ∧ GKEK.HasWeakMomentumGradientOn Set.univ (hkStar k).1 (GStarK k) ∧
      MemLp (GStarK k) (2 : ℝ≥0∞) (GKEK.gibbs U ε)) ∧ (∀ k K, IsCompact K → ∃ C α : ℝ, 0 < α
      ∧ (∀ x y, x ∈ K → y ∈ K → |(hk k).1 x-(hk k).1 y| ≤ C * dist x y ^ α) ∧ ∀ x y, x ∈ K →
      y ∈ K → |(hkStar k).1 x-(hkStar k).1 y| ≤ C * dist x y ^ α) ∧ (∀ k v, (∃ Cv : ℝ, 0 ≤
      Cv ∧ ∀ x, |v x| ≤ Cv) → GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε v
      (fun x => k.1 * A.1.indicator (fun _ => (1:ℝ)) x - k.1 * (interior A.1 ∪ interior
      B.1).indicator (fun _ => (1:ℝ)) x * v x) → v =ᵐ[GKEK.gibbs U ε] (hk k).1) ∧ (∀ k v, (∃
      Cv : ℝ, 0 ≤ Cv ∧ ∀ x, |v x| ≤ Cv) → GKEK.WeakNegativeGeneratorEquationOn .adjoint
      Set.univ U γ ε v (fun x => k.1 * A.1.indicator (fun _ => (1:ℝ)) x - k.1 * (interior
      A.1 ∪ interior B.1).indicator (fun _ => (1:ℝ)) x * v x) → v =ᵐ[GKEK.gibbs U ε] (hkStar
      k).1) ∧ (∀ k, (GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε
      hε A B hAB k (hk k) (hkStar k)).1 A.1 = (GKEK.Internal.Capacity.kineticSoftMeasures hd
      U hUlip hU0 hUconf γ hγ ε hε A B hAB k (hk k) (hkStar k)).2.2.1 A.1 ∧
      GKEK.kineticEnergy U γ ε (Gk k) + k.1 * (∫ x in A.1, (1-(hk k).1 x)^2 ∂GKEK.gibbs U ε)
      + k.1 * (∫ x in B.1, ((hk k).1 x)^2 ∂GKEK.gibbs U ε) = ENNReal.toReal
      ((GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB k
      (hk k) (hkStar k)).1 A.1) ∧ GKEK.kineticEnergy U γ ε (GStarK k) + k.1 * (∫ x in A.1,
      (1-(hkStar k).1 x)^2 ∂GKEK.gibbs U ε) + k.1 * (∫ x in B.1, ((hkStar k).1 x)^2
      ∂GKEK.gibbs U ε) = ENNReal.toReal ((GKEK.Internal.Capacity.kineticSoftMeasures hd U
      hUlip hU0 hUconf γ hγ ε hε A B hAB k (hk k) (hkStar k)).2.2.1 A.1) ∧
      GKEK.kineticEnergy U γ ε (Gk k) + k.1 * (∫ x in A.1, (1-(hk k).1 x)^2 ∂GKEK.gibbs U ε)
      + k.1 * (∫ x in B.1, ((hk k).1 x)^2 ∂GKEK.gibbs U ε) ≤ Cε ∧ GKEK.kineticEnergy U γ ε
      (GStarK k) + k.1 * (∫ x in A.1, (1-(hkStar k).1 x)^2 ∂GKEK.gibbs U ε) + k.1 * (∫ x in
      B.1, ((hkStar k).1 x)^2 ∂GKEK.gibbs U ε) ≤ Cε ∧ IsFiniteMeasure
      (GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB k
      (hk k) (hkStar k)).1 ∧ IsFiniteMeasure (GKEK.Internal.Capacity.kineticSoftMeasures hd
      U hUlip hU0 hUconf γ hγ ε hε A B hAB k (hk k) (hkStar k)).2.1 ∧ IsFiniteMeasure
      (GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB k
      (hk k) (hkStar k)).2.2.1 ∧ IsFiniteMeasure (GKEK.Internal.Capacity.kineticSoftMeasures
      hd U hUlip hU0 hUconf γ hγ ε hε A B hAB k (hk k) (hkStar k)).2.2.2 ∧
      (GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB k
      (hk k) (hkStar k)).1 A.1 ≤ ENNReal.ofReal Cmass ∧
      (GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB k
      (hk k) (hkStar k)).2.1 B.1 ≤ ENNReal.ofReal Cmass ∧
      (GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB k
      (hk k) (hkStar k)).2.2.1 A.1 ≤ ENNReal.ofReal Cmass ∧
      (GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB k
      (hk k) (hkStar k)).2.2.2 B.1 ≤ ENNReal.ofReal Cmass)
  := by
  classical
  let fBaux : GKEK.Phase d → ℝ := Classical.choose
    (kineticSoftAuxiliaryBoundaryLifting A B hAB)
  have hfBaux : IsKineticBoundaryLifting B.1 A.1 fBaux :=
    Classical.choose_spec (kineticSoftAuxiliaryBoundaryLifting A B hAB)
  have hfOrig := hf
  rcases hf with ⟨hfTest, OA₀, OB₀, hOA₀, hOB₀, hAO₀, hBO₀, _hdisj₀,
    hfA₀, hfA₁⟩
  rcases hfBaux with ⟨hfBTest, OBA₀, OBB₀, hOBA₀, hOBB₀, hBOBA₀, hAOBB₀,
    _hdisjB, hfB₀, hfB₁⟩
  let OA : Set (GKEK.Phase d) := OA₀ ∩ OBB₀
  let OB : Set (GKEK.Phase d) := OB₀ ∩ OBA₀
  have hOA : IsOpen OA := hOA₀.inter hOBB₀
  have hOB : IsOpen OB := hOB₀.inter hOBA₀
  have hAOA : A.1 ⊆ OA := fun x hx => ⟨hAO₀ hx, hAOBB₀ hx⟩
  have hBOB : B.1 ⊆ OB := fun x hx => ⟨hBO₀ hx, hBOBA₀ hx⟩
  have hfAvalues : ∀ x ∈ OA, f x = 1 := fun x hx => hfA₀ x hx.1
  have hfAzero : ∀ x ∈ OB, f x = 0 := fun x hx => hfA₁ x hx.1
  have hfBvalues : ∀ x ∈ OB, fBaux x = 1 := fun x hx => hfB₀ x hx.2
  have hfBzero : ∀ x ∈ OA, fBaux x = 0 := fun x hx => hfB₁ x hx.2
  have hUconfOrig := hUconf
  obtain ⟨c, hc, C₀, hC₀, hconf⟩ := hUconfOrig
  have hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U :=
    ⟨c, C₀, hc, hC₀, hconf⟩
  have hGibbsMass : GKEK.gibbs U ε Set.univ < ⊤ := by
    simpa [GKEK.gibbsTotalMass] using
      (GKEK.Internal.Cauchy.kineticDivergenceFiniteWeight hd U ε hε hUlip hU0 hConf).1
  have hGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) := ⟨hGibbsMass⟩
  have hCε : 0 ≤ ∫ x, |GKEK.adjOp U γ ε (fun z => f z.2) (0, x)|
      ∂GKEK.gibbs U ε := integral_nonneg fun x => abs_nonneg _
  let Cε : ℝ := ∫ x, |GKEK.adjOp U γ ε (fun z => f z.2) (0, x)|
    ∂GKEK.gibbs U ε
  let I_B : ℝ := ∫ x, |GKEK.adjOp U γ ε (fun z => fBaux z.2) (0, x)|
    ∂GKEK.gibbs U ε
  let J_A : ℝ := ∫ x, |GKEK.generator U γ ε (fun z => f z.2) (0, x)|
    ∂GKEK.gibbs U ε
  let J_B : ℝ := ∫ x, |GKEK.generator U γ ε (fun z => fBaux z.2) (0, x)|
    ∂GKEK.gibbs U ε
  have hI_B : 0 ≤ I_B := by dsimp [I_B]; exact integral_nonneg fun x => abs_nonneg _
  have hJ_A : 0 ≤ J_A := by dsimp [J_A]; exact integral_nonneg fun x => abs_nonneg _
  have hJ_B : 0 ≤ J_B := by dsimp [J_B]; exact integral_nonneg fun x => abs_nonneg _
  let Cmass : ℝ := max Cε (max I_B (max J_A J_B))
  have hCε' : 0 ≤ Cε := by dsimp [Cε]; exact hCε
  have hCmass : 0 ≤ Cmass := by dsimp [Cmass]; positivity
  have hCεLe : Cε ≤ Cmass := by dsimp [Cmass]; exact le_max_left _ _
  have hIBLe : I_B ≤ Cmass := by
    dsimp [Cmass]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hJALe : J_A ≤ Cmass := by
    dsimp [Cmass]
    exact (le_max_left _ _).trans (le_max_right _ _ |>.trans (le_max_right _ _))
  have hJBLe : J_B ≤ Cmass := by
    dsimp [Cmass]
    exact (le_max_right _ _).trans (le_max_right _ _ |>.trans (le_max_right _ _))
  let rateData : ∀ k : {r : ℝ // 0 < r},
      KineticSoftRateData hd U hUlip hU0 hUconf γ ε hγ hε A B hAB
        u uStar k (hpen k) := fun k =>
    Classical.choice (kineticSoftRateData_exists hd U hUlip hU0 hUconf
      γ ε hγ hε A B hAB u uStar k (hpen k))
  let hk : {r : ℝ // 0 < r} → {g : C(GKEK.Phase d, ℝ) // ∀ x, 0 ≤ g x ∧ g x ≤ 1} :=
    fun k => (rateData k).h
  let hkStar : {r : ℝ // 0 < r} → {g : C(GKEK.Phase d, ℝ) // ∀ x, 0 ≤ g x ∧ g x ≤ 1} :=
    fun k => (rateData k).hStar
  let uRep : {r : ℝ // 0 < r} → ℝ → GKEK.Phase d → ℝ :=
    fun k => (rateData k).uRep
  let uStarRep : {r : ℝ // 0 < r} → ℝ → GKEK.Phase d → ℝ :=
    fun k => (rateData k).uStarRep
  let Gk : {r : ℝ // 0 < r} → GKEK.Phase d → GKEK.Pos d :=
    fun k => (rateData k).G
  let GStarK : {r : ℝ // 0 < r} → GKEK.Phase d → GKEK.Pos d :=
    fun k => (rateData k).GStar
  let M : {r : ℝ // 0 < r} →
      Measure (GKEK.Phase d) × Measure (GKEK.Phase d) ×
        Measure (GKEK.Phase d) × Measure (GKEK.Phase d) :=
    fun k => GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf
      γ hγ ε hε A B hAB k (hk k) (hkStar k)
  have hPde (k : {r : ℝ // 0 < r}) :=
    pdeSoftEnergy hd U hUlip hU0 hUconf γ ε k.1 hγ hε k.2 A B hAB
      (hk k) (hkStar k) (Gk k) (GStarK k)
      ((rateData k).gradients.1) ((rateData k).gradients.2.2.1)
      ((rateData k).gradients.2.1) ((rateData k).gradients.2.2.2)
      ((rateData k).equations.1) ((rateData k).equations.2) f hfOrig
  have hMassForward (k : {r : ℝ // 0 < r}) :=
    kineticMassTestBounds hd U hUlip hU0 hUconf γ ε k.1 hγ hε k.2 A B hAB
      (hk k) (hkStar k) ((rateData k).equations.1) f fBaux hfTest hfBTest OA OB
      hOA hOB hAOA hBOB hfAvalues hfAzero hfBvalues hfBzero
  have hMassAdjoint (k : {r : ℝ // 0 < r}) :=
    kineticAdjointMassTestBounds hd U hUlip hU0 hUconf γ ε k.1 hγ hε k.2 A B hAB
      (hk k) (hkStar k) ((rateData k).equations.2) f fBaux hfTest hfBTest OA OB
      hOA hOB hAOA hBOB hfAvalues hfAzero hfBvalues hfBzero
  have hMassEquality (k : {r : ℝ // 0 < r}) :=
    GKEK.Internal.Capacity.kineticSoftMassEquality hd U hUlip hU0 hUconf
      γ ε k.1 hγ hε k.2 A B hAB (hk k) (hkStar k) (Gk k) (GStarK k)
      ((rateData k).gradients.1) ((rateData k).gradients.2.2.1)
      ((rateData k).gradients.2.1) ((rateData k).gradients.2.2.2)
      ((rateData k).equations.1) ((rateData k).equations.2)
  have hFinite (k : {r : ℝ // 0 < r}) :
      IsFiniteMeasure (M k).1 ∧ IsFiniteMeasure (M k).2.1 ∧
      IsFiniteMeasure (M k).2.2.1 ∧ IsFiniteMeasure (M k).2.2.2 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change IsFiniteMeasure ((GKEK.gibbs U ε).withDensity fun x =>
        ENNReal.ofReal (k.1 * A.1.indicator (fun _ => (1 : ℝ)) x * (1 - (hk k).1 x)))
      apply kineticSoftWithDensityFinite (GKEK.gibbs U ε) hGibbsFinite
        (fun x => k.1 * A.1.indicator (fun _ => (1 : ℝ)) x * (1 - (hk k).1 x))
        k.1 k.2.le
      intro x
      by_cases hx : x ∈ A.1
      · simp [Set.indicator_of_mem hx]
        rcases (hk k).2 x with ⟨h0, h1⟩
        nlinarith [mul_nonneg k.2.le h0]
      · simpa only [Set.indicator_of_notMem hx, mul_zero, zero_mul] using k.2.le
    · change IsFiniteMeasure ((GKEK.gibbs U ε).withDensity fun x =>
        ENNReal.ofReal (k.1 * B.1.indicator (fun _ => (1 : ℝ)) x * (hk k).1 x))
      apply kineticSoftWithDensityFinite (GKEK.gibbs U ε) hGibbsFinite
        (fun x => k.1 * B.1.indicator (fun _ => (1 : ℝ)) x * (hk k).1 x)
        k.1 k.2.le
      intro x
      by_cases hx : x ∈ B.1
      · simp [Set.indicator_of_mem hx]
        rcases (hk k).2 x with ⟨h0, h1⟩
        nlinarith [mul_nonneg k.2.le (sub_nonneg.mpr h1)]
      · simpa only [Set.indicator_of_notMem hx, mul_zero, zero_mul] using k.2.le
    · change IsFiniteMeasure ((GKEK.gibbs U ε).withDensity fun x =>
        ENNReal.ofReal (k.1 * A.1.indicator (fun _ => (1 : ℝ)) x * (1 - (hkStar k).1 x)))
      apply kineticSoftWithDensityFinite (GKEK.gibbs U ε) hGibbsFinite
        (fun x => k.1 * A.1.indicator (fun _ => (1 : ℝ)) x * (1 - (hkStar k).1 x))
        k.1 k.2.le
      intro x
      by_cases hx : x ∈ A.1
      · simp [Set.indicator_of_mem hx]
        rcases (hkStar k).2 x with ⟨h0, h1⟩
        nlinarith [mul_nonneg k.2.le h0]
      · simpa only [Set.indicator_of_notMem hx, mul_zero, zero_mul] using k.2.le
    · change IsFiniteMeasure ((GKEK.gibbs U ε).withDensity fun x =>
        ENNReal.ofReal (k.1 * B.1.indicator (fun _ => (1 : ℝ)) x * (hkStar k).1 x))
      apply kineticSoftWithDensityFinite (GKEK.gibbs U ε) hGibbsFinite
        (fun x => k.1 * B.1.indicator (fun _ => (1 : ℝ)) x * (hkStar k).1 x)
        k.1 k.2.le
      intro x
      by_cases hx : x ∈ B.1
      · simp [Set.indicator_of_mem hx]
        rcases (hkStar k).2 x with ⟨h0, h1⟩
        nlinarith [mul_nonneg k.2.le (sub_nonneg.mpr h1)]
      · simpa only [Set.indicator_of_notMem hx, mul_zero, zero_mul] using k.2.le
  have hMassRealBounds (k : {r : ℝ // 0 < r}) :
      ((M k).1 A.1).toReal ≤ Cmass ∧ ((M k).2.1 B.1).toReal ≤ Cmass ∧
      ((M k).2.2.1 A.1).toReal ≤ Cmass ∧ ((M k).2.2.2 B.1).toReal ≤ Cmass := by
    have hF := hMassForward k
    have hA : ((M k).1 A.1).toReal ≤ Cmass := by
      calc
        ((M k).1 A.1).toReal ≤ Cε := by
          simpa [M, GKEK.Internal.Capacity.kineticSoftMeasures, Cε] using hF.2.2.1
        _ ≤ Cmass := hCεLe
    have hB : ((M k).2.1 B.1).toReal ≤ Cmass := by
      calc
        ((M k).2.1 B.1).toReal ≤ I_B := by
          simpa [M, GKEK.Internal.Capacity.kineticSoftMeasures, I_B] using hF.2.2.2
        _ ≤ Cmass := hIBLe
    have hS := hMassAdjoint k
    have hSA : ((M k).2.2.1 A.1).toReal ≤ Cmass := by
      calc
        ((M k).2.2.1 A.1).toReal ≤ J_A := by
          simpa [M, GKEK.Internal.Capacity.kineticSoftMeasures, J_A] using hS.2.2.1
        _ ≤ Cmass := hJALe
    have hSB : ((M k).2.2.2 B.1).toReal ≤ Cmass := by
      calc
        ((M k).2.2.2 B.1).toReal ≤ J_B := by
          simpa [M, GKEK.Internal.Capacity.kineticSoftMeasures, J_B] using hS.2.2.2
        _ ≤ Cmass := hJBLe
    exact ⟨hA, hB, hSA, hSB⟩
  have hMassENNRealBounds (k : {r : ℝ // 0 < r}) :
      (M k).1 A.1 ≤ ENNReal.ofReal Cmass ∧
      (M k).2.1 B.1 ≤ ENNReal.ofReal Cmass ∧
      (M k).2.2.1 A.1 ≤ ENNReal.ofReal Cmass ∧
      (M k).2.2.2 B.1 ≤ ENNReal.ofReal Cmass := by
    have hb := hMassRealBounds k
    have htopA : (M k).1 A.1 < ⊤ := by
      exact (measure_mono (Set.subset_univ _)).trans_lt
        ((hFinite k).1.measure_univ_lt_top)
    have htopB : (M k).2.1 B.1 < ⊤ := by
      exact (measure_mono (Set.subset_univ _)).trans_lt
        ((hFinite k).2.1.measure_univ_lt_top)
    have htopAStar : (M k).2.2.1 A.1 < ⊤ := by
      exact (measure_mono (Set.subset_univ _)).trans_lt
        ((hFinite k).2.2.1.measure_univ_lt_top)
    have htopBStar : (M k).2.2.2 B.1 < ⊤ := by
      exact (measure_mono (Set.subset_univ _)).trans_lt
        ((hFinite k).2.2.2.measure_univ_lt_top)
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (ENNReal.le_ofReal_iff_toReal_le
        (ne_of_lt htopA) hCmass).2 hb.1
    · exact (ENNReal.le_ofReal_iff_toReal_le
        (ne_of_lt htopB) hCmass).2 hb.2.1
    · exact (ENNReal.le_ofReal_iff_toReal_le
        (ne_of_lt htopAStar) hCmass).2 hb.2.2.1
    · exact (ENNReal.le_ofReal_iff_toReal_le
        (ne_of_lt htopBStar) hCmass).2 hb.2.2.2
  refine ⟨Cε, Cmass, hCε', rfl, hCmass, ?_⟩
  refine ⟨hk, hkStar, uRep, uStarRep, Gk, GStarK,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k T hT
    exact (rateData k).cauchy T hT
  · intro k
    exact (rateData k).continuous
  · intro k t ht
    exact (rateData k).agrees t ht
  · intro k t s ht hs x
    exact (rateData k).monotone t s ht hs x
  · intro k x
    exact (rateData k).limits x
  · intro k
    exact (rateData k).l2Limits
  · intro k
    exact (rateData k).equations
  · intro k
    exact (rateData k).gradients
  · intro k K hK
    exact (rateData k).holder K hK
  · intro k v hv hveq
    exact (rateData k).uniqueForward v hv hveq
  · intro k v hv hveq
    exact (rateData k).uniqueAdjoint v hv hveq
  · intro k
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [M] using hMassEquality k
    · simpa [M, GKEK.Internal.Capacity.kineticSoftMeasures, Cε] using (hPde k).1
    · simpa [M, GKEK.Internal.Capacity.kineticSoftMeasures, Cε] using (hPde k).2.1
    · simpa [M, GKEK.Internal.Capacity.kineticSoftMeasures, Cε] using (hPde k).2.2.1
    · simpa [M, GKEK.Internal.Capacity.kineticSoftMeasures, Cε] using (hPde k).2.2.2.1
    · exact (hFinite k).1
    · exact (hFinite k).2.1
    · exact (hFinite k).2.2.1
    · exact (hFinite k).2.2.2
    · exact (hMassENNRealBounds k).1
    · exact (hMassENNRealBounds k).2.1
    · exact (hMassENNRealBounds k).2.2.1
    · exact (hMassENNRealBounds k).2.2.2

end GKEK.Internal.Capacity

end
