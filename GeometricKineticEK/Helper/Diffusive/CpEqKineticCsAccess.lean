/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CpLemKineticCsAccessChainPropagation
public import GeometricKineticEK.Helper.Diffusive.CpLemKineticCsAccessUndoGibbsWeight
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsIdentitiesSmoothIdentities
public import GeometricKineticEK.Helper.Diffusive.CgRemNeckReduction
public import GeometricKineticEK.Helper.Diffusive.CpLemKineticCsAccessLowConnectingCurves
public import GeometricKineticEK.Helper.Diffusive.CpLemKineticCsAccessWellProduct
public import GeometricKineticEK.Helper.Diffusive.CpLemKineticCsAccessExteriorCubeChains
public import GeometricKineticEK.Helper.Diffusive.CpLemKineticCsLocal
public import GeometricKineticEK.Helper.Capacity.CaLemKineticContinuity
public import GeometricKineticEK.Helper.Capacity.CaLemKineticWeakCapacity
public import GeometricKineticEK.Helper.Wells.EqPotentialSelectionCapacityIdentification
public import GeometricKineticEK.Helper.Capacity.CaTerminalEllipsoidLipschitz

/-! # Side-layer control for the saddle-adapted kinetic capacity potential -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Laplacian

namespace GKEK.Internal.Diffusive

private theorem kineticCsPhaseMkSelf {d : ℕ} (x : GKEK.Phase d) :
    GKEK.Phase.mk x.q x.p = x := by
  apply (WithLp.ext_iff 2).mpr
  exact Prod.ext rfl rfl

private theorem kineticCsMomentumPartialZeroOutside {d : ℕ}
    {φ : GKEK.Phase d → ℝ} {x : GKEK.Phase d}
    (hx : x ∉ tsupport φ) (i : Fin d) :
    GKEK.phaseMomentumPartial φ i x = 0 := by
  have hev : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  have hcont : Continuous (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) :=
    (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).symm.continuous.comp
      (Continuous.prodMk continuous_const continuous_id)
  have hev' : (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) =ᶠ[𝓝 x.p] 0 := by
    have hnear : ContinuousAt (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) x.p :=
      hcont.continuousAt
    have hmk := kineticCsPhaseMkSelf x
    have hEventually : ∀ᶠ y in 𝓝 (GKEK.Phase.mk x.q x.p), φ y = 0 := by
      rw [hmk]
      exact hev
    exact hnear.eventually hEventually
  unfold GKEK.phaseMomentumPartial
  rw [hev'.fderiv_eq]
  simp

private theorem kineticCsLebesgueAdjointZeroOutside {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (direction : GKEK.KineticOperatorDirection)
    (φ : GKEK.Phase d → ℝ)
    (x : GKEK.Phase d) (hx : x ∉ tsupport φ) :
    GKEK.phaseLebesgueAdjointFor direction U γ ε φ x = 0 := by
  have hev : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  have hqcont : Continuous (fun q : GKEK.Pos d => GKEK.Phase.mk q x.p) := by
    change Continuous (fun q : GKEK.Pos d => WithLp.toLp 2 (q, x.p))
    exact (WithLp.prod_continuous_toLp 2 (GKEK.Pos d) (GKEK.Pos d)).comp
      (continuous_id.prodMk continuous_const)
  have hpcont : Continuous (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) := by
    change Continuous (fun p : GKEK.Pos d => WithLp.toLp 2 (x.q, p))
    exact (WithLp.prod_continuous_toLp 2 (GKEK.Pos d) (GKEK.Pos d)).comp
      (continuous_const.prodMk continuous_id)
  have hEventually : ∀ᶠ y in 𝓝 (GKEK.Phase.mk x.q x.p), φ y = 0 := by
    rw [kineticCsPhaseMkSelf x]
    exact hev
  have hevQ : (fun q : GKEK.Pos d => φ (GKEK.Phase.mk q x.p)) =ᶠ[𝓝 x.q] fun _ => (0 : ℝ) := by
    have hAt : ContinuousAt (fun q : GKEK.Pos d => GKEK.Phase.mk q x.p) x.q := hqcont.continuousAt
    exact hAt.eventually hEventually
  have hevP : (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) =ᶠ[𝓝 x.p] fun _ => (0 : ℝ) := by
    have hAt : ContinuousAt (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) x.p := hpcont.continuousAt
    exact hAt.eventually hEventually
  have hq0 : GKEK.gradQ (fun z => φ z.2) (0, x) = 0 := by
    change gradient (fun q : GKEK.Pos d => φ (GKEK.Phase.mk q x.p)) x.q = 0
    rw [hevQ.gradient_eq]
    simp
  have hp0 : GKEK.gradP (fun z => φ z.2) (0, x) = 0 := by
    change gradient (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p = 0
    rw [hevP.gradient_eq]
    simp
  have hl0 : GKEK.lapP (fun z => φ z.2) (0, x) = 0 := by
    change Δ (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p = 0
    rw [(InnerProductSpace.laplacian_congr_nhds hevP).eq_of_nhds]
    simp
  have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
  cases direction <;>
    simp [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
      GKEK.spatialLebesgueAdjoint, GKEK.spatialLebesgueAdjointOfAdjOp,
      hq0, hp0, hl0, hφ0]

private theorem kineticCsCubeOpen {d : ℕ} (c : GKEK.Phase d) (rq rp : ℝ) :
    IsOpen (GKEK.Internal.Wells.phaseProductCube c rq rp) := by
  change IsOpen {x : GKEK.Phase d |
    (∀ i : Fin d, |x.q i - c.q i| < rq) ∧ ∀ i : Fin d, |x.p i - c.p i| < rp}
  have hq : Continuous (fun x : GKEK.Phase d => x.q) :=
    WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)
  have hp : Continuous (fun x : GKEK.Phase d => x.p) :=
    WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
  have hqcoord (i : Fin d) : Continuous (fun x : GKEK.Phase d => x.q i) := by
    exact (PiLp.continuous_apply 2 _ i).comp hq
  have hpcoord (i : Fin d) : Continuous (fun x : GKEK.Phase d => x.p i) := by
    exact (PiLp.continuous_apply 2 _ i).comp hp
  have hqopen : IsOpen {x : GKEK.Phase d | ∀ i : Fin d, |x.q i - c.q i| < rq} := by
    rw [show {x : GKEK.Phase d | ∀ i : Fin d, |x.q i - c.q i| < rq} =
        ⋂ i : Fin d, {x : GKEK.Phase d | |x.q i - c.q i| < rq} by ext; simp]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (continuous_abs.comp ((hqcoord i).sub continuous_const)) continuous_const
  have hpopen : IsOpen {x : GKEK.Phase d | ∀ i : Fin d, |x.p i - c.p i| < rp} := by
    rw [show {x : GKEK.Phase d | ∀ i : Fin d, |x.p i - c.p i| < rp} =
        ⋂ i : Fin d, {x : GKEK.Phase d | |x.p i - c.p i| < rp} by ext; simp]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (continuous_abs.comp ((hpcoord i).sub continuous_const)) continuous_const
  exact hqopen.inter hpopen

private theorem kineticCsCubeScaleMono {d : ℕ} (c : GKEK.Phase d) (rq rp : ℝ)
    (hrq : 0 < rq) (hrp : 0 < rp) :
    GKEK.Internal.Wells.phaseProductCube c rq rp ⊆
      GKEK.Internal.Wells.phaseProductCube c (2 * rq) (2 * rp) := by
  intro x hx
  exact ⟨fun i => lt_of_lt_of_le (hx.1 i) (by linarith),
    fun i => lt_of_lt_of_le (hx.2 i) (by linarith)⟩

private theorem kineticCsWeakGradientRestrict {d : ℕ} {u : GKEK.Phase d → ℝ}
    {G : GKEK.Phase d → GKEK.Pos d}
    (h : GKEK.HasWeakMomentumGradientOn (Set.univ : Set (GKEK.Phase d)) u G)
    {D : Set (GKEK.Phase d)} (hD : IsOpen D) :
    GKEK.HasWeakMomentumGradientOn D u G := by
  obtain ⟨-, hGm, hu, hG, hweak⟩ := h
  refine ⟨hD, hGm.mono_measure (Measure.restrict_mono (Set.subset_univ D) le_rfl),
    fun K hK _ => hu K hK (Set.subset_univ K), fun K hK _ => hG K hK (Set.subset_univ K), ?_⟩
  intro φ hφ hsupp i
  have hid := hweak φ hφ (Set.subset_univ _) i
  have hvanish : ∀ x, x ∉ D → φ x = 0 ∧ GKEK.phaseMomentumPartial φ i x = 0 := by
    intro x hx
    have hxs : x ∉ tsupport φ := fun hmem => hx (hsupp hmem)
    exact ⟨image_eq_zero_of_notMem_tsupport hxs, kineticCsMomentumPartialZeroOutside hxs i⟩
  have h₁ : ∀ x, x ∉ D → u x * GKEK.phaseMomentumPartial φ i x = 0 := fun x hx => by
    simp [(hvanish x hx).2]
  have h₂ : ∀ x, x ∉ D → (G x).ofLp i * φ x = 0 := fun x hx => by
    simp [(hvanish x hx).1]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h₁,
    setIntegral_eq_integral_of_forall_compl_eq_zero h₂]
  rw [Measure.restrict_univ] at hid
  exact hid

private theorem kineticCsWeakEquationRestrict {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (D Q : Set (GKEK.Phase d))
    (hD : IsOpen D) (hQ : IsOpen Q) (hQD : Q ⊆ D)
    (u : GKEK.Phase d → ℝ)
    (hEq : GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε u fun _ => 0) :
    GKEK.WeakNegativeGeneratorEquationOn .forward Q U γ ε u fun _ => 0 := by
  rcases hEq with ⟨_, hu, hzero, htest⟩
  refine ⟨hQ, hu.mono_set hQD, hzero.mono_set hQD, ?_⟩
  intro φ hφ hφQ
  have hleft :
      ∫ x in D, u x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume =
        ∫ x in Q, u x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet hQD
    intro x hx
    have hxQ : x ∉ Q := hx.2
    have hxφ : x ∉ tsupport φ := fun hmem => hxQ (hφQ hmem)
    rw [kineticCsLebesgueAdjointZeroOutside U γ ε .forward φ x hxφ]
    simp
  have hEqD := htest φ hφ (hφQ.trans hQD)
  rw [← hleft]
  simpa using hEqD

private theorem kineticCsTerminalData {d : ℕ} (hd : 1 ≤ d)
    (U : GKEK.Pos d → ℝ) (lam : ℝ) (q : GKEK.Pos d)
    (A : Set (GKEK.Phase d)) (hA : GKEK.IsTerminal U lam q A) :
    GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure A ∧
      A ⊆ GKEK.well U lam (GKEK.Phase.mk q 0) ∧
      ∃ r : ℝ, 0 < r ∧ Metric.ball (GKEK.Phase.mk q 0) r ⊆ A := by
  rcases hA with ⟨⟨θ, r, hθ, hr, hEllipsoid⟩, hWell⟩
  subst A
  refine ⟨GKEK.Internal.Capacity.tiltedEllipsoidDomainClosure hd q θ r hθ hr,
    hWell, ?_⟩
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
  have hqminus : Continuous (fun x : GKEK.Phase d => x.q - q) := hqcont.sub continuous_const
  have htheta : Continuous (fun _ : GKEK.Phase d => θ) := continuous_const
  have hpshear : Continuous (fun x : GKEK.Phase d => x.p + θ • (x.q - q)) :=
    hpcont.add (htheta.smul hqminus)
  have hf : Continuous (fun x : GKEK.Phase d =>
      ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2) :=
    (hqminus.norm.pow 2).add (hpshear.norm.pow 2)
  have hcenter :
      ‖(GKEK.Phase.mk q 0).q - q‖ ^ 2 +
        ‖(GKEK.Phase.mk q 0).p + θ • ((GKEK.Phase.mk q 0).q - q)‖ ^ 2 < r ^ 2 := by
    simpa [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk, sub_self] using (sq_pos_of_pos hr)
  have hopen : IsOpen {x : GKEK.Phase d |
      ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2 < r ^ 2} :=
    isOpen_lt hf continuous_const
  have hmem : GKEK.Phase.mk q 0 ∈ {x : GKEK.Phase d |
      ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2 < r ^ 2} := hcenter
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hmem)
  refine ⟨δ, hδ, ?_⟩
  intro x hx
  have hx' := hball hx
  change ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2 ≤ r ^ 2
  exact le_of_lt hx'

private theorem kineticCsAccessStaticData {d : ℕ} (U : GKEK.Pos d → ℝ)
    (qa qb : GKEK.Pos d) (hStanding : GKEK.Standing U qa qb) (lam : ℝ)
    (A B : Set (GKEK.Phase d)) (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B) :
    ∃ _hdpos : 0 < d,
      (∃ _hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ q, c * ‖q‖ ^ 2 - C ≤ U q,
       ∃ _hUconfined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
        ∀ q, c * ‖q‖ ^ 2 - C ≤ U q,
       ∃ _hqaMin : IsLocalMin U qa, ∃ _hqbMin : IsLocalMin U qb,
       ∃ _hminima : ∀ q, IsLocalMin U q → q = qa ∨ q = qb,
       ∃ _hAclosure : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure A,
       ∃ _hBclosure : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure B,
       (∃ rA : ℝ, 0 < rA ∧ Metric.ball (GKEK.Phase.mk qa 0) rA ⊆ A) ∧
       (∃ rB : ℝ, 0 < rB ∧ Metric.ball (GKEK.Phase.mk qb 0) rB ⊆ B)) := by
  have hdpos : 0 < d := by
    by_contra h
    have hd0 : d = 0 := by omega
    subst d
    exact hStanding.ne (Subsingleton.elim _ _)
  rcases hStanding.coercive with ⟨c, hc, Cconf, hconf⟩
  have hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
    refine ⟨c, hc, max Cconf 0, le_max_right _ _, ?_⟩
    intro q
    have hC : Cconf ≤ max Cconf 0 := le_max_left _ _
    linarith [hconf q]
  have hUconfined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
    obtain ⟨c, hc, C, hC, hconf⟩ := hUconf
    exact ⟨c, C, hc, hC, hconf⟩
  have hqaMin : IsLocalMin U qa := by
    change qa ∈ {q : GKEK.Pos d | IsLocalMin U q}
    rw [hStanding.minima]
    simp
  have hqbMin : IsLocalMin U qb := by
    change qb ∈ {q : GKEK.Pos d | IsLocalMin U q}
    rw [hStanding.minima]
    simp
  have hminima : ∀ q, IsLocalMin U q → q = qa ∨ q = qb := by
    intro q hq
    have hq' : q ∈ ({qa, qb} : Set (GKEK.Pos d)) := by
      change q ∈ {q : GKEK.Pos d | IsLocalMin U q} at hq
      rw [hStanding.minima] at hq
      exact hq
    simpa using hq'
  obtain ⟨hAclosure, _, ⟨rA, hrA, hAball⟩⟩ := kineticCsTerminalData hdpos U lam qa A hA
  obtain ⟨hBclosure, _, ⟨rB, hrB, hBball⟩⟩ := kineticCsTerminalData hdpos U lam qb B hB
  exact ⟨hdpos, hUconf, hUconfined, hqaMin, hqbMin, hminima,
    hAclosure, hBclosure, ⟨rA, hrA, hAball⟩, ⟨rB, hrB, hBball⟩⟩

private theorem kineticCsAccessLocalUniform {d : ℕ} (U : GKEK.Pos d → ℝ)
    (γ : ℝ) (hγ : 0 < γ) (hUlip : LocallyLipschitz U)
    (Kcenters : Set (GKEK.Phase d)) (hKcompact : IsCompact Kcenters)
    (cScale Cext : ℝ)
    (hside : 0 < 2 * cScale ∧ 2 * cScale ≤ 2 * Cext) :
    ∃ Q : Set (GKEK.Pos d), IsCompact Q ∧
      ∃ M C N : ℝ, 0 ≤ M ∧ 0 < C ∧ 0 ≤ N ∧
        ∀ center ∈ Kcenters, ∀ ℓ r_q r_p : ℝ,
          0 < ℓ → ℓ ≤ 1 → 2 * cScale * ℓ ≤ r_q → r_q ≤ 2 * Cext * ℓ →
            2 * cScale * ℓ ≤ r_p → r_p ≤ 2 * Cext * ℓ →
          {q : GKEK.Pos d | ∀ i : Fin d, |q i - center.q i| < r_q} ⊆ Q ∧
          GKEK.EssentiallyBoundedVectorOn volume
            {q : GKEK.Pos d | ∀ i : Fin d, |q i - center.q i| < r_q} (gradient U) ∧
          (∀ᵐ q ∂volume.restrict
            {q : GKEK.Pos d | ∀ i : Fin d, |q i - center.q i| < r_q},
            ‖gradient U q‖ ≤ M) ∧
          ∀ ε, 0 < ε → ε ≤ 1 → ∀ f : GKEK.Phase d → ℝ,
            ∀ G : GKEK.Phase d → GKEK.Pos d,
            GKEK.WeakNegativeGeneratorEquationOn .forward
              (GKEK.Internal.Wells.phaseProductCube center r_q r_p) U γ ε f (fun _ => 0) →
            GKEK.HasWeakMomentumGradientOn
              (GKEK.Internal.Wells.phaseProductCube center r_q r_p) f G →
            MemLp f (2 : ℝ≥0∞)
              (volume.restrict (GKEK.Internal.Wells.phaseProductCube center r_q r_p)) →
            MemLp G (2 : ℝ≥0∞)
              (volume.restrict (GKEK.Internal.Wells.phaseProductCube center r_q r_p)) →
            Real.sqrt (∫ x in GKEK.Internal.Wells.phaseProductCube center r_q r_p,
              |f x - ⨍ y in GKEK.Internal.Wells.phaseProductCube center r_q r_p, f y ∂volume| ^ 2) ≤
              C * ℓ ^ (-N) * Real.sqrt (∫ x in GKEK.Internal.Wells.phaseProductCube center r_q r_p,
                ‖G x‖ ^ 2) := by
  exact (kineticCsLocalUniform U γ hγ hUlip Kcenters hKcompact
    (2 * cScale) (2 * Cext) hside).2

set_option linter.defProp false in
private noncomputable def kineticCsAccessChainData {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (hγ : 0 < γ) (qa qb : GKEK.Pos d)
    (hStanding : GKEK.Standing U qa qb) (lam : ℝ)
    (hLevel : GKEK.IsLevel U qa qb lam) (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (hAB : Disjoint A B) (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (a rstar Hstar : ℝ) (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY)
    (C0 N0 b cside Cside cOverlap : ℝ)
    (hScale : 0 < C0 ∧ 0 ≤ N0 ∧ 0 < b ∧ 0 < cside ∧
      0 < Cside ∧ cside ≤ Cside ∧ 0 < cOverlap)
    (OqMinus OqPlus OpMinus OpPlus OintMinus OintPlus OextMinus OextPlus : Set (GKEK.Pos d))
    (hAnchorOpen : IsOpen OqMinus ∧ IsOpen OqPlus ∧ IsOpen OpMinus ∧ IsOpen OpPlus ∧
      IsOpen OintMinus ∧ IsOpen OintPlus ∧ Bornology.IsBounded OqMinus ∧
      Bornology.IsBounded OqPlus ∧ Bornology.IsBounded OpMinus ∧ Bornology.IsBounded OpPlus ∧
      Convex ℝ OpMinus ∧ Convex ℝ OpPlus ∧ OintMinus ⊆ OpMinus ∧ OextMinus ⊆ OpMinus ∧
      OintPlus ⊆ OpPlus ∧ OextPlus ⊆ OpPlus)
    (hAnchorVolume : 0 < volume OqMinus ∧ 0 < volume OqPlus ∧
      0 < volume OintMinus ∧ 0 < volume OintPlus ∧
      0 < volume OextMinus ∧ 0 < volume OextPlus)
    (hAnchorInterior : (∀ q ∈ OqMinus, ∀ p ∈ OintMinus,
        GKEK.Phase.mk q p ∈ interior A) ∧
      (∀ q ∈ OqPlus, ∀ p ∈ OintPlus, GKEK.Phase.mk q p ∈ interior B)) :=
  kineticCsChainPropagation U γ hγ qa qb hStanding lam hLevel A B hA hB hAB
    z n E P a rstar Hstar IY hd hSaddle C0 N0 b cside Cside cOverlap
    hScale OqMinus OqPlus OpMinus OpPlus OintMinus OintPlus OextMinus OextPlus
    hAnchorOpen hAnchorVolume hAnchorInterior

private theorem kineticCsAccessSqrtFactor {γ ε X m : ℝ}
    (hγ : 0 < γ) (hε : 0 < ε) (_hm : 0 ≤ m) :
    Real.sqrt ((γ * ε)⁻¹ * Real.exp X * m) =
      Real.sqrt γ⁻¹ * ε ^ (-(1 / 2 : ℝ)) * Real.exp (X / 2) * Real.sqrt m := by
  have hγinv : 0 ≤ γ⁻¹ := (inv_pos.mpr hγ).le
  have hεinv : 0 ≤ ε⁻¹ := (inv_pos.mpr hε).le
  have hsqrtEps : Real.sqrt (ε⁻¹) = ε ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_inv, Real.sqrt_eq_rpow]
    rw [← Real.rpow_neg hε.le (1 / 2 : ℝ)]
  have hsqrtExp : Real.sqrt (Real.exp X) = Real.exp (X / 2) := by
    calc
      Real.sqrt (Real.exp X) = Real.sqrt ((Real.exp (X / 2)) ^ 2) := by
        congr 1
        have harg : X = X / 2 + X / 2 := by ring
        rw [harg, Real.exp_add]
        ring_nf
      _ = Real.exp (X / 2) := by
        rw [Real.sqrt_sq_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    Real.sqrt ((γ * ε)⁻¹ * Real.exp X * m) =
        Real.sqrt (γ⁻¹ * (ε⁻¹ * (Real.exp X * m))) := by
      congr 1
      field_simp
    _ = Real.sqrt γ⁻¹ * Real.sqrt (ε⁻¹ * (Real.exp X * m)) :=
      Real.sqrt_mul hγinv _
    _ = Real.sqrt γ⁻¹ * (Real.sqrt (ε⁻¹) * Real.sqrt (Real.exp X * m)) := by
      rw [Real.sqrt_mul hεinv]
    _ = Real.sqrt γ⁻¹ * (Real.sqrt (ε⁻¹) *
        (Real.sqrt (Real.exp X) * Real.sqrt m)) := by
      rw [Real.sqrt_mul (Real.exp_nonneg X)]
    _ = Real.sqrt γ⁻¹ * ε ^ (-(1 / 2 : ℝ)) * Real.exp (X / 2) * Real.sqrt m := by
      rw [hsqrtEps, hsqrtExp]
      ring_nf

/- The selected-profile definitions unfold to `Classical.choose` chains whose stored bodies
differ from freshly elaborated or theorem-stated chains (auxiliary proofs and `let`/`have`
binders), which makes direct defeq checks between them very slow. These bridges state each
chain once, closed by `dsimp only` after unfolding, so later rewrites compare stored statements
only. -/
private theorem csAccessRadiusChooseEq {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) :
    selectedSaddleProfileRadius hS = Classical.choose hS.profiles := by
  delta selectedSaddleProfileRadius
  dsimp only

private theorem csAccessLongChooseEq {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) :
    selectedSaddleLongitudinalProfile hS =
      Classical.choose (Classical.choose_spec hS.profiles) := by
  delta selectedSaddleLongitudinalProfile
  dsimp only

private theorem csAccessTransChooseEq {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) :
    selectedSaddleTransverseProfile hS =
      Classical.choose (Classical.choose_spec (Classical.choose_spec hS.profiles)) := by
  delta selectedSaddleTransverseProfile
  dsimp only

private theorem csAccessModulusChooseEq {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) :
    selectedSaddleProfileModulus hS =
      Classical.choose (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec hS.profiles))) := by
  delta selectedSaddleProfileModulus
  dsimp only

set_option maxHeartbeats 1000000 in
-- The frozen saddle normalization and two dependent cube-indexed Poincaré families exceed the
-- standard heartbeat budget when elaborated together with the chain estimate.
/-- Equation (cp:eq:kinetic-cs-access). -/
theorem kineticCsAccessEstimate {d : ℕ} (U : GKEK.Pos d → ℝ) (γ : ℝ) (hγ : 0 < γ)
    (qa qb : GKEK.Pos d) (hStanding : GKEK.Standing U qa qb) (lam : ℝ)
    (hLevel : GKEK.IsLevel U qa qb lam) (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (hAB : Disjoint A B)
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (a Hstar rstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY)
    (hTerminalPlacement : Disjoint (A ∪ B)
        (closure ((fun c => z + P c) '' ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2)))) ∧
      ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hstar - rstar) :
    ∃ C N b δ₁ : ℝ, 0 < C ∧ 0 ≤ N ∧ 0 < b ∧ 0 < δ₁ ∧
      ∀ (etaA etaB : ℝ → Measure (GKEK.Phase d)),
        (∀ ε, 0 < ε → GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
          (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) (etaA ε) (etaB ε)) →
        ∀ δ ε, 0 < δ → δ ≤ δ₁ → 0 < ε → ε ≤ 1 →
          Real.sqrt (∫ x in kineticCsLayerMinus z P (selectedSaddleLongitudinalProfile hSaddle)
              (selectedSaddleTransverseProfile hSaddle) δ,
              |GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x - 1| ^ 2 ∂volume) +
            Real.sqrt (∫ x in kineticCsLayerPlus z P (selectedSaddleLongitudinalProfile hSaddle)
              (selectedSaddleTransverseProfile hSaddle) δ,
              |GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x| ^ 2 ∂volume) ≤
              C * δ ^ (-N) * ε ^ (-(1 / 2 : ℝ)) *
                Real.exp ((Hstar - b * δ) / (2 * ε)) *
                  Real.sqrt (ENNReal.toReal
                    (GKEK.Internal.Assembly.sourceCapacityMass A (etaA ε))) := by
  classical
  have hradius := csAccessRadiusChooseEq hSaddle
  have hlong := csAccessLongChooseEq hSaddle
  have htrans := csAccessTransChooseEq hSaddle
  have hmod := csAccessModulusChooseEq hSaddle
  have hTail12 := selectedSaddleProfileTail12 hSaddle
  have hTail16 := selectedSaddleProfileTail16 hSaddle
  have h₁₆ : 0 < rstar := hTail12.2.2.2
  have hGeometry : DiffusiveGeometrySource hd U γ qa qb z n E P Hstar a rstar
      (selectedSaddleProfileRadius hSaddle) IY
      (selectedSaddleLongitudinalProfile hSaddle)
      (selectedSaddleTransverseProfile hSaddle) (selectedSaddleProfileModulus hSaddle) := by
    refine ⟨hSaddle.chart, ?_, ?_, ?_, ?_, ?_⟩
    · exact selectedSaddleProfileAssumptions hSaddle
    · exact selectedSaddleProfileTail4 hSaddle
    · have hTail8 := selectedSaddleProfileTail8 hSaddle
      rw [← hmod, ← htrans, ← hradius] at hTail8
      exact hTail8
    · simpa only [← hradius, ← hmod, ← hlong, ← htrans] using hTail12
    · simpa only [← hradius, ← hlong, ← htrans, ← hmod] using hTail16
  obtain ⟨rtilde, hrtilde, hrscale, phi₀, scMinus, scPlus, Nset, hAccess,
      hIratio, hYratio, hCapacityRatio⟩ := neckReduction hd U γ qa qb z n E P Hstar a rstar
      IY hStanding lam lam A B hA hB hTerminalPlacement (selectedSaddleProfileRadius hSaddle)
      (selectedSaddleLongitudinalProfile hSaddle) (selectedSaddleTransverseProfile hSaddle)
      (selectedSaddleProfileModulus hSaddle) hγ hGeometry
  have hIYStar : IY =
      ({s | selectedSaddleLongitudinalProfile hSaddle s < 4 * rstar},
        {y | selectedSaddleTransverseProfile hSaddle y < rstar}) := by
    simpa only [← hlong, ← htrans] using hTail16.2.2.1
  obtain ⟨bPath, δPath, L, hbPath, hδPath, hL, K, hK, tMinus, sMinus, hPathRest0⟩ :=
    kineticCsLowConnectingCurves U γ hγ qa qb hStanding lam A B hA hB hAB hd
      z n E P a Hstar rstar (selectedSaddleProfileRadius hSaddle) IY
      (selectedSaddleLongitudinalProfile hSaddle) (selectedSaddleTransverseProfile hSaddle)
      (selectedSaddleProfileModulus hSaddle) hGeometry hTerminalPlacement rtilde
      ⟨hrtilde, hrscale⟩ ({s | selectedSaddleLongitudinalProfile hSaddle s < 4 * rtilde})
      ({y | selectedSaddleTransverseProfile hSaddle y < rtilde}) Nset phi₀ scMinus scPlus hAccess
  obtain ⟨sPlus, tPlus, hTimeOrder, hMiddleOrder, hOuterOrder, hI, hgMinus, hgPlus, Ψ, Ψinv,
      hPathRest1⟩ := hPathRest0
  obtain ⟨O, V, hOpenO, hOpenV, hMap, hMapInv, hLeftInv, hRightInv, hSmoothΨ, hSmoothInv,
      hPathRest2⟩ := hPathRest1
  obtain ⟨hTubeSupport, hCanonical, hFaceA, hFaceB, hCenterlineClosure, hPathLowMinus,
      hPathLowPlus, uMinus, uPlus, huMinus, hPathRest3⟩ := hPathRest2
  obtain ⟨huPlus, hContactA, hContactB, hExitMinus, hExitPlus, hLayerPaths⟩ := hPathRest3
  have hGzero : selectedSaddleTransverseProfile hSaddle 0 = 0 := by
    exact (selectedSaddleProfileTail4 hSaddle).2.2.1
  have hChartCoord : (WithLp.toLp 2 (sMinus, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) ∈
      (WithLp.toLp 2) '' (IY.1 ×ˢ IY.2) := by
    rw [hIYStar]
    refine ⟨(sMinus, 0), ?_, rfl⟩
    change selectedSaddleLongitudinalProfile hSaddle sMinus < 4 * rstar ∧
      selectedSaddleTransverseProfile hSaddle 0 < rstar
    constructor
    · rw [hgMinus]
      nlinarith [hrscale]
    · rw [hGzero]
      exact h₁₆
  have hChartPoint :
      (z + P (WithLp.toLp 2 (sMinus, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))))) ∈
        (fun c => z + P c) '' ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2)) :=
    ⟨_, hChartCoord, rfl⟩
  have hChartOutside :
      z + P (WithLp.toLp 2 (sMinus, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) ∉ A ∪ B := by
    intro hx
    exact (Set.disjoint_left.mp hTerminalPlacement.1) hx (subset_closure hChartPoint)
  have hOrderMinus : uMinus < sMinus := by
    have hle := huMinus.2
    by_contra hnot
    have heq : uMinus = sMinus := le_antisymm hle (le_of_not_gt hnot)
    have hcontact : Ψ (WithLp.toLp 2 (sMinus, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) ∈ A := by
      simpa [heq] using hContactA
    have hface := (hCenterlineClosure sMinus ⟨le_rfl, hMiddleOrder.le⟩).1
    exact hChartOutside (hface ▸ Or.inl hcontact)
  have hOrderPlus : sPlus < uPlus := by
    have hle := huPlus.1
    by_contra hnot
    have heq : uPlus = sPlus := le_antisymm (le_of_not_gt hnot) hle
    have hcontact : Ψ (WithLp.toLp 2 (sPlus, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) ∈ B := by
      simpa [heq] using hContactB
    have hface := (hCenterlineClosure sPlus ⟨hMiddleOrder.le, le_rfl⟩).1
    have houtside :
        z + P (WithLp.toLp 2 (sPlus, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) ∉ A ∪ B := by
      have hcoord : (WithLp.toLp 2 (sPlus, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) ∈
          (WithLp.toLp 2) '' (IY.1 ×ˢ IY.2) := by
        rw [hIYStar]
        refine ⟨(sPlus, 0), ?_, rfl⟩
        change selectedSaddleLongitudinalProfile hSaddle sPlus < 4 * rstar ∧
          selectedSaddleTransverseProfile hSaddle 0 < rstar
        constructor
        · rw [hgPlus]
          nlinarith [hrscale]
        · rw [hGzero]
          exact h₁₆
      have hmem : z + P (WithLp.toLp 2 (sPlus, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) ∈
          (fun c => z + P c) '' ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2)) := ⟨_, hcoord, rfl⟩
      intro hx
      exact (Set.disjoint_left.mp hTerminalPlacement.1) hx (subset_closure hmem)
    exact houtside (hface ▸ Or.inr hcontact)
  have hZeroClosure : (0 : EuclideanSpace ℝ (Fin (2 * d - 1))) ∈
      closure {y | selectedSaddleTransverseProfile hSaddle y < rtilde} :=
    subset_closure (by
      change selectedSaddleTransverseProfile hSaddle 0 < rtilde
      rw [hGzero]
      exact hrtilde)
  have hCenterline :
      (∀ u ∈ Set.Icc uMinus sMinus,
        WithLp.toLp 2 (u, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))) ∈ O) ∧
      (∀ u ∈ Set.Icc sPlus uPlus,
        WithLp.toLp 2 (u, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))) ∈ O) := by
    constructor
    · intro u hu
      apply hTubeSupport
      refine ⟨(u, 0), ⟨?_, hZeroClosure⟩, rfl⟩
      exact ⟨huMinus.1.trans hu.1, hu.2.trans (hMiddleOrder.le.trans hOuterOrder.le)⟩
    · intro u hu
      apply hTubeSupport
      refine ⟨(u, 0), ⟨?_, hZeroClosure⟩, rfl⟩
      exact ⟨hTimeOrder.le.trans (hMiddleOrder.le.trans hu.1), hu.2.trans huPlus.2⟩
  have hLow :
      (∀ u ∈ Set.Icc uMinus sMinus, GKEK.ham U (Ψ (WithLp.toLp 2 (u, 0))) ≤ Hstar - rtilde) ∧
      (∀ u ∈ Set.Icc sPlus uPlus, GKEK.ham U (Ψ (WithLp.toLp 2 (u, 0))) ≤ Hstar - rtilde) := by
    constructor
    · intro u hu
      exact hPathLowMinus u ⟨huMinus.1.trans hu.1, hu.2⟩
    · intro u hu
      exact hPathLowPlus u ⟨hu.1, hu.2.trans huPlus.2⟩
  obtain ⟨OqMinus, OqPlus, OpMinus, OpPlus, OintMinus, OintPlus, OextMinus, OextPlus, hOpenqMinus,
      hOpenqPlus, hWellRest0⟩ :=
    kineticCsWellProduct U qa qb hStanding lam A B hA hB hAB Hstar rstar rtilde
      ⟨hrtilde, hrscale⟩ hTerminalPlacement.2 Ψ O hOpenO hSmoothΨ sMinus sPlus uMinus uPlus
      ⟨hOrderMinus, hOrderPlus⟩ hCenterline hLow
      ⟨hContactA, hContactB, hExitMinus, hExitPlus⟩
  obtain ⟨hOpenpMinus, hOpenpPlus, hOpenIntMinus, hOpenIntPlus, hOpenExtMinus, hOpenExtPlus,
      hBoundqMinus, hBoundqPlus, hBoundpMinus, hBoundpPlus, hWellRest1⟩ := hWellRest0
  obtain ⟨hConvexpMinus, hConvexpPlus, hIntSubMinus, hExtSubMinus, hIntSubPlus, hExtSubPlus,
      hVolqMinus, hVolqPlus, hVolIntMinus, hVolIntPlus, hWellRest2⟩ := hWellRest1
  obtain ⟨hVolExtMinus, hVolExtPlus, hTerminalIntMinus, hTerminalIntPlus, hExteriorMinus,
      hExteriorPlus, hAnchorLowMinus, hAnchorLowPlus, hDisjointMinus, hDisjointPlus,
      hWellRest3⟩ := hWellRest2
  obtain ⟨xMinus, xPlus, hxMinusq, hxMinusp, hxPlusq, hxPlusp, sigmaMinus, sigmaPlus, hACMinus,
      hACPlus, hWellRest4⟩ := hWellRest3
  obtain ⟨hSigmaStartMinus, hSigmaStartPlus, hSigmaEndMinus, hSigmaEndPlus, hSigmaData,
      hRangeCompactMinus, hRangeCompactPlus, hRouteClearMinus, hRouteClearPlus,
      hLaterRoutes⟩ := hWellRest4
  obtain ⟨Kcenters, hKcenters, Cext, cScale, cOverlap, bCube, δCube,
      hCext, hcScale, hcOverlap, hcScaleLe, hbCube, hδCube, hδPathCube, hbδCube,
      hCubeData⟩ := kineticCsExteriorCubeChains U γ hγ qa qb hStanding lam hLevel A B hA hB hAB
      hd z n E P a rstar Hstar IY hSaddle hTerminalPlacement rtilde ⟨hrtilde, hrscale⟩
      ({s | selectedSaddleLongitudinalProfile hSaddle s < 4 * rtilde})
      ({y | selectedSaddleTransverseProfile hSaddle y < rtilde}) Nset phi₀ scMinus scPlus hAccess
      Ψ sMinus sPlus uMinus uPlus
      ⟨hI, hMiddleOrder, (hCenterlineClosure sMinus ⟨le_rfl, hMiddleOrder.le⟩).1,
        (hCenterlineClosure sPlus ⟨hMiddleOrder.le, le_rfl⟩).1⟩ bPath δPath L
      ⟨hbPath, hδPath, hL⟩ K hK hLayerPaths OqMinus OqPlus OpMinus OpPlus OextMinus OextPlus
      ⟨hOpenqMinus, hOpenqPlus, hOpenpMinus, hOpenpPlus, hOpenExtMinus, hOpenExtPlus⟩
      ⟨hBoundqMinus, hBoundqPlus, hBoundpMinus, hBoundpPlus⟩
      ⟨hExtSubMinus, hExtSubPlus,
        fun q hq p hp => (hExteriorMinus q hq p hp).1,
        fun q hq p hp => (hExteriorPlus q hq p hp).1⟩
      ⟨hAnchorLowMinus, hAnchorLowPlus⟩ xMinus xPlus ⟨hxMinusq, hxMinusp, hxPlusq, hxPlusp⟩
      sigmaMinus sigmaPlus
      ⟨hACMinus, hACPlus, hSigmaStartMinus, hSigmaStartPlus, hSigmaEndMinus, hSigmaEndPlus,
        fun t ht => ⟨(hSigmaData t ht).2.2.1, (hSigmaData t ht).2.2.2⟩,
        hRangeCompactMinus, hRangeCompactPlus⟩
      ⟨hRouteClearMinus, hRouteClearPlus⟩
  obtain ⟨hdpos, hUconf, hUconfined, hqaMin, hqbMin, hminima,
      hAclosure, hBclosure, ⟨rA, hrA, hAball⟩, ⟨rB, hrB, hBball⟩⟩ :=
    kineticCsAccessStaticData U qa qb hStanding lam A B hA hB
  have hdOne : 1 ≤ d := by omega
  have hAwell : A ⊆ GKEK.well U lam (GKEK.Phase.mk qa 0) := hA.2
  have hBwell : B ⊆ GKEK.well U lam (GKEK.Phase.mk qb 0) := hB.2
  let A' : {D : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D} :=
    ⟨A, hAclosure⟩
  let B' : {D : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D} :=
    ⟨B, hBclosure⟩
  have hLocalUniform := kineticCsAccessLocalUniform U γ hγ hStanding.lip Kcenters hKcenters
    cScale Cext ⟨by positivity, by nlinarith [hcScaleLe]⟩
  obtain ⟨Qlocal, hQlocalCompact, Mlocal, Clocal, Nlocal,
      hMlocal, hClocal, hNlocal, hLocalFamily⟩ := hLocalUniform
  let C0 : ℝ := max Cext Clocal
  have hC0 : 0 < C0 := by
    dsimp [C0]
    exact lt_of_lt_of_le hCext (le_max_left _ _)
  have hScale : 0 < C0 ∧ 0 ≤ Nlocal ∧ 0 < bCube ∧ 0 < cScale ∧
      0 < Cext ∧ cScale ≤ Cext ∧ 0 < cOverlap :=
    ⟨hC0, hNlocal, hbCube, hcScale, hCext, hcScaleLe, hcOverlap⟩
  obtain ⟨Cprop, hCprop, hChainEstimate⟩ := kineticCsAccessChainData U γ hγ qa qb hStanding
      lam hLevel A B hA hB hAB z n E P a rstar Hstar IY hd hSaddle
      C0 Nlocal bCube cScale Cext cOverlap hScale
      OqMinus OqPlus OpMinus OpPlus OintMinus OintPlus OextMinus OextPlus
      ⟨hOpenqMinus, hOpenqPlus, hOpenpMinus, hOpenpPlus, hOpenIntMinus, hOpenIntPlus,
        hBoundqMinus, hBoundqPlus, hBoundpMinus, hBoundpPlus, hConvexpMinus, hConvexpPlus,
        hIntSubMinus, hExtSubMinus, hIntSubPlus, hExtSubPlus⟩
      ⟨hVolqMinus, hVolqPlus, hVolIntMinus, hVolIntPlus, hVolExtMinus, hVolExtPlus⟩
      ⟨hTerminalIntMinus, hTerminalIntPlus⟩
  let δ₁ : ℝ := min δCube (min δPath 1)
  have hδ₁ : 0 < δ₁ := by
    dsimp [δ₁]
    positivity
  let Cfinal : ℝ := Cprop * Real.sqrt γ⁻¹
  let Nfinal : ℝ := Nlocal + 3 * (d : ℝ)
  refine ⟨Cfinal, Nfinal, bCube, δ₁, ?_, ?_, hbCube, hδ₁, ?_⟩
  · dsimp [Cfinal]
    exact mul_pos hCprop (Real.sqrt_pos.2 (inv_pos.mpr hγ))
  · dsimp [Nfinal]
    positivity
  · intro etaA etaB hSources δ ε hδ hδle hε hεle
    have hSource := hSources ε hε
    obtain ⟨hkCont, hCont, hpointCont, hstatCont, hRangeCont, hContinuousCont,
        hHolderCont, hExteriorCont⟩ :=
      GKEK.Internal.Capacity.kineticContinuity hdOne U hStanding.lip hStanding.nonneg
      hUconf γ ε hγ hε qa qb lam
        A B hA hB hStanding.ne hAB
    obtain ⟨hk, hkStar, Gk, GStarK, hstatWeak, hgradWeakCap, -, -, -, -, hWeakRest0⟩ :=
      GKEK.Internal.Capacity.kineticWeakCapacity hdOne U hStanding.lip hStanding.nonneg
        hUconf γ ε hγ hε A' B'
        (by simpa [A', B'] using hAB)
    obtain ⟨-, u, uStar, -, -, -, hWeak, hWeakStar, ARef, BRef, hWeakRest1⟩ := hWeakRest0
    obtain ⟨-, -, hkRef, hRef, uRef, -, -, -, -, -, hWeakRest2⟩ := hWeakRest1
    obtain ⟨-, -, hptWeak, hL2, hL2Star, hrange, ⟨Gweak, Gstar, hGweak, -, -, -⟩, hAint, hBint, -,
        hWeakRest3⟩ := hWeakRest2
    obtain ⟨-, hholder, μA, μB, ηA, ηB, hfinA, hfinB, hfinηA, hfinηB, hWeakRest4⟩ := hWeakRest3
    obtain ⟨-, -, -, -, -, -, -, -, hfrontA, hfrontB, hWeakRest5⟩ := hWeakRest4
    obtain ⟨-, -, hC2F, -, -, -, -, -⟩ := hWeakRest5
    have hSelectorCont := GKEK.Internal.Wells.potentialSelectionCapacityIdentification
      hdpos U hStanding.lip
        hStanding.nonneg hUconfined qa qb hqaMin hqbMin hStanding.ne hminima γ ε lam rA rB
        hγ hε hrA hrB A' B' (by simpa [A', B'] using hAB) hAball hBball hAwell hBwell
        .forward hkCont hCont hstatCont hpointCont
    have hSelectorWeak := GKEK.Internal.Wells.potentialSelectionCapacityIdentification
      hdpos U hStanding.lip
        hStanding.nonneg hUconfined qa qb hqaMin hqbMin hStanding.ne hminima γ ε lam rA rB
        hγ hε hrA hrB A' B' (by simpa [A', B'] using hAB) hAball hBball hAwell hBwell
        .forward hk hWeak (fun k => (hstatWeak k).1) (fun x => (hptWeak x).1)
    have hSelectedCont :
        GKEK.Internal.Wells.selectedForwardPotential U γ ε A B = hCont :=
      funext hSelectorCont
    have hSelectedWeak :
        GKEK.Internal.Wells.selectedForwardPotential U γ ε A B = hWeak :=
      funext hSelectorWeak
    have hSelectedExterior :
        GKEK.WeakNegativeGeneratorEquationOn .forward (A ∪ B)ᶜ U γ ε
          (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) (fun _ => 0) := by
      rw [hSelectedCont]
      exact hExteriorCont
    have hqcont : Continuous (fun x : GKEK.Phase d => x.q) :=
      WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)
    have hpcont : Continuous (fun x : GKEK.Phase d => x.p) :=
      WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
    have hOpenProdMinus : IsOpen {x : GKEK.Phase d |
        x.q ∈ OqMinus ∧ x.p ∈ OintMinus} :=
      (hOpenqMinus.preimage hqcont).inter (hOpenIntMinus.preimage hpcont)
    have hOpenProdPlus : IsOpen {x : GKEK.Phase d |
        x.q ∈ OqPlus ∧ x.p ∈ OintPlus} :=
      (hOpenqPlus.preimage hqcont).inter (hOpenIntPlus.preimage hpcont)
    have hOne : ∀ᵐ x ∂volume.restrict {x : GKEK.Phase d |
        x.q ∈ OqMinus ∧ x.p ∈ OintMinus},
        GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x = 1 := by
      filter_upwards [ae_restrict_mem hOpenProdMinus.measurableSet] with x hx
      rw [hSelectedWeak]
      apply hAint
      simpa [A'] using (by
        have hmk := kineticCsPhaseMkSelf x
        rw [← hmk]
        exact hTerminalIntMinus x.q hx.1 x.p hx.2)
    have hZero : ∀ᵐ x ∂volume.restrict {x : GKEK.Phase d |
        x.q ∈ OqPlus ∧ x.p ∈ OintPlus},
        GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x = 0 := by
      filter_upwards [ae_restrict_mem hOpenProdPlus.measurableSet] with x hx
      rw [hSelectedWeak]
      apply hBint
      simpa [B'] using (by
        have hmk := kineticCsPhaseMkSelf x
        rw [← hmk]
        exact hTerminalIntPlus x.q hx.1 x.p hx.2)
    obtain ⟨grad, hGradWeak, hGradGibbs, hEnergy, hcontSmooth,
        hRangeSmooth, hPairingSmooth⟩ :=
      kineticCsSmoothIdentities U γ ε hγ hε qa qb hStanding lam hLevel A B hA hB hAB
        (etaA ε) (etaB ε) hSource
    have hδcube : δ ≤ δCube := le_trans hδle (min_le_left _ _)
    have hδone : δ ≤ 1 := le_trans hδle (le_trans (min_le_right _ _) (min_le_right _ _))
    obtain ⟨Cminus, Cplus, cminus, hcminus, cplus, hcplus, hminusCenter, hplusCenter,
        hcenterMinus, hcenterPlus, hAnchorCubeMinus, hAnchorCubePlus, hcard,
        hcompMinus, hcompPlus, hcoverMinus, hcoverPlus, hlowMinus, hlowPlus,
        hcompactMinus, hcompactPlus, hanchorHamMinus, hanchorHamPlus,
        hchainMinus, hchainPlus⟩ := hCubeData δ hδ hδcube
    have hC0ge : Clocal ≤ C0 := le_max_right _ _
    have hC0ext : Cext ≤ C0 := le_max_left _ _
    have hCardC0 : ((Cminus.card + Cplus.card : ℕ) : ℝ) ≤
        C0 * δ ^ (-(2 * (d : ℝ))) := by
      apply le_trans hcard
      exact mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg hδ.le _)
    have hComparable :
        (∀ c ∈ Cminus, cScale * δ ≤ c.2.1 ∧ c.2.1 ≤ Cext * δ ∧
          cScale * δ ≤ c.2.2 ∧ c.2.2 ≤ Cext * δ) ∧
        (∀ c ∈ Cplus, cScale * δ ≤ c.2.1 ∧ c.2.1 ≤ Cext * δ ∧
          cScale * δ ≤ c.2.2 ∧ c.2.2 ≤ Cext * δ) :=
      ⟨hcompMinus, hcompPlus⟩
    have hCover :
        (∀ x ∈ kineticCsLayerMinus z P
            (selectedSaddleLongitudinalProfile hSaddle)
            (selectedSaddleTransverseProfile hSaddle) δ,
          ∃ c ∈ Cminus, x ∈ GKEK.Internal.Wells.phaseProductCube c.1 (2 * c.2.1) (2 * c.2.2)) ∧
        (∀ x ∈ kineticCsLayerPlus z P
            (selectedSaddleLongitudinalProfile hSaddle)
            (selectedSaddleTransverseProfile hSaddle) δ,
          ∃ c ∈ Cplus, x ∈ GKEK.Internal.Wells.phaseProductCube c.1 (2 * c.2.1) (2 * c.2.2)) := by
      constructor
      · intro x hx
        obtain ⟨c, hc, hxcube⟩ := hcoverMinus x hx
        refine ⟨c, hc, ?_⟩
        exact kineticCsCubeScaleMono c.1 c.2.1 c.2.2
          (lt_of_lt_of_le (mul_pos hcScale hδ) (hcompMinus c hc).1)
          (lt_of_lt_of_le (mul_pos hcScale hδ) (hcompMinus c hc).2.2.1) hxcube
      · intro x hx
        obtain ⟨c, hc, hxcube⟩ := hcoverPlus x hx
        refine ⟨c, hc, ?_⟩
        exact kineticCsCubeScaleMono c.1 c.2.1 c.2.2
          (lt_of_lt_of_le (mul_pos hcScale hδ) (hcompPlus c hc).1)
          (lt_of_lt_of_le (mul_pos hcScale hδ) (hcompPlus c hc).2.2.1) hxcube
    have hLowCubeMinus : ∀ c ∈ Cminus,
        Disjoint (GKEK.Internal.Wells.phaseProductCube c.1 (2 * c.2.1) (2 * c.2.2)) (A ∪ B) ∧
          ∀ x ∈ GKEK.Internal.Wells.phaseProductCube c.1 (2 * c.2.1) (2 * c.2.2),
            GKEK.ham U x ≤ Hstar - bCube * δ := by
      intro c hc
      constructor
      · apply Set.disjoint_left.mpr
        intro x hx hxAB
        exact (hcompactMinus c hc).2 (subset_closure hx) hxAB
      · intro x hx
        exact (hlowMinus c hc x hx).2
    have hLowCubePlus : ∀ c ∈ Cplus,
        Disjoint (GKEK.Internal.Wells.phaseProductCube c.1 (2 * c.2.1) (2 * c.2.2)) (A ∪ B) ∧
          ∀ x ∈ GKEK.Internal.Wells.phaseProductCube c.1 (2 * c.2.1) (2 * c.2.2),
            GKEK.ham U x ≤ Hstar - bCube * δ := by
      intro c hc
      constructor
      · apply Set.disjoint_left.mpr
        intro x hx hxAB
        exact (hcompactPlus c hc).2 (subset_closure hx) hxAB
      · intro x hx
        exact (hlowPlus c hc x hx).2
    have hLow :
        ((∀ c ∈ Cminus,
            Disjoint (GKEK.Internal.Wells.phaseProductCube c.1 (2 * c.2.1) (2 * c.2.2)) (A ∪ B) ∧
              ∀ x ∈ GKEK.Internal.Wells.phaseProductCube c.1 (2 * c.2.1) (2 * c.2.2),
                GKEK.ham U x ≤ Hstar - bCube * δ) ∧
          (∀ c ∈ Cplus,
            Disjoint (GKEK.Internal.Wells.phaseProductCube c.1 (2 * c.2.1) (2 * c.2.2)) (A ∪ B) ∧
              ∀ x ∈ GKEK.Internal.Wells.phaseProductCube c.1 (2 * c.2.1) (2 * c.2.2),
                GKEK.ham U x ≤ Hstar - bCube * δ)) ∧
        (∀ q ∈ OqMinus, ∀ p ∈ OextMinus,
          GKEK.Phase.mk q p ∉ A ∪ B ∧ GKEK.ham U (GKEK.Phase.mk q p) ≤ Hstar - bCube * δ) ∧
        (∀ q ∈ OqPlus, ∀ p ∈ OextPlus,
          GKEK.Phase.mk q p ∉ A ∪ B ∧ GKEK.ham U (GKEK.Phase.mk q p) ≤ Hstar - bCube * δ) ∧
        (∀ q ∈ OqMinus, ∀ p ∈ OpMinus,
          GKEK.ham U (GKEK.Phase.mk q p) ≤ Hstar - bCube * δ) ∧
        (∀ q ∈ OqPlus, ∀ p ∈ OpPlus,
          GKEK.ham U (GKEK.Phase.mk q p) ≤ Hstar - bCube * δ) := by
      refine ⟨⟨hLowCubeMinus, hLowCubePlus⟩, ?_, ?_, hanchorHamMinus, hanchorHamPlus⟩
      · intro q hq p hp
        refine ⟨(hExteriorMinus q hq p hp).1, ?_⟩
        exact hanchorHamMinus q hq p (hExtSubMinus hp)
      · intro q hq p hp
        refine ⟨(hExteriorPlus q hq p hp).1, ?_⟩
        exact hanchorHamPlus q hq p (hExtSubPlus hp)
    have hAnchored : cminus ∈ Cminus ∧ cplus ∈ Cplus ∧
        cminus.1.q ∈ OqMinus ∧ cminus.1.p ∈ OextMinus ∧
        cplus.1.q ∈ OqPlus ∧ cplus.1.p ∈ OextPlus := by
      refine ⟨hcminus, hcplus, ?_, ?_, ?_, ?_⟩
      · rw [hminusCenter]
        exact hxMinusq
      · rw [hminusCenter]
        exact hxMinusp
      · rw [hplusCenter]
        exact hxPlusq
      · rw [hplusCenter]
        exact hxPlusp
    have hQopen : ∀ c : GKEK.Phase d × ℝ × ℝ,
        IsOpen (GKEK.Internal.Wells.phaseProductCube c.1 (2 * c.2.1) (2 * c.2.2)) :=
      fun c => kineticCsCubeOpen c.1 (2 * c.2.1) (2 * c.2.2)
    have hAclosed : IsClosed A := by
      obtain ⟨Ω, -, hΩ⟩ := hAclosure
      rw [hΩ]
      exact isClosed_closure
    have hBclosed : IsClosed B := by
      obtain ⟨Ω, -, hΩ⟩ := hBclosure
      rw [hΩ]
      exact isClosed_closure
    have hExteriorOpen : IsOpen ((A ∪ B)ᶜ) := (hAclosed.union hBclosed).isOpen_compl
    have hPoincareMinus : ∀ c ∈ Cminus,
        let Q := GKEK.Internal.Wells.phaseProductCube c.1 (2 * c.2.1) (2 * c.2.2)
        Real.sqrt (∫ x in Q,
          |GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x -
            ⨍ y in Q, GKEK.Internal.Wells.selectedForwardPotential U γ ε A B y ∂volume| ^ 2) ≤
          C0 * δ ^ (-Nlocal) * Real.sqrt (∫ x in Q, ‖grad x‖ ^ 2) := by
      intro c hc
      dsimp
      let Q := GKEK.Internal.Wells.phaseProductCube c.1 (2 * c.2.1) (2 * c.2.2)
      have hQopen' : IsOpen Q := hQopen c
      have hQcompact : IsCompact (closure Q) := (hcompactMinus c hc).1
      have hQsubset : Q ⊆ (A ∪ B)ᶜ := fun x hx => (hcompactMinus c hc).2 (subset_closure hx)
      have hEqQ := kineticCsWeakEquationRestrict U γ ε (A ∪ B)ᶜ Q hExteriorOpen
        hQopen' hQsubset _ hSelectedExterior
      have hGradQ := kineticCsWeakGradientRestrict hGradWeak hQopen'
      have huClosure := hGradWeak.2.2.1 (closure Q) hQcompact (Set.subset_univ _)
      have hGClosure := hGradWeak.2.2.2.1 (closure Q) hQcompact (Set.subset_univ _)
      have huQ := huClosure.mono_measure
        (Measure.restrict_mono subset_closure le_rfl)
      have hGQ := hGClosure.mono_measure
        (Measure.restrict_mono subset_closure le_rfl)
      have hLocal := hLocalFamily c.1 (hcenterMinus c hc) δ
        (2 * c.2.1) (2 * c.2.2) hδ hδone
        (by calc
          2 * cScale * δ = 2 * (cScale * δ) := by ring
          _ ≤ 2 * c.2.1 := mul_le_mul_of_nonneg_left (hcompMinus c hc).1 (by norm_num))
        (by calc
          2 * c.2.1 ≤ 2 * (Cext * δ) :=
            mul_le_mul_of_nonneg_left (hcompMinus c hc).2.1 (by norm_num)
          _ = 2 * Cext * δ := by ring)
        (by calc
          2 * cScale * δ = 2 * (cScale * δ) := by ring
          _ ≤ 2 * c.2.2 :=
            mul_le_mul_of_nonneg_left (hcompMinus c hc).2.2.1 (by norm_num))
        (by calc
          2 * c.2.2 ≤ 2 * (Cext * δ) :=
            mul_le_mul_of_nonneg_left (hcompMinus c hc).2.2.2 (by norm_num)
          _ = 2 * Cext * δ := by ring)
      have hLocalBound := hLocal.2.2.2 ε hε hεle
        (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) grad hEqQ hGradQ huQ hGQ
      calc
        _ ≤ Clocal * δ ^ (-Nlocal) * Real.sqrt (∫ x in Q, ‖grad x‖ ^ 2) := hLocalBound
        _ ≤ C0 * δ ^ (-Nlocal) * Real.sqrt (∫ x in Q, ‖grad x‖ ^ 2) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC0ge (Real.rpow_nonneg hδ.le _))
            (Real.sqrt_nonneg _)
    have hPoincarePlus : ∀ c ∈ Cplus,
        let Q := GKEK.Internal.Wells.phaseProductCube c.1 (2 * c.2.1) (2 * c.2.2)
        Real.sqrt (∫ x in Q,
          |GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x -
            ⨍ y in Q, GKEK.Internal.Wells.selectedForwardPotential U γ ε A B y ∂volume| ^ 2) ≤
          C0 * δ ^ (-Nlocal) * Real.sqrt (∫ x in Q, ‖grad x‖ ^ 2) := by
      intro c hc
      dsimp
      let Q := GKEK.Internal.Wells.phaseProductCube c.1 (2 * c.2.1) (2 * c.2.2)
      have hQopen' : IsOpen Q := hQopen c
      have hQcompact : IsCompact (closure Q) := (hcompactPlus c hc).1
      have hQsubset : Q ⊆ (A ∪ B)ᶜ := fun x hx => (hcompactPlus c hc).2 (subset_closure hx)
      have hEqQ := kineticCsWeakEquationRestrict U γ ε (A ∪ B)ᶜ Q hExteriorOpen
        hQopen' hQsubset _ hSelectedExterior
      have hGradQ := kineticCsWeakGradientRestrict hGradWeak hQopen'
      have huClosure := hGradWeak.2.2.1 (closure Q) hQcompact (Set.subset_univ _)
      have hGClosure := hGradWeak.2.2.2.1 (closure Q) hQcompact (Set.subset_univ _)
      have huQ := huClosure.mono_measure
        (Measure.restrict_mono subset_closure le_rfl)
      have hGQ := hGClosure.mono_measure
        (Measure.restrict_mono subset_closure le_rfl)
      have hLocal := hLocalFamily c.1 (hcenterPlus c hc) δ
        (2 * c.2.1) (2 * c.2.2) hδ hδone
        (by calc
          2 * cScale * δ = 2 * (cScale * δ) := by ring
          _ ≤ 2 * c.2.1 := mul_le_mul_of_nonneg_left (hcompPlus c hc).1 (by norm_num))
        (by calc
          2 * c.2.1 ≤ 2 * (Cext * δ) :=
            mul_le_mul_of_nonneg_left (hcompPlus c hc).2.1 (by norm_num)
          _ = 2 * Cext * δ := by ring)
        (by calc
          2 * cScale * δ = 2 * (cScale * δ) := by ring
          _ ≤ 2 * c.2.2 :=
            mul_le_mul_of_nonneg_left (hcompPlus c hc).2.2.1 (by norm_num))
        (by calc
          2 * c.2.2 ≤ 2 * (Cext * δ) :=
            mul_le_mul_of_nonneg_left (hcompPlus c hc).2.2.2 (by norm_num)
          _ = 2 * Cext * δ := by ring)
      have hLocalBound := hLocal.2.2.2 ε hε hεle
        (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) grad hEqQ hGradQ huQ hGQ
      calc
        _ ≤ Clocal * δ ^ (-Nlocal) * Real.sqrt (∫ x in Q, ‖grad x‖ ^ 2) := hLocalBound
        _ ≤ C0 * δ ^ (-Nlocal) * Real.sqrt (∫ x in Q, ‖grad x‖ ^ 2) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC0ge (Real.rpow_nonneg hδ.le _))
            (Real.sqrt_nonneg _)
    let Cubes : Finset (GKEK.Phase d × ℝ × ℝ) := Cminus ∪ Cplus
    let Uδ : Set (GKEK.Phase d) := {x |
      (∃ c, c ∈ (Cminus : Set (GKEK.Phase d × ℝ × ℝ)) ∧
        x ∈ GKEK.Internal.Wells.phaseProductCube c.1 (2 * c.2.1) (2 * c.2.2)) ∨
      (∃ c, c ∈ (Cplus : Set (GKEK.Phase d × ℝ × ℝ)) ∧
        x ∈ GKEK.Internal.Wells.phaseProductCube c.1 (2 * c.2.1) (2 * c.2.2)) ∨
      (x.q ∈ OqMinus ∧ x.p ∈ OpMinus) ∨ (x.q ∈ OqPlus ∧ x.p ∈ OpPlus)}
    have hUnion : Uδ = {x |
        (∃ c, c ∈ (Cubes : Set (GKEK.Phase d × ℝ × ℝ)) ∧
          x ∈ GKEK.Internal.Wells.phaseProductCube c.1 (2 * c.2.1) (2 * c.2.2)) ∨
        (x.q ∈ OqMinus ∧ x.p ∈ OpMinus) ∨ (x.q ∈ OqPlus ∧ x.p ∈ OpPlus)} := by
      ext x
      simp only [Uδ, Cubes, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨c, hc, hx⟩ | ⟨c, hc, hx⟩ | hx)
        · exact Or.inl ⟨c, Finset.mem_union_left Cplus hc, hx⟩
        · exact Or.inl ⟨c, Finset.mem_union_right Cminus hc, hx⟩
        · exact Or.inr hx
      · rintro (⟨c, hc, hx⟩ | hx)
        · rcases Finset.mem_union.mp hc with hc | hc
          · exact Or.inl ⟨c, hc, hx⟩
          · exact Or.inr (Or.inl ⟨c, hc, hx⟩)
        · exact Or.inr (Or.inr hx)
    have hCubeLow : ∀ c ∈ Cubes, ∀ x ∈
        GKEK.Internal.Wells.phaseProductCube c.1 (2 * c.2.1) (2 * c.2.2),
        GKEK.ham U x ≤ Hstar - bCube * δ := by
      intro c hc x hx
      rcases Finset.mem_union.mp hc with hc | hc
      · exact (hLowCubeMinus c hc).2 x hx
      · exact (hLowCubePlus c hc).2 x hx
    have hAnchorLow :
        (∀ q ∈ OqMinus, ∀ p ∈ OpMinus,
          GKEK.ham U (GKEK.Phase.mk q p) ≤ Hstar - bCube * δ) ∧
        (∀ q ∈ OqPlus, ∀ p ∈ OpPlus,
          GKEK.ham U (GKEK.Phase.mk q p) ≤ Hstar - bCube * δ) :=
      ⟨hanchorHamMinus, hanchorHamPlus⟩
    have hchainMinus' : ∀ c ∈ Cminus,
        ∃ nchain : ℕ, nchain ≤ C0 * δ ^ (-(2 * (d : ℝ))) ∧
          ∃ chain : Fin (nchain + 1) → GKEK.Phase d × ℝ × ℝ,
            chain 0 = cminus ∧ chain ⟨nchain, Nat.lt_succ_self nchain⟩ = c ∧
              ∀ i : Fin nchain,
                chain i.castSucc ∈ Cminus ∧ chain i.succ ∈ Cminus ∧
                  ENNReal.ofReal (cOverlap * δ ^ (2 * (d : ℝ))) ≤
                    volume (GKEK.Internal.Wells.phaseProductCube (chain i.castSucc).1
                      (2 * (chain i.castSucc).2.1) (2 * (chain i.castSucc).2.2) ∩
                    GKEK.Internal.Wells.phaseProductCube (chain i.succ).1
                      (2 * (chain i.succ).2.1) (2 * (chain i.succ).2.2)) := by
      intro c hc
      obtain ⟨nchain, hlen, chain, hstart, hend, hmem, _hstartCube, hoverlap⟩ :=
        hchainMinus c hc
      refine ⟨nchain, ?_, chain, hstart, hend, ?_⟩
      · exact le_trans hlen (mul_le_mul_of_nonneg_right hC0ext (Real.rpow_nonneg hδ.le _))
      · intro i
        exact ⟨hmem i.castSucc, hmem i.succ, hoverlap i⟩
    have hchainPlus' : ∀ c ∈ Cplus,
        ∃ nchain : ℕ, nchain ≤ C0 * δ ^ (-(2 * (d : ℝ))) ∧
          ∃ chain : Fin (nchain + 1) → GKEK.Phase d × ℝ × ℝ,
            chain 0 = cplus ∧ chain ⟨nchain, Nat.lt_succ_self nchain⟩ = c ∧
              ∀ i : Fin nchain,
                chain i.castSucc ∈ Cplus ∧ chain i.succ ∈ Cplus ∧
                  ENNReal.ofReal (cOverlap * δ ^ (2 * (d : ℝ))) ≤
                    volume (GKEK.Internal.Wells.phaseProductCube (chain i.castSucc).1
                      (2 * (chain i.castSucc).2.1) (2 * (chain i.castSucc).2.2) ∩
                    GKEK.Internal.Wells.phaseProductCube (chain i.succ).1
                      (2 * (chain i.succ).2.1) (2 * (chain i.succ).2.2)) := by
      intro c hc
      obtain ⟨nchain, hlen, chain, hstart, hend, hmem, _hstartCube, hoverlap⟩ :=
        hchainPlus c hc
      refine ⟨nchain, ?_, chain, hstart, hend, ?_⟩
      · exact le_trans hlen (mul_le_mul_of_nonneg_right hC0ext (Real.rpow_nonneg hδ.le _))
      · intro i
        exact ⟨hmem i.castSucc, hmem i.succ, hoverlap i⟩
    have hbδ : bCube * δ ≤ rstar := by
      calc
        bCube * δ ≤ bCube * δCube := mul_le_mul_of_nonneg_left hδcube hbCube.le
        _ ≤ rstar := hbδCube
    obtain ⟨hUmeas, hUenergy⟩ := kineticCsUndoGibbsWeight U γ ε hγ hε qa qb hStanding
      A B lam hLevel hA hB hAB Hstar rstar bCube δ hbCube hTerminalPlacement.2
      (etaA ε) (etaB ε) hSource grad hEnergy hGradWeak hGradGibbs Cubes
      OqMinus OqPlus OpMinus OpPlus
      ⟨hOpenqMinus, hOpenqPlus, hOpenpMinus, hOpenpPlus⟩
      ⟨hδ, hbδ⟩ hCubeLow hAnchorLow Uδ hUnion
    have hChain := hChainEstimate δ ε hδ hδone hε hεle Cminus Cplus cminus cplus
      hAnchored hCardC0 hComparable hCover ⟨hAnchorCubeMinus, hAnchorCubePlus⟩ hLow
      hchainMinus' hchainPlus' grad ⟨hGradWeak, hGradGibbs⟩ hOne hZero
      ⟨hPoincareMinus, hPoincarePlus⟩
    have hUenergy' : ∫ x in Uδ, ‖grad x‖ ^ 2 ∂volume ≤
        (γ * ε)⁻¹ * Real.exp ((Hstar - bCube * δ) / ε) *
          ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A (etaA ε)) := by
      rw [hEnergy] at hUenergy
      exact hUenergy
    have hSqrtEnergy := Real.sqrt_le_sqrt hUenergy'
    calc
      _ ≤ Cprop * δ ^ (-(Nlocal + 3 * (d : ℝ))) *
          Real.sqrt (∫ x in Uδ, ‖grad x‖ ^ 2 ∂volume) := by
        simpa [Uδ] using hChain
      _ ≤ Cprop * δ ^ (-(Nlocal + 3 * (d : ℝ))) *
          Real.sqrt ((γ * ε)⁻¹ * Real.exp ((Hstar - bCube * δ) / ε) *
            ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A (etaA ε))) := by
        exact mul_le_mul_of_nonneg_left hSqrtEnergy (by positivity)
      _ = Cfinal * δ ^ (-Nfinal) * ε ^ (-(1 / 2 : ℝ)) *
          Real.exp ((Hstar - bCube * δ) / (2 * ε)) *
            Real.sqrt (ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A (etaA ε))) := by
        rw [kineticCsAccessSqrtFactor hγ hε (by positivity)]
        have hExpArg : ((Hstar - bCube * δ) / ε) / 2 =
            (Hstar - bCube * δ) / (2 * ε) := by
          field_simp [ne_of_gt hε]
        rw [hExpArg]
        simp [Cfinal, Nfinal]
        ring

end GKEK.Internal.Diffusive

end
