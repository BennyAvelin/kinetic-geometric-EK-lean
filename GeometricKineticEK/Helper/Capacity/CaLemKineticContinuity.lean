/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs
public import GeometricKineticEK.Frozen.Defs.IsTerminal
import GeometricKineticEK.Helper.Capacity.CaLemKineticRegularity
import GeometricKineticEK.Helper.Capacity.CaLemKineticWeakCapacity
import GeometricKineticEK.Helper.Capacity.CaTerminalEllipsoidLipschitz
import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence

/-! # Global continuity and exterior kinetic harmonicity of the equilibrium potential -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Laplacian

namespace GKEK.Internal.Capacity

private theorem kineticContinuityMkContinuousLeft {d : ℕ} (p : GKEK.Pos d) :
    Continuous (fun q : GKEK.Pos d => GKEK.Phase.mk q p) := by
  change Continuous (fun q : GKEK.Pos d => WithLp.toLp 2 (q, p))
  exact (WithLp.prod_continuous_toLp 2 (GKEK.Pos d) (GKEK.Pos d)).comp
    (continuous_id.prodMk continuous_const)

private theorem kineticContinuityMkContinuousRight {d : ℕ} (q : GKEK.Pos d) :
    Continuous (fun p : GKEK.Pos d => GKEK.Phase.mk q p) := by
  change Continuous (fun p : GKEK.Pos d => WithLp.toLp 2 (q, p))
  exact (WithLp.prod_continuous_toLp 2 (GKEK.Pos d) (GKEK.Pos d)).comp
    (continuous_const.prodMk continuous_id)

private theorem kineticContinuityMk_q_p {d : ℕ} (x : GKEK.Phase d) :
    GKEK.Phase.mk x.q x.p = x := by
  apply WithLp.ofLp_injective
  rfl

/-- The Gibbs test operator of a test vanishes off the support of the test: the three phase
derivatives it uses vanish near every point where the test vanishes identically. -/
private theorem kineticContinuityOperatorZeroOutside {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (φ : GKEK.Phase d → ℝ) (x : GKEK.Phase d) (hx : x ∉ tsupport φ) :
    GKEK.gibbsAdjointTestOperator direction U γ ε (fun z => φ z.2) (0, x) = 0 := by
  have hev : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  have hevQ : (fun q : GKEK.Pos d => φ (GKEK.Phase.mk q x.p)) =ᶠ[𝓝 x.q] fun _ => 0 := by
    have hc := (kineticContinuityMkContinuousLeft (d := d) x.p).tendsto x.q
    rw [kineticContinuityMk_q_p] at hc
    exact hc.eventually hev
  have hevP : (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) =ᶠ[𝓝 x.p] fun _ => 0 := by
    have hc := (kineticContinuityMkContinuousRight (d := d) x.q).tendsto x.p
    rw [kineticContinuityMk_q_p] at hc
    exact hc.eventually hev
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
  cases direction <;> simp [GKEK.gibbsAdjointTestOperator, GKEK.generator, GKEK.adjOp, hq0, hp0,
    hl0]


/-- The Gibbs pairing of a function against a test supported in `D` can be computed over all of
phase space. -/
private theorem kineticContinuityPairing_univ {d : ℕ} (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (D : Set (GKEK.Phase d)) (u φ : GKEK.Phase d → ℝ) (hφ : tsupport φ ⊆ D) :
    GKEK.GibbsWeightedPhaseTestPairing .forward D U γ ε u φ =
      GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε u φ := by
  unfold GKEK.GibbsWeightedPhaseTestPairing
  symm
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (Set.subset_univ D)
  intro x hx
  have hxφ : x ∉ tsupport φ := fun h => hx.2 (hφ h)
  rw [kineticContinuityOperatorZeroOutside .forward U γ ε φ x hxφ]
  simp

/-- The source pairing of the two boundary measures vanishes against a test supported outside
`A ∪ B`. -/
private theorem kineticContinuitySourcePairingZero {d : ℕ} (A B : Set (GKEK.Phase d))
    (hAc : IsClosed A) (hBc : IsClosed B) (μA μB : Measure (GKEK.Phase d))
    (hμA : μA (frontier A)ᶜ = 0) (hμB : μB (frontier B)ᶜ = 0) (φ : GKEK.Phase d → ℝ)
    (hφ : tsupport φ ⊆ (A ∪ B)ᶜ) :
    ∫ x, φ x ∂μA - ∫ x, φ x ∂μB = 0 := by
  have hz : ∀ x, x ∈ A ∪ B → φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hφ h hx
  have hA : ∫ x, φ x ∂μA = 0 := by
    apply integral_eq_zero_of_ae
    have : ∀ᵐ x ∂μA, x ∈ frontier A := measure_eq_zero_iff_ae_notMem.mp hμA |>.mono fun x hx =>
      not_not.mp hx
    filter_upwards [this] with x hx
    exact hz x (Or.inl (hAc.frontier_subset hx))
  have hB : ∫ x, φ x ∂μB = 0 := by
    apply integral_eq_zero_of_ae
    have : ∀ᵐ x ∂μB, x ∈ frontier B := measure_eq_zero_iff_ae_notMem.mp hμB |>.mono fun x hx =>
      not_not.mp hx
    filter_upwards [this] with x hx
    exact hz x (Or.inr (hBc.frontier_subset hx))
  rw [hA, hB, sub_zero]

/-- Zero weighted pairing against all tests supported in an open set gives the ordinary homogeneous
equation there, by item (item:weighted-tests-equivalence). -/
private theorem kineticContinuityHomogeneous {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (D : Set (GKEK.Phase d))
    (hD : IsOpen D) (h : GKEK.Phase d → ℝ) (hh : LocallyIntegrableOn h D volume)
    (hpair : ∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ D →
      GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε h φ = 0) :
    GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε h (fun _ => 0) := by
  let σ0 : GKEK.SignedRadonMeasureOn D :=
    ⟨0, 0, inferInstance, inferInstance, Measure.MutuallySingular.zero_right⟩
  have hgibbs : GKEK.GibbsWeightedDistributionEquationOn .forward D U γ ε h σ0 := by
    refine ⟨hD, hh, fun φ hφ hs => ?_⟩
    rw [kineticContinuityPairing_univ U γ ε D h φ hs, hpair φ hφ hs]
    simp [GKEK.signedRadonPairing, σ0]
  have hord := (((GKEK.Internal.Cauchy.weightedTestsEquivalence U γ ε hγ hε).1 .forward D hD
    (hUlip.locallyLipschitzOn) h hh σ0).1).mp hgibbs
  refine ⟨hD, hh, locallyIntegrableOn_const 0, fun φ hφ hs => ?_⟩
  have h2 := hord.2.2 φ hφ hs
  simpa [GKEK.OrdinaryPhaseTestPairing, GKEK.OrdinaryPhaseSourcePairing,
    GKEK.signedRadonPairing, σ0] using h2


/-- Local Hölder continuity on compact subsets of an open set gives continuity at its points. -/
private theorem kineticContinuityContinuousAtOfHolder {d : ℕ} (D : Set (GKEK.Phase d))
    (hD : IsOpen D) (h : GKEK.Phase d → ℝ)
    (hholder : ∀ K, IsCompact K → K ⊆ D →
      ∃ C α : ℝ, 0 < α ∧ ∀ x y, x ∈ K → y ∈ K → |h x - h y| ≤ C * dist x y ^ α)
    (z : GKEK.Phase d) (hz : z ∈ D) : ContinuousAt h z := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hD z hz
  let K : Set (GKEK.Phase d) := Metric.closedBall z (r / 2)
  have hKc : IsCompact K := isCompact_closedBall z (r / 2)
  have hKD : K ⊆ D := fun x hx =>
    hball (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by linarith))
  have hKn : K ∈ 𝓝 z := Metric.closedBall_mem_nhds z (by linarith)
  obtain ⟨C, α, hα, hC⟩ := hholder K hKc hKD
  have hzK : z ∈ K := Metric.mem_closedBall_self (by linarith)
  have hcw : ContinuousWithinAt h K z := by
    rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
    have hg : Tendsto (fun x : GKEK.Phase d => C * dist x z ^ α) (𝓝[K] z) (𝓝 0) := by
      have hcont : Continuous (fun x : GKEK.Phase d => C * dist x z ^ α) :=
        continuous_const.mul ((continuous_id.dist continuous_const).rpow_const
          fun _ => Or.inr hα.le)
      have := hcont.tendsto z
      simp only [dist_self, Real.zero_rpow hα.ne', mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hg
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Real.dist_eq]
    exact hC x z hx hzK
  exact hcw.continuousAt hKn


/-- A function equal to `c` on the interior of a set and tending to `c` at its frontier is
continuous at every point of the set. -/
private theorem kineticContinuityContinuousAtTerminal {d : ℕ} (T : Set (GKEK.Phase d))
    (c : ℝ) (h : GKEK.Phase d → ℝ) (hint : ∀ x ∈ interior T, h x = c)
    (hfront : ∀ z ∈ frontier T, h z = c ∧ Tendsto h (𝓝 z) (𝓝 c))
    (z : GKEK.Phase d) (hz : z ∈ T) : ContinuousAt h z := by
  by_cases hzi : z ∈ interior T
  · have hev : (fun _ : GKEK.Phase d => c) =ᶠ[𝓝 z] h :=
      Filter.eventuallyEq_of_mem (isOpen_interior.mem_nhds hzi) fun x hx => (hint x hx).symm
    exact (continuousAt_const).congr hev
  · have hzf : z ∈ frontier T := ⟨subset_closure hz, hzi⟩
    obtain ⟨h1, h2⟩ := hfront z hzf
    rw [ContinuousAt, h1]
    exact h2

/-- **Lemma (ca:lem:kinetic-continuity)**. For the disjoint tilted-ellipsoid terminals `A`, `B`, the
bounded continuous finite-rate stationary family `hk` of Lemma (ca:lem:kinetic-weak-capacity) has
the pointwise hard limit `h`, which is `[0,1]`-valued, continuous on all of phase space, locally
Hölder continuous on compact sets outside `A ∪ B`, and a distributional solution of `L_ε h = 0` on
`(A ∪ B)ᶜ`. -/
theorem kineticContinuity {d : ℕ} (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (qa qb : GKEK.Pos d) (lam : ℝ)
    (A B : Set (GKEK.Phase d)) (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B) (hqab : qa ≠ qb) (hdisj : Disjoint A B) :
    ∃ (hk : {r : ℝ // 0 < r} → {f : C(GKEK.Phase d, ℝ) // ∀ x, 0 ≤ f x ∧ f x ≤ 1})
      (h : GKEK.Phase d → ℝ),
      (∀ x, Tendsto (fun k => (hk k).1 x) atTop (𝓝 (h x))) ∧
      (∀ k, GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε (hk k).1
        (fun x => k.1 * A.indicator (fun _ => (1:ℝ)) x -
          k.1 * (interior A ∪ interior B).indicator (fun _ => (1:ℝ)) x * (hk k).1 x)) ∧
      (∀ x, 0 ≤ h x ∧ h x ≤ 1) ∧ Continuous h ∧
      (∀ K, IsCompact K → K ⊆ (A ∪ B)ᶜ →
        ∃ C α : ℝ, 0 < α ∧ ∀ x y, x ∈ K → y ∈ K → |h x - h y| ≤ C * dist x y ^ α) ∧
      GKEK.WeakNegativeGeneratorEquationOn .forward (A ∪ B)ᶜ U γ ε h (fun _ => 0) := by
  classical
  have _ := hqab
  have hAcl : IsBoundedLipschitzDomainClosure A := by
    obtain ⟨⟨θ, r, hθ, hr, hAeq⟩, -⟩ := hA
    rw [hAeq]
    exact tiltedEllipsoidDomainClosure hd qa θ r hθ hr
  have hBcl : IsBoundedLipschitzDomainClosure B := by
    obtain ⟨⟨θ, r, hθ, hr, hBeq⟩, -⟩ := hB
    rw [hBeq]
    exact tiltedEllipsoidDomainClosure hd qb θ r hθ hr
  have hAc : IsClosed A := by
    obtain ⟨Ω, -, hΩ⟩ := hAcl
    rw [hΩ]
    exact isClosed_closure
  have hBc : IsClosed B := by
    obtain ⟨Ω, -, hΩ⟩ := hBcl
    rw [hΩ]
    exact isClosed_closure
  let A' : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D} := ⟨A, hAcl⟩
  let B' : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D} := ⟨B, hBcl⟩
  obtain ⟨hk, hkStar, Gk, GStarK, hstat, hgrad, -, -, -, ⟨Cε, hCε0, hen⟩, -, u, uStar, -, -, -,
    h, hStar, ARef, BRef, -, -, hkRef, hRef, uRef, -, -, -, -, -, -, -, hpt, hL2, hL2Star,
    hrange, ⟨G, GStar, hG, -, -, -⟩, hAint, hBint, -, -, hholder, μA, μB, ηA, ηB, hfinA, hfinB,
    hfinηA, hfinηB, -, -, -, -, -, -, -, -, hfrontA, hfrontB, -, -, hC2F, -, -, -, -, -⟩ :=
    kineticWeakCapacity hd U hUlip hU0 hUconf γ ε hγ hε A' B' hdisj
  -- boundary regularity of the hard limit
  have henergy : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : {r : ℝ // 0 < r}, 0 < k.1 →
      k.1 * (∫ x in A, (1 - (hk k).1 x) ^ 2 ∂GKEK.gibbs U ε) +
        k.1 * (∫ x in B, ((hk k).1 x) ^ 2 ∂GKEK.gibbs U ε) ≤ C := by
    refine ⟨Cε, hCε0, fun k _ => ?_⟩
    have hE : 0 ≤ GKEK.kineticEnergy U γ ε (Gk k) :=
      mul_nonneg (mul_nonneg hγ.le hε.le) (integral_nonneg fun _ => by positivity)
    have := (hen k).1
    change GKEK.kineticEnergy U γ ε (Gk k) +
      k.1 * (∫ x in A, (1 - (hk k).1 x) ^ 2 ∂GKEK.gibbs U ε) +
        k.1 * (∫ x in B, ((hk k).1 x) ^ 2 ∂GKEK.gibbs U ε) ≤ Cε at this
    linarith
  obtain ⟨-, hfrontAreg, hfrontBreg⟩ := kineticRegularity hd U hUlip hU0 hUconf γ ε hγ hε qa qb
    lam A' B' hA hB hdisj (fun k => (hk k).1) (fun k => (hstat k).1)
    (fun k x => (hk k).2 x) henergy h (fun x => (hpt x).1) hL2
  -- global continuity
  have hOpen : IsOpen (A ∪ B)ᶜ := (hAc.union hBc).isOpen_compl
  have hholder' : ∀ K, IsCompact K → K ⊆ (A ∪ B)ᶜ →
      ∃ C α : ℝ, 0 < α ∧ ∀ x y, x ∈ K → y ∈ K → |h x - h y| ≤ C * dist x y ^ α := by
    intro K hK hKD
    obtain ⟨C, α, hα, h1, -⟩ := hholder K hK hKD
    exact ⟨C, α, hα, h1⟩
  have hcont : Continuous h := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    by_cases hzA : z ∈ A
    · exact kineticContinuityContinuousAtTerminal A 1 h hAint hfrontAreg z hzA
    by_cases hzB : z ∈ B
    · exact kineticContinuityContinuousAtTerminal B 0 h hBint hfrontBreg z hzB
    exact kineticContinuityContinuousAtOfHolder _ hOpen h hholder' z
      (fun hz => hz.elim hzA hzB)
  -- exterior harmonicity
  have hharm : GKEK.WeakNegativeGeneratorEquationOn .forward (A ∪ B)ᶜ U γ ε h (fun _ => 0) := by
    refine kineticContinuityHomogeneous U hUlip γ ε hγ hε _ hOpen h
      (hcont.locallyIntegrable.locallyIntegrableOn _) fun φ hφ hs => ?_
    rw [hC2F φ ⟨hφ.1.of_le (by norm_num), hφ.2⟩]
    exact kineticContinuitySourcePairingZero A B hAc hBc μA μB hfrontA hfrontB φ hs
  exact ⟨hk, h, fun x => (hpt x).1, fun k => (hstat k).1,
    fun x => ⟨(hrange x).1, (hrange x).2.1⟩, hcont, hholder', hharm⟩

end GKEK.Internal.Capacity

end
