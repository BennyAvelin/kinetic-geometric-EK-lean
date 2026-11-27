/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleMollifiedChain.CompactSlices
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleMollifiedChain.KernelJets
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.PhaseInterior
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquationLocalPhaseAdjoint.PotentialExtension
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MollifierSupport

import TauCeti.Analysis.Calculus.Gradient

/-!
# Compactly supported kernels for the local mollified chain rule
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Laplacian
open scoped Pointwise

namespace GKEK.Internal.Cauchy

private theorem localChainStationaryDerivativesCongr {d : ℕ}
    (f g : Phase d → ℝ) (x : Phase d) (hf : ContDiffAt ℝ 2 f x)
    (heq : f =ᶠ[𝓝 x] g) :
    gradQ (fun z => f z.2) (0, x) = gradQ (fun z => g z.2) (0, x) ∧
      gradP (fun z => f z.2) (0, x) = gradP (fun z => g z.2) (0, x) ∧
      lapP (fun z => f z.2) (0, x) = lapP (fun z => g z.2) (0, x) := by
  have _hg : ContDiffAt ℝ 2 g x := hf.congr_of_eventuallyEq heq.symm
  have hcenter : Phase.mk x.q x.p = x := by
    apply WithLp.ofLp_injective
    rfl
  have hmapQ : Tendsto (fun q : Pos d => Phase.mk q x.p) (𝓝 x.q) (𝓝 x) := by
    rw [← hcenter]
    have hcont : Continuous (fun q : Pos d => Phase.mk q x.p) := by
      change Continuous (fun q : Pos d => WithLp.toLp 2 (q, x.p))
      exact (WithLp.prod_continuous_toLp 2 (Pos d) (Pos d)).comp
        (continuous_id.prodMk continuous_const)
    exact hcont.continuousAt.tendsto
  have hmapP : Tendsto (fun p : Pos d => Phase.mk x.q p) (𝓝 x.p) (𝓝 x) := by
    rw [← hcenter]
    have hcont : Continuous (fun p : Pos d => Phase.mk x.q p) := by
      change Continuous (fun p : Pos d => WithLp.toLp 2 (x.q, p))
      exact (WithLp.prod_continuous_toLp 2 (Pos d) (Pos d)).comp
        (continuous_const.prodMk continuous_id)
    exact hcont.continuousAt.tendsto
  have hq : (fun q : Pos d => f (Phase.mk q x.p)) =ᶠ[𝓝 x.q]
      fun q => g (Phase.mk q x.p) := heq.comp_tendsto hmapQ
  have hp : (fun p : Pos d => f (Phase.mk x.q p)) =ᶠ[𝓝 x.p]
      fun p => g (Phase.mk x.q p) := heq.comp_tendsto hmapP
  constructor
  · change gradient (fun q : Pos d => f (Phase.mk q x.p)) x.q =
      gradient (fun q : Pos d => g (Phase.mk q x.p)) x.q
    exact hq.gradient_eq
  constructor
  · change gradient (fun p : Pos d => f (Phase.mk x.q p)) x.p =
      gradient (fun p : Pos d => g (Phase.mk x.q p)) x.p
    exact hp.gradient_eq
  · change Δ (fun p : Pos d => f (Phase.mk x.q p)) x.p =
      Δ (fun p : Pos d => g (Phase.mk x.q p)) x.p
    exact (InnerProductSpace.laplacian_congr_nhds hp).eq_of_nhds

private theorem localChainPhaseAdjointSupport {d : ℕ} (U : Pos d → ℝ)
    (γ ε : ℝ) (direction : GKEK.KineticOperatorDirection) (a : Phase d → ℝ)
    (ha : GKEK.IsPhaseTest a) :
    Function.support (GKEK.phaseLebesgueAdjointFor direction U γ ε a) ⊆ tsupport a := by
  intro x hx
  by_contra hxt
  have hlocal : a =ᶠ[𝓝 x] fun _ : Phase d => 0 :=
    notMem_tsupport_iff_eventuallyEq.mp hxt
  obtain ⟨hq, hp, hlap⟩ := localChainStationaryDerivativesCongr a
    (fun _ : Phase d => 0) x (ha.1.contDiffAt.of_le (by norm_num)) hlocal
  have ha0 : a x = 0 := hlocal.self_of_nhds
  have hzero : GKEK.phaseLebesgueAdjointFor direction U γ ε a x = 0 := by
    change GKEK.spatialLebesgueAdjointFor direction U γ ε a x = 0
    cases direction with
    | forward =>
        simp only [GKEK.spatialLebesgueAdjointFor, GKEK.spatialLebesgueAdjoint]
        rw [hq, hp, hlap]
        simp [GKEK.gradQ, GKEK.gradP, GKEK.lapP, ha0]
    | adjoint =>
        simp only [GKEK.spatialLebesgueAdjointFor, GKEK.spatialLebesgueAdjointOfAdjOp]
        rw [hq, hp, hlap]
        simp [GKEK.gradQ, GKEK.gradP, GKEK.lapP, ha0]
  exact (Function.mem_support.mp hx) hzero

private theorem localChainNormBoundOnCompact {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] (K : Set X) (hK : IsCompact K) (f : X → E)
    (hf : Continuous f) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x ∈ K, ‖f x‖ ≤ c := by
  by_cases hne : K.Nonempty
  · obtain ⟨b, hb⟩ := hK.bddAbove_image (f := fun x => ‖f x‖) hf.norm.continuousOn
    refine ⟨max b 0, le_max_right _ _, ?_⟩
    intro x hx
    have hmem : ‖f x‖ ∈ (fun y => ‖f y‖) '' K := ⟨x, hx, rfl⟩
    exact (hb hmem).trans (le_max_left _ _)
  · refine ⟨0, le_rfl, ?_⟩
    intro x hx
    exact (hne ⟨x, hx⟩).elim

private theorem localChainTranslatedMollifierSupport {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (x : Phase d) :
    tsupport (fun y : Phase d => phaseMollifier φ δ (x - y)) ⊆
      Metric.closedBall x δ.1 := by
  have htest := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hpre : tsupport (fun y : Phase d => phaseMollifier φ δ (x - y)) ⊆
      (fun y : Phase d => x - y) ⁻¹' tsupport (phaseMollifier φ δ) := by
    have hm : Continuous (fun y : Phase d => x - y) := continuous_const.sub continuous_id
    exact tsupport_comp_subset_preimage (phaseMollifier φ δ) hm
  intro y hy
  have hy' := htest.2.1 (hpre hy)
  rw [Metric.mem_closedBall]
  simpa [dist_eq_norm, norm_sub_rev] using (Metric.mem_closedBall.mp hy')

/-- The mollified chain step in the proof of Lemma (ca:lem:local-chain-rule); compactly supported
smooth cutoffs of the spatial mollifications have integrable time slices and time-integrable spatial
jet majorants (proof support for). -/
theorem localChainCutoffMollifiedKernels {d : ℕ} (U : Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (direction : GKEK.KineticOperatorDirection)
    (I : Set ℝ) (D : Set (Phase d)) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (GKEK.projQ D) U)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (u s : ℝ × Phase d → ℝ)
    (hu : LocallyMemLpOn (volume.prod volume) (I ×ˢ D) u)
    (hs : LocallyMemLpOn (volume.prod volume) (I ×ˢ D) s)
    (α : ℝ → ℝ) (χ : Phase d → ℝ) (hα : ContDiff ℝ ∞ α)
    (hαc : HasCompactSupport α) (hαI : tsupport α ⊆ I)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχD : tsupport χ ⊆ phaseδInterior D δ.1) :
    ∃ A B : ℝ × Phase d → ℝ,
      Measurable A ∧ Measurable B ∧
      (∀ t, ContDiff ℝ ∞ (fun x => A (t, x)) ∧
        ContDiff ℝ ∞ (fun x => B (t, x))) ∧
      (∀ t ∉ tsupport α, ∀ x, A (t, x) = 0 ∧ B (t, x) = 0) ∧
      (∀ x, Integrable (fun t => A (t, x)) volume) ∧
      (∀ n k : ℕ, ∃ M : ℝ → ℝ, Integrable M volume ∧ MemLp M 2 volume ∧
        ∀ᵐ t ∂volume, ∀ x ∈ Metric.closedBall (0 : Phase d) (n : ℝ),
          ‖iteratedFDeriv ℝ k (fun y : Phase d => B (t, y)) x‖ ≤ M t) ∧
      (∀ᵐ t ∂volume, ∀ x,
        A (t, x) = α t * χ x * spacetimePhaseMollify φ δ u t x ∧
        B (t, x) = χ x * (deriv α t * spacetimePhaseMollify φ δ u t x +
          α t * (spacetimePhaseMollify φ δ s t x +
            ∫ y, u (t, y) * phaseLebesgueAdjointFor direction U γ ε
              (fun y₀ => phaseMollifier φ δ (x - y₀)) y ∂volume))) := by
  classical
  let T : Set ℝ := tsupport α
  let X : Set (Phase d) := tsupport χ
  let P : Set (Phase d) := X + Metric.closedBall (0 : Phase d) δ.1
  have hT : IsCompact T := by exact hαc
  have hX : IsCompact X := by exact hχc
  have hGeom := phaseδInterior_geometry D hD δ
  have hP : IsCompact P := hX.add (isCompact_closedBall (0 : Phase d) δ.1)
  have hPD : P ⊆ D := (hGeom.2.2 X hX hχD).2
  have hTP : IsCompact (T ×ˢ P) := hT.prod hP
  have hTPD : T ×ˢ P ⊆ I ×ˢ D := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact ⟨hαI ht, hPD hx⟩
  have huTP : MemLp u 2 (volume.restrict (T ×ˢ P)) := hu (T ×ˢ P) hTP hTPD
  have hsTP : MemLp s 2 (volume.restrict (T ×ˢ P)) := hs (T ×ˢ P) hTP hTPD
  obtain ⟨f, g, hfmeas, hgmeas, hfsupp, hgsupp, hfg, hsections, hmajor⟩ :=
    localChainCompactInputSlices T P hT hP u s huTP hsTP
  obtain ⟨M₀, hM₀meas, hM₀nonneg, hM₀int, hM₀lp, hM₀bound⟩ := hmajor
  obtain ⟨V, hVLip, hUV⟩ := exists_locallyLipschitz_eventuallyEq_on_phaseCompact
    U D P hD hP hPD hUloc
  let A₀ : ℝ × Phase d → ℝ := fun z => spacetimePhaseMollify φ δ f z.1 z.2
  let H₀ : ℝ × Phase d → ℝ := fun z => spacetimePhaseMollify φ δ g z.1 z.2 +
    ∫ y, f (z.1, y) * phaseLebesgueAdjointFor direction V γ ε
      (fun y₀ => phaseMollifier φ δ (z.2 - y₀)) y ∂volume
  have hKernels := localChainAdjointKernelJets V γ ε hγ hε hVLip direction φ hφ δ P hP
    f g hfmeas hgmeas (fun t => by
      intro y hy
      have hy' : f (t, y) ≠ 0 := Function.mem_support.mp hy
      exact (hfsupp (Function.mem_support.mpr hy')).2) (fun t => by
      intro y hy
      have hy' : g (t, y) ≠ 0 := Function.mem_support.mp hy
      exact (hgsupp (Function.mem_support.mpr hy')).2)
      (fun t => (hsections t).1) (fun t => (hsections t).2)
  change Measurable A₀ ∧ Measurable H₀ ∧
      (∀ t, ContDiff ℝ ∞ (fun x => A₀ (t, x)) ∧
        ContDiff ℝ ∞ (fun x => H₀ (t, x))) ∧
      ∀ (C : Set (Phase d)), IsCompact C → ∀ k : ℕ, ∃ c : ℝ, 0 ≤ c ∧
        ∀ t, ∀ x ∈ C,
          ‖iteratedFDeriv ℝ k (fun y => A₀ (t, y)) x‖ +
              ‖iteratedFDeriv ℝ k (fun y => H₀ (t, y)) x‖ ≤
            c * ((∫ y, ‖f (t, y)‖ ∂volume) + (∫ y, ‖g (t, y)‖ ∂volume)) at hKernels
  rcases hKernels with ⟨hA₀meas, hH₀meas, hKernelsSmooth, hKernelsBound⟩
  let A : ℝ × Phase d → ℝ := fun z => α z.1 * χ z.2 * A₀ z
  let B : ℝ × Phase d → ℝ := fun z => χ z.2 *
    (deriv α z.1 * A₀ z + α z.1 * H₀ z)
  have hαDcont : Continuous (deriv α) := hα.continuous_deriv (by simp)
  have hαbound : ∃ cα : ℝ, 0 ≤ cα ∧ ∀ t, ‖α t‖ ≤ cα := by
    obtain ⟨c, hc, hbound⟩ := localChainNormBoundOnCompact T hT α hα.continuous
    refine ⟨c, hc, ?_⟩
    intro t
    by_cases ht : t ∈ T
    · exact hbound t ht
    · have hzero : α t = 0 := by
        have hevent := notMem_tsupport_iff_eventuallyEq.mp (show t ∉ tsupport α from ht)
        exact hevent.self_of_nhds
      simp [hzero, hc]
  have hαDbound : ∃ cD : ℝ, 0 ≤ cD ∧ ∀ t, ‖deriv α t‖ ≤ cD := by
    obtain ⟨c, hc, hbound⟩ := localChainNormBoundOnCompact T hT (deriv α) hαDcont
    refine ⟨c, hc, ?_⟩
    intro t
    by_cases ht : t ∈ T
    · exact hbound t ht
    · rw [deriv_of_notMem_tsupport (show t ∉ tsupport α from ht)]
      simpa using hc
  rcases hαbound with ⟨cα, hcα, hαbound⟩
  rcases hαDbound with ⟨cD, hcD, hαDbound⟩
  have hAmeas : Measurable A := by
    dsimp [A]
    exact ((hα.continuous.measurable.comp measurable_fst).mul
      (hχ.continuous.measurable.comp measurable_snd)).mul hA₀meas
  have hBmeas : Measurable B := by
    dsimp [B]
    exact (hχ.continuous.measurable.comp measurable_snd).mul
      ((hαDcont.measurable.comp measurable_fst).mul hA₀meas |>.add
        ((hα.continuous.measurable.comp measurable_fst).mul hH₀meas))
  have hSmooth (t : ℝ) :
      ContDiff ℝ ∞ (fun x : Phase d => A (t, x)) ∧
        ContDiff ℝ ∞ (fun x : Phase d => B (t, x)) := by
    have hraw := hKernelsSmooth t
    constructor
    · simpa [A, A₀, mul_assoc] using
        (ContDiff.const_smul (α t) (hχ.mul hraw.1))
    · simpa [B, A₀, H₀, mul_assoc] using
        hχ.mul ((ContDiff.const_smul (deriv α t) hraw.1).add
          (ContDiff.const_smul (α t) hraw.2))
  have hαoutside (t : ℝ) (ht : t ∉ T) : α t = 0 := by
    have hevent := notMem_tsupport_iff_eventuallyEq.mp (show t ∉ tsupport α from ht)
    exact hevent.self_of_nhds
  have hαDout (t : ℝ) (ht : t ∉ T) : deriv α t = 0 :=
    deriv_of_notMem_tsupport (show t ∉ tsupport α from ht)
  have houtside : ∀ t ∉ tsupport α, ∀ x, A (t, x) = 0 ∧ B (t, x) = 0 := by
    intro t ht x
    have htT : t ∉ T := by simpa [T] using ht
    simp [A, B, hαoutside t htT, hαDout t htT]
  have hXmeas : MeasurableSet X := hX.measurableSet
  have hPmeas : MeasurableSet P := hP.measurableSet
  have hfgVolume : ∀ᵐ t ∂volume, t ∈ T →
      ∀ᵐ y ∂(volume.restrict P),
        f (t, y) = u (t, y) ∧ g (t, y) = s (t, y) := by
    simpa only [ae_restrict_iff' hT.measurableSet] using hfg
  have hRaw : ∀ᵐ t ∂volume, ∀ x,
      A (t, x) = α t * χ x * spacetimePhaseMollify φ δ u t x ∧
        B (t, x) = χ x * (deriv α t * spacetimePhaseMollify φ δ u t x +
          α t * (spacetimePhaseMollify φ δ s t x +
            ∫ y, u (t, y) * phaseLebesgueAdjointFor direction U γ ε
              (fun y₀ => phaseMollifier φ δ (x - y₀)) y ∂volume)) := by
    filter_upwards [hfgVolume] with t ht
    intro x
    by_cases htT : t ∈ T
    · have hfgP := ht htT
      by_cases hχx : χ x = 0
      · simp [A, B, hχx]
      · have hxX : x ∈ X := subset_tsupport χ (Function.mem_support.mpr hχx)
        have hκTest := (phaseMollifier_isPhaseTest_and_support φ hφ δ).1
        have haSmooth : ContDiff ℝ ∞
            (fun y : Phase d => phaseMollifier φ δ (x - y)) :=
          hκTest.1.comp (by fun_prop)
        have haSupport : tsupport (fun y : Phase d => phaseMollifier φ δ (x - y)) ⊆
            Metric.closedBall x δ.1 := localChainTranslatedMollifierSupport φ hφ δ x
        have haCompact : IsCompact
            (tsupport (fun y : Phase d => phaseMollifier φ δ (x - y))) :=
          (isCompact_closedBall x δ.1).of_isClosed_subset (isClosed_tsupport _)
            haSupport
        have haTest : GKEK.IsPhaseTest (fun y : Phase d => phaseMollifier φ δ (x - y)) :=
          ⟨haSmooth, haCompact⟩
        have hAdjSupport := localChainPhaseAdjointSupport U γ ε direction
          (fun y : Phase d => phaseMollifier φ δ (x - y)) haTest
        have hthick : ({x} : Set (Phase d)) + Metric.closedBall (0 : Phase d) δ.1 ⊆ P := by
          intro y hy
          rcases Set.mem_add.mp hy with ⟨x', hx', w, hw, rfl⟩
          have hx'eq : x' = x := Set.mem_singleton_iff.mp hx'
          subst x'
          exact Set.mem_add.mpr ⟨x, hxX, w, hw, rfl⟩
        have hkernelZero (y : Phase d) (hy : y ∉ P) :
            phaseMollifier φ δ (x - y) = 0 := by
          by_contra hne
          have hts : x - y ∈ tsupport (phaseMollifier φ δ) :=
            subset_tsupport _ (Function.mem_support.mpr hne)
          have hball := (phaseMollifier_isPhaseTest_and_support φ hφ δ).2.1 hts
          have hyball : y ∈ Metric.closedBall x δ.1 := by
            rw [Metric.mem_closedBall]
            simpa [dist_eq_norm, norm_sub_rev] using (Metric.mem_closedBall.mp hball)
          have hyadd : y ∈ ({x} : Set (Phase d)) + Metric.closedBall 0 δ.1 := by
            apply Set.mem_add.mpr
            refine ⟨x, by simp, y - x, ?_, ?_⟩
            · rw [Metric.mem_closedBall]
              simpa [dist_eq_norm, norm_sub_rev] using (Metric.mem_closedBall.mp hyball)
            · abel
          exact hy (hthick hyadd)
        have hadjZero (y : Phase d) (hy : y ∉ P) :
            phaseLebesgueAdjointFor direction U γ ε
              (fun y₀ => phaseMollifier φ δ (x - y₀)) y = 0 := by
          by_contra hne
          have hsup := hAdjSupport
            (Function.mem_support.mpr hne)
          have hpre : tsupport
              (fun y₀ : Phase d => phaseMollifier φ δ (x - y₀)) ⊆
                (fun y₀ : Phase d => x - y₀) ⁻¹' tsupport (phaseMollifier φ δ) := by
            have hm : Continuous (fun y₀ : Phase d => x - y₀) :=
              continuous_const.sub continuous_id
            exact tsupport_comp_subset_preimage (phaseMollifier φ δ) hm
          have hball := (phaseMollifier_isPhaseTest_and_support φ hφ δ).2.1 (hpre hsup)
          have hyball : y ∈ Metric.closedBall x δ.1 := by
            rw [Metric.mem_closedBall]
            simpa [dist_eq_norm, norm_sub_rev] using (Metric.mem_closedBall.mp hball)
          have hyadd : y ∈ ({x} : Set (Phase d)) + Metric.closedBall 0 δ.1 := by
            apply Set.mem_add.mpr
            refine ⟨x, by simp, y - x, ?_, ?_⟩
            · rw [Metric.mem_closedBall]
              simpa [dist_eq_norm, norm_sub_rev] using (Metric.mem_closedBall.mp hyball)
            · abel
          exact hy (hthick hyadd)
        have hAconv : A₀ (t, x) = spacetimePhaseMollify φ δ u t x := by
          dsimp [A₀, spacetimePhaseMollify, phaseMollify]
          apply integral_congr_ae
          have hfgPvol : ∀ᵐ y ∂volume, y ∈ P →
              f (t, y) = u (t, y) ∧ g (t, y) = s (t, y) :=
            (ae_restrict_iff' hPmeas).mp hfgP
          filter_upwards [hfgPvol] with y hyEq
          by_cases hyP' : y ∈ P
          · exact congrArg (fun r => r * phaseMollifier φ δ (x - y)) (hyEq hyP').1
          · have hf0 : f (t, y) = 0 := by
              by_contra hne
              exact hyP' (hfsupp (Function.mem_support.mpr hne) |>.2)
            simp [hf0, hkernelZero y hyP']
        have hHconv : spacetimePhaseMollify φ δ g t x =
            spacetimePhaseMollify φ δ s t x := by
          dsimp [spacetimePhaseMollify, phaseMollify]
          apply integral_congr_ae
          have hfgPvol : ∀ᵐ y ∂volume, y ∈ P →
              f (t, y) = u (t, y) ∧ g (t, y) = s (t, y) :=
            (ae_restrict_iff' hPmeas).mp hfgP
          filter_upwards [hfgPvol] with y hyEq
          by_cases hyP' : y ∈ P
          · exact congrArg (fun r => r * phaseMollifier φ δ (x - y)) (hyEq hyP').2
          · have hg0 : g (t, y) = 0 := by
              by_contra hne
              exact hyP' (hgsupp (Function.mem_support.mpr hne) |>.2)
            simp [hg0, hkernelZero y hyP']
        have hHadJ : (∫ y, f (t, y) *
              phaseLebesgueAdjointFor direction V γ ε
                (fun y₀ => phaseMollifier φ δ (x - y₀)) y ∂volume) =
            ∫ y, u (t, y) * phaseLebesgueAdjointFor direction U γ ε
                (fun y₀ => phaseMollifier φ δ (x - y₀)) y ∂volume := by
          apply integral_congr_ae
          have hfgPvol : ∀ᵐ y ∂volume, y ∈ P →
              f (t, y) = u (t, y) ∧ g (t, y) = s (t, y) :=
            (ae_restrict_iff' hPmeas).mp hfgP
          filter_upwards [hfgPvol] with y hyEq
          by_cases hyP' : y ∈ P
          · have hgrad : gradient U y.q = gradient V y.q := (hUV y hyP').gradient_eq
            have hAdjEq : phaseLebesgueAdjointFor direction U γ ε
                (fun y₀ => phaseMollifier φ δ (x - y₀)) y =
              phaseLebesgueAdjointFor direction V γ ε
                (fun y₀ => phaseMollifier φ δ (x - y₀)) y := by
              cases direction <;>
                simp [phaseLebesgueAdjointFor, spatialLebesgueAdjointFor,
                  spatialLebesgueAdjoint, spatialLebesgueAdjointOfAdjOp, hgrad]
            rw [(hyEq hyP').1, hAdjEq]
          · have hf0 : f (t, y) = 0 := by
              by_contra hne
              exact hyP' (hfsupp (Function.mem_support.mpr hne) |>.2)
            simp [hf0, hadjZero y hyP']
        have hAeq : A (t, x) = α t * χ x * spacetimePhaseMollify φ δ u t x := by
          simp [A, hAconv]
        have hHeq : H₀ (t, x) = spacetimePhaseMollify φ δ s t x +
            ∫ y, u (t, y) * phaseLebesgueAdjointFor direction U γ ε
              (fun y₀ => phaseMollifier φ δ (x - y₀)) y ∂volume := by
          dsimp [H₀]
          rw [hHconv, hHadJ]
        constructor
        · exact hAeq
        · simp [B, hAconv, hHeq]
    · have hα0 := hαoutside t htT
      have hαD0 := hαDout t htT
      simp [A, B, hα0, hαD0]
  have hAint (x : Phase d) : Integrable (fun t => A (t, x)) volume := by
    let C : Set (Phase d) := {x}
    have hC : IsCompact C := isCompact_singleton
    obtain ⟨c₀, hc₀, hjet₀⟩ := hKernelsBound C hC 0
    have hmaj : Integrable (fun t => (cα * ‖χ x‖ * c₀) * M₀ t) volume := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hM₀int.const_mul
        (cα * ‖χ x‖ * c₀)
    have hAsection : AEStronglyMeasurable (fun t => A (t, x)) volume := by
      exact (hAmeas.comp (by fun_prop)).aestronglyMeasurable
    apply Integrable.mono' hmaj hAsection
    filter_upwards with t
    by_cases ht : t ∈ T
    · have hjet := hjet₀ t x (by simp [C])
      have hraw : ‖A₀ (t, x)‖ ≤ c₀ * M₀ t := by
        have hfirst := le_trans (le_add_of_nonneg_right (norm_nonneg _)) hjet
        simpa only [norm_iteratedFDeriv_zero] using
          hfirst.trans (mul_le_mul_of_nonneg_left (hM₀bound t) hc₀)
      have hαt := hαbound t
      calc
        ‖A (t, x)‖ = ‖α t‖ * ‖χ x‖ * ‖A₀ (t, x)‖ := by
          simp [A, norm_mul, mul_assoc]
        _ ≤ (cα * ‖χ x‖ * c₀) * M₀ t := by
          have hχnonneg : 0 ≤ ‖χ x‖ := norm_nonneg _
          calc
            ‖α t‖ * ‖χ x‖ * ‖A₀ (t, x)‖ ≤
                cα * ‖χ x‖ * (c₀ * M₀ t) := by gcongr
            _ = (cα * ‖χ x‖ * c₀) * M₀ t := by ring
    · rw [show A (t, x) = 0 by simp [A, hαoutside t ht]]
      have hcoef : 0 ≤ cα * ‖χ x‖ * c₀ := by positivity
      simpa using mul_nonneg hcoef (hM₀nonneg t)
  have hjetEstimate : ∀ n k : ℕ, ∃ M : ℝ → ℝ,
      Integrable M volume ∧ MemLp M 2 volume ∧
        ∀ᵐ t ∂volume, ∀ x ∈ Metric.closedBall (0 : Phase d) (n : ℝ),
          ‖iteratedFDeriv ℝ k (fun y : Phase d => B (t, y)) x‖ ≤ M t := by
    intro n k
    let C : Set (Phase d) := Metric.closedBall 0 (n : ℝ)
    have hC : IsCompact C := isCompact_closedBall 0 (n : ℝ)
    let cJ : ℕ → ℝ := fun j => Classical.choose (hKernelsBound C hC j)
    have hcJ (j : ℕ) : 0 ≤ cJ j ∧ ∀ t x, x ∈ C →
        ‖iteratedFDeriv ℝ j (fun y => A₀ (t, y)) x‖ +
          ‖iteratedFDeriv ℝ j (fun y => H₀ (t, y)) x‖ ≤
            cJ j * ((∫ y, ‖f (t, y)‖ ∂volume) + (∫ y, ‖g (t, y)‖ ∂volume)) := by
      dsimp [cJ]
      exact Classical.choose_spec (hKernelsBound C hC j)
    let cχ : ℕ → ℝ := fun j => Classical.choose
      (localChainNormBoundOnCompact C hC
        (fun x => iteratedFDeriv ℝ j χ x)
        (hχ.continuous_iteratedFDeriv (by simp)))
    have hcχ (j : ℕ) : 0 ≤ cχ j ∧ ∀ x ∈ C,
        ‖iteratedFDeriv ℝ j χ x‖ ≤ cχ j := by
      dsimp [cχ]
      exact Classical.choose_spec (localChainNormBoundOnCompact C hC
        (fun x => iteratedFDeriv ℝ j χ x)
        (hχ.continuous_iteratedFDeriv (by simp)))
    let CJ : ℝ := ∑ j ∈ Finset.range (k + 1), cJ j
    let Cχ : ℝ := ∑ j ∈ Finset.range (k + 1), cχ j
    have hCJnonneg : 0 ≤ CJ := by
      dsimp [CJ]
      exact Finset.sum_nonneg fun j hj => (hcJ j).1
    have hCχnonneg : 0 ≤ Cχ := by
      dsimp [Cχ]
      exact Finset.sum_nonneg fun j hj => (hcχ j).1
    have hcJle (j : ℕ) (hj : j ≤ k) : cJ j ≤ CJ := by
      dsimp [CJ]
      exact Finset.single_le_sum (fun m hm => (hcJ m).1)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    have hcχle (j : ℕ) (hj : j ≤ k) : cχ j ≤ Cχ := by
      dsimp [Cχ]
      exact Finset.single_le_sum (fun m hm => (hcχ m).1)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    let Cderiv : ℝ := cD + cα
    have hCderiv : 0 ≤ Cderiv := add_nonneg hcD hcα
    let Cbin : ℝ := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)
    have hCbin : 0 ≤ Cbin := by
      dsimp [Cbin]
      exact Finset.sum_nonneg fun i hi => Nat.cast_nonneg _
    let Ctotal : ℝ := Cbin * Cχ * Cderiv * CJ
    have hCtotal : 0 ≤ Ctotal := by
      dsimp [Ctotal]
      positivity
    have hQsmooth (t : ℝ) : ContDiff ℝ ∞
        (fun y : Phase d => deriv α t * A₀ (t, y) + α t * H₀ (t, y)) := by
      have hs := hKernelsSmooth t
      exact (ContDiff.const_smul (deriv α t) hs.1).add
        (ContDiff.const_smul (α t) hs.2)
    have hQbound (j : ℕ) (hj : j ≤ k) (t : ℝ)
        (x : Phase d) (hx : x ∈ C) :
        ‖iteratedFDeriv ℝ j
          (fun y : Phase d => deriv α t * A₀ (t, y) + α t * H₀ (t, y)) x‖ ≤
            Cderiv * CJ * M₀ t := by
      have hsum := (hcJ j).2 t x hx
      have hAjet : ‖iteratedFDeriv ℝ j (fun y => A₀ (t, y)) x‖ ≤ CJ * M₀ t := by
        have hfirst := le_trans (le_add_of_nonneg_right (norm_nonneg _)) hsum
        calc
          _ ≤ cJ j * ((∫ y, ‖f (t, y)‖ ∂volume) + (∫ y, ‖g (t, y)‖ ∂volume)) := hfirst
          _ ≤ CJ * M₀ t := by
            gcongr
            · exact hcJle j hj
            · exact hM₀bound t
      have hHjet : ‖iteratedFDeriv ℝ j (fun y => H₀ (t, y)) x‖ ≤ CJ * M₀ t := by
        have hsecond := le_trans (le_add_of_nonneg_left (norm_nonneg _)) hsum
        calc
          _ ≤ cJ j * ((∫ y, ‖f (t, y)‖ ∂volume) + (∫ y, ‖g (t, y)‖ ∂volume)) := hsecond
          _ ≤ CJ * M₀ t := by
            gcongr
            · exact hcJle j hj
            · exact hM₀bound t
      have hAcont : ContDiff ℝ ∞ (fun y : Phase d => deriv α t • A₀ (t, y)) :=
        ContDiff.const_smul (deriv α t) (hKernelsSmooth t).1
      have hHcont : ContDiff ℝ ∞ (fun y : Phase d => α t • H₀ (t, y)) :=
        ContDiff.const_smul (α t) (hKernelsSmooth t).2
      change ‖iteratedFDeriv ℝ j
          ((fun y : Phase d => deriv α t • A₀ (t, y)) +
            (fun y : Phase d => α t • H₀ (t, y))) x‖ ≤ Cderiv * CJ * M₀ t
      rw [iteratedFDeriv_add_apply
        (hAcont.contDiffAt.of_le (show j ≤ ∞ by simp))
        (hHcont.contDiffAt.of_le (show j ≤ ∞ by simp))]
      rw [iteratedFDeriv_const_smul_apply'
          ((hKernelsSmooth t).1.contDiffAt.of_le (show j ≤ ∞ by simp)),
        iteratedFDeriv_const_smul_apply'
          ((hKernelsSmooth t).2.contDiffAt.of_le (show j ≤ ∞ by simp))]
      calc
        _ ≤ ‖deriv α t‖ * ‖iteratedFDeriv ℝ j (fun y => A₀ (t, y)) x‖ +
            ‖α t‖ * ‖iteratedFDeriv ℝ j (fun y => H₀ (t, y)) x‖ := by
          simpa only [norm_smul] using norm_add_le
            (deriv α t • iteratedFDeriv ℝ j (fun y => A₀ (t, y)) x)
            (α t • iteratedFDeriv ℝ j (fun y => H₀ (t, y)) x)
        _ ≤ Cderiv * CJ * M₀ t := by
          dsimp [Cderiv]
          have hDabs : |deriv α t| ≤ cD := by
            simpa only [Real.norm_eq_abs] using hαDbound t
          have hαabs : |α t| ≤ cα := by
            simpa only [Real.norm_eq_abs] using hαbound t
          calc
            _ ≤ cD * (CJ * M₀ t) + cα * (CJ * M₀ t) := by
              gcongr
            _ = (cD + cα) * CJ * M₀ t := by ring
    have hBboundOnT (t : ℝ) (x : Phase d) (hx : x ∈ C) :
        ‖iteratedFDeriv ℝ k (fun y : Phase d => B (t, y)) x‖ ≤ Ctotal * M₀ t := by
      have hmul := norm_iteratedFDeriv_mul_le hχ (hQsmooth t) x (n := k) (by simp)
      calc
        _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i χ x‖ *
              ‖iteratedFDeriv ℝ (k - i)
                (fun y : Phase d => deriv α t * A₀ (t, y) + α t * H₀ (t, y)) x‖ := by
          simpa only [B] using hmul
        _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Cχ *
            (Cderiv * CJ * M₀ t) := by
          apply Finset.sum_le_sum
          intro i hi
          have hi' : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
          have hχjet := (hcχ i).2 x hx
          have hχjet' : ‖iteratedFDeriv ℝ i χ x‖ ≤ Cχ := le_trans hχjet (hcχle i hi')
          have hQjet := hQbound (k - i) (Nat.sub_le _ _) t x hx
          have hchoose : 0 ≤ (k.choose i : ℝ) := Nat.cast_nonneg _
          calc
            _ ≤ (k.choose i : ℝ) * Cχ *
                (‖iteratedFDeriv ℝ (k - i)
                  (fun y : Phase d => deriv α t * A₀ (t, y) + α t * H₀ (t, y)) x‖) := by
              gcongr
            _ ≤ (k.choose i : ℝ) * Cχ * (Cderiv * CJ * M₀ t) := by
              gcongr
        _ = Ctotal * M₀ t := by
          calc
            _ = (∑ i ∈ Finset.range (k + 1),
                (k.choose i : ℝ) * Cχ) * (Cderiv * CJ * M₀ t) := by
              rw [← Finset.sum_mul]
            _ = ((∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) * Cχ) *
                (Cderiv * CJ * M₀ t) := by rw [← Finset.sum_mul]
            _ = Ctotal * M₀ t := by simp [Ctotal, Cbin]; ring
    refine ⟨fun t => Ctotal * M₀ t, ?_, ?_, ?_⟩
    · exact hM₀int.const_mul Ctotal
    · exact hM₀lp.const_mul Ctotal
    · filter_upwards with t x hx
      by_cases htT : t ∈ T
      · exact hBboundOnT t x hx
      · have hzero : (fun y : Phase d => B (t, y)) = fun _ => 0 := by
          funext y
          exact (houtside t (by simpa [T] using htT) y).2
        rw [hzero]
        have hnonneg : 0 ≤ Ctotal * M₀ t := mul_nonneg hCtotal (hM₀nonneg t)
        cases k with
        | zero =>
            rw [norm_iteratedFDeriv_zero]
            change ‖(0 : ℝ)‖ ≤ Ctotal * M₀ t
            simpa only [norm_zero] using hnonneg
        | succ k =>
            have hderiv : iteratedFDeriv ℝ (k + 1) (fun _ : Phase d => (0 : ℝ)) = 0 :=
              iteratedFDeriv_const_of_ne (by omega) 0
            rw [hderiv]
            simpa using hnonneg
  exact ⟨A, B, hAmeas, hBmeas, hSmooth, houtside, hAint, hjetEstimate, hRaw⟩

end GKEK.Internal.Cauchy

end
