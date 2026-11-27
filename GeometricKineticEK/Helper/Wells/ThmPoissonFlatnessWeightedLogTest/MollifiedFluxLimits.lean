/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.MomentumSobolev
public import Mathlib.Analysis.Normed.Operator.CompleteCodomain
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseFDeriv
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessWeightedLogTest.CompactFluxFields
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessWeightedLogTest.MollifiedFDeriv
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessWeightedLogTest.SupportedMollifiers
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessWeightedLogTest.WeightedMollifierPairing

/-! # Limits of mollified Poisson fluxes -/

@[expose] public section

set_option linter.style.haveILetI false

open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ContDiff Convolution

namespace GKEK.Internal.Wells

private theorem poissonMollifiedFlux_fderiv_zero_of_not_mem {d : ℕ}
    (g : GKEK.Phase d → ℝ) (K : Set (GKEK.Phase d))
    (hK : tsupport g ⊆ K) (x : GKEK.Phase d) (hx : x ∉ K) :
    fderiv ℝ g x = 0 := by
  apply fderiv_of_notMem_tsupport ℝ
  intro hxg
  exact hx (hK hxg)

private theorem poissonMollifiedFlux_setIntegral_eq {d : ℕ}
    (μ : Measure (GKEK.Phase d)) (D K : Set (GKEK.Phase d))
    (hD : MeasurableSet D) (hKD : K ⊆ D) (g : GKEK.Phase d → ℝ)
    (hzero : ∀ x, x ∉ K → g x = 0) :
    (∫ x in D, g x ∂μ) = ∫ x in K, g x ∂μ := by
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD hKD
  intro x hx
  exact hzero x hx.2

private theorem poissonMollifiedDerivativeMemLpTop {d : ℕ}
    (f : GKEK.Phase d → ℝ) {L : NNReal} (hf : LipschitzWith L f) :
    MemLp (fderiv ℝ f) ⊤ volume :=
  memLp_top_of_bound (measurable_fderiv ℝ f).aestronglyMeasurable (L : ℝ)
    (Filter.Eventually.of_forall fun _x => norm_fderiv_le_of_lipschitz ℝ hf)

private theorem poissonMollifiedDerivativePairingLimit {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (ε : ℝ) (hε : 0 < ε) (K : Set (GKEK.Phase d)) (hK : IsCompact K)
    (B : GKEK.Phase d →L[ℝ]
      (GKEK.Phase d →L[ℝ] ℝ) →L[ℝ] ℝ)
    (a : GKEK.Phase d → GKEK.Phase d) (ha : IntegrableOn a K volume)
    (f : GKEK.Phase d → ℝ) {L : NNReal} (hf : LipschitzWith L f)
    (b : ℕ → ContDiffBump (0 : GKEK.Phase d))
    (hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in K,
      B (a x) (((b n).normed volume ⋆[lsmul ℝ ℝ, volume] (fderiv ℝ f)) x)
        ∂GKEK.gibbs U ε) atTop
      (𝓝 (∫ x in K, B (a x) (fderiv ℝ f x) ∂GKEK.gibbs U ε)) := by
  letI instWellsPoissonMollifiedDerivativeComplete :
      CompleteSpace (GKEK.Phase d →L[ℝ] ℝ) := by
    by_cases hd : d = 0
    · subst d
      letI instWellsPoissonPhaseZeroSubsingleton : Subsingleton (GKEK.Phase 0) := by
        have hPos : ∀ x y : GKEK.Pos 0, x = y := by
          intro x y
          ext i
          exact Fin.elim0 i
        refine ⟨fun x y => ?_⟩
        apply WithLp.ofLp_injective 2
        exact Prod.ext (hPos x.q y.q) (hPos x.p y.p)
      letI instWellsPoissonPhaseZeroDualSubsingleton :
          Subsingleton (GKEK.Phase 0 →L[ℝ] ℝ) := by
        refine ⟨fun f g => ?_⟩
        ext x
        have hx : x = 0 := Subsingleton.elim x 0
        rw [hx]
        simp
      refine ⟨fun {F} _hF => ?_⟩
      refine ⟨0, ?_⟩
      intro s hs
      have hs0 : (0 : GKEK.Phase 0 →L[ℝ] ℝ) ∈ s := mem_of_mem_nhds hs
      have hsEq : s = Set.univ := by
        ext x
        constructor
        · intro _
          simp
        · intro _
          have hx : x = 0 := Subsingleton.elim x 0
          rw [hx]
          exact hs0
      rw [hsEq]
      exact Filter.univ_mem
    · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
      letI instWellsPoissonPhaseNontrivial : Nontrivial (GKEK.Phase d) := by
        let i : Fin d := ⟨0, hdpos⟩
        let q : GKEK.Pos d := EuclideanSpace.single i 1
        have hq : q ≠ 0 := by
          intro hq
          have hcoord : q.ofLp i = (0 : ℝ) := by
            simpa using congrArg (fun v : GKEK.Pos d => v.ofLp i) hq
          norm_num [q] at hcoord
        have hx : GKEK.Phase.mk q 0 ≠ 0 := by
          intro hx
          apply hq
          have hq0 := congrArg GKEK.Phase.q hx
          simpa [GKEK.Phase.mk, GKEK.Phase.q] using hq0
        exact (show Nontrivial (GKEK.Phase d) from
          ⟨⟨(0 : GKEK.Phase d), GKEK.Phase.mk q 0, hx.symm⟩⟩)
      letI instWellsPoissonPhaseSeparatingDual : SeparatingDual ℝ (GKEK.Phase d) := by
        refine ⟨?_⟩
        intro x hx
        refine ⟨InnerProductSpace.toDualMap ℝ (GKEK.Phase d) x, ?_⟩
        change inner ℝ x x ≠ 0
        exact inner_self_ne_zero.mpr hx
      exact (SeparatingDual.completeSpace_continuousLinearMap_iff
        ℝ (GKEK.Phase d) ℝ).2 (inferInstance : CompleteSpace ℝ)
  have hdfTop : MemLp (fderiv ℝ f) ⊤ volume := poissonMollifiedDerivativeMemLpTop f hf
  exact GKEK.Internal.Wells.tendsto_poisson_gibbs_bilin_normed_convolution
    (d := d) (A := GKEK.Phase d) (F := GKEK.Phase d →L[ℝ] ℝ)
    U hU_lip ε hε K hK B a ha (fderiv ℝ f) hdfTop b hb

private theorem poissonMollifiedSourceConvergence {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (ε : ℝ) (hε : 0 < ε) (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (K : Set (GKEK.Phase d)) (hK : IsCompact K) (hKD : K ⊆ D)
    (S : GKEK.Phase d → ℝ) (hS : IntegrableOn S K volume)
    (f : GKEK.Phase d → ℝ) {L : NNReal} (hf : LipschitzWith L f)
    (hfcompact : HasCompactSupport f) (hfK : tsupport f ⊆ K)
    (b : ℕ → ContDiffBump (0 : GKEK.Phase d))
    (hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0))
    (φ : ℕ → GKEK.Phase d → ℝ)
    (hφ : ∀ n, tsupport (φ n) ⊆ K)
    (hφconv : ∀ n, φ n = (b n).normed volume ⋆[lsmul ℝ ℝ, volume] f) :
    Tendsto (fun n => ∫ x in D, φ n x * S x ∂GKEK.gibbs U ε) atTop
      (𝓝 (∫ x in D, f x * S x ∂GKEK.gibbs U ε)) := by
  have hfTop : MemLp f ⊤ volume := hf.continuous.memLp_of_hasCompactSupport hfcompact
  let Bscalar : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hsourceK : Tendsto
      (fun n => ∫ x in K,
        Bscalar (S x) (((b n).normed volume ⋆[lsmul ℝ ℝ, volume] f) x)
          ∂GKEK.gibbs U ε) atTop
      (𝓝 (∫ x in K, Bscalar (S x) (f x) ∂GKEK.gibbs U ε)) :=
    GKEK.Internal.Wells.tendsto_poisson_gibbs_bilin_normed_convolution
      U hU_lip ε hε K hK Bscalar S hS f hfTop b hb
  have hsourceKSeq (n : ℕ) :
      (∫ x in K, φ n x * S x ∂GKEK.gibbs U ε) =
        ∫ x in K,
          Bscalar (S x) (((b n).normed volume ⋆[lsmul ℝ ℝ, volume] f) x)
            ∂GKEK.gibbs U ε := by
    apply integral_congr_ae
    filter_upwards with x
    rw [hφconv n]
    dsimp [Bscalar]
    ring
  have hsourceKTarget :
      (∫ x in K, f x * S x ∂GKEK.gibbs U ε) =
        ∫ x in K, Bscalar (S x) (f x) ∂GKEK.gibbs U ε := by
    apply integral_congr_ae
    filter_upwards with x
    dsimp [Bscalar]
    ring
  have hsourceK' : Tendsto
      (fun n => ∫ x in K, φ n x * S x ∂GKEK.gibbs U ε) atTop
      (𝓝 (∫ x in K, f x * S x ∂GKEK.gibbs U ε)) := by
    have h := hsourceK.congr'
      (Filter.Eventually.of_forall fun n => (hsourceKSeq n).symm)
    rw [hsourceKTarget.symm] at h
    exact h
  have hsourceSeq (n : ℕ) :
      (∫ x in D, φ n x * S x ∂GKEK.gibbs U ε) =
        ∫ x in K, φ n x * S x ∂GKEK.gibbs U ε := by
    apply poissonMollifiedFlux_setIntegral_eq (GKEK.gibbs U ε) D K
      hD.measurableSet hKD
    intro x hx
    have hxφ : x ∉ tsupport (φ n) := fun hxt => hx (hφ n hxt)
    have hzero : φ n x = 0 := by
      by_contra hne
      exact hxφ (subset_tsupport (φ n) (by simpa [Function.mem_support] using hne))
    simp [hzero]
  have hsourceTarget :
      (∫ x in D, f x * S x ∂GKEK.gibbs U ε) =
        ∫ x in K, f x * S x ∂GKEK.gibbs U ε := by
    apply poissonMollifiedFlux_setIntegral_eq (GKEK.gibbs U ε) D K
      hD.measurableSet hKD
    intro x hx
    have hzero : f x = 0 := by
      by_contra hne
      exact hx (hfK (subset_tsupport f (by simpa [Function.mem_support] using hne)))
    simp [hzero]
  have h := hsourceK'.congr' (Filter.Eventually.of_forall fun n => (hsourceSeq n).symm)
  rw [hsourceTarget.symm] at h
  exact h

private theorem poissonMollifiedDiffusionConvergence {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (ε : ℝ) (hε : 0 < ε) (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (K : Set (GKEK.Phase d)) (hK : IsCompact K) (hKD : K ⊆ D)
    (G : GKEK.Phase d → GKEK.Pos d)
    (hGflux : IntegrableOn (fun x => GKEK.Phase.mk 0 (G x)) K volume)
    (f : GKEK.Phase d → ℝ) {L : NNReal} (hf : LipschitzWith L f)
    (hfK : tsupport f ⊆ K)
    (b : ℕ → ContDiffBump (0 : GKEK.Phase d))
    (hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0))
    (φ : ℕ → GKEK.Phase d → ℝ)
    (hφ : ∀ n, GKEK.IsPhaseTest (φ n) ∧ tsupport (φ n) ⊆ K)
    (hφconv : ∀ n, φ n = (b n).normed volume ⋆[lsmul ℝ ℝ, volume] f) :
    Tendsto (fun n => ∫ x in D,
      inner ℝ (G x) (GKEK.gradP (fun z => φ n z.2) (0, x))
        ∂GKEK.gibbs U ε) atTop
      (𝓝 (∫ x in D, fderiv ℝ f x (GKEK.Phase.mk 0 (G x))
        ∂GKEK.gibbs U ε)) := by
  let μ : Measure (GKEK.Phase d) := GKEK.gibbs U ε
  let Bapply : GKEK.Phase d →L[ℝ]
      (GKEK.Phase d →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ
  have hconvDeriv (n : ℕ) :
      (b n).normed volume ⋆[lsmul ℝ ℝ, volume] (fderiv ℝ f) = fderiv ℝ (φ n) := by
    rw [hφconv n]
    exact (GKEK.Internal.Wells.poisson_fderiv_normed_convolution f hf (b n)).symm
  have hpair := poissonMollifiedDerivativePairingLimit U hU_lip ε hε K hK Bapply
    (fun x => GKEK.Phase.mk 0 (G x)) hGflux f hf b hb
  have hgradIdentity (n : ℕ) (x : GKEK.Phase d) :
      inner ℝ (G x) (GKEK.gradP (fun z => φ n z.2) (0, x)) =
        fderiv ℝ (φ n) x (GKEK.Phase.mk 0 (G x)) := by
    have hs := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
      (φ n) ((hφ n).1.1.of_le (by norm_num)) x 0 (G x)
    simpa using hs.symm
  have hseq (n : ℕ) :
      (∫ x in D, inner ℝ (G x) (GKEK.gradP (fun z => φ n z.2) (0, x)) ∂μ) =
        ∫ x in K,
          Bapply (GKEK.Phase.mk 0 (G x))
            (((b n).normed volume ⋆[lsmul ℝ ℝ, volume] (fderiv ℝ f)) x) ∂μ := by
    calc
      _ = ∫ x in D, fderiv ℝ (φ n) x (GKEK.Phase.mk 0 (G x)) ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        exact hgradIdentity n x
      _ = ∫ x in K, fderiv ℝ (φ n) x (GKEK.Phase.mk 0 (G x)) ∂μ := by
        apply poissonMollifiedFlux_setIntegral_eq μ D K hD.measurableSet hKD
        intro x hx
        have hzero := poissonMollifiedFlux_fderiv_zero_of_not_mem
          (φ n) K (hφ n).2 x hx
        simp [hzero]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with x
        rw [← hconvDeriv n]
        simp [Bapply, ContinuousLinearMap.apply_apply]
  have htarget :
      (∫ x in D, fderiv ℝ f x (GKEK.Phase.mk 0 (G x)) ∂μ) =
        ∫ x in K, Bapply (GKEK.Phase.mk 0 (G x)) (fderiv ℝ f x) ∂μ := by
    calc
      _ = ∫ x in K, fderiv ℝ f x (GKEK.Phase.mk 0 (G x)) ∂μ := by
        apply poissonMollifiedFlux_setIntegral_eq μ D K hD.measurableSet hKD
        intro x hx
        have hzero := poissonMollifiedFlux_fderiv_zero_of_not_mem f K hfK x hx
        simp [hzero]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with x
        simp [Bapply, ContinuousLinearMap.apply_apply]
  have h := hpair.congr' (Filter.Eventually.of_forall fun n => (hseq n).symm)
  rw [htarget.symm] at h
  exact h

private theorem poissonMollifiedTransportConvergence {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (ε : ℝ) (hε : 0 < ε) (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (K : Set (GKEK.Phase d)) (hK : IsCompact K) (hKD : K ⊆ D)
    (ψ : GKEK.Phase d → ℝ)
    (hψflux : IntegrableOn
      (fun x => ψ x • GKEK.Phase.mk x.p (-gradient U x.q)) K volume)
    (f : GKEK.Phase d → ℝ) {L : NNReal} (hf : LipschitzWith L f)
    (hfK : tsupport f ⊆ K)
    (b : ℕ → ContDiffBump (0 : GKEK.Phase d))
    (hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0))
    (φ : ℕ → GKEK.Phase d → ℝ)
    (hφ : ∀ n, GKEK.IsPhaseTest (φ n) ∧ tsupport (φ n) ⊆ K)
    (hφconv : ∀ n, φ n = (b n).normed volume ⋆[lsmul ℝ ℝ, volume] f) :
    Tendsto (fun n => ∫ x in D,
      ψ x * (inner ℝ x.p (GKEK.gradQ (fun z => φ n z.2) (0, x)) -
        inner ℝ (gradient U x.q) (GKEK.gradP (fun z => φ n z.2) (0, x)))
        ∂GKEK.gibbs U ε) atTop
      (𝓝 (∫ x in D,
        ψ x * fderiv ℝ f x (GKEK.Phase.mk x.p (-gradient U x.q))
          ∂GKEK.gibbs U ε)) := by
  let μ : Measure (GKEK.Phase d) := GKEK.gibbs U ε
  let Bapply : GKEK.Phase d →L[ℝ]
      (GKEK.Phase d →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ
  have hconvDeriv (n : ℕ) :
      (b n).normed volume ⋆[lsmul ℝ ℝ, volume] (fderiv ℝ f) = fderiv ℝ (φ n) := by
    rw [hφconv n]
    exact (GKEK.Internal.Wells.poisson_fderiv_normed_convolution f hf (b n)).symm
  have hpair := poissonMollifiedDerivativePairingLimit U hU_lip ε hε K hK Bapply
    (fun x => ψ x • GKEK.Phase.mk x.p (-gradient U x.q)) hψflux f hf b hb
  have htransportIdentity (n : ℕ) (x : GKEK.Phase d) :
      ψ x * (inner ℝ x.p (GKEK.gradQ (fun z => φ n z.2) (0, x)) -
        inner ℝ (gradient U x.q) (GKEK.gradP (fun z => φ n z.2) (0, x))) =
        ψ x * fderiv ℝ (φ n) x (GKEK.Phase.mk x.p (-gradient U x.q)) := by
    have hs := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
      (φ n) ((hφ n).1.1.of_le (by norm_num)) x x.p (-gradient U x.q)
    have hs' : fderiv ℝ (φ n) x (GKEK.Phase.mk x.p (-gradient U x.q)) =
        inner ℝ x.p (GKEK.gradQ (fun z => φ n z.2) (0, x)) -
          inner ℝ (gradient U x.q) (GKEK.gradP (fun z => φ n z.2) (0, x)) := by
      calc
        _ = inner ℝ x.p (GKEK.gradQ (fun z => φ n z.2) (0, x)) +
            inner ℝ (-gradient U x.q) (GKEK.gradP (fun z => φ n z.2) (0, x)) := hs
        _ = _ := by rw [inner_neg_left, sub_eq_add_neg]
    rw [hs']
  have hseq (n : ℕ) :
      (∫ x in D,
        ψ x * (inner ℝ x.p (GKEK.gradQ (fun z => φ n z.2) (0, x)) -
          inner ℝ (gradient U x.q) (GKEK.gradP (fun z => φ n z.2) (0, x))) ∂μ) =
        ∫ x in K,
          Bapply (ψ x • GKEK.Phase.mk x.p (-gradient U x.q))
            (((b n).normed volume ⋆[lsmul ℝ ℝ, volume] (fderiv ℝ f)) x) ∂μ := by
    calc
      _ = ∫ x in D,
          ψ x * fderiv ℝ (φ n) x (GKEK.Phase.mk x.p (-gradient U x.q)) ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        exact htransportIdentity n x
      _ = ∫ x in K,
          ψ x * fderiv ℝ (φ n) x (GKEK.Phase.mk x.p (-gradient U x.q)) ∂μ := by
        apply poissonMollifiedFlux_setIntegral_eq μ D K hD.measurableSet hKD
        intro x hx
        have hzero := poissonMollifiedFlux_fderiv_zero_of_not_mem
          (φ n) K (hφ n).2 x hx
        simp [hzero]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with x
        rw [← hconvDeriv n]
        simp [Bapply, ContinuousLinearMap.apply_apply, smul_eq_mul]
  have htarget :
      (∫ x in D,
        ψ x * fderiv ℝ f x (GKEK.Phase.mk x.p (-gradient U x.q)) ∂μ) =
        ∫ x in K,
          Bapply (ψ x • GKEK.Phase.mk x.p (-gradient U x.q)) (fderiv ℝ f x) ∂μ := by
    calc
      _ = ∫ x in K,
          ψ x * fderiv ℝ f x (GKEK.Phase.mk x.p (-gradient U x.q)) ∂μ := by
        apply poissonMollifiedFlux_setIntegral_eq μ D K hD.measurableSet hKD
        intro x hx
        have hzero := poissonMollifiedFlux_fderiv_zero_of_not_mem f K hfK x hx
        simp [hzero]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with x
        simp [Bapply, ContinuousLinearMap.apply_apply, smul_eq_mul]
  have h := hpair.congr' (Filter.Eventually.of_forall fun n => (hseq n).symm)
  rw [htarget.symm] at h
  exact h

/-- The weighted log test step in the proof of Theorem (thm:poisson-flatness). A common sequence of
smooth tests converges in the source, diffusion, and Hamiltonian transport pairings. -/
theorem exists_poisson_mollified_flux_limits {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (ε : ℝ) (hε : 0 < ε) (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (S : GKEK.Phase d → ℝ) (hS : LocallyIntegrableOn S D volume)
    (ψ : GKEK.Phase d → ℝ)
    (hψ_meas : AEStronglyMeasurable ψ (volume.restrict D))
    (hψ_bound : ∀ K, IsCompact K → K ⊆ D → Bornology.IsBounded (ψ '' K))
    (G : GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.LocallyMemLpOn volume D G)
    (f : GKEK.Phase d → ℝ) {L : NNReal} (hf : LipschitzWith L f)
    (hfcompact : HasCompactSupport f) (hfD : tsupport f ⊆ D) :
    ∃ φ : ℕ → GKEK.Phase d → ℝ,
      (∀ n, GKEK.IsPhaseTest (φ n) ∧ tsupport (φ n) ⊆ D) ∧
      Tendsto (fun n => ∫ x in D, φ n x * S x ∂GKEK.gibbs U ε) atTop
        (𝓝 (∫ x in D, f x * S x ∂GKEK.gibbs U ε)) ∧
      Tendsto (fun n => ∫ x in D,
        inner ℝ (G x) (GKEK.gradP (fun z => φ n z.2) (0, x))
          ∂GKEK.gibbs U ε) atTop
        (𝓝 (∫ x in D, fderiv ℝ f x (GKEK.Phase.mk 0 (G x))
          ∂GKEK.gibbs U ε)) ∧
      Tendsto (fun n => ∫ x in D,
        ψ x * (inner ℝ x.p (GKEK.gradQ (fun z => φ n z.2) (0, x)) -
          inner ℝ (gradient U x.q) (GKEK.gradP (fun z => φ n z.2) (0, x)))
          ∂GKEK.gibbs U ε) atTop
        (𝓝 (∫ x in D,
          ψ x * fderiv ℝ f x (GKEK.Phase.mk x.p (-gradient U x.q))
            ∂GKEK.gibbs U ε)) := by
  classical
  obtain ⟨K, hK, hfK, hKD, b, hb, hφ⟩ :=
    GKEK.Internal.Wells.exists_supported_poisson_mollifiers D hD f hf.continuous
      hfcompact hfD
  let φ : ℕ → GKEK.Phase d → ℝ := fun n =>
    (b n).normed volume ⋆[lsmul ℝ ℝ, volume] f
  have hφdata (n : ℕ) : GKEK.IsPhaseTest (φ n) ∧ tsupport (φ n) ⊆ K := by
    simpa [φ] using hφ n
  have hφD (n : ℕ) : tsupport (φ n) ⊆ D := (hφdata n).2.trans hKD
  have hS_K : IntegrableOn S K volume := hS.integrableOn_compact_subset hKD hK
  have hψ_K : AEStronglyMeasurable ψ (volume.restrict K) :=
    hψ_meas.mono_measure (Measure.restrict_mono_set volume hKD)
  have hG_K : MemLp G 2 (volume.restrict K) := hG K hK hKD
  have hflux := GKEK.Internal.Wells.poisson_compact_flux_fields_integrable
    U hU_lip K hK ψ hψ_K (hψ_bound K hK hKD) G hG_K
  have hsource := poissonMollifiedSourceConvergence U hU_lip ε hε D hD K hK hKD
    S hS_K f hf hfcompact hfK b hb φ (fun n => (hφdata n).2) (fun _ => rfl)
  have hdiff := poissonMollifiedDiffusionConvergence U hU_lip ε hε D hD K hK hKD
    G hflux.1 f hf hfK b hb φ hφdata (fun _ => rfl)
  have htransport := poissonMollifiedTransportConvergence U hU_lip ε hε D hD K hK hKD
    ψ hflux.2 f hf hfK b hb φ hφdata (fun _ => rfl)
  refine ⟨φ, ?_, hsource, hdiff, htransport⟩
  intro n
  exact ⟨(hφdata n).1, hφD n⟩

end GKEK.Internal.Wells

end
