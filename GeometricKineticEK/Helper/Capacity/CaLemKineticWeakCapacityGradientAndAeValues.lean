/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs

import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Convex.Uniform.Basic

/-! # Limit gradients and a.e. terminal values of the finite-penalty potentials

The gradient and a.e. values step in the proof of Lemma (ca:lem:kinetic-weak-capacity).

The Gibbs-`L²` gradients of the finite-penalty potentials are bounded, so a subsequence converges
weakly in the Hilbert space `L²(μ_ε; ℝ^d)` (Tau Ceti: Milman--Pettis reflexivity of uniformly
convex spaces and Šmulian's theorem). Pairing with `φ / ρ_ε` identifies the weak limit as the
weak momentum gradient of the strong `L²` limit `h`. The `O(1/k)` penalty bound and the strong
`L²` convergence give the a.e. terminal values.

The computation of `phaseMomentumPartial` as a Fréchet derivative adapts
`weightedTests_phaseMomentumPartial_eq_lineDeriv` of `ItemWeightedTestsConvergence.lean` in this
repository.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace GKEK.Internal.Capacity

/-! ### Abstract weak compactness in a Hilbert space -/

private theorem kwcgv_weakSubseq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (g : ℕ → E) (R : ℝ) (hg : ∀ n, ‖g n‖ ≤ R) :
    ∃ (ψ : ℕ → ℕ) (x : E), StrictMono ψ ∧
      ∀ v : E, Tendsto (fun n => inner ℝ v (g (ψ n))) atTop (𝓝 (inner ℝ v x)) := by
  have hK : IsCompact (toWeakSpace ℝ E '' Metric.closedBall (0:E) R) :=
    TauCeti.isCompact_toWeakSpace_closedBall
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace 0 R
  have hu : ∀ n, toWeakSpace ℝ E (g n) ∈ toWeakSpace ℝ E '' Metric.closedBall (0:E) R :=
    fun n => ⟨g n, by simpa using hg n, rfl⟩
  obtain ⟨_, ⟨x, -, rfl⟩, ψ, hψ, hlim⟩ := TauCeti.isSeqCompact_toWeakSpace_of_isCompact hK hu
  refine ⟨ψ, x, hψ, fun v => ?_⟩
  have hc : Continuous (fun z : WeakSpace ℝ E => (innerSL ℝ v) ((toWeakSpace ℝ E).symm z)) :=
    WeakBilin.eval_continuous (topDualPairing ℝ E).flip (innerSL ℝ v)
  have := (hc.tendsto _).comp hlim
  simpa [Function.comp_def] using this

variable {d : ℕ}

/-! ### The Gibbs measure against Lebesgue measure -/

private theorem kwcgv_ham_continuous (U : GKEK.Pos d → ℝ) (hU : Continuous U) :
    Continuous (GKEK.ham U) := by
  unfold GKEK.ham GKEK.Phase.q GKEK.Phase.p
  fun_prop

private theorem kwcgv_density_continuous (U : GKEK.Pos d → ℝ) (hU : Continuous U) (ε : ℝ) :
    Continuous (GKEK.gibbsDensity U ε) := by
  unfold GKEK.gibbsDensity
  have := kwcgv_ham_continuous U hU
  fun_prop

private theorem kwcgv_density_pos (U : GKEK.Pos d → ℝ) (ε : ℝ) (x : GKEK.Phase d) :
    0 < GKEK.gibbsDensity U ε x := Real.exp_pos _

private theorem kwcgv_gibbs_eq (U : GKEK.Pos d → ℝ) (ε : ℝ) :
    GKEK.gibbs U ε = volume.withDensity (fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)) := rfl

private theorem kwcgv_volume_ac (U : GKEK.Pos d → ℝ) (hU : Continuous U) (ε : ℝ) :
    (volume : Measure (GKEK.Phase d)) ≪ GKEK.gibbs U ε := by
  rw [kwcgv_gibbs_eq]
  refine withDensity_absolutelyContinuous' ?_ ?_
  · exact (ENNReal.measurable_ofReal.comp (kwcgv_density_continuous U hU ε).measurable).aemeasurable
  · exact Filter.Eventually.of_forall fun x => by
      simpa using kwcgv_density_pos U ε x

/-- On a compact set the Gibbs density is bounded below by a positive constant. -/
private theorem kwcgv_density_lower (U : GKEK.Pos d → ℝ) (hU : Continuous U) (ε : ℝ)
    (K : Set (GKEK.Phase d)) (hK : IsCompact K) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ K, m ≤ GKEK.gibbsDensity U ε x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne (kwcgv_density_continuous U hU ε).continuousOn
  exact ⟨_, kwcgv_density_pos U ε x₀, fun x hx => hmin hx⟩

private theorem kwcgv_density_upper (U : GKEK.Pos d → ℝ) (hU : Continuous U) (ε : ℝ)
    (K : Set (GKEK.Phase d)) (hK : IsCompact K) :
    ∃ M : ℝ, ∀ x ∈ K, GKEK.gibbsDensity U ε x ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hne (kwcgv_density_continuous U hU ε).continuousOn
  exact ⟨_, fun x hx => hmax hx⟩

private theorem kwcgv_finite_on_compact (U : GKEK.Pos d → ℝ) (hU : Continuous U) (ε : ℝ)
    (K : Set (GKEK.Phase d)) (hK : IsCompact K) : GKEK.gibbs U ε K < ⊤ := by
  obtain ⟨M, hM⟩ := kwcgv_density_upper U hU ε K hK
  rw [kwcgv_gibbs_eq, withDensity_apply _ hK.measurableSet]
  calc ∫⁻ x in K, ENNReal.ofReal (GKEK.gibbsDensity U ε x)
      ≤ ∫⁻ x in K, ENNReal.ofReal M := by
        refine setLIntegral_mono measurable_const fun x hx => ?_
        exact ENNReal.ofReal_le_ofReal (hM x hx)
    _ < ⊤ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

private theorem kwcgv_finiteOnCompacts (U : GKEK.Pos d → ℝ) (hU : Continuous U) (ε : ℝ) :
    IsFiniteMeasureOnCompacts (GKEK.gibbs U ε) := ⟨fun K hK => kwcgv_finite_on_compact U hU ε K hK⟩

private theorem kwcgv_restrict_le (U : GKEK.Pos d → ℝ) (hU : Continuous U) (ε : ℝ)
    (K : Set (GKEK.Phase d)) (hK : IsCompact K) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ (volume : Measure (GKEK.Phase d)).restrict K ≤ c • GKEK.gibbs U ε := by
  obtain ⟨m, hm, hmK⟩ := kwcgv_density_lower U hU ε K hK
  refine ⟨ENNReal.ofReal m⁻¹, ENNReal.ofReal_ne_top, ?_⟩
  rw [Measure.le_iff]
  intro s hs
  rw [Measure.restrict_apply hs, smul_apply, smul_eq_mul]
  have h1 : GKEK.gibbs U ε (s ∩ K) ≤ GKEK.gibbs U ε s := measure_mono inter_subset_left
  have h2 : ENNReal.ofReal m * volume (s ∩ K) ≤ GKEK.gibbs U ε (s ∩ K) := by
    rw [kwcgv_gibbs_eq, withDensity_apply _ (hs.inter hK.measurableSet)]
    calc ENNReal.ofReal m * volume (s ∩ K)
        = ∫⁻ x in s ∩ K, ENNReal.ofReal m := by rw [setLIntegral_const]
      _ ≤ _ := by
        refine setLIntegral_mono' (hs.inter hK.measurableSet) fun x hx => ?_
        exact ENNReal.ofReal_le_ofReal (hmK x hx.2)
  calc volume (s ∩ K) = ENNReal.ofReal m⁻¹ * (ENNReal.ofReal m * volume (s ∩ K)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hm.le), inv_mul_cancel₀ hm.ne']
        simp
    _ ≤ ENNReal.ofReal m⁻¹ * GKEK.gibbs U ε s := by gcongr; exact h2.trans h1

private theorem kwcgv_locallyMemLp (U : GKEK.Pos d → ℝ) (hU : Continuous U) (ε : ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : GKEK.Phase d → E)
    (hf : MemLp f 2 (GKEK.gibbs U ε)) : GKEK.LocallyMemLpOn volume Set.univ f := by
  intro K hK _
  obtain ⟨c, hc, hle⟩ := kwcgv_restrict_le U hU ε K hK
  exact (hf.smul_measure hc).mono_measure hle

private theorem kwcgv_integral_transfer (U : GKEK.Pos d → ℝ) (hU : Continuous U) (ε : ℝ)
    (F : GKEK.Phase d → ℝ) :
    ∫ x, F x ∂GKEK.gibbs U ε = ∫ x, GKEK.gibbsDensity U ε x * F x := by
  rw [kwcgv_gibbs_eq]
  have hmeas : Measurable fun x => (GKEK.gibbsDensity U ε x).toNNReal :=
    (kwcgv_density_continuous U hU ε).measurable.real_toNNReal
  have := integral_withDensity_eq_integral_smul (μ := (volume : Measure (GKEK.Phase d)))
    hmeas F
  refine this.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
  simp only [NNReal.smul_def, smul_eq_mul]
  rw [Real.coe_toNNReal _ (kwcgv_density_pos U ε x).le]


/-! ### Momentum partials of phase tests -/

/-- Adapted from `weightedTests_phaseMomentumPartial_eq_lineDeriv`
(`GeometricKineticEK/Helper/Cauchy/ItemWeightedTestsConvergence.lean`). -/
private theorem kwcgv_pmp_eq_fderiv (φ : GKEK.Phase d → ℝ) (hφ : ContDiff ℝ 1 φ) (i : Fin d)
    (x : GKEK.Phase d) :
    GKEK.phaseMomentumPartial φ i x =
      fderiv ℝ φ x (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  let pslice : GKEK.Pos d → ℝ := fun p => φ (GKEK.Phase.mk x.q p)
  have hslice : ContDiff ℝ 1 pslice := by
    let L : GKEK.Pos d →ₗ[ℝ] GKEK.Phase d :=
      (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).symm.toLinearMap.comp
        (LinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))
    let f : GKEK.Pos d → GKEK.Phase d := fun p => GKEK.Phase.mk x.q p
    have hmap (p : GKEK.Pos d) : f p = L p + f 0 := by
      change WithLp.toLp 2 (x.q, p) = WithLp.toLp 2 (0, p) + WithLp.toLp 2 (x.q, 0)
      rw [← WithLp.toLp_add]
      congr 1
      ext <;> simp
    let A : GKEK.Pos d →ᵃ[ℝ] GKEK.Phase d := AffineMap.mk' f L 0 (by
      intro p
      simpa using hmap p)
    have hAcont : Continuous (A : GKEK.Pos d → GKEK.Phase d) := A.continuous_of_finiteDimensional
    let Ac : GKEK.Pos d →ᴬ[ℝ] GKEK.Phase d := ⟨A, hAcont⟩
    have hAc : ContDiff ℝ 1 (A : GKEK.Pos d → GKEK.Phase d) := Ac.contDiff
    simpa [Function.comp_def, A, f, pslice] using hφ.comp hAc
  have hpd : DifferentiableAt ℝ pslice x.p :=
    (hslice.differentiable (by norm_num)).differentiableAt
  have hphase : DifferentiableAt ℝ φ x :=
    (hφ.differentiable (by norm_num)).differentiableAt
  have hcoord : HasDerivAt (fun t : ℝ => pslice (x.p + t • e))
      (fderiv ℝ pslice x.p e) 0 := by
    have hline : HasDerivAt (fun t : ℝ => x.p + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.p
    have hpd0 : HasFDerivAt pslice (fderiv ℝ pslice x.p) (x.p + (0 : ℝ) • e) := by
      simpa using hpd.hasFDerivAt
    simpa [Function.comp_def] using hpd0.comp_hasDerivAt 0 hline
  have hphaseLine : HasDerivAt (fun t : ℝ => φ (x + t • GKEK.Phase.mk 0 e))
      (fderiv ℝ φ x (GKEK.Phase.mk 0 e)) 0 :=
    hphase.hasFDerivAt.hasLineDerivAt (GKEK.Phase.mk 0 e)
  have hphaseCoord (t : ℝ) : GKEK.Phase.mk x.q (x.p + t • e) = x + t • GKEK.Phase.mk 0 e := by
    apply WithLp.ofLp_injective (p := (2 : ℝ≥0∞))
    apply Prod.ext <;>
      simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hfun : (fun t : ℝ => pslice (x.p + t • e)) =
      (fun t => φ (x + t • GKEK.Phase.mk 0 e)) := by
    funext t
    exact congrArg φ (hphaseCoord t)
  rw [hfun] at hcoord
  have := hcoord.unique hphaseLine
  rw [GKEK.phaseMomentumPartial]
  exact this


private theorem kwcgv_pmp_continuous (φ : GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    Continuous (GKEK.phaseMomentumPartial φ i) := by
  have h1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have heq : GKEK.phaseMomentumPartial φ i =
      fun x => fderiv ℝ φ x (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) :=
    funext fun x => kwcgv_pmp_eq_fderiv φ h1 i x
  rw [heq]
  exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem kwcgv_pmp_compactSupport (φ : GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (i : Fin d) :
    HasCompactSupport (GKEK.phaseMomentumPartial φ i) := by
  have h1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have heq : GKEK.phaseMomentumPartial φ i =
      fun x => fderiv ℝ φ x (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) :=
    funext fun x => kwcgv_pmp_eq_fderiv φ h1 i x
  rw [heq]
  exact hc.fderiv_apply ℝ _

/-! ### `L²` pairings -/

section Pairings

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure α}

private theorem kwcgv_norm_sq_Lp (g : Lp E 2 μ) : ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => real_inner_self_eq_norm_sq _)

private theorem kwcgv_norm_sq_toLp {F : α → E} (hF : MemLp F 2 μ) :
    ‖hF.toLp F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 ∂μ := by
  rw [kwcgv_norm_sq_Lp]
  refine integral_congr_ae ?_
  filter_upwards [hF.coeFn_toLp] with x hx
  rw [hx]

end Pairings

/-! ### Representing Lebesgue pairings by elements of `L²(μ_ε)` -/

private theorem kwcgv_scalarTest_memLp (U : GKEK.Pos d → ℝ) (hU : Continuous U) (ε : ℝ)
    (F : GKEK.Phase d → ℝ) (hFc : Continuous F) (hFs : HasCompactSupport F) :
    MemLp (fun x => F x / GKEK.gibbsDensity U ε x) 2 (GKEK.gibbs U ε) := by
  have := kwcgv_finiteOnCompacts U hU ε
  have hcont : Continuous fun x => F x / GKEK.gibbsDensity U ε x :=
    hFc.div (kwcgv_density_continuous U hU ε) fun x => (kwcgv_density_pos U ε x).ne'
  refine hcont.memLp_of_hasCompactSupport (hFs.mono fun x hx => ?_)
  simp only [Function.mem_support, ne_eq, div_eq_zero_iff, not_or] at hx
  exact hx.1

private theorem kwcgv_exists_scalar_rep (U : GKEK.Pos d → ℝ) (hU : Continuous U) (ε : ℝ)
    (F : GKEK.Phase d → ℝ) (hFc : Continuous F) (hFs : HasCompactSupport F) :
    ∃ p : Lp ℝ 2 (GKEK.gibbs U ε), ∀ a : Lp ℝ 2 (GKEK.gibbs U ε),
      inner ℝ p a = ∫ x, F x * a x := by
  refine ⟨(kwcgv_scalarTest_memLp U hU ε F hFc hFs).toLp _, fun a => ?_⟩
  rw [L2.inner_def]
  have h1 : ∫ x, inner ℝ (((kwcgv_scalarTest_memLp U hU ε F hFc hFs).toLp _ :
        Lp ℝ 2 (GKEK.gibbs U ε)) x) (a x) ∂GKEK.gibbs U ε =
      ∫ x, a x * (F x / GKEK.gibbsDensity U ε x) ∂GKEK.gibbs U ε := by
    refine integral_congr_ae ?_
    filter_upwards [(kwcgv_scalarTest_memLp U hU ε F hFc hFs).coeFn_toLp] with x hx
    rw [hx]
    simp [mul_comm]
  rw [h1, kwcgv_integral_transfer U hU ε]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have := (kwcgv_density_pos U ε x).ne'
  field_simp

private theorem kwcgv_vectorTest_memLp (U : GKEK.Pos d → ℝ) (hU : Continuous U) (ε : ℝ)
    (F : GKEK.Phase d → ℝ) (hFc : Continuous F) (hFs : HasCompactSupport F) (i : Fin d) :
    MemLp (fun x => (F x / GKEK.gibbsDensity U ε x) • (EuclideanSpace.single i (1 : ℝ) :
      GKEK.Pos d)) 2 (GKEK.gibbs U ε) := by
  have := kwcgv_finiteOnCompacts U hU ε
  have hcont : Continuous fun x => (F x / GKEK.gibbsDensity U ε x) •
      (EuclideanSpace.single i (1 : ℝ) : GKEK.Pos d) :=
    (hFc.div (kwcgv_density_continuous U hU ε) fun x => (kwcgv_density_pos U ε x).ne').smul
      continuous_const
  refine hcont.memLp_of_hasCompactSupport (hFs.mono fun x hx => ?_)
  simp only [Function.mem_support, ne_eq, smul_eq_zero, div_eq_zero_iff, not_or] at hx
  exact hx.1.1

private theorem kwcgv_exists_vector_rep (U : GKEK.Pos d → ℝ) (hU : Continuous U) (ε : ℝ)
    (F : GKEK.Phase d → ℝ) (hFc : Continuous F) (hFs : HasCompactSupport F) (i : Fin d) :
    ∃ v : Lp (GKEK.Pos d) 2 (GKEK.gibbs U ε), ∀ g : Lp (GKEK.Pos d) 2 (GKEK.gibbs U ε),
      inner ℝ v g = ∫ x, F x * g x i := by
  refine ⟨(kwcgv_vectorTest_memLp U hU ε F hFc hFs i).toLp _, fun g => ?_⟩
  rw [L2.inner_def]
  have h1 : ∫ x, inner ℝ (((kwcgv_vectorTest_memLp U hU ε F hFc hFs i).toLp _ :
        Lp (GKEK.Pos d) 2 (GKEK.gibbs U ε)) x) (g x) ∂GKEK.gibbs U ε =
      ∫ x, (F x / GKEK.gibbsDensity U ε x) * g x i ∂GKEK.gibbs U ε := by
    refine integral_congr_ae ?_
    filter_upwards [(kwcgv_vectorTest_memLp U hU ε F hFc hFs i).coeFn_toLp] with x hx
    rw [hx, real_inner_smul_left, EuclideanSpace.inner_single_left]
    simp
  rw [h1, kwcgv_integral_transfer U hU ε]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have := (kwcgv_density_pos U ε x).ne'
  field_simp

/-! ### The weak limit of the gradients -/

private theorem kwcgv_hasWeakGradient (U : GKEK.Pos d → ℝ) (hU : Continuous U) (ε : ℝ)
    (f : ℕ → GKEK.Phase d → ℝ) (Gs : ℕ → GKEK.Phase d → GKEK.Pos d)
    (hG : ∀ n, GKEK.HasWeakMomentumGradientOn Set.univ (f n) (Gs n) ∧
      MemLp (Gs n) 2 (GKEK.gibbs U ε))
    (hf : ∀ n, MemLp (f n) 2 (GKEK.gibbs U ε))
    (h : GKEK.Phase d → ℝ) (hh : MemLp h 2 (GKEK.gibbs U ε))
    (hlim : Tendsto (fun n => ∫ x, (f n x - h x) ^ 2 ∂GKEK.gibbs U ε) atTop (𝓝 0))
    (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (g : Lp (GKEK.Pos d) 2 (GKEK.gibbs U ε))
    (hweak : ∀ v : Lp (GKEK.Pos d) 2 (GKEK.gibbs U ε),
      Tendsto (fun n => inner ℝ v ((hG (ψ n)).2.toLp (Gs (ψ n)))) atTop (𝓝 (inner ℝ v g))) :
    GKEK.HasWeakMomentumGradientOn Set.univ h g := by
  have hac := kwcgv_volume_ac U hU ε
  refine ⟨isOpen_univ, ?_, kwcgv_locallyMemLp U hU ε h hh,
    kwcgv_locallyMemLp U hU ε g (Lp.memLp g), ?_⟩
  · rw [Measure.restrict_univ]
    exact (Lp.aestronglyMeasurable g).mono_ac hac
  intro φ hφ _ i
  obtain ⟨hφs, hφc⟩ := hφ
  have hPc := kwcgv_pmp_continuous φ hφs i
  have hPs := kwcgv_pmp_compactSupport φ hφs hφc i
  obtain ⟨pL, hpL⟩ := kwcgv_exists_scalar_rep U hU ε _ hPc hPs
  obtain ⟨vL, hvL⟩ := kwcgv_exists_vector_rep U hU ε φ hφs.continuous hφc i
  let aN : ℕ → Lp ℝ 2 (GKEK.gibbs U ε) := fun n => (hf n).toLp (f n)
  let a : Lp ℝ 2 (GKEK.gibbs U ε) := hh.toLp h
  have hnorm : Tendsto (fun n => ‖aN n - a‖) atTop (𝓝 0) := by
    have h1 : ∀ n, ‖aN n - a‖ ^ 2 = ∫ x, (f n x - h x) ^ 2 ∂GKEK.gibbs U ε := fun n => by
      rw [kwcgv_norm_sq_Lp]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (aN n) a, (hf n).coeFn_toLp, hh.coeFn_toLp] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, Real.norm_eq_abs, sq_abs]
    have h2 : Tendsto (fun n => Real.sqrt (‖aN n - a‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) := by
      simp_rw [h1]
      exact (Real.continuous_sqrt.tendsto 0).comp hlim
    simpa [Real.sqrt_sq (norm_nonneg _)] using h2
  have hA : Tendsto (fun n => inner ℝ pL (aN (ψ n))) atTop (𝓝 (inner ℝ pL a)) := by
    have h1 : Tendsto (fun n => aN (ψ n)) atTop (𝓝 a) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact hnorm.comp hψ.tendsto_atTop
    exact tendsto_const_nhds.inner h1
  have hB : ∀ n, inner ℝ pL (aN n) = -inner ℝ vL ((hG n).2.toLp (Gs n)) := fun n => by
    have h1 := (hG n).1.2.2.2.2 φ ⟨hφs, hφc⟩ (subset_univ _) i
    rw [Measure.restrict_univ] at h1
    have e1 : ∫ x, GKEK.phaseMomentumPartial φ i x * (aN n) x =
        ∫ x, f n x * GKEK.phaseMomentumPartial φ i x := by
      refine integral_congr_ae ?_
      filter_upwards [hac.ae_eq (hf n).coeFn_toLp] with x hx
      rw [hx, mul_comm]
    have e2 : ∫ x, φ x * ((hG n).2.toLp (Gs n) x) i = ∫ x, (Gs n x) i * φ x := by
      refine integral_congr_ae ?_
      filter_upwards [hac.ae_eq (hG n).2.coeFn_toLp] with x hx
      rw [hx, mul_comm]
    rw [hpL, hvL, e1, e2, h1]
  have hC : Tendsto (fun n => inner ℝ pL (aN (ψ n))) atTop (𝓝 (-inner ℝ vL g)) := by
    have h1 : (fun n => inner ℝ pL (aN (ψ n))) =
        fun n => -inner ℝ vL ((hG (ψ n)).2.toLp (Gs (ψ n))) := funext fun n => hB (ψ n)
    rw [h1]
    exact (hweak vL).neg
  have h3 := tendsto_nhds_unique hA hC
  rw [hpL, hvL] at h3
  have e3 : ∫ x, GKEK.phaseMomentumPartial φ i x * a x =
      ∫ x, h x * GKEK.phaseMomentumPartial φ i x := by
    refine integral_congr_ae ?_
    filter_upwards [hac.ae_eq hh.coeFn_toLp] with x hx
    rw [hx, mul_comm]
  have e4 : ∫ x, φ x * (g x) i = ∫ x, (g x) i * φ x :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
  rw [Measure.restrict_univ, ← e3, ← e4]
  exact h3

private theorem kwcgv_weak_limit (U : GKEK.Pos d → ℝ) (hU : Continuous U) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (Cε : ℝ) (f : ℕ → GKEK.Phase d → ℝ)
    (Gs : ℕ → GKEK.Phase d → GKEK.Pos d)
    (hG : ∀ n, GKEK.HasWeakMomentumGradientOn Set.univ (f n) (Gs n) ∧
      MemLp (Gs n) 2 (GKEK.gibbs U ε))
    (hf : ∀ n, MemLp (f n) 2 (GKEK.gibbs U ε))
    (hen : ∀ n, GKEK.kineticEnergy U γ ε (Gs n) ≤ Cε)
    (h : GKEK.Phase d → ℝ) (hh : MemLp h 2 (GKEK.gibbs U ε))
    (hlim : Tendsto (fun n => ∫ x, (f n x - h x) ^ 2 ∂GKEK.gibbs U ε) atTop (𝓝 0)) :
    ∃ G : GKEK.Phase d → GKEK.Pos d, GKEK.HasWeakMomentumGradientOn Set.univ h G ∧
      MemLp G 2 (GKEK.gibbs U ε) ∧ GKEK.kineticEnergy U γ ε G ≤ Cε := by
  have hγε : 0 < γ * ε := mul_pos hγ hε
  let gE : ℕ → Lp (GKEK.Pos d) 2 (GKEK.gibbs U ε) := fun n => (hG n).2.toLp (Gs n)
  have hnorm : ∀ n, γ * ε * ‖gE n‖ ^ 2 ≤ Cε := fun n => by
    simp only [gE]
    rw [kwcgv_norm_sq_toLp (hG n).2]
    exact hen n
  have hC0 : 0 ≤ Cε := (mul_nonneg hγε.le (sq_nonneg _)).trans (hnorm 0)
  let R : ℝ := Real.sqrt (Cε / (γ * ε))
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hRsq : R ^ 2 = Cε / (γ * ε) := Real.sq_sqrt (div_nonneg hC0 hγε.le)
  have hgE : ∀ n, ‖gE n‖ ≤ R := fun n => by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    rw [le_div_iff₀ hγε]
    nlinarith [hnorm n]
  obtain ⟨ψ, g, hψ, hweak⟩ := kwcgv_weakSubseq gE R hgE
  have hgg : ‖g‖ ^ 2 ≤ ‖g‖ * R := by
    have h1 : Tendsto (fun n => inner ℝ g (gE (ψ n))) atTop (𝓝 (inner ℝ g g)) := hweak g
    have h2 : inner ℝ g g ≤ ‖g‖ * R := le_of_tendsto h1 (Filter.Eventually.of_forall fun n =>
      (real_inner_le_norm g _).trans (mul_le_mul_of_nonneg_left (hgE _) (norm_nonneg _)))
    rwa [real_inner_self_eq_norm_sq] at h2
  have hgR : ‖g‖ ≤ R := by
    by_contra hlt
    have hlt' := not_le.mp hlt
    nlinarith [norm_nonneg g]
  refine ⟨g, kwcgv_hasWeakGradient U hU ε f Gs hG hf h hh hlim ψ hψ g hweak, Lp.memLp g, ?_⟩
  change γ * ε * ∫ x, ‖g x‖ ^ 2 ∂GKEK.gibbs U ε ≤ Cε
  rw [← kwcgv_norm_sq_Lp g]
  calc γ * ε * ‖g‖ ^ 2 ≤ γ * ε * R ^ 2 := by gcongr
    _ = Cε := by rw [hRsq]; field_simp

/-! ### Terminal values from the penalty -/

private theorem kwcgv_ae_eq_const (U : GKEK.Pos d → ℝ) (hU : Continuous U) (ε : ℝ)
    (S : Set (GKEK.Phase d)) (hS : IsCompact S) (c : ℝ) (u : ℕ → GKEK.Phase d → ℝ)
    (hu : ∀ n, MemLp (u n) 2 (GKEK.gibbs U ε)) (h : GKEK.Phase d → ℝ)
    (hh : MemLp h 2 (GKEK.gibbs U ε))
    (hlim : Tendsto (fun n => ∫ x, (u n x - h x) ^ 2 ∂GKEK.gibbs U ε) atTop (𝓝 0))
    (κ : ℕ → ℝ) (hκ : Tendsto κ atTop atTop) (Cε : ℝ)
    (hpen : ∀ n, κ n * ∫ x in S, (c - u n x) ^ 2 ∂GKEK.gibbs U ε ≤ Cε) :
    ∀ᵐ x ∂GKEK.gibbs U ε, x ∈ S → h x = c := by
  have hfin : IsFiniteMeasure ((GKEK.gibbs U ε).restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact kwcgv_finite_on_compact U hU ε S hS⟩
  have hle : (GKEK.gibbs U ε).restrict S ≤ GKEK.gibbs U ε := Measure.restrict_le_self
  let ν := (GKEK.gibbs U ε).restrict S
  have hunu : ∀ n, MemLp (fun x => c - u n x) 2 ν := fun n =>
    (memLp_const c).sub ((hu n).mono_measure hle)
  have he : MemLp (fun x => c - h x) 2 ν := (memLp_const c).sub (hh.mono_measure hle)
  have hdiff : ∀ n, MemLp (fun x => u n x - h x) 2 (GKEK.gibbs U ε) := fun n => (hu n).sub hh
  -- the bound at index `n`
  have hbound : ∀ n, ∫ x in S, (c - h x) ^ 2 ∂GKEK.gibbs U ε ≤
      2 * ∫ x, (u n x - h x) ^ 2 ∂GKEK.gibbs U ε +
        2 * ∫ x in S, (c - u n x) ^ 2 ∂GKEK.gibbs U ε := fun n => by
    have h1 : ∫ x in S, (u n x - h x) ^ 2 ∂GKEK.gibbs U ε ≤
        ∫ x, (u n x - h x) ^ 2 ∂GKEK.gibbs U ε :=
      setIntegral_le_integral (hdiff n).integrable_sq
        (Filter.Eventually.of_forall fun x => sq_nonneg _)
    have h2 : ∫ x in S, (c - h x) ^ 2 ∂GKEK.gibbs U ε ≤
        ∫ x in S, (2 * (u n x - h x) ^ 2 + 2 * (c - u n x) ^ 2) ∂GKEK.gibbs U ε :=
      integral_mono he.integrable_sq
        (((hdiff n).mono_measure hle).integrable_sq.const_mul 2 |>.add
          ((hunu n).integrable_sq.const_mul 2))
        fun x => by nlinarith [sq_nonneg (c - h x - 2 * (c - u n x)), sq_nonneg (u n x - h x)]
    rw [integral_add (((hdiff n).mono_measure hle).integrable_sq.const_mul 2)
      ((hunu n).integrable_sq.const_mul 2), integral_const_mul, integral_const_mul] at h2
    linarith
  have hRHS : Tendsto (fun n => 2 * ∫ x, (u n x - h x) ^ 2 ∂GKEK.gibbs U ε +
      2 * (Cε / κ n)) atTop (𝓝 (2 * 0 + 2 * 0)) :=
    (hlim.const_mul 2).add ((tendsto_const_nhds.div_atTop hκ).const_mul 2)
  have hev : ∀ᶠ n in atTop, ∫ x in S, (c - h x) ^ 2 ∂GKEK.gibbs U ε ≤
      2 * ∫ x, (u n x - h x) ^ 2 ∂GKEK.gibbs U ε + 2 * (Cε / κ n) := by
    filter_upwards [hκ.eventually_gt_atTop 0] with n hn
    have h1 : ∫ x in S, (c - u n x) ^ 2 ∂GKEK.gibbs U ε ≤ Cε / κ n := by
      rw [le_div_iff₀ hn]
      linarith [hpen n, mul_comm (κ n) (∫ x in S, (c - u n x) ^ 2 ∂GKEK.gibbs U ε)]
    linarith [hbound n]
  have hJ : ∫ x in S, (c - h x) ^ 2 ∂GKEK.gibbs U ε ≤ 0 := by
    simpa using ge_of_tendsto hRHS hev
  have hJ0 : ∫ x in S, (c - h x) ^ 2 ∂GKEK.gibbs U ε = 0 :=
    le_antisymm hJ (integral_nonneg fun x => sq_nonneg _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) he.integrable_sq).1 hJ0
  have hae' : ∀ᵐ x ∂(GKEK.gibbs U ε).restrict S, (c - h x) ^ 2 = 0 := hae
  rw [ae_restrict_iff' hS.measurableSet] at hae'
  filter_upwards [hae'] with x hx hxS
  have := hx hxS
  rw [sq_eq_zero_iff, sub_eq_zero] at this
  exact this.symm

private theorem kwcgv_kineticEnergy_nonneg (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ)
    (hε : 0 < ε) (G : GKEK.Phase d → GKEK.Pos d) : 0 ≤ GKEK.kineticEnergy U γ ε G :=
  mul_nonneg (mul_nonneg hγ.le hε.le) (integral_nonneg fun _ => sq_nonneg _)

private theorem kwcgv_isCompact_of_domainClosure (D : Set (GKEK.Phase d))
    (hD : IsBoundedLipschitzDomainClosure D) : IsCompact D := by
  obtain ⟨Ω, hΩ, rfl⟩ := hD
  exact Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ.1.closure

private theorem kwcgv_seq_tendsto :
    Tendsto (fun n : ℕ => (⟨(n : ℝ) + 1, by positivity⟩ : {r : ℝ // 0 < r})) atTop atTop := by
  refine tendsto_atTop.2 fun b => (eventually_ge_atTop ⌈b.1⌉₊).mono fun n hn => ?_
  have h1 : b.1 ≤ (n : ℝ) := (Nat.le_ceil b.1).trans (by exact_mod_cast hn)
  exact (Subtype.coe_le_coe.1 (show b.1 ≤ (n : ℝ) + 1 by linarith))

/-- One equation: the gradient limit and the a.e. terminal values. -/
private theorem kwcgv_direction (U : GKEK.Pos d → ℝ) (hU : Continuous U) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (A B : Set (GKEK.Phase d)) (hA : IsCompact A) (hB : IsCompact B)
    (hk : {r : ℝ // 0 < r} → C(GKEK.Phase d, ℝ))
    (Gk : {r : ℝ // 0 < r} → GKEK.Phase d → GKEK.Pos d)
    (hGk : ∀ k, GKEK.HasWeakMomentumGradientOn Set.univ (hk k).1 (Gk k) ∧
      MemLp (Gk k) (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (hfin : ∀ k, MemLp (hk k).1 (2 : ℝ≥0∞) (GKEK.gibbs U ε)) (Cε : ℝ)
    (henergy : ∀ k, GKEK.kineticEnergy U γ ε (Gk k) +
      k.1 * (∫ x in A, (1 - (hk k).1 x) ^ 2 ∂GKEK.gibbs U ε) +
      k.1 * (∫ x in B, ((hk k).1 x) ^ 2 ∂GKEK.gibbs U ε) ≤ Cε)
    (h : GKEK.Phase d → ℝ) (hh : MemLp h (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (hlimit : Tendsto (fun k : {r : ℝ // 0 < r} =>
      ∫ x, ((hk k).1 x - h x) ^ 2 ∂GKEK.gibbs U ε) atTop (𝓝 0)) :
    ∃ G : GKEK.Phase d → GKEK.Pos d, GKEK.HasWeakMomentumGradientOn Set.univ h G ∧
      MemLp G (2 : ℝ≥0∞) (GKEK.gibbs U ε) ∧ GKEK.kineticEnergy U γ ε G ≤ Cε ∧
      (∀ᵐ x ∂GKEK.gibbs U ε, x ∈ interior A → h x = 1) ∧
      ∀ᵐ x ∂GKEK.gibbs U ε, x ∈ interior B → h x = 0 := by
  let kseq : ℕ → {r : ℝ // 0 < r} := fun n => ⟨(n : ℝ) + 1, by positivity⟩
  have hseq : Tendsto kseq atTop atTop := kwcgv_seq_tendsto
  have hκ : Tendsto (fun n => (kseq n).1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n => ∫ x, ((hk (kseq n)).1 x - h x) ^ 2 ∂GKEK.gibbs U ε) atTop
      (𝓝 0) := hlimit.comp hseq
  have hnnA : ∀ k : {r : ℝ // 0 < r}, 0 ≤ k.1 * (∫ x in A, (1 - (hk k).1 x) ^ 2 ∂GKEK.gibbs U ε) :=
    fun k => mul_nonneg k.2.le (integral_nonneg fun x => sq_nonneg _)
  have hnnB : ∀ k : {r : ℝ // 0 < r}, 0 ≤ k.1 * (∫ x in B, ((hk k).1 x) ^ 2 ∂GKEK.gibbs U ε) :=
    fun k => mul_nonneg k.2.le (integral_nonneg fun x => sq_nonneg _)
  have hen : ∀ k, GKEK.kineticEnergy U γ ε (Gk k) ≤ Cε := fun k => by
    linarith [henergy k, hnnA k, hnnB k]
  obtain ⟨G, hG, hGmem, hGen⟩ := kwcgv_weak_limit U hU γ ε hγ hε Cε
    (fun n => (hk (kseq n)).1) (fun n => Gk (kseq n)) (fun n => hGk (kseq n))
    (fun n => hfin (kseq n)) (fun n => hen (kseq n)) h hh hlim
  refine ⟨G, hG, hGmem, hGen, ?_, ?_⟩
  · have := kwcgv_ae_eq_const U hU ε A hA 1 (fun n => (hk (kseq n)).1) (fun n => hfin (kseq n))
      h hh hlim (fun n => (kseq n).1) hκ Cε (fun n => by
        have h0 := kwcgv_kineticEnergy_nonneg U γ ε hγ hε (Gk (kseq n))
        linarith [henergy (kseq n), hnnB (kseq n)])
    filter_upwards [this] with x hx hxi
    exact hx (interior_subset hxi)
  · have := kwcgv_ae_eq_const U hU ε B hB 0 (fun n => (hk (kseq n)).1) (fun n => hfin (kseq n))
      h hh hlim (fun n => (kseq n).1) hκ Cε
      (fun n => by
        have h0 : ∫ x in B, (0 - (hk (kseq n)).1 x) ^ 2 ∂GKEK.gibbs U ε =
            ∫ x in B, ((hk (kseq n)).1 x) ^ 2 ∂GKEK.gibbs U ε := by simp
        have h1 := kwcgv_kineticEnergy_nonneg U γ ε hγ hε (Gk (kseq n))
        rw [h0]
        linarith [henergy (kseq n), hnnA (kseq n)])
    filter_upwards [this] with x hx hxi
    exact hx (interior_subset hxi)

/-- The gradient and a.e. values step in the proof of Lemma (ca:lem:kinetic-weak-capacity) (for the
statement): if the finite-penalty potentials `hk`, `hkStar` with Gibbs-`L²` momentum gradients and
uniformly bounded energy-plus-penalty converge to `h`, `hStar` in `L²(μ_ε)`, then `h` and `hStar`
have Gibbs-`L²` weak momentum gradients with `kineticEnergy ≤ Cε`, and `h = 1`, `hStar = 1` a.e. on
`A°` and `h = 0`, `hStar = 0` a.e. on `B°`. The proof extracts a weakly convergent subsequence of
the gradients in `L²(μ_ε)`, identifies its limit as the weak gradient and uses weak lower
semicontinuity of the norm; the terminal values follow from the `O(1/k)` penalty bound and the
strong `L²` convergence. -/
theorem kineticWeakCapacityGradientAndAEValues {d : ℕ} (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hUlip :
    LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q) (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ q, c *
    ‖q‖ ^ 2 - C ≤ U q) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (A B : {D : Set (GKEK.Phase d) //
    GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D}) (hAB : Disjoint A.1 B.1) (hk hkStar
    : {r : ℝ // 0 < r} → C(GKEK.Phase d, ℝ)) (Gk GStarK : {r : ℝ // 0 < r} → GKEK.Phase d →
    GKEK.Pos d) (hGk : ∀ k, GKEK.HasWeakMomentumGradientOn Set.univ (hk k).1 (Gk k) ∧ MemLp (Gk k)
    (2 : ℝ≥0∞) (GKEK.gibbs U ε)) (hGStarK : ∀ k, GKEK.HasWeakMomentumGradientOn Set.univ (hkStar
    k).1 (GStarK k) ∧ MemLp (GStarK k) (2 : ℝ≥0∞) (GKEK.gibbs U ε)) (hfiniteRateMem : ∀ k, MemLp
    (hk k).1 (2 : ℝ≥0∞) (GKEK.gibbs U ε) ∧ MemLp (hkStar k).1 (2 : ℝ≥0∞) (GKEK.gibbs U ε)) (Cε :
    ℝ) (hCε : 0 ≤ Cε) (henergy : ∀ k, GKEK.kineticEnergy U γ ε (Gk k) + k.1 * (∫ x in A.1, (1 -
    (hk k).1 x) ^ 2 ∂GKEK.gibbs U ε) + k.1 * (∫ x in B.1, ((hk k).1 x) ^ 2 ∂GKEK.gibbs U ε) ≤ Cε ∧
    GKEK.kineticEnergy U γ ε (GStarK k) + k.1 * (∫ x in A.1, (1 - (hkStar k).1 x) ^ 2 ∂GKEK.gibbs
    U ε) + k.1 * (∫ x in B.1, ((hkStar k).1 x) ^ 2 ∂GKEK.gibbs U ε) ≤ Cε) (h hStar : GKEK.Phase d
    → ℝ) (hmem : MemLp h (2 : ℝ≥0∞) (GKEK.gibbs U ε) ∧ MemLp hStar (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (hlimit : Tendsto (fun k : {r : ℝ // 0 < r} => ∫ x, ((hk k).1 x - h x) ^ 2 ∂GKEK.gibbs U ε)
    atTop (𝓝 0) ∧ Tendsto (fun k => ∫ x, ((hkStar k).1 x - hStar x) ^ 2 ∂GKEK.gibbs U ε) atTop (𝓝
    0)) : ∃ G GStar, GKEK.HasWeakMomentumGradientOn Set.univ h G ∧ GKEK.HasWeakMomentumGradientOn
    Set.univ hStar GStar ∧ MemLp G (2 : ℝ≥0∞) (GKEK.gibbs U ε) ∧ MemLp GStar (2 : ℝ≥0∞)
    (GKEK.gibbs U ε) ∧ GKEK.kineticEnergy U γ ε G ≤ Cε ∧ GKEK.kineticEnergy U γ ε GStar ≤ Cε ∧ (∀ᵐ
    x ∂GKEK.gibbs U ε, x ∈ interior A.1 → h x = 1) ∧ (∀ᵐ x ∂GKEK.gibbs U ε, x ∈ interior B.1 → h x
    = 0) ∧ (∀ᵐ x ∂GKEK.gibbs U ε, x ∈ interior A.1 → hStar x = 1) ∧ ∀ᵐ x ∂GKEK.gibbs U ε, x ∈
    interior B.1 → hStar x = 0 := by
  have _hd := hd
  have _hAB := hAB
  have _hU0 := hU0
  have _hUconf := hUconf
  have _hCε := hCε
  have hUc : Continuous U := hUlip.continuous
  have hAc := kwcgv_isCompact_of_domainClosure A.1 A.2
  have hBc := kwcgv_isCompact_of_domainClosure B.1 B.2
  obtain ⟨G, hG, hGm, hGe, hGA, hGB⟩ := kwcgv_direction U hUc γ ε hγ hε A.1 B.1 hAc hBc hk Gk hGk
    (fun k => (hfiniteRateMem k).1) Cε (fun k => (henergy k).1) h hmem.1 hlimit.1
  obtain ⟨G', hG', hGm', hGe', hGA', hGB'⟩ := kwcgv_direction U hUc γ ε hγ hε A.1 B.1 hAc hBc
    hkStar GStarK hGStarK (fun k => (hfiniteRateMem k).2) Cε (fun k => (henergy k).2) hStar
    hmem.2 hlimit.2
  exact ⟨G, G', hG, hG', hGm, hGm', hGe, hGe', hGA, hGB, hGA', hGB'⟩

end GKEK.Internal.Capacity

end
