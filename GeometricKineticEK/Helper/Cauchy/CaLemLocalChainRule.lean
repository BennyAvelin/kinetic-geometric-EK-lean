/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleMollifiedChain
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleNonlinearLimit
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRule.WeightedOnOpen
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRule.OrdinaryOfWeighted
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRule.StationaryLift
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRule.StationaryTensor

import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! # Local kinetic renormalization -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Convolution

namespace GKEK.Internal.Cauchy

/-- A fixed normalized phase bump for Lemma (ca:lem:local-chain-rule). -/
noncomputable def localChainRuleMollifier {d : ℕ} : Phase d → ℝ :=
  (⟨(1 / 2 : ℝ), 1, by norm_num, by norm_num⟩ : ContDiffBump (0 : Phase d)).normed volume

/-- The fixed phase bump is a mollifier for Lemma (ca:lem:local-chain-rule). -/
theorem localChainRuleMollifierIsMollifier {d : ℕ} :
    IsPhaseMollifier (localChainRuleMollifier (d := d)) := by
  let ψ : ContDiffBump (0 : Phase d) :=
    ⟨(1 / 2 : ℝ), 1, by norm_num, by norm_num⟩
  let φ : Phase d → ℝ := ψ.normed volume
  change IsPhaseMollifier φ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by simpa [φ, ψ] using ψ.contDiff_normed,
      by simpa [φ, ψ] using ψ.hasCompactSupport_normed⟩
  · intro x
    simpa [φ, ψ] using ψ.nonneg_normed (μ := volume) x
  · intro x
    simpa [φ, ψ] using ψ.normed_neg (μ := volume) x
  · simpa [φ, ψ] using
      (ψ.tsupport_normed_eq (μ := volume)).subset
  · simpa [φ, ψ] using ψ.integral_normed (μ := volume)

private theorem localChainRuleMomentumFDeriv_eq_of_spatiallySmooth_ae_eq
    {d : ℕ} (O : Set (ℝ × Phase d)) (hO : IsOpen O)
    (f g : ℝ × Phase d → ℝ)
    (hf : ∀ᵐ t : ℝ ∂(volume : Measure ℝ),
      ContDiffOn ℝ 1 (fun x : Phase d => f (t, x)) {x | (t, x) ∈ O})
    (hg : ∀ᵐ t : ℝ ∂(volume : Measure ℝ),
      ContDiffOn ℝ 1 (fun x : Phase d => g (t, x)) {x | (t, x) ∈ O})
    (hfg : f =ᵐ[(volume.prod volume).restrict O] g) :
    (fun z => fderiv ℝ (fun p : Pos d => f (z.1, Phase.mk z.2.q p)) z.2.p) =ᵐ[
      (volume.prod volume).restrict O]
    fun z => fderiv ℝ (fun p : Pos d => g (z.1, Phase.mk z.2.q p)) z.2.p := by
  classical
  let μ : Measure (ℝ × Phase d) := volume.prod volume
  let fO : ℝ × Phase d → ℝ := fun z => if z ∈ O then f z else 0
  let gO : ℝ × Phase d → ℝ := fun z => if z ∈ O then g z else 0
  have hfgOn : ∀ᵐ z ∂μ, z ∈ O → f z = g z :=
    (ae_restrict_iff' hO.measurableSet).mp hfg
  have hfgAll : fO =ᵐ[μ] gO := by
    filter_upwards [hfgOn] with z hz
    by_cases hzo : z ∈ O
    · simp [fO, gO, hzo, hz hzo]
    · simp [fO, gO, hzo]
  have htime : ∀ᵐ t : ℝ ∂(volume : Measure ℝ),
      (fun x : Phase d => fO (t, x)) =ᵐ[volume] fun x => gO (t, x) :=
    Measure.ae_ae_eq_curry_of_prod hfgAll
  have htimeGrad : ∀ᵐ t : ℝ ∂(volume : Measure ℝ),
      ∀ x : Phase d, (t, x) ∈ O →
        fderiv ℝ (fun p : Pos d => f (t, Phase.mk x.q p)) x.p =
          fderiv ℝ (fun p : Pos d => g (t, Phase.mk x.q p)) x.p := by
    filter_upwards [htime, hf, hg] with t ht hfT hgT
    let Ot : Set (Phase d) := {x | (t, x) ∈ O}
    have hOt : IsOpen Ot := hO.preimage (continuous_const.prodMk continuous_id)
    have hslice : (fun x : Phase d => f (t, x)) =ᵐ[volume.restrict Ot]
        fun x => g (t, x) := by
      apply (ae_restrict_iff' hOt.measurableSet).2
      filter_upwards [ht] with x hx
      intro hxOt
      have hxO : (t, x) ∈ O := hxOt
      simpa [fO, gO, Ot, hxO] using hx
    have hEqOn : EqOn (fun x : Phase d => f (t, x)) (fun x => g (t, x)) Ot :=
      Measure.eqOn_open_of_ae_eq hslice hOt hfT.continuousOn hgT.continuousOn
    intro z hzO
    let x : Phase d := z
    let m : Pos d → Phase d := fun p => Phase.mk x.q p
    let V : Set (Pos d) := {p | (t, m p) ∈ O}
    have hm : Continuous m := by
      change Continuous (fun p => WithLp.toLp 2 (x.q, p))
      have hmc : ContDiff ℝ ∞ (fun p : Pos d => WithLp.toLp 2 (x.q, p)) :=
        WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
      exact hmc.continuous
    have hV : IsOpen V := hO.preimage (continuous_const.prodMk hm)
    have hxV : x.p ∈ V := by
      change (t, Phase.mk x.q x.p) ∈ O
      have hx : Phase.mk x.q x.p = x := by
        apply (WithLp.equiv 2 (Pos d × Pos d)).injective
        rfl
      simpa [x, hx] using hzO
    let F : Pos d → ℝ := fun p => f (t, m p)
    let H : Pos d → ℝ := fun p => g (t, m p)
    have hFH : F =ᶠ[𝓝 x.p] H := by
      filter_upwards [hV.mem_nhds hxV] with p hp
      exact hEqOn (by simpa [V, Ot] using hp)
    have hFcd : ContDiffOn ℝ 1 F V := by
      exact hfT.comp (((WithLp.contDiff_toLp.comp
        (contDiff_const.prodMk contDiff_id)).of_le
          (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffOn) (by
          intro p hp
          exact hp)
    have hHcd : ContDiffOn ℝ 1 H V := by
      exact hgT.comp (((WithLp.contDiff_toLp.comp
        (contDiff_const.prodMk contDiff_id)).of_le
          (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffOn) (by
          intro p hp
          exact hp)
    have hFderiv : DifferentiableAt ℝ F x.p :=
      (hFcd.contDiffAt (hV.mem_nhds hxV)).differentiableAt
        (by norm_num : (1 : ℕ∞ω) ≠ 0)
    have hHderiv : DifferentiableAt ℝ H x.p :=
      (hHcd.contDiffAt (hV.mem_nhds hxV)).differentiableAt
        (by norm_num : (1 : ℕ∞ω) ≠ 0)
    have hFd : HasFDerivAt F (fderiv ℝ F x.p) x.p := hFderiv.hasFDerivAt
    have hHd : HasFDerivAt H (fderiv ℝ H x.p) x.p := hHderiv.hasFDerivAt
    have hFd' : HasFDerivAt F (fderiv ℝ H x.p) x.p := hHd.congr_of_eventuallyEq hFH
    have hderiv : fderiv ℝ F x.p = fderiv ℝ H x.p := (hFd'.unique hFd).symm
    simpa [x, m, F, H] using hderiv
  have htimeGradi : ∀ᵐ t : ℝ ∂(volume : Measure ℝ),
      ∀ x : Phase d, (t, x) ∈ O →
        fderiv ℝ (fun p : Pos d => f (t, Phase.mk x.q p)) x.p =
          fderiv ℝ (fun p : Pos d => g (t, Phase.mk x.q p)) x.p := htimeGrad
  have hgradAll : ∀ᵐ z ∂μ, ∀ x : Phase d, (z.1, x) ∈ O →
      fderiv ℝ (fun p : Pos d => f (z.1, Phase.mk x.q p)) x.p =
        fderiv ℝ (fun p : Pos d => g (z.1, Phase.mk x.q p)) x.p := by
    simpa [μ] using
      (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
        (ν := (volume : Measure (Phase d)))).ae htimeGradi
  have hgradImp : ∀ᵐ z ∂μ, z ∈ O →
      fderiv ℝ (fun p : Pos d => f (z.1, Phase.mk z.2.q p)) z.2.p =
        fderiv ℝ (fun p : Pos d => g (z.1, Phase.mk z.2.q p)) z.2.p := by
    filter_upwards [hgradAll] with z hz
    intro hzO
    exact hz z.2 hzO
  exact (ae_restrict_iff' hO.measurableSet).2 hgradImp

private theorem localChainRuleGradP_eq_of_spatiallySmooth_ae_eq
    {d : ℕ} (O : Set (ℝ × Phase d)) (hO : IsOpen O)
    (f g : ℝ × Phase d → ℝ)
    (hf : ∀ᵐ t : ℝ ∂(volume : Measure ℝ),
      ContDiffOn ℝ 1 (fun x : Phase d => f (t, x)) {x | (t, x) ∈ O})
    (hg : ∀ᵐ t : ℝ ∂(volume : Measure ℝ),
      ContDiffOn ℝ 1 (fun x : Phase d => g (t, x)) {x | (t, x) ∈ O})
    (hfg : f =ᵐ[(volume.prod volume).restrict O] g) :
    gradP f =ᵐ[(volume.prod volume).restrict O] gradP g := by
  have hfd := localChainRuleMomentumFDeriv_eq_of_spatiallySmooth_ae_eq
    O hO f g hf hg hfg
  filter_upwards [hfd] with z hz
  apply (InnerProductSpace.toDual ℝ (Pos d)).injective
  change (InnerProductSpace.toDual ℝ (Pos d))
      (gradient (fun p : Pos d => f (z.1, Phase.mk z.2.q p)) z.2.p) =
    (InnerProductSpace.toDual ℝ (Pos d))
      (gradient (fun p : Pos d => g (z.1, Phase.mk z.2.q p)) z.2.p)
  rw [toDual_gradient, toDual_gradient]
  exact hz

private theorem localChainRuleRepresentativeGradientAgreement {d : ℕ}
    (K K₁ : Set (ℝ × Phase d)) (hK : IsCompact K) (hK₁ : IsCompact K₁)
    (hKO : K ⊆ interior K₁)
    (v raw : ℝ × Phase d → ℝ)
    (hv : ∀ t, ContDiff ℝ ∞ (fun x : Phase d => v (t, x)))
    (hraw : ∀ᵐ t : ℝ ∂(volume : Measure ℝ),
      ContDiffOn ℝ ∞ (fun x : Phase d => raw (t, x))
        {x | (t, x) ∈ interior K₁})
    (hrep : v =ᵐ[(volume.prod volume).restrict K₁] raw) :
    GKEK.gradP v =ᵐ[(volume.prod volume).restrict K] GKEK.gradP raw := by
  let O : Set (ℝ × Phase d) := interior K₁
  have hO : IsOpen O := isOpen_interior
  have hKsub : K ⊆ O := hKO
  have hK₁meas : MeasurableSet K₁ := hK₁.measurableSet
  have hOsub : O ⊆ K₁ := interior_subset
  have hrepBase : ∀ᵐ z ∂(volume.prod volume), z ∈ K₁ → v z = raw z :=
    (ae_restrict_iff' hK₁meas).mp hrep
  have hrepO : v =ᵐ[(volume.prod volume).restrict O] raw := by
    apply (ae_restrict_iff' hO.measurableSet).2
    filter_upwards [hrepBase] with z hz hzO
    exact hz (hOsub hzO)
  have hvO : ∀ᵐ t : ℝ ∂(volume : Measure ℝ),
      ContDiffOn ℝ 1 (fun x : Phase d => v (t, x)) {x | (t, x) ∈ O} := by
    filter_upwards [] with t
    exact ((hv t).of_le (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffOn
  have hrawO : ∀ᵐ t : ℝ ∂(volume : Measure ℝ),
      ContDiffOn ℝ 1 (fun x : Phase d => raw (t, x)) {x | (t, x) ∈ O} := by
    filter_upwards [hraw] with t ht
    exact (ht.of_le (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).mono fun x hx => hx
  have hgradO := localChainRuleGradP_eq_of_spatiallySmooth_ae_eq
    O hO v raw hvO hrawO hrepO
  have hgradBase : ∀ᵐ z ∂(volume.prod volume), z ∈ O →
      GKEK.gradP v z = GKEK.gradP raw z :=
    (ae_restrict_iff' hO.measurableSet).mp hgradO
  apply (ae_restrict_iff' hK.measurableSet).2
  filter_upwards [hgradBase] with z hz hzK
  exact hz (hKsub hzK)

private theorem localChainRuleMollifySpatiallySmoothOnCompactAe {d : ℕ}
    (I : Set ℝ) (D : Set (Phase d)) (hI : IsOpen I) (hD : IsOpen D)
    (K : Set (ℝ × Phase d)) (hKD : K ⊆ I ×ˢ D)
    (u : ℝ × Phase d → ℝ)
    (hu : LocallyIntegrableOn u (I ×ˢ D) (volume.prod volume))
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (hδ : ∀ z ∈ K, Metric.closedBall z.2 δ.1 ⊆ D) :
    ∀ᵐ t : ℝ ∂(volume : Measure ℝ),
      ContDiffOn ℝ ∞ (fun x : Phase d => spacetimePhaseMollify φ δ u t x)
        {x | (t, x) ∈ interior K} := by
  have hslice := aeLocallyIntegrableOnTimeSlice I D hI hD u hu
  have hslice' : ∀ᵐ t : ℝ ∂(volume : Measure ℝ),
      t ∈ I → LocallyIntegrableOn (fun x : Phase d => u (t, x)) D volume :=
    (ae_restrict_iff' hI.measurableSet).mp hslice
  filter_upwards [hslice'] with t ht
  by_cases htI : t ∈ I
  · have hsm := phaseMollify_contDiffOn_phaseδInterior D hD φ hφ δ
      (fun x : Phase d => u (t, x)) (ht htI)
    have hsub : {x : Phase d | (t, x) ∈ interior K} ⊆ phaseδInterior D δ.1 := by
      intro x hx
      change Metric.closedBall x δ.1 ⊆ D
      exact hδ (t, x) (interior_subset hx)
    simpa [spacetimePhaseMollify] using hsm.mono hsub
  · have hEmpty : {x : Phase d | (t, x) ∈ interior K} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hx
      exact htI (hKD (interior_subset hx)).1
    simp [hEmpty]

private theorem localChainRuleShrinkingMollifierRadii {d : ℕ}
    (D : Set (Phase d)) (hD : IsOpen D)
    (K : Set (ℝ × Phase d)) (hK : IsCompact K)
    (hKD : Prod.snd '' K ⊆ D) :
    ∃ δ : ℕ → {r : ℝ // 0 < r},
      Tendsto (fun n => (δ n).1) atTop (𝓝 0) ∧
        ∀ n, ∀ z ∈ K, Metric.closedBall z.2 (δ n).1 ⊆ D := by
  let P : Set (Phase d) := Prod.snd '' K
  have hP : IsCompact P := hK.image continuous_snd
  obtain ⟨ρ, hρ, hρD⟩ := hP.exists_cthickening_subset_open hD hKD
  let δ : ℕ → {r : ℝ // 0 < r} := fun n =>
    ⟨ρ / (n + 1), div_pos hρ (by positivity)⟩
  have hlim : Tendsto (fun n => (δ n).1) atTop (𝓝 0) := by
    convert tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ρ using 1 <;>
      simp [δ, div_eq_mul_inv]
  refine ⟨δ, hlim, ?_⟩
  intro n z hz x hx
  apply hρD
  apply Metric.mem_cthickening_of_dist_le x z.2 ρ P ⟨z, hz, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have hle : (δ n).1 ≤ ρ := by
    dsimp [δ]
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 n
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    nlinarith [hρ]
  exact le_trans hx hle

private theorem localChainRuleCompactProductNeighborhood {d : ℕ}
    (I : Set ℝ) (D : Set (Phase d)) (hI : IsOpen I) (hD : IsOpen D)
    (K : Set (ℝ × Phase d)) (hK : IsCompact K) (hKO : K ⊆ I ×ˢ D) :
    ∃ K₁ : Set (ℝ × Phase d), IsCompact K₁ ∧ K ⊆ interior K₁ ∧
      K₁ ⊆ I ×ˢ D ∧
      ∃ δ : ℕ → {r : ℝ // 0 < r},
        Tendsto (fun n => (δ n).1) atTop (𝓝 0) ∧
          ∀ n, ∀ z ∈ K₁, Metric.closedBall z.2 (δ n).1 ⊆ D := by
  have hO : IsOpen (I ×ˢ D) := hI.prod hD
  obtain ⟨r, hr, hrsub⟩ := hK.exists_cthickening_subset_open hO hKO
  let K₁ : Set (ℝ × Phase d) := Metric.cthickening (r / 2) K
  have hK₁compact : IsCompact K₁ := hK.cthickening
  have hK₁inside : K₁ ⊆ I ×ˢ D := by
    exact (Metric.cthickening_mono (by linarith) K).trans hrsub
  have hKinterior : K ⊆ interior K₁ := by
    have hself : K ⊆ Metric.thickening (r / 4) K :=
      Metric.self_subset_thickening (by positivity) K
    have hthick : Metric.thickening (r / 4) K ⊆ interior K₁ := by
      exact (Metric.thickening_subset_interior_cthickening (r / 4) K).trans
        (interior_mono (Metric.cthickening_mono (by linarith) K))
    exact hself.trans hthick
  have hP : Prod.snd '' K₁ ⊆ D := by
    rintro x ⟨z, hz, rfl⟩
    exact (hK₁inside hz).2
  obtain ⟨δ, hδlim, hδ⟩ :=
    localChainRuleShrinkingMollifierRadii D hD K₁ hK₁compact hP
  exact ⟨K₁, hK₁compact, hKinterior, hK₁inside, δ, hδlim, hδ⟩

private theorem localChainRuleGradP_mul_eq_of_momentumFDeriv {d : ℕ}
    (ρ : Phase d → ℝ) (F H : ℝ × Phase d → ℝ) (z : ℝ × Phase d)
    (hval : F z = H z)
    (hderiv : fderiv ℝ (fun p : Pos d => F (z.1, Phase.mk z.2.q p)) z.2.p =
      fderiv ℝ (fun p : Pos d => H (z.1, Phase.mk z.2.q p)) z.2.p)
    (hF : DifferentiableAt ℝ (fun p : Pos d => F (z.1, Phase.mk z.2.q p)) z.2.p)
    (hH : DifferentiableAt ℝ (fun p : Pos d => H (z.1, Phase.mk z.2.q p)) z.2.p)
    (hρ : DifferentiableAt ℝ (fun p : Pos d => ρ (Phase.mk z.2.q p)) z.2.p) :
    gradP (fun y => F y * ρ y.2) z = gradP (fun y => H y * ρ y.2) z := by
  let a : Pos d → ℝ := fun p => F (z.1, Phase.mk z.2.q p)
  let b : Pos d → ℝ := fun p => H (z.1, Phase.mk z.2.q p)
  let c : Pos d → ℝ := fun p => ρ (Phase.mk z.2.q p)
  have hp : Phase.mk z.2.q z.2.p = z.2 := by
    apply (WithLp.equiv 2 (Pos d × Pos d)).injective
    rfl
  have hval' : a z.2.p = b z.2.p := by simpa [a, b, hp] using hval
  have hderiv' : fderiv ℝ a z.2.p = fderiv ℝ b z.2.p := hderiv
  have hval'' : F (z.1, Phase.mk z.2.q z.2.p) =
      H (z.1, Phase.mk z.2.q z.2.p) := by rw [hp]; exact hval
  have hprod : fderiv ℝ (a * c) z.2.p = fderiv ℝ (b * c) z.2.p := by
    rw [fderiv_mul hF hρ, fderiv_mul hH hρ]
    rw [hval'', hderiv]
  apply (InnerProductSpace.toDual ℝ (Pos d)).injective
  change (InnerProductSpace.toDual ℝ (Pos d))
      (gradient (fun p : Pos d => F (z.1, Phase.mk z.2.q p) *
        ρ (Phase.mk z.2.q p)) z.2.p) =
    (InnerProductSpace.toDual ℝ (Pos d))
      (gradient (fun p : Pos d => H (z.1, Phase.mk z.2.q p) *
        ρ (Phase.mk z.2.q p)) z.2.p)
  rw [toDual_gradient, toDual_gradient]
  change fderiv ℝ (a * c) z.2.p = fderiv ℝ (b * c) z.2.p
  exact hprod

private theorem localChainRuleWeightedTestGrad_eq_ae {d : ℕ}
    (O K : Set (ℝ × Phase d)) (hO : IsOpen O) (hK : IsCompact K)
    (hKO : K ⊆ O) (F H : ℝ × Phase d → ℝ)
    (hF : ∀ᵐ t : ℝ ∂(volume : Measure ℝ),
      ContDiffOn ℝ 1 (fun x : Phase d => F (t, x)) {x | (t, x) ∈ O})
    (hH : ∀ᵐ t : ℝ ∂(volume : Measure ℝ),
      ContDiffOn ℝ 1 (fun x : Phase d => H (t, x)) {x | (t, x) ∈ O})
    (hFH : F =ᵐ[(volume.prod volume).restrict O] H)
    (U : Pos d → ℝ) (ε : ℝ) :
    gradP (fun z => F z * GKEK.gibbsDensity U ε z.2) =ᵐ[
      (volume.prod volume).restrict K]
    gradP (fun z => H z * GKEK.gibbsDensity U ε z.2) := by
  classical
  let μ : Measure (ℝ × Phase d) := volume.prod volume
  let ρ : Phase d → ℝ := fun x => GKEK.gibbsDensity U ε x
  have hfd := localChainRuleMomentumFDeriv_eq_of_spatiallySmooth_ae_eq
    O hO F H hF hH hFH
  have hfdImp : ∀ᵐ z ∂μ, z ∈ O →
      fderiv ℝ (fun p : Pos d => F (z.1, Phase.mk z.2.q p)) z.2.p =
        fderiv ℝ (fun p : Pos d => H (z.1, Phase.mk z.2.q p)) z.2.p :=
    (ae_restrict_iff' hO.measurableSet).mp hfd
  have hFHEq : ∀ᵐ z ∂μ, z ∈ O → F z = H z :=
    (ae_restrict_iff' hO.measurableSet).mp hFH
  have hFae : ∀ᵐ z ∂μ,
      ContDiffOn ℝ 1 (fun x : Phase d => F (z.1, x)) {x | (z.1, x) ∈ O} := by
    exact (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (Phase d)))).ae hF
  have hHae : ∀ᵐ z ∂μ,
      ContDiffOn ℝ 1 (fun x : Phase d => H (z.1, x)) {x | (z.1, x) ∈ O} := by
    exact (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (Phase d)))).ae hH
  have hgradImp : ∀ᵐ z ∂μ, z ∈ K →
      gradP (fun y => F y * GKEK.gibbsDensity U ε y.2) z =
        gradP (fun y => H y * GKEK.gibbsDensity U ε y.2) z := by
    filter_upwards [hfdImp, hFHEq, hFae, hHae] with z hfdz hFHz hFz hHz hzK
    have hzO : z ∈ O := hKO hzK
    have hOt : IsOpen {x : Phase d | (z.1, x) ∈ O} :=
      hO.preimage (continuous_const.prodMk continuous_id)
    have hzOt : z.2 ∈ {x : Phase d | (z.1, x) ∈ O} := hzO
    have hFc : ContDiffAt ℝ 1 (fun x : Phase d => F (z.1, x)) z.2 :=
      hFz.contDiffAt (hOt.mem_nhds hzOt)
    have hHc : ContDiffAt ℝ 1 (fun x : Phase d => H (z.1, x)) z.2 :=
      hHz.contDiffAt (hOt.mem_nhds hzOt)
    have hFd : DifferentiableAt ℝ
        (fun p : Pos d => F (z.1, Phase.mk z.2.q p)) z.2.p := by
      have hmap : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk z.2.q p) := by
        change ContDiff ℝ ∞ (fun p : Pos d => WithLp.toLp 2 (z.2.q, p))
        exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
      have hmap1 : ContDiffAt ℝ 1 (fun p : Pos d => Phase.mk z.2.q p) z.2.p :=
        (hmap.contDiffAt (x := z.2.p)).of_le
          (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
      have hslice := ContDiffAt.fun_comp
        (f := fun p : Pos d => Phase.mk z.2.q p)
        (g := fun x : Phase d => F (z.1, x)) z.2.p hFc hmap1
      exact hslice.differentiableAt (by norm_num)
    have hHd : DifferentiableAt ℝ
        (fun p : Pos d => H (z.1, Phase.mk z.2.q p)) z.2.p := by
      have hmap : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk z.2.q p) := by
        change ContDiff ℝ ∞ (fun p : Pos d => WithLp.toLp 2 (z.2.q, p))
        exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
      have hmap1 : ContDiffAt ℝ 1 (fun p : Pos d => Phase.mk z.2.q p) z.2.p :=
        (hmap.contDiffAt (x := z.2.p)).of_le
          (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
      have hslice := ContDiffAt.fun_comp
        (f := fun p : Pos d => Phase.mk z.2.q p)
        (g := fun x : Phase d => H (z.1, x)) z.2.p hHc hmap1
      exact hslice.differentiableAt (by norm_num)
    have hρd : DifferentiableAt ℝ
        (fun p : Pos d => ρ (Phase.mk z.2.q p)) z.2.p := by
      change DifferentiableAt ℝ
        (fun p : Pos d => Real.exp (-(U z.2.q + ‖p‖ ^ 2 / 2) / ε)) z.2.p
      have hnorm : ContDiff ℝ ∞ (fun p : Pos d => ‖p‖ ^ 2) := by
        have heq : (fun p : Pos d => ‖p‖ ^ 2) = fun p => inner ℝ p p := by
          funext p
          exact (real_inner_self_eq_norm_sq p).symm
        rw [heq]
        exact contDiff_inner.comp (contDiff_id.prodMk contDiff_id)
      have hinside : DifferentiableAt ℝ
          (fun p : Pos d => -(U z.2.q + ‖p‖ ^ 2 / 2) / ε) z.2.p := by
        have hsq : DifferentiableAt ℝ (fun p : Pos d => ‖p‖ ^ 2) z.2.p :=
          (hnorm.contDiffAt (x := z.2.p)).differentiableAt (by norm_num)
        fun_prop
      exact Real.differentiable_exp.differentiableAt.comp z.2.p hinside
    exact localChainRuleGradP_mul_eq_of_momentumFDeriv ρ F H z
      (hFHz hzO) (hfdz hzO) hFd hHd hρd
  exact (ae_restrict_iff' hK.measurableSet).2 hgradImp

private theorem localChainRuleRepresentativeWeightedTestGradientAgreement {d : ℕ}
    (K K₁ : Set (ℝ × Phase d)) (hK : IsCompact K) (hK₁ : IsCompact K₁)
    (hKO : K ⊆ interior K₁)
    (v raw : ℝ × Phase d → ℝ)
    (hv : ∀ t, ContDiff ℝ ∞ (fun x : Phase d => v (t, x)))
    (hraw : ∀ᵐ t : ℝ ∂(volume : Measure ℝ),
      ContDiffOn ℝ ∞ (fun x : Phase d => raw (t, x))
        {x | (t, x) ∈ interior K₁})
    (hrep : v =ᵐ[(volume.prod volume).restrict K₁] raw)
    (ψ : ℝ × Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (U : Pos d → ℝ) (ε : ℝ) :
    GKEK.gradP (fun z => ψ z * deriv β (v z) * GKEK.gibbsDensity U ε z.2) =ᵐ[
      (volume.prod volume).restrict K]
    GKEK.gradP (fun z => ψ z * deriv β (raw z) * GKEK.gibbsDensity U ε z.2) := by
  let O : Set (ℝ × Phase d) := interior K₁
  let F : ℝ × Phase d → ℝ := fun z => ψ z * deriv β (v z)
  let H : ℝ × Phase d → ℝ := fun z => ψ z * deriv β (raw z)
  have hO : IsOpen O := isOpen_interior
  have hKsub : K ⊆ O := hKO
  have hK₁meas : MeasurableSet K₁ := hK₁.measurableSet
  have hOsub : O ⊆ K₁ := interior_subset
  have hrepBase : ∀ᵐ z ∂(volume.prod volume), z ∈ K₁ → v z = raw z :=
    (ae_restrict_iff' hK₁meas).mp hrep
  have hrepO : v =ᵐ[(volume.prod volume).restrict O] raw := by
    apply (ae_restrict_iff' hO.measurableSet).2
    filter_upwards [hrepBase] with z hz hzO
    exact hz (hOsub hzO)
  have hF : ∀ᵐ t : ℝ ∂(volume : Measure ℝ),
      ContDiffOn ℝ 1 (fun x : Phase d => F (t, x)) {x | (t, x) ∈ O} := by
    filter_upwards [] with t
    have hψt : ContDiff ℝ ∞ (fun x : Phase d => ψ (t, x)) := by
      exact hψ.1.comp (contDiff_const.prodMk contDiff_id)
    have hvt : ContDiff ℝ ∞ (fun x : Phase d => v (t, x)) := hv t
    have hβ' : ContDiff ℝ 1 (deriv β) := hβ.deriv'
    have hFglobal : ContDiff ℝ 1 (fun x : Phase d => ψ (t, x) * deriv β (v (t, x))) := by
      exact (hψt.of_le (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).mul
        (hβ'.comp (hvt.of_le (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))))
    exact hFglobal.contDiffOn
  have hH : ∀ᵐ t : ℝ ∂(volume : Measure ℝ),
      ContDiffOn ℝ 1 (fun x : Phase d => H (t, x)) {x | (t, x) ∈ O} := by
    filter_upwards [hraw] with t hrawt
    have hψt : ContDiff ℝ ∞ (fun x : Phase d => ψ (t, x)) := by
      exact hψ.1.comp (contDiff_const.prodMk contDiff_id)
    have hψOn : ContDiffOn ℝ 1 (fun x : Phase d => ψ (t, x))
        {x | (t, x) ∈ O} :=
      ((hψt.of_le (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffOn)
    have hβ' : ContDiff ℝ 1 (deriv β) := hβ.deriv'
    have hrawt1 : ContDiffOn ℝ 1 (fun x : Phase d => raw (t, x))
        {x | (t, x) ∈ O} :=
      hrawt.of_le (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    have hβraw : ContDiffOn ℝ 1 (fun x : Phase d => deriv β (raw (t, x)))
        {x | (t, x) ∈ O} := hβ'.fun_comp_contDiffOn hrawt1
    exact hψOn.mul hβraw
  have hFH : F =ᵐ[(volume.prod volume).restrict O] H := by
    apply (ae_restrict_iff' hO.measurableSet).2
    filter_upwards [hrepBase] with z hz hzO
    simp only [F, H]
    rw [hz (hOsub hzO)]
  exact localChainRuleWeightedTestGrad_eq_ae O K hO hK hKsub F H hF hH hFH U ε

private theorem localChainRuleIntegralLimitOfL1
    {α : Type*} [MeasurableSpace α] (μ ν : Measure α) (C : NNReal)
    (hν : ν ≤ (C : ℝ≥0∞) • μ) (f : α → ℝ) (F : ℕ → α → ℝ)
    (hf : Integrable f ν)
    (hconv : Tendsto (fun n => eLpNorm (fun x => F n x - f x) 1 μ)
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, F n x ∂ν) atTop (𝓝 (∫ x, f x ∂ν)) := by
  have hupper : Tendsto
      (fun n => (C : ℝ≥0∞) * eLpNorm (fun x => F n x - f x) 1 μ) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hconv (Or.inr ENNReal.coe_ne_top)
  have hbound (n : ℕ) : eLpNorm (fun x => F n x - f x) 1 ν ≤
      (C : ℝ≥0∞) * eLpNorm (fun x => F n x - f x) 1 μ := by
    simpa [ENNReal.smul_def] using
      (eLpNorm_le_of_measure_le_smul hν
        (f := fun x => F n x - f x) (p := (1 : ℝ≥0∞)))
  have hconvν : Tendsto (fun n => eLpNorm (fun x => F n x - f x) 1 ν)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.Eventually.of_forall fun _ => bot_le)
      (Filter.Eventually.of_forall hbound)
  have hsmall : ∀ᶠ n : ℕ in atTop,
      eLpNorm (fun x => F n x - f x) 1 ν < 1 :=
    hconvν.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
  have hdiff : ∀ᶠ n : ℕ in atTop, Integrable (fun x => F n x - f x) ν := by
    filter_upwards [hsmall] with n hn
    rw [← memLp_one_iff_integrable]
    rw [memLp_iff]
    exact hn.trans ENNReal.one_lt_top
  have hF : ∀ᶠ n : ℕ in atTop, Integrable (F n) ν := by
    filter_upwards [hdiff] with n hn
    have hsum := hn.add hf
    convert hsum using 1
    ext x
    simp
  exact tendsto_integral_of_L1' f hF hconvν

private theorem localChainRuleIntegralLimitOfBoundedL1
    {α : Type*} [MeasurableSpace α] (μ ν : Measure α) (C : NNReal)
    (hν : ν ≤ (C : ℝ≥0∞) • μ) (a : α → ℝ) (f : α → ℝ)
    (F : ℕ → α → ℝ) (ha : MemLp a (⊤ : ℝ≥0∞) μ)
    (hf : Integrable (fun x => a x * f x) ν)
    (hconv : Tendsto (fun n => eLpNorm (fun x => F n x - f x) 1 μ)
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, a x * F n x ∂ν) atTop
      (𝓝 (∫ x, a x * f x ∂ν)) := by
  have hsmall : ∀ᶠ n : ℕ in atTop,
      eLpNorm (fun x => F n x - f x) 1 μ < 1 :=
    hconv.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
  have hdiff : ∀ᶠ n : ℕ in atTop, MemLp (fun x => F n x - f x) 1 μ := by
    filter_upwards [hsmall] with n hn
    rw [memLp_iff]
    exact hn.trans ENNReal.one_lt_top
  have hbound : ∀ᶠ n : ℕ in atTop,
      eLpNorm (fun x => a x * (F n x - f x)) 1 μ ≤
        eLpNorm a ⊤ μ * eLpNorm (fun x => F n x - f x) 1 μ := by
    filter_upwards [hdiff] with n hn
    simpa using (eLpNorm_le_eLpNorm_top_mul_eLpNorm_of_pos
      (1 : ℝ≥0∞) (fun x y : ℝ => x * y) (1 : NNReal) continuous_mul
      (f := a) (g := fun x => F n x - f x)
      (Filter.Eventually.of_forall fun _ => by simp) (by norm_num))
  have hupper : Tendsto
      (fun n => eLpNorm a ⊤ μ * eLpNorm (fun x => F n x - f x) 1 μ)
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hconv (Or.inr ha.eLpNorm_ne_top)
  have hscaled : Tendsto
      (fun n => eLpNorm (fun x => a x * (F n x - f x)) 1 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.Eventually.of_forall fun _ => bot_le) hbound
  have hconv' : Tendsto
      (fun n => eLpNorm ((fun x => a x * F n x) - (fun x => a x * f x)) 1 μ)
      atTop (𝓝 0) := by
    apply hscaled.congr'
    filter_upwards with n
    congr 1
    funext x
    rw [mul_sub]
    rfl
  exact localChainRuleIntegralLimitOfL1 μ ν C hν (fun x => a x * f x)
    (fun n x => a x * F n x) hf hconv'

private theorem localChainRuleMollifiedWitnessSequence {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (direction : GKEK.KineticOperatorDirection)
    (I : Set ℝ) (D : Set (Phase d)) (hI : IsOpen I) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (Phase.q '' D) U)
    (K K₁ : Set (ℝ × Phase d)) (hK : IsCompact K) (hK₁ : IsCompact K₁)
    (hKK₁ : K ⊆ interior K₁) (hK₁D : K₁ ⊆ I ×ˢ D)
    (u s : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hEq : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ I ×ˢ D →
      GKEK.OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε u ψ =
        ∫ z in I ×ˢ D, s z * ψ z ∂(volume.prod volume))
    (hbounded : GKEK.LocallyEssentiallyBoundedOn (volume.prod volume)
      (I ×ˢ D) u)
    (hs : LocallyMemLpOn (volume.prod volume) (I ×ˢ D) s)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn (I ×ˢ D) u G)
    (hGmem : LocallyMemLpOn (volume.prod volume) (I ×ˢ D) G)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : ℕ → {r : ℝ // 0 < r})
    (hδ : ∀ n, ∀ z ∈ K₁, Metric.closedBall z.2 (δ n).1 ⊆ D)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (ψ : ℝ × Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hψK : tsupport ψ ⊆ K) :
    ∃ v : ℕ → ℝ × Phase d → ℝ,
      (∀ n, ∀ᵐ z ∂(volume.restrict K₁),
        v n z = spacetimePhaseMollify φ (δ n) u z.1 z.2) ∧
      (∀ n t, ContDiff ℝ ∞ (fun x : Phase d => v n (t, x))) ∧
      (∀ n,
        ∫ z in K, β (v n z) *
          (-GKEK.dT ψ z - GKEK.gibbsAdjointTestOperator direction U γ ε ψ z)
            ∂(volume.prod (GKEK.gibbs U ε)) +
          γ * ε * ∫ z in K,
            ψ z * deriv (deriv β) (v n z) * ‖GKEK.gradP (v n) z‖ ^ 2
              ∂(volume.prod (GKEK.gibbs U ε)) =
        ∫ z in K, ψ z * deriv β (v n z) *
          (spacetimePhaseMollify φ (δ n) s z.1 z.2 -
            commutator u direction γ φ (δ n) z.1 z.2)
            ∂(volume.prod (GKEK.gibbs U ε)) -
          (if direction = .forward then 1 else -1) *
            ∫ z in K,
              inner ℝ (forceCommutator U φ (δ n) u z.1 z.2)
                (GKEK.gradP
                  (fun y => ψ y * deriv β (v n y) *
                    GKEK.gibbsDensity U ε y.2) z)
                ∂(volume.prod volume)) ∧
      (∀ n, GKEK.gradP (v n) =ᵐ[(volume.prod volume).restrict K]
        GKEK.gradP (fun z => spacetimePhaseMollify φ (δ n) u z.1 z.2)) ∧
      ∀ n, GKEK.gradP
          (fun z => ψ z * deriv β (v n z) * GKEK.gibbsDensity U ε z.2) =ᵐ[
            (volume.prod volume).restrict K]
        GKEK.gradP
          (fun z => ψ z * deriv β
            (spacetimePhaseMollify φ (δ n) u z.1 z.2) * GKEK.gibbsDensity U ε z.2) := by
  classical
  have hWit (n : ℕ) := localChainRuleMollifiedChain U γ ε hγ hε direction
    I D hI hD hUloc K K₁ hK hK₁ hKK₁ hK₁D u s G hEq hbounded hs hG hGmem
    φ hφ (δ n) (hδ n) β hβ
  let v : ℕ → ℝ × Phase d → ℝ := fun n => Classical.choose (hWit n)
  have hSpec (n : ℕ) := Classical.choose_spec (Classical.choose_spec (hWit n))
  have huLI : LocallyIntegrableOn u (I ×ˢ D) (volume.prod volume) :=
    locallyIntegrableOn_of_locallyMemLpOn (volume.prod volume) (I ×ˢ D)
      (hI.prod hD) u hG.2.2.1
  refine ⟨v, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (hSpec n).1
  · intro n t
    exact (hSpec n).2.1 t
  · intro n
    exact (hSpec n).2.2.2.2.2.2 ψ hψ hψK
  · intro n
    have hraw := localChainRuleMollifySpatiallySmoothOnCompactAe I D hI hD
      K₁ hK₁D u huLI φ hφ (δ n) (hδ n)
    exact localChainRuleRepresentativeGradientAgreement K K₁ hK hK₁ hKK₁
      (v n) (fun z => spacetimePhaseMollify φ (δ n) u z.1 z.2)
      ((hSpec n).2.1) hraw ((hSpec n).1)
  · intro n
    have hraw := localChainRuleMollifySpatiallySmoothOnCompactAe I D hI hD
      K₁ hK₁D u huLI φ hφ (δ n) (hδ n)
    exact localChainRuleRepresentativeWeightedTestGradientAgreement K K₁ hK hK₁
      hKK₁ (v n) (fun z => spacetimePhaseMollify φ (δ n) u z.1 z.2)
      ((hSpec n).2.1) hraw ((hSpec n).1) ψ hψ β hβ U ε

/-- Lemma (ca:lem:local-chain-rule). The local renormalization identity follows by assembling the
weighted open-set result, transferring it to the ordinary pairing, and lifting stationary data to
product spacetime. -/
theorem localChainRule {d : ℕ} (U : Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (direction : GKEK.KineticOperatorDirection)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) :
    (∀ D : Set (ℝ × Phase d), IsOpen D →
      LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U →
      ∀ (u s : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d),
        (∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D →
          GKEK.OrdinaryParabolicTestPairing direction D U γ ε u ψ =
            ∫ z in D, s z * ψ z ∂(volume.prod volume)) →
        GKEK.LocallyEssentiallyBoundedOn (volume.prod volume) D u →
        LocallyMemLpOn (volume.prod volume) D s →
        GKEK.HasWeakMomentumGradientSpacetimeOn D u G →
        LocallyMemLpOn (volume.prod volume) D G →
        (∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D →
          GKEK.OrdinaryParabolicTestPairing direction D U γ ε
              (fun z => β (u z)) ψ =
            ∫ z in D,
              (deriv β (u z) * s z - γ * ε * deriv (deriv β) (u z) * ‖G z‖ ^ 2) * ψ z
              ∂(volume.prod volume)) ∧
        (∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D →
          GKEK.GibbsWeightedParabolicTestPairing direction D U γ ε
              (fun z => β (u z)) ψ =
            ∫ z in D,
              (deriv β (u z) * s z - γ * ε * deriv (deriv β) (u z) * ‖G z‖ ^ 2) * ψ z
              ∂(volume.prod (GKEK.gibbs U ε)))) ∧
    (∀ D₀ : Set (Phase d), IsOpen D₀ →
      LocallyLipschitzOn (GKEK.projQ D₀) U →
      ∀ (w r : Phase d → ℝ) (G₀ : Phase d → Pos d),
        GKEK.LocallyEssentiallyBoundedOn volume D₀ w →
        LocallyMemLpOn volume D₀ r → HasWeakMomentumGradientOn D₀ w G₀ →
        (∀ χ : Phase d → ℝ, GKEK.IsPhaseTest χ → tsupport χ ⊆ D₀ →
          GKEK.OrdinaryPhaseTestPairing direction D₀ U γ ε w χ =
            ∫ x in D₀, r x * χ x ∂volume) →
        (∀ χ : Phase d → ℝ, GKEK.IsPhaseTest χ → tsupport χ ⊆ D₀ →
          GKEK.OrdinaryPhaseTestPairing direction D₀ U γ ε
              (fun x => β (w x)) χ =
            ∫ x in D₀,
              (deriv β (w x) * r x - γ * ε * deriv (deriv β) (w x) * ‖G₀ x‖ ^ 2) * χ x
              ∂volume) ∧
        (∀ χ : Phase d → ℝ, GKEK.IsPhaseTest χ → tsupport χ ⊆ D₀ →
          GKEK.GibbsWeightedPhaseTestPairing direction D₀ U γ ε
              (fun x => β (w x)) χ =
            ∫ x in D₀,
              (deriv β (w x) * r x - γ * ε * deriv (deriv β) (w x) * ‖G₀ x‖ ^ 2) * χ x
              ∂GKEK.gibbs U ε)) := by
  refine ⟨?_, ?_⟩
  · intro D hD hUloc u s G hEq hbounded hs hG hGmem
    have hWeighted := local_chain_weighted_on_open U γ ε hγ hε direction D hD
      hUloc u s G hEq hbounded hs hG (localChainRuleMollifier (d := d))
      localChainRuleMollifierIsMollifier β hβ
    constructor
    · intro ψ hψ hψD
      have hOrdSource : LocallyMemLpOn (volume.prod volume) D G := by
        simpa only [Measure.volume_eq_prod] using hG.2.2.2.1
      have hrenorm := local_chain_renormalized_locallyIntegrable
        (μ := volume.prod volume) D hD u s G hbounded hs hOrdSource β hβ
      let R : ℝ × Phase d → ℝ := fun z =>
        deriv β (u z) * s z - γ * ε * deriv (deriv β) (u z) * ‖G z‖ ^ 2
      have hRloc : LocallyIntegrableOn R D (volume.prod volume) := by
        have hscaled := hrenorm.2.2.smul (γ * ε)
        have hscaled' : LocallyIntegrableOn
            (fun z => (γ * ε) * (deriv (deriv β) (u z) * ‖G z‖ ^ 2))
            D (volume.prod volume) := by
          convert hscaled using 1
        have hsub := hrenorm.2.1.sub hscaled'
        convert hsub using 1
        ext z
        dsimp [R]
        ring
      exact local_chain_ordinary_of_weighted U γ ε hγ hε direction D hD hUloc
        (fun z => β (u z)) R hrenorm.1 hRloc hWeighted ψ hψ hψD
    · exact hWeighted
  · intro D₀ hD₀ hUloc w r G₀ hbounded hr hG heq
    have hGmem : LocallyMemLpOn volume D₀ G₀ := hG.2.2.2.1
    have hrenorm := local_chain_renormalized_locallyIntegrable
      (μ := volume) D₀ hD₀ w r G₀ hbounded hr hGmem β hβ
    let R₀ : Phase d → ℝ := fun x =>
      deriv β (w x) * r x - γ * ε * deriv (deriv β) (w x) * ‖G₀ x‖ ^ 2
    have hR₀loc : LocallyIntegrableOn R₀ D₀ volume := by
      have hscaled := hrenorm.2.2.smul (γ * ε)
      have hscaled' : LocallyIntegrableOn
          (fun x => (γ * ε) * (deriv (deriv β) (w x) * ‖G₀ x‖ ^ 2)) D₀ volume := by
        convert hscaled using 1
      have hsub := hrenorm.2.1.sub hscaled'
      convert hsub using 1
      ext x
      dsimp [R₀]
      ring
    have hLift := local_chain_stationary_lift U γ ε hγ hε direction D₀ hUloc
      w r G₀ hbounded hr hG heq
    rcases hLift with ⟨hEqV, hboundedV, hrV, hGV⟩
    let V : Set (ℝ × Phase d) := Set.univ ×ˢ D₀
    let wV : ℝ × Phase d → ℝ := fun z => w z.2
    let rV : ℝ × Phase d → ℝ := fun z => r z.2
    let GV : ℝ × Phase d → Pos d := fun z => G₀ z.2
    have hV : IsOpen V := isOpen_univ.prod hD₀
    have hsndV : Prod.snd '' V = D₀ := by
      ext x
      constructor
      · rintro ⟨z, ⟨_, hx⟩, rfl⟩
        exact hx
      · intro hx
        exact ⟨(0, x), ⟨Set.mem_univ _, hx⟩, rfl⟩
    have hUlocV : LocallyLipschitzOn (Phase.q '' (Prod.snd '' V)) U := by
      simpa [GKEK.projQ, hsndV] using hUloc
    have hGmemV : LocallyMemLpOn (volume.prod volume) V GV := by
      simpa only [Measure.volume_eq_prod] using hGV.2.2.2.1
    have hrenormV := local_chain_renormalized_locallyIntegrable
      (μ := volume.prod volume) V hV wV rV GV hboundedV hrV hGmemV β hβ
    let RV : ℝ × Phase d → ℝ := fun z =>
      deriv β (wV z) * rV z - γ * ε * deriv (deriv β) (wV z) * ‖GV z‖ ^ 2
    have hRVloc : LocallyIntegrableOn RV V (volume.prod volume) := by
      have hscaled := hrenormV.2.2.smul (γ * ε)
      have hscaled' : LocallyIntegrableOn
          (fun z => (γ * ε) * (deriv (deriv β) (wV z) * ‖GV z‖ ^ 2))
          V (volume.prod volume) := by
        convert hscaled using 1
      have hsub := hrenormV.2.1.sub hscaled'
      convert hsub using 1
      ext z
      dsimp [RV]
      ring
    have hWeightedV := local_chain_weighted_on_open U γ ε hγ hε direction V hV
      hUlocV wV rV GV hEqV hboundedV hrV hGV (localChainRuleMollifier (d := d))
      localChainRuleMollifierIsMollifier β hβ
    have hOrdinaryV := local_chain_ordinary_of_weighted U γ ε hγ hε direction V hV
      hUlocV (fun z => β (wV z)) RV hrenormV.1 hRVloc hWeightedV
    have hpairing (χ : Phase d → ℝ) (hχ : GKEK.IsPhaseTest χ)
        (hχD : tsupport χ ⊆ D₀) :
        (GKEK.OrdinaryPhaseTestPairing direction D₀ U γ ε
            (fun x => β (w x)) χ =
          ∫ x in D₀, R₀ x * χ x ∂volume) ∧
        (GKEK.GibbsWeightedPhaseTestPairing direction D₀ U γ ε
            (fun x => β (w x)) χ =
          ∫ x in D₀, R₀ x * χ x ∂GKEK.gibbs U ε) := by
      obtain ⟨ψ, hψ, hψV, hOpOrd, hOpWeighted, hSourceOrd, hSourceWeighted⟩ :=
        local_chain_stationary_tensor_pairings U γ ε hγ hε direction D₀ hD₀ hUloc
          (fun x => β (w x)) R₀ hrenorm.1 hR₀loc χ hχ hχD
      constructor
      · calc
          GKEK.OrdinaryPhaseTestPairing direction D₀ U γ ε (fun x => β (w x)) χ =
              GKEK.OrdinaryParabolicTestPairing direction V U γ ε
                (fun z => β (w z.2)) ψ := hOpOrd.symm
          _ = ∫ z in V, RV z * ψ z ∂(volume.prod volume) := hOrdinaryV ψ hψ hψV
          _ = ∫ x in D₀, R₀ x * χ x ∂volume := by
            simpa [V, RV, R₀, wV, rV, GV] using hSourceOrd
      · calc
          GKEK.GibbsWeightedPhaseTestPairing direction D₀ U γ ε
              (fun x => β (w x)) χ =
              GKEK.GibbsWeightedParabolicTestPairing direction V U γ ε
                (fun z => β (w z.2)) ψ := hOpWeighted.symm
          _ = ∫ z in V, RV z * ψ z ∂(volume.prod (GKEK.gibbs U ε)) :=
            hWeightedV ψ hψ hψV
          _ = ∫ x in D₀, R₀ x * χ x ∂GKEK.gibbs U ε := by
            simpa [V, RV, R₀, wV, rV, GV] using hSourceWeighted
    constructor
    · intro χ hχ hχD
      simpa [R₀] using (hpairing χ hχ hχD).1
    · intro χ hχ hχD
      simpa [R₀] using (hpairing χ hχ hχD).2

end GKEK.Internal.Cauchy

end
