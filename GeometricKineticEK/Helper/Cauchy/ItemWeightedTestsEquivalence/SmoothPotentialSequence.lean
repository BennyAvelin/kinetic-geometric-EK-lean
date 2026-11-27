/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsConvergence
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.MollifiedGradientLp
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# A smooth potential sequence with convergent gradients
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Convolution

namespace GKEK.Internal.Cauchy

/-- A step in the proof of item (item:weighted-tests-equivalence): a fixed normalized smooth bump
kernel in configuration space. -/
private theorem weightedTestsEquivalenceSmoothPotentialKernel {d : ℕ} :
    ∃ ϑ : Pos d → ℝ,
      ContDiff ℝ ∞ ϑ ∧ HasCompactSupport ϑ ∧ (∀ q, 0 ≤ ϑ q) ∧
      (∀ q, ϑ (-q) = ϑ q) ∧ tsupport ϑ ⊆ Metric.closedBall 0 1 ∧
      (∫ q, ϑ q ∂volume) = 1 := by
  let b : ContDiffBump (0 : Pos d) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let ϑ : Pos d → ℝ := b.normed volume
  have hts : tsupport ϑ = Metric.closedBall (0 : Pos d) 1 := by
    rw [show ϑ = b.normed volume by rfl]
    rw [ContDiffBump.tsupport_normed_eq]
  refine ⟨ϑ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ContDiffBump.contDiff_normed b
  · exact ContDiffBump.hasCompactSupport_normed b
  · intro q
    exact ContDiffBump.nonneg_normed b q
  · intro q
    exact ContDiffBump.normed_neg b q
  · rw [hts]
  · exact ContDiffBump.integral_normed b

private theorem weightedTestsEquivalenceSmoothPotentialDifferentiableAe {d : ℕ}
    (U : Pos d → ℝ) (D : Set (Phase d)) (hD : IsOpen D)
    (hLip : LocallyLipschitzOn (Phase.q '' D) U)
    (K : Set (Phase d)) (hK : IsCompact K) (hKD : K ⊆ D) :
    ∀ᵐ x ∂(volume.restrict K), DifferentiableAt ℝ U x.q := by
  classical
  let Ω : Set (Pos d) := Phase.q '' D
  have hΩ : IsOpen Ω := weightedTestsConfigurationProjectionOpen D hD
  have hDiff : ∀ᵐ q ∂volume, q ∈ Ω → DifferentiableAt ℝ U q :=
    hLip.ae_differentiableAt_of_mem hΩ
  let e : Phase d ≃ₜ Pos d × Pos d :=
    (WithLp.homeomorphProd 2 (Pos d) (Pos d)).trans
      (Homeomorph.prodComm (Pos d) (Pos d))
  have he (x : Phase d) : e x = (x.p, x.q) := rfl
  have hePres : MeasurePreserving e volume (volume.prod volume) := by
    change MeasurePreserving
      (fun x : Phase d => ((WithLp.ofLp x).2, (WithLp.ofLp x).1))
      volume (volume.prod volume)
    exact MeasureTheory.Measure.measurePreserving_swap.comp
      (WithLp.volume_preserving_ofLp (Pos d) (Pos d))
  let P : Pos d × Pos d → Prop := fun z => z.2 ∈ Ω → DifferentiableAt ℝ U z.2
  have hPmeas : MeasurableSet {z : Pos d × Pos d | P z} := by
    have hDiffMeas : MeasurableSet {q : Pos d | q ∈ Ω → DifferentiableAt ℝ U q} := by
      have hEq : {q : Pos d | q ∈ Ω → DifferentiableAt ℝ U q} =
          Ωᶜ ∪ {q : Pos d | DifferentiableAt ℝ U q} := by
        ext q
        by_cases hq : q ∈ Ω <;> simp [hq]
      rw [hEq]
      exact hΩ.measurableSet.compl.union (measurableSet_of_differentiableAt ℝ U)
    change MeasurableSet
      ((Prod.snd : Pos d × Pos d → Pos d) ⁻¹'
        {q : Pos d | q ∈ Ω → DifferentiableAt ℝ U q})
    exact hDiffMeas.preimage measurable_snd
  have hPae : ∀ᵐ z : Pos d × Pos d ∂(volume.prod volume), P z := by
    rw [Measure.ae_prod_iff_ae_ae hPmeas]
    filter_upwards [] with p
    filter_upwards [hDiff] with q hq
    exact hq
  have hphase : ∀ᵐ x : Phase d ∂volume,
      (x.q ∈ Ω → DifferentiableAt ℝ U x.q) := by
    have hcomp := hePres.quasiMeasurePreserving.ae hPae
    filter_upwards [hcomp] with x hx
    simpa [P, he] using hx
  have hphaseK : ∀ᵐ x ∂(volume.restrict K),
      (x.q ∈ Ω → DifferentiableAt ℝ U x.q) :=
    (ae_restrict_iff' hK.measurableSet).2 (hphase.mono fun x hx _ => hx)
  filter_upwards [hphaseK, ae_restrict_mem hK.measurableSet] with x hx hxK
  exact hx ⟨x, hKD hxK, rfl⟩

/-- A step in the proof of item (item:weighted-tests-equivalence): on a compact subset of an open
domain, one fixed smooth potential sequence converges uniformly, has uniformly bounded gradients,
and its gradients converge almost everywhere to the gradient of the locally Lipschitz potential. -/
theorem weightedTestsEquivalenceSmoothPotentialSequence {d : ℕ}
    (U : Pos d → ℝ) (D : Set (Phase d)) (hD : IsOpen D)
    (hLip : LocallyLipschitzOn (Phase.q '' D) U)
    (K : Set (Phase d)) (hK : IsCompact K) (hKD : K ⊆ D) :
    ∃ (W : ℕ → Pos d → ℝ) (C : ℝ),
      0 ≤ C ∧ (∀ j, ContDiff ℝ ∞ (W j)) ∧
      TendstoUniformlyOn W U atTop (Phase.q '' K) ∧
      (∀ j x, x ∈ K → ‖gradient (W j) x.q‖ ≤ C) ∧
      ∀ᵐ x ∂(volume.restrict K),
        DifferentiableAt ℝ U x.q ∧
          Tendsto (fun j => gradient (W j) x.q) atTop (𝓝 (gradient U x.q)) := by
  classical
  let ϑ : Pos d → ℝ :=
    Classical.choose (weightedTestsEquivalenceSmoothPotentialKernel (d := d))
  have hϑ := Classical.choose_spec (weightedTestsEquivalenceSmoothPotentialKernel (d := d))
  let Kq : Set (Pos d) := Phase.q '' K
  have hKq : IsCompact Kq :=
    hK.image (WithLp.continuous_fst 2 (Pos d) (Pos d))
  have hKqD : Kq ⊆ Phase.q '' D := by
    rintro q ⟨x, hx, rfl⟩
    exact ⟨x, hKD hx, rfl⟩
  obtain ⟨δ, hδ, N, V, L, hVsmooth, hVapprox, hVgrad⟩ :=
    weightedTestsLocalSmoothPotential U D hD hLip Kq hKq hKqD ϑ hϑ
  let raw : ℕ → Pos d → ℝ := fun j =>
    smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
  let f : ℕ → Phase d → Pos d := fun j x => gradient (raw j) x.q
  let g : Phase d → Pos d := fun x => gradient U x.q
  have hLp := weightedTestsEquivalenceMollifiedGradientLp
    U D hD hLip K hK hKD ϑ hϑ
  have hLpFG : Tendsto
      (fun j => eLpNorm (f j - g) (1 : ℝ≥0∞) (volume.restrict K)) atTop (𝓝 0) := by
    apply hLp.congr'
    filter_upwards [] with j
    apply eLpNorm_congr_ae
    filter_upwards [] with x
    rfl
  have hInMeasure := tendstoInMeasure_of_tendsto_eLpNorm
    (μ := volume.restrict K) (p := (1 : ℝ≥0∞)) (by norm_num)
    hLpFG
  obtain ⟨ns, hns, hae⟩ := hInMeasure.exists_seq_tendsto_ae
  let ns' : ℕ → ℕ := fun n => ns (n + N)
  have hns'Strict : StrictMono ns' := by
    intro a b hab
    apply hns
    exact Nat.add_lt_add_right hab N
  have hns'Lower : ∀ n, N ≤ ns' n := by
    intro n
    dsimp [ns']
    have h₁ : N ≤ n + N := by omega
    have h₂ : n + N ≤ ns (n + N) := by simpa using hns.id_le (n + N)
    exact h₁.trans h₂
  have hns'Top : Tendsto ns' atTop atTop := hns'Strict.tendsto_atTop
  have hae' : ∀ᵐ x ∂(volume.restrict K),
      Tendsto (fun n => gradient (raw (ns' n)) x.q) atTop (𝓝 (gradient U x.q)) := by
    filter_upwards [hae] with x hx
    have ht := hx.comp (tendsto_add_atTop_nat N)
    simpa [f, g, raw, ns', Function.comp_def, Nat.add_assoc] using ht
  have hRawUniform :
      TendstoUniformlyOn (fun n q => raw (ns' n) q) U atTop Kq := by
    apply Metric.tendstoUniformlyOn_iff.2
    intro r hr
    have hEvent := Metric.tendstoUniformlyOn_iff.1
      (weightedTestsSmoothedPotential_uniformOn U D hD hLip Kq hKq hKqD ϑ
        ⟨hϑ.1, hϑ.2.1, hϑ.2.2.1, hϑ.2.2.2.1, hϑ.2.2.2.2.2⟩) r hr
    filter_upwards [hns'Top.eventually hEvent] with n hn
    intro q hq
    simpa [raw] using hn q hq
  have hVeq : ∀ᶠ n : ℕ in atTop, ∀ q ∈ Kq, V (ns' n) q = raw (ns' n) q := by
    filter_upwards [Filter.eventually_atTop.2 ⟨0, fun n _ => hns'Lower n⟩] with n hn
    intro q hq
    have hqthick : q ∈ Metric.thickening (δ / 2) Kq := by
      apply (Metric.mem_thickening_iff_exists_edist_lt Kq q).2
      exact ⟨q, hq, by simp [half_pos hδ]⟩
    simpa [raw] using (hVapprox (ns' n) hn q hqthick).symm
  let W : ℕ → Pos d → ℝ := fun n => V (ns' n)
  have hUniform : TendstoUniformlyOn W U atTop Kq := by
    apply Metric.tendstoUniformlyOn_iff.2
    intro r hr
    have hRawEvent := Metric.tendstoUniformlyOn_iff.1 hRawUniform r hr
    filter_upwards [hRawEvent, hVeq] with n hraw hveq
    intro q hq
    change dist (U q) (V (ns' n) q) < r
    rw [hveq q hq]
    exact hraw q hq
  have hGradEq : ∀ n x, x ∈ K → gradient (raw (ns' n)) x.q = gradient (W n) x.q := by
    intro n x hx
    have hxq : x.q ∈ Kq := ⟨x, hx, rfl⟩
    have hthick : x.q ∈ Metric.thickening (δ / 2) Kq :=
      Metric.self_subset_thickening (half_pos hδ) Kq hxq
    have hpot : raw (ns' n) =ᶠ[𝓝 x.q] V (ns' n) := by
      filter_upwards [Metric.isOpen_thickening.mem_nhds hthick] with q hq
      simpa [raw] using hVapprox (ns' n) (hns'Lower n) q hq
    have hVdiff : DifferentiableAt ℝ (V (ns' n)) x.q :=
      (hVsmooth (ns' n)).differentiable (by norm_num) x.q
    have hrawHas : HasFDerivAt (raw (ns' n)) (fderiv ℝ (V (ns' n)) x.q) x.q :=
      hVdiff.hasFDerivAt.congr_of_eventuallyEq hpot
    change gradient (raw (ns' n)) x.q = gradient (V (ns' n)) x.q
    rw [gradient, gradient, hrawHas.fderiv]
  have hGradBound : ∀ n x, x ∈ K → ‖gradient (W n) x.q‖ ≤ (L : ℝ) := by
    intro n x hx
    exact hVgrad (ns' n) x.q
  have hDiff := weightedTestsEquivalenceSmoothPotentialDifferentiableAe U D hD hLip K hK hKD
  refine ⟨W, (L : ℝ), L.property, ?_, hUniform, ?_, ?_⟩
  · intro n
    exact hVsmooth (ns' n)
  · exact hGradBound
  · filter_upwards [hDiff, hae', ae_restrict_mem hK.measurableSet] with x hdiff hgrad hxK
    refine ⟨hdiff, ?_⟩
    have heq : (fun n => gradient (W n) x.q) =
        (fun n => gradient (raw (ns' n)) x.q) := by
      funext n
      exact (hGradEq n x hxK).symm
    rw [heq]
    exact hgrad

end GKEK.Internal.Cauchy

end
