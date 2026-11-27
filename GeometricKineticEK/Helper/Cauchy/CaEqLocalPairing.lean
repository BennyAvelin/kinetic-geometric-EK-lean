/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqPdeK1CoreEnergyWeightedIbp
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceCommutator
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError
public import GeometricKineticEK.Helper.Cauchy.CaEqLocalPairing.ExistsPhaseMollifier
public import GeometricKineticEK.Helper.Cauchy.CaEqLocalPairing.PhaseConvolutionL2
public import GeometricKineticEK.Helper.Cauchy.CaEqLocalPairing.MollifiedMomentum
public import GeometricKineticEK.Helper.Cauchy.CaEqLocalPairing.MollifiedPointwiseEquation
public import GeometricKineticEK.Helper.Cauchy.CaEqLocalPairing.CommutatorsTendsto
public import GeometricKineticEK.Helper.Cauchy.CaEqLocalPairing.WeightedBalance
public import GeometricKineticEK.Helper.Cauchy.CaEqLocalPairing.BulkLimits
public import GeometricKineticEK.Helper.Cauchy.CaEqLocalPairing.ForceErrorLimit
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import TauCeti.Analysis.Sobolev.Mollification.Interior
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Localized forward-adjoint pairing

The phase-mollified source equation used in the localized stationary pairing argument.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal ContDiff Laplacian Convolution

namespace GKEK.Internal.Cauchy

private theorem localPairing_phasePSliceContDiff {d : ℕ}
    (f : GKEK.Phase d → ℝ) (hf : ContDiff ℝ ∞ f) (q : GKEK.Pos d) :
    ContDiff ℝ ∞ (fun p : GKEK.Pos d => f (GKEK.Phase.mk q p)) := by
  exact hf.comp (WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id))

private theorem localPairing_phaseQSliceContDiff {d : ℕ}
    (f : GKEK.Phase d → ℝ) (hf : ContDiff ℝ ∞ f) (p : GKEK.Pos d) :
    ContDiff ℝ ∞ (fun q : GKEK.Pos d => f (GKEK.Phase.mk q p)) := by
  exact hf.comp (WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const))

private theorem localPairing_innerGradientMul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (f g : E → ℝ) (hf : ∀ x, DifferentiableAt ℝ f x)
    (hg : ∀ x, DifferentiableAt ℝ g x) (x v : E) :
    inner ℝ v (gradient (fun y => f y * g y) x) =
      f x * inner ℝ v (gradient g x) + g x * inner ℝ v (gradient f x) := by
  rw [real_inner_comm, inner_gradient_left, fderiv_fun_mul (hf x) (hg x)]
  simp only [add_apply]
  change f x * fderiv ℝ g x v + g x * fderiv ℝ f x v = _
  simp [inner_gradient_right]

private theorem localPairing_hamiltonianTransportMul {d : ℕ}
    (U : GKEK.Pos d → ℝ) (a b : GKEK.Phase d → ℝ)
    (ha : GKEK.IsPhaseTest a) (hb : GKEK.IsPhaseTest b) (x : GKEK.Phase d) :
    hamiltonianTransport U (fun z => a z.2 * b z.2) (0, x) =
      a x * hamiltonianTransport U (fun z => b z.2) (0, x) +
        b x * hamiltonianTransport U (fun z => a z.2) (0, x) := by
  have hqa := localPairing_phaseQSliceContDiff a ha.1 x.p
  have hqb := localPairing_phaseQSliceContDiff b hb.1 x.p
  have hpa := localPairing_phasePSliceContDiff a ha.1 x.q
  have hpb := localPairing_phasePSliceContDiff b hb.1 x.q
  have hqad (q : GKEK.Pos d) :
      DifferentiableAt ℝ (fun y => a (GKEK.Phase.mk y x.p)) q :=
    (hqa.differentiable (by norm_num)).differentiableAt
  have hqbd (q : GKEK.Pos d) :
      DifferentiableAt ℝ (fun y => b (GKEK.Phase.mk y x.p)) q :=
    (hqb.differentiable (by norm_num)).differentiableAt
  have hpad (p : GKEK.Pos d) :
      DifferentiableAt ℝ (fun y => a (GKEK.Phase.mk x.q y)) p :=
    (hpa.differentiable (by norm_num)).differentiableAt
  have hpbd (p : GKEK.Pos d) :
      DifferentiableAt ℝ (fun y => b (GKEK.Phase.mk x.q y)) p :=
    (hpb.differentiable (by norm_num)).differentiableAt
  unfold hamiltonianTransport
  change inner ℝ x.p (gradient
      (fun q => a (GKEK.Phase.mk q x.p) * b (GKEK.Phase.mk q x.p)) x.q) -
    inner ℝ (gradient U x.q) (gradient
      (fun p => a (GKEK.Phase.mk x.q p) * b (GKEK.Phase.mk x.q p)) x.p) = _
  rw [localPairing_innerGradientMul _ _ hqad hqbd x.q x.p,
    localPairing_innerGradientMul _ _ hpad hpbd x.p (gradient U x.q)]
  simp only [GKEK.gradQ, GKEK.gradP]
  have hx : GKEK.Phase.mk x.q x.p = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp 2 x
  rw [hx]
  ring

private theorem localPairing_gradPMulInner {d : ℕ}
    (a b : GKEK.Phase d → ℝ) (ha : GKEK.IsPhaseTest a)
    (hb : GKEK.IsPhaseTest b) (x : GKEK.Phase d) (v : GKEK.Pos d) :
    inner ℝ v (GKEK.gradP (fun z => a z.2 * b z.2) (0, x)) =
      a x * inner ℝ v (GKEK.gradP (fun z => b z.2) (0, x)) +
        b x * inner ℝ v (GKEK.gradP (fun z => a z.2) (0, x)) := by
  have hpa := localPairing_phasePSliceContDiff a ha.1 x.q
  have hpb := localPairing_phasePSliceContDiff b hb.1 x.q
  have hpad (p : GKEK.Pos d) :
      DifferentiableAt ℝ (fun y => a (GKEK.Phase.mk x.q y)) p :=
    (hpa.differentiable (by norm_num)).differentiableAt
  have hpbd (p : GKEK.Pos d) :
      DifferentiableAt ℝ (fun y => b (GKEK.Phase.mk x.q y)) p :=
    (hpb.differentiable (by norm_num)).differentiableAt
  unfold GKEK.gradP
  change inner ℝ v
      (gradient (fun p => a (GKEK.Phase.mk x.q p) * b (GKEK.Phase.mk x.q p)) x.p) = _
  rw [localPairing_innerGradientMul _ _ hpad hpbd x.p v]
  have hx : GKEK.Phase.mk x.q x.p = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp 2 x
  rw [hx]

private theorem localPairing_lapPMul {d : ℕ}
    (a b : GKEK.Phase d → ℝ) (ha : GKEK.IsPhaseTest a)
    (hb : GKEK.IsPhaseTest b) (x : GKEK.Phase d) :
    GKEK.lapP (fun z => a z.2 * b z.2) (0, x) =
      a x * GKEK.lapP (fun z => b z.2) (0, x) +
        2 * inner ℝ (GKEK.gradP (fun z => a z.2) (0, x))
          (GKEK.gradP (fun z => b z.2) (0, x)) +
        b x * GKEK.lapP (fun z => a z.2) (0, x) := by
  have hpa := localPairing_phasePSliceContDiff a ha.1 x.q
  have hpb := localPairing_phasePSliceContDiff b hb.1 x.q
  let f : GKEK.Pos d → ℝ := fun p => a (GKEK.Phase.mk x.q p)
  let g : GKEK.Pos d → ℝ := fun p => b (GKEK.Phase.mk x.q p)
  have hf : ContDiffAt ℝ 2 f x.p := hpa.contDiffAt.of_le (by norm_num)
  have hg : ContDiffAt ℝ 2 g x.p := hpb.contDiffAt.of_le (by norm_num)
  have hmul := ContDiffAt.laplacian_fun_mul (f := f) (g := g) hf hg
  have hx : GKEK.Phase.mk x.q x.p = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp 2 x
  have hxPair : WithLp.toLp 2 (WithLp.fst x, WithLp.snd x) = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp 2 x
  simpa [f, g, GKEK.lapP, GKEK.gradP, GKEK.Phase.mk,
    GKEK.Phase.q, GKEK.Phase.p, hx, hxPair] using hmul

private theorem localPairing_generatorMul {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (a b : GKEK.Phase d → ℝ) (ha : GKEK.IsPhaseTest a)
    (hb : GKEK.IsPhaseTest b) (x : GKEK.Phase d) :
    GKEK.generator U γ ε (fun z => a z.2 * b z.2) (0, x) =
      a x * GKEK.generator U γ ε (fun z => b z.2) (0, x) +
        b x * GKEK.generator U γ ε (fun z => a z.2) (0, x) +
        2 * γ * ε * inner ℝ (GKEK.gradP (fun z => a z.2) (0, x))
          (GKEK.gradP (fun z => b z.2) (0, x)) := by
  have hgen (v : GKEK.Phase d → ℝ) :
      GKEK.generator U γ ε (fun z => v z.2) (0, x) =
        hamiltonianTransport U (fun z => v z.2) (0, x) +
          (γ * ε * GKEK.lapP (fun z => v z.2) (0, x) -
            γ * inner ℝ x.p (GKEK.gradP (fun z => v z.2) (0, x))) := by
    simp [GKEK.generator, hamiltonianTransport, inner_add_left, inner_smul_left]
    ring
  have hT := localPairing_hamiltonianTransportMul U a b ha hb x
  have hGrad := localPairing_gradPMulInner a b ha hb x x.p
  have hLap := localPairing_lapPMul a b ha hb x
  rw [hgen (fun y : GKEK.Phase d => a y * b y), hgen a, hgen b,
    hT, hGrad, hLap]
  ring

private theorem localPairing_adjOpMul {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (a b : GKEK.Phase d → ℝ) (ha : GKEK.IsPhaseTest a)
    (hb : GKEK.IsPhaseTest b) (x : GKEK.Phase d) :
    GKEK.adjOp U γ ε (fun z => a z.2 * b z.2) (0, x) =
      a x * GKEK.adjOp U γ ε (fun z => b z.2) (0, x) +
        b x * GKEK.adjOp U γ ε (fun z => a z.2) (0, x) +
        2 * γ * ε * inner ℝ (GKEK.gradP (fun z => a z.2) (0, x))
          (GKEK.gradP (fun z => b z.2) (0, x)) := by
  have hadj (v : GKEK.Phase d → ℝ) :
      GKEK.adjOp U γ ε (fun z => v z.2) (0, x) =
        -hamiltonianTransport U (fun z => v z.2) (0, x) +
          (γ * ε * GKEK.lapP (fun z => v z.2) (0, x) -
            γ * inner ℝ x.p (GKEK.gradP (fun z => v z.2) (0, x))) := by
    simp [GKEK.adjOp, hamiltonianTransport, inner_sub_left, inner_smul_left]
    ring
  have hT := localPairing_hamiltonianTransportMul U a b ha hb x
  have hGrad := localPairing_gradPMulInner a b ha hb x x.p
  have hLap := localPairing_lapPMul a b ha hb x
  rw [hadj (fun y : GKEK.Phase d => a y * b y), hadj a, hadj b,
    hT, hGrad, hLap]
  ring

private theorem localPairing_phaseQ_lipschitz {d : ℕ} :
    LipschitzWith 1 (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change ‖(WithLp.ofLp x).1 - (WithLp.ofLp y).1‖ ≤ 1 * ‖x - y‖
  rw [one_mul, ← WithLp.ofLp_sub (p := (2 : ℝ≥0∞))]
  exact WithLp.norm_fst_le (p := (2 : ℝ≥0∞))
    (α := GKEK.Pos d) (β := GKEK.Pos d) (x - y)

private theorem localPairing_gradientNormBound {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hLip : LocallyLipschitz U)
    {K : Set (GKEK.Phase d)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖gradient U x.q‖ ≤ C := by
  let Q : Set (GKEK.Pos d) := GKEK.Phase.q '' K
  have hQcompact : IsCompact Q :=
    hK.image (localPairing_phaseQ_lipschitz (d := d)).continuous
  obtain ⟨δ, hδ, hQextUniv⟩ :=
    hQcompact.exists_cthickening_subset_open isOpen_univ (by intro q hq; trivial)
  let Qext : Set (GKEK.Pos d) := Metric.cthickening δ Q
  have hQextCompact : IsCompact Qext := hQcompact.cthickening
  obtain ⟨C, hUlip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    hQextCompact (hLip.locallyLipschitzOn (s := Qext))
  refine ⟨C, C.2, ?_⟩
  intro x hx
  have hqx : x.q ∈ Q := ⟨x, hx, rfl⟩
  have hqInterior : x.q ∈ interior Qext := by
    apply Metric.thickening_subset_interior_cthickening
    apply Metric.mem_thickening_iff.mpr
    refine ⟨x.q, hqx, ?_⟩
    simp [hδ]
  have hUlipInterior : LipschitzOnWith C U (interior Qext) :=
    hUlip.mono interior_subset
  have hderiv := norm_fderiv_le_of_lipschitzOn ℝ
    (isOpen_interior.mem_nhds hqInterior) hUlipInterior
  calc
    ‖gradient U x.q‖ = ‖fderiv ℝ U x.q‖ := by
      rw [gradient]
      exact (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.norm_map _
    _ ≤ C := hderiv

private theorem localPairing_gradientLocallyIntegrable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hLip : LocallyLipschitz U) :
    LocallyIntegrable (fun x : GKEK.Phase d => gradient U x.q) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨C, hC, hbound⟩ := localPairing_gradientNormBound U hLip hK
  have hmeas : Measurable (fun x : GKEK.Phase d => gradient U x.q) := by
    change Measurable (fun x : GKEK.Phase d =>
      (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm (fderiv ℝ U x.q))
    exact (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.continuous.measurable.comp
      ((measurable_fderiv ℝ U).comp
        (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).measurable)
  have hae : ∀ᵐ x ∂(volume.restrict K),
      ‖gradient U x.q‖ ≤ C := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact hbound x hx
  exact IntegrableOn.of_bound hK.measure_lt_top hmeas.aestronglyMeasurable C hae

private theorem localPairing_smoothPotentialApprox {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hLip : LocallyLipschitz U)
    (K : Set (GKEK.Pos d)) (hK : IsCompact K) :
    ∃ W : ℕ → GKEK.Pos d → ℝ,
      (∀ n, ContDiff ℝ ∞ (W n)) ∧ TendstoUniformlyOn W U atTop K := by
  let β : ℕ → ContDiffBump (0 : GKEK.Pos d) :=
    ContDiffBump.shrinking one_pos
  let A : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let W : ℕ → GKEK.Pos d → ℝ := fun n =>
    (β n).normed volume ⋆[A, volume] U
  have hUloc : LocallyIntegrable U volume := hLip.continuous.locallyIntegrable
  have hWcd (n : ℕ) : ContDiff ℝ ∞ (W n) := by
    dsimp [W, A]
    exact (β n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.mul ℝ ℝ) (β n).contDiff_normed hUloc
  have hKext : IsCompact (Metric.cthickening (2 : ℝ) K) := hK.cthickening
  have hUcont : Continuous U := hLip.continuous
  have hUuniform : UniformContinuousOn U (Metric.cthickening (2 : ℝ) K) :=
    hKext.uniformContinuousOn_of_continuous hUcont.continuousOn
  have hUthick : UniformContinuousOn U (Metric.thickening (1 : ℝ) K) :=
    hUuniform.mono <| Metric.thickening_subset_cthickening_of_le
      (by norm_num : (1 : ℝ) ≤ 2) K
  have hβ : Filter.Tendsto (fun n : ℕ => (β n).rOut) atTop (nhds 0) := by
    simpa [β] using
      (ContDiffBump.tendsto_rOut_shrinking (c := (0 : GKEK.Pos d)) one_pos)
  have hWuniform : TendstoUniformlyOn W U atTop K := by
    have hconv : TendstoUniformlyOn
        (fun n : ℕ => (β n).normed volume ⋆[A, volume] U) U atTop K :=
      ContDiffBump.tendstoUniformlyOn_normed_convolution
        (l := atTop) (ρ := β)
        hβ one_pos hUthick (hUcont.measurable.aestronglyMeasurable)
    simpa [W] using hconv
  exact ⟨W, hWcd, hWuniform⟩

private theorem localPairing_smoothPotentialGradientApprox {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hLip : LocallyLipschitz U)
    (K : Set (GKEK.Pos d)) (hK : IsCompact K) :
    ∃ W : ℕ → GKEK.Pos d → ℝ,
      (∀ n, ContDiff ℝ ∞ (W n)) ∧
      TendstoUniformlyOn W U atTop K ∧
      Tendsto (fun n => ∫⁻ x in K,
        ‖fderiv ℝ (W n) x - fderiv ℝ U x‖ₑ ∂volume) atTop (nhds 0) := by
  let Ω : Set (GKEK.Pos d) := Metric.thickening (2 : ℝ) K
  have hΩopen : IsOpen Ω := Metric.isOpen_thickening
  have hΩbar : IsCompact (closure Ω) := by
    apply hK.cthickening.of_isClosed_subset isClosed_closure
    exact Metric.closure_thickening_subset_cthickening 2 K
  have hKΩ : K ⊆ Ω := by
    intro x hx
    exact Metric.self_subset_thickening (by norm_num : (0 : ℝ) < 2) K hx
  let hUΩ : LocallyLipschitzOn Ω U := hLip.locallyLipschitzOn (s := Ω)
  have hweak : TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩopen⟩ U (fderiv ℝ U) :=
    hUΩ.hasWeakFDerivOn_fderiv
  have hUloc : LocallyIntegrable U volume := hLip.continuous.locallyIntegrable
  have hDmeas : Measurable (fderiv ℝ U) := measurable_fderiv ℝ U
  have hDloc : LocallyIntegrable (fderiv ℝ U) volume := by
    rw [locallyIntegrable_iff]
    intro K0 hK0
    obtain ⟨δ, hδ, -⟩ := hK0.exists_cthickening_subset_open isOpen_univ
      (by intro x hx; trivial)
    let Kext := Metric.cthickening δ K0
    have hKext : IsCompact Kext := hK0.cthickening
    obtain ⟨C, hUlip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      hKext (hLip.locallyLipschitzOn (s := Kext))
    have hUlipInterior : LipschitzOnWith C U (interior Kext) :=
      hUlip.mono interior_subset
    have hbound : ∀ x ∈ K0, ‖fderiv ℝ U x‖ ≤ C := by
      intro x hx
      have hqInterior : x ∈ interior Kext := by
        apply Metric.thickening_subset_interior_cthickening
        exact Metric.self_subset_thickening hδ K0 hx
      have hderiv := norm_fderiv_le_of_lipschitzOn ℝ
        (isOpen_interior.mem_nhds hqInterior) hUlipInterior
      exact hderiv
    have hae : ∀ᵐ x ∂(volume.restrict K0), ‖fderiv ℝ U x‖ ≤ C := by
      filter_upwards [ae_restrict_mem hK0.measurableSet] with x hx
      exact hbound x hx
    exact IntegrableOn.of_bound hK0.measure_lt_top hDmeas.aestronglyMeasurable C hae
  have hUInt : IntegrableOn U (closure Ω) volume :=
    hUloc.locallyIntegrableOn univ |>.integrableOn_compact_subset (by simp) hΩbar
  have hDint : IntegrableOn (fderiv ℝ U) (closure Ω) volume :=
    hDloc.locallyIntegrableOn univ |>.integrableOn_compact_subset (by simp) hΩbar
  have hUIntΩ : IntegrableOn U Ω volume := hUInt.mono_set subset_closure
  have hDintΩ : IntegrableOn (fderiv ℝ U) Ω volume := hDint.mono_set subset_closure
  have hΩmeasure : volume Ω < ⊤ := by
    calc
      volume Ω ≤ volume (closure Ω) := measure_mono subset_closure
      _ < ⊤ := hΩbar.measure_lt_top
  have hUInt' : MemLp U 1 (volume.restrict Ω) := memLp_one_iff_integrable.mpr hUIntΩ
  have hDint' : MemLp (fderiv ℝ U) 1 (volume.restrict Ω) := memLp_one_iff_integrable.mpr hDintΩ
  let ρ : ℕ → ContDiffBump (0 : GKEK.Pos d) :=
    ContDiffBump.shrinking (by norm_num : (1 : ℝ) > 0)
  let A : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let uext : GKEK.Pos d → ℝ := Ω.indicator U
  let Dext : GKEK.Pos d → GKEK.Pos d →L[ℝ] ℝ := Ω.indicator (fderiv ℝ U)
  let W : ℕ → GKEK.Pos d → ℝ := fun n =>
    ((ρ n).normed volume ⋆[A, volume] uext)
  have huExtInt : Integrable uext volume := hUIntΩ.integrable_indicator hΩopen.measurableSet
  have hDExtInt : Integrable Dext volume := hDintΩ.integrable_indicator hΩopen.measurableSet
  have hWcd (n : ℕ) : ContDiff ℝ ∞ (W n) := by
    dsimp [W, A]
    exact (ρ n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (ρ n).contDiff_normed huExtInt.locallyIntegrable
  have hρ : Filter.Tendsto (fun n : ℕ => (ρ n).rOut) atTop (nhds 0) := by
    simpa [ρ] using ContDiffBump.tendsto_rOut_shrinking (c := (0 : GKEK.Pos d))
      (by norm_num : (1 : ℝ) > 0)
  have hUuniform : UniformContinuousOn U (Metric.thickening (1 : ℝ) K) := by
    have hKext : IsCompact (Metric.cthickening (2 : ℝ) K) := hK.cthickening
    exact (hKext.uniformContinuousOn_of_continuous hLip.continuous.continuousOn).mono
      (Metric.thickening_subset_cthickening_of_le (by norm_num : (1 : ℝ) ≤ 2) K)
  have hUextUniform : UniformContinuousOn uext (Metric.thickening (1 : ℝ) K) := by
    apply hUuniform.congr
    intro x hx
    have hxΩ : x ∈ Ω := Metric.thickening_mono
      (by norm_num : (1 : ℝ) ≤ 2) K hx
    simp [uext, hxΩ]
  have hWuniform : TendstoUniformlyOn W U atTop K := by
    have hconv := ContDiffBump.tendstoUniformlyOn_normed_convolution
      (μ := volume) (ρ := ρ) hρ one_pos hUextUniform
      huExtInt.aestronglyMeasurable
    refine hconv.congr_right ?_
    intro x hx
    simp [uext, Ω, hKΩ hx]
  have hWderiv (n : ℕ) (x : GKEK.Pos d) (hx : x ∈ K) :
      fderiv ℝ (W n) x =
        ((Dext ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume]
          (ρ n).normed volume) x) := by
    change fderiv ℝ ((ρ n).normed volume ⋆[A, volume] uext) x = _
    have hball : Metric.closedBall x (ρ n).rOut ⊆ Ω := by
      intro y hy
      have hxy : dist y x ≤ (ρ n).rOut := Metric.mem_closedBall.mp hy
      have hρlt : (ρ n).rOut < 2 := by
        simp only [ρ, ContDiffBump.rOut_shrinking]
        have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        rw [div_lt_iff₀ hden]
        nlinarith
      apply Metric.mem_thickening_iff.mpr
      refine ⟨x, hx, ?_⟩
      exact hxy.trans_lt hρlt
    have hh := hweak.fderiv_indicator_convolution_normed
      hUInt' hDint' le_rfl le_rfl (ρ n) x hball
    simpa [Dext, convolution_flip] using hh
  have hderivConv : Tendsto (fun n => ∫⁻ x in K,
      ‖((Dext ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume]
          (ρ n).normed volume) x) - fderiv ℝ U x‖ₑ ∂volume) atTop (nhds 0) := by
    have hbase := TauCeti.tendsto_setLIntegral_enorm_normed_convolution_sub
      hρ hDExtInt.locallyIntegrable hK
    have hright : Tendsto (fun n => ∫⁻ x in K,
        ‖((Dext ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume]
          (ρ n).normed volume) x) - Dext x‖ₑ ∂volume) atTop (nhds 0) := by
      simpa only [convolution_flip] using hbase
    have hseq : (fun n => ∫⁻ x in K,
        ‖((Dext ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume]
          (ρ n).normed volume) x) - fderiv ℝ U x‖ₑ ∂volume) =
        (fun n => ∫⁻ x in K,
          ‖((Dext ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume]
            (ρ n).normed volume) x) - Dext x‖ₑ ∂volume) := by
      funext n
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      simp [Dext, hKΩ hx]
    rw [hseq]
    exact hright
  have hfinish : Tendsto (fun n => ∫⁻ x in K,
      ‖fderiv ℝ (W n) x - fderiv ℝ U x‖ₑ ∂volume) atTop (nhds 0) := by
    have hfun : (fun n => ∫⁻ x in K,
        ‖fderiv ℝ (W n) x - fderiv ℝ U x‖ₑ ∂volume) =
        (fun n => ∫⁻ x in K,
          ‖((Dext ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume]
            (ρ n).normed volume) x) - fderiv ℝ U x‖ₑ ∂volume) := by
      funext n
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      rw [hWderiv n x hx]
    rw [hfun]
    exact hderivConv
  exact ⟨W, hWcd, hWuniform, hfinish⟩

private theorem localPairing_aeEq_of_phaseTest_integrals {d : ℕ}
    {f g : GKEK.Phase d → ℝ}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (hpair : ∀ a, GKEK.IsPhaseTest a →
      (∫ x, a x * f x ∂volume) = ∫ x, a x * g x ∂volume) :
    f =ᵐ[volume] g := by
  apply ae_eq_of_integral_contDiff_smul_eq hf hg
  intro a ha hcompact
  simpa only [smul_eq_mul] using hpair a ⟨ha, hcompact⟩

set_option linter.style.haveILetI false in
private theorem localPairing_boundedLocallyMemLp {d : ℕ}
    (f : GKEK.Phase d → ℝ)
    (hf : EssentiallyBoundedOn volume Set.univ f) :
    LocallyMemLpOn volume Set.univ f := by
  intro K hK hKU
  have hfTop : MemLp f (⊤ : ℝ≥0∞) volume := by
    simpa [EssentiallyBoundedOn] using hf
  letI instCauchyLocalPairingFiniteCompact : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  exact (hfTop.mono_measure Measure.restrict_le_self).mono_exponent (by norm_num)

private theorem localPairing_phaseMollify_smulConvolution {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (δ : {s : ℝ // 0 < s}) (f : GKEK.Phase d → ℝ) :
    phaseMollify φ δ f = fun x =>
      ∫ y, phaseMollifier φ δ (x - y) • f y ∂volume := by
  funext x
  simp only [phaseMollify, smul_eq_mul]
  apply integral_congr_ae
  filter_upwards with y
  ring

set_option linter.style.haveILetI false in
private theorem localPairing_forceDivergenceLocallyMemLp {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (φ : GKEK.Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (w : GKEK.Phase d → ℝ)
    (hbounded : EssentiallyBoundedOn volume Set.univ w) :
    LocallyMemLpOn volume Set.univ
      (fun x => momentumDivergence
        (fun z : ℝ × GKEK.Phase d =>
          forceCommutator U φ δ (fun y => w y.2) z.1 z.2) (0, x)) := by
  intro K hK hKU
  have hw : LocallyMemLpOn volume Set.univ w := by
    intro K₀ hK₀ hK₀U
    have hwTop : MemLp w (⊤ : ℝ≥0∞) volume := by
      simpa [EssentiallyBoundedOn] using hbounded
    letI instCauchyLocalPairingFiniteCompact : IsFiniteMeasure (volume.restrict K₀) :=
      ⟨by simpa using hK₀.measure_lt_top⟩
    have hwTopK : MemLp w (⊤ : ℝ≥0∞) (volume.restrict K₀) :=
      hwTop.mono_measure Measure.restrict_le_self
    exact hwTopK.mono_exponent (by norm_num)
  have hzero : HasWeakMomentumGradientOn Set.univ
      (fun _ : GKEK.Phase d => 0) (fun _ => 0) := by
    refine ⟨isOpen_univ, aestronglyMeasurable_const, ?_, ?_, ?_⟩
    · intro K₀ hK₀ hK₀U
      exact MemLp.zero
    · intro K₀ hK₀ hK₀U
      exact MemLp.zero
    · intro a ha haU i
      simp
  have hχ : ContDiff ℝ ∞ (fun _ : GKEK.Phase d => (0 : ℝ)) := contDiff_const
  have hχK : tsupport (fun _ : GKEK.Phase d => (0 : ℝ)) ⊆ K := by
    simp
  have hguard : ∀ x ∈ K, Metric.closedBall x δ.1 ⊆ Set.univ := by
    intro x hx y hy
    trivial
  have hUlip : LocallyLipschitzOn (GKEK.projQ Set.univ) U := by
    simpa [GKEK.projQ] using hLip.locallyLipschitzOn
  have hpair := forceEnergyStationaryPairing U ε hε Set.univ isOpen_univ hUlip
    (fun _ : GKEK.Phase d => (0 : ℝ)) hχ K hK hχK φ hφ δ hguard
    (fun _ : GKEK.Phase d => (0 : ℝ)) (fun _ => 0) w hzero hw
  simpa only [momentumDivergence] using hpair.2.2.1

/-- Equation (ca:eq:local-pairing): phase mollification of a weak stationary equation, with its
scalar and force commutator terms retained. -/
theorem localPairing_mollifiedEquation {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (direction : GKEK.KineticOperatorDirection)
    (φ : GKEK.Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (u r : GKEK.Phase d → ℝ)
    (G : GKEK.Phase d → GKEK.Pos d)
    (hG : HasWeakMomentumGradientOn Set.univ u G)
    (hEq : GKEK.WeakNegativeGeneratorEquationOn direction Set.univ U γ ε u r)
    (a : GKEK.Phase d → ℝ) (ha : GKEK.IsPhaseTest a)
    (haδ : tsupport a ⊆ phaseδInterior Set.univ δ.1) :
    GKEK.OrdinaryPhaseTestPairing direction (phaseδInterior Set.univ δ.1) U γ ε
        (phaseMollify φ δ u) a =
      (∫ y in Set.univ, r y *
        (∫ x, a x * phaseMollifier φ δ (x-y) ∂volume) ∂volume) -
        (∫ x, a x * commutator (fun z : ℝ × GKEK.Phase d => u z.2)
          direction γ φ δ 0 x ∂volume) -
        (if direction = .forward then 1 else -1) *
          ∫ x, inner ℝ (forceCommutator U φ δ
            (fun z : ℝ × GKEK.Phase d => u z.2) 0 x)
            (GKEK.gradP (fun z => a z.2) (0,x)) ∂volume := by
  have hUloc : LocallyLipschitzOn (GKEK.projQ Set.univ) U := by
    simpa [GKEK.projQ] using hLip.locallyLipschitzOn
  have huLoc : LocallyMemLpOn volume Set.univ u := hG.2.2.1
  have hrLoc : LocallyIntegrableOn r Set.univ volume := hEq.2.2.1
  have hMollified := GKEK.Internal.Cauchy.kineticMollifiedEquation
    U γ ε hγ hε direction φ hφ δ
  exact hMollified.2.2.2.1 Set.univ isOpen_univ hUloc u r huLoc hrLoc hEq
    δ a ha haδ

/-- Equation (ca:eq:local-pairing): the two stationary equations after phase mollification, with
their respective scalar and force commutators. -/
theorem localPairing_mollifiedEquations {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (φ : GKEK.Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (u w r rStar : GKEK.Phase d → ℝ) (G H : GKEK.Phase d → GKEK.Pos d)
    (hG : HasWeakMomentumGradientOn Set.univ u G)
    (hH : HasWeakMomentumGradientOn Set.univ w H)
    (hu : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε u r)
    (hw : GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε w rStar)
    (χ : GKEK.Phase d → ℝ) (hχ : GKEK.IsPhaseTest χ) :
    (GKEK.OrdinaryPhaseTestPairing .forward (phaseδInterior Set.univ δ.1) U γ ε
        (phaseMollify φ δ u) χ =
      (∫ y in Set.univ, r y *
        (∫ x, χ x * phaseMollifier φ δ (x-y) ∂volume) ∂volume) -
        (∫ x, χ x * commutator (fun z : ℝ × GKEK.Phase d => u z.2)
          .forward γ φ δ 0 x ∂volume) -
        ∫ x, inner ℝ (forceCommutator U φ δ
          (fun z : ℝ × GKEK.Phase d => u z.2) 0 x)
          (GKEK.gradP (fun z => χ z.2) (0,x)) ∂volume) ∧
    (GKEK.OrdinaryPhaseTestPairing .adjoint (phaseδInterior Set.univ δ.1) U γ ε
        (phaseMollify φ δ w) χ =
      (∫ y in Set.univ, rStar y *
        (∫ x, χ x * phaseMollifier φ δ (x-y) ∂volume) ∂volume) -
        (∫ x, χ x * commutator (fun z : ℝ × GKEK.Phase d => w z.2)
          .adjoint γ φ δ 0 x ∂volume) +
        ∫ x, inner ℝ (forceCommutator U φ δ
          (fun z : ℝ × GKEK.Phase d => w z.2) 0 x)
          (GKEK.gradP (fun z => χ z.2) (0,x)) ∂volume) := by
  have hχδ : tsupport χ ⊆ phaseδInterior Set.univ δ.1 := by
    intro x _
    exact Set.subset_univ _
  constructor
  · simpa using localPairing_mollifiedEquation U γ ε hγ hε hLip .forward φ hφ δ
      u r G hG hu χ hχ hχδ
  · simpa using localPairing_mollifiedEquation U γ ε hγ hε hLip .adjoint φ hφ δ
      w rStar H hH hw χ hχ hχδ

private theorem localPairing_mollifiedOperatorPairing {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (direction : GKEK.KineticOperatorDirection)
    (φ : GKEK.Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (u r : GKEK.Phase d → ℝ)
    (G : GKEK.Phase d → GKEK.Pos d)
    (hG : HasWeakMomentumGradientOn Set.univ u G)
    (hEq : GKEK.WeakNegativeGeneratorEquationOn direction Set.univ U γ ε u r)
    (a : GKEK.Phase d → ℝ) (ha : GKEK.IsPhaseTest a) :
    ∫ x, a x * (if direction = .forward then
        -GKEK.generator U γ ε (fun z => phaseMollify φ δ u z.2) (0, x)
      else -GKEK.adjOp U γ ε (fun z => phaseMollify φ δ u z.2) (0, x)) ∂volume =
      (∫ y in Set.univ, r y *
        (∫ x, a x * phaseMollifier φ δ (x-y) ∂volume) ∂volume) -
        (∫ x, a x * commutator (fun z : ℝ × GKEK.Phase d => u z.2)
          direction γ φ δ 0 x ∂volume) -
        (if direction = .forward then 1 else -1) *
          ∫ x, inner ℝ (forceCommutator U φ δ
            (fun z : ℝ × GKEK.Phase d => u z.2) 0 x)
            (GKEK.gradP (fun z => a z.2) (0,x)) ∂volume := by
  have hUloc : LocallyLipschitzOn (GKEK.projQ Set.univ) U := by
    simpa [GKEK.projQ] using hLip.locallyLipschitzOn
  have hInterior : phaseδInterior (Set.univ : Set (GKEK.Phase d)) δ.1 = Set.univ := by
    ext x
    simp [phaseδInterior]
  have hsmooth : ContDiffOn ℝ ∞ (phaseMollify φ δ u) Set.univ := by
    simpa [hInterior] using phaseMollify_contDiffOn_phaseδInterior
      (D := Set.univ) isOpen_univ φ hφ δ u hEq.2.1
  have hoperator := phaseLebesgueAdjoint_pairing_of_contDiffOn U γ ε hγ hε
    direction Set.univ isOpen_univ hUloc (phaseMollify φ δ u) hsmooth a ha (by simp)
  have hpair := localPairing_mollifiedEquation U γ ε hγ hε hLip direction φ hφ δ
    u r G hG hEq a ha (by simp [hInterior])
  have hrewrite : GKEK.OrdinaryPhaseTestPairing direction Set.univ U γ ε
      (phaseMollify φ δ u) a =
      ∫ x, a x * (if direction = .forward then
        -GKEK.generator U γ ε (fun z => phaseMollify φ δ u z.2) (0, x)
      else -GKEK.adjOp U γ ε (fun z => phaseMollify φ δ u z.2) (0, x)) ∂volume := by
    calc
      _ = -(∫ x, a x * (if direction = .forward then
          GKEK.generator U γ ε (fun z => phaseMollify φ δ u z.2) (0, x)
        else GKEK.adjOp U γ ε (fun z => phaseMollify φ δ u z.2) (0, x)) ∂volume) := hoperator
      _ = ∫ x, -(a x * (if direction = .forward then
          GKEK.generator U γ ε (fun z => phaseMollify φ δ u z.2) (0, x)
        else GKEK.adjOp U γ ε (fun z => phaseMollify φ δ u z.2) (0, x))) ∂volume := by
          rw [integral_neg]
      _ = _ := by
          apply integral_congr_ae
          filter_upwards with x
          split_ifs <;> ring
  have hpair' : GKEK.OrdinaryPhaseTestPairing direction Set.univ U γ ε
      (phaseMollify φ δ u) a =
      (∫ y in Set.univ, r y *
        (∫ x, a x * phaseMollifier φ δ (x-y) ∂volume) ∂volume) -
        (∫ x, a x * commutator (fun z : ℝ × GKEK.Phase d => u z.2)
          direction γ φ δ 0 x ∂volume) -
        (if direction = .forward then 1 else -1) *
          ∫ x, inner ℝ (forceCommutator U φ δ
            (fun z : ℝ × GKEK.Phase d => u z.2) 0 x)
            (GKEK.gradP (fun z => a z.2) (0,x)) ∂volume := by
    simpa [hInterior] using hpair
  rw [← hrewrite]
  exact hpair'

/-- Equation (ca:eq:local-pairing), localized stationary duality. -/
theorem localPairing {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (_hU0 : ∀ q, 0 ≤ U q)
    (u w r rStar : GKEK.Phase d → ℝ) (G H : GKEK.Phase d → GKEK.Pos d)
    (hG : HasWeakMomentumGradientOn Set.univ u G)
    (hH : HasWeakMomentumGradientOn Set.univ w H)
    (hu : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε u r)
    (hw : GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε w rStar)
    (hbounded : EssentiallyBoundedOn volume Set.univ u ∧
      EssentiallyBoundedOn volume Set.univ w ∧
      EssentiallyBoundedOn volume Set.univ r ∧
      EssentiallyBoundedOn volume Set.univ rStar)
    (_hL2 : MemLp G 2 (GKEK.gibbs U ε) ∧ MemLp H 2 (GKEK.gibbs U ε))
    (χ : GKEK.Phase d → ℝ) (hχ : GKEK.IsPhaseTest χ) :
    ∫ x, χ x * (r x * w x - u x * rStar x) ∂GKEK.gibbs U ε =
      ∫ x, u x * w x * hamiltonianTransport U (fun z => χ z.2) (0, x)
          ∂GKEK.gibbs U ε +
      γ * ε * ∫ x,
        inner ℝ (w x • G x - u x • H x)
          (GKEK.gradP (fun z => χ z.2) (0, x)) ∂GKEK.gibbs U ε := by
  classical
  let K : Set (GKEK.Phase d) := tsupport χ
  let μK : Measure (GKEK.Phase d) := volume.restrict K
  have hK : IsCompact K := by
    simpa [K] using hχ.2.isCompact
  let δ : ℕ → {s : ℝ // 0 < s} := fun n =>
    ⟨((n : ℝ) + 1)⁻¹, by positivity⟩
  have hδ : Tendsto (fun n => (δ n).1) atTop (𝓝 0) := by
    simpa [δ, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨φ, hφ⟩ := localPairing_existsPhaseMollifier d
  have huLoc : LocallyMemLpOn volume Set.univ u := hG.2.2.1
  have hwLoc : LocallyMemLpOn volume Set.univ w := hH.2.2.1
  have hrLoc : LocallyMemLpOn volume Set.univ r :=
    localPairing_boundedLocallyMemLp r hbounded.2.2.1
  have hsLoc : LocallyMemLpOn volume Set.univ rStar :=
    localPairing_boundedLocallyMemLp rStar hbounded.2.2.2
  let a : ℕ → GKEK.Phase d → ℝ := fun n => phaseMollify φ (δ n) u
  let b : ℕ → GKEK.Phase d → ℝ := fun n => phaseMollify φ (δ n) w
  let A : ℕ → GKEK.Phase d → GKEK.Pos d := fun n x =>
    GKEK.gradP (fun z => a n z.2) (0, x)
  let B : ℕ → GKEK.Phase d → GKEK.Pos d := fun n x =>
    GKEK.gradP (fun z => b n z.2) (0, x)
  let C : ℕ → GKEK.Phase d → ℝ := fun n x =>
    commutator (fun z : ℝ × GKEK.Phase d => u z.2) .forward γ φ (δ n) 0 x
  let E0 : ℕ → GKEK.Phase d → ℝ := fun n x =>
    commutator (fun z : ℝ × GKEK.Phase d => w z.2) .adjoint γ φ (δ n) 0 x
  let D : ℕ → GKEK.Phase d → ℝ := fun n x =>
    momentumDivergence
      (fun z => forceCommutator U φ (δ n) (fun y => u y.2) 0 z.2) (0, x)
  let E : ℕ → GKEK.Phase d → ℝ := fun n x =>
    momentumDivergence
      (fun z => forceCommutator U φ (δ n) (fun y => w y.2) 0 z.2) (0, x)
  let f : ℕ → GKEK.Phase d → ℝ := fun n x =>
    phaseMollify φ (δ n) r x - C n x
  let g : ℕ → GKEK.Phase d → ℝ := fun n x =>
    phaseMollify φ (δ n) rStar x - E0 n x
  have hphaseU (n : ℕ) : a n = fun x =>
      ∫ y, phaseMollifier φ (δ n) (x-y) • u y ∂volume := by
    simpa [a] using localPairing_phaseMollify_smulConvolution φ (δ n) u
  have hphaseW (n : ℕ) : b n = fun x =>
      ∫ y, phaseMollifier φ (δ n) (x-y) • w y ∂volume := by
    simpa [b] using localPairing_phaseMollify_smulConvolution φ (δ n) w
  have hphaseR (n : ℕ) : phaseMollify φ (δ n) r = fun x =>
      ∫ y, phaseMollifier φ (δ n) (x-y) • r y ∂volume :=
    localPairing_phaseMollify_smulConvolution φ (δ n) r
  have hphaseS (n : ℕ) : phaseMollify φ (δ n) rStar = fun x =>
      ∫ y, phaseMollifier φ (δ n) (x-y) • rStar y ∂volume :=
    localPairing_phaseMollify_smulConvolution φ (δ n) rStar
  have hconvU := localPairing_phaseConvolutionL2 (E := ℝ) φ hφ δ hδ u huLoc K hK
  have hconvW := localPairing_phaseConvolutionL2 (E := ℝ) φ hφ δ hδ w hwLoc K hK
  have hconvR := localPairing_phaseConvolutionL2 (E := ℝ) φ hφ δ hδ r hrLoc K hK
  have hconvS := localPairing_phaseConvolutionL2 (E := ℝ) φ hφ δ hδ rStar hsLoc K hK
  have hconvG := localPairing_phaseConvolutionL2 (E := GKEK.Pos d) φ hφ δ hδ
    G hG.2.2.2.1 K hK
  have hconvH := localPairing_phaseConvolutionL2 (E := GKEK.Pos d) φ hφ δ hδ
    H hH.2.2.2.1 K hK
  have hmU (n : ℕ) := localPairing_mollifiedMomentum u G hG φ hφ (δ n)
  have hmW (n : ℕ) := localPairing_mollifiedMomentum w H hH φ hφ (δ n)
  have hAeq (n : ℕ) : A n = fun x =>
      ∫ y, phaseMollifier φ (δ n) (x - y) • G y ∂volume := by
    funext x
    simpa [A, a] using (hmU n).2.2 x
  have hBeq (n : ℕ) : B n = fun x =>
      ∫ y, phaseMollifier φ (δ n) (x - y) • H y ∂volume := by
    funext x
    simpa [B, b] using (hmW n).2.2 x
  have hweakA : ∀ n, HasWeakMomentumGradientOn Set.univ (a n) (A n) := by
    intro n
    simpa [a, A] using (hmU n).2.1
  have hweakB : ∀ n, HasWeakMomentumGradientOn Set.univ (b n) (B n) := by
    intro n
    simpa [b, B] using (hmW n).2.1
  have haSmooth : ∀ n, ContDiff ℝ ∞ (a n) := by
    intro n
    simpa [a] using (hmU n).1
  have hbSmooth : ∀ n, ContDiff ℝ ∞ (b n) := by
    intro n
    simpa [b] using (hmW n).1
  have haData : (∀ n, MemLp (a n) 2 μK) ∧ MemLp u 2 μK ∧
      Tendsto (fun n => eLpNorm (fun x => a n x - u x) 2 μK) atTop (𝓝 0) := by
    refine ⟨?_, huLoc K hK (subset_univ K), ?_⟩
    · intro n
      rw [hphaseU n]
      exact hconvU.1 n
    · simpa only [hphaseU] using hconvU.2
  have hbData : (∀ n, MemLp (b n) 2 μK) ∧ MemLp w 2 μK ∧
      Tendsto (fun n => eLpNorm (fun x => b n x - w x) 2 μK) atTop (𝓝 0) := by
    refine ⟨?_, hwLoc K hK (subset_univ K), ?_⟩
    · intro n
      rw [hphaseW n]
      exact hconvW.1 n
    · simpa only [hphaseW] using hconvW.2
  have hAData : (∀ n, MemLp (A n) 2 μK) ∧ MemLp G 2 μK ∧
      Tendsto (fun n => eLpNorm (fun x => A n x - G x) 2 μK) atTop (𝓝 0) := by
    refine ⟨?_, hG.2.2.2.1 K hK (subset_univ K), ?_⟩
    · intro n
      rw [hAeq n]
      exact hconvG.1 n
    · simpa only [hAeq] using hconvG.2
  have hBData : (∀ n, MemLp (B n) 2 μK) ∧ MemLp H 2 μK ∧
      Tendsto (fun n => eLpNorm (fun x => B n x - H x) 2 μK) atTop (𝓝 0) := by
    refine ⟨?_, hH.2.2.2.1 K hK (subset_univ K), ?_⟩
    · intro n
      rw [hBeq n]
      exact hconvH.1 n
    · simpa only [hBeq] using hconvH.2
  have hcommULoc (n : ℕ) :=
    localPairing_commutatorLocallyMemLp .forward γ φ hφ (δ n) u huLoc
  have hcommWLoc (n : ℕ) :=
    localPairing_commutatorLocallyMemLp .adjoint γ φ hφ (δ n) w hwLoc
  have hcommUTend := localPairing_commutators_tendsto U hLip .forward γ hγ φ hφ
    δ hδ u huLoc K hK
  have hcommWTend := localPairing_commutators_tendsto U hLip .adjoint γ hγ φ hφ
    δ hδ w hwLoc K hK
  have hsourceR : Tendsto
      (fun n => eLpNorm (fun x => phaseMollify φ (δ n) r x - r x) 2 μK)
      atTop (𝓝 0) := by
    simpa only [hphaseR] using hconvR.2
  have hsourceS : Tendsto
      (fun n => eLpNorm (fun x => phaseMollify φ (δ n) rStar x - rStar x) 2 μK)
      atTop (𝓝 0) := by
    simpa only [hphaseS] using hconvS.2
  have hfData : (∀ n, MemLp (f n) 2 μK) ∧ MemLp r 2 μK ∧
      Tendsto (fun n => eLpNorm (fun x => f n x - r x) 2 μK) atTop (𝓝 0) := by
    have hmajor : Tendsto
        (fun n => eLpNorm (fun x => phaseMollify φ (δ n) r x - r x) 2 μK +
          eLpNorm (fun x => C n x) 2 μK) atTop (𝓝 0) := by
      simpa [C, commutator] using hsourceR.add hcommUTend.1
    refine ⟨?_, hrLoc K hK (subset_univ K), ?_⟩
    · intro n
      dsimp [f]
      have hconv : MemLp (phaseMollify φ (δ n) r) 2 μK := by
        rw [hphaseR n]
        exact hconvR.1 n
      have hcomm : MemLp (C n) 2 μK := by
        exact hcommULoc n K hK (subset_univ K)
      exact hconv.sub hcomm
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds hmajor ?_ ?_
      · filter_upwards with n
        exact bot_le
      · filter_upwards with n
        have heq : (fun x => f n x - r x) =ᵐ[μK]
            (fun x => (phaseMollify φ (δ n) r x - r x) - C n x) := by
          filter_upwards with x
          simp [f, C]
          ring
        rw [eLpNorm_congr_ae heq]
        exact eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hgData : (∀ n, MemLp (g n) 2 μK) ∧ MemLp rStar 2 μK ∧
      Tendsto (fun n => eLpNorm (fun x => g n x - rStar x) 2 μK)
        atTop (𝓝 0) := by
    have hmajor : Tendsto
        (fun n => eLpNorm (fun x => phaseMollify φ (δ n) rStar x - rStar x) 2 μK +
          eLpNorm (fun x => E0 n x) 2 μK) atTop (𝓝 0) := by
      simpa [E0, commutator] using hsourceS.add hcommWTend.1
    refine ⟨?_, hsLoc K hK (subset_univ K), ?_⟩
    · intro n
      dsimp [g]
      have hconv : MemLp (phaseMollify φ (δ n) rStar) 2 μK := by
        rw [hphaseS n]
        exact hconvS.1 n
      have hcomm : MemLp (E0 n) 2 μK := by
        exact hcommWLoc n K hK (subset_univ K)
      exact hconv.sub hcomm
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds hmajor ?_ ?_
      · filter_upwards with n
        exact bot_le
      · filter_upwards with n
        have heq : (fun x => g n x - rStar x) =ᵐ[μK]
            (fun x => (phaseMollify φ (δ n) rStar x - rStar x) - E0 n x) := by
          filter_upwards with x
          simp [g, E0]
          ring
        rw [eLpNorm_congr_ae heq]
        exact eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hpointU (n : ℕ) : ∀ᵐ x ∂volume,
      -GKEK.generator U γ ε (fun z => a n z.2) (0, x) = f n x + D n x := by
    have hpoint := localPairing_mollifiedPointwiseEquation U γ ε hγ hε hLip
      .forward φ hφ (δ n) u r huLoc hu
    simpa [a, f, C, D] using hpoint
  have hpointW (n : ℕ) : ∀ᵐ x ∂volume,
      -GKEK.adjOp U γ ε (fun z => b n z.2) (0, x) = g n x - E n x := by
    have hpoint := localPairing_mollifiedPointwiseEquation U γ ε hγ hε hLip
      .adjoint φ hφ (δ n) w rStar hwLoc hw
    filter_upwards [hpoint] with x hx
    simpa [b, g, E0, E, sub_eq_add_neg] using hx
  have hpointUK (n : ℕ) : ∀ᵐ x ∂μK,
      -GKEK.generator U γ ε (fun z => a n z.2) (0, x) = f n x + D n x := by
    exact (hpointU n).filter_mono (ae_mono Measure.restrict_le_self)
  have hpointWK (n : ℕ) : ∀ᵐ x ∂μK,
      -GKEK.adjOp U γ ε (fun z => b n z.2) (0, x) = g n x - E n x := by
    exact (hpointW n).filter_mono (ae_mono Measure.restrict_le_self)
  have hbalance (n : ℕ) := localPairing_weightedBalance U γ ε hγ hε hLip χ
    (a n) (b n) (f n) (g n) (D n) (E n) hχ (haSmooth n) (hbSmooth n)
    (hfData.1 n) (hgData.1 n) (hpointUK n) (hpointWK n)
  have hforceErrU := localPairing_forceError_tendsto U ε hε hLip χ hχ φ hφ δ
    u huLoc hcommUTend.2 b B hweakB w H hbData.2.1 hBData.2.1
      hbData.2.2 hBData.2.2
  have hforceErrW := localPairing_forceError_tendsto U ε hε hLip χ hχ φ hφ δ
    w hwLoc hcommWTend.2 a A hweakA u G haData.2.1 hAData.2.1
      haData.2.2 hAData.2.2
  have hbulk := localPairing_bulkLimits U γ ε hε hLip χ hχ
    a b f g A B u w r rStar G H haData hbData hfData hgData hAData hBData
  let leftSeq : ℕ → ℝ := fun n =>
    ∫ x, χ x * (f n x * b n x - a n x * g n x) ∂GKEK.gibbs U ε
  let rightSeq : ℕ → ℝ := fun n =>
    (∫ x, a n x * b n x * hamiltonianTransport U (fun z => χ z.2) (0, x)
      ∂GKEK.gibbs U ε) +
      γ * ε * ∫ x, inner ℝ (b n x • A n x - a n x • B n x)
        (GKEK.gradP (fun z => χ z.2) (0, x)) ∂GKEK.gibbs U ε
  let errorU : ℕ → ℝ := fun n => ∫ x, χ x * b n x * D n x ∂GKEK.gibbs U ε
  let errorW : ℕ → ℝ := fun n => ∫ x, χ x * a n x * E n x ∂GKEK.gibbs U ε
  have hbalanceSeq (n : ℕ) : leftSeq n + errorU n + errorW n = rightSeq n := by
    simpa [leftSeq, errorU, errorW, rightSeq, A, B, inner_sub_left, inner_smul_left] using
      hbalance n
  have hleftLim : Tendsto leftSeq atTop
      (𝓝 (∫ x, χ x * (r x * w x - u x * rStar x) ∂GKEK.gibbs U ε)) := by
    simpa [leftSeq] using hbulk.1
  have hrightLim : Tendsto rightSeq atTop
      (𝓝 ((∫ x, u x * w x * hamiltonianTransport U (fun z => χ z.2) (0, x)
        ∂GKEK.gibbs U ε) +
      γ * ε * ∫ x, inner ℝ (w x • G x - u x • H x)
        (GKEK.gradP (fun z => χ z.2) (0, x)) ∂GKEK.gibbs U ε)) := by
    simpa [rightSeq, inner_sub_left, inner_smul_left] using hbulk.2
  have herrorULim : Tendsto errorU atTop (𝓝 0) := by
    simpa [errorU, D] using hforceErrU
  have herrorWLim : Tendsto errorW atTop (𝓝 0) := by
    simpa [errorW, E] using hforceErrW
  have hleftOtherLim : Tendsto leftSeq atTop (𝓝
      ((∫ x, u x * w x * hamiltonianTransport U (fun z => χ z.2) (0, x)
        ∂GKEK.gibbs U ε) +
      γ * ε * ∫ x, inner ℝ (w x • G x - u x • H x)
        (GKEK.gradP (fun z => χ z.2) (0, x)) ∂GKEK.gibbs U ε)) := by
    have hsub : Tendsto (fun n => rightSeq n - errorU n - errorW n) atTop
        (𝓝 ((∫ x, u x * w x * hamiltonianTransport U (fun z => χ z.2) (0, x)
          ∂GKEK.gibbs U ε) +
        γ * ε * ∫ x, inner ℝ (w x • G x - u x • H x)
          (GKEK.gradP (fun z => χ z.2) (0, x)) ∂GKEK.gibbs U ε)) := by
      simpa using (hrightLim.sub herrorULim).sub herrorWLim
    apply hsub.congr'
    filter_upwards with n
    have hseq : leftSeq n = rightSeq n - errorU n - errorW n := by
      linarith [hbalanceSeq n]
    exact hseq.symm
  exact tendsto_nhds_unique hleftLim hleftOtherLim

end GKEK.Internal.Cauchy

end
