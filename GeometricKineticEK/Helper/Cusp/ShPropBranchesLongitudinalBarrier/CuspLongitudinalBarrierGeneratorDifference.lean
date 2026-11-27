/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs
public import GeometricKineticEK.Foundations.KineticOperator
public import GeometricKineticEK.Helper.Cusp.ShPropBranchesLongitudinalBarrier.CuspLongitudinalCorrectionDerivative
public import GeometricKineticEK.Helper.Cusp.ShPropBranchesLongitudinalBarrier.CuspLongitudinalCorrectionSlices
import TauCeti.Analysis.Calculus.Rademacher

/-!
# Generator difference for the longitudinal barrier

The longitudinal barrier step in the proof of Proposition (sh:prop:branches). -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Laplacian ContDiff

namespace GKEK.Internal.Cusp

private theorem cuspLongitudinalBarrierChartPhaseMeasurePreserving {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) :
    MeasurePreserving
      (fun z : Chart (d - 1) × Chart (d - 1) =>
        cuspChartPhase Ψ (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2
          (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2)
      (volume : Measure (Chart (d - 1) × Chart (d - 1)))
      (volume : Measure (Phase d)) := by
  have hq : MeasurePreserving (Ψ.symm : Chart (d - 1) → Pos d)
      (volume : Measure (Chart (d - 1))) (volume : Measure (Pos d)) := by
    have hlin : MeasurePreserving (Ψ.symm.linearIsometryEquiv : Chart (d - 1) → Pos d)
        volume volume := LinearIsometryEquiv.measurePreserving _
    have hshift : MeasurePreserving (fun q : Pos d => q + Ψ.symm 0) volume volume :=
      measurePreserving_add_right volume (Ψ.symm 0)
    have h := hshift.comp hlin
    convert h using 1
    funext c
    have hc := Ψ.symm.map_vadd (0 : Chart (d - 1)) c
    simpa using hc
  have hp : MeasurePreserving
      (Ψ.linearIsometryEquiv.symm : Chart (d - 1) → Pos d) volume volume :=
    LinearIsometryEquiv.measurePreserving _
  have hcoords : MeasurePreserving
      (fun z : Chart (d - 1) × Chart (d - 1) =>
        (Ψ.symm z.1, Ψ.linearIsometryEquiv.symm z.2))
      (volume : Measure (Chart (d - 1) × Chart (d - 1)))
      (volume : Measure (Pos d × Pos d)) := by
    rw [MeasureTheory.Measure.volume_eq_prod (Chart (d - 1)) (Chart (d - 1)),
      MeasureTheory.Measure.volume_eq_prod (Pos d) (Pos d)]
    exact hq.prod hp
  have hphase : MeasurePreserving (WithLp.toLp 2 : Pos d × Pos d → Phase d)
      (volume : Measure (Pos d × Pos d)) (volume : Measure (Phase d)) :=
    WithLp.volume_preserving_toLp (Pos d) (Pos d)
  have h := hphase.comp hcoords
  have hfun :
      (fun z : Chart (d - 1) × Chart (d - 1) =>
        cuspChartPhase Ψ (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2
          (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2) =
        (WithLp.toLp 2 ∘ fun z : Chart (d - 1) × Chart (d - 1) =>
          (Ψ.symm z.1, Ψ.linearIsometryEquiv.symm z.2)) := by
    funext z
    simp only [cuspChartPhase, Phase.mk]
    apply congrArg (fun a : Pos d × Pos d => WithLp.toLp 2 a)
    apply Prod.ext
    · exact congrArg Ψ.symm (by
        change WithLp.toLp 2 (WithLp.ofLp z.1) = z.1
        exact WithLp.toLp_ofLp 2 z.1)
    · exact congrArg Ψ.linearIsometryEquiv.symm (by
        change WithLp.toLp 2 (WithLp.ofLp z.2) = z.2
        exact WithLp.toLp_ofLp 2 z.2)
  rw [hfun]
  exact h

private theorem cuspLongitudinalBarrierPhaseQQuasiMeasurePreserving {d : ℕ} :
    MeasureTheory.QuasiMeasurePreserving
      (fun x : Phase d => x.q)
      (volume : Measure (Phase d)) (volume : Measure (Pos d)) := by
  have hbase : MeasurePreserving
      (WithLp.ofLp : Phase d → Pos d × Pos d)
      (volume : Measure (Phase d)) (volume : Measure (Pos d × Pos d)) :=
    WithLp.volume_preserving_ofLp (Pos d) (Pos d)
  have hfst : MeasureTheory.QuasiMeasurePreserving (Prod.fst : Pos d × Pos d → Pos d)
      (volume : Measure (Pos d × Pos d)) (volume : Measure (Pos d)) := by
    rw [MeasureTheory.Measure.volume_eq_prod (Pos d) (Pos d)]
    exact MeasureTheory.Measure.quasiMeasurePreserving_fst
  have h := hfst.comp hbase.quasiMeasurePreserving
  exact h.congr (by
    filter_upwards with x
    rfl)

-- The source interface retains `hγ`; this algebraic identity does not need its strict bound.
set_option linter.unusedVariables false in
/-- Proves the longitudinal barrier step in the proof of Proposition (sh:prop:branches): the
barrier's longitudinal correction contributes exactly `-p₁ j(q₁)` to the generator almost everywhere
on the slab. -/
theorem cuspLongitudinalBarrierGeneratorDifference {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (U : Pos d → ℝ) (hUlip : LocallyLipschitz U)
    {S : Set (Chart (d - 1) × Chart (d - 1))}
    {f F k Ebar : ℝ → ℝ} {C C_R b γ ε θ K δ : ℝ}
    (hγ : 0 < γ) (hε : 0 < ε) (hθ : 0 < θ)
    (hS : ∀ z ∈ S, (WithLp.ofLp z.1).1 ∈ Ioo 0 δ)
    (hfconv : ConvexOn ℝ Set.univ f)
    (hfnonneg : ∀ t ∈ Ioo 0 δ, 0 ≤ f t)
    (hE : ∀ t ∈ Ioo 0 δ, DifferentiableAt ℝ Ebar t) :
    let j := fun t : ℝ =>
      C * ε / (θ ^ 2 * (ε + f t) ^ (3 / 2 : ℝ)) +
        C * (F t + C_R * K ^ b * (ε ^ b + k t ^ b)) / (θ * (ε + f t))
    IntervalIntegrable j volume 0 δ →
      ∀ᵐ z ∂(volume.restrict S),
        let q := WithLp.ofLp z.1
        let p := WithLp.ofLp z.2
        let x := cuspChartPhase Ψ q.1 q.2 p.1 p.2
        let Z := fun w : ℝ × Phase d =>
          let qw := WithLp.ofLp (Ψ w.2.q)
          let pw := WithLp.ofLp (Ψ.linearIsometryEquiv w.2.p)
          (pw.1 ^ 2 / 2 - f qw.1 - Ebar qw.1) ^ 2 /
            (θ ^ 2 * (ε + f qw.1) ^ 2)
        let B := fun w : ℝ × Phase d =>
          let co := cuspPhaseCoordinates Ψ w.2
          cuspLongitudinalBarrier f F k C C_R b ε θ K δ Ebar
            (WithLp.ofLp co.1).1 (WithLp.ofLp co.2).1
        GKEK.generator U γ ε B (0, x) =
          GKEK.generator U γ ε Z (0, x) - p.1 * j q.1 := by
  intro j hj
  have hjint : IntervalIntegrable j volume 0 δ := by
    simpa [j] using hj
  have hcorrection := cuspLongitudinalCorrectionDerivative hS hfconv hjint
  have hUpos : ∀ᵐ q : Pos d ∂(volume : Measure (Pos d)),
      DifferentiableAt ℝ U q := by
    filter_upwards [hUlip.locallyLipschitzOn.ae_differentiableAt_of_mem
      (μ := volume) isOpen_univ] with q hq
    exact hq (Set.mem_univ q)
  have hUphase := (cuspLongitudinalBarrierPhaseQQuasiMeasurePreserving (d := d)).ae hUpos
  have hchart :=
    (cuspLongitudinalBarrierChartPhaseMeasurePreserving Ψ).quasiMeasurePreserving.ae hUphase
  filter_upwards [hcorrection, ae_restrict_of_ae hchart] with z hzcor hzU
  intro q p x Z B
  let first : Chart (d - 1) →L[ℝ] ℝ :=
    WithLp.fstL (p := 2) (𝕜 := ℝ) (α := ℝ)
      (β := EuclideanSpace ℝ (Fin (d - 1)))
  let qcoord : Pos d → ℝ := fun y => first (Ψ y)
  let pcoord : ℝ := first (Ψ.linearIsometryEquiv x.p)
  have hzcor' :
      q.1 ∈ Ioo 0 δ ∧ DifferentiableAt ℝ f q.1 ∧
        HasDerivAt (fun s : ℝ => ∫ t in s..δ, j t) (-j q.1) q.1 := by
    simpa [q] using hzcor
  rcases hzcor' with ⟨hq, hfd, hcorr⟩
  have hxq : x.q = Ψ.symm (WithLp.toLp 2 (q.1, q.2)) := by
    simp [x, q, cuspChartPhase, Phase.q, Phase.mk]
  have hxp : x.p = Ψ.linearIsometryEquiv.symm (WithLp.toLp 2 (p.1, p.2)) := by
    simp [x, p, cuspChartPhase, Phase.p, Phase.mk]
  have hqcoord : qcoord x.q = q.1 := by
    simp [qcoord, first, hxq, Ψ.apply_symm_apply]
  have hpcoord : pcoord = p.1 := by
    simp [pcoord, first, hxp]
  have hUatx : DifferentiableAt ℝ U x.q := by
    simpa [q, p, x] using hzU
  have hΨ : HasFDerivAt (fun y : Pos d => Ψ y)
      Ψ.linearIsometryEquiv.toContinuousLinearMap x.q := by
    have h := Ψ.toContinuousAffineEquiv.toContinuousAffineMap.hasFDerivAt (x := x.q)
    have hlin : Ψ.toContinuousAffineEquiv.toContinuousAffineMap.contLinear =
        Ψ.linearIsometryEquiv.toContinuousLinearMap := by
      ext v
      rfl
    simpa [hlin] using h
  have hqcoord' : HasFDerivAt qcoord
      (first.comp Ψ.linearIsometryEquiv.toContinuousLinearMap) x.q := by
    exact first.comp_hasFDerivAt hΨ
  let H : ℝ → ℝ := fun s =>
    (pcoord ^ 2 / 2 - f s - Ebar s) ^ 2 / (θ ^ 2 * (ε + f s) ^ 2)
  have hΩ : 0 < ε + f q.1 := add_pos_of_pos_of_nonneg hε (hfnonneg q.1 hq)
  have hden : θ ^ 2 * (ε + f q.1) ^ 2 ≠ 0 := by
    exact mul_ne_zero (pow_ne_zero 2 hθ.ne') (pow_ne_zero 2 hΩ.ne')
  have hN : DifferentiableAt ℝ (fun s : ℝ => pcoord ^ 2 / 2 - f s - Ebar s) q.1 := by
    exact (differentiableAt_const _).sub hfd |>.sub (hE q.1 hq)
  have hD : DifferentiableAt ℝ (fun s : ℝ => θ ^ 2 * (ε + f s) ^ 2) q.1 := by
    exact (differentiableAt_const _).mul ((differentiableAt_const _).add hfd |>.pow 2)
  have hH : DifferentiableAt ℝ H q.1 := by
    exact (hN.pow 2).div hD hden
  have hZq : DifferentiableAt ℝ (fun y => Z (0, Phase.mk y x.p)) x.q := by
    change DifferentiableAt ℝ (H ∘ qcoord) x.q
    have hH' : DifferentiableAt ℝ H (qcoord x.q) := by
      simpa [hqcoord] using hH
    exact hH'.comp x.q hqcoord'.differentiableAt
  have hpcoordSmooth : ContDiff ℝ ∞ (fun v : Pos d => first (Ψ.linearIsometryEquiv v)) := by
    have hlin : ContDiff ℝ ∞ (Ψ.linearIsometryEquiv : Pos d → Chart (d - 1)) := by
      fun_prop
    change ContDiff ℝ ∞ (first ∘ Ψ.linearIsometryEquiv)
    exact ContDiff.continuousLinearMap_comp first hlin
  have hZp : ContDiffAt ℝ 2 (fun v => Z (0, Phase.mk x.q v)) x.p := by
    change ContDiffAt ℝ 2 (fun v : Pos d =>
      (first (Ψ.linearIsometryEquiv v) ^ 2 / 2 - f (qcoord x.q) - Ebar (qcoord x.q)) ^ 2 /
        (θ ^ 2 * (ε + f (qcoord x.q)) ^ 2)) x.p
    have hp := hpcoordSmooth.contDiffAt (x := x.p)
    fun_prop
  have hcorr' : HasDerivAt (fun s : ℝ => ∫ t in s..δ, j t) (-j q.1)
      (first (Ψ x.q)) := by
    change HasDerivAt (fun s : ℝ => ∫ t in s..δ, j t) (-j q.1) (qcoord x.q)
    have hcorrAt : HasDerivAt (fun s : ℝ => ∫ t in s..δ, j t)
        (-j (qcoord x.q)) (qcoord x.q) := by
      simpa [hqcoord] using hcorr
    exact hcorrAt.congr_deriv (by rw [hqcoord])
  have hslice := cuspLongitudinalCorrectionSlices Ψ Z
    (fun s : ℝ => ∫ t in s..δ, j t) x (-j q.1) hcorr' hZq hZp
  have hcorrEq : (fun w : ℝ × Phase d =>
      cuspLongitudinalBarrier f F k C C_R b ε θ K δ Ebar
        (WithLp.ofLp (cuspPhaseCoordinates Ψ w.2).1).1
        (WithLp.ofLp (cuspPhaseCoordinates Ψ w.2).2).1) =
      (fun w : ℝ × Phase d => Z w +
        (∫ t in (WithLp.ofLp (Ψ w.2.q)).1..δ, j t)) := by
    funext w
    simp [Z, cuspLongitudinalBarrier, cuspPhaseCoordinates, j]
  have hgradQ : inner ℝ x.p (GKEK.gradQ
      (fun w : ℝ × Phase d => Z w +
        (∫ t in (WithLp.ofLp (Ψ w.2.q)).1..δ, j t)) (0, x)) =
      inner ℝ x.p (GKEK.gradQ Z (0, x)) - p.1 * j q.1 := by
    have hsliceQ := hslice.1
    have hfirst : (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1 = p.1 := by
      simpa [first, pcoord] using hpcoord
    calc
      _ = inner ℝ x.p (GKEK.gradQ Z (0, x)) +
          (-j q.1) * (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1 := hsliceQ
      _ = inner ℝ x.p (GKEK.gradQ Z (0, x)) - p.1 * j q.1 := by
        rw [hfirst]
        ring
  have hgradP := hslice.2.1
  have hlapP := hslice.2.2
  have hgen : GKEK.generator U γ ε
      (fun w : ℝ × Phase d => Z w +
        (∫ t in (WithLp.ofLp (Ψ w.2.q)).1..δ, j t)) (0, x) =
      GKEK.generator U γ ε Z (0, x) - p.1 * j q.1 := by
    unfold GKEK.generator
    rw [hgradQ, hgradP, hlapP]
    ring
  simpa [q, p, x, Z, B, cuspPhaseCoordinates, hcorrEq] using hgen

end GKEK.Internal.Cusp

end
