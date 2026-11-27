/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.KineticOperator
public import GeometricKineticEK.Helper.Cusp.ShEqPlane
public import GeometricKineticEK.Helper.Cusp.ShEqMixedRemainder

/-!
# The kinetic generator in longitudinal energy coordinates

The pointwise computation in equation (sh:eq:barrier-op). -/

@[expose] public noncomputable section

open MeasureTheory
open Filter Topology
open GKEK
open scoped ENNReal Laplacian ContDiff

namespace GKEK.Internal.Cusp

private theorem ae_differentiableAt_of_locallyLipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [MeasureTheory.Measure.IsAddHaarMeasure μ]
    (g : E → ℝ) (hg : LocallyLipschitz g) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ g x := by
  have hballs (n : ℕ) :
      ∀ᵐ x ∂μ,
        x ∈ Metric.closedBall (0 : E) (n : ℝ) → DifferentiableWithinAt ℝ g
          (Metric.closedBall (0 : E) (n : ℝ)) x := by
    obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall (0 : E) (n : ℝ)) (hg.locallyLipschitzOn)
    exact hK.ae_differentiableWithinAt_of_mem
  have hballDiff (n : ℕ) :
      ∀ᵐ x ∂(μ.restrict (Metric.ball (0 : E) (n : ℝ))), DifferentiableAt ℝ g x := by
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [hballs (n + 1)] with x hx hxball
    have hinner : x ∈ Metric.ball (0 : E) ((n + 1 : ℕ) : ℝ) :=
      Metric.ball_subset_ball (by norm_num) hxball
    have hclosed : x ∈ Metric.closedBall (0 : E) ((n + 1 : ℕ) : ℝ) :=
      Metric.ball_subset_closedBall hinner
    exact (hx hclosed).differentiableAt (Metric.closedBall_mem_nhds_of_mem hinner)
  have hcover : (⋃ n : ℕ, Metric.ball (0 : E) (n : ℝ)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt (dist x (0 : E))
    exact ⟨n, by simpa using hn⟩
  have hAE := (ae_restrict_iUnion_iff (μ := μ)
    (s := fun n : ℕ => Metric.ball (0 : E) (n : ℝ))
    (p := fun x => DifferentiableAt ℝ g x)).2 hballDiff
  simpa [hcover] using hAE

private theorem phaseQ_lipschitz {d : ℕ} :
    LipschitzWith 1 (Phase.q : Phase d → Pos d) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change ‖(WithLp.ofLp x).1 - (WithLp.ofLp y).1‖ ≤ 1 * ‖x - y‖
  rw [one_mul, ← WithLp.ofLp_sub (p := (2 : ℝ≥0∞))]
  exact WithLp.norm_fst_le (p := (2 : ℝ≥0∞)) (α := Pos d) (β := Pos d) (x - y)

private theorem phaseP_lipschitz {d : ℕ} :
    LipschitzWith 1 (Phase.p : Phase d → Pos d) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change ‖(WithLp.ofLp x).2 - (WithLp.ofLp y).2‖ ≤ 1 * ‖x - y‖
  rw [one_mul, ← WithLp.ofLp_sub (p := (2 : ℝ≥0∞))]
  exact WithLp.norm_snd_le (p := (2 : ℝ≥0∞)) (α := Pos d) (β := Pos d) (x - y)

private theorem chartFirst_lipschitz {N : ℕ} :
    LipschitzWith 1 (fun z : Chart N => (WithLp.ofLp z).1) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change ‖(WithLp.ofLp x).1 - (WithLp.ofLp y).1‖ ≤ 1 * ‖x - y‖
  rw [one_mul, ← WithLp.ofLp_sub (p := (2 : ℝ≥0∞))]
  exact WithLp.norm_fst_le (p := (2 : ℝ≥0∞)) (α := ℝ)
    (β := EuclideanSpace ℝ (Fin N)) (x - y)

private theorem chartSecond_lipschitz {N : ℕ} :
    LipschitzWith 1 (fun z : Chart N => (WithLp.ofLp z).2) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change ‖(WithLp.ofLp x).2 - (WithLp.ofLp y).2‖ ≤ 1 * ‖x - y‖
  rw [one_mul, ← WithLp.ofLp_sub (p := (2 : ℝ≥0∞))]
  exact WithLp.norm_snd_le (p := (2 : ℝ≥0∞)) (α := ℝ)
    (β := EuclideanSpace ℝ (Fin N)) (x - y)

private def cuspBarrierBaseCoordinates {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) (x : Phase d) :
    ((ℝ × EuclideanSpace ℝ (Fin (d - 1))) ×
      (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
  (((WithLp.ofLp (Ψ x.q)).1, (WithLp.ofLp (Ψ x.q)).2),
   ((WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1,
    (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).2))

private theorem cuspBarrierBaseCoordinates_locallyLipschitz {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) :
    LocallyLipschitz (cuspBarrierBaseCoordinates Ψ) := by
  have hs : LocallyLipschitz (fun x : Phase d => (WithLp.ofLp (Ψ x.q)).1) :=
    (chartFirst_lipschitz.comp (Ψ.lipschitzWith.comp phaseQ_lipschitz)).locallyLipschitz
  have hy : LocallyLipschitz (fun x : Phase d => (WithLp.ofLp (Ψ x.q)).2) :=
    (chartSecond_lipschitz.comp (Ψ.lipschitzWith.comp phaseQ_lipschitz)).locallyLipschitz
  have hp : LocallyLipschitz (fun x : Phase d =>
      (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1) :=
    (chartFirst_lipschitz.comp
      (Ψ.linearIsometryEquiv.lipschitzWith.comp phaseP_lipschitz)).locallyLipschitz
  have hv : LocallyLipschitz (fun x : Phase d =>
      (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).2) :=
    (chartSecond_lipschitz.comp
      (Ψ.linearIsometryEquiv.lipschitzWith.comp phaseP_lipschitz)).locallyLipschitz
  exact (hs.prodMk hy).prodMk (hp.prodMk hv)

private def cuspBarrierEnergyCoordinates {N : ℕ} (f : ℝ → ℝ)
    (z : ((ℝ × EuclideanSpace ℝ (Fin N)) ×
      (ℝ × EuclideanSpace ℝ (Fin N)))) :=
  ((z.1.1, z.1.2), (z.2.1 ^ 2 / 2 - f z.1.1, z.2.2))

private theorem cuspBarrierEnergyCoordinates_locallyLipschitz {N : ℕ}
    (f : ℝ → ℝ) (hf : LocallyLipschitz f) :
    LocallyLipschitz (cuspBarrierEnergyCoordinates f :
      ((ℝ × EuclideanSpace ℝ (Fin N)) × (ℝ × EuclideanSpace ℝ (Fin N))) →
        ((ℝ × EuclideanSpace ℝ (Fin N)) × (ℝ × EuclideanSpace ℝ (Fin N)))) := by
  let X := (ℝ × EuclideanSpace ℝ (Fin N)) × (ℝ × EuclideanSpace ℝ (Fin N))
  have houter : LocallyLipschitz (fun z : ℝ × ℝ => z.1 ^ 2 / 2 - z.2) := by
    exact (by fun_prop : ContDiff ℝ 1 (fun z : ℝ × ℝ => z.1 ^ 2 / 2 - z.2)).locallyLipschitz
  have hs : LocallyLipschitz (fun z : X => z.1.1) :=
    (LipschitzWith.prod_fst.comp LipschitzWith.prod_fst).locallyLipschitz
  have hy : LocallyLipschitz (fun z : X => z.1.2) :=
    (LipschitzWith.prod_snd.comp LipschitzWith.prod_fst).locallyLipschitz
  have hp : LocallyLipschitz (fun z : X => z.2.1) :=
    (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz
  have hv : LocallyLipschitz (fun z : X => z.2.2) :=
    (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd).locallyLipschitz
  have henergy : LocallyLipschitz (fun z : X => z.2.1 ^ 2 / 2 - f z.1.1) := by
    change LocallyLipschitz
      ((fun w : ℝ × ℝ => w.1 ^ 2 / 2 - w.2) ∘ fun z : X => (z.2.1, f z.1.1))
    exact houter.comp (hp.prodMk (hf.comp hs))
  change LocallyLipschitz (fun z : X =>
    ((z.1.1, z.1.2), (z.2.1 ^ 2 / 2 - f z.1.1, z.2.2)))
  exact (hs.prodMk hy).prodMk (henergy.prodMk hv)

private def cuspBarrierInput {d : ℕ} (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (f : ℝ → ℝ) (x : Phase d) :=
  cuspBarrierEnergyCoordinates f (cuspBarrierBaseCoordinates Ψ x)

private def cuspBarrierInputSlice {N : ℕ} (f : ℝ → ℝ)
    (φ : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ)
    (z : ((ℝ × EuclideanSpace ℝ (Fin N)) × (ℝ × EuclideanSpace ℝ (Fin N)))) : ℝ :=
  φ z.1.1 (z.2.1 ^ 2 / 2 - f z.1.1) z.1.2 z.2.2

private def cuspBarrierOuterProfile {N : ℕ}
    (φ : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ)
    (z : ((ℝ × EuclideanSpace ℝ (Fin N)) × (ℝ × EuclideanSpace ℝ (Fin N)))) : ℝ :=
  φ z.1.1 z.2.1 z.1.2 z.2.2

private def cuspBarrierPhaseProfile {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) (f : ℝ → ℝ)
    (φ : ℝ → ℝ → EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (x : Phase d) : ℝ :=
  cuspBarrierInputSlice f φ (cuspBarrierBaseCoordinates Ψ x)

private def cuspBarrierSection {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (z : ((ℝ × EuclideanSpace ℝ (Fin (d - 1))) ×
      (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) : Phase d :=
  cuspChartPhase Ψ z.1.1 z.1.2 z.2.1 z.2.2

private theorem cuspBarrierBaseCoordinates_section {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) (z) :
    cuspBarrierBaseCoordinates Ψ (cuspBarrierSection Ψ z) = z := by
  simp [cuspBarrierBaseCoordinates, cuspBarrierSection, cuspChartPhase,
    Phase.mk, Phase.q, Phase.p, WithLp.ofLp_toLp]

private theorem cuspBarrierSection_baseCoordinates {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) (x : Phase d) :
    cuspBarrierSection Ψ (cuspBarrierBaseCoordinates Ψ x) = x := by
  apply WithLp.ofLp_injective
  change
    (Ψ.symm (WithLp.toLp 2
        (WithLp.fst (Ψ (WithLp.fst x)), WithLp.snd (Ψ (WithLp.fst x)))),
     Ψ.linearIsometryEquiv.symm (WithLp.toLp 2
        (WithLp.fst (Ψ.linearIsometryEquiv (WithLp.snd x)),
          WithLp.snd (Ψ.linearIsometryEquiv (WithLp.snd x))))) =
      (WithLp.fst x, WithLp.snd x)
  have hq : WithLp.toLp 2
      (WithLp.fst (Ψ (WithLp.fst x)), WithLp.snd (Ψ (WithLp.fst x))) =
      Ψ (WithLp.fst x) := by
    change WithLp.toLp 2 (WithLp.ofLp (Ψ (WithLp.fst x))) = _
    exact WithLp.toLp_ofLp 2 (Ψ (WithLp.fst x))
  have hp : WithLp.toLp 2
      (WithLp.fst (Ψ.linearIsometryEquiv (WithLp.snd x)),
        WithLp.snd (Ψ.linearIsometryEquiv (WithLp.snd x))) =
      Ψ.linearIsometryEquiv (WithLp.snd x) := by
    change WithLp.toLp 2 (WithLp.ofLp (Ψ.linearIsometryEquiv (WithLp.snd x))) = _
    exact WithLp.toLp_ofLp 2 (Ψ.linearIsometryEquiv (WithLp.snd x))
  rw [hq, hp]
  exact Prod.ext (Ψ.symm_apply_apply _) (Ψ.linearIsometryEquiv.symm_apply_apply _)

set_option synthInstance.maxHeartbeats 40000 in
-- The nested finite-dimensional `WithLp` scalar-action instance needs a larger search budget.
private theorem cuspBarrierSection_differentiableAt {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (z : ((ℝ × EuclideanSpace ℝ (Fin (d - 1))) ×
      (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) :
    DifferentiableAt ℝ (cuspBarrierSection Ψ) z := by
  let X := (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ×
    (ℝ × EuclideanSpace ℝ (Fin (d - 1)))
  have hchartMap : ContDiff ℝ ∞
      (WithLp.toLp 2 : (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → Chart (d - 1)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
      (EuclideanSpace ℝ (Fin (d - 1)))).symm.contDiff
  have hΨ : ContDiff ℝ ∞ (Ψ.symm : Chart (d - 1) → Pos d) :=
    ContinuousAffineMap.contDiff Ψ.symm.toContinuousAffineEquiv.toContinuousAffineMap
  have hΨlin : ContDiff ℝ ∞
      (Ψ.linearIsometryEquiv.symm : Chart (d - 1) → Pos d) :=
    Ψ.linearIsometryEquiv.symm.contDiff
  have hphaseMap : ContDiff ℝ ∞
      (WithLp.toLp 2 : (Pos d × Pos d) → Phase d) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm.contDiff
  have hsection : ContDiff ℝ ∞ (cuspBarrierSection Ψ) := by
    change ContDiff ℝ ∞ (fun z : X => WithLp.toLp 2
      (Ψ.symm (WithLp.toLp 2 (z.1.1, z.1.2)),
       Ψ.linearIsometryEquiv.symm (WithLp.toLp 2 (z.2.1, z.2.2))))
    fun_prop
  exact (hsection.contDiffAt.differentiableAt (by simp))

private theorem cuspBarrierPhaseProfile_locallyLipschitz {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (f : ℝ → ℝ) (hf : LocallyLipschitz f)
    (φ : ℝ → ℝ → EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (hφ : LocallyLipschitz (fun z :
      ((ℝ × EuclideanSpace ℝ (Fin (d - 1))) ×
        (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) =>
      φ z.1.1 z.2.1 z.1.2 z.2.2)) :
    LocallyLipschitz (cuspBarrierPhaseProfile Ψ f φ) := by
  change LocallyLipschitz (cuspBarrierOuterProfile φ ∘
    cuspBarrierEnergyCoordinates f ∘ cuspBarrierBaseCoordinates Ψ)
  have houter : LocallyLipschitz (cuspBarrierOuterProfile φ) := hφ
  exact houter.comp ((cuspBarrierEnergyCoordinates_locallyLipschitz f hf).comp
    (cuspBarrierBaseCoordinates_locallyLipschitz Ψ))

private theorem cuspBarrierOuter_differentiableAt_of_pullback {N : ℕ}
    (f : ℝ → ℝ)
    (φ : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ)
    (s E p : ℝ) (y v : EuclideanSpace ℝ (Fin N))
    (hEcoord : E = p ^ 2 / 2 - f s)
    (hfs : DifferentiableAt ℝ f s) (hp : 0 < p)
    (hg : DifferentiableAt ℝ (cuspBarrierInputSlice f φ) ((s, y), (p, v))) :
    DifferentiableAt ℝ (cuspBarrierOuterProfile φ) ((s, y), (E, v)) := by
  let z := ((s, y), (E, v))
  let x := ((s, y), (p, v))
  let S : ((ℝ × EuclideanSpace ℝ (Fin N)) ×
      (ℝ × EuclideanSpace ℝ (Fin N))) →
      ((ℝ × EuclideanSpace ℝ (Fin N)) × (ℝ × EuclideanSpace ℝ (Fin N))) :=
    fun w => ((w.1.1, w.1.2),
      (Real.sqrt (2 * (w.2.1 + f w.1.1)), w.2.2))
  have hE : E + f s = p ^ 2 / 2 := by rw [hEcoord]; ring
  have hargpos : 0 < 2 * (E + f s) := by rw [hE]; positivity
  have harg : DifferentiableAt ℝ
      (fun w : (ℝ × EuclideanSpace ℝ (Fin N)) × (ℝ × EuclideanSpace ℝ (Fin N)) =>
        2 * (w.2.1 + f w.1.1)) z := by fun_prop
  have hsqrt : DifferentiableAt ℝ
      (fun w : (ℝ × EuclideanSpace ℝ (Fin N)) × (ℝ × EuclideanSpace ℝ (Fin N)) =>
        Real.sqrt (2 * (w.2.1 + f w.1.1))) z :=
    (Real.hasDerivAt_sqrt (ne_of_gt hargpos)).differentiableAt.comp z harg
  have hleft : DifferentiableAt ℝ
      (fun w : (ℝ × EuclideanSpace ℝ (Fin N)) × (ℝ × EuclideanSpace ℝ (Fin N)) =>
        (w.1.1, w.1.2)) z := by fun_prop
  have hright : DifferentiableAt ℝ
      (fun w : (ℝ × EuclideanSpace ℝ (Fin N)) × (ℝ × EuclideanSpace ℝ (Fin N)) =>
        (Real.sqrt (2 * (w.2.1 + f w.1.1)), w.2.2)) z := by
    exact hsqrt.prodMk (differentiableAt_snd.comp z differentiableAt_snd)
  have hS : DifferentiableAt ℝ S z := by
    change DifferentiableAt ℝ (fun w => ((w.1.1, w.1.2),
      (Real.sqrt (2 * (w.2.1 + f w.1.1)), w.2.2))) z
    exact hleft.prodMk hright
  have hSz : S z = x := by
    dsimp [S, z, x]
    have hsqrtp : Real.sqrt (2 * (E + f s)) = p := by
      rw [hE, show 2 * (p ^ 2 / 2) = p ^ 2 by ring, Real.sqrt_sq_eq_abs]
      exact abs_of_pos hp
    exact congrArg (fun a : ℝ => ((s, y), (a, v))) hsqrtp
  have hcomp : DifferentiableAt ℝ (cuspBarrierInputSlice f φ ∘ S) z := by
    have hg' : DifferentiableAt ℝ (cuspBarrierInputSlice f φ) (S z) := by
      simpa [hSz] using hg
    exact hg'.comp z hS
  have hevent : ∀ᶠ w in 𝓝 z, 0 < w.2.1 + f w.1.1 := by
    have hfst : ContinuousAt
        (fun w : (ℝ × EuclideanSpace ℝ (Fin N)) × (ℝ × EuclideanSpace ℝ (Fin N)) =>
          w.1.1) z := by fun_prop
    have hfcomp : ContinuousAt
        (fun w : (ℝ × EuclideanSpace ℝ (Fin N)) × (ℝ × EuclideanSpace ℝ (Fin N)) =>
      f w.1.1) z := hfs.continuousAt.comp hfst
    have hsecond : ContinuousAt
        (fun w : (ℝ × EuclideanSpace ℝ (Fin N)) × (ℝ × EuclideanSpace ℝ (Fin N)) =>
          w.2.1) z := by fun_prop
    have hc : ContinuousAt
        (fun w : (ℝ × EuclideanSpace ℝ (Fin N)) × (ℝ × EuclideanSpace ℝ (Fin N)) =>
          w.2.1 + f w.1.1) z := hsecond.add hfcomp
    have hval : 0 < (fun w :
        (ℝ × EuclideanSpace ℝ (Fin N)) × (ℝ × EuclideanSpace ℝ (Fin N)) =>
          w.2.1 + f w.1.1) z := by
      change 0 < E + f s
      rw [hE]
      positivity
    exact hc.eventually (Ioi_mem_nhds hval)
  have heq : (cuspBarrierInputSlice f φ ∘ S) =ᶠ[𝓝 z] cuspBarrierOuterProfile φ := by
    filter_upwards [hevent] with w hw
    simp only [Function.comp_apply, cuspBarrierInputSlice, cuspBarrierOuterProfile, S]
    have hsquare :
        Real.sqrt (2 * (w.2.1 + f w.1.1)) ^ 2 / 2 = w.2.1 + f w.1.1 := by
      rw [Real.sq_sqrt (le_of_lt (mul_pos (by norm_num) hw))]
      ring
    rw [hsquare]
    ring_nf
  exact hcomp.congr_of_eventuallyEq heq.symm

private theorem gradient_comp_affineIsometryEquiv
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [FiniteDimensional ℝ F]
    (A : E ≃ᵃⁱ[ℝ] F) (g : F → ℝ) (x : E)
    (hg : DifferentiableAt ℝ g (A x)) :
    gradient (fun y => g (A y)) x = A.linearIsometryEquiv.symm (gradient g (A x)) := by
  have hA : HasFDerivAt (fun y => A y) A.linearIsometryEquiv.toContinuousLinearMap x := by
    have hA' := A.toContinuousAffineEquiv.toContinuousAffineMap.hasFDerivAt (x := x)
    have hlin : A.toContinuousAffineEquiv.toContinuousAffineMap.contLinear =
        A.linearIsometryEquiv.toContinuousLinearMap := by
      ext v
      rfl
    simpa [hlin] using hA'
  have hfd : fderiv ℝ (fun y : E => g (A y)) x =
      (fderiv ℝ g (A x)).comp A.linearIsometryEquiv.toContinuousLinearMap := by
    rw [show (fun y : E => g (A y)) = g ∘ A by rfl]
    rw [fderiv_comp x hg hA.differentiableAt]
    rw [hA.fderiv]
  apply (InnerProductSpace.toDual ℝ E).injective
  apply ContinuousLinearMap.ext
  intro v
  rw [toDual_gradient, InnerProductSpace.toDual_apply_apply]
  rw [hfd, ContinuousLinearMap.comp_apply, ← inner_gradient_left]
  change inner ℝ (gradient g (A x)) (A.linearIsometryEquiv v) =
    inner ℝ (A.linearIsometryEquiv.symm (gradient g (A x))) v
  exact (A.linearIsometryEquiv.symm.inner_map_eq_flip (gradient g (A x)) v).symm

private theorem gradient_comp_withLpProductCoordinates {N : ℕ}
    (F : ℝ × EuclideanSpace ℝ (Fin N) → ℝ) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin N))
    (hF : DifferentiableAt ℝ F (s, y)) :
    gradient (fun c : Chart N => F (WithLp.ofLp c)) (WithLp.toLp 2 (s, y)) =
      WithLp.toLp 2
        (deriv (fun t => F (t, y)) s, gradient (fun w => F (s, w)) y) := by
  let C := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin N))
  have hlineS : fderiv ℝ (fun t : ℝ => F (t, y)) s =
      (fderiv ℝ F (s, y)).comp (ContinuousLinearMap.inl ℝ ℝ
        (EuclideanSpace ℝ (Fin N))) := by
    have h := HasFDerivAt.comp (f := fun t : ℝ => (t, y)) (x := s)
      hF.hasFDerivAt (hasFDerivAt_prodMk_left s y)
    exact h.fderiv
  have hlineY : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin N) => F (s, w)) y =
      (fderiv ℝ F (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ
        (EuclideanSpace ℝ (Fin N))) := by
    have h := HasFDerivAt.comp (f := fun w : EuclideanSpace ℝ (Fin N) => (s, w)) (x := y)
      hF.hasFDerivAt (hasFDerivAt_prodMk_right s y)
    exact h.fderiv
  have haxisS : fderiv ℝ F (s, y) (1, (0 : EuclideanSpace ℝ (Fin N))) =
      deriv (fun t => F (t, y)) s := by
    calc
      fderiv ℝ F (s, y) (1, (0 : EuclideanSpace ℝ (Fin N))) =
          ((fderiv ℝ F (s, y)).comp (ContinuousLinearMap.inl ℝ ℝ
            (EuclideanSpace ℝ (Fin N)))) 1 := by simp
      _ = fderiv ℝ (fun t : ℝ => F (t, y)) s 1 := by rw [← hlineS]
      _ = deriv (fun t => F (t, y)) s := rfl
  have haxisY (b : EuclideanSpace ℝ (Fin N)) :
      fderiv ℝ F (s, y) (0, b) =
        inner ℝ (gradient (fun w => F (s, w)) y) b := by
    calc
      fderiv ℝ F (s, y) (0, b) =
          ((fderiv ℝ F (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ
            (EuclideanSpace ℝ (Fin N))) b) := by simp
      _ = fderiv ℝ (fun w : EuclideanSpace ℝ (Fin N) => F (s, w)) y b := by
        rw [← hlineY]
      _ = inner ℝ (gradient (fun w => F (s, w)) y) b := by
        rw [inner_gradient_left]
  have hderiv (a : ℝ) (b : EuclideanSpace ℝ (Fin N)) :
      fderiv ℝ F (s, y) (a, b) =
        deriv (fun t => F (t, y)) s * a +
          inner ℝ (gradient (fun w => F (s, w)) y) b := by
    have hsplit : (a, b) = a • (1, (0 : EuclideanSpace ℝ (Fin N))) + (0, b) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul]
    rw [haxisS, haxisY]
    ring
  let c := WithLp.toLp 2 (s, y)
  have hC : HasFDerivAt (WithLp.ofLp : Chart N → ℝ × EuclideanSpace ℝ (Fin N))
      C.toContinuousLinearMap c := C.toContinuousLinearMap.hasFDerivAt
  have hcomp := hF.hasFDerivAt.comp c hC
  apply (InnerProductSpace.toDual ℝ (Chart N)).injective
  apply ContinuousLinearMap.ext
  intro h
  rw [toDual_gradient, InnerProductSpace.toDual_apply_apply]
  change fderiv ℝ (fun c : Chart N => F (WithLp.ofLp c)) c h =
    inner ℝ (WithLp.toLp 2
      (deriv (fun t => F (t, y)) s, gradient (fun w => F (s, w)) y)) h
  rw [show (fun c : Chart N => F (WithLp.ofLp c)) = F ∘ WithLp.ofLp by rfl]
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ F (s, y) ((WithLp.ofLp h).1, (WithLp.ofLp h).2) = _
  rw [hderiv]
  simp [WithLp.prod_inner_apply]
  ring

private theorem laplacian_comp_linearIsometryEquiv
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [FiniteDimensional ℝ F]
    (L : E ≃ₗᵢ[ℝ] F) (g : F → ℝ) (hg : ContDiff ℝ 2 g) (x : E) :
    Δ (fun y => g (L y)) x = Δ g (L x) := by
  let b := stdOrthonormalBasis ℝ E
  let c := b.map L
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (fun y => g (L y)) b]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g c]
  apply Finset.sum_congr rfl
  intro i hi
  have hcomp := L.toContinuousLinearMap.iteratedFDeriv_comp_right (n := 2) hg x
    (i := 2) (by norm_num)
  change iteratedFDeriv ℝ 2 (g ∘ L) x = _ at hcomp
  rw [show (fun y : E => g (L y)) = g ∘ L by rfl]
  rw [hcomp]
  simp only [LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, b, c,
    OrthonormalBasis.map_apply]
  congr 1
  funext j
  fin_cases j <;> simp

private theorem iteratedFDeriv_prod_inl {N : ℕ}
    (F : ℝ × EuclideanSpace ℝ (Fin N) → ℝ) (hF : ContDiff ℝ 2 F)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    iteratedFDeriv ℝ 2 F (s, y) ![(1, (0 : EuclideanSpace ℝ (Fin N))), (1, 0)] =
      iteratedDeriv 2 (fun t => F (t, y)) s := by
  let G : ℝ × EuclideanSpace ℝ (Fin N) → ℝ := fun z => F ((s, y) + z)
  have hG : ContDiff ℝ 2 G := by dsimp [G]; fun_prop
  have hcomp := (ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin N))).iteratedFDeriv_comp_right
    (n := 2) hG (0 : ℝ) (i := 2) (by norm_num)
  have hcompEval :
      iteratedFDeriv ℝ 2 (G ∘ (ContinuousLinearMap.inl ℝ ℝ
        (EuclideanSpace ℝ (Fin N)))) 0 (fun _ : Fin 2 => 1) =
      iteratedFDeriv ℝ 2 G (0, 0) ![(1, (0 : EuclideanSpace ℝ (Fin N))), (1, 0)] := by
    rw [hcomp]
    change iteratedFDeriv ℝ 2 G (0, 0)
      (fun i : Fin 2 => (1, (0 : EuclideanSpace ℝ (Fin N)))) = _
    congr 1
    funext i
    fin_cases i <;> rfl
  have hGshift : iteratedFDeriv ℝ 2 G (0, 0) = iteratedFDeriv ℝ 2 F (s, y) := by
    simpa [G] using iteratedFDeriv_comp_add_left (f := F) 2 (s, y) (0, 0)
  have hline :
      (fun t : ℝ => G ((ContinuousLinearMap.inl ℝ ℝ
        (EuclideanSpace ℝ (Fin N))) t)) = (fun t => F (s + t, y)) := by
    funext t
    simp [G]
  have hlineIter : iteratedDeriv 2
      (G ∘ (ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin N)))) 0 =
      iteratedDeriv 2 (fun t => F (s + t, y)) 0 :=
    congrArg (fun u => iteratedDeriv 2 u 0) hline
  have hscalarShift : iteratedDeriv 2 (fun t : ℝ => F (s + t, y)) 0 =
      iteratedDeriv 2 (fun t => F (t, y)) s := by
    have h := iteratedFDeriv_comp_add_left (𝕜 := ℝ)
      (f := fun t : ℝ => F (t, y)) 2 s 0
    have h' := congrArg
      (fun D : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℝ) ℝ =>
        D (fun _ : Fin 2 => 1)) h
    simpa [iteratedDeriv, zero_add, add_zero] using h'
  calc
    iteratedFDeriv ℝ 2 F (s, y) ![(1, (0 : EuclideanSpace ℝ (Fin N))), (1, 0)] =
      iteratedFDeriv ℝ 2 F (s, y)
        (fun _ : Fin 2 => (1, (0 : EuclideanSpace ℝ (Fin N))) ) := by
          congr 1
          funext i
          fin_cases i <;> simp
    _ = iteratedFDeriv ℝ 2 G (0, 0)
        (fun _ : Fin 2 => (1, (0 : EuclideanSpace ℝ (Fin N)))) := by rw [← hGshift]
    _ = iteratedDeriv 2 (G ∘ (ContinuousLinearMap.inl ℝ ℝ
          (EuclideanSpace ℝ (Fin N)))) 0 := by
      have hvec : (fun _ : Fin 2 => ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin N)))) =
          ![((1 : ℝ), (0 : EuclideanSpace ℝ (Fin N))), ((1 : ℝ), 0)] := by
        funext i
        fin_cases i <;> rfl
      calc
        _ = iteratedFDeriv ℝ 2 G (0, 0)
            ![(1, (0 : EuclideanSpace ℝ (Fin N))), (1, 0)] :=
          congrArg (fun m : Fin 2 → ℝ × EuclideanSpace ℝ (Fin N) =>
            iteratedFDeriv ℝ 2 G (0, 0) m) hvec
        _ = _ := by
          rw [iteratedDeriv_eq_iteratedFDeriv]
          exact hcompEval.symm
    _ = iteratedDeriv 2 (fun t => F (s + t, y)) 0 := hlineIter
    _ = iteratedDeriv 2 (fun t => F (t, y)) s := hscalarShift

private theorem iteratedFDeriv_prod_inr {N : ℕ}
    (F : ℝ × EuclideanSpace ℝ (Fin N) → ℝ) (hF : ContDiff ℝ 2 F)
    (s : ℝ) (y v : EuclideanSpace ℝ (Fin N)) :
    iteratedFDeriv ℝ 2 F (s, y) ![(0, v), (0, v)] =
      iteratedFDeriv ℝ 2 (fun w => F (s, w)) y ![v, v] := by
  let G : ℝ × EuclideanSpace ℝ (Fin N) → ℝ := fun z => F ((s, y) + z)
  have hG : ContDiff ℝ 2 G := by dsimp [G]; fun_prop
  have hcomp := (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin N))).iteratedFDeriv_comp_right
    (n := 2) hG (0 : EuclideanSpace ℝ (Fin N)) (i := 2) (by norm_num)
  have hcompEval :
      iteratedFDeriv ℝ 2 (G ∘ (ContinuousLinearMap.inr ℝ ℝ
        (EuclideanSpace ℝ (Fin N)))) 0 (fun _ : Fin 2 => v) =
      iteratedFDeriv ℝ 2 G (0, 0) ![(0, v), (0, v)] := by
    rw [hcomp]
    have hvec : (fun _ : Fin 2 => ((0 : ℝ), v)) = ![((0 : ℝ), v), ((0 : ℝ), v)] := by
      funext i
      fin_cases i <;> rfl
    change iteratedFDeriv ℝ 2 G (0, 0) (fun i : Fin 2 => (0, v)) = _
    exact congrArg (fun m : Fin 2 → ℝ × EuclideanSpace ℝ (Fin N) =>
      iteratedFDeriv ℝ 2 G (0, 0) m) hvec
  have hGshift : iteratedFDeriv ℝ 2 G (0, 0) = iteratedFDeriv ℝ 2 F (s, y) := by
    simpa [G] using iteratedFDeriv_comp_add_left (𝕜 := ℝ)
      (f := F) 2 (s, y) (0, 0)
  have hline :
      (fun w : EuclideanSpace ℝ (Fin N) => G ((ContinuousLinearMap.inr ℝ ℝ
        (EuclideanSpace ℝ (Fin N))) w)) = fun w => F (s, y + w) := by
    funext w
    simp [G]
  have hlineIter : iteratedFDeriv ℝ 2 (fun w => F (s, y + w)) 0 ![v, v] =
      iteratedFDeriv ℝ 2 (G ∘ (ContinuousLinearMap.inr ℝ ℝ
        (EuclideanSpace ℝ (Fin N)))) 0 (fun _ => v) := by
    have hvec : (fun _ : Fin 2 => v) = ![v, v] := by
      funext i
      fin_cases i <;> rfl
    rw [← hline]
    exact congrArg (fun m : Fin 2 → EuclideanSpace ℝ (Fin N) =>
      iteratedFDeriv ℝ 2 (G ∘ (ContinuousLinearMap.inr ℝ ℝ
        (EuclideanSpace ℝ (Fin N)))) 0 m) hvec.symm
  have hshift : iteratedFDeriv ℝ 2 (fun w => F (s, y + w)) 0 ![v, v] =
      iteratedFDeriv ℝ 2 (fun w => F (s, w)) y ![v, v] := by
    have h := iteratedFDeriv_comp_add_left (𝕜 := ℝ)
      (f := fun w : EuclideanSpace ℝ (Fin N) => F (s, w)) 2 y 0
    simpa using congrArg
      (fun D : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => EuclideanSpace ℝ (Fin N)) ℝ =>
        D ![v, v]) h
  calc
    iteratedFDeriv ℝ 2 F (s, y) ![(0, v), (0, v)] =
        iteratedFDeriv ℝ 2 G (0, 0) ![(0, v), (0, v)] := by rw [hGshift]
    _ = iteratedFDeriv ℝ 2 (G ∘ (ContinuousLinearMap.inr ℝ ℝ
          (EuclideanSpace ℝ (Fin N)))) 0 (fun _ => v) := hcompEval.symm
    _ = iteratedFDeriv ℝ 2 (fun w => F (s, y + w)) 0 ![v, v] := hlineIter.symm
    _ = iteratedFDeriv ℝ 2 (fun w => F (s, w)) y ![v, v] := hshift

private theorem iteratedFDeriv_chart_inl {N : ℕ}
    (F : ℝ × EuclideanSpace ℝ (Fin N) → ℝ) (hF : ContDiff ℝ 2 F)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    iteratedFDeriv ℝ 2 (fun c : Chart N => F (WithLp.ofLp c))
        (WithLp.toLp 2 (s, y))
        ![WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin N))),
          WithLp.toLp 2 (1, 0)] =
      iteratedFDeriv ℝ 2 F (s, y) ![(1, (0 : EuclideanSpace ℝ (Fin N))), (1, 0)] := by
  let C := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin N))
  have hcomp := C.toContinuousLinearMap.iteratedFDeriv_comp_right (n := 2) hF
    (WithLp.toLp 2 (s, y)) (i := 2) (by norm_num)
  have hEq : (fun c : Chart N => F (WithLp.ofLp c)) =
      F ∘ C.toContinuousLinearMap := by
    funext c
    rfl
  rw [hEq]
  have hEval := congrArg (fun D : ContinuousMultilinearMap ℝ
      (fun _ : Fin 2 => Chart N) ℝ =>
        D ![WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin N))),
          WithLp.toLp 2 (1, 0)]) hcomp
  have hvec : (fun i : Fin 2 =>
      ( (![WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin N))),
        WithLp.toLp 2 (1, 0)] i).ofLp)) =
        ![((1 : ℝ), (0 : EuclideanSpace ℝ (Fin N))), (1, 0)] := by
    funext i
    fin_cases i <;> simp
  calc
    iteratedFDeriv ℝ 2 (F ∘ C.toContinuousLinearMap) (WithLp.toLp 2 (s, y))
        ![WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin N))), WithLp.toLp 2 (1, 0)] =
      (iteratedFDeriv ℝ 2 F (s, y))
        (fun i => ( (![WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin N))),
          WithLp.toLp 2 (1, 0)] i).ofLp)) := by
        simpa [C, ContinuousMultilinearMap.compContinuousLinearMap_apply] using hEval
    _ = iteratedFDeriv ℝ 2 F (s, y)
        ![((1 : ℝ), (0 : EuclideanSpace ℝ (Fin N))), (1, 0)] := by
        exact congrArg (iteratedFDeriv ℝ 2 F (s, y)) hvec

private theorem iteratedFDeriv_chart_inr {N : ℕ}
    (F : ℝ × EuclideanSpace ℝ (Fin N) → ℝ) (hF : ContDiff ℝ 2 F)
    (s : ℝ) (y v : EuclideanSpace ℝ (Fin N)) :
    iteratedFDeriv ℝ 2 (fun c : Chart N => F (WithLp.ofLp c))
        (WithLp.toLp 2 (s, y))
        ![WithLp.toLp 2 (0, v), WithLp.toLp 2 (0, v)] =
      iteratedFDeriv ℝ 2 F (s, y) ![(0, v), (0, v)] := by
  let C := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin N))
  have hcomp := C.toContinuousLinearMap.iteratedFDeriv_comp_right (n := 2) hF
    (WithLp.toLp 2 (s, y)) (i := 2) (by norm_num)
  have hEq : (fun c : Chart N => F (WithLp.ofLp c)) =
      F ∘ C.toContinuousLinearMap := by
    funext c
    rfl
  rw [hEq]
  have hEval := congrArg (fun D : ContinuousMultilinearMap ℝ
      (fun _ : Fin 2 => Chart N) ℝ => D ![WithLp.toLp 2 (0, v), WithLp.toLp 2 (0, v)]) hcomp
  have hvec : (fun i : Fin 2 =>
      ( (![WithLp.toLp 2 (0, v), WithLp.toLp 2 (0, v)] i).ofLp)) =
        ![((0 : ℝ), v), (0, v)] := by
    funext i
    fin_cases i <;> simp
  calc
    iteratedFDeriv ℝ 2 (F ∘ C.toContinuousLinearMap) (WithLp.toLp 2 (s, y))
        ![WithLp.toLp 2 (0, v), WithLp.toLp 2 (0, v)] =
      (iteratedFDeriv ℝ 2 F (s, y))
        (fun i => ( (![WithLp.toLp 2 (0, v), WithLp.toLp 2 (0, v)] i).ofLp)) := by
        simpa [C, ContinuousMultilinearMap.compContinuousLinearMap_apply] using hEval
    _ = iteratedFDeriv ℝ 2 F (s, y) ![((0 : ℝ), v), (0, v)] := by
        exact congrArg (iteratedFDeriv ℝ 2 F (s, y)) hvec

private theorem laplacian_comp_withLpProductCoordinates {N : ℕ}
    (F : ℝ × EuclideanSpace ℝ (Fin N) → ℝ) (hF : ContDiff ℝ 2 F)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    Δ (fun c : Chart N => F (WithLp.ofLp c)) (WithLp.toLp 2 (s, y)) =
      Δ (fun t => F (t, y)) s + Δ (fun w => F (s, w)) y := by
  let b := (OrthonormalBasis.singleton (Fin 1) ℝ).prod
    (EuclideanSpace.basisFun (Fin N) ℝ)
  let g : Chart N → ℝ := fun c => F (WithLp.ofLp c)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g b]
  change (∑ i : Fin 1 ⊕ Fin N, iteratedFDeriv ℝ 2 g (WithLp.toLp 2 (s, y))
    ![b i, b i]) = _
  rw [Fintype.sum_sum_type]
  have hfirst :
      (∑ i : Fin 1, iteratedFDeriv ℝ 2 g (WithLp.toLp 2 (s, y))
        ![b (Sum.inl i), b (Sum.inl i)]) = Δ (fun t => F (t, y)) s := by
    simp only [Fintype.sum_unique, Fin.default_eq_zero]
    have hb : b (Sum.inl (0 : Fin 1)) =
        WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin N))) := by
      simp [b, OrthonormalBasis.prod_apply]
    rw [hb]
    change iteratedFDeriv ℝ 2
      (fun c : Chart N => F (WithLp.ofLp c)) (WithLp.toLp 2 (s, y))
      ![WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin N))), WithLp.toLp 2 (1, 0)] = _
    rw [iteratedFDeriv_chart_inl F hF s y]
    rw [iteratedFDeriv_prod_inl F hF s y]
    exact (InnerProductSpace.laplacian_eq_iteratedDeriv_real
      (fun t => F (t, y)) (e := s)).symm
  have hsecond :
      (∑ i : Fin N, iteratedFDeriv ℝ 2 g (WithLp.toLp 2 (s, y))
        ![b (Sum.inr i), b (Sum.inr i)]) = Δ (fun w => F (s, w)) y := by
    have hYlap := InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (fun w => F (s, w)) (EuclideanSpace.basisFun (Fin N) ℝ)
    rw [hYlap]
    apply Finset.sum_congr rfl
    intro i hi
    have hb : b (Sum.inr i) =
        WithLp.toLp 2 (0, EuclideanSpace.single i 1) := by
      simp [b, OrthonormalBasis.prod_apply, EuclideanSpace.basisFun_apply]
    have hbasis : (EuclideanSpace.basisFun (Fin N) ℝ) i =
        EuclideanSpace.single i 1 := by
      ext j
      simp [EuclideanSpace.basisFun_apply]
    rw [hb]
    rw [iteratedFDeriv_chart_inr F hF s y (EuclideanSpace.single i 1)]
    rw [iteratedFDeriv_prod_inr F hF s y (EuclideanSpace.single i 1)]
    rw [hbasis]
  rw [hfirst, hsecond]

private theorem gradient_add_at
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E]
    (f g : E → ℝ) (x : E) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => f y + g y) x = gradient f x + gradient g x := by
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_gradient, fderiv_fun_add hf hg, map_add, toDual_gradient, toDual_gradient]

private theorem gradient_neg_at
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E]
    (f : E → ℝ) (x : E) :
    gradient (fun y => -f y) x = -gradient f x := by
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_gradient, fderiv_fun_neg, map_neg, toDual_gradient]

private theorem cuspBarrierChartPotentialGradient {d : ℕ}
    (U : Pos d → ℝ) (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (Hstar : ℝ) (f : ℝ → ℝ) (W : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (R : ℝ → EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) (hΩ : IsOpen Ω)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin (d - 1)))
    (hf : DifferentiableAt ℝ f s) (hW : DifferentiableAt ℝ W y)
    (hR : DifferentiableAt ℝ (fun z : ℝ × EuclideanSpace ℝ (Fin (d - 1)) => R z.1 z.2)
      (s, y))
    (hsplit : ∀ z ∈ Ω, U (Ψ.symm (WithLp.toLp 2 z)) = Hstar - f z.1 + W z.2 + R z.1 z.2)
    (hz : (s, y) ∈ Ω)
    (hU : DifferentiableAt ℝ U (Ψ.symm (WithLp.toLp 2 (s, y)))) :
    Ψ.linearIsometryEquiv (gradient U (Ψ.symm (WithLp.toLp 2 (s, y)))) =
      WithLp.toLp 2 (-deriv f s + deriv (fun t => R t y) s,
        gradient W y + gradient (fun y' => R s y') y) := by
  let c : Chart (d - 1) := WithLp.toLp 2 (s, y)
  let C := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
    (EuclideanSpace ℝ (Fin (d - 1)))
  let uChart : Chart (d - 1) → ℝ := fun z => U (Ψ.symm z)
  let fChart : Chart (d - 1) → ℝ := fun z => f (WithLp.ofLp z).1
  let WChart : Chart (d - 1) → ℝ := fun z => W (WithLp.ofLp z).2
  let RChart : Chart (d - 1) → ℝ := fun z =>
    R (WithLp.ofLp z).1 (WithLp.ofLp z).2
  have hΨsmooth : ContDiff ℝ ∞
      (Ψ.symm : Chart (d - 1) → Pos d) :=
    ContinuousAffineMap.contDiff Ψ.symm.toContinuousAffineEquiv.toContinuousAffineMap
  have hUchart : DifferentiableAt ℝ uChart c := by
    apply hU.comp c
    exact hΨsmooth.contDiffAt.differentiableAt (by simp)
  have hΩchart : IsOpen {z : Chart (d - 1) | (WithLp.ofLp z) ∈ Ω} :=
    hΩ.preimage C.continuous
  have hcΩ : c ∈ {z : Chart (d - 1) | (WithLp.ofLp z) ∈ Ω} := by
    simp [c, hz]
  have heq : uChart =ᶠ[𝓝 c]
      (fun z : Chart (d - 1) => Hstar - fChart z + WChart z + RChart z) := by
    filter_upwards [hΩchart.mem_nhds hcΩ] with z hz'
    have hzdecode : WithLp.toLp 2 (WithLp.ofLp z) = z := WithLp.toLp_ofLp 2 z
    simpa [uChart, fChart, WChart, RChart, hzdecode] using
      hsplit (WithLp.ofLp z) hz'
  have hdecode : DifferentiableAt ℝ
      (WithLp.ofLp : Chart (d - 1) → ℝ × EuclideanSpace ℝ (Fin (d - 1))) c :=
    C.toContinuousLinearMap.differentiableAt
  have hfc : DifferentiableAt ℝ fChart c := by
    dsimp [fChart]
    exact hf.comp c ((differentiableAt_fst.comp c hdecode))
  have hWc : DifferentiableAt ℝ WChart c := by
    dsimp [WChart]
    exact hW.comp c ((differentiableAt_snd.comp c hdecode))
  have hRc : DifferentiableAt ℝ RChart c := by
    dsimp [RChart]
    exact hR.comp c hdecode
  have hsum1 : DifferentiableAt ℝ (fun z : Chart (d - 1) => Hstar - fChart z) c := by
    exact (differentiableAt_const Hstar).sub hfc
  have hsum2 : DifferentiableAt ℝ
      (fun z : Chart (d - 1) => Hstar - fChart z + WChart z) c := hsum1.add hWc
  have hsum3 : DifferentiableAt ℝ
      (fun z : Chart (d - 1) => Hstar - fChart z + WChart z + RChart z) c := hsum2.add hRc
  have hgradF : gradient fChart c =
      WithLp.toLp 2 (deriv f s, (0 : EuclideanSpace ℝ (Fin (d - 1)))) := by
    have hpair : DifferentiableAt ℝ (fun z : ℝ × EuclideanSpace ℝ (Fin (d - 1)) => f z.1)
        (s, y) := hf.comp (s, y) (by fun_prop)
    simpa [fChart] using gradient_comp_withLpProductCoordinates
      (fun z : ℝ × EuclideanSpace ℝ (Fin (d - 1)) => f z.1) s y hpair
  have hgradW : gradient WChart c =
      WithLp.toLp 2 (0, gradient W y) := by
    have hpair : DifferentiableAt ℝ
        (fun z : ℝ × EuclideanSpace ℝ (Fin (d - 1)) => W z.2) (s, y) :=
      hW.comp (s, y) (by fun_prop)
    simpa [WChart] using gradient_comp_withLpProductCoordinates
      (fun z : ℝ × EuclideanSpace ℝ (Fin (d - 1)) => W z.2) s y hpair
  have hgradR : gradient RChart c = WithLp.toLp 2
      (deriv (fun t => R t y) s, gradient (fun y' => R s y') y) := by
    simpa [RChart] using gradient_comp_withLpProductCoordinates
      (fun z : ℝ × EuclideanSpace ℝ (Fin (d - 1)) => R z.1 z.2) s y hR
  have hgradSplit : gradient
      (fun z : Chart (d - 1) => Hstar - fChart z + WChart z + RChart z) c =
      WithLp.toLp 2 (-deriv f s + deriv (fun t => R t y) s,
        gradient W y + gradient (fun y' => R s y') y) := by
    have hgradConstSub : gradient (fun z : Chart (d - 1) => Hstar - fChart z) c =
        -gradient fChart c := by
      have heq' : (fun z : Chart (d - 1) => Hstar - fChart z) =
          (fun z => (fun _ : Chart (d - 1) => Hstar) z + (fun z => -fChart z) z) := by
        funext z
        ring
      have hsumGrad := gradient_add_at (fun _ : Chart (d - 1) => Hstar)
        (fun z => -fChart z) c (differentiableAt_const Hstar) (DifferentiableAt.neg hfc)
      rw [heq', hsumGrad, gradient_fun_const, gradient_neg_at]
      simp
    rw [gradient_add_at _ _ c hsum2 hRc, gradient_add_at _ _ c hsum1 hWc,
      hgradConstSub, hgradF, hgradW, hgradR]
    apply WithLp.ofLp_injective
    simp
  have hchart := heq.gradient_eq
  have hUchart' : DifferentiableAt ℝ uChart
      (Ψ (Ψ.symm (WithLp.toLp 2 (s, y)))) := by simpa using hUchart
  have htrans := gradient_comp_affineIsometryEquiv Ψ uChart
    (Ψ.symm (WithLp.toLp 2 (s, y))) hUchart'
  have htransport : gradient U (Ψ.symm (WithLp.toLp 2 (s, y))) =
      Ψ.linearIsometryEquiv.symm (gradient uChart c) := by
    simpa [uChart, c, Ψ.symm_apply_apply] using htrans
  have hmap := congrArg Ψ.linearIsometryEquiv htransport
  rw [hchart] at hmap
  rw [hgradSplit] at hmap
  simpa [c] using hmap

private theorem cuspBarrierLongitudinalChainRule {N : ℕ}
    (f : ℝ → ℝ)
    (φ : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ)
    (s E p : ℝ) (y v : EuclideanSpace ℝ (Fin N))
    (hE : E = p ^ 2 / 2 - f s)
    (hf : DifferentiableAt ℝ f s)
    (hφ : DifferentiableAt ℝ (cuspBarrierOuterProfile φ) ((s, y), (E, v))) :
    deriv (fun t => φ t (p ^ 2 / 2 - f t) y v) s =
      deriv (fun t => φ t E y v) s -
        deriv f s * deriv (fun e => φ s e y v) E := by
  subst E
  let T : ℝ × ℝ →
      (ℝ × EuclideanSpace ℝ (Fin N)) × (ℝ × EuclideanSpace ℝ (Fin N)) :=
    fun z => ((z.1, y), (z.2, v))
  let G : ℝ × ℝ → ℝ := cuspBarrierOuterProfile φ ∘ T
  let c : ℝ → ℝ × ℝ := fun t => (t, p ^ 2 / 2 - f t)
  have hT : DifferentiableAt ℝ T (s, p ^ 2 / 2 - f s) := by fun_prop
  have hG : DifferentiableAt ℝ G (s, p ^ 2 / 2 - f s) := by
    simpa [G, T] using hφ.comp (s, p ^ 2 / 2 - f s) hT
  have hc : HasDerivAt c (1, -deriv f s) s := by
    exact (hasDerivAt_id s).prodMk ((hf.hasDerivAt).const_sub (p ^ 2 / 2))
  have hcomp := hG.hasFDerivAt.comp s hc.hasFDerivAt
  have hchain : deriv (G ∘ c) s =
      fderiv ℝ G (s, p ^ 2 / 2 - f s) (1, -deriv f s) := by
    simpa using hcomp.hasDerivAt.deriv
  have hleft : fderiv ℝ G (s, p ^ 2 / 2 - f s) (1, (0 : ℝ)) =
      deriv (fun t => G (t, p ^ 2 / 2 - f s)) s := by
    have hline := (HasFDerivAt.comp (f := fun t : ℝ => (t, p ^ 2 / 2 - f s)) (x := s)
      hG.hasFDerivAt (hasFDerivAt_prodMk_left s (p ^ 2 / 2 - f s))).fderiv
    calc
      fderiv ℝ G (s, p ^ 2 / 2 - f s) (1, (0 : ℝ)) =
          ((fderiv ℝ G (s, p ^ 2 / 2 - f s)).comp
            (ContinuousLinearMap.inl ℝ ℝ ℝ)) 1 := by simp
      _ = fderiv ℝ (fun t => G (t, p ^ 2 / 2 - f s)) s 1 := by
        rw [← hline]
        rfl
      _ = deriv (fun t => G (t, p ^ 2 / 2 - f s)) s := rfl
  have hright : fderiv ℝ G (s, p ^ 2 / 2 - f s) ((0 : ℝ), 1) =
      deriv (fun e => G (s, e)) (p ^ 2 / 2 - f s) := by
    have hline := (HasFDerivAt.comp (f := fun e : ℝ => (s, e))
      (x := p ^ 2 / 2 - f s) hG.hasFDerivAt
      (hasFDerivAt_prodMk_right s (p ^ 2 / 2 - f s))).fderiv
    calc
      fderiv ℝ G (s, p ^ 2 / 2 - f s) ((0 : ℝ), 1) =
          ((fderiv ℝ G (s, p ^ 2 / 2 - f s)).comp
            (ContinuousLinearMap.inr ℝ ℝ ℝ)) 1 := by simp
      _ = fderiv ℝ (fun e => G (s, e)) (p ^ 2 / 2 - f s) 1 := by
        rw [← hline]
        rfl
      _ = deriv (fun e => G (s, e)) (p ^ 2 / 2 - f s) := rfl
  have hsplit : fderiv ℝ G (s, p ^ 2 / 2 - f s) (1, -deriv f s) =
      deriv (fun t => G (t, p ^ 2 / 2 - f s)) s -
        deriv f s * deriv (fun e => G (s, e)) (p ^ 2 / 2 - f s) := by
    calc
      fderiv ℝ G (s, p ^ 2 / 2 - f s) (1, -deriv f s) = fderiv ℝ G
          (s, p ^ 2 / 2 - f s)
          ((1, (0 : ℝ)) + (-deriv f s) • ((0 : ℝ), 1)) := by
        congr 1
        apply Prod.ext <;> simp
      _ = fderiv ℝ G (s, p ^ 2 / 2 - f s) (1, (0 : ℝ)) +
          (-deriv f s) * fderiv ℝ G (s, p ^ 2 / 2 - f s) ((0 : ℝ), 1) := by
        rw [map_add, map_smul]
        simp
      _ = _ := by rw [hleft, hright]; ring
  rw [show (fun t : ℝ => φ t (p ^ 2 / 2 - f t) y v) = G ∘ c by rfl,
    hchain, hsplit]
  simp [G, T, cuspBarrierOuterProfile]

private theorem cuspBarrierQSliceChartGradient {N : ℕ}
    (f : ℝ → ℝ)
    (φ : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ)
    (s E p : ℝ) (y v : EuclideanSpace ℝ (Fin N))
    (hE : E = p ^ 2 / 2 - f s)
    (hf : DifferentiableAt ℝ f s)
    (hφ : DifferentiableAt ℝ (cuspBarrierOuterProfile φ) ((s, y), (E, v))) :
    gradient
      (fun c : Chart N => φ (WithLp.ofLp c).1
        (p ^ 2 / 2 - f (WithLp.ofLp c).1) (WithLp.ofLp c).2 v)
      (WithLp.toLp 2 (s, y)) =
      WithLp.toLp 2
        (deriv (fun t => φ t E y v) s -
          deriv f s * deriv (fun e => φ s e y v) E,
         gradient (fun y' => φ s E y' v) y) := by
  let Tq : ℝ × EuclideanSpace ℝ (Fin N) →
      (ℝ × EuclideanSpace ℝ (Fin N)) × (ℝ × EuclideanSpace ℝ (Fin N)) :=
    fun z => ((z.1, z.2), (p ^ 2 / 2 - f z.1, v))
  let Fq : ℝ × EuclideanSpace ℝ (Fin N) → ℝ := cuspBarrierOuterProfile φ ∘ Tq
  have hφ' : DifferentiableAt ℝ (cuspBarrierOuterProfile φ)
      ((s, y), (p ^ 2 / 2 - f s, v)) := by simpa [hE] using hφ
  have hfprod : DifferentiableAt ℝ (fun z : ℝ × EuclideanSpace ℝ (Fin N) => f z.1) (s, y) :=
    hf.comp (s, y) (by fun_prop)
  have hEprod : DifferentiableAt ℝ
      (fun z : ℝ × EuclideanSpace ℝ (Fin N) => p ^ 2 / 2 - f z.1) (s, y) :=
    (differentiableAt_const (p ^ 2 / 2)).sub hfprod
  have hTq : DifferentiableAt ℝ Tq (s, y) := by
    change DifferentiableAt ℝ
      (fun z : ℝ × EuclideanSpace ℝ (Fin N) => (z, (p ^ 2 / 2 - f z.1, v))) (s, y)
    exact (differentiableAt_id).prodMk (hEprod.prodMk (differentiableAt_const v))
  have hFq : DifferentiableAt ℝ Fq (s, y) := by
    exact hφ'.comp (s, y) hTq
  have hgrad := gradient_comp_withLpProductCoordinates Fq s y hFq
  have hlong := cuspBarrierLongitudinalChainRule f φ s E p y v hE hf hφ
  have hgrad' : gradient
      (fun c : Chart N => φ (WithLp.ofLp c).1
        (p ^ 2 / 2 - f (WithLp.ofLp c).1) (WithLp.ofLp c).2 v)
      (WithLp.toLp 2 (s, y)) = WithLp.toLp 2
        (deriv (fun t => φ t (p ^ 2 / 2 - f t) y v) s,
          gradient (fun y' => φ s (p ^ 2 / 2 - f s) y' v) y) := by
    simpa [Fq, Tq, cuspBarrierOuterProfile] using hgrad
  rw [hlong] at hgrad'
  simpa [hE] using hgrad'

private theorem cuspBarrierQSliceChartDifferentiableAt {N : ℕ}
    (f : ℝ → ℝ)
    (φ : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ)
    (s E p : ℝ) (y v : EuclideanSpace ℝ (Fin N))
    (hE : E = p ^ 2 / 2 - f s)
    (hf : DifferentiableAt ℝ f s)
    (hφ : DifferentiableAt ℝ (cuspBarrierOuterProfile φ) ((s, y), (E, v))) :
    DifferentiableAt ℝ
      (fun c : Chart N => φ (WithLp.ofLp c).1
        (p ^ 2 / 2 - f (WithLp.ofLp c).1) (WithLp.ofLp c).2 v)
      (WithLp.toLp 2 (s, y)) := by
  let Tq : ℝ × EuclideanSpace ℝ (Fin N) →
      (ℝ × EuclideanSpace ℝ (Fin N)) × (ℝ × EuclideanSpace ℝ (Fin N)) :=
    fun z => ((z.1, z.2), (p ^ 2 / 2 - f z.1, v))
  let Fq : ℝ × EuclideanSpace ℝ (Fin N) → ℝ := cuspBarrierOuterProfile φ ∘ Tq
  have hφ' : DifferentiableAt ℝ (cuspBarrierOuterProfile φ)
      ((s, y), (p ^ 2 / 2 - f s, v)) := by simpa [hE] using hφ
  have hfprod : DifferentiableAt ℝ (fun z : ℝ × EuclideanSpace ℝ (Fin N) => f z.1) (s, y) :=
    hf.comp (s, y) (by fun_prop)
  have hEprod : DifferentiableAt ℝ
      (fun z : ℝ × EuclideanSpace ℝ (Fin N) => p ^ 2 / 2 - f z.1) (s, y) :=
    (differentiableAt_const (p ^ 2 / 2)).sub hfprod
  have hTq : DifferentiableAt ℝ Tq (s, y) := by
    change DifferentiableAt ℝ
      (fun z : ℝ × EuclideanSpace ℝ (Fin N) => (z, (p ^ 2 / 2 - f z.1, v))) (s, y)
    exact (differentiableAt_id).prodMk (hEprod.prodMk (differentiableAt_const v))
  have hFq : DifferentiableAt ℝ Fq (s, y) := hφ'.comp (s, y) hTq
  let C := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin N))
  have hdecode : DifferentiableAt ℝ (WithLp.ofLp : Chart N → ℝ × EuclideanSpace ℝ (Fin N))
      (WithLp.toLp 2 (s, y)) := C.toContinuousLinearMap.differentiableAt
  have h := hFq.comp (WithLp.toLp 2 (s, y)) hdecode
  simpa [Fq, Tq, cuspBarrierOuterProfile, Function.comp_def] using h

private theorem cuspBarrierLaplacian_eq_transverseTrace {N : ℕ}
    (g : EuclideanSpace ℝ (Fin N) → ℝ) (hg : ContDiff ℝ 2 g)
    (v : EuclideanSpace ℝ (Fin N)) :
    Δ g v = ∑ i : Fin N,
      fderiv ℝ (fun v' => fderiv ℝ (fun v'' => g v'') v'
        (EuclideanSpace.single i 1)) v (EuclideanSpace.single i 1) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    g (EuclideanSpace.basisFun (Fin N) ℝ)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [iteratedFDeriv_two_apply]
  have hfd : DifferentiableAt ℝ (fderiv ℝ g) v := by
    have h' : ContDiff ℝ (1 + 1) g := by
      convert hg using 1
      norm_num
    have h'' := (contDiff_succ_iff_fderiv (𝕜 := ℝ) (n := 1)).mp h'
    exact h''.2.2.contDiffAt.differentiableAt (by norm_num)
  have happly := fderiv_clm_apply (𝕜 := ℝ) (c := fun z => fderiv ℝ g z)
    (u := fun _ => EuclideanSpace.single i 1) hfd
    (differentiableAt_const _)
  have hEval := congrArg (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ =>
    L (EuclideanSpace.single i 1)) happly
  simpa [EuclideanSpace.basisFun_apply] using hEval.symm

private theorem cuspBarrierMomentumChartCalculus {N : ℕ}
    (f : ℝ → ℝ)
    (φ : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ)
    (s E p : ℝ) (y v : EuclideanSpace ℝ (Fin N))
    (hE : E = p ^ 2 / 2 - f s)
    (hφC2 : ContDiff ℝ 2 (fun ev : ℝ × EuclideanSpace ℝ (Fin N) =>
      φ s ev.1 y ev.2)) :
    ContDiff ℝ 2 (fun c : Chart N => φ s ((WithLp.ofLp c).1 ^ 2 / 2 - f s)
      y (WithLp.ofLp c).2) ∧
    gradient
        (fun c : Chart N => φ s ((WithLp.ofLp c).1 ^ 2 / 2 - f s)
          y (WithLp.ofLp c).2) (WithLp.toLp 2 (p, v)) =
      WithLp.toLp 2 (p * deriv (fun e => φ s e y v) E,
        gradient (fun v' => φ s E y v') v) ∧
    Δ (fun c : Chart N => φ s ((WithLp.ofLp c).1 ^ 2 / 2 - f s)
        y (WithLp.ofLp c).2) (WithLp.toLp 2 (p, v)) =
      deriv (fun e => φ s e y v) E +
        p ^ 2 * deriv (deriv (fun e => φ s e y v)) E +
        ∑ i : Fin N,
          fderiv ℝ (fun v' => fderiv ℝ (fun v'' => φ s E y v'') v'
            (EuclideanSpace.single i 1)) v (EuclideanSpace.single i 1) := by
  let H : ℝ × EuclideanSpace ℝ (Fin N) → ℝ :=
    fun ev => φ s ev.1 y ev.2
  let T : ℝ × EuclideanSpace ℝ (Fin N) → ℝ × EuclideanSpace ℝ (Fin N) :=
    fun ev => (ev.1 ^ 2 / 2 - f s, ev.2)
  let F : ℝ × EuclideanSpace ℝ (Fin N) → ℝ := H ∘ T
  have hT : ContDiff ℝ 2 T := by fun_prop
  have hF : ContDiff ℝ 2 F := hφC2.comp hT
  have hdecodeInf : ContDiff ℝ ∞
      (WithLp.ofLp : Chart N → ℝ × EuclideanSpace ℝ (Fin N)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
      (EuclideanSpace ℝ (Fin N))).contDiff
  have hdecode : ContDiff ℝ 2
      (WithLp.ofLp : Chart N → ℝ × EuclideanSpace ℝ (Fin N)) :=
    hdecodeInf.of_le (by norm_num)
  have hchartC2 : ContDiff ℝ 2 (fun c : Chart N => F (WithLp.ofLp c)) := by
    simpa [F, Function.comp_def] using hF.comp hdecode
  have hgrad := gradient_comp_withLpProductCoordinates F p v
    (hF.contDiffAt.differentiableAt (by norm_num))
  have hlap := laplacian_comp_withLpProductCoordinates F hF p v
  let g : ℝ → ℝ := fun e => φ s e y v
  let h : ℝ → ℝ := fun e => e ^ 2 / 2 - f s
  have hg : ContDiff ℝ 2 g := by
    have hline : ContDiff ℝ 2 (fun e : ℝ => (e, v)) := by fun_prop
    simpa [g, Function.comp_def] using hφC2.comp hline
  have hh : ContDiff ℝ 2 h := by fun_prop
  have hhval : h p = E := by simp [h, hE]
  have hderivh : deriv h p = p := by simp [h]
  have hsecondh : iteratedDeriv 2 h p = 1 := by
    have hfirst : deriv h = fun t => t := by
      funext t
      simp [h]
    simp [iteratedDeriv_succ, hfirst]
  have hgAt : ContDiffAt ℝ 2 g (h p) := by
    rw [hhval]
    exact hg.contDiffAt
  have hfirst : deriv (fun e => F (e, v)) p =
      p * deriv g E := by
    have hcomp := deriv_comp p (hgAt.differentiableAt (by norm_num))
      (hh.contDiffAt.differentiableAt (by norm_num))
    change deriv (g ∘ h) p = _ at hcomp
    change deriv (g ∘ h) p = _
    simpa [g, h, Function.comp_def, hhval, hderivh, mul_comm] using hcomp
  have hsecond : iteratedDeriv 2 (fun e => F (e, v)) p =
      deriv g E + p ^ 2 * deriv (deriv g) E := by
    have hcomp := iteratedDeriv_comp_two
      hgAt (hh.contDiffAt (x := p))
    change iteratedDeriv 2 (g ∘ h) p = _ at hcomp
    rw [hhval, hderivh, hsecondh] at hcomp
    simpa [F, H, T, g, h, Function.comp_def, iteratedDeriv_succ,
      mul_comm, mul_left_comm, mul_assoc, add_comm] using hcomp
  have htrans : Δ (fun w => F (p, w)) v =
      ∑ i : Fin N,
        fderiv ℝ (fun v' => fderiv ℝ (fun v'' => φ s E y v'') v'
          (EuclideanSpace.single i 1)) v (EuclideanSpace.single i 1) := by
    have hline : ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin N) => (E, w)) := by
      fun_prop
    have hcont : ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin N) => F (p, w)) := by
      simpa [F, H, T, hE, Function.comp_def] using hφC2.comp hline
    simpa [F, H, T, hE] using
      cuspBarrierLaplacian_eq_transverseTrace (fun w => F (p, w)) hcont v
  have hgrad' : gradient
      (fun c : Chart N => φ s ((WithLp.ofLp c).1 ^ 2 / 2 - f s)
        y (WithLp.ofLp c).2) (WithLp.toLp 2 (p, v)) =
      WithLp.toLp 2 (p * deriv (fun e => φ s e y v) E,
        gradient (fun v' => φ s E y v') v) := by
    rw [hfirst] at hgrad
    simpa [F, H, T, hE, g] using hgrad
  constructor
  · exact hchartC2
  constructor
  · exact hgrad'
  · change Δ (fun c : Chart N => F (WithLp.ofLp c)) (WithLp.toLp 2 (p, v)) = _
    rw [hlap, InnerProductSpace.laplacian_eq_iteratedDeriv_real, hsecond, htrans]

private def cuspBarrierPotentialLift {d : ℕ} (U : Pos d → ℝ) (x : Phase d) : ℝ :=
  U x.q

private def cuspBarrierFProfileLift {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) (f : ℝ → ℝ)
    (x : Phase d) : ℝ :=
  f (cuspBarrierBaseCoordinates Ψ x).1.1

private def cuspBarrierWProfileLift {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (W : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (x : Phase d) : ℝ :=
  W (cuspBarrierBaseCoordinates Ψ x).1.2

private def cuspBarrierRProfileLift {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (R : ℝ → EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (x : Phase d) : ℝ :=
  R (cuspBarrierBaseCoordinates Ψ x).1.1 (cuspBarrierBaseCoordinates Ψ x).1.2

-- `WithLp` already has bounded scalar multiplication; registering its continuity locally avoids
-- the expensive generic finite-dimensional module-topology search for this nested product.
set_option linter.style.haveILetI false in
local instance cuspBarrierPhaseContinuousSMul {d : ℕ} : ContinuousSMul ℝ (Phase d) := by
  letI cuspBarrierPhaseBoundedSMul : IsBoundedSMul ℝ (Phase d) := inferInstance
  exact IsBoundedSMul.continuousSMul

private theorem cuspBarrierPointwiseDifferentiability {d : ℕ}
    (U : Pos d → ℝ) (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (f : ℝ → ℝ) (W : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (R : ℝ → EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (φ : ℝ → ℝ → EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (x : Phase d)
    (hU : DifferentiableAt ℝ (cuspBarrierPotentialLift U) x)
    (hf : DifferentiableAt ℝ (cuspBarrierFProfileLift Ψ f) x)
    (hW : DifferentiableAt ℝ (cuspBarrierWProfileLift Ψ W) x)
    (hR : DifferentiableAt ℝ (cuspBarrierRProfileLift Ψ R) x)
    (hφ : DifferentiableAt ℝ (cuspBarrierPhaseProfile Ψ f φ) x)
    (hp : 0 < (cuspBarrierBaseCoordinates Ψ x).2.1) :
    DifferentiableAt ℝ U x.q ∧
    DifferentiableAt ℝ f (cuspBarrierBaseCoordinates Ψ x).1.1 ∧
    DifferentiableAt ℝ W (cuspBarrierBaseCoordinates Ψ x).1.2 ∧
    DifferentiableAt ℝ (fun z : ℝ × EuclideanSpace ℝ (Fin (d - 1)) => R z.1 z.2)
      ((cuspBarrierBaseCoordinates Ψ x).1.1, (cuspBarrierBaseCoordinates Ψ x).1.2) ∧
    DifferentiableAt ℝ (cuspBarrierOuterProfile φ)
      ((cuspBarrierBaseCoordinates Ψ x).1,
        ((cuspBarrierBaseCoordinates Ψ x).2.1 ^ 2 / 2 -
          f (cuspBarrierBaseCoordinates Ψ x).1.1,
          (cuspBarrierBaseCoordinates Ψ x).2.2)) := by
  let b := cuspBarrierBaseCoordinates Ψ x
  let z := (b.1, b.2)
  let s := b.1.1
  let y := b.1.2
  let p := b.2.1
  let v := b.2.2
  let X := (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ×
    (ℝ × EuclideanSpace ℝ (Fin (d - 1)))
  let Q : Pos d → X := fun q => (WithLp.ofLp (Ψ q), b.2)
  have hdecode : ContDiff ℝ ∞
      (WithLp.ofLp : Chart (d - 1) → ℝ × EuclideanSpace ℝ (Fin (d - 1))) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
      (EuclideanSpace ℝ (Fin (d - 1)))).contDiff
  have hΨ : ContDiff ℝ ∞ (Ψ : Pos d → Chart (d - 1)) :=
    ContinuousAffineMap.contDiff Ψ.toContinuousAffineEquiv.toContinuousAffineMap
  have hQcoord : DifferentiableAt ℝ
      (fun q : Pos d => WithLp.ofLp (Ψ q)) x.q := by
    exact ((hdecode.comp hΨ).contDiffAt.differentiableAt (by simp))
  have hQ : DifferentiableAt ℝ Q x.q := by
    change DifferentiableAt ℝ (fun q : Pos d => (WithLp.ofLp (Ψ q), b.2)) x.q
    exact hQcoord.prodMk (differentiableAt_const b.2)
  have hQpoint : Q x.q = b := by
    change (WithLp.ofLp (Ψ x.q), b.2) =
      (((WithLp.ofLp (Ψ x.q)).1, (WithLp.ofLp (Ψ x.q)).2),
        ((WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1,
          (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).2))
    rfl
  have hsectionAt : DifferentiableAt ℝ (cuspBarrierSection Ψ) b :=
    cuspBarrierSection_differentiableAt Ψ b
  have hqsec : DifferentiableAt ℝ (fun q : Pos d => cuspBarrierSection Ψ (Q q)) x.q := by
    change DifferentiableAt ℝ (cuspBarrierSection Ψ ∘ Q) x.q
    exact hsectionAt.comp x.q hQ
  have hqpoint : cuspBarrierSection Ψ (Q x.q) = x := by
    rw [hQpoint]
    exact cuspBarrierSection_baseCoordinates Ψ x
  have hUlift : DifferentiableAt ℝ (cuspBarrierPotentialLift U)
      (cuspBarrierSection Ψ (Q x.q)) := by rw [hqpoint]; exact hU
  have hUq := hUlift.comp x.q hqsec
  have hUqEval :
      (fun q : Pos d => cuspBarrierPotentialLift U (cuspBarrierSection Ψ (Q q))) = U := by
    funext q
    change U (Ψ.symm (WithLp.toLp 2
      (WithLp.fst (Ψ q), WithLp.snd (Ψ q)))) = U q
    have hchart : WithLp.toLp 2
        (WithLp.fst (Ψ q), WithLp.snd (Ψ q)) = Ψ q := by
      change WithLp.toLp 2 (WithLp.ofLp (Ψ q)) = _
      exact WithLp.toLp_ofLp 2 (Ψ q)
    rw [hchart, Ψ.symm_apply_apply]
  have hUq' : DifferentiableAt ℝ U x.q := by
    rw [← hUqEval]
    simpa [Function.comp_def] using hUq
  have hsecx : cuspBarrierSection Ψ z = x := by
    simpa [z, b] using cuspBarrierSection_baseCoordinates Ψ x
  have hsection : DifferentiableAt ℝ (cuspBarrierSection Ψ) z := by
    simpa [z, b] using cuspBarrierSection_differentiableAt Ψ b
  have hFsec : DifferentiableAt ℝ (cuspBarrierFProfileLift Ψ f)
      (cuspBarrierSection Ψ z) := by simpa [hsecx] using hf
  have hFcomp := hFsec.comp z hsection
  have hFcoord : DifferentiableAt ℝ (fun w : X => f w.1.1) z := by
    simpa [Function.comp_def, cuspBarrierFProfileLift,
      cuspBarrierBaseCoordinates_section] using hFcomp
  have hFline : DifferentiableAt ℝ (fun t : ℝ => ((t, y), (p, v))) s := by fun_prop
  have hfs := hFcoord.comp s hFline
  have hfs' : DifferentiableAt ℝ f s := by simpa [Function.comp_def] using hfs
  have hWsec : DifferentiableAt ℝ (cuspBarrierWProfileLift Ψ W)
      (cuspBarrierSection Ψ z) := by simpa [hsecx] using hW
  have hWcomp := hWsec.comp z hsection
  have hWcoord : DifferentiableAt ℝ (fun w : X => W w.1.2) z := by
    simpa [Function.comp_def, cuspBarrierWProfileLift,
      cuspBarrierBaseCoordinates_section] using hWcomp
  have hWline : DifferentiableAt ℝ
      (fun y' : EuclideanSpace ℝ (Fin (d - 1)) => ((s, y'), (p, v))) y := by fun_prop
  have hWy := hWcoord.comp y hWline
  have hWy' : DifferentiableAt ℝ W y := by simpa [Function.comp_def] using hWy
  have hRsec : DifferentiableAt ℝ (cuspBarrierRProfileLift Ψ R)
      (cuspBarrierSection Ψ z) := by simpa [hsecx] using hR
  have hRcomp := hRsec.comp z hsection
  have hRcoord : DifferentiableAt ℝ
      (fun w : X => R w.1.1 w.1.2) z := by
    simpa [Function.comp_def, cuspBarrierRProfileLift,
      cuspBarrierBaseCoordinates_section] using hRcomp
  have hRline : DifferentiableAt ℝ
      (fun w : ℝ × EuclideanSpace ℝ (Fin (d - 1)) => (w, (p, v))) (s, y) := by
    fun_prop
  have hRpair := hRcoord.comp (s, y) hRline
  have hRpair' : DifferentiableAt ℝ
      (fun w : ℝ × EuclideanSpace ℝ (Fin (d - 1)) => R w.1 w.2) (s, y) := by
    simpa [Function.comp_def] using hRpair
  have hφsec : DifferentiableAt ℝ (cuspBarrierPhaseProfile Ψ f φ)
      (cuspBarrierSection Ψ z) := by simpa [hsecx] using hφ
  have hφcomp := hφsec.comp z hsection
  have hφinput : DifferentiableAt ℝ (cuspBarrierInputSlice f φ) z := by
    simpa [Function.comp_def, cuspBarrierPhaseProfile,
      cuspBarrierBaseCoordinates_section] using hφcomp
  have hOuter := cuspBarrierOuter_differentiableAt_of_pullback f φ s
    (p ^ 2 / 2 - f s) p y v rfl hfs' hp hφinput
  exact ⟨hUq', hfs', hWy', hRpair', by simpa [b, s, y, p, v] using hOuter⟩

private theorem cuspBarrierProfiles_locallyLipschitz {d : ℕ}
    (U : Pos d → ℝ) (hU : LocallyLipschitz U)
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (f : ℝ → ℝ) (hf : LocallyLipschitz f)
    (W : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (hW : LocallyLipschitz W)
    (R : ℝ → EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (hR : LocallyLipschitz (fun z : ℝ × EuclideanSpace ℝ (Fin (d - 1)) => R z.1 z.2)) :
    LocallyLipschitz (cuspBarrierPotentialLift U) ∧
    LocallyLipschitz (cuspBarrierFProfileLift Ψ f) ∧
    LocallyLipschitz (cuspBarrierWProfileLift Ψ W) ∧
    LocallyLipschitz (cuspBarrierRProfileLift Ψ R) := by
  have hUq : LocallyLipschitz (cuspBarrierPotentialLift U) :=
    hU.comp phaseQ_lipschitz.locallyLipschitz
  have hbase : LocallyLipschitz (cuspBarrierBaseCoordinates Ψ) :=
    cuspBarrierBaseCoordinates_locallyLipschitz Ψ
  have hpos : LocallyLipschitz (fun x : Phase d =>
      (cuspBarrierBaseCoordinates Ψ x).1) :=
    (LipschitzWith.prod_fst.locallyLipschitz).comp hbase
  have hlong : LocallyLipschitz (fun x : Phase d =>
      (cuspBarrierBaseCoordinates Ψ x).1.1) :=
    (LipschitzWith.prod_fst.locallyLipschitz).comp hpos
  have htrans : LocallyLipschitz (fun x : Phase d =>
      (cuspBarrierBaseCoordinates Ψ x).1.2) :=
    (LipschitzWith.prod_snd.locallyLipschitz).comp hpos
  have hfLift : LocallyLipschitz (cuspBarrierFProfileLift Ψ f) := hf.comp hlong
  have hWLift : LocallyLipschitz (cuspBarrierWProfileLift Ψ W) := hW.comp htrans
  have hRLift : LocallyLipschitz (cuspBarrierRProfileLift Ψ R) := hR.comp hpos
  exact ⟨hUq, hfLift, hWLift, hRLift⟩

private theorem cuspBarrierProfiles_differentiable_ae {d : ℕ}
    (U : Pos d → ℝ) (hU : LocallyLipschitz U)
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (f : ℝ → ℝ) (hf : LocallyLipschitz f)
    (W : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (hW : LocallyLipschitz W)
    (R : ℝ → EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (hR : LocallyLipschitz (fun z : ℝ × EuclideanSpace ℝ (Fin (d - 1)) => R z.1 z.2))
    (φ : ℝ → ℝ → EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (hφ : LocallyLipschitz (fun z :
      ((ℝ × EuclideanSpace ℝ (Fin (d - 1))) ×
        (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) =>
      φ z.1.1 z.2.1 z.1.2 z.2.2)) :
    ∀ᵐ x ∂(volume : Measure (Phase d)),
      DifferentiableAt ℝ (cuspBarrierPotentialLift U) x ∧
      DifferentiableAt ℝ (cuspBarrierFProfileLift Ψ f) x ∧
      DifferentiableAt ℝ (cuspBarrierWProfileLift Ψ W) x ∧
      DifferentiableAt ℝ (cuspBarrierRProfileLift Ψ R) x ∧
      DifferentiableAt ℝ (cuspBarrierPhaseProfile Ψ f φ) x := by
  have hprofiles := cuspBarrierProfiles_locallyLipschitz U hU Ψ f hf W hW R hR
  have hU' := ae_differentiableAt_of_locallyLipschitz (volume : Measure (Phase d))
    (cuspBarrierPotentialLift U) hprofiles.1
  have hf' := ae_differentiableAt_of_locallyLipschitz (volume : Measure (Phase d))
    (cuspBarrierFProfileLift Ψ f) hprofiles.2.1
  have hW' := ae_differentiableAt_of_locallyLipschitz (volume : Measure (Phase d))
    (cuspBarrierWProfileLift Ψ W) hprofiles.2.2.1
  have hR' := ae_differentiableAt_of_locallyLipschitz (volume : Measure (Phase d))
    (cuspBarrierRProfileLift Ψ R) hprofiles.2.2.2
  have hφlip := cuspBarrierPhaseProfile_locallyLipschitz Ψ f hf φ hφ
  have hφ' := ae_differentiableAt_of_locallyLipschitz (volume : Measure (Phase d))
    (cuspBarrierPhaseProfile Ψ f φ) hφlip
  filter_upwards [hU', hf', hW', hR', hφ'] with x hUx hfx hWx hRx hφx
  exact ⟨hUx, hfx, hWx, hRx, hφx⟩

private theorem cuspBarrierOperatorIdentityAt {d : ℕ}
    (U : Pos d → ℝ) (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (Hstar : ℝ) (f : ℝ → ℝ) (W : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (R : ℝ → EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) (hΩ : IsOpen Ω)
    (hsplit : ∀ z ∈ Ω, U (Ψ.symm (WithLp.toLp 2 z)) = Hstar - f z.1 + W z.2 + R z.1 z.2)
    (γ ε : ℝ)
    (φ : ℝ → ℝ → EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (hφC2 : ∀ s y, ContDiff ℝ 2
      (fun ev : ℝ × EuclideanSpace ℝ (Fin (d - 1)) => φ s ev.1 y ev.2))
    (x : Phase d) (hxΩ : let q := WithLp.ofLp (Ψ x.q)
      (q.1, q.2) ∈ Ω)
    (hp : 0 < (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1)
    (hU : DifferentiableAt ℝ (cuspBarrierPotentialLift U) x)
    (hfLift : DifferentiableAt ℝ (cuspBarrierFProfileLift Ψ f) x)
    (hWLift : DifferentiableAt ℝ (cuspBarrierWProfileLift Ψ W) x)
    (hRLift : DifferentiableAt ℝ (cuspBarrierRProfileLift Ψ R) x)
    (hφLift : DifferentiableAt ℝ (cuspBarrierPhaseProfile Ψ f φ) x) :
    let q := WithLp.ofLp (Ψ x.q)
    let p := WithLp.ofLp (Ψ.linearIsometryEquiv x.p)
    let E := p.1 ^ 2 / 2 - f q.1
    let B : ℝ × Phase d → ℝ := fun z =>
      let qz := WithLp.ofLp (Ψ z.2.q)
      let pz := WithLp.ofLp (Ψ.linearIsometryEquiv z.2.p)
      φ qz.1 (pz.1 ^ 2 / 2 - f qz.1) qz.2 pz.2
    GKEK.generator U γ ε B (0, x) / p.1 =
      deriv (fun s => φ s E q.2 p.2) q.1 +
        (γ * (ε / p.1 - p.1) - deriv (fun s => R s q.2) q.1) *
          deriv (fun e => φ q.1 e q.2 p.2) E +
        γ * ε * p.1 * deriv (deriv (fun e => φ q.1 e q.2 p.2)) E +
        (1 / p.1) * cuspTransverseGenerator γ ε W R φ q.1 E q.2 p.2 := by
  let b := cuspBarrierBaseCoordinates Ψ x
  let s := b.1.1
  let y := b.1.2
  let p := b.2.1
  let v := b.2.2
  let E := p ^ 2 / 2 - f s
  let L := Ψ.linearIsometryEquiv
  let B : ℝ × Phase d → ℝ := fun z =>
    let qz := WithLp.ofLp (Ψ z.2.q)
    let pz := WithLp.ofLp (L z.2.p)
    φ qz.1 (pz.1 ^ 2 / 2 - f qz.1) qz.2 pz.2
  have hqcoord : Ψ x.q = WithLp.toLp 2 (s, y) := by
    change Ψ x.q = WithLp.toLp 2 (WithLp.ofLp (Ψ x.q))
    exact (WithLp.toLp_ofLp 2 (Ψ x.q)).symm
  have hpcoord : L x.p = WithLp.toLp 2 (p, v) := by
    change L x.p = WithLp.toLp 2 (WithLp.ofLp (L x.p))
    exact (WithLp.toLp_ofLp 2 (L x.p)).symm
  have hqcoordPair : Ψ x.ofLp.1 = WithLp.toLp 2 (s, y) := by
    change Ψ x.q = WithLp.toLp 2 (s, y)
    exact hqcoord
  have hpcoordPair : Ψ.linearIsometryEquiv x.ofLp.2 = WithLp.toLp 2 (p, v) := by
    change L x.p = WithLp.toLp 2 (p, v)
    exact hpcoord
  have hqdecode : WithLp.ofLp (Ψ x.q) = (s, y) := by
    have h := congrArg (WithLp.ofLp : Chart (d - 1) →
      ℝ × EuclideanSpace ℝ (Fin (d - 1))) hqcoord
    simpa using h
  have hqfst : (WithLp.ofLp (Ψ x.q)).1 = s := congrArg Prod.fst hqdecode
  have hqsnd : (WithLp.ofLp (Ψ x.q)).2 = y := congrArg Prod.snd hqdecode
  have hpdecode : WithLp.ofLp (L x.p) = (p, v) := by
    have h := congrArg (WithLp.ofLp : Chart (d - 1) →
      ℝ × EuclideanSpace ℝ (Fin (d - 1))) hpcoord
    simpa using h
  have hpfirst : (WithLp.ofLp (L x.p)).1 = p := congrArg Prod.fst hpdecode
  have hpsecond : (WithLp.ofLp (L x.p)).2 = v := congrArg Prod.snd hpdecode
  have hdiff := cuspBarrierPointwiseDifferentiability U Ψ f W R φ x
    hU hfLift hWLift hRLift hφLift (by simpa [b, p, cuspBarrierBaseCoordinates] using hp)
  rcases hdiff with ⟨hUq, hfs, hWy, hRpair, hOuter⟩
  have hz : (s, y) ∈ Ω := by simpa [s, y, b, cuspBarrierBaseCoordinates] using hxΩ
  have hUcoord : DifferentiableAt ℝ U (Ψ.symm (WithLp.toLp 2 (s, y))) := by
    have hqpoint : Ψ.symm (WithLp.toLp 2 (s, y)) = x.q := by
      rw [← hqcoord]
      exact Ψ.symm_apply_apply x.q
    simpa [hqpoint] using hUq
  have hforce := cuspBarrierChartPotentialGradient U Ψ Hstar f W R Ω hΩ s y
    hfs hWy hRpair hsplit hz hUcoord
  have hOuter' : DifferentiableAt ℝ (cuspBarrierOuterProfile φ) ((s, y), (E, v)) := by
    simpa [E, p, v, s, y, b] using hOuter
  have hqcal := cuspBarrierQSliceChartGradient f φ s E p y v rfl hfs hOuter'
  have hqdiff := cuspBarrierQSliceChartDifferentiableAt f φ s E p y v rfl hfs hOuter'
  let QChart : Chart (d - 1) → ℝ := fun c =>
    φ (WithLp.ofLp c).1 (p ^ 2 / 2 - f (WithLp.ofLp c).1) (WithLp.ofLp c).2 v
  have hqcal' : gradient QChart (WithLp.toLp 2 (s, y)) =
      WithLp.toLp 2
        (deriv (fun t => φ t E y v) s -
          deriv f s * deriv (fun e => φ s e y v) E,
         gradient (fun y' => φ s E y' v) y) := by
    simpa [QChart] using hqcal
  have hqdiff' : DifferentiableAt ℝ QChart (WithLp.toLp 2 (s, y)) := by
    simpa [QChart] using hqdiff
  have hqdiffAt : DifferentiableAt ℝ QChart (Ψ x.q) := by rw [hqcoord]; exact hqdiff'
  have hqTransport := gradient_comp_affineIsometryEquiv Ψ QChart x.q hqdiffAt
  have hqSlice : (fun q' : Pos d => B (0, Phase.mk q' x.p)) =
      fun q' => QChart (Ψ q') := by
    funext q'
    change φ (Ψ q').ofLp.1 ((L x.p).ofLp.1 ^ 2 / 2 - f (Ψ q').ofLp.1)
        (Ψ q').ofLp.2 (L x.p).ofLp.2 =
      φ (Ψ q').ofLp.1 (p ^ 2 / 2 - f (Ψ q').ofLp.1) (Ψ q').ofLp.2 v
    rw [hpfirst, hpsecond]
  have hgradQ : L (GKEK.gradQ B (0, x)) =
      WithLp.toLp 2
        (deriv (fun t => φ t E y v) s -
          deriv f s * deriv (fun e => φ s e y v) E,
         gradient (fun y' => φ s E y' v) y) := by
    have htransport : GKEK.gradQ B (0, x) =
        L.symm (gradient QChart (Ψ x.q)) := by
      change gradient (fun q' : Pos d => B (0, Phase.mk q' x.p)) x.q = _
      rw [hqSlice]
      exact hqTransport
    calc
      L (GKEK.gradQ B (0, x)) = gradient QChart (Ψ x.q) := by rw [htransport]; simp
      _ = _ := by rw [hqcoord]; exact hqcal'
  have hPcal := cuspBarrierMomentumChartCalculus f φ s E p y v rfl (hφC2 s y)
  let PChart : Chart (d - 1) → ℝ := fun c =>
    φ s ((WithLp.ofLp c).1 ^ 2 / 2 - f s) y (WithLp.ofLp c).2
  have hPcalC2 : ContDiff ℝ 2 PChart := by simpa [PChart] using hPcal.1
  have hPcalGrad : gradient PChart (WithLp.toLp 2 (p, v)) =
      WithLp.toLp 2 (p * deriv (fun e => φ s e y v) E,
        gradient (fun v' => φ s E y v') v) := by simpa [PChart] using hPcal.2.1
  have hPcalLap : Δ PChart (WithLp.toLp 2 (p, v)) =
      deriv (fun e => φ s e y v) E +
        p ^ 2 * deriv (deriv (fun e => φ s e y v)) E +
        ∑ i : Fin (d - 1),
          fderiv ℝ (fun v' => fderiv ℝ (fun v'' => φ s E y v'') v'
            (EuclideanSpace.single i 1)) v (EuclideanSpace.single i 1) := by
    simpa [PChart] using hPcal.2.2
  have hPChartdiff : DifferentiableAt ℝ PChart (L x.p) := by
    rw [hpcoord]
    exact hPcalC2.contDiffAt.differentiableAt (by norm_num)
  let A := L.toAffineIsometryEquiv
  have hAlinear : A.linearIsometryEquiv = L := L.toAffineIsometryEquiv_linearIsometryEquiv
  have hApoint : A x.p = L x.p := by rfl
  have hPTransport := gradient_comp_affineIsometryEquiv A PChart x.p
    (by simpa [hApoint] using hPChartdiff)
  have hPTransport' : gradient (fun p' => PChart (L p')) x.p =
      L.symm (gradient PChart (L x.p)) := by
    simpa [A, LinearIsometryEquiv.coe_toAffineIsometryEquiv, hAlinear, hApoint] using hPTransport
  have hPSlice : (fun p' : Pos d => B (0, Phase.mk x.q p')) =
      fun p' => PChart (L p') := by
    funext p'
    change φ (Ψ x.q).ofLp.1 ((L p').ofLp.1 ^ 2 / 2 - f (Ψ x.q).ofLp.1)
        (Ψ x.q).ofLp.2 (L p').ofLp.2 =
      φ s ((L p').ofLp.1 ^ 2 / 2 - f s) y (L p').ofLp.2
    rw [hqfst, hqsnd]
  have hgradP : L (GKEK.gradP B (0, x)) =
      WithLp.toLp 2 (p * deriv (fun e => φ s e y v) E,
        gradient (fun v' => φ s E y v') v) := by
    have htransport : GKEK.gradP B (0, x) =
        L.symm (gradient PChart (L x.p)) := by
      change gradient (fun p' : Pos d => B (0, Phase.mk x.q p')) x.p = _
      rw [hPSlice]
      exact hPTransport'
    calc
      L (GKEK.gradP B (0, x)) = gradient PChart (L x.p) := by rw [htransport]; simp
      _ = _ := by rw [hpcoord]; exact hPcalGrad
  have hLP : lapP B (0, x) =
      deriv (fun e => φ s e y v) E +
        p ^ 2 * deriv (deriv (fun e => φ s e y v)) E +
        ∑ i : Fin (d - 1),
          fderiv ℝ (fun v' => fderiv ℝ (fun v'' => φ s E y v'') v'
            (EuclideanSpace.single i 1)) v (EuclideanSpace.single i 1) := by
    change Δ (fun p' : Pos d => B (0, Phase.mk x.q p')) x.p = _
    rw [hPSlice, laplacian_comp_linearIsometryEquiv L PChart hPcalC2 x.p, hpcoord]
    exact hPcalLap
  let a := deriv (fun t => φ t E y v) s -
    deriv f s * deriv (fun e => φ s e y v) E
  let gy := gradient (fun y' => φ s E y' v) y
  let φE := deriv (fun e => φ s e y v) E
  let φEE := deriv (deriv (fun e => φ s e y v)) E
  let gv := gradient (fun v' => φ s E y v') v
  let Rs := deriv (fun t => R t y) s
  let Ry := gradient (fun y' => R s y') y
  have hqinner : inner ℝ x.p (GKEK.gradQ B (0, x)) = p * a + inner ℝ v gy := by
    have hi : inner ℝ x.p (GKEK.gradQ B (0, x)) =
        inner ℝ (L x.p) (L (GKEK.gradQ B (0, x))) := by
      simp
    rw [hgradQ, hpcoord, WithLp.prod_inner_apply] at hi
    calc
      inner ℝ x.p (GKEK.gradQ B (0, x)) = a * p + inner ℝ v gy := by
        simpa [a, gy] using hi
      _ = p * a + inner ℝ v gy := by ring
  have hforceplus : L (gradient U x.q + γ • x.p) =
      WithLp.toLp 2 (-deriv f s + Rs + γ * p,
        gradient W y + Ry + γ • v) := by
    have hqpoint : Ψ.symm (WithLp.toLp 2 (s, y)) = x.q := by
      rw [← hqcoord]
      exact Ψ.symm_apply_apply x.q
    have hforce' : L (gradient U x.q) =
        WithLp.toLp 2 (-deriv f s + Rs, gradient W y + Ry) := by
      rw [hqpoint] at hforce
      exact hforce
    rw [map_add, hforce', map_smul, hpcoord]
    apply WithLp.ofLp_injective
    simp [Rs, Ry, WithLp.ofLp_add, WithLp.ofLp_smul]
  have hforceinner : inner ℝ (gradient U x.q + γ • x.p) (GKEK.gradP B (0, x)) =
      (-deriv f s + Rs + γ * p) * (p * φE) +
        inner ℝ (gradient W y + Ry + γ • v) gv := by
    have hi : inner ℝ (gradient U x.q + γ • x.p) (GKEK.gradP B (0, x)) =
        inner ℝ (L (gradient U x.q + γ • x.p)) (L (GKEK.gradP B (0, x))) := by
      simpa using L.symm.inner_map_eq_flip
        (L (gradient U x.q + γ • x.p)) (GKEK.gradP B (0, x))
    rw [hforceplus, hgradP, WithLp.prod_inner_apply] at hi
    simpa [φE, gv, mul_comm] using hi
  change (inner ℝ x.p (GKEK.gradQ B (0, x)) -
      inner ℝ (gradient U x.q + γ • x.p) (GKEK.gradP B (0, x)) +
      γ * ε * lapP B (0, x)) / p = _
  rw [hqinner, hforceinner, hLP]
  unfold cuspTransverseGenerator
  simp only [Phase.q, Phase.p, hqcoordPair, hpcoordPair]
  have hp' : 0 < (L x.p).ofLp.1 := by exact hp
  have hppos : 0 < p := by rw [← hpfirst]; exact hp'
  field_simp [ne_of_gt hppos]
  dsimp [a, φE, φEE, gy, gv, E]
  have hE : p ^ 2 / 2 - f s = (p ^ 2 - 2 * f s) / 2 := by ring
  rw [hE]
  ring

/-- Proves equation (sh:eq:barrier-op) from the chart split, as computed. -/
theorem cuspBarrierOperatorIdentity {d : ℕ} (U : Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) (Hstar : ℝ) (f : ℝ → ℝ)
    (W : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (R : ℝ → EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) (hΩ : IsOpen Ω)
    (hf : LocallyLipschitz f) (hW : LocallyLipschitz W)
    (hR : LocallyLipschitz
      (fun z : ℝ × EuclideanSpace ℝ (Fin (d - 1)) => R z.1 z.2))
    (hsplit : ∀ z ∈ Ω,
      U (Ψ.symm (WithLp.toLp 2 z)) = Hstar - f z.1 + W z.2 + R z.1 z.2)
    (γ ε : ℝ) (_hγ : 0 < γ) (_hε : 0 < ε)
    (φ : ℝ → ℝ → EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (hφpos : LocallyLipschitz (fun z :
      ((ℝ × EuclideanSpace ℝ (Fin (d - 1))) ×
        (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) => φ z.1.1 z.2.1 z.1.2 z.2.2))
    (hφC2 : ∀ s y, ContDiff ℝ 2
      (fun ev : ℝ × EuclideanSpace ℝ (Fin (d - 1)) => φ s ev.1 y ev.2)) :
    ∀ᵐ x ∂(volume.restrict {x : Phase d |
      let q := WithLp.ofLp (Ψ x.q)
      let p := WithLp.ofLp (Ψ.linearIsometryEquiv x.p)
      (q.1, q.2) ∈ Ω ∧ 0 < p.1}),
      let q := WithLp.ofLp (Ψ x.q)
      let p := WithLp.ofLp (Ψ.linearIsometryEquiv x.p)
      let E := p.1 ^ 2 / 2 - f q.1
      GKEK.generator U γ ε (fun z : ℝ × Phase d =>
        let qz := WithLp.ofLp (Ψ z.2.q)
        let pz := WithLp.ofLp (Ψ.linearIsometryEquiv z.2.p)
        φ qz.1 (pz.1 ^ 2 / 2 - f qz.1) qz.2 pz.2) (0, x) / p.1 =
        deriv (fun s => φ s E q.2 p.2) q.1 +
          (γ * (ε / p.1 - p.1) - deriv (fun s => R s q.2) q.1) *
            deriv (fun e => φ q.1 e q.2 p.2) E +
          γ * ε * p.1 * deriv (deriv (fun e => φ q.1 e q.2 p.2)) E +
          (1 / p.1) * cuspTransverseGenerator γ ε W R φ q.1 E q.2 p.2 := by
  let S : Set (Phase d) := {x |
    let q := WithLp.ofLp (Ψ x.q)
    let p := WithLp.ofLp (Ψ.linearIsometryEquiv x.p)
    (q.1, q.2) ∈ Ω ∧ 0 < p.1}
  have hbase : Continuous (cuspBarrierBaseCoordinates Ψ) :=
    (cuspBarrierBaseCoordinates_locallyLipschitz Ψ).continuous
  have hqcont : Continuous (fun x : Phase d =>
      ((cuspBarrierBaseCoordinates Ψ x).1.1,
        (cuspBarrierBaseCoordinates Ψ x).1.2)) := by
    exact Continuous.prodMk (continuous_fst.comp (continuous_fst.comp hbase))
      (continuous_snd.comp (continuous_fst.comp hbase))
  have hpcont : Continuous (fun x : Phase d =>
      (cuspBarrierBaseCoordinates Ψ x).2.1) :=
    continuous_fst.comp (continuous_snd.comp hbase)
  have hSopen : IsOpen S := by
    change IsOpen ((fun x : Phase d =>
      ((cuspBarrierBaseCoordinates Ψ x).1.1,
        (cuspBarrierBaseCoordinates Ψ x).1.2)) ⁻¹' Ω ∩
      {x : Phase d | 0 < (cuspBarrierBaseCoordinates Ψ x).2.1})
    exact (hΩ.preimage hqcont).inter (isOpen_lt continuous_const hpcont)
  have hSmeas : MeasurableSet S := hSopen.measurableSet
  have hdiff := cuspBarrierProfiles_differentiable_ae U hUlip Ψ f hf W hW R hR φ hφpos
  rw [ae_restrict_iff' hSmeas]
  filter_upwards [hdiff] with x hdiffx hxS
  change (let q := WithLp.ofLp (Ψ x.q)
    let p := WithLp.ofLp (Ψ.linearIsometryEquiv x.p)
    (q.1, q.2) ∈ Ω ∧ 0 < p.1) at hxS
  rcases hdiffx with ⟨hUx, hfx, hWx, hRx, hφx⟩
  exact cuspBarrierOperatorIdentityAt U Ψ Hstar f W R Ω hΩ hsplit γ ε φ hφC2 x
    hxS.1 hxS.2 hUx hfx hWx hRx hφx

end GKEK.Internal.Cusp

end
