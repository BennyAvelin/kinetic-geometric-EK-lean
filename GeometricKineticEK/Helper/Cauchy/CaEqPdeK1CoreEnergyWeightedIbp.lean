/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqPdeK1CoreEnergyWeightIdentities

/-!
# Weighted integration by parts for the core energy

This module proves weighted antisymmetry of Hamiltonian transport and the
momentum Ornstein--Uhlenbeck integration-by-parts identity.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal Laplacian ContDiff

namespace GKEK.Internal.Cauchy

private theorem phaseTest_mul {d : ℕ} {a b : GKEK.Phase d → ℝ}
    (ha : GKEK.IsPhaseTest a) (hb : GKEK.IsPhaseTest b) :
    GKEK.IsPhaseTest (fun x => a x * b x) := by
  refine ⟨ha.1.mul hb.1, ?_⟩
  exact ha.2.mul_right

private theorem gibbsDensity_continuous {d : ℕ} (U : GKEK.Pos d → ℝ)
    (ε : ℝ) (hLip : LocallyLipschitz U) :
    Continuous (GKEK.gibbsDensity U ε) := by
  have hU : Continuous U := hLip.continuous
  have hUq : Continuous (fun x : GKEK.Phase d => U x.q) :=
    hU.comp (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d))
  have hp : Continuous (fun x : GKEK.Phase d => ‖x.p‖) :=
    continuous_norm.comp (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d))
  have hkin : Continuous (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) :=
    ((continuous_pow 2).comp hp).div_const 2
  have hham : Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2) :=
    hUq.add hkin
  have houter : Continuous (fun y : ℝ => Real.exp (-y / ε)) := by fun_prop
  change Continuous (fun x : GKEK.Phase d => Real.exp (-(U x.q + ‖x.p‖ ^ 2 / 2) / ε))
  exact houter.comp hham

private theorem integral_gibbs_eq_density {d : ℕ} (U : GKEK.Pos d → ℝ)
    (ε : ℝ) (hLip : LocallyLipschitz U) (f : GKEK.Phase d → ℝ) :
    (∫ x, f x ∂GKEK.gibbs U ε) =
      ∫ x, GKEK.gibbsDensity U ε x * f x ∂volume := by
  rw [GKEK.gibbs, integral_withDensity_eq_integral_toReal_smul]
  · apply integral_congr_ae
    filter_upwards with x
    have hρ : 0 ≤ GKEK.gibbsDensity U ε x := le_of_lt (Real.exp_pos _)
    change (ENNReal.ofReal (GKEK.gibbsDensity U ε x)).toReal * f x = _
    rw [ENNReal.toReal_ofReal hρ]
  · exact (gibbsDensity_continuous U ε hLip).measurable.ennreal_ofReal
  · filter_upwards with x
    exact ENNReal.ofReal_lt_top

private def phasePDirection {d : ℕ} (i : Fin d) : GKEK.Phase d :=
  GKEK.Phase.mk 0 (EuclideanSpace.single i 1)

private def phaseQDirection {d : ℕ} (i : Fin d) : GKEK.Phase d :=
  GKEK.Phase.mk (EuclideanSpace.single i 1) 0

private theorem phaseMomentumPartial_eq_lineDeriv {d : ℕ}
    (ψ : GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (i : Fin d) (x : GKEK.Phase d) :
    GKEK.phaseMomentumPartial ψ i x =
      lineDeriv ℝ ψ x (phasePDirection i) := by
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  let pslice : GKEK.Pos d → ℝ := fun p => ψ (GKEK.Phase.mk x.q p)
  have hp : ContDiff ℝ ∞ pslice := by
    let L : GKEK.Pos d →ₗ[ℝ] GKEK.Phase d :=
      (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).symm.toLinearMap.comp
        (LinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))
    let f : GKEK.Pos d → GKEK.Phase d := fun p => GKEK.Phase.mk x.q p
    have hmap (p : GKEK.Pos d) : f p = L p + f 0 := by
      change WithLp.toLp 2 (x.q, p) =
        WithLp.toLp 2 (0, p) + WithLp.toLp 2 (x.q, 0)
      rw [← WithLp.toLp_add]
      congr 1
      ext <;> simp
    let A : GKEK.Pos d →ᵃ[ℝ] GKEK.Phase d := AffineMap.mk' f L 0 (by
      intro p
      simpa using hmap p)
    have hcont : Continuous (A : GKEK.Pos d → GKEK.Phase d) :=
      A.continuous_of_finiteDimensional
    let Ac : GKEK.Pos d →ᴬ[ℝ] GKEK.Phase d := ⟨A, hcont⟩
    have hA : ContDiff ℝ ∞ (A : GKEK.Pos d → GKEK.Phase d) := Ac.contDiff
    simpa [Function.comp_def, A, f, pslice] using hψ.comp hA
  have hpd : DifferentiableAt ℝ pslice x.p :=
    (hp.differentiable (by norm_num)).differentiableAt
  have hphase : DifferentiableAt ℝ ψ x :=
    (hψ.differentiable (by norm_num)).differentiableAt
  have hcoord : HasDerivAt (fun t : ℝ => pslice (x.p + t • e))
      (fderiv ℝ pslice x.p e) 0 := by
    have hline : HasDerivAt (fun t : ℝ => x.p + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.p
    have hpd0 : HasFDerivAt pslice (fderiv ℝ pslice x.p)
        (x.p + (0 : ℝ) • e) := by simpa using hpd.hasFDerivAt
    simpa [Function.comp_def] using hpd0.comp_hasDerivAt 0 hline
  have hphaseLine : HasDerivAt (fun t : ℝ => ψ (x + t • phasePDirection i))
      (fderiv ℝ ψ x (phasePDirection i)) 0 :=
    hphase.hasFDerivAt.hasLineDerivAt (phasePDirection i)
  have hphaseCoord (t : ℝ) :
      GKEK.Phase.mk x.q (x.p + t • e) = x + t • phasePDirection i := by
    apply WithLp.ofLp_injective (p := (2 : ℝ≥0∞))
    apply Prod.ext <;>
      simp [phasePDirection, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
        WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hfun : (fun t : ℝ => pslice (x.p + t • e)) =
      (fun t => ψ (x + t • phasePDirection i)) := by
    funext t
    exact congrArg ψ (hphaseCoord t)
  rw [GKEK.phaseMomentumPartial]
  change fderiv ℝ pslice x.p e = lineDeriv ℝ ψ x (phasePDirection i)
  rw [lineDeriv, ← hfun]
  exact hcoord.deriv.symm

private theorem phaseMomentumPartial_isPhaseTest {d : ℕ}
    (ψ : GKEK.Phase d → ℝ) (hψ : GKEK.IsPhaseTest ψ) (i : Fin d) :
    GKEK.IsPhaseTest (GKEK.phaseMomentumPartial ψ i) := by
  let g : GKEK.Phase d → ℝ := fun x =>
    fderiv ℝ ψ x (phasePDirection i)
  have hcont : ContDiff ℝ ∞ g := by
    have hfd : ContDiff ℝ ∞ (fderiv ℝ ψ) := hψ.1.fderiv_right (by simp)
    change ContDiff ℝ ∞ (fun x => (fderiv ℝ ψ x) (phasePDirection i))
    exact hfd.clm_apply contDiff_const
  have hcompact : HasCompactSupport g :=
    HasCompactSupport.fderiv_apply ℝ hψ.2 (phasePDirection i)
  have heq : GKEK.phaseMomentumPartial ψ i = g := by
    funext x
    rw [phaseMomentumPartial_eq_lineDeriv ψ hψ.1 i x,
      (hψ.1.differentiable (by norm_num)).differentiableAt.lineDeriv_eq_fderiv]
  exact ⟨heq ▸ hcont, heq ▸ hcompact⟩

private theorem phasePSliceContDiff {d : ℕ} (ψ : GKEK.Phase d → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (q : GKEK.Pos d) :
    ContDiff ℝ ∞ (fun p : GKEK.Pos d => ψ (GKEK.Phase.mk q p)) := by
  let L : GKEK.Pos d →ₗ[ℝ] GKEK.Phase d :=
    (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).symm.toLinearMap.comp
      (LinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))
  let f : GKEK.Pos d → GKEK.Phase d := fun p => GKEK.Phase.mk q p
  have hmap (p : GKEK.Pos d) : f p = L p + f 0 := by
    change WithLp.toLp 2 (q, p) =
      WithLp.toLp 2 (0, p) + WithLp.toLp 2 (q, 0)
    rw [← WithLp.toLp_add]
    congr 1
    ext <;> simp
  let A : GKEK.Pos d →ᵃ[ℝ] GKEK.Phase d := AffineMap.mk' f L 0 (by
    intro p
    simpa using hmap p)
  have hcont : Continuous (A : GKEK.Pos d → GKEK.Phase d) :=
    A.continuous_of_finiteDimensional
  let Ac : GKEK.Pos d →ᴬ[ℝ] GKEK.Phase d := ⟨A, hcont⟩
  have hA : ContDiff ℝ ∞ (A : GKEK.Pos d → GKEK.Phase d) := Ac.contDiff
  simpa [Function.comp_def, A, f] using hψ.comp hA

private theorem phaseQSliceContDiff {d : ℕ} (ψ : GKEK.Phase d → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (p : GKEK.Pos d) :
    ContDiff ℝ ∞ (fun q : GKEK.Pos d => ψ (GKEK.Phase.mk q p)) := by
  let L : GKEK.Pos d →ₗ[ℝ] GKEK.Phase d :=
    (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).symm.toLinearMap.comp
      (LinearMap.inl ℝ (GKEK.Pos d) (GKEK.Pos d))
  let f : GKEK.Pos d → GKEK.Phase d := fun q => GKEK.Phase.mk q p
  have hmap (q : GKEK.Pos d) : f q = L q + f 0 := by
    change WithLp.toLp 2 (q, p) =
      WithLp.toLp 2 (q, 0) + WithLp.toLp 2 (0, p)
    rw [← WithLp.toLp_add]
    congr 1
    ext <;> simp
  let A : GKEK.Pos d →ᵃ[ℝ] GKEK.Phase d := AffineMap.mk' f L 0 (by
    intro q
    simpa using hmap q)
  have hcont : Continuous (A : GKEK.Pos d → GKEK.Phase d) :=
    A.continuous_of_finiteDimensional
  let Ac : GKEK.Pos d →ᴬ[ℝ] GKEK.Phase d := ⟨A, hcont⟩
  have hA : ContDiff ℝ ∞ (A : GKEK.Pos d → GKEK.Phase d) := Ac.contDiff
  simpa [Function.comp_def, A, f] using hψ.comp hA

private theorem gradQ_coord_eq_lineDeriv {d : ℕ} (ψ : GKEK.Phase d → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (i : Fin d) (x : GKEK.Phase d) :
    GKEK.gradQ (fun z => ψ z.2) (0, x) i =
      lineDeriv ℝ ψ x (phaseQDirection i) := by
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  let qslice : GKEK.Pos d → ℝ := fun q => ψ (GKEK.Phase.mk q x.p)
  have hq : ContDiff ℝ ∞ qslice := phaseQSliceContDiff ψ hψ x.p
  have hqd : DifferentiableAt ℝ qslice x.q :=
    (hq.differentiable (by norm_num)).differentiableAt
  have hphase : DifferentiableAt ℝ ψ x :=
    (hψ.differentiable (by norm_num)).differentiableAt
  have hcoord : HasDerivAt (fun t : ℝ => qslice (x.q + t • e))
      (fderiv ℝ qslice x.q e) 0 := by
    have hline : HasDerivAt (fun t : ℝ => x.q + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.q
    have hqd0 : HasFDerivAt qslice (fderiv ℝ qslice x.q)
        (x.q + (0 : ℝ) • e) := by simpa using hqd.hasFDerivAt
    simpa [Function.comp_def] using hqd0.comp_hasDerivAt 0 hline
  have hphaseLine : HasDerivAt (fun t : ℝ => ψ (x + t • phaseQDirection i))
      (fderiv ℝ ψ x (phaseQDirection i)) 0 :=
    hphase.hasFDerivAt.hasLineDerivAt (phaseQDirection i)
  have hphaseCoord (t : ℝ) :
      GKEK.Phase.mk (x.q + t • e) x.p = x + t • phaseQDirection i := by
    apply WithLp.ofLp_injective (p := (2 : ℝ≥0∞))
    apply Prod.ext <;>
      simp [phaseQDirection, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
        WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hfun : (fun t : ℝ => qslice (x.q + t • e)) =
      (fun t => ψ (x + t • phaseQDirection i)) := by
    funext t
    exact congrArg ψ (hphaseCoord t)
  change gradient qslice x.q i = lineDeriv ℝ ψ x (phaseQDirection i)
  rw [show gradient qslice x.q i = fderiv ℝ qslice x.q e by
    calc
      gradient qslice x.q i = inner ℝ (gradient qslice x.q) e := by
        rw [EuclideanSpace.inner_single_right]
        simp
      _ = fderiv ℝ qslice x.q e := inner_gradient_left]
  rw [lineDeriv, ← hfun]
  exact hcoord.deriv.symm

private theorem inner_gradient_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (f g : E → ℝ) (hf : ∀ x, DifferentiableAt ℝ f x)
    (hg : ∀ x, DifferentiableAt ℝ g x) (x v : E) :
    inner ℝ v (gradient (fun y => f y * g y) x) =
      f x * inner ℝ v (gradient g x) + g x * inner ℝ v (gradient f x) := by
  rw [real_inner_comm, inner_gradient_left, fderiv_fun_mul (hf x) (hg x)]
  simp only [add_apply]
  change f x * fderiv ℝ g x v + g x * fderiv ℝ f x v = _
  simp [inner_gradient_right]

private theorem hamiltonianTransport_mul {d : ℕ} (U : GKEK.Pos d → ℝ)
    (a b : GKEK.Phase d → ℝ) (ha : GKEK.IsPhaseTest a)
    (hb : GKEK.IsPhaseTest b) (x : GKEK.Phase d) :
    hamiltonianTransport U (fun z => a z.2 * b z.2) (0, x) =
      a x * hamiltonianTransport U (fun z => b z.2) (0, x) +
        b x * hamiltonianTransport U (fun z => a z.2) (0, x) := by
  have hqa : ContDiff ℝ ∞ (fun q : GKEK.Pos d => a (GKEK.Phase.mk q x.p)) :=
    phaseQSliceContDiff a ha.1 x.p
  have hqb : ContDiff ℝ ∞ (fun q : GKEK.Pos d => b (GKEK.Phase.mk q x.p)) :=
    phaseQSliceContDiff b hb.1 x.p
  have hpa : ContDiff ℝ ∞ (fun p : GKEK.Pos d => a (GKEK.Phase.mk x.q p)) :=
    phasePSliceContDiff a ha.1 x.q
  have hpb : ContDiff ℝ ∞ (fun p : GKEK.Pos d => b (GKEK.Phase.mk x.q p)) :=
    phasePSliceContDiff b hb.1 x.q
  have hqad (q : GKEK.Pos d) : DifferentiableAt ℝ
      (fun y => a (GKEK.Phase.mk y x.p)) q :=
    (hqa.differentiable (by norm_num)).differentiableAt
  have hqbd (q : GKEK.Pos d) : DifferentiableAt ℝ
      (fun y => b (GKEK.Phase.mk y x.p)) q :=
    (hqb.differentiable (by norm_num)).differentiableAt
  have hpad (p : GKEK.Pos d) : DifferentiableAt ℝ
      (fun y => a (GKEK.Phase.mk x.q y)) p :=
    (hpa.differentiable (by norm_num)).differentiableAt
  have hpbd (p : GKEK.Pos d) : DifferentiableAt ℝ
      (fun y => b (GKEK.Phase.mk x.q y)) p :=
    (hpb.differentiable (by norm_num)).differentiableAt
  unfold hamiltonianTransport
  change inner ℝ x.p (gradient (fun q => a (GKEK.Phase.mk q x.p) *
      b (GKEK.Phase.mk q x.p)) x.q) -
    inner ℝ (gradient U x.q) (gradient (fun p => a (GKEK.Phase.mk x.q p) *
      b (GKEK.Phase.mk x.q p)) x.p) = _
  rw [inner_gradient_mul _ _ hqad hqbd x.q x.p,
    inner_gradient_mul _ _ hpad hpbd x.p (gradient U x.q)]
  simp only [GKEK.gradQ, GKEK.gradP]
  have hx : GKEK.Phase.mk x.q x.p = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp 2 x
  rw [hx]
  ring

private theorem lapP_eq_sum_secondPhasePartial {d : ℕ}
    (ψ : GKEK.Phase d → ℝ) (hψ : GKEK.IsPhaseTest ψ) (x : GKEK.Phase d) :
    GKEK.lapP (fun z => ψ z.2) (0, x) =
      ∑ i : Fin d,
        GKEK.phaseMomentumPartial
          (fun y : GKEK.Phase d => GKEK.phaseMomentumPartial ψ i y) i x := by
  let f : GKEK.Pos d → ℝ := fun p => ψ (GKEK.Phase.mk x.q p)
  have hf : ContDiff ℝ ∞ f := phasePSliceContDiff ψ hψ.1 x.q
  rw [GKEK.lapP]
  change Laplacian.laplacian f x.p = _
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    f (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp only [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]
  apply Finset.sum_congr rfl
  intro i hi
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x.p :=
    (contDiff_infty_iff_fderiv.mp hf).2.differentiable (by simp) x.p
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  have happ := fderiv_clm_apply (c := fun y : GKEK.Pos d => fderiv ℝ f y)
    (u := fun _ : GKEK.Pos d => e) hfd (differentiableAt_const e)
  have heval := congrArg (fun L : GKEK.Pos d →L[ℝ] ℝ => L e) happ
  have hsecond :
      fderiv ℝ (fun y => fderiv ℝ f y e) x.p e =
        fderiv ℝ (fderiv ℝ f) x.p e e := by
    simpa using heval
  change (fderiv ℝ (fderiv ℝ f) x.p e) e = _
  rw [← hsecond]
  rfl

private theorem exists_norm_bound_on_compact {α β : Type*} [TopologicalSpace α]
    [T2Space α] [NormedAddCommGroup β] [NormedSpace ℝ β]
    {K : Set α} (hK : IsCompact K) (f : α → β)
    (hf : Continuous f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨R, hR⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : β)).mp (hK.image hf).isBounded
  refine ⟨max R 0, le_max_right _ _, ?_⟩
  intro x hx
  have hxf : f x ∈ Metric.closedBall (0 : β) R := hR ⟨x, hx, rfl⟩
  have hdist : dist (f x) 0 ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hxf
  simpa [dist_zero_right] using le_trans hdist (le_max_left R 0)

private theorem integrable_of_support_subset_compact_bound {α : Type*}
    [MeasurableSpace α] [TopologicalSpace α] [T2Space α] [OpensMeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasureOnCompacts μ]
    {K : Set α} (hK : IsCompact K) {f : α → ℝ}
    (hf : Measurable f) (hsupp : Function.support f ⊆ K)
    (C : ℝ) (hbound : ∀ x ∈ K, ‖f x‖ ≤ C) : Integrable f μ := by
  apply (integrableOn_iff_integrable_of_support_subset hsupp).mp
  refine IntegrableOn.of_bound hK.measure_lt_top hf.aestronglyMeasurable C ?_
  exact (ae_restrict_iff' hK.measurableSet).2
    (Filter.Eventually.of_forall fun x hx => hbound x hx)

private theorem phaseQ_lipschitz {d : ℕ} :
    LipschitzWith 1 (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change ‖(WithLp.ofLp x).1 - (WithLp.ofLp y).1‖ ≤ 1 * ‖x - y‖
  rw [one_mul, ← WithLp.ofLp_sub (p := (2 : ℝ≥0∞))]
  exact WithLp.norm_fst_le (p := (2 : ℝ≥0∞))
    (α := GKEK.Pos d) (β := GKEK.Pos d) (x - y)

private theorem gradient_norm_bound_on_compact {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hLip : LocallyLipschitz U)
    {K : Set (GKEK.Phase d)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖gradient U x.q‖ ≤ C := by
  let Q : Set (GKEK.Pos d) := GKEK.Phase.q '' K
  have hQcompact : IsCompact Q := hK.image (phaseQ_lipschitz (d := d)).continuous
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

private theorem measurable_gradient {d : ℕ} (U : GKEK.Pos d → ℝ) :
    Measurable (fun x : GKEK.Phase d => gradient U x.q) := by
  change Measurable (fun x : GKEK.Phase d =>
    (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm (fderiv ℝ U x.q))
  exact (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.continuous.measurable.comp
    ((measurable_fderiv ℝ U).comp
      (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).measurable)

private theorem gradQ_continuous {d : ℕ} (ψ : GKEK.Phase d → ℝ)
    (hψ : GKEK.IsPhaseTest ψ) :
    Continuous (fun x : GKEK.Phase d =>
      GKEK.gradQ (fun z => ψ z.2) (0, x)) := by
  have hc (i : Fin d) : Continuous (fun x : GKEK.Phase d =>
      GKEK.gradQ (fun z => ψ z.2) (0, x) i) := by
    have heq : (fun x : GKEK.Phase d =>
        GKEK.gradQ (fun z => ψ z.2) (0, x) i) =
        fun x => fderiv ℝ ψ x (phaseQDirection i) := by
      funext x
      rw [gradQ_coord_eq_lineDeriv ψ hψ.1 i x,
        (hψ.1.differentiable (by norm_num)).differentiableAt.lineDeriv_eq_fderiv]
    rw [heq]
    exact (hψ.1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hpi : Continuous (fun x : GKEK.Phase d =>
      fun i : Fin d => GKEK.gradQ (fun z => ψ z.2) (0, x) i) :=
    continuous_pi hc
  have heq : (fun x : GKEK.Phase d =>
      GKEK.gradQ (fun z => ψ z.2) (0, x)) =
      fun x => WithLp.toLp 2 (fun i : Fin d =>
        GKEK.gradQ (fun z => ψ z.2) (0, x) i) := by
    funext x
    apply WithLp.ofLp_injective
    rfl
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp hpi

private theorem gradP_coord_eq_fderiv {d : ℕ} (ψ : GKEK.Phase d → ℝ)
    (hψ : GKEK.IsPhaseTest ψ) (i : Fin d) (x : GKEK.Phase d) :
    GKEK.gradP (fun z => ψ z.2) (0, x) i =
      fderiv ℝ ψ x (phasePDirection i) := by
  change gradient (fun p : GKEK.Pos d => ψ (GKEK.Phase.mk x.q p)) x.p i = _
  calc
    gradient (fun p : GKEK.Pos d => ψ (GKEK.Phase.mk x.q p)) x.p i =
        inner ℝ (gradient (fun p : GKEK.Pos d => ψ (GKEK.Phase.mk x.q p)) x.p)
          (EuclideanSpace.single i 1) := by
          rw [EuclideanSpace.inner_single_right]
          simp
    _ = fderiv ℝ (fun p : GKEK.Pos d => ψ (GKEK.Phase.mk x.q p)) x.p
        (EuclideanSpace.single i 1) := inner_gradient_left
    _ = GKEK.phaseMomentumPartial ψ i x := rfl
    _ = lineDeriv ℝ ψ x (phasePDirection i) :=
      phaseMomentumPartial_eq_lineDeriv ψ hψ.1 i x
    _ = fderiv ℝ ψ x (phasePDirection i) :=
      (hψ.1.differentiable (by norm_num)).differentiableAt.lineDeriv_eq_fderiv

private theorem gradP_coord_eq_phaseMomentumPartial {d : ℕ}
    (ψ : GKEK.Phase d → ℝ) (hψ : GKEK.IsPhaseTest ψ) (i : Fin d)
    (x : GKEK.Phase d) :
    GKEK.gradP (fun z => ψ z.2) (0, x) i =
      GKEK.phaseMomentumPartial ψ i x := by
  rw [gradP_coord_eq_fderiv ψ hψ i x]
  exact
    ((hψ.1.differentiable (by norm_num)).differentiableAt.lineDeriv_eq_fderiv).symm.trans
      (phaseMomentumPartial_eq_lineDeriv ψ hψ.1 i x).symm

private theorem gradP_continuous {d : ℕ} (ψ : GKEK.Phase d → ℝ)
    (hψ : GKEK.IsPhaseTest ψ) :
    Continuous (fun x : GKEK.Phase d =>
      GKEK.gradP (fun z => ψ z.2) (0, x)) := by
  have hc (i : Fin d) : Continuous (fun x : GKEK.Phase d =>
      GKEK.gradP (fun z => ψ z.2) (0, x) i) := by
    have heq : (fun x : GKEK.Phase d =>
        GKEK.gradP (fun z => ψ z.2) (0, x) i) =
        fun x => fderiv ℝ ψ x (phasePDirection i) := by
      funext x
      exact gradP_coord_eq_fderiv ψ hψ i x
    rw [heq]
    exact (hψ.1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hpi : Continuous (fun x : GKEK.Phase d =>
      fun i : Fin d => GKEK.gradP (fun z => ψ z.2) (0, x) i) :=
    continuous_pi hc
  have heq : (fun x : GKEK.Phase d =>
      GKEK.gradP (fun z => ψ z.2) (0, x)) =
      fun x => WithLp.toLp 2 (fun i : Fin d =>
        GKEK.gradP (fun z => ψ z.2) (0, x) i) := by
    funext x
    apply WithLp.ofLp_injective
    rfl
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp hpi

private theorem integrable_gibbs_iff_density {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U)
    (f : GKEK.Phase d → ℝ) :
    Integrable f (GKEK.gibbs U ε) ↔
      Integrable (fun x => GKEK.gibbsDensity U ε x * f x) volume := by
  have hρmeas : Measurable (fun x : GKEK.Phase d =>
      ENNReal.ofReal (GKEK.gibbsDensity U ε x)) :=
    (gibbsDensity_continuous U ε hLip).measurable.ennreal_ofReal
  have hρtop : ∀ᵐ x ∂volume,
      ENNReal.ofReal (GKEK.gibbsDensity U ε x) < (⊤ : ℝ≥0∞) := by
    filter_upwards with x
    exact ENNReal.ofReal_lt_top
  change Integrable f
      (volume.withDensity fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)) ↔ _
  rw [integrable_withDensity_iff hρmeas hρtop]
  have heq : (fun x : GKEK.Phase d =>
      f x * (ENNReal.ofReal (GKEK.gibbsDensity U ε x)).toReal) =
      fun x => GKEK.gibbsDensity U ε x * f x := by
    funext x
    change f x * (ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))).toReal =
      Real.exp (-GKEK.ham U x / ε) * f x
    rw [ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _))]
    ring
  rw [heq]

private theorem hamiltonianTransport_measurable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ψ : GKEK.Phase d → ℝ)
    (hψ : GKEK.IsPhaseTest ψ) :
    Measurable (fun x : GKEK.Phase d =>
      hamiltonianTransport U (fun z => ψ z.2) (0, x)) := by
  have hp : Measurable (fun x : GKEK.Phase d => x.p) :=
    (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).measurable
  have hqg : Measurable (fun x : GKEK.Phase d =>
      GKEK.gradQ (fun z => ψ z.2) (0, x)) :=
    (gradQ_continuous ψ hψ).measurable
  have hpg : Measurable (fun x : GKEK.Phase d =>
      GKEK.gradP (fun z => ψ z.2) (0, x)) :=
    (gradP_continuous ψ hψ).measurable
  have hUg : Measurable (fun x : GKEK.Phase d => gradient U x.q) :=
    measurable_gradient U
  change Measurable (fun x : GKEK.Phase d =>
    inner ℝ x.p (GKEK.gradQ (fun z => ψ z.2) (0, x)) -
      inner ℝ (gradient U x.q) (GKEK.gradP (fun z => ψ z.2) (0, x)))
  exact (hp.inner hqg).sub (hUg.inner hpg)

private theorem integrable_hamiltonianTransport_pairing {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U)
    (a b : GKEK.Phase d → ℝ) (ha : GKEK.IsPhaseTest a)
    (hb : GKEK.IsPhaseTest b) :
    Integrable (fun x => a x * hamiltonianTransport U (fun z => b z.2) (0, x))
      (GKEK.gibbs U ε) := by
  let K : Set (GKEK.Phase d) := tsupport a
  have hK : IsCompact K := ha.2.isCompact
  let H : GKEK.Phase d → ℝ := fun x =>
    hamiltonianTransport U (fun z => b z.2) (0, x)
  let f : GKEK.Phase d → ℝ := fun x => a x * H x
  have hρcont : Continuous (GKEK.gibbsDensity U ε) :=
    gibbsDensity_continuous U ε hLip
  have haCont : Continuous a := ha.1.continuous
  have hPcont : Continuous (fun x : GKEK.Phase d => x.p) :=
    WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
  have hQgradcont : Continuous (fun x : GKEK.Phase d =>
      GKEK.gradQ (fun z => b z.2) (0, x)) := gradQ_continuous b hb
  have hPgradcont : Continuous (fun x : GKEK.Phase d =>
      GKEK.gradP (fun z => b z.2) (0, x)) := gradP_continuous b hb
  obtain ⟨Bρ, hBρ, hρB⟩ := exists_norm_bound_on_compact hK
    (GKEK.gibbsDensity U ε) hρcont
  obtain ⟨Ba, hBa, haB⟩ := exists_norm_bound_on_compact hK a haCont
  obtain ⟨Bp, hBp, hpB⟩ := exists_norm_bound_on_compact hK
    (fun x : GKEK.Phase d => x.p) hPcont
  obtain ⟨Bq, hBq, hqB⟩ := exists_norm_bound_on_compact hK
    (fun x => GKEK.gradQ (fun z => b z.2) (0, x)) hQgradcont
  obtain ⟨Bg, hBg, hgB⟩ := gradient_norm_bound_on_compact U hLip hK
  obtain ⟨Bpgrad, hBpgrad, hpgradB⟩ := exists_norm_bound_on_compact hK
    (fun x => GKEK.gradP (fun z => b z.2) (0, x)) hPgradcont
  have hHbound : ∀ x ∈ K, ‖H x‖ ≤ Bp * Bq + Bg * Bpgrad := by
    intro x hx
    change ‖inner ℝ x.p (GKEK.gradQ (fun z => b z.2) (0, x)) -
      inner ℝ (gradient U x.q) (GKEK.gradP (fun z => b z.2) (0, x))‖ ≤ _
    calc
      _ ≤ ‖inner ℝ x.p (GKEK.gradQ (fun z => b z.2) (0, x))‖ +
          ‖inner ℝ (gradient U x.q) (GKEK.gradP (fun z => b z.2) (0, x))‖ :=
        norm_sub_le _ _
      _ ≤ ‖x.p‖ * ‖GKEK.gradQ (fun z => b z.2) (0, x)‖ +
          ‖gradient U x.q‖ * ‖GKEK.gradP (fun z => b z.2) (0, x)‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ ≤ Bp * Bq + Bg * Bpgrad := by
        apply add_le_add
        · exact mul_le_mul (hpB x hx) (hqB x hx) (norm_nonneg _) hBp
        · exact mul_le_mul (hgB x hx) (hpgradB x hx) (norm_nonneg _) hBg
  have hHmeas : Measurable H := hamiltonianTransport_measurable U b hb
  have hfmeas : Measurable f := by
    change Measurable (fun x => a x * H x)
    exact haCont.measurable.mul hHmeas
  have hρfmeas : Measurable (fun x => GKEK.gibbsDensity U ε x * f x) :=
    hρcont.measurable.mul hfmeas
  have hsupp : Function.support (fun x => GKEK.gibbsDensity U ε x * f x) ⊆ K := by
    intro x hx
    by_contra hxK
    have hxT : x ∉ tsupport a := by simpa [K] using hxK
    have ha0 : a x = 0 := by
      have hxS : x ∉ Function.support a := fun h => hxT (subset_tsupport a h)
      exact not_ne_iff.mp (by simpa [Function.mem_support] using hxS)
    exact (Function.mem_support.mp hx) (by simp [f, H, ha0])
  have hbound : ∀ x ∈ K,
      ‖GKEK.gibbsDensity U ε x * f x‖ ≤ Bρ * (Ba * (Bp * Bq + Bg * Bpgrad)) := by
    intro x hx
    calc
      ‖GKEK.gibbsDensity U ε x * f x‖ =
          ‖GKEK.gibbsDensity U ε x‖ * (‖a x‖ * ‖H x‖) := by
            simp [f, norm_mul]
      _ ≤ Bρ * (Ba * (Bp * Bq + Bg * Bpgrad)) := by
        apply mul_le_mul (hρB x hx) ?_
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hBρ
        exact mul_le_mul (haB x hx) (hHbound x hx) (norm_nonneg _) hBa
  have hρfint : Integrable (fun x => GKEK.gibbsDensity U ε x * f x) volume :=
    integrable_of_support_subset_compact_bound hK hρfmeas hsupp
      (Bρ * (Ba * (Bp * Bq + Bg * Bpgrad))) hbound
  rw [integrable_gibbs_iff_density U ε hLip f]
  exact hρfint

private theorem phase_eq_zero_of_not_mem_tsupport {α : Type*}
    [TopologicalSpace α] {f : α → ℝ} {x : α}
    (hx : x ∉ tsupport f) : f x = 0 := by
  have hxSup : x ∉ Function.support f := fun h => hx (subset_tsupport f h)
  exact not_ne_iff.mp (by simpa [Function.mem_support] using hxSup)

private theorem integrable_gibbs_of_continuous_hasCompactSupport {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U)
    {f : GKEK.Phase d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    Integrable f (GKEK.gibbs U ε) := by
  let K : Set (GKEK.Phase d) := tsupport f
  have hK : IsCompact K := hfc.isCompact
  have hρfcont : Continuous (fun x => GKEK.gibbsDensity U ε x * f x) :=
    (gibbsDensity_continuous U ε hLip).mul hf
  obtain ⟨C, hC, hbound⟩ := exists_norm_bound_on_compact hK
    (fun x => GKEK.gibbsDensity U ε x * f x) hρfcont
  have hsupp : Function.support (fun x => GKEK.gibbsDensity U ε x * f x) ⊆ K := by
    intro x hx
    by_contra hxK
    exact (Function.mem_support.mp hx) (by simp [phase_eq_zero_of_not_mem_tsupport hxK])
  have hρfint : Integrable
      (fun x => GKEK.gibbsDensity U ε x * f x) volume :=
    integrable_of_support_subset_compact_bound hK hρfcont.measurable hsupp C hbound
  exact (integrable_gibbs_iff_density U ε hLip f).2 hρfint

private theorem phaseMomentumPartial_product {d : ℕ}
    (a b : GKEK.Phase d → ℝ) (ha : GKEK.IsPhaseTest a)
    (hb : GKEK.IsPhaseTest b) (i : Fin d) (x : GKEK.Phase d) :
    GKEK.phaseMomentumPartial (fun y => a y * GKEK.phaseMomentumPartial b i y) i x =
      GKEK.phaseMomentumPartial a i x * GKEK.phaseMomentumPartial b i x +
        a x * GKEK.phaseMomentumPartial
          (fun y => GKEK.phaseMomentumPartial b i y) i x := by
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  let A : GKEK.Pos d → ℝ := fun p => a (GKEK.Phase.mk x.q p)
  let B : GKEK.Pos d → ℝ := fun p => GKEK.phaseMomentumPartial b i
    (GKEK.Phase.mk x.q p)
  have hA : DifferentiableAt ℝ A x.p := by
    have hAsmooth := phasePSliceContDiff a ha.1 x.q
    exact (hAsmooth.differentiable (by norm_num)).differentiableAt
  have hB : DifferentiableAt ℝ B x.p := by
    have hBsmooth := phasePSliceContDiff (GKEK.phaseMomentumPartial b i)
      (phaseMomentumPartial_isPhaseTest b hb i).1 x.q
    exact (hBsmooth.differentiable (by norm_num)).differentiableAt
  change fderiv ℝ (fun p => A p * B p) x.p e = _
  rw [fderiv_fun_mul hA hB]
  have hx : GKEK.Phase.mk x.q x.p = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp 2 x
  simp only [A, B]
  rw [hx]
  simp [GKEK.phaseMomentumPartial, GKEK.Phase.mk, GKEK.Phase.q,
    GKEK.Phase.p, smul_eq_mul, e]
  ring

private theorem cauchyPotentialLocallyLipschitzOn_univ {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hLip : LocallyLipschitz U) :
    LocallyLipschitzOn
      (GKEK.projQ (Set.univ : Set (GKEK.Phase d))) U := by
  have hproj : GKEK.projQ (Set.univ : Set (GKEK.Phase d)) = Set.univ := by
    change GKEK.Phase.q '' (Set.univ : Set (GKEK.Phase d)) = Set.univ
    apply Set.eq_univ_iff_forall.mpr
    intro q
    refine ⟨GKEK.Phase.mk q 0, by simp, ?_⟩
    simp [GKEK.Phase.q, GKEK.Phase.mk]
  rw [hproj]
  exact hLip.locallyLipschitzOn

private theorem pdeK1CoreEnergyWeightedTransport {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (_hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (a b : GKEK.Phase d → ℝ)
    (ha : GKEK.IsPhaseTest a) (hb : GKEK.IsPhaseTest b) :
    ∫ x, a x * hamiltonianTransport U (fun z => b z.2) (0, x)
        ∂GKEK.gibbs U ε =
      -∫ x, b x * hamiltonianTransport U (fun z => a z.2) (0, x)
        ∂GKEK.gibbs U ε := by
  have hUloc := cauchyPotentialLocallyLipschitzOn_univ U hLip
  have hweight := pdeK1CoreEnergyWeightIdentities U ε hε Set.univ isOpen_univ hUloc
  let Hab : GKEK.Phase d → ℝ := fun x =>
    hamiltonianTransport U (fun z => a z.2 * b z.2) (0, x)
  let Ha : GKEK.Phase d → ℝ := fun x =>
    hamiltonianTransport U (fun z => a z.2) (0, x)
  let Hb : GKEK.Phase d → ℝ := fun x =>
    hamiltonianTransport U (fun z => b z.2) (0, x)
  have hab : GKEK.IsPhaseTest (fun x => a x * b x) := phaseTest_mul ha hb
  have hzero :
      ∫ x, GKEK.gibbsDensity U ε x * Hab x ∂volume = 0 := by
    simpa [Hab] using hweight.2.2 (fun x => a x * b x) hab
      (by intro x hx; trivial)
  have haInt : Integrable (fun x => a x * Hb x) (GKEK.gibbs U ε) := by
    simpa [Hb] using integrable_hamiltonianTransport_pairing U ε hLip a b ha hb
  have hbInt : Integrable (fun x => b x * Ha x) (GKEK.gibbs U ε) := by
    simpa [Ha] using integrable_hamiltonianTransport_pairing U ε hLip b a hb ha
  have haρInt : Integrable (fun x => GKEK.gibbsDensity U ε x * (a x * Hb x)) volume :=
    (integrable_gibbs_iff_density U ε hLip (fun x => a x * Hb x)).1 haInt
  have hbρInt : Integrable (fun x => GKEK.gibbsDensity U ε x * (b x * Ha x)) volume :=
    (integrable_gibbs_iff_density U ε hLip (fun x => b x * Ha x)).1 hbInt
  have hsplit :
      ∫ x, GKEK.gibbsDensity U ε x * Hab x ∂volume =
        ∫ x, GKEK.gibbsDensity U ε x * (a x * Hb x + b x * Ha x) ∂volume := by
    apply integral_congr_ae
    filter_upwards with x
    change GKEK.gibbsDensity U ε x *
        hamiltonianTransport U (fun z => a z.2 * b z.2) (0, x) = _
    rw [hamiltonianTransport_mul U a b ha hb x]
  have hsum :
      (∫ x, GKEK.gibbsDensity U ε x * (a x * Hb x) ∂volume) +
        ∫ x, GKEK.gibbsDensity U ε x * (b x * Ha x) ∂volume = 0 := by
    calc
      _ = ∫ x, GKEK.gibbsDensity U ε x * (a x * Hb x + b x * Ha x) ∂volume := by
        rw [← integral_add haρInt hbρInt]
        apply integral_congr_ae
        filter_upwards with x
        ring
      _ = ∫ x, GKEK.gibbsDensity U ε x * Hab x ∂volume := hsplit.symm
      _ = 0 := hzero
  rw [integral_gibbs_eq_density U ε hLip (fun x => a x * Hb x),
    integral_gibbs_eq_density U ε hLip (fun x => b x * Ha x)]
  linarith

private theorem pdeK1CoreEnergyWeightedMomentum {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (a b : GKEK.Phase d → ℝ)
    (ha : GKEK.IsPhaseTest a) (hb : GKEK.IsPhaseTest b) :
    (∫ x, a x * (γ * ε * GKEK.lapP (fun z => b z.2) (0, x) -
        γ * inner ℝ x.p (GKEK.gradP (fun z => b z.2) (0, x)))
          ∂GKEK.gibbs U ε) =
      -γ * ε * ∫ x, inner ℝ (GKEK.gradP (fun z => a z.2) (0, x))
        (GKEK.gradP (fun z => b z.2) (0, x)) ∂GKEK.gibbs U ε := by
  have hUloc := cauchyPotentialLocallyLipschitzOn_univ U hLip
  have hweight := pdeK1CoreEnergyWeightIdentities U ε hε Set.univ isOpen_univ hUloc
  let Ai : Fin d → GKEK.Phase d → ℝ := fun i x => GKEK.phaseMomentumPartial a i x
  let Bi : Fin d → GKEK.Phase d → ℝ := fun i x => GKEK.phaseMomentumPartial b i x
  let Bii : Fin d → GKEK.Phase d → ℝ := fun i x =>
    GKEK.phaseMomentumPartial (fun y => GKEK.phaseMomentumPartial b i y) i x
  let Psi : Fin d → GKEK.Phase d → ℝ := fun i x => a x * Bi i x
  let Ei : Fin d → GKEK.Phase d → ℝ := fun i x =>
    a x * (γ * ε * Bii i x - γ * x.p i * Bi i x)
  have hAi (i : Fin d) : GKEK.IsPhaseTest (Ai i) :=
    phaseMomentumPartial_isPhaseTest a ha i
  have hBi (i : Fin d) : GKEK.IsPhaseTest (Bi i) :=
    phaseMomentumPartial_isPhaseTest b hb i
  have hBii (i : Fin d) : GKEK.IsPhaseTest (Bii i) :=
    phaseMomentumPartial_isPhaseTest (Bi i) (hBi i) i
  have hPsi (i : Fin d) : GKEK.IsPhaseTest (Psi i) :=
    phaseTest_mul ha (hBi i)
  have hPsiDeriv (i : Fin d) : GKEK.IsPhaseTest
      (GKEK.phaseMomentumPartial (Psi i) i) :=
    phaseMomentumPartial_isPhaseTest (Psi i) (hPsi i) i
  have hAiBiInt (i : Fin d) : Integrable (fun x => Ai i x * Bi i x)
      (GKEK.gibbs U ε) :=
    integrable_gibbs_of_continuous_hasCompactSupport U ε hLip
      ((hAi i).1.continuous.mul (hBi i).1.continuous) ((hAi i).2.mul_right)
  have hABiiInt (i : Fin d) : Integrable (fun x => a x * Bii i x)
      (GKEK.gibbs U ε) :=
    integrable_gibbs_of_continuous_hasCompactSupport U ε hLip
      (ha.1.continuous.mul (hBii i).1.continuous) ha.2.mul_right
  have hpCoordCont (i : Fin d) : Continuous (fun x : GKEK.Phase d => x.p i) := by
    have hPosEval : Continuous (fun p : GKEK.Pos d => p.ofLp i) :=
      PiLp.continuous_apply (p := (2 : ℝ≥0∞))
        (β := fun _ : Fin d => ℝ) i
    exact hPosEval.comp (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d))
  have hPsiPInt (i : Fin d) : Integrable (fun x => Psi i x * x.p i)
      (GKEK.gibbs U ε) :=
    integrable_gibbs_of_continuous_hasCompactSupport U ε hLip
      ((hPsi i).1.continuous.mul (hpCoordCont i)) ((hPsi i).2.mul_right)
  have hAiPBiInt (i : Fin d) : Integrable (fun x => a x * (x.p i * Bi i x))
      (GKEK.gibbs U ε) :=
    integrable_gibbs_of_continuous_hasCompactSupport U ε hLip
      (ha.1.continuous.mul ((hpCoordCont i).mul (hBi i).1.continuous))
      (ha.2.mul_right)
  have hEiInt (i : Fin d) : Integrable (Ei i) (GKEK.gibbs U ε) := by
    apply integrable_gibbs_of_continuous_hasCompactSupport U ε hLip
    · exact ha.1.continuous.mul
        (((continuous_const.mul (hBii i).1.continuous).sub
          ((continuous_const.mul (hpCoordCont i)).mul (hBi i).1.continuous)))
    · exact ha.2.mul_right
  have hcoordEnergy (i : Fin d) :
      ε * (∫ x, Ai i x * Bi i x ∂GKEK.gibbs U ε +
        ∫ x, a x * Bii i x ∂GKEK.gibbs U ε) =
        ∫ x, a x * Bi i x * x.p i ∂GKEK.gibbs U ε := by
    have hweightIbp := hweight.2.1 i (Psi i) (hPsi i)
      (by intro x hx; trivial)
    have hIbpGibbs :
        ∫ x, GKEK.phaseMomentumPartial (Psi i) i x ∂GKEK.gibbs U ε =
          ∫ x, Psi i x * x.p i / ε ∂GKEK.gibbs U ε := by
      calc
        _ = ∫ x, GKEK.gibbsDensity U ε x *
            GKEK.phaseMomentumPartial (Psi i) i x ∂volume :=
              integral_gibbs_eq_density U ε hLip
                (GKEK.phaseMomentumPartial (Psi i) i)
        _ = ∫ x, Psi i x * GKEK.gibbsDensity U ε x * x.p i / ε ∂volume := by
          simpa using hweightIbp
        _ = ∫ x, GKEK.gibbsDensity U ε x * (Psi i x * x.p i / ε) ∂volume := by
          apply integral_congr_ae
          filter_upwards with x
          ring
        _ = ∫ x, Psi i x * x.p i / ε ∂GKEK.gibbs U ε :=
          (integral_gibbs_eq_density U ε hLip (fun x => Psi i x * x.p i / ε)).symm
    have hderivSplit :
        ∫ x, GKEK.phaseMomentumPartial (Psi i) i x ∂GKEK.gibbs U ε =
          ∫ x, Ai i x * Bi i x ∂GKEK.gibbs U ε +
            ∫ x, a x * Bii i x ∂GKEK.gibbs U ε := by
      calc
        _ = ∫ x, Ai i x * Bi i x + a x * Bii i x ∂GKEK.gibbs U ε := by
          apply integral_congr_ae
          filter_upwards with x
          simpa [Psi, Ai, Bi, Bii] using phaseMomentumPartial_product a b ha hb i x
        _ = _ := integral_add (hAiBiInt i) (hABiiInt i)
    have hquot :
        ∫ x, Psi i x * x.p i / ε ∂GKEK.gibbs U ε =
          (1 / ε) * ∫ x, Psi i x * x.p i ∂GKEK.gibbs U ε := by
      calc
        _ = ∫ x, (1 / ε) * (Psi i x * x.p i) ∂GKEK.gibbs U ε := by
          apply integral_congr_ae
          filter_upwards with x
          ring
        _ = _ := integral_const_mul (1 / ε) (fun x => Psi i x * x.p i)
    calc
      _ = ε * ∫ x, GKEK.phaseMomentumPartial (Psi i) i x ∂GKEK.gibbs U ε := by
        rw [← hderivSplit]
      _ = ε * ∫ x, Psi i x * x.p i / ε ∂GKEK.gibbs U ε := by
        rw [hIbpGibbs]
      _ = ∫ x, a x * Bi i x * x.p i ∂GKEK.gibbs U ε := by
        rw [hquot]
        dsimp [Psi]
        rw [show (fun x => a x * Bi i x * x.p i) =
          fun x => Psi i x * x.p i by rfl]
        field_simp [hε.ne']
  have hcoordFinal (i : Fin d) :
      γ * ε * ∫ x, a x * Bii i x ∂GKEK.gibbs U ε -
        γ * ∫ x, a x * (x.p i * Bi i x) ∂GKEK.gibbs U ε =
      -γ * ε * ∫ x, Ai i x * Bi i x ∂GKEK.gibbs U ε := by
    have hcomm :
        ∫ x, a x * Bi i x * x.p i ∂GKEK.gibbs U ε =
          ∫ x, a x * (x.p i * Bi i x) ∂GKEK.gibbs U ε := by
      apply integral_congr_ae
      filter_upwards with x
      ring
    have hcoordEnergy' := hcoordEnergy i
    rw [hcomm] at hcoordEnergy'
    nlinarith [hcoordEnergy']
  have hEi (i : Fin d) :
      ∫ x, Ei i x ∂GKEK.gibbs U ε =
        -γ * ε * ∫ x, Ai i x * Bi i x ∂GKEK.gibbs U ε := by
    have hpoint (x : GKEK.Phase d) :
        Ei i x = γ * ε * (a x * Bii i x) - γ * (a x * (x.p i * Bi i x)) := by
      simp [Ei]
      ring
    calc
      _ = ∫ x, γ * ε * (a x * Bii i x) -
          γ * (a x * (x.p i * Bi i x)) ∂GKEK.gibbs U ε := by
        apply integral_congr_ae
        filter_upwards with x
        exact hpoint x
      _ = γ * ε * ∫ x, a x * Bii i x ∂GKEK.gibbs U ε -
          γ * ∫ x, a x * (x.p i * Bi i x) ∂GKEK.gibbs U ε := by
        rw [integral_sub ((hABiiInt i).const_mul (γ * ε))
          ((hAiPBiInt i).const_mul γ), integral_const_mul, integral_const_mul]
      _ = _ := hcoordFinal i
  have hLpoint (x : GKEK.Phase d) :
      a x * (γ * ε * GKEK.lapP (fun z => b z.2) (0, x) -
        γ * inner ℝ x.p (GKEK.gradP (fun z => b z.2) (0, x))) =
          ∑ i : Fin d, Ei i x := by
    rw [lapP_eq_sum_secondPhasePartial b hb x]
    have hpInner : inner ℝ x.p (GKEK.gradP (fun z => b z.2) (0, x)) =
        ∑ i : Fin d, x.p i * Bi i x := by
      simp only [PiLp.inner_apply, RCLike.inner_apply]
      apply Finset.sum_congr rfl
      intro i hi
      rw [gradP_coord_eq_phaseMomentumPartial b hb i x]
      simp [Bi, mul_comm]
    rw [hpInner]
    simp_rw [Ei, mul_sub]
    ring_nf
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hAiBiSumInt : ∀ i ∈ Finset.univ,
      Integrable (fun x => Ai i x * Bi i x) (GKEK.gibbs U ε) := by
    intro i hi
    exact hAiBiInt i
  have hEiSumInt : ∀ i ∈ Finset.univ, Integrable (Ei i) (GKEK.gibbs U ε) := by
    intro i hi
    exact hEiInt i
  have hgradInner :
      ∫ x, inner ℝ (GKEK.gradP (fun z => a z.2) (0, x))
        (GKEK.gradP (fun z => b z.2) (0, x)) ∂GKEK.gibbs U ε =
        ∑ i : Fin d, ∫ x, Ai i x * Bi i x ∂GKEK.gibbs U ε := by
    calc
      _ = ∫ x, ∑ i : Fin d, Ai i x * Bi i x ∂GKEK.gibbs U ε := by
        apply integral_congr_ae
        filter_upwards with x
        simp only [PiLp.inner_apply, RCLike.inner_apply]
        apply Finset.sum_congr rfl
        intro i hi
        rw [gradP_coord_eq_phaseMomentumPartial a ha i x,
          gradP_coord_eq_phaseMomentumPartial b hb i x]
        simp [Ai, Bi, mul_comm]
      _ = _ := integral_finsetSum Finset.univ hAiBiSumInt
  have hEsum :
      ∑ i : Fin d, ∫ x, Ei i x ∂GKEK.gibbs U ε =
        -γ * ε * ∑ i : Fin d, ∫ x, Ai i x * Bi i x ∂GKEK.gibbs U ε := by
    calc
      _ = ∑ i : Fin d,
          (-γ * ε * ∫ x, Ai i x * Bi i x ∂GKEK.gibbs U ε) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hEi i
      _ = _ := by rw [← Finset.mul_sum]
  calc
    _ = ∫ x, ∑ i : Fin d, Ei i x ∂GKEK.gibbs U ε := by
      apply integral_congr_ae
      filter_upwards with x
      exact hLpoint x
    _ = ∑ i : Fin d, ∫ x, Ei i x ∂GKEK.gibbs U ε :=
      integral_finsetSum Finset.univ hEiSumInt
    _ = -γ * ε * ∫ x, inner ℝ (GKEK.gradP (fun z => a z.2) (0, x))
        (GKEK.gradP (fun z => b z.2) (0, x)) ∂GKEK.gibbs U ε := by
      rw [hEsum, ← hgradInner]

/-- Weighted transport antisymmetry and momentum Ornstein--Uhlenbeck integration by parts, the
weighted integration-by-parts step in the proof of equation (ca:eq:pde-k1-core-energy). -/
theorem pdeK1CoreEnergyWeightedIbp {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (a b : GKEK.Phase d → ℝ)
    (ha : GKEK.IsPhaseTest a) (hb : GKEK.IsPhaseTest b) :
    (∫ x, a x * hamiltonianTransport U (fun z => b z.2) (0, x)
        ∂GKEK.gibbs U ε =
      -∫ x, b x * hamiltonianTransport U (fun z => a z.2) (0, x)
        ∂GKEK.gibbs U ε) ∧
    (∫ x, a x * (γ * ε * GKEK.lapP (fun z => b z.2) (0, x) -
        γ * inner ℝ x.p (GKEK.gradP (fun z => b z.2) (0, x)))
          ∂GKEK.gibbs U ε =
      -γ * ε * ∫ x, inner ℝ (GKEK.gradP (fun z => a z.2) (0, x))
        (GKEK.gradP (fun z => b z.2) (0, x)) ∂GKEK.gibbs U ε) := by
  exact ⟨pdeK1CoreEnergyWeightedTransport U γ ε hγ hε hLip a b ha hb,
    pdeK1CoreEnergyWeightedMomentum U γ ε hγ hε hLip a b ha hb⟩

end GKEK.Internal.Cauchy

end

