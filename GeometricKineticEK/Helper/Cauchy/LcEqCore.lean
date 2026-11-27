/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqPdeK1CoreEnergy

/-!
# Adjoint core energy identity for Lions' test space
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Laplacian ContDiff

namespace GKEK.Internal.Cauchy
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

private theorem lapP_continuous_of_phaseTest {d : ℕ} (a : GKEK.Phase d → ℝ)
    (ha : GKEK.IsPhaseTest a) :
    Continuous (fun x : GKEK.Phase d => GKEK.lapP (fun z => a z.2) (0, x)) := by
  have hFirst (i : Fin d) : GKEK.IsPhaseTest (GKEK.phaseMomentumPartial a i) :=
    phaseMomentumPartial_isPhaseTest a ha i
  have hSecond (i : Fin d) : GKEK.IsPhaseTest
      (GKEK.phaseMomentumPartial (fun y => GKEK.phaseMomentumPartial a i y) i) :=
    phaseMomentumPartial_isPhaseTest (GKEK.phaseMomentumPartial a i) (hFirst i) i
  have hsum : Continuous (fun x : GKEK.Phase d =>
      ∑ i : Fin d, GKEK.phaseMomentumPartial
        (fun y => GKEK.phaseMomentumPartial a i y) i x) := by
    apply continuous_finsetSum
    intro i hi
    exact (hSecond i).1.continuous
  have hEq : (fun x : GKEK.Phase d => GKEK.lapP (fun z => a z.2) (0, x)) =
      fun x => ∑ i : Fin d, GKEK.phaseMomentumPartial
        (fun y => GKEK.phaseMomentumPartial a i y) i x := by
    funext x
    exact lapP_eq_sum_secondPhasePartial a ha x
  rw [hEq]
  exact hsum

/-! The two weighted integration-by-parts identities provide the kinetic energy. -/


private theorem lionsCoreSliceIsPhaseTest {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (t : ℝ) : GKEK.IsPhaseTest (fun x => φ (t, x)) := by
  refine ⟨?_, ?_⟩
  · change ContDiff ℝ ∞ (φ ∘ fun x : GKEK.Phase d => (t, x))
    exact hφ.1.comp (contDiff_const.prodMk contDiff_id)
  · apply HasCompactSupport.of_support_subset_isCompact
      (hφ.2.image continuous_snd)
    intro x hx
    have hxφ : φ (t, x) ≠ 0 := by
      simpa [Function.mem_support] using hx
    exact ⟨(t, x), subset_tsupport φ (by simpa [Function.mem_support] using hxφ), rfl⟩

/-- The adjoint core energy identity for the adjoint core energy. It follows by applying the
weighted transport and momentum integration-by-parts identities to each spatial slice. -/
theorem lionsCoreEnergy {d : ℕ} (U : Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (φ : ℝ × Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) :
    ∀ t, ∫ x, φ (t, x) * (-GKEK.adjOp U γ ε φ (t, x))
      ∂GKEK.gibbs U ε =
      γ * ε * ∫ x, ‖GKEK.gradP φ (t, x)‖ ^ 2 ∂GKEK.gibbs U ε := by
  intro t
  let a : Phase d → ℝ := fun x => φ (t, x)
  have ha : GKEK.IsPhaseTest a := by
    simpa [a] using lionsCoreSliceIsPhaseTest φ hφ t
  let H : Phase d → ℝ := fun x =>
    hamiltonianTransport U (fun z => a z.2) (0, x)
  let M : Phase d → ℝ := fun x =>
    a x * (γ * ε * GKEK.lapP (fun z => a z.2) (0, x) -
      γ * inner ℝ x.p (GKEK.gradP (fun z => a z.2) (0, x)))
  have hgradP : Continuous (fun x : Phase d =>
      GKEK.gradP (fun z => a z.2) (0, x)) := gradP_continuous a ha
  have hlapP : Continuous (fun x : Phase d =>
      GKEK.lapP (fun z => a z.2) (0, x)) := lapP_continuous_of_phaseTest a ha
  have hp : Continuous (fun x : Phase d => x.p) :=
    WithLp.continuous_snd 2 (Pos d) (Pos d)
  have hMcont : Continuous M := by
    dsimp [M]
    have hinner : Continuous (fun x : Phase d =>
        inner ℝ x.p (GKEK.gradP (fun z => a z.2) (0, x))) := hp.inner hgradP
    have hmomentum : Continuous (fun x : Phase d =>
        γ * ε * GKEK.lapP (fun z => a z.2) (0, x) -
          γ * inner ℝ x.p (GKEK.gradP (fun z => a z.2) (0, x))) := by
      exact (continuous_const.mul hlapP).sub (continuous_const.mul hinner)
    exact ha.1.continuous.mul hmomentum
  have hMcompact : HasCompactSupport M := by
    exact ha.2.mul_right
  have hMIntegrable : Integrable M (GKEK.gibbs U ε) :=
    integrable_gibbs_of_continuous_hasCompactSupport U ε hLip hMcont hMcompact
  have hHIntegrable : Integrable (fun x => a x * H x) (GKEK.gibbs U ε) := by
    simpa [H] using integrable_hamiltonianTransport_pairing U ε hLip a a ha ha
  have hibp := GKEK.Internal.Cauchy.pdeK1CoreEnergyWeightedIbp
    U γ ε hγ hε hLip a a ha ha
  have hHzero : ∫ x, a x * H x ∂GKEK.gibbs U ε = 0 := by
    have h := hibp.1
    linarith
  have hcore := GKEK.Internal.Cauchy.pdeK1CoreEnergy
    U γ ε hγ hε hLip a ha
  have hgradQSlice (x : Phase d) :
      GKEK.gradQ φ (t, x) = GKEK.gradQ (fun z => a z.2) (0, x) := by
    rfl
  have hgradPSlice (x : Phase d) :
      GKEK.gradP φ (t, x) = GKEK.gradP (fun z => a z.2) (0, x) := by
    rfl
  have hlapPSlice (x : Phase d) :
      GKEK.lapP φ (t, x) = GKEK.lapP (fun z => a z.2) (0, x) := by
    rfl
  have hdecomp (x : Phase d) :
      a x * (-GKEK.adjOp U γ ε φ (t, x)) = a x * H x - M x := by
    simp only [GKEK.adjOp, H, M, hamiltonianTransport,
      hgradQSlice, hgradPSlice, hlapPSlice, inner_sub_left, inner_smul_left,
      starRingEnd_apply, star_trivial]
    ring
  have hgenDecomp (x : Phase d) :
      a x * (-GKEK.generator U γ ε (fun z => a z.2) (0, x)) =
        -(a x * H x) - M x := by
    simp only [GKEK.generator, H, M, hamiltonianTransport,
      inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]
    ring
  have hgenIntegrable : Integrable
      (fun x => a x * (-GKEK.generator U γ ε (fun z => a z.2) (0, x)))
      (GKEK.gibbs U ε) := by
    convert hHIntegrable.neg.sub hMIntegrable using 1
    funext x
    exact hgenDecomp x
  have htwoHIntegrable : Integrable (fun x => 2 * (a x * H x))
      (GKEK.gibbs U ε) := hHIntegrable.const_mul 2
  have hcompare (x : Phase d) :
      a x * (-GKEK.adjOp U γ ε φ (t, x)) =
        a x * (-GKEK.generator U γ ε (fun z => a z.2) (0, x)) +
          2 * (a x * H x) := by
    rw [hdecomp x, hgenDecomp x]
    ring
  calc
    ∫ x, φ (t, x) * (-GKEK.adjOp U γ ε φ (t, x)) ∂GKEK.gibbs U ε =
        ∫ x, (a x * (-GKEK.generator U γ ε (fun z => a z.2) (0, x)) +
          2 * (a x * H x)) ∂GKEK.gibbs U ε := by
      apply integral_congr_ae
      filter_upwards with x
      simpa [a] using hcompare x
    _ = (∫ x, a x * (-GKEK.generator U γ ε (fun z => a z.2) (0, x))
          ∂GKEK.gibbs U ε) + ∫ x, 2 * (a x * H x) ∂GKEK.gibbs U ε :=
        integral_add hgenIntegrable htwoHIntegrable
    _ = γ * ε * ∫ x, ‖GKEK.gradP (fun z => a z.2) (0, x)‖ ^ 2
        ∂GKEK.gibbs U ε := by
      rw [hcore, integral_const_mul, hHzero]
      ring
    _ = γ * ε * ∫ x, ‖GKEK.gradP φ (t, x)‖ ^ 2 ∂GKEK.gibbs U ε := by
      congr 1

end GKEK.Internal.Cauchy

end
