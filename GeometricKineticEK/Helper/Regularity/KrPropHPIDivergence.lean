/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrPropHPIDivergence.ParameterMonotonicity
public import GeometricKineticEK.Helper.Regularity.KrPropHPIDivergence.TimeMixture
public import GeometricKineticEK.Helper.Regularity.KrPropHPIDivergence.RealBoxCoordinates
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.TietzeExtension
public import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Divergence estimate in the kinetic Poincaré inequality -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace GKEK.Internal.Regularity

noncomputable section

private lemma hpiDivergenceSupportPhaseNorms {d : ℕ}
    (ϕ : GKEK.Phase d → ℝ) (hϕ : ContDiff ℝ ∞ ϕ)
    (hsupp : tsupport ϕ ⊆ {w : GKEK.Phase d | ‖w.q‖ ≤ 1 ∧ ‖w.p‖ ≤ 1})
    {w : GKEK.Phase d} (hw : w ∈ Function.support ϕ) :
    ‖w.q‖ < 1 ∧ ‖w.p‖ < 1 := by
  have hts : w ∈ tsupport ϕ := subset_closure hw
  have hbox := hsupp hts
  have hopen := hϕ.continuous.isOpen_support
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hw)
  constructor
  · by_contra hq
    have hqeq : ‖w.q‖ = 1 := le_antisymm hbox.1 (le_of_not_gt hq)
    let δ := r / 2
    let w' := GKEK.Phase.mk ((1 + δ) • w.q) w.p
    have hdiff : w' - w = GKEK.Phase.mk (δ • w.q) 0 := by
      apply WithLp.ofLp_injective
      change ((1 + δ) • w.ofLp.1, w.ofLp.2) - w.ofLp = (δ • w.ofLp.1, 0)
      ext <;> simp [sub_eq_add_neg, add_smul]
    have hδ : 0 ≤ δ := by dsimp [δ]; positivity
    have hqscaled : ‖δ • w.q‖ = δ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ, hqeq]
      ring
    have hnormsq : ‖GKEK.Phase.mk (δ • w.q) (0 : GKEK.Pos d)‖ ^ 2 = δ ^ 2 := by
      calc
        ‖GKEK.Phase.mk (δ • w.q) (0 : GKEK.Pos d)‖ ^ 2 =
            ‖(GKEK.Phase.mk (δ • w.q) (0 : GKEK.Pos d)).q‖ ^ 2 +
              ‖(GKEK.Phase.mk (δ • w.q) (0 : GKEK.Pos d)).p‖ ^ 2 :=
          WithLp.prod_norm_sq_eq_of_L2 _
        _ = ‖δ • w.q‖ ^ 2 := by
          rw [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk, WithLp.ofLp_toLp]
          simp
        _ = δ ^ 2 := by rw [hqscaled]
    have hdist : dist w' w = δ := by
      rw [dist_eq_norm, show w' - w = GKEK.Phase.mk (δ • w.q) 0 from hdiff]
      nlinarith [norm_nonneg (GKEK.Phase.mk (δ • w.q) (0 : GKEK.Pos d))]
    have hδr : δ < r := by dsimp [δ]; linarith
    have hw' : w' ∈ Function.support ϕ := hball (by simpa [Metric.mem_ball, hdist] using hδr)
    have hts' : w' ∈ tsupport ϕ := subset_closure hw'
    have hq' := hsupp hts'
    have hqnorm : ‖w'.q‖ = 1 + δ := by
      change ‖(1 + δ) • w.q‖ = 1 + δ
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 + δ), hqeq]
      ring
    have : 1 + δ ≤ 1 := by simpa [hqnorm] using hq'.1
    have hδpos : 0 < δ := by dsimp [δ]; linarith
    linarith
  · by_contra hp
    have hpeq : ‖w.p‖ = 1 := le_antisymm hbox.2 (le_of_not_gt hp)
    let δ := r / 2
    let w' := GKEK.Phase.mk w.q ((1 + δ) • w.p)
    have hdiff : w' - w = GKEK.Phase.mk (0 : GKEK.Pos d) (δ • w.p) := by
      apply WithLp.ofLp_injective
      change (w.ofLp.1, (1 + δ) • w.ofLp.2) - w.ofLp = (0, δ • w.ofLp.2)
      ext <;> simp [sub_eq_add_neg, add_smul]
    have hδ : 0 ≤ δ := by dsimp [δ]; positivity
    have hpscaled : ‖δ • w.p‖ = δ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ, hpeq]
      ring
    have hnormsq : ‖GKEK.Phase.mk (0 : GKEK.Pos d) (δ • w.p)‖ ^ 2 = δ ^ 2 := by
      calc
        ‖GKEK.Phase.mk (0 : GKEK.Pos d) (δ • w.p)‖ ^ 2 =
            ‖(GKEK.Phase.mk (0 : GKEK.Pos d) (δ • w.p)).q‖ ^ 2 +
              ‖(GKEK.Phase.mk (0 : GKEK.Pos d) (δ • w.p)).p‖ ^ 2 :=
          WithLp.prod_norm_sq_eq_of_L2 _
        _ = ‖δ • w.p‖ ^ 2 := by
          simp [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk, WithLp.ofLp_toLp]
        _ = δ ^ 2 := by rw [hpscaled]
    have hdist : dist w' w = δ := by
      rw [dist_eq_norm, show w' - w = GKEK.Phase.mk 0 (δ • w.p) from hdiff]
      nlinarith [norm_nonneg (GKEK.Phase.mk (0 : GKEK.Pos d) (δ • w.p))]
    have hδr : δ < r := by dsimp [δ]; linarith
    have hw' : w' ∈ Function.support ϕ := hball (by simpa [Metric.mem_ball, hdist] using hδr)
    have hts' : w' ∈ tsupport ϕ := subset_closure hw'
    have hp' := hsupp hts'
    have hpnorm : ‖w'.p‖ = 1 + δ := by
      change ‖(1 + δ) • w.p‖ = 1 + δ
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 + δ), hpeq]
      ring
    have : 1 + δ ≤ 1 := by simpa [hpnorm] using hp'.2
    have hδpos : 0 < δ := by dsimp [δ]; linarith
    linarith



private lemma hpiDivergenceFDerivZeroAtQBoundary {d : ℕ}
    (ϕ : GKEK.Phase d → ℝ) (hϕ : ContDiff ℝ ∞ ϕ)
    (hsupp : tsupport ϕ ⊆
      {w : GKEK.Phase d | ‖w.q‖ ≤ 1 ∧ ‖w.p‖ ≤ 1})
    {w : GKEK.Phase d} (hw : ‖w.q‖ = 1) :
    fderiv ℝ ϕ w = 0 := by
  let A : Set (GKEK.Phase d) := {v | 1 < ‖v.q‖}
  have hA : A ⊆ {v | fderiv ℝ ϕ v = 0} := by
    intro v hv
    have hout : v ∉ tsupport ϕ := by
      intro hts
      have hbox := hsupp hts
      dsimp [A] at hv
      linarith [hbox.1]
    change fderiv ℝ ϕ v = 0
    rw [fderiv_of_notMem_tsupport ℝ hout]
  have hfdcont : Continuous (fun v => fderiv ℝ ϕ v) :=
    hϕ.continuous_fderiv (by norm_num)
  have hclosed : IsClosed {v | fderiv ℝ ϕ v = 0} :=
    isClosed_singleton.preimage hfdcont
  have hclosure : w ∈ closure A := by
    rw [Metric.mem_closure_iff]
    intro r hr
    let δ : ℝ := r / 2
    let w' := GKEK.Phase.mk ((1 + δ) • w.q) w.p
    have hδ : 0 ≤ δ := by dsimp [δ]; positivity
    have hδpos : 0 < δ := by dsimp [δ]; linarith [hr]
    have hdiff : w' - w = GKEK.Phase.mk (δ • w.q) 0 := by
      apply WithLp.ofLp_injective 2
      change ((1 + δ) • w.ofLp.1, w.ofLp.2) - w.ofLp = (δ • w.ofLp.1, 0)
      ext <;> simp [sub_eq_add_neg, add_smul]
    have hscaled : ‖δ • w.q‖ = δ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ, hw]
      ring
    have hnormsq : ‖GKEK.Phase.mk (δ • w.q) (0 : GKEK.Pos d)‖ ^ 2 = δ ^ 2 := by
      calc
        ‖GKEK.Phase.mk (δ • w.q) (0 : GKEK.Pos d)‖ ^ 2 =
            ‖(GKEK.Phase.mk (δ • w.q) (0 : GKEK.Pos d)).q‖ ^ 2 +
              ‖(GKEK.Phase.mk (δ • w.q) (0 : GKEK.Pos d)).p‖ ^ 2 :=
          WithLp.prod_norm_sq_eq_of_L2 _
        _ = ‖δ • w.q‖ ^ 2 := by
          rw [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk, WithLp.ofLp_toLp]
          simp
        _ = δ ^ 2 := by rw [hscaled]
    have hdist : dist w' w = δ := by
      rw [dist_eq_norm, show w' - w = GKEK.Phase.mk (δ • w.q) 0 from hdiff]
      nlinarith [norm_nonneg (GKEK.Phase.mk (δ • w.q) (0 : GKEK.Pos d))]
    have hq' : ‖w'.q‖ = 1 + δ := by
      change ‖(1 + δ) • w.q‖ = 1 + δ
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ 1 + δ), hw]
      ring
    have hw'A : w' ∈ A := by dsimp [A]; rw [hq']; exact lt_add_of_pos_right _ hδpos
    have hδr : δ < r := by dsimp [δ]; linarith
    have hdist' : dist w w' = δ := by rw [dist_comm, hdist]
    exact ⟨w', hw'A, by rw [hdist']; exact hδr⟩
  have hzero := closure_minimal hA hclosed hclosure
  exact hzero

private lemma hpiDivergenceFDerivZeroAtPBoundary {d : ℕ}
    (ϕ : GKEK.Phase d → ℝ) (hϕ : ContDiff ℝ ∞ ϕ)
    (hsupp : tsupport ϕ ⊆
      {w : GKEK.Phase d | ‖w.q‖ ≤ 1 ∧ ‖w.p‖ ≤ 1})
    {w : GKEK.Phase d} (hw : ‖w.p‖ = 1) :
    fderiv ℝ ϕ w = 0 := by
  let A : Set (GKEK.Phase d) := {v | 1 < ‖v.p‖}
  have hA : A ⊆ {v | fderiv ℝ ϕ v = 0} := by
    intro v hv
    have hout : v ∉ tsupport ϕ := by
      intro hts
      have hbox := hsupp hts
      dsimp [A] at hv
      linarith [hbox.2]
    change fderiv ℝ ϕ v = 0
    rw [fderiv_of_notMem_tsupport ℝ hout]
  have hfdcont : Continuous (fun v => fderiv ℝ ϕ v) :=
    hϕ.continuous_fderiv (by norm_num)
  have hclosed : IsClosed {v | fderiv ℝ ϕ v = 0} :=
    isClosed_singleton.preimage hfdcont
  have hclosure : w ∈ closure A := by
    rw [Metric.mem_closure_iff]
    intro r hr
    let δ : ℝ := r / 2
    let w' := GKEK.Phase.mk w.q ((1 + δ) • w.p)
    have hδ : 0 ≤ δ := by dsimp [δ]; positivity
    have hδpos : 0 < δ := by dsimp [δ]; linarith [hr]
    have hdiff : w' - w = GKEK.Phase.mk (0 : GKEK.Pos d) (δ • w.p) := by
      apply WithLp.ofLp_injective 2
      change (w.ofLp.1, (1 + δ) • w.ofLp.2) - w.ofLp = (0, δ • w.ofLp.2)
      ext <;> simp [sub_eq_add_neg, add_smul]
    have hscaled : ‖δ • w.p‖ = δ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ, hw]
      ring
    have hnormsq : ‖GKEK.Phase.mk (0 : GKEK.Pos d) (δ • w.p)‖ ^ 2 = δ ^ 2 := by
      calc
        ‖GKEK.Phase.mk (0 : GKEK.Pos d) (δ • w.p)‖ ^ 2 =
            ‖(GKEK.Phase.mk (0 : GKEK.Pos d) (δ • w.p)).q‖ ^ 2 +
              ‖(GKEK.Phase.mk (0 : GKEK.Pos d) (δ • w.p)).p‖ ^ 2 :=
          WithLp.prod_norm_sq_eq_of_L2 _
        _ = ‖δ • w.p‖ ^ 2 := by
          simp [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk, WithLp.ofLp_toLp]
        _ = δ ^ 2 := by rw [hscaled]
    have hdist : dist w' w = δ := by
      rw [dist_eq_norm, show w' - w = GKEK.Phase.mk 0 (δ • w.p) from hdiff]
      nlinarith [norm_nonneg (GKEK.Phase.mk (0 : GKEK.Pos d) (δ • w.p))]
    have hp' : ‖w'.p‖ = 1 + δ := by
      change ‖(1 + δ) • w.p‖ = 1 + δ
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ 1 + δ), hw]
      ring
    have hw'A : w' ∈ A := by dsimp [A]; rw [hp']; exact lt_add_of_pos_right _ hδpos
    have hδr : δ < r := by dsimp [δ]; linarith
    have hdist' : dist w w' = δ := by rw [dist_comm, hdist]
    exact ⟨w', hw'A, by rw [hdist']; exact hδr⟩
  have hzero := closure_minimal hA hclosed hclosure
  exact hzero

private lemma hpiDivergenceNonzeroFDerivCoords {d : ℕ}
    (ϕ : GKEK.Phase d → ℝ) (hϕ : ContDiff ℝ ∞ ϕ)
    (hsupp : tsupport ϕ ⊆
      {w : GKEK.Phase d | ‖w.q‖ ≤ 1 ∧ ‖w.p‖ ≤ 1})
    {w : GKEK.Phase d} (hw : fderiv ℝ ϕ w ≠ 0) :
    ‖w.q‖ < 1 ∧ ‖w.p‖ < 1 := by
  have hts : w ∈ tsupport ϕ := by
    by_contra hout
    have := fderiv_of_notMem_tsupport ℝ hout
    exact hw this
  have hbox := hsupp hts
  constructor
  · by_contra hq
    have hqeq : ‖w.q‖ = 1 := le_antisymm hbox.1 (le_of_not_gt hq)
    exact hw (hpiDivergenceFDerivZeroAtQBoundary ϕ hϕ hsupp hqeq)
  · by_contra hp
    have hpeq : ‖w.p‖ = 1 := le_antisymm hbox.2 (le_of_not_gt hp)
    exact hw (hpiDivergenceFDerivZeroAtPBoundary ϕ hϕ hsupp hpeq)

private def hpiDivergencePhasePairLinear {d : ℕ}
    (A B : GKEK.Pos d →L[ℝ] GKEK.Pos d) :
    GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm :
    GKEK.Pos d × GKEK.Pos d →L[ℝ] GKEK.Phase d).comp (A.prod B)

private def hpiDivergencePhasePInjection {d : ℕ} :
    GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  hpiDivergencePhasePairLinear 0 (1 : GKEK.Pos d →L[ℝ] GKEK.Pos d)

private theorem hpiDivergencePhasePInjectionAdd {d : ℕ}
    (q p : GKEK.Pos d) :
    hpiDivergencePhasePInjection p + GKEK.Phase.mk q 0 = GKEK.Phase.mk q p := by
  apply WithLp.ofLp_injective 2
  simp [hpiDivergencePhasePInjection, hpiDivergencePhasePairLinear, GKEK.Phase.mk,
    WithLp.ofLp_add]

private theorem hpiDivergenceFDerivAffineCompApply {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : F → G) (L : E →L[ℝ] F) (a : F) (x v : E)
    (hg : DifferentiableAt ℝ g (L x + a)) :
    fderiv ℝ (fun u => g (L u + a)) x v =
      fderiv ℝ g (L x + a) (L v) := by
  have hA : HasFDerivAt (fun u : E => L u + a) L x :=
    (L.hasFDerivAt (x := x)).add_const a
  rw [show (fun u : E => g (L u + a)) = g ∘ (fun u => L u + a) by rfl,
    fderiv_comp x hg hA.differentiableAt, hA.fderiv]
  rfl

private theorem hpiDivergenceMomentumSliceFDeriv {d : ℕ}
    (F : ℝ × GKEK.Phase d → GKEK.Pos d)
    (w : ℝ × GKEK.Phase d) (i : Fin d)
    (hF : DifferentiableAt ℝ F w) :
    fderiv ℝ (fun p : GKEK.Pos d =>
        (F (w.1, GKEK.Phase.mk w.2.q p)).ofLp i) w.2.p
        (EuclideanSpace.single i 1) =
      (fderiv ℝ F w (0, GKEK.Phase.mk 0
        (EuclideanSpace.single i 1))).ofLp i := by
  let L : GKEK.Pos d →L[ℝ] ℝ × GKEK.Phase d :=
    (0 : GKEK.Pos d →L[ℝ] ℝ).prod hpiDivergencePhasePInjection
  let a : ℝ × GKEK.Phase d := (w.1, GKEK.Phase.mk w.2.q 0)
  have hmap (p : GKEK.Pos d) : L p + a = (w.1, GKEK.Phase.mk w.2.q p) := by
    ext
    · simp [L, a]
    · change hpiDivergencePhasePInjection p + GKEK.Phase.mk w.2.q 0 = _
      exact hpiDivergencePhasePInjectionAdd w.2.q p
  have hphase : GKEK.Phase.mk w.2.q w.2.p = w.2 := by
    apply WithLp.ofLp_injective 2
    rfl
  have hpoint : L w.2.p + a = w := by rw [hmap, hphase]
  let g : ℝ × GKEK.Phase d → ℝ := fun x => (F x).ofLp i
  have hg : DifferentiableAt ℝ g w := by
    have hproj : DifferentiableAt ℝ
        (fun y : GKEK.Pos d => y.ofLp i) (F w) := by
      fun_prop
    exact hproj.comp w hF
  have hslice : (fun p : GKEK.Pos d =>
      (F (w.1, GKEK.Phase.mk w.2.q p)).ofLp i) =
      fun p => g (L p + a) := by
    funext p
    rw [hmap]
  rw [hslice]
  rw [hpiDivergenceFDerivAffineCompApply g L a w.2.p
    (EuclideanSpace.single i 1) (by rw [hpoint]; exact hg)]
  rw [hpoint]
  have hL : L (EuclideanSpace.single i 1) =
      (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
    simp [L, hpiDivergencePhasePInjection, hpiDivergencePhasePairLinear, GKEK.Phase.mk]
  rw [hL]
  let eval_i : GKEK.Pos d →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  have hcomponent : fderiv ℝ g w (0, GKEK.Phase.mk 0
      (EuclideanSpace.single i 1)) =
      (fderiv ℝ F w (0, GKEK.Phase.mk 0
        (EuclideanSpace.single i 1))).ofLp i := by
    change fderiv ℝ (eval_i ∘ F) w
        (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) = _
    rw [ContinuousLinearMap.fderiv_comp_left (g := eval_i) hF]
    simp [eval_i, EuclideanSpace.proj, PiLp.proj_apply]
  change fderiv ℝ g w (0, GKEK.Phase.mk 0
    (EuclideanSpace.single i 1)) = _
  exact hcomponent


/-- Coordinate map used in the divergence cutoff argument for the divergence step in the proof of
the kinetic Poincaré inequality with error. -/
def hpiDivergenceCutoffMap {d : ℕ} (ε gap τ : ℝ) (x : GKEK.Pos d)
    (yw : GKEK.Pos d × GKEK.Pos d) : GKEK.Phase d :=
  GKEK.Phase.mk (ε⁻¹ • (yw.1 - x + ((1 - τ) * gap) • yw.2))
    (yw.1 - (τ * gap) • yw.2)

/-- Helper for the divergence step in the proof of the kinetic Poincaré inequality with error, : the
support of the cutoff after the inverse trajectory map lies inside the integration box used by the
divergence estimate. -/
theorem hpiDivergenceCutoffSupportSubset {d : ℕ}
    (ε gap τ : ℝ) (x : GKEK.Pos d) (ϕ : GKEK.Phase d → ℝ)
    (hϕ : ContDiff ℝ ∞ ϕ)
    (hϕsupport : tsupport ϕ ⊆ {w : GKEK.Phase d | ‖w.q‖ ≤ 1 ∧ ‖w.p‖ ≤ 1})
    (hε : 0 < ε) (hε1 : ε < 1) (hgap : 1 ≤ gap) (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Metric.ball 0 1) :
    Function.support (fun yw => ϕ (hpiDivergenceCutoffMap ε gap τ x yw)) ⊆
      {yw : GKEK.Pos d × GKEK.Pos d |
        yw.1 ∈ Metric.ball 0 2 ∧ yw.2 ∈ Metric.ball 0 3 ∧
          yw.1 - (τ * gap) • yw.2 ∈ Metric.ball 0 1 ∧
          ε⁻¹ • (yw.1 - x + ((1 - τ) * gap) • yw.2) ∈ Metric.ball 0 1} := by
  intro yw hyw
  have hϕnz : hpiDivergenceCutoffMap ε gap τ x yw ∈ Function.support ϕ := by
    simpa [Function.mem_support] using hyw
  have hphase := hpiDivergenceSupportPhaseNorms ϕ hϕ hϕsupport hϕnz
  have hq : ‖ε⁻¹ • (yw.1 - x + ((1 - τ) * gap) • yw.2)‖ < 1 := by
    simpa [hpiDivergenceCutoffMap, GKEK.Phase.q, GKEK.Phase.mk] using hphase.1
  have hp : ‖yw.1 - (τ * gap) • yw.2‖ < 1 := by
    simpa [hpiDivergenceCutoffMap, GKEK.Phase.p, GKEK.Phase.mk] using hphase.2
  have hτ0 := hτ.1
  have hτ1 := hτ.2
  have hxnorm : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hqscaled : ‖ε • (ε⁻¹ • (yw.1 - x + ((1 - τ) * gap) • yw.2))‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    have hnorm : 0 ≤ ‖ε⁻¹ • (yw.1 - x + ((1 - τ) * gap) • yw.2)‖ := norm_nonneg _
    nlinarith
  have hcancel : ε • (ε⁻¹ • (yw.1 - x + ((1 - τ) * gap) • yw.2)) =
      yw.1 - x + ((1 - τ) * gap) • yw.2 := by
    rw [smul_smul]
    have he : ε * ε⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hε)
    rw [he, one_smul]
  let q₀ : GKEK.Pos d := ε⁻¹ • (yw.1 - x + ((1 - τ) * gap) • yw.2)
  let p₀ : GKEK.Pos d := yw.1 - (τ * gap) • yw.2
  have hq₀ : ‖q₀‖ < 1 := by simpa [q₀] using hq
  have hp₀ : ‖p₀‖ < 1 := by simpa [p₀] using hp
  have hxq : x + ε • q₀ = yw.1 + ((1 - τ) * gap) • yw.2 := by
    dsimp [q₀]
    rw [hcancel]
    module
  have hyId : yw.1 = τ • (x + ε • q₀) + (1 - τ) • p₀ := by
    rw [hxq]
    dsimp [p₀]
    module
  have hwId : gap • yw.2 = x + ε • q₀ - p₀ := by
    rw [hxq]
    dsimp [p₀]
    module
  have hxp : ‖x + ε • q₀‖ < 2 := by
    calc
      ‖x + ε • q₀‖ ≤ ‖x‖ + ‖ε • q₀‖ := norm_add_le _ _
      _ = ‖x‖ + ε * ‖q₀‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      _ < 2 := by nlinarith [hxnorm, hq₀, hε1]
  have hyNorm : ‖yw.1‖ < 2 := by
    rw [hyId]
    calc
      ‖τ • (x + ε • q₀) + (1 - τ) • p₀‖ ≤
          τ * ‖x + ε • q₀‖ + (1 - τ) * ‖p₀‖ := by
        calc
          _ ≤ ‖τ • (x + ε • q₀)‖ + ‖(1 - τ) • p₀‖ := norm_add_le _ _
          _ = τ * ‖x + ε • q₀‖ + (1 - τ) * ‖p₀‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg hτ0, abs_of_nonneg (sub_nonneg.mpr hτ1)]
      _ ≤ τ * max ‖x + ε • q₀‖ ‖p₀‖ + (1 - τ) * max ‖x + ε • q₀‖ ‖p₀‖ := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hτ0)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
      _ = max ‖x + ε • q₀‖ ‖p₀‖ := by ring
      _ < 2 := max_lt hxp (by linarith)
  have hnum : ‖x + ε • q₀ - p₀‖ < 3 := by
    calc
      ‖x + ε • q₀ - p₀‖ ≤ ‖x + ε • q₀‖ + ‖p₀‖ := norm_sub_le _ _
      _ < 3 := by linarith [hxp, hp₀]
  have hgap0 : 0 < gap := by linarith
  have hgapInv : |gap⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr hgap0)]
    exact (inv_le_one₀ hgap0).2 hgap
  have hwNorm : ‖yw.2‖ < 3 := by
    have hwEq : yw.2 = gap⁻¹ • (x + ε • q₀ - p₀) := by
      calc
        yw.2 = gap⁻¹ • (gap • yw.2) := by rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hgap0), one_smul]
        _ = gap⁻¹ • (x + ε • q₀ - p₀) := by rw [hwId]
    rw [hwEq, norm_smul, Real.norm_eq_abs]
    calc
      |gap⁻¹| * ‖x + ε • q₀ - p₀‖ ≤ 1 * ‖x + ε • q₀ - p₀‖ :=
        mul_le_mul_of_nonneg_right hgapInv (norm_nonneg _)
      _ < 3 := by simpa using hnum
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Metric.mem_ball, dist_zero_right] using hyNorm
  · simpa [Metric.mem_ball, dist_zero_right] using hwNorm
  · simpa [p₀, Metric.mem_ball, dist_zero_right] using hp₀
  · simpa [q₀, Metric.mem_ball, dist_zero_right] using hq₀

private theorem hpiDivergenceCutoffInteriorGeometry {d : ℕ}
    (ε gap τ : ℝ) (x : GKEK.Pos d) (hε : 0 < ε) (hε1 : ε < 1)
    (hgap : 1 ≤ gap) (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Metric.ball 0 1) (yw : GKEK.Pos d × GKEK.Pos d)
    (hq : ‖ε⁻¹ • (yw.1 - x + ((1 - τ) * gap) • yw.2)‖ < 1)
    (hp : ‖yw.1 - (τ * gap) • yw.2‖ < 1) :
    yw.1 ∈ Metric.ball 0 2 ∧ yw.2 ∈ Metric.ball 0 3 ∧
      yw.1 - (τ * gap) • yw.2 ∈ Metric.ball 0 1 ∧
      ε⁻¹ • (yw.1 - x + ((1 - τ) * gap) • yw.2) ∈ Metric.ball 0 1 := by
  have hτ0 := hτ.1
  have hτ1 := hτ.2
  have hxnorm : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  let q₀ : GKEK.Pos d := ε⁻¹ • (yw.1 - x + ((1 - τ) * gap) • yw.2)
  let p₀ : GKEK.Pos d := yw.1 - (τ * gap) • yw.2
  have hq₀ : ‖q₀‖ < 1 := by simpa [q₀] using hq
  have hp₀ : ‖p₀‖ < 1 := by simpa [p₀] using hp
  have hqscaled : ‖ε • q₀‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    have hnorm : 0 ≤ ‖q₀‖ := norm_nonneg _
    nlinarith
  have hcancel : ε • q₀ = yw.1 - x + ((1 - τ) * gap) • yw.2 := by
    dsimp [q₀]
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hε), one_smul]
  have hxq : x + ε • q₀ = yw.1 + ((1 - τ) * gap) • yw.2 := by
    rw [hcancel]
    module
  have hyId : yw.1 = τ • (x + ε • q₀) + (1 - τ) • p₀ := by
    rw [hxq]
    dsimp [p₀]
    module
  have hwId : gap • yw.2 = x + ε • q₀ - p₀ := by
    rw [hxq]
    dsimp [p₀]
    module
  have hxp : ‖x + ε • q₀‖ < 2 := by
    calc
      ‖x + ε • q₀‖ ≤ ‖x‖ + ‖ε • q₀‖ := norm_add_le _ _
      _ < 2 := by linarith [hxnorm, hqscaled]
  have hyNorm : ‖yw.1‖ < 2 := by
    rw [hyId]
    calc
      ‖τ • (x + ε • q₀) + (1 - τ) • p₀‖ ≤
          τ * ‖x + ε • q₀‖ + (1 - τ) * ‖p₀‖ := by
        calc
          _ ≤ ‖τ • (x + ε • q₀)‖ + ‖(1 - τ) • p₀‖ := norm_add_le _ _
          _ = τ * ‖x + ε • q₀‖ + (1 - τ) * ‖p₀‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg hτ0, abs_of_nonneg (sub_nonneg.mpr hτ1)]
      _ ≤ τ * max ‖x + ε • q₀‖ ‖p₀‖ + (1 - τ) * max ‖x + ε • q₀‖ ‖p₀‖ := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hτ0)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
      _ = max ‖x + ε • q₀‖ ‖p₀‖ := by ring
      _ < 2 := max_lt hxp (by linarith)
  have hnum : ‖x + ε • q₀ - p₀‖ < 3 := by
    calc
      ‖x + ε • q₀ - p₀‖ ≤ ‖x + ε • q₀‖ + ‖p₀‖ := norm_sub_le _ _
      _ < 3 := by linarith [hxp, hp₀]
  have hgap0 : 0 < gap := by linarith
  have hgapInv : |gap⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr hgap0)]
    exact (inv_le_one₀ hgap0).2 hgap
  have hwNorm : ‖yw.2‖ < 3 := by
    have hwEq : yw.2 = gap⁻¹ • (x + ε • q₀ - p₀) := by
      calc
        yw.2 = gap⁻¹ • (gap • yw.2) := by
          rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hgap0), one_smul]
        _ = gap⁻¹ • (x + ε • q₀ - p₀) := by rw [hwId]
    rw [hwEq, norm_smul, Real.norm_eq_abs]
    calc
      |gap⁻¹| * ‖x + ε • q₀ - p₀‖ ≤ 1 * ‖x + ε • q₀ - p₀‖ :=
        mul_le_mul_of_nonneg_right hgapInv (norm_nonneg _)
      _ < 3 := by simpa using hnum
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Metric.mem_ball, dist_zero_right] using hyNorm
  · simpa [Metric.mem_ball, dist_zero_right] using hwNorm
  · simpa [p₀, Metric.mem_ball, dist_zero_right] using hp₀
  · simpa [q₀, Metric.mem_ball, dist_zero_right] using hq₀


private def hpiDivergencePhaseCoordEquiv {d : ℕ} :
    GKEK.Phase d ≃L[ℝ] (GKEK.Pos d × GKEK.Pos d) :=
  WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)

private def hpiDivergencePhaseQCLM {d : ℕ} :
    GKEK.Phase d →L[ℝ] GKEK.Pos d :=
  (ContinuousLinearMap.fst ℝ (GKEK.Pos d) (GKEK.Pos d)).comp
    hpiDivergencePhaseCoordEquiv.toContinuousLinearMap

private def hpiDivergencePhasePCLM {d : ℕ} :
    GKEK.Phase d →L[ℝ] GKEK.Pos d :=
  (ContinuousLinearMap.snd ℝ (GKEK.Pos d) (GKEK.Pos d)).comp
    hpiDivergencePhaseCoordEquiv.toContinuousLinearMap

private def hpiDivergenceCutoffPhaseLinear {d : ℕ} (ε gap τ : ℝ) :
    GKEK.Phase d →L[ℝ] GKEK.Phase d :=
  hpiDivergencePhaseCoordEquiv.symm.toContinuousLinearMap.comp
    (((ε⁻¹) • (hpiDivergencePhaseQCLM + ((1 - τ) * gap) • hpiDivergencePhasePCLM)).prod
      (hpiDivergencePhaseQCLM - (τ * gap) • hpiDivergencePhasePCLM))

private def hpiDivergenceCutoffPhaseConstant {d : ℕ} (ε : ℝ) (x : GKEK.Pos d) :
    GKEK.Phase d :=
  GKEK.Phase.mk (-(ε⁻¹) • x) 0

private theorem hpiDivergenceCutoffPhaseAffine {d : ℕ}
    (ε gap τ : ℝ) (x : GKEK.Pos d) (z : GKEK.Phase d) :
    hpiDivergenceCutoffMap ε gap τ x (z.q, z.p) =
      hpiDivergenceCutoffPhaseLinear ε gap τ z +
        hpiDivergenceCutoffPhaseConstant ε x := by
  apply hpiDivergencePhaseCoordEquiv.injective
  simp [hpiDivergencePhaseCoordEquiv, hpiDivergencePhaseQCLM,
    hpiDivergencePhasePCLM, hpiDivergenceCutoffPhaseLinear,
    hpiDivergenceCutoffPhaseConstant, hpiDivergenceCutoffMap,
    GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]
  module


-- The coordinate-equivalence projections need the explicit local simp set below.
set_option linter.flexible false in
private theorem hpiDivergenceCutoffDerivativeBound {d : ℕ}
    (ε gap τ Cϕ : ℝ) (x : GKEK.Pos d) (ϕ : GKEK.Phase d → ℝ)
    (hϕ : ContDiff ℝ ∞ ϕ) (hϕgrad : ∀ z, ‖fderiv ℝ ϕ z‖ ≤ Cϕ / ε)
    (hCϕ : 0 < Cϕ)
    (hε : 0 < ε) (hε1 : ε < 1) (hgap : 1 ≤ gap) (hgap3 : gap ≤ 3)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ∀ z (i : Fin d),
      ‖fderiv ℝ (fun w => ϕ (hpiDivergenceCutoffMap ε gap τ x (w.q, w.p))) z
        (GKEK.Phase.mk 0 (EuclideanSpace.single i 1))‖ ≤ 3 * Cϕ / ε ^ 2 := by
  intro z i
  let L : GKEK.Phase d →L[ℝ] GKEK.Phase d :=
    hpiDivergenceCutoffPhaseLinear (d := d) ε gap τ
  let a : GKEK.Phase d := hpiDivergenceCutoffPhaseConstant (d := d) ε x
  let g : GKEK.Phase d → ℝ := fun w =>
    ϕ (hpiDivergenceCutoffMap ε gap τ x (w.q, w.p))
  have hfun : g = fun w => ϕ (L w + a) := by
    funext w
    exact congrArg ϕ (hpiDivergenceCutoffPhaseAffine ε gap τ x w)
  have hfd : fderiv ℝ g z (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) =
      fderiv ℝ ϕ (L z + a) (L (GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) := by
    rw [hfun]
    exact hpiDivergenceFDerivAffineCompApply
      (g := ϕ) (L := L) (a := a) (x := z)
      (v := GKEK.Phase.mk 0 (EuclideanSpace.single i 1))
      (hg := (hϕ.differentiable (by norm_num)).differentiableAt)
  have hτ0 := hτ.1
  have hτ1 := hτ.2
  have hgap0 : 0 ≤ gap := by linarith
  have hLvec : L (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) =
      GKEK.Phase.mk ((ε⁻¹ * ((1 - τ) * gap)) • EuclideanSpace.single i 1)
        (-(τ * gap) • EuclideanSpace.single i 1) := by
    simp [L, hpiDivergenceCutoffPhaseLinear, hpiDivergencePhaseQCLM,
      hpiDivergencePhasePCLM, hpiDivergencePhaseCoordEquiv,
      GKEK.Phase.mk]
    rw [smul_smul]
  let a₁ : ℝ := ε⁻¹ * ((1 - τ) * gap)
  let a₂ : ℝ := τ * gap
  have ha₁ : 0 ≤ a₁ := by dsimp [a₁]; positivity
  have ha₂ : 0 ≤ a₂ := by dsimp [a₂]; positivity
  have hcoef : a₁ + a₂ ≤ 3 / ε := by
    dsimp [a₁, a₂]
    have hεinv : 0 < ε⁻¹ := inv_pos.mpr hε
    calc
      ε⁻¹ * ((1 - τ) * gap) + τ * gap ≤
          ε⁻¹ * ((1 - τ) * gap) + ε⁻¹ * (τ * gap) := by
            have hInv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε1.le
            have hτgap : 0 ≤ τ * gap := by positivity
            exact add_le_add
              (le_refl (ε⁻¹ * ((1 - τ) * gap)))
              (by simpa using mul_le_mul_of_nonneg_right hInv hτgap)
      _ = ε⁻¹ * gap := by ring
      _ ≤ ε⁻¹ * 3 := mul_le_mul_of_nonneg_left hgap3 (le_of_lt hεinv)
      _ = 3 / ε := by rw [div_eq_mul_inv, inv_eq_one_div]; ring
  have hnormsq :
      ‖GKEK.Phase.mk (a₁ • EuclideanSpace.single i 1)
        ((-a₂) • EuclideanSpace.single i 1)‖ ^ 2 = a₁ ^ 2 + a₂ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [GKEK.Phase.mk, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ha₁, abs_of_nonneg ha₂]
  have hnormle :
      ‖GKEK.Phase.mk (a₁ • EuclideanSpace.single i 1)
        ((-a₂) • EuclideanSpace.single i 1)‖ ≤ a₁ + a₂ := by
    have hna : 0 ≤ ‖GKEK.Phase.mk (a₁ • EuclideanSpace.single i 1)
        ((-a₂) • EuclideanSpace.single i 1)‖ := norm_nonneg _
    nlinarith [sq_nonneg (a₁ + a₂)]
  have hLnorm : ‖L (GKEK.Phase.mk 0 (EuclideanSpace.single i 1))‖ ≤ 3 / ε := by
    rw [hLvec]
    simpa [a₁, a₂] using hnormle.trans hcoef
  have hfdnorm := hϕgrad (L z + a)
  rw [hfd] at ⊢
  calc
    ‖fderiv ℝ ϕ (L z + a) (L (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)))‖ ≤
        ‖fderiv ℝ ϕ (L z + a)‖ * ‖L (GKEK.Phase.mk 0 (EuclideanSpace.single i 1))‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ (Cϕ / ε) * (3 / ε) := by
      exact mul_le_mul hfdnorm hLnorm (norm_nonneg _)
        (div_nonneg (le_of_lt hCϕ) (le_of_lt hε))
    _ = 3 * Cϕ / ε ^ 2 := by field_simp [ne_of_gt hε]

private def hpiDivergenceCutoffPairLinear {d : ℕ} (ε gap τ : ℝ) :
    (GKEK.Pos d × GKEK.Pos d) →L[ℝ] GKEK.Phase d :=
  (hpiDivergenceCutoffPhaseLinear ε gap τ).comp
    hpiDivergencePhaseCoordEquiv.symm.toContinuousLinearMap

private theorem hpiDivergenceCutoffPairAffine {d : ℕ}
    (ε gap τ : ℝ) (x : GKEK.Pos d) (yw : GKEK.Pos d × GKEK.Pos d) :
    hpiDivergenceCutoffMap ε gap τ x yw =
      hpiDivergenceCutoffPairLinear ε gap τ yw +
        hpiDivergenceCutoffPhaseConstant ε x := by
  have hcoord : hpiDivergencePhaseCoordEquiv.symm yw =
      GKEK.Phase.mk yw.1 yw.2 := by
    apply WithLp.ofLp_injective 2
    rfl
  have hqp : ((GKEK.Phase.mk yw.1 yw.2).q,
      (GKEK.Phase.mk yw.1 yw.2).p) = yw := by
    apply Prod.ext <;> simp [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
      WithLp.ofLp_toLp]
  have hphase := hpiDivergenceCutoffPhaseAffine ε gap τ x
    (hpiDivergencePhaseCoordEquiv.symm yw)
  rw [hcoord, hqp] at hphase
  rw [← hcoord] at hphase
  simpa [hpiDivergenceCutoffPairLinear] using hphase

private theorem hpiDivergencePhaseCutoffDerivativeFormula {d : ℕ}
    (ε gap τ : ℝ) (x : GKEK.Pos d) (ϕ : GKEK.Phase d → ℝ)
    (hϕ : ContDiff ℝ ∞ ϕ) (z : GKEK.Phase d) (i : Fin d) :
    fderiv ℝ (fun v => ϕ (hpiDivergenceCutoffMap ε gap τ x (v.q, v.p))) z
        (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) =
      fderiv ℝ ϕ (hpiDivergenceCutoffMap ε gap τ x (z.q, z.p))
        (hpiDivergenceCutoffPhaseLinear ε gap τ
          (GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) := by
  let L := hpiDivergenceCutoffPhaseLinear (d := d) ε gap τ
  let a := hpiDivergenceCutoffPhaseConstant (d := d) ε x
  have hfun : (fun v => ϕ (hpiDivergenceCutoffMap ε gap τ x (v.q, v.p))) =
      fun v => ϕ (L v + a) := by
    funext v
    exact congrArg ϕ (hpiDivergenceCutoffPhaseAffine ε gap τ x v)
  have hdiff : DifferentiableAt ℝ ϕ (L z + a) := by
    have hϕdiff : Differentiable ℝ ϕ := hϕ.differentiable (by norm_num)
    exact hϕdiff.differentiableAt
  rw [hfun, hpiDivergenceFDerivAffineCompApply
    (g := ϕ) (L := L) (a := a) (x := z)
    (v := GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) hdiff]
  rw [hpiDivergenceCutoffPhaseAffine]

private theorem hpiDivergencePairCutoffDerivativeFormula {d : ℕ}
    (ε gap τ : ℝ) (x : GKEK.Pos d) (ϕ : GKEK.Phase d → ℝ)
    (hϕ : ContDiff ℝ ∞ ϕ) (yw : GKEK.Pos d × GKEK.Pos d) (i : Fin d) :
    fderiv ℝ (fun v => ϕ (hpiDivergenceCutoffMap ε gap τ x v)) yw
        (0, EuclideanSpace.single i 1) =
      fderiv ℝ ϕ (hpiDivergenceCutoffMap ε gap τ x yw)
        (hpiDivergenceCutoffPairLinear ε gap τ (0, EuclideanSpace.single i 1)) := by
  let L := hpiDivergenceCutoffPairLinear (d := d) ε gap τ
  let a := hpiDivergenceCutoffPhaseConstant (d := d) ε x
  have hfun : (fun v => ϕ (hpiDivergenceCutoffMap ε gap τ x v)) =
      fun v => ϕ (L v + a) := by
    funext v
    exact congrArg ϕ (hpiDivergenceCutoffPairAffine ε gap τ x v)
  have hdiff : DifferentiableAt ℝ ϕ (L yw + a) := by
    have hϕdiff : Differentiable ℝ ϕ := hϕ.differentiable (by norm_num)
    exact hϕdiff.differentiableAt
  rw [hfun, hpiDivergenceFDerivAffineCompApply
    (g := ϕ) (L := L) (a := a) (x := yw)
    (v := (0, EuclideanSpace.single i 1)) hdiff]
  rw [hpiDivergenceCutoffPairAffine]

private theorem hpiDivergencePairCutoffDerivativeBound {d : ℕ}
    (ε gap τ Cϕ : ℝ) (x : GKEK.Pos d) (ϕ : GKEK.Phase d → ℝ)
    (hϕ : ContDiff ℝ ∞ ϕ) (hϕgrad : ∀ z, ‖fderiv ℝ ϕ z‖ ≤ Cϕ / ε)
    (hCϕ : 0 < Cϕ) (hε : 0 < ε) (hε1 : ε < 1)
    (hgap : 1 ≤ gap) (hgap3 : gap ≤ 3) (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (yw : GKEK.Pos d × GKEK.Pos d) (i : Fin d) :
    ‖fderiv ℝ (fun v => ϕ (hpiDivergenceCutoffMap ε gap τ x v)) yw
      (0, EuclideanSpace.single i 1)‖ ≤ 3 * Cϕ / ε ^ 2 := by
  have hcoord : hpiDivergencePhaseCoordEquiv.symm yw =
      GKEK.Phase.mk yw.1 yw.2 := by
    apply WithLp.ofLp_injective 2
    rfl
  have hpairFormula := hpiDivergencePairCutoffDerivativeFormula
    ε gap τ x ϕ hϕ yw i
  have hphaseFormula := hpiDivergencePhaseCutoffDerivativeFormula
    ε gap τ x ϕ hϕ (GKEK.Phase.mk yw.1 yw.2) i
  have hvec : hpiDivergenceCutoffPairLinear ε gap τ
      (0, EuclideanSpace.single i 1) =
      hpiDivergenceCutoffPhaseLinear ε gap τ
        (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
    simp [hpiDivergenceCutoffPairLinear, hpiDivergencePhaseCoordEquiv,
      hpiDivergenceCutoffPhaseLinear, hpiDivergencePhaseQCLM,
      hpiDivergencePhasePCLM, GKEK.Phase.mk]
  have hmap : hpiDivergenceCutoffMap ε gap τ x yw =
      hpiDivergenceCutoffMap ε gap τ x
        ((GKEK.Phase.mk yw.1 yw.2).q, (GKEK.Phase.mk yw.1 yw.2).p) := by
    simp [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]
  have hderiv :
      fderiv ℝ (fun v : GKEK.Pos d × GKEK.Pos d =>
        ϕ (hpiDivergenceCutoffMap ε gap τ x v)) yw (0, EuclideanSpace.single i 1) =
      fderiv ℝ (fun z : GKEK.Phase d =>
        ϕ (hpiDivergenceCutoffMap ε gap τ x (z.q, z.p)))
        (GKEK.Phase.mk yw.1 yw.2) (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
    rw [hpairFormula, hphaseFormula, hmap, hvec]
  rw [hderiv]
  exact hpiDivergenceCutoffDerivativeBound ε gap τ Cϕ x ϕ hϕ hϕgrad hCϕ
    hε hε1 hgap hgap3 hτ (GKEK.Phase.mk yw.1 yw.2) i

private theorem hpiDivergencePairCutoffDerivativeSupport {d : ℕ}
    (ε gap τ : ℝ) (x : GKEK.Pos d) (ϕ : GKEK.Phase d → ℝ)
    (hϕ : ContDiff ℝ ∞ ϕ)
    (hϕsupport : tsupport ϕ ⊆
      {w : GKEK.Phase d | ‖w.q‖ ≤ 1 ∧ ‖w.p‖ ≤ 1})
    (hε : 0 < ε) (hε1 : ε < 1) (hgap : 1 ≤ gap)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Metric.ball 0 1)
    (yw : GKEK.Pos d × GKEK.Pos d) (i : Fin d)
    (hderiv : fderiv ℝ (fun v => ϕ (hpiDivergenceCutoffMap ε gap τ x v)) yw
      (0, EuclideanSpace.single i 1) ≠ 0) :
    yw.1 ∈ Metric.ball 0 2 ∧ yw.2 ∈ Metric.ball 0 3 ∧
      yw.1 - (τ * gap) • yw.2 ∈ Metric.ball 0 1 ∧
      ε⁻¹ • (yw.1 - x + ((1 - τ) * gap) • yw.2) ∈ Metric.ball 0 1 := by
  have hϕderiv : fderiv ℝ ϕ (hpiDivergenceCutoffMap ε gap τ x yw) ≠ 0 := by
    intro hz
    apply hderiv
    rw [hpiDivergencePairCutoffDerivativeFormula ε gap τ x ϕ hϕ yw i, hz]
    simp
  have hphase := hpiDivergenceNonzeroFDerivCoords ϕ hϕ hϕsupport hϕderiv
  exact hpiDivergenceCutoffInteriorGeometry ε gap τ x hε hε1 hgap hτ hx yw
    (by simpa [hpiDivergenceCutoffMap, GKEK.Phase.q, GKEK.Phase.mk] using hphase.1)
    (by simpa [hpiDivergenceCutoffMap, GKEK.Phase.p, GKEK.Phase.mk] using hphase.2)

private theorem hpiDivergencePairComponentDerivative {d : ℕ}
    (F : ℝ × GKEK.Phase d → GKEK.Pos d) (σ : ℝ)
    (yw : GKEK.Pos d × GKEK.Pos d) (i : Fin d)
    (hF : DifferentiableAt ℝ F (σ, GKEK.Phase.mk yw.1 yw.2)) :
    fderiv ℝ (fun v : GKEK.Pos d × GKEK.Pos d =>
      (F (σ, GKEK.Phase.mk v.1 v.2)).ofLp i) yw (0, EuclideanSpace.single i 1) =
    (fderiv ℝ F (σ, GKEK.Phase.mk yw.1 yw.2)
      (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))).ofLp i := by
  let L : (GKEK.Pos d × GKEK.Pos d) →L[ℝ] (ℝ × GKEK.Phase d) :=
    (0 : (GKEK.Pos d × GKEK.Pos d) →L[ℝ] ℝ).prod
      (hpiDivergencePhaseCoordEquiv.symm.toContinuousLinearMap)
  let a : ℝ × GKEK.Phase d := (σ, 0)
  have hmap (v : GKEK.Pos d × GKEK.Pos d) :
      L v + a = (σ, GKEK.Phase.mk v.1 v.2) := by
    apply Prod.ext
    · simp [L, a]
    · apply WithLp.ofLp_injective 2
      simp [L, a, hpiDivergencePhaseCoordEquiv, GKEK.Phase.mk]
  have hpoint : L yw + a = (σ, GKEK.Phase.mk yw.1 yw.2) := hmap yw
  let g : ℝ × GKEK.Phase d → ℝ := fun z => (F z).ofLp i
  have hg : DifferentiableAt ℝ g (σ, GKEK.Phase.mk yw.1 yw.2) := by
    have hproj : DifferentiableAt ℝ (fun v : GKEK.Pos d => v.ofLp i)
        (F (σ, GKEK.Phase.mk yw.1 yw.2)) := by fun_prop
    exact hproj.comp _ hF
  have hslice :
      (fun v : GKEK.Pos d × GKEK.Pos d =>
        (F (σ, GKEK.Phase.mk v.1 v.2)).ofLp i) = fun v => g (L v + a) := by
    funext v
    rw [hmap]
  rw [hslice]
  rw [hpiDivergenceFDerivAffineCompApply g L a yw
    (0, EuclideanSpace.single i 1) (by rw [hpoint]; exact hg)]
  rw [hpoint]
  have hL : L (0, EuclideanSpace.single i 1) =
      (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
    simp [L, hpiDivergencePhaseCoordEquiv, GKEK.Phase.mk]
  rw [hL]
  let eval_i : GKEK.Pos d →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  have hcomponent : fderiv ℝ g (σ, GKEK.Phase.mk yw.1 yw.2)
      (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) =
      (fderiv ℝ F (σ, GKEK.Phase.mk yw.1 yw.2)
        (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))).ofLp i := by
    change fderiv ℝ (eval_i ∘ F) (σ, GKEK.Phase.mk yw.1 yw.2)
        (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) = _
    rw [ContinuousLinearMap.fderiv_comp_left (g := eval_i) hF]
    simp [eval_i, EuclideanSpace.proj, PiLp.proj_apply]
  change fderiv ℝ g (σ, GKEK.Phase.mk yw.1 yw.2)
      (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) = _
  exact hcomponent

private def hpiDivergenceDirection {d : ℕ} (i : Fin d) : ℝ × GKEK.Phase d :=
  (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))

private def hpiDivergenceTraceTerm {d : ℕ} (i : Fin d) :
    (ℝ × GKEK.Phase d →L[ℝ] GKEK.Pos d) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap.comp
    ((ContinuousLinearMap.apply ℝ (E' := ℝ × GKEK.Phase d) (GKEK.Pos d))
      (hpiDivergenceDirection i))

private def hpiDivergenceTrace {d : ℕ} :
    (ℝ × GKEK.Phase d →L[ℝ] GKEK.Pos d) →L[ℝ] ℝ :=
  ∑ i : Fin d, hpiDivergenceTraceTerm i

private theorem hpiDivergenceTrace_apply {d : ℕ}
    (L : ℝ × GKEK.Phase d →L[ℝ] GKEK.Pos d) :
    hpiDivergenceTrace L =
      ∑ i : Fin d, (L (hpiDivergenceDirection i)).ofLp i := by
  classical
  simp [hpiDivergenceTrace, hpiDivergenceTraceTerm, hpiDivergenceDirection]

private theorem hpiDivergenceContinuousOn {d : ℕ}
    (Fδ : ℝ × GKEK.Phase d → GKEK.Pos d) (U' : Set (ℝ × GKEK.Phase d))
    (hU' : IsOpen U') (hFδ : ContDiffOn ℝ 1 Fδ U')
    (K : Set (ℝ × GKEK.Phase d)) (hK : K ⊆ U') :
    ContinuousOn
      (fun z => ∑ i : Fin d,
        fderiv ℝ (fun p : GKEK.Pos d =>
          Fδ (z.1, GKEK.Phase.mk z.2.q p) i) z.2.p
          (EuclideanSpace.single i 1)) K := by
  classical
  let divFδ : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∑ i : Fin d, fderiv ℝ (fun p : GKEK.Pos d =>
      Fδ (z.1, GKEK.Phase.mk z.2.q p) i) z.2.p
      (EuclideanSpace.single i 1)
  have hfd : ContinuousOn (fun z => fderiv ℝ Fδ z) U' :=
    hFδ.continuousOn_fderiv_of_isOpen hU' (by norm_num)
  have htrace : ContinuousOn
      (fun z => hpiDivergenceTrace (fderiv ℝ Fδ z)) U' := by
    exact (continuousOn_const : ContinuousOn
      (fun _ : ℝ × GKEK.Phase d => hpiDivergenceTrace (d := d)) U').clm_apply hfd
  have hdivEq (z : ℝ × GKEK.Phase d) (hz : z ∈ U') :
      divFδ z = hpiDivergenceTrace (fderiv ℝ Fδ z) := by
    rw [hpiDivergenceTrace_apply]
    apply Finset.sum_congr rfl
    intro i hi
    have hFa : DifferentiableAt ℝ Fδ z :=
      (hFδ.contDiffAt (hU'.mem_nhds hz)).differentiableAt (by norm_num)
    simpa [divFδ, hpiDivergenceDirection] using
      (hpiDivergenceMomentumSliceFDeriv Fδ z i hFa)
  have hdivK : ContinuousOn divFδ K := by
    apply (htrace.mono hK).congr
    intro z hz
    exact hdivEq z (hK hz)
  simpa [divFδ] using hdivK

private theorem hpiDivergenceSampleIntegrable {d : ℕ}
    (ε : ℝ)
    (Fδ : ℝ × GKEK.Phase d → GKEK.Pos d)
    (U' : Set (ℝ × GKEK.Phase d)) (hU' : IsOpen U')
    (hFδ : ContDiffOn ℝ 1 Fδ U')
    (ϕ : GKEK.Phase d → ℝ) (hϕsmooth : ContDiff ℝ ∞ ϕ)
    (η : ℝ) (hη : 0 < η) (hη1 : η < 1) (hKU : {z : ℝ × GKEK.Phase d |
      -3 ≤ z.1 ∧ z.1 ≤ -η ∧ ‖z.2.q‖ ≤ 2 ∧ ‖z.2.p‖ ≤ 3} ⊆ U')
    (t s τ : ℝ) (ht : t ∈ Set.Ioc (-1 : ℝ) (-η))
    (hs : s ∈ Set.Ioc (-3 : ℝ) (-2)) (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (x : GKEK.Pos d) :
    IntegrableOn
      (fun yw : GKEK.Pos d × GKEK.Pos d =>
        (∑ i : Fin d, fderiv ℝ (fun p : GKEK.Pos d =>
          Fδ ((τ * t + (1 - τ) * s), GKEK.Phase.mk yw.1 p) i) yw.2
          (EuclideanSpace.single i 1)) *
        ϕ (hpiDivergenceCutoffMap ε (t - s) τ x yw))
      {yw | yw.1 ∈ Metric.ball 0 2 ∧ yw.2 ∈ Metric.ball 0 3 ∧
        yw.1 - (τ * (t - s)) • yw.2 ∈ Metric.ball 0 1 ∧
        ε⁻¹ • (yw.1 - x + ((1 - τ) * (t - s)) • yw.2) ∈ Metric.ball 0 1}
      volume := by
  classical
  let D : Set (GKEK.Pos d × GKEK.Pos d) := {yw |
    yw.1 ∈ Metric.ball 0 2 ∧ yw.2 ∈ Metric.ball 0 3 ∧
      yw.1 - (τ * (t - s)) • yw.2 ∈ Metric.ball 0 1 ∧
      ε⁻¹ • (yw.1 - x + ((1 - τ) * (t - s)) • yw.2) ∈ Metric.ball 0 1}
  let E : Set (GKEK.Pos d × GKEK.Pos d) :=
    Metric.closedBall 0 2 ×ˢ Metric.closedBall 0 3
  let K : Set (ℝ × GKEK.Phase d) := {z |
    -3 ≤ z.1 ∧ z.1 ≤ -η ∧ ‖z.2.q‖ ≤ 2 ∧ ‖z.2.p‖ ≤ 3}
  let σ : ℝ := τ * t + (1 - τ) * s
  let sample : GKEK.Pos d × GKEK.Pos d → ℝ × GKEK.Phase d :=
    fun yw => (σ, GKEK.Phase.mk yw.1 yw.2)
  have hsigmalower : -3 ≤ σ := by
    dsimp [σ]
    have htlo : -3 ≤ t := by rcases ht with ⟨htl, htu⟩; linarith
    have hslo : -3 ≤ s := le_of_lt hs.1
    have hτ0 := hτ.1
    have hτ1 := hτ.2
    nlinarith
  have hsigmaupper : σ ≤ -η := by
    dsimp [σ]
    have htu : t ≤ -η := ht.2
    have hsu : s ≤ -η := by rcases hs with ⟨hsl, hsu⟩; linarith [hη1]
    have hτ0 := hτ.1
    have hτ1 := hτ.2
    nlinarith
  have hsample : Set.MapsTo sample E K := by
    intro yw hyw
    rcases hyw with ⟨hy, hw⟩
    have hyNorm : ‖yw.1‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hwNorm : ‖yw.2‖ ≤ 3 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    exact ⟨hsigmalower, hsigmaupper,
      by simpa [sample, GKEK.Phase.q, GKEK.Phase.mk, WithLp.ofLp_toLp] using hyNorm,
      by simpa [sample, GKEK.Phase.p, GKEK.Phase.mk, WithLp.ofLp_toLp] using hwNorm⟩
  have hdiv : ContinuousOn
      (fun z => ∑ i : Fin d, fderiv ℝ (fun p : GKEK.Pos d =>
        Fδ (z.1, GKEK.Phase.mk z.2.q p) i) z.2.p
        (EuclideanSpace.single i 1)) K :=
    hpiDivergenceContinuousOn Fδ U' hU' hFδ K hKU
  have hphaseCont : Continuous
      (fun yw : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk yw.1 yw.2) := by
    change Continuous (fun yw : GKEK.Pos d × GKEK.Pos d => WithLp.toLp 2 yw)
    exact WithLp.prod_continuous_toLp 2 (GKEK.Pos d) (GKEK.Pos d)
  have hsampleContAll : Continuous sample := by
    change Continuous (fun yw : GKEK.Pos d × GKEK.Pos d =>
      (σ, GKEK.Phase.mk yw.1 yw.2))
    exact continuous_const.prodMk hphaseCont
  have hdivSample : ContinuousOn
      (fun yw : GKEK.Pos d × GKEK.Pos d =>
        ∑ i : Fin d, fderiv ℝ (fun p : GKEK.Pos d =>
          Fδ (σ, GKEK.Phase.mk yw.1 p) i) yw.2
          (EuclideanSpace.single i 1)) E := by
    exact hdiv.comp hsampleContAll.continuousOn hsample
  have hcutoff : ContinuousOn
      (fun yw : GKEK.Pos d × GKEK.Pos d =>
        ϕ (hpiDivergenceCutoffMap ε (t - s) τ x yw)) E := by
    have hmapCont : Continuous (fun yw : GKEK.Pos d × GKEK.Pos d =>
        hpiDivergenceCutoffMap ε (t - s) τ x yw) := by
      fun_prop [hpiDivergenceCutoffMap]
    exact (hϕsmooth.continuous.comp hmapCont).continuousOn
  have hfun : ContinuousOn
      (fun yw : GKEK.Pos d × GKEK.Pos d =>
        (∑ i : Fin d, fderiv ℝ (fun p : GKEK.Pos d =>
          Fδ (σ, GKEK.Phase.mk yw.1 p) i) yw.2
          (EuclideanSpace.single i 1)) *
          ϕ (hpiDivergenceCutoffMap ε (t - s) τ x yw)) E := hdivSample.mul hcutoff
  have hEcompact : IsCompact E :=
    (isCompact_closedBall (0 : GKEK.Pos d) 2).prod
      (isCompact_closedBall (0 : GKEK.Pos d) 3)
  have hEint := hfun.integrableOn_compact
    (μ := (volume : Measure (GKEK.Pos d × GKEK.Pos d))) hEcompact
  have hDE : D ⊆ E := by
    intro yw hyw
    rcases hyw with ⟨hy, hw, -, -⟩
    exact ⟨Metric.ball_subset_closedBall hy, Metric.ball_subset_closedBall hw⟩
  have hInt := hEint.mono_set hDE
  simpa [D, K, σ, sample] using hInt

private theorem hpiDivergenceIntegrableOfCompactBox {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α]
    [T2Space α]
    [NormedAddCommGroup α]
    [NormedSpace ℝ α] {E D : Set α} (f : α → ℝ) (μ : Measure α)
    [IsFiniteMeasureOnCompacts μ]
    (hEcompact : IsCompact E) (hDE : D ⊆ E) (hDmeas : MeasurableSet D)
    (hf : ContinuousOn f E) (hzero : ∀ x, x ∉ D → f x = 0) :
    Integrable f μ := by
  have hIntE := hf.integrableOn_compact (μ := μ) hEcompact
  have hIntD := hIntE.mono_set hDE
  have hIndicator := hIntD.integrable_indicator hDmeas
  have hEq : f = D.indicator f := by
    funext x
    by_cases hx : x ∈ D
    · simp [hx]
    · simp [hx, hzero x hx]
  rw [hEq]
  exact hIndicator

private theorem hpiDivergenceIntegrableFinsetSum {ι α : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have htail : ∀ i ∈ s, Integrable (f i) μ := fun i hi => hf i (by simp [hi])
    have hadd := (hf a (by simp [ha])).add (ih htail)
    convert hadd using 1
    ext x
    simp [Finset.sum_insert, ha]

private theorem hpiDivergenceIntegralFinsetSum {ι α : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have htail : ∀ i ∈ s, Integrable (f i) μ := fun i hi => hf i (by simp [hi])
    calc
      ∫ x, (∑ i ∈ insert a s, f i x) ∂μ =
          ∫ x, (f a x + ∑ i ∈ s, f i x) ∂μ := by
            congr 1
            ext x
            simp [Finset.sum_insert, ha]
      _ = ∫ x, f a x ∂μ + ∫ x, (∑ i ∈ s, f i x) ∂μ :=
          integral_add (hf a (by simp [ha])) (hpiDivergenceIntegrableFinsetSum s f htail)
      _ = ∫ x, f a x ∂μ + ∑ i ∈ s, ∫ x, f i x ∂μ := by rw [ih htail]
      _ = ∑ i ∈ insert a s, ∫ x, f i x ∂μ := by simp [Finset.sum_insert, ha]

private theorem hpiDivergenceContinuousExtension {α : Type*} [TopologicalSpace α]
    [NormalSpace α] (K : Set α) (hK : IsClosed K) (f : α → ℝ)
    (hf : ContinuousOn f K) : ∃ g : C(α, ℝ), ∀ x ∈ K, g x = f x := by
  let fK : C(K, ℝ) :=
    ⟨fun x => f x, continuousOn_iff_continuous_domRestrict.mp hf⟩
  obtain ⟨g, hg⟩ := fK.exists_restrict_eq hK
  refine ⟨g, ?_⟩
  intro x hx
  have h := congrArg (fun k : C(K, ℝ) => k ⟨x, hx⟩) hg
  calc
    g x = fK ⟨x, hx⟩ := h
    _ = f x := rfl

@[continuity]
private theorem hpiDivergencePhaseMkContinuous {d : ℕ} :
    Continuous (fun yw : GKEK.Pos d × GKEK.Pos d =>
      GKEK.Phase.mk yw.1 yw.2) := by
  change Continuous (fun yw : GKEK.Pos d × GKEK.Pos d => WithLp.toLp 2 yw)
  exact WithLp.prod_continuous_toLp 2 _ _

private theorem hpiDivergencePhaseQContinuous {d : ℕ} :
    Continuous (GKEK.Phase.q (d := d)) := by
  change Continuous (fun z : GKEK.Phase d => (WithLp.ofLp z).1)
  exact continuous_fst.comp
    (WithLp.prod_continuous_ofLp 2 (GKEK.Pos d) (GKEK.Pos d))

private theorem hpiDivergencePhasePContinuous {d : ℕ} :
    Continuous (GKEK.Phase.p (d := d)) := by
  change Continuous (fun z : GKEK.Phase d => (WithLp.ofLp z).2)
  exact continuous_snd.comp
    (WithLp.prod_continuous_ofLp 2 (GKEK.Pos d) (GKEK.Pos d))

private theorem hpiDivergencePairingContinuous {d : ℕ} (ε : ℝ)
    (ϕ : GKEK.Phase d → ℝ) (hϕ : Continuous ϕ)
    (g : ℝ × GKEK.Phase d → ℝ) (hg : Continuous g) :
    Continuous (fun p : ℝ × (ℝ × (ℝ × GKEK.Pos d)) =>
      ∫ yw in Metric.closedBall (0 : GKEK.Pos d) 2 ×ˢ
          Metric.closedBall (0 : GKEK.Pos d) 3,
        g (p.2.2.1 * p.1 + (1 - p.2.2.1) * p.2.1,
          GKEK.Phase.mk yw.1 yw.2) *
          ϕ (hpiDivergenceCutoffMap ε (p.1 - p.2.1)
            p.2.2.1 p.2.2.2 yw) ∂volume) := by
  let E : Set (GKEK.Pos d × GKEK.Pos d) :=
    Metric.closedBall 0 2 ×ˢ Metric.closedBall 0 3
  let f : ℝ × (ℝ × (ℝ × GKEK.Pos d)) → GKEK.Pos d × GKEK.Pos d → ℝ :=
    fun p yw => g (p.2.2.1 * p.1 + (1 - p.2.2.1) * p.2.1,
      GKEK.Phase.mk yw.1 yw.2) *
        ϕ (hpiDivergenceCutoffMap ε (p.1 - p.2.1) p.2.2.1 p.2.2.2 yw)
  have hphase : Continuous
      (fun z : (ℝ × (ℝ × (ℝ × GKEK.Pos d))) ×
        (GKEK.Pos d × GKEK.Pos d) => GKEK.Phase.mk z.2.1 z.2.2) :=
    hpiDivergencePhaseMkContinuous.comp continuous_snd
  have hsample : Continuous
      (fun z : (ℝ × (ℝ × (ℝ × GKEK.Pos d))) ×
        (GKEK.Pos d × GKEK.Pos d) =>
          (z.1.2.2.1 * z.1.1 + (1 - z.1.2.2.1) * z.1.2.1,
            GKEK.Phase.mk z.2.1 z.2.2)) := by
    have ht : Continuous (fun z : (ℝ × (ℝ × (ℝ × GKEK.Pos d))) ×
        (GKEK.Pos d × GKEK.Pos d) =>
          z.1.2.2.1 * z.1.1 + (1 - z.1.2.2.1) * z.1.2.1) := by fun_prop
    exact ht.prodMk hphase
  have hmap : Continuous (fun z : (ℝ × (ℝ × (ℝ × GKEK.Pos d))) ×
      (GKEK.Pos d × GKEK.Pos d) =>
        hpiDivergenceCutoffMap ε (z.1.1 - z.1.2.1)
          z.1.2.2.1 z.1.2.2.2 z.2) := by
    change Continuous (fun z : (ℝ × (ℝ × (ℝ × GKEK.Pos d))) ×
      (GKEK.Pos d × GKEK.Pos d) => WithLp.toLp 2
        (ε⁻¹ • (z.2.1 - z.1.2.2.2 +
          ((1 - z.1.2.2.1) * (z.1.1 - z.1.2.1)) • z.2.2),
          z.2.1 - (z.1.2.2.1 * (z.1.1 - z.1.2.1)) • z.2.2))
    apply (WithLp.prod_continuous_toLp 2 _ _).comp
    fun_prop
  have hf : Continuous (Function.uncurry f) := by
    change Continuous (fun z : (ℝ × (ℝ × (ℝ × GKEK.Pos d))) ×
      (GKEK.Pos d × GKEK.Pos d) =>
        g (z.1.2.2.1 * z.1.1 + (1 - z.1.2.2.1) * z.1.2.1,
          GKEK.Phase.mk z.2.1 z.2.2) *
          ϕ (hpiDivergenceCutoffMap ε (z.1.1 - z.1.2.1)
            z.1.2.2.1 z.1.2.2.2 z.2))
    exact (hg.comp hsample).mul (hϕ.comp hmap)
  have hEcompact : IsCompact E :=
    (isCompact_closedBall (0 : GKEK.Pos d) 2).prod
      (isCompact_closedBall (0 : GKEK.Pos d) 3)
  simpa [E, f] using continuous_parametric_integral_of_continuous hf hEcompact

private theorem hpiDivergenceForceBoxContinuous {d : ℕ}
    (g : ℝ × GKEK.Phase d → ℝ) (hg : Continuous g) :
    Continuous (fun σ : ℝ =>
      ∫ yw in Metric.closedBall (0 : GKEK.Pos d) 2 ×ˢ
          Metric.closedBall (0 : GKEK.Pos d) 3,
        g (σ, GKEK.Phase.mk yw.1 yw.2) ∂volume) := by
  let E : Set (GKEK.Pos d × GKEK.Pos d) :=
    Metric.closedBall 0 2 ×ˢ Metric.closedBall 0 3
  let f : ℝ → GKEK.Pos d × GKEK.Pos d → ℝ :=
    fun σ yw => g (σ, GKEK.Phase.mk yw.1 yw.2)
  have hphase : Continuous
      (fun z : ℝ × (GKEK.Pos d × GKEK.Pos d) => GKEK.Phase.mk z.2.1 z.2.2) :=
    hpiDivergencePhaseMkContinuous.comp continuous_snd
  have hsample : Continuous
      (fun z : ℝ × (GKEK.Pos d × GKEK.Pos d) => (z.1, GKEK.Phase.mk z.2.1 z.2.2)) :=
    continuous_fst.prodMk hphase
  have hf : Continuous (Function.uncurry f) := by
    change Continuous (fun z : ℝ × (GKEK.Pos d × GKEK.Pos d) =>
      g (z.1, GKEK.Phase.mk z.2.1 z.2.2))
    exact hg.comp hsample
  have hEcompact : IsCompact E :=
    (isCompact_closedBall (0 : GKEK.Pos d) 2).prod
      (isCompact_closedBall (0 : GKEK.Pos d) 3)
  simpa [E, f] using continuous_parametric_integral_of_continuous hf hEcompact

set_option linter.style.haveILetI false in
private theorem hpiDivergencePairVolumeHaar {d : ℕ} :
    Measure.IsAddHaarMeasure (volume : Measure (GKEK.Pos d × GKEK.Pos d)) := by
  letI instHpiDivergencePosVolumeHaar :
      Measure.IsAddHaarMeasure (volume : Measure (GKEK.Pos d)) := by infer_instance
  letI instHpiDivergencePosProductHaar :
      Measure.IsAddHaarMeasure ((volume : Measure (GKEK.Pos d)).prod volume) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (GKEK.Pos d))
      (volume : Measure (GKEK.Pos d))
  simpa only [← Measure.volume_eq_prod] using instHpiDivergencePosProductHaar

private instance instHpiDivergencePairVolumeHaar {d : ℕ} :
    Measure.IsAddHaarMeasure (volume : Measure (GKEK.Pos d × GKEK.Pos d)) :=
  hpiDivergencePairVolumeHaar

private def hpiDivergenceSampleDomain {d : ℕ} (ε gap τ : ℝ) (x : GKEK.Pos d) :
    Set (GKEK.Pos d × GKEK.Pos d) := {yw |
      yw.1 ∈ Metric.ball 0 2 ∧ yw.2 ∈ Metric.ball 0 3 ∧
        yw.1 - (τ * gap) • yw.2 ∈ Metric.ball 0 1 ∧
        ε⁻¹ • (yw.1 - x + ((1 - τ) * gap) • yw.2) ∈ Metric.ball 0 1}

private def hpiDivergenceSampleDivF {d : ℕ}
    (Fδ : ℝ × GKEK.Phase d → GKEK.Pos d) (σ : ℝ)
    (yw : GKEK.Pos d × GKEK.Pos d) : ℝ :=
  ∑ i : Fin d, fderiv ℝ (fun p : GKEK.Pos d =>
    Fδ (σ, GKEK.Phase.mk yw.1 p) i) yw.2 (EuclideanSpace.single i 1)

private def hpiDivergenceSampleCutoff {d : ℕ} (ε gap τ : ℝ) (x : GKEK.Pos d)
    (ϕ : GKEK.Phase d → ℝ) (yw : GKEK.Pos d × GKEK.Pos d) : ℝ :=
  ϕ (hpiDivergenceCutoffMap ε gap τ x yw)

private def hpiDivergenceSampleForceNorm {d : ℕ}
    (Fδ : ℝ × GKEK.Phase d → GKEK.Pos d) (σ : ℝ)
    (yw : GKEK.Pos d × GKEK.Pos d) : ℝ := ‖Fδ (σ, GKEK.Phase.mk yw.1 yw.2)‖

set_option maxHeartbeats 400000 in
-- The compact-support IBP proof has many local C1 facts and needs a 400000-heartbeat budget.
private theorem hpiDivergenceSamplePairingBound {d : ℕ}
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (Cϕ : ℝ) (hCϕ : 0 < Cϕ)
    (Fδ : ℝ × GKEK.Phase d → GKEK.Pos d) (U' : Set (ℝ × GKEK.Phase d))
    (hU' : IsOpen U') (hFδ : ContDiffOn ℝ 1 Fδ U')
    (ϕ : GKEK.Phase d → ℝ) (hϕsmooth : ContDiff ℝ ∞ ϕ)
    (hϕsupport : tsupport ϕ ⊆
      {w : GKEK.Phase d | ‖w.q‖ ≤ 1 ∧ ‖w.p‖ ≤ 1})
    (hϕgrad : ∀ w, ‖fderiv ℝ ϕ w‖ ≤ Cϕ / ε)
    (η : ℝ) (hη : 0 < η) (hη1 : η < 1)
    (hKU : {z : ℝ × GKEK.Phase d |
      -3 ≤ z.1 ∧ z.1 ≤ -η ∧ ‖z.2.q‖ ≤ 2 ∧ ‖z.2.p‖ ≤ 3} ⊆ U')
    (t s τ : ℝ) (ht : t ∈ Set.Ioc (-1 : ℝ) (-η))
    (hs : s ∈ Set.Ioc (-3 : ℝ) (-2))
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (x : GKEK.Pos d)
    (hx : x ∈ Metric.ball 0 1) :
    (|∫ yw in hpiDivergenceSampleDomain ε (t - s) τ x,
      hpiDivergenceSampleDivF Fδ (τ * t + (1 - τ) * s) yw *
        hpiDivergenceSampleCutoff ε (t - s) τ x ϕ yw ∂volume| ≤
      (3 * (d + 1)) * Cϕ * ε ^ (-(d : ℝ) - 2) * (t - s) ^ d *
        ∫ yw in hpiDivergenceSampleDomain ε (t - s) τ x,
          hpiDivergenceSampleForceNorm Fδ (τ * t + (1 - τ) * s) yw ∂volume) ∧
    |∫ yw in hpiDivergenceSampleDomain ε (t - s) τ x,
      hpiDivergenceSampleDivF Fδ (τ * t + (1 - τ) * s) yw *
        hpiDivergenceSampleCutoff ε (t - s) τ x ϕ yw ∂volume| ≤
      (d : ℝ) * (3 * Cϕ / ε ^ 2) *
        ∫ yw in hpiDivergenceSampleDomain ε (t - s) τ x,
          hpiDivergenceSampleForceNorm Fδ (τ * t + (1 - τ) * s) yw ∂volume := by
  classical
  let gap : ℝ := t - s
  let σ : ℝ := τ * t + (1 - τ) * s
  let D : Set (GKEK.Pos d × GKEK.Pos d) := {yw |
    yw.1 ∈ Metric.ball 0 2 ∧ yw.2 ∈ Metric.ball 0 3 ∧
      yw.1 - (τ * gap) • yw.2 ∈ Metric.ball 0 1 ∧
      ε⁻¹ • (yw.1 - x + ((1 - τ) * gap) • yw.2) ∈ Metric.ball 0 1}
  let E : Set (GKEK.Pos d × GKEK.Pos d) :=
    Metric.closedBall 0 2 ×ˢ Metric.closedBall 0 3
  let K : Set (ℝ × GKEK.Phase d) := {z |
    -3 ≤ z.1 ∧ z.1 ≤ -η ∧ ‖z.2.q‖ ≤ 2 ∧ ‖z.2.p‖ ≤ 3}
  let sample : GKEK.Pos d × GKEK.Pos d → ℝ × GKEK.Phase d :=
    fun yw => (σ, GKEK.Phase.mk yw.1 yw.2)
  let cutoff : GKEK.Pos d × GKEK.Pos d → ℝ :=
    fun yw => ϕ (hpiDivergenceCutoffMap ε gap τ x yw)
  let divF : GKEK.Pos d × GKEK.Pos d → ℝ := fun yw =>
    ∑ i : Fin d, fderiv ℝ (fun p : GKEK.Pos d =>
      Fδ (σ, GKEK.Phase.mk yw.1 p) i) yw.2 (EuclideanSpace.single i 1)
  have hgap₁ : 1 ≤ gap := by
    dsimp [gap]
    rcases ht with ⟨htl, htu⟩
    rcases hs with ⟨hsl, hsu⟩
    linarith
  have hgap₃ : gap ≤ 3 := by
    dsimp [gap]
    rcases ht with ⟨htl, htu⟩
    rcases hs with ⟨hsl, hsu⟩
    linarith
  have hsigmalower : -3 ≤ σ := by
    dsimp [σ]
    have htlo : -3 ≤ t := by rcases ht with ⟨htl, htu⟩; linarith
    have hslo : -3 ≤ s := le_of_lt hs.1
    nlinarith [hτ.1, hτ.2]
  have hsigmaupper : σ ≤ -η := by
    dsimp [σ]
    have htu : t ≤ -η := ht.2
    have hsu : s ≤ -η := by rcases hs with ⟨hsl, hsu⟩; linarith [hη1]
    nlinarith [hτ.1, hτ.2]
  have hDE : D ⊆ E := by
    intro yw hyw
    rcases hyw with ⟨hy, hw, -, -⟩
    exact ⟨Metric.ball_subset_closedBall hy, Metric.ball_subset_closedBall hw⟩
  have hEcompact : IsCompact E :=
    (isCompact_closedBall (0 : GKEK.Pos d) 2).prod
      (isCompact_closedBall (0 : GKEK.Pos d) 3)
  have hDopen : IsOpen D := by
    have hy : Continuous (fun z : GKEK.Pos d × GKEK.Pos d => z.1) := continuous_fst
    have hw : Continuous (fun z : GKEK.Pos d × GKEK.Pos d => z.2) := continuous_snd
    have hp : Continuous (fun z : GKEK.Pos d × GKEK.Pos d => z.1 - (τ * gap) • z.2) := by
      fun_prop
    have hq : Continuous (fun z : GKEK.Pos d × GKEK.Pos d =>
        ε⁻¹ • (z.1 - x + ((1 - τ) * gap) • z.2)) := by fun_prop
    have hDeq : D =
        {z : GKEK.Pos d × GKEK.Pos d | z.1 ∈ Metric.ball 0 2} ∩
        ({z : GKEK.Pos d × GKEK.Pos d | z.2 ∈ Metric.ball 0 3} ∩
          ({z | z.1 - (τ * gap) • z.2 ∈ Metric.ball 0 1} ∩
            {z | ε⁻¹ • (z.1 - x + ((1 - τ) * gap) • z.2) ∈ Metric.ball 0 1})) := by
      ext z
      simp [D]
    rw [hDeq]
    exact (Metric.isOpen_ball.preimage hy).inter
      ((Metric.isOpen_ball.preimage hw).inter
        ((Metric.isOpen_ball.preimage hp).inter (Metric.isOpen_ball.preimage hq)))
  have hsampleMaps : Set.MapsTo sample E K := by
    intro yw hyw
    rcases hyw with ⟨hy, hw⟩
    have hyNorm : ‖yw.1‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hwNorm : ‖yw.2‖ ≤ 3 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    exact ⟨hsigmalower, hsigmaupper,
      by simpa [sample, σ, GKEK.Phase.q, GKEK.Phase.mk, WithLp.ofLp_toLp] using hyNorm,
      by simpa [sample, σ, GKEK.Phase.p, GKEK.Phase.mk, WithLp.ofLp_toLp] using hwNorm⟩
  have hsampleContinuous : Continuous sample := by
    change Continuous (fun yw : GKEK.Pos d × GKEK.Pos d =>
      (σ, GKEK.Phase.mk yw.1 yw.2))
    exact continuous_const.prodMk (WithLp.prod_continuous_toLp 2 _ _)
  have hFderivOn : ContinuousOn (fun z => fderiv ℝ Fδ z) U' :=
    hFδ.continuousOn_fderiv_of_isOpen hU' (by norm_num)
  have hsampleMapsU : Set.MapsTo sample E U' := by
    intro yw hyw
    exact hKU (hsampleMaps hyw)
  have hFderivSample : ContinuousOn (fun yw => fderiv ℝ Fδ (sample yw)) E :=
    hFderivOn.comp hsampleContinuous.continuousOn hsampleMapsU
  have hFsample : ContinuousOn (fun yw => Fδ (sample yw)) E := by
    have hFcont : ContinuousOn Fδ U' := by
      intro z hz
      exact (hFδ.contDiffAt (hU'.mem_nhds hz)).continuousAt.continuousWithinAt
    exact hFcont.comp hsampleContinuous.continuousOn hsampleMapsU
  have hFnorm : ContinuousOn (fun yw => ‖Fδ (sample yw)‖) E :=
    continuous_norm.comp_continuousOn hFsample
  have hcutoffSupport : Function.support cutoff ⊆ D := by
    intro yw hyw
    exact hpiDivergenceCutoffSupportSubset ε gap τ x ϕ hϕsmooth hϕsupport
      hε hε1 hgap₁ hτ hx (by simpa [cutoff, Function.mem_support] using hyw)
  have hcutoffC1 : ContDiff ℝ 1 cutoff := by
    have hcoords : ContDiff ℝ 1 (fun yw : GKEK.Pos d × GKEK.Pos d =>
        (ε⁻¹ • (yw.1 - x + ((1 - τ) * gap) • yw.2),
          yw.1 - (τ * gap) • yw.2)) := by fun_prop
    have hmapC1 : ContDiff ℝ 1
        (fun yw : GKEK.Pos d × GKEK.Pos d => hpiDivergenceCutoffMap ε gap τ x yw) := by
      change ContDiff ℝ 1 (fun yw : GKEK.Pos d × GKEK.Pos d => WithLp.toLp 2
        (ε⁻¹ • (yw.1 - x + ((1 - τ) * gap) • yw.2),
          yw.1 - (τ * gap) • yw.2))
      exact WithLp.contDiff_toLp.comp hcoords
    exact (hϕsmooth.of_le (by norm_num)).comp hmapC1
  have hcutoffCompact : HasCompactSupport cutoff :=
    HasCompactSupport.of_support_subset_isCompact hEcompact (hcutoffSupport.trans hDE)
  have hcutoffTsupportE : tsupport cutoff ⊆ E := by
    change closure (Function.support cutoff) ⊆ E
    exact closure_minimal (hcutoffSupport.trans hDE)
      (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall)
  have hcutoffFderivContinuous : ContinuousOn
      (fun yw => fderiv ℝ cutoff yw) E := by
    exact (hcutoffC1.continuous_fderiv (by norm_num)).continuousOn
  have hcutoffDirectionContinuous (i : Fin d) : ContinuousOn
      (fun yw => fderiv ℝ cutoff yw (0, EuclideanSpace.single i 1)) E :=
    hcutoffFderivContinuous.clm_apply continuousOn_const
  have hcutoffIntegrable := hpiDivergenceSampleIntegrable ε Fδ U' hU' hFδ
    ϕ hϕsmooth η hη hη1 (by simpa [K] using hKU) t s τ ht hs hτ x
  have hsampleC1 : ContDiff ℝ 1 sample := by
    change ContDiff ℝ 1 (fun yw : GKEK.Pos d × GKEK.Pos d =>
      (σ, WithLp.toLp 2 yw))
    exact contDiff_const.prodMk WithLp.contDiff_toLp
  let eval_i (i : Fin d) : GKEK.Pos d →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  let component (i : Fin d) : GKEK.Pos d × GKEK.Pos d → ℝ :=
    fun yw => (Fδ (sample yw)).ofLp i
  have hcomponentSupportC1 (i : Fin d) (yw : GKEK.Pos d × GKEK.Pos d)
      (hyw : yw ∈ tsupport cutoff) : ContDiffAt ℝ 1 (component i) yw := by
    have hywE : yw ∈ E := hcutoffTsupportE hyw
    have hsampleK : sample yw ∈ K := hsampleMaps hywE
    have hsampleU : sample yw ∈ U' := hKU (by simpa [K] using hsampleK)
    have hFAt : ContDiffAt ℝ 1 Fδ (sample yw) :=
      hFδ.contDiffAt (hU'.mem_nhds hsampleU)
    have hevalAt : ContDiffAt ℝ 1 (eval_i i) (Fδ (sample yw)) :=
      (eval_i i).contDiff.contDiffAt
    have hcomp : ContDiffAt ℝ 1 (fun z : ℝ × GKEK.Phase d =>
        (Fδ z).ofLp i) (sample yw) := by
      have hcomp' := ContDiffAt.comp (sample yw) hevalAt hFAt
      simpa [Function.comp_def, eval_i, EuclideanSpace.proj, PiLp.proj_apply] using hcomp'
    change ContDiffAt ℝ 1 ((fun z : ℝ × GKEK.Phase d => (Fδ z).ofLp i) ∘ sample) yw
    exact ContDiffAt.comp yw hcomp hsampleC1.contDiffAt
  have hFdiffOnSupport (yw : GKEK.Pos d × GKEK.Pos d)
      (hyw : yw ∈ tsupport cutoff) :
      DifferentiableAt ℝ Fδ (sample yw) := by
    have hywE : yw ∈ E := hcutoffTsupportE hyw
    have hsampleK : sample yw ∈ K := hsampleMaps hywE
    have hsampleU : sample yw ∈ U' := hKU (by simpa [K] using hsampleK)
    exact (hFδ.contDiffAt (hU'.mem_nhds hsampleU)).differentiableAt (by norm_num)
  have hzeroCutoff (yw : GKEK.Pos d × GKEK.Pos d) (hyw : yw ∉ D) : cutoff yw = 0 := by
    by_contra hne
    apply hyw
    exact hcutoffSupport (by simpa [cutoff, Function.mem_support] using hne)
  have hzeroCutoffDeriv (i : Fin d) (yw : GKEK.Pos d × GKEK.Pos d)
      (hyw : yw ∉ D) : fderiv ℝ cutoff yw (0, EuclideanSpace.single i 1) = 0 := by
    by_contra hne
    have hmem := hpiDivergencePairCutoffDerivativeSupport ε gap τ x ϕ
      hϕsmooth hϕsupport hε hε1 hgap₁ hτ hx yw i hne
    exact hyw (by simpa [D] using hmem)
  have hcomponentContinuous (i : Fin d) : ContinuousOn (component i) E := by
    have hEval : Continuous (eval_i i) := (eval_i i).continuous
    exact hEval.comp_continuousOn hFsample
  have hcomponentDerivativeContinuous (i : Fin d) : ContinuousOn
      (fun yw => fderiv ℝ (component i) yw (0, EuclideanSpace.single i 1)) E := by
    let direction : ℝ × GKEK.Phase d :=
      (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))
    have hvector : ContinuousOn
        (fun yw => (fderiv ℝ Fδ (sample yw) direction).ofLp i) E := by
      have hconst : ContinuousOn
          (fun _ : GKEK.Pos d × GKEK.Pos d => direction) E := continuousOn_const
      have hclm := hFderivSample.clm_apply hconst
      exact (eval_i i).continuous.comp_continuousOn hclm
    apply hvector.congr
    intro yw hywE
    have hsampleK : sample yw ∈ K := hsampleMaps hywE
    have hsampleU : sample yw ∈ U' := hKU (by simpa [K] using hsampleK)
    have hFdiff : DifferentiableAt ℝ Fδ (sample yw) :=
      (hFδ.contDiffAt (hU'.mem_nhds hsampleU)).differentiableAt (by norm_num)
    simpa [component, direction] using
      (hpiDivergencePairComponentDerivative Fδ σ yw i hFdiff)
  have hleftContinuous (i : Fin d) : ContinuousOn
      (fun yw => fderiv ℝ (component i) yw (0, EuclideanSpace.single i 1) * cutoff yw) E :=
    (hcomponentDerivativeContinuous i).mul hcutoffC1.continuous.continuousOn
  have hrightContinuous (i : Fin d) : ContinuousOn
      (fun yw => component i yw * fderiv ℝ cutoff yw
        (0, EuclideanSpace.single i 1)) E :=
    (hcomponentContinuous i).mul (hcutoffDirectionContinuous i)
  have hleftIntegrable (i : Fin d) : Integrable
      (fun yw => fderiv ℝ (component i) yw (0, EuclideanSpace.single i 1) * cutoff yw)
      volume :=
    hpiDivergenceIntegrableOfCompactBox _ volume hEcompact hDE hDopen.measurableSet
      (hleftContinuous i) (fun yw hyw => by simp [hzeroCutoff yw hyw])
  have hrightIntegrable (i : Fin d) : Integrable
      (fun yw => component i yw * fderiv ℝ cutoff yw (0, EuclideanSpace.single i 1))
      volume :=
    hpiDivergenceIntegrableOfCompactBox _ volume hEcompact hDE hDopen.measurableSet
      (hrightContinuous i) (fun yw hyw => by simp [hzeroCutoffDeriv i yw hyw])
  have heq : (fun yw => divF yw * cutoff yw) =
      fun yw => ∑ i : Fin d,
        fderiv ℝ (component i) yw (0, EuclideanSpace.single i 1) * cutoff yw := by
    funext yw
    by_cases hyw : yw ∈ tsupport cutoff
    · change (∑ i : Fin d, fderiv ℝ (fun p : GKEK.Pos d =>
          (Fδ (σ, GKEK.Phase.mk yw.1 p)).ofLp i) yw.2
            (EuclideanSpace.single i 1)) * cutoff yw = _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      have hFdiff := hFdiffOnSupport yw hyw
      have hPair := hpiDivergencePairComponentDerivative Fδ σ yw i hFdiff
      have hMom := hpiDivergenceMomentumSliceFDeriv Fδ
        (σ, GKEK.Phase.mk yw.1 yw.2) i hFdiff
      have hMom' : fderiv ℝ (fun p : GKEK.Pos d =>
          (Fδ (σ, GKEK.Phase.mk yw.1 p)).ofLp i) yw.2
            (EuclideanSpace.single i 1) =
          (fderiv ℝ Fδ (σ, GKEK.Phase.mk yw.1 yw.2)
            (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))).ofLp i := by
        simpa [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
          WithLp.ofLp_toLp] using hMom
      exact congrArg (fun r : ℝ => r * cutoff yw) (hMom'.trans hPair.symm)
    · have hcutoff0 : cutoff yw = 0 := image_eq_zero_of_notMem_tsupport hyw
      simp [divF, hcutoff0]
  have hdivWholeIntegrable : Integrable (fun yw => divF yw * cutoff yw) volume := by
    have hsum := hpiDivergenceIntegrableFinsetSum Finset.univ
      (fun i yw => fderiv ℝ (component i) yw (0, EuclideanSpace.single i 1) * cutoff yw)
      (fun i hi => hleftIntegrable i)
    rw [heq]
    simpa using hsum
  have hrightSumIntegrable : Integrable
      (fun yw => ∑ i : Fin d, component i yw *
        fderiv ℝ cutoff yw (0, EuclideanSpace.single i 1)) volume :=
    hpiDivergenceIntegrableFinsetSum Finset.univ
      (fun i yw => component i yw * fderiv ℝ cutoff yw (0, EuclideanSpace.single i 1))
      (fun i hi => hrightIntegrable i)
  have hparts (i : Fin d) :
      ∫ yw, component i yw * fderiv ℝ cutoff yw (0, EuclideanSpace.single i 1) ∂volume =
        -∫ yw, fderiv ℝ (component i) yw (0, EuclideanSpace.single i 1) * cutoff yw
          ∂volume := by
    exact TauCeti.integral_bilinear_fderiv_right_eq_neg_left_of_hasCompactSupport
      (E := GKEK.Pos d × GKEK.Pos d) (μ := (volume : Measure (GKEK.Pos d × GKEK.Pos d)))
      (B := ContinuousLinearMap.mul ℝ ℝ)
      (f := component i) (g := cutoff)
      (fun yw hyw => hcomponentSupportC1 i yw hyw)
      (hcutoffC1.of_le (by norm_num)) hcutoffCompact (0, EuclideanSpace.single i 1)
  have hwholeEq :
      ∫ yw, divF yw * cutoff yw ∂volume =
        -∑ i : Fin d, ∫ yw, component i yw *
          fderiv ℝ cutoff yw (0, EuclideanSpace.single i 1) ∂volume := by
    calc
      _ = ∫ yw, ∑ i : Fin d,
            fderiv ℝ (component i) yw (0, EuclideanSpace.single i 1) * cutoff yw
            ∂volume := by
              apply integral_congr_ae
              exact Filter.Eventually.of_forall (fun z => congrFun heq z)
      _ = ∑ i : Fin d, ∫ yw,
            fderiv ℝ (component i) yw (0, EuclideanSpace.single i 1) * cutoff yw
            ∂volume := by
              simpa using hpiDivergenceIntegralFinsetSum Finset.univ
                (fun i yw => fderiv ℝ (component i) yw
                  (0, EuclideanSpace.single i 1) * cutoff yw)
                (fun i hi => hleftIntegrable i)
      _ = ∑ i : Fin d, -(∫ yw, component i yw *
            fderiv ℝ cutoff yw (0, EuclideanSpace.single i 1) ∂volume) := by
              apply Finset.sum_congr rfl
              intro i hi
              have h := hparts i
              linarith
      _ = -∑ i : Fin d, ∫ yw, component i yw *
            fderiv ℝ cutoff yw (0, EuclideanSpace.single i 1) ∂volume := by simp
  have hdivZeroOutside (yw : GKEK.Pos d × GKEK.Pos d) (hyw : yw ∉ D) :
      divF yw * cutoff yw = 0 := by simp [hzeroCutoff yw hyw]
  have hrightZeroOutside (i : Fin d) (yw : GKEK.Pos d × GKEK.Pos d)
      (hyw : yw ∉ D) : component i yw *
        fderiv ℝ cutoff yw (0, EuclideanSpace.single i 1) = 0 := by
    simp [hzeroCutoffDeriv i yw hyw]
  have hwholeToD :
      ∫ yw, divF yw * cutoff yw ∂volume = ∫ yw in D, divF yw * cutoff yw ∂volume := by
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero hdivZeroOutside
  have hpartsToD (i : Fin d) :
      ∫ yw, component i yw * fderiv ℝ cutoff yw
          (0, EuclideanSpace.single i 1) ∂volume =
        ∫ yw in D, component i yw * fderiv ℝ cutoff yw
          (0, EuclideanSpace.single i 1) ∂volume := by
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (hrightZeroOutside i)
  have hIntegrableDivOn : IntegrableOn (fun yw => divF yw * cutoff yw) D volume :=
    hcutoffIntegrable
  have hnormIntegrableD : IntegrableOn (fun yw => ‖Fδ (sample yw)‖) D volume :=
    hFnorm.integrableOn_compact hEcompact |>.mono_set hDE
  have hpointwise (i : Fin d) (yw : GKEK.Pos d × GKEK.Pos d) (hyw : yw ∈ D) :
      ‖component i yw * fderiv ℝ cutoff yw (0, EuclideanSpace.single i 1)‖ ≤
        ‖Fδ (sample yw)‖ * (3 * Cϕ / ε ^ 2) := by
    have hcomp : ‖(Fδ (sample yw)).ofLp i‖ ≤ ‖Fδ (sample yw)‖ := by
      exact PiLp.norm_apply_le (Fδ (sample yw)) i
    have hcut := hpiDivergencePairCutoffDerivativeBound ε gap τ Cϕ x ϕ
      hϕsmooth hϕgrad hCϕ hε hε1 hgap₁ hgap₃ hτ yw i
    have hcomponentAbs : ‖component i yw‖ ≤ ‖Fδ (sample yw)‖ := by
      simpa [component, Real.norm_eq_abs] using hcomp
    calc
      _ = ‖component i yw‖ *
          ‖fderiv ℝ cutoff yw (0, EuclideanSpace.single i 1)‖ := norm_mul _ _
      _ ≤ ‖Fδ (sample yw)‖ * (3 * Cϕ / ε ^ 2) :=
        mul_le_mul hcomponentAbs hcut (norm_nonneg _) (by positivity)
  have hbound :
      |∫ yw in D, divF yw * cutoff yw ∂volume| ≤
        (d : ℝ) * (3 * Cϕ / ε ^ 2) * ∫ yw in D, ‖Fδ (sample yw)‖ ∂volume := by
    calc
      |∫ yw in D, divF yw * cutoff yw ∂volume| =
          |∑ i : Fin d, ∫ yw, component i yw *
            fderiv ℝ cutoff yw (0, EuclideanSpace.single i 1) ∂volume| := by
              rw [← hwholeToD, hwholeEq, abs_neg]
      _ ≤ ∑ i : Fin d, |∫ yw, component i yw *
          fderiv ℝ cutoff yw (0, EuclideanSpace.single i 1) ∂volume| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d, ∫ yw in D, ‖component i yw *
          fderiv ℝ cutoff yw (0, EuclideanSpace.single i 1)‖ ∂volume := by
            apply Finset.sum_le_sum
            intro i hi
            rw [hpartsToD i]
            simpa [Real.norm_eq_abs] using
              (norm_integral_le_integral_norm
                (fun yw => component i yw * fderiv ℝ cutoff yw
                  (0, EuclideanSpace.single i 1))
                (μ := volume.restrict D))
      _ ≤ ∑ i : Fin d, ∫ yw in D,
          ‖Fδ (sample yw)‖ * (3 * Cϕ / ε ^ 2) ∂volume := by
            apply Finset.sum_le_sum
            intro i hi
            have hupper : IntegrableOn
                (fun yw => ‖Fδ (sample yw)‖ * (3 * Cϕ / ε ^ 2)) D volume :=
              hnormIntegrableD.mul_const _
            apply integral_mono ((hrightIntegrable i).integrableOn.norm) hupper
            intro yw
            by_cases hyw : yw ∈ D
            · exact hpointwise i yw hyw
            · change ‖component i yw *
                (fderiv ℝ cutoff yw) (0, EuclideanSpace.single i 1)‖ ≤ _
              rw [hzeroCutoffDeriv i yw hyw]
              simp only [mul_zero, norm_zero]
              positivity
      _ = (d : ℝ) * (3 * Cϕ / ε ^ 2) *
          ∫ yw in D, ‖Fδ (sample yw)‖ ∂volume := by
            calc
              _ = ∑ i : Fin d, (3 * Cϕ / ε ^ 2) *
                    ∫ yw in D, ‖Fδ (sample yw)‖ ∂volume := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  rw [show (fun yw => ‖Fδ (sample yw)‖ * (3 * Cϕ / ε ^ 2)) =
                    fun yw => (3 * Cϕ / ε ^ 2) * ‖Fδ (sample yw)‖ by
                      funext yw; ring]
                  rw [integral_const_mul]
              _ = (d : ℝ) * (3 * Cϕ / ε ^ 2) *
                    ∫ yw in D, ‖Fδ (sample yw)‖ ∂volume := by
                  simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hpow : ε ^ (-2 : ℝ) ≤ ε ^ (-(d : ℝ) - 2) := by
    apply Real.rpow_le_rpow_of_exponent_ge hε (le_of_lt hε1)
    norm_num
  have hgapPow : 1 ≤ gap ^ d := one_le_pow₀ hgap₁
  have hcoeff : (d : ℝ) * (3 * Cϕ / ε ^ 2) ≤
      (3 * (d + 1)) * Cϕ * ε ^ (-(d : ℝ) - 2) * gap ^ d := by
    have hdim : (d : ℝ) ≤ d + 1 := by exact_mod_cast Nat.le_succ d
    have hepspos : 0 < ε ^ (-2 : ℝ) := Real.rpow_pos_of_pos hε _
    have htargetpos : 0 ≤ ε ^ (-(d : ℝ) - 2) :=
      (Real.rpow_pos_of_pos hε _).le
    have hpow2 : ε ^ (-2 : ℝ) = (ε ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num,
        Real.rpow_neg (le_of_lt hε)]
      congr 1
      exact Real.rpow_natCast ε 2
    have hbase : 3 * Cϕ / ε ^ 2 = 3 * Cϕ * ε ^ (-2 : ℝ) := by
      rw [hpow2]
      field_simp
    rw [hbase]
    have hpowGap : ε ^ (-2 : ℝ) ≤ ε ^ (-(d : ℝ) - 2) * gap ^ d := by
      calc
        ε ^ (-2 : ℝ) ≤ ε ^ (-(d : ℝ) - 2) := hpow
        _ ≤ ε ^ (-(d : ℝ) - 2) * gap ^ d :=
          le_mul_of_one_le_right htargetpos hgapPow
    calc
      (d : ℝ) * (3 * Cϕ * ε ^ (-2 : ℝ)) ≤
          (d + 1) * (3 * Cϕ) * ε ^ (-2 : ℝ) := by
            calc
              (d : ℝ) * (3 * Cϕ * ε ^ (-2 : ℝ)) =
                  ((d : ℝ) * (3 * Cϕ)) * ε ^ (-2 : ℝ) := by ring
              _ ≤ ((d : ℝ) + 1) * (3 * Cϕ) * ε ^ (-2 : ℝ) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hdim (by positivity)) (le_of_lt hepspos)
      _ ≤ (d + 1) * (3 * Cϕ) *
          (ε ^ (-(d : ℝ) - 2) * gap ^ d) := by
            exact mul_le_mul_of_nonneg_left hpowGap (by positivity)
      _ = (3 * (d + 1)) * Cϕ * ε ^ (-(d : ℝ) - 2) * gap ^ d := by ring
  have hsampleBound : |∫ yw in D, divF yw * cutoff yw ∂volume| ≤
      (3 * (d + 1)) * Cϕ * ε ^ (-(d : ℝ) - 2) * gap ^ d *
        ∫ yw in D, ‖Fδ (sample yw)‖ ∂volume := by
    calc
      _ ≤ (d : ℝ) * (3 * Cϕ / ε ^ 2) *
          ∫ yw in D, ‖Fδ (sample yw)‖ ∂volume := hbound
      _ ≤ _ := by
          exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have hcoarse :
      |∫ yw in hpiDivergenceSampleDomain ε (t - s) τ x,
        hpiDivergenceSampleDivF Fδ (τ * t + (1 - τ) * s) yw *
          hpiDivergenceSampleCutoff ε (t - s) τ x ϕ yw ∂volume| ≤
      (3 * (d + 1)) * Cϕ * ε ^ (-(d : ℝ) - 2) * (t - s) ^ d *
        ∫ yw in hpiDivergenceSampleDomain ε (t - s) τ x,
          hpiDivergenceSampleForceNorm Fδ (τ * t + (1 - τ) * s) yw ∂volume := by
    change |∫ yw in D, divF yw * cutoff yw ∂volume| ≤
      (3 * (d + 1)) * Cϕ * ε ^ (-(d : ℝ) - 2) * gap ^ d *
        ∫ yw in D, ‖Fδ (sample yw)‖ ∂volume
    exact hsampleBound
  have hsharp :
      |∫ yw in hpiDivergenceSampleDomain ε (t - s) τ x,
        hpiDivergenceSampleDivF Fδ (τ * t + (1 - τ) * s) yw *
          hpiDivergenceSampleCutoff ε (t - s) τ x ϕ yw ∂volume| ≤
      (d : ℝ) * (3 * Cϕ / ε ^ 2) *
        ∫ yw in hpiDivergenceSampleDomain ε (t - s) τ x,
          hpiDivergenceSampleForceNorm Fδ (τ * t + (1 - τ) * s) yw ∂volume := by
    change |∫ yw in D, divF yw * cutoff yw ∂volume| ≤
      (d : ℝ) * (3 * Cϕ / ε ^ 2) *
        ∫ yw in D, ‖Fδ (sample yw)‖ ∂volume
    exact hbound
  exact ⟨hcoarse, hsharp⟩

set_option linter.unusedVariables false in
/-- The divergence step in the proof of the kinetic Poincaré inequality with error. The sharp
fourfold divergence estimate needed by the kinetic Poincaré inequality with error after the spatial
Jacobian. -/
theorem hpiDivergenceBoundForHPI {d : ℕ} :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
      (Cϕ : ℝ) (hCϕ : 0 < Cϕ)
      (Fδ : ℝ × GKEK.Phase d → GKEK.Pos d) (U' : Set (ℝ × GKEK.Phase d))
      (hU' : IsOpen U') (hFδ : ContDiffOn ℝ 1 Fδ U')
      (hFδInt : IntegrableOn (fun z => ‖Fδ z‖) U' volume)
      (ϕ : GKEK.Phase d → ℝ) (hϕsmooth : ContDiff ℝ (∞ : ℕ∞ω) ϕ)
      (hϕsupport : tsupport ϕ ⊆
        {w : GKEK.Phase d | ‖w.q‖ ≤ 1 ∧ ‖w.p‖ ≤ 1})
      (hϕgrad : ∀ w, ‖fderiv ℝ ϕ w‖ ≤ Cϕ / ε)
      (η : ℝ) (hη : 0 < η) (hη1 : η < 1),
      let B₁ : Set (GKEK.Pos d) := Metric.ball 0 1
      let B₂ : Set (GKEK.Pos d) := Metric.ball 0 2
      let B₃ : Set (GKEK.Pos d) := Metric.ball 0 3
      let D : ℝ → ℝ → ℝ → GKEK.Pos d → Set (GKEK.Pos d × GKEK.Pos d) :=
        fun t s τ x => {yw | yw.1 ∈ B₂ ∧ yw.2 ∈ B₃ ∧
          yw.1 - (τ * (t - s)) • yw.2 ∈ B₁ ∧
          ε⁻¹ • (yw.1 - x + ((1 - τ) * (t - s)) • yw.2) ∈ B₁}
      let divFδ : ℝ × GKEK.Phase d → ℝ := fun z =>
        ∑ i : Fin d, fderiv ℝ (fun p : GKEK.Pos d =>
          Fδ (z.1, GKEK.Phase.mk z.2.q p) i) z.2.p (EuclideanSpace.single i 1)
      let K : Set (ℝ × GKEK.Phase d) :=
        {z | -3 ≤ z.1 ∧ z.1 ≤ -η ∧ ‖z.2.q‖ ≤ 2 ∧ ‖z.2.p‖ ≤ 3}
      K ⊆ U' →
                  ∫ t in Set.Ioc (-1 : ℝ) (-η), ∫ s in Set.Ioc (-3 : ℝ) (-2),
            ∫ τ in Set.Icc (0 : ℝ) 1, ∫ x in B₁,
              (t - s) ^ d *
                |∫ yw in D t s τ x,
                  divFδ (τ * t + (1 - τ) * s, GKEK.Phase.mk yw.1 yw.2) *
                    ϕ (GKEK.Phase.mk
                      (ε⁻¹ • (yw.1 - x + ((1 - τ) * (t - s)) • yw.2))
                      (yw.1 - (τ * (t - s)) • yw.2)) ∂volume| ∂volume ∂volume ∂volume ∂volume ≤
            (C * Cϕ / ε ^ 2) *
              ∫ z in U', ‖Fδ z‖ ∂volume := by
  classical
  let Bball : Set (GKEK.Pos d) := Metric.ball 0 1
  let m : ℝ := ((volume : Measure (GKEK.Pos d)) Bball).toReal
  let C : ℝ := 6 * (d + 1) * (3 : ℝ) ^ d * (1 + m)
  have hballFinite : (volume : Measure (GKEK.Pos d)) Bball < (∞ : ENNReal) := by
    exact lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (measure_closedBall_lt_top :
        (volume : Measure (GKEK.Pos d)) (Metric.closedBall 0 1) < (∞ : ENNReal))
  have hm : 0 ≤ m := by positivity
  have hballMass : (volume : Measure (GKEK.Pos d)) Bball = ENNReal.ofReal m := by
    dsimp [m]
    exact (ENNReal.ofReal_toReal hballFinite.ne).symm
  have hCpos : 0 < C := by positivity
  refine ⟨C, hCpos, ?_⟩
  intro ε hε hε1 Cϕ hCϕ Fδ U' hU' hFδ hFδInt ϕ hϕsmooth hϕsupport hϕgrad
    η hη hη1
  let B₁ : Set (GKEK.Pos d) := Metric.ball 0 1
  let B₂ : Set (GKEK.Pos d) := Metric.ball 0 2
  let B₃ : Set (GKEK.Pos d) := Metric.ball 0 3
  let D : ℝ → ℝ → ℝ → GKEK.Pos d → Set (GKEK.Pos d × GKEK.Pos d) := fun t s τ x =>
    {yw | yw.1 ∈ B₂ ∧ yw.2 ∈ B₃ ∧
      yw.1 - (τ * (t - s)) • yw.2 ∈ B₁ ∧
      ε⁻¹ • (yw.1 - x + ((1 - τ) * (t - s)) • yw.2) ∈ B₁}
  let divFδ : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∑ i : Fin d, fderiv ℝ (fun p : GKEK.Pos d =>
      Fδ (z.1, GKEK.Phase.mk z.2.q p) i) z.2.p (EuclideanSpace.single i 1)
  let K : Set (ℝ × GKEK.Phase d) :=
    {z | -3 ≤ z.1 ∧ z.1 ≤ -η ∧ ‖z.2.q‖ ≤ 2 ∧ ‖z.2.p‖ ≤ 3}
  change K ⊆ U' → _
  intro hKU
  suffices hOuter : True ∧ _ from hOuter.2
  constructor
  · trivial
  · let E : Set (GKEK.Pos d × GKEK.Pos d) :=
      Metric.closedBall 0 2 ×ˢ Metric.closedBall 0 3
    have hKclosed : IsClosed K := by
      have htimeLower : IsClosed {z : ℝ × GKEK.Phase d | (-3 : ℝ) ≤ z.1} :=
        isClosed_le continuous_const continuous_fst
      have htimeUpper : IsClosed {z : ℝ × GKEK.Phase d | z.1 ≤ -η} :=
        isClosed_le continuous_fst continuous_const
      have hqcont : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) :=
        hpiDivergencePhaseQContinuous.comp continuous_snd
      have hpcont : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) :=
        hpiDivergencePhasePContinuous.comp continuous_snd
      have hqclosed : IsClosed {z : ℝ × GKEK.Phase d | ‖z.2.q‖ ≤ 2} :=
        isClosed_le (continuous_norm.comp hqcont) continuous_const
      have hpclosed : IsClosed {z : ℝ × GKEK.Phase d | ‖z.2.p‖ ≤ 3} :=
        isClosed_le (continuous_norm.comp hpcont) continuous_const
      have hEq : K = {z | -3 ≤ z.1} ∩
          ({z | z.1 ≤ -η} ∩ ({z | ‖z.2.q‖ ≤ 2} ∩ {z | ‖z.2.p‖ ≤ 3})) := by
        ext z
        simp [K]
      rw [hEq]
      exact htimeLower.inter (htimeUpper.inter (hqclosed.inter hpclosed))
    have hdivCont : ContinuousOn divFδ K := by
      simpa [divFδ] using hpiDivergenceContinuousOn Fδ U' hU' hFδ K hKU
    obtain ⟨gDiv, hgDiv⟩ :=
      hpiDivergenceContinuousExtension K hKclosed divFδ hdivCont
    let divExt : ℝ × GKEK.Phase d → ℝ := gDiv
    have hdivExtCont : Continuous divExt := gDiv.continuous
    have hdivExtEq (z : ℝ × GKEK.Phase d) (hz : z ∈ K) :
        divExt z = divFδ z := hgDiv z hz
    have hFcont : ContinuousOn Fδ U' := by
      intro z hz
      exact (hFδ.contDiffAt (hU'.mem_nhds hz)).continuousAt.continuousWithinAt
    have hnormCont : ContinuousOn (fun z => ‖Fδ z‖) K :=
      continuous_norm.comp_continuousOn (hFcont.mono hKU)
    obtain ⟨gForce, hgForce⟩ :=
      hpiDivergenceContinuousExtension K hKclosed (fun z => ‖Fδ z‖) hnormCont
    let forceExt : ℝ × GKEK.Phase d → ℝ := fun z => max 0 (gForce z)
    have hforceExtCont : Continuous forceExt := continuous_const.max gForce.continuous
    have hforceExtNonneg (z : ℝ × GKEK.Phase d) : 0 ≤ forceExt z :=
      le_max_left _ _
    have hforceExtEq (z : ℝ × GKEK.Phase d) (hz : z ∈ K) :
        forceExt z = ‖Fδ z‖ := by
      dsimp [forceExt]
      rw [hgForce z hz]
      exact max_eq_right (norm_nonneg _)
    let Hbox : ℝ → ℝ := fun σ =>
      ∫ yw in E, forceExt (σ, GKEK.Phase.mk yw.1 yw.2) ∂volume
    have hHboxCont : Continuous Hbox := by
      simpa [Hbox, E] using hpiDivergenceForceBoxContinuous forceExt hforceExtCont
    have hHboxNonneg (σ : ℝ) : 0 ≤ Hbox σ :=
      setIntegral_nonneg_of_ae
        (ae_of_all _ fun yw => hforceExtNonneg (σ, GKEK.Phase.mk yw.1 yw.2))
    let Pair : ℝ × (ℝ × (ℝ × GKEK.Pos d)) → ℝ := fun p =>
      ∫ yw in E,
        divExt (p.2.2.1 * p.1 + (1 - p.2.2.1) * p.2.1,
          GKEK.Phase.mk yw.1 yw.2) *
          ϕ (hpiDivergenceCutoffMap ε (p.1 - p.2.1)
            p.2.2.1 p.2.2.2 yw) ∂volume
    have hPairCont : Continuous Pair := by
      simpa [Pair, E] using hpiDivergencePairingContinuous ε ϕ hϕsmooth.continuous
        divExt hdivExtCont
    let A : ℝ × (ℝ × (ℝ × GKEK.Pos d)) → ℝ := fun p =>
      (p.1 - p.2.1) ^ d * |Pair p|
    have hACont : Continuous A := by
      dsimp [A]
      fun_prop
    let coeff : ℝ := (d : ℝ) * (3 * Cϕ / ε ^ 2)
    let boxFactor : ℝ := (3 : ℝ) ^ d
    let H : ℝ → ℝ := fun σ => coeff * boxFactor * Hbox σ
    have hHCont : Continuous H := continuous_const.mul hHboxCont
    have hHNonneg (σ : ℝ) (hσ : σ ∈ Set.Icc (-3 : ℝ) (-η)) : 0 ≤ H σ := by
      dsimp [H]
      positivity
    have hsamplePairControl : ∀ t ∈ Set.Ioc (-1 : ℝ) (-η),
        ∀ s ∈ Set.Ioc (-3 : ℝ) (-2), ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        ∀ x ∈ B₁,
          (∫ yw in D t s τ x,
            divFδ (τ * t + (1 - τ) * s, GKEK.Phase.mk yw.1 yw.2) *
              ϕ (GKEK.Phase.mk
                (ε⁻¹ • (yw.1 - x + ((1 - τ) * (t - s)) • yw.2))
                (yw.1 - (τ * (t - s)) • yw.2)) ∂volume) =
              Pair (t, (s, (τ, x))) ∧
          A (t, (s, (τ, x))) ≤ H (τ * t + (1 - τ) * s) := by
      intro t ht s hs τ hτ x hx
      let σ : ℝ := τ * t + (1 - τ) * s
      let cutoff : GKEK.Pos d × GKEK.Pos d → ℝ := fun yw =>
        ϕ (hpiDivergenceCutoffMap ε (t - s) τ x yw)
      have hgap₁ : 1 ≤ t - s := by
        rcases ht with ⟨htlo, hthi⟩
        rcases hs with ⟨hslo, hshi⟩
        linarith
      have hgap₃ : t - s ≤ 3 := by
        rcases ht with ⟨htlo, hthi⟩
        rcases hs with ⟨hslo, hshi⟩
        linarith
      have hgap0 : 0 ≤ t - s := by linarith
      have hσlo : -3 ≤ σ := by
        dsimp [σ]
        have htlo : -3 ≤ t := by rcases ht with ⟨a, b⟩; linarith
        have hslo : -3 ≤ s := by rcases hs with ⟨a, b⟩; linarith
        have h1τ : 0 ≤ 1 - τ := by linarith [hτ.1, hτ.2]
        calc
          -3 = τ * (-3) + (1 - τ) * (-3) := by ring
          _ ≤ τ * t + (1 - τ) * s :=
            add_le_add (mul_le_mul_of_nonneg_left htlo hτ.1)
              (mul_le_mul_of_nonneg_left hslo h1τ)
      have hσhi : σ ≤ -η := by
        dsimp [σ]
        have hshi : s ≤ -η := by rcases hs with ⟨a, b⟩; linarith [hη1]
        have h1τ : 0 ≤ 1 - τ := by linarith [hτ.1, hτ.2]
        calc
          τ * t + (1 - τ) * s ≤ τ * (-η) + (1 - τ) * (-η) :=
            add_le_add (mul_le_mul_of_nonneg_left ht.2 hτ.1)
              (mul_le_mul_of_nonneg_left hshi h1τ)
          _ = -η := by ring
      have hsampleMaps : Set.MapsTo
          (fun yw : GKEK.Pos d × GKEK.Pos d => (σ, GKEK.Phase.mk yw.1 yw.2)) E K := by
        intro yw hyw
        rcases hyw with ⟨hy, hw⟩
        have hyNorm : ‖yw.1‖ ≤ 2 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hy
        have hwNorm : ‖yw.2‖ ≤ 3 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hw
        exact ⟨hσlo, hσhi,
          by simpa [GKEK.Phase.q, GKEK.Phase.mk, WithLp.ofLp_toLp] using hyNorm,
          by simpa [GKEK.Phase.p, GKEK.Phase.mk, WithLp.ofLp_toLp] using hwNorm⟩
      have hDE : D t s τ x ⊆ E := by
        intro yw hyw
        rcases hyw with ⟨hy, hw, -, -⟩
        exact ⟨Metric.ball_subset_closedBall hy, Metric.ball_subset_closedBall hw⟩
      have hDopen : IsOpen (D t s τ x) := by
        have hDset : D t s τ x =
            {yw | yw.1 ∈ B₂} ∩ ({yw | yw.2 ∈ B₃} ∩
              ({yw | yw.1 - (τ * (t - s)) • yw.2 ∈ B₁} ∩
                {yw | ε⁻¹ • (yw.1 - x + ((1 - τ) * (t - s)) • yw.2) ∈ B₁})) := by
          ext yw
          simp [D]
        rw [hDset]
        have hy : Continuous (fun yw : GKEK.Pos d × GKEK.Pos d => yw.1) := continuous_fst
        have hw : Continuous (fun yw : GKEK.Pos d × GKEK.Pos d => yw.2) := continuous_snd
        have hp : Continuous (fun yw : GKEK.Pos d × GKEK.Pos d =>
            yw.1 - (τ * (t - s)) • yw.2) := by fun_prop
        have hq : Continuous (fun yw : GKEK.Pos d × GKEK.Pos d =>
            ε⁻¹ • (yw.1 - x + ((1 - τ) * (t - s)) • yw.2)) := by fun_prop
        exact (Metric.isOpen_ball.preimage hy).inter
          ((Metric.isOpen_ball.preimage hw).inter
            ((Metric.isOpen_ball.preimage hp).inter (Metric.isOpen_ball.preimage hq)))
      have hDmeas : MeasurableSet (D t s τ x) := hDopen.measurableSet
      have hcutoffSupport :
          Function.support cutoff ⊆ D t s τ x := by
        intro yw hyw
        have hmap := hpiDivergenceCutoffSupportSubset ε (t - s) τ x ϕ
          hϕsmooth hϕsupport hε hε1 hgap₁ hτ hx
          (by simpa [cutoff, Function.mem_support] using hyw)
        simpa [D, B₁, B₂, B₃] using hmap
      have hcutoffZero (yw : GKEK.Pos d × GKEK.Pos d) (hyw : yw ∉ D t s τ x) :
          cutoff yw = 0 := by
        by_contra hne
        exact hyw (hcutoffSupport (by simpa [Function.mem_support] using hne))
      have hsampleContinuous :
          Continuous (fun yw : GKEK.Pos d × GKEK.Pos d =>
            (σ, GKEK.Phase.mk yw.1 yw.2)) := by
        exact continuous_const.prodMk hpiDivergencePhaseMkContinuous
      let fExt : GKEK.Pos d × GKEK.Pos d → ℝ := fun yw =>
        divExt (σ, GKEK.Phase.mk yw.1 yw.2) * cutoff yw
      have hpairEq :
          (∫ yw in D t s τ x,
            divFδ (σ, GKEK.Phase.mk yw.1 yw.2) * cutoff yw ∂volume) =
            Pair (t, (s, (τ, x))) := by
        calc
          _ = ∫ yw in D t s τ x, fExt yw ∂volume := by
            apply setIntegral_congr_fun hDmeas
            intro yw hyw
            have hKmem : (σ, GKEK.Phase.mk yw.1 yw.2) ∈ K := hsampleMaps (hDE hyw)
            exact congrArg (fun r : ℝ => r * cutoff yw) (hdivExtEq _ hKmem).symm
          _ = ∫ yw in E, fExt yw ∂volume := by
            have hDwhole : (∫ yw in D t s τ x, fExt yw ∂volume) =
                ∫ yw, fExt yw ∂volume :=
              setIntegral_eq_integral_of_forall_compl_eq_zero (fun yw hyw => by
                simp [fExt, hcutoffZero yw hyw])
            have hEwhole : (∫ yw in E, fExt yw ∂volume) =
                ∫ yw, fExt yw ∂volume :=
              setIntegral_eq_integral_of_forall_compl_eq_zero (fun yw hyw => by
                have hywD : yw ∉ D t s τ x := fun hmem => hyw (hDE hmem)
                simp [fExt, hcutoffZero yw hywD])
            exact hDwhole.trans hEwhole.symm
          _ = Pair (t, (s, (τ, x))) := by
            simp [Pair, fExt, E, σ, cutoff, hpiDivergenceCutoffMap]
      have hforceSampleContinuous : Continuous
          (fun yw : GKEK.Pos d × GKEK.Pos d =>
            forceExt (σ, GKEK.Phase.mk yw.1 yw.2)) :=
        hforceExtCont.comp hsampleContinuous
      have hforceEInt : IntegrableOn
          (fun yw : GKEK.Pos d × GKEK.Pos d =>
            forceExt (σ, GKEK.Phase.mk yw.1 yw.2)) E volume :=
        hforceSampleContinuous.continuousOn.integrableOn_compact
          ((isCompact_closedBall (0 : GKEK.Pos d) 2).prod
            (isCompact_closedBall (0 : GKEK.Pos d) 3))
      have hforceDE :
          (∫ yw in D t s τ x,
            hpiDivergenceSampleForceNorm Fδ (t * τ + (1 - τ) * s) yw ∂volume) ≤ Hbox σ := by
        have hforceEq :
            (∫ yw in D t s τ x,
              hpiDivergenceSampleForceNorm Fδ (t * τ + (1 - τ) * s) yw ∂volume) =
              ∫ yw in D t s τ x,
                forceExt (σ, GKEK.Phase.mk yw.1 yw.2) ∂volume := by
          apply setIntegral_congr_fun hDmeas
          intro yw hyw
          have hKmem : (σ, GKEK.Phase.mk yw.1 yw.2) ∈ K := hsampleMaps (hDE hyw)
          have hσeq : t * τ + (1 - τ) * s = σ := by dsimp [σ]; ring
          rw [hσeq]
          exact (hforceExtEq _ hKmem).symm
        calc
          _ = ∫ yw in D t s τ x,
                forceExt (σ, GKEK.Phase.mk yw.1 yw.2) ∂volume := by
                  exact hforceEq
          _ ≤ ∫ yw in E, forceExt (σ, GKEK.Phase.mk yw.1 yw.2) ∂volume :=
            setIntegral_mono_set hforceEInt
              (ae_of_all _ fun yw => hforceExtNonneg (σ, GKEK.Phase.mk yw.1 yw.2))
              (ae_of_all _ hDE)
          _ = Hbox σ := rfl
      have hforceDE' :
          (∫ yw in D t s τ x,
            hpiDivergenceSampleForceNorm Fδ σ yw ∂volume) ≤ Hbox σ := by
        calc
          _ = ∫ yw in D t s τ x,
                hpiDivergenceSampleForceNorm Fδ (t * τ + (1 - τ) * s) yw ∂volume := by
                  apply setIntegral_congr_fun hDmeas
                  intro yw hyw
                  congr 1
                  dsimp [σ]
                  ring
          _ ≤ Hbox σ := hforceDE
      have hgapPow : (t - s) ^ d ≤ (3 : ℝ) ^ d := by
        exact pow_le_pow_left₀ (by linarith) hgap₃ d
      have hpairBound0 := (hpiDivergenceSamplePairingBound ε hε hε1 Cϕ hCϕ
        Fδ U' hU' hFδ ϕ hϕsmooth hϕsupport hϕgrad η hη hη1 hKU
        t s τ ht hs hτ x hx).2
      have hpairBound :
          |∫ yw in D t s τ x,
              divFδ (σ, GKEK.Phase.mk yw.1 yw.2) * cutoff yw ∂volume| ≤
            (d : ℝ) * (3 * Cϕ / ε ^ 2) *
              ∫ yw in D t s τ x,
                hpiDivergenceSampleForceNorm Fδ σ yw ∂volume := by
        change |∫ yw in hpiDivergenceSampleDomain ε (t - s) τ x,
            hpiDivergenceSampleDivF Fδ σ yw *
              hpiDivergenceSampleCutoff ε (t - s) τ x ϕ yw ∂volume| ≤
          (d : ℝ) * (3 * Cϕ / ε ^ 2) *
            ∫ yw in hpiDivergenceSampleDomain ε (t - s) τ x,
              hpiDivergenceSampleForceNorm Fδ σ yw ∂volume
        simpa [σ] using hpairBound0
      have hcoeffNonneg : 0 ≤ coeff := by positivity
      have hpowNonneg : 0 ≤ (t - s) ^ d := by positivity
      have hforceNonneg : 0 ≤
          ∫ yw in D t s τ x,
            hpiDivergenceSampleForceNorm Fδ σ yw ∂volume := by
        exact setIntegral_nonneg_of_ae (ae_of_all _ fun yw => norm_nonneg _)
      have hAeq : A (t, (s, (τ, x))) =
          (t - s) ^ d * |∫ yw in D t s τ x,
            divFδ (σ, GKEK.Phase.mk yw.1 yw.2) * cutoff yw ∂volume| := by
        dsimp [A]
        rw [hpairEq]
      refine ⟨?_, ?_⟩
      · simpa [cutoff, hpiDivergenceCutoffMap, GKEK.Phase.mk] using hpairEq
      · calc
        A (t, (s, (τ, x))) ≤ coeff * ((t - s) ^ d) *
            ∫ yw in D t s τ x,
              hpiDivergenceSampleForceNorm Fδ σ yw ∂volume := by
          rw [hAeq]
          calc
            _ ≤ (t - s) ^ d *
                ((d : ℝ) * (3 * Cϕ / ε ^ 2) *
                  ∫ yw in D t s τ x,
                    hpiDivergenceSampleForceNorm Fδ σ yw ∂volume) :=
              mul_le_mul_of_nonneg_left hpairBound hpowNonneg
            _ = _ := by dsimp [coeff]; ring
        _ ≤ coeff * boxFactor * Hbox σ := by
          calc
            coeff * (t - s) ^ d *
                ∫ yw in D t s τ x,
                  hpiDivergenceSampleForceNorm Fδ σ yw ∂volume
              ≤ coeff * boxFactor *
                  ∫ yw in D t s τ x,
                    hpiDivergenceSampleForceNorm Fδ σ yw ∂volume := by
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hgapPow hcoeffNonneg) hforceNonneg
            _ ≤ coeff * boxFactor * Hbox σ :=
                mul_le_mul_of_nonneg_left hforceDE' (by positivity)
        _ = H σ := by rfl
    have hhle : ∀ t ∈ Set.Ioc (-1 : ℝ) (-η),
        ∀ s ∈ Set.Ioc (-3 : ℝ) (-2), ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        ∀ x ∈ B₁, A (t, (s, (τ, x))) ≤ H (τ * t + (1 - τ) * s) := by
      intro t ht s hs τ hτ x hx
      exact (hsamplePairControl t ht s hs τ hτ x hx).2
    have hparameter := hpi_integral_parameters_le_time_mix η A hACont H hHCont hhle
    have htime := hpi_integral_time_mix_le η hη H hHCont hHNonneg
    have hbox := hpi_integral_timePhase_closed_box η forceExt hforceExtCont
    have hKforce :
        (∫ z in K, ‖Fδ z‖ ∂volume) ≤ ∫ z in U', ‖Fδ z‖ ∂volume :=
      setIntegral_mono_set hFδInt
        (ae_of_all _ fun z => norm_nonneg (Fδ z)) (ae_of_all _ hKU)
    have hHboxIntegral :
        (∫ σ in Set.Icc (-3 : ℝ) (-η), Hbox σ ∂volume) ≤
          ∫ z in U', ‖Fδ z‖ ∂volume := by
      calc
        _ = ∫ z in K, forceExt z ∂volume := by
          change (∫ σ in Set.Icc (-3 : ℝ) (-η),
            ∫ yw in E, forceExt (σ, GKEK.Phase.mk yw.1 yw.2) ∂volume ∂volume) = _
          exact hbox
        _ = ∫ z in K, ‖Fδ z‖ ∂volume := by
          apply setIntegral_congr_fun hKclosed.measurableSet
          intro z hz
          exact hforceExtEq z hz
        _ ≤ ∫ z in U', ‖Fδ z‖ ∂volume := hKforce
    have htime' :
        (∫ t in Set.Ioc (-1 : ℝ) (-η),
          ∫ s in Set.Ioc (-3 : ℝ) (-2),
            ∫ τ in Set.Icc (0 : ℝ) 1, H (τ * t + (1 - τ) * s) ∂volume ∂volume ∂volume) ≤
          2 * coeff * boxFactor * ∫ z in U', ‖Fδ z‖ ∂volume := by
      calc
        _ ≤ 2 * ∫ σ in Set.Icc (-3 : ℝ) (-η), H σ ∂volume := htime
        _ = 2 * (coeff * boxFactor *
            ∫ σ in Set.Icc (-3 : ℝ) (-η), Hbox σ ∂volume) := by
          congr 1
          dsimp [H]
          rw [integral_const_mul]
        _ ≤ 2 * coeff * boxFactor * ∫ z in U', ‖Fδ z‖ ∂volume := by
          have hcoeff : 0 ≤ coeff := by positivity
          have hboxFactor : 0 ≤ boxFactor := by positivity
          have htwo : 0 ≤ (2 : ℝ) := by norm_num
          have hmul := mul_le_mul_of_nonneg_left hHboxIntegral
            (mul_nonneg htwo (mul_nonneg hcoeff hboxFactor))
          simpa [mul_assoc] using hmul
    have hcoeffFinal : m * (2 * coeff * boxFactor) ≤ C * Cϕ / ε ^ 2 := by
      have hdm : m * (d : ℝ) ≤ (d + 1) * (1 + m) := by
        have hd : 0 ≤ (d : ℝ) := by positivity
        nlinarith [mul_nonneg hm hd]
      have hbase : 0 ≤ 6 * Cϕ / ε ^ 2 * (3 : ℝ) ^ d := by positivity
      calc
        m * (2 * coeff * boxFactor) =
            (6 * Cϕ / ε ^ 2 * (3 : ℝ) ^ d) * (m * (d : ℝ)) := by
              dsimp [coeff]
              ring
        _ ≤ (6 * Cϕ / ε ^ 2 * (3 : ℝ) ^ d) * ((d + 1) * (1 + m)) :=
              mul_le_mul_of_nonneg_left hdm hbase
        _ = C * Cϕ / ε ^ 2 := by dsimp [C]; ring
    have hforceIntegralNonneg : 0 ≤ ∫ z in U', ‖Fδ z‖ ∂volume :=
      setIntegral_nonneg_of_ae (ae_of_all _ fun z => norm_nonneg (Fδ z))
    have htargetEq :
        (∫ t in Set.Ioc (-1 : ℝ) (-η),
          ∫ s in Set.Ioc (-3 : ℝ) (-2),
            ∫ τ in Set.Icc (0 : ℝ) 1,
              ∫ x in B₁,
                (t - s) ^ d *
                  |∫ yw in D t s τ x,
                    divFδ (τ * t + (1 - τ) * s, GKEK.Phase.mk yw.1 yw.2) *
                      ϕ (GKEK.Phase.mk
                        (ε⁻¹ • (yw.1 - x + ((1 - τ) * (t - s)) • yw.2))
                        (yw.1 - (τ * (t - s)) • yw.2)) ∂volume|
              ∂volume ∂volume ∂volume ∂volume) =
          ∫ t in Set.Ioc (-1 : ℝ) (-η),
            ∫ s in Set.Ioc (-3 : ℝ) (-2),
              ∫ τ in Set.Icc (0 : ℝ) 1,
                ∫ x in B₁, A (t, (s, (τ, x))) ∂volume ∂volume ∂volume ∂volume := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      have hcontrol := hsamplePairControl t ht s hs τ hτ x hx
      dsimp [A]
      rw [hcontrol.1]
    calc
      _ = ∫ t in Set.Ioc (-1 : ℝ) (-η),
            ∫ s in Set.Ioc (-3 : ℝ) (-2),
              ∫ τ in Set.Icc (0 : ℝ) 1,
                ∫ x in B₁, A (t, (s, (τ, x))) ∂volume ∂volume ∂volume ∂volume :=
          htargetEq
      _ ≤ m * ∫ t in Set.Ioc (-1 : ℝ) (-η),
            ∫ s in Set.Ioc (-3 : ℝ) (-2),
              ∫ τ in Set.Icc (0 : ℝ) 1, H (τ * t + (1 - τ) * s)
                ∂volume ∂volume ∂volume := by
          simpa [m, B₁, Bball] using hparameter
      _ ≤ m * (2 * coeff * boxFactor * ∫ z in U', ‖Fδ z‖ ∂volume) :=
        mul_le_mul_of_nonneg_left htime' hm
      _ ≤ (C * Cϕ / ε ^ 2) * ∫ z in U', ‖Fδ z‖ ∂volume := by
        calc
          m * (2 * coeff * boxFactor * ∫ z in U', ‖Fδ z‖ ∂volume) =
              (m * (2 * coeff * boxFactor)) * ∫ z in U', ‖Fδ z‖ ∂volume := by ring
          _ ≤ (C * Cϕ / ε ^ 2) *
              ∫ z in U', ‖Fδ z‖ ∂volume :=
            mul_le_mul_of_nonneg_right hcoeffFinal hforceIntegralNonneg
          _ = _ := by ring

set_option linter.unusedVariables false in
/-- The divergence step in the proof of the kinetic Poincaré inequality with error. The sample
pairing estimate and the sharper fourfold bound imply the stated divergence estimate at its original
`ε^(-(d+2))` scale. -/
theorem hpiDivergenceBound {d : ℕ} :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
      (Cϕ : ℝ) (hCϕ : 0 < Cϕ)
      (Fδ : ℝ × GKEK.Phase d → GKEK.Pos d) (U' : Set (ℝ × GKEK.Phase d))
      (hU' : IsOpen U') (hFδ : ContDiffOn ℝ 1 Fδ U')
      (hFδInt : IntegrableOn (fun z => ‖Fδ z‖) U' volume)
      (ϕ : GKEK.Phase d → ℝ) (hϕsmooth : ContDiff ℝ (∞ : ℕ∞ω) ϕ)
      (hϕsupport : tsupport ϕ ⊆
        {w : GKEK.Phase d | ‖w.q‖ ≤ 1 ∧ ‖w.p‖ ≤ 1})
      (hϕgrad : ∀ w, ‖fderiv ℝ ϕ w‖ ≤ Cϕ / ε)
      (η : ℝ) (hη : 0 < η) (hη1 : η < 1),
      let B₁ : Set (GKEK.Pos d) := Metric.ball 0 1
      let B₂ : Set (GKEK.Pos d) := Metric.ball 0 2
      let B₃ : Set (GKEK.Pos d) := Metric.ball 0 3
      let D : ℝ → ℝ → ℝ → GKEK.Pos d → Set (GKEK.Pos d × GKEK.Pos d) :=
        fun t s τ x => {yw | yw.1 ∈ B₂ ∧ yw.2 ∈ B₃ ∧
          yw.1 - (τ * (t - s)) • yw.2 ∈ B₁ ∧
          ε⁻¹ • (yw.1 - x + ((1 - τ) * (t - s)) • yw.2) ∈ B₁}
      let divFδ : ℝ × GKEK.Phase d → ℝ := fun z =>
        ∑ i : Fin d, fderiv ℝ (fun p : GKEK.Pos d =>
          Fδ (z.1, GKEK.Phase.mk z.2.q p) i) z.2.p (EuclideanSpace.single i 1)
      let K : Set (ℝ × GKEK.Phase d) :=
        {z | -3 ≤ z.1 ∧ z.1 ≤ -η ∧ ‖z.2.q‖ ≤ 2 ∧ ‖z.2.p‖ ≤ 3}
      K ⊆ U' →
        ((∀ t ∈ Set.Ioc (-1 : ℝ) (-η), ∀ s ∈ Set.Ioc (-3 : ℝ) (-2),
          ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ B₁,
            IntegrableOn (fun yw =>
              divFδ (τ * t + (1 - τ) * s, GKEK.Phase.mk yw.1 yw.2) *
                ϕ (GKEK.Phase.mk
                  (ε⁻¹ • (yw.1 - x + ((1 - τ) * (t - s)) • yw.2))
                  (yw.1 - (τ * (t - s)) • yw.2))) (D t s τ x) volume ∧
            |∫ yw in D t s τ x,
              divFδ (τ * t + (1 - τ) * s, GKEK.Phase.mk yw.1 yw.2) *
                ϕ (GKEK.Phase.mk
                  (ε⁻¹ • (yw.1 - x + ((1 - τ) * (t - s)) • yw.2))
                  (yw.1 - (τ * (t - s)) • yw.2)) ∂volume| ≤
              C * Cϕ * ε ^ (-(d : ℝ) - 2) * (t - s) ^ d *
                ∫ yw in D t s τ x,
                  ‖Fδ (τ * t + (1 - τ) * s, GKEK.Phase.mk yw.1 yw.2)‖ ∂volume) ∧
          ∫ t in Set.Ioc (-1 : ℝ) (-η), ∫ s in Set.Ioc (-3 : ℝ) (-2),
            ∫ τ in Set.Icc (0 : ℝ) 1, ∫ x in B₁,
              (t - s) ^ d *
                |∫ yw in D t s τ x,
                  divFδ (τ * t + (1 - τ) * s, GKEK.Phase.mk yw.1 yw.2) *
                    ϕ (GKEK.Phase.mk
                      (ε⁻¹ • (yw.1 - x + ((1 - τ) * (t - s)) • yw.2))
                      (yw.1 - (τ * (t - s)) • yw.2)) ∂volume| ∂volume ∂volume ∂volume ∂volume ≤
            C * Cϕ * ε ^ (-(d : ℝ) - 2) *
              ∫ z in U', ‖Fδ z‖ ∂volume) := by
  classical
  obtain ⟨Csharp, hCsharp, hOuter⟩ := hpiDivergenceBoundForHPI (d := d)
  let C : ℝ := max Csharp (3 * (d + 1))
  have hCpos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hCpos, ?_⟩
  intro ε hε hε1 Cϕ hCϕ Fδ U' hU' hFδ hFδInt ϕ hϕsmooth hϕsupport hϕgrad
    η hη hη1
  let B₁ : Set (GKEK.Pos d) := Metric.ball 0 1
  let B₂ : Set (GKEK.Pos d) := Metric.ball 0 2
  let B₃ : Set (GKEK.Pos d) := Metric.ball 0 3
  let D : ℝ → ℝ → ℝ → GKEK.Pos d → Set (GKEK.Pos d × GKEK.Pos d) := fun t s τ x =>
    {yw | yw.1 ∈ B₂ ∧ yw.2 ∈ B₃ ∧
      yw.1 - (τ * (t - s)) • yw.2 ∈ B₁ ∧
      ε⁻¹ • (yw.1 - x + ((1 - τ) * (t - s)) • yw.2) ∈ B₁}
  let divFδ : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∑ i : Fin d, fderiv ℝ (fun p : GKEK.Pos d =>
      Fδ (z.1, GKEK.Phase.mk z.2.q p) i) z.2.p (EuclideanSpace.single i 1)
  let K : Set (ℝ × GKEK.Phase d) :=
    {z | -3 ≤ z.1 ∧ z.1 ≤ -η ∧ ‖z.2.q‖ ≤ 2 ∧ ‖z.2.p‖ ≤ 3}
  change K ⊆ U' → _
  intro hKU
  constructor
  · intro t ht s hs τ hτ x hx
    have hInt := hpiDivergenceSampleIntegrable ε Fδ U' hU' hFδ
      ϕ hϕsmooth η hη hη1 hKU t s τ ht hs hτ x
    have hPair := (hpiDivergenceSamplePairingBound ε hε hε1 Cϕ hCϕ
      Fδ U' hU' hFδ ϕ hϕsmooth hϕsupport hϕgrad η hη hη1 hKU
      t s τ ht hs hτ x hx).1
    refine ⟨?_, ?_⟩
    · change IntegrableOn
        (fun yw => hpiDivergenceSampleDivF Fδ (τ * t + (1 - τ) * s) yw *
          hpiDivergenceSampleCutoff ε (t - s) τ x ϕ yw)
        (hpiDivergenceSampleDomain ε (t - s) τ x) volume
      exact hInt
    · have hCbase : 3 * (d + 1 : ℝ) ≤ C := by
        dsimp [C]
        exact le_max_right _ _
      have hgap : 0 ≤ t - s := by
        rcases ht with ⟨htlo, hthi⟩
        rcases hs with ⟨hslo, hshi⟩
        linarith
      have hI : 0 ≤ ∫ yw in hpiDivergenceSampleDomain ε (t - s) τ x,
          hpiDivergenceSampleForceNorm Fδ (τ * t + (1 - τ) * s) yw ∂volume :=
        setIntegral_nonneg_of_ae (ae_of_all _ fun yw => norm_nonneg _)
      have hcoefNonneg : 0 ≤ Cϕ * ε ^ (-(d : ℝ) - 2) * (t - s) ^ d *
          ∫ yw in hpiDivergenceSampleDomain ε (t - s) τ x,
            hpiDivergenceSampleForceNorm Fδ (τ * t + (1 - τ) * s) yw ∂volume := by
        positivity
      change |∫ yw in hpiDivergenceSampleDomain ε (t - s) τ x,
          hpiDivergenceSampleDivF Fδ (τ * t + (1 - τ) * s) yw *
            hpiDivergenceSampleCutoff ε (t - s) τ x ϕ yw ∂volume| ≤
        C * Cϕ * ε ^ (-(d : ℝ) - 2) * (t - s) ^ d *
          ∫ yw in hpiDivergenceSampleDomain ε (t - s) τ x,
            hpiDivergenceSampleForceNorm Fδ (τ * t + (1 - τ) * s) yw ∂volume
      calc
        _ ≤ 3 * (d + 1) * (Cϕ * ε ^ (-(d : ℝ) - 2) * (t - s) ^ d *
            ∫ yw in hpiDivergenceSampleDomain ε (t - s) τ x,
              hpiDivergenceSampleForceNorm Fδ (τ * t + (1 - τ) * s) yw ∂volume) := by
                simpa [mul_assoc] using hPair
        _ ≤ C * (Cϕ * ε ^ (-(d : ℝ) - 2) * (t - s) ^ d *
            ∫ yw in hpiDivergenceSampleDomain ε (t - s) τ x,
              hpiDivergenceSampleForceNorm Fδ (τ * t + (1 - τ) * s) yw ∂volume) :=
                mul_le_mul_of_nonneg_right hCbase hcoefNonneg
        _ = _ := by ring_nf
  · have hsharpBound := hOuter ε hε hε1 Cϕ hCϕ Fδ U' hU' hFδ hFδInt
      ϕ hϕsmooth hϕsupport hϕgrad η hη hη1 hKU
    have hCsharpLe : Csharp ≤ C := by dsimp [C]; exact le_max_left _ _
    have hexponent : -(d : ℝ) - 2 ≤ (-2 : ℝ) := by
      have hd : (0 : ℝ) ≤ (d : ℝ) := by positivity
      linarith
    have hpow := Real.rpow_le_rpow_of_exponent_ge hε hε1.le hexponent
    have hpowEq : ε ^ (-2 : ℝ) = (ε ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hε.le]
      congr 1
      exact Real.rpow_natCast ε 2
    have hscale : (ε ^ 2)⁻¹ ≤ ε ^ (-(d : ℝ) - 2) := by
      rw [← hpowEq]
      exact hpow
    have hcoef : Csharp * Cϕ / ε ^ 2 ≤
        C * Cϕ * ε ^ (-(d : ℝ) - 2) := by
      have hbase : Csharp * Cϕ ≤ C * Cϕ :=
        mul_le_mul_of_nonneg_right hCsharpLe hCϕ.le
      calc
        Csharp * Cϕ / ε ^ 2 = (Csharp * Cϕ) * (ε ^ 2)⁻¹ := by rw [div_eq_mul_inv]
        _ ≤ (C * Cϕ) * (ε ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hbase (inv_nonneg.mpr (by positivity))
        _ ≤ (C * Cϕ) * ε ^ (-(d : ℝ) - 2) :=
          mul_le_mul_of_nonneg_left hscale (mul_nonneg hCpos.le hCϕ.le)
        _ = C * Cϕ * ε ^ (-(d : ℝ) - 2) := by ring
    have hforceNonneg : 0 ≤ ∫ z in U', ‖Fδ z‖ ∂volume :=
      setIntegral_nonneg_of_ae (ae_of_all _ fun z => norm_nonneg (Fδ z))
    change (∫ t in Set.Ioc (-1 : ℝ) (-η),
        ∫ s in Set.Ioc (-3 : ℝ) (-2),
          ∫ τ in Set.Icc (0 : ℝ) 1, ∫ x in B₁,
            (t - s) ^ d *
              |∫ yw in D t s τ x,
                divFδ (τ * t + (1 - τ) * s, GKEK.Phase.mk yw.1 yw.2) *
                  ϕ (GKEK.Phase.mk
                    (ε⁻¹ • (yw.1 - x + ((1 - τ) * (t - s)) • yw.2))
                    (yw.1 - (τ * (t - s)) • yw.2)) ∂volume| ∂volume ∂volume ∂volume ∂volume) ≤
      C * Cϕ * ε ^ (-(d : ℝ) - 2) * ∫ z in U', ‖Fδ z‖ ∂volume
    calc
      _ ≤ (Csharp * Cϕ / ε ^ 2) * ∫ z in U', ‖Fδ z‖ ∂volume := hsharpBound
      _ ≤ (C * Cϕ * ε ^ (-(d : ℝ) - 2)) * ∫ z in U', ‖Fδ z‖ ∂volume :=
        mul_le_mul_of_nonneg_right hcoef hforceNonneg
      _ = _ := by ring

end


end GKEK.Internal.Regularity

end
