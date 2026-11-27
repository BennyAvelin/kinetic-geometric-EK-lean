/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.KineticOperator
public import GeometricKineticEK.Helper.Wells.EqThermalRescaled.TestDerivatives
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Rademacher

/-!
# Uniform operator bounds on compact derivative support
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff Laplacian NNReal ENNReal

namespace GKEK.Internal.Wells

private theorem separator_gradient_bound {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU : LocallyLipschitz U) (K : Set (GKEK.Pos d)) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, DifferentiableAt ℝ U x → ‖gradient U x‖ ≤ C := by
  classical
  have hcover : ∀ i : K, ∃ c : ℝ≥0, ∃ V : Set (GKEK.Pos d), IsOpen V ∧
      i.1 ∈ V ∧ LipschitzOnWith c U V := by
    intro i
    obtain ⟨c, t, ht, hLip⟩ := hU i.1
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ht
    exact ⟨c, Metric.ball i.1 r, Metric.isOpen_ball, Metric.mem_ball_self hr,
      hLip.mono hball⟩
  choose c V hVopen hxV hLip using hcover
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hVopen (by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
  let C : ℝ := ∑ i ∈ s, (c i).val
  refine ⟨C, ?_, ?_⟩
  · exact Finset.sum_nonneg fun i _ => (c i).2
  · intro x hx hdiff
    have hxcover : x ∈ ⋃ y ∈ s, V y := hs hx
    simp only [mem_iUnion, mem_iUnion] at hxcover
    obtain ⟨y, hy, hxy⟩ := hxcover
    have hgrad : ‖gradient U x‖ ≤ (c y : ℝ) := by
      rw [TauCeti.norm_gradient_eq_norm_fderiv]
      exact hdiff.hasFDerivAt.le_of_lipschitzOn ((hVopen y).mem_nhds hxy) (hLip y)
    have hle : (c y : ℝ) ≤ C := by
      dsimp [C]
      exact Finset.single_le_sum (fun z hz => (c z).2) hy
    exact hgrad.trans hle

private theorem separator_ae_differentiable_q {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) :
    ∀ᵐ x : GKEK.Phase d ∂(volume : Measure (GKEK.Phase d)),
      DifferentiableAt ℝ U x.q := by
  have hq : ∀ᵐ q : GKEK.Pos d ∂(volume : Measure (GKEK.Pos d)),
      DifferentiableAt ℝ U q := by
    have h := hU_lip.locallyLipschitzOn.ae_differentiableAt_of_mem
      (μ := (volume : Measure (GKEK.Pos d)))
      (s := (Set.univ : Set (GKEK.Pos d))) isOpen_univ
    filter_upwards [h] with q hq
    exact hq (mem_univ q)
  have hset : MeasurableSet {y : GKEK.Pos d × GKEK.Pos d |
      DifferentiableAt ℝ U y.1} := by
    exact (measurableSet_of_differentiableAt ℝ U).preimage measurable_fst
  have hprod : ∀ᵐ y : GKEK.Pos d × GKEK.Pos d
      ∂((volume : Measure (GKEK.Pos d)).prod volume),
      DifferentiableAt ℝ U y.1 := by
    rw [MeasureTheory.Measure.ae_prod_iff_ae_ae hset]
    filter_upwards [hq] with q hq
    filter_upwards [] with p
    exact hq
  let ofLp : GKEK.Phase d → GKEK.Pos d × GKEK.Pos d := WithLp.ofLp
  have hpres : MeasurePreserving ofLp (volume : Measure (GKEK.Phase d))
      ((volume : Measure (GKEK.Pos d)).prod volume) := by
    exact WithLp.volume_preserving_ofLp (GKEK.Pos d) (GKEK.Pos d)
  have hmap : ∀ᵐ y : GKEK.Pos d × GKEK.Pos d
      ∂((volume : Measure (GKEK.Phase d)).map ofLp),
      DifferentiableAt ℝ U y.1 := by
    rw [hpres.map_eq]
    exact hprod
  have hpreimage := (ae_map_iff hpres.measurable.aemeasurable hset).mp hmap
  filter_upwards [hpreimage] with x hx
  exact hx

private noncomputable def separator_momentumInclLinear {d : ℕ} :
    GKEK.Pos d →ₗ[ℝ] GKEK.Phase d :=
  (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).symm.toLinearMap.comp
    (LinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))

private noncomputable def separator_momentumIncl {d : ℕ} :
    GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  (separator_momentumInclLinear (d := d)).mkContinuous 1 (by
    intro p
    simp [separator_momentumInclLinear, WithLp.linearEquiv, WithLp.norm_toLp_snd])

private theorem separator_phase_mk_eq {d : ℕ} (x : GKEK.Phase d) :
    GKEK.Phase.mk x.q x.p = x := by
  apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
  apply Prod.ext <;>
    simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
      WithLp.equiv_apply, WithLp.ofLp_fst, WithLp.ofLp_snd]

private theorem separator_phase_mk_add {d : ℕ} (q p : GKEK.Pos d) :
    GKEK.Phase.mk q p = GKEK.Phase.mk q 0 + separator_momentumIncl p := by
  apply (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).injective
  simp [separator_momentumIncl, separator_momentumInclLinear, GKEK.Phase.mk,
    WithLp.linearEquiv_symm_apply]

private theorem separator_lap_zero {d : ℕ} (f : GKEK.Phase d → ℝ)
    (hf : ContDiff ℝ ∞ f) (q p : GKEK.Pos d)
    (hh : iteratedFDeriv ℝ 2 f (GKEK.Phase.mk q p) = 0) :
    GKEK.lapP (fun z : ℝ × GKEK.Phase d => f z.2) (0, GKEK.Phase.mk q p) = 0 := by
  let c : GKEK.Phase d := GKEK.Phase.mk q 0
  let L : GKEK.Pos d →L[ℝ] GKEK.Phase d := separator_momentumIncl
  let g : GKEK.Phase d → ℝ := fun y => f (c + y)
  let s : GKEK.Pos d → ℝ := fun r => f (GKEK.Phase.mk q r)
  have hg : ContDiff ℝ ∞ g := by
    dsimp [g]
    exact hf.comp (contDiff_const.add contDiff_id)
  have hs : s = g ∘ L := by
    funext r
    change f (GKEK.Phase.mk q r) = f (c + L r)
    rw [separator_phase_mk_add]
  have hiter : iteratedFDeriv ℝ 2 s p = 0 := by
    rw [hs, L.iteratedFDeriv_comp_right hg p (by norm_num : (2 : ℕ) ≤ (∞ : ℕ∞ω))]
    rw [iteratedFDeriv_comp_add_left 2 c (L p)]
    have hpoint : c + L p = GKEK.Phase.mk q p := by
      change GKEK.Phase.mk q 0 + separator_momentumIncl p = GKEK.Phase.mk q p
      rw [← separator_phase_mk_add q p]
    rw [hpoint, hh]
    ext m
    simp
  change Laplacian.laplacian s p = 0
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    s (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp [hiter]

private theorem separator_gradQ_zero {d : ℕ} (f : GKEK.Phase d → ℝ)
    (hf : ContDiff ℝ ∞ f) (x : GKEK.Phase d)
    (hfd : fderiv ℝ f x = 0) :
    GKEK.gradQ (fun z : ℝ × GKEK.Phase d => f z.2) (0, x) = 0 := by
  let s : GKEK.Pos d → ℝ := fun q => f (GKEK.Phase.mk q x.p)
  have hmap : ContDiff ℝ ∞ (fun q : GKEK.Pos d => GKEK.Phase.mk q x.p) := by
    change ContDiff ℝ ∞ (fun q => WithLp.toLp 2 (q, x.p))
    exact WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const)
  have hfd' : fderiv ℝ f (GKEK.Phase.mk x.q x.p) = 0 := by
    rw [← separator_phase_mk_eq x]
    exact hfd
  have hs : fderiv ℝ s x.q = 0 := by
    change fderiv ℝ (f ∘ (fun q : GKEK.Pos d => GKEK.Phase.mk q x.p)) x.q = 0
    rw [fderiv_comp x.q (hf.contDiffAt.differentiableAt (by norm_num))
      (hmap.contDiffAt.differentiableAt (by norm_num))]
    rw [hfd']
    simp
  change gradient s x.q = 0
  simp [gradient, hs]

private theorem separator_gradP_zero {d : ℕ} (f : GKEK.Phase d → ℝ)
    (hf : ContDiff ℝ ∞ f) (x : GKEK.Phase d)
    (hfd : fderiv ℝ f x = 0) :
    GKEK.gradP (fun z : ℝ × GKEK.Phase d => f z.2) (0, x) = 0 := by
  let s : GKEK.Pos d → ℝ := fun p => f (GKEK.Phase.mk x.q p)
  have hmap : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (x.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hfd' : fderiv ℝ f (GKEK.Phase.mk x.q x.p) = 0 := by
    rw [← separator_phase_mk_eq x]
    exact hfd
  have hs : fderiv ℝ s x.p = 0 := by
    change fderiv ℝ (f ∘ (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p)) x.p = 0
    rw [fderiv_comp x.p (hf.contDiffAt.differentiableAt (by norm_num))
      (hmap.contDiffAt.differentiableAt (by norm_num))]
    rw [hfd']
    simp
  change gradient s x.p = 0
  simp [gradient, hs]

private theorem separator_inner_bound {d : ℕ} (u v : GKEK.Pos d) (Cu Cv : ℝ)
    (hu : ‖u‖ ≤ Cu) (hv : ‖v‖ ≤ Cv) (hCu : 0 ≤ Cu) :
    |inner ℝ u v| ≤ Cu * Cv := by
  calc
    |inner ℝ u v| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
    _ ≤ Cu * Cv := (mul_le_mul_of_nonneg_right hu (norm_nonneg v)).trans
      (mul_le_mul_of_nonneg_left hv hCu)

private theorem separator_abs_add3_bound (a b c : ℝ) :
    |a + b + c| ≤ |a| + |b| + |c| := by
  calc
    |a + b + c| ≤ |a + b| + |c| := abs_add_le _ _
    _ ≤ (|a| + |b|) + |c| := add_le_add (abs_add_le _ _) le_rfl

private theorem separator_force_plus_bound {d : ℕ} (U : GKEK.Pos d → ℝ) (γ : ℝ)
    (x : GKEK.Phase d) (Cgrad Cp : ℝ)
    (hgrad : DifferentiableAt ℝ U x.q → ‖gradient U x.q‖ ≤ Cgrad)
    (hdiff : DifferentiableAt ℝ U x.q)
    (hp : ‖x.p‖ ≤ Cp) (hγ : 0 ≤ γ) :
    ‖gradient U x.q + γ • x.p‖ ≤ Cgrad + γ * Cp := by
  calc
    ‖gradient U x.q + γ • x.p‖ ≤ ‖gradient U x.q‖ + ‖γ • x.p‖ := norm_add_le _ _
    _ = ‖gradient U x.q‖ + γ * ‖x.p‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ]
    _ ≤ Cgrad + γ * Cp := add_le_add (hgrad hdiff) (mul_le_mul_of_nonneg_left hp hγ)

private theorem separator_force_minus_bound {d : ℕ} (U : GKEK.Pos d → ℝ) (γ : ℝ)
    (x : GKEK.Phase d) (Cgrad Cp : ℝ)
    (hgrad : DifferentiableAt ℝ U x.q → ‖gradient U x.q‖ ≤ Cgrad)
    (hdiff : DifferentiableAt ℝ U x.q)
    (hp : ‖x.p‖ ≤ Cp) (hγ : 0 ≤ γ) :
    ‖gradient U x.q - γ • x.p‖ ≤ Cgrad + γ * Cp := by
  calc
    ‖gradient U x.q - γ • x.p‖ ≤ ‖gradient U x.q‖ + ‖γ • x.p‖ := norm_sub_le _ _
    _ = ‖gradient U x.q‖ + γ * ‖x.p‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ]
    _ ≤ Cgrad + γ * Cp := add_le_add (hgrad hdiff) (mul_le_mul_of_nonneg_left hp hγ)

private theorem separator_operator_bounds_on {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (f : GKEK.Phase d → ℝ)
    (K : Set (GKEK.Phase d)) (Cp Cgrad Cq Cpgrad Clap : ℝ)
    (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hεle : ε ≤ 1)
    (hCp : 0 ≤ Cp) (hCgrad : 0 ≤ Cgrad) (hClap : 0 ≤ Clap)
    (hp : ∀ x ∈ K, ‖x.p‖ ≤ Cp)
    (hgrad : ∀ x ∈ K, DifferentiableAt ℝ U x.q → ‖gradient U x.q‖ ≤ Cgrad)
    (hq : ∀ x ∈ K, ‖GKEK.gradQ (fun z => f z.2) (0, x)‖ ≤ Cq)
    (hgp : ∀ x ∈ K, ‖GKEK.gradP (fun z => f z.2) (0, x)‖ ≤ Cpgrad)
    (hlap : ∀ x ∈ K, |GKEK.lapP (fun z => f z.2) (0, x)| ≤ Clap) :
    let B := Cp * Cq + (Cgrad + γ * Cp) * Cpgrad + γ * Clap
    (∀ x ∈ K, DifferentiableAt ℝ U x.q →
      |GKEK.generator U γ ε (fun z => f z.2) (0, x)| ≤ B) ∧
      (∀ x ∈ K, DifferentiableAt ℝ U x.q →
        |GKEK.adjOp U γ ε (fun z => f z.2) (0, x)| ≤ B) := by
  dsimp
  have hforceNonneg : 0 ≤ Cgrad + γ * Cp := add_nonneg hCgrad (mul_nonneg hγ hCp)
  constructor
  · intro x hx hdiff
    have hfirst := separator_inner_bound x.p
      (GKEK.gradQ (fun z => f z.2) (0, x)) Cp Cq (hp x hx) (hq x hx) hCp
    have hforce := separator_force_plus_bound U γ x Cgrad Cp
      (hgrad x hx) hdiff (hp x hx) hγ
    have hsecond := separator_inner_bound (gradient U x.q + γ • x.p)
      (GKEK.gradP (fun z => f z.2) (0, x)) (Cgrad + γ * Cp) Cpgrad hforce
      (hgp x hx) hforceNonneg
    have hdiff : |γ * ε * GKEK.lapP (fun z => f z.2) (0, x)| ≤ γ * Clap := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hγ hε)]
      calc
        γ * ε * |GKEK.lapP (fun z => f z.2) (0, x)| ≤ γ * ε * Clap :=
          mul_le_mul_of_nonneg_left (hlap x hx) (mul_nonneg hγ hε)
        _ ≤ γ * Clap := by
          have hγε : γ * ε ≤ γ := by nlinarith [mul_nonneg hγ (sub_nonneg.mpr hεle)]
          exact mul_le_mul_of_nonneg_right hγε hClap
    calc
      |GKEK.generator U γ ε (fun z => f z.2) (0, x)|
          ≤ |inner ℝ x.p (GKEK.gradQ (fun z => f z.2) (0, x))| +
            |inner ℝ (gradient U x.q + γ • x.p)
              (GKEK.gradP (fun z => f z.2) (0, x))| +
            |γ * ε * GKEK.lapP (fun z => f z.2) (0, x)| := by
              unfold GKEK.generator
              simpa only [sub_eq_add_neg, abs_neg, add_assoc] using
                separator_abs_add3_bound
                  (inner ℝ x.p (GKEK.gradQ (fun z => f z.2) (0, x)))
                  (-inner ℝ (gradient U x.q + γ • x.p)
                    (GKEK.gradP (fun z => f z.2) (0, x)))
                  (γ * ε * GKEK.lapP (fun z => f z.2) (0, x))
      _ ≤ Cp * Cq + (Cgrad + γ * Cp) * Cpgrad + γ * Clap := by
        nlinarith [hfirst, hsecond, hdiff]
  · intro x hx hdiff
    have hfirst := separator_inner_bound x.p
      (GKEK.gradQ (fun z => f z.2) (0, x)) Cp Cq (hp x hx) (hq x hx) hCp
    have hforce := separator_force_minus_bound U γ x Cgrad Cp
      (hgrad x hx) hdiff (hp x hx) hγ
    have hsecond := separator_inner_bound (gradient U x.q - γ • x.p)
      (GKEK.gradP (fun z => f z.2) (0, x)) (Cgrad + γ * Cp) Cpgrad hforce
      (hgp x hx) hforceNonneg
    have hdiff : |γ * ε * GKEK.lapP (fun z => f z.2) (0, x)| ≤ γ * Clap := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hγ hε)]
      calc
        γ * ε * |GKEK.lapP (fun z => f z.2) (0, x)| ≤ γ * ε * Clap :=
          mul_le_mul_of_nonneg_left (hlap x hx) (mul_nonneg hγ hε)
        _ ≤ γ * Clap := by
          have hγε : γ * ε ≤ γ := by nlinarith [mul_nonneg hγ (sub_nonneg.mpr hεle)]
          exact mul_le_mul_of_nonneg_right hγε hClap
    calc
      |GKEK.adjOp U γ ε (fun z => f z.2) (0, x)|
          ≤ |inner ℝ x.p (GKEK.gradQ (fun z => f z.2) (0, x))| +
            |inner ℝ (gradient U x.q - γ • x.p)
              (GKEK.gradP (fun z => f z.2) (0, x))| +
            |γ * ε * GKEK.lapP (fun z => f z.2) (0, x)| := by
              unfold GKEK.adjOp
              simpa only [abs_neg, add_assoc] using
                separator_abs_add3_bound
                  (-inner ℝ x.p (GKEK.gradQ (fun z => f z.2) (0, x)))
                  (inner ℝ (gradient U x.q - γ • x.p)
                    (GKEK.gradP (fun z => f z.2) (0, x)))
                  (γ * ε * GKEK.lapP (fun z => f z.2) (0, x))
      _ ≤ Cp * Cq + (Cgrad + γ * Cp) * Cpgrad + γ * Clap := by
        nlinarith [hfirst, hsecond, hdiff]

/-- The operator support step in the proof of Lemma (lem:separator): with the derivative support
fixed, construct one ε-uniform operator bound on that same compact set. -/
theorem separator_operator_support_on {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U) (γ : ℝ) (hγ : 0 < γ)
    (f : GKEK.Phase d → ℝ) (hf_smooth : ContDiff ℝ ∞ f)
    (K₀ : Set (GKEK.Phase d)) (hK₀ : IsCompact K₀)
    (hK₀deriv : ∀ x, x ∉ K₀ →
      fderiv ℝ f x = 0 ∧ iteratedFDeriv ℝ 2 f x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ᵐ x ∂volume,
        |GKEK.generator U γ ε (fun z => f z.2) (0, x)| +
          |GKEK.adjOp U γ ε (fun z => f z.2) (0, x)| ≤ C * K₀.indicator (fun _ => 1) x := by
  classical
  let qproj : GKEK.Phase d → GKEK.Pos d := fun x => x.q
  let pproj : GKEK.Phase d → GKEK.Pos d := fun x => x.p
  have hqproj_smooth : ContDiff ℝ ∞ qproj := by
    change ContDiff ℝ ∞ (fun x : GKEK.Phase d => (WithLp.ofLp x).1)
    exact WithLp.contDiff_ofLp.fst
  have hpproj_smooth : ContDiff ℝ ∞ pproj := by
    change ContDiff ℝ ∞ (fun x : GKEK.Phase d => (WithLp.ofLp x).2)
    exact WithLp.contDiff_ofLp.snd
  have hqproj : Continuous qproj := by
    exact hqproj_smooth.continuous
  have hpproj : Continuous pproj := by
    exact hpproj_smooth.continuous
  let Kq := qproj '' K₀
  have hKq : IsCompact Kq := hK₀.image hqproj
  obtain ⟨Cgrad, hCgrad, hgradU⟩ := separator_gradient_bound U hU_lip Kq hKq
  obtain ⟨Cp0, hp0⟩ := hK₀.exists_bound_of_continuousOn hpproj.continuousOn
  let Cp : ℝ := max Cp0 0
  have hCp : 0 ≤ Cp := le_max_right _ _
  have hpBound : ∀ x ∈ K₀, ‖pproj x‖ ≤ Cp := by
    intro x hx
    exact (hp0 x hx).trans (le_max_left _ _)
  let ψ : ℝ × GKEK.Phase d → ℝ := fun z => f z.2
  have hψ : ContDiff ℝ ∞ ψ := by
    dsimp [ψ]
    exact hf_smooth.comp (by fun_prop)
  have hderivs := thermal_test_derivatives ψ hψ
  let zmap : GKEK.Phase d → ℝ × GKEK.Phase d := fun x => (0, x)
  have hzmap : Continuous zmap := by fun_prop
  obtain ⟨Cq0, hCq0⟩ := hK₀.exists_bound_of_continuousOn
    ((hderivs.2.1.1.continuous.comp hzmap).continuousOn)
  obtain ⟨Cpgrad0, hCpgrad0⟩ := hK₀.exists_bound_of_continuousOn
    ((hderivs.2.2.1.1.continuous.comp hzmap).continuousOn)
  obtain ⟨Clap0, hClap0⟩ := hK₀.exists_bound_of_continuousOn
    ((hderivs.2.2.2.1.comp hzmap).continuousOn)
  let Cq : ℝ := max Cq0 0
  let Cpgrad : ℝ := max Cpgrad0 0
  let Clap : ℝ := max Clap0 0
  have hCq : 0 ≤ Cq := le_max_right _ _
  have hCpgrad : 0 ≤ Cpgrad := le_max_right _ _
  have hClap : 0 ≤ Clap := le_max_right _ _
  have hqBound : ∀ x ∈ K₀, ‖GKEK.gradQ ψ (0, x)‖ ≤ Cq := by
    intro x hx
    exact (hCq0 x hx).trans (le_max_left _ _)
  have hgpBound : ∀ x ∈ K₀, ‖GKEK.gradP ψ (0, x)‖ ≤ Cpgrad := by
    intro x hx
    exact (hCpgrad0 x hx).trans (le_max_left _ _)
  have hlapBound : ∀ x ∈ K₀, |GKEK.lapP ψ (0, x)| ≤ Clap := by
    intro x hx
    have h := hClap0 x hx
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  have hgradBound : ∀ x ∈ K₀, DifferentiableAt ℝ U x.q →
      ‖gradient U x.q‖ ≤ Cgrad := by
    intro x hx hdiff
    exact hgradU (x.q) ⟨x, hx, rfl⟩ hdiff
  let B : ℝ := Cp * Cq + (Cgrad + γ * Cp) * Cpgrad + γ * Clap
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  let C : ℝ := 2 * B
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro ε hε hεle
  have hε0 : 0 ≤ ε := le_of_lt hε
  have hbounds := separator_operator_bounds_on U γ ε f K₀ Cp Cgrad Cq Cpgrad Clap
    hγ.le hε0 hεle hCp hCgrad hClap hpBound hgradBound
    (by simpa [ψ] using hqBound) (by simpa [ψ] using hgpBound)
    (by simpa [ψ] using hlapBound)
  filter_upwards [separator_ae_differentiable_q U hU_lip] with x hdiff
  by_cases hx : x ∈ K₀
  · have hsum := hbounds.1 x hx hdiff
    have hsum' := hbounds.2 x hx hdiff
    have htotal := add_le_add hsum hsum'
    have htotal' : |GKEK.generator U γ ε (fun z => f z.2) (0, x)| +
        |GKEK.adjOp U γ ε (fun z => f z.2) (0, x)| ≤ C := by
      dsimp [C, B]
      calc
        _ ≤ B + B := htotal
        _ = 2 * B := by ring
    simpa [hx] using htotal'
  · have hfd := hK₀deriv x hx
    have hqzero := separator_gradQ_zero f hf_smooth x hfd.1
    have hpzero := separator_gradP_zero f hf_smooth x hfd.1
    have hhess : iteratedFDeriv ℝ 2 f (GKEK.Phase.mk x.q x.p) = 0 := by
      rw [← separator_phase_mk_eq x]
      exact hfd.2
    have hlapzero := separator_lap_zero f hf_smooth x.q x.p hhess
    have hlapzero' : GKEK.lapP (fun z => f z.2) (0, x) = 0 := by
      rw [← separator_phase_mk_eq x]
      exact hlapzero
    have hgen : GKEK.generator U γ ε (fun z => f z.2) (0, x) = 0 := by
      simp [GKEK.generator, hqzero, hpzero, hlapzero']
    have hadj : GKEK.adjOp U γ ε (fun z => f z.2) (0, x) = 0 := by
      simp [GKEK.adjOp, hqzero, hpzero, hlapzero']
    simp [C, B, hx, hgen, hadj]

/-- The operator support step in the proof of Lemma (lem:separator): the operator estimate with the
compact derivative support and energy localization supplied by the source hypothesis. -/
theorem separator_operator_support {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (γ lam : ℝ) (hγ : 0 < γ)
    (f : GKEK.Phase d → ℝ) (hf_smooth : ContDiff ℝ ∞ f)
    (_hf_compact : HasCompactSupport f)
    (hderiv_support : ∃ K₀ : Set (GKEK.Phase d), IsCompact K₀ ∧
      K₀ ⊆ {x | lam < GKEK.ham U x} ∧
      ∀ x, x ∉ K₀ → fderiv ℝ f x = 0 ∧ iteratedFDeriv ℝ 2 f x = 0) :
    ∃ K_f : Set (GKEK.Phase d), IsCompact K_f ∧
      K_f ⊆ {x | lam < GKEK.ham U x} ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∀ᵐ x ∂volume,
          |GKEK.generator U γ ε (fun z => f z.2) (0, x)| +
            |GKEK.adjOp U γ ε (fun z => f z.2) (0, x)| ≤ C * K_f.indicator (fun _ => 1) x := by
  obtain ⟨K₀, hK₀, hK₀high, hK₀deriv⟩ := hderiv_support
  exact ⟨K₀, hK₀, hK₀high,
    separator_operator_support_on U hU_lip γ hγ f hf_smooth K₀ hK₀ hK₀deriv⟩

end GKEK.Internal.Wells

end

