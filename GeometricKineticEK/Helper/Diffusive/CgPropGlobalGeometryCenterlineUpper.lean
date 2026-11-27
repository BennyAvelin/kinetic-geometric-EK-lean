/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.Defs
public import GeometricKineticEK.Helper.Diffusive.CgLemFixedComparison

/-! # The access centerline upper bound -/

@[expose] public section

namespace GKEK.Internal.Diffusive

open MeasureTheory Filter Set Topology
open scoped ContDiff

private abbrev CenterlineOneD := EuclideanSpace ℝ (Fin 1)

private def centerlineOneDCoordinate : CenterlineOneD ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
    (MeasurableEquiv.funUnique (Fin 1) ℝ)

private theorem centerlineOneDCoordinate_measurePreserving :
    MeasurePreserving centerlineOneDCoordinate volume volume := by
  exact (PiLp.volume_preserving_ofLp (Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ)

private def centerlineOneDLinear : CenterlineOneD →ₗ[ℝ] ℝ where
  toFun := fun x => x 0
  map_add' x y := by simp
  map_smul' c x := by simp

private theorem centerlineOneDLinear_apply (x : CenterlineOneD) :
    centerlineOneDLinear x = x 0 := rfl

private theorem centerlineOneDCoordinate_apply (x : CenterlineOneD) :
    centerlineOneDCoordinate x = x 0 := by
  simp [centerlineOneDCoordinate]

private theorem centerlineOneD_norm (x : CenterlineOneD) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Real.norm_eq_abs,
    add_zero, Real.sqrt_sq_eq_abs, abs_abs]

private noncomputable def centerlineOmegaExtension (omegaMod : ℝ → ℝ) (r₀ : ℝ) : ℝ → ℝ :=
  fun t => omegaMod (max 0 (min t r₀))

private theorem centerlineOmegaExtension_mono (omegaMod : ℝ → ℝ) (r₀ : ℝ)
    (hr₀ : 0 < r₀) (hmono : MonotoneOn omegaMod (Icc 0 r₀)) :
    Monotone (centerlineOmegaExtension omegaMod r₀) := by
  have hmin : Monotone (fun t : ℝ => min t r₀) := monotone_id.min monotone_const
  have hclip : Monotone (fun t : ℝ => max 0 (min t r₀)) :=
    monotone_const.max hmin
  intro a b hab
  exact hmono
    ⟨le_max_left _ _, max_le hr₀.le (min_le_right _ _)⟩
    ⟨le_max_left _ _, max_le hr₀.le (min_le_right _ _)⟩
    (hclip hab)

private theorem centerlineOmegaExtension_eq (omegaMod : ℝ → ℝ) (r₀ t : ℝ)
    (ht : t ∈ Icc 0 r₀) : centerlineOmegaExtension omegaMod r₀ t = omegaMod t := by
  simp [centerlineOmegaExtension, max_eq_right_iff.mpr ht.1,
    min_eq_left_iff.mpr ht.2]

private theorem centerlineProfilePerturbation
    (g omegaMod : ℝ → ℝ) (r rstar r₀ : ℝ) (I : Set ℝ)
    (hr : 0 < r) (hscale : 100 * r < rstar) (hrstar₀ : 4 * rstar < r₀)
    (hgconv : ConvexOn ℝ Set.univ g) (hgnonneg : ∀ s, 0 ≤ g s)
    (hgzero : g 0 = 0) (hgbounded : Bornology.IsBounded {s | g s < r₀})
    (hωmono : MonotoneOn omegaMod (Icc 0 r₀))
    (hωsmall : ∀ t ∈ Icc 0 (4 * rstar), 0 ≤ omegaMod t ∧ omegaMod t ≤ t / 8)
    (hωlim : Tendsto (fun t : ℝ => omegaMod t / t) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hI : I = {s | g s < 4 * r}) :
    ∃ ρ : ℝ → ℝ, Tendsto ρ (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ ρ ε ∧
        (∫ s in I, Real.exp (-(g s - omegaMod (g s)) / ε)) ≤
          (1 + ρ ε) * GKEK.Internal.Diffusive.profileIntegral g I ε) ∧
      (∀ ε, 0 < ε → IntegrableOn
        (fun s => Real.exp (-(g s - omegaMod (g s)) / ε)) I volume) ∧
      ∃ c ε₀, 0 < c ∧ 0 < ε₀ ∧
        ∀ ε, 0 < ε → ε < ε₀ → c * ε ≤ GKEK.Internal.Diffusive.profileIntegral g I ε := by
  let f : CenterlineOneD → ℝ := g ∘ centerlineOneDLinear
  let K : Set CenterlineOneD := {x | f x < 4 * r}
  let V : Set CenterlineOneD := {x | f x < r₀}
  let R : CenterlineOneD → ℝ := fun x => -centerlineOmegaExtension omegaMod r₀ (f x)
  have hr0 : 0 < rstar := by nlinarith [hr, hscale]
  have h4rstar : 4 * r < 4 * rstar := by nlinarith [hr, hscale]
  have h4rr₀ : 4 * r < r₀ := lt_trans h4rstar hrstar₀
  have hFconv : ConvexOn ℝ Set.univ f := by
    simpa [f, Function.comp_def] using hgconv.comp_linearMap centerlineOneDLinear
  have hFcont : Continuous f := continuousOn_univ.mp (hFconv.continuousOn isOpen_univ)
  have hKopen : IsOpen K := by
    simpa [K] using isOpen_lt hFcont continuous_const
  have hVopen : IsOpen V := by
    simpa [V] using isOpen_lt hFcont continuous_const
  have hKbounded : Bornology.IsBounded K := by
    rcases isBounded_iff_forall_norm_le.mp hgbounded with ⟨C, hC⟩
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨C, ?_⟩
    intro x hx
    change f x < 4 * r at hx
    have hC' := hC (centerlineOneDLinear x) (lt_trans hx h4rr₀)
    rw [centerlineOneD_norm]
    simpa only [centerlineOneDLinear_apply, Real.norm_eq_abs] using hC'
  have hKconvex : Convex ℝ K := by
    simpa [K] using hFconv.quasiconvexOn.convex_lt (4 * r)
  have hVconvex : Convex ℝ V := by
    simpa [V] using hFconv.quasiconvexOn.convex_lt r₀
  have hKzero : (0 : CenterlineOneD) ∈ K := by
    change f 0 < 4 * r
    change g (centerlineOneDLinear 0) < 4 * r
    have hlinzero : centerlineOneDLinear (0 : CenterlineOneD) = 0 :=
      map_zero centerlineOneDLinear
    rw [hlinzero, hgzero]
    positivity
  have hKclosure : closure K ⊆ V := by
    have hclosed : IsClosed {x : CenterlineOneD | f x ≤ 4 * r} :=
      isClosed_le hFcont continuous_const
    have hsubset : K ⊆ {x : CenterlineOneD | f x ≤ 4 * r} := by
      intro x hx
      change f x < 4 * r at hx
      exact hx.le
    have hclosure : closure K ⊆ {x : CenterlineOneD | f x ≤ 4 * r} :=
      closure_minimal hsubset hclosed
    intro x hx
    change f x < r₀
    exact lt_of_le_of_lt (hclosure hx) h4rr₀
  have hFV : ConvexOn ℝ V f := hFconv.subset (Set.subset_univ V) hVconvex
  have hFnonneg : ∀ x ∈ V, 0 ≤ f x := fun x _ => hgnonneg (centerlineOneDLinear x)
  have hFzero : f 0 = 0 := by simp [f, hgzero, centerlineOneDLinear]
  have hωbarMono : Monotone (centerlineOmegaExtension omegaMod r₀) :=
    centerlineOmegaExtension_mono omegaMod r₀ (by nlinarith [hr, hscale, hrstar₀]) hωmono
  have hωbarMeas : Measurable (centerlineOmegaExtension omegaMod r₀) := hωbarMono.measurable
  have hRmeas : AEStronglyMeasurable R (volume.restrict K) := by
    have hR : Measurable R := by
      dsimp [R]
      exact hωbarMeas.comp hFcont.measurable |>.neg
    exact hR.aestronglyMeasurable
  have hRbound : ∀ x ∈ K, |R x| ≤ f x / 8 := by
    intro x hx
    have hfx0 : 0 ≤ f x := hgnonneg (centerlineOneDLinear x)
    have hfxsmall : f x < 4 * r := hx
    have hfxstar : f x ∈ Icc 0 (4 * rstar) :=
      ⟨hfx0, le_of_lt (lt_trans hfxsmall h4rstar)⟩
    have hfxr₀ : f x ∈ Icc 0 r₀ := ⟨hfx0, le_of_lt (lt_trans hfxsmall h4rr₀)⟩
    have hω := hωsmall (f x) hfxstar
    have hωeq := centerlineOmegaExtension_eq omegaMod r₀ (f x) hfxr₀
    change |-centerlineOmegaExtension omegaMod r₀ (f x)| ≤ f x / 8
    rw [hωeq, abs_neg, abs_of_nonneg hω.1]
    exact hω.2
  have hωzero : omegaMod 0 = 0 := by
    have hzero : (0 : ℝ) ∈ Icc 0 (4 * rstar) := by
      constructor
      · norm_num
      · linarith [hr0]
    have h := hωsmall 0 hzero
    rcases h with ⟨hlo, hhi⟩
    linarith
  have hRsmall : ∀ δ, 0 < δ → ∃ tδ, 0 < tδ ∧
      ∀ x ∈ K, f x ≤ tδ → |R x| ≤ δ * f x := by
    intro δ hδ
    have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), omegaMod t / t < δ :=
      (tendsto_order.1 hωlim).2 δ hδ
    obtain ⟨u, hu, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
    refine ⟨u / 2, div_pos hu (by norm_num), ?_⟩
    intro x hxK hxf
    have hfx0 : 0 ≤ f x := hgnonneg (centerlineOneDLinear x)
    change f x < 4 * r at hxK
    have hfxr₀ : f x ∈ Icc 0 r₀ := ⟨hfx0, (lt_trans hxK h4rr₀).le⟩
    by_cases hfxz : f x = 0
    · change |-centerlineOmegaExtension omegaMod r₀ (f x)| ≤ δ * f x
      rw [centerlineOmegaExtension_eq omegaMod r₀ (f x) hfxr₀, hfxz, hωzero]
      simp
    · have hfxpos : 0 < f x := lt_of_le_of_ne hfx0 (Ne.symm hfxz)
      have hfxu : f x < u := by linarith [hxf, hu]
      have hratio : omegaMod (f x) / f x < δ := hIoo ⟨hfxpos, hfxu⟩
      have hfxstar : f x ∈ Icc 0 (4 * rstar) :=
        ⟨hfx0, le_of_lt (lt_trans hxK h4rstar)⟩
      have hω := hωsmall (f x) hfxstar
      have hωeq := centerlineOmegaExtension_eq omegaMod r₀ (f x) hfxr₀
      have hRabs : |-centerlineOmegaExtension omegaMod r₀ (f x)| = omegaMod (f x) := by
        rw [hωeq, abs_neg, abs_of_nonneg hω.1]
      rw [hRabs]
      exact ((div_lt_iff₀ hfxpos).1 hratio).le
  obtain ⟨c_f, ε₀, hc_f, hε₀, hmass, hfixed⟩ :=
    GKEK.Internal.Diffusive.fixedComparison K V hKopen hKbounded hKconvex hKzero
      hVopen hKclosure hVconvex f hFV hFnonneg hFzero
  let Z : ℝ → ℝ := fun ε => ∫ x in K, Real.exp (-f x / ε)
  let θ : ℝ → CenterlineOneD → ℝ := fun ε x => Real.exp (-R x / ε)
  let err : ℝ → ℝ := fun ε =>
    (∫ x in K, |θ ε x - 1| * Real.exp (-f x / ε)) / Z ε +
      (∫ x in K, (θ ε x + (θ ε x)⁻¹ - 2) * Real.exp (-f x / ε)) / Z ε
  have hfixed' := hfixed R hRmeas hRbound hRsmall
  have hresult : (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < Z ε) ∧
      Tendsto err (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [Z, θ, err] using hfixed'
  let rho : ℝ → ℝ := fun ε => |err ε|
  have hrho : Tendsto rho (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [rho] using hresult.2.abs
  let K₁ : Set ℝ := {s | g s < 4 * r}
  let w : ℝ → ℝ := fun s => centerlineOmegaExtension omegaMod r₀ (g s)
  have hgcont : Continuous g := continuousOn_univ.mp (hgconv.continuousOn isOpen_univ)
  have hK₁open : IsOpen K₁ := by
    simpa [K₁] using isOpen_lt hgcont continuous_const
  have hK₁bounded : Bornology.IsBounded K₁ := by
    apply hgbounded.subset
    intro s hs
    change g s < 4 * r at hs
    exact lt_trans hs h4rr₀
  have hwmeas : Measurable w := hωbarMeas.comp hgcont.measurable
  have hwEqOn : ∀ s ∈ K₁, w s = omegaMod (g s) := by
    intro s hs
    have hgs0 : 0 ≤ g s := hgnonneg s
    have hgsr₀ : g s ∈ Icc 0 r₀ := by
      constructor
      · exact hgs0
      · have hs' : g s < 4 * r := hs
        exact le_of_lt (lt_trans hs' h4rr₀)
    exact centerlineOmegaExtension_eq omegaMod r₀ (g s) hgsr₀
  let base : ℝ → ℝ → ℝ := fun ε s => Real.exp (-g s / ε)
  let thetaScalar : ℝ → ℝ → ℝ := fun ε s => Real.exp (w s / ε)
  let absError : ℝ → ℝ → ℝ :=
    fun ε s => |thetaScalar ε s - 1| * base ε s
  let perturb : ℝ → ℝ → ℝ := fun ε s => thetaScalar ε s * base ε s
  have hBaseMeas (ε : ℝ) : Measurable (base ε) := by
    dsimp [base]
    exact (Real.continuous_exp.comp (hgcont.neg.div_const ε)).measurable
  have hThetaMeas (ε : ℝ) : Measurable (thetaScalar ε) := by
    dsimp [thetaScalar]
    exact Real.continuous_exp.measurable.comp (hwmeas.div_const ε)
  have hAbsErrorMeas (ε : ℝ) : Measurable (absError ε) := by
    dsimp [absError]
    exact (continuous_abs.measurable.comp ((hThetaMeas ε).sub measurable_const)).mul
      (hBaseMeas ε)
  have hPerturbMeas (ε : ℝ) : Measurable (perturb ε) := by
    dsimp [perturb]
    exact (hThetaMeas ε).mul (hBaseMeas ε)
  have hK₁finite : volume K₁ < ⊤ := hK₁bounded.measure_lt_top
  have hBaseInt (ε : ℝ) (hε : 0 < ε) : IntegrableOn (base ε) K₁ volume := by
    apply IntegrableOn.of_bound hK₁finite.lt_top (hBaseMeas ε).aestronglyMeasurable 1
    filter_upwards [ae_restrict_mem hK₁open.measurableSet] with s hs
    have harg : -g s / ε ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [hgnonneg s]) hε.le
    simpa [base, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using
      (Real.exp_le_one_iff.mpr harg)
  have hPerturbInt (ε : ℝ) (hε : 0 < ε) : IntegrableOn (perturb ε) K₁ volume := by
    apply IntegrableOn.of_bound hK₁finite.lt_top (hPerturbMeas ε).aestronglyMeasurable 1
    filter_upwards [ae_restrict_mem hK₁open.measurableSet] with s hs
    have hgs0 : 0 ≤ g s := hgnonneg s
    have hs' : s ∈ K₁ := hs
    have hω := hωsmall (g s) ⟨hgs0, le_of_lt (lt_trans hs' h4rstar)⟩
    have hw : w s = omegaMod (g s) := hwEqOn s hs'
    have hnum : w s - g s ≤ 0 := by
      rw [hw]
      nlinarith [hω.2, hgs0]
    have harg : w s / ε + -g s / ε ≤ 0 := by
      calc
        w s / ε + -g s / ε = (w s - g s) / ε := by ring
        _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnum hε.le
    have hval : perturb ε s ≤ 1 := by
      dsimp [perturb, thetaScalar, base]
      rw [← Real.exp_add]
      exact Real.exp_le_one_iff.mpr harg
    have hvalnonneg : 0 ≤ perturb ε s :=
      mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
    simpa [Real.norm_eq_abs, abs_of_nonneg hvalnonneg] using hval
  have hAbsErrorInt (ε : ℝ) (hε : 0 < ε) : IntegrableOn (absError ε) K₁ volume := by
    apply IntegrableOn.of_bound hK₁finite.lt_top (hAbsErrorMeas ε).aestronglyMeasurable 2
    filter_upwards [ae_restrict_mem hK₁open.measurableSet] with s hs
    have hgs0 : 0 ≤ g s := hgnonneg s
    have hs' : s ∈ K₁ := hs
    have hω := hωsmall (g s) ⟨hgs0, le_of_lt (lt_trans hs' h4rstar)⟩
    have hw : w s = omegaMod (g s) := hwEqOn s hs'
    have hy : 0 ≤ g s / (8 * ε) := by positivity
    have hu : |w s / ε| ≤ g s / (8 * ε) := by
      rw [hw, abs_div, abs_of_nonneg hω.1, abs_of_pos hε]
      calc
        omegaMod (g s) / ε ≤ (g s / 8) / ε :=
          div_le_div_of_nonneg_right hω.2 hε.le
        _ = g s / (8 * ε) := by ring
    have hbase : Real.exp (-g s / ε) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [hgs0]) hε.le
    have hbase' : Real.exp (g s / (8 * ε)) * Real.exp (-g s / ε) ≤ 1 := by
      rw [← Real.exp_add]
      apply Real.exp_le_one_iff.mpr
      have harg : g s / (8 * ε) + -g s / ε ≤ 0 := by
        field_simp [ne_of_gt hε]
        nlinarith [hgs0]
      exact harg
    have hExpBound : |Real.exp (w s / ε) - 1| ≤ Real.exp (g s / (8 * ε)) + 1 := by
      rw [abs_le]
      constructor
      · have hExpNonneg := Real.exp_nonneg (w s / ε)
        have hBoundNonneg := Real.exp_nonneg (g s / (8 * ε))
        linarith
      · have hExpUpper := Real.exp_le_exp.mpr (abs_le.mp hu).2
        linarith
    have hbound : |Real.exp (w s / ε) - 1| * Real.exp (-g s / ε) ≤ 2 := by
      calc
        _ ≤ (Real.exp (g s / (8 * ε)) + 1) * Real.exp (-g s / ε) :=
          mul_le_mul_of_nonneg_right hExpBound (Real.exp_nonneg _)
        _ = Real.exp (g s / (8 * ε)) * Real.exp (-g s / ε) +
              Real.exp (-g s / ε) := by ring
        _ ≤ 2 := by linarith [hbase, hbase']
    simpa [absError, base, thetaScalar, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))] using hbound
  have hZeq (ε : ℝ) : Z ε = ∫ s in K₁, Real.exp (-g s / ε) := by
    dsimp [Z]
    simpa [K, K₁, f, centerlineOneDCoordinate_apply, centerlineOneDLinear_apply] using
      centerlineOneDCoordinate_measurePreserving.setIntegral_preimage_emb
        centerlineOneDCoordinate.measurableEmbedding
        (fun s : ℝ => Real.exp (-g s / ε)) K₁
  have hNumEq (ε : ℝ) :
      (∫ x in K, |θ ε x - 1| * Real.exp (-f x / ε)) =
        ∫ s in K₁, absError ε s := by
    have hcongr :
        (∫ x in K, |θ ε x - 1| * Real.exp (-f x / ε)) =
          ∫ x in K, absError ε (centerlineOneDCoordinate x) := by
      apply setIntegral_congr_fun hKopen.measurableSet
      intro x hx
      change |θ ε x - 1| * Real.exp (-f x / ε) =
        absError ε (centerlineOneDCoordinate x)
      have hfx0 : 0 ≤ f x := hgnonneg (centerlineOneDLinear x)
      have hfxr₀ : f x ∈ Icc 0 r₀ :=
        ⟨hfx0, le_of_lt (lt_trans hx h4rr₀)⟩
      have hRval : R x = -omegaMod (f x) := by
        dsimp [R]
        rw [centerlineOmegaExtension_eq omegaMod r₀ (f x) hfxr₀]
      have htheta : θ ε x = Real.exp (omegaMod (f x) / ε) := by
        simp [θ, hRval]
      have hωcoord : omegaMod (f x) = w (centerlineOneDCoordinate x) := by
        have hx₁ : x 0 ∈ K₁ := by
          change g (x 0) < 4 * r
          change f x < 4 * r at hx
          simpa [f, centerlineOneDLinear_apply] using hx
        have hw := hwEqOn (x 0) hx₁
        simpa [f, w, centerlineOneDLinear_apply, centerlineOneDCoordinate_apply] using hw.symm
      rw [htheta, hωcoord]
      simp [absError, thetaScalar, base, centerlineOneDCoordinate_apply,
        centerlineOneDLinear_apply, f]
    calc
      _ = ∫ x in K, absError ε (centerlineOneDCoordinate x) := hcongr
      _ = ∫ s in K₁, absError ε s := by
        simpa [K, K₁, f, centerlineOneDCoordinate_apply,
          centerlineOneDLinear_apply] using
          centerlineOneDCoordinate_measurePreserving.setIntegral_preimage_emb
            centerlineOneDCoordinate.measurableEmbedding (absError ε) K₁
  have hProfileInt (ε : ℝ) (hε : 0 < ε) :
      IntegrableOn (fun s => Real.exp (-(g s - omegaMod (g s)) / ε)) I volume := by
    have hEq : perturb ε =ᵐ[volume.restrict K₁]
        (fun s => Real.exp (-(g s - omegaMod (g s)) / ε)) := by
      filter_upwards [ae_restrict_mem hK₁open.measurableSet] with s hs
      have hw := hwEqOn s hs
      calc
        perturb ε s = Real.exp (w s / ε) * Real.exp (-g s / ε) := by rfl
        _ = Real.exp (-(g s - omegaMod (g s)) / ε) := by
          rw [hw, ← Real.exp_add]
          congr 1
          ring
    have hInt : Integrable
        (fun s => Real.exp (-(g s - omegaMod (g s)) / ε)) (volume.restrict K₁) :=
      (hPerturbInt ε hε).congr hEq
    change Integrable _ (volume.restrict I)
    rw [hI]
    simpa [K₁] using hInt
  refine ⟨rho, hrho, ?_, ?_, ?_⟩
  · filter_upwards [hresult.1, self_mem_nhdsWithin] with ε hZpos hε
    refine ⟨abs_nonneg _, ?_⟩
    have hZscalar : 0 < ∫ s in K₁, base ε s := by
      rw [← hZeq]
      exact hZpos
    have hAint := hAbsErrorInt ε hε
    have hBint := hBaseInt ε hε
    have hQint := hPerturbInt ε hε
    have hQle : ∫ s in K₁, perturb ε s ≤
        ∫ s in K₁, (absError ε s + base ε s) := by
      apply setIntegral_mono hQint (hAint.add hBint)
      intro s
      have hExp : thetaScalar ε s ≤ |thetaScalar ε s - 1| + 1 := by
        have hle := le_abs_self (thetaScalar ε s - 1)
        linarith
      dsimp [perturb, absError]
      calc
        thetaScalar ε s * base ε s ≤
            (|thetaScalar ε s - 1| + 1) * base ε s :=
          mul_le_mul_of_nonneg_right hExp (Real.exp_nonneg _)
        _ = |thetaScalar ε s - 1| * base ε s + base ε s := by ring
    have hsum :
        (∫ s in K₁, (absError ε s + base ε s)) =
          (∫ s in K₁, absError ε s) + (∫ s in K₁, base ε s) := by
      exact integral_add hAint hBint
    have hAdiv : (∫ s in K₁, absError ε s) / (∫ s in K₁, base ε s) ≤ rho ε := by
      have hAv : 0 ≤ ∫ x in K, |θ ε x - 1| * Real.exp (-f x / ε) := by
        apply integral_nonneg_of_ae
        filter_upwards with x
        exact mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)
      have hBv : 0 ≤ ∫ x in K,
          (θ ε x + (θ ε x)⁻¹ - 2) * Real.exp (-f x / ε) := by
        apply integral_nonneg_of_ae
        filter_upwards with x
        have hu := Real.add_one_le_exp (-R x / ε)
        have huv := Real.add_one_le_exp (R x / ε)
        have hneg : -R x / ε = -(R x / ε) := by ring
        rw [hneg] at hu
        have hinv : (Real.exp (-R x / ε))⁻¹ = Real.exp (R x / ε) := by
          rw [← Real.exp_neg]
          congr 1
          ring
        rw [hinv]
        dsimp [θ]
        have hsum : 2 ≤ Real.exp (-R x / ε) + Real.exp (R x / ε) := by
          calc
            2 = (-(R x / ε) + 1) + (R x / ε + 1) := by ring
            _ ≤ Real.exp (-(R x / ε)) + Real.exp (R x / ε) := add_le_add hu huv
            _ = Real.exp (-R x / ε) + Real.exp (R x / ε) := by rw [← hneg]
        have hnonneg : 0 ≤ Real.exp (-R x / ε) + Real.exp (R x / ε) - 2 := by
          linarith
        exact mul_nonneg hnonneg (Real.exp_nonneg _)
      have herrA :
          (∫ x in K, |θ ε x - 1| * Real.exp (-f x / ε)) / Z ε ≤ err ε := by
        dsimp [err]
        exact le_add_of_nonneg_right (div_nonneg hBv hZpos.le)
      have hnum :
          (∫ s in K₁, absError ε s) / (∫ s in K₁, base ε s) ≤ err ε := by
        rw [← hNumEq, ← hZeq]
        exact herrA
      exact le_trans hnum (le_abs_self (err ε))
    have hmain :
        (∫ s in K₁, perturb ε s) ≤
          (1 + rho ε) * (∫ s in K₁, base ε s) := by
      rw [hsum] at hQle
      have hmassA :
          (∫ s in K₁, absError ε s) ≤ rho ε * (∫ s in K₁, base ε s) :=
        (div_le_iff₀ hZscalar).1 hAdiv
      nlinarith [hQle, hmassA]
    have hpertEq :
        (∫ s in I, Real.exp (-(g s - omegaMod (g s)) / ε)) =
          ∫ s in K₁, perturb ε s := by
      rw [hI]
      apply setIntegral_congr_fun hK₁open.measurableSet
      intro s hs
      have hw := hwEqOn s hs
      calc
        Real.exp (-(g s - omegaMod (g s)) / ε) =
            Real.exp (omegaMod (g s) / ε) * Real.exp (-g s / ε) := by
          rw [← Real.exp_add]
          congr 1
          ring
        _ = perturb ε s := by simp [perturb, thetaScalar, base, hw]
    rw [hpertEq]
    simpa [GKEK.Internal.Diffusive.profileIntegral, K₁, hI] using hmain
  · exact hProfileInt
  · refine ⟨c_f, ε₀, hc_f, hε₀, ?_⟩
    intro ε hε hε₀'
    have hmassZ : c_f * ε ^ 1 ≤ Z ε := by
      simpa [Z] using hmass ε hε hε₀'
    rw [hZeq] at hmassZ
    simpa [GKEK.Internal.Diffusive.profileIntegral, K₁, hI, pow_one] using hmassZ

private theorem centerlineHamContinuous {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hUlip : LocallyLipschitz U) : Continuous (GKEK.ham U) := by
  have hqLip : LocallyLipschitz (fun x : GKEK.Phase d => x.q) := by
    let L : GKEK.Phase d →L[ℝ] GKEK.Pos d := WithLp.fstL 2 ℝ _ _
    have hL : LocallyLipschitz (fun x : GKEK.Phase d => L x) :=
      L.lipschitzWith.locallyLipschitz
    simpa [L, GKEK.Phase.q] using hL
  have hpLip : LocallyLipschitz (fun x : GKEK.Phase d => x.p) := by
    let L : GKEK.Phase d →L[ℝ] GKEK.Pos d := WithLp.sndL 2 ℝ _ _
    have hL : LocallyLipschitz (fun x : GKEK.Phase d => L x) :=
      L.lipschitzWith.locallyLipschitz
    simpa [L, GKEK.Phase.p] using hL
  have hnorm : LipschitzWith 1 (fun p : GKEK.Pos d => ‖p‖) :=
    LipschitzWith.of_dist_le_mul fun p q => by
      rw [Real.dist_eq]
      simpa [dist_eq_norm] using abs_norm_sub_norm_le p q
  have hkineticLip : LocallyLipschitz
      (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) := by
    have hnormLip := hnorm.locallyLipschitz.comp hpLip
    have hsquare : ContDiff ℝ 1 (fun t : ℝ => t ^ 2) := by fun_prop
    have hdivide : ContDiff ℝ 1 (fun t : ℝ => t / 2) := by fun_prop
    simpa [Function.comp_def] using
      hdivide.locallyLipschitz.comp (hsquare.locallyLipschitz.comp hnormLip)
  have hHamLip : LocallyLipschitz (GKEK.ham U) := by
    change LocallyLipschitz (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    exact (hUlip.comp hqLip).add hkineticLip
  exact hHamLip.continuous

private theorem centerlineExpTailDivTendsto (r : ℝ) (hr : 0 < r) :
    Tendsto (fun ε : ℝ => Real.exp (-r / ε) / ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have harg : Tendsto (fun ε : ℝ => r * ε⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop' hr
  have hpow := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp harg
  have hconst : Tendsto (fun _ : ℝ => (1 / r)) (𝓝[>] (0 : ℝ)) (𝓝 (1 / r)) :=
    tendsto_const_nhds
  have hscaled : Tendsto
      (fun ε : ℝ => (1 / r) * ((r * ε⁻¹) ^ 1 * Real.exp (-(r * ε⁻¹))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [Function.comp_def, pow_one] using hconst.mul hpow
  have heq : (fun ε : ℝ => Real.exp (-r / ε) / ε) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε => (1 / r) * ((r * ε⁻¹) ^ 1 * Real.exp (-(r * ε⁻¹)))) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [pow_one, div_eq_mul_inv]
    field_simp [ne_of_gt hε, ne_of_gt hr]
  exact hscaled.congr' heq.symm

private theorem centerlineHasDerivAtSmul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (v : F) (t : ℝ) :
    HasDerivAt (fun u : ℝ => u • v) v t := by
  simpa only [one_smul, id_eq] using (hasDerivAt_id t).smul_const v

private theorem centerlineHasDerivAtAffine {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (z v : F) (t : ℝ) :
    HasDerivAt (fun u : ℝ => z + u • v) v t := by
  exact (centerlineHasDerivAtSmul v t).const_add z

/-- The centerline upper step in the proof of Proposition (cg:prop:global-geometry): the reduced
access centerline has weighted length at most the longitudinal profile mass up to a vanishing
relative error. -/
theorem globalCenterlineUpper {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (omegaMod : ℝ → ℝ)
    (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (N A B : Set (GKEK.Phase d)) (phi₀ : ℝ → ℝ)
    (scMinus scPlus rstar Hstar : ℝ) (rtilde : ℝ)
    (hScale : 0 < rtilde ∧ 100 * rtilde < rstar)
    (hAccess : GKEK.Internal.Diffusive.AccessGeometry U z P g G rtilde Hstar I Y N A B
      phi₀ scMinus scPlus)
    (hProfiles : ∃ r0, 0 < r0 ∧ ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ G ∧
      (∀ s, 0 ≤ g s) ∧ (∀ y, 0 ≤ G y) ∧ g 0 = 0 ∧ G 0 = 0 ∧
      Bornology.IsBounded {s | g s < r0} ∧ Bornology.IsBounded {y | G y < r0} ∧
      4 * rstar < r0 ∧ MonotoneOn omegaMod (Set.Icc (0 : ℝ) r0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (4 * rstar), 0 ≤ omegaMod t ∧ omegaMod t ≤ t / 8) ∧
      Tendsto (fun t => omegaMod t / t) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hSplit : ∀ s y, s ∈ I → y ∈ Y →
      |GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hstar - g s + G y)| ≤
        omegaMod (g s) + omegaMod (G y)) :
    ∃ Ψ : GKEK.Chart (2 * d - 1) → GKEK.Phase d, ∃ tMinus tPlus : ℝ,
      tMinus < tPlus ∧
      (∀ y ∈ Y, Ψ (WithLp.toLp 2 (tMinus, y)) ∈ A ∧
        Ψ (WithLp.toLp 2 (tPlus, y)) ∈ B) ∧
      (∀ s ∈ I, Ψ (WithLp.toLp 2 (s, 0)) = z + P (WithLp.toLp 2 (s, 0))) ∧
      AbsolutelyContinuousOnInterval
        (fun t : ℝ => Ψ (WithLp.toLp 2 (tMinus + (tPlus - tMinus) * t, 0))) 0 1 ∧
      ∃ ρ : ℝ → ℝ, Tendsto ρ (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ ρ ε ∧
          (∫ t in Set.Icc tMinus tPlus,
            Real.exp (GKEK.ham U (Ψ (WithLp.toLp 2 (t, 0))) / ε) *
              ‖P.symm (deriv (fun t => Ψ (WithLp.toLp 2 (t, 0))) t)‖) ≤
            (1 + ρ ε) * Real.exp (Hstar / ε) *
              GKEK.Internal.Diffusive.profileIntegral g I ε := by
  classical
  rcases hProfiles with ⟨r₀, hr₀, hgconv, hGconv, hgnonneg, hGnonneg, hgzero,
    hGzero, hgbounded, hGbounded, hrstar₀, hωmono, hωsmall, hωlim⟩
  rcases hAccess with ⟨tMinus, sMinus, sPlus, tPlus, hrAccess, hHstar,
    htMinus, hsMinus, hsPlus, hIends, hIdef, hYdef, hsc, hN, hphiSmooth,
    hphiRange, hphiLeft, hphiRight, hphiAnti, hphiZero, hphiDeriv,
    hterminalDisjoint, hterminalEnergy, hTubeData⟩
  rcases hTubeData with ⟨Ψ, Ψinv, O, V, ζ, hSep, hO, hV, hTube, hMaps,
    hMapsInv, hInv₁, hInv₂, hPsiC1, hPsiInvC1, hAxis, hFaceMinus,
    hFacePlus, hLowMinus, hLowPlus, _⟩
  have htMinusPlus : tMinus < tPlus := lt_trans htMinus (lt_trans hsMinus hsPlus)
  have hIopen : IsOpen I := by
    rw [hIdef]
    exact isOpen_lt (continuousOn_univ.mp (hgconv.continuousOn isOpen_univ)) continuous_const
  have hzeroY : (0 : EuclideanSpace ℝ (Fin (2 * d - 1))) ∈ Y := by
    rw [hYdef]
    simpa [hGzero] using hrAccess
  have hzeroYclosure : (0 : EuclideanSpace ℝ (Fin (2 * d - 1))) ∈ closure Y :=
    subset_closure hzeroY
  let e : GKEK.Chart (2 * d - 1) :=
    WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))
  let q : ℝ → GKEK.Chart (2 * d - 1) := fun t =>
    WithLp.toLp 2 (t, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))
  have hqEq : q = fun t => t • e := by
    funext t
    dsimp [q, e]
    rw [← WithLp.toLp_smul]
    congr 1
    ext <;> simp
  have hqC1 : ContDiff ℝ 1 q := by
    rw [hqEq]
    exact contDiff_smul_const e
  have hqMaps : MapsTo q (Icc tMinus tPlus) O := by
    intro t ht
    apply hTube
    apply Set.mem_image_of_mem
    exact ⟨ht, hzeroYclosure⟩
  let γ : ℝ → GKEK.Phase d := fun t => Ψ (q t)
  have hGammaC1 : ContDiffOn ℝ 1 γ (Icc tMinus tPlus) := by
    simpa [γ, Function.comp_def] using hPsiC1.comp hqC1.contDiffOn hqMaps
  have hAffineC1 : ContDiff ℝ 1 (fun t : ℝ => tMinus + (tPlus - tMinus) * t) := by
    fun_prop
  have hAffineMaps : MapsTo (fun t : ℝ => tMinus + (tPlus - tMinus) * t)
      (uIcc (0 : ℝ) 1) (Icc tMinus tPlus) := by
    intro t ht
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    constructor <;> dsimp <;> nlinarith [ht.1, ht.2, htMinusPlus]
  have hNormalizedAC : AbsolutelyContinuousOnInterval
      (fun t : ℝ => Ψ (q (tMinus + (tPlus - tMinus) * t))) 0 1 := by
    have hCD : ContDiffOn ℝ 1 (fun t : ℝ => γ (tMinus + (tPlus - tMinus) * t))
        (uIcc (0 : ℝ) 1) := hGammaC1.comp hAffineC1.contDiffOn hAffineMaps
    simpa [γ, q] using hCD.absolutelyContinuousOnInterval
  have hAxisOnI : ∀ s ∈ I, γ s = z + P (q s) := by
    intro s hs
    have hchart : q s ∈ WithLp.toLp 2 '' (closure I ×ˢ closure Y) := by
      exact ⟨(s, 0), ⟨subset_closure hs, hzeroYclosure⟩, rfl⟩
    exact hAxis (q s) hchart
  refine ⟨Ψ, tMinus, tPlus, htMinusPlus, ?_, ?_, hNormalizedAC, ?_⟩
  · intro y hy
    have hyclose : y ∈ closure Y := subset_closure hy
    let cMinus : GKEK.Chart (2 * d - 1) := WithLp.toLp 2 (tMinus, y)
    let cPlus : GKEK.Chart (2 * d - 1) := WithLp.toLp 2 (tPlus, y)
    have hminus : cMinus ∈ WithLp.toLp 2 '' ({tMinus} ×ˢ closure Y) := by
      exact ⟨(tMinus, y), ⟨by simp, hyclose⟩, rfl⟩
    have hplus : cPlus ∈ WithLp.toLp 2 '' ({tPlus} ×ˢ closure Y) := by
      exact ⟨(tPlus, y), ⟨by simp, hyclose⟩, rfl⟩
    constructor
    · exact interior_subset (hFaceMinus ⟨cMinus, hminus, rfl⟩)
    · exact interior_subset (hFacePlus ⟨cPlus, hplus, rfl⟩)
  · exact hAxisOnI
  · obtain ⟨rhoProfile, hrhoProfile, hprofilePert, hprofileInt, hmassData⟩ :=
      centerlineProfilePerturbation g omegaMod rtilde rstar r₀ I hScale.1 hScale.2
        hrstar₀ hgconv hgnonneg hgzero hgbounded hωmono hωsmall hωlim hIdef
    rcases hmassData with ⟨cProfile, epsProfile, hcProfile, hepsProfile, hmassProfile⟩
    have hrstar : 0 < rstar := by nlinarith [hScale.1, hScale.2]
    have hωzero : omegaMod 0 = 0 := by
      have hzero : (0 : ℝ) ∈ Icc 0 (4 * rstar) := by
        constructor
        · norm_num
        · nlinarith [hrstar]
      have h := hωsmall 0 hzero
      rcases h with ⟨hlo, hhi⟩
      linarith
    have hpsiFderiv : ContinuousOn (fderiv ℝ Ψ) O :=
      hPsiC1.continuousOn_fderiv_of_isOpen hO (by norm_num)
    have hlineDcont : ContinuousOn (fun t => fderiv ℝ Ψ (q t) e)
        (Icc tMinus tPlus) := by
      exact (hpsiFderiv.comp hqC1.continuous.continuousOn hqMaps).clm_apply
        continuousOn_const
    obtain ⟨D, hD⟩ := (isCompact_Icc : IsCompact (Icc tMinus tPlus)).exists_bound_of_continuousOn
      hlineDcont
    have hGammaDeriv (t : ℝ) (ht : t ∈ Icc tMinus tPlus) :
        deriv γ t = fderiv ℝ Ψ (q t) e := by
      have hqDeriv : HasDerivAt q e t := by
        rw [hqEq]
        simpa using (hasDerivAt_id t).smul_const e
      have hPsiDiff : DifferentiableAt ℝ Ψ (q t) :=
        (hPsiC1.contDiffAt (hO.mem_nhds (hqMaps ht))).differentiableAt (by norm_num)
      have hcomp := hPsiDiff.hasFDerivAt.comp_hasDerivAt t hqDeriv
      exact hcomp.deriv
    have hDerivativeCont : ContinuousOn (deriv γ) (Icc tMinus tPlus) :=
      hlineDcont.congr (by
        intro t ht
        exact hGammaDeriv t ht)
    have heNorm : ‖e‖ = 1 := by
      change ‖WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))‖ = 1
      rw [WithLp.norm_toLp_fst (p := 2) (α := ℝ)
        (β := EuclideanSpace ℝ (Fin (2 * d - 1)))]
      norm_num
    let v : GKEK.Phase d := P e
    have hGammaBridgeDeriv (t : ℝ) (ht : t ∈ I) : deriv γ t = v := by
      have hEq : γ =ᶠ[𝓝 t] (fun u => z + P (q u)) := by
        filter_upwards [hIopen.mem_nhds ht] with u hu
        exact hAxisOnI u hu
      have hline : (fun u : ℝ => z + P (q u)) = fun u => z + u • v := by
        funext u
        rw [hqEq]
        simp only [map_smul]
        rfl
      have hRight := centerlineHasDerivAtAffine z v t
      have hGamma := hRight.congr_of_eventuallyEq (hline.symm ▸ hEq)
      change deriv (fun u : ℝ => Ψ (q u)) t = v
      exact hGamma.deriv
    have hSpeed (t : ℝ) (ht : t ∈ Icc tMinus tPlus) :
        ‖P.symm (deriv γ t)‖ ≤ ‖P.symm.toContinuousLinearMap‖ * max 0 D := by
      rw [hGammaDeriv t ht]
      calc
        ‖P.symm ((fderiv ℝ Ψ (q t)) e)‖ ≤
            ‖P.symm.toContinuousLinearMap‖ * ‖(fderiv ℝ Ψ (q t)) e‖ :=
              P.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ ‖P.symm.toContinuousLinearMap‖ * max 0 D := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          exact (hD t ht).trans (le_max_right _ _)
    let speed : ℝ → ℝ := fun t => ‖P.symm (deriv γ t)‖
    let W : ℝ → ℝ → ℝ := fun ε t => Real.exp (GKEK.ham U (γ t) / ε) * speed t
    let model : ℝ → ℝ → ℝ := fun ε t => Real.exp (-(g t - omegaMod (g t)) / ε)
    let tailFactor : ℝ := ‖P.symm.toContinuousLinearMap‖ * max 0 D
    have hDerivativeSpeedCont : ContinuousOn speed (Icc tMinus tPlus) := by
      have hP : ContinuousOn (fun t => P.symm (deriv γ t)) (Icc tMinus tPlus) :=
        (P.symm.continuous.continuousOn : ContinuousOn P.symm Set.univ).comp hDerivativeCont
          (by intro t ht; exact Set.mem_univ (P.symm (deriv γ t)))
      simpa [speed, Function.comp_def] using
        continuous_norm.continuousOn.comp hP (by intro t ht; exact Set.mem_univ _)
    have hhamCont : Continuous (GKEK.ham U) := centerlineHamContinuous U hUlip
    have hEnergyCont : ContinuousOn (fun t => GKEK.ham U (γ t)) (Icc tMinus tPlus) :=
      (hhamCont.continuousOn : ContinuousOn (GKEK.ham U) Set.univ).comp hGammaC1.continuousOn
        (by intro t ht; exact Set.mem_univ _)
    have hWCont (ε : ℝ) : ContinuousOn (W ε) (Icc tMinus tPlus) := by
      have hExp : ContinuousOn (fun t => Real.exp (GKEK.ham U (γ t) / ε))
          (Icc tMinus tPlus) :=
        Real.continuous_exp.continuousOn.comp (hEnergyCont.div_const ε)
          (by intro t ht; exact Set.mem_univ _)
      change ContinuousOn (fun t => Real.exp (GKEK.ham U (γ t) / ε) * speed t)
        (Icc tMinus tPlus)
      exact hExp.mul hDerivativeSpeedCont
    have hWInterval (ε : ℝ) : IntervalIntegrable (W ε) volume tMinus tPlus :=
      (hWCont ε).mono (uIcc_subset_Icc ⟨le_rfl, htMinusPlus.le⟩
        ⟨htMinusPlus.le, le_rfl⟩) |>.intervalIntegrable
    have hWLeftInterval (ε : ℝ) : IntervalIntegrable (W ε) volume tMinus sMinus := by
      apply (hWCont ε).mono ?_ |>.intervalIntegrable
      intro t ht
      rw [uIcc_of_le htMinus.le] at ht
      exact ⟨ht.1, ht.2.trans (le_of_lt (lt_trans hsMinus hsPlus))⟩
    have hWBridgeInterval (ε : ℝ) : IntervalIntegrable (W ε) volume sMinus sPlus := by
      apply (hWCont ε).mono ?_ |>.intervalIntegrable
      intro t ht
      rw [uIcc_of_le hsMinus.le] at ht
      exact ⟨(le_of_lt htMinus).trans ht.1, ht.2.trans (le_of_lt hsPlus)⟩
    have hWRightInterval (ε : ℝ) : IntervalIntegrable (W ε) volume sPlus tPlus := by
      apply (hWCont ε).mono ?_ |>.intervalIntegrable
      intro t ht
      rw [uIcc_of_le hsPlus.le] at ht
      exact ⟨(le_of_lt (lt_trans htMinus hsMinus)).trans ht.1, ht.2⟩
    let tailLength : ℝ := (sMinus - tMinus) + (tPlus - sPlus)
    let tailCoeff : ℝ := tailFactor * tailLength / cProfile
    let ρ : ℝ → ℝ := fun ε =>
      rhoProfile ε + tailCoeff * (Real.exp (-rtilde / ε) / ε)
    have htailFactorNonneg : 0 ≤ tailFactor := by
      dsimp [tailFactor]
      positivity
    have htailLengthNonneg : 0 ≤ tailLength := by
      dsimp [tailLength]
      positivity
    have htailCoeffNonneg : 0 ≤ tailCoeff := by
      dsimp [tailCoeff]
      exact div_nonneg (mul_nonneg htailFactorNonneg htailLengthNonneg)
        (le_of_lt hcProfile)
    have htailLimit : Tendsto
        (fun ε : ℝ => tailCoeff * (Real.exp (-rtilde / ε) / ε))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (centerlineExpTailDivTendsto rtilde hScale.1)
    have hρLimit : Tendsto ρ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [ρ] using hrhoProfile.add htailLimit
    have hεsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < epsProfile := by
      exact Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hepsProfile)
    have hTailLengthPos : 0 < sMinus - tMinus ∧ 0 < tPlus - sPlus := by
      constructor <;> linarith [htMinus, hsMinus, hsPlus]
    refine ⟨ρ, hρLimit, ?_⟩
    filter_upwards [hprofilePert, hεsmall, self_mem_nhdsWithin] with ε hPert hεsmall hε
    have hρnonneg : 0 ≤ ρ ε := by
      dsimp [ρ]
      exact add_nonneg hPert.1 (mul_nonneg htailCoeffNonneg (div_nonneg
        (Real.exp_nonneg _) (le_of_lt hε)))
    have hSpeedBridge (t : ℝ) (ht : t ∈ I) : speed t = 1 := by
      change ‖P.symm (deriv γ t)‖ = 1
      rw [hGammaBridgeDeriv t ht]
      change ‖P.symm (P e)‖ = 1
      rw [P.symm_apply_apply]
      exact heNorm
    have hBridgeEnergy (t : ℝ) (ht : t ∈ I) :
        GKEK.ham U (γ t) ≤ Hstar - g t + omegaMod (g t) := by
      have hsplit0 := hSplit t 0 ht hzeroY
      have hsplitAxis : |GKEK.ham U (γ t) - (Hstar - g t)| ≤ omegaMod (g t) := by
        rw [hAxisOnI t ht]
        simpa [hGzero, hωzero] using hsplit0
      linarith [abs_le.mp hsplitAxis]
    have hBridgeExp (t : ℝ) (ht : t ∈ I) :
        Real.exp (GKEK.ham U (γ t) / ε) ≤
          Real.exp (Hstar / ε) * model ε t := by
      calc
        Real.exp (GKEK.ham U (γ t) / ε) ≤
            Real.exp ((Hstar - g t + omegaMod (g t)) / ε) :=
          Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hBridgeEnergy t ht)
            (le_of_lt hε))
        _ = Real.exp (Hstar / ε + (-(g t - omegaMod (g t)) / ε)) := by
          congr 1
          field_simp [ne_of_gt hε]
          ring
        _ = Real.exp (Hstar / ε) * model ε t := by
          rw [Real.exp_add]
    have hBridgePoint (t : ℝ) (ht : t ∈ I) : W ε t ≤
        Real.exp (Hstar / ε) * model ε t := by
      dsimp [W]
      rw [hSpeedBridge t ht, mul_one]
      exact hBridgeExp t ht
    have hModelInt : IntegrableOn (model ε) (Ioo sMinus sPlus) volume := by
      rw [← hIends]
      simpa [model] using hprofileInt ε hε
    have hModelInterval : IntervalIntegrable (model ε) volume sMinus sPlus :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hsMinus.le).2 hModelInt
    have hBridgeIntegral :
        (∫ t in sMinus..sPlus, W ε t) ≤
          Real.exp (Hstar / ε) * (∫ t in sMinus..sPlus, model ε t) := by
      calc
        (∫ t in sMinus..sPlus, W ε t) ≤
            ∫ t in sMinus..sPlus, Real.exp (Hstar / ε) * model ε t := by
          apply intervalIntegral.integral_mono_on_of_le_Ioo hsMinus.le (hWBridgeInterval ε)
            (hModelInterval.const_mul (Real.exp (Hstar / ε)))
          intro t ht
          exact hBridgePoint t (by rw [hIends]; exact ht)
        _ = Real.exp (Hstar / ε) * (∫ t in sMinus..sPlus, model ε t) := by
          rw [intervalIntegral.integral_const_mul]
    have hModelBridgeEq :
        (∫ t in sMinus..sPlus, model ε t) = ∫ t in I, model ε t := by
      rw [intervalIntegral.integral_of_le hsMinus.le,
        integral_Ioc_eq_integral_Ioo, ← hIends]
    have hBridgeBound :
        (∫ t in sMinus..sPlus, W ε t) ≤
          Real.exp (Hstar / ε) * ((1 + rhoProfile ε) *
            GKEK.Internal.Diffusive.profileIntegral g I ε) := by
      calc
        (∫ t in sMinus..sPlus, W ε t) ≤
            Real.exp (Hstar / ε) * (∫ t in sMinus..sPlus, model ε t) := hBridgeIntegral
        _ = Real.exp (Hstar / ε) * (∫ t in I, model ε t) := by rw [hModelBridgeEq]
        _ ≤ Real.exp (Hstar / ε) * ((1 + rhoProfile ε) *
              GKEK.Internal.Diffusive.profileIntegral g I ε) :=
            mul_le_mul_of_nonneg_left hPert.2 (Real.exp_nonneg _)
    let tailConst : ℝ := tailFactor * Real.exp ((Hstar - rtilde) / ε)
    have hTailLeftPoint (t : ℝ) (ht : t ∈ Icc tMinus sMinus) : W ε t ≤ tailConst := by
      have henergy := hLowMinus t ht 0 hzeroYclosure
      have hexp : Real.exp (GKEK.ham U (γ t) / ε) ≤
          Real.exp ((Hstar - rtilde) / ε) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right henergy (le_of_lt hε))
      have hspeed : speed t ≤ tailFactor := by
        simpa [tailFactor] using
          hSpeed t ⟨ht.1, ht.2.trans (le_of_lt (lt_trans hsMinus hsPlus))⟩
      dsimp [W, tailConst]
      calc
        Real.exp (GKEK.ham U (γ t) / ε) * speed t ≤
            Real.exp (GKEK.ham U (γ t) / ε) * tailFactor :=
          mul_le_mul_of_nonneg_left hspeed (Real.exp_nonneg _)
        _ = tailFactor * Real.exp (GKEK.ham U (γ t) / ε) := by ring
        _ ≤ tailFactor * Real.exp ((Hstar - rtilde) / ε) :=
          mul_le_mul_of_nonneg_left hexp htailFactorNonneg
    have hTailRightPoint (t : ℝ) (ht : t ∈ Icc sPlus tPlus) : W ε t ≤ tailConst := by
      have henergy := hLowPlus t ht 0 hzeroYclosure
      have hexp : Real.exp (GKEK.ham U (γ t) / ε) ≤
          Real.exp ((Hstar - rtilde) / ε) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right henergy (le_of_lt hε))
      have hspeed : speed t ≤ tailFactor := by
        simpa [tailFactor] using hSpeed t
          ⟨(le_of_lt (lt_trans htMinus hsMinus)).trans ht.1, ht.2⟩
      dsimp [W, tailConst]
      calc
        Real.exp (GKEK.ham U (γ t) / ε) * speed t ≤
            Real.exp (GKEK.ham U (γ t) / ε) * tailFactor :=
          mul_le_mul_of_nonneg_left hspeed (Real.exp_nonneg _)
        _ = tailFactor * Real.exp (GKEK.ham U (γ t) / ε) := by ring
        _ ≤ tailFactor * Real.exp ((Hstar - rtilde) / ε) :=
          mul_le_mul_of_nonneg_left hexp htailFactorNonneg
    have hTailLeftIntegral :
        (∫ t in tMinus..sMinus, W ε t) ≤
          (sMinus - tMinus) * tailFactor * Real.exp ((Hstar - rtilde) / ε) := by
      calc
        (∫ t in tMinus..sMinus, W ε t) ≤
            ∫ t in tMinus..sMinus, tailConst := by
          apply intervalIntegral.integral_mono_on (le_of_lt htMinus)
            (hWLeftInterval ε) intervalIntegrable_const
          intro t ht
          exact hTailLeftPoint t ht
        _ = (sMinus - tMinus) * tailFactor * Real.exp ((Hstar - rtilde) / ε) := by
          rw [intervalIntegral.integral_const]
          simp only [smul_eq_mul]
          dsimp [tailConst]
          ring
    have hTailRightIntegral :
        (∫ t in sPlus..tPlus, W ε t) ≤
          (tPlus - sPlus) * tailFactor * Real.exp ((Hstar - rtilde) / ε) := by
      calc
        (∫ t in sPlus..tPlus, W ε t) ≤
            ∫ t in sPlus..tPlus, tailConst := by
          apply intervalIntegral.integral_mono_on hsPlus.le
            (hWRightInterval ε) intervalIntegrable_const
          intro t ht
          exact hTailRightPoint t ht
        _ = (tPlus - sPlus) * tailFactor * Real.exp ((Hstar - rtilde) / ε) := by
          rw [intervalIntegral.integral_const]
          simp only [smul_eq_mul]
          dsimp [tailConst]
          ring
    have hTailIntegral :
        (∫ t in tMinus..sMinus, W ε t) + (∫ t in sPlus..tPlus, W ε t) ≤
          tailFactor * tailLength * Real.exp ((Hstar - rtilde) / ε) := by
      calc
        _ ≤ (sMinus - tMinus) * tailFactor * Real.exp ((Hstar - rtilde) / ε) +
            (tPlus - sPlus) * tailFactor * Real.exp ((Hstar - rtilde) / ε) :=
          add_le_add hTailLeftIntegral hTailRightIntegral
        _ = tailFactor * tailLength * Real.exp ((Hstar - rtilde) / ε) := by
          dsimp [tailLength]
          ring
    have hexpTailFactor :
        Real.exp ((Hstar - rtilde) / ε) =
          Real.exp (Hstar / ε) * Real.exp (-rtilde / ε) := by
      rw [show (Hstar - rtilde) / ε = Hstar / ε + (-rtilde / ε) by
          field_simp [ne_of_gt hε]
          ring, Real.exp_add]
    have hTailCompare :
        tailFactor * tailLength * Real.exp ((Hstar - rtilde) / ε) ≤
          Real.exp (Hstar / ε) *
            (tailCoeff * (Real.exp (-rtilde / ε) / ε)) *
              GKEK.Internal.Diffusive.profileIntegral g I ε := by
      have hcoef : 0 ≤ Real.exp (Hstar / ε) *
          (tailCoeff * (Real.exp (-rtilde / ε) / ε)) :=
        mul_nonneg (Real.exp_nonneg _) (mul_nonneg htailCoeffNonneg
          (div_nonneg (Real.exp_nonneg _) (le_of_lt hε)))
      calc
        tailFactor * tailLength * Real.exp ((Hstar - rtilde) / ε) =
            Real.exp (Hstar / ε) *
              (tailCoeff * (Real.exp (-rtilde / ε) / ε)) * (cProfile * ε) := by
          dsimp [tailCoeff]
          rw [hexpTailFactor]
          field_simp [ne_of_gt hcProfile, ne_of_gt hε]
        _ ≤ Real.exp (Hstar / ε) *
              (tailCoeff * (Real.exp (-rtilde / ε) / ε)) *
                GKEK.Internal.Diffusive.profileIntegral g I ε :=
          mul_le_mul_of_nonneg_left (hmassProfile ε hε hεsmall) hcoef
    have hTotalSplit :
        (∫ t in tMinus..tPlus, W ε t) =
          ((∫ t in tMinus..sMinus, W ε t) +
            (∫ t in sPlus..tPlus, W ε t)) +
              (∫ t in sMinus..sPlus, W ε t) := by
      calc
        (∫ t in tMinus..tPlus, W ε t) =
            (∫ t in tMinus..sPlus, W ε t) + (∫ t in sPlus..tPlus, W ε t) :=
          (intervalIntegral.integral_add_adjacent_intervals
            ((hWLeftInterval ε).trans (hWBridgeInterval ε)) (hWRightInterval ε)).symm
        _ = ((∫ t in tMinus..sMinus, W ε t) +
            (∫ t in sMinus..sPlus, W ε t)) +
              (∫ t in sPlus..tPlus, W ε t) := by
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hWLeftInterval ε) (hWBridgeInterval ε)]
        _ = _ := by ring
    have hSetInterval :
        (∫ t in Icc tMinus tPlus, W ε t) = (∫ t in tMinus..tPlus, W ε t) := by
      rw [integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le htMinusPlus.le]
    have hIntegralTarget :
        (∫ t in Icc tMinus tPlus,
          Real.exp (GKEK.ham U (Ψ (WithLp.toLp 2 (t, 0))) / ε) *
            ‖P.symm (deriv (fun t => Ψ (WithLp.toLp 2 (t, 0))) t)‖) =
        (∫ t in Icc tMinus tPlus, W ε t) := by
      congr 1
    have hTotalBound :
        (∫ t in Icc tMinus tPlus, W ε t) ≤
          (1 + ρ ε) * Real.exp (Hstar / ε) *
            GKEK.Internal.Diffusive.profileIntegral g I ε := by
      calc
        (∫ t in Icc tMinus tPlus, W ε t) =
            ((∫ t in tMinus..sMinus, W ε t) +
              (∫ t in sPlus..tPlus, W ε t)) +
                (∫ t in sMinus..sPlus, W ε t) :=
          hSetInterval.trans hTotalSplit
        _ ≤ Real.exp (Hstar / ε) *
              (tailCoeff * (Real.exp (-rtilde / ε) / ε)) *
                GKEK.Internal.Diffusive.profileIntegral g I ε +
            Real.exp (Hstar / ε) * ((1 + rhoProfile ε) *
              GKEK.Internal.Diffusive.profileIntegral g I ε) :=
          le_trans (add_le_add hTailIntegral hBridgeBound) (by
            calc
              tailFactor * tailLength * Real.exp ((Hstar - rtilde) / ε) +
                    Real.exp (Hstar / ε) * ((1 + rhoProfile ε) *
                      GKEK.Internal.Diffusive.profileIntegral g I ε) =
                  Real.exp (Hstar / ε) * ((1 + rhoProfile ε) *
                      GKEK.Internal.Diffusive.profileIntegral g I ε) +
                    tailFactor * tailLength * Real.exp ((Hstar - rtilde) / ε) := by ring
              _ ≤ Real.exp (Hstar / ε) * ((1 + rhoProfile ε) *
                      GKEK.Internal.Diffusive.profileIntegral g I ε) +
                    Real.exp (Hstar / ε) *
                      (tailCoeff * (Real.exp (-rtilde / ε) / ε)) *
                        GKEK.Internal.Diffusive.profileIntegral g I ε :=
                add_le_add_right hTailCompare _
              _ = Real.exp (Hstar / ε) *
                    (tailCoeff * (Real.exp (-rtilde / ε) / ε)) *
                      GKEK.Internal.Diffusive.profileIntegral g I ε +
                    Real.exp (Hstar / ε) * ((1 + rhoProfile ε) *
                      GKEK.Internal.Diffusive.profileIntegral g I ε) := by ring)
        _ = (1 + ρ ε) * Real.exp (Hstar / ε) *
              GKEK.Internal.Diffusive.profileIntegral g I ε := by
          dsimp [ρ]
          ring
    refine ⟨hρnonneg, ?_⟩
    calc
      (∫ t in Icc tMinus tPlus,
          Real.exp (GKEK.ham U (Ψ (WithLp.toLp 2 (t, 0))) / ε) *
            ‖P.symm (deriv (fun t => Ψ (WithLp.toLp 2 (t, 0))) t)‖) =
          (∫ t in Icc tMinus tPlus, W ε t) := hIntegralTarget
      _ ≤ (1 + ρ ε) * Real.exp (Hstar / ε) *
            GKEK.Internal.Diffusive.profileIntegral g I ε := hTotalBound

end GKEK.Internal.Diffusive
