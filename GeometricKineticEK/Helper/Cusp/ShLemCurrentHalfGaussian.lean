/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs
public import GeometricKineticEK.Helper.Capacity.CaLemKineticContinuity
public import GeometricKineticEK.Helper.Capacity.CaTerminalEllipsoidLipschitz
public import GeometricKineticEK.Helper.Wells.EqPotentialSelectionCapacityIdentification

/-!
# Half-Gaussian current estimate

This module proves continuity, integrability, and the exact directional Gaussian bound for the
configuration current associated with the selected forward potential.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace GKEK.Internal.Cusp

variable {d : ℕ}

private noncomputable def cuspLineIsometry : ℝ ≃ₗᵢ[ℝ] Pos 1 where
  toLinearEquiv := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm
  norm_map' := by
    intro t
    simp [PiLp.equivOfUnique, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

private noncomputable def cuspSplitIsometry (d : ℕ) (hd : 1 ≤ d) :
    Pos d ≃ₗᵢ[ℝ] WithLp 2 (Pos 1 × Pos (d - 1)) := by
  let hdim : 1 + (d - 1) = d := Nat.add_sub_of_le hd
  let eCast : Fin d ≃ Fin (1 + (d - 1)) := finCongr hdim.symm
  let eSum : Fin (1 + (d - 1)) ≃ Fin 1 ⊕ Fin (d - 1) := finSumFinEquiv.symm
  exact (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eCast).trans
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eSum).trans
      (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin 1 ⊕ Fin (d - 1) => ℝ)))

private noncomputable def cuspFirstVector (d : ℕ) (hd : 1 ≤ d) : Pos d :=
  EuclideanSpace.single ⟨0, by omega⟩ 1

private theorem cuspFirstVector_norm (d : ℕ) (hd : 1 ≤ d) :
    ‖cuspFirstVector d hd‖ = 1 := by
  simp [cuspFirstVector]

private noncomputable def cuspAlignIsometry (d : ℕ) (hd : 1 ≤ d)
    (e : Pos d) : Pos d ≃ₗᵢ[ℝ] Pos d :=
  (ℝ ∙ (cuspFirstVector d hd - e))ᗮ.reflection

private theorem cuspAlign_first (d : ℕ) (hd : 1 ≤ d) (e : Pos d) (he : ‖e‖ = 1) :
    cuspAlignIsometry d hd e (cuspFirstVector d hd) = e := by
  exact Submodule.reflection_sub (by rw [cuspFirstVector_norm, he])

private theorem cuspSplit_first (d : ℕ) (hd : 1 ≤ d) :
    cuspSplitIsometry d hd (cuspFirstVector d hd) =
      WithLp.toLp 2
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ), (0 : Pos (d - 1))) := by
  have hidx : finSumFinEquiv.symm
      ((finCongr (Nat.add_sub_of_le hd).symm) ⟨0, by omega⟩) = Sum.inl (0 : Fin 1) := by
    apply finSumFinEquiv.injective
    rw [finSumFinEquiv_apply_left]
    apply Fin.ext
    rfl
  simp only [cuspSplitIsometry, cuspFirstVector, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.piLpCongrLeft_single, PiLp.sumPiLpEquivProdLpPiLp]
  rw [hidx]
  classical
  simp only [Fin.isValue, LinearIsometryEquiv.coe_mk, LinearEquiv.trans_apply,
    WithLp.linearEquiv_apply, AddEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe,
    EquivLike.coe_coe, WithLp.addEquiv_apply, PiLp.ofLp_single,
    LinearEquiv.sumPiEquivProdPi_apply, Equiv.sumPiEquivProdPi_apply, ne_eq,
    reduceCtorEq, not_false_eq_true, Pi.single_eq_of_ne, LinearEquiv.prodCongr_apply,
    WithLp.linearEquiv_symm_apply, Equiv.invFun_as_coe, AddEquiv.coe_toEquiv_symm,
    WithLp.addEquiv_symm_apply, WithLp.toLp.injEq, Prod.mk.injEq, WithLp.toLp_eq_zero]
  constructor
  · apply congrArg (WithLp.toLp 2)
    funext i
    simp [Pi.single_apply]
  · rfl

private theorem cuspGaussianMass (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∫ x : Pos n, Real.exp (-‖x‖ ^ 2 / (2 * ε)) ∂volume =
      (2 * Real.pi * ε) ^ ((n : ℝ) / 2) := by
  have hb : 0 < (2 * ε)⁻¹ := inv_pos.mpr (by positivity)
  have hexp (x : Pos n) : -‖x‖ ^ 2 / (2 * ε) = -(2 * ε)⁻¹ * ‖x‖ ^ 2 := by
    field_simp
  rw [show (fun x : Pos n => Real.exp (-‖x‖ ^ 2 / (2 * ε))) =
      fun x => Real.exp (-(2 * ε)⁻¹ * ‖x‖ ^ 2) by funext x; rw [hexp]]
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  have hfinrank : Module.finrank ℝ (Pos n) = n := by
    simp [Pos]
  rw [hfinrank]
  congr 1
  field_simp

private theorem cuspGaussianIntegrable (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x : Pos n => Real.exp (-‖x‖ ^ 2 / (2 * ε))) volume := by
  apply Integrable.of_integral_ne_zero
  rw [cuspGaussianMass n hε]
  positivity

private theorem cuspRadialGaussianFirstMomentIntegrable (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x : Pos n => ‖x‖ * Real.exp (-‖x‖ ^ 2 / (2 * ε))) volume := by
  let b : ℝ := (2 * ε)⁻¹
  have hb : 0 < b := by positivity
  have hgauss : Integrable (fun x : Pos n => Real.exp (-b * ‖x‖ ^ 2)) volume := by
    apply (cuspGaussianIntegrable n hε).congr
    filter_upwards [] with x
    congr 1
    dsimp [b]
    field_simp
  have hgaussHalf : Integrable (fun x : Pos n => Real.exp (-(b / 2) * ‖x‖ ^ 2)) volume := by
    have h2ε : 0 < 2 * ε := by positivity
    apply (cuspGaussianIntegrable n h2ε).congr
    filter_upwards [] with x
    congr 1
    dsimp [b]
    field_simp
  have hbound : ∀ x : Pos n,
      ‖x‖ * Real.exp (-b * ‖x‖ ^ 2) ≤
        Real.exp (-b * ‖x‖ ^ 2) + (2 / b) * Real.exp (-(b / 2) * ‖x‖ ^ 2) := by
    intro x
    have hr : 0 ≤ ‖x‖ := norm_nonneg _
    have hy : 0 ≤ b * ‖x‖ ^ 2 / 2 := by positivity
    have hyexp : (b * ‖x‖ ^ 2 / 2) * Real.exp (-(b * ‖x‖ ^ 2 / 2)) ≤ Real.exp (-1) :=
      Real.mul_exp_neg_le_exp_neg_one _
    have hrSq : ‖x‖ ^ 2 ≤ (2 / b) * Real.exp (b * ‖x‖ ^ 2 / 2) := by
      let y := b * ‖x‖ ^ 2 / 2
      have hbound : y * Real.exp (-y) * Real.exp y ≤ Real.exp (-1) * Real.exp y := by
        simpa [y, mul_assoc] using
          (mul_le_mul_of_nonneg_right hyexp (Real.exp_nonneg y))
      have hexp : Real.exp (-y) * Real.exp y = 1 := by
        rw [← Real.exp_add]
        simp
      have hleft : y * Real.exp (-y) * Real.exp y = y := by
        calc
          y * Real.exp (-y) * Real.exp y = y * (Real.exp (-y) * Real.exp y) := by ring
          _ = y := by rw [hexp, mul_one]
      have hexple : Real.exp (-1) ≤ 1 := by
        calc
          Real.exp (-1) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by norm_num)
          _ = 1 := by simp
      have hright : Real.exp (-1) * Real.exp y ≤ Real.exp y := by
        simpa only [one_mul] using
          (mul_le_mul_of_nonneg_right hexple (Real.exp_nonneg y))
      have hy' : y ≤ Real.exp y := by
        calc
          y = y * Real.exp (-y) * Real.exp y := hleft.symm
          _ ≤ Real.exp (-1) * Real.exp y := hbound
          _ ≤ Real.exp y := hright
      dsimp [y] at hy'
      have := mul_le_mul_of_nonneg_left hy' (by positivity : 0 ≤ 2 / b)
      field_simp at this ⊢
      nlinarith
    have hrLe : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right hrLe (Real.exp_nonneg (-b * ‖x‖ ^ 2))
    calc
      ‖x‖ * Real.exp (-b * ‖x‖ ^ 2) ≤
          (1 + ‖x‖ ^ 2) * Real.exp (-b * ‖x‖ ^ 2) := this
      _ = Real.exp (-b * ‖x‖ ^ 2) +
          ‖x‖ ^ 2 * Real.exp (-b * ‖x‖ ^ 2) := by ring
      _ ≤ Real.exp (-b * ‖x‖ ^ 2) +
          (2 / b) * Real.exp (-(b / 2) * ‖x‖ ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_right hrSq (Real.exp_nonneg (-b * ‖x‖ ^ 2))
        have hexp : Real.exp (b * ‖x‖ ^ 2 / 2) * Real.exp (-b * ‖x‖ ^ 2) =
            Real.exp (-(b / 2) * ‖x‖ ^ 2) := by
          rw [← Real.exp_add]
          congr 1; ring
        rw [mul_assoc, hexp] at hmul
        linarith
  have hmajor : Integrable (fun x : Pos n =>
      Real.exp (-b * ‖x‖ ^ 2) + (2 / b) * Real.exp (-(b / 2) * ‖x‖ ^ 2)) volume :=
    hgauss.add (hgaussHalf.const_mul (2 / b))
  have htmp : Integrable (fun x : Pos n => ‖x‖ * Real.exp (-b * ‖x‖ ^ 2)) volume :=
    Integrable.mono' hmajor
    (by fun_prop : AEStronglyMeasurable
      (fun x : Pos n => ‖x‖ * Real.exp (-b * ‖x‖ ^ 2)) volume)
    (Filter.Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))] using hbound x)
  refine htmp.congr ?_
  filter_upwards [] with x
  congr 1
  dsimp [b]
  field_simp

private theorem cuspHalfLineGaussianMoment {ε : ℝ} (hε : 0 < ε) :
    ∫ t in Ioi (0 : ℝ), t * Real.exp (-t ^ 2 / (2 * ε)) = ε := by
  have hb : 0 < (2 * ε)⁻¹ := inv_pos.mpr (by positivity)
  have hg := integral_rpow_mul_exp_neg_mul_rpow (p := (2 : ℝ)) (q := (1 : ℝ))
    (by norm_num) (by norm_num) hb
  have hq : -(1 + 1 : ℝ) / 2 = -1 := by norm_num
  have hp : (1 + 1 : ℝ) / 2 = 1 := by norm_num
  rw [hq, hp] at hg
  calc
    _ = ∫ t in Ioi (0 : ℝ), t ^ (1 : ℝ) * Real.exp (-(2 * ε)⁻¹ * t ^ (2 : ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [Real.rpow_one, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      congr 1
      field_simp
    _ = ((2 * ε)⁻¹) ^ (-1 : ℝ) * (1 / 2) * Real.Gamma 1 := hg
    _ = ε := by
      rw [Real.rpow_neg_one, Real.Gamma_one]
      field_simp

private theorem cuspLineIsometry_apply (t : ℝ) : cuspLineIsometry t 0 = t := by
  simp [cuspLineIsometry, PiLp.equivOfUnique]

private theorem cuspDirectionalGaussianHalf (d : ℕ) (hd : 1 ≤ d) {ε : ℝ}
    (hε : 0 < ε) (e : Pos d) (he : ‖e‖ = 1) :
    ∫ p : Pos d, max (inner ℝ p e) 0 * Real.exp (-‖p‖ ^ 2 / (2 * ε)) ∂volume =
      ε * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2) := by
  let R := cuspAlignIsometry d hd e
  let S := cuspSplitIsometry d hd
  let T := R.symm.trans S
  let u : WithLp 2 (Pos 1 × Pos (d - 1)) :=
    WithLp.toLp 2 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ), (0 : Pos (d - 1)))
  have hR : R (cuspFirstVector d hd) = e := cuspAlign_first d hd e he
  have hS : S (cuspFirstVector d hd) = u := cuspSplit_first d hd
  have hTsym : T.symm u = e := by
    change R (S.symm u) = e
    have hSsym : S.symm u = cuspFirstVector d hd := by
      rw [← hS]
      exact S.symm_apply_apply _
    rw [hSsym, hR]
  have hproj (p : Pos d) : inner ℝ p e = (T p).fst 0 := by
    have hinner := T.inner_map_eq_flip p u
    rw [hTsym] at hinner
    rw [← hinner]
    simp [u, WithLp.prod_inner_apply, EuclideanSpace.inner_single_right]
  let f : Pos d → ℝ := fun p => max (inner ℝ p e) 0 * Real.exp (-‖p‖ ^ 2 / (2 * ε))
  let f₁ : Pos 1 → ℝ := fun x => max (x 0) 0 * Real.exp (-‖x‖ ^ 2 / (2 * ε))
  let f₂ : Pos (d - 1) → ℝ := fun z => Real.exp (-‖z‖ ^ 2 / (2 * ε))
  have hfactor (z : Pos 1 × Pos (d - 1)) :
      f (T.symm (WithLp.toLp 2 z)) = f₁ z.1 * f₂ z.2 := by
    have hproj' := hproj (T.symm (WithLp.toLp 2 z))
    have hnorm : ‖T.symm (WithLp.toLp 2 z)‖ ^ 2 = ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
      rw [T.symm.norm_map]
      simp [WithLp.prod_norm_sq_eq_of_L2]
    simp only [f, f₁, f₂, T.apply_symm_apply, WithLp.toLp_fst, hproj']
    rw [hnorm]
    have hexp : Real.exp (-(‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / (2 * ε)) =
        Real.exp (-‖z.1‖ ^ 2 / (2 * ε)) * Real.exp (-‖z.2‖ ^ 2 / (2 * ε)) := by
      rw [neg_div, add_div, ← Real.exp_add]
      congr 1; ring
    rw [hexp]
    ring
  have hchange :
      ∫ p : Pos d, f p ∂volume = ∫ z : Pos 1 × Pos (d - 1), f₁ z.1 * f₂ z.2 ∂volume := by
    calc
      ∫ p : Pos d, f p ∂volume = ∫ y : WithLp 2 (Pos 1 × Pos (d - 1)), f (T.symm y) ∂volume := by
        symm
        exact T.symm.measurePreserving.integral_comp T.symm.toHomeomorph.measurableEmbedding f
      _ = ∫ z : Pos 1 × Pos (d - 1), f (T.symm (WithLp.toLp 2 z)) ∂volume := by
        symm
        exact (WithLp.volume_preserving_toLp (Pos 1) (Pos (d - 1))).integral_comp
          (MeasurableEquiv.toLp 2 (Pos 1 × Pos (d - 1))).measurableEmbedding
          (fun y => f (T.symm y))
      _ = ∫ z : Pos 1 × Pos (d - 1), f₁ z.1 * f₂ z.2 ∂volume := by
        congr 1
        funext z
        exact hfactor z
  have hb : 0 < (2 * ε)⁻¹ := inv_pos.mpr (by positivity)
  have hscalar : Integrable (fun t : ℝ => max t 0 * Real.exp (-t ^ 2 / (2 * ε))) volume := by
    apply Integrable.mono' (integrable_mul_exp_neg_mul_sq hb).norm
    · fun_prop
    · filter_upwards [] with t
      have ht : 0 ≤ max t 0 := le_max_right _ _
      have habs : max t 0 ≤ |t| := by
        by_cases h : 0 ≤ t
        · rw [max_eq_left h, abs_of_nonneg h]
        · have ht' : t < 0 := lt_of_not_ge h
          rw [max_eq_right (le_of_lt ht'), abs_of_neg ht']
          linarith
      have hexp : -t ^ 2 / (2 * ε) = -(2 * ε)⁻¹ * t ^ 2 := by field_simp
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht (Real.exp_nonneg _)), hexp]
      have hexp' : Real.exp (-(2 * ε)⁻¹ * t ^ 2) =
          Real.exp (-((2 * ε)⁻¹ * t ^ 2)) := by congr 1; ring
      rw [hexp']
      simpa [abs_mul, abs_of_nonneg (Real.exp_nonneg _)] using
        (mul_le_mul_of_nonneg_right habs (Real.exp_nonneg (-((2 * ε)⁻¹ * t ^ 2))))
  have hlineInt : Integrable f₁ volume := by
    apply (cuspLineIsometry.measurePreserving.integrable_comp_emb
      cuspLineIsometry.toHomeomorph.measurableEmbedding).mp
    simpa [Function.comp_def, f₁, cuspLineIsometry_apply] using hscalar
  have hlineIntegral : ∫ x : Pos 1, f₁ x ∂volume = ε := by
    have hchangeLine :
        ∫ t : ℝ, f₁ (cuspLineIsometry t) ∂volume = ∫ x : Pos 1, f₁ x ∂volume :=
      cuspLineIsometry.measurePreserving.integral_comp
        cuspLineIsometry.toHomeomorph.measurableEmbedding f₁
    have hscalarEq :
        ∫ t : ℝ, max t 0 * Real.exp (-t ^ 2 / (2 * ε)) ∂volume = ε := by
      have hfun : (fun t : ℝ => max t 0 * Real.exp (-t ^ 2 / (2 * ε))) =
          (Ioi (0 : ℝ)).indicator (fun t => t * Real.exp (-t ^ 2 / (2 * ε))) := by
        funext t
        by_cases ht : 0 < t
        · simp [Set.indicator, ht, max_eq_left (le_of_lt ht)]
        · have htn : t ≤ 0 := le_of_not_gt ht
          simp [Set.indicator, ht, max_eq_right htn]
      rw [hfun, integral_indicator measurableSet_Ioi]
      exact cuspHalfLineGaussianMoment hε
    rw [← hchangeLine]
    simpa [f₁, cuspLineIsometry_apply] using hscalarEq
  have htransverse := cuspGaussianMass (d - 1) hε
  rw [hchange, Measure.volume_eq_prod, integral_prod_mul f₁ f₂, hlineIntegral, htransverse]
  congr 1
  rw [Nat.cast_sub hd]
  norm_num

private theorem cuspTiltedEllipsoidBall {d : ℕ} (q : Pos d) (θ r : ℝ)
    (hθ : 0 < θ) (hr : 0 < r) :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball (Phase.mk q 0) ρ ⊆ GKEK.tiltedEllipsoid q θ r := by
  refine ⟨r / (4 * (1 + θ)), div_pos hr (by positivity), ?_⟩
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hmk : x - Phase.mk q 0 = Phase.mk (x.q - q) x.p := by
    apply (WithLp.linearEquiv 2 ℝ (Pos d × Pos d)).injective
    ext <;> simp [Phase.q, Phase.p, Phase.mk]
  have hnormSq : ‖x - Phase.mk q 0‖ ^ 2 = ‖x.q - q‖ ^ 2 + ‖x.p‖ ^ 2 := by
    rw [hmk, WithLp.prod_norm_sq_eq_of_L2]
    simp [Phase.mk]
  have hqSq : ‖x.q - q‖ ^ 2 ≤ ‖x - Phase.mk q 0‖ ^ 2 := by
    rw [hnormSq]
    exact le_add_of_nonneg_right (sq_nonneg ‖x.p‖)
  have hpSq : ‖x.p‖ ^ 2 ≤ ‖x - Phase.mk q 0‖ ^ 2 := by
    rw [hnormSq]
    exact le_add_of_nonneg_left (sq_nonneg ‖x.q - q‖)
  have hq : ‖x.q - q‖ ≤ ‖x - Phase.mk q 0‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hqSq
  have hp : ‖x.p‖ ≤ ‖x - Phase.mk q 0‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hpSq
  have hpt : ‖x.p + θ • (x.q - q)‖ ≤ (1 + θ) * ‖x - Phase.mk q 0‖ := by
    calc
      ‖x.p + θ • (x.q - q)‖ ≤ ‖x.p‖ + ‖θ • (x.q - q)‖ := norm_add_le _ _
      _ = ‖x.p‖ + θ * ‖x.q - q‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hθ]
      _ ≤ (1 + θ) * ‖x - Phase.mk q 0‖ := by nlinarith
  have hnonneg : 0 ≤ ‖x - Phase.mk q 0‖ := norm_nonneg _
  have hsum : ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2 < r ^ 2 := by
    have hscale' : ‖x - Phase.mk q 0‖ * (4 * (1 + θ)) < r :=
      (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (1 + θ))).mp hx
    have hscale : (4 * (1 + θ)) * ‖x - Phase.mk q 0‖ < r := by nlinarith
    have hdist : ‖x - Phase.mk q 0‖ < r / 4 := by nlinarith
    have hqsmall : ‖x.q - q‖ < r / 4 := lt_of_le_of_lt hq hdist
    have hptsmall : ‖x.p + θ • (x.q - q)‖ < r / 4 := by
      calc
        ‖x.p + θ • (x.q - q)‖ ≤ (1 + θ) * ‖x - Phase.mk q 0‖ := hpt
        _ < r / 4 := by nlinarith
    have hqSq' : ‖x.q - q‖ ^ 2 < (r / 4) ^ 2 :=
      (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mpr hqsmall
    have hptSq' : ‖x.p + θ • (x.q - q)‖ ^ 2 < (r / 4) ^ 2 :=
      (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mpr hptsmall
    nlinarith
  change ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2 ≤ r ^ 2
  exact le_of_lt hsum

private theorem cuspSelectedForwardContinuousRange {d : ℕ} (U : Pos d → ℝ)
    (qa qb : Pos d) (hstand : GKEK.Standing U qa qb) (lam γ ε : ℝ)
    (hlevel : GKEK.IsLevel U qa qb lam) (A B : Set (Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (hAB : Disjoint A B) (hγ : 0 < γ) (hε : 0 < ε) :
    Continuous (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) ∧
      ∀ x, 0 ≤ GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x ∧
        GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x ≤ 1 := by
  rcases hstand with ⟨hUlip, hU0, hUconf, hqab, hminima⟩
  have hd : 0 < d := by
    by_contra hd0
    have hd0' : d = 0 := Nat.eq_zero_of_not_pos hd0
    subst d
    have : qa = qb := Subsingleton.elim _ _
    exact hqab this
  have hd' : 1 ≤ d := Nat.succ_le_iff.mpr hd
  have hUconf' : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
    obtain ⟨c, hc, C, hC⟩ := hUconf
    refine ⟨c, hc, max C 0, le_max_right _ _, ?_⟩
    intro q
    have hconf := hC q
    linarith [le_max_left C 0]
  have hqaMin : IsLocalMin U qa := by
    change qa ∈ {q | IsLocalMin U q}
    rw [hminima]
    simp
  have hqbMin : IsLocalMin U qb := by
    change qb ∈ {q | IsLocalMin U q}
    rw [hminima]
    simp
  have hmin : ∀ q, IsLocalMin U q → q = qa ∨ q = qb := by
    intro q hq
    have hq' : q ∈ ({qa, qb} : Set (Pos d)) := by
      rw [← hminima]
      exact hq
    simpa [Set.mem_insert_iff] using hq'
  obtain ⟨⟨θA, rA, hθA, hrA, hAeq⟩, hAwell⟩ := hA
  obtain ⟨⟨θB, rB, hθB, hrB, hBeq⟩, hBwell⟩ := hB
  let hA' : GKEK.IsTerminal U lam qa A := ⟨⟨θA, rA, hθA, hrA, hAeq⟩, hAwell⟩
  let hB' : GKEK.IsTerminal U lam qb B := ⟨⟨θB, rB, hθB, hrB, hBeq⟩, hBwell⟩
  have hAcl : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure A := by
    rw [hAeq]
    exact GKEK.Internal.Capacity.tiltedEllipsoidDomainClosure hd' qa θA rA hθA hrA
  have hBcl : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure B := by
    rw [hBeq]
    exact GKEK.Internal.Capacity.tiltedEllipsoidDomainClosure hd' qb θB rB hθB hrB
  obtain ⟨ρA, hρA, hAball⟩ := cuspTiltedEllipsoidBall qa θA rA hθA hrA
  obtain ⟨ρB, hρB, hBball⟩ := cuspTiltedEllipsoidBall qb θB rB hθB hrB
  have hAball' : Metric.ball (Phase.mk qa 0) ρA ⊆ A := by
    rw [hAeq]
    exact hAball
  have hBball' : Metric.ball (Phase.mk qb 0) ρB ⊆ B := by
    rw [hBeq]
    exact hBball
  let A' : {D : Set (Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D} :=
    ⟨A, hAcl⟩
  let B' : {D : Set (Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D} :=
    ⟨B, hBcl⟩
  obtain ⟨hk, hlim, hpoint, hstat, hrange, hcont, _, _⟩ :=
    GKEK.Internal.Capacity.kineticContinuity hd' U hUlip hU0 hUconf' γ ε hγ hε qa qb lam
      A B hA' hB' hqab hAB
  have hsel : ∀ x, GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x = hlim x :=
    GKEK.Internal.Wells.potentialSelectionCapacityIdentification hd U hUlip hU0
      (by
        obtain ⟨c, hc, C, hC⟩ := hUconf'
        exact ⟨c, C, hc, hC.1, hC.2⟩)
      qa qb hqaMin hqbMin hqab hmin γ ε lam ρA ρB hγ hε hρA hρB A' B' hAB
      hAball' hBball' hAwell hBwell .forward hk hlim hstat hpoint
  have hselFun : GKEK.Internal.Wells.selectedForwardPotential U γ ε A B = hlim := funext hsel
  · constructor
    · rw [hselFun]
      exact hcont
    · intro x
      simpa only [hsel] using hrange x

private theorem cuspBoltzmannSplit {d : ℕ} (U : Pos d → ℝ) (q p : Pos d) {ε : ℝ}
    (hε : 0 < ε) :
    Real.exp (-GKEK.ham U (Phase.mk q p) / ε) =
      Real.exp (-U q / ε) * Real.exp (-‖p‖ ^ 2 / (2 * ε)) := by
  simp only [GKEK.ham, Phase.mk, Phase.q, Phase.p, WithLp.ofLp_toLp]
  have harg : -(U q + ‖p‖ ^ 2 / 2) / ε = -U q / ε + -‖p‖ ^ 2 / (2 * ε) := by
    field_simp
    ring
  rw [harg, Real.exp_add]

private theorem cuspPhaseMkContinuousLeft {d : ℕ} (p : Pos d) :
    Continuous (fun q : Pos d => Phase.mk q p) := by
  change Continuous (fun q => WithLp.toLp 2 (q, p))
  exact (WithLp.prod_continuous_toLp 2 (Pos d) (Pos d)).comp
    (continuous_id.prodMk continuous_const)

private theorem cuspPhaseMkContinuousRight {d : ℕ} (q : Pos d) :
    Continuous (fun p : Pos d => Phase.mk q p) := by
  change Continuous (fun p => WithLp.toLp 2 (q, p))
  exact (WithLp.prod_continuous_toLp 2 (Pos d) (Pos d)).comp
    (continuous_const.prodMk continuous_id)

private theorem cuspPhaseEnergyContinuous {d : ℕ} (U : Pos d → ℝ)
    (hUcont : Continuous U) : Continuous (fun x : Phase d => GKEK.ham U x) := by
  have hq : Continuous (GKEK.Phase.q (d := d)) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).1)
    exact continuous_fst.comp (WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d))
  have hp : Continuous (GKEK.Phase.p (d := d)) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).2)
    exact continuous_snd.comp (WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d))
  change Continuous (fun x : Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
  exact (hUcont.comp hq).add ((continuous_norm.comp hp).pow 2 |>.div_const 2)

private theorem cuspMomentumIntegrandNormBound {d : ℕ} (U : Pos d → ℝ)
    (h : Phase d → ℝ) {ε : ℝ} (hε : 0 < ε) (hU0 : ∀ q, 0 ≤ U q)
    (h01 : ∀ x, 0 ≤ h x ∧ h x ≤ 1) (q p : Pos d) :
    ‖(h (Phase.mk q p) * Real.exp (-GKEK.ham U (Phase.mk q p) / ε)) • p‖ ≤
      ‖p‖ * Real.exp (-‖p‖ ^ 2 / (2 * ε)) := by
  have hcoef : 0 ≤ h (Phase.mk q p) * Real.exp (-GKEK.ham U (Phase.mk q p) / ε) :=
    mul_nonneg (h01 _).1 (Real.exp_nonneg _)
  have hUexp : Real.exp (-U q / ε) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hU0 q)) hε.le
  have hcoef' : h (Phase.mk q p) * Real.exp (-U q / ε) ≤ 1 := by
    calc
      h (Phase.mk q p) * Real.exp (-U q / ε) ≤ 1 * 1 :=
        mul_le_mul (h01 _).2 hUexp (Real.exp_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoef, cuspBoltzmannSplit U q p hε]
  calc
    (h (Phase.mk q p) * (Real.exp (-U q / ε) * Real.exp (-‖p‖ ^ 2 / (2 * ε)))) * ‖p‖ ≤
        (1 * Real.exp (-‖p‖ ^ 2 / (2 * ε))) * ‖p‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          calc
            h (Phase.mk q p) * (Real.exp (-U q / ε) * Real.exp (-‖p‖ ^ 2 / (2 * ε))) =
                (h (Phase.mk q p) * Real.exp (-U q / ε)) * Real.exp (-‖p‖ ^ 2 / (2 * ε)) := by ring
            _ ≤ 1 * Real.exp (-‖p‖ ^ 2 / (2 * ε)) :=
              mul_le_mul_of_nonneg_right hcoef' (Real.exp_nonneg _)
    _ = ‖p‖ * Real.exp (-‖p‖ ^ 2 / (2 * ε)) := by ring

private theorem cuspMomentumIntegrable {d : ℕ} (U : Pos d → ℝ) (h : Phase d → ℝ)
    {ε : ℝ} (hε : 0 < ε) (hU0 : ∀ q, 0 ≤ U q) (hUcont : Continuous U)
    (hcont : Continuous h) (h01 : ∀ x, 0 ≤ h x ∧ h x ≤ 1) (q : Pos d) :
    Integrable (fun p : Pos d =>
      (h (Phase.mk q p) * Real.exp (-GKEK.ham U (Phase.mk q p) / ε)) • p) volume := by
  have hdom := cuspRadialGaussianFirstMomentIntegrable d hε
  have henergy : Continuous (fun x : Phase d => GKEK.ham U x) :=
    cuspPhaseEnergyContinuous U hUcont
  have hpcont := cuspPhaseMkContinuousRight q
  have hscalar : Continuous (fun p : Pos d =>
      h (Phase.mk q p) * Real.exp (-GKEK.ham U (Phase.mk q p) / ε)) := by
    exact (hcont.comp hpcont).mul
      (Real.continuous_exp.comp ((henergy.comp hpcont).neg.div_const ε))
  have hmeas : AEStronglyMeasurable (fun p : Pos d =>
      (h (Phase.mk q p) * Real.exp (-GKEK.ham U (Phase.mk q p) / ε)) • p) volume := by
    exact (hscalar.smul continuous_id).aestronglyMeasurable
  apply Integrable.mono' hdom hmeas
  exact Filter.Eventually.of_forall fun p => cuspMomentumIntegrandNormBound U h hε hU0 h01 q p

private theorem cuspCurrentScalarIntegralBound {d : ℕ} (hd : 1 ≤ d)
    (U : Pos d → ℝ) (h : Phase d → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hU0 : ∀ q, 0 ≤ U q) (hUcont : Continuous U) (hcont : Continuous h)
    (h01 : ∀ x, 0 ≤ h x ∧ h x ≤ 1) (q e : Pos d) (he : ‖e‖ = 1) :
    |∫ p : Pos d, (h (Phase.mk q p) * Real.exp (-GKEK.ham U (Phase.mk q p) / ε)) *
        inner ℝ p e ∂volume| ≤
      (ε * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2)) * Real.exp (-U q / ε) := by
  let gauss : Pos d → ℝ := fun p => Real.exp (-‖p‖ ^ 2 / (2 * ε))
  let scalar : Pos d → ℝ := fun p =>
    (h (Phase.mk q p) * Real.exp (-GKEK.ham U (Phase.mk q p) / ε)) * inner ℝ p e
  let radial : Pos d → ℝ := fun p => ‖p‖ * gauss p
  have hradial : Integrable radial volume := by
    simpa [gauss, radial] using cuspRadialGaussianFirstMomentIntegrable d hε
  have henergy : Continuous (fun x : Phase d => GKEK.ham U x) :=
    cuspPhaseEnergyContinuous U hUcont
  have hphase := cuspPhaseMkContinuousRight q
  have hscalarCont : Continuous scalar := by
    dsimp [scalar]
    exact ((hcont.comp hphase).mul
      (Real.continuous_exp.comp ((henergy.comp hphase).neg.div_const ε))).mul
      (continuous_inner.comp (continuous_id.prodMk continuous_const))
  have hscalarInt : Integrable scalar volume := by
    apply Integrable.mono' hradial hscalarCont.aestronglyMeasurable
    filter_upwards [] with p
    have hcoeff : 0 ≤ h (Phase.mk q p) *
        Real.exp (-GKEK.ham U (Phase.mk q p) / ε) :=
      mul_nonneg (h01 _).1 (Real.exp_nonneg _)
    have hinner : |inner ℝ p e| ≤ ‖p‖ := by
      simpa [he] using abs_real_inner_le_norm p e
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hcoeff]
    have hvnorm := cuspMomentumIntegrandNormBound U h hε hU0 h01 q p
    calc
      h (Phase.mk q p) * Real.exp (-GKEK.ham U (Phase.mk q p) / ε) *
          |inner ℝ p e| ≤
        h (Phase.mk q p) * Real.exp (-GKEK.ham U (Phase.mk q p) / ε) * ‖p‖ := by
          exact mul_le_mul_of_nonneg_left hinner hcoeff
      _ = ‖(h (Phase.mk q p) *
          Real.exp (-GKEK.ham U (Phase.mk q p) / ε)) • p‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff]
      _ ≤ radial p := by simpa [radial, gauss] using hvnorm
  have heu : 0 < Real.exp (-U q / ε) := Real.exp_pos _
  have hupperPoint (e : Pos d) (p : Pos d) :
      (h (Phase.mk q p) * Real.exp (-GKEK.ham U (Phase.mk q p) / ε)) * inner ℝ p e ≤
        Real.exp (-U q / ε) * (max (inner ℝ p e) 0 * gauss p) := by
    rw [cuspBoltzmannSplit U q p hε]
    have hcoeff : h (Phase.mk q p) * Real.exp (-U q / ε) ≤ Real.exp (-U q / ε) := by
      calc
        h (Phase.mk q p) * Real.exp (-U q / ε) ≤ 1 * Real.exp (-U q / ε) :=
          mul_le_mul_of_nonneg_right (h01 _).2 (Real.exp_nonneg _)
        _ = Real.exp (-U q / ε) := by simp
    have hgauss_nonneg : 0 ≤ gauss p := Real.exp_nonneg _
    by_cases ht : 0 ≤ inner ℝ p e
    · rw [max_eq_left ht]
      calc
        (h (Phase.mk q p) * (Real.exp (-U q / ε) * gauss p)) * inner ℝ p e =
            ((h (Phase.mk q p) * Real.exp (-U q / ε)) * gauss p) * inner ℝ p e := by ring
        _ ≤ (Real.exp (-U q / ε) * gauss p) * inner ℝ p e := by
          apply mul_le_mul_of_nonneg_right _ ht
          exact mul_le_mul_of_nonneg_right hcoeff hgauss_nonneg
        _ = Real.exp (-U q / ε) * (inner ℝ p e * gauss p) := by ring
    · have ht' : inner ℝ p e < 0 := lt_of_not_ge ht
      rw [max_eq_right (le_of_lt ht')]
      have hleft : (h (Phase.mk q p) * (Real.exp (-U q / ε) * gauss p)) *
          inner ℝ p e ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (h01 _).1 (mul_nonneg (Real.exp_nonneg _) hgauss_nonneg))
          (le_of_lt ht')
      simpa using hleft
  have hupperPointNeg (p : Pos d) : -scalar p ≤
      Real.exp (-U q / ε) * (max (-inner ℝ p e) 0 * gauss p) := by
    have h := hupperPoint (-e) p
    simpa [scalar, gauss, inner_neg_right, neg_mul] using h
  have hposEq :
      ∫ p : Pos d, max (inner ℝ p e) 0 * gauss p ∂volume =
        ε * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2) := by
    simpa [gauss] using cuspDirectionalGaussianHalf d hd hε e he
  have hnegEq :
      ∫ p : Pos d, max (-inner ℝ p e) 0 * gauss p ∂volume =
        ε * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2) := by
    have hne : ‖-e‖ = 1 := by simpa [norm_neg] using he
    simpa [gauss, inner_neg_right] using cuspDirectionalGaussianHalf d hd hε (-e) hne
  have hkpos : 0 < ε * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2) := by positivity
  have hposBaseInt : Integrable (fun p : Pos d => max (inner ℝ p e) 0 * gauss p) volume :=
    Integrable.of_integral_ne_zero (by rw [hposEq]; exact ne_of_gt hkpos)
  have hnegBaseInt : Integrable (fun p : Pos d => max (-inner ℝ p e) 0 * gauss p) volume :=
    Integrable.of_integral_ne_zero (by rw [hnegEq]; exact ne_of_gt hkpos)
  have hposInt : Integrable (fun p : Pos d =>
      Real.exp (-U q / ε) * (max (inner ℝ p e) 0 * gauss p)) volume :=
    hposBaseInt.const_mul (Real.exp (-U q / ε))
  have hnegInt : Integrable (fun p : Pos d =>
      Real.exp (-U q / ε) * (max (-inner ℝ p e) 0 * gauss p)) volume :=
    hnegBaseInt.const_mul (Real.exp (-U q / ε))
  have hupper := integral_mono hscalarInt hposInt
    (fun p => hupperPoint e p)
  have hupper' : ∫ p, scalar p ∂volume ≤
      Real.exp (-U q / ε) * (ε * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2)) := by
    calc
      ∫ p, scalar p ∂volume ≤ ∫ p, Real.exp (-U q / ε) *
          (max (inner ℝ p e) 0 * gauss p) ∂volume := hupper
      _ = Real.exp (-U q / ε) *
          (ε * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2)) := by rw [integral_const_mul, hposEq]
  have hlower := integral_mono hscalarInt.neg hnegInt
    (fun p => hupperPointNeg p)
  have hlowerBound : ∫ p, -scalar p ∂volume ≤
      Real.exp (-U q / ε) * (ε * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2)) := by
    calc
      ∫ p, -scalar p ∂volume ≤ ∫ p, Real.exp (-U q / ε) *
          (max (-inner ℝ p e) 0 * gauss p) ∂volume := hlower
      _ = Real.exp (-U q / ε) *
          (ε * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2)) := by rw [integral_const_mul, hnegEq]
  have hlower' : -(Real.exp (-U q / ε) *
      (ε * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2))) ≤ ∫ p, scalar p ∂volume := by
    have hh : -(∫ p, scalar p ∂volume) ≤
        Real.exp (-U q / ε) * (ε * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2)) := by
      simpa only [integral_neg] using hlowerBound
    linarith
  have hscalarAbs : |∫ p, scalar p ∂volume| ≤
      Real.exp (-U q / ε) * (ε * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2)) :=
    abs_le.mpr ⟨hlower', hupper'⟩
  simpa [scalar, mul_comm] using hscalarAbs

/-- The half gaussian step in the proof of Lemma (sh:lem:current): continuity, integrability, and
the exact half-Gaussian pointwise bound for the selected saddle current. -/
theorem cuspCurrentHalfGaussian {d : ℕ}
    (U : Pos d → ℝ) (qa qb : Pos d) (hstand : GKEK.Standing U qa qb)
    (lam γ ε : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (A B : Set (Phase d)) (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B) (hAB : Disjoint A B)
    (hγ : 0 < γ) (hε : 0 < ε) :
    let h := GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
    let j := (cuspCurrentData U ε h).current
    Continuous h ∧
      (∀ x, 0 ≤ h x ∧ h x ≤ 1) ∧
      (∀ q, Integrable (fun p : Pos d =>
        (h (Phase.mk q p) * Real.exp (-GKEK.ham U (Phase.mk q p) / ε)) • p) volume) ∧
      Continuous j ∧ Integrable j volume ∧
      ∀ q, ‖j q‖ ≤ (cuspCurrentData U ε h).prefactor * Real.exp (-U q / ε) := by
  let h := GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
  let j := (cuspCurrentData U ε h).current
  have hsel := cuspSelectedForwardContinuousRange U qa qb hstand lam γ ε hlevel A B hA hB
    hAB hγ hε
  have hhcont : Continuous h := hsel.1
  have hh01 : ∀ x, 0 ≤ h x ∧ h x ≤ 1 := hsel.2
  rcases hstand with ⟨hUlip, hU0, hUconf, hqab, hminima⟩
  have hd : 1 ≤ d := by
    by_contra hnot
    have hd0 : d = 0 := by omega
    subst d
    exact hqab (Subsingleton.elim _ _)
  have hUcont : Continuous U := hUlip.continuous
  have hslice : ∀ q, Integrable (fun p : Pos d =>
      (h (Phase.mk q p) * Real.exp (-GKEK.ham U (Phase.mk q p) / ε)) • p) volume := by
    intro q
    exact cuspMomentumIntegrable U h hε hU0 hUcont hhcont hh01 q
  have hjform (q : Pos d) : j q = -∫ p : Pos d,
      (h (Phase.mk q p) * Real.exp (-GKEK.ham U (Phase.mk q p) / ε)) • p ∂volume := rfl
  have hjcont : Continuous j := by
    apply continuous_iff_seqContinuous.mpr
    intro qs q hq
    change Tendsto (fun n => -∫ p : Pos d,
      (h (Phase.mk (qs n) p) * Real.exp (-GKEK.ham U (Phase.mk (qs n) p) / ε)) • p ∂volume)
      atTop (𝓝 (-∫ p : Pos d,
        (h (Phase.mk q p) * Real.exp (-GKEK.ham U (Phase.mk q p) / ε)) • p ∂volume))
    let F : ℕ → Pos d → Pos d := fun n p =>
      (h (Phase.mk (qs n) p) * Real.exp (-GKEK.ham U (Phase.mk (qs n) p) / ε)) • p
    let bound : Pos d → ℝ := fun p => ‖p‖ * Real.exp (-‖p‖ ^ 2 / (2 * ε))
    have hdom : Integrable bound volume := cuspRadialGaussianFirstMomentIntegrable d hε
    have henergy : Continuous (fun x : Phase d => GKEK.ham U x) :=
      cuspPhaseEnergyContinuous U hUcont
    have hFmeas : ∀ n, AEStronglyMeasurable (F n) volume := by
      intro n
      dsimp [F]
      have hpcont := cuspPhaseMkContinuousRight (qs n)
      have hscalar : Continuous (fun p : Pos d =>
          h (Phase.mk (qs n) p) * Real.exp (-GKEK.ham U (Phase.mk (qs n) p) / ε)) := by
        exact (hhcont.comp hpcont).mul
          (Real.continuous_exp.comp ((henergy.comp hpcont).neg.div_const ε))
      exact (hscalar.smul continuous_id).aestronglyMeasurable
    have hFbound : ∀ n, ∀ᵐ p ∂volume, ‖F n p‖ ≤ bound p := by
      intro n
      filter_upwards [] with p
      simpa [F] using cuspMomentumIntegrandNormBound U h hε hU0 hh01 (qs n) p
    have hpoint : ∀ᵐ p ∂volume,
        Tendsto (fun n => F n p) atTop (𝓝 ((h (Phase.mk q p) *
          Real.exp (-GKEK.ham U (Phase.mk q p) / ε)) • p)) := by
      filter_upwards [] with p
      have hphase := cuspPhaseMkContinuousLeft p
      have hfn : Continuous (fun r : Pos d =>
          (h (Phase.mk r p) * Real.exp (-GKEK.ham U (Phase.mk r p) / ε)) • p) := by
        have hscalar : Continuous (fun r : Pos d =>
            h (Phase.mk r p) * Real.exp (-GKEK.ham U (Phase.mk r p) / ε)) := by
          exact (hhcont.comp hphase).mul
            (Real.continuous_exp.comp ((henergy.comp hphase).neg.div_const ε))
        exact hscalar.smul continuous_const
      exact hfn.continuousAt.tendsto.comp hq
    have hlim := tendsto_integral_filter_of_dominated_convergence bound
      (Filter.Eventually.of_forall hFmeas)
      (Filter.Eventually.of_forall hFbound) hdom hpoint
    simpa [F, Function.comp_def] using hlim.neg
  have hjbound : ∀ q, ‖j q‖ ≤ (cuspCurrentData U ε h).prefactor * Real.exp (-U q / ε) := by
    intro q
    change ‖-∫ p : Pos d,
      (h (Phase.mk q p) * Real.exp (-GKEK.ham U (Phase.mk q p) / ε)) • p ∂volume‖ ≤
        ε * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2) * Real.exp (-U q / ε)
    rw [norm_neg]
    let v : Pos d := ∫ p : Pos d,
      (h (Phase.mk q p) * Real.exp (-GKEK.ham U (Phase.mk q p) / ε)) • p ∂volume
    change ‖v‖ ≤ ε * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2) * Real.exp (-U q / ε)
    by_cases hv : v = 0
    · rw [hv, norm_zero]
      positivity
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let e : Pos d := ‖v‖⁻¹ • v
      have he : ‖e‖ = 1 := by
        dsimp [e]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvpos)]
        field_simp
      have hdot : inner ℝ v e = ‖v‖ := by
        dsimp [e]
        rw [inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hvpos.ne']
      have hcomm := ContinuousLinearMap.integral_comp_comm (innerSL ℝ e)
        (hslice q)
      have hinner : ∫ p : Pos d,
          (h (Phase.mk q p) * Real.exp (-GKEK.ham U (Phase.mk q p) / ε)) *
            inner ℝ p e ∂volume = inner ℝ v e := by
        simpa [v, innerSL_apply_apply, inner_smul_right, real_inner_comm] using hcomm
      have hsc := cuspCurrentScalarIntegralBound hd U h hε hU0 hUcont hhcont hh01 q e he
      rw [hinner, hdot, abs_of_nonneg (norm_nonneg _)] at hsc
      simpa [cuspCurrentData, mul_comm] using hsc
  have hjint : Integrable j volume := by
    obtain ⟨c, hc, C, hconf⟩ := hUconf
    let η : ℝ := ε / (2 * c)
    have hη : 0 < η := by dsimp [η]; positivity
    have hconfGaussian : Integrable (fun q : Pos d =>
        Real.exp (-(c / ε) * ‖q‖ ^ 2)) volume := by
      apply (cuspGaussianIntegrable d hη).congr
      filter_upwards [] with q
      congr 1
      dsimp [η]
      field_simp
    have hmajor : Integrable (fun q : Pos d =>
        (cuspCurrentData U ε h).prefactor * Real.exp (C / ε) *
          Real.exp (-(c / ε) * ‖q‖ ^ 2)) volume :=
      hconfGaussian.const_mul ((cuspCurrentData U ε h).prefactor * Real.exp (C / ε))
    apply Integrable.mono' hmajor hjcont.aestronglyMeasurable
    filter_upwards [] with q
    have harg : -U q / ε ≤ C / ε + -(c / ε) * ‖q‖ ^ 2 := by
      have hdiv := div_le_div_of_nonneg_right (hconf q) hε.le
      have hscale : (c * ‖q‖ ^ 2 - C) / ε =
          c / ε * ‖q‖ ^ 2 - C / ε := by
        field_simp
      rw [hscale] at hdiv
      have heq : -((c / ε) * ‖q‖ ^ 2 - C / ε) =
          C / ε + -(c / ε) * ‖q‖ ^ 2 := by ring
      have hneg := neg_le_neg hdiv
      simpa only [neg_div] using hneg.trans_eq heq
    have hboltz : Real.exp (-U q / ε) ≤
        Real.exp (C / ε) * Real.exp (-(c / ε) * ‖q‖ ^ 2) := by
      calc
        Real.exp (-U q / ε) ≤ Real.exp (C / ε + -(c / ε) * ‖q‖ ^ 2) :=
          Real.exp_le_exp.mpr harg
        _ = Real.exp (C / ε) * Real.exp (-(c / ε) * ‖q‖ ^ 2) := by rw [Real.exp_add]
    have hpref : 0 ≤ (cuspCurrentData U ε h).prefactor := by
      change 0 ≤ ε * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2)
      positivity
    calc
      ‖j q‖ ≤ (cuspCurrentData U ε h).prefactor * Real.exp (-U q / ε) := hjbound q
      _ ≤ (cuspCurrentData U ε h).prefactor *
          (Real.exp (C / ε) * Real.exp (-(c / ε) * ‖q‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hboltz hpref
      _ = (cuspCurrentData U ε h).prefactor * Real.exp (C / ε) *
          Real.exp (-(c / ε) * ‖q‖ ^ 2) := by ring
  dsimp [h, j]
  exact ⟨hhcont, hh01, hslice, hjcont, hjint, hjbound⟩

end GKEK.Internal.Cusp

end
