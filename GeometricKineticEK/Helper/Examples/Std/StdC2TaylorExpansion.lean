/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Second-order Taylor expansion at a point
-/

@[expose] public section

open Filter Topology Set Asymptotics

namespace GKEK.Internal.Examples.Std

/-- The second-order Taylor expansion; the standard second-order expansion used. -/
private theorem c2TaylorExpansionAux {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : E → F) (q : E) (hU : ContDiffAt ℝ 2 U q) :
    (fun ξ : E => U (q + ξ) - U q - fderiv ℝ U q ξ -
      (1 / 2 : ℝ) • ((fderiv ℝ (fderiv ℝ U) q ξ) ξ)) =o[𝓝 (0 : E)]
      (fun ξ => ‖ξ‖ ^ 2) := by
  let H := fderiv ℝ (fderiv ℝ U) q
  have hfd : HasFDerivAt (fderiv ℝ U) H q := by
    have hcont : ContDiffAt ℝ 1 (fderiv ℝ U) q :=
      hU.fderiv_right (m := 1) (by norm_num)
    exact hcont.differentiableAt (by norm_num) |>.hasFDerivAt
  have hrem :
      (fun y : E => fderiv ℝ U y - fderiv ℝ U q - H (y - q)) =o[𝓝 q]
        (fun y => y - q) :=
    (hasFDerivAt_iff_isLittleO.mp hfd)
  rcases hU.contDiffOn (m := 2) le_rfl (by simp) with ⟨s, hs, hUs⟩
  rcases Metric.mem_nhds_iff.mp hs with ⟨r₀, hr₀, hball₀⟩
  refine (isLittleO_iff.2 fun ε hε => ?_)
  have hrem_event : ∀ᶠ y : E in 𝓝 q,
      ‖fderiv ℝ U y - fderiv ℝ U q - H (y - q)‖ ≤ ε * ‖y - q‖ :=
    (isLittleO_iff.mp hrem) hε
  rcases Metric.mem_nhds_iff.mp (Filter.eventually_iff.mp hrem_event) with
    ⟨r₁, hr₁, hball₁⟩
  let r := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  have hr_le₀ : r ≤ r₀ := min_le_left _ _
  have hr_le₁ : r ≤ r₁ := min_le_right _ _
  have hξ_event : ∀ᶠ ξ : E in 𝓝 (0 : E), ξ ∈ Metric.ball 0 r :=
    Metric.ball_mem_nhds 0 hr
  filter_upwards [hξ_event] with ξ hξ
  have hξnorm : ‖ξ‖ < r := by
    simpa only [Metric.mem_ball, dist_eq_norm, norm_zero, sub_zero] using hξ
  have path_mem_ball (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (δ : ℝ)
      (hδ : r ≤ δ) : q + t • ξ ∈ Metric.ball q δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    calc
      ‖q + t • ξ - q‖ = ‖t • ξ‖ := by congr 1; abel
      _ = t * ‖ξ‖ := by simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      _ ≤ ‖ξ‖ := mul_le_of_le_one_left (norm_nonneg ξ) ht.2
      _ < r := hξnorm
      _ ≤ δ := hδ
  let γ : ℝ → F := (fun t => U (q + t • ξ)) - (fun _ => U q) -
    (fun t => t • (fderiv ℝ U q ξ)) - (fun t => (t ^ 2 / 2) • ((H ξ) ξ))
  have hγ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt γ
        ((fderiv ℝ U (q + t • ξ) ξ) - fderiv ℝ U q ξ - t • ((H ξ) ξ))
        (Icc (0 : ℝ) 1) t := by
    intro t ht
    let y : E := q + t • ξ
    have hy₁ : y ∈ Metric.ball q r₁ := by
      exact path_mem_ball t ht r₁ hr_le₁
    have hy₀ : y ∈ Metric.ball q r₀ := by
      exact path_mem_ball t ht r₀ hr_le₀
    have hsn : s ∈ 𝓝 y := by
      apply Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hy₀)
      exact hball₀
    have hUy : ContDiffAt ℝ 2 U y := hUs.contDiffAt hsn
    have hpath : HasDerivAt (fun u : ℝ => q + u • ξ) ξ t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const ξ).const_add q
    have hfirst : HasDerivAt (fun u : ℝ => U (q + u • ξ))
        (fderiv ℝ U y ξ) t := by
      simpa only [Function.comp_def, y] using
        (hUy.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hpath
    have hlinear : HasDerivAt (fun u : ℝ => u • (fderiv ℝ U q ξ))
        (fderiv ℝ U q ξ) t := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const (fderiv ℝ U q ξ)
    have hquad : HasDerivAt (fun u : ℝ => (u ^ 2 / 2) • ((H ξ) ξ))
        (t • ((H ξ) ξ)) t := by
      have hid : HasDerivAt (fun u : ℝ => u) (1 : ℝ) t := hasDerivAt_id' t
      have hpow : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
        convert HasDerivAt.pow hid 2 using 1
        norm_num
      have hdiv := (hpow.div_const (2 : ℝ)).smul_const ((H ξ) ξ)
      convert hdiv using 1
      norm_num
    have hγ : HasDerivAt γ
        (fderiv ℝ U y ξ - fderiv ℝ U q ξ - t • ((H ξ) ξ)) t := by
      simpa only [γ, sub_apply, sub_zero] using
        ((hfirst.sub (hasDerivAt_const t (U q))).sub hlinear).sub hquad
    have hy_sub : y - q = t • ξ := by
      dsimp [y]
      abel
    have hlin_eval : (H (y - q)) ξ = t • ((H ξ) ξ) := by
      rw [hy_sub]
      simp only [map_smul, smul_apply]
    have hγ' : fderiv ℝ U y ξ - fderiv ℝ U q ξ - t • ((H ξ) ξ) =
        (fderiv ℝ U y - fderiv ℝ U q - H (y - q)) ξ := by
      rw [sub_apply, sub_apply, hlin_eval]
    simpa only [y] using hγ.hasDerivWithinAt
  have hγ_bound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖(fderiv ℝ U (q + t • ξ) ξ) - fderiv ℝ U q ξ - t • ((H ξ) ξ)‖ ≤
        ε * ‖ξ‖ ^ 2 := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    have hy₁ : q + t • ξ ∈ Metric.ball q r₁ :=
      path_mem_ball t ht' r₁ hr_le₁
    have hy_sub : (q + t • ξ) - q = t • ξ := by abel
    have hsmall := Set.mem_ofPred_eq.mp (hball₁ hy₁)
    have hrewrite : (fderiv ℝ U (q + t • ξ) - fderiv ℝ U q -
        H ((q + t • ξ) - q)) ξ =
        fderiv ℝ U (q + t • ξ) ξ - fderiv ℝ U q ξ - t • ((H ξ) ξ) := by
      rw [sub_apply, sub_apply, hy_sub]
      simp only [map_smul, smul_apply]
    rw [← hrewrite]
    calc
      ‖(fderiv ℝ U (q + t • ξ) - fderiv ℝ U q -
          H ((q + t • ξ) - q)) ξ‖ ≤
          ‖fderiv ℝ U (q + t • ξ) - fderiv ℝ U q -
            H ((q + t • ξ) - q)‖ * ‖ξ‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (ε * ‖(q + t • ξ) - q‖) * ‖ξ‖ := by gcongr
      _ ≤ (ε * ‖ξ‖) * ‖ξ‖ := by
        gcongr
        rw [hy_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg ξ) ht.2.le
      _ = ε * ‖ξ‖ ^ 2 := by ring
  have hmean : ‖γ 1 - γ 0‖ ≤ ε * ‖ξ‖ ^ 2 := by
    simpa only [sub_zero, mul_one] using
      norm_image_sub_le_of_norm_deriv_le_segment' hγ_deriv hγ_bound 1
        (right_mem_Icc.2 zero_le_one)
  have hvalue : γ 1 - γ 0 =
      U (q + ξ) - U q - fderiv ℝ U q ξ -
        (1 / 2 : ℝ) • ((fderiv ℝ (fderiv ℝ U) q ξ) ξ) := by
    simp [γ, H, pow_two]
  simpa [hvalue, pow_two] using hmean

/-- The second-order Taylor expansion; the standard second-order expansion used. -/
theorem c2TaylorExpansion {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : EuclideanSpace ℝ (Fin d)) (hU : ContDiffAt ℝ 2 U q) :
    (fun ξ : EuclideanSpace ℝ (Fin d) =>
      U (q + ξ) - U q - fderiv ℝ U q ξ -
        (1 / 2 : ℝ) * ((fderiv ℝ (fderiv ℝ U) q ξ) ξ)) =o[𝓝 (0 : EuclideanSpace ℝ (Fin d))]
      (fun ξ => ‖ξ‖ ^ 2) := by
  simpa only [smul_eq_mul] using
    (c2TaylorExpansionAux (E := EuclideanSpace ℝ (Fin d)) (F := ℝ) U q hU)

end GKEK.Internal.Examples.Std

end
