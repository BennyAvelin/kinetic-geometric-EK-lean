/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticLocalChainRule

/-! # Local quadratic energy identity for the kinetic Cauchy equation -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

namespace GKEK.Internal.Cauchy

/-- Equation (ca:eq:kinetic-cauchy-local-energy): the localized quadratic energy identity holds
between every pair of positive-time slices. -/
theorem kineticCauchyLocalEnergy {d : ℕ} (hd : 1 ≤ d) (U : Pos d → ℝ)
    (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ)
    (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (hweak : GKEK.KineticCauchyWeakForm .forward U γ ε T f g κ u)
    (hbounded : EssentiallyBoundedOn volume
      (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) (Function.uncurry u))
    (hweakCont : GKEK.Internal.Cauchy.WeaklyContinuousL2OnStrip U ε T u)
    (G : ℝ × Phase d → Pos d)
    (hGmem : MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ Set.univ) (Function.uncurry u) G)
    (χ : Phase d → ℝ) (hχ : GKEK.IsPhaseTest χ)
    (hχnonneg : ∀ x, 0 ≤ χ x)
    (hUloc : LocallyLipschitzOn (GKEK.projQ (tsupport χ)) U) :
    ∀ s t, 0 < s → s < t → t ≤ T →
      (1 / 2) * ∫ x, χ x * ((u t x) ^ 2 - (u s x) ^ 2) ∂GKEK.gibbs U ε +
        γ * ε * ∫ τ in Ioo s t, ∫ x, χ x * ‖G (τ, x)‖ ^ 2
          ∂GKEK.gibbs U ε ∂volume +
        ∫ τ in Ioo s t, ∫ x, χ x * κ x * (u τ x) ^ 2
          ∂GKEK.gibbs U ε ∂volume =
      ∫ τ in Ioo s t, ∫ x, χ x * g (τ, x) * u τ x
          ∂GKEK.gibbs U ε ∂volume +
        (1 / 2) * ∫ τ in Ioo s t, ∫ x, (u τ x) ^ 2 *
          GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
          ∂GKEK.gibbs U ε ∂volume := by
  let β : ℝ → ℝ := fun r => r ^ 2 / 2
  have hβ : ContDiff ℝ 2 β := by
    dsimp [β]
    fun_prop
  have hβ' : deriv β = fun r => r := by
    funext r
    simp [β]
  have hchain := kineticLocalChainRule hd U γ ε T hγ hε hT hLip hU0 hConf
    f g κ u hdata hweak hbounded hweakCont G hG hGmem β hβ χ hχ
    hχnonneg hUloc
  simp only [hβ', deriv_id'', mul_one] at hchain
  let μ : Measure (Phase d) := GKEK.gibbs U ε
  intro s t hs hst ht
  have henergy :
      (∫ x, χ x * (u t x ^ 2 / 2 - u s x ^ 2 / 2) ∂μ) =
        (1 / 2) * ∫ x, χ x * (u t x ^ 2 - u s x ^ 2) ∂μ := by
    calc
      _ = ∫ x, (1 / 2) * (χ x * (u t x ^ 2 - u s x ^ 2)) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with x
        ring
      _ = _ := by rw [integral_const_mul]
  have habsorption :
      (∫ τ in Ioo s t, ∫ x, χ x * κ x * u τ x * u τ x ∂μ ∂volume) =
        ∫ τ in Ioo s t, ∫ x, χ x * κ x * (u τ x) ^ 2 ∂μ ∂volume := by
    apply integral_congr_ae
    filter_upwards [] with τ
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  have hadjoint :
      (∫ τ in Ioo s t, ∫ x, (u τ x) ^ 2 / 2 *
          GKEK.adjOp U γ ε (fun z => χ z.2) (0, x) ∂μ ∂volume) =
        (1 / 2) * ∫ τ in Ioo s t, ∫ x, (u τ x) ^ 2 *
          GKEK.adjOp U γ ε (fun z => χ z.2) (0, x) ∂μ ∂volume := by
    calc
      _ = ∫ τ in Ioo s t, (1 / 2) *
          (∫ x, (u τ x) ^ 2 * GKEK.adjOp U γ ε
            (fun z => χ z.2) (0, x) ∂μ) ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with τ
        calc
          _ = ∫ x, (1 / 2) * ((u τ x) ^ 2 * GKEK.adjOp U γ ε
              (fun z => χ z.2) (0, x)) ∂μ := by
            apply integral_congr_ae
            filter_upwards [] with x
            ring
          _ = _ := by rw [integral_const_mul]
      _ = _ := by rw [integral_const_mul]
  have hchainST := hchain s t hs hst ht
  rw [henergy, habsorption, hadjoint] at hchainST
  exact hchainST

end GKEK.Internal.Cauchy

end
