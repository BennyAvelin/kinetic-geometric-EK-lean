/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Exponential weight bound on the saddle-side layers

A step in the proof of equation (cp:eq:kinetic-cs-path-access-error), the
manuscript`: on the layers `g < 2δ_ε`, `G < δ_ε/32`, the weight `exp (-(G + R)/ε)` is at most `exp
(b δ_ε/(4ε))`. -/

@[expose] public section

open Filter Set Topology

namespace GKEK.Internal.Diffusive

/-- Positive-filter tendsto for the scalar multiples `c * δ ε` of a positive scale
tending to `0`. -/
private theorem weightBoundScaleTendsto (δ : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hδpos : ∀ ε > 0, 0 < δ ε) (hδlim : Tendsto δ (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun ε => c * δ ε) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · simpa using hδlim.const_mul c
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact mul_pos hc (hδpos ε hε)

/-- Eventually `omegaMod (c δ) < (b / 16) (c δ)`, for a fixed positive `c`. -/
private theorem weightBoundOmegaScale (omegaMod δ : ℝ → ℝ) (b c : ℝ) (hb : 0 < b)
    (hc : 0 < c) (homega : Tendsto (fun t => omegaMod t / t) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hδpos : ∀ ε > 0, 0 < δ ε) (hδlim : Tendsto δ (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), omegaMod (c * δ ε) ≤ b / 16 * (c * δ ε) := by
  have hcomp := homega.comp (weightBoundScaleTendsto δ c hc hδpos hδlim)
  have hev := hcomp.eventually (gt_mem_nhds (show (0 : ℝ) < b / 16 by positivity))
  filter_upwards [hev, self_mem_nhdsWithin] with ε hε hε0
  have hpos : 0 < c * δ ε := mul_pos hc (hδpos ε hε0)
  have hr : omegaMod (c * δ ε) / (c * δ ε) < b / 16 := hε
  exact ((div_lt_iff₀ hpos).1 hr).le

/-- Algebraic core: a bound `|R| ≤ bδ/4` and `0 ≤ G` give the exponential bound. -/
private theorem weightBoundExpLe (b δ ε G R : ℝ) (hε : 0 < ε) (hG : 0 ≤ G)
    (hR : |R| ≤ b * δ / 4) :
    Real.exp (-(G + R) / ε) ≤ Real.exp (b * δ / (4 * ε)) := by
  apply Real.exp_le_exp.mpr
  have hRlow : -(b * δ / 4) ≤ R := neg_le_of_abs_le hR
  have hupper : -(G + R) ≤ b * δ / 4 := by linarith
  calc
    -(G + R) / ε ≤ (b * δ / 4) / ε := div_le_div_of_nonneg_right hupper hε.le
    _ = b * δ / (4 * ε) := by field_simp

/-- A step in the proof of equation (cp:eq:kinetic-cs-path-access-error). If the remainder `R` is
controlled by the modulus `omegaMod` (monotone on `[0, r₀]` with `omegaMod t / t → 0` as `t ↓ 0`)
and `δ ε → 0`, then eventually on the layers `g s < 2 δ ε`, `G y < δ ε / 32` one has
`exp (-(G y + R s y)/ε) ≤ exp (b δ ε/(4 ε))`. -/
theorem kineticCsPathAccessWeightBound {m : ℕ} (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin m) → ℝ) (R : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (omegaMod δ : ℝ → ℝ) (r₀ b : ℝ) (hr₀ : 0 < r₀) (hb : 0 < b)
    (hg : ∀ s, 0 ≤ g s) (hG : ∀ y, 0 ≤ G y)
    (hmono : MonotoneOn omegaMod (Icc 0 r₀))
    (homega : Tendsto (fun t => omegaMod t / t) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hR : ∀ s y, g s < r₀ → G y < r₀ → |R s y| ≤ omegaMod (g s) + omegaMod (G y))
    (hδpos : ∀ ε > 0, 0 < δ ε) (hδlim : Tendsto δ (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ s y, g s < 2 * δ ε → G y < (1 / 32 : ℝ) * δ ε →
      Real.exp (-(G y + R s y) / ε) ≤ Real.exp (b * δ ε / (4 * ε)) := by
  have h2 := weightBoundOmegaScale omegaMod δ b 2 hb two_pos homega hδpos hδlim
  have h32 := weightBoundOmegaScale omegaMod δ b (1 / 32 : ℝ) hb (by norm_num) homega
    hδpos hδlim
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 2 * δ ε < r₀ :=
    ((weightBoundScaleTendsto δ 2 two_pos hδpos hδlim).mono_right
      nhdsWithin_le_nhds).eventually (gt_mem_nhds hr₀)
  filter_upwards [h2, h32, hsmall, self_mem_nhdsWithin] with ε hε2 hε32 hεr hε0
  intro s y hs hy
  have hδ : 0 < δ ε := hδpos ε hε0
  have hy' : G y < 2 * δ ε := by linarith
  have hsr : g s < r₀ := hs.trans hεr
  have hyr : G y < r₀ := hy'.trans hεr
  have hmg : omegaMod (g s) ≤ omegaMod (2 * δ ε) :=
    hmono ⟨hg s, hsr.le⟩ ⟨by positivity, hεr.le⟩ hs.le
  have hmG : omegaMod (G y) ≤ omegaMod ((1 / 32 : ℝ) * δ ε) :=
    hmono ⟨hG y, hyr.le⟩ ⟨by positivity, by linarith⟩ hy.le
  have hRs : |R s y| ≤ b * δ ε / 4 := by
    calc
      |R s y| ≤ omegaMod (g s) + omegaMod (G y) := hR s y hsr hyr
      _ ≤ omegaMod (2 * δ ε) + omegaMod ((1 / 32 : ℝ) * δ ε) := add_le_add hmg hmG
      _ ≤ b / 16 * (2 * δ ε) + b / 16 * ((1 / 32 : ℝ) * δ ε) := add_le_add hε2 hε32
      _ ≤ b * δ ε / 4 := by nlinarith [mul_pos hb hδ]
  exact weightBoundExpLe b (δ ε) ε (G y) (R s y) hε0 (hG y) hRs

end GKEK.Internal.Diffusive
