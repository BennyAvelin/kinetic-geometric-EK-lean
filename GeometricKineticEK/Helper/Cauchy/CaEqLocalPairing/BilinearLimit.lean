/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import TauCeti.MeasureTheory.Function.Holder
public import TauCeti.MeasureTheory.Function.Lp.BilinearMap

/-!
# Continuity of localized bilinear pairings
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Cauchy

private instance instCauchyLocalPairingBilinearLimitFactTwoL2 :
    Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem localPairing_integral_eq_lpBilinearMap
    {X E F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure X) (B : X → E →L[ℝ] F →L[ℝ] ℝ)
    (hB : MemLp B ∞ μ) (f : X → E) (hf : MemLp f 2 μ)
    (g : X → F) (hg : MemLp g 2 μ) :
    (∫ x, B x (f x) (g x) ∂μ) =
      TauCeti.lpBilinearMap μ (hB.toLp B) (hf.toLp f) (hg.toLp g) := by
  rw [TauCeti.lpBilinearMap_apply]
  apply integral_congr_ae
  have hBval : hB.toLp B =ᵐ[μ] B := MemLp.coeFn_toLp hB
  have hfval : hf.toLp f =ᵐ[μ] f := MemLp.coeFn_toLp hf
  have hgval : hg.toLp g =ᵐ[μ] g := MemLp.coeFn_toLp hg
  filter_upwards [hBval, hfval, hgval] with x hBval hfval hgval
  simp only [hBval, hfval, hgval]

/-- Proves a step in the proof of equation (ca:eq:local-pairing). An essentially bounded bilinear
coefficient pairs strongly convergent `L²` sequences continuously, and the pointwise pairings are
integrable. -/
theorem localPairing_tendsto_integral_bilinear
    {X E F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure X) (B : X → E →L[ℝ] F →L[ℝ] ℝ) (hB : MemLp B ∞ μ)
    (f : ℕ → X → E) (f₀ : X → E)
    (hf : (∀ n, MemLp (f n) 2 μ) ∧ MemLp f₀ 2 μ ∧
      Tendsto (fun n => eLpNorm (fun x => f n x - f₀ x) 2 μ) atTop (𝓝 0))
    (g : ℕ → X → F) (g₀ : X → F)
    (hg : (∀ n, MemLp (g n) 2 μ) ∧ MemLp g₀ 2 μ ∧
      Tendsto (fun n => eLpNorm (fun x => g n x - g₀ x) 2 μ) atTop (𝓝 0)) :
    (∀ n, Integrable (fun x => B x (f n x) (g n x)) μ) ∧
      Integrable (fun x => B x (f₀ x) (g₀ x)) μ ∧
      Tendsto (fun n => ∫ x, B x (f n x) (g n x) ∂μ) atTop
        (𝓝 (∫ x, B x (f₀ x) (g₀ x) ∂μ)) := by
  have hfConv : Tendsto (fun n => (hf.1 n).toLp (f n)) atTop
      (𝓝 (hf.2.1.toLp f₀)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf.1 f₀ hf.2.1).2 hf.2.2
  have hgConv : Tendsto (fun n => (hg.1 n).toLp (g n)) atTop
      (𝓝 (hg.2.1.toLp g₀)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hg.1 g₀ hg.2.1).2 hg.2.2
  let T : Lp E 2 μ →L[ℝ] Lp F 2 μ →L[ℝ] ℝ :=
    TauCeti.lpBilinearMap μ (hB.toLp B)
  have hLpPairing :
      Tendsto (fun n => T ((hf.1 n).toLp (f n)) ((hg.1 n).toLp (g n))) atTop
        (𝓝 (T (hf.2.1.toLp f₀) (hg.2.1.toLp g₀))) := by
    exact (T.continuous₂.tendsto _).comp (hfConv.prodMk_nhds hgConv)
  have hIntegrals :
      (fun n => ∫ x, B x (f n x) (g n x) ∂μ) =
        (fun n => T ((hf.1 n).toLp (f n)) ((hg.1 n).toLp (g n))) := by
    funext n
    exact localPairing_integral_eq_lpBilinearMap μ B hB (f n) (hf.1 n)
      (g n) (hg.1 n)
  have hIntegral₀ :
      (∫ x, B x (f₀ x) (g₀ x) ∂μ) = T (hf.2.1.toLp f₀) (hg.2.1.toLp g₀) :=
    localPairing_integral_eq_lpBilinearMap μ B hB f₀ hf.2.1 g₀ hg.2.1
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact hB.integrable_bilinear_apply (hf.1 n) (hg.1 n)
  · exact hB.integrable_bilinear_apply hf.2.1 hg.2.1
  · simpa only [hIntegrals, hIntegral₀] using hLpPairing

end GKEK.Internal.Cauchy
