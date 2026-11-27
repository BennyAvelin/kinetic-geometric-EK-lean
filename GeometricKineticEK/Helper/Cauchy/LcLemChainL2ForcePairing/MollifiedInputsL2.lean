/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.LcLemChainL2ForcePairing.PhaseConvolutionL2
public import GeometricKineticEK.Helper.Cauchy.LcLemChainFullSlabConvergence.SpacetimeMollifiedGradient
import Mathlib.MeasureTheory.Group.Integral

/-!
# Local `L²` bounds for the spacetime mollifications
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set

namespace GKEK.Internal.Cauchy

private instance instCauchyLionsForcePairingMollifiedInputsVolumeNegInvariant
    {d : ℕ} : Measure.IsNegInvariant (volume : Measure (Phase d)) := by
  refine ⟨?_⟩
  change Measure.map Neg.neg (volume : Measure (Phase d)) = volume
  have hmap := Measure.map_addHaar_smul (volume : Measure (Phase d))
    (r := -1) (by norm_num)
  have hfun : (fun x : Phase d => (-1 : ℝ) • x) = Neg.neg := by
    funext x
    simp
  rw [← hfun, hmap]
  simp

/-- The L² force pairing step in the proof of the initial-value chain rule for the L² weak class:
the mollified function and its momentum gradient inherit local-slab `L²` bounds from the original
function and its weak gradient. -/
theorem lionsForcePairingMollifiedInputsL2 {d : ℕ} (T : ℝ)
    (K K' : Set (Phase d)) (hK : MeasurableSet K) (hK' : MeasurableSet K')
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {r : ℝ // 0 < r})
    (hballs : ∀ x ∈ K, Metric.closedBall x δ.1 ⊆ K')
    (u : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ Set.univ) u G)
    (hu : MemLp u 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K')))
    (hG : MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K'))) :
    let μ := (volume.restrict (Ioo 0 T)).prod (volume.restrict K)
    let μ' := (volume.restrict (Ioo 0 T)).prod (volume.restrict K')
    let v : ℝ × Phase d → ℝ :=
      fun z => spacetimePhaseMollify φ δ u z.1 z.2
    MemLp v 2 μ ∧ MemLp (GKEK.gradP v) 2 μ ∧
      (eLpNorm v 2 μ).toReal ≤ (eLpNorm u 2 μ').toReal ∧
      (eLpNorm (GKEK.gradP v) 2 μ).toReal ≤ (eLpNorm G 2 μ').toReal := by
  classical
  let μ : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (volume.restrict K)
  let μ' : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (volume.restrict K')
  let k : Phase d → ℝ := phaseMollifier φ δ
  let v : ℝ × Phase d → ℝ :=
    fun z => spacetimePhaseMollify φ δ u z.1 z.2
  let A : ℝ × Phase d → ℝ := fun z =>
    ∫ y, k y • u (z.1, z.2 - y) ∂volume
  let B : ℝ × Phase d → Pos d := fun z =>
    ∫ y, k y • G (z.1, z.2 - y) ∂volume
  have hscalar :=
    GKEK.Internal.Cauchy.lionsForcePairingPhaseConvolutionL2
      (E := ℝ) T K K' hK hK' φ hφ δ hballs u hu
  have hscalar' : MemLp A 2 μ ∧
      (eLpNorm A 2 μ).toReal ≤ (eLpNorm u 2 μ').toReal := by
    simpa only [A, k, μ, μ'] using hscalar
  have hvector :=
    GKEK.Internal.Cauchy.lionsForcePairingPhaseConvolutionL2
      (E := Pos d) T K K' hK hK' φ hφ δ hballs G hG
  have hvector' : MemLp B 2 μ ∧
      (eLpNorm B 2 μ).toReal ≤ (eLpNorm G 2 μ').toReal := by
    simpa only [B, k, μ, μ'] using hvector
  have hscalarAE : v =ᵐ[μ] A := by
    filter_upwards with z
    change phaseMollify φ δ (fun y => u (z.1, y)) z.2 = _
    rw [phaseMollify]
    calc
      (∫ y, u (z.1, y) * k (z.2 - y) ∂volume) =
          ∫ y, k (z.2 - y) * u (z.1, y) ∂volume := by
            apply integral_congr_ae
            exact ae_of_all _ fun y => mul_comm _ _
      _ = ∫ y, k y * u (z.1, z.2 - y) ∂volume := by
        simpa [sub_sub_cancel] using
          (integral_sub_left_eq_self
            (fun y : Phase d => k y * u (z.1, z.2 - y))
            (volume : Measure (Phase d)) z.2)
      _ = A z := by
        simp only [A, k, smul_eq_mul]
  have hv : MemLp v 2 μ := (memLp_congr_ae hscalarAE).2 hscalar'.1
  have hvnorm : eLpNorm v 2 μ = eLpNorm A 2 μ :=
    eLpNorm_congr_ae hscalarAE
  have hvbound : (eLpNorm v 2 μ).toReal ≤ (eLpNorm u 2 μ').toReal := by
    rw [hvnorm]
    exact hscalar'.2
  have hgradTime :=
    GKEK.Internal.Cauchy.lionsSpacetimePhaseMollifyGradP
      T u G hweak φ hφ δ
  have htime : QuasiMeasurePreserving Prod.fst μ
      (volume.restrict (Ioo 0 T)) := by
    exact Measure.quasiMeasurePreserving_fst
  have hgradAE : (fun z => GKEK.gradP v z) =ᵐ[μ] B := by
    have hgood := htime.ae hgradTime
    filter_upwards [hgood] with z hz
    simpa only [v, B, k] using hz z.2
  have hgrad : MemLp (GKEK.gradP v) 2 μ :=
    (memLp_congr_ae hgradAE).2 hvector'.1
  have hgradNorm : eLpNorm (GKEK.gradP v) 2 μ = eLpNorm B 2 μ :=
    eLpNorm_congr_ae hgradAE
  have hgradBound :
      (eLpNorm (GKEK.gradP v) 2 μ).toReal ≤ (eLpNorm G 2 μ').toReal := by
    rw [hgradNorm]
    exact hvector'.2
  exact ⟨hv, hgrad, hvbound, hgradBound⟩

end Cauchy

end Internal

end GKEK

end
