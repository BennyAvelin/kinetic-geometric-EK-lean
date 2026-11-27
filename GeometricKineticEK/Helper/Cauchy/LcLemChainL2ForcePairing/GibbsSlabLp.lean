/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

/-!
# Local Gibbs slab integrability
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Cauchy

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
/-- If the Gibbs density is bounded below on a measurable spatial set, a weighted spacetime `L²`
function is unweighted `L²` on the slab over that set, with the corresponding norm bound (the L²
force pairing step in the proof of the initial-value chain rule for the L² weak class). -/
theorem lionsForcePairingGibbsSlabLp {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (U : Pos d → ℝ) (ε T m : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (hm : 0 < m) (K : Set (Phase d)) (hK : MeasurableSet K)
    (hρ : ∀ x ∈ K, m ≤ GKEK.gibbsDensity U ε x) (f : ℝ × Phase d → E)
    (hf : MemLp f 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))) :
    let μ := (volume.restrict (Ioo 0 T)).prod (volume.restrict K)
    MemLp f 2 μ ∧
      (eLpNorm f 2 μ).toReal ≤
        (((ENNReal.ofReal m)⁻¹) ^ (1 / (2 : ENNReal)).toReal).toReal *
          (eLpNorm f 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))).toReal := by
  change MemLp f 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) ∧
    (eLpNorm f 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K))).toReal ≤
      (((ENNReal.ofReal m)⁻¹) ^ (1 / (2 : ENNReal)).toReal).toReal *
        (eLpNorm f 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))).toReal
  let c : ℝ≥0∞ := (ENNReal.ofReal m)⁻¹
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  have hc : c ≠ (∞ : ℝ≥0∞) := by
    dsimp [c]
    exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hm).ne'
  have hspace : volume.restrict K ≤ c • (GKEK.gibbs U ε).restrict K := by
    let ρ : Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)
    have hpoint : (fun _ : Phase d => (1 : ℝ≥0∞)) ≤ᵐ[volume.restrict K]
        (fun x => c * ρ x) := by
      filter_upwards [ae_restrict_mem hK] with x hx
      have hmr : ENNReal.ofReal m ≤ ENNReal.ofReal (GKEK.gibbsDensity U ε x) :=
        ENNReal.ofReal_le_ofReal (hρ x hx)
      dsimp [c, ρ]
      calc
        1 = ENNReal.ofReal m * (ENNReal.ofReal m)⁻¹ := by
          rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hm).ne'
            ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal (GKEK.gibbsDensity U ε x) * (ENNReal.ofReal m)⁻¹ := by
          gcongr
        _ = (ENNReal.ofReal m)⁻¹ * ENNReal.ofReal (GKEK.gibbsDensity U ε x) := by
          rw [mul_comm]
    have hwith := withDensity_mono (μ := volume.restrict K) hpoint
    have hwith' : volume.restrict K ≤
        (volume.restrict K).withDensity (fun x => c * ρ x) := by
      simpa using hwith
    have hscale := withDensity_smul' (μ := volume.restrict K) c ρ hc
    rw [show (fun x => c * ρ x) = c • ρ by rfl, hscale] at hwith'
    have hrestrict : (volume.restrict K).withDensity ρ = (GKEK.gibbs U ε).restrict K := by
      dsimp [ρ, GKEK.gibbs, GKEK.gibbsDensity]
      rw [restrict_withDensity hK]
    rw [hrestrict] at hwith'
    simpa [c] using hwith'
  letI instLionsForcePairingGibbsSlabLpSFinite : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  have hprod : μt.prod (volume.restrict K) ≤
      c • (μt.prod (GKEK.gibbs U ε)) := by
    calc
      μt.prod (volume.restrict K) ≤ μt.prod (c • (GKEK.gibbs U ε).restrict K) :=
        Measure.prod_mono le_rfl hspace
      _ = c • (μt.prod ((GKEK.gibbs U ε).restrict K)) := Measure.prod_smul_right c
      _ = c • ((μt.prod (GKEK.gibbs U ε)).restrict (Set.univ ×ˢ K)) := by
        rw [← Measure.prod_restrict (μ := μt) (ν := GKEK.gibbs U ε) Set.univ K]
        simp
      _ ≤ c • (μt.prod (GKEK.gibbs U ε)) := by
        gcongr
        exact Measure.restrict_le_self
  have hfLocal : MemLp f 2 (μt.prod (volume.restrict K)) :=
    (hf.smul_measure hc).mono_measure hprod
  have hbound := MeasureTheory.eLpNorm_le_of_measure_le_smul hprod (f := f) (p := 2)
  have hcoeff : c ^ (1 / (2 : ENNReal)).toReal ≠ (∞ : ℝ≥0∞) :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hc
  have htop : c ^ (1 / (2 : ENNReal)).toReal *
      eLpNorm f 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) ≠
        (∞ : ℝ≥0∞) := ENNReal.mul_ne_top hcoeff hf.eLpNorm_ne_top
  have hbound' : eLpNorm f 2 (μt.prod (volume.restrict K)) ≤
      c ^ (1 / (2 : ENNReal)).toReal *
        eLpNorm f 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
    simpa only [smul_eq_mul] using hbound
  have hreal := ENNReal.toReal_mono htop hbound'
  rw [ENNReal.toReal_mul] at hreal
  refine ⟨?_, ?_⟩
  · simpa [μt] using hfLocal
  · simpa [c, μt, ENNReal.toReal_ofReal hm.le] using hreal

end GKEK.Internal.Cauchy
