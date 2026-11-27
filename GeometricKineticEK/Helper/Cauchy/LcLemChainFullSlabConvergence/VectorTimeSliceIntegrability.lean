/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Local integrability of vector-valued time slices
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology

namespace GKEK.Internal.Cauchy

private theorem lionsVectorLocallyIntegrableOnSlab {d : ℕ} (T : ℝ)
    (G : ℝ × Phase d → Pos d)
    (hG : GKEK.LocallyMemLpOn volume (Ioo 0 T ×ˢ Set.univ) G) :
    LocallyIntegrableOn G (Ioo 0 T ×ˢ Set.univ) (volume.prod volume) := by
  rw [locallyIntegrableOn_iff (isOpen_Ioo.prod isOpen_univ).isLocallyClosed]
  intro K hKS hK
  have hfinite : IsFiniteMeasure ((volume : Measure (ℝ × Phase d)).restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_ne_top
  have hInt : Integrable G ((volume : Measure (ℝ × Phase d)).restrict K) :=
    @MeasureTheory.MemLp.integrable (ℝ × Phase d) (Pos d) _ _ inferInstance inferInstance
      2 (by norm_num) G hfinite (hG K hK hKS)
  simpa only [Measure.volume_eq_prod, IntegrableOn] using hInt

/-- Almost every time slice of a locally square-integrable spacetime vector field is locally
integrable (the full slab convergence step in the proof of the initial-value chain rule for the L²
weak class). -/
theorem lionsAELocallyIntegrableVectorTimeSlice {d : ℕ} (T : ℝ)
    (G : ℝ × Phase d → Pos d)
    (hG : GKEK.LocallyMemLpOn volume (Ioo 0 T ×ˢ Set.univ) G) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), LocallyIntegrable (fun y => G (t,y)) volume := by
  classical
  let I : Set ℝ := Ioo 0 T
  let S : Set (ℝ × Phase d) := I ×ˢ Set.univ
  have hSopen : IsOpen S := by
    exact isOpen_Ioo.prod isOpen_univ
  have hLoc : LocallyIntegrableOn G S (volume.prod volume) := by
    simpa only [I, S] using lionsVectorLocallyIntegrableOnSlab T G hG
  obtain ⟨V, hVopen, hcover, hVint⟩ := hLoc.exists_nat_integrableOn
  have hVSopen (n : ℕ) : IsOpen (V n ∩ S) := (hVopen n).inter hSopen
  have hVSint (n : ℕ) :
      Integrable (Set.indicator (V n ∩ S) G) (volume.prod volume) :=
    (hVint n).integrable_indicator (hVSopen n).measurableSet
  have hsections (n : ℕ) : ∀ᵐ t ∂volume,
      Integrable (fun y => Set.indicator
        ((fun y : Phase d => (t,y)) ⁻¹' (V n ∩ S))
        (fun y => G (t,y)) y) volume := by
    simpa only [Set.indicator_apply, Set.mem_preimage, Prod.mk.injEq] using
      (hVSint n).prod_right_ae
  have hae : ∀ᵐ t ∂volume, ∀ n : ℕ,
      Integrable (fun y => Set.indicator
        ((fun y : Phase d => (t,y)) ⁻¹' (V n ∩ S))
        (fun y => G (t,y)) y) volume :=
    ae_all_iff.2 hsections
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem isOpen_Ioo.measurableSet]
    with t ht htI
  have hlocal (n : ℕ) : IntegrableOn (fun y => G (t,y))
      ((fun y : Phase d => (t,y)) ⁻¹' (V n ∩ S)) volume := by
    have hm : MeasurableSet ((fun y : Phase d => (t,y)) ⁻¹' (V n ∩ S)) :=
      (hVSopen n).measurableSet.preimage
        (continuous_const.prodMk continuous_id).measurable
    exact (integrable_indicator_iff hm).1 (ht n)
  have hlocOn : LocallyIntegrableOn (fun y => G (t,y)) Set.univ volume := by
    intro x _
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (t,x) ∈ V n := by
      have htx : (t,x) ∈ S := by
        exact ⟨htI, Set.mem_univ x⟩
      have := hcover htx
      simpa only [Set.mem_iUnion] using this
    let W : Set (Phase d) := (fun y : Phase d => (t,y)) ⁻¹' (V n ∩ S)
    have hxW : x ∈ W := by
      change (t,x) ∈ V n ∩ S
      exact ⟨hn, ⟨htI, Set.mem_univ x⟩⟩
    have hWopen : IsOpen W := by
      exact (hVSopen n).preimage (continuous_const.prodMk continuous_id)
    refine ⟨W, ?_, hlocal n⟩
    simpa only [nhdsWithin_univ] using hWopen.mem_nhds hxW
  exact locallyIntegrableOn_univ.mp hlocOn

end Cauchy

end Internal

end GKEK

end
