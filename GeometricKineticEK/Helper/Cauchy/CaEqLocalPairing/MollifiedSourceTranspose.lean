/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MollifierSupport

/-!
# Transposition of the mollified source
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace GKEK.Internal.Cauchy

set_option linter.style.haveILetI false in
/-- A step in the proof of equation (ca:eq:local-pairing). This transposes a compactly supported
smooth test across the phase mollifier against a locally integrable. -/
theorem localPairing_mollifiedSource_transpose {d : ℕ} (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {s : ℝ // 0 < s}) (r : Phase d → ℝ)
    (hr : LocallyIntegrable r volume) (a : Phase d → ℝ) (ha : IsPhaseTest a) :
    (∫ y, r y * (∫ x, a x * phaseMollifier φ δ (x - y) ∂volume) ∂volume) =
      ∫ x, a x * phaseMollify φ δ r x ∂volume := by
  classical
  let k : Phase d → ℝ := phaseMollifier φ δ
  let K : Set (Phase d) := tsupport a
  let K' : Set (Phase d) := Metric.cthickening δ.1 K
  let F : Phase d × Phase d → ℝ := fun z => a z.1 * k (z.1 - z.2)
  let P : Phase d × Phase d → ℝ := fun z => r z.2 * F z
  have hk := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hkcont : Continuous k := by
    simpa only [k] using hk.1.1.continuous
  have hK : IsCompact K := ha.2.isCompact
  have hK' : IsCompact K' := hK.cthickening
  have hKprod : IsCompact (K ×ˢ K') := hK.prod hK'
  have hR_on : IntegrableOn r K' volume := hr.integrableOn_isCompact hK'
  have hFcont : Continuous F := by
    exact (ha.1.continuous.comp continuous_fst).mul
      (hkcont.comp (continuous_fst.sub continuous_snd))
  have hFbound_exists : ∃ C : ℝ, ∀ z ∈ K ×ˢ K', ‖F z‖ ≤ C :=
    hKprod.exists_bound_of_continuousOn hFcont.continuousOn
  obtain ⟨C, hFbound⟩ := hFbound_exists
  letI instLocalPairingSourceTransposeFiniteK : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  have hR : Integrable r (volume.restrict K') := hR_on
  have hRlift : Integrable (fun z : Phase d × Phase d => r z.2)
      ((volume.restrict K).prod (volume.restrict K')) :=
    hR.comp_snd (volume.restrict K)
  have hFsm : AEStronglyMeasurable F
      ((volume.restrict K).prod (volume.restrict K')) :=
    hFcont.aestronglyMeasurable
  have hFbound_ae : ∀ᵐ z ∂((volume.restrict K).prod (volume.restrict K')),
      ‖F z‖ ≤ C := by
    rw [Measure.prod_restrict K K']
    filter_upwards [ae_restrict_mem hKprod.measurableSet] with z hz
    exact hFbound z hz
  have hPrect : Integrable P
      ((volume.restrict K).prod (volume.restrict K')) := by
    change Integrable (fun z => r z.2 * F z)
      ((volume.restrict K).prod (volume.restrict K'))
    exact hRlift.mul_bdd hFsm hFbound_ae
  have hP_on : IntegrableOn P (K ×ˢ K') (volume.prod volume) := by
    change Integrable P ((volume.prod volume).restrict (K ×ˢ K'))
    rw [← Measure.prod_restrict K K']
    exact hPrect
  have hPsupport : Function.support P ⊆ K ×ˢ K' := by
    intro z hz
    rcases z with ⟨x, y⟩
    have hPz : P (x, y) ≠ 0 := Function.mem_support.mp hz
    by_contra hnot
    simp only [mem_prod, not_and_or] at hnot
    rcases hnot with hx | hy
    · have hax : a x = 0 := by
        by_contra hne
        exact hx (subset_tsupport a (Function.mem_support.mpr hne))
      exact hPz (by simp [P, F, hax])
    · by_cases hx : x ∈ K
      · have hky : k (x - y) = 0 := by
          by_contra hne
          have hts : x - y ∈ tsupport k :=
            subset_tsupport k (Function.mem_support.mpr hne)
          have hball := hk.2.1 hts
          have hnorm : ‖x - y‖ ≤ δ.1 := by
            simpa only [dist_eq_norm, sub_zero] using Metric.mem_closedBall.mp hball
          have hdist : dist y x ≤ δ.1 := by
            rw [dist_eq_norm, norm_sub_rev]
            exact hnorm
          exact hy (Metric.mem_cthickening_of_dist_le y x δ.1 K hx hdist)
        exact hPz (by simp [P, F, hky])
      · have hax : a x = 0 := by
          by_contra hne
          exact hx (subset_tsupport a (Function.mem_support.mpr hne))
        exact hPz (by simp [P, F, hax])
  have hP : Integrable P (volume.prod volume) :=
    (integrableOn_iff_integrable_of_support_subset hPsupport).mp hP_on
  have hswap :
      (∫ x, ∫ y, P (x, y) ∂volume ∂volume) =
        ∫ y, ∫ x, P (x, y) ∂volume ∂volume :=
    integral_integral_swap hP
  have hleft (y : Phase d) :
      (∫ x, P (x, y) ∂volume) =
        r y * (∫ x, a x * k (x - y) ∂volume) := by
    change (∫ x, r y * (a x * k (x - y)) ∂volume) = _
    rw [integral_const_mul]
  have hright (x : Phase d) :
      (∫ y, P (x, y) ∂volume) =
        a x * (∫ y, r y * k (x - y) ∂volume) := by
    have hpoint : (fun y => P (x, y)) = fun y => a x * (r y * k (x - y)) := by
      funext y
      simp [P, F]
      ring
    rw [hpoint, integral_const_mul]
  calc
    (∫ y, r y * (∫ x, a x * k (x - y) ∂volume) ∂volume) =
        ∫ y, ∫ x, P (x, y) ∂volume ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with y
      rw [hleft]
    _ = ∫ x, ∫ y, P (x, y) ∂volume ∂volume := hswap.symm
    _ = ∫ x, a x * (∫ y, r y * k (x - y) ∂volume) ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [hright]
    _ = ∫ x, a x * phaseMollify φ δ r x ∂volume := by
      simp [phaseMollify, k]

end GKEK.Internal.Cauchy
