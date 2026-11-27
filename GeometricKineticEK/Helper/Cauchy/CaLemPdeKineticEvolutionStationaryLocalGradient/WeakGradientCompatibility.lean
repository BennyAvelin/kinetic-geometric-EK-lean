/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.MomentumSobolev
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionStationaryLocalGradient.PhaseTestMomentumPartial
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Compatibility of local weak momentum gradients
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace GKEK.Internal.Cauchy

set_option linter.style.haveILetI false in
private theorem stationaryWeakGradient_locallyIntegrableCoord {d : ℕ}
    {D : Set (Phase d)} (hD : IsOpen D) {w : Phase d → ℝ}
    {G : Phase d → Pos d} (hG : HasWeakMomentumGradientOn D w G) (i : Fin d) :
    LocallyIntegrableOn (fun x => G x i) D volume := by
  rw [locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  have hKmem : MemLp G 2 (volume.restrict K) := hG.2.2.2.1 K hK hKD
  have hKfinite : volume K < (∞ : ℝ≥0∞) := hK.measure_lt_top
  letI instStationaryWeakGradientFiniteRestrict : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hKfinite⟩
  have hKcoord : MemLp (fun x => G x i) 2 (volume.restrict K) := by
    change MemLp (fun x => EuclideanSpace.proj (𝕜 := ℝ) i (G x))
      2 (volume.restrict K)
    exact hKmem.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
  exact hKcoord.integrable (by norm_num)

private theorem stationaryWeakGradient_mulTest_integrable {d : ℕ}
    {D : Set (Phase d)} (hD : IsOpen D) {F : Phase d → ℝ}
    (hF : LocallyIntegrableOn F D volume) (a : Phase d → ℝ)
    (ha : IsPhaseTest a) (haD : tsupport a ⊆ D) :
    Integrable (fun x => F x * a x) volume := by
  have hlocprod : LocallyIntegrableOn (fun x => F x * a x) D volume :=
    hF.mul_continuousOn ha.1.continuous.continuousOn hD.isLocallyClosed
  have hprodK : IntegrableOn (fun x => F x * a x) (tsupport a) volume :=
    hlocprod.integrableOn_compact_subset haD ha.2
  have hsupp : Function.support (fun x => F x * a x) ⊆ tsupport a := by
    intro x hx
    apply subset_tsupport a
    apply Function.mem_support.mpr
    intro hax
    apply hx
    simp [hax]
  exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hprodK

/-- The stationary local gradient step in the proof of Lemma (ca:lem:pde-kinetic-evolution), : weak
momentum-gradient representatives agree almost everywhere when one open domain is contained in the
other. -/
theorem stationary_weak_gradients_ae_eq_on {d : ℕ} {D E : Set (Phase d)}
    (hDE : D ⊆ E) {w : Phase d → ℝ} {G H : Phase d → Pos d}
    (hG : HasWeakMomentumGradientOn D w G)
    (hH : HasWeakMomentumGradientOn E w H) :
    G =ᵐ[volume.restrict D] H := by
  have hcoord (i : Fin d) :
      ∀ᵐ x ∂volume, x ∈ D → G x i = H x i := by
    have hGcoord : LocallyIntegrableOn (fun x => G x i) D volume :=
      stationaryWeakGradient_locallyIntegrableCoord hG.1 hG i
    have hHcoordE : LocallyIntegrableOn (fun x => H x i) E volume :=
      stationaryWeakGradient_locallyIntegrableCoord hH.1 hH i
    have hHcoord : LocallyIntegrableOn (fun x => H x i) D volume :=
      hHcoordE.mono_set hDE
    have hloc : LocallyIntegrableOn (fun x => G x i - H x i) D volume :=
      hGcoord.sub hHcoord
    have hzero := hG.1.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (by
      intro a ha hcompact haD
      let haTest : IsPhaseTest a := ⟨ha, hcompact⟩
      have hpartial :=
        GKEK.Internal.Cauchy.stationary_phase_test_momentum_partial a haTest i
      have hpartialD : tsupport (phaseMomentumPartial a i) ⊆ D :=
        hpartial.2.trans haD
      have hGtest := hG.2.2.2.2 a haTest haD i
      have hHtest := hH.2.2.2.2 a haTest (haD.trans hDE) i
      have hleft :
          (∫ x in D, w x * phaseMomentumPartial a i x ∂volume) =
            ∫ x in E, w x * phaseMomentumPartial a i x ∂volume := by
        calc
          _ = ∫ x, w x * phaseMomentumPartial a i x ∂volume :=
            setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) (by
              intro x hx
              have hzero : phaseMomentumPartial a i x = 0 :=
                image_eq_zero_of_notMem_tsupport (fun hs => hx (hpartialD hs))
              simp [hzero])
          _ = ∫ x in E, w x * phaseMomentumPartial a i x ∂volume :=
            (setIntegral_eq_integral_of_forall_compl_eq_zero (s := E) (by
              intro x hx
              have hxD : x ∉ D := fun h => hx (hDE h)
              have hzero : phaseMomentumPartial a i x = 0 :=
                image_eq_zero_of_notMem_tsupport (fun hs => hxD (hpartialD hs))
              simp [hzero])).symm
      have hpairG :
          ∫ x in D, G x i * a x ∂volume = ∫ x in D, H x i * a x ∂volume := by
        have hpairGE :
            ∫ x in D, G x i * a x ∂volume = ∫ x in E, H x i * a x ∂volume := by
          rw [hGtest, hHtest] at hleft
          linarith
        calc
          ∫ x in D, G x i * a x ∂volume = ∫ x in E, H x i * a x ∂volume := hpairGE
          _ = ∫ x in D, H x i * a x ∂volume := by
            rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := E) (by
                intro x hx
                have hxD : x ∉ D := fun h => hx (hDE h)
                have hzero : a x = 0 :=
                  image_eq_zero_of_notMem_tsupport (fun hs => hxD (haD hs))
                simp [hzero]),
              ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) (by
                intro x hx
                have hzero : a x = 0 :=
                  image_eq_zero_of_notMem_tsupport (fun hs => hx (haD hs))
                simp [hzero])]
      have hGint := stationaryWeakGradient_mulTest_integrable hG.1 hGcoord a haTest haD
      have hHint := stationaryWeakGradient_mulTest_integrable hG.1 hHcoord a haTest haD
      have hset : ∫ x in D, (G x i - H x i) * a x ∂volume = 0 := by
        have hfun : (fun x => (G x i - H x i) * a x) =
            (fun x => G x i * a x - H x i * a x) := by
          funext x
          ring
        rw [hfun, integral_sub hGint.integrableOn hHint.integrableOn]
        linarith
      have hwhole :
          ∫ x, a x * (G x i - H x i) ∂volume = 0 := by
        calc
          ∫ x, a x * (G x i - H x i) ∂volume =
              ∫ x in D, a x * (G x i - H x i) ∂volume := by
            symm
            exact setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) (by
              intro x hx
              have hzero : a x = 0 :=
                image_eq_zero_of_notMem_tsupport (fun hs => hx (haD hs))
              simp [hzero])
          _ = 0 := by simpa only [mul_comm] using hset
      simpa only [smul_eq_mul, mul_comm] using hwhole)
    filter_upwards [hzero] with x hx
    intro hxD
    exact sub_eq_zero.mp (hx hxD)
  have hAll : ∀ᵐ x ∂volume, ∀ i, x ∈ D → G x i = H x i :=
    ae_all_iff.2 hcoord
  apply (ae_restrict_iff' hG.1.measurableSet).2
  filter_upwards [hAll] with x hx
  intro hxD
  ext i
  exact hx i hxD

end GKEK.Internal.Cauchy

end
