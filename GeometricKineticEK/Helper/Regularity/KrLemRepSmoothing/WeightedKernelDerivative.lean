/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.Defs
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod

/-! # Differentiation of a weighted kernel integral -/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace GKEK.Internal.Regularity

set_option linter.style.haveILetI false in
/-- **The smoothing step in the proof of the whole-space retarded representation** (representation
smoothing). Differentiation in the first kernel variable passes through integration against
compactly supported integrable data. -/
theorem hasFDerivAt_weighted_kernel_integral {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × GKEK.Phase d → ℝ) (hf : Integrable f) (hfc : HasCompactSupport f)
    (k : E → (ℝ × GKEK.Phase d) → ℝ)
    (hk : ContDiff ℝ 1 (Function.uncurry k)) (x : E) :
    let D : (ℝ × GKEK.Phase d) → (E →L[ℝ] ℝ) :=
      fun w => f w • fderiv ℝ (fun y => k y w) x
    Integrable D volume ∧
      HasFDerivAt (fun y => ∫ w, f w * k y w ∂volume) (∫ w, D w ∂volume) x := by
  classical
  let K : Set (ℝ × GKEK.Phase d) := tsupport f
  have hKcompact : IsCompact K := by
    change IsCompact (tsupport f)
    exact hfc
  letI instKrLemRepSmoothingWeightedKernelDerivativeCompactK : CompactSpace K :=
    isCompact_iff_compactSpace.mp hKcompact
  let μK : Measure K := volume.comap (Subtype.val : K → ℝ × GKEK.Phase d)
  let g : K → ℝ := fun w => f w
  let D : (ℝ × GKEK.Phase d) → (E →L[ℝ] ℝ) :=
    fun w => f w • fderiv ℝ (fun y => k y w) x
  have hKmeas : MeasurableSet K := by
    exact (isClosed_tsupport f).measurableSet
  have hg : Integrable g μK := by
    have hOn : IntegrableOn f K volume := by
      exact hf.integrableOn
    rw [integrableOn_iff_comap_subtypeVal hKmeas] at hOn
    change Integrable (fun w : K => f (w : ℝ × GKEK.Phase d))
      (volume.comap (Subtype.val : K → ℝ × GKEK.Phase d))
    exact hOn
  have hpartial : ContinuousOn
      (fun p : E × (ℝ × GKEK.Phase d) =>
        fderiv ℝ (fun y => k y p.2) p.1) Set.univ := by
    have hC1 : ContDiffOn ℝ 1 (Function.uncurry k) Set.univ := by
      exact hk.contDiffOn
    have h := (ContDiffOn.fderiv_partial_of_isOpen (m := 0) hC1 isOpen_univ).continuousOn
    simpa [Function.uncurry] using h
  have hDsub : Integrable
      (fun w : K => g w •
        fderiv ℝ (fun y => Function.uncurry k (y, (w : ℝ × GKEK.Phase d))) x) μK := by
    apply TauCeti.integrable_smul_of_continuousOn hg continuous_subtype_val hpartial
    intro w
    exact Set.mem_univ _
  have hDOn : IntegrableOn D K volume := by
    rw [integrableOn_iff_comap_subtypeVal hKmeas]
    change Integrable (fun w : K => f (w : ℝ × GKEK.Phase d) •
      fderiv ℝ (fun y => k y (w : ℝ × GKEK.Phase d)) x)
      (volume.comap (Subtype.val : K → ℝ × GKEK.Phase d))
    simpa [g, μK, Function.uncurry] using hDsub
  have hDzero : ∀ w, w ∉ K → D w = 0 := by
    intro w hw
    have hfw : f w = 0 := by
      by_contra hne
      exact hw (subset_closure (Function.mem_support.mpr hne))
    simp [D, hfw]
  have hDintegrable : Integrable D volume := by
    exact IntegrableOn.integrable_of_forall_notMem_eq_zero
      (f := D) (s := K) (μ := volume) hDOn hDzero
  have hparam : HasFDerivAt
      (fun y : E => ∫ w : K, g w • Function.uncurry k (y, w) ∂μK)
      (∫ w : K, g w •
        fderiv ℝ (fun y => Function.uncurry k (y, w)) x ∂μK) x := by
    apply TauCeti.hasFDerivAt_integral_smul_of_contDiffOn
      (g := g) (μ := μK) (ι := fun w : K => (w : ℝ × GKEK.Phase d))
      (W := Set.univ) (F := Function.uncurry k)
    · exact hg
    · exact continuous_subtype_val
    · exact isOpen_univ
    · exact hk.contDiffOn
    · intro w
      exact Set.mem_univ _
  have hfun :
      (fun y : E => ∫ w, f w * k y w ∂volume) =
        (fun y : E => ∫ w : K, g w • Function.uncurry k (y, w) ∂μK) := by
    funext y
    calc
      (∫ w, f w * k y w ∂volume) =
          ∫ w in K, f w * k y w ∂volume := by
            symm
            apply setIntegral_eq_integral_of_forall_compl_eq_zero
            intro w hw
            have hfw : f w = 0 := by
              by_contra hne
              exact hw (subset_closure (Function.mem_support.mpr hne))
            simp [hfw]
      _ = ∫ w : K, f w * k y w ∂μK :=
        (integral_subtype_comap hKmeas (fun w => f w * k y w)).symm
      _ = ∫ w : K, g w • Function.uncurry k (y, w) ∂μK := by
        simp [g, Function.uncurry, smul_eq_mul]
  have hderiv :
      (∫ w : K, g w •
          fderiv ℝ (fun y => Function.uncurry k (y, w)) x ∂μK) =
        ∫ w, D w ∂volume := by
    calc
      (∫ w : K, g w •
          fderiv ℝ (fun y => Function.uncurry k (y, w)) x ∂μK) =
          ∫ w in K, f w • fderiv ℝ (fun y => k y w) x ∂volume := by
            calc
              _ = ∫ w : K, f w • fderiv ℝ (fun y => k y w) x
                    ∂(volume.comap (Subtype.val : K → ℝ × GKEK.Phase d)) := by
                      simp [g, Function.uncurry, μK]
              _ = ∫ w in K, f w • fderiv ℝ (fun y => k y w) x ∂volume :=
                    integral_subtype_comap (μ := volume) (s := K) hKmeas
                      (fun w : ℝ × GKEK.Phase d =>
                        f w • fderiv ℝ (fun y => k y w) x)
      _ = ∫ w, D w ∂volume := by
        simpa [D] using
          (setIntegral_eq_integral_of_forall_compl_eq_zero
            (s := K) (μ := volume)
            (f := fun w => f w • fderiv ℝ (fun y => k y w) x) (by
              intro w hw
              have hfw : f w = 0 := by
                by_contra hne
                exact hw (subset_closure (Function.mem_support.mpr hne))
              simp [hfw]))
  have hfinal : HasFDerivAt
      (fun y : E => ∫ w, f w * k y w ∂volume) (∫ w, D w ∂volume) x :=
    (hparam.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => congrFun hfun y)).congr_fderiv hderiv
  exact ⟨hDintegrable, hfinal⟩

end GKEK.Internal.Regularity
