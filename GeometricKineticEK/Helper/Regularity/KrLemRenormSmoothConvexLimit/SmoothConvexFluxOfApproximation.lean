/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrLemRenormSmoothConvexLimit.KineticTestDerivativeSupports
public import GeometricKineticEK.Helper.Regularity.KrLemRenormSmoothConvexLimit.SmoothConvexTestedBalance
public import GeometricKineticEK.Helper.Regularity.KrLemRenormSmoothConvexLimit.SmoothConvexTestPairingLimits

/-! # Limit of the smooth convex flux inequality -/

@[expose] public section

open Filter MeasureTheory Topology
open scoped ContDiff

namespace GKEK.Internal.Regularity

/-- **The smooth convex limit step in the proof of the renormalization lemma**, Lemma `renorm`. The
tested smooth convex inequality passes to the limit along the approximating sequence, and its
nonnegative convexity term can be discarded. -/
theorem smooth_convex_flux_of_approximation {d : ℕ}
    {U V : Set (ℝ × GKEK.Phase d)} (hV : IsOpen V) (hVU : V ⊆ U)
    [IsFiniteMeasure (volume.restrict V)] {φ : ℝ × GKEK.Phase d → ℝ}
    (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) (hφV : tsupport φ ⊆ V)
    (hφpos : ∀ z, 0 ≤ φ z) {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β)
    (hβpos : ∀ x, 0 ≤ deriv β x)
    (hb₁ : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ x, |deriv β x| ≤ C₁)
    (hb₂ : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ x, |deriv (deriv β) x| ≤ C₂)
    {u R : ℕ → ℝ × GKEK.Phase d → ℝ} {F : ℕ → ℝ × GKEK.Phase d → GKEK.Pos d}
    {f R₀ : ℝ × GKEK.Phase d → ℝ} {F₀ g₀ : ℝ × GKEK.Phase d → GKEK.Pos d}
    (hbal : ∀ n, ContDiffOn ℝ 1 (u n) V ∧ ContDiffOn ℝ 1 (F n) V ∧
      ContinuousOn (R n) V ∧ ∀ z ∈ V,
        GKEK.kineticTransport (u n) z ≤
          (∑ i : Fin d, GKEK.spacetimeMomentumPartial (fun w => F n w i) i z) + R n z)
    (hmem : ∀ n, MemLp (u n) 2 (volume.restrict V) ∧
      MemLp (F n) 2 (volume.restrict V) ∧
      MemLp (GKEK.gradP (u n)) 2 (volume.restrict V) ∧
      MemLp (R n) 2 (volume.restrict V))
    (hmem₀ : MemLp f 2 (volume.restrict V) ∧ MemLp F₀ 2 (volume.restrict V) ∧
      MemLp g₀ 2 (volume.restrict V) ∧ MemLp R₀ 2 (volume.restrict V))
    (huLim : Tendsto (fun n => eLpNorm (u n - f) 2 (volume.restrict V)) atTop (𝓝 0))
    (hFLim : Tendsto (fun n => eLpNorm (F n - F₀) 2 (volume.restrict V)) atTop (𝓝 0))
    (hgLim : Tendsto
      (fun n => eLpNorm (GKEK.gradP (u n) - g₀) 2 (volume.restrict V)) atTop (𝓝 0))
    (hRLim : Tendsto (fun n => eLpNorm (R n - R₀) 2 (volume.restrict V)) atTop (𝓝 0))
    (hdiss : ∀ᵐ z ∂volume.restrict V,
      0 ≤ deriv (deriv β) (f z) * inner ℝ (F₀ z) (g₀ z)) :
    -∫ z in U, β (f z) * GKEK.kineticTransport φ z ∂volume ≤
      -(∫ z in U, inner ℝ (deriv β (f z) • F₀ z) (GKEK.gradP φ z) ∂volume) +
        (∫ z in U, (deriv β (f z) * R₀ z) * φ z ∂volume) := by
  let μ : Measure (ℝ × GKEK.Phase d) := volume.restrict V
  have hmeasure : TendstoInMeasure μ u atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) huLim
  obtain ⟨ns, hns, hnsAE⟩ := hmeasure.exists_seq_tendsto_ae
  have hnsAtTop : Tendsto ns atTop atTop := hns.tendsto_atTop
  have huAe : ∀ᵐ z ∂μ, Tendsto (fun n => u (ns n) z) atTop (𝓝 (f z)) := hnsAE
  have huLim' : Tendsto (fun n => eLpNorm (u (ns n) - f) 2 μ) atTop (𝓝 0) :=
    huLim.comp hnsAtTop
  have hFLim' : Tendsto (fun n => eLpNorm (F (ns n) - F₀) 2 μ) atTop (𝓝 0) :=
    hFLim.comp hnsAtTop
  have hgLim' : Tendsto
      (fun n => eLpNorm (GKEK.gradP (u (ns n)) - g₀) 2 μ) atTop (𝓝 0) :=
    hgLim.comp hnsAtTop
  have hRLim' : Tendsto (fun n => eLpNorm (R (ns n) - R₀) 2 μ) atTop (𝓝 0) :=
    hRLim.comp hnsAtTop
  have hpair := GKEK.Internal.Regularity.smooth_convex_test_pairing_limits hφ hβ hb₁ hb₂
    (fun n => hmem (ns n)) hmem₀ huLim' hFLim' hgLim' hRLim' huAe
  have hleftLim : Tendsto
      (fun n => -∫ z in V, β (u (ns n) z) * GKEK.kineticTransport φ z ∂volume) atTop
      (𝓝 (-∫ z in V, β (f z) * GKEK.kineticTransport φ z ∂volume)) := hpair.1.neg
  have hfluxLim : Tendsto
      (fun n => -(∫ z in V,
        inner ℝ (deriv β (u (ns n) z) • F (ns n) z) (GKEK.gradP φ z) ∂volume)) atTop
      (𝓝 (-(∫ z in V,
        inner ℝ (deriv β (f z) • F₀ z) (GKEK.gradP φ z) ∂volume))) := hpair.2.1.neg
  have hsourceLim : Tendsto
      (fun n => ∫ z in V, (deriv β (u (ns n) z) * R (ns n) z) * φ z ∂volume) atTop
      (𝓝 (∫ z in V, (deriv β (f z) * R₀ z) * φ z ∂volume)) := hpair.2.2.1
  have hdissLim : Tendsto
      (fun n => ∫ z in V,
        (deriv (deriv β) (u (ns n) z) *
          inner ℝ (F (ns n) z) (GKEK.gradP (u (ns n)) z)) * φ z ∂volume) atTop
      (𝓝 (∫ z in V,
        (deriv (deriv β) (f z) * inner ℝ (F₀ z) (g₀ z)) * φ z ∂volume)) :=
    hpair.2.2.2
  have hrightLim : Tendsto
      (fun n => (-(∫ z in V,
          inner ℝ (deriv β (u (ns n) z) • F (ns n) z) (GKEK.gradP φ z) ∂volume) +
        (∫ z in V, (deriv β (u (ns n) z) * R (ns n) z) * φ z ∂volume)) -
          (∫ z in V,
            (deriv (deriv β) (u (ns n) z) *
              inner ℝ (F (ns n) z) (GKEK.gradP (u (ns n)) z)) * φ z ∂volume)) atTop
      (𝓝 ((-(∫ z in V,
          inner ℝ (deriv β (f z) • F₀ z) (GKEK.gradP φ z) ∂volume) +
        (∫ z in V, (deriv β (f z) * R₀ z) * φ z ∂volume)) -
          (∫ z in V,
            (deriv (deriv β) (f z) * inner ℝ (F₀ z) (g₀ z)) * φ z ∂volume))) :=
    (hfluxLim.add hsourceLim).sub hdissLim
  have hineq (n : ℕ) :
      -∫ z in V, β (u (ns n) z) * GKEK.kineticTransport φ z ∂volume ≤
        -(∫ z in V,
          inner ℝ (deriv β (u (ns n) z) • F (ns n) z) (GKEK.gradP φ z) ∂volume) +
          (∫ z in V, (deriv β (u (ns n) z) * R (ns n) z) * φ z ∂volume) -
            (∫ z in V,
              (deriv (deriv β) (u (ns n) z) *
                inner ℝ (F (ns n) z) (GKEK.gradP (u (ns n)) z)) * φ z ∂volume) := by
    rcases hbal (ns n) with ⟨hu, hF, hR, hpoint⟩
    exact GKEK.Internal.Regularity.smooth_convex_tested_balance hV hu hF hR hpoint
      hβ hβpos hφ hφV hφpos
  have hlimitIneq :
      -(∫ z in V, β (f z) * GKEK.kineticTransport φ z ∂volume) ≤
        (-(∫ z in V,
          inner ℝ (deriv β (f z) • F₀ z) (GKEK.gradP φ z) ∂volume) +
        (∫ z in V, (deriv β (f z) * R₀ z) * φ z ∂volume)) -
          (∫ z in V,
            (deriv (deriv β) (f z) * inner ℝ (F₀ z) (g₀ z)) * φ z ∂volume) := by
    apply le_of_tendsto_of_tendsto' hleftLim hrightLim
    exact hineq
  have hdissNonneg : ∀ᵐ z ∂volume.restrict V,
      0 ≤ (deriv (deriv β) (f z) * inner ℝ (F₀ z) (g₀ z)) * φ z := by
    filter_upwards [hdiss] with z hz
    exact mul_nonneg hz (hφpos z)
  have hdissIntegral : 0 ≤ ∫ z in V,
      (deriv (deriv β) (f z) * inner ℝ (F₀ z) (g₀ z)) * φ z ∂volume :=
    integral_nonneg_of_ae hdissNonneg
  have hVineq :
      -∫ z in V, β (f z) * GKEK.kineticTransport φ z ∂volume ≤
        -(∫ z in V, inner ℝ (deriv β (f z) • F₀ z) (GKEK.gradP φ z) ∂volume) +
          (∫ z in V, (deriv β (f z) * R₀ z) * φ z ∂volume) := by
    linarith
  have hderiv := GKEK.Internal.Regularity.kinetic_test_derivative_supports hφ.1
  have htransportZero (z : ℝ × GKEK.Phase d) (hz : z ∉ V) :
      GKEK.kineticTransport φ z = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hzT
    exact hz (hφV (hderiv.1.2 hzT))
  have hgradZero (z : ℝ × GKEK.Phase d) (hz : z ∉ V) :
      GKEK.gradP φ z = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hzP
    exact hz (hφV (hderiv.2.2 hzP))
  have hphiZero (z : ℝ × GKEK.Phase d) (hz : z ∉ V) : φ z = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    exact fun hzφ => hz (hφV hzφ)
  have hleftU :
      (∫ z in U, β (f z) * GKEK.kineticTransport φ z ∂volume) =
        ∫ z in V, β (f z) * GKEK.kineticTransport φ z ∂volume := by
    calc
      (∫ z in U, β (f z) * GKEK.kineticTransport φ z ∂volume) =
          ∫ z, β (f z) * GKEK.kineticTransport φ z ∂volume := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro z hz
        simp [htransportZero z (fun hzV => hz (hVU hzV))]
      _ = ∫ z in V, β (f z) * GKEK.kineticTransport φ z ∂volume := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro z hz
        simp [htransportZero z hz]
  have hfluxU :
      (∫ z in U, inner ℝ (deriv β (f z) • F₀ z) (GKEK.gradP φ z) ∂volume) =
        ∫ z in V, inner ℝ (deriv β (f z) • F₀ z) (GKEK.gradP φ z) ∂volume := by
    calc
      (∫ z in U, inner ℝ (deriv β (f z) • F₀ z) (GKEK.gradP φ z) ∂volume) =
          ∫ z, inner ℝ (deriv β (f z) • F₀ z) (GKEK.gradP φ z) ∂volume := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro z hz
        simp [hgradZero z (fun hzV => hz (hVU hzV))]
      _ = ∫ z in V, inner ℝ (deriv β (f z) • F₀ z) (GKEK.gradP φ z) ∂volume := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro z hz
        simp [hgradZero z hz]
  have hsourceU :
      (∫ z in U, (deriv β (f z) * R₀ z) * φ z ∂volume) =
        ∫ z in V, (deriv β (f z) * R₀ z) * φ z ∂volume := by
    calc
      (∫ z in U, (deriv β (f z) * R₀ z) * φ z ∂volume) =
          ∫ z, (deriv β (f z) * R₀ z) * φ z ∂volume := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro z hz
        simp [hphiZero z (fun hzV => hz (hVU hzV))]
      _ = ∫ z in V, (deriv β (f z) * R₀ z) * φ z ∂volume := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro z hz
        simp [hphiZero z hz]
  rw [hleftU, hfluxU, hsourceU]
  exact hVineq

end GKEK.Internal.Regularity

end
