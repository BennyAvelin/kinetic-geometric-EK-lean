/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.StripLocalIntegrability
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.ParabolicOperatorBounds
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fubini decomposition of finite-strip residuals
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter

namespace GKEK.Internal.Cauchy

private theorem weightedTestsStripBoundedProduct {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] (μ : Measure α) (A K : Set α) (a b : α → ℝ) (C : ℝ)
    (ha : IntegrableOn a K (μ.restrict A))
    (hb : ∀ᵐ x ∂((μ.restrict A).restrict K), ‖b x‖ ≤ C)
    (hbm : AEStronglyMeasurable b ((μ.restrict A).restrict K))
    (hbs : tsupport b ⊆ K) :
    Integrable (fun x => a x * b x) (μ.restrict A) := by
  have hmul : IntegrableOn (fun x => a x * b x) K (μ.restrict A) := by
    exact ha.mul_bdd hbm hb
  have hsupport : Function.support (fun x => a x * b x) ⊆ K := by
    exact (subset_tsupport _).trans (tsupport_mul_subset_right.trans hbs)
  exact (integrableOn_iff_integrable_of_support_subset hsupport).mp hmul

private theorem weightedTestsStripIteratedAdd {d : ℕ} (T : ℝ) (ν : Measure (Phase d))
    [SFinite ν]
    (F H : ℝ × Phase d → ℝ)
    (hF : Integrable F ((volume.restrict (Ioo 0 T)).prod ν))
    (hH : Integrable H ((volume.restrict (Ioo 0 T)).prod ν)) :
    (∫ t in Ioo 0 T, ∫ x, F (t, x) + H (t, x) ∂ν ∂volume) =
      (∫ z in Ioo 0 T ×ˢ (Set.univ : Set (Phase d)), F z ∂(volume.prod ν)) +
        ∫ z in Ioo 0 T ×ˢ (Set.univ : Set (Phase d)), H z ∂(volume.prod ν) := by
  let A : Set (ℝ × Phase d) := Ioo 0 T ×ˢ Set.univ
  have hprod : (volume.restrict (Ioo 0 T)).prod ν = (volume.prod ν).restrict A := by
    simpa [A] using
      (Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := ν) (s := Ioo 0 T))
  have hFOn : Integrable F ((volume.prod ν).restrict A) := by
    rw [← hprod]
    exact hF
  have hHOn : Integrable H ((volume.prod ν).restrict A) := by
    rw [← hprod]
    exact hH
  calc
    _ = ∫ z, F z + H z ∂((volume.restrict (Ioo 0 T)).prod ν) :=
      (integral_prod (fun z => F z + H z) (hF.add hH)).symm
    _ = ∫ z in A, F z + H z ∂(volume.prod ν) := by
      rw [hprod]
    _ = _ := by
      rw [integral_add hFOn hHOn]

/-- A step in the proof of item (item:weighted-tests-equivalence): on a finite time strip, the
nested weighted and ordinary residual integrals split into their operator, absorption, and source
terms. -/
theorem weightedTestsEquivalenceStripResidualDecomposition {d : ℕ}
    (U : Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (_hT : 0 < T)
    (hLip : LocallyLipschitz U) (direction : KineticOperatorDirection)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ)
    (_hf : LocallyIntegrableOn f Set.univ (gibbs U ε))
    (hg : LocallyIntegrableOn g (Icc 0 T ×ˢ Set.univ)
      (volume.prod (gibbs U ε)))
    (hκu : LocallyIntegrableOn (fun z => κ z.2 * u z.1 z.2)
      (Icc 0 T ×ˢ Set.univ) (volume.prod (gibbs U ε)))
    (hu : LocallyIntegrableOn (Function.uncurry u) (Icc 0 T ×ˢ Set.univ)
      (volume.prod (gibbs U ε)))
    (ψ : ℝ × Phase d → ℝ) (hψ : IsSmoothCompactTimePhaseTest ψ) :
    let A := Ioo 0 T ×ˢ (Set.univ : Set (Phase d))
    let W := fun η : ℝ × Phase d → ℝ =>
      (∫ t in Ioo 0 T, ∫ x, u t x *
        (-dT η (t,x) - gibbsAdjointTestOperator direction U γ ε η (t,x) + κ x * η (t,x))
        ∂(gibbs U ε) ∂volume) -
        ((∫ t in Ioo 0 T, ∫ x, g (t,x) * η (t,x) ∂(gibbs U ε) ∂volume) +
          ∫ x, f x * η (0,x) ∂(gibbs U ε))
    let O := fun η : ℝ × Phase d → ℝ =>
      (∫ t in Ioo 0 T, ∫ x, u t x *
        (-dT η (t,x) - spacetimeLebesgueAdjointFor direction U γ ε η (t,x) + κ x * η (t,x))
        ∂volume ∂volume) -
        ((∫ t in Ioo 0 T, ∫ x, g (t,x) * η (t,x) ∂volume ∂volume) +
          ∫ x, f x * η (0,x) ∂volume)
    let Wp := fun η : ℝ × Phase d → ℝ =>
      GibbsWeightedParabolicTestPairing direction A U γ ε (Function.uncurry u) η +
        (∫ z in A, (κ z.2 * u z.1 z.2) * η z ∂(volume.prod (gibbs U ε))) -
        ((∫ z in A, g z * η z ∂(volume.prod (gibbs U ε))) +
          ∫ x, f x * η (0,x) ∂(gibbs U ε))
    let Op := fun η : ℝ × Phase d → ℝ =>
      OrdinaryParabolicTestPairing direction A U γ ε (Function.uncurry u) η +
        (∫ z in A, (κ z.2 * u z.1 z.2) * η z ∂(volume.prod volume)) -
        ((∫ z in A, g z * η z ∂(volume.prod volume)) + ∫ x, f x * η (0,x) ∂volume)
    W ψ = Wp ψ ∧ O ψ = Op ψ := by
  let A : Set (ℝ × Phase d) := Ioo 0 T ×ˢ Set.univ
  let K : Set (ℝ × Phase d) := tsupport ψ
  let μG : Measure (ℝ × Phase d) := volume.prod (gibbs U ε)
  let μV : Measure (ℝ × Phase d) := volume.prod volume
  let G : ℝ × Phase d → ℝ := fun z =>
    -dT ψ z - gibbsAdjointTestOperator direction U γ ε ψ z
  let J : ℝ × Phase d → ℝ := fun z =>
    -dT ψ z - spacetimeLebesgueAdjointFor direction U γ ε ψ z
  have hGibbsSFinite : SFinite (gibbs U ε) := by
    rw [gibbs]
    infer_instance
  have hK : IsCompact K := hψ.2
  have hLipAll : LocallyLipschitzOn (Set.univ : Set (Pos d)) U := by
    simpa [LocallyLipschitzOn, LocallyLipschitz] using hLip
  have hAU : LocallyLipschitzOn
      (Phase.q '' Prod.snd '' (Set.univ : Set (ℝ × Phase d))) U := by
    exact hLipAll.mono (Set.subset_univ _)
  have hOpData := weightedTestsEquivalenceParabolicOperatorData U γ ε hγ hε
    Set.univ isOpen_univ hAU direction ψ hψ (by simp)
  rcases hOpData with ⟨hGmeas, hJmeas, hGsupport, hJsupport, C, hC, hBounds⟩
  have hGbound : ∀ᵐ z ∂(μV.restrict K), ‖G z‖ ≤ C :=
    hBounds.mono fun z hz => hz.1
  have hJbound : ∀ᵐ z ∂(μV.restrict K), ‖J z‖ ≤ C :=
    hBounds.mono fun z hz => hz.2
  have hGibbsAC : gibbs U ε ≪ volume := by
    rw [gibbs]
    exact withDensity_absolutelyContinuous volume _
  have hProductAC : μG ≪ μV := by
    dsimp [μG, μV]
    exact Measure.AbsolutelyContinuous.prod
      (Measure.AbsolutelyContinuous.refl volume) hGibbsAC
  have hStripU := weightedTestsEquivalenceStripLocalIntegrability U ε T hε hLip
    (Function.uncurry u) hu K hK
  have hStripKappa := weightedTestsEquivalenceStripLocalIntegrability U ε T hε hLip
    (fun z => κ z.2 * u z.1 z.2) hκu K hK
  have hStripG := weightedTestsEquivalenceStripLocalIntegrability U ε T hε hLip g hg K hK
  obtain ⟨Cψ, hψbound⟩ := hψ.1.continuous.bounded_above_of_compact_support hψ.2
  have hψmeas : AEStronglyMeasurable ψ ((μG.restrict A).restrict K) :=
    hψ.1.continuous.aestronglyMeasurable
  have hψmeasV : AEStronglyMeasurable ψ ((μV.restrict A).restrict K) :=
    hψ.1.continuous.aestronglyMeasurable
  have hψboundG : ∀ᵐ z ∂((μG.restrict A).restrict K), ‖ψ z‖ ≤ Cψ :=
    Eventually.of_forall hψbound
  have hψboundV : ∀ᵐ z ∂((μV.restrict A).restrict K), ‖ψ z‖ ≤ Cψ :=
    Eventually.of_forall hψbound
  have hGboundμ : ∀ᵐ z ∂(μG.restrict K), ‖G z‖ ≤ C :=
    (hProductAC.restrict K).ae_le hGbound
  have hJboundA : ∀ᵐ z ∂((μV.restrict A).restrict K), ‖J z‖ ≤ C := by
    have hle : (μV.restrict A).restrict K ≤ μV.restrict K :=
      Measure.restrict_mono_measure
        (Measure.restrict_le_self (μ := μV) (s := A)) K
    exact ae_mono hle hJbound
  have hGboundA : ∀ᵐ z ∂((μG.restrict A).restrict K), ‖G z‖ ≤ C := by
    have hle : (μG.restrict A).restrict K ≤ μG.restrict K :=
      Measure.restrict_mono_measure
        (Measure.restrict_le_self (μ := μG) (s := A)) K
    exact ae_mono hle hGboundμ
  have hWG : Integrable (fun z => Function.uncurry u z * G z) (μG.restrict A) :=
    weightedTestsStripBoundedProduct μG A K (Function.uncurry u) G C hStripU.1
      hGboundA hGmeas.aestronglyMeasurable hGsupport
  have hWκ : Integrable
      (fun z => (κ z.2 * u z.1 z.2) * ψ z) (μG.restrict A) :=
    weightedTestsStripBoundedProduct μG A K (fun z => κ z.2 * u z.1 z.2) ψ Cψ
      hStripKappa.1 hψboundG hψmeas (by simp [K])
  have hWg : Integrable (fun z => g z * ψ z) (μG.restrict A) :=
    weightedTestsStripBoundedProduct μG A K g ψ Cψ hStripG.1
      hψboundG hψmeas (by simp [K])
  have hOJ : Integrable (fun z => Function.uncurry u z * J z) (μV.restrict A) :=
    weightedTestsStripBoundedProduct μV A K (Function.uncurry u) J C hStripU.2
      hJboundA hJmeas.aestronglyMeasurable hJsupport
  have hOκ : Integrable
      (fun z => (κ z.2 * u z.1 z.2) * ψ z) (μV.restrict A) :=
    weightedTestsStripBoundedProduct μV A K (fun z => κ z.2 * u z.1 z.2) ψ Cψ
      hStripKappa.2 hψboundV hψmeasV (by simp [K])
  have hOg : Integrable (fun z => g z * ψ z) (μV.restrict A) :=
    weightedTestsStripBoundedProduct μV A K g ψ Cψ hStripG.2
      hψboundV hψmeasV (by simp [K])
  have hprodG : (volume.restrict (Ioo 0 T)).prod (gibbs U ε) = μG.restrict A := by
    simpa [A, μG] using
      (Measure.restrict_prod_eq_prod_univ
        (μ := volume) (ν := gibbs U ε) (s := Ioo 0 T))
  have hprodV : (volume.restrict (Ioo 0 T)).prod volume = μV.restrict A := by
    simpa [A, μV] using
      (Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := volume) (s := Ioo 0 T))
  have hWG' : Integrable (fun z => Function.uncurry u z * G z)
      ((volume.restrict (Ioo 0 T)).prod (gibbs U ε)) := by
    rw [hprodG]
    exact hWG
  have hWκ' : Integrable (fun z => (κ z.2 * u z.1 z.2) * ψ z)
      ((volume.restrict (Ioo 0 T)).prod (gibbs U ε)) := by
    rw [hprodG]
    exact hWκ
  have hWg' : Integrable (fun z => g z * ψ z)
      ((volume.restrict (Ioo 0 T)).prod (gibbs U ε)) := by
    rw [hprodG]
    exact hWg
  have hOJ' : Integrable (fun z => Function.uncurry u z * J z)
      ((volume.restrict (Ioo 0 T)).prod volume) := by
    rw [hprodV]
    exact hOJ
  have hOκ' : Integrable (fun z => (κ z.2 * u z.1 z.2) * ψ z)
      ((volume.restrict (Ioo 0 T)).prod volume) := by
    rw [hprodV]
    exact hOκ
  have hOg' : Integrable (fun z => g z * ψ z)
      ((volume.restrict (Ioo 0 T)).prod volume) := by
    rw [hprodV]
    exact hOg
  have hWmain :
      (∫ t in Ioo 0 T, ∫ x, u t x * (G (t,x) + κ x * ψ (t,x))
        ∂(gibbs U ε) ∂volume) =
        (∫ z in A, Function.uncurry u z * G z ∂μG) +
          ∫ z in A, (κ z.2 * u z.1 z.2) * ψ z ∂μG := by
    have hsum := @weightedTestsStripIteratedAdd d T (gibbs U ε) hGibbsSFinite
      (fun z => Function.uncurry u z * G z)
      (fun z => (κ z.2 * u z.1 z.2) * ψ z) hWG' hWκ'
    have hinner : ∀ t x, u t x * (G (t,x) + κ x * ψ (t,x)) =
        (Function.uncurry u (t,x) * G (t,x)) +
          (κ x * u t x) * ψ (t,x) := by
      intro t x
      dsimp [Function.uncurry]
      ring
    calc
      _ = ∫ t in Ioo 0 T, ∫ x,
          (Function.uncurry u (t,x) * G (t,x)) +
            ((κ x * u t x) * ψ (t,x)) ∂(gibbs U ε) ∂volume := by
        congr 1
        funext t
        apply integral_congr_ae
        filter_upwards with x
        exact hinner t x
      _ = _ := hsum
  have hWsource :
      (∫ t in Ioo 0 T, ∫ x, g (t,x) * ψ (t,x) ∂(gibbs U ε) ∂volume) =
        ∫ z in A, g z * ψ z ∂μG := by
    simpa [Function.uncurry] using @weightedTestsStripIteratedAdd d T (gibbs U ε)
      hGibbsSFinite
      (fun _ => 0) (fun z => g z * ψ z)
      (by simp) hWg'
  have hOmain :
      (∫ t in Ioo 0 T, ∫ x, u t x * (J (t,x) + κ x * ψ (t,x))
        ∂volume ∂volume) =
        (∫ z in A, Function.uncurry u z * J z ∂μV) +
          ∫ z in A, (κ z.2 * u z.1 z.2) * ψ z ∂μV := by
    have hsum := weightedTestsStripIteratedAdd T volume
      (fun z => Function.uncurry u z * J z)
      (fun z => (κ z.2 * u z.1 z.2) * ψ z) hOJ' hOκ'
    have hinner : ∀ t x, u t x * (J (t,x) + κ x * ψ (t,x)) =
        (Function.uncurry u (t,x) * J (t,x)) +
          (κ x * u t x) * ψ (t,x) := by
      intro t x
      dsimp [Function.uncurry]
      ring
    calc
      _ = ∫ t in Ioo 0 T, ∫ x,
          (Function.uncurry u (t,x) * J (t,x)) +
            ((κ x * u t x) * ψ (t,x)) ∂volume ∂volume := by
        congr 1
        funext t
        apply integral_congr_ae
        filter_upwards with x
        exact hinner t x
      _ = _ := hsum
  have hOsource :
      (∫ t in Ioo 0 T, ∫ x, g (t,x) * ψ (t,x) ∂volume ∂volume) =
        ∫ z in A, g z * ψ z ∂μV := by
    simpa [Function.uncurry] using weightedTestsStripIteratedAdd T volume
      (fun _ => 0) (fun z => g z * ψ z)
      (by simp) hOg'
  constructor
  · change
      ((∫ t in Ioo 0 T, ∫ x, u t x *
        (G (t,x) + κ x * ψ (t,x)) ∂(gibbs U ε) ∂volume) -
        ((∫ t in Ioo 0 T, ∫ x, g (t,x) * ψ (t,x)
          ∂(gibbs U ε) ∂volume) + ∫ x, f x * ψ (0,x) ∂(gibbs U ε))) =
      (GibbsWeightedParabolicTestPairing direction A U γ ε (Function.uncurry u) ψ +
        (∫ z in A, (κ z.2 * u z.1 z.2) * ψ z ∂μG) -
          ((∫ z in A, g z * ψ z ∂μG) + ∫ x, f x * ψ (0,x) ∂(gibbs U ε)))
    rw [hWmain, hWsource]
    simp [GibbsWeightedParabolicTestPairing, A, μG, G, Function.uncurry]
  · change
      ((∫ t in Ioo 0 T, ∫ x, u t x *
        (J (t,x) + κ x * ψ (t,x)) ∂volume ∂volume) -
        ((∫ t in Ioo 0 T, ∫ x, g (t,x) * ψ (t,x) ∂volume ∂volume) +
          ∫ x, f x * ψ (0,x) ∂volume)) =
      (OrdinaryParabolicTestPairing direction A U γ ε (Function.uncurry u) ψ +
        (∫ z in A, (κ z.2 * u z.1 z.2) * ψ z ∂μV) -
          ((∫ z in A, g z * ψ z ∂μV) + ∫ x, f x * ψ (0,x) ∂volume))
    rw [hOmain, hOsource]
    simp [OrdinaryParabolicTestPairing, A, μV, J, Function.uncurry]

end GKEK.Internal.Cauchy

end
