/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import GeometricKineticEK.Helper.Cusp.ShEqPositiveFlux.CutoffTest
public import GeometricKineticEK.Helper.Cusp.ShEqPositiveFlux.CompactBandIntegrability
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.DensityContinuous

/-! # Longitudinal pairing for the positive cusp flux -/

@[expose] public section

open MeasureTheory Set Topology
open scoped ContDiff ENNReal

namespace GKEK.Internal.Cusp

/-- A step in the proof of equation (sh:eq:positive-flux): the weighted phase equation gives the
Lebesgue longitudinal pairing on every compactly supported longitudinal test above the zero
extension boundary. -/
theorem cuspPositiveFluxLongitudinalPairing {d : ℕ} (U : Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (γ ε ζ : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) (u Q : Phase d → ℝ)
    (hu : LocallyIntegrableOn u {x | ζ < (WithLp.ofLp (Ψ x.q)).1} volume)
    (hQ : LocallyIntegrableOn Q {x | ζ < (WithLp.ofLp (Ψ x.q)).1} volume)
    (hweighted : ∀ Φ : Phase d → ℝ, GKEK.IsPhaseTest Φ →
      tsupport Φ ⊆ {x | ζ < (WithLp.ofLp (Ψ x.q)).1} →
      GKEK.GibbsWeightedPhaseTestPairing .forward {x | ζ < (WithLp.ofLp (Ψ x.q)).1}
        U γ ε u Φ =
        ∫ x in {x | ζ < (WithLp.ofLp (Ψ x.q)).1},
          (-Q x) * GKEK.gibbsDensity U ε x * Φ x ∂volume)
    (hcommon : ∀ I : Set ℝ, IsCompact I → I ⊆ Ioi ζ →
      ∃ K : Set (EuclideanSpace ℝ (Fin (d - 1)) × ℝ × EuclideanSpace ℝ (Fin (d - 1))),
        IsCompact K ∧ ∀ x,
          (WithLp.ofLp (Ψ x.q)).1 ∈ I →
          ((WithLp.ofLp (Ψ x.q)).2,
            (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1,
            (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).2) ∉ K →
          u x = 0 ∧ Q x = 0) :
    let D : Set (Phase d) := {x | ζ < (WithLp.ofLp (Ψ x.q)).1}
    let F : Phase d → ℝ := fun x =>
      (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1 * u x * GKEK.gibbsDensity U ε x
    let S : Phase d → ℝ := fun x => Q x * GKEK.gibbsDensity U ε x
    ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioi ζ →
      IntegrableOn (fun x => F x * deriv ψ (WithLp.ofLp (Ψ x.q)).1) D volume ∧
      IntegrableOn (fun x => S x * ψ (WithLp.ofLp (Ψ x.q)).1) D volume ∧
      (∫ x in D, F x * deriv ψ (WithLp.ofLp (Ψ x.q)).1 ∂volume) =
        -(∫ x in D, S x * ψ (WithLp.ofLp (Ψ x.q)).1 ∂volume) := by
  dsimp only
  intro ψ hψ hψc hψD
  let D : Set (Phase d) := {x | ζ < (WithLp.ofLp (Ψ x.q)).1}
  let I : Set ℝ := tsupport ψ
  let q₁ : Phase d → ℝ := fun x => (WithLp.ofLp (Ψ x.q)).1
  let p₁ : Phase d → ℝ := fun x =>
    (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1
  let transverse : Phase d →
      EuclideanSpace ℝ (Fin (d - 1)) × ℝ × EuclideanSpace ℝ (Fin (d - 1)) :=
    fun x => ((WithLp.ofLp (Ψ x.q)).2,
      (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1,
      (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).2)
  let ρ : Phase d → ℝ := GKEK.gibbsDensity U ε
  let F : Phase d → ℝ := fun x => p₁ x * u x * ρ x
  let S : Phase d → ℝ := fun x => Q x * ρ x
  let gF : Phase d → ℝ := fun x => p₁ x * ρ x * deriv ψ (q₁ x)
  let gS : Phase d → ℝ := fun x => ρ x * ψ (q₁ x)
  have hI : IsCompact I := hψc
  have hIζ : I ⊆ Ioi ζ := by
    exact hψD
  obtain ⟨K, hK, hcommonK⟩ := hcommon I hI hIζ
  obtain ⟨Φ, hΦtest, hΦD, hΦformula⟩ :=
    cuspPositiveFluxCutoffTest U hUlip γ ε ζ hγ hε Ψ K hK ψ hψ hψc hψD
  have hphaseq : Continuous (fun x : Phase d => x.q) := by
    change Continuous (WithLp.fst : Phase d → Pos d)
    exact WithLp.continuous_fst 2 (Pos d) (Pos d)
  have hphasep : Continuous (fun x : Phase d => x.p) := by
    change Continuous (WithLp.snd : Phase d → Pos d)
    exact WithLp.continuous_snd 2 (Pos d) (Pos d)
  have hqchart : Continuous (fun x : Phase d => WithLp.ofLp (Ψ x.q)) := by
    change Continuous ((WithLp.ofLp : Chart (d - 1) →
      ℝ × EuclideanSpace ℝ (Fin (d - 1))) ∘ Ψ ∘ fun x : Phase d => x.q)
    exact (WithLp.prod_continuous_ofLp 2 ℝ _).comp (Ψ.continuous.comp hphaseq)
  have hpchart : Continuous
      (fun x : Phase d => WithLp.ofLp (Ψ.linearIsometryEquiv x.p)) := by
    change Continuous ((WithLp.ofLp : Chart (d - 1) →
      ℝ × EuclideanSpace ℝ (Fin (d - 1))) ∘ Ψ.linearIsometryEquiv ∘
      fun x : Phase d => x.p)
    exact (WithLp.prod_continuous_ofLp 2 ℝ _).comp
      (Ψ.linearIsometryEquiv.continuous.comp hphasep)
  have hq₁cont : Continuous q₁ := by
    exact continuous_fst.comp hqchart
  have hp₁cont : Continuous p₁ := by
    exact continuous_fst.comp hpchart
  have hUcont : Continuous U := hUlip.continuous
  have hUproj : ContinuousOn U (Phase.q '' (Set.univ : Set (Phase d))) :=
    hUcont.continuousOn.mono (Set.subset_univ _)
  have hρcontOn : ContinuousOn ρ (Set.univ : Set (Phase d)) :=
    (GKEK.Internal.Cauchy.weightedTestsEquivalenceDensityContinuousOn
      U ε hε Set.univ hUproj).1
  have hρcont : Continuous ρ := continuousOn_univ.mp hρcontOn
  have hρpos : ∀ x, 0 < ρ x :=
    (GKEK.Internal.Cauchy.weightedTestsEquivalenceDensityContinuousOn
      U ε hε Set.univ hUproj).2
  have hderivcont : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
  have hgFcont : ContinuousOn gF D := by
    have hglobal : Continuous gF := by
      dsimp [gF]
      exact (hp₁cont.mul hρcont).mul (hderivcont.comp hq₁cont)
    exact hglobal.continuousOn
  have hgScont : ContinuousOn gS D := by
    have hglobal : Continuous gS := by
      dsimp [gS]
      exact hρcont.mul (hψ.continuous.comp hq₁cont)
    exact hglobal.continuousOn
  have hgFzero : ∀ x, q₁ x ∉ I → gF x = 0 := by
    intro x hx
    have hderiv : deriv ψ (q₁ x) = 0 := by
      apply deriv_of_notMem_tsupport
      simpa [I] using hx
    simp [gF, hderiv]
  have hgSzero : ∀ x, q₁ x ∉ I → gS x = 0 := by
    intro x hx
    have hψzero : ψ (q₁ x) = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp (by simpa [I] using hx)).self_of_nhds
    simp [gS, hψzero]
  have huzero : ∀ x, q₁ x ∈ I → transverse x ∉ K → u x = 0 := by
    intro x hxI hxK
    have h := hcommonK x (by simpa [q₁, I] using hxI)
      (by simpa [transverse] using hxK)
    exact h.1
  have hQzero : ∀ x, q₁ x ∈ I → transverse x ∉ K → Q x = 0 := by
    intro x hxI hxK
    have h := hcommonK x (by simpa [q₁, I] using hxI)
      (by simpa [transverse] using hxK)
    exact h.2
  have hIntLeftRaw : IntegrableOn (fun x => u x * gF x) D volume :=
    cuspPositiveFluxCompactBandIntegrability Ψ ζ I hI hIζ K hK u gF hu hgFcont
      huzero hgFzero
  have hIntRightRaw : IntegrableOn (fun x => Q x * gS x) D volume :=
    cuspPositiveFluxCompactBandIntegrability Ψ ζ I hI hIζ K hK Q gS hQ hgScont
      hQzero hgSzero
  have hDopen : IsOpen D := by
    exact isOpen_lt continuous_const hq₁cont
  have hIntLeft : IntegrableOn (fun x => F x * deriv ψ (q₁ x)) D volume := by
    apply hIntLeftRaw.congr_fun
    · intro x hx
      dsimp [F, gF]
      ring
    · exact hDopen.measurableSet
  have hIntRight : IntegrableOn (fun x => S x * ψ (q₁ x)) D volume := by
    apply hIntRightRaw.congr_fun
    · intro x hx
      dsimp [S, gS]
      ring
    · exact hDopen.measurableSet
  have hleftPoint (x : Phase d) :
      u x * (-GKEK.gibbsAdjointTestOperator .forward U γ ε
        (fun z => Φ z.2) (0, x)) = u x * p₁ x * deriv ψ (q₁ x) := by
    by_cases hxK : transverse x ∈ K
    · have hformula := hΦformula x (Or.inl (by simpa [transverse] using hxK))
      rw [hformula.2]
      ring
    · by_cases hxI : q₁ x ∈ I
      · have h := hcommonK x (by simpa [q₁, I] using hxI)
          (by simpa [transverse] using hxK)
        rw [h.1]
        simp
      · have hformula := hΦformula x (Or.inr (by simpa [q₁, I] using hxI))
        rw [hformula.2]
        ring
  have hrightPoint (x : Phase d) :
      (-Q x) * ρ x * Φ x = -(Q x * ρ x * ψ (q₁ x)) := by
    by_cases hxK : transverse x ∈ K
    · have hformula := hΦformula x (Or.inl (by simpa [transverse] using hxK))
      rw [hformula.1]
      ring
    · by_cases hxI : q₁ x ∈ I
      · have h := hcommonK x (by simpa [q₁, I] using hxI)
          (by simpa [transverse] using hxK)
        rw [h.2]
        simp
      · have hformula := hΦformula x (Or.inr (by simpa [q₁, I] using hxI))
        rw [hformula.1]
        ring
  have hDmeas : MeasurableSet D := hDopen.measurableSet
  have hρmeas : Measurable (fun x : Phase d => ENNReal.ofReal (ρ x)) :=
    ENNReal.measurable_ofReal.comp hρcont.measurable
  have hρtop : ∀ᵐ x ∂(volume.restrict D), ENNReal.ofReal (ρ x) < ⊤ := by
    filter_upwards [] with x
    exact ENNReal.ofReal_lt_top
  have hgibbs : GKEK.gibbs U ε =
      volume.withDensity (fun x => ENNReal.ofReal (ρ x)) := rfl
  have hweightedLeft :
      GKEK.GibbsWeightedPhaseTestPairing .forward D U γ ε u Φ =
        ∫ x in D, (u x * p₁ x * deriv ψ (q₁ x)) * ρ x ∂volume := by
    unfold GKEK.GibbsWeightedPhaseTestPairing
    calc
      (∫ x in D, u x *
          (-GKEK.gibbsAdjointTestOperator .forward U γ ε (fun z => Φ z.2) (0, x))
          ∂GKEK.gibbs U ε) =
        ∫ x in D, u x * p₁ x * deriv ψ (q₁ x) ∂GKEK.gibbs U ε := by
          apply integral_congr_ae
          filter_upwards [] with x
          exact hleftPoint x
      _ = ∫ x in D, (u x * p₁ x * deriv ψ (q₁ x)) * ρ x ∂volume := by
          rw [hgibbs]
          rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀
            hρmeas.aemeasurable hρtop _ hDmeas]
          apply integral_congr_ae
          filter_upwards [] with x
          rw [ENNReal.toReal_ofReal (le_of_lt (hρpos x)), smul_eq_mul]
          ring
  have hrightIntegral :
      (∫ x in D, (-Q x) * ρ x * Φ x ∂volume) =
        -(∫ x in D, S x * ψ (q₁ x) ∂volume) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [] with x
    simpa [S, mul_assoc] using hrightPoint x
  have htestEq := hweighted Φ hΦtest hΦD
  have hpairingEq :
      (∫ x in D, F x * deriv ψ (q₁ x) ∂volume) =
        GKEK.GibbsWeightedPhaseTestPairing .forward D U γ ε u Φ := by
    calc
      (∫ x in D, F x * deriv ψ (q₁ x) ∂volume) =
          ∫ x in D, (u x * p₁ x * deriv ψ (q₁ x)) * ρ x ∂volume := by
            apply integral_congr_ae
            filter_upwards [] with x
            dsimp [F, ρ]
            ring
      _ = GKEK.GibbsWeightedPhaseTestPairing .forward D U γ ε u Φ :=
          hweightedLeft.symm
  refine ⟨hIntLeft, hIntRight, ?_⟩
  calc
    (∫ x in D, F x * deriv ψ (q₁ x) ∂volume) =
        GKEK.GibbsWeightedPhaseTestPairing .forward D U γ ε u Φ := hpairingEq
    _ = ∫ x in D, (-Q x) * ρ x * Φ x ∂volume := htestEq
    _ = -(∫ x in D, S x * ψ (q₁ x) ∂volume) := hrightIntegral
end GKEK.Internal.Cusp

end
