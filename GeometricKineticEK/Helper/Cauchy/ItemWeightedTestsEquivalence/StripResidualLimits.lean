/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.ParabolicPairingLimits
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.StripLocalIntegrability
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.StripFubini
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.StripBulkLimits
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.InitialTraceLimits

/-!
# Residual limits on finite strips
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology

namespace GKEK.Internal.Cauchy

/-- A step in the proof of item (item:weighted-tests-equivalence): fixed smooth approximants give
both finite-strip residual limits. -/
theorem weightedTestsEquivalenceStripResidualLimits {d : ℕ}
    (U : Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (direction : KineticOperatorDirection)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ)
    (hf : LocallyIntegrableOn f Set.univ (gibbs U ε))
    (hg : LocallyIntegrableOn g (Icc 0 T ×ˢ Set.univ)
      (volume.prod (gibbs U ε)))
    (hκu : LocallyIntegrableOn (fun z => κ z.2 * u z.1 z.2)
      (Icc 0 T ×ˢ Set.univ) (volume.prod (gibbs U ε)))
    (hu : LocallyIntegrableOn (Function.uncurry u) (Icc 0 T ×ˢ Set.univ)
      (volume.prod (gibbs U ε)))
    (ψ : ℝ × Phase d → ℝ) (hψ : IsFiniteStripCauchyTest T ψ) :
    let W := fun η : ℝ × Phase d → ℝ =>
      (∫ t in Ioo 0 T, ∫ x, u t x *
        (-dT η (t,x) - gibbsAdjointTestOperator direction U γ ε η (t,x) +
          κ x * η (t,x)) ∂(gibbs U ε) ∂volume) -
        ((∫ t in Ioo 0 T, ∫ x, g (t,x) * η (t,x)
            ∂(gibbs U ε) ∂volume) +
          ∫ x, f x * η (0,x) ∂(gibbs U ε))
    let O := fun η : ℝ × Phase d → ℝ =>
      (∫ t in Ioo 0 T, ∫ x, u t x *
        (-dT η (t,x) - spacetimeLebesgueAdjointFor direction U γ ε η (t,x) +
          κ x * η (t,x)) ∂volume ∂volume) -
        ((∫ t in Ioo 0 T, ∫ x, g (t,x) * η (t,x) ∂volume ∂volume) +
          ∫ x, f x * η (0,x) ∂volume)
    ∃ (vPlus vMinus : ℕ → ℝ × Phase d → ℝ),
      (∀ j, IsFiniteStripCauchyTest T (vPlus j) ∧
        IsFiniteStripCauchyTest T (vMinus j)) ∧
      Tendsto (fun j => W (vPlus j)) atTop (𝓝 (O ψ)) ∧
      Tendsto (fun j => O (vMinus j)) atTop (𝓝 (W ψ)) := by
  classical
  let W : (ℝ × Phase d → ℝ) → ℝ := fun η =>
    (∫ t in Ioo 0 T, ∫ x, u t x *
      (-dT η (t,x) - gibbsAdjointTestOperator direction U γ ε η (t,x) +
        κ x * η (t,x)) ∂(gibbs U ε) ∂volume) -
      ((∫ t in Ioo 0 T, ∫ x, g (t,x) * η (t,x)
          ∂(gibbs U ε) ∂volume) +
        ∫ x, f x * η (0,x) ∂(gibbs U ε))
  let O : (ℝ × Phase d → ℝ) → ℝ := fun η =>
    (∫ t in Ioo 0 T, ∫ x, u t x *
      (-dT η (t,x) - spacetimeLebesgueAdjointFor direction U γ ε η (t,x) +
        κ x * η (t,x)) ∂volume ∂volume) -
      ((∫ t in Ioo 0 T, ∫ x, g (t,x) * η (t,x) ∂volume ∂volume) +
        ∫ x, f x * η (0,x) ∂volume)
  change ∃ (vPlus vMinus : ℕ → ℝ × Phase d → ℝ),
    (∀ j, IsFiniteStripCauchyTest T (vPlus j) ∧
      IsFiniteStripCauchyTest T (vMinus j)) ∧
    Tendsto (fun j => W (vPlus j)) atTop (𝓝 (O ψ)) ∧
    Tendsto (fun j => O (vMinus j)) atTop (𝓝 (W ψ))
  let A : Set (ℝ × Phase d) := Ioo 0 T ×ˢ (Set.univ : Set (Phase d))
  let μG : Measure (ℝ × Phase d) := volume.prod (gibbs U ε)
  let μV : Measure (ℝ × Phase d) := volume.prod volume
  let Wp := fun η : ℝ × Phase d → ℝ =>
    GibbsWeightedParabolicTestPairing direction A U γ ε (Function.uncurry u) η +
      (∫ z in A, (κ z.2 * u z.1 z.2) * η z ∂μG) -
      ((∫ z in A, g z * η z ∂μG) + ∫ x, f x * η (0,x) ∂(gibbs U ε))
  let Op := fun η : ℝ × Phase d → ℝ =>
    OrdinaryParabolicTestPairing direction A U γ ε (Function.uncurry u) η +
      (∫ z in A, (κ z.2 * u z.1 z.2) * η z ∂μV) -
      ((∫ z in A, g z * η z ∂μV) + ∫ x, f x * η (0,x) ∂volume)
  have hψsmooth : IsSmoothCompactTimePhaseTest ψ := hψ.1
  have hLipAll : LocallyLipschitzOn (Set.univ : Set (Pos d)) U := by
    simpa [LocallyLipschitzOn, LocallyLipschitz] using hLip
  have hLipD : LocallyLipschitzOn
      (Phase.q '' Prod.snd '' (Set.univ : Set (ℝ × Phase d))) U :=
    hLipAll.mono (Set.subset_univ _)
  obtain ⟨vPlus, vMinus, happ, huniformPlus, huniformMinus, hpair⟩ :=
    weightedTestsEquivalenceParabolicPairingLimits U γ ε hγ hε Set.univ isOpen_univ
      hLipD direction ψ hψsmooth (Set.subset_univ _)
  have hplusSmooth (j : ℕ) : IsSmoothCompactTimePhaseTest (vPlus j) := (happ j).1
  have hminusSmooth (j : ℕ) : IsSmoothCompactTimePhaseTest (vMinus j) := (happ j).2.1
  have hplusSupport (j : ℕ) : tsupport (vPlus j) ⊆ tsupport ψ := (happ j).2.2.1
  have hminusSupport (j : ℕ) : tsupport (vMinus j) ⊆ tsupport ψ := (happ j).2.2.2.1
  have hcontinuous (j : ℕ) : Continuous (vPlus j) ∧ Continuous (vMinus j) :=
    ⟨(hplusSmooth j).1.continuous, (hminusSmooth j).1.continuous⟩
  have hfamilySupport (j : ℕ) :
      tsupport (vPlus j) ⊆ tsupport ψ ∧ tsupport (vMinus j) ⊆ tsupport ψ :=
    ⟨hplusSupport j, hminusSupport j⟩
  have hfinitePlus (j : ℕ) : IsFiniteStripCauchyTest T (vPlus j) := by
    refine ⟨hplusSmooth j, ?_⟩
    exact Disjoint.mono_left (hplusSupport j) hψ.2
  have hfiniteMinus (j : ℕ) : IsFiniteStripCauchyTest T (vMinus j) := by
    refine ⟨hminusSmooth j, ?_⟩
    exact Disjoint.mono_left (hminusSupport j) hψ.2
  have hlocalU := weightedTestsEquivalenceStripLocalIntegrability U ε T hε hLip
    (Function.uncurry u) hu (tsupport ψ) hψsmooth.2
  have hpairLimits := hpair A (measurableSet_Ioo.prod (by simp)) (Set.subset_univ _)
    (Function.uncurry u) hlocalU.2
  have hbulkG := weightedTestsEquivalenceStripBulkTestLimits U ε T hε hLip g hg
    ψ hψsmooth vPlus vMinus hcontinuous hfamilySupport huniformPlus huniformMinus
  have hbulkK := weightedTestsEquivalenceStripBulkTestLimits U ε T hε hLip
    (fun z => κ z.2 * u z.1 z.2) hκu ψ hψsmooth vPlus vMinus hcontinuous
    hfamilySupport huniformPlus huniformMinus
  have htrace := weightedTestsEquivalenceInitialTraceTestLimits U ε hε hLip f hf
    ψ hψsmooth vPlus vMinus hcontinuous hfamilySupport huniformPlus huniformMinus
  have hdecomp (η : ℝ × Phase d → ℝ) (hη : IsSmoothCompactTimePhaseTest η) :
      W η = Wp η ∧ O η = Op η := by
    simpa [A, μG, μV, Wp, Op] using
      weightedTestsEquivalenceStripResidualDecomposition U γ ε T hγ hε hT hLip
        direction f g κ u hf hg hκu hu η hη
  have hdecompψ := hdecomp ψ hψsmooth
  have hdecompPlus (j : ℕ) := hdecomp (vPlus j) (hplusSmooth j)
  have hdecompMinus (j : ℕ) := hdecomp (vMinus j) (hminusSmooth j)
  have hplusResidual : Tendsto (fun j => Wp (vPlus j)) atTop (𝓝 (Op ψ)) := by
    have hmain := hpairLimits.1.add hbulkK.1
    have hdata := hbulkG.1.add htrace.1
    have hres := hmain.sub hdata
    simpa [Wp, Op, A, μG, μV] using hres
  have hminusResidual : Tendsto (fun j => Op (vMinus j)) atTop (𝓝 (Wp ψ)) := by
    have hmain := hpairLimits.2.add hbulkK.2
    have hdata := hbulkG.2.add htrace.2
    have hres := hmain.sub hdata
    simpa [Wp, Op, A, μG, μV] using hres
  have hplusLimit : Tendsto (fun j => W (vPlus j)) atTop (𝓝 (O ψ)) := by
    have hcongr := hplusResidual.congr' (Filter.Eventually.of_forall fun j =>
      (hdecompPlus j).1.symm)
    simpa only [← hdecompψ.2] using hcongr
  have hminusLimit : Tendsto (fun j => O (vMinus j)) atTop (𝓝 (W ψ)) := by
    have hcongr := hminusResidual.congr' (Filter.Eventually.of_forall fun j =>
      (hdecompMinus j).2.symm)
    simpa only [← hdecompψ.1] using hcongr
  exact ⟨vPlus, vMinus, fun j => ⟨hfinitePlus j, hfiniteMinus j⟩,
    hplusLimit, hminusLimit⟩

end GKEK.Internal.Cauchy

end
