/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.Defs

/-! # Derivative data for the kinetic Cauchy--Schwarz profile -/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Topology ContDiff

namespace GKEK.Internal.Diffusive

/-- A step in the proof of equation (cp:eq:kinetic-cs-norm). The truncated profile is continuous,
and its normalized tail integral has the stated derivative throughout the open bridge interval. -/
theorem kineticCsNormDerivativeData
    (theta : KineticProfileCutoff) (g : ℝ → ℝ) (delta : ℝ → ℝ) (I : Set ℝ)
    (sMinus sPlus ε : ℝ) (hI : I = Set.Ioo sMinus sPlus) (_hε : 0 < ε)
    (hδ : 0 < delta ε) (hg : ConvexOn ℝ Set.univ g) (hgn : ∀ s, 0 ≤ g s)
    (_hL : 0 < (kineticCsProfileTerms theta g delta I sMinus sPlus ε).2.1) :
    let profiles := kineticCsProfileTerms theta g delta I sMinus sPlus ε
    let psi := profiles.1
    let L := profiles.2.1
    let fLong := profiles.2.2
    Continuous psi ∧
      ∀ s ∈ I, HasDerivAt fLong (-(psi s * Real.exp (-g s / ε)) / L) s := by
  let profiles := kineticCsProfileTerms theta g delta I sMinus sPlus ε
  let psi := profiles.1
  let L := profiles.2.1
  let fLong := profiles.2.2
  change Continuous psi ∧
    ∀ s ∈ I, HasDerivAt fLong (-(psi s * Real.exp (-g s / ε)) / L) s
  constructor
  · change Continuous (fun s => theta.toFun (g s / delta ε))
    have hgcont : Continuous g := continuousOn_univ.mp (hg.continuousOn isOpen_univ)
    have hargcont : Continuous (fun s : ℝ => g s / delta ε) := hgcont.div_const _
    have hargnonneg : ∀ s, g s / delta ε ∈ Ici (0 : ℝ) := by
      intro s
      exact mem_Ici.mpr (div_nonneg (hgn s) hδ.le)
    have hthetaCont : ContinuousOn theta.toFun (Ici (0 : ℝ)) := theta.smooth.continuousOn
    exact continuousOn_univ.mp
      (hthetaCont.comp hargcont.continuousOn fun s _ => hargnonneg s)
  · intro s hs
    let k : ℝ → ℝ := fun t => theta.toFun (g t / delta ε) * Real.exp (-g t / ε)
    have hgcont : Continuous g := continuousOn_univ.mp (hg.continuousOn isOpen_univ)
    have hargcont : Continuous (fun t : ℝ => g t / delta ε) := hgcont.div_const _
    have hargnonneg : ∀ t, g t / delta ε ∈ Ici (0 : ℝ) := by
      intro t
      exact mem_Ici.mpr (div_nonneg (hgn t) hδ.le)
    have hthetaComp : Continuous (fun t : ℝ => theta.toFun (g t / delta ε)) :=
      continuousOn_univ.mp
        (theta.smooth.continuousOn.comp hargcont.continuousOn
          fun t _ => hargnonneg t)
    have hkcont : Continuous k := hthetaComp.mul (by fun_prop)
    have hint : IntervalIntegrable k volume s sPlus := hkcont.intervalIntegrable _ _
    have hprimitive : HasDerivAt
        (fun u : ℝ => (∫ t in u..sPlus, k t) / L) (-k s / L) s := by
      exact (intervalIntegral.integral_hasDerivAt_left hint
        (hkcont.stronglyMeasurableAtFilter volume (𝓝 s)) hkcont.continuousAt).div_const L
    have hIopen : IsOpen I := by rw [hI]; exact isOpen_Ioo
    have hsI : s ∈ Set.Ioo sMinus sPlus := by simpa [hI] using hs
    have hsnhds : I ∈ 𝓝 s := hIopen.mem_nhds (by simpa [hI] using hsI)
    have heq : fLong =ᶠ[𝓝 s] (fun u => (∫ t in u..sPlus, k t) / L) := by
      filter_upwards [hsnhds] with u hu
      simp [fLong, profiles, kineticCsProfileTerms, L, k, hu]
    have hderiv := hprimitive.congr_of_eventuallyEq heq
    simpa [k, psi, profiles, kineticCsProfileTerms, L] using hderiv

end GKEK.Internal.Diffusive
