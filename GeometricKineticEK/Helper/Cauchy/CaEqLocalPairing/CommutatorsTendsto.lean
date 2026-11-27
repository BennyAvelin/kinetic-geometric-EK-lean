/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceCommutator
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyStationaryPairing
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyTimeProductLocallyMemLp
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyUnitTimeProjection
public import GeometricKineticEK.Helper.Cauchy.CaEqLocalPairing.CommutatorLocallyMemLp

/-!
# Convergence of the stationary commutators
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Cauchy

/-- A step in the proof of equation (ca:eq:local-pairing); the two commutator errors vanish in local
`L²` in the stationary pairing argument. -/
theorem localPairing_commutators_tendsto {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U)
    (direction : KineticOperatorDirection) (γ : ℝ) (hγ : 0 < γ)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : ℕ → {s : ℝ // 0 < s}) (hδ : Tendsto (fun n => (δ n).1) atTop (𝓝 0))
    (u : Phase d → ℝ) (hu : LocallyMemLpOn volume Set.univ u)
    (K : Set (Phase d)) (hK : IsCompact K) :
    Tendsto (fun n => eLpNorm
      (fun x => commutator (fun z : ℝ × Phase d => u z.2)
        direction γ φ (δ n) 0 x) 2 (volume.restrict K)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm
      (fun x => forceCommutator U φ (δ n) (fun z => u z.2) 0 x) 2
        (volume.restrict K)) atTop (𝓝 0) := by
  let I : Set ℝ := Icc (0 : ℝ) 1
  let Kst : Set (ℝ × Phase d) := I ×ˢ K
  let Ω : Set (ℝ × Phase d) := Set.univ ×ˢ Set.univ
  let w : ℝ × Phase d → ℝ := fun z => u z.2
  let μT : Measure ℝ := volume.restrict I
  let μX : Measure (Phase d) := volume.restrict K
  have hUlip : LocallyLipschitzOn (GKEK.projQ (Set.univ : Set (Phase d))) U := by
    simpa [GKEK.projQ] using hLip.locallyLipschitzOn
  have hUΩ : LocallyLipschitzOn (GKEK.projQ (Prod.snd '' Ω)) U := by
    simpa [Ω, GKEK.projQ] using hUlip
  have huTime : LocallyMemLpOn (volume.prod volume) (Set.univ ×ˢ Set.univ) w := by
    have htime : LocallyMemLpOn volume (Set.univ ×ˢ Set.univ)
        (fun z : ℝ × Phase d => (1 : ℝ) • u z.2) :=
      (forceEnergyTimeProductLocallyMemLp (D := Set.univ) u (fun _ => (1 : ℝ))
        continuous_const ⟨0, by norm_num⟩).mp hu
    intro S hS hSΩ
    have htimeS := htime S hS hSΩ
    simpa only [w, one_smul, Measure.volume_eq_prod] using htimeS
  have hKst : IsCompact Kst := isCompact_Icc.prod hK
  have hKstΩ : Kst ⊆ Ω := by
    rintro ⟨t, x⟩ hx
    exact ⟨mem_univ t, mem_univ x⟩
  have hsmall := kineticForceCommutatorOn U φ hφ direction γ hγ Ω
    (isOpen_univ.prod isOpen_univ)
    hUΩ w huTime Kst hKst hKstΩ
  have hrestrict : μT.prod μX = volume.restrict Kst := by
    dsimp [μT, μX, Kst, I]
    rw [Measure.prod_restrict, Measure.volume_eq_prod]
  have hprojection : MeasurePreserving Prod.snd (μT.prod μX) μX := by
    rw [hrestrict, Measure.volume_eq_prod]
    exact forceEnergyUnitTimeProjection K hK.measurableSet
  have hzero : HasWeakMomentumGradientOn Set.univ
      (fun _ : Phase d => (0 : ℝ)) (fun _ => (0 : Pos d)) := by
    refine ⟨isOpen_univ, aestronglyMeasurable_const, ?_, ?_, ?_⟩
    · intro K₀ hK₀ hK₀U
      exact MemLp.zero
    · intro K₀ hK₀ hK₀U
      exact MemLp.zero
    · intro ψ hψ hψU i
      simp
  have hcommMem (n : ℕ) : MemLp
      (fun x => commutator (fun z : ℝ × Phase d => u z.2)
        direction γ φ (δ n) 0 x) 2 μX :=
    localPairing_commutatorLocallyMemLp direction γ φ hφ (δ n) u hu K hK
      (subset_univ K)
  have hforceMem (n : ℕ) : MemLp
      (fun x => forceCommutator U φ (δ n) (fun z => u z.2) 0 x) 2 μX := by
    have hpair := forceEnergyStationaryPairing U 1 (by norm_num) Set.univ isOpen_univ
      hUlip (fun _ : Phase d => (0 : ℝ)) contDiff_const K hK (by simp)
      φ hφ (δ n) (by intro x hx; exact subset_univ _)
      (fun _ : Phase d => (0 : ℝ)) (fun _ => (0 : Pos d)) u hzero hu
    exact hpair.2.1
  constructor
  · apply tendsto_order.2
    constructor
    · intro a ha
      exact False.elim (not_lt_of_ge bot_le ha)
    · intro a ha
      let η : ℝ≥0∞ := min a 1
      have hη : 0 < η := lt_min ha (by norm_num)
      obtain ⟨δ₀, hδ₀, hδsmall⟩ := hsmall η hη
      have hδevent : ∀ᶠ n in atTop, (δ n).1 < δ₀ :=
        hδ.eventually (Iio_mem_nhds hδ₀)
      filter_upwards [hδevent] with n hn
      have hdata := hδsmall (δ n) hn
      let f : Phase d → ℝ := fun x =>
        commutator (fun z : ℝ × Phase d => u z.2) direction γ φ (δ n) 0 x
      have hfAEM : AEStronglyMeasurable f μX := (hcommMem n).aestronglyMeasurable
      have hnorm : eLpNorm (fun z : ℝ × Phase d => f z.2) 2 (μT.prod μX) =
          eLpNorm f 2 μX := eLpNorm_comp_measurePreserving hfAEM hprojection
      have hbound : eLpNorm (fun z : ℝ × Phase d => f z.2) 2 (μT.prod μX) < η := by
        rw [hrestrict]
        simpa [Kst, f, w, commutator] using hdata.2.1
      have hsmall' : eLpNorm f 2 μX < η := by
        rw [← hnorm]
        exact hbound
      exact lt_of_lt_of_le hsmall' (min_le_left a 1)
  · apply tendsto_order.2
    constructor
    · intro a ha
      exact False.elim (not_lt_of_ge bot_le ha)
    · intro a ha
      let η : ℝ≥0∞ := min a 1
      have hη : 0 < η := lt_min ha (by norm_num)
      obtain ⟨δ₀, hδ₀, hδsmall⟩ := hsmall η hη
      have hδevent : ∀ᶠ n in atTop, (δ n).1 < δ₀ :=
        hδ.eventually (Iio_mem_nhds hδ₀)
      filter_upwards [hδevent] with n hn
      have hdata := hδsmall (δ n) hn
      let f : Phase d → Pos d := fun x =>
        forceCommutator U φ (δ n) (fun z => u z.2) 0 x
      have hfAEM : AEStronglyMeasurable f μX := (hforceMem n).aestronglyMeasurable
      have hnorm : eLpNorm (fun z : ℝ × Phase d => f z.2) 2 (μT.prod μX) =
          eLpNorm f 2 μX := eLpNorm_comp_measurePreserving hfAEM hprojection
      have hbound : eLpNorm (fun z : ℝ × Phase d => f z.2) 2 (μT.prod μX) < η := by
        rw [hrestrict]
        simpa [Kst, f, w, forceCommutator, spacetimePhaseMollify, phaseMollify]
          using hdata.2.2
      have hsmall' : eLpNorm f 2 μX < η := by
        rw [← hnorm]
        exact hbound
      exact lt_of_lt_of_le hsmall' (min_le_left a 1)

end GKEK.Internal.Cauchy
