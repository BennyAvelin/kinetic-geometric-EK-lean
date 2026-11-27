/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyTimeProductLocallyMemLp
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyTimeProductWeakMomentum
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyWeakMomentumLines
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergySliceWeakDerivative
public import GeometricKineticEK.Frozen.Defs.gradP

/-!
# Weak momentum derivatives from smooth phase slices
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace GKEK.Internal.Cauchy

variable {d : ℕ}

private theorem localPairingGradPComponent
    (ψ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) (i : Fin d) :
    GKEK.gradP ψ z i = GKEK.spacetimeMomentumPartial ψ i z := by
  unfold GKEK.gradP GKEK.spacetimeMomentumPartial
  change (gradient (fun p : Pos d => ψ (z.1, Phase.mk z.2.q p)) z.2.p) i = _
  calc
    (gradient (fun p : Pos d => ψ (z.1, Phase.mk z.2.q p)) z.2.p) i =
        inner ℝ (gradient (fun p : Pos d => ψ (z.1, Phase.mk z.2.q p)) z.2.p)
          (EuclideanSpace.single i 1) := by
            rw [EuclideanSpace.inner_single_right]
            simp
    _ = fderiv ℝ (fun p : Pos d => ψ (z.1, Phase.mk z.2.q p)) z.2.p
          (EuclideanSpace.single i 1) := inner_gradient_left

private theorem localPairingGradCoordLocallyMemLp
    (A : Phase d → Pos d)
    (hA : LocallyMemLpOn volume Set.univ A) (i : Fin d) :
    LocallyMemLpOn volume Set.univ (fun x => A x i) := by
  intro K hK hKsub
  let evi : Pos d →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  have hcoord := (hA K hK hKsub).continuousLinearMap_comp evi
  simpa [evi, EuclideanSpace.proj, PiLp.proj_apply] using hcoord

/-- A step in the proof of equation (ca:eq:local-pairing); smooth momentum slices give the
phase-space weak momentum identity needed in the localized pairing argument. The proof lifts the
function and its momentum derivative to constant spacetime slices, applies the slice weak-derivative
theorem, and transfers the result back. -/
theorem localPairing_weakMomentum_of_smoothSlices
    (a : Phase d → ℝ)
    (ha : LocallyMemLpOn volume Set.univ a)
    (hgrad : LocallyMemLpOn volume Set.univ
      (fun x => GKEK.gradP (fun z => a z.2) (0, x)))
    (hsmooth : ∀ x : Phase d,
      DifferentiableAt ℝ (fun p : Pos d => a (Phase.mk x.q p)) x.p) :
    ∀ ψ : Phase d → ℝ, IsPhaseTest ψ → ∀ i : Fin d,
      (∫ x, a x * phaseMomentumPartial ψ i x ∂volume) =
        -(∫ x, GKEK.gradP (fun z => a z.2) (0, x) i * ψ x ∂volume) := by
  let A : Phase d → Pos d := fun x => GKEK.gradP (fun z => a z.2) (0, x)
  let f : ℝ × Phase d → ℝ := fun z => a z.2
  let F : ℝ × Phase d → Pos d := fun z => A z.2
  have htimeA : LocallyMemLpOn volume Set.univ (fun z : ℝ × Phase d => a z.2) := by
    have h := (forceEnergyTimeProductLocallyMemLp (D := Set.univ) a
      (fun _ => (1 : ℝ)) continuous_const ⟨0, by norm_num⟩).mp ha
    simpa [smul_eq_mul] using h
  have htimeG : LocallyMemLpOn volume Set.univ (fun z : ℝ × Phase d => A z.2) := by
    have h := (forceEnergyTimeProductLocallyMemLp (D := Set.univ) A
      (fun _ => (1 : ℝ)) continuous_const ⟨0, by norm_num⟩).mp (by
        simpa [A] using hgrad)
    simpa using h
  have htimePartial (i : Fin d) :
      LocallyMemLpOn volume Set.univ
        (fun z : ℝ × Phase d => GKEK.spacetimeMomentumPartial f i z) := by
    have hcoordPhase := localPairingGradCoordLocallyMemLp A
      (by simpa [A] using hgrad) i
    have hcoord := (forceEnergyTimeProductLocallyMemLp (D := Set.univ)
      (fun x => A x i) (fun _ => (1 : ℝ)) continuous_const
      ⟨0, by norm_num⟩).mp hcoordPhase
    have hEq : (fun z : ℝ × Phase d => GKEK.spacetimeMomentumPartial f i z) =
        (fun z => A z.2 i) := by
      funext z
      change GKEK.spacetimeMomentumPartial (fun z => a z.2) i z = A z.2 i
      rw [← localPairingGradPComponent (fun z => a z.2) z i]
      rfl
    simpa [hEq] using hcoord
  have hline (i : Fin d) :
      TauCeti.HasWeakLineDerivOn volume ⟨Set.univ, isOpen_univ⟩ f
        (fun z => F z i)
        (0, Phase.mk 0 (EuclideanSpace.single i 1)) := by
    have hsmoothAE : ∀ᵐ t ∂volume, ∀ x : Phase d, (t, x) ∈ (Set.univ : Set
        (ℝ × Phase d)) →
          DifferentiableAt ℝ (fun p : Pos d => f (t, Phase.mk x.q p)) x.p := by
      filter_upwards with t
      intro x _
      simpa [f] using hsmooth x
    have hlineRaw := forceEnergySliceWeakDerivative Set.univ isOpen_univ f i htimeA
      (htimePartial i) hsmoothAE
    have hcoeff (z : ℝ × Phase d) :
        GKEK.spacetimeMomentumPartial f i z = F z i := by
      simpa [f, F, A, GKEK.gradP, GKEK.spacetimeMomentumPartial] using localPairingGradPComponent
        (fun z => a z.2) z i |>.symm
    exact hlineRaw.congr_ae_deriv (ae_of_all _ hcoeff)
  have htimeWeak : HasWeakMomentumGradientSpacetimeOn Set.univ f F := by
    apply (forceEnergyWeakMomentumLines Set.univ isOpen_univ f F htimeA htimeG).2
    exact hline
  have hphaseWeak : HasWeakMomentumGradientOn Set.univ a A := by
    apply (forceEnergyTimeProductWeakMomentum Set.univ a A (fun _ => (1 : ℝ))
      continuous_const ⟨0, by norm_num⟩).2
    simpa [f, F, smul_eq_mul] using htimeWeak
  intro ψ hψ i
  have hid := hphaseWeak.2.2.2.2 ψ hψ (by intro x hx; trivial) i
  simpa [A, Measure.restrict_univ] using hid

end GKEK.Internal.Cauchy

end
