/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.CaEqPdeLiftingSelection.SmoothStationary
public import GeometricKineticEK.Helper.Capacity.CaEqPdeLiftingSelection.CauchySub
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolution

/-! # Recombine the stationary and split-source Cauchy strips -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Capacity

/-- A step in the proof of equation (ca:eq:pde-lifting-selection): recombine the stationary lifting
with its positive and negative source evolutions into the finite-strip solution having initial data
`f` and source `a`. -/
theorem pde_lifting_recombined_strip {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (hd : 1 ≤ d)
    (U : GKEK.Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U)
    (f a κ : GKEK.Phase d → ℝ) (hf : IsPhaseTest f)
    (haκ : a =ᵐ[volume] (fun x => κ x * f x))
    (wPlus wMinus : ℝ → GKEK.Phase d → ℝ) :
    let L : GKEK.Phase d → ℝ := fun x =>
      if direction = .forward then GKEK.generator U γ ε (fun z => f z.2) (0, x)
      else GKEK.adjOp U γ ε (fun z => f z.2) (0, x)
    IsKineticCauchySolution direction U γ ε T (fun _ => 0)
      (fun z => max (L z.2) 0) κ wPlus →
    IsKineticCauchySolution direction U γ ε T (fun _ => 0)
      (fun z => max (-(L z.2)) 0) κ wMinus →
    IsKineticCauchySolution direction U γ ε T f (fun z => a z.2) κ
      (fun t x => f x + wPlus t x - wMinus t x) := by
  classical
  let L : GKEK.Phase d → ℝ := fun x =>
    if direction = .forward then GKEK.generator U γ ε (fun z => f z.2) (0, x)
    else GKEK.adjOp U γ ε (fun z => f z.2) (0, x)
  dsimp only
  intro hPlus hMinus
  obtain ⟨hT, hPlusData⟩ := hPlus.data
  rcases hPlusData with ⟨_, _, hκBound, hκNonneg⟩
  have hκVol : MemLp κ ⊤ volume := by
    simpa [EssentiallyBoundedOn] using hκBound
  have hStationary := pde_lifting_smooth_stationary direction U γ ε hγ hε hUlip f hf
  rcases hStationary with ⟨hfBound, hLBound, hWeakStationary⟩
  have hfVol : MemLp f ⊤ volume := by
    simpa [EssentiallyBoundedOn] using hfBound
  have hLVol : MemLp L ⊤ volume := by
    simpa [EssentiallyBoundedOn] using hLBound
  have haVol : MemLp a ⊤ volume := by
    apply (memLp_congr_ae haκ).2
    exact hκVol.mul hfVol
  have hglambdaAE : (fun x => a x - L x) =ᵐ[volume] (a - L) := by
    filter_upwards [] with x
    rfl
  have hgVol : MemLp (fun x => a x - L x) ⊤ volume :=
    (memLp_congr_ae hglambdaAE).2 (haVol.sub hLVol)
  have hgBound : EssentiallyBoundedOn volume Set.univ (fun x => a x - L x) := by
    simpa [EssentiallyBoundedOn] using hgVol
  have hSourceAE : (fun x => (a x - L x) - κ x * f x) =ᵐ[volume]
      (fun x => -L x) := by
    filter_upwards [haκ] with x hx
    rw [hx]
    ring
  have hSourceAEUniv : (fun x => (a x - L x) - κ x * f x) =ᵐ[volume.restrict Set.univ]
      (fun x => -L x) := by
    simpa only [Measure.restrict_univ] using hSourceAE
  have hSourceLoc : LocallyIntegrableOn
      (fun x => (a x - L x) - κ x * f x) Set.univ volume :=
    LocallyIntegrableOn.congr hSourceAEUniv.symm hWeakStationary.2.2.1
  have hWeakRecombined : WeakNegativeGeneratorEquationOn direction Set.univ U γ ε f
      (fun x => (a x - L x) - κ x * f x) := by
    refine ⟨hWeakStationary.1, hWeakStationary.2.1, hSourceLoc, ?_⟩
    intro ψ hψ hψsupport
    have hIntegrandAE :
        (fun x => ((a x - L x) - κ x * f x) * ψ x) =ᵐ[volume.restrict Set.univ]
          (fun x => (-L x) * ψ x) := by
      filter_upwards [hSourceAEUniv] with x hx
      simp [hx]
    calc
      ∫ x in Set.univ, f x * (-phaseLebesgueAdjointFor direction U γ ε ψ x) ∂volume =
          ∫ x in Set.univ, (-L x) * ψ x ∂volume :=
        hWeakStationary.2.2.2 ψ hψ hψsupport
      _ = ∫ x in Set.univ, ((a x - L x) - κ x * f x) * ψ x ∂volume :=
        (integral_congr_ae hIntegrandAE).symm
  have hStationaryCauchy :=
    (GKEK.Internal.Cauchy.pdeKineticEvolution hd U γ ε hγ hε hUlip).2.1
      direction f κ (fun x => a x - L x) hfBound hκBound hκNonneg hgBound
      hWeakRecombined T hT hU0 hConf
  have hSplitDifference := pde_lifting_cauchy_sub direction U γ ε T hγ hε
      hUlip hU0 (fun _ => 0) (fun _ => 0)
      (fun z => max (-(L z.2)) 0) (fun z => max (L z.2) 0) κ wMinus wPlus
      hMinus hPlus
  have hSplitSource :
      (fun z : ℝ × GKEK.Phase d => max (-(L z.2)) 0 - max (L z.2) 0) =
        (fun z => -L z.2) := by
    funext z
    simpa using max_zero_sub_max_neg_zero_eq_self (-(L z.2))
  have hSplitDifference' : IsKineticCauchySolution direction U γ ε T
      (fun _ => 0) (fun z => max (-(L z.2)) 0 - max (L z.2) 0) κ
      (fun t x => wMinus t x - wPlus t x) := by
    simpa using hSplitDifference
  have hRecombined := pde_lifting_cauchy_sub direction U γ ε T hγ hε
      hUlip hU0 f (fun _ => 0)
      (fun z => a z.2 - L z.2)
      (fun z => max (-(L z.2)) 0 - max (L z.2) 0)
      κ (fun _ x => f x) (fun t x => wMinus t x - wPlus t x)
      hStationaryCauchy hSplitDifference'
  have hInitialEq : (fun x => f x - (fun _ => (0 : ℝ)) x) = f := by
    funext x
    simp
  have hSourceEq :
      (fun z : ℝ × GKEK.Phase d => (a z.2 - L z.2) -
        (max (-(L z.2)) 0 - max (L z.2) 0)) = (fun z => a z.2) := by
    funext z
    rw [congrFun hSplitSource z]
    ring
  have hValueEq : (fun t x => (fun _ x => f x) t x -
      (fun t x => wMinus t x - wPlus t x) t x) =
      (fun t x => f x + wPlus t x - wMinus t x) := by
    funext t x
    ring
  simpa only [hInitialEq, hSourceEq, hValueEq] using hRecombined

end GKEK.Internal.Capacity

end
