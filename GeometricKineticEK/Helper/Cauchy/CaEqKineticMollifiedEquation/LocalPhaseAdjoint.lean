/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyCutoff.SmoothLebesguePairing
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquationLocalPhaseAdjoint.PotentialExtension
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquationLocalPhaseAdjoint.PhaseOperatorTransfer
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquationLocalPhaseAdjoint.TestPairingTransfer
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Local phase adjoint identity
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Laplacian

namespace GKEK.Internal.Cauchy

/-- A step in the proof of equation (ca:eq:kinetic-mollified-equation); the local ordinary phase
pairing is the negative Lebesgue pairing with the selected kinetic operator. -/
theorem phaseLebesgueAdjoint_pairing_of_contDiffOn {d : ℕ} (U : Pos d → ℝ)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (direction : GKEK.KineticOperatorDirection) (D : Set (Phase d)) (hD : IsOpen D)
    (hLip : LocallyLipschitzOn (GKEK.projQ D) U) (g : Phase d → ℝ)
    (hg : ContDiffOn ℝ ∞ g D) (a : Phase d → ℝ) (ha : GKEK.IsPhaseTest a)
    (haD : tsupport a ⊆ D) :
    GKEK.OrdinaryPhaseTestPairing direction D U γ ε g a =
      -(∫ x, a x * (if direction = .forward then
        GKEK.generator U γ ε (fun z => g z.2) (0, x)
      else GKEK.adjOp U γ ε (fun z => g z.2) (0, x)) ∂volume) := by
  classical
  let K : Set (Phase d) := tsupport a
  have hKcompact : IsCompact K := by simpa [K] using ha.2.isCompact
  have hKD : K ⊆ D := haD
  obtain ⟨G, hGsmooth, hGcompact, _, hGlocal⟩ :=
    hg.exists_contDiff_eventuallyEq_on_isCompact hKcompact hD hKD
  have hGtest : GKEK.IsPhaseTest G := ⟨hGsmooth, hGcompact⟩
  obtain ⟨V, hVLip, hUV⟩ :=
    exists_locallyLipschitz_eventuallyEq_on_phaseCompact U D K hD hKcompact hKD hLip
  have hGtop : MemLp G ⊤ volume :=
    hGsmooth.continuous.memLp_of_hasCompactSupport hGcompact
  have haL2 : MemLp a 2 volume := ha.1.continuous.memLp_of_hasCompactSupport ha.2
  let A : Phase d → ℝ := fun x => if direction = .forward then
    GKEK.generator V γ ε (fun z => G z.2) (0, x)
    else GKEK.adjOp V γ ε (fun z => G z.2) (0, x)
  have hSmooth := kineticCauchySmoothLebesguePairing V γ ε hγ hε hVLip G a
    hGtest ha direction
  rcases hSmooth with ⟨hAmem, hBint, _, hPair⟩
  have hOperatorTransfer := phaseOperator_integral_mul_congr_of_eventuallyEq
    U V hVLip γ ε hγ hε direction g G a (hGsmooth.of_le (by norm_num)) haL2
    hGlocal.2 hUV hAmem
  have hgG : Set.EqOn g G (tsupport a) := by
    intro x hx
    exact ((hGlocal.2 x hx).eq_of_nhds).symm
  have hPairingTransfer := ordinaryPhaseTestPairing_eq_neg_integral_of_eqOn
    U V hVLip γ ε hγ hε direction D g G a hGtop ha haD hgG hUV hBint
  let A₀ : Phase d → ℝ := fun x => if direction = .forward then
    GKEK.generator U γ ε (fun z => g z.2) (0, x)
    else GKEK.adjOp U γ ε (fun z => g z.2) (0, x)
  have hCombined :
      (∫ x, G x * GKEK.phaseLebesgueAdjointFor direction V γ ε a x ∂volume) =
        ∫ x, a x * A₀ x ∂volume := by
    calc
      _ = ∫ x, A x * a x ∂volume := hPair.symm
      _ = ∫ x, a x * A₀ x ∂volume := by
        simpa only [A, A₀] using hOperatorTransfer.2
  calc
    GKEK.OrdinaryPhaseTestPairing direction D U γ ε g a =
        -(∫ x, G x * GKEK.phaseLebesgueAdjointFor direction V γ ε a x ∂volume) :=
      hPairingTransfer.2
    _ = -(∫ x, a x * A₀ x ∂volume) := congrArg Neg.neg hCombined
    _ = -(∫ x, a x * (if direction = .forward then
        GKEK.generator U γ ε (fun z => g z.2) (0, x)
      else GKEK.adjOp U γ ε (fun z => g z.2) (0, x)) ∂volume) := by
        rfl

end GKEK.Internal.Cauchy

end
