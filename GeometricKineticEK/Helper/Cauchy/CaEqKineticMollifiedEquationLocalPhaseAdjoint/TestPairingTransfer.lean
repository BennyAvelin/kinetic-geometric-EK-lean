/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquationLocalPhaseAdjointTestPairingTransfer.ProductEquality

/-!
# Transfer of ordinary phase test pairings
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace GKEK.Internal.Cauchy

/-- A step in the proof of equation (ca:eq:kinetic-mollified-equation); the ordinary phase pairing
transfers to the extended potential and test representative. -/
theorem ordinaryPhaseTestPairing_eq_neg_integral_of_eqOn {d : ℕ}
    (U V : Pos d → ℝ) (_hV : LocallyLipschitz V) (γ ε : ℝ)
    (_hγ : 0 < γ) (_hε : 0 < ε)
    (direction : GKEK.KineticOperatorDirection) (D : Set (Phase d))
    (g G a : Phase d → ℝ) (hG : MemLp G ⊤ volume)
    (ha : GKEK.IsPhaseTest a) (haD : tsupport a ⊆ D)
    (hgG : Set.EqOn g G (tsupport a))
    (hUV : ∀ x ∈ tsupport a, U =ᶠ[𝓝 x.q] V)
    (hB : Integrable (GKEK.phaseLebesgueAdjointFor direction V γ ε a) volume) :
    Integrable (fun x => g x * GKEK.phaseLebesgueAdjointFor direction U γ ε a x) volume ∧
      GKEK.OrdinaryPhaseTestPairing direction D U γ ε g a =
        -(∫ x, G x * GKEK.phaseLebesgueAdjointFor direction V γ ε a x ∂volume) := by
  let B : Phase d → ℝ := GKEK.phaseLebesgueAdjointFor direction V γ ε a
  have hGB : Integrable (G * B) volume := hB.mul_of_top_right hG
  have hproductFun :
      (fun x => g x * GKEK.phaseLebesgueAdjointFor direction U γ ε a x) =
        fun x => G x * B x :=
    GKEK.Internal.Cauchy.mul_phaseLebesgueAdjointFor_eq_of_eqOn
      U V _hV γ ε _hγ _hε direction g G a ha hgG hUV
  have hlocal :
      Integrable (fun x => g x * GKEK.phaseLebesgueAdjointFor direction U γ ε a x) volume := by
    rw [hproductFun]
    exact hGB
  have hset :
      (∫ x in D, g x * (-GKEK.phaseLebesgueAdjointFor direction U γ ε a x) ∂volume) =
        ∫ x, g x * (-GKEK.phaseLebesgueAdjointFor direction U γ ε a x) ∂volume :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxD => by
      have hx : x ∉ tsupport a := fun hxa => hxD (haD hxa)
      have hAsupport :=
        GKEK.Internal.Cauchy.phaseLebesgueAdjointFor_support_subset_tsupport
          U γ ε _hγ _hε direction a ha
      have hAzero : GKEK.phaseLebesgueAdjointFor direction U γ ε a x = 0 := by
        by_contra hne
        exact hx (hAsupport (Function.mem_support.mpr hne))
      rw [hAzero]
      simp
  have hnegIntegrand (x : Phase d) :
      g x * (-GKEK.phaseLebesgueAdjointFor direction U γ ε a x) =
        -(G x * B x) := by
    calc
      _ = -(g x * GKEK.phaseLebesgueAdjointFor direction U γ ε a x) := by ring
      _ = -(G x * B x) := congrArg Neg.neg (congrFun hproductFun x)
  have hpair :
      (∫ x in D, g x * (-GKEK.phaseLebesgueAdjointFor direction U γ ε a x) ∂volume) =
        -(∫ x, G x * B x ∂volume) := by
    calc
      _ = ∫ x, g x * (-GKEK.phaseLebesgueAdjointFor direction U γ ε a x) ∂volume := hset
      _ = ∫ x, -(G x * B x) ∂volume := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall hnegIntegrand
      _ = -(∫ x, G x * B x ∂volume) := integral_neg _
  refine ⟨hlocal, ?_⟩
  simpa [GKEK.OrdinaryPhaseTestPairing, B] using hpair

end GKEK.Internal.Cauchy

end
