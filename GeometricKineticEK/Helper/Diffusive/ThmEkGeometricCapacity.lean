/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.EqEkCapacityProfile
public import GeometricKineticEK.Helper.Assembly.EqEkGeometricProfiles

/-! # Capacity at diffusive saddles

Theorem (thm:ek-geometric-capacity). The theorem is the conjunction of the geometric profile
asymptotics (equation (eq:ek-geometric-profiles)) and the identification of the analytic capacity
with the model and geometric capacities (equation (eq:ek-capacity-profile)). -/

@[expose] public section

namespace GKEK.Internal.Diffusive

open Filter Set Topology Asymptotics MeasureTheory
open scoped ENNReal

/-- An equivalence `u ~ v` with `u` eventually positive and `v` eventually nonnegative gives
eventual positivity of `v` and the ratio limit `u / v → 1`. -/
private lemma egc_pos_and_ratio {u v : ℝ → ℝ} {l : Filter ℝ} (huv : u ~[l] v)
    (hu : ∀ᶠ ε in l, 0 < u ε) (hv : ∀ᶠ ε in l, 0 ≤ v ε) :
    (∀ᶠ ε in l, 0 < v ε) ∧ Tendsto (fun ε => u ε / v ε) l (𝓝 1) := by
  have hne : ∀ᶠ ε in l, v ε ≠ 0 := by
    filter_upwards [huv.isBigO.eq_zero_imp, hu] with ε h1 h2 h3
    exact h2.ne' (h1 h3)
  refine ⟨?_, (isEquivalent_iff_tendsto_one hne).1 huv⟩
  filter_upwards [hne, hv] with ε h1 h2 using lt_of_le_of_ne h2 (Ne.symm h1)

/-- Positivity of `exp (c / ε) * J` forces positivity of `J`. -/
private lemma egc_pos_of_exp_mul {c ε J : ℝ} (h : 0 < Real.exp (c / ε) * J) : 0 < J :=
  (mul_pos_iff_of_pos_left (Real.exp_pos _)).1 h

/-- The longitudinal profile integral is nonnegative. -/
private lemma egc_profileIntegral_nonneg (g : ℝ → ℝ) (I : Set ℝ) (ε : ℝ) :
    0 ≤ profileIntegral g I ε :=
  integral_nonneg fun _ => (Real.exp_pos _).le

/-- The transverse profile integral is nonnegative. -/
private lemma egc_transverseProfileIntegral_nonneg {N : ℕ}
    (G : EuclideanSpace ℝ (Fin N) → ℝ) (Y : Set (EuclideanSpace ℝ (Fin N))) (ε : ℝ) :
    0 ≤ transverseProfileIntegral G Y ε :=
  integral_nonneg fun _ => (Real.exp_pos _).le

/-- Extract a punctured-interval radius from an eventual statement at `0⁺`. -/
private lemma egc_exists_radius {p : ℝ → Prop} (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), p ε) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ → p ε := by
  obtain ⟨b, hb, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h
  exact ⟨b, hb, fun ε h1 h2 => hsub ⟨h1, h2⟩⟩

/-- Theorem (thm:ek-geometric-capacity): capacity at diffusive saddles. With the selected adjoint
boundary source family `(etaA, etaB)`, for `ε` small all the guards are finite and positive and, as
`ε ↓ 0`, `d_{ε,P}(A,B) ∼ e^{H_*/ε} I_{g,ε}`, `V_{ε,P}(A,B) ∼ e^{-H_*/ε} Z_{G,ε}` and
`c_ε ∼ ε a e^{-H_*/ε} Z_{G,ε} / I_{g,ε} ∼ G^D_ε(A,B)`. -/
theorem ekGeometricCapacity {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (hγ : 0 < γ) (qa qb : GKEK.Pos d) (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (Hstar a rstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hStanding : GKEK.Standing U qa qb) (lam : ℝ) (hLevel : GKEK.IsLevel U qa qb lam)
    (A B : Set (GKEK.Phase d)) (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B) (hAB : Disjoint A B)
    (hTerminalPlacement : Disjoint (A ∪ B)
        (closure ((fun c : GKEK.Chart (2 * d - 1) => z + P c) ''
          ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2)))) ∧
      ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hstar - rstar)
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY) :
    ∃ etaA etaB : ℝ → Measure (GKEK.Phase d),
      (∀ ε, 0 < ε → GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
        (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) (etaA ε) (etaB ε)) ∧
      (∃ ε₀, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ →
        0 < GKEK.Raw.distP U (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) A B ε ∧
        GKEK.Raw.distP U (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) A B ε < ⊤ ∧
        0 < GKEK.cutP hd U P A B ε ∧ GKEK.cutP hd U P A B ε < ⊤ ∧
        0 < profileIntegral (selectedSaddleLongitudinalProfile hSaddle) IY.1 ε ∧
        0 < transverseProfileIntegral (selectedSaddleTransverseProfile hSaddle) IY.2 ε ∧
        0 < GKEK.Internal.Assembly.sourceCapacityMass A (etaA ε) ∧
        GKEK.Internal.Assembly.sourceCapacityMass A (etaA ε) < ⊤ ∧
        0 < ENNReal.ofReal (modelCapacity ε a Hstar
          (transverseProfileIntegral (selectedSaddleTransverseProfile hSaddle) IY.2 ε)
          (profileIntegral (selectedSaddleLongitudinalProfile hSaddle) IY.1 ε)) ∧
        0 < GKEK.capDiff hd U P Hstar a A B ε ∧ GKEK.capDiff hd U P Hstar a A B ε < ⊤) ∧
      Tendsto (fun ε : ℝ =>
        ENNReal.toReal (GKEK.Raw.distP U
          (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) A B ε) /
        (Real.exp (Hstar / ε) *
          profileIntegral (selectedSaddleLongitudinalProfile hSaddle) IY.1 ε))
        (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      Tendsto (fun ε : ℝ =>
        ENNReal.toReal (GKEK.cutP hd U P A B ε) /
        (Real.exp (-Hstar / ε) *
          transverseProfileIntegral (selectedSaddleTransverseProfile hSaddle) IY.2 ε))
        (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      Tendsto (fun ε =>
        GKEK.Internal.Assembly.sourceCapacityMass A (etaA ε) /
        ENNReal.ofReal (modelCapacity ε a Hstar
          (transverseProfileIntegral (selectedSaddleTransverseProfile hSaddle) IY.2 ε)
          (profileIntegral (selectedSaddleLongitudinalProfile hSaddle) IY.1 ε)))
        (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      Tendsto (fun ε =>
        GKEK.Internal.Assembly.sourceCapacityMass A (etaA ε) /
        GKEK.capDiff hd U P Hstar a A B ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  classical
  have _ := hAB
  have hN : (fun c : GKEK.Chart (2 * d - 1) => z + P c) ''
        ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2)) =
      (fun c => z + P c) '' GKEK.Internal.Assembly.chartPairSet (IY.1 ×ˢ IY.2) := rfl
  have hPlacement : Disjoint (A ∪ B) (closure ((fun c => z + P c) ''
        GKEK.Internal.Assembly.chartPairSet (IY.1 ×ˢ IY.2))) ∧
      ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hstar - rstar := by
    rw [← hN]; exact hTerminalPlacement
  have hProf := GKEK.Internal.Assembly.ekGeometricProfilesFromSaddle hd U qa qb hStanding γ hγ lam
    hLevel A B hA hB z n E P Hstar a rstar IY hSaddle _ rfl hPlacement
  have hCap := GKEK.Internal.Assembly.ekCapacityProfileFromSaddle hd U qa qb hStanding γ hγ lam
    hLevel A B hA hB z n E P Hstar a rstar IY hSaddle _ rfl hPlacement
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hEv, hDist, hCut⟩ :=
    hProf
  obtain ⟨etaA, etaB, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsrc, hMassEv, hT1, hT2,
    -⟩ := hCap
  obtain ⟨hvd, hdRatio⟩ := egc_pos_and_ratio hDist (hEv.mono fun ε h => h.1)
    (Eventually.of_forall fun ε =>
      mul_nonneg (Real.exp_pos _).le (egc_profileIntegral_nonneg _ _ _))
  obtain ⟨hvc, hcRatio⟩ := egc_pos_and_ratio hCut (hEv.mono fun ε h => h.2.2.1)
    (Eventually.of_forall fun ε =>
      mul_nonneg (Real.exp_pos _).le (egc_transverseProfileIntegral_nonneg _ _ _))
  have hAll : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < GKEK.Raw.distP U (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) A B ε ∧
      GKEK.Raw.distP U (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) A B ε < ⊤ ∧
      0 < GKEK.cutP hd U P A B ε ∧ GKEK.cutP hd U P A B ε < ⊤ ∧
      0 < profileIntegral (selectedSaddleLongitudinalProfile hSaddle) IY.1 ε ∧
      0 < transverseProfileIntegral (selectedSaddleTransverseProfile hSaddle) IY.2 ε ∧
      0 < GKEK.Internal.Assembly.sourceCapacityMass A (etaA ε) ∧
      GKEK.Internal.Assembly.sourceCapacityMass A (etaA ε) < ⊤ ∧
      0 < ENNReal.ofReal (modelCapacity ε a Hstar
        (transverseProfileIntegral (selectedSaddleTransverseProfile hSaddle) IY.2 ε)
        (profileIntegral (selectedSaddleLongitudinalProfile hSaddle) IY.1 ε)) ∧
      0 < GKEK.capDiff hd U P Hstar a A B ε ∧ GKEK.capDiff hd U P Hstar a A B ε < ⊤ := by
    filter_upwards [hEv, hvd, hvc, hMassEv] with ε h1 h2 h3 h4
    obtain ⟨hd1, hd2⟩ := ENNReal.toReal_pos_iff.1 h1.1
    obtain ⟨hc1, hc2⟩ := ENNReal.toReal_pos_iff.1 h1.2.2.1
    exact ⟨hd1, hd2, hc1, hc2, egc_pos_of_exp_mul h2, egc_pos_of_exp_mul h3, h4⟩
  exact ⟨etaA, etaB, hsrc, egc_exists_radius hAll, hdRatio, hcRatio, hT1, hT2⟩

end GKEK.Internal.Diffusive
