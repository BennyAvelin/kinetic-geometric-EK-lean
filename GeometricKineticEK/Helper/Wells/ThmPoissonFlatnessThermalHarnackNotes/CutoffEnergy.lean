/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessThermalHarnackNotes.CutoffData
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessThermalHarnackNotes.CutoffIntegrability
public import GeometricKineticEK.Helper.Wells.EqPoissonLogEquation
public import GeometricKineticEK.Helper.Wells.EqPoissonReciprocalIdentity
public import GeometricKineticEK.Helper.Wells.EqPoissonReciprocalBound

/-! # Cutoff energy estimate for the thermal Harnack notes -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace GKEK.Internal.Wells

/-- The thermal harnack notes step in the proof of Theorem (thm:poisson-flatness). One fixed
Hamiltonian cutoff controls the regularized reciprocal and the logarithmic momentum energy uniformly
over the local Poisson solutions. -/
theorem poisson_harnack_cutoff_energy {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (γ : ℝ) (hγ : 0 < γ)
    (D W Q : Set (GKEK.Phase d)) (hD_open : IsOpen D)
    (hWopen : IsOpen W) (hWcompact : IsCompact (closure W)) (hWD : W ⊆ D)
    (b₁ b₂ b₃ : ℝ) (hb₁b₂ : b₁ < b₂) (hb₂b₃ : b₂ < b₃)
    (hfrontier : frontier W ⊆ {x | GKEK.ham U x = b₃})
    (hQbelow : closure Q ⊆ {x | GKEK.ham U x < b₁}) (hQW : closure Q ⊆ W) :
    ∃ (χ : GKEK.Phase d → ℝ) (C₀ : ℝ),
      (∀ x ∈ Q, χ x = 1) ∧ 0 ≤ C₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∀ T : GKEK.Phase d → ℝ, GKEK.IsLocalPoissonSolution D U γ ε T →
          (∀ᵐ x ∂volume.restrict D, 0 ≤ T x) →
            ∃ T₁ : GKEK.Phase d → ℝ,
              ContinuousOn T₁ D ∧ T₁ =ᵐ[volume.restrict D] T ∧
              (∀ x ∈ D, 0 ≤ T₁ x) ∧
              ∀ δ : ℝ, 0 < δ →
                ∃ G : GKEK.Phase d → GKEK.Pos d,
                  IntegrableOn (fun x => χ x ^ 2 / (T₁ x + δ)) D
                    (GKEK.gibbs U ε) ∧
                  IntegrableOn (fun x => χ x ^ 2 * ‖G x‖ ^ 2) D
                    (GKEK.gibbs U ε) ∧
                  (∫ x in D,
                    (χ x ^ 2 / (T₁ x + δ) + (γ * ε / 2) * χ x ^ 2 * ‖G x‖ ^ 2)
                    ∂GKEK.gibbs U ε) ≤ C₀ * ε * Real.exp (-b₁ / ε) := by
  obtain ⟨χ, P, Lχ, hχlip, hχcompact, hχD, _hχbound, hχQ, hχfiber,
      hP, hPcompact, hPhigh, hPbound, hχtransport⟩ :=
    poisson_harnack_cutoff_data U hU_lip W Q D hWopen hWcompact hWD b₁ b₂ b₃
      hb₁b₂ hb₂b₃ hfrontier hQbelow hQW
  have hχlip' : ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, |χ x - χ y| ≤ L * dist x y := by
    refine ⟨Lχ, Lχ.coe_nonneg, ?_⟩
    intro x y
    simpa only [Real.dist_eq] using hχlip.dist_le_mul x y
  obtain ⟨C₀, hC₀, hbound⟩ :=
    poisson_reciprocal_bound U hU_lip γ b₁ hγ χ hχcompact hχlip' P hP hPcompact
      hPhigh hPbound D hD_open hχD
  refine ⟨χ, C₀, hχQ, hC₀, ?_⟩
  intro ε hε hεle T hT hTnonneg
  obtain ⟨T₁, hT₁cont, hT₁ae, hT₁nonneg, hlog⟩ :=
    poisson_log_equation U hU_lip γ ε hγ hε D hD_open T hT hTnonneg
  refine ⟨T₁, hT₁cont, hT₁ae, hT₁nonneg, ?_⟩
  intro δ hδ
  obtain ⟨hψbound, G, hG, _hSlocal, hEq⟩ := hlog δ hδ
  let ψ : GKEK.Phase d → ℝ := fun x => Real.log (T₁ x + δ)
  let S : GKEK.Phase d → ℝ :=
    fun x => 1 / (T₁ x + δ) + γ * ε * ‖G x‖ ^ 2
  have hψ' : ∀ x ∈ D, ψ x = Real.log (T₁ x + δ) := by
    intro x hx
    rfl
  have hS : ∀ x ∈ D, S x = 1 / (T₁ x + δ) + γ * ε * ‖G x‖ ^ 2 := by
    intro x hx
    rfl
  have hcutoffIntegrability :=
    poisson_harnack_cutoff_integrability U hU_lip ε hε D χ T₁ hχlip.continuous
      hχcompact hχD hT₁cont hT₁nonneg δ hδ G hG.2.2.2.1
  have hidentity :=
    poisson_reciprocal_identity U hU_lip γ ε hγ hε D hD_open T₁ hT₁nonneg δ hδ
      ψ hψ' hψbound G hG S hS hEq χ Lχ Lχ.coe_nonneg
      (fun x y => by simpa only [Real.dist_eq] using hχlip.dist_le_mul x y)
      hχcompact hχD hχfiber P hP hχtransport
  have hidentity' :
      (∫ x in D, χ x ^ 2 * S x ∂GKEK.gibbs U ε) =
        2 * γ * ε * ∫ x in D, χ x * inner ℝ (P x) (G x) ∂GKEK.gibbs U ε := by
    calc
      _ = 2 * γ * ε * ∫ x in D, χ x * inner ℝ (G x) (P x)
            ∂GKEK.gibbs U ε := hidentity
      _ = _ := by
        congr 1
        apply setIntegral_congr_fun hD_open.measurableSet
        intro x hx
        change χ x * inner ℝ (G x) (P x) = χ x * inner ℝ (P x) (G x)
        rw [real_inner_comm]
  obtain ⟨_, _, henergyBound⟩ :=
    hbound ε hε hεle T₁ hT₁nonneg δ hδ G S hcutoffIntegrability.1
      hcutoffIntegrability.2 hS hidentity'
  refine ⟨G, hcutoffIntegrability.1, ?_, henergyBound⟩
  have hχGsq : Integrable (fun x => ‖χ x • G x‖ ^ 2)
      ((GKEK.gibbs U ε).restrict D) :=
    (memLp_two_iff_integrable_sq_norm hcutoffIntegrability.2.aestronglyMeasurable).mp
      hcutoffIntegrability.2
  have henergy : Integrable (fun x => χ x ^ 2 * ‖G x‖ ^ 2)
      ((GKEK.gibbs U ε).restrict D) := by
    convert hχGsq using 1
    funext x
    simp [norm_smul, mul_pow, sq_abs]
  simpa [IntegrableOn] using henergy

end GKEK.Internal.Wells

end
