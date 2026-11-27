/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessInteriorComponent
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessThermalHarnackNotes.CutoffEnergy
public import GeometricKineticEK.Helper.Wells.EqPoissonLogLocalEnergy
public import GeometricKineticEK.Helper.Wells.EqPoissonNormalization
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessGeometricMean
public import GeometricKineticEK.Helper.Wells.EqPoissonLogEquation.RepresentativeData

/-! # Source estimates for the thermal Harnack notes -/

@[expose] public noncomputable section

open MeasureTheory Set Topology

namespace GKEK.Internal.Wells

/-- The thermal harnack notes step in the proof of Theorem (thm:poisson-flatness). The fixed
sublevel cutoff and the local logarithmic energy estimate give a uniform inverse geometric-mean
bound for the continuous Poisson representative. -/
theorem poisson_harnack_source_data {d : ℕ} (hd : 0 < d)
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U) (γ : ℝ) (hγ : 0 < γ)
    (q₀ : GKEK.Pos d)
    (hU_strict : ∃ r : ℝ, 0 < r ∧ ∀ q, ‖q - q₀‖ < r → q ≠ q₀ → U q₀ < U q)
    (D : Set (GKEK.Phase d)) (hD_open : IsOpen D)
    (hx₀D : GKEK.Phase.mk q₀ 0 ∈ D) (ϱ : ℝ) (hϱ : 0 < ϱ)
    (hballD : Metric.closedBall (GKEK.Phase.mk q₀ 0) ϱ ⊆ D)
    (hbarrier : ∀ x ∈ Metric.closedBall (GKEK.Phase.mk q₀ 0) ϱ,
      x ≠ GKEK.Phase.mk q₀ 0 →
        GKEK.ham U (GKEK.Phase.mk q₀ 0) < GKEK.ham U x)
    (b₁ b₂ b₃ r_q r_p : ℝ) (xQ : GKEK.Phase d)
    (hlevels : GKEK.ham U (GKEK.Phase.mk q₀ 0) < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧
      ∀ x, dist x (GKEK.Phase.mk q₀ 0) = ϱ → b₃ < GKEK.ham U x)
    (h_rq : 0 < r_q) (h_rp : 0 < r_p)
    (Q V : Set (GKEK.Phase d)) (hQ : Q = GKEK.Internal.Wells.phaseProductCube xQ r_q r_p)
    (hQ_open : IsOpen Q) (hx₀Q : GKEK.Phase.mk q₀ 0 ∈ Q)
    (hQsub : closure Q ⊆ {x | GKEK.ham U x < b₁})
    (hV_open : IsOpen V) (hx₀V : GKEK.Phase.mk q₀ 0 ∈ V)
    (hVQ : closure V ⊆ Q)
    (hΔ : 0 < b₁ - sSup (Set.image (GKEK.ham U) Q)) :
    closure Q ⊆ D ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∀ T T' : GKEK.Phase d → ℝ,
          GKEK.IsLocalPoissonSolution D U γ ε T → ContinuousOn T' D →
          T' =ᵐ[volume.restrict D] T → (∀ x ∈ D, 0 ≤ T' x) →
            GKEK.IsLocalPoissonSolution D U γ ε T' ∧
              ∀ δ : ℝ, 0 < δ →
                let Mδ := Real.exp ((volume Q).toReal⁻¹ *
                  ∫ x in Q, Real.log (T' x + δ) ∂volume)
                ε / Mδ ≤ B := by
  let x₀ : GKEK.Phase d := GKEK.Phase.mk q₀ 0
  let W : Set (GKEK.Phase d) :=
    connectedComponentIn {x | GKEK.ham U x < b₃} x₀
  let Q₀ : Set (GKEK.Phase d) := GKEK.Internal.Wells.phaseProductCube xQ r_q r_p
  have hhamcont : Continuous (GKEK.ham U) := by
    change Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
      change Continuous (WithLp.fst : GKEK.Phase d → GKEK.Pos d)
      exact WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)
    have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
      change Continuous (WithLp.snd : GKEK.Phase d → GKEK.Pos d)
      exact WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
    have hkin : Continuous (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) := by
      exact (continuous_norm.comp hp).pow 2 |>.div_const 2
    exact (hU_lip.continuous.comp hq).add hkin
  have hWopen : IsOpen W := by
    have hOopen : IsOpen {x : GKEK.Phase d | GKEK.ham U x < b₃} :=
      isOpen_lt hhamcont continuous_const
    exact hOopen.connectedComponentIn
  have hgeom := poisson_flatness_interior_component U hU_lip γ hγ q₀ hU_strict
    ϱ hϱ D hD_open hx₀D hballD hbarrier b₁ b₂ b₃ r_q r_p xQ hlevels
    h_rq h_rp Q V hQ hQ_open hx₀Q hQsub hV_open hx₀V hVQ hΔ
  have hQW : closure Q ⊆ W := by
    simpa [W] using hgeom.1
  have hfrontier : frontier W ⊆ {x | GKEK.ham U x = b₃} := by
    simpa [W] using hgeom.2.1
  have hWball : closure W ⊆ Metric.ball x₀ ϱ := by
    simpa [W, x₀] using hgeom.2.2
  have hWsubD : W ⊆ D := by
    intro x hx
    apply hballD
    apply Metric.ball_subset_closedBall
    exact hWball (subset_closure hx)
  have hWcompact : IsCompact (closure W) := by
    apply (isCompact_closedBall x₀ ϱ).of_isClosed_subset isClosed_closure
    intro x hx
    exact Metric.ball_subset_closedBall (hWball hx)
  have hQsubD : closure Q ⊆ D := fun x hx => hWsubD (hQW hx)
  have hQcompact : IsCompact (closure Q) := by
    apply (isCompact_closedBall x₀ ϱ).of_isClosed_subset isClosed_closure
    intro x hx
    apply Metric.ball_subset_closedBall
    exact hWball (subset_closure (hQW hx))
  have hQbelow : closure Q ⊆ {x | GKEK.ham U x < b₁} := hQsub
  have hQcompactCube : IsCompact (closure Q₀) := by
    simpa [Q₀, hQ] using hQcompact
  have hQsubDCube : closure Q₀ ⊆ D := by
    simpa [Q₀, hQ] using hQsubD
  obtain ⟨χ, C₀, hχQ, hC₀, henergy⟩ :=
    poisson_harnack_cutoff_energy U hU_lip γ hγ D W Q hD_open hWopen hWcompact
      hWsubD b₁ b₂ b₃ hlevels.2.1 hlevels.2.2.1
      hfrontier hQbelow hQW
  obtain ⟨A, hA, hlocal⟩ :=
    poisson_log_local_energy U hU_lip γ hγ q₀ hU_strict D hD_open hx₀D ϱ hϱ
      hballD hbarrier b₁ b₂ b₃ r_q r_p xQ hlevels h_rq h_rp Q hQsubD hQ
      hQ_open hQsub hΔ χ hχQ C₀ hC₀
  have hQmeasure_pos : 0 < volume Q :=
    hQ_open.measure_pos volume ⟨GKEK.Phase.mk q₀ 0, hx₀Q⟩
  have hQfinite : volume Q < ⊤ := by
    exact (measure_mono subset_closure).trans_lt hQcompact.measure_lt_top
  have hQvol : 0 < (volume Q).toReal :=
    ENNReal.toReal_pos hQmeasure_pos.ne' (ne_of_lt hQfinite)
  refine ⟨hQsubD, ?_⟩
  refine ⟨A / (volume Q).toReal, div_nonneg hA (le_of_lt hQvol), ?_⟩
  intro ε hε hεle T T' hT hT'cont hT'T hT'nonneg
  have hT'nonnegAE : ∀ᵐ x ∂volume.restrict D, 0 ≤ T' x := by
    filter_upwards [ae_restrict_mem hD_open.measurableSet] with x hx
    exact hT'nonneg x hx
  have hTnonnegAE : ∀ᵐ x ∂volume.restrict D, 0 ≤ T x := by
    filter_upwards [hT'nonnegAE, hT'T] with x hnonneg heq
    rw [← heq]
    exact hnonneg
  obtain ⟨T₁, hT₁cont, hT₁T, hT₁nonneg, htail⟩ :=
    henergy ε hε hεle T hT hTnonnegAE
  have hT'T₁ : T' =ᵐ[volume.restrict D] T₁ := hT'T.trans hT₁T.symm
  have hT'T₁on : EqOn T' T₁ D :=
    Measure.eqOn_open_of_ae_eq hT'T₁ hD_open hT'cont hT₁cont
  have hTlocal := poisson_log_representative_data U hU_lip γ ε hγ hε D
    T T' hT hT'cont hT'T
  refine ⟨hTlocal.1, ?_⟩
  intro δ hδ
  obtain ⟨G, hrecip₁, hgrad₁, hbound₁⟩ := htail δ hδ
  have hrecipD : EqOn (fun x => χ x ^ 2 / (T₁ x + δ))
      (fun x => χ x ^ 2 / (T' x + δ)) D := by
    intro x hx
    change χ x ^ 2 / (T₁ x + δ) = χ x ^ 2 / (T' x + δ)
    rw [← hT'T₁on hx]
  have hrecipT' : IntegrableOn (fun x => χ x ^ 2 / (T' x + δ)) D
      (GKEK.gibbs U ε) := hrecip₁.congr_fun hrecipD hD_open.measurableSet
  have hboundT' :
      (∫ x in D, (χ x ^ 2 / (T' x + δ) + (γ * ε / 2) * χ x ^ 2 * ‖G x‖ ^ 2)
        ∂GKEK.gibbs U ε) ≤ C₀ * ε * Real.exp (-b₁ / ε) := by
    calc
      _ = ∫ x in D, (χ x ^ 2 / (T₁ x + δ) + (γ * ε / 2) * χ x ^ 2 * ‖G x‖ ^ 2)
          ∂GKEK.gibbs U ε := by
        apply setIntegral_congr_fun hD_open.measurableSet
        intro x hx
        change χ x ^ 2 / (T' x + δ) + (γ * ε / 2) * χ x ^ 2 * ‖G x‖ ^ 2 =
          χ x ^ 2 / (T₁ x + δ) + (γ * ε / 2) * χ x ^ 2 * ‖G x‖ ^ 2
        rw [hT'T₁on hx]
      _ ≤ C₀ * ε * Real.exp (-b₁ / ε) := hbound₁
  obtain ⟨_, hrecipQ, hlocalBound⟩ :=
    hlocal ε hε hεle T' hT'nonneg δ hδ G hrecipT' hgrad₁ hboundT'
  let hDelta : ℝ := b₁ - sSup (Set.image (GKEK.ham U) Q)
  have hlogmean := poisson_flatness_geometric_mean hd U hU_lip γ ε hγ hε D hD_open
    T' hTlocal.1 hT'nonnegAE xQ r_q r_p h_rq h_rp hQcompactCube hQsubDCube δ hδ
  have hlogQ : IntegrableOn (fun x => Real.log (T' x + δ)) Q volume := by
    simpa [hQ] using hlogmean.1
  have hTQnonneg : ∀ x ∈ Q, 0 ≤ T' x := by
    intro x hx
    exact hT'nonneg x (hQsubD (subset_closure hx))
  have hrecipBound :
      ∫ x in Q, 1 / (T' x + δ) ∂volume ≤ A * ε * Real.exp (-hDelta / ε) := by
    have h := hlocalBound.2
    simpa only [hDelta, neg_div] using h
  have hnorm := poisson_normalization Q hQvol hQfinite T' hTQnonneg δ hδ
    ε hDelta A hε hΔ hA hrecipQ hlogQ (by simpa [hDelta] using hrecipBound)
  have hnorm' :
      (Real.exp ((volume Q).toReal⁻¹ *
        ∫ x in Q, Real.log (T' x + δ) ∂volume))⁻¹ ≤
          (A / (volume Q).toReal) * ε * Real.exp (-hDelta / ε) := by
    simpa using hnorm.2.2
  have hexp : 0 ≤ Real.exp (-hDelta / ε) := Real.exp_nonneg _
  have hDelta_pos : 0 < hDelta := by simpa [hDelta] using hΔ
  have hexple : Real.exp (-hDelta / ε) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hDelta_pos.le) hε.le
  have hεsq : ε * ε ≤ 1 := by nlinarith [sq_nonneg (ε - 1)]
  have hfactor : ε * ε * Real.exp (-hDelta / ε) ≤ 1 := by
    calc
      ε * ε * Real.exp (-hDelta / ε) ≤ 1 * Real.exp (-hDelta / ε) :=
        mul_le_mul_of_nonneg_right hεsq hexp
      _ ≤ 1 := by simpa using hexple
  have hBnonneg : 0 ≤ A / (volume Q).toReal := div_nonneg hA (le_of_lt hQvol)
  change ε / Real.exp ((volume Q).toReal⁻¹ *
      ∫ x in Q, Real.log (T' x + δ) ∂volume) ≤ A / (volume Q).toReal
  calc
    _ = ε * (Real.exp ((volume Q).toReal⁻¹ *
        ∫ x in Q, Real.log (T' x + δ) ∂volume))⁻¹ := by ring
    _ ≤ ε * ((A / (volume Q).toReal) * ε * Real.exp (-hDelta / ε)) :=
      mul_le_mul_of_nonneg_left hnorm' hε.le
    _ = (A / (volume Q).toReal) * (ε * ε * Real.exp (-hDelta / ε)) := by ring
    _ ≤ (A / (volume Q).toReal) * 1 := mul_le_mul_of_nonneg_left hfactor hBnonneg
    _ = A / (volume Q).toReal := by ring

end GKEK.Internal.Wells

end
