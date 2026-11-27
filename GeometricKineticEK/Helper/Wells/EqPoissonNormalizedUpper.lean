/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessThermalHarnack
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessContinuity

/-! # Pointwise upper bound for the normalized Poisson solution -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Wells

private def poissonNormalizedUpperPositionCoordinateLinear {d : ℕ} (i : Fin d) :
    GKEK.Phase d →ₗ[ℝ] ℝ :=
  (EuclideanSpace.projₗ i).comp <|
    (LinearMap.fst ℝ (GKEK.Pos d) (GKEK.Pos d)).comp
      (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).toLinearMap

private def poissonNormalizedUpperMomentumCoordinateLinear {d : ℕ} (i : Fin d) :
    GKEK.Phase d →ₗ[ℝ] ℝ :=
  (EuclideanSpace.projₗ i).comp <|
    (LinearMap.snd ℝ (GKEK.Pos d) (GKEK.Pos d)).comp
      (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).toLinearMap

@[simp] private theorem poissonNormalizedUpperPositionCoordinateLinear_apply {d : ℕ}
    (i : Fin d) (x : GKEK.Phase d) :
    poissonNormalizedUpperPositionCoordinateLinear i x = x.q i := rfl

@[simp] private theorem poissonNormalizedUpperMomentumCoordinateLinear_apply {d : ℕ}
    (i : Fin d) (x : GKEK.Phase d) :
    poissonNormalizedUpperMomentumCoordinateLinear i x = x.p i := rfl

private theorem poissonNormalizedUpper_phaseProductCube_convex {d : ℕ}
    (xQ : GKEK.Phase d) (r_q r_p : ℝ) :
    Convex ℝ (phaseProductCube xQ r_q r_p) := by
  intro x hx y hy a b ha hb hab
  rw [mem_phaseProductCube] at hx hy ⊢
  constructor
  · intro i
    have hxI :
        poissonNormalizedUpperPositionCoordinateLinear i x -
          poissonNormalizedUpperPositionCoordinateLinear i xQ ∈ Set.Ioo (-r_q) r_q := by
      simpa [Set.mem_Ioo, abs_lt] using hx.1 i
    have hyI :
        poissonNormalizedUpperPositionCoordinateLinear i y -
          poissonNormalizedUpperPositionCoordinateLinear i xQ ∈ Set.Ioo (-r_q) r_q := by
      simpa [Set.mem_Ioo, abs_lt] using hy.1 i
    have hcomb := (convex_Ioo (-r_q) r_q) hxI hyI ha hb hab
    have hmap :
        poissonNormalizedUpperPositionCoordinateLinear i (a • x + b • y) -
            poissonNormalizedUpperPositionCoordinateLinear i xQ =
          a * (poissonNormalizedUpperPositionCoordinateLinear i x -
            poissonNormalizedUpperPositionCoordinateLinear i xQ) +
          b * (poissonNormalizedUpperPositionCoordinateLinear i y -
            poissonNormalizedUpperPositionCoordinateLinear i xQ) := by
      calc
        _ = a * poissonNormalizedUpperPositionCoordinateLinear i x +
              b * poissonNormalizedUpperPositionCoordinateLinear i y -
              (a + b) * poissonNormalizedUpperPositionCoordinateLinear i xQ := by
                simp only [map_add, map_smul, smul_eq_mul]
                rw [hab]
                ring
        _ = _ := by ring
    have hval :
        poissonNormalizedUpperPositionCoordinateLinear i (a • x + b • y) -
          poissonNormalizedUpperPositionCoordinateLinear i xQ ∈ Set.Ioo (-r_q) r_q := by
      rw [hmap]
      simpa only [smul_eq_mul] using hcomb
    have habs :
        |poissonNormalizedUpperPositionCoordinateLinear i (a • x + b • y) -
          poissonNormalizedUpperPositionCoordinateLinear i xQ| < r_q :=
      abs_lt.mpr (by simpa only [Set.mem_Ioo] using hval)
    simpa only [poissonNormalizedUpperPositionCoordinateLinear_apply] using habs
  · intro i
    have hxI :
        poissonNormalizedUpperMomentumCoordinateLinear i x -
          poissonNormalizedUpperMomentumCoordinateLinear i xQ ∈ Set.Ioo (-r_p) r_p := by
      simpa [Set.mem_Ioo, abs_lt] using hx.2 i
    have hyI :
        poissonNormalizedUpperMomentumCoordinateLinear i y -
          poissonNormalizedUpperMomentumCoordinateLinear i xQ ∈ Set.Ioo (-r_p) r_p := by
      simpa [Set.mem_Ioo, abs_lt] using hy.2 i
    have hcomb := (convex_Ioo (-r_p) r_p) hxI hyI ha hb hab
    have hmap :
        poissonNormalizedUpperMomentumCoordinateLinear i (a • x + b • y) -
            poissonNormalizedUpperMomentumCoordinateLinear i xQ =
          a * (poissonNormalizedUpperMomentumCoordinateLinear i x -
            poissonNormalizedUpperMomentumCoordinateLinear i xQ) +
          b * (poissonNormalizedUpperMomentumCoordinateLinear i y -
            poissonNormalizedUpperMomentumCoordinateLinear i xQ) := by
      calc
        _ = a * poissonNormalizedUpperMomentumCoordinateLinear i x +
              b * poissonNormalizedUpperMomentumCoordinateLinear i y -
              (a + b) * poissonNormalizedUpperMomentumCoordinateLinear i xQ := by
                simp only [map_add, map_smul, smul_eq_mul]
                rw [hab]
                ring
        _ = _ := by ring
    have hval :
        poissonNormalizedUpperMomentumCoordinateLinear i (a • x + b • y) -
          poissonNormalizedUpperMomentumCoordinateLinear i xQ ∈ Set.Ioo (-r_p) r_p := by
      rw [hmap]
      simpa only [smul_eq_mul] using hcomb
    have habs :
        |poissonNormalizedUpperMomentumCoordinateLinear i (a • x + b • y) -
          poissonNormalizedUpperMomentumCoordinateLinear i xQ| < r_p :=
      abs_lt.mpr (by simpa only [Set.mem_Ioo] using hval)
    simpa only [poissonNormalizedUpperMomentumCoordinateLinear_apply] using habs

private theorem poissonNormalizedUpper_cube_subset_ball {d : ℕ}
    (U : GKEK.Pos d → ℝ) (xQ center : GKEK.Phase d) (r_q r_p ρ b₁ b₃ : ℝ)
    (hcenter : center ∈ phaseProductCube xQ r_q r_p)
    (henergy : closure (phaseProductCube xQ r_q r_p) ⊆
      {x | GKEK.ham U x < b₁}) (hρ : 0 < ρ) (hb : b₁ < b₃)
    (hsphere : ∀ x, dist x center = ρ → b₃ < GKEK.ham U x) :
    phaseProductCube xQ r_q r_p ⊆ Metric.ball center ρ := by
  intro x hx
  by_contra hnot
  have hnotlt : ¬ dist x center < ρ := by
    intro hlt
    exact hnot (Metric.mem_ball.mpr hlt)
  have hρx : ρ ≤ dist x center := le_of_not_gt hnotlt
  let f : ℝ → ℝ := fun t => dist (AffineMap.lineMap center x t) center
  have hfcont : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
    have hline : Continuous (fun t : ℝ =>
        GKEK.Phase.mk ((1 - t) • center.q + t • x.q)
          ((1 - t) • center.p + t • x.p)) := by
      change Continuous (fun t : ℝ => WithLp.toLp 2
        ((1 - t) • center.q + t • x.q, (1 - t) • center.p + t • x.p))
      fun_prop
    have hline_eq : (fun t : ℝ => AffineMap.lineMap center x t) =
        (fun t => GKEK.Phase.mk ((1 - t) • center.q + t • x.q)
          ((1 - t) • center.p + t • x.p)) := by
      funext t
      apply WithLp.ofLp_injective
      simp only [AffineMap.lineMap_apply_module, GKEK.Phase.mk,
        GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_toLp]
      ext <;> simp [smul_eq_mul, sub_mul]
    rw [← hline_eq] at hline
    exact (continuous_dist.comp (hline.prodMk continuous_const)).continuousOn
  have hfzero : f 0 = 0 := by simp [f]
  have hfone : f 1 = dist x center := by simp [f, dist_comm]
  have hρmem : ρ ∈ Set.Icc (f 0) (f 1) := by
    rw [hfzero, hfone]
    exact ⟨hρ.le, hρx⟩
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) hfcont hρmem
  have hyt : AffineMap.lineMap center x t ∈ phaseProductCube xQ r_q r_p :=
    (poissonNormalizedUpper_phaseProductCube_convex xQ r_q r_p).lineMap_mem hcenter hx ht
  have hyenergy : GKEK.ham U (AffineMap.lineMap center x t) < b₁ :=
    henergy (subset_closure hyt)
  have hysphere : b₃ < GKEK.ham U (AffineMap.lineMap center x t) := by
    exact hsphere _ hft
  linarith

private theorem poissonNormalizedUpper_kineticOpenCylinder_isOpen {d : ℕ}
    (r : ℝ) (hr : 0 < r) (t : ℝ) :
    IsOpen (GKEK.kineticOpenCylinder r hr (t, (0 : GKEK.Phase d))) := by
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.fst z.2)
    fun_prop
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.snd z.2)
    fun_prop
  have hqexpr : Continuous (fun z : ℝ × GKEK.Phase d =>
      z.2.q - (0 : GKEK.Pos d) - (z.1 - t) • (0 : GKEK.Pos d)) := by
    exact hq.sub continuous_const |>.sub
      ((continuous_fst.sub continuous_const).smul continuous_const)
  have hpexpr : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p - (0 : GKEK.Pos d)) :=
    hp.sub continuous_const
  simp only [GKEK.kineticOpenCylinder, Set.ofPred_and]
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt (continuous_norm.comp hqexpr) continuous_const).inter
        (isOpen_lt (continuous_norm.comp hpexpr) continuous_const)))

private theorem poissonNormalizedUpper_openCylinder_subset_closed {d : ℕ}
    (r : ℝ) (hr : 0 < r) (t : ℝ) :
    GKEK.kineticOpenCylinder r hr (t, (0 : GKEK.Phase d)) ⊆
      GKEK.kineticCylinder r hr (t, (0 : GKEK.Phase d)) := by
  intro z hz
  simp only [GKEK.kineticOpenCylinder, GKEK.kineticCylinder,
    Set.mem_ofPred_eq] at hz ⊢
  exact ⟨hz.1, le_of_lt hz.2.1, hz.2.2.1, hz.2.2.2⟩

private theorem poissonNormalizedUpper_innerCylinder_subset_ambient {d : ℕ} :
    let r₀ : ℝ := 1 / 20
    let a : ℝ := r₀ / 4
    GKEK.kineticOpenCylinder a (by positivity)
        (r₀ ^ 2 / 32, (0 : GKEK.Phase d)) ⊆
      GKEK.kineticOpenCylinder 1 (by norm_num)
        (77 / 32 * r₀ ^ 2, (0 : GKEK.Phase d)) := by
  dsimp only
  intro z hz
  simp only [GKEK.kineticOpenCylinder, Set.mem_ofPred_eq] at hz ⊢
  rcases hz with ⟨ht₁, ht₂, hq, hp⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlow : -1 < (1 / 20 : ℝ) ^ 2 / 32 - (1 / 80 : ℝ) ^ 2 := by norm_num
    linarith
  · have hhigh : (1 / 20 : ℝ) ^ 2 / 32 < (77 / 32 : ℝ) * (1 / 20 : ℝ) ^ 2 := by
      norm_num
    linarith
  · have hq' : ‖z.2.q‖ < ((1 / 20 : ℝ) / 4) ^ 3 := by
      simpa [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using hq
    have hqsmall : ‖z.2.q‖ < 1 := lt_trans hq' (by norm_num)
    simpa [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using hqsmall
  · have hp' : ‖z.2.p‖ < (1 / 20 : ℝ) / 4 := by
      simpa [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using hp
    have hpsmall : ‖z.2.p‖ < 1 := lt_trans hp' (by norm_num)
    simpa [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using hpsmall

private theorem poissonNormalizedUpper_zero_mem_innerCylinder {d : ℕ} :
    let r₀ : ℝ := 1 / 20
    let a : ℝ := r₀ / 4
    (0, (0 : GKEK.Phase d)) ∈ GKEK.kineticOpenCylinder a (by positivity)
      (r₀ ^ 2 / 32, (0 : GKEK.Phase d)) := by
  dsimp only
  simp only [GKEK.kineticOpenCylinder, Set.mem_ofPred_eq,
    zero_sub, GKEK.Phase.q, GKEK.Phase.p]
  norm_num

/-- **Equation (eq:poisson-normalized-upper)**. The thermal Harnack estimate gives one almost
everywhere bound at every normalized center; continuity transfers it to the center, uniformly on
`V'`. -/
theorem poisson_normalized_upper {d : ℕ} (hd : 0 < d)
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (γ : ℝ) (hγ : 0 < γ) (q₀ : GKEK.Pos d)
    (hU_strict : ∃ r : ℝ, 0 < r ∧
      ∀ q, ‖q - q₀‖ < r → q ≠ q₀ → U q₀ < U q)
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
    (Q V : Set (GKEK.Phase d))
    (hQ : Q = GKEK.Internal.Wells.phaseProductCube xQ r_q r_p)
    (hQ_open : IsOpen Q) (hx₀Q : GKEK.Phase.mk q₀ 0 ∈ Q)
    (hQsub : closure Q ⊆ {x | GKEK.ham U x < b₁})
    (hV_open : IsOpen V) (hx₀V : GKEK.Phase.mk q₀ 0 ∈ V)
    (hVQ : closure V ⊆ Q)
    (hΔ : 0 < b₁ - sSup (Set.image (GKEK.ham U) Q))
    (V' : Set (GKEK.Phase d)) (hV'_open : IsOpen V')
    (hV'_bounded : Bornology.IsBounded V') (hVclosure' : closure V ⊆ V')
    (hV'Q : closure V' ⊆ Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ∀ T : GKEK.Phase d → ℝ,
          GKEK.IsLocalPoissonSolution D U γ ε T →
          (∀ᵐ x ∂(volume.restrict D), 0 ≤ T x) →
          ∃ T' : GKEK.Phase d → ℝ,
            ContinuousOn T' D ∧
            (∀ᵐ x ∂(volume.restrict D), T' x = T x) ∧
            (∀ x ∈ D, 0 ≤ T' x) ∧
            ∀ δ : ℝ, 0 < δ →
              let Mδ : ℝ := Real.exp ((volume Q).toReal⁻¹ *
                ∫ x in Q, Real.log (T' x + δ) ∂volume)
              ∀ x ∈ V', (T' x + δ) / Mδ ≤ C := by
  obtain ⟨C, hC, ε₀, hε₀le, hε₀pos, hthermal⟩ :=
    GKEK.Internal.Wells.poisson_flatness_thermal_harnack
      hd U hU_lip γ hγ q₀ hU_strict D hD_open hx₀D ϱ hϱ hballD hbarrier
      b₁ b₂ b₃ r_q r_p xQ hlevels h_rq h_rp Q V hQ hQ_open hx₀Q hQsub
      hV_open hx₀V hVQ hΔ V' hV'_open hV'_bounded hVclosure' hV'Q
  refine ⟨C, hC, ε₀, hε₀pos, hε₀le, ?_⟩
  intro ε hε hεsmall T hT hTnonneg
  obtain ⟨T_H, hTHcont, hTHae, hTHnonneg, hHarnack⟩ :=
    hthermal ε hε hεsmall T hT hTnonneg
  obtain ⟨T_C, hTCcont, hTCae, _⟩ :=
    GKEK.Internal.Wells.poisson_flatness_continuity
      U hU_lip γ ε hγ hε D T hT
  have hRepAe : T_H =ᵐ[volume.restrict D] T_C := by
    filter_upwards [hTHae, hTCae] with y hyH hyC
    exact hyH.trans hyC.symm
  have hRepEq : EqOn T_H T_C D :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq hRepAe hD_open hTHcont hTCcont
  rcases hlevels with ⟨hcenterlevel, hb12, hb23, hsphere⟩
  have hcenterCube : GKEK.Phase.mk q₀ 0 ∈ phaseProductCube xQ r_q r_p := by
    simpa [hQ] using hx₀Q
  have henergyCube : closure (phaseProductCube xQ r_q r_p) ⊆
      {x | GKEK.ham U x < b₁} := by
    simpa [hQ] using hQsub
  have hQball : Q ⊆ Metric.ball (GKEK.Phase.mk q₀ 0) ϱ := by
    intro x hx
    have hxCube : x ∈ phaseProductCube xQ r_q r_p := by simpa [hQ] using hx
    exact poissonNormalizedUpper_cube_subset_ball U xQ (GKEK.Phase.mk q₀ 0)
      r_q r_p ϱ b₁ b₃ hcenterCube henergyCube hϱ
      (lt_trans hb12 hb23) hsphere hxCube
  have hQsubD : Q ⊆ D := by
    intro x hx
    exact hballD (Metric.ball_subset_closedBall (hQball hx))
  have hT_C_nonneg : ∀ y ∈ D, 0 ≤ T_C y := by
    intro y hy
    rw [← hRepEq hy]
    exact hTHnonneg y hy
  refine ⟨T_C, hTCcont, hTCae, hT_C_nonneg, ?_⟩
  intro δ hδ
  dsimp
  intro x hx
  have hxclosure : x ∈ closure V' := subset_closure hx
  have hxD : x ∈ D := hQsubD (hV'Q hxclosure)
  have hIntegral :
      ∫ y in Q, Real.log (T_H y + δ) ∂volume =
        ∫ y in Q, Real.log (T_C y + δ) ∂volume := by
    apply setIntegral_congr_fun hQ_open.measurableSet
    intro y hy
    exact congrArg (fun z : ℝ => Real.log (z + δ)) (hRepEq (hQsubD hy))
  let MδH : ℝ := Real.exp ((volume Q).toReal⁻¹ *
    ∫ y in Q, Real.log (T_H y + δ) ∂volume)
  let MδC : ℝ := Real.exp ((volume Q).toReal⁻¹ *
    ∫ y in Q, Real.log (T_C y + δ) ∂volume)
  have hMδ : MδH = MδC := by
    dsimp [MδH, MδC]
    rw [hIntegral]
  let r₀ : ℝ := 1 / 20
  let a : ℝ := r₀ / 4
  let Φ := GKEK.Internal.Wells.thermalRescaling x (-1) ε
    (Or.inr rfl) hε (le_trans (le_of_lt hεsmall) hε₀le)
  let Qminus := GKEK.kineticCylinder a (by positivity)
    (r₀ ^ 2 / 32, (0 : GKEK.Phase d))
  let Qambient := GKEK.kineticOpenCylinder 1 (by norm_num)
    (77 / 32 * r₀ ^ 2, (0 : GKEK.Phase d))
  let Qinner := GKEK.kineticOpenCylinder a (by positivity)
    (r₀ ^ 2 / 32, (0 : GKEK.Phase d))
  have hQinnerOpen : IsOpen Qinner := by
    exact poissonNormalizedUpper_kineticOpenCylinder_isOpen a (by positivity)
      (r₀ ^ 2 / 32)
  have hQinnerSubsetMinus : Qinner ⊆ Qminus := by
    exact poissonNormalizedUpper_openCylinder_subset_closed a (by positivity)
      (r₀ ^ 2 / 32)
  have hQinnerSubsetAmbient : Qinner ⊆ Qambient := by
    exact poissonNormalizedUpper_innerCylinder_subset_ambient
  have hzeroInner : (0, (0 : GKEK.Phase d)) ∈ Qinner := by
    exact poissonNormalizedUpper_zero_mem_innerCylinder
  have hdata := hHarnack δ hδ x hxclosure
  rcases hdata with ⟨_hQplusVol, hΦimage, hHarnackAE⟩
  have hΦimageInner : ∀ z ∈ Qinner, (Φ z).2 ∈ Q := by
    intro z hz
    exact hΦimage z (hQinnerSubsetAmbient hz)
  have hΦcont : Continuous Φ := by
    let qpart : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
      x.q + ((-1 : ℝ) * ε * z.1) • x.p + ((-1 : ℝ) * ε ^ 2) • z.2.q
    let ppart : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => x.p + ε • z.2.p
    change Continuous (fun z : ℝ × GKEK.Phase d =>
      (ε * z.1, WithLp.toLp 2 (qpart z, ppart z)))
    have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) :=
      (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
    have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) :=
      (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
    have hqpart : Continuous qpart := by
      dsimp [qpart]
      have hα : Continuous (fun z : ℝ × GKEK.Phase d => (-1 : ℝ) * ε * z.1) := by
        fun_prop
      have hβ : Continuous (fun z : ℝ × GKEK.Phase d =>
          ((-1 : ℝ) * ε ^ 2) • z.2.q) :=
        (continuous_const : Continuous (fun _ : ℝ × GKEK.Phase d =>
          ((-1 : ℝ) * ε ^ 2))).smul hq
      exact continuous_const.add (hα.smul continuous_const) |>.add hβ
    have hppart : Continuous ppart := by
      dsimp [ppart]
      have hβ : Continuous (fun z : ℝ × GKEK.Phase d => ε • z.2.p) :=
        (continuous_const : Continuous (fun _ : ℝ × GKEK.Phase d => ε)).smul hp
      exact continuous_const.add hβ
    have htime : Continuous (fun z : ℝ × GKEK.Phase d => ε * z.1) :=
      (continuous_const : Continuous (fun _ : ℝ × GKEK.Phase d => ε)).mul continuous_fst
    exact htime.prodMk <|
      (WithLp.prod_continuous_toLp 2 (GKEK.Pos d) (GKEK.Pos d)).comp
        (hqpart.prodMk hppart)
  have hΦphase : Continuous (fun z : ℝ × GKEK.Phase d => (Φ z).2) :=
    continuous_snd.comp hΦcont
  have hpullCont : ContinuousOn (fun z => T_H (Φ z).2) Qinner :=
    hTHcont.comp hΦphase.continuousOn (fun z hz => hQsubD (hΦimageInner z hz))
  have hnormalizedCont : ContinuousOn
      (fun z => (T_H (Φ z).2 + δ) / MδH) Qinner := by
    exact (hpullCont.add continuousOn_const).div_const MδH
  have hHarnackAE' : ∀ᵐ z ∂(volume.restrict Qminus),
      (T_H (Φ z).2 + δ) / MδH ≤ C := by
    simpa [Qminus, Qambient, Φ, MδH, r₀, a] using hHarnackAE
  have hnormalizedAE : ∀ᵐ z ∂(volume.restrict Qinner),
      (T_H (Φ z).2 + δ) / MδH ≤ C :=
    ae_restrict_of_ae_restrict_of_subset hQinnerSubsetMinus hHarnackAE'
  have hpointwise :=
    GKEK.Internal.Regularity.le_of_ae_restrict_of_continuousOn
      hQinnerOpen hnormalizedCont continuousOn_const hnormalizedAE
  have hΦzero : (Φ (0, (0 : GKEK.Phase d))).2 = x := by
    apply WithLp.ofLp_injective
    simp only [Φ, GKEK.Internal.Wells.thermalRescaling, Equiv.coe_fn_mk,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_toLp,
      WithLp.ofLp_zero, Prod.fst_zero, Prod.snd_zero,
      mul_zero, zero_smul, smul_zero, add_zero]
  have hcenterBound : (T_H x + δ) / MδH ≤ C := by
    simpa [hΦzero] using hpointwise (0, (0 : GKEK.Phase d)) hzeroInner
  have htarget : (T_C x + δ) / MδC ≤ C := by
    calc
      (T_C x + δ) / MδC = (T_H x + δ) / MδH := by
        rw [← hRepEq hxD, ← hMδ]
      _ ≤ C := hcenterBound
  simpa [MδC] using htarget

end GKEK.Internal.Wells

end
