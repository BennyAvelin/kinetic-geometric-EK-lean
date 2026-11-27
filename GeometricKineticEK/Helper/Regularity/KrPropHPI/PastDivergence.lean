/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrPropHPI.TrajectoryFubini
public import GeometricKineticEK.Helper.Regularity.KrPropHPI.TrajectoryJacobian
public import GeometricKineticEK.Helper.Regularity.KrPropHPIDivergence
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Past divergence estimate for the kinetic Poincaré inequality

A step in the proof of the kinetic Poincaré inequality with error. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

namespace GKEK.Internal.Regularity

noncomputable section

private def hpiPastDivPhaseCoordEquiv {d : ℕ} :
    GKEK.Phase d ≃L[ℝ] (GKEK.Pos d × GKEK.Pos d) :=
  WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)

private def hpiPastDivPhaseQCLM {d : ℕ} :
    GKEK.Phase d →L[ℝ] GKEK.Pos d :=
  (ContinuousLinearMap.fst ℝ (GKEK.Pos d) (GKEK.Pos d)).comp
    hpiPastDivPhaseCoordEquiv.toContinuousLinearMap

private def hpiPastDivPhasePCLM {d : ℕ} :
    GKEK.Phase d →L[ℝ] GKEK.Pos d :=
  (ContinuousLinearMap.snd ℝ (GKEK.Pos d) (GKEK.Pos d)).comp
    hpiPastDivPhaseCoordEquiv.toContinuousLinearMap

private def hpiPastDivMomentumInjection {d : ℕ} :
    GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  hpiPastDivPhaseCoordEquiv.symm.toContinuousLinearMap.comp
    ((0 : GKEK.Pos d →L[ℝ] GKEK.Pos d).prod
      (1 : GKEK.Pos d →L[ℝ] GKEK.Pos d))

private theorem hpiPastDivMomentumInjection_add {d : ℕ}
    (q p : GKEK.Pos d) :
    hpiPastDivMomentumInjection p + GKEK.Phase.mk q 0 = GKEK.Phase.mk q p := by
  apply hpiPastDivPhaseCoordEquiv.injective
  simp [hpiPastDivMomentumInjection, hpiPastDivPhaseCoordEquiv,
    GKEK.Phase.mk, WithLp.ofLp_add]

private theorem hpiPastDivFDerivAffineCompApply {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : F → G) (L : E →L[ℝ] F) (a : F) (x v : E)
    (hg : DifferentiableAt ℝ g (L x + a)) :
    fderiv ℝ (fun u => g (L u + a)) x v = fderiv ℝ g (L x + a) (L v) := by
  have hA : HasFDerivAt (fun u : E => L u + a) L x :=
    (L.hasFDerivAt (x := x)).add_const a
  rw [show (fun u : E => g (L u + a)) = g ∘ (fun u => L u + a) by rfl,
    fderiv_comp x hg hA.differentiableAt, hA.fderiv]
  rfl

private theorem hpiPastDivMomentumSliceFDeriv {d : ℕ}
    (F : ℝ × GKEK.Phase d → GKEK.Pos d)
    (z : ℝ × GKEK.Phase d) (i : Fin d)
    (hF : DifferentiableAt ℝ F z) :
    fderiv ℝ (fun p : GKEK.Pos d =>
      (F (z.1, GKEK.Phase.mk z.2.q p)).ofLp i) z.2.p
        (EuclideanSpace.single i 1) =
      (fderiv ℝ F z (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))).ofLp i := by
  let L : GKEK.Pos d →L[ℝ] ℝ × GKEK.Phase d :=
    (0 : GKEK.Pos d →L[ℝ] ℝ).prod hpiPastDivMomentumInjection
  let a : ℝ × GKEK.Phase d := (z.1, GKEK.Phase.mk z.2.q 0)
  have hmap (p : GKEK.Pos d) : L p + a = (z.1, GKEK.Phase.mk z.2.q p) := by
    ext
    · simp [L, a]
    · change hpiPastDivMomentumInjection p + GKEK.Phase.mk z.2.q 0 = _
      exact hpiPastDivMomentumInjection_add z.2.q p
  have hphase : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
    apply WithLp.ofLp_injective 2
    rfl
  have hpoint : L z.2.p + a = z := by rw [hmap, hphase]
  let g : ℝ × GKEK.Phase d → ℝ := fun x => (F x).ofLp i
  have hg : DifferentiableAt ℝ g z := by
    have hproj : DifferentiableAt ℝ (fun y : GKEK.Pos d => y.ofLp i) (F z) := by
      fun_prop
    exact hproj.comp z hF
  have hslice :
      (fun p : GKEK.Pos d => (F (z.1, GKEK.Phase.mk z.2.q p)).ofLp i) =
        fun p => g (L p + a) := by
    funext p
    rw [hmap]
  rw [hslice]
  rw [hpiPastDivFDerivAffineCompApply g L a z.2.p
    (EuclideanSpace.single i 1) (by rw [hpoint]; exact hg)]
  rw [hpoint]
  have hL : L (EuclideanSpace.single i 1) =
      (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
    apply Prod.ext
    · simp [L]
    · apply hpiPastDivPhaseCoordEquiv.injective
      simp [L, hpiPastDivMomentumInjection, hpiPastDivPhaseCoordEquiv,
        GKEK.Phase.mk]
  rw [hL]
  let eval_i : GKEK.Pos d →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  have hcomponent : fderiv ℝ g z (0, GKEK.Phase.mk 0
      (EuclideanSpace.single i 1)) =
      (fderiv ℝ F z (0, GKEK.Phase.mk 0
        (EuclideanSpace.single i 1))).ofLp i := by
    change fderiv ℝ (eval_i ∘ F) z
      (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) = _
    rw [ContinuousLinearMap.fderiv_comp_left (g := eval_i) hF]
    simp [eval_i, EuclideanSpace.proj, PiLp.proj_apply]
  change fderiv ℝ g z (0, GKEK.Phase.mk 0
    (EuclideanSpace.single i 1)) = _
  exact hcomponent

private def hpiPastDivDirection {d : ℕ} (i : Fin d) : ℝ × GKEK.Phase d :=
  (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))

private def hpiPastDivTraceTerm {d : ℕ} (i : Fin d) :
    (ℝ × GKEK.Phase d →L[ℝ] GKEK.Pos d) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap.comp
    ((ContinuousLinearMap.apply ℝ (E' := ℝ × GKEK.Phase d) (GKEK.Pos d))
      (hpiPastDivDirection i))

private def hpiPastDivTrace {d : ℕ} :
    (ℝ × GKEK.Phase d →L[ℝ] GKEK.Pos d) →L[ℝ] ℝ :=
  ∑ i : Fin d, hpiPastDivTraceTerm i

private theorem hpiPastDivTrace_apply {d : ℕ}
    (L : ℝ × GKEK.Phase d →L[ℝ] GKEK.Pos d) :
    hpiPastDivTrace L =
      ∑ i : Fin d, (L (hpiPastDivDirection i)).ofLp i := by
  classical
  simp [hpiPastDivTrace, hpiPastDivTraceTerm, hpiPastDivDirection]

private theorem hpiPastDivContinuousOn {d : ℕ}
    (F : ℝ × GKEK.Phase d → GKEK.Pos d) (V : Set (ℝ × GKEK.Phase d))
    (hV : IsOpen V) (hF : ContDiffOn ℝ 1 F V)
    (K : Set (ℝ × GKEK.Phase d)) (hK : K ⊆ V) :
    ContinuousOn (fun z => ∑ i : Fin d,
      fderiv ℝ (fun p : GKEK.Pos d => F (z.1, GKEK.Phase.mk z.2.q p) i)
        z.2.p (EuclideanSpace.single i 1)) K := by
  let divF : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∑ i : Fin d, fderiv ℝ (fun p : GKEK.Pos d =>
      F (z.1, GKEK.Phase.mk z.2.q p) i) z.2.p (EuclideanSpace.single i 1)
  have hfd : ContinuousOn (fun z => fderiv ℝ F z) V :=
    hF.continuousOn_fderiv_of_isOpen hV (by norm_num)
  have htrace : ContinuousOn (fun z => hpiPastDivTrace (fderiv ℝ F z)) V :=
    (continuousOn_const : ContinuousOn
      (fun _ : ℝ × GKEK.Phase d => hpiPastDivTrace (d := d)) V).clm_apply hfd
  have hdivEq (z : ℝ × GKEK.Phase d) (hz : z ∈ V) :
      divF z = hpiPastDivTrace (fderiv ℝ F z) := by
    rw [hpiPastDivTrace_apply]
    apply Finset.sum_congr rfl
    intro i hi
    exact hpiPastDivMomentumSliceFDeriv F z i
      ((hF.differentiableOn (by norm_num) z hz).differentiableAt (hV.mem_nhds hz))
  have hdiv : ContinuousOn divF K := by
    apply (htrace.mono hK).congr
    intro z hz
    exact hdivEq z (hK hz)
  simpa [divF] using hdiv

/-- A step in the proof of the kinetic Poincaré inequality with error. The past trajectory average
of the momentum divergence is integrable and has the stated structural bound. -/
theorem hpi_past_divergence_integral_bound {d : ℕ} :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε η Cϕ : ℝ),
      0 < ε → ε < 1 → 0 < η → η < 1 → 0 < Cϕ →
      ∀ (F : ℝ × GKEK.Phase d → GKEK.Pos d) (ϕ : GKEK.Phase d → ℝ),
        ContDiff ℝ ∞ ϕ →
        tsupport ϕ ⊆ {y : GKEK.Phase d | ‖y.q‖ ≤ 1 ∧ ‖y.p‖ ≤ 1} →
        (∀ y w : GKEK.Pos d,
          ϕ (GKEK.Phase.mk y w) = ϕ (GKEK.Phase.mk w y)) →
        (∀ y, ‖fderiv ℝ ϕ y‖ ≤ Cϕ / ε) →
        let E : Set (ℝ × GKEK.Phase d) :=
          GKEK.kineticCylinder (d := d) 1 (by norm_num)
            (0, GKEK.Phase.mk 0 0) ∩ {z | z.1 ≤ -η}
        let Qpast : Set (ℝ × GKEK.Phase d) :=
          GKEK.kineticCylinder (d := d) 1 (by norm_num)
            (-2, GKEK.Phase.mk 0 0)
        let V : Set (ℝ × GKEK.Phase d) :=
          {z : ℝ × GKEK.Phase d | -4 < z.1 ∧ z.1 < -η / 2 ∧
            ‖z.2.q‖ < 12 ∧ ‖z.2.p‖ < 4}
        ContDiffOn ℝ 1 F V → IntegrableOn (fun z => ‖F z‖) V volume →
          let divF : ℝ × GKEK.Phase d → ℝ := fun z =>
            ∑ i : Fin d, fderiv ℝ (fun p : GKEK.Pos d =>
              F (z.1, GKEK.Phase.mk z.2.q p) i) z.2.p (EuclideanSpace.single i 1)
          let X : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Phase d) → GKEK.Pos d :=
            fun z z' => z.2.q + ε • z'.2.p
          let W : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Phase d) → GKEK.Pos d :=
            fun z z' => (z.1 - z'.1)⁻¹ • (X z z' - z'.2.q)
          let γ : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Phase d) → ℝ → ℝ × GKEK.Phase d :=
            fun z z' τ => (z'.1 + τ * (z.1 - z'.1),
              GKEK.Phase.mk (z'.2.q + τ • (X z z' - z'.2.q)) (W z z'))
          let D : (ℝ × GKEK.Phase d) → ℝ := fun z =>
            ∫ z' in Qpast,
              ((z.1 - z'.1) * ∫ τ in Set.Icc (0 : ℝ) 1,
                divF (γ z z' τ) ∂volume) * ϕ z'.2 ∂volume
          IntegrableOn D E volume ∧
            (∫ z in E, |D z| ∂volume) ≤
              C * Cϕ * ε ^ (-((d : ℝ) + 2)) *
                ∫ z in V, ‖F z‖ ∂volume := by
  obtain ⟨Cdiv, hCdiv, hdiv⟩ := hpiDivergenceBoundForHPI (d := d)
  let ballMass : ℝ := ((volume : Measure (GKEK.Pos d)) (Metric.ball 0 1)).toReal
  let C : ℝ := max 1 (3 * ballMass * Cdiv)
  have hC : 0 < C := by positivity
  refine ⟨C, hC, ?_⟩
  intro ε η Cϕ hε hε1 hη hη1 hCϕ F ϕ hϕ hϕsupp hϕsymm hϕgrad
    E Qpast V hF hFint divF X W γ D
  have hVopen : IsOpen V := by
    have hq' : Continuous (fun z : ℝ × GKEK.Phase d =>
        ‖hpiPastDivPhaseQCLM z.2‖) := by fun_prop
    have hp' : Continuous (fun z : ℝ × GKEK.Phase d =>
        ‖hpiPastDivPhasePCLM z.2‖) := by fun_prop
    have hq : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.q‖) := by
      apply hq'.congr
      intro z
      simp [hpiPastDivPhaseQCLM, hpiPastDivPhaseCoordEquiv, GKEK.Phase.q]
    have hp : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.p‖) := by
      apply hp'.congr
      intro z
      simp [hpiPastDivPhasePCLM, hpiPastDivPhaseCoordEquiv, GKEK.Phase.p]
    change IsOpen ({z : ℝ × GKEK.Phase d | z.1 ∈ Set.Ioi (-4)} ∩
      ({z | z.1 ∈ Set.Iio (-η / 2)} ∩
        ({z | ‖z.2.q‖ ∈ Set.Iio 12} ∩ {z | ‖z.2.p‖ ∈ Set.Iio 4})))
    exact (isOpen_Ioi.preimage continuous_fst).inter
      ((isOpen_Iio.preimage continuous_fst).inter
        ((isOpen_Iio.preimage hq).inter (isOpen_Iio.preimage hp)))
  have hKV : {z : ℝ × GKEK.Phase d |
      -3 ≤ z.1 ∧ z.1 ≤ -η ∧ ‖z.2.q‖ ≤ 2 ∧ ‖z.2.p‖ ≤ 3} ⊆ V := by
    intro z hz
    rcases hz with ⟨htlo, hthi, hq, hp⟩
    refine ⟨by linarith, ?_, ?_, ?_⟩
    · linarith [hη]
    · exact lt_of_le_of_lt hq (by norm_num)
    · exact lt_of_le_of_lt hp (by norm_num)
  have hdivCont : ContinuousOn divF
      {z : ℝ × GKEK.Phase d | -3 ≤ z.1 ∧ z.1 ≤ -η ∧
        ‖z.2.q‖ ≤ 2 ∧ ‖z.2.p‖ ≤ 3} :=
    hpiPastDivContinuousOn F V hVopen hF _ hKV
  have hFub := hpi_trajectory_past_average_fubini ε η hε hε1 hη
    divF ϕ hϕ.continuous hdivCont
  obtain ⟨_, _, hdivPointwise⟩ := hpiDivergenceBound (d := d)
  have hDivergencePoint := hdivPointwise ε hε hε1 Cϕ hCϕ F V hVopen hF hFint
    ϕ hϕ hϕsupp hϕgrad η hη hη1 hKV
  have hOuter := hdiv ε hε hε1 Cϕ hCϕ F V hVopen hF hFint
    ϕ hϕ hϕsupp hϕgrad η hη hη1 hKV
  let B₁ : Set (GKEK.Pos d) := Metric.ball 0 1
  let Dsp : ℝ → ℝ → ℝ → GKEK.Pos d → Set (GKEK.Pos d × GKEK.Pos d) :=
    fun t s τ x => {yw | yw.1 ∈ Metric.ball 0 2 ∧ yw.2 ∈ Metric.ball 0 3 ∧
      yw.1 - (τ * (t - s)) • yw.2 ∈ B₁ ∧
      ε⁻¹ • (yw.1 - x + ((1 - τ) * (t - s)) • yw.2) ∈ B₁}
  have hOuter' :
      (∫ t in Set.Ioc (-1 : ℝ) (-η), ∫ s in Set.Ioc (-3 : ℝ) (-2),
        ∫ τ in Set.Icc (0 : ℝ) 1, ∫ x in B₁,
          (t - s) ^ d *
            |∫ yw in Dsp t s τ x,
              divF (τ * t + (1 - τ) * s, GKEK.Phase.mk yw.1 yw.2) *
                ϕ (GKEK.Phase.mk
                  (ε⁻¹ • (yw.1 - x + ((1 - τ) * (t - s)) • yw.2))
                  (yw.1 - (τ * (t - s)) • yw.2)) ∂volume| ∂volume ∂volume ∂volume ∂volume) ≤
      (Cdiv * Cϕ / ε ^ 2) * ∫ z in V, ‖F z‖ ∂volume := by
    simpa [B₁, Dsp, divF] using hOuter
  have hspatial : ∀ t ∈ Set.Ioc (-1 : ℝ) (-η),
      ∀ s ∈ Set.Ioc (-3 : ℝ) (-2), ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ∀ x ∈ B₁,
        |∫ yw in B₁ ×ˢ B₁,
          divF (γ (t, GKEK.Phase.mk x 0)
            (s, GKEK.Phase.mk yw.1 yw.2) τ) *
            ϕ (GKEK.Phase.mk yw.1 yw.2) ∂volume| =
          ε ^ (-(d : ℝ)) * ((t - s) ^ d *
            |∫ yw in Dsp t s τ x,
              divF (τ * t + (1 - τ) * s, GKEK.Phase.mk yw.1 yw.2) *
                ϕ (GKEK.Phase.mk
                  (ε⁻¹ • (yw.1 - x + ((1 - τ) * (t - s)) • yw.2))
                  (yw.1 - (τ * (t - s)) • yw.2)) ∂volume|) := by
    intro t ht s hs τ hτ x hx
    let gap : ℝ := t - s
    let T : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d × GKEK.Pos d := fun yw =>
      let Y := x + ε • yw.2
      (yw.1 + τ • (Y - yw.1), gap⁻¹ • (Y - yw.1))
    let H : GKEK.Pos d × GKEK.Pos d → ℝ := fun YW =>
      divF (τ * t + (1 - τ) * s, GKEK.Phase.mk YW.1 YW.2) *
        ϕ (hpiDivergenceCutoffMap ε gap τ x YW)
    have hgap1 : 1 ≤ gap := by
      dsimp [gap]
      rcases ht with ⟨htlo, hthi⟩
      rcases hs with ⟨hslo, hshi⟩
      linarith
    have hgap0 : 0 < gap := lt_of_lt_of_le (by norm_num) hgap1
    have hsample := hDivergencePoint.1 t ht s hs τ hτ x hx
    have hsampleInt : IntegrableOn H (Dsp t s τ x) volume := by
      simpa [H, Dsp, B₁, gap, hpiDivergenceCutoffMap, divF] using hsample.1
    have hchange := hpi_integral_trajectory_change ε gap τ hε hε1 hgap1 hτ x hx H
      (by simpa [H, Dsp, B₁, gap, hpiDivergenceCutoffMap, divF] using hsample.1)
    have hginv : gap * gap⁻¹ = 1 := mul_inv_cancel₀ hgap0.ne'
    have hcutoff (yw : GKEK.Pos d × GKEK.Pos d) :
        hpiDivergenceCutoffMap ε gap τ x (T yw) =
          GKEK.Phase.mk yw.2 yw.1 := by
      let Y : GKEK.Pos d := x + ε • yw.2
      have hqscale : (1 - τ) * gap * gap⁻¹ = 1 - τ := by
        rw [mul_assoc, hginv, mul_one]
      have hpscale : τ * gap * gap⁻¹ = τ := by
        rw [mul_assoc, hginv, mul_one]
      have hqarg :
          (yw.1 + τ • (Y - yw.1)) - x +
              ((1 - τ) * gap) • (gap⁻¹ • (Y - yw.1)) = ε • yw.2 := by
        rw [smul_smul, hqscale]
        dsimp [Y]
        module
      have hparg :
          yw.1 + τ • (Y - yw.1) - (τ * gap) • (gap⁻¹ • (Y - yw.1)) = yw.1 := by
        rw [smul_smul, hpscale]
        module
      apply WithLp.ofLp_injective 2
      simp only [hpiDivergenceCutoffMap, T, GKEK.Phase.mk]
      rw [hqarg, hparg, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
    have hpath (yw : GKEK.Pos d × GKEK.Pos d) :
        γ (t, GKEK.Phase.mk x 0) (s, GKEK.Phase.mk yw.1 yw.2) τ =
          (τ * t + (1 - τ) * s, GKEK.Phase.mk (T yw).1 (T yw).2) := by
      apply Prod.ext
      · simp [γ]
        ring
      · rfl
    have hOld :
        (∫ yw in B₁ ×ˢ B₁,
          divF (γ (t, GKEK.Phase.mk x 0)
            (s, GKEK.Phase.mk yw.1 yw.2) τ) *
            ϕ (GKEK.Phase.mk yw.1 yw.2) ∂volume) =
          ∫ yw in B₁ ×ˢ B₁, H (T yw) ∂volume := by
      apply setIntegral_congr_fun
        (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)
      intro yw hyw
      change divF (γ (t, GKEK.Phase.mk x 0)
        (s, GKEK.Phase.mk yw.1 yw.2) τ) * ϕ (GKEK.Phase.mk yw.1 yw.2) = H (T yw)
      rw [hpath yw]
      change divF (τ * t + (1 - τ) * s,
          GKEK.Phase.mk (T yw).1 (T yw).2) * ϕ (GKEK.Phase.mk yw.1 yw.2) =
        divF (τ * t + (1 - τ) * s, GKEK.Phase.mk (T yw).1 (T yw).2) *
          ϕ (hpiDivergenceCutoffMap ε gap τ x (T yw))
      rw [hcutoff]
      exact congrArg (fun a : ℝ =>
        divF (τ * t + (1 - τ) * s, GKEK.Phase.mk (T yw).1 (T yw).2) * a)
        (hϕsymm yw.1 yw.2)
    have hchange' :
        (∫ yw in B₁ ×ˢ B₁, H (T yw) ∂volume) =
          gap ^ d * (ε ^ d)⁻¹ * ∫ YW in Dsp t s τ x, H YW ∂volume := by
      simpa [Dsp, B₁, gap] using hchange.2
    have hrpowNat : (ε ^ d)⁻¹ = ε ^ (-(d : ℝ)) := by
      rw [← Real.rpow_natCast ε d, ← Real.rpow_neg hε.le]
    have hcoeffNonneg : 0 ≤ gap ^ d * (ε ^ d)⁻¹ :=
      mul_nonneg (pow_nonneg hgap0.le _) (inv_nonneg.mpr (pow_nonneg hε.le _))
    calc
      |∫ yw in B₁ ×ˢ B₁,
          divF (γ (t, GKEK.Phase.mk x 0)
            (s, GKEK.Phase.mk yw.1 yw.2) τ) *
            ϕ (GKEK.Phase.mk yw.1 yw.2) ∂volume| =
          |gap ^ d * (ε ^ d)⁻¹ *
            ∫ YW in Dsp t s τ x, H YW ∂volume| := by
          rw [hOld, hchange']
      _ = ε ^ (-(d : ℝ)) *
            (gap ^ d * |∫ YW in Dsp t s τ x, H YW ∂volume|) := by
          rw [abs_mul, abs_of_nonneg hcoeffNonneg, hrpowNat]
          ring
      _ = ε ^ (-(d : ℝ)) *
            ((t - s) ^ d *
              |∫ YW in Dsp t s τ x,
                divF (τ * t + (1 - τ) * s, GKEK.Phase.mk YW.1 YW.2) *
                  ϕ (GKEK.Phase.mk
                    (ε⁻¹ • (YW.1 - x + ((1 - τ) * (t - s)) • YW.2))
                    (YW.1 - (τ * (t - s)) • YW.2)) ∂volume|) := by
          congr 3
  have hBmeas : MeasurableSet B₁ := Metric.isOpen_ball.measurableSet
  have hXint (t : ℝ) (ht : t ∈ Set.Ioc (-1 : ℝ) (-η))
      (s : ℝ) (hs : s ∈ Set.Ioc (-3 : ℝ) (-2)) (τ : ℝ)
      (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
      (∫ x in B₁,
        |∫ yw in B₁ ×ˢ B₁,
          divF (γ (t, GKEK.Phase.mk x 0)
            (s, GKEK.Phase.mk yw.1 yw.2) τ) *
            ϕ (GKEK.Phase.mk yw.1 yw.2) ∂volume| ∂volume) =
        ε ^ (-(d : ℝ)) * ∫ x in B₁,
          (t - s) ^ d *
            |∫ yw in Dsp t s τ x,
              divF (τ * t + (1 - τ) * s, GKEK.Phase.mk yw.1 yw.2) *
                ϕ (GKEK.Phase.mk
                  (ε⁻¹ • (yw.1 - x + ((1 - τ) * (t - s)) • yw.2))
                  (yw.1 - (τ * (t - s)) • yw.2)) ∂volume| ∂volume := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hBmeas] with x hx
    exact hspatial t ht s hs τ hτ x hx
  have hτInt (t : ℝ) (ht : t ∈ Set.Ioc (-1 : ℝ) (-η))
      (s : ℝ) (hs : s ∈ Set.Ioc (-3 : ℝ) (-2)) :
      (∫ τ in Set.Icc (0 : ℝ) 1,
        ∫ x in B₁,
          |∫ yw in B₁ ×ˢ B₁,
            divF (γ (t, GKEK.Phase.mk x 0)
              (s, GKEK.Phase.mk yw.1 yw.2) τ) *
              ϕ (GKEK.Phase.mk yw.1 yw.2) ∂volume| ∂volume ∂volume) =
        ε ^ (-(d : ℝ)) * ∫ τ in Set.Icc (0 : ℝ) 1,
          ∫ x in B₁,
            (t - s) ^ d *
              |∫ yw in Dsp t s τ x,
                divF (τ * t + (1 - τ) * s, GKEK.Phase.mk yw.1 yw.2) *
                  ϕ (GKEK.Phase.mk
                    (ε⁻¹ • (yw.1 - x + ((1 - τ) * (t - s)) • yw.2))
                    (yw.1 - (τ * (t - s)) • yw.2)) ∂volume| ∂volume ∂volume := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    exact hXint t ht s hs τ hτ
  have hsInt (t : ℝ) (ht : t ∈ Set.Ioc (-1 : ℝ) (-η)) :
      (∫ s in Set.Ioc (-3 : ℝ) (-2),
        ∫ τ in Set.Icc (0 : ℝ) 1,
          ∫ x in B₁,
            |∫ yw in B₁ ×ˢ B₁,
              divF (γ (t, GKEK.Phase.mk x 0)
                (s, GKEK.Phase.mk yw.1 yw.2) τ) *
                ϕ (GKEK.Phase.mk yw.1 yw.2) ∂volume| ∂volume ∂volume ∂volume) =
        ε ^ (-(d : ℝ)) * ∫ s in Set.Ioc (-3 : ℝ) (-2),
          ∫ τ in Set.Icc (0 : ℝ) 1,
            ∫ x in B₁,
              (t - s) ^ d *
                |∫ yw in Dsp t s τ x,
                  divF (τ * t + (1 - τ) * s, GKEK.Phase.mk yw.1 yw.2) *
                    ϕ (GKEK.Phase.mk
                      (ε⁻¹ • (yw.1 - x + ((1 - τ) * (t - s)) • yw.2))
                      (yw.1 - (τ * (t - s)) • yw.2)) ∂volume| ∂volume ∂volume ∂volume := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hτInt t ht s hs
  have hparamEq :
      (∫ t in Set.Ioc (-1 : ℝ) (-η),
        ∫ s in Set.Ioc (-3 : ℝ) (-2),
          ∫ τ in Set.Icc (0 : ℝ) 1,
            ∫ x in B₁,
              |∫ yw in B₁ ×ˢ B₁,
                divF (γ (t, GKEK.Phase.mk x 0)
                  (s, GKEK.Phase.mk yw.1 yw.2) τ) *
                  ϕ (GKEK.Phase.mk yw.1 yw.2) ∂volume| ∂volume ∂volume ∂volume ∂volume) =
        ε ^ (-(d : ℝ)) *
          ∫ t in Set.Ioc (-1 : ℝ) (-η),
            ∫ s in Set.Ioc (-3 : ℝ) (-2),
              ∫ τ in Set.Icc (0 : ℝ) 1,
                ∫ x in B₁,
                  (t - s) ^ d *
                    |∫ yw in Dsp t s τ x,
                      divF (τ * t + (1 - τ) * s, GKEK.Phase.mk yw.1 yw.2) *
                        ϕ (GKEK.Phase.mk
                          (ε⁻¹ • (yw.1 - x + ((1 - τ) * (t - s)) • yw.2))
                          (yw.1 - (τ * (t - s)) • yw.2)) ∂volume|
                  ∂volume ∂volume ∂volume ∂volume := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hsInt t ht
  have hFub' : IntegrableOn D E volume ∧
      (∫ z in E, |D z| ∂volume) ≤
        3 * ballMass *
          (∫ t in Set.Ioc (-1 : ℝ) (-η),
            ∫ s in Set.Ioc (-3 : ℝ) (-2),
              ∫ τ in Set.Icc (0 : ℝ) 1,
                ∫ x in B₁,
                  |∫ yw in B₁ ×ˢ B₁,
                    divF (γ (t, GKEK.Phase.mk x 0)
                      (s, GKEK.Phase.mk yw.1 yw.2) τ) *
                      ϕ (GKEK.Phase.mk yw.1 yw.2) ∂volume| ∂volume ∂volume ∂volume ∂volume) := by
    simpa [E, Qpast, D, divF, X, W, γ, B₁, ballMass] using hFub
  refine ⟨hFub'.1, ?_⟩
  have hpow : ε ^ (-(d : ℝ)) / ε ^ 2 = ε ^ (-((d : ℝ) + 2)) := by
    have hneg2 : ε ^ (-2 : ℝ) = (ε ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hε.le]
      congr 1
      exact Real.rpow_natCast ε 2
    calc
      _ = ε ^ (-(d : ℝ)) * ε ^ (-2 : ℝ) := by rw [hneg2, div_eq_mul_inv]
      _ = ε ^ (-(d : ℝ) + (-2 : ℝ)) := by rw [← Real.rpow_add hε]
      _ = _ := by congr 1; ring
  have hballMass : 0 ≤ ballMass := by positivity
  have hFnonneg : 0 ≤ ∫ z in V, ‖F z‖ ∂volume :=
    setIntegral_nonneg_of_ae (ae_of_all _ fun z => norm_nonneg _)
  have hparamBound :
      (∫ t in Set.Ioc (-1 : ℝ) (-η),
        ∫ s in Set.Ioc (-3 : ℝ) (-2),
          ∫ τ in Set.Icc (0 : ℝ) 1,
            ∫ x in B₁,
              (t - s) ^ d *
                |∫ yw in Dsp t s τ x,
                  divF (τ * t + (1 - τ) * s, GKEK.Phase.mk yw.1 yw.2) *
                    ϕ (GKEK.Phase.mk
                      (ε⁻¹ • (yw.1 - x + ((1 - τ) * (t - s)) • yw.2))
                      (yw.1 - (τ * (t - s)) • yw.2)) ∂volume| ∂volume ∂volume ∂volume ∂volume) ≤
        (Cdiv * Cϕ / ε ^ 2) * ∫ z in V, ‖F z‖ ∂volume := by
    simpa [B₁, Dsp, divF] using hOuter'
  have hcoef : 3 * ballMass * ε ^ (-(d : ℝ)) *
      (Cdiv * Cϕ / ε ^ 2) ≤ C * Cϕ * ε ^ (-((d : ℝ) + 2)) := by
    have hbase : 3 * ballMass * Cdiv ≤ C := by
      dsimp [C]
      exact le_max_right _ _
    calc
      _ = (3 * ballMass * Cdiv) * Cϕ * (ε ^ (-(d : ℝ)) / ε ^ 2) := by ring
      _ ≤ C * Cϕ * (ε ^ (-(d : ℝ)) / ε ^ 2) := by
        apply mul_le_mul_of_nonneg_right
        · exact mul_le_mul_of_nonneg_right hbase hCϕ.le
        · exact div_nonneg (Real.rpow_nonneg hε.le _) (sq_nonneg _)
      _ = _ := by rw [hpow]
  have hscaleNonneg : 0 ≤ 3 * ballMass * ε ^ (-(d : ℝ)) :=
    mul_nonneg (mul_nonneg (by norm_num) hballMass) (Real.rpow_nonneg hε.le _)
  calc
    (∫ z in E, |D z| ∂volume) ≤
        3 * ballMass * (ε ^ (-(d : ℝ)) *
          ((Cdiv * Cϕ / ε ^ 2) * ∫ z in V, ‖F z‖ ∂volume)) := by
      rw [hparamEq] at hFub'
      exact hFub'.2.trans
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hparamBound (Real.rpow_nonneg hε.le _))
          (by positivity))
    _ = (3 * ballMass * ε ^ (-(d : ℝ)) *
        (Cdiv * Cϕ / ε ^ 2)) * ∫ z in V, ‖F z‖ ∂volume := by ring
    _ ≤ (C * Cϕ * ε ^ (-((d : ℝ) + 2))) *
        ∫ z in V, ‖F z‖ ∂volume :=
      mul_le_mul_of_nonneg_right hcoef hFnonneg
    _ = _ := by ring

end

end GKEK.Internal.Regularity
