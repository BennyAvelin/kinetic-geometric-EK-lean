/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CgEqTiltedTail
public import GeometricKineticEK.Helper.Diffusive.CgLemFixedComparison
public import GeometricKineticEK.Helper.Diffusive.CgRemNeckReductionDefectTransfer
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsFieldTransverseCutoff
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsWeightVariation
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsPathMass.ChartRemainderLocallyLipschitz
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsPathMass.CutoffDerivativeData
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsPathMass.WeightedLongitudinalDerivativeIntegrable
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsPathMass.WeightedKernelIntegrable
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsPathMass.WeightedKernelSectionBound
public import GeometricKineticEK.Frozen.Defs.Standing

/-!
# Mass of the left cutoff derivative
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped Topology ContDiff

namespace GKEK.Internal.Diffusive

private theorem kineticCsPathRemainderLocallyLipschitz {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar : ℝ) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (hgconv : ConvexOn ℝ Set.univ g) (hGconv : ConvexOn ℝ Set.univ G) :
    LocallyLipschitz (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
      GKEK.ham U (z + P (WithLp.toLp 2 c)) - (Hstar - g c.1 + G c.2)) := by
  have hqLip : LocallyLipschitz (fun x : GKEK.Phase d => x.q) := by
    let L : GKEK.Phase d →L[ℝ] GKEK.Pos d := WithLp.fstL 2 ℝ _ _
    have hL : LocallyLipschitz (fun x : GKEK.Phase d => L x) :=
      L.lipschitzWith.locallyLipschitz
    simpa [L, GKEK.Phase.q] using hL
  have hpLip : LocallyLipschitz (fun x : GKEK.Phase d => x.p) := by
    let L : GKEK.Phase d →L[ℝ] GKEK.Pos d := WithLp.sndL 2 ℝ _ _
    have hL : LocallyLipschitz (fun x : GKEK.Phase d => L x) :=
      L.lipschitzWith.locallyLipschitz
    simpa [L, GKEK.Phase.p] using hL
  have hnorm : LipschitzWith 1 (fun p : GKEK.Pos d => ‖p‖) :=
    LipschitzWith.of_dist_le_mul fun p q => by
      rw [Real.dist_eq]
      simpa [dist_eq_norm] using abs_norm_sub_norm_le p q
  have hkineticLip : LocallyLipschitz (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) := by
    have hnormLip := hnorm.locallyLipschitz.comp hpLip
    have hsquare : ContDiff ℝ 1 (fun t : ℝ => t ^ 2) := by fun_prop
    have hdivide : ContDiff ℝ 1 (fun t : ℝ => t / 2) := by fun_prop
    simpa [Function.comp_def] using
      hdivide.locallyLipschitz.comp (hsquare.locallyLipschitz.comp hnormLip)
  have hhamLip : LocallyLipschitz (GKEK.ham U) := by
    change LocallyLipschitz (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    exact (hUlip.comp hqLip).add hkineticLip
  have hchartLip : LocallyLipschitz
      (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
        z + P (WithLp.toLp 2 c)) := by
    let L : (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) →L[ℝ] GKEK.Phase d :=
      P.toContinuousLinearMap.comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
          (EuclideanSpace ℝ (Fin (2 * d - 1)))).symm.toContinuousLinearMap)
    have hL : LocallyLipschitz (fun c => z + L c) :=
      (LocallyLipschitz.const z).add L.lipschitzWith.locallyLipschitz
    simpa [L, WithLp.prodContinuousLinearEquiv_symm_apply] using hL
  have hfst : LocallyLipschitz
      (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => c.1) := by
    exact (show ContDiff ℝ 1 (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => c.1)
      by fun_prop).locallyLipschitz
  have hsnd : LocallyLipschitz
      (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => c.2) := by
    exact (show ContDiff ℝ 1 (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => c.2)
      by fun_prop).locallyLipschitz
  exact (hhamLip.comp hchartLip).sub
    ((LocallyLipschitz.const Hstar).sub (hgconv.locallyLipschitz.comp hfst) |>.add
      (hGconv.locallyLipschitz.comp hsnd))

private theorem kineticCsConvexProfileAntitoneLeft {g : ℝ → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hg0 : g 0 = 0) (hgnonneg : ∀ s, 0 ≤ g s) :
    AntitoneOn g (Set.Iic 0) := by
  intro x hx y hy hxy
  change x ≤ 0 at hx
  change y ≤ 0 at hy
  by_cases hx0 : x = 0
  · subst x
    have : y = 0 := le_antisymm hy hxy
    subst y
    rfl
  have hxneg : x < 0 := lt_of_le_of_ne hx hx0
  let r : ℝ := y / x
  have hr0 : 0 ≤ r := by
    dsimp [r]
    exact div_nonneg_of_nonpos hy hxneg.le
  have hr1 : r ≤ 1 := by
    dsimp [r]
    exact (div_le_one_of_neg hxneg).2 hxy
  have hrepr : (1 - r) • (0 : ℝ) + r • x = y := by
    dsimp [r]
    field_simp [ne_of_lt hxneg]
    ring
  have hseg : g ((1 - r) • (0 : ℝ) + r • x) ≤ max (g 0) (g x) :=
    hg.le_on_segment' (by simp) (by simp) (by linarith) hr0 (by ring)
  rw [hrepr, hg0, max_eq_right (hgnonneg x)] at hseg
  exact hseg

private theorem kineticCsConvexProfileMonotoneRight {g : ℝ → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hg0 : g 0 = 0) (hgnonneg : ∀ s, 0 ≤ g s) :
    MonotoneOn g (Set.Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  by_cases hy0 : y = 0
  · subst y
    have : x = 0 := le_antisymm hxy hx
    subst x
    rfl
  have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
  let r : ℝ := x / y
  have hr0 : 0 ≤ r := by
    dsimp [r]
    exact div_nonneg hx (le_of_lt hypos)
  have hr1 : r ≤ 1 := by
    dsimp [r]
    exact div_le_one_of_le₀ hxy hypos.le
  have hrepr : (1 - r) • (0 : ℝ) + r • y = x := by
    dsimp [r]
    field_simp [ne_of_gt hypos]
    ring
  have hseg : g ((1 - r) • (0 : ℝ) + r • y) ≤ max (g 0) (g y) :=
    hg.le_on_segment' (by simp) (by simp) (by linarith) hr0 (by ring)
  rw [hrepr, hg0, max_eq_right (hgnonneg y)] at hseg
  exact hseg

private theorem kineticCsCutoffProfileMonotoneLeft {g : ℝ → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hg0 : g 0 = 0) (hgnonneg : ∀ s, 0 ≤ g s)
    (theta : KineticProfileCutoff) {δ : ℝ} (hδ : 0 < δ) :
    MonotoneOn (fun s => theta.toFun (g s / δ)) (Set.Iic 0) := by
  have hmono := kineticCsConvexProfileAntitoneLeft hg hg0 hgnonneg
  intro x hx y hy hxy
  apply theta.antitone
  · exact Set.mem_Ici.mpr (div_nonneg (hgnonneg y) hδ.le)
  · exact Set.mem_Ici.mpr (div_nonneg (hgnonneg x) hδ.le)
  · exact (div_le_div_iff_of_pos_right hδ).2 (hmono hx hy hxy)

private theorem kineticCsCutoffProfileAntitoneRight {g : ℝ → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hg0 : g 0 = 0) (hgnonneg : ∀ s, 0 ≤ g s)
    (theta : KineticProfileCutoff) {δ : ℝ} (hδ : 0 < δ) :
    AntitoneOn (fun s => theta.toFun (g s / δ)) (Set.Ici 0) := by
  have hmono := kineticCsConvexProfileMonotoneRight hg hg0 hgnonneg
  intro x hx y hy hxy
  apply theta.antitone
  · exact Set.mem_Ici.mpr (div_nonneg (hgnonneg x) hδ.le)
  · exact Set.mem_Ici.mpr (div_nonneg (hgnonneg y) hδ.le)
  · exact (div_le_div_iff_of_pos_right hδ).2 (hmono hx hy hxy)

private theorem kineticCsCutoffProfileDerivSigns {g : ℝ → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hg0 : g 0 = 0) (hgnonneg : ∀ s, 0 ≤ g s)
    (theta : KineticProfileCutoff) {δ : ℝ} (hδ : 0 < δ) :
    (∀ s < 0, 0 ≤ deriv (fun t => theta.toFun (g t / δ)) s) ∧
    (∀ s > 0, deriv (fun t => theta.toFun (g t / δ)) s ≤ 0) := by
  constructor
  · intro s hs
    rw [← derivWithin_of_mem_nhds (Iic_mem_nhds hs)]
    exact (kineticCsCutoffProfileMonotoneLeft hg hg0 hgnonneg theta hδ).derivWithin_nonneg
  · intro s hs
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hs)]
    exact (kineticCsCutoffProfileAntitoneRight hg hg0 hgnonneg theta hδ).derivWithin_nonpos

private theorem kineticCsCutoffProfileLocallyLipschitz {g : ℝ → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hgnonneg : ∀ s, 0 ≤ g s)
    (theta : KineticProfileCutoff) {δ : ℝ} (hδ : 0 < δ) :
    LocallyLipschitz (fun s => theta.toFun (g s / δ)) := by
  let f : ℝ → ℝ := fun s => g s / δ
  have hgLip : LocallyLipschitz g := hg.locallyLipschitz
  have hscale : ContDiff ℝ 1 (fun t : ℝ => t / δ) := by fun_prop
  have hfLip : LocallyLipschitz f := by
    simpa [f, Function.comp_def] using hscale.locallyLipschitz.comp hgLip
  have hfcont : Continuous f := hfLip.continuous
  have hfnonneg : ∀ s, f s ∈ Set.Ici (0 : ℝ) := by
    intro s
    exact Set.mem_Ici.mpr (div_nonneg (hgnonneg s) hδ.le)
  have hthetaC1 : ContDiffOn ℝ 1 theta.toFun (Set.Ici (0 : ℝ)) :=
    theta.smooth.of_le (by norm_num)
  have hthetaLip : LocallyLipschitzOn (Set.Ici (0 : ℝ)) theta.toFun :=
    hthetaC1.locallyLipschitzOn (convex_Ici 0)
  intro s
  obtain ⟨Kf, Vf, hVf, hf⟩ := hfLip s
  obtain ⟨Kθ, Vθ, hVθ, hθ⟩ := hthetaLip (hfnonneg s)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hVθ
  let W := Metric.ball (f s) r
  have hW : W ∈ 𝓝 (f s) := Metric.ball_mem_nhds _ hr
  have hpre : f ⁻¹' W ∈ 𝓝 s := hfcont.continuousAt.preimage_mem_nhds hW
  let V := Vf ∩ f ⁻¹' W
  have hV : V ∈ 𝓝 s := inter_mem hVf hpre
  refine ⟨Kθ * Kf, V, hV, ?_⟩
  intro x hx y hy
  have hxVf : x ∈ Vf := hx.1
  have hyVf : y ∈ Vf := hy.1
  have hxf : f x ∈ W := hx.2
  have hyf : f y ∈ W := hy.2
  have hxθ : f x ∈ Vθ := hball ⟨hxf, hfnonneg x⟩
  have hyθ : f y ∈ Vθ := hball ⟨hyf, hfnonneg y⟩
  calc
    edist (theta.toFun (f x)) (theta.toFun (f y)) ≤ Kθ * edist (f x) (f y) :=
      hθ hxθ hyθ
    _ ≤ Kθ * (Kf * edist x y) := by gcongr; exact hf hxVf hyVf
    _ = (Kθ * Kf) * edist x y := by rw [mul_assoc]

private theorem kineticCsCutoffProfileAbsolutelyContinuous {g : ℝ → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hgnonneg : ∀ s, 0 ≤ g s)
    (theta : KineticProfileCutoff) {δ a b : ℝ} (hδ : 0 < δ) (_hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (fun s => theta.toFun (g s / δ)) a b := by
  have hψlip := kineticCsCutoffProfileLocallyLipschitz hg hgnonneg theta hδ
  have hψlipOn : LocallyLipschitzOn (Set.uIcc a b)
      (fun s => theta.toFun (g s / δ)) :=
    (locallyLipschitzOn_univ.mpr hψlip).mono (by simp)
  obtain ⟨K, hK⟩ :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_uIcc hψlipOn
  simpa [Set.uIcc_of_le _hab] using hK.absolutelyContinuousOnInterval

/-- A calculus helper for equation (cp:eq:kinetic-cs-path-mass): if a cutoff rises from zero to one
on the left of zero and is nonincreasing on the right, the positive part of its derivative has unit
mass. -/
theorem kineticCsPathMassUnitDerivativeMass {f : ℝ → ℝ} {a b : ℝ}
    (hACLeft : AbsolutelyContinuousOnInterval f a 0)
    (hACRight : AbsolutelyContinuousOnInterval f 0 b) (ha : a < 0) (hb : 0 < b)
    (hleft : ∀ s, s < 0 → 0 ≤ deriv f s)
    (hright : ∀ s, s > 0 → deriv f s ≤ 0)
    (hfa : f a = 0) (hf0 : f 0 = 1) :
    ∫ s in Set.Ioo a b, max (deriv f s) 0 = 1 := by
  have hab : a ≤ b := le_trans ha.le hb.le
  have hderiv := hACLeft.intervalIntegrable_deriv.trans hACRight.intervalIntegrable_deriv
  have hderivOn : IntegrableOn (deriv f) (Set.Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hderiv
  have hmaxOn : IntegrableOn (fun s => max (deriv f s) 0) (Set.Ioc a b) volume :=
    hderivOn.pos_part
  have hmax : IntervalIntegrable (fun s => max (deriv f s) 0) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hmaxOn
  have hmaxLeftOn : IntegrableOn (fun s => max (deriv f s) 0) (Set.Ioc a 0) volume :=
    hmaxOn.mono_set (by
      intro s hs
      exact ⟨hs.1, le_trans hs.2 hb.le⟩)
  have hmaxRightOn : IntegrableOn (fun s => max (deriv f s) 0) (Set.Ioc 0 b) volume :=
    hmaxOn.mono_set (by
      intro s hs
      exact ⟨lt_trans ha hs.1, hs.2⟩)
  have hmaxLeft : IntervalIntegrable (fun s => max (deriv f s) 0) volume a 0 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mpr hmaxLeftOn
  have hmaxRight : IntervalIntegrable (fun s => max (deriv f s) 0) volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr hmaxRightOn
  have hleftEq : (∫ s in Set.Ioo a 0, max (deriv f s) 0) = f 0 - f a := by
    have hpoint : ∀ s ∈ Set.Ioo a 0, max (deriv f s) 0 = deriv f s := by
      intro s hs
      rw [max_eq_left (hleft s hs.2)]
    rw [setIntegral_congr_fun measurableSet_Ioo hpoint,
      ← integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ha.le]
    exact hACLeft.integral_deriv_eq_sub
  have hrightEq : (∫ s in Set.Ioo 0 b, max (deriv f s) 0) = 0 := by
    calc
      ∫ s in Set.Ioo 0 b, max (deriv f s) 0 =
          ∫ s in Set.Ioo 0 b, (0 : ℝ) := by
            apply setIntegral_congr_fun measurableSet_Ioo
            intro s hs
            change max (deriv f s) 0 = 0
            exact max_eq_right (hright s hs.1)
      _ = 0 := by simp
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hmaxLeft hmaxRight
  have hleftInterval : (∫ s in a..0, max (deriv f s) 0) =
      ∫ s in Set.Ioo a 0, max (deriv f s) 0 := by
    rw [intervalIntegral.integral_of_le ha.le, ← integral_Ioc_eq_integral_Ioo]
  have hrightInterval : (∫ s in 0..b, max (deriv f s) 0) =
      ∫ s in Set.Ioo 0 b, max (deriv f s) 0 := by
    rw [intervalIntegral.integral_of_le hb.le, ← integral_Ioc_eq_integral_Ioo]
  calc
    ∫ s in Set.Ioo a b, max (deriv f s) 0 = ∫ s in a..b, max (deriv f s) 0 := by
      rw [← integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hab]
    _ = (∫ s in a..0, max (deriv f s) 0) + ∫ s in 0..b, max (deriv f s) 0 :=
      hsplit.symm
    _ = (f 0 - f a) + 0 := by rw [hleftInterval, hrightInterval, hleftEq, hrightEq]
    _ = 1 := by rw [hf0, hfa]; norm_num

/-- The defect-transfer estimate and its eventual active-window containment, as used by equation
(cp:eq:kinetic-cs-path-mass). The scale and profile witnesses are the ones selected from the same
diffusive saddle. -/
theorem kineticCsPathMassDefectControl {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (hγ : 0 < γ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hStanding : GKEK.Standing U qa qb)
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY)
    (rtilde : ℝ) (hScale : 0 < rtilde ∧ 100 * rtilde < rstar) :
    let g := selectedSaddleLongitudinalProfile hSaddle
    let G := selectedSaddleTransverseProfile hSaddle
    let R := selectedSaddleRemainder hSaddle
    let delta := selectedSaddleDefectScale hSaddle
    let Y := {y | G y < rtilde}
    let Z := transverseProfileIntegral G Y
    let D := fun ε =>
      ∫ c in ({s | g s < 2 * delta ε} ×ˢ Y),
        Real.exp (-(G c.2 + R c.1 c.2) / ε) *
          |deriv (fun s => R s c.2) c.1|
    Tendsto (fun ε => D ε / (ε * Z ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), 2 * delta ε < rtilde / 8 := by
  have h := (neckReductionDefectTransfer hd U hStanding.lip γ hγ qa qb z n E P Hstar a rstar IY
    hSaddle rtilde hScale).2
  refine ⟨?_, ?_⟩
  · simpa [GKEK.Internal.Diffusive.selectedSaddleRemainder,
      GKEK.Internal.Diffusive.transverseProfileIntegral] using h.1
  · filter_upwards [h.2] with ε hε
    exact hε.1

/-- Eventual positivity of the truncated longitudinal profile mass in equation
(cp:eq:kinetic-cs-path-mass). -/
theorem kineticCsPathMassLongitudinalPos {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (hγ : 0 < γ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hStanding : GKEK.Standing U qa qb)
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY)
    (rtilde : ℝ) (hScale : 0 < rtilde ∧ 100 * rtilde < rstar)
    (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hIY : I = {s | selectedSaddleLongitudinalProfile hSaddle s < 4 * rtilde} ∧
      Y = {y | selectedSaddleTransverseProfile hSaddle y < rtilde})
    (theta : KineticProfileCutoff) :
    let g := selectedSaddleLongitudinalProfile hSaddle
    let delta := selectedSaddleDefectScale hSaddle
    let psi := fun ε s => theta.toFun (g s / delta ε)
    let L := fun ε => ∫ s in I, psi ε s * Real.exp (-g s / ε)
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < L ε := by
  classical
  let g := selectedSaddleLongitudinalProfile hSaddle
  let G := selectedSaddleTransverseProfile hSaddle
  let δ := selectedSaddleDefectScale hSaddle
  let r₀ := selectedSaddleProfileRadius hSaddle
  let ψ := fun ε s => theta.toFun (g s / δ ε)
  let f := fun ε s => ψ ε s * Real.exp (-g s / ε)
  have hprof := selectedSaddleProfileAssumptions hSaddle
  rcases hprof with ⟨hr₀, hgconv, hGconv, hgnonneg⟩
  have hprof4 := selectedSaddleProfileTail4 hSaddle
  rcases hprof4 with ⟨hGnonneg, hg0, hG0, hgbounded⟩
  have h4 := selectedSaddleProfileTail16 hSaddle
  have h4rstar : 4 * rstar < r₀ := by
    simpa only [r₀, selectedSaddleProfileRadius] using h4.1
  have h4rtilde : 4 * rtilde < r₀ := by
    have hrt : rtilde < rstar := by nlinarith [hScale.1, hScale.2]
    nlinarith
  have hIbounded : Bornology.IsBounded I := by
    rw [hIY.1]
    exact hgbounded.subset (fun s hs => lt_trans hs h4rtilde)
  have hgcont : Continuous g := continuousOn_univ.mp (hgconv.continuousOn isOpen_univ)
  have hDefect := kineticCsPathMassDefectControl hd U γ hγ qa qb z n E P Hstar a rstar
    IY hStanding hSaddle rtilde hScale
  have hδspec := selectedSaddleDefectScale_spec hSaddle
  unfold saddleDefectSpec at hδspec
  have hδpos : ∀ ε, 0 < ε → 0 < δ ε := by
    simpa [δ, g] using hδspec.1
  filter_upwards [hDefect.2, self_mem_nhdsWithin] with ε hδsmall hε
  have hδε : 0 < δ ε := hδpos ε hε
  have hδrt : δ ε < 4 * rtilde := by nlinarith
  let A : Set ℝ := {s | g s < δ ε}
  have hAopen : IsOpen A := by
    change IsOpen (g ⁻¹' Set.Iio (δ ε))
    exact isOpen_Iio.preimage hgcont
  have hA0 : (0 : ℝ) ∈ A := by
    change (selectedSaddleLongitudinalProfile hSaddle) 0 < δ ε
    rw [hg0]
    exact hδε
  have hAbounded : Bornology.IsBounded A := by
    apply hgbounded.subset
    intro s hs
    exact lt_trans hs (lt_trans hδrt h4rtilde)
  have hAfinite : volume A ≠ ⊤ := hAbounded.measure_lt_top.ne
  have hApos : 0 < volume A := hAopen.measure_pos volume ⟨0, hA0⟩
  have hIset : I = {s | g s < 4 * rtilde} := by simpa [g] using hIY.1
  have hAsub : A ⊆ I := by
    rw [hIset]
    intro s hs
    exact lt_trans hs hδrt
  have hargcont : Continuous (fun s => g s / δ ε) := by fun_prop
  have hargnonneg : ∀ s, g s / δ ε ∈ Set.Ici (0 : ℝ) := by
    intro s
    exact Set.mem_Ici.mpr (div_nonneg (hgnonneg s) hδε.le)
  have hψcontOn : ContinuousOn (fun s => theta.toFun (g s / δ ε)) Set.univ :=
    theta.smooth.continuousOn.comp hargcont.continuousOn
      (by intro s hs; exact hargnonneg s)
  have hψcont : Continuous (fun s => theta.toFun (g s / δ ε)) :=
    continuousOn_univ.mp hψcontOn
  have hexpcont : Continuous (fun s => Real.exp (-g s / ε)) := by fun_prop
  have hfcont : Continuous (f ε) := by
    change Continuous (fun s => theta.toFun (g s / δ ε) * Real.exp (-g s / ε))
    exact hψcont.mul hexpcont
  have hfNonneg : ∀ s, 0 ≤ f ε s := by
    intro s
    have hθ := theta.range (g s / δ ε) (hargnonneg s)
    exact mul_nonneg hθ.1 (Real.exp_nonneg _)
  have hfLeOne : ∀ s, f ε s ≤ 1 := by
    intro s
    have hθ := theta.range (g s / δ ε) (hargnonneg s)
    have hexp : Real.exp (-g s / ε) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (hgnonneg s)) hε.le)
    calc
      f ε s ≤ 1 * 1 := mul_le_mul hθ.2 hexp (Real.exp_nonneg _) (by norm_num)
      _ = 1 := by ring
  have hfI : IntegrableOn (f ε) I volume := by
    apply IntegrableOn.of_bound hIbounded.measure_lt_top hfcont.aestronglyMeasurable 1
    filter_upwards with s
    rw [Real.norm_eq_abs, abs_of_nonneg (hfNonneg s)]
    exact hfLeOne s
  have hcpos : 0 < Real.exp (-δ ε / ε) := Real.exp_pos _
  have hpoint : ∀ s ∈ A, Real.exp (-δ ε / ε) ≤ f ε s := by
    intro s hs
    change g s < δ ε at hs
    have hgs : 0 ≤ g s := hgnonneg s
    have harg : g s / δ ε ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨hargnonneg s, ?_⟩
      exact (div_le_one_of_le₀ hs.le hδε.le)
    have hθ : theta.toFun (g s / δ ε) = 1 := theta.one _ harg
    have hExp : Real.exp (-δ ε / ε) ≤ Real.exp (-g s / ε) := by
      apply Real.exp_le_exp.mpr
      apply (div_le_div_iff_of_pos_right hε).2
      linarith
    rw [show f ε s = Real.exp (-g s / ε) by simp [f, ψ, hθ]]
    exact hExp
  have hAint : IntegrableOn (f ε) A volume := hfI.mono_set hAsub
  have hAlower : Real.exp (-δ ε / ε) * volume.real A ≤ ∫ s in A, f ε s := by
    have := setIntegral_mono_of_nonneg
      (fun _ _ => (Real.exp_pos _).le) hpoint hAint
    simpa [mul_comm] using this
  have hArealpos : 0 < volume.real A := ENNReal.toReal_pos hApos.ne' hAfinite
  have hlowerpos : 0 < Real.exp (-δ ε / ε) * volume.real A :=
    mul_pos hcpos hArealpos
  have hIgeA : ∫ s in A, f ε s ≤ ∫ s in I, f ε s := by
    apply setIntegral_mono_set hfI
    · exact Filter.Eventually.of_forall fun s => hfNonneg s
    · exact Filter.Eventually.of_forall fun s hs => hAsub hs
  change 0 < ∫ s in I, f ε s
  exact lt_of_lt_of_le hlowerpos (le_trans hAlower hIgeA)

set_option maxHeartbeats 400000 in
-- The fixed-comparison asymptotic uses the cap for this long proof only.
/-- The fixed-comparison estimate for the section weight in equation (cp:eq:kinetic-cs-path-mass).
-/
theorem kineticCsPathMassSectionAsymptotic {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (hγ : 0 < γ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hStanding : GKEK.Standing U qa qb)
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY)
    (rtilde : ℝ) (hScale : 0 < rtilde ∧ 100 * rtilde < rstar)
    (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hY : Y = {y | selectedSaddleTransverseProfile hSaddle y < rtilde})
    (chi : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (hchiSmooth : ContDiff ℝ ∞ chi)
    (hchi : (∀ y, chi y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ y, selectedSaddleTransverseProfile hSaddle y ≤ rtilde / 2 → chi y = 1)) :
    let G := selectedSaddleTransverseProfile hSaddle
    let R := selectedSaddleRemainder hSaddle
    let Z := transverseProfileIntegral G Y
    let S := fun ε => ∫ y in Y, chi y * Real.exp (-(G y + R 0 y) / ε)
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < Z ε) ∧
      Tendsto (fun ε => S ε / Z ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  classical
  have _ := hγ
  let g := Classical.choose (Classical.choose_spec hSaddle.profiles)
  let G := Classical.choose (Classical.choose_spec (Classical.choose_spec hSaddle.profiles))
  let R := fun s y => GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) -
    (Hstar - g s + G y)
  let R0 := fun y => GKEK.ham U (z + P (WithLp.toLp 2 ((0 : ℝ), y))) -
    (Hstar - Classical.choose (Classical.choose_spec hSaddle.profiles) 0 +
      Classical.choose (Classical.choose_spec
        (Classical.choose_spec hSaddle.profiles)) y)
  let r₀ := Classical.choose hSaddle.profiles
  let modulus := Classical.choose (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec hSaddle.profiles)))
  let Z := fun ε : ℝ => ∫ y in Y, Real.exp (-G y / ε)
  let S := fun ε => ∫ y in Y, chi y * Real.exp (-(G y + R 0 y) / ε)
  have hgsel : selectedSaddleLongitudinalProfile hSaddle = g := by
    delta selectedSaddleLongitudinalProfile
    rfl
  have hGsel : selectedSaddleTransverseProfile hSaddle = G := by
    delta selectedSaddleTransverseProfile
    rfl
  have hrsel : selectedSaddleProfileRadius hSaddle = r₀ := by
    delta selectedSaddleProfileRadius
    rfl
  have hRaw := Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec hSaddle.profiles)))
  rcases hRaw with ⟨hr₀, hgconvRaw, hGconvRaw, hgnonneg, hGnonneg,
    hg0, hG0, hgbounded, hGbounded, hHstar, hωmono, hωnonneg, hω0,
    hωsmall, hRprofile, hrs, h4rs, hωscale, hBridge, hGlobal, hDefect⟩
  have hYraw : Y = {y | G y < rtilde} := by rw [hY, hGsel]
  have hYbounded : Bornology.IsBounded Y := by
    rw [hYraw]
    have hrtilde : rtilde < r₀ := by
      have : rtilde < rstar := by nlinarith [hScale.1, hScale.2]
      nlinarith [h4rs]
    apply hGbounded.subset
    intro y hy
    exact lt_trans hy hrtilde
  have hGcont : Continuous G := continuousOn_univ.mp (hGconvRaw.continuousOn isOpen_univ)
  have hYopen : IsOpen Y := by
    rw [hYraw]
    change IsOpen (G ⁻¹' Set.Iio rtilde)
    exact isOpen_Iio.preimage hGcont
  have hYconvex : Convex ℝ Y := by
    rw [hYraw]
    have hsub := hGconvRaw.convex_lt rtilde
    have hset : {x | x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin (2 * d - 1)))) ∧
        G x < rtilde} = {x | G x < rtilde} := by
      ext x
      simp
    rw [← hset]
    exact hsub
  have hRlip : LocallyLipschitz R0 := by
    have hqLip : LocallyLipschitz (fun x : GKEK.Phase d => x.q) := by
      let L : GKEK.Phase d →L[ℝ] GKEK.Pos d := WithLp.fstL 2 ℝ _ _
      have hL : LocallyLipschitz (fun x : GKEK.Phase d => L x) :=
        L.lipschitzWith.locallyLipschitz
      simpa [L, GKEK.Phase.q] using hL
    have hpLip : LocallyLipschitz (fun x : GKEK.Phase d => x.p) := by
      let L : GKEK.Phase d →L[ℝ] GKEK.Pos d := WithLp.sndL 2 ℝ _ _
      have hL : LocallyLipschitz (fun x : GKEK.Phase d => L x) :=
        L.lipschitzWith.locallyLipschitz
      simpa [L, GKEK.Phase.p] using hL
    have hnorm : LipschitzWith 1 (fun p : GKEK.Pos d => ‖p‖) :=
      LipschitzWith.of_dist_le_mul fun p q => by
        rw [Real.dist_eq]
        simpa [dist_eq_norm] using abs_norm_sub_norm_le p q
    have hkineticLip : LocallyLipschitz (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) := by
      have hnormLip := hnorm.locallyLipschitz.comp hpLip
      have hsquare : ContDiff ℝ 1 (fun t : ℝ => t ^ 2) := by fun_prop
      have hdivide : ContDiff ℝ 1 (fun t : ℝ => t / 2) := by fun_prop
      simpa [Function.comp_def] using
        hdivide.locallyLipschitz.comp (hsquare.locallyLipschitz.comp hnormLip)
    have hhamLip : LocallyLipschitz (GKEK.ham U) := by
      change LocallyLipschitz (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
      exact (hStanding.lip.comp hqLip).add hkineticLip
    have hchartLip : LocallyLipschitz
        (fun y : EuclideanSpace ℝ (Fin (2 * d - 1)) =>
          z + P (WithLp.toLp 2 ((0 : ℝ), y))) := by
      let L : EuclideanSpace ℝ (Fin (2 * d - 1)) →L[ℝ] GKEK.Phase d :=
        P.toContinuousLinearMap.comp
          ((WithLp.prodContinuousLinearEquiv 2 ℝ
            ℝ (EuclideanSpace ℝ (Fin (2 * d - 1)))).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.inr ℝ ℝ _))
      have hL : LocallyLipschitz (fun y => z + L y) :=
        (LocallyLipschitz.const z).add L.lipschitzWith.locallyLipschitz
      simpa [L, WithLp.prodContinuousLinearEquiv_symm_apply] using hL
    have hRcont : LocallyLipschitz (fun y : EuclideanSpace ℝ (Fin (2 * d - 1)) =>
        GKEK.ham U (z + P (WithLp.toLp 2 ((0 : ℝ), y))) -
          (Hstar - g 0 + G y)) :=
      (hhamLip.comp hchartLip).sub (LocallyLipschitz.const (Hstar - g 0) |>.add
        (hGconvRaw.locallyLipschitz))
    change LocallyLipschitz (fun y : EuclideanSpace ℝ (Fin (2 * d - 1)) =>
      GKEK.ham U (z + P (WithLp.toLp 2 ((0 : ℝ), y))) -
        (Hstar - g 0 + G y))
    exact hRcont
  have hRcont : Continuous R0 :=
    hRlip.continuous
  have hrtildeLt : rtilde < rstar := by nlinarith [hScale.1, hScale.2]
  have hω0' : modulus 0 = 0 := by
    change Classical.choose (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec hSaddle.profiles))) 0 = 0
    exact hω0
  have hωsmall' : Tendsto (fun t : ℝ => modulus t / t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    change Tendsto (fun t : ℝ =>
      Classical.choose (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec hSaddle.profiles))) t / t)
      (𝓝[>] (0 : ℝ)) (𝓝 0)
    exact hωsmall
  have hg0local : g 0 = 0 := by simpa only [g] using hg0
  have hωg0 : modulus (g 0) = 0 := by rw [hg0local, hω0']
  have hRbound : ∀ y ∈ Y, |R0 y| ≤ G y / 8 := by
    intro y hy
    have hy' : G y < r₀ := by
      rw [hYraw] at hy
      exact lt_trans hy (by
        nlinarith [h4rs])
    have hg' : g 0 < r₀ := by rw [hg0local]; exact hr₀
    have hrem := hRprofile 0 y hg' hy'
    have hrem' : |R0 y| ≤ modulus (g 0) + modulus (G y) := by
      change |GKEK.ham U (z + P (WithLp.toLp 2 ((0 : ℝ), y))) -
        (Hstar - g 0 + G y)| ≤ modulus (g 0) + modulus (G y)
      exact hrem
    have hωle : modulus (G y) ≤ G y / 8 := by
      have hmod := hωscale (G y) ⟨hGnonneg y, by
        rw [hYraw] at hy
        exact le_of_lt (lt_trans hy (by nlinarith [hrtildeLt]))⟩
      exact hmod
    rw [hωg0] at hrem'
    exact le_trans hrem' (by linarith)
  have hRsmall : ∀ η, 0 < η → ∃ tη, 0 < tη ∧
      ∀ y ∈ Y, G y ≤ tη → |R0 y| ≤ η * G y := by
    intro η hη
    have hevent : ∀ᶠ t in 𝓝[>] (0 : ℝ), modulus t / t < η :=
      hωsmall'.eventually (Iio_mem_nhds hη)
    have hevent' : {t | modulus t / t < η} ∈ 𝓝[>] (0 : ℝ) := hevent
    obtain ⟨r, hr, hquot⟩ := (Metric.mem_nhdsWithin_iff).mp hevent'
    refine ⟨r / 2, by linarith, ?_⟩
    intro y hy hGy
    have hy' : G y < r₀ := by
      rw [hYraw] at hy
      exact lt_trans hy (by nlinarith [h4rs])
    have hg' : g 0 < r₀ := by rw [hg0local]; exact hr₀
    have hrem := hRprofile 0 y hg' hy'
    have hrem' : |R0 y| ≤ modulus (g 0) + modulus (G y) := by
      change |GKEK.ham U (z + P (WithLp.toLp 2 ((0 : ℝ), y))) -
        (Hstar - g 0 + G y)| ≤ modulus (g 0) + modulus (G y)
      exact hrem
    have hω : modulus (G y) ≤ η * G y := by
      by_cases hGy0 : G y = 0
      · simp [hGy0, hω0']
      · have hGypos : 0 < G y := lt_of_le_of_ne (hGnonneg y) (Ne.symm hGy0)
        have hGr : G y < r := by linarith [hGy]
        have hquot' : modulus (G y) / G y < η := hquot ⟨by
          simpa [Real.dist_eq, sub_zero, abs_of_pos hGypos] using hGr, hGypos⟩
        exact le_of_lt ((div_lt_iff₀ hGypos).1 hquot')
    rw [hωg0] at hrem'
    exact le_trans hrem' (by linarith)
  have hYzero : (0 : EuclideanSpace ℝ (Fin (2 * d - 1))) ∈ Y := by
    rw [hYraw]
    change G 0 < rtilde
    change (Classical.choose
      (Classical.choose_spec (Classical.choose_spec hSaddle.profiles))) 0 < rtilde
    rw [hG0]
    exact hScale.1
  obtain ⟨c, ε₀, hc, hε₀, hmass, hforall⟩ :=
    fixedComparison Y Set.univ hYopen hYbounded hYconvex hYzero
      isOpen_univ (by simp) convex_univ G hGconvRaw
      (by intro y hy; exact hGnonneg y) hG0
  have hsection := hforall R0
    hRcont.aestronglyMeasurable.restrict hRbound hRsmall
  let A := fun ε : ℝ =>
    ∫ y in Y, |Real.exp (-R0 y / ε) - 1| * Real.exp (-G y / ε)
  let B := fun ε : ℝ =>
    ∫ y in Y,
      (Real.exp (-R0 y / ε) + (Real.exp (-R0 y / ε))⁻¹ - 2) * Real.exp (-G y / ε)
  have hterms : ∀ ε, 0 ≤ A ε ∧ 0 ≤ B ε := by
    intro ε
    constructor
    · apply integral_nonneg
      intro y
      exact mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)
    · apply integral_nonneg
      intro y
      change 0 ≤ (Real.exp (-R0 y / ε) +
        (Real.exp (-R0 y / ε))⁻¹ - 2) * Real.exp (-G y / ε)
      have hinv : (Real.exp (-R0 y / ε))⁻¹ = Real.exp (R0 y / ε) := by
        rw [← Real.exp_neg]
        congr 1
        ring
      rw [hinv]
      have h₁ := Real.add_one_le_exp (-R0 y / ε)
      have h₂ := Real.add_one_le_exp (R0 y / ε)
      have hsum : 2 ≤ Real.exp (-R0 y / ε) + Real.exp (R0 y / ε) := by
        calc
          2 = (-R0 y / ε + 1) + (R0 y / ε + 1) := by ring
          _ ≤ Real.exp (-R0 y / ε) + Real.exp (R0 y / ε) := add_le_add h₁ h₂
      exact mul_nonneg (by linarith) (Real.exp_nonneg _)
  have hsumLimit : Tendsto (fun ε => A ε / Z ε + B ε / Z ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcmp := hsection.2
    change Tendsto (fun ε => A ε / Z ε + B ε / Z ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) at hcmp
    exact hcmp
  have hfirst : Tendsto (fun ε => A ε / Z ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) _ (𝓝 0)) hsumLimit
    · filter_upwards [hsection.1] with ε hZ
      exact div_nonneg (hterms ε).1 hZ.le
    · filter_upwards [hsection.1] with ε hZ
      have hB : 0 ≤ B ε / Z ε := div_nonneg (hterms ε).2 hZ.le
      linarith
  let tail : Set (EuclideanSpace ℝ (Fin (2 * d - 1))) :=
    {y ∈ Y | rtilde / 2 < G y}
  have htailOpen : IsOpen tail := by
    rw [show tail = Y ∩ G ⁻¹' Set.Ioi (rtilde / 2) by ext y; simp [tail]]
    exact hYopen.inter (isOpen_Ioi.preimage hGcont)
  have htailSubset : tail ⊆ Y := fun _ hy => hy.1
  have htailEstimate (ε : ℝ) (hε : 0 < ε) (hZ : 0 < Z ε) :
      (∫ y in tail, Real.exp (-G y / ε)) / Z ε ≤
        (4 : ℝ) ^ (2 * d - 1) * Real.exp (-rtilde / (8 * ε)) := by
    have hGconvY : ConvexOn ℝ Y G := ⟨hYconvex, by
      intro x hx y hy a b ha hb hab
      exact hGconvRaw.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab⟩
    have hGnonnegY : ∀ y ∈ Y, 0 ≤ G y := fun y _ => hGnonneg y
    have hZint : 0 < ∫ y in Y, Real.exp (-G y / ε) := by
      simpa [Z, transverseProfileIntegral] using hZ
    have htail := tiltedTail Y hYopen hYconvex hYzero G hGconvY hGnonnegY hG0
      ε hε hZint
      0 (by norm_num) (rtilde / 2) (half_pos hScale.1)
    have htail' := htail.1.trans htail.2
    have harg : -(rtilde / 2) / (4 * ε) = -rtilde / (8 * ε) := by
      field_simp
      ring
    rw [harg] at htail'
    simpa [tail, Z, transverseProfileIntegral] using htail'
  have hexpTail : Tendsto (fun ε : ℝ => Real.exp (-rtilde / (8 * ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hmul : Tendsto (fun ε : ℝ => (rtilde / 8) * ε⁻¹)
        (𝓝[>] (0 : ℝ)) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop' (div_pos hScale.1 (by norm_num))
    have heq : (fun ε : ℝ => rtilde / (8 * ε)) = fun ε => (rtilde / 8) * ε⁻¹ := by
      funext ε
      by_cases hε : ε = 0
      · simp [hε]
      · field_simp [hε]
    have harg : Tendsto (fun ε : ℝ => rtilde / (8 * ε))
        (𝓝[>] (0 : ℝ)) atTop := by simpa only [heq] using hmul
    have hcomp := Real.tendsto_exp_neg_atTop_nhds_zero.comp harg
    have heq' : (fun ε : ℝ => Real.exp (-rtilde / (8 * ε))) =
        fun ε => Real.exp (-(rtilde / (8 * ε))) := by
      funext ε
      congr 1
      by_cases hε : ε = 0
      · simp [hε]
      · field_simp [hε]
    rw [heq']
    change Tendsto (fun ε : ℝ => Real.exp (-(rtilde / (8 * ε))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) at hcomp
    exact hcomp
  let T := fun ε : ℝ => (∫ y in tail, Real.exp (-G y / ε)) / Z ε
  have htailRatio : Tendsto T (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hupper : Tendsto
        (fun ε : ℝ => (4 : ℝ) ^ (2 * d - 1) * Real.exp (-rtilde / (8 * ε)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      by
        simpa using
          ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (4 : ℝ) ^ (2 * d - 1))
            (𝓝[>] (0 : ℝ)) (𝓝 ((4 : ℝ) ^ (2 * d - 1)))).mul hexpTail)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) _ (𝓝 0))
      (by simpa [T] using hupper)
    · filter_upwards [hsection.1] with ε hZ
      apply div_nonneg
      · apply integral_nonneg
        intro y
        exact Real.exp_nonneg _
      · exact hZ.le
    · filter_upwards [self_mem_nhdsWithin, hsection.1] with ε hε hZ
      exact htailEstimate ε hε (by simpa [Z, transverseProfileIntegral] using hZ)
  let W := fun ε : ℝ => fun y => Real.exp (-G y / ε)
  let Q := fun ε : ℝ => fun y => Real.exp (-R0 y / ε)
  let fS := fun ε : ℝ => fun y => chi y * Q ε y * W ε y
  have hYcompact : IsCompact (closure Y) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hYbounded.closure⟩
  have hIntOn {f : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ} (hf : Continuous f) :
      IntegrableOn f Y volume :=
    hf.continuousOn.integrableOn_of_subset_isCompact hYcompact hYopen.measurableSet
      subset_closure hYbounded.measure_lt_top.ne
  have hWcont (ε : ℝ) : Continuous (W ε) := by
    change Continuous (fun y => Real.exp (-G y / ε))
    fun_prop
  have hQcont (ε : ℝ) : Continuous (Q ε) := by
    change Continuous (fun y => Real.exp (-R0 y / ε))
    fun_prop
  have hfScont (ε : ℝ) : Continuous (fS ε) := by
    exact (hchiSmooth.continuous).mul (hQcont ε) |>.mul (hWcont ε)
  have hZint (ε : ℝ) : IntegrableOn (W ε) Y volume := hIntOn (hWcont ε)
  have hQint (ε : ℝ) : IntegrableOn (Q ε) Y volume := hIntOn (hQcont ε)
  have hfSint (ε : ℝ) : IntegrableOn (fS ε) Y volume := hIntOn (hfScont ε)
  have hTailCut (ε : ℝ) :
      (∫ y in Y, (1 - chi y) * W ε y) = ∫ y in tail, (1 - chi y) * W ε y := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hYopen.measurableSet
      htailSubset ?_
    intro y hy
    have hyY : y ∈ Y := hy.1
    have hnot : ¬ rtilde / 2 < G y := by
      intro h
      exact hy.2 ⟨hy.1, h⟩
    have hGle : G y ≤ rtilde / 2 := le_of_not_gt hnot
    have hchiOne : chi y = 1 := by
      apply hchi.2 y
      simpa [hGsel] using hGle
    simp [hchiOne]
  have htailCutBound (ε : ℝ) (hε : 0 < ε) (hZ : 0 < Z ε) :
      |∫ y in Y, (1 - chi y) * W ε y| / Z ε ≤ T ε := by
    have hpoint : ∀ y ∈ tail, 0 ≤ (1 - chi y) * W ε y ∧
        (1 - chi y) * W ε y ≤ W ε y := by
      intro y hy
      have hchiRange := hchi.1 y
      have hw := Real.exp_nonneg (-G y / ε)
      constructor
      · exact mul_nonneg (sub_nonneg.mpr hchiRange.2) hw
      · have hfac : 1 - chi y ≤ 1 := by linarith [hchiRange.1]
        simpa [W] using mul_le_mul_of_nonneg_right hfac hw
    have hcomp : 0 ≤ ∫ y in tail, (1 - chi y) * W ε y := by
      exact integral_nonneg fun y =>
        mul_nonneg (sub_nonneg.mpr (hchi.1 y).2) (Real.exp_nonneg _)
    have hle : ∫ y in tail, (1 - chi y) * W ε y ≤ ∫ y in tail, W ε y := by
      apply setIntegral_mono_of_nonneg
        (fun y hy => (hpoint y hy).1)
        (fun y hy => (hpoint y hy).2)
        ((hZint ε).mono_set htailSubset)
    rw [hTailCut]
    rw [abs_of_nonneg hcomp]
    exact div_le_div_of_nonneg_right hle hZ.le
  have hdiffLimit : Tendsto (fun ε => |(S ε - Z ε) / Z ε|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hsumLimit' : Tendsto (fun ε => A ε / Z ε + T ε)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by simpa using hfirst.add htailRatio
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) _ (𝓝 0)) hsumLimit'
    · filter_upwards [hsection.1] with ε hZ
      exact abs_nonneg _
    · filter_upwards [self_mem_nhdsWithin, hsection.1] with ε hε hZ
      have hSprod : S ε = ∫ y in Y, fS ε y := by
        apply setIntegral_congr_fun hYopen.measurableSet
        intro y hy
        dsimp [S, fS, Q, W]
        have harg : -(G y + R0 y) / ε = (-R0 y / ε) + (-G y / ε) := by ring
        rw [harg, Real.exp_add]
        ring
      have hfirstFunInt : IntegrableOn
          (fun y => chi y * (Q ε y - 1) * W ε y) Y volume :=
        hIntOn (((hchiSmooth.continuous).mul
          ((hQcont ε).sub continuous_const)).mul (hWcont ε))
      have hcutoffFunInt : IntegrableOn
          (fun y => (1 - chi y) * W ε y) Y volume :=
        hIntOn ((continuous_const.sub hchiSmooth.continuous).mul (hWcont ε))
      have hdiff : S ε - Z ε =
          (∫ y in Y, chi y * (Q ε y - 1) * W ε y) -
            (∫ y in Y, (1 - chi y) * W ε y) := by
        rw [hSprod]
        calc
          (∫ y in Y, fS ε y) - ∫ y in Y, W ε y =
              ∫ y in Y, (fS ε y - W ε y) :=
                (integral_sub (hfSint ε) (hZint ε)).symm
          _ = ∫ y in Y,
              (chi y * (Q ε y - 1) * W ε y - (1 - chi y) * W ε y) := by
                apply setIntegral_congr_fun hYopen.measurableSet
                intro y hy
                dsimp [fS]
                ring
          _ = (∫ y in Y, chi y * (Q ε y - 1) * W ε y) -
                ∫ y in Y, (1 - chi y) * W ε y :=
                  integral_sub hfirstFunInt hcutoffFunInt
      have hboundFunInt : IntegrableOn
          (fun y => |Q ε y - 1| * W ε y) Y volume :=
        hIntOn ((continuous_abs.comp ((hQcont ε).sub continuous_const)).mul (hWcont ε))
      have hfirstInt : |∫ y in Y, chi y * (Q ε y - 1) * W ε y| ≤ A ε := by
        calc
          |∫ y in Y, chi y * (Q ε y - 1) * W ε y|
              ≤ ∫ y in Y, |chi y * (Q ε y - 1) * W ε y| :=
                abs_integral_le_integral_abs
          _ ≤ ∫ y in Y, |Q ε y - 1| * W ε y := by
                exact setIntegral_mono_of_nonneg
                  (fun y _ => abs_nonneg _)
                  (fun y _ => by
                  rw [abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
                  have hχ : |chi y| ≤ 1 := abs_le.mpr
                    ⟨by linarith [(hchi.1 y).1], (hchi.1 y).2⟩
                  have hw : 0 ≤ W ε y := Real.exp_nonneg _
                  calc
                    |chi y| * |Q ε y - 1| * W ε y ≤
                        1 * |Q ε y - 1| * W ε y := by
                          exact mul_le_mul_of_nonneg_right
                            (mul_le_mul_of_nonneg_right hχ (abs_nonneg _)) hw
                    _ = |Q ε y - 1| * W ε y := by ring)
                  hboundFunInt
          _ = A ε := by rfl
      have hsecondInt : |∫ y in Y, (1 - chi y) * W ε y| / Z ε ≤ T ε :=
        htailCutBound ε hε (by simpa [Z] using hZ)
      have hdivtriangle :
          |(S ε - Z ε) / Z ε| ≤ A ε / Z ε + T ε := by
        rw [abs_div, abs_of_pos hZ]
        calc
          |S ε - Z ε| / Z ε ≤
              (|∫ y in Y, chi y * (Q ε y - 1) * W ε y| +
                |∫ y in Y, (1 - chi y) * W ε y|) / Z ε := by
                  gcongr
                  rw [hdiff]
                  exact abs_sub _ _
          _ = |∫ y in Y, chi y * (Q ε y - 1) * W ε y| / Z ε +
                |∫ y in Y, (1 - chi y) * W ε y| / Z ε := by rw [add_div]
          _ ≤ A ε / Z ε + T ε := add_le_add
                (div_le_div_of_nonneg_right hfirstInt hZ.le) hsecondInt
      exact hdivtriangle
  have hratio : Tendsto (fun ε => S ε / Z ε)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro a ha
      have hδ : 0 < 1 - a := by linarith
      have hev := hdiffLimit.eventually (Iio_mem_nhds hδ)
      filter_upwards [hev, hsection.1] with ε hε hZ
      have habs := (abs_lt.mp hε).1
      have hEq : (S ε / Z ε - 1) = (S ε - Z ε) / Z ε := by
        rw [sub_div, div_self (ne_of_gt hZ)]
      linarith [habs, hEq]
    · intro a ha
      have hδ : 0 < a - 1 := by linarith
      have hev := hdiffLimit.eventually (Iio_mem_nhds hδ)
      filter_upwards [hev, hsection.1] with ε hε hZ
      have habs := (abs_lt.mp hε).2
      have hEq : (S ε / Z ε - 1) = (S ε - Z ε) / Z ε := by
        rw [sub_div, div_self (ne_of_gt hZ)]
      linarith [habs, hEq]
  refine ⟨?_, ?_⟩
  · filter_upwards [hsection.1] with ε hε
    simpa [transverseProfileIntegral, hGsel] using hε
  · simpa [S, Z, transverseProfileIntegral, selectedSaddleRemainder, hGsel,
      hgsel, R] using hratio

set_option maxHeartbeats 400000 in
-- This composition combines five calculus and product-integral helpers.
/-- Equation (cp:eq:kinetic-cs-path-mass): the positive derivative mass tracks the reference section
with an error controlled by the selected defect, and both masses have the same normalized limit. -/
theorem kineticCsPathMass {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (hγ : 0 < γ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hStanding : GKEK.Standing U qa qb)
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY)
    (rtilde : ℝ) (hScale : 0 < rtilde ∧ 100 * rtilde < rstar)
    (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hIY : I = {s | selectedSaddleLongitudinalProfile hSaddle s < 4 * rtilde} ∧
      Y = {y | selectedSaddleTransverseProfile hSaddle y < rtilde})
    (theta : KineticProfileCutoff) (sMinus sPlus : ℝ)
    (hEnds : I = Set.Ioo sMinus sPlus ∧
      selectedSaddleLongitudinalProfile hSaddle sMinus = 4 * rtilde ∧
      selectedSaddleLongitudinalProfile hSaddle sPlus = 4 * rtilde)
    (chi : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (hchi : ContDiff ℝ ∞ chi ∧ HasCompactSupport chi ∧ tsupport chi ⊆ Y ∧
      (∀ y, chi y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ y, selectedSaddleTransverseProfile hSaddle y ≤ rtilde / 2 → chi y = 1) ∧
      (∀ y, 3 * rtilde / 4 ≤ selectedSaddleTransverseProfile hSaddle y → chi y = 0)) :
    let g := selectedSaddleLongitudinalProfile hSaddle
    let G := selectedSaddleTransverseProfile hSaddle
    let R := selectedSaddleRemainder hSaddle
    let delta := selectedSaddleDefectScale hSaddle
    let psi := fun ε s => theta.toFun (g s / delta ε)
    let L := fun ε => ∫ s in I, psi ε s * Real.exp (-g s / ε)
    let Z := transverseProfileIntegral G Y
    let D := fun ε =>
      ∫ c in ({s | g s < 2 * delta ε} ×ˢ Y),
        Real.exp (-(G c.2 + R c.1 c.2) / ε) *
          |deriv (fun s => R s c.2) c.1|
    let M := fun ε => ∫ s in I, ∫ y in Y,
      chi y * max (deriv (psi ε) s) 0 *
        Real.exp (-((G y + R s y) / ε))
    let S := fun ε => ∫ y in Y, chi y *
      Real.exp (-((G y + R 0 y) / ε))
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < L ε ∧ 0 < Z ε) ∧
      Tendsto (fun ε => M ε / Z ε) (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), |M ε - S ε| ≤ D ε / ε := by
  classical
  let g := selectedSaddleLongitudinalProfile hSaddle
  let G := selectedSaddleTransverseProfile hSaddle
  let R := selectedSaddleRemainder hSaddle
  let delta := selectedSaddleDefectScale hSaddle
  let psi := fun ε s => theta.toFun (g s / delta ε)
  let L := fun ε => ∫ s in I, psi ε s * Real.exp (-g s / ε)
  let Z := transverseProfileIntegral G Y
  let D := fun ε =>
    ∫ c in ({s | g s < 2 * delta ε} ×ˢ Y),
      Real.exp (-(G c.2 + R c.1 c.2) / ε) *
        |deriv (fun s => R s c.2) c.1|
  let M := fun ε => ∫ s in I, ∫ y in Y,
    chi y * max (deriv (psi ε) s) 0 *
      Real.exp (-((G y + R s y) / ε))
  let S := fun ε => ∫ y in Y, chi y *
    Real.exp (-((G y + R 0 y) / ε))
  rcases hchi with ⟨hchiSmooth, _hchiCompact, _hchiSupport, hchiRange,
    hchiOne, _hchiZero⟩
  have hLpos := kineticCsPathMassLongitudinalPos hd U γ hγ qa qb z n E P Hstar a rstar
    IY hStanding hSaddle rtilde hScale I Y hIY theta
  have hSection := kineticCsPathMassSectionAsymptotic hd U γ hγ qa qb z n E P Hstar a rstar
    IY hStanding hSaddle rtilde hScale Y hIY.2 chi hchiSmooth
      ⟨hchiRange, hchiOne⟩
  have hDefect := kineticCsPathMassDefectControl hd U γ hγ qa qb z n E P Hstar a rstar
    IY hStanding hSaddle rtilde hScale
  obtain ⟨hr₀, hgconv, hGconv, hgNonneg⟩ :=
    selectedSaddleProfileAssumptions hSaddle
  obtain ⟨hGNonneg, hg0, _hG0, hgbounded⟩ := selectedSaddleProfileTail4 hSaddle
  obtain ⟨_hYsublevelBounded, _hHstar, _hmodMonotone, _hmodNonneg⟩ :=
    selectedSaddleProfileTail8 hSaddle
  have h4rstar : 4 * rstar < selectedSaddleProfileRadius hSaddle := by
    simpa only [selectedSaddleProfileRadius] using (selectedSaddleProfileTail16 hSaddle).1
  have hrt : rtilde < rstar := by nlinarith [hScale.1, hScale.2]
  have h4rtilde : 4 * rtilde < selectedSaddleProfileRadius hSaddle := by nlinarith
  have hrtR₀ : rtilde < selectedSaddleProfileRadius hSaddle := by
    nlinarith [h4rtilde, hScale.1]
  have hYprofileBounded : Bornology.IsBounded {y | G y < selectedSaddleProfileRadius hSaddle} := by
    simpa only [G, selectedSaddleTransverseProfile, selectedSaddleProfileRadius] using
      (selectedSaddleProfileTail8 hSaddle).1
  have hg0local : g 0 = 0 := by simpa [g] using hg0
  have hIbounded : Bornology.IsBounded I := by
    rw [hIY.1]
    exact hgbounded.subset (fun s hs => lt_trans hs h4rtilde)
  have hYbounded : Bornology.IsBounded Y := by
    rw [hIY.2]
    exact hYprofileBounded.subset (fun y hy => lt_trans hy hrtR₀)
  have hgcont : Continuous g :=
    continuousOn_univ.mp (hgconv.continuousOn isOpen_univ)
  have hGcont : Continuous G :=
    continuousOn_univ.mp (hGconv.continuousOn isOpen_univ)
  have hIopen : IsOpen I := by
    rw [hIY.1]
    change IsOpen (g ⁻¹' Set.Iio (4 * rtilde))
    exact isOpen_Iio.preimage hgcont
  have hYopen : IsOpen Y := by
    rw [hIY.2]
    change IsOpen (G ⁻¹' Set.Iio rtilde)
    exact isOpen_Iio.preimage hGcont
  have hδspec := selectedSaddleDefectScale_spec hSaddle
  unfold saddleDefectSpec at hδspec
  have hδpos : ∀ ε, 0 < ε → 0 < delta ε := by
    simpa [delta] using hδspec.1
  have hDerivativeData (ε : ℝ) (hε : 0 < ε) :
      AbsolutelyContinuousOnInterval (psi ε) sMinus 0 ∧
        AbsolutelyContinuousOnInterval (psi ε) 0 sPlus ∧
        (∀ s < 0, 0 ≤ deriv (psi ε) s) ∧
        (∀ s > 0, deriv (psi ε) s ≤ 0) := by
    simpa [psi] using
      (kineticCsCutoffProfileDerivativeData hgconv hg0 hgNonneg theta
        (hδpos ε hε) (a := sMinus) (b := sPlus))
  have hsZero : (0 : ℝ) ∈ I := by
    rw [hIY.1]
    change g 0 < 4 * rtilde
    rw [hg0local]
    linarith [hScale.1]
  have hsMinus0 : sMinus < 0 := by rw [hEnds.1] at hsZero; exact hsZero.1
  have hs0Plus : 0 < sPlus := by rw [hEnds.1] at hsZero; exact hsZero.2
  have hsMinusPlus : sMinus < sPlus := lt_trans hsMinus0 hs0Plus
  have hunit : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∫ s in I, max (deriv (psi ε) s) 0 = 1 := by
    filter_upwards [hDefect.2, self_mem_nhdsWithin] with ε hδsmall hε
    have hδε := hδpos ε hε
    obtain ⟨hACLeft, hACRight, hleft, hright⟩ := hDerivativeData ε hε
    have hleftEnd : psi ε sMinus = 0 := by
      change theta.toFun (g sMinus / delta ε) = 0
      have harg : 2 ≤ g sMinus / delta ε := by
        rw [show g sMinus = 4 * rtilde by simpa [g] using hEnds.2.1]
        apply (le_div_iff₀ hδε).2
        nlinarith [hδsmall, hScale.1]
      exact theta.zero _ harg
    have hmid : psi ε 0 = 1 := by
      change theta.toFun (g 0 / delta ε) = 1
      rw [hg0local]
      exact theta.one _ ⟨by norm_num, by norm_num⟩
    have hmass := kineticCsPathMassUnitDerivativeMass
      hACLeft hACRight hsMinus0 hs0Plus hleft hright hleftEnd hmid
    simpa [hEnds.1, psi] using hmass
  have hpsiIntervalInt (ε : ℝ) (hε : 0 < ε) :
      IntegrableOn (fun s => max (deriv (psi ε) s) 0) I volume := by
    have hAC := kineticCsCutoffProfileAbsolutelyContinuous hgconv hgNonneg theta
      (hδpos ε hε) hsMinusPlus.le
    have hderivIoc : IntegrableOn (fun s => max (deriv (psi ε) s) 0)
        (Set.Ioc sMinus sPlus) volume := by
      change Integrable (fun s => max (deriv (psi ε) s) 0)
        (volume.restrict (Set.Ioc sMinus sPlus))
      simpa [psi, g] using hAC.intervalIntegrable_deriv.1.pos_part
    rw [hEnds.1]
    exact hderivIoc.mono_set (by
      intro s hs
      exact ⟨hs.1, hs.2.le⟩)
  have hRlip : LocallyLipschitz
      (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => R c.1 c.2) := by
    have hcore := kineticCsChartRemainderLocallyLipschitz U hStanding.lip z P Hstar
      g G hgconv hGconv
    simpa [R, selectedSaddleRemainder] using hcore
  have hRcont : Continuous
      (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => R c.1 c.2) := hRlip.continuous
  have hSectionRatioEq (ε : ℝ) : S ε / Z ε =
      (∫ y in Y, chi y * Real.exp ((-R 0 y + -G y) / ε)) /
        transverseProfileIntegral G Y ε := by
    simp only [S, Z]
    apply congrArg (fun t : ℝ => t / transverseProfileIntegral G Y ε)
    apply integral_congr_ae
    filter_upwards [] with y
    congr 2
    ring
  have hSectionRatioRaw : Tendsto
      (fun ε => (∫ y in Y, chi y * Real.exp ((-R 0 y + -G y) / ε)) /
        transverseProfileIntegral G Y ε)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa [Z, G, R, neg_div] using hSection.2
  have hSratio : Tendsto (fun ε => S ε / Z ε)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [hSectionRatioEq] using hSectionRatioRaw
  have hDefectRatio : Tendsto (fun ε => D ε / (ε * Z ε))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [D, Z, g, G, R, delta, hIY.2, neg_div] using hDefect.1
  have hPathError : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |M ε - S ε| ≤ D ε / ε := by
    filter_upwards [hunit, hDefect.2, self_mem_nhdsWithin] with ε hmass hδsmall hε
    let A : Set ℝ := {s | g s < 2 * delta ε}
    let p : ℝ → ℝ := fun s => max (deriv (psi ε) s) 0
    let F : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun c =>
      Real.exp ((-R c.1 c.2 + -G c.2) / ε)
    let B : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun c =>
      F c * |deriv (fun s => R s c.2) c.1|
    have hAmeas : MeasurableSet A := by
      change MeasurableSet (g ⁻¹' Set.Iio (2 * delta ε))
      exact (isOpen_Iio.preimage hgcont).measurableSet
    have hAbounded : Bornology.IsBounded A := by
      apply hgbounded.subset
      intro s hs
      change g s < 2 * delta ε at hs
      have h2δr₀ : 2 * delta ε < selectedSaddleProfileRadius hSaddle :=
        lt_trans hδsmall (lt_trans (by nlinarith [hScale.1]) hrtR₀)
      exact lt_trans hs h2δr₀
    have hFcont : Continuous F := by
      dsimp [F]
      fun_prop
    have hFsource (s : ℝ) (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
        F (s, y) = Real.exp (-((G y + R s y) / ε)) := by
      dsimp [F]
      congr 1
      ring
    have hBint : IntegrableOn B (A ×ˢ Y) volume := by
      exact kineticCsWeightedLongitudinalDerivativeIntegrable hAbounded hYbounded
        F R hFcont (by simpa [R] using hRlip)
    have hKernelInt := kineticCsWeightedKernelIntegrable hIopen.measurableSet hIbounded
      hYopen.measurableSet hYbounded p (hpsiIntervalInt ε (by simpa using hε))
      chi hchiSmooth.continuous.measurable
      (fun y hy => hchiRange y) F hFcont
    have hBnonneg : ∀ᵐ y ∂(volume.restrict Y),
        ∀ᵐ t ∂(volume.restrict A), 0 ≤ B (t, y) := by
      filter_upwards [] with y
      filter_upwards [] with t
      positivity
    have hvariation := kineticCsWeightVariation hd U hStanding.lip γ hγ qa qb z n E P
      Hstar a rstar IY hSaddle rtilde ε hScale (by simpa using hε) I Y hIY
      sMinus sPlus hEnds theta
    have hSegment : ∀ y ∈ Y, ∀ s ∈ I, p s ≠ 0 →
        Set.Icc (min 0 s) (max 0 s) ⊆ A := by
      intro y hy s hs hp
      have hderiv : deriv (psi ε) s ≠ 0 := by
        intro hz
        apply hp
        simp [p, hz]
      change Set.Icc (min 0 s) (max 0 s) ⊆ {t | g t < 2 * delta ε}
      simpa [g, delta, psi] using hvariation.1 y hy s hs hderiv
    have hVariation : ∀ y ∈ Y, ∀ s ∈ I, p s ≠ 0 →
        |F (s, y) - F (0, y)| ≤ ε⁻¹ *
          ∫ t in Set.Icc (min 0 s) (max 0 s), B (t, y) := by
      intro y hy s hs hp
      simpa [F, B, g, G, R, delta, psi] using hvariation.2 y hy s hs
    have hmass' : (∫ s in I, p s) = 1 := by simpa [p] using hmass
    have hbound := kineticCsWeightedKernelSectionBound hIopen.measurableSet
      hYopen.measurableSet p (hpsiIntervalInt ε (by simpa using hε))
      (fun s _ => le_max_right _ _) hmass' chi
      (fun y hy => hchiRange y) F B ε (by simpa using hε)
      hKernelInt.1 hKernelInt.2 hBint hBnonneg hSegment hVariation
    simpa [M, S, D, A, p, F, B, R, G, g, delta, psi, hFsource] using hbound
  have hNormalizedError : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |M ε / Z ε - S ε / Z ε| ≤ D ε / (ε * Z ε) := by
    filter_upwards [hPathError, hSection.1, self_mem_nhdsWithin] with ε herror hZ hε
    have hεpos : 0 < ε := by simpa using hε
    calc
      |M ε / Z ε - S ε / Z ε| = |M ε - S ε| / Z ε := by
        rw [← sub_div, abs_div, abs_of_pos hZ]
      _ ≤ (D ε / ε) / Z ε := div_le_div_of_nonneg_right herror hZ.le
      _ = D ε / (ε * Z ε) := by
        field_simp [ne_of_gt hεpos, ne_of_gt hZ]
  have hNormDiff : Tendsto (fun ε => |M ε / Z ε - S ε / Z ε|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hNormalizedError hDefectRatio
  have hDiff : Tendsto (fun ε => M ε / Z ε - S ε / Z ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa [Real.norm_eq_abs] using hNormDiff
  have hMratio : Tendsto (fun ε => M ε / Z ε)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [sub_add_cancel, zero_add] using hDiff.add hSratio
  refine ⟨?_, hMratio, hPathError⟩
  filter_upwards [hLpos, hSection.1] with ε hL hZ
  exact ⟨hL, hZ⟩


end GKEK.Internal.Diffusive

end
