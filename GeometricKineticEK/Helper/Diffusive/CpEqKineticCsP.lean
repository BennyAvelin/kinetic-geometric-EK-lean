/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsPathIbp
public import GeometricKineticEK.Helper.Diffusive.ThmEkGeometricCapacityDirectDefectError
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsPathMass
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsPathAccessError
public import GeometricKineticEK.Helper.Diffusive.ThmEkGeometricCapacityTransverseTailError
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsNorm
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsModelIntegrals

/-! Equation (cp:eq:kinetic-cs-P): asymptotics of the first pairing. -/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal ContDiff

namespace GKEK.Internal.Diffusive

/-- An iterated integral of an integrable function over a product set is the set integral over
the product. -/
private theorem kineticCsP_iter_eq {m : ℕ} {I : Set ℝ} {S : Set (EuclideanSpace ℝ (Fin m))}
    {f : ℝ × EuclideanSpace ℝ (Fin m) → ℝ} (hf : IntegrableOn f (I ×ˢ S) volume) :
    ∫ s in I, ∫ y in S, f (s, y) ∂volume ∂volume = ∫ p in I ×ˢ S, f p ∂volume := by
  have hf' : Integrable f ((volume.restrict I).prod (volume.restrict S)) := by
    simpa [IntegrableOn, Measure.prod_restrict, Measure.volume_eq_prod] using hf
  calc _ = ∫ p, f p ∂((volume.restrict I).prod (volume.restrict S)) :=
        (MeasureTheory.integral_prod f hf').symm
    _ = _ := by simp [Measure.prod_restrict, Measure.volume_eq_prod]

/-- Splitting of the first pairing integral into the left-cutoff main term, the low-transverse
replacement error and the high-transverse replacement error. -/
private theorem kineticCsP_decompose {m : ℕ} {I : Set ℝ}
    {Y Y₁ Y₂ : Set (EuclideanSpace ℝ (Fin m))} (hI : MeasurableSet I)
    (hY₂ : MeasurableSet Y₂)
    (hYeq : Y = Y₁ ∪ Y₂) (hdisj : Disjoint Y₁ Y₂) (ψ : ℝ → ℝ)
    (hψneg : ∀ s < 0, 0 ≤ deriv ψ s) (hψpos : ∀ s > 0, deriv ψ s ≤ 0)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ∀ y, 0 ≤ χ y)
    (w : ℝ × EuclideanSpace ℝ (Fin m) → ℝ) (hw : ∀ p, 0 < w p)
    (hh : ℝ × EuclideanSpace ℝ (Fin m) → ℝ) (hhm : Measurable hh)
    (hhr : ∀ p, hh p ∈ Set.Icc (0 : ℝ) 1)
    (ha : IntegrableOn (fun p => χ p.2 * deriv ψ p.1 * w p) (I ×ˢ Y) volume) :
    (∫ s in I, ∫ y in Y, χ y * deriv ψ s * w (s, y) * hh (s, y)) =
      (∫ s in I, ∫ y in Y, χ y * max (deriv ψ s) 0 * w (s, y)) +
      (∫ s in I, ∫ y in Y₁, χ y * deriv ψ s * w (s, y) *
          (hh (s, y) - if s < 0 then 1 else 0)) +
      (∫ s in I, ∫ y in Y₂, χ y * deriv ψ s * w (s, y) *
          (hh (s, y) - if s < 0 then 1 else 0)) ∧
    |∫ s in I, ∫ y in Y₁, χ y * deriv ψ s * w (s, y) *
          (hh (s, y) - if s < 0 then 1 else 0)| ≤
      ∫ s in I, ∫ y in Y₁, χ y * |deriv ψ s| * w (s, y) *
          |hh (s, y) - if s < 0 then 1 else 0| := by
  classical
  let V := EuclideanSpace ℝ (Fin m)
  let a : ℝ × V → ℝ := fun p => χ p.2 * deriv ψ p.1 * w p
  let ind : ℝ × V → ℝ := fun p => if p.1 < 0 then 1 else 0
  let u : ℝ × V → ℝ := fun p => hh p - ind p
  have hindm : Measurable ind :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_const)
      measurable_const measurable_const
  have hindb : ∀ p, ‖ind p‖ ≤ 1 := by
    intro p
    by_cases hp : p.1 < 0 <;> simp [ind, hp]
  have hum : Measurable u := hhm.sub hindm
  have hub : ∀ p, ‖u p‖ ≤ 1 := by
    intro p
    obtain ⟨h0, h1⟩ := hhr p
    by_cases hp : p.1 < 0
    · simp only [u, ind, hp, ite_true, Real.norm_eq_abs]
      rw [abs_le]; constructor <;> linarith
    · simp only [u, ind, hp, ite_false, Real.norm_eq_abs]
      rw [abs_le]; constructor <;> linarith
  have hhb : ∀ p, ‖hh p‖ ≤ 1 := by
    intro p
    obtain ⟨h0, h1⟩ := hhr p
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have h1 : IntegrableOn (fun p => a p * hh p) (I ×ˢ Y) volume :=
    ha.mul_bdd (c := 1) hhm.aestronglyMeasurable (ae_of_all _ hhb)
  have h2 : IntegrableOn (fun p => a p * ind p) (I ×ˢ Y) volume :=
    ha.mul_bdd (c := 1) hindm.aestronglyMeasurable (ae_of_all _ hindb)
  have h3 : IntegrableOn (fun p => a p * u p) (I ×ˢ Y) volume :=
    ha.mul_bdd (c := 1) hum.aestronglyMeasurable (ae_of_all _ hub)
  have hY₁sub : I ×ˢ Y₁ ⊆ I ×ˢ Y := Set.prod_mono subset_rfl (hYeq ▸ subset_union_left)
  have hY₂sub : I ×ˢ Y₂ ⊆ I ×ˢ Y := Set.prod_mono subset_rfl (hYeq ▸ subset_union_right)
  have h31 := h3.mono_set hY₁sub
  have h32 := h3.mono_set hY₂sub
  -- the main term
  have hmain : (∫ s in I, ∫ y in Y, χ y * max (deriv ψ s) 0 * w (s, y)) =
      ∫ p in I ×ˢ Y, a p * ind p ∂volume := by
    rw [← kineticCsP_iter_eq h2]
    apply integral_congr_ae
    have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ 0 := by
      simp [ae_iff]
    filter_upwards [ae_restrict_of_ae hne] with s hs
    congr 1
    funext y
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · simp only [a, ind, hlt, ite_true, mul_one]
      rw [max_eq_left (hψneg s hlt)]
    · simp only [a, ind, not_lt.2 hgt.le, ite_false, mul_zero]
      rw [max_eq_right (hψpos s hgt)]
      ring
  have hsplit : (∫ p in I ×ˢ Y, a p * u p ∂volume) =
      (∫ p in I ×ˢ Y₁, a p * u p ∂volume) + ∫ p in I ×ˢ Y₂, a p * u p ∂volume := by
    have hunion : I ×ˢ Y = I ×ˢ Y₁ ∪ I ×ˢ Y₂ := by rw [hYeq, Set.prod_union]
    rw [hunion]
    exact setIntegral_union (Set.disjoint_left.2 fun p hp hq =>
        Set.disjoint_left.1 hdisj hp.2 hq.2) (hI.prod hY₂) h31 h32
  have e1 : (∫ s in I, ∫ y in Y, χ y * deriv ψ s * w (s, y) * hh (s, y)) =
      ∫ p in I ×ˢ Y, a p * hh p ∂volume := kineticCsP_iter_eq h1
  have e2 : (∫ p in I ×ˢ Y, a p * hh p ∂volume) =
      (∫ p in I ×ˢ Y, a p * ind p ∂volume) + ∫ p in I ×ˢ Y, a p * u p ∂volume := by
    rw [← integral_add h2 h3]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [u]
    ring
  have e3 : (∫ s in I, ∫ y in Y₁, χ y * deriv ψ s * w (s, y) *
      (hh (s, y) - if s < 0 then 1 else 0)) = ∫ p in I ×ˢ Y₁, a p * u p ∂volume :=
    kineticCsP_iter_eq h31
  have e4 : (∫ s in I, ∫ y in Y₂, χ y * deriv ψ s * w (s, y) *
      (hh (s, y) - if s < 0 then 1 else 0)) = ∫ p in I ×ˢ Y₂, a p * u p ∂volume :=
    kineticCsP_iter_eq h32
  have e5 : ∀ p, ‖a p * u p‖ = χ p.2 * |deriv ψ p.1| * w p * |u p| := by
    intro p
    simp only [a, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ p.2), abs_of_pos (hw p)]
  have h5 : IntegrableOn (fun p => χ p.2 * |deriv ψ p.1| * w p * |u p|) (I ×ˢ Y₁) volume := by
    have := h31.norm
    simp only [e5] at this
    exact this
  have e6 : (∫ s in I, ∫ y in Y₁, χ y * |deriv ψ s| * w (s, y) *
      |hh (s, y) - if s < 0 then 1 else 0|) =
      ∫ p in I ×ˢ Y₁, χ p.2 * |deriv ψ p.1| * w p * |u p| ∂volume :=
    kineticCsP_iter_eq h5
  refine ⟨?_, ?_⟩
  · calc _ = ∫ p in I ×ˢ Y, a p * hh p ∂volume := e1
      _ = (∫ p in I ×ˢ Y, a p * ind p ∂volume) + ∫ p in I ×ˢ Y, a p * u p ∂volume := e2
      _ = (∫ p in I ×ˢ Y, a p * ind p ∂volume) + ((∫ p in I ×ˢ Y₁, a p * u p ∂volume) +
          ∫ p in I ×ˢ Y₂, a p * u p ∂volume) := by rw [hsplit]
      _ = _ := by rw [e3, e4, hmain]; ring
  · rw [e3, e6]
    have := norm_integral_le_integral_norm (μ := volume.restrict (I ×ˢ Y₁))
      (fun p => a p * u p)
    simp only [Real.norm_eq_abs, e5] at this
    exact this

/-- Algebraic assembly of the first pairing: the exact decomposition
`P = W M + Tl + Jt - J` with the normalized limits gives the stated asymptotic form. -/
private theorem kineticCsP_combine {Pv Kf cf Lf If Zf Mf Wf Jf Jt Tl Bf : ℝ → ℝ}
    (hP : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Pv ε = Wf ε * Mf ε + Tl ε + Jt ε - Jf ε)
    (hWM : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Wf ε * Mf ε = Kf ε * ((If ε / Lf ε) * (Mf ε / Zf ε)))
    (hKc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < Kf ε ∧ 0 < cf ε)
    (hLI : Tendsto (fun ε => Lf ε / If ε) (𝓝[>] (0 : ℝ)) (𝓝 1))
    (hMZ : Tendsto (fun ε => Mf ε / Zf ε) (𝓝[>] (0 : ℝ)) (𝓝 1))
    (hJ : Tendsto (fun ε => |Jf ε| / Kf ε) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hJt : Tendsto (fun ε => |Jt ε| / Kf ε) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hB : Tendsto Bf (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hTl : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |Tl ε| ≤ Bf ε * Real.sqrt (Kf ε * cf ε)) :
    ∃ e₁ e₂ : ℝ → ℝ, Tendsto e₁ (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Tendsto e₂ (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Pv ε = Kf ε + e₁ ε * Kf ε + e₂ ε * Real.sqrt (Kf ε * cf ε) := by
  have hIL : Tendsto (fun ε => If ε / Lf ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa [inv_div] using hLI.inv₀ one_ne_zero
  have hnorm : ∀ {F : ℝ → ℝ}, Tendsto (fun ε => |F ε| / Kf ε) (𝓝[>] (0 : ℝ)) (𝓝 0) →
      Tendsto (fun ε => F ε / Kf ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    intro F hF
    refine (tendsto_zero_iff_abs_tendsto_zero _).2 (hF.congr' ?_)
    filter_upwards [hKc] with ε hε
    simp only [Function.comp_apply]
    rw [abs_div, abs_of_pos hε.1]
  have hJ' := hnorm hJ
  have hJt' := hnorm hJt
  refine ⟨fun ε => (If ε / Lf ε) * (Mf ε / Zf ε) - 1 + (Jt ε - Jf ε) / Kf ε,
    fun ε => Tl ε / Real.sqrt (Kf ε * cf ε), ?_, ?_, ?_⟩
  · have := ((hIL.mul hMZ).sub_const 1).add (hJt'.sub hJ')
    simpa [sub_div] using this
  · refine squeeze_zero_norm' ?_ hB
    filter_upwards [hTl, hKc] with ε hε hK
    have hs : 0 < Real.sqrt (Kf ε * cf ε) := Real.sqrt_pos.2 (mul_pos hK.1 hK.2)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hs, div_le_iff₀ hs]
    exact hε
  · filter_upwards [hP, hWM, hKc] with ε hP hWM hK
    have hs : 0 < Real.sqrt (Kf ε * cf ε) := Real.sqrt_pos.2 (mul_pos hK.1 hK.2)
    rw [hP, hWM]
    field_simp [hK.1.ne', hs.ne']
    ring

set_option linter.unusedVariables false in
/-- Equation (cp:eq:kinetic-cs-P). The first pairing of the kinetic trial field with the selected
forward potential satisfies `P_ε = K_ε + o(K_ε) + o(1) √(K_ε c_ε)` as `ε ↓ 0`. -/
theorem kineticCsPAsymptotic {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ)
    (γ a : ℝ)
    (hγ : 0 < γ)
    (qa qb : GKEK.Pos d)
    (hStanding : GKEK.Standing U qa qb)
    (lam : ℝ)
    (hLevel : GKEK.IsLevel U qa qb lam)
    (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B)
    (hAB : Disjoint A B)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar rstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY)
    (hTerminalPlacement : Disjoint (A ∪ B) (closure ((fun c => z + P c) '' ((WithLp.toLp 2) '' (IY.1
      ×ˢ IY.2)))) ∧ ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hstar - rstar)
    (etaA etaB : ℝ → Measure (GKEK.Phase d))
    (hSource : ∀ ε, 0 < ε → GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
      (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) (etaA ε) (etaB ε))
    (rtilde : ℝ)
    (hScale : 0 < rtilde ∧ 100 * rtilde < rstar)
    (I : Set ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (phi₀ : ℝ → ℝ)
    (scMinus scPlus : ℝ)
    (N : Set (GKEK.Phase d))
    (hAccess : GKEK.Internal.Diffusive.AccessGeometry U z P
      (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle)
      (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) rtilde Hstar I Y N A B phi₀
      scMinus scPlus)
    (hIY : I = {s | (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle) s < 4 *
      rtilde} ∧ Y = {y | (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) y <
      rtilde})
    (theta : GKEK.Internal.Diffusive.KineticProfileCutoff)
    (sMinus sPlus : ℝ)
    (hEnds : I = Set.Ioo sMinus sPlus ∧ (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile
      hSaddle) sMinus = 4 * rtilde ∧ (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile
      hSaddle) sPlus = 4 * rtilde)
    (chi : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (hchi : ContDiff ℝ ∞ chi ∧ HasCompactSupport chi ∧ tsupport chi ⊆ Y ∧ (∀ y, chi y ∈ Set.Icc (0 :
      ℝ) 1) ∧ (∀ y, (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) y ≤ rtilde / 2
      → chi y = 1) ∧ (∀ y, 3 * rtilde / 4 ≤ (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile
      hSaddle) y → chi y = 0)) :
    let g := GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle
    let G := GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle
    let R := GKEK.Internal.Diffusive.selectedSaddleRemainder hSaddle
    let delta := GKEK.Internal.Diffusive.selectedSaddleDefectScale hSaddle
    let profiles := fun ε => GKEK.Internal.Diffusive.kineticCsProfileTerms theta g delta I sMinus
      sPlus ε
    let fLong := fun ε => (profiles ε).2.2
    let x := fun ε => GKEK.Internal.Diffusive.kineticCsField z P I Y chi (fLong ε) n
    let h := fun ε => GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
    let K := fun ε => GKEK.Internal.Diffusive.modelCapacity ε a Hstar
      (GKEK.Internal.Diffusive.transverseProfileIntegral G Y ε)
      (GKEK.Internal.Diffusive.profileIntegral g I ε)
    let c := fun ε => ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A (etaA ε))
    let Pval := fun ε => -ε * ∫ v, h ε v * GKEK.Internal.Assembly.weakPhaseDivergence (fun v =>
      GKEK.gibbsDensity U ε v • GKEK.Mγ γ (x ε v)) v ∂volume
    ∃ e₁ e₂ : ℝ → ℝ, Tendsto e₁ (𝓝[>] (0 : ℝ)) (𝓝 0) ∧ Tendsto e₂ (𝓝[>] (0 : ℝ)) (𝓝 0) ∧ ∀ᶠ ε in
      𝓝[>] (0 : ℝ), Pval ε = K ε + e₁ ε * K ε + e₂ ε * Real.sqrt (K ε * c ε) := by
  classical
  intro g G R delta profiles fLong x h K c Pval
  have hUlip : LocallyLipschitz U := hStanding.lip
  obtain ⟨-, hnp, -, hadef, -⟩ := hSaddle.chart
  have ha : 0 < a := by
    rw [hadef]
    exact mul_pos hγ (pow_pos (norm_pos_iff.2 hnp) 2)
  obtain ⟨hr₀, hgconv, hGconv, hgnn⟩ := selectedSaddleProfileAssumptions hSaddle
  obtain ⟨hGnn, hg0, hG0, hgbounded⟩ := selectedSaddleProfileTail4 hSaddle
  obtain ⟨hGBoundedRaw, -, -, -⟩ := selectedSaddleProfileTail8 hSaddle
  obtain ⟨h4rRaw, -, -, -⟩ := selectedSaddleProfileTail16 hSaddle
  have hGBounded : Bornology.IsBounded {y | G y < selectedSaddleProfileRadius hSaddle} := by
    simpa only [G, selectedSaddleProfileRadius, selectedSaddleTransverseProfile] using
      hGBoundedRaw
  have h4r : 4 * rstar < selectedSaddleProfileRadius hSaddle := by
    simpa only [selectedSaddleProfileRadius] using h4rRaw
  have h4t : 4 * rtilde < selectedSaddleProfileRadius hSaddle := by
    nlinarith [hScale.1, hScale.2, h4r]
  have hrtR : rtilde < selectedSaddleProfileRadius hSaddle := by linarith [hScale.1]
  have hgcont : Continuous g := continuousOn_univ.mp (hgconv.continuousOn isOpen_univ)
  have hGcont : Continuous G := continuousOn_univ.mp (hGconv.continuousOn isOpen_univ)
  have hIopen : IsOpen I := by
    rw [hIY.1]
    exact isOpen_Iio.preimage hgcont
  have hYopen : IsOpen Y := by
    rw [hIY.2]
    exact isOpen_Iio.preimage hGcont
  have hIbounded : Bornology.IsBounded I := by
    rw [hIY.1]
    exact hgbounded.subset (fun s hs => lt_trans hs h4t)
  have hYbounded : Bornology.IsBounded Y := by
    rw [hIY.2]
    exact hGBounded.subset (fun y hy => lt_trans hy hrtR)
  have hδspec := selectedSaddleDefectScale_spec hSaddle
  have hδpos : ∀ ε, 0 < ε → 0 < delta ε := hδspec.1
  have hRlip : LocallyLipschitz (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => R c.1 c.2) := by
    simpa [R, selectedSaddleRemainder] using
      kineticCsChartRemainderLocallyLipschitz U hUlip z P Hstar g G hgconv hGconv
  have hRcont : Continuous (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => R c.1 c.2) :=
    hRlip.continuous
  have hsZero : (0 : ℝ) ∈ I := by
    rw [hIY.1]
    change g 0 < 4 * rtilde
    have hg0' : g 0 = 0 := hg0
    rw [hg0']
    linarith [hScale.1]
  have hsMinus0 : sMinus < 0 := by rw [hEnds.1] at hsZero; exact hsZero.1
  have hs0Plus : 0 < sPlus := by rw [hEnds.1] at hsZero; exact hsZero.2
  -- the derivative of the cutoff profile is integrable on the bridge
  have hψint : ∀ ε, 0 < ε →
      IntegrableOn (deriv (fun s => theta.toFun (g s / delta ε))) I volume := by
    intro ε hε
    obtain ⟨hACl, hACr, -, -⟩ := kineticCsCutoffProfileDerivativeData hgconv hg0 hgnn theta
      (hδpos ε hε) (a := sMinus) (b := sPlus)
    have hint := hACl.intervalIntegrable_deriv.trans hACr.intervalIntegrable_deriv
    rw [hEnds.1]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le
      (hsMinus0.trans hs0Plus).le).1 hint).mono_set Set.Ioo_subset_Ioc_self
  -- the ingredients
  obtain ⟨hNormPos, hLI, -⟩ := kineticCsNorm hd U γ a hγ qa qb z n E P I Y Hstar rstar IY
    hStanding hSaddle rtilde hScale hIY theta sMinus sPlus
    ⟨hEnds.1, hIY.1, hEnds.2.1, hEnds.2.2⟩ chi hchi
  obtain ⟨-, hMZ, -⟩ := kineticCsPathMass hd U γ hγ qa qb z n E P Hstar a rstar IY hStanding
    hSaddle rtilde hScale I Y hIY theta sMinus sPlus hEnds chi hchi
  obtain ⟨hJtend, -, -, -⟩ := directDefectError hd U γ a hγ qa qb hStanding z n E P Hstar rstar
    IY hSaddle rtilde hScale I Y hIY theta chi ⟨hchi.1, hchi.2.1, hchi.2.2.1, hchi.2.2.2.1⟩
    lam A B hA hB hAB
  obtain ⟨Ctt, hCtt, hTTev, hTTtend⟩ := transverseTailError hd U γ a hγ qa qb hStanding lam
    hLevel A B hA hB hAB etaA etaB hSource z n E P Hstar rstar IY hSaddle rtilde hScale I Y hIY
    theta chi ⟨hchi.1, hchi.2.1, hchi.2.2.1, hchi.2.2.2.1⟩
  obtain ⟨Cpa, Npa, bpa, hCpa, hNpa, hbpa, hPAtend, hPAev⟩ := kineticCsPathAccessError U γ a hγ
    qa qb hStanding lam hLevel A B hA hB hAB etaA etaB hSource z n E P Hstar rstar IY hd hSaddle
    hTerminalPlacement rtilde hScale I Y hIY phi₀ scMinus scPlus N hAccess theta sMinus sPlus
    hEnds chi hchi
  obtain ⟨ε₀, hε₀, hIBP⟩ := kineticCsPathIBP U hUlip γ a Hstar rstar hγ qa qb z n E P IY hd
    hSaddle rtilde hScale I Y hIY theta sMinus sPlus hEnds chi
    ⟨hchi.1, hchi.2.1, hchi.2.2.1⟩
  have hSM := fun ε (hε : 0 < ε) => kineticCsPathAccessSourceMassPos U γ hγ qa qb hStanding lam
    A B hA hB hAB etaA etaB hSource ε hε
  -- the named quantities of the proof
  let Lf : ℝ → ℝ := fun ε => ∫ s in I, theta.toFun (g s / delta ε) * Real.exp (-g s / ε)
  let Wf : ℝ → ℝ := fun ε => ε * a * Real.exp (-Hstar / ε) / Lf ε
  let Mf : ℝ → ℝ := fun ε => ∫ s in I, ∫ y in Y,
    chi y * max (deriv (fun s => theta.toFun (g s / delta ε)) s) 0 *
      Real.exp (-((G y + R s y) / ε))
  let Zf : ℝ → ℝ := fun ε => transverseProfileIntegral G Y ε
  let If : ℝ → ℝ := fun ε => profileIntegral g I ε
  let Jf : ℝ → ℝ := fun ε => (a * Real.exp (-Hstar / ε) / Lf ε) *
    ∫ s in I, ∫ y in Y, chi y * theta.toFun (g s / delta ε) * Real.exp (-(G y + R s y) / ε) *
      deriv (fun t => R t y) s * h ε (z + P (WithLp.toLp 2 (s, y)))
  let Tlow : ℝ → ℝ := fun ε => ∫ s in I, ∫ y in {y | y ∈ Y ∧ G y < (1 / 32 : ℝ) * delta ε},
    chi y * deriv (fun s => theta.toFun (g s / delta ε)) s * Real.exp (-(G y + R s y) / ε) *
      (h ε (z + P (WithLp.toLp 2 (s, y))) - if s < 0 then 1 else 0)
  let Thigh : ℝ → ℝ := fun ε => ∫ s in I, ∫ y in {y | y ∈ Y ∧ (1 / 32 : ℝ) * delta ε ≤ G y},
    chi y * deriv (fun s => theta.toFun (g s / delta ε)) s * Real.exp (-(G y + R s y) / ε) *
      (h ε (z + P (WithLp.toLp 2 (s, y))) - if s < 0 then 1 else 0)
  let Bf : ℝ → ℝ := fun ε => Cpa * ε ^ (-Npa) * Real.exp (-bpa * delta ε / (4 * ε))
  have hdec : ∀ ε, 0 < ε →
      (∫ s in I, ∫ y in Y, chi y * deriv (fun s => theta.toFun (g s / delta ε)) s *
          Real.exp (-(G y + R s y) / ε) * h ε (z + P (WithLp.toLp 2 (s, y)))) =
        Mf ε + Tlow ε + Thigh ε ∧
      |Tlow ε| ≤ ∫ s in I, ∫ y in {y | y ∈ Y ∧ G y < (1 / 32 : ℝ) * delta ε},
        chi y * |deriv (fun s => theta.toFun (g s / delta ε)) s| *
          Real.exp (-(G y + R s y) / ε) *
          |h ε (z + P (WithLp.toLp 2 (s, y))) - if s < 0 then 1 else 0| := by
    intro ε hε
    have hδε := hδpos ε hε
    obtain ⟨-, -, hψneg, hψpos⟩ := kineticCsCutoffProfileDerivativeData hgconv hg0 hgnn theta
      hδε (a := sMinus) (b := sPlus)
    have hhcont : Continuous (h ε) := (hSM ε hε).2.2
    have hhr : ∀ v, h ε v ∈ Set.Icc (0 : ℝ) 1 := fun v =>
      ⟨((hSM ε hε).2.1 v).1, ((hSM ε hε).2.1 v).2⟩
    have hPhicont : Continuous
        (fun p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => z + P (WithLp.toLp 2 p)) :=
      continuous_const.add (P.continuous.comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ _).symm.continuous)
    have hhm : Measurable
        (fun p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => h ε (z + P (WithLp.toLp 2 p))) :=
      (hhcont.comp hPhicont).measurable
    have hFcont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
        Real.exp (-(G p.2 + R p.1 p.2) / ε)) :=
      Real.continuous_exp.comp (((hGcont.comp continuous_snd).add hRcont).neg.div_const ε)
    have hint := (kineticCsWeightedKernelIntegrable hIopen.measurableSet hIbounded
      hYopen.measurableSet hYbounded (deriv (fun s => theta.toFun (g s / delta ε)))
      (hψint ε hε) chi hchi.1.continuous.measurable (fun y _ => hchi.2.2.2.1 y) _ hFcont).1
    have hY₂m : MeasurableSet {y | y ∈ Y ∧ (1 / 32 : ℝ) * delta ε ≤ G y} :=
      hYopen.measurableSet.inter (measurableSet_le measurable_const hGcont.measurable)
    have hYeq : Y = {y | y ∈ Y ∧ G y < (1 / 32 : ℝ) * delta ε} ∪
        {y | y ∈ Y ∧ (1 / 32 : ℝ) * delta ε ≤ G y} := by
      ext y
      constructor
      · intro hy
        by_cases hlt : G y < (1 / 32 : ℝ) * delta ε
        · exact Or.inl ⟨hy, hlt⟩
        · exact Or.inr ⟨hy, not_lt.1 hlt⟩
      · rintro (⟨hy, -⟩ | ⟨hy, -⟩) <;> exact hy
    have hdisj : Disjoint {y | y ∈ Y ∧ G y < (1 / 32 : ℝ) * delta ε}
        {y | y ∈ Y ∧ (1 / 32 : ℝ) * delta ε ≤ G y} :=
      Set.disjoint_left.2 fun y hy₁ hy₂ => absurd hy₁.2 (not_lt.2 hy₂.2)
    obtain ⟨hsplit, habs⟩ := kineticCsP_decompose hIopen.measurableSet hY₂m hYeq hdisj
      (fun s => theta.toFun (g s / delta ε)) hψneg hψpos chi (fun y => (hchi.2.2.2.1 y).1)
      (fun p => Real.exp (-(G p.2 + R p.1 p.2) / ε)) (fun p => Real.exp_pos _)
      (fun p => h ε (z + P (WithLp.toLp 2 p))) hhm (fun p => hhr _) hint
    refine ⟨?_, habs⟩
    rw [hsplit]
    simp only [Mf, Tlow, Thigh, neg_div]
  have hP : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Pval ε = Wf ε * Mf ε + Wf ε * Tlow ε + Wf ε * Thigh ε - Jf ε := by
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    obtain ⟨hε0, hεε₀⟩ := hε
    have hrange := (hSM ε hε0).2.1
    obtain ⟨-, -, -, -, hform⟩ := hIBP ε hε0 hεε₀ (h ε) (hSM ε hε0).2.2.measurable
      ⟨1, zero_le_one, ae_of_all _ fun v => by
        rw [abs_le]
        constructor <;> linarith [(hrange v).1, (hrange v).2]⟩
    have hform' : Pval ε = Wf ε * (Mf ε + Tlow ε + Thigh ε) - Jf ε := by
      rw [← (hdec ε hε0).1]
      exact hform
    rw [hform']
    ring
  have hWM : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Wf ε * Mf ε = K ε * ((If ε / Lf ε) * (Mf ε / Zf ε)) := by
    filter_upwards [hNormPos, self_mem_nhdsWithin] with ε hpos hε
    obtain ⟨hL, hI', hZ, -⟩ := hpos
    have hL' : 0 < Lf ε := hL
    have hI'' : 0 < If ε := hI'
    have hZ' : 0 < Zf ε := hZ
    have hK : K ε = ε * a * Real.exp (-Hstar / ε) * Zf ε / If ε :=
      modelIntegrals hγ hε ha hZ' hI''
    rw [hK]
    simp only [Wf]
    field_simp [hL'.ne', hI''.ne', hZ'.ne']
  have hKc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < K ε ∧ 0 < c ε := by
    filter_upwards [hPAev] with ε hε
    exact ⟨hε.2.1, hε.2.2.1⟩
  have hJt : Tendsto (fun ε => |Wf ε * Thigh ε| / K ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hTTtend
    · filter_upwards [hTTev] with ε hε
      exact div_nonneg (abs_nonneg _) hε.2.1.le
    · filter_upwards [hTTev] with ε hε
      exact div_le_div_of_nonneg_right hε.2.2.1 hε.2.1.le
  have hTl : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |Wf ε * Tlow ε| ≤ Bf ε * Real.sqrt (K ε * c ε) := by
    filter_upwards [hPAev, self_mem_nhdsWithin] with ε hε hε0
    have hW : 0 ≤ Wf ε := by
      have hL : 0 < Lf ε := hε.1
      have hε0' : 0 < ε := hε0
      exact (div_pos (mul_pos (mul_pos hε0' ha) (Real.exp_pos _)) hL).le
    calc |Wf ε * Tlow ε| = Wf ε * |Tlow ε| := by rw [abs_mul, abs_of_nonneg hW]
      _ ≤ Wf ε * ∫ s in I, ∫ y in {y | y ∈ Y ∧ G y < (1 / 32 : ℝ) * delta ε},
          chi y * |deriv (fun s => theta.toFun (g s / delta ε)) s| *
            Real.exp (-(G y + R s y) / ε) *
            |h ε (z + P (WithLp.toLp 2 (s, y))) - if s < 0 then 1 else 0| :=
        mul_le_mul_of_nonneg_left (hdec ε hε0).2 hW
      _ ≤ Bf ε * Real.sqrt (K ε * c ε) := hε.2.2.2
  exact kineticCsP_combine (Pv := Pval) (Kf := K) (cf := c) (Lf := Lf) (If := If) (Zf := Zf)
    (Mf := Mf) (Wf := Wf) (Jf := Jf) (Jt := fun ε => Wf ε * Thigh ε)
    (Tl := fun ε => Wf ε * Tlow ε) (Bf := Bf) hP hWM hKc hLI hMZ hJtend hJt hPAtend hTl

end GKEK.Internal.Diffusive

end
