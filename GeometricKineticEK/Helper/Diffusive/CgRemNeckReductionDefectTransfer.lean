/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CgEqNeckShrinkIntegrals

/-!
# Defect transfer to a smaller fixed neck
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped Topology ENNReal NNReal

namespace GKEK.Internal.Diffusive

private theorem neckReductionDefectIntegrableAt {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hs r₀ rs : ℝ) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (δ ε : ℝ)
    (hprofiles : ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ G ∧
      (∀ s, 0 ≤ g s) ∧ (∀ y, 0 ≤ G y) ∧ g 0 = 0 ∧ G 0 = 0 ∧
      Bornology.IsBounded {s | g s < r₀} ∧
      Bornology.IsBounded {y | G y < r₀})
    (hrs : 0 < rs ∧ 4 * rs < r₀) (_hε : 0 < ε) (hsmall : 2 * δ < r₀) :
    let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
      fun s y => GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
    let Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))) := {y | G y < rs}
    IntegrableOn
      (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
        Real.exp (-(G c.2 + R c.1 c.2) / ε) *
          |deriv (fun s => R s c.2) c.1|)
      ({s | g s < 2 * δ} ×ˢ Y) volume := by
  classical
  rcases hprofiles with
    ⟨hgconv, hGconv, hgnonneg, hGnonneg, hgzero, hGzero, hgbounded, hGBounded⟩
  let E := EuclideanSpace ℝ (Fin (2 * d - 1))
  let R : ℝ → E → ℝ := fun s y =>
    GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
  let Y : Set E := {y | G y < rs}
  let A : Set ℝ := {s | g s < 2 * δ}
  let W : Set (ℝ × E) := A ×ˢ Y
  have hsmallY : rs < r₀ := by nlinarith [hrs.2]
  have hgcont : Continuous g := continuousOn_univ.mp (hgconv.continuousOn isOpen_univ)
  have hGcont : Continuous G := continuousOn_univ.mp (hGconv.continuousOn isOpen_univ)
  have hAopen : IsOpen A := by
    change IsOpen (g ⁻¹' Set.Iio (2 * δ))
    exact isOpen_Iio.preimage hgcont
  have hYopen : IsOpen Y := by
    change IsOpen (G ⁻¹' Set.Iio rs)
    exact isOpen_Iio.preimage hGcont
  have hYbounded : Bornology.IsBounded Y :=
    hGBounded.subset fun y hy => lt_trans hy hsmallY
  have hAbounded : Bornology.IsBounded A :=
    hgbounded.subset fun s hs => lt_trans hs hsmall
  have hWbounded : Bornology.IsBounded W := hAbounded.prod hYbounded
  have hWcompact : IsCompact (closure W) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hWbounded.closure⟩
  have hWopen : IsOpen W := hAopen.prod hYopen
  have hWfinite : volume W ≠ ∞ := hWbounded.measure_lt_top.ne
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
  have hchartLip : LocallyLipschitz (fun c : ℝ × E => z + P (WithLp.toLp 2 c)) := by
    let L : (ℝ × E) →L[ℝ] GKEK.Phase d :=
      P.toContinuousLinearMap.comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap
    have hL : LocallyLipschitz (fun c : ℝ × E => z + L c) :=
      (LocallyLipschitz.const z).add L.lipschitzWith.locallyLipschitz
    simpa [L, WithLp.prodContinuousLinearEquiv_symm_apply] using hL
  have hgMapLip : LocallyLipschitz (fun c : ℝ × E => g c.1) := by
    have hfst : LocallyLipschitz (fun c : ℝ × E => c.1) := by
      exact (show ContDiff ℝ 1 (fun c : ℝ × E => c.1) by fun_prop).locallyLipschitz
    exact hgconv.locallyLipschitz.comp hfst
  have hGMapLip : LocallyLipschitz (fun c : ℝ × E => G c.2) := by
    have hsnd : LocallyLipschitz (fun c : ℝ × E => c.2) := by
      exact (show ContDiff ℝ 1 (fun c : ℝ × E => c.2) by fun_prop).locallyLipschitz
    exact hGconv.locallyLipschitz.comp hsnd
  have hRlip : LocallyLipschitz (fun c : ℝ × E => R c.1 c.2) := by
    change LocallyLipschitz (fun c : ℝ × E =>
      GKEK.ham U (z + P (WithLp.toLp 2 c)) - (Hs - g c.1 + G c.2))
    exact (hhamLip.comp hchartLip).sub
      ((LocallyLipschitz.const Hs).sub hgMapLip |>.add hGMapLip)
  let F : ℝ × E → ℝ := fun c => R c.1 c.2
  have hRcont : Continuous F := hRlip.continuous
  have hLipOn : LocallyLipschitzOn (closure W) F :=
    (locallyLipschitzOn_univ.mpr hRlip).mono (subset_univ _)
  obtain ⟨C, hRLipC⟩ :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hWcompact hLipOn
  have hderivBound : ∀ c ∈ W, |deriv (fun s => R s c.2) c.1| ≤ C := by
    intro c hc
    let ℓ : ℝ → (ℝ × E) := fun s => (s, c.2)
    let Ls : Set ℝ := ℓ ⁻¹' W
    have hLsopen : IsOpen Ls := hWopen.preimage (continuous_id.prodMk continuous_const)
    have hLs : c.1 ∈ Ls := by
      change (c.1, c.2) ∈ W
      exact hc
    have hLsn : Ls ∈ 𝓝 c.1 := hLsopen.mem_nhds hLs
    have hlineLip : LipschitzOnWith C (fun s => F (ℓ s)) Ls := by
      intro s hs t ht
      have hbound := hRLipC (subset_closure hs) (subset_closure ht)
      simpa [F, ℓ, Prod.edist_eq] using hbound
    have hnormDeriv := norm_deriv_le_of_lipschitzOn hLsn hlineLip
    simpa [R, F, ℓ, Real.norm_eq_abs] using hnormDeriv
  have hexpBound : ∃ Cexp : ℝ, 0 ≤ Cexp ∧ ∀ c ∈ W,
      Real.exp (-(G c.2 + R c.1 c.2) / ε) ≤ Cexp := by
    let f : ℝ × E → ℝ := fun c => Real.exp (-(G c.2 + R c.1 c.2) / ε)
    have hbase : Continuous (fun c : ℝ × E => G c.2 + R c.1 c.2) :=
      (hGcont.comp continuous_snd).add hRcont
    have hfcont : Continuous f := by
      dsimp [f]
      exact Real.continuous_exp.comp ((continuous_neg.comp hbase).div_const ε)
    obtain ⟨B, hB⟩ := (hWcompact.image hfcont).bddAbove
    refine ⟨max B 0, le_max_right _ _, fun c hc => ?_⟩
    exact (hB ⟨c, subset_closure hc, rfl⟩).trans (le_max_left _ _)
  obtain ⟨Cexp, hCexpNonneg, hCexp⟩ := hexpBound
  have hderivMeas : Measurable (fun c : ℝ × E => deriv (fun s => R s c.2) c.1) := by
    let f : E → ℝ → ℝ := fun y s => R s y
    have hf : Continuous f.uncurry := by
      change Continuous (fun p : E × ℝ => F (p.2, p.1))
      exact hRcont.comp continuous_swap
    have h := (measurable_deriv_with_param hf).comp measurable_swap
    change Measurable (fun c : ℝ × E => deriv (fun s => R s c.2) c.1)
    simpa [f, R, F, Function.comp_def] using h
  have hintegrandMeas : Measurable (fun c : ℝ × E =>
      Real.exp (-(G c.2 + R c.1 c.2) / ε) *
        |deriv (fun s => R s c.2) c.1|) := by
    have hbase : Continuous (fun c : ℝ × E => G c.2 + R c.1 c.2) :=
      (hGcont.comp continuous_snd).add hRcont
    exact (Real.continuous_exp.measurable.comp
      ((continuous_neg.comp hbase).div_const ε).measurable).mul hderivMeas.abs
  have hbound : ∀ᵐ c ∂(volume.restrict W),
      ‖Real.exp (-(G c.2 + R c.1 c.2) / ε) *
        |deriv (fun s => R s c.2) c.1|‖ ≤ Cexp * C := by
    exact (ae_restrict_iff' hWopen.measurableSet).2 <|
      Eventually.of_forall fun c hc => by
        rw [Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
        exact mul_le_mul (hCexp c hc) (hderivBound c hc) (abs_nonneg _) hCexpNonneg
  have hInt : IntegrableOn
      (fun c : ℝ × E => Real.exp (-(G c.2 + R c.1 c.2) / ε) *
        |deriv (fun s => R s c.2) c.1|) W volume :=
    Measure.integrableOn_of_bounded hWfinite hintegrandMeas.aestronglyMeasurable hbound
  simpa [R, Y, A, W] using hInt

/-- The defect transfer step in the proof of Remark (cg:rem:neck-reduction): the same selected
defect scale controls the defect on every smaller transverse sublevel, with its original
specification and the reduced bridge containment. -/
theorem neckReductionDefectTransfer {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ : ℝ) (_hγ : 0 < γ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY)
    (rtilde : ℝ) (hScale : 0 < rtilde ∧ 100 * rtilde < rstar) :
    let g := selectedSaddleLongitudinalProfile hSaddle
    let G := selectedSaddleTransverseProfile hSaddle
    let R := selectedSaddleRemainder hSaddle
    let delta := selectedSaddleDefectScale hSaddle
    let Y := {y | G y < rtilde}
    saddleDefectSpec (U := U) (z := z) (P := P) (Hs := Hstar) (I := IY) delta g G ∧
      Tendsto (fun ε : ℝ =>
        (∫ c in ({s | g s < 2 * delta ε} ×ˢ Y),
          Real.exp (-(G c.2 + R c.1 c.2) / ε) *
            |deriv (fun s => R s c.2) c.1|) /
          (ε * transverseProfileIntegral G Y ε))
        (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        2 * delta ε < rtilde / 8 ∧
          {s | g s < 2 * delta ε} ⊆ {s | g s < rtilde / 8} := by
  classical
  let g := selectedSaddleLongitudinalProfile hSaddle
  let G := selectedSaddleTransverseProfile hSaddle
  let R := selectedSaddleRemainder hSaddle
  let δ := selectedSaddleDefectScale hSaddle
  let Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))) := {y | G y < rtilde}
  let Iold : Set (EuclideanSpace ℝ (Fin (2 * d - 1))) := IY.2
  let Dold : ℝ → ℝ := fun ε =>
    ∫ c in ({s | g s < 2 * δ ε} ×ˢ Iold),
      Real.exp (-(G c.2 + R c.1 c.2) / ε) *
        |deriv (fun s => R s c.2) c.1|
  let Dnew : ℝ → ℝ := fun ε =>
    ∫ c in ({s | g s < 2 * δ ε} ×ˢ Y),
      Real.exp (-(G c.2 + R c.1 c.2) / ε) *
        |deriv (fun s => R s c.2) c.1|
  let Zold : ℝ → ℝ := fun ε => transverseProfileIntegral G Iold ε
  let Znew : ℝ → ℝ := fun ε => transverseProfileIntegral G Y ε
  let r₀ := selectedSaddleProfileRadius hSaddle
  have hprofile1 : 0 < r₀ ∧ ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ G ∧
      (∀ s, 0 ≤ g s) := by
    simpa [r₀, g, G] using selectedSaddleProfileAssumptions hSaddle
  rcases hprofile1 with
    ⟨hr₀, hgconv, hGconv, hgnonneg⟩
  have hprofile4 : (∀ y, 0 ≤ G y) ∧ g 0 = 0 ∧ G 0 = 0 ∧
      Bornology.IsBounded {s | g s < r₀} := by
    simpa [r₀, g, G] using selectedSaddleProfileTail4 hSaddle
  rcases hprofile4 with ⟨hGnonneg, hgzero, hGzero, hgbounded⟩
  rcases selectedSaddleProfileTail8 hSaddle with
    ⟨hGBoundedRaw, _, _, _⟩
  have hGBounded : Bornology.IsBounded {y | G y < r₀} := by
    simpa only [r₀, G, selectedSaddleProfileRadius,
      selectedSaddleTransverseProfile] using hGBoundedRaw
  rcases selectedSaddleProfileTail16 hSaddle with ⟨h4rRaw, _, hIraw, _⟩
  have h4r : 4 * rstar < r₀ := by
    simpa only [r₀, selectedSaddleProfileRadius] using h4rRaw
  have hrstarR₀ : rstar < r₀ := by nlinarith [h4r, hScale.1]
  have hrtildeR₀ : rtilde < r₀ := by nlinarith [hrstarR₀, hScale.1, hScale.2]
  have hIraw' : IY = ({s | g s < 4 * rstar}, {y | G y < rstar}) := by
    simpa only [g, G, selectedSaddleLongitudinalProfile,
      selectedSaddleTransverseProfile] using hIraw
  have hIY : Iold = {y | G y < rstar} := by
    exact congrArg Prod.snd hIraw'
  have hrtildeRstar : rtilde < rstar := by nlinarith [hScale.1, hScale.2]
  have hYsubset : Y ⊆ Iold := by
    rw [hIY]
    intro y hy
    exact lt_trans hy hrtildeRstar
  have hSpec := selectedSaddleDefectScale_spec hSaddle
  unfold saddleDefectSpec at hSpec
  rcases hSpec with ⟨hδpos, _hδmono, hδtend, _hδratio, hOldO⟩
  have hLittleO : Dold =o[𝓝[>] (0 : ℝ)] (fun ε => ε * Zold ε) := by
    simpa [Dold, Zold, Iold, g, G, R, δ, transverseProfileIntegral,
      selectedSaddleRemainder] using hOldO
  have hOldNorm : Tendsto (fun ε => Dold ε / (ε * Zold ε))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := hLittleO.tendsto_div_nhds_zero
  rcases neckShrinkIntegrals g G r₀ rstar rtilde
      (by nlinarith [hScale.2]) h4r ⟨hScale.1, hrtildeRstar⟩
      hgconv hGconv hgnonneg hGnonneg hgzero hGzero hgbounded hGBounded with
    ⟨_hLongRatio, hTransRatio⟩
  have hMassRatio : Tendsto (fun ε => Znew ε / Zold ε)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa [Znew, Zold, Iold, transverseProfileIntegral, hIY] using hTransRatio
  have hInvMassRatio : Tendsto (fun ε => (Znew ε / Zold ε)⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using hMassRatio.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  have hdeltaSmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 2 * δ ε < r₀ := by
    filter_upwards [hδtend.eventually (Iio_mem_nhds (by linarith : 0 < r₀ / 2))]
      with ε hε
    linarith
  have hscaleSmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 2 * δ ε < rtilde / 8 := by
    filter_upwards [hδtend.eventually
      (Iio_mem_nhds (div_pos hScale.1 (by norm_num : (0 : ℝ) < 16)))]
      with ε hε
    linarith
  have hεpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hDnewNonneg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ Dnew ε := by
    filter_upwards [hεpos] with ε hε
    apply integral_nonneg_of_ae
    exact Filter.Eventually.of_forall fun c =>
      mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hDnewLe : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Dnew ε ≤ Dold ε := by
    filter_upwards [hεpos, hdeltaSmall] with ε hε hsmall
    have hInt := neckReductionDefectIntegrableAt U hUlip z P Hstar r₀ rstar
      g G (δ ε) ε
      ⟨hgconv, hGconv, hgnonneg, hGnonneg, hgzero, hGzero, hgbounded, hGBounded⟩
      ⟨by nlinarith [hScale.2], h4r⟩ hε hsmall
    have hIntOld : IntegrableOn
        (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
          Real.exp (-(G c.2 + R c.1 c.2) / ε) *
            |deriv (fun s => R s c.2) c.1|)
        ({s | g s < 2 * δ ε} ×ˢ Iold) volume := by
      simpa [Iold, Y, R, selectedSaddleRemainder, hIY] using hInt
    have hnonneg : 0 ≤ᵐ[volume.restrict
        ({s | g s < 2 * δ ε} ×ˢ Iold)]
        (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
          Real.exp (-(G c.2 + R c.1 c.2) / ε) *
            |deriv (fun s => R s c.2) c.1|) :=
      Filter.Eventually.of_forall fun c => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
    have hmono := setIntegral_mono_set hIntOld hnonneg
      (Filter.Eventually.of_forall fun c hc =>
        Set.prod_mono (Subset.rfl : {s | g s < 2 * δ ε} ⊆ {s | g s < 2 * δ ε})
          hYsubset hc)
    simpa [Dnew, Dold, Iold, Y, R, selectedSaddleRemainder] using hmono
  have hZoldPos : ∀ ε, 0 < ε → 0 < Zold ε := by
    intro ε hε
    change 0 < ∫ y in Iold, Real.exp (-G y / ε) ∂volume
    rw [hIY]
    have hcont : Continuous G := continuousOn_univ.mp (hGconv.continuousOn isOpen_univ)
    have hset : IsOpen {y : EuclideanSpace ℝ (Fin (2 * d - 1)) | G y < rstar} :=
      isOpen_Iio.preimage hcont
    have hne : ({y : EuclideanSpace ℝ (Fin (2 * d - 1)) | G y < rstar}).Nonempty := by
      refine ⟨0, ?_⟩
      change G 0 < rstar
      rw [hGzero]
      exact (by linarith [hScale.1, hScale.2] : 0 < rstar)
    have hbounded : Bornology.IsBounded
        {y : EuclideanSpace ℝ (Fin (2 * d - 1)) | G y < rstar} :=
      hGBounded.subset fun y hy => by
        change G y < rstar at hy
        exact lt_trans hy hrstarR₀
    have hInt : IntegrableOn (fun y : EuclideanSpace ℝ (Fin (2 * d - 1)) =>
        Real.exp (-G y / ε)) {y | G y < rstar} volume := by
      have hcont' : Continuous (fun y : EuclideanSpace ℝ (Fin (2 * d - 1)) =>
          Real.exp (-G y / ε)) := by fun_prop
      have hbound : ∀ᵐ y ∂(volume.restrict {y | G y < rstar}),
          ‖Real.exp (-G y / ε)‖ ≤ 1 := by
        filter_upwards with y
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (by linarith [hGnonneg y]) hε.le)
      exact IntegrableOn.of_bound hbounded.measure_lt_top
        hcont'.aestronglyMeasurable 1 hbound
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun y => (Real.exp_pos _).le) hInt).2
    simpa [Function.support, Real.exp_ne_zero, Set.inter_comm] using
      hset.measure_pos (μ := volume) hne
  have hZnewPos : ∀ ε, 0 < ε → 0 < Znew ε := by
    intro ε hε
    change 0 < ∫ y in {y | G y < rtilde}, Real.exp (-G y / ε) ∂volume
    have hcont : Continuous G := continuousOn_univ.mp (hGconv.continuousOn isOpen_univ)
    have hset : IsOpen {y : EuclideanSpace ℝ (Fin (2 * d - 1)) | G y < rtilde} :=
      isOpen_Iio.preimage hcont
    have hne : ({y : EuclideanSpace ℝ (Fin (2 * d - 1)) | G y < rtilde}).Nonempty := by
      refine ⟨0, ?_⟩
      change G 0 < rtilde
      rw [hGzero]
      exact hScale.1
    have hbounded : Bornology.IsBounded
        {y : EuclideanSpace ℝ (Fin (2 * d - 1)) | G y < rtilde} :=
      hGBounded.subset fun y hy => by
        change G y < rtilde at hy
        exact lt_trans hy hrtildeR₀
    have hInt : IntegrableOn (fun y : EuclideanSpace ℝ (Fin (2 * d - 1)) =>
        Real.exp (-G y / ε)) {y | G y < rtilde} volume := by
      have hcont' : Continuous (fun y : EuclideanSpace ℝ (Fin (2 * d - 1)) =>
          Real.exp (-G y / ε)) := by fun_prop
      have hbound : ∀ᵐ y ∂(volume.restrict {y | G y < rtilde}),
          ‖Real.exp (-G y / ε)‖ ≤ 1 := by
        filter_upwards with y
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (by linarith [hGnonneg y]) hε.le)
      exact IntegrableOn.of_bound hbounded.measure_lt_top
        hcont'.aestronglyMeasurable 1 hbound
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun y => (Real.exp_pos _).le) hInt).2
    simpa [Function.support, Real.exp_ne_zero, Set.inter_comm] using
      hset.measure_pos (μ := volume) hne
  have hDnewBase : Tendsto (fun ε => Dnew ε / (ε * Zold ε))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro b hb
      filter_upwards [hDnewNonneg, hεpos] with ε hnonneg hε
      exact lt_of_lt_of_le hb
        (div_nonneg hnonneg (le_of_lt (mul_pos hε (hZoldPos ε hε))))
    · intro b hb
      have hsmallO : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Dold ε / (ε * Zold ε) < b :=
        (tendsto_order.1 hOldNorm).2 b hb
      filter_upwards [hDnewLe, hεpos, hsmallO] with ε hle hε hold
      have hden : 0 < ε * Zold ε := mul_pos hε (hZoldPos ε hε)
      have hquot : Dnew ε / (ε * Zold ε) ≤ Dold ε / (ε * Zold ε) :=
        div_le_div_of_nonneg_right hle hden.le
      exact lt_of_le_of_lt hquot hold
  have hDnewNorm : Tendsto (fun ε => Dnew ε / (ε * Znew ε))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hfactor :
        (fun ε => Dnew ε / (ε * Znew ε)) =ᶠ[𝓝[>] (0 : ℝ)]
          fun ε => (Dnew ε / (ε * Zold ε)) * ((Znew ε / Zold ε)⁻¹) := by
      filter_upwards [hεpos] with ε hε
      have hZo := hZoldPos ε hε
      have hZn := hZnewPos ε hε
      field_simp [ne_of_gt hε, ne_of_gt hZo, ne_of_gt hZn]
    have hmul := hDnewBase.mul hInvMassRatio
    simpa using hmul.congr' hfactor.symm
  refine ⟨selectedSaddleDefectScale_spec hSaddle, hDnewNorm, ?_⟩
  filter_upwards [hscaleSmall] with ε hε
  refine ⟨hε, ?_⟩
  intro s hs
  exact lt_trans hs hε

end GKEK.Internal.Diffusive
