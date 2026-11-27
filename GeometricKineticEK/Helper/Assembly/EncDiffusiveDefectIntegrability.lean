/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.EqEkNeck
public import GeometricKineticEK.Helper.Assembly.EncAePartialDerivatives

/-!
# Integrability of the diffusive defect
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GKEK.Internal.Assembly

private theorem diffusiveDefectIntegrabilityAt {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (γ : ℝ) (_hγ : 0 < γ)
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hs r₀ rs : ℝ) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (δ : ℝ → ℝ) (ε : ℝ)
    (hprofiles : ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ G ∧
      (∀ s, 0 ≤ g s) ∧ (∀ y, 0 ≤ G y) ∧ g 0 = 0 ∧ G 0 = 0 ∧
      Bornology.IsBounded {s | g s < r₀} ∧ Bornology.IsBounded {y | G y < r₀})
    (_hr₀ : 0 < r₀) (hrs : 0 < rs ∧ 4 * rs < r₀)
    (hscalePos : ∀ ε > 0, 0 < δ ε) (hε : 0 < ε) (hsmall : 2 * δ ε < r₀) :
    let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
      fun s y => GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
    let Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))) := {y | G y < rs}
    2 * δ ε < r₀ ∧
      IsCompact (closure ({s | g s < 2 * δ ε} ×ˢ Y)) ∧
      closure ({s | g s < 2 * δ ε} ×ˢ Y) ⊆ {s | g s < r₀} ×ˢ {y | G y < r₀} ∧
      LocallyLipschitz (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => R c.1 c.2) ∧
      ∃ D : (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) →
          (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) →L[ℝ] ℝ,
        TauCeti.HasWeakFDerivOn volume
          (⊤ : TopologicalSpace.Opens (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))))
          (fun c => R c.1 c.2) D ∧
        ∃ C : ℝ≥0,
          (∀ᵐ c ∂(volume.restrict ({s | g s < 2 * δ ε} ×ˢ Y)),
            ‖D (c.1, c.2)‖ ≤ C) ∧
          (∀ᵐ c ∂(volume.restrict ({s | g s < 2 * δ ε} ×ˢ Y)),
            deriv (fun t : ℝ => R t c.2) c.1 = D (c.1, c.2) (1, 0)) ∧
          (∃ Cexp : ℝ, ∀ c ∈ ({s | g s < 2 * δ ε} ×ˢ Y),
            Real.exp (-(G c.2 + R c.1 c.2) / ε) ≤ Cexp) ∧
          Integrable (fun y => Real.exp (-G y / ε)) (volume.restrict Y) ∧
          (∫⁻ y in Y, ENNReal.ofReal (Real.exp (-G y / ε)) ∂volume) < ⊤ ∧
          0 < ∫ y in Y, Real.exp (-G y / ε) ∂volume ∧
          Integrable (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
            Real.exp (-(G c.2 + R c.1 c.2) / ε) *
              |deriv (fun s => R s c.2) c.1|)
            (volume.restrict ({s | g s < 2 * δ ε} ×ˢ Y)) ∧
          Integrable (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
            Real.exp (-(G c.2 + R c.1 c.2) / ε) *
              |D (c.1, c.2) (1, 0)|)
            (volume.restrict ({s | g s < 2 * δ ε} ×ˢ Y)) ∧
          (∫⁻ c in ({s | g s < 2 * δ ε} ×ˢ Y),
            ENNReal.ofReal (Real.exp (-(G c.2 + R c.1 c.2) / ε) *
              |D (c.1, c.2) (1, 0)|) ∂volume) < ⊤ ∧
          0 ≤ ∫ c in ({s | g s < 2 * δ ε} ×ˢ Y),
            Real.exp (-(G c.2 + R c.1 c.2) / ε) *
              |deriv (fun s => R s c.2) c.1| ∂volume ∧
          (∫ c in ({s | g s < 2 * δ ε} ×ˢ Y),
            Real.exp (-(G c.2 + R c.1 c.2) / ε) *
              |deriv (fun s => R s c.2) c.1| ∂volume) =
          (∫⁻ c in ({s | g s < 2 * δ ε} ×ˢ Y),
            ENNReal.ofReal (Real.exp (-(G c.2 + R c.1 c.2) / ε) *
              |D (c.1, c.2) (1, 0)|) ∂volume).toReal := by
  classical
  rcases hprofiles with
    ⟨hgconv, hGconv, hgnonneg, hGnonneg, hgzero, hGzero, hgbounded, hGBounded⟩
  have hrspos := hrs.1
  have hsmallY : rs < r₀ := by nlinarith [hrs.2]
  let E := EuclideanSpace ℝ (Fin (2 * d - 1))
  let R : ℝ → E → ℝ := fun s y =>
    GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
  let Y : Set E := {y | G y < rs}
  let A : Set ℝ := {s | g s < 2 * δ ε}
  let W : Set (ℝ × E) := A ×ˢ Y
  have hgcont : Continuous g := continuousOn_univ.mp (hgconv.continuousOn isOpen_univ)
  have hGcont : Continuous G := continuousOn_univ.mp (hGconv.continuousOn isOpen_univ)
  have hAopen : IsOpen A := by
    change IsOpen (g ⁻¹' Set.Iio (2 * δ ε))
    exact isOpen_Iio.preimage hgcont
  have hYopen : IsOpen Y := by
    change IsOpen (G ⁻¹' Set.Iio rs)
    exact isOpen_Iio.preimage hGcont
  have hYnonempty : Y.Nonempty := by
    refine ⟨0, ?_⟩
    change G 0 < rs
    rw [hGzero]
    exact hrspos
  have hYbounded : Bornology.IsBounded Y := by
    apply hGBounded.subset
    intro y hy
    change G y < r₀
    exact lt_trans hy hsmallY
  have hAbounded : Bornology.IsBounded A := by
    apply hgbounded.subset
    intro s hs
    change g s < r₀
    exact lt_trans hs hsmall
  have hWbounded : Bornology.IsBounded W := hAbounded.prod hYbounded
  have hWcompact : IsCompact (closure W) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hWbounded.closure⟩
  have hAclosure : closure A ⊆ {s | g s ≤ 2 * δ ε} := by
    apply closure_minimal ?_ (isClosed_le hgcont continuous_const)
    intro s hs
    exact le_of_lt hs
  have hYclosure : closure Y ⊆ {y | G y ≤ rs} := by
    apply closure_minimal ?_ (isClosed_le hGcont continuous_const)
    intro y hy
    exact le_of_lt hy
  have hWclosureSub : closure W ⊆ {s | g s < r₀} ×ˢ {y | G y < r₀} := by
    rw [closure_prod_eq]
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    exact ⟨lt_of_le_of_lt (hAclosure hs) hsmall,
      lt_of_le_of_lt (hYclosure hy) hsmallY⟩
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
  have hnormLip : LocallyLipschitz (fun x : GKEK.Phase d => ‖x.p‖) :=
    hnorm.locallyLipschitz.comp hpLip
  have hkineticLip : LocallyLipschitz (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) := by
    have hsquare : ContDiff ℝ 1 (fun t : ℝ => t ^ 2) := by fun_prop
    have hdivide : ContDiff ℝ 1 (fun t : ℝ => t / 2) := by fun_prop
    have hcomp := hdivide.locallyLipschitz.comp
      (hsquare.locallyLipschitz.comp hnormLip)
    simpa [Function.comp_def] using hcomp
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
      have hsmooth : ContDiff ℝ 1 (fun c : ℝ × E => c.1) := by fun_prop
      exact hsmooth.locallyLipschitz
    exact hgconv.locallyLipschitz.comp hfst
  have hGMapLip : LocallyLipschitz (fun c : ℝ × E => G c.2) := by
    have hsnd : LocallyLipschitz (fun c : ℝ × E => c.2) := by
      have hsmooth : ContDiff ℝ 1 (fun c : ℝ × E => c.2) := by fun_prop
      exact hsmooth.locallyLipschitz
    exact hGconv.locallyLipschitz.comp hsnd
  have hRlip : LocallyLipschitz (fun c : ℝ × E => R c.1 c.2) := by
    change LocallyLipschitz (fun c : ℝ × E =>
      GKEK.ham U (z + P (WithLp.toLp 2 c)) - (Hs - g c.1 + G c.2))
    exact (hhamLip.comp hchartLip).sub
      ((LocallyLipschitz.const Hs).sub hgMapLip |>.add hGMapLip)
  have hWopen : IsOpen W := hAopen.prod hYopen
  have hWfinite : volume W ≠ ∞ := (hWbounded.measure_lt_top).ne
  have hYfinite : volume Y ≠ ∞ := (hYbounded.measure_lt_top).ne
  have hYintegrand : Integrable (fun y : E => Real.exp (-G y / ε)) (volume.restrict Y) := by
    refine Measure.integrableOn_of_bounded hYfinite (M := 1) ?_ ?_
    · exact (Real.continuous_exp.comp ((continuous_neg.comp hGcont).div_const ε)).aestronglyMeasurable
    · filter_upwards [] with y
      simp only [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      have harg : -G y / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hGnonneg y]) hε.le
      exact Real.exp_le_one_iff.mpr harg
  have hYlintegral : (∫⁻ y in Y, ENNReal.ofReal (Real.exp (-G y / ε)) ∂volume) < ⊤ := by
    simpa [Y] using hYintegrand.lintegral_lt_top
  have hYvolumePos : 0 < volume Y := hYopen.measure_pos (μ := volume) hYnonempty
  have hYintegralPos : 0 < ∫ y in Y, Real.exp (-G y / ε) ∂volume := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (μ := volume) (s := Y) (f := fun y : E => Real.exp (-G y / ε))
      (Eventually.of_forall fun y => (Real.exp_pos _).le) hYintegrand).2
    simpa [Function.support, Real.exp_ne_zero, Set.inter_comm] using hYvolumePos
  let F : (ℝ × E) → ℝ := fun c => R c.1 c.2
  let D : (ℝ × E) → (ℝ × E) →L[ℝ] ℝ := fderiv ℝ F
  have hFLoc : LocallyLipschitzOn Set.univ F := by
    simpa [F] using locallyLipschitzOn_univ.mpr hRlip
  have hmeasure : (volume : Measure (WithLp 2 (ℝ × E))).map
      (@WithLp.ofLp 2 (ℝ × E)) = volume :=
    (WithLp.volume_preserving_ofLp (U := ℝ) (V := E)).map_eq
  have hmappedHaar : Measure.IsAddHaarMeasure
      ((volume : Measure (WithLp 2 (ℝ × E))).map
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).isAddHaarMeasure_map _
  set_option linter.style.haveILetI false in
  letI instAssemblyEncDiffusiveDefectIntegrabilityVolumeHaar :
      Measure.IsAddHaarMeasure (volume : Measure (ℝ × E)) := by
    rw [← hmeasure]
    exact hmappedHaar
  have hDweak : TauCeti.HasWeakFDerivOn volume
      (⊤ : TopologicalSpace.Opens (ℝ × E)) F D := by
    simpa [D] using hFLoc.hasWeakFDerivOn_fderiv
  have hdiff : ∀ᵐ c ∂volume, DifferentiableAt ℝ F c := by
    filter_upwards [hFLoc.ae_differentiableAt_of_mem isOpen_univ] with c hc
    exact hc (Set.mem_univ c)
  obtain ⟨C, hRlipK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    hWcompact (hFLoc.mono (subset_univ (closure W)))
  have hDfderivBound : ∀ c ∈ W, ‖D c‖ ≤ C := by
    intro c hc
    have hKn : closure W ∈ 𝓝 c :=
      Filter.mem_of_superset (hWopen.mem_nhds hc) subset_closure
    change ‖fderiv ℝ F c‖ ≤ C
    exact norm_fderiv_le_of_lipschitzOn ℝ hKn hRlipK
  have hDbound : ∀ᵐ c ∂(volume.restrict W), ‖D c‖ ≤ C := by
    exact (ae_restrict_iff' hWopen.measurableSet).2
      (Eventually.of_forall fun c hc => hDfderivBound c hc)
  let v : ℝ × E := (1, 0)
  have hDdirW : ∀ᵐ c ∂(volume.restrict W),
      deriv (fun t : ℝ => R t c.2) c.1 = D c (1, 0) := by
    filter_upwards [ae_mono Measure.restrict_le_self hdiff] with c hc
    have hline : HasDerivAt (fun s : ℝ => (s, c.2)) (1, 0) c.1 := by
      simpa using (hasDerivAt_id c.1).prodMk (hasDerivAt_const c.1 c.2)
    have hcomp := hc.hasFDerivAt.comp_hasDerivAt c.1 hline
    simpa [F, D, Function.comp_def] using hcomp.deriv
  have hCexp : ∃ Cexp : ℝ, ∀ c ∈ W,
      Real.exp (-(G c.2 + R c.1 c.2) / ε) ≤ Cexp := by
    let f : ℝ × E → ℝ := fun c => Real.exp (-(G c.2 + R c.1 c.2) / ε)
    have hbase : Continuous (fun c : ℝ × E => G c.2 + R c.1 c.2) :=
      (hGcont.comp continuous_snd).add (LocallyLipschitz.continuous hRlip)
    have hfcont : Continuous f := by
      dsimp [f]
      exact Real.continuous_exp.comp ((continuous_neg.comp hbase).div_const ε)
    obtain ⟨B, hB⟩ := (hWcompact.image hfcont).bddAbove
    refine ⟨max B 0, fun c hc => ?_⟩
    exact (hB (Set.mem_image_of_mem f (subset_closure hc))).trans (le_max_left _ _)
  rcases hCexp with ⟨Cexp, hCexp⟩
  have hCexpNonneg : 0 ≤ Cexp := by
    have hzero : (0 : ℝ × E) ∈ W := by
      constructor
      · change g 0 < 2 * δ ε
        rw [hgzero]
        exact mul_pos (by norm_num) (hscalePos ε hε)
      · change G 0 < rs
        rw [hGzero]
        exact hrspos
    exact le_trans (le_of_lt (Real.exp_pos (-(G (0 : E) + R 0 0) / ε)))
      (hCexp (0, 0) hzero)
  have hDscalarBound : ∀ᵐ c ∂(volume.restrict W), |D c v| ≤ C := by
    filter_upwards [hDbound] with c hc
    calc
      |D c v| = ‖D c v‖ := by rw [Real.norm_eq_abs]
      _ ≤ ‖D c‖ * ‖v‖ := (D c).le_opNorm v
      _ = ‖D c‖ := by simp [v]
      _ ≤ C := hc
  have hClassBound : ∀ᵐ c ∂(volume.restrict W),
      |deriv (fun s : ℝ => R s c.2) c.1| ≤ C := by
    filter_upwards [hDdirW, hDscalarBound] with c hder hbound
    rw [hder]
    exact hbound
  have hFweakMeas : Measurable (fun c : ℝ × E =>
      Real.exp (-(G c.2 + R c.1 c.2) / ε) *
        |fderiv ℝ (fun c : ℝ × E => R c.1 c.2) c v|) := by
    have hbase : Continuous (fun c : ℝ × E => G c.2 + R c.1 c.2) :=
      (hGcont.comp continuous_snd).add (LocallyLipschitz.continuous hRlip)
    exact (Real.continuous_exp.measurable.comp
      ((continuous_neg.comp hbase).div_const ε).measurable).mul
      (measurable_fderiv_apply_const ℝ (fun c : ℝ × E => R c.1 c.2) v).abs
  let Fweak : (ℝ × E) → ℝ := fun c =>
    Real.exp (-(G c.2 + R c.1 c.2) / ε) * |D c v|
  let Fclass : (ℝ × E) → ℝ := fun c =>
    Real.exp (-(G c.2 + R c.1 c.2) / ε) * |deriv (fun s => R s c.2) c.1|
  have hweakBound : ∀ᵐ c ∂(volume.restrict W), ‖Fweak c‖ ≤ Cexp * C := by
    have hDbound' : ∀ᵐ c ∂volume, c ∈ W → ‖D c‖ ≤ C := by
      exact (ae_restrict_iff' hWopen.measurableSet).1 hDbound
    rw [ae_restrict_iff' hWopen.measurableSet]
    filter_upwards [hDbound'] with c hc
    intro hcW
    have hD := hc hcW
    have hExp := hCexp c hcW
    have hDdirBound : |D c v| ≤ C := by
      calc
        |D c v| = ‖D c v‖ := by rw [Real.norm_eq_abs]
        _ ≤ ‖D c‖ * ‖v‖ := (D c).le_opNorm v
        _ = ‖D c‖ := by simp [v]
        _ ≤ C := hD
    dsimp [Fweak]
    calc
      |(Real.exp (-(G c.2 + R c.1 c.2) / ε) * |D c v|)| =
          Real.exp (-(G c.2 + R c.1 c.2) / ε) * |D c v| := by
        rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le, abs_abs]
      _ ≤ Cexp * C := mul_le_mul hExp hDdirBound (abs_nonneg _) hCexpNonneg
  have hFweakInt : IntegrableOn Fweak W volume := by
    exact Measure.integrableOn_of_bounded hWfinite (M := Cexp * C)
      (by simpa [Fweak, D] using hFweakMeas.aestronglyMeasurable) hweakBound
  have hClassEq : Fweak =ᵐ[volume.restrict W] Fclass := by
    filter_upwards [hDdirW] with c hc
    simp [Fweak, Fclass, hc, v]
  have hFclassInt : IntegrableOn Fclass W volume := hFweakInt.congr_fun_ae hClassEq
  have hweakLIntegral :
      (∫⁻ c in W, ENNReal.ofReal (Fweak c) ∂volume) < ⊤ := by
    simpa [Fweak] using hFweakInt.setLIntegral_lt_top
  have hclassNonneg : 0 ≤ᵐ[volume.restrict W] Fclass :=
    Eventually.of_forall fun c => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hclassIntegralNonneg : 0 ≤ ∫ c in W, Fclass c ∂volume :=
    integral_nonneg_of_ae hclassNonneg
  have hintegralIdentity :
      (∫ c in W, Fclass c ∂volume) =
        (∫⁻ c in W, ENNReal.ofReal (Fweak c) ∂volume).toReal := by
    have hEqInt : (∫ c, Fclass c ∂(volume.restrict W)) =
        ∫ c, Fweak c ∂(volume.restrict W) := integral_congr_ae hClassEq.symm
    rw [show (∫ c in W, Fclass c ∂volume) =
        ∫ c, Fclass c ∂(volume.restrict W) by rfl, hEqInt]
    have hnonneg : 0 ≤ᵐ[volume.restrict W] Fweak :=
      Eventually.of_forall fun c => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
    have hformula := integral_eq_lintegral_of_nonneg_ae hnonneg hFweakInt.integrable.aestronglyMeasurable
    simpa [Fweak] using hformula
  have hFweakIntTarget : Integrable (fun c : ℝ × E =>
      Real.exp (-(G c.2 + R c.1 c.2) / ε) * |D (c.1, c.2) (1, 0)|)
      (volume.restrict W) := by
    simpa [Fweak, v] using hFweakInt.integrable
  have hFclassIntTarget : Integrable (fun c : ℝ × E =>
      Real.exp (-(G c.2 + R c.1 c.2) / ε) *
        |deriv (fun s => R s c.2) c.1|) (volume.restrict W) := by
    simpa [Fclass] using hFclassInt.integrable
  have hweakLIntegralTarget :
      (∫⁻ c in W, ENNReal.ofReal (Real.exp (-(G c.2 + R c.1 c.2) / ε) *
        |D (c.1, c.2) (1, 0)|) ∂volume) < ⊤ := by
    simpa [Fweak, v] using hweakLIntegral
  refine ⟨hsmall, hWcompact, hWclosureSub, hRlip, D, hDweak, C, ?_, ?_,
    ⟨Cexp, hCexp⟩, hYintegrand, hYlintegral, hYintegralPos,
    hFclassIntTarget, hFweakIntTarget, hweakLIntegralTarget,
    hclassIntegralNonneg, ?_⟩
  · exact hDbound
  · exact hDdirW
  · exact hintegralIdentity

/-- The eventual finiteness of the diffusive defect integral: on an eventual fixed positive-noise
window, the source defect and its weak-derivative form are integrable and have the same finite
integral. -/
theorem diffusiveDefectIntegrability {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (γ : ℝ) (hγ : 0 < γ) (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (Hs r₀ rs : ℝ)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (δ : ℝ → ℝ)
    (hprofiles : ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ G ∧
      (∀ s, 0 ≤ g s) ∧ (∀ y, 0 ≤ G y) ∧ g 0 = 0 ∧ G 0 = 0 ∧
      Bornology.IsBounded {s | g s < r₀} ∧ Bornology.IsBounded {y | G y < r₀})
    (hr₀ : 0 < r₀) (hrs : 0 < rs ∧ 4 * rs < r₀)
    (hscalePos : ∀ ε > 0, 0 < δ ε)
    (hscale : Filter.Tendsto δ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
      fun s y => GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
    let Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))) := {y | G y < rs}
    ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      0 < ε ∧ 2 * δ ε < r₀ ∧
      IsCompact (closure ({s | g s < 2 * δ ε} ×ˢ Y)) ∧
      closure ({s | g s < 2 * δ ε} ×ˢ Y) ⊆ {s | g s < r₀} ×ˢ {y | G y < r₀} ∧
      LocallyLipschitz (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => R c.1 c.2) ∧
      ∃ D : (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) →
          (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) →L[ℝ] ℝ,
        TauCeti.HasWeakFDerivOn volume
          (⊤ : TopologicalSpace.Opens (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))))
          (fun c => R c.1 c.2) D ∧
        ∃ C : ℝ≥0,
          (∀ᵐ c ∂(volume.restrict ({s | g s < 2 * δ ε} ×ˢ Y)),
            ‖D (c.1, c.2)‖ ≤ C) ∧
          (∀ᵐ c ∂(volume.restrict ({s | g s < 2 * δ ε} ×ˢ Y)),
            deriv (fun t : ℝ => R t c.2) c.1 = D (c.1, c.2) (1, 0)) ∧
          (∃ Cexp : ℝ, ∀ c ∈ ({s | g s < 2 * δ ε} ×ˢ Y),
            Real.exp (-(G c.2 + R c.1 c.2) / ε) ≤ Cexp) ∧
          Integrable (fun y => Real.exp (-G y / ε)) (volume.restrict Y) ∧
          (∫⁻ y in Y, ENNReal.ofReal (Real.exp (-G y / ε)) ∂volume) < ⊤ ∧
          0 < ∫ y in Y, Real.exp (-G y / ε) ∂volume ∧
          Integrable (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
            Real.exp (-(G c.2 + R c.1 c.2) / ε) *
              |deriv (fun s => R s c.2) c.1|)
            (volume.restrict ({s | g s < 2 * δ ε} ×ˢ Y)) ∧
          Integrable (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
            Real.exp (-(G c.2 + R c.1 c.2) / ε) *
              |D (c.1, c.2) (1, 0)|)
            (volume.restrict ({s | g s < 2 * δ ε} ×ˢ Y)) ∧
          (∫⁻ c in ({s | g s < 2 * δ ε} ×ˢ Y),
            ENNReal.ofReal (Real.exp (-(G c.2 + R c.1 c.2) / ε) *
              |D (c.1, c.2) (1, 0)|) ∂volume) < ⊤ ∧
          0 ≤ ∫ c in ({s | g s < 2 * δ ε} ×ˢ Y),
            Real.exp (-(G c.2 + R c.1 c.2) / ε) *
              |deriv (fun s => R s c.2) c.1| ∂volume ∧
          (∫ c in ({s | g s < 2 * δ ε} ×ˢ Y),
            Real.exp (-(G c.2 + R c.1 c.2) / ε) *
              |deriv (fun s => R s c.2) c.1| ∂volume) =
          (∫⁻ c in ({s | g s < 2 * δ ε} ×ˢ Y),
            ENNReal.ofReal (Real.exp (-(G c.2 + R c.1 c.2) / ε) *
              |D (c.1, c.2) (1, 0)|) ∂volume).toReal := by
  have hsmall : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), 2 * δ ε < r₀ := by
    have hevent : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), δ ε < r₀ / 2 :=
      hscale.eventually (Iio_mem_nhds (by positivity))
    filter_upwards [hevent] with ε hε
    linarith
  filter_upwards [self_mem_nhdsWithin, hsmall] with ε hε hδ
  have hεpos : 0 < ε := hε
  exact ⟨hεpos, diffusiveDefectIntegrabilityAt U hUlip γ hγ z P Hs r₀ rs g G δ ε
    hprofiles hr₀ hrs hscalePos hεpos hδ⟩

end GKEK.Internal.Assembly
