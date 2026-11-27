/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CgRemNeckReductionDefectTransfer
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsNorm
public import GeometricKineticEK.Helper.Wells.Defs
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Frozen.Defs.IsTerminal

/-!
# The differentiated-remainder term of the kinetic path integration by parts

The direct defect error step in the proof of Theorem (thm:ek-geometric-capacity): the signed
longitudinal defect pairing `J_ε` of the kinetic trial field is bounded by the unsigned defect
integral of the original defect specification, and is `o(K_ε)`. -/

@[expose] public section

namespace GKEK.Internal.Diffusive

open MeasureTheory Filter Set Topology
open scoped ContDiff

/-! ### The majorant is integrable on the shrinking defect window -/

/-- Local copy of the private lemma `neckReductionDefectIntegrableAt` of
`GeometricKineticEK.Helper.Diffusive.CgRemNeckReductionDefectTransfer` (same repository, the defect
transfer step in the proof of Remark (cg:rem:neck-reduction)): the unsigned defect integrand is
integrable on `{g < 2δ} × {G < rs}` once `2δ < r₀`. -/
private theorem defectMajorantIntegrableOn {d : ℕ}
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
  have hWfinite : volume W ≠ ⊤ := hWbounded.measure_lt_top.ne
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

/-! ### Pointwise ranges -/

/-- The selected forward potential takes values in `[0,1]` everywhere: in the source domain by the
stored selection data, and otherwise it is the junk value `0` (Lemma (ca:lem:kinetic-weak-capacity),
equation (eq:potential-selection)). -/
private theorem selectedForward_mem_Icc {d : ℕ} (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (A B : Set (GKEK.Phase d)) (x : GKEK.Phase d) :
    GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x ∈ Icc (0 : ℝ) 1 := by
  unfold GKEK.Internal.Wells.selectedForwardPotential
  rcases hc : GKEK.Internal.Wells.chosenPotentialSelectionData U γ ε A B with _ | data
  · simp
  · simp only
    obtain ⟨-, -, -, -, -, -, -, hbd, -⟩ := data.fullSpecification
    exact ⟨(hbd x).2.2.1, (hbd x).2.2.2⟩

/-- The four-factor pointwise bound for the signed defect integrand. -/
private theorem defect_term_le {c ψ e D H : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (hψ : ψ ∈ Icc (0 : ℝ) 1) (he : 0 ≤ e) (hH : H ∈ Icc (0 : ℝ) 1) :
    |c * ψ * e * D * H| ≤ e * |D| := by
  have h1 : |c * ψ * e * D * H| = c * ψ * H * (e * |D|) := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hc.1, abs_of_nonneg hψ.1,
      abs_of_nonneg he, abs_of_nonneg hH.1]
    ring
  rw [h1]
  have hnn : 0 ≤ e * |D| := mul_nonneg he (abs_nonneg _)
  have h2 : c * ψ * H ≤ 1 := by
    have h3 : c * ψ ≤ 1 := by nlinarith [hc.1, hc.2, hψ.1, hψ.2]
    nlinarith [hc.1, hψ.1, hH.1, hH.2, mul_nonneg hc.1 hψ.1]
  calc c * ψ * H * (e * |D|) ≤ 1 * (e * |D|) := mul_le_mul_of_nonneg_right h2 hnn
    _ = e * |D| := one_mul _

/-! ### Iterated integral against an integrable majorant -/

/-- An iterated integral over `I` and `Y` of a function dominated on `Y` by a nonnegative
integrable function `Ψ` on the product is bounded by the full integral of `Ψ`. -/
private theorem abs_iterated_le {N : ℕ} (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin N)))
    (hY : MeasurableSet Y) (F : ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (Ψ : ℝ × EuclideanSpace ℝ (Fin N) → ℝ) (hΨ : Integrable Ψ volume)
    (hΨ0 : ∀ c, 0 ≤ Ψ c) (hF : ∀ s, ∀ y ∈ Y, |F s y| ≤ Ψ (s, y)) :
    |∫ s in I, ∫ y in Y, F s y| ≤ ∫ c, Ψ c := by
  have hfib : ∀ᵐ s : ℝ, Integrable (fun y => Ψ (s, y)) volume := hΨ.prod_right_ae
  have hb : Integrable (fun s : ℝ => ∫ y, Ψ (s, y)) volume := hΨ.integral_prod_left
  have hbnn : ∀ s : ℝ, 0 ≤ ∫ y, Ψ (s, y) := fun s => integral_nonneg fun y => hΨ0 _
  have hstep1 : ∀ᵐ s : ℝ, |∫ y in Y, F s y| ≤ ∫ y, Ψ (s, y) := by
    filter_upwards [hfib] with s hs
    calc |∫ y in Y, F s y| ≤ ∫ y in Y, |F s y| := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y => F s y)
      _ ≤ ∫ y in Y, Ψ (s, y) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun y => abs_nonneg _)
            hs.integrableOn ?_
          exact (ae_restrict_iff' hY).2 (Eventually.of_forall fun y hy => hF s y hy)
      _ ≤ ∫ y, Ψ (s, y) :=
          setIntegral_le_integral hs (Eventually.of_forall fun y => hΨ0 _)
  calc |∫ s in I, ∫ y in Y, F s y| ≤ ∫ s in I, |∫ y in Y, F s y| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := volume.restrict I) (fun s => ∫ y in Y, F s y)
    _ ≤ ∫ s in I, ∫ y, Ψ (s, y) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun s => abs_nonneg _)
          hb.integrableOn ?_
        exact ae_restrict_of_ae hstep1
    _ ≤ ∫ s, ∫ y, Ψ (s, y) :=
        setIntegral_le_integral hb (Eventually.of_forall hbnn)
    _ = ∫ c, Ψ c := (integral_prod Ψ hΨ).symm

set_option linter.unusedVariables false in
/-- The direct defect error step in the proof of Theorem (thm:ek-geometric-capacity). The signed
longitudinal defect pairing `J_ε` of the kinetic trial field with the selected forward potential is
bounded by `a e^{-H_*/ε} / L_ε` times the unsigned defect integral over `{g < 2δ_ε} × Y`; the
normalizers `L_ε`, `K_ε` are eventually positive, `h_ε` takes values in `[0,1]` almost everywhere,
and `J_ε = o(K_ε)`. -/
theorem directDefectError {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ a : ℝ) (hγ : 0 < γ) (qa qb : GKEK.Pos d)
    (hStanding : GKEK.Standing U qa qb) (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (Hstar rstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY)
    (rtilde : ℝ) (hScale : 0 < rtilde ∧ 100 * rtilde < rstar) (I : Set ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hIY : I = {s | (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle) s <
        4 * rtilde} ∧
      Y = {y | (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) y < rtilde})
    (theta : GKEK.Internal.Diffusive.KineticProfileCutoff)
    (chi : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (hchi : ContDiff ℝ ∞ chi ∧ HasCompactSupport chi ∧ tsupport chi ⊆ Y ∧
      ∀ y, chi y ∈ Set.Icc (0 : ℝ) 1)
    (lam : ℝ) (A B : Set (GKEK.Phase d)) (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B) (hAB : Disjoint A B) :
    let g := GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle
    let G := GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle
    let R := GKEK.Internal.Diffusive.selectedSaddleRemainder hSaddle
    let delta := GKEK.Internal.Diffusive.selectedSaddleDefectScale hSaddle
    let L := fun ε => ∫ s in I, theta.toFun (g s / delta ε) * Real.exp (-g s / ε)
    let Z := fun ε => GKEK.Internal.Diffusive.transverseProfileIntegral G Y ε
    let K := fun ε => GKEK.Internal.Diffusive.modelCapacity ε a Hstar (Z ε)
      (GKEK.Internal.Diffusive.profileIntegral g I ε)
    let h := fun ε => GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
    let J := fun ε => (a * Real.exp (-Hstar / ε) / L ε) *
      (∫ s in I, ∫ y in Y, chi y * theta.toFun (g s / delta ε) *
        Real.exp (-(G y + R s y) / ε) * deriv (fun t => R t y) s *
          h ε (z + P (WithLp.toLp 2 (s, y))) ∂volume ∂volume)
    Tendsto (fun ε => |J ε| / K ε) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < L ε ∧ 0 < K ε) ∧
      (∀ ε, 0 < ε → ∀ᵐ v ∂volume, h ε v ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), |J ε| ≤ (a * Real.exp (-Hstar / ε) / L ε) *
        (∫ c in ({s | g s < 2 * delta ε} ×ˢ Y),
          Real.exp (-(G c.2 + R c.1 c.2) / ε) * |deriv (fun s => R s c.2) c.1|) := by
  classical
  intro g G R delta L Z K h J
  obtain ⟨-, hnp, -, ha, -⟩ := hSaddle.chart
  have hapos : 0 < a := by
    rw [ha]
    exact mul_pos hγ (pow_pos (norm_pos_iff.mpr hnp) 2)
  have hMass := kineticCsNormMassBounds hd U γ a hγ qa qb z n E P I Y Hstar rstar IY hSaddle
    rtilde hScale hIY theta 0 0
  have hpos : ∀ ε, 0 < ε → 0 < L ε ∧ 0 < profileIntegral g I ε ∧ 0 < Z ε ∧ 0 < K ε :=
    fun ε hε => hMass.1 ε hε
  have hratio : Tendsto (fun ε => L ε / profileIntegral g I ε) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    hMass.2
  have hDef := neckReductionDefectTransfer hd U hStanding.lip γ hγ qa qb z n E P Hstar a rstar IY
    hSaddle rtilde hScale
  obtain ⟨-, hDtend, hsmall⟩ := hDef
  let r₀ := selectedSaddleProfileRadius hSaddle
  have hprof1 : 0 < r₀ ∧ ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ G ∧ (∀ s, 0 ≤ g s) := by
    simpa [r₀, g, G] using selectedSaddleProfileAssumptions hSaddle
  obtain ⟨hr₀, hgconv, hGconv, hgnn⟩ := hprof1
  have hprof4 : (∀ y, 0 ≤ G y) ∧ g 0 = 0 ∧ G 0 = 0 ∧ Bornology.IsBounded {s | g s < r₀} := by
    simpa [r₀, g, G] using selectedSaddleProfileTail4 hSaddle
  obtain ⟨hGnn, hgzero, hGzero, hgbounded⟩ := hprof4
  obtain ⟨hGBoundedRaw, -, -, -⟩ := selectedSaddleProfileTail8 hSaddle
  have hGBounded : Bornology.IsBounded {y | G y < r₀} := by
    simpa only [r₀, G, selectedSaddleProfileRadius, selectedSaddleTransverseProfile] using
      hGBoundedRaw
  obtain ⟨h4rRaw, -, -, -⟩ := selectedSaddleProfileTail16 hSaddle
  have h4r : 4 * rstar < r₀ := by
    simpa only [r₀, selectedSaddleProfileRadius] using h4rRaw
  have h4t : 4 * rtilde < r₀ := by nlinarith [hScale.1, hScale.2, h4r]
  have hgcont : Continuous g := continuousOn_univ.mp (hgconv.continuousOn isOpen_univ)
  have hGcont : Continuous G := continuousOn_univ.mp (hGconv.continuousOn isOpen_univ)
  have hYopen : IsOpen Y := by
    rw [hIY.2]
    exact isOpen_lt hGcont continuous_const
  have hDtend' : Tendsto (fun ε => (∫ c in ({s | g s < 2 * delta ε} ×ˢ Y),
      Real.exp (-(G c.2 + R c.1 c.2) / ε) * |deriv (fun s => R s c.2) c.1|) / (ε * Z ε))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hY := hIY.2
    subst hY
    exact hDtend
  have hεpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hsmallr : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 2 * delta ε < r₀ := by
    filter_upwards [hsmall] with ε hε
    linarith [hε.1]
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |J ε| ≤ (a * Real.exp (-Hstar / ε) / L ε) *
      (∫ c in ({s | g s < 2 * delta ε} ×ˢ Y),
        Real.exp (-(G c.2 + R c.1 c.2) / ε) * |deriv (fun s => R s c.2) c.1|) := by
    filter_upwards [hεpos, hsmallr] with ε hε hδr
    have hδ : 0 < delta ε := (selectedSaddleDefectScale_spec hSaddle).1 ε hε
    have hInt : IntegrableOn (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
        Real.exp (-(G c.2 + R c.1 c.2) / ε) * |deriv (fun s => R s c.2) c.1|)
        ({s | g s < 2 * delta ε} ×ˢ Y) volume := by
      have hY := hIY.2
      subst hY
      exact defectMajorantIntegrableOn U hStanding.lip z P Hstar r₀ rtilde g G (delta ε) ε
        ⟨hgconv, hGconv, hgnn, hGnn, hgzero, hGzero, hgbounded, hGBounded⟩
        ⟨hScale.1, h4t⟩ hε hδr
    have hWm : MeasurableSet ({s | g s < 2 * delta ε} ×ˢ Y) :=
      (isOpen_lt hgcont continuous_const).measurableSet.prod hYopen.measurableSet
    set W : Set (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) := {s | g s < 2 * delta ε} ×ˢ Y
      with hW
    set Bf : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun c =>
      Real.exp (-(G c.2 + R c.1 c.2) / ε) * |deriv (fun s => R s c.2) c.1| with hBf
    have hΨint : Integrable (W.indicator Bf) volume := (integrable_indicator_iff hWm).2 hInt
    have hΨ0 : ∀ c, 0 ≤ W.indicator Bf c := fun c =>
      Set.indicator_nonneg (fun c _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) c
    have hF : ∀ s, ∀ y ∈ Y, |chi y * theta.toFun (g s / delta ε) *
        Real.exp (-(G y + R s y) / ε) * deriv (fun t => R t y) s *
          h ε (z + P (WithLp.toLp 2 (s, y)))| ≤ W.indicator Bf (s, y) := by
      intro s y hy
      by_cases hs : g s < 2 * delta ε
      · have hmem : (s, y) ∈ W := ⟨hs, hy⟩
        rw [Set.indicator_of_mem hmem]
        exact defect_term_le (hchi.2.2.2 y)
          (theta.range _ (div_nonneg (hgnn s) hδ.le)) (Real.exp_pos _).le
          (selectedForward_mem_Icc U γ ε A B _)
      · have hz : theta.toFun (g s / delta ε) = 0 :=
          theta.zero _ (by rw [le_div_iff₀ hδ]; linarith)
        rw [hz]
        simpa using hΨ0 (s, y)
    have hmain := abs_iterated_le I Y hYopen.measurableSet _ _ hΨint hΨ0 hF
    have hLpos := (hpos ε hε).1
    have hfac : 0 < a * Real.exp (-Hstar / ε) / L ε :=
      div_pos (mul_pos hapos (Real.exp_pos _)) hLpos
    calc |J ε| = (a * Real.exp (-Hstar / ε) / L ε) * |∫ s in I, ∫ y in Y,
          chi y * theta.toFun (g s / delta ε) * Real.exp (-(G y + R s y) / ε) *
            deriv (fun t => R t y) s * h ε (z + P (WithLp.toLp 2 (s, y)))| := by
          simp only [J]
          rw [abs_mul, abs_of_pos hfac]
      _ ≤ (a * Real.exp (-Hstar / ε) / L ε) * ∫ c, W.indicator Bf c :=
          mul_le_mul_of_nonneg_left hmain hfac.le
      _ = _ := by rw [integral_indicator hWm]
  refine ⟨?_, ?_, ?_, hbound⟩
  · -- the `o(K)` limit
    have hinv : Tendsto (fun ε => profileIntegral g I ε / L ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have := hratio.inv₀ (one_ne_zero (α := ℝ))
      simpa only [inv_div, inv_one] using this
    have hprod := hDtend'.mul hinv
    rw [zero_mul] at hprod
    refine squeeze_zero' ?_ ?_ hprod
    · filter_upwards [hεpos] with ε hε
      exact div_nonneg (abs_nonneg _) (hpos ε hε).2.2.2.le
    · filter_upwards [hεpos, hbound] with ε hε hb
      obtain ⟨hL, hIg, hZ, hK⟩ := hpos ε hε
      refine (div_le_div_of_nonneg_right hb hK.le).trans_eq ?_
      simp only [K, modelCapacity]
      field_simp
  · filter_upwards [hεpos] with ε hε
    exact ⟨(hpos ε hε).1, (hpos ε hε).2.2.2⟩
  · intro ε hε
    exact Eventually.of_forall fun v => selectedForward_mem_Icc U γ ε A B v

end GKEK.Internal.Diffusive
