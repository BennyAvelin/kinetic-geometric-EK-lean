/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs
public import GeometricKineticEK.Helper.Cusp.ShRigidCoordinateTransport
public import GeometricKineticEK.Helper.Capacity.CaThmEnergy
public import GeometricKineticEK.Helper.Capacity.CaTerminalEllipsoidLipschitz
public import GeometricKineticEK.Helper.Wells.EqPotentialSelectionCapacityIdentification
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence

/-! # Reflected weak equation

The reflected weak equation step in the proof of Proposition (sh:prop:branches). -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Cusp

private theorem cuspTerminalContainsBall {d : ℕ} (U : Pos d → ℝ) (lam : ℝ)
    (q : Pos d) (A : Set (Phase d)) (hA : GKEK.IsTerminal U lam q A) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (Phase.mk q 0) r ⊆ A := by
  rcases hA.1 with ⟨θ, R, hθ, hR, hAeq⟩
  refine ⟨R / (2 + |θ|), div_pos hR (by positivity), ?_⟩
  intro x hx
  rw [hAeq, GKEK.tiltedEllipsoid]
  have hdist : dist x (Phase.mk q 0) < R / (2 + |θ|) := Metric.mem_ball.mp hx
  have hs : ‖x - Phase.mk q 0‖ < R / (2 + |θ|) := by
    simpa [dist_eq_norm] using hdist
  have hq : ‖x.q - q‖ ≤ ‖x - Phase.mk q 0‖ := by
    have h := WithLp.norm_fst_le (Pos d) (x - Phase.mk q 0)
    simpa [GKEK.Phase.q, GKEK.Phase.mk] using h
  have hp : ‖x.p‖ ≤ ‖x - Phase.mk q 0‖ := by
    have h := WithLp.norm_snd_le (Pos d) (x - Phase.mk q 0)
    simpa [GKEK.Phase.p, GKEK.Phase.mk] using h
  have hqR : ‖x.q - q‖ < R / (2 + |θ|) := lt_of_le_of_lt hq hs
  have hpR : ‖x.p‖ < R / (2 + |θ|) := lt_of_le_of_lt hp hs
  have hsecond : ‖x.p + θ • (x.q - q)‖ ≤ (1 + |θ|) * ‖x - Phase.mk q 0‖ := by
    calc
      ‖x.p + θ • (x.q - q)‖ ≤ ‖x.p‖ + ‖θ • (x.q - q)‖ := norm_add_le _ _
      _ = ‖x.p‖ + |θ| * ‖x.q - q‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖x - Phase.mk q 0‖ + |θ| * ‖x - Phase.mk q 0‖ :=
        add_le_add hp (mul_le_mul_of_nonneg_left hq (abs_nonneg θ))
      _ = (1 + |θ|) * ‖x - Phase.mk q 0‖ := by ring
  have hsquare : (2 + |θ|) ^ 2 * ‖x - Phase.mk q 0‖ ^ 2 < R ^ 2 := by
    have hden : 0 < 2 + |θ| := by positivity
    have hmul : ‖x - Phase.mk q 0‖ * (2 + |θ|) < R := (lt_div_iff₀ hden).mp hs
    have hmul' : (2 + |θ|) * ‖x - Phase.mk q 0‖ < R := by nlinarith [hmul]
    have hnonneg : 0 ≤ (2 + |θ|) * ‖x - Phase.mk q 0‖ := by positivity
    have hRnn : 0 ≤ R := le_of_lt hR
    have := (sq_lt_sq₀ hnonneg hRnn).2 hmul'
    simpa [mul_pow] using this
  have hcoeff : 1 + (1 + |θ|) ^ 2 ≤ (2 + |θ|) ^ 2 := by
    nlinarith [sq_nonneg |θ|, abs_nonneg θ]
  have hq2 : ‖x.q - q‖ ^ 2 ≤ ‖x - Phase.mk q 0‖ ^ 2 := by
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hq
  have hsecond2 : ‖x.p + θ • (x.q - q)‖ ^ 2 ≤
      ((1 + |θ|) * ‖x - Phase.mk q 0‖) ^ 2 := by
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hsecond
  change ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2 ≤ R ^ 2
  apply le_of_lt
  calc
    ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2
        ≤ ‖x - Phase.mk q 0‖ ^ 2 +
          ((1 + |θ|) * ‖x - Phase.mk q 0‖) ^ 2 := add_le_add hq2 hsecond2
    _ ≤ (2 + |θ|) ^ 2 * ‖x - Phase.mk q 0‖ ^ 2 := by
      nlinarith [sq_nonneg (‖x - Phase.mk q 0‖), hcoeff]
    _ < R ^ 2 := hsquare

private noncomputable def cuspChartFirstReflection {m : ℕ} :
    GKEK.Chart m ≃ₗᵢ[ℝ] GKEK.Chart m :=
  LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.neg ℝ)
    (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin m)))

private noncomputable def cuspReflectedLinearIsometry {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1}
    {U : Pos d → ℝ} {qa qb : Pos d}
    (geo : CuspGeometrySeparation hd U qa qb) :
    Pos d ≃ₗᵢ[ℝ] Pos d := by
  exact geo.chart.linearIsometryEquiv.trans
    ((cuspChartFirstReflection (m := d - 1)).trans geo.chart.linearIsometryEquiv.symm)

private theorem cuspChartReflection_involutive {m : ℕ} (x : GKEK.Chart m) :
    cuspChartFirstReflection (cuspChartFirstReflection x) = x := by
  apply WithLp.ofLp_injective (p := 2)
  apply Prod.ext
  · change -(-x.ofLp.1) = x.ofLp.1
    exact neg_neg _
  · change x.ofLp.2 = x.ofLp.2
    rfl

private theorem cuspReflectedLinearIsometry_involutive {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1}
    {U : Pos d → ℝ} {qa qb : Pos d}
    (geo : CuspGeometrySeparation hd U qa qb) (x : Pos d) :
    cuspReflectedLinearIsometry geo (cuspReflectedLinearIsometry geo x) = x := by
  simp only [cuspReflectedLinearIsometry, LinearIsometryEquiv.trans_apply]
  rw [geo.chart.linearIsometryEquiv.apply_symm_apply]
  rw [cuspChartReflection_involutive]
  exact geo.chart.linearIsometryEquiv.symm_apply_apply x

private theorem cuspReflectedConfigurationFormula {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1}
    {U : Pos d → ℝ} {qa qb : Pos d}
    (geo : CuspGeometrySeparation hd U qa qb) (q : Pos d) :
    geo.chart.symm (cuspChartFirstReflection (m := d - 1) (geo.chart q)) =
      cuspReflectedLinearIsometry geo
        (q - (geo.chart.symm 0 - cuspReflectedLinearIsometry geo (geo.chart.symm 0))) := by
  let L := geo.chart.linearIsometryEquiv
  let c : Pos d := geo.chart.symm 0
  let O := cuspReflectedLinearIsometry geo
  have hzero : geo.chart c = 0 := by simp [c]
  have hchart : geo.chart q = L (q - c) := by
    have h := geo.chart.map_vsub q c
    simpa [c, hzero] using h.symm
  have hchartSymm (y : GKEK.Chart (d - 1)) : geo.chart.symm y = L.symm y + c := by
    have h := geo.chart.map_vsub (geo.chart.symm y) c
    have hmap : L (geo.chart.symm y - c) = y := by
      simpa [c, hzero, vsub_eq_sub] using h
    have hsub : geo.chart.symm y - c = L.symm y := by
      apply L.injective
      calc
        L (geo.chart.symm y - c) = y := hmap
        _ = L (L.symm y) := (L.apply_symm_apply y).symm
    calc
      geo.chart.symm y = (geo.chart.symm y - c) + c := by abel
      _ = L.symm y + c := by rw [hsub]
  have hOformula (x : Pos d) : O x = L.symm (cuspChartFirstReflection (L x)) := by
    change L.symm (cuspChartFirstReflection (L x)) = _
    rfl
  have hO2c : O (O c) = c := cuspReflectedLinearIsometry_involutive geo c
  rw [hchartSymm, hchart, hOformula]
  have hL : L.symm (cuspChartFirstReflection (L (q - c))) = O (q - c) :=
    (hOformula (q - c)).symm
  rw [hL]
  change O (q - c) + c = O (q - (c - O c))
  have hcenter : O (c - O c) = O c - c := by rw [map_sub, hO2c]
  rw [O.map_sub, O.map_sub, hcenter]
  abel

private def cuspMomentumDirection {d : ℕ} (i : Fin d) : Phase d :=
  Phase.mk 0 (EuclideanSpace.single i 1)

private theorem cuspPhaseMomentumPartial_eq_fderiv {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ 1 φ) (i : Fin d)
    (x : Phase d) :
    GKEK.phaseMomentumPartial φ i x =
      fderiv ℝ φ x (cuspMomentumDirection i) := by
  let e : Pos d := EuclideanSpace.single i 1
  let L : Pos d →ₗ[ℝ] Phase d :=
    (WithLp.linearEquiv 2 ℝ (Pos d × Pos d)).symm.toLinearMap.comp
      (LinearMap.inr ℝ (Pos d) (Pos d))
  have hmap (p : Pos d) : Phase.mk x.q p = L p + Phase.mk x.q 0 := by
    change WithLp.toLp 2 (x.q, p) =
      WithLp.toLp 2 (0, p) + WithLp.toLp 2 (x.q, 0)
    rw [← WithLp.toLp_add]
    congr 1
    ext <;> simp
  let A : Pos d →ᵃ[ℝ] Phase d := AffineMap.mk'
    (fun p => Phase.mk x.q p) L 0 (by intro p; simpa using hmap p)
  have hAc : ContDiff ℝ 1 (A : Pos d → Phase d) :=
    (⟨A, A.continuous_of_finiteDimensional⟩ : Pos d →ᴬ[ℝ] Phase d).contDiff
  let pslice : Pos d → ℝ := fun p => φ (Phase.mk x.q p)
  have hslice : ContDiff ℝ 1 pslice := by
    simpa [Function.comp_def, A, pslice] using hφ.comp hAc
  have hpd : DifferentiableAt ℝ pslice x.p :=
    (hslice.differentiable (by norm_num)).differentiableAt
  have hphase : DifferentiableAt ℝ φ x :=
    (hφ.differentiable (by norm_num)).differentiableAt
  have hcoord : HasDerivAt (fun t : ℝ => pslice (x.p + t • e))
      (fderiv ℝ pslice x.p e) 0 := by
    have hline : HasDerivAt (fun t : ℝ => x.p + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.p
    have hpd0 : HasFDerivAt pslice (fderiv ℝ pslice x.p)
        (x.p + (0 : ℝ) • e) := by simpa using hpd.hasFDerivAt
    simpa [Function.comp_def] using hpd0.comp_hasDerivAt 0 hline
  have hphaseLine : HasDerivAt
      (fun t : ℝ => φ (x + t • cuspMomentumDirection i))
      (fderiv ℝ φ x (cuspMomentumDirection i)) 0 :=
    hphase.hasFDerivAt.hasLineDerivAt (cuspMomentumDirection i)
  have hphaseCoord (t : ℝ) :
      Phase.mk x.q (x.p + t • e) = x + t • cuspMomentumDirection i := by
    apply WithLp.ofLp_injective (p := (2 : ℝ≥0∞))
    apply Prod.ext <;>
      simp [cuspMomentumDirection, Phase.mk, Phase.q, Phase.p,
        WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hfun : (fun t : ℝ => pslice (x.p + t • e)) =
      (fun t => φ (x + t • cuspMomentumDirection i)) := by
    funext t
    exact congrArg φ (hphaseCoord t)
  have hline : GKEK.phaseMomentumPartial φ i x =
      lineDeriv ℝ φ x (cuspMomentumDirection i) := by
    rw [GKEK.phaseMomentumPartial]
    change fderiv ℝ pslice x.p e =
      lineDeriv ℝ φ x (cuspMomentumDirection i)
    rw [lineDeriv, ← hfun]
    exact hcoord.deriv.symm
  rw [hline]
  exact hphase.lineDeriv_eq_fderiv

private theorem cuspMomentumPartialZeroOutside {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ 1 φ) (i : Fin d)
    (x : Phase d) (hx : x ∉ tsupport φ) :
    GKEK.phaseMomentumPartial φ i x = 0 := by
  rw [cuspPhaseMomentumPartial_eq_fderiv φ hφ i x]
  have hzero : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    notMem_tsupport_iff_eventuallyEq.mp hx
  have hfd : fderiv ℝ φ x = 0 := by simpa using hzero.fderiv_eq
  exact congrArg (fun T : Phase d →L[ℝ] ℝ => T (cuspMomentumDirection i)) hfd

set_option linter.style.haveILetI false in
private theorem cuspLocallyMemLpOnToLocallyIntegrable {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (D : Set (Phase d))
    (hD : IsOpen D) (f : Phase d → E)
    (hf : GKEK.LocallyMemLpOn volume D f) : LocallyIntegrableOn f D volume := by
  rw [locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  have hmem := hf K hK hKD
  have hKfinite : volume K < (⊤ : ℝ≥0∞) := hK.measure_lt_top
  letI cuspReflectedLocalFiniteMeasure : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hKfinite⟩
  exact hmem.integrable (by norm_num)

private theorem cuspRestrictWeakMomentumGradient {d : ℕ}
    (D : Set (Phase d)) (hD : IsOpen D) (u : Phase d → ℝ)
    (G : Phase d → Pos d)
    (hG : GKEK.HasWeakMomentumGradientOn Set.univ u G) :
    GKEK.HasWeakMomentumGradientOn D u G := by
  rcases hG with ⟨-, hGsm, huMem, hGMem, hIBP⟩
  refine ⟨hD, hGsm.mono_measure (Measure.restrict_mono_set volume (by
    intro x hx
    trivial)), ?_, ?_, ?_⟩
  · intro K hK hKD
    exact huMem K hK (subset_univ _)
  · intro K hK hKD
    exact hGMem K hK (subset_univ _)
  · intro φ hφ hφD i
    have hleft : ∫ x in D, u x * GKEK.phaseMomentumPartial φ i x ∂volume =
        ∫ x, u x * GKEK.phaseMomentumPartial φ i x ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hxφ : x ∉ tsupport φ := fun hs => hx (hφD hs)
      have hzero : GKEK.phaseMomentumPartial φ i x = 0 := by
        exact cuspMomentumPartialZeroOutside φ (hφ.1.of_le (by norm_num)) i x hxφ
      simp [hzero]
    have hright : ∫ x in D, G x i * φ x ∂volume = ∫ x, G x i * φ x ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hxφ : x ∉ tsupport φ := fun hs => hx (hφD hs)
      have hzero : φ x = 0 := by
        by_contra hne
        exact hxφ (subset_tsupport _ (Function.mem_support.mpr hne))
      simp [hzero]
    calc
      ∫ x in D, u x * GKEK.phaseMomentumPartial φ i x ∂volume =
          ∫ x, u x * GKEK.phaseMomentumPartial φ i x ∂volume := hleft
      _ = -∫ x, G x i * φ x ∂volume := by
        simpa using hIBP φ hφ (subset_univ _) i
      _ = -∫ x in D, G x i * φ x ∂volume := by rw [hright]

private theorem cuspMomentumPartialIntegralZero {d : ℕ}
    (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (i : Fin d) :
    ∫ x, GKEK.phaseMomentumPartial φ i x ∂(volume : Measure (Phase d)) = 0 := by
  rw [show (fun x => GKEK.phaseMomentumPartial φ i x) =
      fun x => fderiv ℝ φ x (cuspMomentumDirection i) from by
        funext x
        exact cuspPhaseMomentumPartial_eq_fderiv φ (hφ.1.of_le (by norm_num)) i x]
  exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
    (E := Phase d) (μ := volume) (hφ.1.of_le (by norm_num)) hφ.2
    (cuspMomentumDirection i)

set_option linter.style.haveILetI false in
private theorem cuspComplementWeakMomentumGradient {d : ℕ}
    (D : Set (Phase d)) (hD : IsOpen D) (f : Phase d → ℝ)
    (hfcont : Continuous f) (G : Phase d → Pos d)
    (hG : GKEK.HasWeakMomentumGradientOn D f G) :
    GKEK.HasWeakMomentumGradientOn D (fun x => 1 - f x) (fun x => -G x) := by
  rcases hG with ⟨-, hGsm, hfLoc, hGLoc, hIBP⟩
  refine ⟨hD, hGsm.neg, ?_, ?_, ?_⟩
  · intro K hK hKD
    letI cuspReflectedComplementFiniteRestrictK : IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa using hK.measure_lt_top⟩
    have hOne : MemLp (fun _ : Phase d => (1 : ℝ)) 2 (volume.restrict K) :=
      memLp_const (c := (1 : ℝ))
    exact hOne.sub (hfLoc K hK hKD)
  · intro K hK hKD
    exact (hGLoc K hK hKD).neg
  · intro φ hφ hφD i
    have hpartialTest : ContDiff ℝ ∞ (GKEK.phaseMomentumPartial φ i) := by
      rw [show GKEK.phaseMomentumPartial φ i =
          fun x => fderiv ℝ φ x (cuspMomentumDirection i) from by
            funext x
            exact cuspPhaseMomentumPartial_eq_fderiv φ
              (hφ.1.of_le (by norm_num)) i x]
      exact (hφ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hpartialCompact : HasCompactSupport (GKEK.phaseMomentumPartial φ i) := by
      rw [show GKEK.phaseMomentumPartial φ i =
          fun x => fderiv ℝ φ x (cuspMomentumDirection i) from by
            funext x
            exact cuspPhaseMomentumPartial_eq_fderiv φ
              (hφ.1.of_le (by norm_num)) i x]
      exact hφ.2.fderiv_apply ℝ (cuspMomentumDirection i)
    have hpartialInt : Integrable (GKEK.phaseMomentumPartial φ i) volume :=
      hpartialTest.continuous.integrable_of_hasCompactSupport hpartialCompact
    have hprodCont : Continuous (fun x => f x * GKEK.phaseMomentumPartial φ i x) :=
      hfcont.mul hpartialTest.continuous
    have hprodCompact : HasCompactSupport
        (fun x => f x * GKEK.phaseMomentumPartial φ i x) :=
      HasCompactSupport.of_support_subset_isCompact hpartialCompact (by
        intro x hx
        exact tsupport_mul_subset_right (f := f)
          (g := GKEK.phaseMomentumPartial φ i) (subset_tsupport _ hx))
    have hprodInt : Integrable
        (fun x => f x * GKEK.phaseMomentumPartial φ i x) volume :=
      hprodCont.integrable_of_hasCompactSupport hprodCompact
    have hpartialD :
        ∫ x in D, GKEK.phaseMomentumPartial φ i x ∂volume = 0 := by
      calc
        ∫ x in D, GKEK.phaseMomentumPartial φ i x ∂volume =
            ∫ x, GKEK.phaseMomentumPartial φ i x ∂volume := by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro x hx
          have hxφ : x ∉ tsupport φ := fun hs => hx (hφD hs)
          exact cuspMomentumPartialZeroOutside φ
            (hφ.1.of_le (by norm_num)) i x hxφ
        _ = 0 := cuspMomentumPartialIntegralZero φ hφ i
    have hpartialIntD :
        IntegrableOn (GKEK.phaseMomentumPartial φ i) D volume :=
      hpartialInt.mono_measure (by
        simpa using Measure.restrict_mono_set volume (subset_univ D))
    have hprodIntD :
        IntegrableOn (fun x => f x * GKEK.phaseMomentumPartial φ i x) D volume :=
      hprodInt.mono_measure (by
        simpa using Measure.restrict_mono_set volume (subset_univ D))
    have hPair := hIBP φ hφ hφD i
    calc
      ∫ x in D, (1 - f x) * GKEK.phaseMomentumPartial φ i x ∂volume =
          ∫ x in D, (GKEK.phaseMomentumPartial φ i x -
            f x * GKEK.phaseMomentumPartial φ i x) ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with x
        ring
      _ = (∫ x in D, GKEK.phaseMomentumPartial φ i x ∂volume) -
            ∫ x in D, f x * GKEK.phaseMomentumPartial φ i x ∂volume :=
        integral_sub hpartialIntD hprodIntD
      _ = 0 - (-(∫ x in D, (G x) i * φ x ∂volume)) := by
        rw [hpartialD, hPair]
      _ = -∫ x in D, (-G x) i * φ x ∂volume := by
        simp [PiLp.neg_apply, integral_neg, neg_mul]

private noncomputable def cuspZeroSignedRadonSource {d : ℕ}
    (D : Set (Phase d)) : GKEK.SignedRadonMeasureOn D :=
  ⟨0, 0, Measure.Regular.zero, Measure.Regular.zero,
    Measure.MutuallySingular.zero_right⟩

private theorem cuspContinuousLocallyIntegrableOn {d : ℕ}
    (D : Set (Phase d)) (hD : IsOpen D) (f : Phase d → ℝ)
    (hf : Continuous f) : LocallyIntegrableOn f D volume := by
  rw [locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  exact hf.continuousOn.integrableOn_compact hK

private theorem cuspSelectedForwardEnergyData {d : ℕ} (hd : 1 ≤ d)
    (U : Pos d → ℝ) (qa qb : Pos d) (hstand : GKEK.Standing U qa qb)
    (lam γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (A B : Set (Phase d)) (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B) (hAB : Disjoint A B) :
    ∃ G, Continuous (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) ∧
      (∀ x, 0 ≤ GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x ∧
        GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x ≤ 1) ∧
      GKEK.HasWeakMomentumGradientOn Set.univ
        (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) G ∧
      GKEK.WeakNegativeGeneratorEquationOn .forward (A ∪ B)ᶜ U γ ε
        (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) 0 := by
  classical
  obtain ⟨c, hc, C, hconf0⟩ := hstand.coercive
  let C₀ : ℝ := max C 0
  have hconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
    refine ⟨c, hc, C₀, le_max_right _ _, ?_⟩
    intro q
    have hC : C ≤ C₀ := le_max_left _ _
    dsimp [C₀]
    linarith [hconf0 q]
  have hqa_min : IsLocalMin U qa := by
    have hmem : qa ∈ {q | IsLocalMin U q} := by
      rw [hstand.minima]
      simp
    exact hmem
  have hqb_min : IsLocalMin U qb := by
    have hmem : qb ∈ {q | IsLocalMin U q} := by
      rw [hstand.minima]
      simp
    exact hmem
  have hminima : ∀ q, IsLocalMin U q → q = qa ∨ q = qb := by
    intro q hq
    have hmem : q ∈ ({qa, qb} : Set (Pos d)) := by
      rw [← hstand.minima]
      exact hq
    simpa using hmem
  have hconfWells : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
    refine ⟨c, C₀, hc, le_max_right _ _, ?_⟩
    intro q
    have hC : C ≤ C₀ := le_max_left _ _
    dsimp [C₀]
    linarith [hconf0 q]
  obtain ⟨hkCont, hCont, hpointCont, hstationaryCont,
      hrangeCont, hcontinuousCont, hholderCont, hExteriorCont⟩ :=
    GKEK.Internal.Capacity.kineticContinuity hd U hstand.lip hstand.nonneg hconf
      γ ε hγ hε qa qb lam A B hA hB hstand.ne hAB
  obtain ⟨A', B', hAeq, hBeq, hpack⟩ :=
    GKEK.Internal.Capacity.energyTheorem hd U hstand.lip hstand.nonneg hconf
      γ ε hγ hε qa qb lam A B hA hB hstand.ne hAB
  rcases hpack with
    ⟨hAB', hk, hkStar, h, hStar, μA, μB, ηA, ηB, G,
      hpoint, hrange, hstationary, hcontinuous, hholder,
      hfiniteA, hfiniteB, hfiniteηA, hfiniteηB,
      hfrontA, hfrontB, hfrontηA, hfrontηB,
      hpairForward, hpairAdjoint,
      hcontA, hcontB, hcontηA, hcontηB,
      hsourceMassEq, hWeakGrad, hGMem, hmassEnergy, hExterior,
      hboundaryA, hboundaryB, hpositive⟩
  obtain ⟨rA, hrA, hAball⟩ := cuspTerminalContainsBall U lam qa A hA
  obtain ⟨rB, hrB, hBball⟩ := cuspTerminalContainsBall U lam qb B hB
  have hA_ball : Metric.ball (Phase.mk qa 0) rA ⊆ A'.1 := by
    rw [hAeq]
    exact hAball
  have hB_ball : Metric.ball (Phase.mk qb 0) rB ⊆ B'.1 := by
    rw [hBeq]
    exact hBball
  have hA_well : A'.1 ⊆ GKEK.well U lam (Phase.mk qa 0) := by
    rw [hAeq]
    exact hA.2
  have hB_well : B'.1 ⊆ GKEK.well U lam (Phase.mk qb 0) := by
    rw [hBeq]
    exact hB.2
  have hstationaryCont' : ∀ k,
      GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε (hkCont k).1
        (fun x => k.1 * A'.1.indicator (fun _ => (1 : ℝ)) x -
          k.1 * (interior A'.1 ∪ interior B'.1).indicator (fun _ => (1 : ℝ)) x *
            (hkCont k).1 x) := by
    intro k
    simpa only [← hAeq, ← hBeq] using hstationaryCont k
  have hselected := GKEK.Internal.Wells.potentialSelectionCapacityIdentification
    (by omega : 0 < d) U hstand.lip hstand.nonneg hconfWells qa qb hqa_min hqb_min
    hstand.ne hminima γ ε lam rA rB hγ hε hrA hrB A' B' hAB' hA_ball hB_ball
    hA_well hB_well .forward hk h (fun k => (hstationary k).1)
      (fun x => (hpoint x).1)
  have hselectedCont := GKEK.Internal.Wells.potentialSelectionCapacityIdentification
    (by omega : 0 < d) U hstand.lip hstand.nonneg hconfWells qa qb hqa_min hqb_min
    hstand.ne hminima γ ε lam rA rB hγ hε hrA hrB A' B' hAB' hA_ball hB_ball
    hA_well hB_well .forward hkCont hCont hstationaryCont' hpointCont
  have hselectedEq : GKEK.Internal.Wells.selectedForwardPotential U γ ε A B = h := by
    funext x
    have hx := hselected x
    rw [← hAeq, ← hBeq]
    exact hx
  have hselectedContEq :
      GKEK.Internal.Wells.selectedForwardPotential U γ ε A B = hCont := by
    funext x
    have hx := hselectedCont x
    rw [← hAeq, ← hBeq]
    exact hx
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · rw [hselectedContEq]
    exact hcontinuousCont
  · intro x
    rw [hselectedContEq]
    exact ⟨(hrangeCont x).1, (hrangeCont x).2⟩
  · simpa only [hselectedEq] using hWeakGrad
  · rw [hselectedContEq]
    change GKEK.WeakNegativeGeneratorEquationOn .forward (A ∪ B)ᶜ U γ ε hCont
      (fun _ => (0 : ℝ))
    exact hExteriorCont

private theorem cuspOperatorGermCongr {d : ℕ} (U : Pos d → ℝ) (γ ε : ℝ)
    (f g : Phase d → ℝ) (x : Phase d) (hfg : f =ᶠ[𝓝 x] g) :
    GKEK.generator U γ ε (fun z => f z.2) (0, x) =
      GKEK.generator U γ ε (fun z => g z.2) (0, x) ∧
    GKEK.adjOp U γ ε (fun z => f z.2) (0, x) =
      GKEK.adjOp U γ ε (fun z => g z.2) (0, x) := by
  have hp : Continuous (fun p : Pos d => Phase.mk x.q p) := by
    change Continuous (fun p => WithLp.toLp 2 (x.q, p))
    fun_prop
  have hq : Continuous (fun q : Pos d => Phase.mk q x.p) := by
    change Continuous (fun q => WithLp.toLp 2 (q, x.p))
    fun_prop
  have hP := hfg.comp_tendsto hp.continuousAt.tendsto
  have hQ := hfg.comp_tendsto hq.continuousAt.tendsto
  have hgradP : GKEK.gradP (fun z => f z.2) (0, x) =
      GKEK.gradP (fun z => g z.2) (0, x) := hP.gradient_eq
  have hgradQ : GKEK.gradQ (fun z => f z.2) (0, x) =
      GKEK.gradQ (fun z => g z.2) (0, x) := hQ.gradient_eq
  have hlap : GKEK.lapP (fun z => f z.2) (0, x) =
      GKEK.lapP (fun z => g z.2) (0, x) :=
    (InnerProductSpace.laplacian_congr_nhds hP).eq_of_nhds
  exact ⟨by simp only [GKEK.generator, hgradP, hgradQ, hlap],
    by simp only [GKEK.adjOp, hgradP, hgradQ, hlap]⟩

private theorem cuspOperatorConst {d : ℕ} (U : Pos d → ℝ) (γ ε c : ℝ)
    (x : Phase d) :
    GKEK.generator U γ ε (fun _ : ℝ × Phase d => c) (0, x) = 0 ∧
    GKEK.adjOp U γ ε (fun _ : ℝ × Phase d => c) (0, x) = 0 := by
  simp [GKEK.generator, GKEK.adjOp, GKEK.gradQ, GKEK.gradP, GKEK.lapP]

private theorem cuspOperatorZeroOffSupport {d : ℕ} (U : Pos d → ℝ)
    (γ ε : ℝ) (φ : Phase d → ℝ) (x : Phase d)
    (hx : x ∉ tsupport φ) :
    GKEK.generator U γ ε (fun z => φ z.2) (0, x) = 0 ∧
    GKEK.adjOp U γ ε (fun z => φ z.2) (0, x) = 0 := by
  have hφ : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    notMem_tsupport_iff_eventuallyEq.mp hx
  have h := cuspOperatorGermCongr U γ ε φ (fun _ => (0 : ℝ)) x hφ
  have h0 := cuspOperatorConst U γ ε 0 x
  exact ⟨h.1.trans h0.1, h.2.trans h0.2⟩

private theorem cuspOperatorZeroNearOne {d : ℕ} (U : Pos d → ℝ)
    (γ ε : ℝ) (a : Phase d → ℝ) (x : Phase d)
    (ha : a =ᶠ[𝓝 x] fun _ => (1 : ℝ)) :
    GKEK.generator U γ ε (fun z => a z.2) (0, x) = 0 ∧
    GKEK.adjOp U γ ε (fun z => a z.2) (0, x) = 0 := by
  have h := cuspOperatorGermCongr U γ ε a (fun _ => (1 : ℝ)) x ha
  have h1 := cuspOperatorConst U γ ε 1 x
  exact ⟨h.1.trans h1.1, h.2.trans h1.2⟩

private theorem cuspSmoothCutoffOneNearCompact {d : ℕ}
    (K : Set (Phase d)) (hK : IsCompact K) :
    ∃ a : Phase d → ℝ, GKEK.IsPhaseTest a ∧
      ∀ x ∈ K, a =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : Phase d)
  let b : ContDiffBump (0 : Phase d) :=
    ⟨max R 1, max R 1 + 1, lt_of_lt_of_le one_pos (le_max_right _ _), by linarith⟩
  refine ⟨b, ⟨b.contDiff, b.hasCompactSupport⟩, fun x hx => ?_⟩
  have hball : Metric.ball (0 : Phase d) (max R 1) ∈ 𝓝 x :=
    Metric.isOpen_ball.mem_nhds
      (Metric.ball_subset_ball (le_max_left _ _) (hR hx))
  filter_upwards [hball] with y hy
  exact b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)

private theorem cuspGibbsAdjointIntegralZero {d : ℕ} (U : Pos d → ℝ)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    ∫ x, GKEK.adjOp U γ ε (fun z => φ z.2) (0, x) ∂GKEK.gibbs U ε = 0 := by
  obtain ⟨a, ha, hnear⟩ := cuspSmoothCutoffOneNearCompact (tsupport φ) hφ.2
  have hIBP := GKEK.Internal.Cauchy.lionsSmoothWeightedAdjoint
    U γ ε hγ hε hLip a φ ha hφ
  have hleft : (fun x => φ x * GKEK.generator U γ ε
      (fun z => a z.2) (0, x)) = fun _ => (0 : ℝ) := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · rw [(cuspOperatorZeroNearOne U γ ε a x (hnear x hx)).1, mul_zero]
    · have hφx : φ x = 0 := by
        by_contra hne
        exact hx (subset_tsupport _ (Function.mem_support.mpr hne))
      rw [hφx, zero_mul]
  have hright : (fun x => a x * GKEK.adjOp U γ ε
      (fun z => φ z.2) (0, x)) = fun x =>
        GKEK.adjOp U γ ε (fun z => φ z.2) (0, x) := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · rw [(hnear x hx).self_of_nhds, one_mul]
    · rw [(cuspOperatorZeroOffSupport U γ ε φ x hx).2, mul_zero]
  simp only [hleft, hright, integral_zero] at hIBP
  exact hIBP.symm

private theorem cuspGibbsConstantPairingZeroOn {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (D : Set (Phase d))
    (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ)
    (hφD : tsupport φ ⊆ D) :
    GKEK.GibbsWeightedPhaseTestPairing .forward D U γ ε (fun _ => 1) φ = 0 := by
  have hfull := cuspGibbsAdjointIntegralZero U γ ε hγ hε hLip φ hφ
  unfold GKEK.GibbsWeightedPhaseTestPairing
  have hset :
      ∫ x in D, (fun _ : Phase d => (1 : ℝ)) x *
          (-GKEK.gibbsAdjointTestOperator .forward U γ ε
            (fun z => φ z.2) (0, x)) ∂GKEK.gibbs U ε =
        ∫ x, (fun _ : Phase d => (1 : ℝ)) x *
          (-GKEK.gibbsAdjointTestOperator .forward U γ ε
            (fun z => φ z.2) (0, x)) ∂GKEK.gibbs U ε := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hxφ : x ∉ tsupport φ := fun hs => hx (hφD hs)
    simp [GKEK.gibbsAdjointTestOperator,
      (cuspOperatorZeroOffSupport U γ ε φ x hxφ).2]
  rw [hset]
  simpa [GKEK.gibbsAdjointTestOperator, integral_neg] using hfull

private theorem cuspTiltedEllipsoidClosed {d : ℕ} (q : Pos d) (θ r : ℝ) :
    IsClosed (GKEK.tiltedEllipsoid q θ r) := by
  rw [GKEK.tiltedEllipsoid]
  change IsClosed {x : Phase d |
    ‖(WithLp.ofLp x).1 - q‖ ^ 2 +
      ‖(WithLp.ofLp x).2 + θ • ((WithLp.ofLp x).1 - q)‖ ^ 2 ≤ r ^ 2}
  apply isClosed_le
  · fun_prop
  · exact continuous_const

private theorem cuspTerminalClosed {d : ℕ} (U : Pos d → ℝ) (lam : ℝ)
    (q : Pos d) (A : Set (Phase d)) (hA : GKEK.IsTerminal U lam q A) :
    IsClosed A := by
  rcases hA.1 with ⟨θ, r, hθ, hr, hAeq⟩
  rw [hAeq]
  exact cuspTiltedEllipsoidClosed q θ r

private noncomputable def cuspReflectedShift {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1}
    {U : Pos d → ℝ} {qa qb : Pos d}
    (geo : CuspGeometrySeparation hd U qa qb) : Pos d :=
  geo.chart.symm 0 - cuspReflectedLinearIsometry geo (geo.chart.symm 0)

private noncomputable def cuspReflectedFlipQ {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1}
    {U : Pos d → ℝ} {qa qb : Pos d}
    (geo : CuspGeometrySeparation hd U qa qb) (q : Pos d) : Pos d :=
  geo.chart.symm (cuspChartFirstReflection (m := d - 1) (geo.chart q))

private noncomputable def cuspReflectedFlipP {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1}
    {U : Pos d → ℝ} {qa qb : Pos d}
    (geo : CuspGeometrySeparation hd U qa qb) (p : Pos d) : Pos d :=
  geo.chart.linearIsometryEquiv.symm
    (cuspChartFirstReflection (m := d - 1) (geo.chart.linearIsometryEquiv p))

private noncomputable def cuspReflectedMap {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1}
    {U : Pos d → ℝ} {qa qb : Pos d}
    (geo : CuspGeometrySeparation hd U qa qb) (x : Phase d) : Phase d :=
  Phase.mk (cuspReflectedFlipQ geo x.q) (cuspReflectedFlipP geo x.p)

private theorem cuspReflectedFlipQ_rigid {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1}
    {U : Pos d → ℝ} {qa qb : Pos d}
    (geo : CuspGeometrySeparation hd U qa qb) (q : Pos d) :
    cuspReflectedFlipQ geo q =
      cuspReflectedLinearIsometry geo (q - cuspReflectedShift geo) := by
  exact cuspReflectedConfigurationFormula geo q

private theorem cuspReflectedFlipP_rigid {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1}
    {U : Pos d → ℝ} {qa qb : Pos d}
    (geo : CuspGeometrySeparation hd U qa qb) (p : Pos d) :
    cuspReflectedFlipP geo p = cuspReflectedLinearIsometry geo p := by
  simp only [cuspReflectedFlipP, cuspReflectedLinearIsometry,
    LinearIsometryEquiv.trans_apply]

private theorem cuspReflectedMap_involutive {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1}
    {U : Pos d → ℝ} {qa qb : Pos d}
    (geo : CuspGeometrySeparation hd U qa qb) (x : Phase d) :
    cuspReflectedMap geo (cuspReflectedMap geo x) = x := by
  have hq (q : Pos d) : cuspReflectedFlipQ geo (cuspReflectedFlipQ geo q) = q := by
    simp [cuspReflectedFlipQ, cuspChartReflection_involutive]
  have hp (p : Pos d) : cuspReflectedFlipP geo (cuspReflectedFlipP geo p) = p := by
    simp [cuspReflectedFlipP, cuspChartReflection_involutive]
  apply WithLp.ofLp_injective (p := 2)
  apply Prod.ext
  · exact hq x.q
  · exact hp x.p

private theorem cuspReflectedLinearShift {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1}
    {U : Pos d → ℝ} {qa qb : Pos d}
    (geo : CuspGeometrySeparation hd U qa qb) :
    cuspReflectedLinearIsometry geo (cuspReflectedShift geo) =
      -cuspReflectedShift geo := by
  let O := cuspReflectedLinearIsometry geo
  let c := geo.chart.symm 0
  change O (c - O c) = -(c - O c)
  rw [O.map_sub, cuspReflectedLinearIsometry_involutive]
  abel

private theorem cuspReflectedLinearSymm {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1}
    {U : Pos d → ℝ} {qa qb : Pos d}
    (geo : CuspGeometrySeparation hd U qa qb) (x : Pos d) :
    (cuspReflectedLinearIsometry geo).symm x = cuspReflectedLinearIsometry geo x := by
  apply (cuspReflectedLinearIsometry geo).injective
  simp [cuspReflectedLinearIsometry_involutive]

private theorem cuspReflectedFlipQ_transport {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1}
    {U : Pos d → ℝ} {qa qb : Pos d}
    (geo : CuspGeometrySeparation hd U qa qb) (q : Pos d) :
    cuspReflectedFlipQ geo q =
      (cuspReflectedLinearIsometry geo).symm q + cuspReflectedShift geo := by
  rw [cuspReflectedFlipQ_rigid, cuspReflectedLinearSymm]
  rw [(cuspReflectedLinearIsometry geo).map_sub,
    cuspReflectedLinearShift]
  simp

private theorem cuspReflectedMap_contDiff {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1}
    {U : Pos d → ℝ} {qa qb : Pos d}
    (geo : CuspGeometrySeparation hd U qa qb) :
    ContDiff ℝ ∞ (cuspReflectedMap geo) := by
  let O := cuspReflectedLinearIsometry geo
  let q₀ := cuspReflectedShift geo
  have hq : cuspReflectedFlipQ geo = fun q => O (q - q₀) := by
    funext q
    exact cuspReflectedFlipQ_rigid geo q
  have hp : cuspReflectedFlipP geo = O := by
    funext p
    exact cuspReflectedFlipP_rigid geo p
  unfold cuspReflectedMap
  rw [hq, hp]
  let L : Phase d ≃ₗᵢ[ℝ] Phase d := LinearIsometryEquiv.withLpProdCongr 2 O O
  have hL : (fun x : Phase d => Phase.mk (O (x.q - q₀)) (O x.p)) =
      (fun x => L (x - Phase.mk q₀ 0)) := by
    funext x
    apply WithLp.ofLp_injective (p := 2)
    apply Prod.ext <;> simp [L, Phase.mk, Phase.q, Phase.p]
  rw [hL]
  exact L.contDiff.comp (contDiff_id.sub contDiff_const)

private theorem cuspReflectedPhaseTest {d : ℕ} (S : Phase d → Phase d)
    (hScont : Continuous S) (hSsmooth : ContDiff ℝ ∞ S)
    (hSinv : Function.Involutive S) (φ : Phase d → ℝ)
    (hφ : GKEK.IsPhaseTest φ) : GKEK.IsPhaseTest (fun x => φ (S x)) := by
  refine ⟨hφ.1.comp hSsmooth, ?_⟩
  change IsCompact (tsupport (φ ∘ S))
  have hpre := tsupport_comp_subset_preimage φ hScont
  have hpreEq : S ⁻¹' tsupport φ = S '' tsupport φ := by
    ext x
    constructor
    · intro hx
      exact ⟨S x, hx, hSinv x⟩
    · rintro ⟨y, hy, hxy⟩
      change S x ∈ tsupport φ
      rw [← hxy, hSinv]
      exact hy
  have hts : tsupport (φ ∘ S) ⊆ S '' tsupport φ := by
    rw [hpreEq] at hpre
    exact hpre
  exact (hφ.2.image hScont).of_isClosed_subset (isClosed_tsupport _) hts

private theorem cuspGibbsAdjointTestPairingIntegrable {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (φ : Phase d → ℝ)
    (hφ : GKEK.IsPhaseTest φ) (b : Phase d → ℝ) (hb : Continuous b) :
    Integrable (fun x => b x *
      (-GKEK.adjOp U γ ε (fun z => φ z.2) (0, x))) (GKEK.gibbs U ε) := by
  have hsupport : Function.support
      (fun x => GKEK.gibbsAdjointTestOperator .forward U γ ε
        (fun z => φ z.2) (0, x)) ⊆ tsupport φ := by
    intro x hx
    by_contra hxnot
    have hzero := (cuspOperatorZeroOffSupport U γ ε φ x hxnot).2
    exact hx (by simpa [GKEK.gibbsAdjointTestOperator] using hzero)
  obtain ⟨_, ⟨C, hC, hBounds⟩⟩ :=
    GKEK.Internal.Cauchy.lionsStationaryGibbsOperator_compactBounds
      U γ ε hγ hε hLip (tsupport φ) hφ.2
  have hInt := (hBounds .forward φ (hφ.1.of_le (by norm_num))).2.2
    b hb (Or.inr hsupport)
  simpa [GKEK.gibbsAdjointTestOperator, mul_neg] using hInt.neg

set_option linter.style.haveILetI false in
/-- The reflected weak equation step in the proof of Proposition (sh:prop:branches), sourced. The
named Wells selector has the reflected complement's continuity, range, weak momentum gradient, and
homogeneous forward equation. -/
theorem cuspReflectedWeakEquation {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (hstand : GKEK.Standing U qa qb) (lam γ ε : ℝ)
    (_hlam : lam < geo.height) (hγ : 0 < γ) (hε : 0 < ε)
    (_hlevel : GKEK.IsLevel U qa qb lam) (A B : Set (Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (hAB : Disjoint A B) :
    let flipQ := fun q : Pos d =>
      geo.chart.symm (WithLp.toLp 2 (-((WithLp.ofLp (geo.chart q)).1),
        (WithLp.ofLp (geo.chart q)).2))
    let flipP := fun p : Pos d => geo.chart.linearIsometryEquiv.symm
      (WithLp.toLp 2 (-((WithLp.ofLp (geo.chart.linearIsometryEquiv p)).1),
        (WithLp.ofLp (geo.chart.linearIsometryEquiv p)).2))
    let S := fun x : Phase d => Phase.mk (flipQ x.q) (flipP x.p)
    let V := fun q => U (flipQ q)
    let h := GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
    Continuous h ∧ (∀ x, 0 ≤ h x ∧ h x ≤ 1) ∧
      Continuous (fun x => 1 - h (S x)) ∧
      (∀ x, 0 ≤ 1 - h (S x) ∧ 1 - h (S x) ≤ 1) ∧
      ∃ G, GKEK.HasWeakMomentumGradientOn (Set.univ \ (S '' (A ∪ B)))
        (fun x => 1 - h (S x)) G ∧
        GKEK.WeakNegativeGeneratorEquationOn .forward
          (Set.univ \ (S '' (A ∪ B))) V γ ε (fun x => 1 - h (S x)) 0 := by
  classical
  let O := cuspReflectedLinearIsometry geo
  let q₀ := cuspReflectedShift geo
  let Φ : Phase d → Phase d := fun x => Phase.mk (O (x.q - q₀)) (O x.p)
  let E : Set (Phase d) := (A ∪ B)ᶜ
  let S : Phase d → Phase d := cuspReflectedMap geo
  let h : Phase d → ℝ :=
    GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
  let V : Pos d → ℝ := fun q => U (cuspReflectedFlipQ geo q)
  have hO2 (x : Pos d) : O (O x) = x := cuspReflectedLinearIsometry_involutive geo x
  have hShift : O q₀ = -q₀ := cuspReflectedLinearShift geo
  have hSymm (x : Pos d) : O.symm x = O x := cuspReflectedLinearSymm geo x
  have hSΦ : S = Φ := by
    funext x
    apply WithLp.ofLp_injective (p := 2)
    apply Prod.ext
    · exact cuspReflectedFlipQ_rigid geo x.q
    · exact cuspReflectedFlipP_rigid geo x.p
  have hSlinear : S = fun x : Phase d => Phase.mk (O (x.q - q₀)) (O x.p) := by
    simpa only [Φ] using hSΦ
  have hflipQstatement : (fun q : Pos d => geo.chart.symm
      (WithLp.toLp 2 (-((WithLp.ofLp (geo.chart q)).1),
        (WithLp.ofLp (geo.chart q)).2))) = cuspReflectedFlipQ geo := by
    funext q
    simp [cuspReflectedFlipQ, cuspChartFirstReflection]
  have hflipPstatement : (fun p : Pos d => geo.chart.linearIsometryEquiv.symm
      (WithLp.toLp 2 (-((WithLp.ofLp (geo.chart.linearIsometryEquiv p)).1),
        (WithLp.ofLp (geo.chart.linearIsometryEquiv p)).2))) = cuspReflectedFlipP geo := by
    funext p
    simp [cuspReflectedFlipP, cuspChartFirstReflection]
  have hSstatement : (fun x : Phase d => Phase.mk
      (geo.chart.symm (WithLp.toLp 2 (-((WithLp.ofLp (geo.chart x.q)).1),
        (WithLp.ofLp (geo.chart x.q)).2)))
      (geo.chart.linearIsometryEquiv.symm
        (WithLp.toLp 2 (-((WithLp.ofLp (geo.chart.linearIsometryEquiv x.p)).1),
          (WithLp.ofLp (geo.chart.linearIsometryEquiv x.p)).2)))) = S := by
    funext x
    exact congrArg₂ Phase.mk (congrFun hflipQstatement x.q)
      (congrFun hflipPstatement x.p)
  have hVstatement : (fun q : Pos d => U (geo.chart.symm
      (WithLp.toLp 2 (-((WithLp.ofLp (geo.chart q)).1),
        (WithLp.ofLp (geo.chart q)).2)))) = V := by
    funext q
    exact congrArg U (congrFun hflipQstatement q)
  have hSstatement_apply (x : Phase d) :
      Phase.mk (geo.chart.symm
        (WithLp.toLp 2 (-((WithLp.ofLp (geo.chart x.q)).1),
          (WithLp.ofLp (geo.chart x.q)).2)))
        (geo.chart.linearIsometryEquiv.symm
          (WithLp.toLp 2
            (-((WithLp.ofLp (geo.chart.linearIsometryEquiv x.p)).1),
              (WithLp.ofLp (geo.chart.linearIsometryEquiv x.p)).2))) = S x :=
    congrFun hSstatement x
  have hVstatement_apply (q : Pos d) :
      U (geo.chart.symm
        (WithLp.toLp 2 (-((WithLp.ofLp (geo.chart q)).1),
          (WithLp.ofLp (geo.chart q)).2))) = V q := congrFun hVstatement q
  have hSimage : (fun x : Phase d => S x) '' (A ∪ B) = S '' (A ∪ B) := by
    congr 1
  have hSinv (x : Phase d) : S (S x) = x := cuspReflectedMap_involutive geo x
  have hSbij : Function.Bijective S := by
    constructor
    · intro x y hxy
      calc
        x = S (S x) := (hSinv x).symm
        _ = S (S y) := by rw [hxy]
        _ = y := hSinv y
    · intro y
      exact ⟨S y, hSinv y⟩
  have hScont : Continuous S := by
    exact (cuspReflectedMap_contDiff geo).continuous
  have hSsmooth : ContDiff ℝ ∞ S := cuspReflectedMap_contDiff geo
  have hflipV (q : Pos d) : cuspReflectedFlipQ geo q = O.symm q + q₀ :=
    cuspReflectedFlipQ_transport geo q
  have hV : V = fun q => U (O.symm q + q₀) := by
    funext q
    exact congrArg U (hflipV q)
  have hterminalClosedA : IsClosed A := cuspTerminalClosed U lam qa A hA
  have hterminalClosedB : IsClosed B := cuspTerminalClosed U lam qb B hB
  have hCclosed : IsClosed (A ∪ B) := hterminalClosedA.union hterminalClosedB
  have hpreImage : S ⁻¹' (A ∪ B) = S '' (A ∪ B) := by
    ext x
    constructor
    · intro hx
      exact ⟨S x, hx, hSinv x⟩
    · rintro ⟨y, hy, hxy⟩
      change S x ∈ A ∪ B
      rw [← hxy, hSinv]
      exact hy
  have hclosedImage : IsClosed (S '' (A ∪ B)) := by
    rw [← hpreImage]
    exact hCclosed.preimage hScont
  have hDopen : IsOpen (Set.univ \ (S '' (A ∪ B))) := by
    convert hclosedImage.isOpen_compl using 1
    ext x
    simp
  have hEopen : IsOpen E := by
    dsimp [E]
    exact hCclosed.isOpen_compl
  have hImageE : S '' E = Set.univ \ (S '' (A ∪ B)) := by
    dsimp [E]
    rw [Set.image_compl_eq hSbij]
    ext x
    simp
  have hpreD : S ⁻¹' (Set.univ \ (S '' (A ∪ B))) = E := by
    ext x
    simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_univ, true_and]
    constructor
    · intro hx hxC
      exact hx ⟨x, hxC, rfl⟩
    · intro hx
      rintro ⟨y, hy, hxy⟩
      apply hx
      exact hSbij.1 hxy ▸ hy
  have hbase := GKEK.Internal.Cusp.cuspRigidCoordinateBase
    U qa qb hstand ε hε O q₀
  have hVstanding : GKEK.Standing V (O (qa - q₀)) (O (qb - q₀)) := by
    simpa only [hV] using hbase.2.2.2.2
  have hdNat : d = (d - 1) + 1 := by simpa using hd
  have hdpos : 1 ≤ d := by omega
  obtain ⟨G, hcont, hrange, hglobalGrad, hExterior⟩ :=
    cuspSelectedForwardEnergyData hdpos U qa qb hstand
      lam γ ε hγ hε A B hA hB hAB
  have hweakGradE := cuspRestrictWeakMomentumGradient E hEopen h G hglobalGrad
  have hMT := GKEK.Internal.Cusp.cuspRigidMomentumGradientTransport O q₀
  dsimp only at hMT
  have hCuspGrad : GKEK.Internal.Cusp.CuspWeakMomentumGradientOn E h G := by
    rcases hweakGradE with ⟨hopen, hGsm, huMem, hGMem, hIBP⟩
    exact ⟨hopen, cuspLocallyMemLpOnToLocallyIntegrable E hopen h huMem,
      cuspLocallyMemLpOnToLocallyIntegrable E hopen G hGMem, hIBP⟩
  have hgradTransport := (hMT.1 E hEopen h G hCuspGrad).2 hweakGradE
  have hΦinv : (fun x : Phase d => Phase.mk (O.symm x.q + q₀) (O.symm x.p)) = S := by
    funext x
    apply WithLp.ofLp_injective (p := 2)
    apply Prod.ext
    · rw [hSymm]
      exact (hflipV x.q).symm
    · rw [hSymm]
      exact (cuspReflectedFlipP_rigid geo x.p).symm
  have hgradTransport' : GKEK.HasWeakMomentumGradientOn
      (Set.univ \ (S '' (A ∪ B))) (fun x => h (S x))
      (fun x => O (G (S x))) := by
    have hImageΦ : (fun x : Phase d => Phase.mk (O (x.q - q₀)) (O x.p)) '' E =
        Set.univ \ (S '' (A ∪ B)) := by
      simpa only [hSlinear] using hImageE
    have hfun : (fun x : Phase d => h (Phase.mk (O.symm x.q + q₀) (O.symm x.p))) =
        (fun x => h (S x)) := by
      funext x
      exact congrArg h (congrFun hΦinv x)
    have hGfun : (fun x : Phase d => O (G (Phase.mk (O.symm x.q + q₀) (O.symm x.p)))) =
        (fun x => O (G (S x))) := by
      funext x
      exact congrArg (fun y => O (G y)) (congrFun hΦinv x)
    simpa only [hImageΦ, hfun, hGfun] using hgradTransport
  have hwcont : Continuous (fun x => 1 - h (S x)) :=
    continuous_const.sub (hcont.comp hScont)
  have hwrange : ∀ x, 0 ≤ 1 - h (S x) ∧ 1 - h (S x) ≤ 1 := by
    intro x
    have := hrange (S x)
    constructor <;> linarith
  have hwgrad := cuspComplementWeakMomentumGradient
    (Set.univ \ (S '' (A ∪ B))) hDopen (fun x => h (S x))
    (hcont.comp hScont) (fun x => O (G (S x))) hgradTransport'
  have hLipV : LocallyLipschitz V := by
    simpa only [hV] using hVstanding.lip
  have hLipUOn : LocallyLipschitzOn (Phase.q '' E) U := by
    exact hstand.lip.locallyLipschitzOn
  have hlocH : LocallyIntegrableOn h E volume :=
    hExterior.2.1
  let σE : GKEK.SignedRadonMeasureOn E := cuspZeroSignedRadonSource E
  have hOrdE : GKEK.OrdinaryDistributionEquationOn .forward E U γ ε h σE := by
    rcases hExterior with ⟨hopen, hloc, hzeroLoc, heq⟩
    refine ⟨hopen, hloc, ?_⟩
    intro φ hφ hφE
    simpa [E, h, GKEK.OrdinaryPhaseTestPairing, GKEK.OrdinaryPhaseSourcePairing,
      GKEK.signedRadonPairing, σE, cuspZeroSignedRadonSource] using heq φ hφ hφE
  have hweightedE : GKEK.GibbsWeightedDistributionEquationOn .forward E U γ ε h σE := by
    have hEquiv := ((GKEK.Internal.Cauchy.weightedTestsEquivalence U γ ε hγ hε).1
      .forward E hEopen hLipUOn h hlocH σE).1
    exact hEquiv.mpr hOrdE
  have hAdjMeasV (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
      Measurable (fun x => GKEK.adjOp V γ ε (fun z => φ z.2) (0, x)) := by
    have hdata := GKEK.Internal.Cauchy.kineticCauchyPhaseDifferentialData φ hφ
    have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
      change Continuous (fun x : Phase d => (WithLp.ofLp x).1)
      exact continuous_fst.comp
        (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
    have hpcont : Continuous (Phase.p : Phase d → Pos d) := by
      change Continuous (fun x : Phase d => (WithLp.ofLp x).2)
      exact continuous_snd.comp
        (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
    have hGradV : Measurable (fun x : Phase d => gradient V x.q) :=
      (TauCeti.measurable_gradient V).comp hqcont.measurable
    have hQ : Continuous (fun x => GKEK.gradQ (fun z => φ z.2) (0, x)) := hdata.1.1
    have hP : Continuous (fun x => GKEK.gradP (fun z => φ z.2) (0, x)) := hdata.2.1.1
    have hLap : Continuous (fun x => GKEK.lapP (fun z => φ z.2) (0, x)) := hdata.2.2.1
    change Measurable (fun x =>
      -inner ℝ x.p (GKEK.gradQ (fun z => φ z.2) (0, x)) +
        inner ℝ (gradient V x.q - γ • x.p) (GKEK.gradP (fun z => φ z.2) (0, x)) +
          γ * ε * GKEK.lapP (fun z => φ z.2) (0, x))
    exact (hpcont.measurable.inner hQ.measurable).neg.add
      ((hGradV.sub (hpcont.measurable.const_smul γ)).inner hP.measurable) |>.add
        (hLap.measurable.const_mul (γ * ε))
  have hAdjCov (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
      ∀ᵐ x ∂(volume : Measure (Phase d)),
        GKEK.adjOp U γ ε (fun z => φ (S z.2)) (0, x) =
          GKEK.adjOp V γ ε (fun z => φ z.2) (0, S x) := by
    have hφsmooth : ContDiff ℝ ∞ (fun z : ℝ × Phase d => φ z.2) :=
      hφ.1.comp contDiff_snd
    have hop := GKEK.Internal.Cusp.cuspRigidOperatorTransport
      U qa qb hstand γ hγ ε hε O q₀ (fun z : ℝ × Phase d => φ z.2) hφsmooth
    have hhop := MeasureTheory.Measure.ae_ae_of_ae_prod (hop.mono fun z hz => hz.2)
    have htime : (volume : Measure ℝ) ≠ 0 := by
      intro hz
      have hI : (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) ≠ 0 := by simp
      rw [hz] at hI
      simp at hI
    letI cuspReflectedTimeVolumeNonzero : NeZero (volume : Measure ℝ) := ⟨htime⟩
    obtain ⟨t, ht⟩ := hhop.exists
    filter_upwards [ht] with x hx
    have hx' : GKEK.adjOp U γ ε (fun z => φ (S z.2)) (t, x) =
        GKEK.adjOp V γ ε (fun z => φ z.2) (t, S x) := by
      simpa only [hSlinear, ← hV] using hx
    simpa only [GKEK.adjOp, GKEK.gradQ, GKEK.gradP, GKEK.lapP] using hx'
  have hGibbsAC : GKEK.gibbs U ε ≪ (volume : Measure (Phase d)) := by
    dsimp [GKEK.gibbs]
    exact withDensity_absolutelyContinuous volume _
  have hReflectedPairing (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ)
      (hφD : tsupport φ ⊆ Set.univ \ (S '' (A ∪ B))) :
      GKEK.GibbsWeightedPhaseTestPairing .forward
          (Set.univ \ (S '' (A ∪ B))) V γ ε (fun x => h (S x)) φ =
        GKEK.GibbsWeightedPhaseTestPairing .forward E U γ ε h
          (fun x => φ (S x)) := by
    have hφS : GKEK.IsPhaseTest (fun x => φ (S x)) := by
      exact cuspReflectedPhaseTest S hScont hSsmooth hSinv φ hφ
    have hφSE : tsupport (fun x => φ (S x)) ⊆ E := by
      intro x hx
      have hxS : S x ∈ tsupport φ := (tsupport_comp_subset_preimage φ hScont) hx
      have hxD := hφD hxS
      have hxC : x ∉ A ∪ B := by
        intro hxC
        have hxImg : S x ∈ S '' (A ∪ B) := ⟨x, hxC, rfl⟩
        exact hxD.2 hxImg
      simpa [E] using hxC
    have hmap : Measure.map Φ (GKEK.gibbs U ε) = GKEK.gibbs V ε := by
      simpa only [hSΦ, hV] using hbase.2.2.1
    have hΦcont : Continuous Φ := by rw [← hSΦ]; exact hScont
    have hΦmeas : AEMeasurable Φ (GKEK.gibbs U ε) :=
      hΦcont.measurable.aemeasurable
    have hFmeas : AEStronglyMeasurable
        (fun y => h (S y) * (-GKEK.adjOp V γ ε (fun z => φ z.2) (0, y)))
        (GKEK.gibbs V ε) := by
      have hm : Measurable (fun y => h (S y) *
          (-GKEK.adjOp V γ ε (fun z => φ z.2) (0, y))) := by
        exact (hcont.comp hScont).measurable.mul
          (hAdjMeasV φ hφ).neg
      exact hm.aestronglyMeasurable
    have hFmap : AEStronglyMeasurable
        (fun y => h (S y) * (-GKEK.adjOp V γ ε (fun z => φ z.2) (0, y)))
        (Measure.map Φ (GKEK.gibbs U ε)) := by
      simpa only [hmap] using hFmeas
    unfold GKEK.GibbsWeightedPhaseTestPairing
    change ∫ x in Set.univ \ (S '' (A ∪ B)),
        h (S x) * (-GKEK.adjOp V γ ε (fun z => φ z.2) (0, x))
          ∂GKEK.gibbs V ε = _
    have hsetMap := MeasureTheory.setIntegral_map
      hDopen.measurableSet hFmap hΦmeas
    have hpreΦD : Φ ⁻¹' (Set.univ \ (S '' (A ∪ B))) = E := by
      simpa only [← hSΦ] using hpreD
    calc
      ∫ x in Set.univ \ (S '' (A ∪ B)),
          h (S x) * (-GKEK.adjOp V γ ε (fun z => φ z.2) (0, x))
            ∂GKEK.gibbs V ε =
        ∫ x in Set.univ \ (S '' (A ∪ B)),
          h (S x) * (-GKEK.adjOp V γ ε (fun z => φ z.2) (0, x))
            ∂Measure.map Φ (GKEK.gibbs U ε) := by rw [← hmap]
      _ = ∫ x in Φ ⁻¹' (Set.univ \ (S '' (A ∪ B))),
          h (S (Φ x)) * (-GKEK.adjOp V γ ε (fun z => φ z.2) (0, Φ x))
            ∂GKEK.gibbs U ε := hsetMap
      _ = ∫ x in E,
          h (S (Φ x)) * (-GKEK.adjOp V γ ε (fun z => φ z.2) (0, Φ x))
            ∂GKEK.gibbs U ε := by rw [hpreΦD]
      _ = ∫ x in E,
          h x * (-GKEK.adjOp U γ ε (fun z => φ (S z.2)) (0, x))
            ∂GKEK.gibbs U ε := by
        apply setIntegral_congr_ae hEopen.measurableSet
        filter_upwards [hAdjCov φ hφ |>.filter_mono hGibbsAC.ae_le] with x hx hxE
        rw [show S (Φ x) = x by rw [← hSΦ]; exact hSinv x]
        rw [show Φ x = S x by rw [← hSΦ]]
        rw [← hx]
      _ = GKEK.GibbsWeightedPhaseTestPairing .forward E U γ ε h
            (fun x => φ (S x)) := by
        rfl
  have hwWeighted : GKEK.GibbsWeightedDistributionEquationOn .forward
      (Set.univ \ (S '' (A ∪ B))) V γ ε (fun x => 1 - h (S x))
      (cuspZeroSignedRadonSource (Set.univ \ (S '' (A ∪ B)))) := by
    refine ⟨hDopen, ?_, ?_⟩
    · exact cuspContinuousLocallyIntegrableOn _ hDopen _ hwcont
    · intro φ hφ hφD
      have hφS := cuspReflectedPhaseTest S hScont hSsmooth hSinv φ hφ
      have hφSE : tsupport (fun x => φ (S x)) ⊆ E := by
        intro x hx
        have hxS : S x ∈ tsupport φ := (tsupport_comp_subset_preimage φ hScont) hx
        have hxD := hφD hxS
        have hxC : x ∉ A ∪ B := by
          intro hxC
          exact hxD.2 ⟨x, hxC, rfl⟩
        simpa [E] using hxC
      have hsource := hweightedE.2.2 (fun x => φ (S x)) hφS hφSE
      have hpair := hReflectedPairing φ hφ hφD
      have hconst := cuspGibbsConstantPairingZeroOn
        V γ ε hγ hε hLipV (Set.univ \ (S '' (A ∪ B))) φ hφ hφD
      have hzero : GKEK.GibbsWeightedPhaseTestPairing .forward E U γ ε h
          (fun x => φ (S x)) = 0 := by
        simpa [σE, cuspZeroSignedRadonSource, GKEK.signedRadonPairing] using hsource
      have hpairzero : GKEK.GibbsWeightedPhaseTestPairing .forward
          (Set.univ \ (S '' (A ∪ B))) V γ ε (fun x => h (S x)) φ = 0 :=
        hpair.trans hzero
      have hdecomp : GKEK.GibbsWeightedPhaseTestPairing .forward
          (Set.univ \ (S '' (A ∪ B))) V γ ε (fun x => 1 - h (S x)) φ =
          GKEK.GibbsWeightedPhaseTestPairing .forward
            (Set.univ \ (S '' (A ∪ B))) V γ ε (fun _ => 1) φ -
          GKEK.GibbsWeightedPhaseTestPairing .forward
            (Set.univ \ (S '' (A ∪ B))) V γ ε (fun x => h (S x)) φ := by
        unfold GKEK.GibbsWeightedPhaseTestPairing
        have hfun : (fun x => 1 - h (S x)) =
            (fun _ => (1 : ℝ)) - (fun x => h (S x)) := by
          funext x
          simp
        rw [hfun]
        simp only [Pi.sub_apply]
        have hIntOne : IntegrableOn
            (fun x => (1 : ℝ) * (-GKEK.adjOp V γ ε (fun z => φ z.2) (0, x)))
            (Set.univ \ (S '' (A ∪ B))) (GKEK.gibbs V ε) :=
          (cuspGibbsAdjointTestPairingIntegrable V γ ε hγ hε hLipV φ hφ
            (fun _ => (1 : ℝ)) continuous_const).integrableOn
        have hIntH : IntegrableOn
            (fun x => h (S x) * (-GKEK.adjOp V γ ε (fun z => φ z.2) (0, x)))
            (Set.univ \ (S '' (A ∪ B))) (GKEK.gibbs V ε) :=
          (cuspGibbsAdjointTestPairingIntegrable V γ ε hγ hε hLipV φ hφ
            (fun x => h (S x)) (hcont.comp hScont)).integrableOn
        calc
          ∫ x in Set.univ \ (S '' (A ∪ B)),
              ((fun _ => (1 : ℝ)) x - h (S x)) *
                (-GKEK.adjOp V γ ε (fun z => φ z.2) (0, x)) ∂GKEK.gibbs V ε =
            ∫ x in Set.univ \ (S '' (A ∪ B)),
              ((1 : ℝ) * (-GKEK.adjOp V γ ε (fun z => φ z.2) (0, x)) -
                h (S x) * (-GKEK.adjOp V γ ε (fun z => φ z.2) (0, x)))
                  ∂GKEK.gibbs V ε := by
              apply setIntegral_congr_ae hDopen.measurableSet
              filter_upwards [] with x hx
              ring_nf
          _ = (∫ x in Set.univ \ (S '' (A ∪ B)),
                (1 : ℝ) * (-GKEK.adjOp V γ ε (fun z => φ z.2) (0, x))
                  ∂GKEK.gibbs V ε) -
              ∫ x in Set.univ \ (S '' (A ∪ B)),
                h (S x) * (-GKEK.adjOp V γ ε (fun z => φ z.2) (0, x))
                  ∂GKEK.gibbs V ε := integral_sub hIntOne hIntH
      have hleftzero : GKEK.GibbsWeightedPhaseTestPairing .forward
          (Set.univ \ (S '' (A ∪ B))) V γ ε (fun x => 1 - h (S x)) φ = 0 := by
        rw [hdecomp, hconst, hpairzero]
        ring
      simpa [cuspZeroSignedRadonSource, GKEK.signedRadonPairing] using hleftzero
  have hVloc : LocallyIntegrableOn (fun _ : Phase d => (0 : ℝ))
      (Set.univ \ (S '' (A ∪ B))) volume :=
    cuspContinuousLocallyIntegrableOn _ hDopen _ (continuous_const :
      Continuous (fun _ : Phase d => (0 : ℝ)))
  have hOrdinary := ((GKEK.Internal.Cauchy.weightedTestsEquivalence
    V γ ε hγ hε).1 .forward (Set.univ \ (S '' (A ∪ B))) hDopen
      (hVstanding.lip.locallyLipschitzOn) (fun x => 1 - h (S x))
      (cuspContinuousLocallyIntegrableOn _ hDopen _ hwcont)
      (cuspZeroSignedRadonSource (Set.univ \ (S '' (A ∪ B))))).1
  have hOrdEq := hOrdinary.mp hwWeighted
  refine ⟨hcont, hrange, hwcont, hwrange, ?_⟩
  refine ⟨fun x => -O (G (S x)), ?_, ?_⟩
  · simpa only [hSstatement_apply] using hwgrad
  · rcases hOrdEq with ⟨hopen, hloc, heq⟩
    refine ⟨hopen, hloc, hVloc, ?_⟩
    intro φ hφ hφD
    have hpair := heq φ hφ hφD
    simp only [Pi.zero_apply, zero_mul]
    rw [setIntegral_eq_zero_of_forall_eq_zero (fun _ _ => rfl)]
    simpa only [h, V, hSstatement_apply, hVstatement_apply, hSimage,
      GKEK.OrdinaryPhaseTestPairing, GKEK.OrdinaryPhaseSourcePairing,
      GKEK.signedRadonPairing, cuspZeroSignedRadonSource,
      MeasureTheory.integral_zero_measure, Pi.zero_apply, zero_mul, sub_self] using hpair

end Cusp

end Internal

end GKEK

