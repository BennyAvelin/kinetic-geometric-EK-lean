/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrThmDSmallPositivePart
public import GeometricKineticEK.Helper.Regularity.KrPropIVL
public import GeometricKineticEK.Helper.Regularity.KrSecSettingFluxOperations

/-! # Fixed-radius De Giorgi levels -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff
open scoped ENNReal

namespace GKEK.Internal.Regularity

private theorem fixedRadiusPowLeOne {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ n : ℕ, x ^ n ≤ 1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      calc
        x ^ n * x ≤ 1 * x := mul_le_mul_of_nonneg_right ih hx0
        _ = x := one_mul x
        _ ≤ 1 := hx1

private theorem fixedRadiusPowAntitone {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ m n : ℕ, m ≤ n → x ^ n ≤ x ^ m := by
  intro m n hmn
  induction n with
  | zero =>
      have hm : m = 0 := by omega
      simp [hm]
  | succ n ih =>
      by_cases hm : m ≤ n
      · have hpow := ih hm
        rw [pow_succ]
        calc
          x ^ n * x ≤ x ^ m * x := mul_le_mul_of_nonneg_right hpow hx0
          _ ≤ x ^ m * 1 := mul_le_mul_of_nonneg_left hx1 (pow_nonneg hx0 _)
          _ = x ^ m := mul_one _
      · have hm' : m = n + 1 := by omega
        simp [hm']

private theorem fixedRadiusUnitCylinderMeasurable {d : ℕ} :
    MeasurableSet
      (GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)) := by
  simp only [GKEK.kineticCylinder, Set.ofPred_and]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt (by fun_prop [GKEK.Phase.q]) measurable_const).inter
        (measurableSet_lt (by fun_prop [GKEK.Phase.p]) measurable_const)))

private theorem fixedRadiusKineticOpenCylinderOpen {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) : IsOpen (GKEK.kineticOpenCylinder r hr z₀) := by
  have htime₁ : IsOpen {z : ℝ × GKEK.Phase d | z₀.1 - r ^ 2 < z.1} :=
    isOpen_lt continuous_const continuous_fst
  have htime₂ : IsOpen {z : ℝ × GKEK.Phase d | z.1 < z₀.1} :=
    isOpen_lt continuous_fst continuous_const
  have hq : Continuous fun z : ℝ × GKEK.Phase d => z.2.q := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.fst z.2)
    exact (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hp : Continuous fun z : ℝ × GKEK.Phase d => z.2.p := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.snd z.2)
    exact (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hposVec : Continuous fun z : ℝ × GKEK.Phase d =>
      z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p := by
    exact (hq.sub continuous_const).sub
      ((continuous_fst.sub continuous_const).smul continuous_const)
  have hpos : Continuous fun z : ℝ × GKEK.Phase d =>
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ := continuous_norm.comp hposVec
  have hvelVec : Continuous fun z : ℝ × GKEK.Phase d => z.2.p - z₀.2.p :=
    hp.sub continuous_const
  have hvel : Continuous fun z : ℝ × GKEK.Phase d => ‖z.2.p - z₀.2.p‖ :=
    continuous_norm.comp hvelVec
  have hposOpen : IsOpen {z : ℝ × GKEK.Phase d |
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < r ^ 3} :=
    isOpen_lt hpos continuous_const
  have hvelOpen : IsOpen {z : ℝ × GKEK.Phase d | ‖z.2.p - z₀.2.p‖ < r} :=
    isOpen_lt hvel continuous_const
  change IsOpen ({z : ℝ × GKEK.Phase d | z₀.1 - r ^ 2 < z.1} ∩
    ({z | z.1 < z₀.1} ∩
      ({z | ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < r ^ 3} ∩
        {z | ‖z.2.p - z₀.2.p‖ < r})))
  exact htime₁.inter (htime₂.inter (hposOpen.inter hvelOpen))

private theorem fixedRadiusUnitCylinderFinite {d : ℕ} :
    volume (GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0)) < (∞ : ℝ≥0∞) := by
  let Q := GKEK.kineticCylinder (d := d) 1 (by norm_num)
    (0, GKEK.Phase.mk 0 0)
  have hbounded : Bornology.IsBounded Q := by
    apply (Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ × GKEK.Phase d))).2
    refine ⟨2, ?_⟩
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases hz with ⟨htlo, htup, hq, hp⟩
    rw [Prod.norm_def]
    apply max_le
    · rw [Real.norm_eq_abs]
      rw [abs_le]
      constructor <;> linarith
    · rw [WithLp.prod_norm_eq_of_L2]
      apply (Real.sqrt_le_iff).2
      constructor
      · positivity
      · have hq' : ‖z.2.q‖ < 1 := by
          simpa [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hq
        have hp' : ‖z.2.p‖ < 1 := by
          simpa [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hp
        change ‖WithLp.fst z.2‖ < 1 at hq'
        change ‖WithLp.snd z.2‖ < 1 at hp'
        have hqSq : ‖WithLp.fst z.2‖ ^ 2 ≤ 1 := by
          have hx0 := norm_nonneg (WithLp.fst z.2)
          nlinarith [sq_nonneg (1 - ‖WithLp.fst z.2‖)]
        have hpSq : ‖WithLp.snd z.2‖ ^ 2 ≤ 1 := by
          have hx0 := norm_nonneg (WithLp.snd z.2)
          nlinarith [sq_nonneg (1 - ‖WithLp.snd z.2‖)]
        nlinarith
  exact hbounded.measure_lt_top

private theorem fixedRadiusTopTimeNull {d : ℕ} :
    volume {z : ℝ × GKEK.Phase d | z.1 = 0} = 0 := by
  rw [Measure.volume_eq_prod]
  have hset : {z : ℝ × GKEK.Phase d | z.1 = 0} =
      ({0} : Set ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d)) := by
    ext z
    simp
  rw [hset, Measure.prod_prod]
  simp

private instance instRegularityDFixedRadiusTimePhaseHaar {d : ℕ} :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × GKEK.Phase d)) := by
  rw [Measure.volume_eq_prod]
  exact Measure.prod.instIsAddHaarMeasure _ _

private def fixedRadiusPInjection {d : ℕ} :
    GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm :
      GKEK.Pos d × GKEK.Pos d →L[ℝ] GKEK.Phase d).comp
    (ContinuousLinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))

private theorem fixedRadiusPhaseMkAdd {d : ℕ}
    (q₁ q₂ p₁ p₂ : GKEK.Pos d) :
    GKEK.Phase.mk (q₁ + q₂) (p₁ + p₂) =
      GKEK.Phase.mk q₁ p₁ + GKEK.Phase.mk q₂ p₂ := by
  apply WithLp.ofLp_injective
  simp [GKEK.Phase.mk, WithLp.ofLp_add]

private theorem fixedRadiusPInjectionApply {d : ℕ} (p : GKEK.Pos d) :
    fixedRadiusPInjection p = GKEK.Phase.mk 0 p := by
  simp [fixedRadiusPInjection, GKEK.Phase.mk]

private def fixedRadiusPDirection {d : ℕ} (i : Fin d) : ℝ × GKEK.Phase d :=
  (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))

private theorem fixedRadiusAffineFDeriv {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : F → G) (L : E →L[ℝ] F) (a : F) (x v : E)
    (hf : DifferentiableAt ℝ f (L x + a)) :
    fderiv ℝ (fun y => f (L y + a)) x v = fderiv ℝ f (L x + a) (L v) := by
  have hA : HasFDerivAt (fun y : E => L y + a) L x :=
    (L.hasFDerivAt (x := x)).add_const a
  rw [show (fun y : E => f (L y + a)) = f ∘ (fun y => L y + a) by rfl,
    fderiv_comp x hf hA.differentiableAt, hA.fderiv]
  simp only [ContinuousLinearMap.comp_apply]

private theorem fixedRadiusSpacetimeMomentumPartialEqFDeriv {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (i : Fin d) (z : ℝ × GKEK.Phase d) :
    GKEK.spacetimeMomentumPartial ψ i z =
      fderiv ℝ ψ z (fixedRadiusPDirection i) := by
  let pL : GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) :=
    (0 : GKEK.Pos d →L[ℝ] ℝ).prod fixedRadiusPInjection
  let a : ℝ × GKEK.Phase d := (z.1, GKEK.Phase.mk z.2.q 0)
  have hmap (p : GKEK.Pos d) : pL p + a =
      (z.1, GKEK.Phase.mk z.2.q p) := by
    ext
    · simp [pL, a]
    · change fixedRadiusPInjection p + GKEK.Phase.mk z.2.q 0 =
        (z.1, GKEK.Phase.mk z.2.q p).2
      change fixedRadiusPInjection p + GKEK.Phase.mk z.2.q 0 =
        GKEK.Phase.mk z.2.q p
      rw [fixedRadiusPInjectionApply]
      simpa using (fixedRadiusPhaseMkAdd 0 z.2.q p 0).symm
  have hphase : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
    change WithLp.toLp 2 (WithLp.ofLp z.2) = z.2
    exact WithLp.toLp_ofLp 2 z.2
  have hpoint : pL z.2.p + a = z := by rw [hmap, hphase]
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  let slice : GKEK.Pos d → ℝ := fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)
  have hslice : (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) =
      fun p => ψ (pL p + a) := by
    funext p
    rw [hmap]
  have hcomp := fixedRadiusAffineFDeriv ψ pL a z.2.p
    (EuclideanSpace.single i 1) (by rw [hpoint]; exact hψd z)
  have hpartial : GKEK.spacetimeMomentumPartial ψ i z =
      fderiv ℝ slice z.2.p (EuclideanSpace.single i 1) := rfl
  calc
    GKEK.spacetimeMomentumPartial ψ i z =
        fderiv ℝ slice z.2.p (EuclideanSpace.single i 1) := hpartial
    _ = fderiv ℝ (fun p : GKEK.Pos d => ψ (pL p + a)) z.2.p
          (EuclideanSpace.single i 1) := by
      change fderiv ℝ (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p))
        z.2.p (EuclideanSpace.single i 1) = _
      rw [hslice]
    _ = fderiv ℝ ψ z (fixedRadiusPDirection i) := by
      rw [hcomp, hpoint]
      simp [pL, fixedRadiusPDirection, fixedRadiusPInjection, GKEK.Phase.mk]

private theorem fixedRadiusMomentumPartialContinuousCompact {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (i : Fin d) :
    Continuous (fun z => GKEK.spacetimeMomentumPartial φ i z) ∧
      HasCompactSupport (fun z => GKEK.spacetimeMomentumPartial φ i z) := by
  have hEq := fixedRadiusSpacetimeMomentumPartialEqFDeriv φ hφ.1 i
  have hjoint := hφ.1.continuous_fderiv_apply (by norm_num)
  have hcont : Continuous
      (fun z : ℝ × GKEK.Phase d => fderiv ℝ φ z (fixedRadiusPDirection i)) :=
    hjoint.comp (continuous_id.prodMk continuous_const)
  have hpartialCont : Continuous (fun z => GKEK.spacetimeMomentumPartial φ i z) := by
    convert hcont using 1
    funext z
    exact hEq z
  have hpartialSupport :
      tsupport (fun z => GKEK.spacetimeMomentumPartial φ i z) ⊆ tsupport φ := by
    rw [show (fun z => GKEK.spacetimeMomentumPartial φ i z) =
      fun z => fderiv ℝ φ z (fixedRadiusPDirection i) by
        funext z
        exact hEq z]
    exact tsupport_fderiv_apply_subset ℝ (fixedRadiusPDirection i)
  have hpartialCompact :
      HasCompactSupport (fun z => GKEK.spacetimeMomentumPartial φ i z) := by
    apply HasCompactSupport.of_support_subset_isCompact hφ.2
    intro z hz
    exact hpartialSupport (subset_tsupport _ hz)
  exact ⟨hpartialCont, hpartialCompact⟩

private theorem fixedRadiusConstantMomentumPartialZero {d : ℕ}
    (b : ℝ) (φ : ℝ × GKEK.Phase d → ℝ)
    (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) (i : Fin d) :
    ∫ z, b * GKEK.spacetimeMomentumPartial φ i z ∂volume = 0 := by
  let c : ℝ × GKEK.Phase d → ℝ := fun _ => b
  have hc : ContDiff ℝ ∞ c := contDiff_const
  have hc1 : ContDiff ℝ 1 c := hc.of_le (by norm_num)
  have hparts := TauCeti.integral_bilinear_fderiv_right_eq_neg_left_of_hasCompactSupport
    (E := ℝ × GKEK.Phase d) (μ := (volume : Measure (ℝ × GKEK.Phase d)))
    (B := ContinuousLinearMap.mul ℝ ℝ) (f := c) (g := φ)
    (fun z _ => hc1.contDiffAt) (hφ.1.of_le (by norm_num)) hφ.2
    (fixedRadiusPDirection i)
  have hzero (z : ℝ × GKEK.Phase d) :
      fderiv ℝ c z (fixedRadiusPDirection i) = 0 := by
    simp [c]
  calc
    (∫ z, b * GKEK.spacetimeMomentumPartial φ i z ∂volume) =
        ∫ z, c z * fderiv ℝ φ z (fixedRadiusPDirection i) ∂volume := by
      apply integral_congr_ae
      filter_upwards with z
      rw [fixedRadiusSpacetimeMomentumPartialEqFDeriv φ hφ.1 i z]
    _ = -∫ z, fderiv ℝ c z (fixedRadiusPDirection i) * φ z ∂volume := hparts
    _ = 0 := by simp [hzero]

set_option linter.style.haveILetI false in
private theorem fixedRadiusConstantLocallyMemLp {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (b : ℝ) :
    GKEK.LocallyMemLpOn volume U (fun _ : ℝ × GKEK.Phase d => b) := by
  intro K hK hKU
  letI instRegularityDFixedRadiusConstantCompactFinite :
      IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  exact memLp_const b

set_option linter.style.haveILetI false in
private theorem fixedRadiusLocalMemLpMulCompactContinuous {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (u g : ℝ × GKEK.Phase d → ℝ)
    (hu : GKEK.LocallyMemLpOn volume U u) (hg : Continuous g)
    (hgc : HasCompactSupport g) (hgU : tsupport g ⊆ U) :
    IntegrableOn (fun z => u z * g z) U volume := by
  let K := tsupport g
  have huK : MemLp u 2 (volume.restrict K) := hu K hgc hgU
  letI instRegularityDFixedRadiusCompactFinite :
      IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hgc.measure_lt_top⟩
  have hgLp : MemLp g ⊤ volume := hg.memLp_of_hasCompactSupport hgc
  have hgLpK : MemLp g 2 (volume.restrict K) :=
    (hgLp.restrict K).mono_exponent (by norm_num)
  have hproductK : IntegrableOn (fun z => u z * g z) K volume := by
    change Integrable (fun z => u z * g z) (volume.restrict K)
    exact huK.integrable_mul hgLpK
  have hsupport : Function.support (fun z => u z * g z) ⊆ K := by
    intro z hz
    by_contra hzK
    have hgzero : g z = 0 := image_eq_zero_of_notMem_tsupport hzK
    have hne : u z * g z ≠ 0 := by simpa [Function.mem_support] using hz
    exact hne (by simp [hgzero])
  exact ((integrableOn_iff_integrable_of_support_subset hsupport).mp
    hproductK).integrableOn

set_option linter.style.haveILetI false in
private theorem fixedRadiusLocalMemLpInnerCompactContinuous {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (u g : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hu : GKEK.LocallyMemLpOn volume U u) (hg : Continuous g)
    (hgc : HasCompactSupport g) (hgU : tsupport g ⊆ U) :
    IntegrableOn (fun z => inner ℝ (u z) (g z)) U volume := by
  let K := tsupport g
  have huK : MemLp u 2 (volume.restrict K) := hu K hgc hgU
  letI instRegularityDFixedRadiusInnerCompactFinite :
      IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hgc.measure_lt_top⟩
  have hgLp : MemLp g ⊤ volume := hg.memLp_of_hasCompactSupport hgc
  have hgLpK : MemLp g 2 (volume.restrict K) :=
    (hgLp.restrict K).mono_exponent (by norm_num)
  have hproductK : IntegrableOn (fun z => inner ℝ (u z) (g z)) K volume := by
    change Integrable (fun z => inner ℝ (u z) (g z)) (volume.restrict K)
    exact (memLp_one_iff_integrable).1 <| by
      apply MemLp.of_bilin (inner ℝ) 1 huK hgLpK continuous_inner
      exact Eventually.of_forall fun z => by
        simpa using nnNorm_inner_le_nnNorm (𝕜 := ℝ) (u z) (g z)
  have hsupport : Function.support (fun z => inner ℝ (u z) (g z)) ⊆ K := by
    intro z hz
    by_contra hzK
    have hgzero : g z = 0 := image_eq_zero_of_notMem_tsupport hzK
    have hne : inner ℝ (u z) (g z) ≠ 0 := by
      simpa [Function.mem_support] using hz
    exact hne (by simp [hgzero])
  exact ((integrableOn_iff_integrable_of_support_subset hsupport).mp
    hproductK).integrableOn

private theorem fixedRadiusWeakPairings {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)}
    {lam Λ : ℝ}
    {A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d}
    {B : ℝ × GKEK.Phase d → GKEK.Pos d}
    {S f : ℝ × GKEK.Phase d → ℝ}
    (hcoef : CoefficientClass lam Λ A B S) :
    ∀ G, GKEK.WeakSubsolutionWithGradient U A B S f G →
      ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ U →
        IntegrableOn (fun z => f z * GKEK.kineticTransport φ z) U volume ∧
        IntegrableOn (fun z => inner ℝ (A z (G z)) (GKEK.gradP φ z)) U volume ∧
        IntegrableOn (fun z => (inner ℝ (B z) (G z) + S z) * φ z) U volume := by
  intro G hG φ hφ hφU
  have htest := kinetic_test_derivative_supports hφ.1
  have hTcompact : HasCompactSupport (GKEK.kineticTransport φ) :=
    hφ.2.of_isClosed_subset (isClosed_tsupport (f := GKEK.kineticTransport φ))
      htest.1.2
  have hPcompact : HasCompactSupport (GKEK.gradP φ) :=
    hφ.2.of_isClosed_subset (isClosed_tsupport (f := GKEK.gradP φ)) htest.2.2
  have hTsupport : tsupport (GKEK.kineticTransport φ) ⊆ U := htest.1.2.trans hφU
  have hPsupport : tsupport (GKEK.gradP φ) ⊆ U := htest.2.2.trans hφU
  have hterms := kinetic_coefficient_terms_locally_memLp hcoef
    hG.1.2.2.2.1
  exact ⟨fixedRadiusLocalMemLpMulCompactContinuous U f _ hG.1.2.2.1
      htest.1.1 hTcompact hTsupport,
    fixedRadiusLocalMemLpInnerCompactContinuous U (fun z => A z (G z)) _
      hterms.1 htest.2.1 hPcompact hPsupport,
    fixedRadiusLocalMemLpMulCompactContinuous U
      (fun z => inner ℝ (B z) (G z) + S z) φ hterms.2
      hφ.1.continuous hφ.2 hφU⟩

set_option linter.style.haveILetI false in
private theorem fixedRadiusAffineWeakMomentumGradient {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)}
    {f : ℝ × GKEK.Phase d → ℝ} {G : ℝ × GKEK.Phase d → GKEK.Pos d}
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn U f G)
    (a b : ℝ) :
    GKEK.HasWeakMomentumGradientSpacetimeOn U
      (fun z => a * f z + b) (fun z => a • G z) := by
  rcases hG with ⟨hU, hGmeas, hfLp, hGLp, htest⟩
  have hfAffineLp : GKEK.LocallyMemLpOn volume U (fun z => a * f z + b) := by
    intro K hK hKU
    have hfK := hfLp K hK hKU
    have hbK := fixedRadiusConstantLocallyMemLp U b K hK hKU
    have hsum := (hfK.const_mul a).add hbK
    convert hsum using 1
  have hGAffineLp : GKEK.LocallyMemLpOn volume U (fun z => a • G z) := by
    intro K hK hKU
    exact (hGLp K hK hKU).const_smul a
  refine ⟨hU, hGmeas.const_smul a, hfAffineLp, hGAffineLp, ?_⟩
  intro φ hφ hφU i
  have hpartial := fixedRadiusMomentumPartialContinuousCompact φ hφ i
  have hpartialU :
      tsupport (fun z => GKEK.spacetimeMomentumPartial φ i z) ⊆ U := by
    rw [show (fun z => GKEK.spacetimeMomentumPartial φ i z) =
      fun z => fderiv ℝ φ z (fixedRadiusPDirection i) by
        funext z
        exact fixedRadiusSpacetimeMomentumPartialEqFDeriv φ hφ.1 i z]
    exact (tsupport_fderiv_apply_subset ℝ (fixedRadiusPDirection i)).trans hφU
  have hleftInt : IntegrableOn
      (fun z => f z * GKEK.spacetimeMomentumPartial φ i z) U volume :=
    fixedRadiusLocalMemLpMulCompactContinuous U f _ hfLp
      hpartial.1 hpartial.2 hpartialU
  have hscaledLeftInt : IntegrableOn
      (fun z => (a * f z) * GKEK.spacetimeMomentumPartial φ i z) U volume := by
    change Integrable (fun z => (a * f z) * GKEK.spacetimeMomentumPartial φ i z)
      (volume.restrict U)
    have hfun : (fun z => (a * f z) * GKEK.spacetimeMomentumPartial φ i z) =
        fun z => a * (f z * GKEK.spacetimeMomentumPartial φ i z) := by
      funext z
      ring
    rw [hfun]
    exact hleftInt.const_mul a
  have hconstantLeftInt : IntegrableOn
      (fun z => b * GKEK.spacetimeMomentumPartial φ i z) U volume :=
    fixedRadiusLocalMemLpMulCompactContinuous U (fun _ => b) _
      (fixedRadiusConstantLocallyMemLp U b) hpartial.1 hpartial.2 hpartialU
  have hconstantGlobal := fixedRadiusConstantMomentumPartialZero b φ hφ i
  have hconstantOn :
      ∫ z in U, b * GKEK.spacetimeMomentumPartial φ i z ∂volume = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact hconstantGlobal
    · intro z hz
      have hzφ : z ∉ tsupport φ := fun hzφ => hz (hφU hzφ)
      have hpartialZero : GKEK.spacetimeMomentumPartial φ i z = 0 := by
        rw [fixedRadiusSpacetimeMomentumPartialEqFDeriv φ hφ.1 i z]
        rw [fderiv_of_notMem_tsupport ℝ hzφ]
        simp
      simp [hpartialZero]
  have hleftFun :
      (fun z => (a * f z + b) * GKEK.spacetimeMomentumPartial φ i z) =
        fun z => (a * f z) * GKEK.spacetimeMomentumPartial φ i z +
          b * GKEK.spacetimeMomentumPartial φ i z := by
    funext z
    ring
  have hGidentity := htest φ hφ hφU i
  calc
    ∫ z in U, (a * f z + b) * GKEK.spacetimeMomentumPartial φ i z ∂volume =
        (∫ z in U, (a * f z) * GKEK.spacetimeMomentumPartial φ i z ∂volume) +
          ∫ z in U, b * GKEK.spacetimeMomentumPartial φ i z ∂volume := by
      rw [hleftFun]
      exact integral_add hscaledLeftInt hconstantLeftInt
    _ = a • (∫ z in U, f z * GKEK.spacetimeMomentumPartial φ i z ∂volume) := by
      rw [hconstantOn]
      have hfun :
          (fun z => (a * f z) * GKEK.spacetimeMomentumPartial φ i z) =
            fun z => a • (f z * GKEK.spacetimeMomentumPartial φ i z) := by
        funext z
        simp [smul_eq_mul, mul_assoc]
      rw [hfun, integral_smul]
      simp
    _ = -∫ z in U, (a • G z) i * φ z ∂volume := by
      rw [hGidentity]
      have hfun : (fun z => (a • G z) i * φ z) =
          fun z => a • (G z i * φ z) := by
        funext z
        simp [smul_eq_mul, mul_assoc]
      rw [hfun, integral_smul]
      simp [smul_eq_mul]


set_option linter.style.haveILetI false in
private theorem fixedRadiusSourceLocallyMemLp {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)} {lam Λ : ℝ}
    {A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d}
    {B : ℝ × GKEK.Phase d → GKEK.Pos d} {S : ℝ × GKEK.Phase d → ℝ}
    (hcoef : CoefficientClass lam Λ A B S) :
    GKEK.LocallyMemLpOn volume U S := by
  rcases hcoef with ⟨_, _, _, _, _, _, hSBound⟩
  change MemLp S ⊤ (volume.restrict Set.univ) at hSBound
  have hS : MemLp S ⊤ volume := by simpa using hSBound
  intro K hK hKU
  letI instRegularityDFixedRadiusSourceCompactFinite :
      IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  exact (hS.mono_measure Measure.restrict_le_self).mono_exponent (by norm_num)

private theorem fixedRadiusCoefficientClassScale {d : ℕ}
    {lam Λ a : ℝ}
    {A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d}
    {B : ℝ × GKEK.Phase d → GKEK.Pos d}
    {S : ℝ × GKEK.Phase d → ℝ}
    (hcoef : CoefficientClass lam Λ A B S) :
    CoefficientClass lam Λ A B (fun z => a * S z) := by
  rcases hcoef with ⟨hlam, hlamΛ, hA, hB, hS, hstruct, hSBound⟩
  refine ⟨hlam, hlamΛ, hA, hB, measurable_const.mul hS, hstruct, ?_⟩
  change MemLp (fun z => a * S z) ⊤ (volume.restrict Set.univ)
  change MemLp S ⊤ (volume.restrict Set.univ) at hSBound
  exact hSBound.const_mul a

set_option linter.style.haveILetI false in
private theorem fixedRadiusLocallyIntegrableOfLocallyMemLp {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)} {f : ℝ × GKEK.Phase d → ℝ}
    (hU : IsOpen U) (hf : GKEK.LocallyMemLpOn volume U f) :
    LocallyIntegrableOn f U volume := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed]
  intro K hKU hK
  letI instRegularityDFixedRadiusIntegrableCompact :
      IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  exact (hf K hK hKU).integrable (by norm_num)

private theorem fixedRadiusAffineWeakSubsolution {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (hU : IsOpen U) (lam Λ : ℝ)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (S f : ℝ × GKEK.Phase d → ℝ)
    (hcoef : CoefficientClass lam Λ A B S)
    (hweak : GKEK.IsWeakSubsolution U A B S f)
    (a b : ℝ) (ha : 0 < a) :
    ∃ G, GKEK.WeakSubsolutionWithGradient U A B (fun z => a * S z)
      (fun z => a * f z + b) G := by
  obtain ⟨G, hG⟩ := hweak
  have hSlocal : GKEK.LocallyMemLpOn volume U S :=
    fixedRadiusSourceLocallyMemLp hcoef
  have hSint : LocallyIntegrableOn S U volume :=
    fixedRadiusLocallyIntegrableOfLocallyMemLp hU hSlocal
  have hscaled := (fluxOperations U A B S f ⟨G, hG⟩
    (fixedRadiusWeakPairings hcoef) (fun _ => 0) contDiff_const a ha
    S hSint (Eventually.of_forall fun _ => le_rfl)).2.1
  have hcoefScaled := fixedRadiusCoefficientClassScale hcoef (a := a)
  have hScaledLocal : GKEK.LocallyMemLpOn volume U (fun z => a * S z) := by
    intro K hK hKU
    have hSLoc := hSlocal K hK hKU
    exact hSLoc.const_mul a
  have hScaledInt : LocallyIntegrableOn (fun z => a * S z) U volume :=
    fixedRadiusLocallyIntegrableOfLocallyMemLp hU hScaledLocal
  have hshifted := (fluxOperations U A B (fun z => a * S z)
    (fun z => a * f z) hscaled (fixedRadiusWeakPairings hcoefScaled)
    (fun _ => b) contDiff_const 1 (by norm_num) (fun z => a * S z)
    hScaledInt (Eventually.of_forall fun _ => le_rfl)).1
  change GKEK.IsWeakSubsolution U A B (fun z => a * S z)
    (fun z => a * f z + b)
  simpa [deriv_const] using hshifted

private theorem fixedRadiusPowSqrt {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Real.sqrt (δ / 800) ^ (8 * d + 2) = (δ / 800) ^ (4 * d + 1) ∧
    Real.sqrt (δ / 800) ^ (4 * d + 2) = (δ / 800) ^ (2 * d + 1) := by
  constructor
  · have hexp : 8 * d + 2 = 2 * (4 * d + 1) := by omega
    rw [hexp, pow_mul, Real.sq_sqrt (by positivity)]
  · have hexp : 4 * d + 2 = 2 * (2 * d + 1) := by omega
    rw [hexp, pow_mul, Real.sq_sqrt (by positivity)]

private theorem fixedRadiusGeneralThetaFormula {d : ℕ} {δ δ' cθ : ℝ}
    (hδ : 0 < δ) :
    cθ * (δ * δ') ^ (6 * d + 14) *
        Real.sqrt (δ / 800) ^ (8 * d + 2) / 4 =
      (cθ * δ' ^ (6 * d + 14) / (4 * (800 : ℝ) ^ (4 * d + 1))) *
        δ ^ (10 * d + 15) := by
  have hroot := (fixedRadiusPowSqrt (d := d) hδ).1
  rw [hroot, mul_pow, div_pow]
  have hexp : (6 * d + 14) + (4 * d + 1) = 10 * d + 15 := by omega
  have hpow : δ ^ (6 * d + 14) * δ ^ (4 * d + 1) =
      δ ^ (10 * d + 15) := by
    rw [← pow_add, hexp]
  calc
    _ = (cθ * δ' ^ (6 * d + 14) *
        (δ ^ (6 * d + 14) * δ ^ (4 * d + 1))) /
          (4 * (800 : ℝ) ^ (4 * d + 1)) := by
      field_simp
    _ = (cθ * δ' ^ (6 * d + 14) * δ ^ (10 * d + 15)) /
          (4 * (800 : ℝ) ^ (4 * d + 1)) := by rw [hpow]
    _ = (cθ * δ' ^ (6 * d + 14) /
          (4 * (800 : ℝ) ^ (4 * d + 1))) * δ ^ (10 * d + 15) := by
      field_simp

private theorem fixedRadiusGeneralNuFormula {d : ℕ} {δ δ' cν : ℝ}
    (hδ : 0 < δ) :
    cν * (δ * δ') ^ (6 * d + 14) *
        Real.sqrt (δ / 800) ^ (4 * d + 2) =
      (cν * δ' ^ (6 * d + 14) / (800 : ℝ) ^ (2 * d + 1)) *
        δ ^ (8 * d + 15) := by
  have hroot := (fixedRadiusPowSqrt (d := d) hδ).2
  rw [hroot, mul_pow, div_pow]
  have hexp : (6 * d + 14) + (2 * d + 1) = 8 * d + 15 := by omega
  have hpow : δ ^ (6 * d + 14) * δ ^ (2 * d + 1) =
      δ ^ (8 * d + 15) := by
    rw [← pow_add, hexp]
  calc
    _ = (cν * δ' ^ (6 * d + 14) *
        (δ ^ (6 * d + 14) * δ ^ (2 * d + 1))) /
          (800 : ℝ) ^ (2 * d + 1) := by
      field_simp
    _ = (cν * δ' ^ (6 * d + 14) * δ ^ (8 * d + 15)) /
          (800 : ℝ) ^ (2 * d + 1) := by rw [hpow]
    _ = (cν * δ' ^ (6 * d + 14) /
          (800 : ℝ) ^ (2 * d + 1)) * δ ^ (8 * d + 15) := by
      field_simp

private theorem fixedRadiusCeilTimesPositive {x : ℝ} (hx : 0 < x) :
    (Nat.ceil (1 + x⁻¹) : ℝ) * x > 1 := by
  have hceil : 1 + x⁻¹ ≤ (Nat.ceil (1 + x⁻¹) : ℝ) := Nat.le_ceil _
  have hmul := mul_le_mul_of_nonneg_right hceil hx.le
  have hcalc : (1 + x⁻¹) * x = 1 + x := by
    field_simp [ne_of_gt hx]
    ring
  linarith

private theorem fixedRadiusPowerThreshold {κ θ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hθ : 0 < θ) (hθ1 : θ < 1) (N : ℕ) :
    0 < κ * θ ^ N / 2 ∧ κ * θ ^ N / 2 < 1 := by
  have hpow : θ ^ N ≤ 1 := fixedRadiusPowLeOne hθ.le hθ1.le N
  have hprod : κ * θ ^ N ≤ 1 := by
    calc
      κ * θ ^ N ≤ 1 * θ ^ N := mul_le_mul_of_nonneg_right hκ1 (pow_nonneg hθ.le _)
      _ ≤ 1 := by simpa using hpow
  exact ⟨by positivity, by nlinarith⟩

set_option linter.style.haveILetI false in
private theorem fixedRadiusAffineCylinderH {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ)
    (hH : GKEK.IsKineticCylinderH (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0) f) (a b : ℝ) :
    GKEK.IsKineticCylinderH (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0) (fun z => a * f z + b) := by
  rcases hH with ⟨G, hf, hG, hweak⟩
  let Q := GKEK.kineticCylinder (d := d) 1 (by norm_num)
    (0, GKEK.Phase.mk 0 0)
  letI instRegularityDFixedRadiusAffineFinite : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by simpa [Q] using fixedRadiusUnitCylinderFinite (d := d)⟩
  have hb : MemLp (fun _ : ℝ × GKEK.Phase d => b) 2 (volume.restrict Q) :=
    memLp_const b
  refine ⟨a • G, ?_, ?_, fixedRadiusAffineWeakMomentumGradient hweak a b⟩
  · change MemLp (fun z => a * f z + b) 2 (volume.restrict Q)
    convert (hf.const_mul a).add hb using 1
  · exact hG.const_smul a

private theorem fixedRadiusScaledSourceNormBound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : α → ℝ) (κ θ : ℝ) (N k : ℕ)
    (hκ : 0 < κ) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hsource : (eLpNorm S ⊤ μ).toReal ≤ κ * θ ^ N / 2)
    (hk : k ≤ N) :
    (eLpNorm (fun x => θ ^ (-(k : ℤ)) * S x) ⊤ μ).toReal ≤ κ / 2 := by
  let a : ℝ := θ ^ (-(k : ℤ))
  have ha : 0 < a := by dsimp [a]; exact zpow_pos hθ _
  have haPow : a = (θ ^ k)⁻¹ := by
    dsimp [a]
    simp
  have hθpowPos : 0 < θ ^ k := pow_pos hθ k
  have hθpow : θ ^ N ≤ θ ^ k := fixedRadiusPowAntitone hθ.le hθ1 k N hk
  have hratio : a * θ ^ N ≤ 1 := by
    calc
      a * θ ^ N = θ ^ N / θ ^ k := by
        rw [haPow, div_eq_mul_inv]
        ring
      _ ≤ 1 := (div_le_one hθpowPos).2 hθpow
  have hscaled : eLpNorm (fun x => θ ^ (-(k : ℤ)) * S x) ⊤ μ =
      ENNReal.ofReal a * eLpNorm S ⊤ μ := by
    have hfun : (fun x => θ ^ (-(k : ℤ)) * S x) = a • S := by
      funext x
      simp [a, smul_eq_mul]
    rw [hfun, eLpNorm_const_smul, Real.eNorm_eq_ofReal ha.le]
  have hscaledToReal :
      (eLpNorm (fun x => θ ^ (-(k : ℤ)) * S x) ⊤ μ).toReal =
        a * (eLpNorm S ⊤ μ).toReal := by
    rw [hscaled, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le]
  rw [hscaledToReal]
  calc
    a * (eLpNorm S ⊤ μ).toReal ≤ a * (κ * θ ^ N / 2) :=
      mul_le_mul_of_nonneg_left hsource ha.le
    _ = κ / 2 * (a * θ ^ N) := by ring
    _ ≤ κ / 2 := by nlinarith [mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ κ / 2)]

private theorem fixedRadiusLevelIntervalIff {θ u : ℝ} (hθ : 0 < θ) (k : ℕ) :
    (0 < 1 + θ ^ (-(k : ℤ)) * (u - 1) ∧
      1 + θ ^ (-(k : ℤ)) * (u - 1) < 1 - θ) ↔
    1 - θ ^ k < u ∧ u < 1 - θ ^ (k + 1) := by
  let P : ℝ := θ ^ k
  let Q : ℝ := θ ^ (k + 1)
  have hP : 0 < P := by dsimp [P]; exact pow_pos hθ k
  have hQ : Q = P * θ := by
    dsimp [P, Q]
    rw [pow_succ]
  have hInv : θ ^ (-(k : ℤ)) = P⁻¹ := by
    dsimp [P]
    simp
  let L : ℝ := 1 + θ ^ (-(k : ℤ)) * (u - 1)
  have hmul : L * P = P + u - 1 := by
    dsimp [L]
    rw [hInv]
    field_simp [ne_of_gt hP]
    ring
  have hpos : 0 < L ↔ 0 < L * P := by
    constructor
    · intro h
      exact mul_pos h hP
    · intro h
      by_contra hn
      have hle : L ≤ 0 := le_of_not_gt hn
      have hmul' := mul_nonpos_of_nonpos_of_nonneg hle hP.le
      linarith
  have hlt : L < 1 - θ ↔ L * P < (1 - θ) * P := by
    constructor
    · intro h
      exact mul_lt_mul_of_pos_right h hP
    · intro h
      by_contra hn
      have hge : 1 - θ ≤ L := le_of_not_gt hn
      have hmul' := mul_le_mul_of_nonneg_right hge hP.le
      linarith
  constructor
  · rintro ⟨hLpos, hLlt⟩
    have hPplus : 0 < P + u - 1 := by rw [← hmul]; exact hpos.mp hLpos
    have hupper : P + u - 1 < (1 - θ) * P := by
      rw [← hmul]
      exact hlt.mp hLlt
    constructor <;> dsimp [P, Q] at * <;> nlinarith [hQ]
  · rintro ⟨hlo, hup⟩
    have hPplus : 0 < P + u - 1 := by dsimp [P]; linarith
    have hupper : P + u - 1 < (1 - θ) * P := by
      have hupperEq : (1 - θ) * P = P - Q := by rw [hQ]; ring
      rw [hupperEq]
      change u < 1 - Q at hup
      nlinarith
    constructor
    · exact hpos.mpr (by rw [hmul]; exact hPplus)
    · exact hlt.mpr (by rw [hmul]; exact hupper)

private theorem fixedRadiusLayerIntervalsDisjoint {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) {i j : ℕ} (hij : i ≠ j) :
    Disjoint {x : ℝ | 1 - θ ^ i < x ∧ x < 1 - θ ^ (i + 1)}
      {x : ℝ | 1 - θ ^ j < x ∧ x < 1 - θ ^ (j + 1)} := by
  apply Set.disjoint_left.2
  intro x hxi hxj
  rcases hxi with ⟨hilo, hihi⟩
  rcases hxj with ⟨hjlo, hjhi⟩
  by_cases hij' : i < j
  · have hpow : θ ^ j ≤ θ ^ (i + 1) :=
      fixedRadiusPowAntitone hθ hθ1 (i + 1) j (by omega)
    have hbound : 1 - θ ^ (i + 1) ≤ 1 - θ ^ j := by linarith
    linarith
  · have hji : j < i := by omega
    have hpow : θ ^ i ≤ θ ^ (j + 1) :=
      fixedRadiusPowAntitone hθ hθ1 (j + 1) i (by omega)
    have hbound : 1 - θ ^ (j + 1) ≤ 1 - θ ^ i := by linarith
    linarith

private def fixedRadiusStructuralCoefficient (d : ℕ) (δ' cθ cν : ℝ) : ℝ :=
  min
    (min
      (cθ * δ' ^ (6 * d + 14) / (4 * (800 : ℝ) ^ (4 * d + 1)))
      (cν * δ' ^ (6 * d + 14) / (800 : ℝ) ^ (2 * d + 1)))
    (min
      (cθ * δ' ^ (6 * d + 14) * (1 / 20 : ℝ) ^ (8 * d + 2) / 4)
      (cν * δ' ^ (6 * d + 14) * (1 / 20 : ℝ) ^ (4 * d + 2)))

private theorem fixedRadiusProfileBounds {d : ℕ} {δ δ' κ cθ cν : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hδ' : 0 < δ') (hδ'1 : δ' < 1)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hcθ : 0 < cθ) (hcθ1 : cθ ≤ 1) (hcν : 0 < cν) (hcν1 : cν ≤ 1) :
    let c : ℝ := fixedRadiusStructuralCoefficient d δ' cθ cν
    0 < c ∧
      let rg : ℝ := Real.sqrt (δ / 800)
      let rz : ℝ := 1 / 20
      let θg : ℝ := cθ * (δ * δ') ^ (6 * d + 14) * rg ^ (8 * d + 2) / 4
      let νg : ℝ := cν * (δ * δ') ^ (6 * d + 14) * rg ^ (4 * d + 2)
      let Ng : ℕ := Nat.ceil (1 + νg⁻¹)
      let μg : ℝ := κ * θg ^ Ng / 2
      let θz : ℝ := cθ * (δ * δ') ^ (6 * d + 14) * rz ^ (8 * d + 2) / 4
      let νz : ℝ := cν * (δ * δ') ^ (6 * d + 14) * rz ^ (4 * d + 2)
      let Nz : ℕ := Nat.ceil (1 + νz⁻¹)
      let μz : ℝ := κ * θz ^ Nz / 2
      0 < θg ∧ θg < 1 ∧ 0 < νg ∧ νg ≤ 1 ∧ (Ng : ℝ) * νg > 1 ∧
      c * δ ^ (10 * d + 15) ≤ θg ∧ c * δ ^ (8 * d + 15) ≤ νg ∧
      0 < μg ∧ μg < 1 ∧ 0 < θz ∧ θz < 1 ∧ 0 < νz ∧ νz ≤ 1 ∧
      (Nz : ℝ) * νz > 1 ∧ c * δ ^ (10 * d + 15) ≤ θz ∧
      c * δ ^ (8 * d + 15) ≤ νz ∧ 0 < μz ∧ μz < 1 := by
  let cgθ : ℝ := cθ * δ' ^ (6 * d + 14) /
    (4 * (800 : ℝ) ^ (4 * d + 1))
  let cgν : ℝ := cν * δ' ^ (6 * d + 14) /
    (800 : ℝ) ^ (2 * d + 1)
  let czθ : ℝ := cθ * δ' ^ (6 * d + 14) * (1 / 20 : ℝ) ^ (8 * d + 2) / 4
  let czν : ℝ := cν * δ' ^ (6 * d + 14) * (1 / 20 : ℝ) ^ (4 * d + 2)
  let c : ℝ := fixedRadiusStructuralCoefficient d δ' cθ cν
  have hrgPos : 0 < Real.sqrt (δ / 800) := by positivity
  have hrgLe : Real.sqrt (δ / 800) ≤ 1 / 20 := by
    apply (Real.sqrt_le_iff).2
    constructor
    · norm_num
    · nlinarith [hδ1]
  have hbasePos : 0 < δ * δ' := mul_pos hδ hδ'
  have hbaseLe : δ * δ' ≤ 1 := by
    have hδ'le : δ' ≤ 1 := hδ'1.le
    calc
      δ * δ' ≤ δ * 1 := mul_le_mul_of_nonneg_left hδ'le hδ.le
      _ ≤ 1 := by simpa using hδ1.le
  have hbasePow (n : ℕ) : 0 < (δ * δ') ^ n ∧ (δ * δ') ^ n ≤ 1 :=
    ⟨pow_pos hbasePos n, fixedRadiusPowLeOne hbasePos.le hbaseLe n⟩
  have hrgPow (n : ℕ) : 0 < Real.sqrt (δ / 800) ^ n ∧
      Real.sqrt (δ / 800) ^ n ≤ 1 :=
    ⟨pow_pos hrgPos n,
      fixedRadiusPowLeOne hrgPos.le (by linarith [hrgLe]) n⟩
  have hrzPos : 0 < (1 / 20 : ℝ) := by norm_num
  have hrzLe : (1 / 20 : ℝ) ≤ 1 := by norm_num
  have hrzPow (n : ℕ) : 0 < (1 / 20 : ℝ) ^ n ∧ (1 / 20 : ℝ) ^ n ≤ 1 :=
    ⟨pow_pos hrzPos n, fixedRadiusPowLeOne hrzPos.le hrzLe n⟩
  have hcgθ : 0 < cgθ := by dsimp [cgθ]; positivity
  have hcgν : 0 < cgν := by dsimp [cgν]; positivity
  have hczθ : 0 < czθ := by dsimp [czθ]; positivity
  have hczν : 0 < czν := by dsimp [czν]; positivity
  have hc : 0 < c := by dsimp [c, fixedRadiusStructuralCoefficient, cgθ, cgν, czθ, czν]; positivity
  have hc_le_gθ : c ≤ cgθ := by
    dsimp [c, fixedRadiusStructuralCoefficient, cgθ, cgν, czθ, czν]
    exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hc_le_gν : c ≤ cgν := by
    dsimp [c, fixedRadiusStructuralCoefficient, cgθ, cgν, czθ, czν]
    exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hc_le_zθ : c ≤ czθ := by
    dsimp [c, fixedRadiusStructuralCoefficient, cgθ, cgν, czθ, czν]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hc_le_zν : c ≤ czν := by
    dsimp [c, fixedRadiusStructuralCoefficient, cgθ, cgν, czθ, czν]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  let rg : ℝ := Real.sqrt (δ / 800)
  let rz : ℝ := 1 / 20
  let θg : ℝ := cθ * (δ * δ') ^ (6 * d + 14) * rg ^ (8 * d + 2) / 4
  let νg : ℝ := cν * (δ * δ') ^ (6 * d + 14) * rg ^ (4 * d + 2)
  let Ng : ℕ := Nat.ceil (1 + νg⁻¹)
  let μg : ℝ := κ * θg ^ Ng / 2
  let θz : ℝ := cθ * (δ * δ') ^ (6 * d + 14) * rz ^ (8 * d + 2) / 4
  let νz : ℝ := cν * (δ * δ') ^ (6 * d + 14) * rz ^ (4 * d + 2)
  let Nz : ℕ := Nat.ceil (1 + νz⁻¹)
  let μz : ℝ := κ * θz ^ Nz / 2
  have hθgPos : 0 < θg := by dsimp [θg]; positivity
  have hθzPos : 0 < θz := by dsimp [θz]; positivity
  have hνgPos : 0 < νg := by dsimp [νg]; positivity
  have hνzPos : 0 < νz := by dsimp [νz]; positivity
  have hθgLe : θg ≤ 1 / 4 := by
    dsimp [θg, rg]
    have h1 := hbasePow (6 * d + 14)
    have h2 := hrgPow (8 * d + 2)
    have hprod : cθ * (δ * δ') ^ (6 * d + 14) *
        Real.sqrt (δ / 800) ^ (8 * d + 2) ≤ 1 := by
      calc
        _ ≤ 1 * (δ * δ') ^ (6 * d + 14) *
            Real.sqrt (δ / 800) ^ (8 * d + 2) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcθ1 h1.1.le) h2.1.le
        _ ≤ 1 := by
          calc
            1 * (δ * δ') ^ (6 * d + 14) * Real.sqrt (δ / 800) ^ (8 * d + 2) =
                (δ * δ') ^ (6 * d + 14) * Real.sqrt (δ / 800) ^ (8 * d + 2) := by ring
            _ ≤ 1 * Real.sqrt (δ / 800) ^ (8 * d + 2) :=
              mul_le_mul_of_nonneg_right h1.2 h2.1.le
            _ = Real.sqrt (δ / 800) ^ (8 * d + 2) := by ring
            _ ≤ 1 := h2.2
    nlinarith
  have hθzLe : θz ≤ 1 / 4 := by
    dsimp [θz, rz]
    have h1 := hbasePow (6 * d + 14)
    have h2 := hrzPow (8 * d + 2)
    have hprod : cθ * (δ * δ') ^ (6 * d + 14) *
        (1 / 20 : ℝ) ^ (8 * d + 2) ≤ 1 := by
      calc
        _ ≤ 1 * (δ * δ') ^ (6 * d + 14) *
            (1 / 20 : ℝ) ^ (8 * d + 2) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcθ1 h1.1.le) h2.1.le
        _ ≤ 1 := by
          calc
            1 * (δ * δ') ^ (6 * d + 14) * (1 / 20 : ℝ) ^ (8 * d + 2) =
                (δ * δ') ^ (6 * d + 14) * (1 / 20 : ℝ) ^ (8 * d + 2) := by ring
            _ ≤ 1 * (1 / 20 : ℝ) ^ (8 * d + 2) :=
              mul_le_mul_of_nonneg_right h1.2 h2.1.le
            _ = (1 / 20 : ℝ) ^ (8 * d + 2) := by ring
            _ ≤ 1 := h2.2
    nlinarith
  have hνgLe : νg ≤ 1 := by
    dsimp [νg]
    have h1 := hbasePow (6 * d + 14)
    have h2 := hrgPow (4 * d + 2)
    calc
      cν * (δ * δ') ^ (6 * d + 14) * Real.sqrt (δ / 800) ^ (4 * d + 2) ≤
          1 * (δ * δ') ^ (6 * d + 14) * Real.sqrt (δ / 800) ^ (4 * d + 2) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcν1 h1.1.le) h2.1.le
      _ ≤ 1 := by
        calc
          1 * (δ * δ') ^ (6 * d + 14) * Real.sqrt (δ / 800) ^ (4 * d + 2) =
              (δ * δ') ^ (6 * d + 14) * Real.sqrt (δ / 800) ^ (4 * d + 2) := by ring
          _ ≤ 1 * Real.sqrt (δ / 800) ^ (4 * d + 2) :=
            mul_le_mul_of_nonneg_right h1.2 h2.1.le
          _ = Real.sqrt (δ / 800) ^ (4 * d + 2) := by ring
          _ ≤ 1 := h2.2
  have hνzLe : νz ≤ 1 := by
    dsimp [νz, rz]
    have h1 := hbasePow (6 * d + 14)
    have h2 := hrzPow (4 * d + 2)
    calc
      cν * (δ * δ') ^ (6 * d + 14) * (1 / 20 : ℝ) ^ (4 * d + 2) ≤
          1 * (δ * δ') ^ (6 * d + 14) * (1 / 20 : ℝ) ^ (4 * d + 2) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcν1 h1.1.le) h2.1.le
      _ ≤ 1 := by
        calc
          1 * (δ * δ') ^ (6 * d + 14) * (1 / 20 : ℝ) ^ (4 * d + 2) =
              (δ * δ') ^ (6 * d + 14) * (1 / 20 : ℝ) ^ (4 * d + 2) := by ring
          _ ≤ 1 * (1 / 20 : ℝ) ^ (4 * d + 2) :=
            mul_le_mul_of_nonneg_right h1.2 h2.1.le
          _ = (1 / 20 : ℝ) ^ (4 * d + 2) := by ring
          _ ≤ 1 := h2.2
  have hNg : (Ng : ℝ) * νg > 1 := by
    dsimp [Ng]
    exact fixedRadiusCeilTimesPositive hνgPos
  have hNz : (Nz : ℝ) * νz > 1 := by
    dsimp [Nz]
    exact fixedRadiusCeilTimesPositive hνzPos
  have hθgFormula : θg = cgθ * δ ^ (10 * d + 15) := by
    dsimp [θg, cgθ, rg]
    exact fixedRadiusGeneralThetaFormula hδ
  have hνgFormula : νg = cgν * δ ^ (8 * d + 15) := by
    dsimp [νg, cgν, rg]
    exact fixedRadiusGeneralNuFormula hδ
  have hθzFormula : θz = czθ * δ ^ (6 * d + 14) := by
    dsimp [θz, czθ, rz]
    rw [mul_pow]
    ring
  have hνzFormula : νz = czν * δ ^ (6 * d + 14) := by
    dsimp [νz, czν, rz]
    rw [mul_pow]
    ring
  have hcδg : c * δ ^ (10 * d + 15) ≤ θg := by
    rw [hθgFormula]
    exact mul_le_mul_of_nonneg_right hc_le_gθ (pow_nonneg hδ.le _)
  have hcδgν : c * δ ^ (8 * d + 15) ≤ νg := by
    rw [hνgFormula]
    exact mul_le_mul_of_nonneg_right hc_le_gν (pow_nonneg hδ.le _)
  have hcδz : c * δ ^ (10 * d + 15) ≤ θz := by
    rw [hθzFormula]
    have hexp : 6 * d + 14 ≤ 10 * d + 15 := by omega
    have hpow : δ ^ (10 * d + 15) ≤ δ ^ (6 * d + 14) :=
      fixedRadiusPowAntitone hδ.le hδ1.le _ _ hexp
    have hcoeff : c * δ ^ (6 * d + 14) ≤ czθ * δ ^ (6 * d + 14) :=
      mul_le_mul_of_nonneg_right hc_le_zθ (pow_nonneg hδ.le _)
    calc
      c * δ ^ (10 * d + 15) ≤ c * δ ^ (6 * d + 14) :=
        mul_le_mul_of_nonneg_left hpow (le_of_lt hc)
      _ ≤ czθ * δ ^ (6 * d + 14) := hcoeff
  have hcδzν : c * δ ^ (8 * d + 15) ≤ νz := by
    rw [hνzFormula]
    have hexp : 6 * d + 14 ≤ 8 * d + 15 := by omega
    have hpow : δ ^ (8 * d + 15) ≤ δ ^ (6 * d + 14) :=
      fixedRadiusPowAntitone hδ.le hδ1.le _ _ hexp
    have hcoeff : c * δ ^ (6 * d + 14) ≤ czν * δ ^ (6 * d + 14) :=
      mul_le_mul_of_nonneg_right hc_le_zν (pow_nonneg hδ.le _)
    calc
      c * δ ^ (8 * d + 15) ≤ c * δ ^ (6 * d + 14) :=
        mul_le_mul_of_nonneg_left hpow (le_of_lt hc)
      _ ≤ czν * δ ^ (6 * d + 14) := hcoeff
  have hμg := fixedRadiusPowerThreshold hκ hκ1 hθgPos (by linarith [hθgLe]) Ng
  have hμz := fixedRadiusPowerThreshold hκ hκ1 hθzPos (by linarith [hθzLe]) Nz
  refine ⟨hc, ?_⟩
  exact ⟨hθgPos, lt_of_le_of_lt hθgLe (by norm_num), hνgPos, hνgLe, hNg, hcδg, hcδgν,
    hμg.1, hμg.2, hθzPos, lt_of_le_of_lt hθzLe (by norm_num), hνzPos, hνzLe,
    hNz, hcδz, hcδzν, hμz.1, hμz.2⟩

private theorem fixedRadiusZeroThetaFormula {d : ℕ} {δ δ' cθ : ℝ} :
    cθ * (δ * δ') ^ (6 * d + 14) * (1 / 20 : ℝ) ^ (8 * d + 2) / 4 =
      (cθ * δ' ^ (6 * d + 14) * (1 / 20 : ℝ) ^ (8 * d + 2) / 4) *
        δ ^ (6 * d + 14) := by
  rw [mul_pow]
  ring

private theorem fixedRadiusZeroNuFormula {d : ℕ} {δ δ' cν : ℝ} :
    cν * (δ * δ') ^ (6 * d + 14) * (1 / 20 : ℝ) ^ (4 * d + 2) =
      (cν * δ' ^ (6 * d + 14) * (1 / 20 : ℝ) ^ (4 * d + 2)) *
        δ ^ (6 * d + 14) := by
  rw [mul_pow]
  ring

-- The generated frozen target is kept verbatim; its dependent-let statement exceeds the line limit.
set_option linter.style.longLine false in
set_option maxHeartbeats 400000 in
-- The frozen target's nested dependent `let` chain timed out at the default 200000 heartbeats.
/-- **The fixed radius levels step in the proof of the kinetic measure-to-pointwise estimate**. The
common capped IVL profiles control both admissible radii and all renormalized levels. -/
theorem fixedRadiusDeGiorgiLevels {d : ℕ} (hd : 0 < d) (lam Λ : ℝ) : let hSP := GKEK.Internal.Regularity.smallPositivePart (d := d) hd lam Λ; let δSP : ℝ := Classical.choose hSP; let hSP₁ := Classical.choose_spec hSP; let κSP : ℝ := Classical.choose hSP₁; let hIVL := GKEK.Internal.Regularity.intermediateValueLemma (d := d) lam Λ; let cθRawIVL : ℝ := Classical.choose hIVL; let cνRawIVL : ℝ := Classical.choose (Classical.choose_spec hIVL); let cθIVL : ℝ := min cθRawIVL 1; let cνIVL : ℝ := min cνRawIVL 1; ∃ δ' κ cθ cν c : ℝ, δ' = δSP ∧ κ = κSP ∧ cθ = cθIVL ∧ cν = cνIVL ∧ 0 < c ∧ ∀ δ : ℝ, (hδ : 0 < δ) → (hδ1 : δ < 1) → let rg : ℝ := Real.sqrt (δ / 800); let rz : ℝ := 1 / 20; let θg : ℝ := cθ * (δ * δ') ^ (6 * d + 14) * rg ^ (8 * d + 2) / 4; let νg : ℝ := cν * (δ * δ') ^ (6 * d + 14) * rg ^ (4 * d + 2); let Ng : ℕ := Nat.ceil (1 + νg⁻¹); let μg : ℝ := κ * θg ^ Ng / 2; let θz : ℝ := cθ * (δ * δ') ^ (6 * d + 14) * rz ^ (8 * d + 2) / 4; let νz : ℝ := cν * (δ * δ') ^ (6 * d + 14) * rz ^ (4 * d + 2); let Nz : ℕ := Nat.ceil (1 + νz⁻¹); let μz : ℝ := κ * θz ^ Nz / 2; 0 < θg ∧ θg < 1 ∧ 0 < νg ∧ νg ≤ 1 ∧ (Ng : ℝ) * νg > 1 ∧ c * δ ^ (10 * d + 15) ≤ θg ∧ c * δ ^ (8 * d + 15) ≤ νg ∧ 0 < μg ∧ μg < 1 ∧ 0 < θz ∧ θz < 1 ∧ 0 < νz ∧ νz ≤ 1 ∧ (Nz : ℝ) * νz > 1 ∧ c * δ ^ (10 * d + 15) ≤ θz ∧ c * δ ^ (8 * d + 15) ≤ νz ∧ 0 < μz ∧ μz < 1 ∧ ∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d) (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ), GKEK.Internal.Regularity.CoefficientClass lam Λ A B S → GKEK.IsKineticCylinderH 1 (by norm_num) (0, GKEK.Phase.mk 0 0) f → GKEK.IsWeakSubsolution (GKEK.kineticOpenCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0)) A B S f → (∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num) (0, GKEK.Phase.mk 0 0)), f z ≤ 1) → ∀ r : ℝ, ∀ (hRadius : r = rg ∨ (S = (fun _ => 0) ∧ r = rz)), ENNReal.ofReal δ * volume (GKEK.kineticCylinder (d := d) r (by rcases hRadius with hcase | ⟨_, hcase⟩ <;> rw [hcase] <;> positivity) (-2 * r ^ 2, GKEK.Phase.mk 0 0)) ≤ volume ({z | f z ≤ 0} ∩ GKEK.kineticCylinder (d := d) r (by rcases hRadius with hcase | ⟨_, hcase⟩ <;> rw [hcase] <;> positivity) (-2 * r ^ 2, GKEK.Phase.mk 0 0)) → let hr : 0 < r := (by rcases hRadius with hcase | ⟨_, hcase⟩ <;> rw [hcase] <;> positivity); let θ : ℝ := cθ * (δ * δ') ^ (6 * d + 14) * r ^ (8 * d + 2) / 4; let ν : ℝ := cν * (δ * δ') ^ (6 * d + 14) * r ^ (4 * d + 2); let N : ℕ := Nat.ceil (1 + ν⁻¹); let μ : ℝ := κ * θ ^ N / 2; let sourceNorm : ℝ := (eLpNorm S ⊤ (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0)))).toReal; (sourceNorm ≤ μ → ∀ k : ℕ, k ≤ N → let fk : ℝ × GKEK.Phase d → ℝ := fun z => 1 + θ ^ (-(k : ℤ)) * (f z - 1); let Sk : ℝ × GKEK.Phase d → ℝ := fun z => θ ^ (-(k : ℤ)) * S z; let sourceNormK : ℝ := (eLpNorm Sk ⊤ (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0)))).toReal; ∃ Gk : ℝ × GKEK.Phase d → GKEK.Pos d, GKEK.WeakSubsolutionWithGradient (GKEK.kineticOpenCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0)) A B Sk fk Gk ∧ GKEK.IsKineticCylinderH 1 (by norm_num) (0, GKEK.Phase.mk 0 0) fk ∧ (∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num) (0, GKEK.Phase.mk 0 0)), fk z ≤ 1) ∧ sourceNormK ≤ κ / 2 ∧ 25 * r ^ 2 * sourceNormK ≤ δ / 2 ∧ ENNReal.ofReal δ * volume (GKEK.kineticCylinder (d := d) r hr (-2 * r ^ 2, GKEK.Phase.mk 0 0)) ≤ volume ({z | fk z ≤ 0} ∩ GKEK.kineticCylinder (d := d) r hr (-2 * r ^ 2, GKEK.Phase.mk 0 0)) ∧ {z | 0 < fk z ∧ fk z < 1 - θ} = {z | 1 - θ ^ k < f z ∧ f z < 1 - θ ^ (k + 1)} ∧ ∀ i j : ℕ, i ≤ N → j ≤ N → i ≠ j → Disjoint {z | 1 - θ ^ i < f z ∧ f z < 1 - θ ^ (i + 1)} {z | 1 - θ ^ j < f z ∧ f z < 1 - θ ^ (j + 1)}) := by
  classical
  let hSP := GKEK.Internal.Regularity.smallPositivePart (d := d) hd lam Λ
  let δSP : ℝ := Classical.choose hSP
  let hSP₁ := Classical.choose_spec hSP
  let κSP : ℝ := Classical.choose hSP₁
  have hSP₂ := Classical.choose_spec hSP₁
  have hδSP : 0 < δSP := hSP₂.1
  have hδSP1 : δSP < 1 := hSP₂.2.1
  have hκSP : 0 < κSP := hSP₂.2.2.1
  have hκSP1 : κSP ≤ 1 := hSP₂.2.2.2.1
  let hIVL := GKEK.Internal.Regularity.intermediateValueLemma (d := d) lam Λ
  let cθRawIVL : ℝ := Classical.choose hIVL
  let hIVL₁ := Classical.choose_spec hIVL
  let cνRawIVL : ℝ := Classical.choose hIVL₁
  have hIVL₂ := Classical.choose_spec hIVL₁
  have hcθRaw : 0 < cθRawIVL := hIVL₂.1
  have hcνRaw : 0 < cνRawIVL := hIVL₂.2.1
  let cθIVL : ℝ := min cθRawIVL 1
  let cνIVL : ℝ := min cνRawIVL 1
  have hcθIVL : 0 < cθIVL := lt_min hcθRaw (by norm_num)
  have hcνIVL : 0 < cνIVL := lt_min hcνRaw (by norm_num)
  have hcθIVL1 : cθIVL ≤ 1 := min_le_right _ _
  have hcνIVL1 : cνIVL ≤ 1 := min_le_right _ _
  let c := fixedRadiusStructuralCoefficient d δSP cθIVL cνIVL
  have hc : 0 < c := by
    dsimp [c, fixedRadiusStructuralCoefficient]
    positivity
  refine ⟨δSP, κSP, cθIVL, cνIVL, c, rfl, rfl, rfl, rfl, hc, ?_⟩
  intro δ hδ hδ1
  have hprofile := fixedRadiusProfileBounds (d := d) hδ hδ1 hδSP hδSP1
    hκSP hκSP1 hcθIVL hcθIVL1 hcνIVL hcνIVL1
  rcases hprofile with ⟨hcAt, hprofile⟩
  rcases hprofile with ⟨hθgPos, hθgLt, hνgPos, hνgLe, hNg, hcgθ, hcgν,
    hμgPos, hμgLt, hθzPos, hθzLt, hνzPos, hνzLe, hNz, hczθ, hczν,
    hμzPos, hμzLt⟩
  refine ⟨hθgPos, hθgLt, hνgPos, hνgLe, hNg, hcgθ, hcgν,
    hμgPos, hμgLt, hθzPos, hθzLt, hνzPos, hνzLe, hNz, hczθ,
    hczν, hμzPos, hμzLt, ?_⟩
  intro A B S f hcoef hH hweak hupper r hRadius hdensity
  let rg : ℝ := Real.sqrt (δ / 800)
  let rz : ℝ := 1 / 20
  have hRadius' : r = rg ∨ (S = (fun _ => 0) ∧ r = rz) := by
    simpa [rg, rz] using hRadius
  have hr : 0 < r := by
    rcases hRadius' with hrg | ⟨_, hrz⟩
    · rw [hrg]
      dsimp [rg]
      positivity
    · rw [hrz]
      norm_num [rz]
  have hrLe : r ≤ 1 / 20 := by
    rcases hRadius' with hrg | ⟨_, hrz⟩
    · rw [hrg]
      dsimp [rg]
      apply (Real.sqrt_le_iff).2
      constructor
      · norm_num
      · nlinarith [hδ1]
    · rw [hrz]
  let θ : ℝ := cθIVL * (δ * δSP) ^ (6 * d + 14) * r ^ (8 * d + 2) / 4
  let ν : ℝ := cνIVL * (δ * δSP) ^ (6 * d + 14) * r ^ (4 * d + 2)
  let N : ℕ := Nat.ceil (1 + ν⁻¹)
  let μ : ℝ := κSP * θ ^ N / 2
  let sourceNorm : ℝ := (eLpNorm S ⊤ (volume.restrict
    (GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0)))).toReal
  dsimp only
  rintro hsource (k : ℕ) hk
  let a : ℝ := θ ^ (-(k : ℤ))
  let b : ℝ := 1 - a
  let fk : ℝ × GKEK.Phase d → ℝ := fun z => 1 + a * (f z - 1)
  let Sk : ℝ × GKEK.Phase d → ℝ := fun z => a * S z
  let sourceNormK : ℝ := (eLpNorm Sk ⊤ (volume.restrict
    (GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0)))).toReal
  have hθPos : 0 < θ := by dsimp [θ]; positivity
  have hθLe : θ ≤ 1 := by
    have hbase : 0 < δ * δSP ∧ δ * δSP ≤ 1 := by
      constructor
      · exact mul_pos hδ hδSP
      · have hδSPle : δSP ≤ 1 := hδSP1.le
        calc
          δ * δSP ≤ δ * 1 := mul_le_mul_of_nonneg_left hδSPle hδ.le
          _ ≤ 1 := by simpa using hδ1.le
    have hbasepow := fixedRadiusPowLeOne hbase.1.le hbase.2 (6 * d + 14)
    have hrpow := fixedRadiusPowLeOne hr.le (by linarith [hrLe]) (8 * d + 2)
    have hprod : cθIVL * (δ * δSP) ^ (6 * d + 14) * r ^ (8 * d + 2) ≤ 1 := by
      calc
        _ ≤ 1 * (δ * δSP) ^ (6 * d + 14) * r ^ (8 * d + 2) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcθIVL1
              (pow_nonneg hbase.1.le (6 * d + 14)))
            (pow_nonneg hr.le (8 * d + 2))
        _ = (δ * δSP) ^ (6 * d + 14) * r ^ (8 * d + 2) := by ring
        _ ≤ 1 * r ^ (8 * d + 2) :=
          mul_le_mul_of_nonneg_right hbasepow (pow_nonneg hr.le (8 * d + 2))
        _ = r ^ (8 * d + 2) := by ring
        _ ≤ 1 := hrpow
    change (cθIVL * (δ * δSP) ^ (6 * d + 14) * r ^ (8 * d + 2) / 4) ≤ 1
    apply (div_le_one (by norm_num : (0 : ℝ) < 4)).2
    exact le_trans hprod (by norm_num)
  have hνPos : 0 < ν := by dsimp [ν]; positivity
  have hνLe : ν ≤ 1 := by
    have hbase : 0 < δ * δSP ∧ δ * δSP ≤ 1 := by
      constructor
      · exact mul_pos hδ hδSP
      · have hδSPle : δSP ≤ 1 := hδSP1.le
        calc
          δ * δSP ≤ δ * 1 := mul_le_mul_of_nonneg_left hδSPle hδ.le
          _ ≤ 1 := by simpa using hδ1.le
    have hbasepow := fixedRadiusPowLeOne hbase.1.le hbase.2 (6 * d + 14)
    have hrpow := fixedRadiusPowLeOne hr.le (by linarith [hrLe]) (4 * d + 2)
    calc
      cνIVL * (δ * δSP) ^ (6 * d + 14) * r ^ (4 * d + 2) ≤
          1 * (δ * δSP) ^ (6 * d + 14) * r ^ (4 * d + 2) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcνIVL1
            (pow_nonneg hbase.1.le (6 * d + 14)))
          (pow_nonneg hr.le (4 * d + 2))
      _ = (δ * δSP) ^ (6 * d + 14) * r ^ (4 * d + 2) := by ring
      _ ≤ 1 * r ^ (4 * d + 2) :=
        mul_le_mul_of_nonneg_right hbasepow (pow_nonneg hr.le (4 * d + 2))
      _ = r ^ (4 * d + 2) := by ring
      _ ≤ 1 := hrpow
  have ha : 0 < a := by dsimp [a]; exact zpow_pos hθPos _
  have haPow : a = (θ ^ k)⁻¹ := by dsimp [a]; simp
  have hpowPos : 0 < θ ^ k := pow_pos hθPos k
  have hpowLe : θ ^ k ≤ 1 := fixedRadiusPowLeOne hθPos.le hθLe k
  have haOne : 1 ≤ a := by
    rw [haPow]
    exact (one_le_inv₀ hpowPos).2 hpowLe
  have hsourceBound : sourceNorm ≤ κSP * θ ^ N / 2 := by
    change (eLpNorm S ⊤ (volume.restrict
      (GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)))).toReal ≤ κSP * θ ^ N / 2
    exact hsource
  have hsourceScaled := fixedRadiusScaledSourceNormBound
    (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0))) S κSP θ N k hκSP hθPos hθLe
    hsourceBound hk
  have hsourceK : sourceNormK ≤ κSP / 2 := by
    simpa [sourceNormK, Sk, a] using hsourceScaled
  have hU : IsOpen (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0)) := fixedRadiusKineticOpenCylinderOpen _ _ _
  obtain ⟨Gk, hGk⟩ := fixedRadiusAffineWeakSubsolution
    (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0)) hU lam Λ A B S f hcoef hweak a b ha
  have hfkEq : (fun z => a * f z + b) = fk := by
    funext z
    dsimp [fk, b]
    ring
  have hSkEq : Sk = (fun z => a * S z) := rfl
  rw [← hSkEq, hfkEq] at hGk
  have hHk : GKEK.IsKineticCylinderH (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0) fk := by
    have hHaff := fixedRadiusAffineCylinderH f hH a b
    rw [hfkEq] at hHaff
    exact hHaff
  have hupperK : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num)
        (0, GKEK.Phase.mk 0 0)), fk z ≤ 1 := by
    filter_upwards [hupper] with z hz
    have hmul : a * (f z - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr hz)
    dsimp [fk]
    linarith
  have hRadiusSource : 25 * r ^ 2 * sourceNormK ≤ δ / 2 := by
    rcases hRadius' with hrg | ⟨hSzero, hrz⟩
    · rw [hrg]
      have hrgSq : rg ^ 2 = δ / 800 := by
        dsimp [rg]
        rw [Real.sq_sqrt (by positivity)]
      have hsourceK' : sourceNormK ≤ 1 / 2 := by
        exact le_trans hsourceK (div_le_div_of_nonneg_right hκSP1 (by norm_num))
      have hmul := mul_le_mul_of_nonneg_left hsourceK'
        (show 0 ≤ 25 * rg ^ 2 by positivity)
      rw [hrgSq] at hmul
      rw [hrgSq]
      calc
        25 * (δ / 800) * sourceNormK ≤
            25 * (δ / 800) * (1 / 2) := hmul
        _ = δ * (1 / 64 : ℝ) := by ring
        _ ≤ δ * (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left (by norm_num) hδ.le
        _ = δ / 2 := by ring
    · rw [hrz]
      have hzero : sourceNormK = 0 := by
        have hSkZero : Sk = fun _ => 0 := by
          funext z
          simp [Sk, hSzero]
        change (eLpNorm Sk ⊤ (volume.restrict
          (GKEK.kineticCylinder (d := d) 1 (by norm_num)
            (0, GKEK.Phase.mk 0 0)))).toReal = 0
        rw [hSkZero]
        simp
      rw [hzero]
      calc
        25 * rz ^ 2 * (0 : ℝ) = 0 := by ring
        _ ≤ δ / 2 := div_nonneg hδ.le (by norm_num)
  let Qpast : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) r hr
      (-2 * r ^ 2, GKEK.Phase.mk 0 0)
  have hzeroSetSubset :
      ({z | f z ≤ 0} ∩ Qpast) ⊆ ({z | fk z ≤ 0} ∩ Qpast) := by
    intro z hz
    rcases hz with ⟨hzf, hzQ⟩
    refine ⟨?_, hzQ⟩
    change f z ≤ 0 at hzf
    have hdiff : f z - 1 ≤ 0 := by linarith [hzf]
    have hmul := mul_le_mul_of_nonpos_right haOne hdiff
    change 1 + a * (f z - 1) ≤ 0
    calc
      1 + a * (f z - 1) ≤ 1 + 1 * (f z - 1) := by linarith [hmul]
      _ = f z := by ring
      _ ≤ 0 := hzf
  have hdensityK : ENNReal.ofReal δ * volume Qpast ≤
      volume ({z | fk z ≤ 0} ∩ Qpast) := by
    have hdensity' : ENNReal.ofReal δ * volume Qpast ≤
        volume ({z | f z ≤ 0} ∩ Qpast) := by
      simpa [Qpast] using hdensity
    exact le_trans hdensity' (measure_mono hzeroSetSubset)
  have hlevelEq : {z | 0 < fk z ∧ fk z < 1 - θ} =
      {z | 1 - θ ^ k < f z ∧ f z < 1 - θ ^ (k + 1)} := by
    ext z
    simpa [fk, a] using
      (fixedRadiusLevelIntervalIff (θ := θ) (u := f z) hθPos k)
  refine ⟨Gk, hGk, hHk, hupperK, hsourceK, hRadiusSource, ?_, hlevelEq, ?_⟩
  · simpa [Qpast, fk, a] using hdensityK
  · intro i j _ _ hij
    apply Set.disjoint_left.2
    intro z hzi hzj
    have hzi' : f z ∈ {x : ℝ | 1 - θ ^ i < x ∧ x < 1 - θ ^ (i + 1)} := by
      simpa only [Set.mem_ofPred_eq] using hzi
    have hzj' : f z ∈ {x : ℝ | 1 - θ ^ j < x ∧ x < 1 - θ ^ (j + 1)} := by
      simpa only [Set.mem_ofPred_eq] using hzj
    exact (Set.disjoint_left.mp
      (fixedRadiusLayerIntervalsDisjoint hθPos.le hθLe hij) hzi' hzj')

end GKEK.Internal.Regularity

end
