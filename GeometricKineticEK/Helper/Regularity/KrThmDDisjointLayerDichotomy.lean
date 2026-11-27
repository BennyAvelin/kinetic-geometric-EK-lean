/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrThmDFixedRadiusLevels

/-! # Disjoint-layer dichotomy -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Regularity

private theorem dichotomyNoManyDisjointLayers {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (n : ℕ) (c : ℝ) (hc : 0 ≤ c) (hn : (n : ℝ) * c > 1)
    (hVpos : 0 < (μ Set.univ).toReal) (hVtop : μ Set.univ < ⊤)
    (E : ℕ → Set α)
    (hdisj : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n, i ≠ j → Disjoint (E i) (E j))
    (hmeas : ∀ i ∈ Finset.range n, NullMeasurableSet (E i) μ)
    (hlower : ∀ i ∈ Finset.range n,
      ENNReal.ofReal c * μ Set.univ ≤ μ (E i)) : False := by
  have hpairwise : Set.PairwiseDisjoint (Finset.range n : Set ℕ) E := by
    intro i hi j hj hij
    exact hdisj i hi j hj hij
  have hsumEq := MeasureTheory.measure_biUnion_finset₀
    (μ := μ) hpairwise.aedisjoint hmeas
  have hsumUpper : ∑ i ∈ Finset.range n, μ (E i) ≤ μ Set.univ := by
    rw [← hsumEq]
    apply measure_mono
    intro z hz
    trivial
  have hsumLower :
      ∑ i ∈ Finset.range n, ENNReal.ofReal c * μ Set.univ ≤
        ∑ i ∈ Finset.range n, μ (E i) :=
    Finset.sum_le_sum fun i hi => hlower i hi
  have hconst :
      (∑ i ∈ Finset.range n, ENNReal.ofReal c * μ Set.univ) =
        (n : ℝ≥0∞) * (ENNReal.ofReal c * μ Set.univ) := by
    simp
  have hmul : (n : ℝ≥0∞) * (ENNReal.ofReal c * μ Set.univ) ≤ μ Set.univ := by
    calc
      (n : ℝ≥0∞) * (ENNReal.ofReal c * μ Set.univ) =
          ∑ i ∈ Finset.range n, ENNReal.ofReal c * μ Set.univ := hconst.symm
      _ ≤ ∑ i ∈ Finset.range n, μ (E i) := hsumLower
      _ ≤ μ Set.univ := hsumUpper
  have hmulReal := ENNReal.toReal_mono (ne_of_lt hVtop) hmul
  have hreal : (n : ℝ) * c * (μ Set.univ).toReal ≤ (μ Set.univ).toReal := by
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, mul_assoc] using hmulReal
  nlinarith

private theorem dichotomyPowAntitone {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ m n : ℕ, m ≤ n → x ^ n ≤ x ^ m := by
  intro m n hmn
  induction n with
  | zero =>
      have hm : m = 0 := by omega
      simp [hm]
  | succ n ih =>
      by_cases hm : m ≤ n
      · rw [pow_succ]
        calc
          x ^ n * x ≤ x ^ m * x := mul_le_mul_of_nonneg_right (ih hm) hx0
          _ ≤ x ^ m * 1 := mul_le_mul_of_nonneg_left hx1 (pow_nonneg hx0 _)
          _ = x ^ m := mul_one _
      · have hm' : m = n + 1 := by omega
        simp [hm']

private theorem dichotomyCylinderMono {d : ℕ} {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hrr : r ≤ R) :
    GKEK.kineticCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0) ⊆
      GKEK.kineticCylinder R hR (0, GKEK.Phase.mk 0 0) := by
  intro z hz
  simp only [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
    GKEK.Phase.mk, Set.mem_ofPred_eq] at hz ⊢
  rcases hz with ⟨ht, htop, hq, hp⟩
  refine ⟨?_, htop, ?_, ?_⟩
  · have hr2 : r ^ 2 ≤ R ^ 2 := by gcongr
    nlinarith
  · have hr3 : r ^ 3 ≤ R ^ 3 := by gcongr
    exact hq.trans_le hr3
  · exact hp.trans_le hrr

private theorem dichotomyOpenCylinderOpen {d : ℕ} (r : ℝ) (hr : 0 < r) :
    IsOpen (GKEK.kineticOpenCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0)) := by
  have htime₁ : IsOpen {z : ℝ × GKEK.Phase d | -r ^ 2 < z.1} :=
    isOpen_lt continuous_const continuous_fst
  have htime₂ : IsOpen {z : ℝ × GKEK.Phase d | z.1 < 0} :=
    isOpen_lt continuous_fst continuous_const
  have hq : Continuous fun z : ℝ × GKEK.Phase d => z.2.q := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.fst z.2)
    exact (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hp : Continuous fun z : ℝ × GKEK.Phase d => z.2.p := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.snd z.2)
    exact (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hqnorm : IsOpen {z : ℝ × GKEK.Phase d | ‖z.2.q‖ < r ^ 3} :=
    isOpen_lt (continuous_norm.comp hq) continuous_const
  have hpnorm : IsOpen {z : ℝ × GKEK.Phase d | ‖z.2.p‖ < r} :=
    isOpen_lt (continuous_norm.comp hp) continuous_const
  have hset : GKEK.kineticOpenCylinder (d := d) r hr
        (0, GKEK.Phase.mk 0 0) =
      {z : ℝ × GKEK.Phase d | -r ^ 2 < z.1} ∩
        ({z | z.1 < 0} ∩ ({z | ‖z.2.q‖ < r ^ 3} ∩ {z | ‖z.2.p‖ < r})) := by
    ext z
    simp [GKEK.kineticOpenCylinder, GKEK.Phase.q, GKEK.Phase.p,
      GKEK.Phase.mk]
  rw [hset]
  exact htime₁.inter (htime₂.inter (hqnorm.inter hpnorm))

private theorem dichotomyOpenCylinderMono {d : ℕ} {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hrr : r ≤ R) :
    GKEK.kineticOpenCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0) ⊆
      GKEK.kineticOpenCylinder R hR (0, GKEK.Phase.mk 0 0) := by
  intro z hz
  simp only [GKEK.kineticOpenCylinder, GKEK.Phase.q, GKEK.Phase.p,
    GKEK.Phase.mk, Set.mem_ofPred_eq] at hz ⊢
  rcases hz with ⟨ht, ht0, hq, hp⟩
  refine ⟨?_, ht0, ?_, ?_⟩
  · have hr2 : r ^ 2 ≤ R ^ 2 := by gcongr
    nlinarith
  · have hr3 : r ^ 3 ≤ R ^ 3 := by gcongr
    exact hq.trans_le hr3
  · exact hp.trans_le hrr

private theorem dichotomyGradPComponent {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d) :
    GKEK.gradP φ z i = GKEK.spacetimeMomentumPartial φ i z := by
  unfold GKEK.gradP GKEK.spacetimeMomentumPartial
  calc
    (gradient (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p) i =
        inner ℝ (gradient (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p)
          (EuclideanSpace.single i 1) := by
            rw [EuclideanSpace.inner_single_right]
            simp
    _ = fderiv ℝ (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p
        (EuclideanSpace.single i 1) := inner_gradient_left

private theorem dichotomyIntegralEqOfSupportSubset {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {U V : Set α} (hVU : V ⊆ U)
    (hU : MeasurableSet U) (hV : MeasurableSet V)
    (f : α → ℝ) (hfsupp : Function.support f ⊆ V) :
    ∫ x in U, f x ∂μ = ∫ x in V, f x ∂μ := by
  rw [← integral_indicator hU, ← integral_indicator hV]
  congr 1
  funext x
  by_cases hx : x ∈ V
  · simp [hx, hVU hx]
  · have hfx : f x = 0 := by
      by_contra hne
      exact hx (hfsupp (Function.mem_support.2 hne))
    simp [hx, hfx]

private theorem dichotomyWeakGradientRestrict {d : ℕ}
    {U V : Set (ℝ × GKEK.Phase d)} (hUV : V ⊆ U) (hV : IsOpen V)
    {f : ℝ × GKEK.Phase d → ℝ} {G : ℝ × GKEK.Phase d → GKEK.Pos d}
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn U f G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn V f G := by
  refine ⟨hV, hG.2.1.mono_measure (Measure.restrict_mono_set volume hUV), ?_, ?_, ?_⟩
  · intro K hK hKV
    exact hG.2.2.1 K hK (hKV.trans hUV)
  · intro K hK hKV
    exact hG.2.2.2.1 K hK (hKV.trans hUV)
  · intro φ hφ hφV i
    have htest := kinetic_test_derivative_supports hφ.1
    let T := fun z => GKEK.spacetimeMomentumPartial φ i z
    have hTsupp : Function.support (fun z => f z * T z) ⊆ V := by
      apply Function.support_subset_iff'.2
      intro z hzV
      have hgradZero : GKEK.gradP φ z = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hz
        exact hzV (hφV (htest.2.2 hz))
      have hTzero : T z = 0 := by
        dsimp [T]
        rw [← dichotomyGradPComponent]
        simpa using congrArg (fun v : GKEK.Pos d => v i) hgradZero
      simp [hTzero]
    have hRsupp : Function.support (fun z => G z i * φ z) ⊆ V := by
      apply Function.support_subset_iff'.2
      intro z hzV
      have hφzero : φ z = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        exact fun hz => hzV (hφV hz)
      simp [hφzero]
    rw [← dichotomyIntegralEqOfSupportSubset hUV hG.1.measurableSet hV.measurableSet _ hTsupp,
      ← dichotomyIntegralEqOfSupportSubset hUV hG.1.measurableSet hV.measurableSet _ hRsupp]
    exact hG.2.2.2.2 φ hφ (hφV.trans hUV) i

private theorem dichotomyWeakSubsolutionRestrict {d : ℕ}
    {U V : Set (ℝ × GKEK.Phase d)} (hUV : V ⊆ U) (hV : IsOpen V)
    {A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d}
    {B : ℝ × GKEK.Phase d → GKEK.Pos d} {S f : ℝ × GKEK.Phase d → ℝ}
    {G : ℝ × GKEK.Phase d → GKEK.Pos d}
    (hG : GKEK.WeakSubsolutionWithGradient U A B S f G) :
    GKEK.WeakSubsolutionWithGradient V A B S f G := by
  refine ⟨dichotomyWeakGradientRestrict hUV hV hG.1, ?_⟩
  intro φ hφ hφV hφnonneg
  have htest := kinetic_test_derivative_supports hφ.1
  have hT : Function.support (fun z => f z * GKEK.kineticTransport φ z) ⊆ V := by
    apply Function.support_subset_iff'.2
    intro z hzV
    have hTzero : GKEK.kineticTransport φ z = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      exact fun hz => hzV (hφV (htest.1.2 hz))
    simp [hTzero]
  have hP : Function.support
      (fun z => inner ℝ (A z (G z)) (GKEK.gradP φ z)) ⊆ V := by
    apply Function.support_subset_iff'.2
    intro z hzV
    have hPzero : GKEK.gradP φ z = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      exact fun hz => hzV (hφV (htest.2.2 hz))
    simp [hPzero]
  have hS : Function.support (fun z =>
      (inner ℝ (B z) (G z) + S z) * φ z) ⊆ V := by
    apply Function.support_subset_iff'.2
    intro z hzV
    have hφzero : φ z = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      exact fun hz => hzV (hφV hz)
    simp [hφzero]
  have hineq := hG.2 φ hφ (hφV.trans hUV) hφnonneg
  rw [← dichotomyIntegralEqOfSupportSubset hUV hG.1.1.measurableSet hV.measurableSet _ hT,
    ← dichotomyIntegralEqOfSupportSubset hUV hG.1.1.measurableSet hV.measurableSet _ hP,
    ← dichotomyIntegralEqOfSupportSubset hUV hG.1.1.measurableSet hV.measurableSet _ hS]
  exact hineq

private theorem dichotomyCoefficientClassScale {d : ℕ} {lam Λ a : ℝ}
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
private theorem dichotomyIntegralForcesDensity {d : ℕ}
    (μ : Measure (ℝ × GKEK.Phase d)) (u : ℝ × GKEK.Phase d → ℝ)
    (a : ℝ) (ha : 0 ≤ a) (hVtop : μ Set.univ < ⊤)
    (hMem : MemLp u 2 μ) (hUpper : ∀ᵐ z ∂μ, u z ≤ 1)
    (hInt : a * (μ Set.univ).toReal <
      ∫ z, (max (u z) 0) ^ 2 ∂μ) :
    ENNReal.ofReal a * μ Set.univ ≤ μ {z | 0 ≤ u z} := by
  let T : Set (ℝ × GKEK.Phase d) := {z | 0 ≤ u z}
  have hT : NullMeasurableSet T μ := by
    exact aestronglyMeasurable_const.nullMeasurableSet_le
      hMem.aestronglyMeasurable
  let Tmeas : Set (ℝ × GKEK.Phase d) := toMeasurable μ T
  have hTmeas : MeasurableSet Tmeas := measurableSet_toMeasurable _ _
  have hTae : Tmeas =ᵐ[μ] T := hT.toMeasurable_ae_eq
  have hTindicator : Tmeas.indicator (fun _ : ℝ × GKEK.Phase d => (1 : ℝ)) =ᵐ[μ]
      T.indicator (fun _ => 1) := by
    filter_upwards [hTae] with z hz
    simp [Set.indicator, hz]
  letI instDichotomyFiniteMeasure : IsFiniteMeasure μ := ⟨hVtop⟩
  have hrightInt : Integrable (T.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hTmeas |>.congr hTindicator
  have hleftInt : Integrable (fun z => (max (u z) 0) ^ 2) μ :=
    hMem.pos_part.integrable_sq
  have hpoint : (fun z => (max (u z) 0) ^ 2) ≤ᵐ[μ]
      T.indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [hUpper] with z hUz
    by_cases hUz0 : 0 ≤ u z
    · rw [max_eq_left hUz0]
      have hsq : u z ^ 2 ≤ 1 := by
        nlinarith only [hUz0, hUz, mul_nonneg hUz0 (sub_nonneg.mpr hUz)]
      simpa [T, Set.indicator, hUz0] using hsq
    · have hUzneg : u z < 0 := lt_of_not_ge hUz0
      rw [max_eq_right hUzneg.le]
      simp [T, Set.indicator, hUz0]
  have hrightIntegral :
      ∫ z, T.indicator (fun _ => (1 : ℝ)) z ∂μ = (μ T).toReal := by
    calc
      _ = ∫ z, Tmeas.indicator (fun _ => (1 : ℝ)) z ∂μ :=
        integral_congr_ae hTindicator.symm
      _ = μ.real Tmeas := integral_indicator_one hTmeas
      _ = (μ T).toReal := by
        simp [Measure.real, measure_congr hTae]
  have hmono := integral_mono_ae hleftInt hrightInt hpoint
  rw [hrightIntegral] at hmono
  have hreal : a * (μ Set.univ).toReal ≤ (μ T).toReal := le_of_lt (hInt.trans_le hmono)
  have hTtop : μ T < ⊤ := (measure_mono (Set.subset_univ _)).trans_lt hVtop
  have hENN : ENNReal.ofReal (a * (μ Set.univ).toReal) ≤ μ T :=
    (ENNReal.ofReal_le_iff_le_toReal (ne_of_lt hTtop)).2 hreal
  rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_toReal (ne_of_lt hVtop)] at hENN
  simpa [T] using hENN

private def dichotomyLevelFunction {d : ℕ} (θ : ℝ)
    (f : ℝ × GKEK.Phase d → ℝ) (k : ℕ) : ℝ × GKEK.Phase d → ℝ :=
  fun z => 1 + θ ^ (-(k : ℤ)) * (f z - 1)

private structure DichotomyLevelData {d : ℕ}
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (S f : ℝ × GKEK.Phase d → ℝ) (δ κ θ r : ℝ)
    (N k : ℕ) (hr : 0 < r) where
  G : ℝ × GKEK.Phase d → GKEK.Pos d
  weak : GKEK.WeakSubsolutionWithGradient
    (GKEK.kineticOpenCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0))
    A B (fun z => θ ^ (-(k : ℤ)) * S z) (dichotomyLevelFunction θ f k) G
  H : GKEK.IsKineticCylinderH 1 (by norm_num) (0, GKEK.Phase.mk 0 0)
    (dichotomyLevelFunction θ f k)
  upper : ∀ᵐ z ∂volume.restrict
    (GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num) (0, GKEK.Phase.mk 0 0)),
      dichotomyLevelFunction θ f k z ≤ 1
  sourceNormBound : (eLpNorm (fun z => θ ^ (-(k : ℤ)) * S z) ⊤
    (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0)))).toReal ≤ κ / 2
  sourceCost : 25 * r ^ 2 * (eLpNorm (fun z => θ ^ (-(k : ℤ)) * S z) ⊤
    (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0)))).toReal ≤ δ / 2
  pastDensity : ENNReal.ofReal δ * volume
    (GKEK.kineticCylinder (d := d) r hr (-2 * r ^ 2, GKEK.Phase.mk 0 0)) ≤
      volume ({z | dichotomyLevelFunction θ f k z ≤ 0} ∩
        GKEK.kineticCylinder (d := d) r hr (-2 * r ^ 2, GKEK.Phase.mk 0 0))
  layerEq : {z | 0 < dichotomyLevelFunction θ f k z ∧
      dichotomyLevelFunction θ f k z < 1 - θ} =
    {z | 1 - θ ^ k < f z ∧ f z < 1 - θ ^ (k + 1)}
  disjoint : ∀ i j : ℕ, i ≤ N → j ≤ N → i ≠ j →
    Disjoint ({z | 1 - θ ^ i < f z ∧ f z < 1 - θ ^ (i + 1)})
      {z | 1 - θ ^ j < f z ∧ f z < 1 - θ ^ (j + 1)}

private noncomputable def dichotomyPackLevels {d : ℕ}
    (δ κ θ r : ℝ) (hr : 0 < r) (N : ℕ)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (S f : ℝ × GKEK.Phase d → ℝ)
    (hLevels : ∀ k : ℕ, k ≤ N → ∃ Gk,
      GKEK.WeakSubsolutionWithGradient
        (GKEK.kineticOpenCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0))
        A B (fun z => θ ^ (-(k : ℤ)) * S z) (dichotomyLevelFunction θ f k) Gk ∧
      GKEK.IsKineticCylinderH 1 (by norm_num) (0, GKEK.Phase.mk 0 0)
        (dichotomyLevelFunction θ f k) ∧
      (∀ᵐ z ∂volume.restrict
        (GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num)
          (0, GKEK.Phase.mk 0 0)), dichotomyLevelFunction θ f k z ≤ 1) ∧
      (eLpNorm (fun z => θ ^ (-(k : ℤ)) * S z) ⊤
        (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)))).toReal ≤ κ / 2 ∧
      25 * r ^ 2 * (eLpNorm (fun z => θ ^ (-(k : ℤ)) * S z) ⊤
        (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)))).toReal ≤ δ / 2 ∧
      ENNReal.ofReal δ * volume
        (GKEK.kineticCylinder (d := d) r hr (-2 * r ^ 2, GKEK.Phase.mk 0 0)) ≤
          volume ({z | dichotomyLevelFunction θ f k z ≤ 0} ∩
            GKEK.kineticCylinder (d := d) r hr (-2 * r ^ 2, GKEK.Phase.mk 0 0)) ∧
      {z | 0 < dichotomyLevelFunction θ f k z ∧
        dichotomyLevelFunction θ f k z < 1 - θ} =
        {z | 1 - θ ^ k < f z ∧ f z < 1 - θ ^ (k + 1)} ∧
      ∀ i j : ℕ, i ≤ N → j ≤ N → i ≠ j →
        Disjoint ({z | 1 - θ ^ i < f z ∧ f z < 1 - θ ^ (i + 1)})
          {z | 1 - θ ^ j < f z ∧ f z < 1 - θ ^ (j + 1)}) :
    ∀ k : ℕ, k ≤ N → DichotomyLevelData A B S f δ κ θ r N k hr := by
  classical
  intro k hk
  let hspec := Classical.choose_spec (hLevels k hk)
  rcases hspec with ⟨hweak, hH, hupper, hnorm, hcost, hpast, heq, hdisjoint⟩
  exact ⟨Classical.choose (hLevels k hk), hweak, hH, hupper, hnorm, hcost,
    hpast, heq, hdisjoint⟩

-- The frozen target carries nested dependent profile choices and a generated
-- fixed-radius output, so its elaboration needs the project's 400000 ceiling.
set_option linter.style.longLine false in
set_option maxHeartbeats 400000 in
-- The generated dependent result and its fixed radius profile exceed the default budget.
/-- **The disjoint layer dichotomy step in the proof of the kinetic measure-to-pointwise estimate**.
At each allowed radius, one renormalized level has small positive-part mean square, or the
disjoint-layer count contradicts the intermediate-value lower bound. -/
theorem deGiorgiLevelDichotomy {d : ℕ} (hd : 0 < d) (lam Λ : ℝ) : let hSP := GKEK.Internal.Regularity.smallPositivePart (d := d) hd lam Λ; let δ' : ℝ := Classical.choose hSP; let κ : ℝ := Classical.choose (Classical.choose_spec hSP); let hIVL := GKEK.Internal.Regularity.intermediateValueLemma (d := d) lam Λ; let cθRaw : ℝ := Classical.choose hIVL; let cνRaw : ℝ := Classical.choose (Classical.choose_spec hIVL); let cθ : ℝ := min cθRaw 1; let cν : ℝ := min cνRaw 1; ∀ δ : ℝ, (hδ : 0 < δ) → (hδ1 : δ < 1) → ∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d) (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ), GKEK.Internal.Regularity.CoefficientClass lam Λ A B S → GKEK.IsWeakSubsolution (GKEK.kineticOpenCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0)) A B S f → GKEK.IsKineticCylinderH 1 (by norm_num) (0, GKEK.Phase.mk 0 0) f → (∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num) (0, GKEK.Phase.mk 0 0)), f z ≤ 1) → ∀ r : ℝ, ∀ (hRadius : (r = Real.sqrt (δ / 800) ∧ (eLpNorm S ⊤ (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0)))).toReal ≤ κ * (cθ * (δ * δ') ^ (6 * d + 14) * r ^ (8 * d + 2) / 4) ^ Nat.ceil (1 + (cν * (δ * δ') ^ (6 * d + 14) * r ^ (4 * d + 2))⁻¹) / 2) ∨ (S = (fun _ => 0) ∧ r = 1 / 20)), ENNReal.ofReal δ * volume (GKEK.kineticCylinder (d := d) r (by rcases hRadius with ⟨hcase, _⟩ | ⟨_, hcase⟩ <;> rw [hcase] <;> positivity) (-2 * r ^ 2, GKEK.Phase.mk 0 0)) ≤ volume ({z | f z ≤ 0} ∩ GKEK.kineticCylinder (d := d) r (by rcases hRadius with ⟨hcase, _⟩ | ⟨_, hcase⟩ <;> rw [hcase] <;> positivity) (-2 * r ^ 2, GKEK.Phase.mk 0 0)) → let hr : 0 < r := (by rcases hRadius with ⟨hcase, _⟩ | ⟨_, hcase⟩ <;> rw [hcase] <;> positivity); let θ : ℝ := cθ * (δ * δ') ^ (6 * d + 14) * r ^ (8 * d + 2) / 4; let ν : ℝ := cν * (δ * δ') ^ (6 * d + 14) * r ^ (4 * d + 2); let N : ℕ := Nat.ceil (1 + ν⁻¹); let μ : ℝ := κ * θ ^ N / 2; ∃ k : ℕ, k ≤ N ∧ let fk : ℝ × GKEK.Phase d → ℝ := fun z => 1 + θ ^ (-(k : ℤ)) * (f z - 1); (∫ z in GKEK.kineticCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0), (max (fk z) 0) ^ 2 ∂volume ≤ δ' * (volume (GKEK.kineticCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0))).toReal) ∧ ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (d := d) (r / 2) (by positivity) (0, GKEK.Phase.mk 0 0)), f z ≤ 1 - μ := by
  classical
  dsimp only
  intro δ hδ hδ1 A B S f hcoef hweak hH hupper r hRadius hdensity
  let hFixed := fixedRadiusDeGiorgiLevels (d := d) hd lam Λ
  rcases hFixed with ⟨δF, κF, cθF, cνF, cF, hδF, hκF, hcθF, hcνF, hcF, hrest⟩
  subst δF
  subst κF
  subst cθF
  subst cνF
  have hprofile := hrest δ hδ hδ1
  rcases hprofile with ⟨hθgPos, hθgLt, hνgPos, hνgLe, hNgν, _, _, hμgPos, _,
    hθzPos, hθzLt, hνzPos, hνzLe, hNzν, _, _, hμzPos, _, hmain⟩
  let hSP := GKEK.Internal.Regularity.smallPositivePart (d := d) hd lam Λ
  let δ' : ℝ := Classical.choose hSP
  let κ : ℝ := Classical.choose (Classical.choose_spec hSP)
  let hIVL := GKEK.Internal.Regularity.intermediateValueLemma (d := d) lam Λ
  let cθRaw : ℝ := Classical.choose hIVL
  let cνRaw : ℝ := Classical.choose (Classical.choose_spec hIVL)
  let cθ : ℝ := min cθRaw 1
  let cν : ℝ := min cνRaw 1
  let rg : ℝ := Real.sqrt (δ / 800)
  let rz : ℝ := 1 / 20
  let θ : ℝ := cθ * (δ * δ') ^ (6 * d + 14) * r ^ (8 * d + 2) / 4
  let ν : ℝ := cν * (δ * δ') ^ (6 * d + 14) * r ^ (4 * d + 2)
  let N : ℕ := Nat.ceil (1 + ν⁻¹)
  let μ : ℝ := κ * θ ^ N / 2
  let sourceNorm : ℝ := (eLpNorm S ⊤ (volume.restrict
    (GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0)))).toReal
  have hSPprops := Classical.choose_spec (Classical.choose_spec hSP)
  have hδ'pos : 0 < δ' := hSPprops.1
  have hκpos : 0 < κ := hSPprops.2.2.1
  have hIVLprops := Classical.choose_spec (Classical.choose_spec hIVL)
  have hcθpos : 0 < cθ := lt_min hIVLprops.1 (by norm_num)
  have hrpos : 0 < r := by
    rcases hRadius with ⟨hrg, _⟩ | ⟨_, hrz⟩
    · rw [hrg]
      positivity
    · rw [hrz]
      norm_num
  have hθpos : 0 < θ := by dsimp [θ]; positivity
  have hRadiusBase : r = rg ∨ (S = (fun _ => 0) ∧ r = rz) := by
    rcases hRadius with hrg | hzero
    · exact Or.inl hrg.1
    · exact Or.inr hzero
  have hroute := hmain A B S f hcoef hH hweak hupper r hRadiusBase hdensity
  dsimp only [rg, rz] at hroute
  have hsource : sourceNorm ≤ μ := by
    rcases hRadius with hgeneral | ⟨hzero, hrz⟩
    · change (eLpNorm S ⊤ (volume.restrict
        (GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)))).toReal ≤
        κ * (cθ * (δ * δ') ^ (6 * d + 14) * r ^ (8 * d + 2) / 4) ^
          Nat.ceil (1 + (cν * (δ * δ') ^ (6 * d + 14) * r ^ (4 * d + 2))⁻¹) / 2
      exact hgeneral.2
    · have hnorm : sourceNorm = 0 := by
        simp [sourceNorm, hzero]
      have hμpos : 0 < μ := by
        change 0 < κ * θ ^ N / 2
        exact div_pos (mul_pos hκpos (pow_pos hθpos _)) (by norm_num)
      rw [hnorm]
      exact hμpos.le
  have hLevelsRaw := hroute hsource
  have levels := dichotomyPackLevels δ κ θ r hrpos N A B S f hLevelsRaw
  have hκle : κ ≤ 1 := hSPprops.2.2.2.1
  have hθleOne : θ ≤ 1 := by
    change cθ * (δ * δ') ^ (6 * d + 14) * r ^ (8 * d + 2) / 4 ≤ 1
    rcases hRadius with ⟨hrg, _⟩ | ⟨_, hrz⟩
    · rw [hrg]
      exact hθgLt.le
    · rw [hrz]
      exact hθzLt.le
  have hrlequarter : r ≤ 1 / 4 := by
    rcases hRadius with ⟨hrg, _⟩ | ⟨_, hrz⟩
    · rw [hrg]
      apply (Real.sqrt_le_iff).2
      constructor
      · norm_num
      · nlinarith only [hδ1]
    · rw [hrz]
      norm_num
  have hNν : (N : ℝ) * ν > 1 := by
    change (Nat.ceil (1 +
      (cν * (δ * δ') ^ (6 * d + 14) * r ^ (4 * d + 2))⁻¹) : ℝ) *
        (cν * (δ * δ') ^ (6 * d + 14) * r ^ (4 * d + 2)) > 1
    rcases hRadius with ⟨hrg, _⟩ | ⟨_, hrz⟩
    · rw [hrg]
      exact hNgν
    · rw [hrz]
      exact hNzν
  have hνpos : 0 < ν := by
    change 0 < cν * (δ * δ') ^ (6 * d + 14) * r ^ (4 * d + 2)
    rcases hRadius with ⟨hrg, _⟩ | ⟨_, hrz⟩
    · rw [hrg]
      exact hνgPos
    · rw [hrz]
      exact hνzPos
  have hrle20 : r ≤ 1 / 20 := by
    rcases hRadius with ⟨hrg, _⟩ | ⟨_, hrz⟩
    · rw [hrg]
      apply (Real.sqrt_le_iff).2
      constructor
      · norm_num
      · nlinarith only [hδ1]
    · rw [hrz]
  let Qr : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) r hrpos (0, GKEK.Phase.mk 0 0)
  let Qhalf : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num) (0, GKEK.Phase.mk 0 0)
  let μhalf : Measure (ℝ × GKEK.Phase d) := volume.restrict Qhalf
  have hQrBounds := ivlCylinderVolumeBounds (d := d) r hrpos
    (0, GKEK.Phase.mk 0 0)
  have hQrMeas : MeasurableSet Qr := by simpa [Qr] using hQrBounds.1
  have hQrTop : volume Qr < ⊤ := by simpa [Qr] using hQrBounds.2.2
  have hQhalfBounds := ivlCylinderVolumeBounds (d := d) (1 / 2) (by norm_num)
    (0, GKEK.Phase.mk 0 0)
  have hQhalfMeas : MeasurableSet Qhalf := by simpa [Qhalf] using hQhalfBounds.1
  have hQhalfPos : 0 < (μhalf Set.univ).toReal := by
    simpa [μhalf, Qhalf, Measure.restrict_apply_univ] using hQhalfBounds.2.1
  have hQhalfTop : μhalf Set.univ < ⊤ := by
    simpa [μhalf, Qhalf, Measure.restrict_apply_univ] using hQhalfBounds.2.2
  have hQhalfSubOne : Qhalf ⊆
      GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0) :=
    dichotomyCylinderMono (by norm_num) (by norm_num) (by norm_num)
  have hQrSubHalf : Qr ⊆ Qhalf := by
    dsimp [Qr, Qhalf]
    exact dichotomyCylinderMono hrpos (by norm_num)
      (le_trans hrlequarter (by norm_num))
  have hQrSubOne : Qr ⊆
      GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0) :=
    hQrSubHalf.trans hQhalfSubOne
  by_cases hsmall : ∃ k : ℕ, k ≤ N ∧
      ∫ z in GKEK.kineticCylinder (d := d) r hrpos
        (0, GKEK.Phase.mk 0 0),
          (max (1 + θ ^ (-(k : ℤ)) * (f z - 1)) 0) ^ 2 ∂volume ≤
        δ' * (volume (GKEK.kineticCylinder (d := d) r hrpos
          (0, GKEK.Phase.mk 0 0))).toReal
  · rcases hsmall with ⟨k, hk, hsmall⟩
    let fk : ℝ × GKEK.Phase d → ℝ := fun z =>
      1 + θ ^ (-(k : ℤ)) * (f z - 1)
    let Sk : ℝ × GKEK.Phase d → ℝ := fun z => θ ^ (-(k : ℤ)) * S z
    let sourceNormK : ℝ := (eLpNorm Sk ⊤ (volume.restrict
      (GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)))).toReal
    rcases levels k hk with ⟨Gk, hweakK, hHK, hupperK, hsourceK, _, _, _, _⟩
    have hr2le : r ^ 2 ≤ 1 := by nlinarith only [hrpos, hrlequarter]
    have hsourceKnonneg : 0 ≤ sourceNormK := ENNReal.toReal_nonneg
    have hsmallSource : r ^ 2 * sourceNormK ≤ κ := by
      calc
        r ^ 2 * sourceNormK ≤ 1 * sourceNormK :=
          mul_le_mul_of_nonneg_right hr2le hsourceKnonneg
        _ = sourceNormK := one_mul _
        _ ≤ κ / 2 := by
          exact hsourceK
        _ ≤ κ := div_le_self hκpos.le (by norm_num)
    have hcoefKMem : MemLp Sk ⊤ (volume.restrict Set.univ) := by
      rcases hcoef with ⟨_, _, _, _, _, _, hmem⟩
      exact hmem.const_mul (θ ^ (-(k : ℤ)))
    have hnormKTop :
        eLpNorm Sk ⊤ (volume.restrict
          (GKEK.kineticCylinder (d := d) 1 (by norm_num)
            (0, GKEK.Phase.mk 0 0))) < ⊤ := by
      have hnormMono : eLpNorm Sk ⊤ (volume.restrict
          (GKEK.kineticCylinder (d := d) 1 (by norm_num)
            (0, GKEK.Phase.mk 0 0))) ≤ eLpNorm Sk ⊤ (volume.restrict Set.univ) :=
        eLpNorm_mono_measure Sk (Measure.restrict_mono_set volume (Set.subset_univ _))
      exact lt_of_le_of_lt hnormMono hcoefKMem.eLpNorm_lt_top
    have hsourceQr :
        (eLpNorm Sk ⊤ (volume.restrict Qr)).toReal ≤ sourceNormK := by
      change (eLpNorm Sk ⊤ (volume.restrict Qr)).toReal ≤
        (eLpNorm Sk ⊤ (volume.restrict
          (GKEK.kineticCylinder (d := d) 1 (by norm_num)
            (0, GKEK.Phase.mk 0 0)))).toReal
      apply ENNReal.toReal_mono (ne_of_lt hnormKTop)
      exact eLpNorm_mono_measure Sk (Measure.restrict_mono_set volume hQrSubOne)
    have hsmallSourceQr : r ^ 2 * (eLpNorm Sk ⊤ (volume.restrict Qr)).toReal ≤ κ := by
      calc
        r ^ 2 * (eLpNorm Sk ⊤ (volume.restrict Qr)).toReal ≤ r ^ 2 * sourceNormK :=
          mul_le_mul_of_nonneg_left hsourceQr (sq_nonneg r)
        _ ≤ κ := hsmallSource
    have hSPcrit := hSPprops.2.2.2.2
    have hsmall' :
        ∫ z in GKEK.kineticCylinder (d := d) r hrpos
          (0, GKEK.Phase.mk 0 0), (max (fk z) 0) ^ 2 ∂volume ≤
          δ' * (volume (GKEK.kineticCylinder (d := d) r hrpos
            (0, GKEK.Phase.mk 0 0))).toReal := by
      simpa [fk] using hsmall
    have hcoefK := dichotomyCoefficientClassScale (a := θ ^ (-(k : ℤ))) hcoef
    have hopenR := dichotomyOpenCylinderOpen (d := d) r hrpos
    have hopenRSub :
        GKEK.kineticOpenCylinder (d := d) r hrpos (0, GKEK.Phase.mk 0 0) ⊆
          GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
            (0, GKEK.Phase.mk 0 0) :=
      dichotomyOpenCylinderMono hrpos (by norm_num)
        (le_trans hrlequarter (by norm_num))
    have hweakR := dichotomyWeakSubsolutionRestrict hopenRSub hopenR hweakK
    have hHKunit : GKEK.IsKineticCylinderH (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0) fk := by
      change GKEK.IsKineticCylinderH (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0) fk at hHK
      exact hHK
    have hHKr : GKEK.IsKineticCylinderH (d := d) r hrpos
        (0, GKEK.Phase.mk 0 0) fk := by
      rcases hHKunit with ⟨G, hmemF, hmemG, hgrad⟩
      refine ⟨G, ?_, ?_, dichotomyWeakGradientRestrict hopenRSub hopenR hgrad⟩
      · exact hmemF.mono_measure (Measure.restrict_mono_set volume hQrSubOne)
      · exact hmemG.mono_measure (Measure.restrict_mono_set volume hQrSubOne)
    have hsmallSourceQr' : r ^ 2 * (eLpNorm Sk ⊤ (volume.restrict
        (GKEK.kineticCylinder (d := d) r hrpos (0, GKEK.Phase.mk 0 0)))).toReal ≤ κ := by
      simpa [Qr] using hsmallSourceQr
    have hhalf := hSPcrit r hrpos hrlequarter A B Sk fk hcoefK hHKr
      ⟨Gk, hweakR⟩ hsmall' hsmallSourceQr'
    have hpowLe : θ ^ N ≤ θ ^ k := dichotomyPowAntitone hθpos.le hθleOne k N hk
    have hμLe : μ ≤ θ ^ k / 2 := by
      dsimp [μ]
      exact div_le_div_of_nonneg_right
        (calc
          κ * θ ^ N ≤ 1 * θ ^ N := mul_le_mul_of_nonneg_right hκle
            (pow_nonneg hθpos.le _)
          _ ≤ 1 * θ ^ k := mul_le_mul_of_nonneg_left hpowLe (by norm_num)
          _ = θ ^ k := one_mul _) (by norm_num)
    have hcontract : ∀ᵐ z ∂volume.restrict
        (GKEK.kineticCylinder (d := d) (r / 2) (by positivity)
          (0, GKEK.Phase.mk 0 0)), f z ≤ 1 - μ := by
      filter_upwards [hhalf] with z hz
      change 1 + θ ^ (-(k : ℤ)) * (f z - 1) ≤ 1 / 2 at hz
      have hineq : θ ^ (-(k : ℤ)) * (f z - 1) ≤ -(1 / 2 : ℝ) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hineq (pow_nonneg hθpos.le k)
      have hcancel : θ ^ k * θ ^ (-(k : ℤ)) = 1 := by
        simp [zpow_neg, hθpos.ne']
      have hmul' : θ ^ k * (θ ^ (-(k : ℤ)) * (f z - 1)) = f z - 1 := by
        rw [← mul_assoc, hcancel, one_mul]
      rw [hmul'] at hmul
      have hpoint : f z ≤ 1 - θ ^ k / 2 := by nlinarith only [hmul, hcancel]
      linarith only [hpoint, hμLe]
    refine ⟨k, hk, ?_, hcontract⟩
    change ∫ z in Qr, (max (fk z) 0) ^ 2 ∂volume ≤ δ' * (volume Qr).toReal
    exact hsmall'
  · let flev : ℕ → ℝ × GKEK.Phase d → ℝ := dichotomyLevelFunction θ f
    let E : ℕ → Set (ℝ × GKEK.Phase d) := fun j =>
      {z | 0 < flev j z ∧ flev j z < 1 - θ}
    have hnot (j : ℕ) (hj : j ≤ N) :
        δ' * (volume Qr).toReal <
          ∫ z in Qr, (max (flev j z) 0) ^ 2 ∂volume := by
      by_contra hle
      have hle' : ∫ z in Qr, (max (flev j z) 0) ^ 2 ∂volume ≤
          δ' * (volume Qr).toReal := le_of_not_gt hle
      have hsmallForJ :
          ∫ z in GKEK.kineticCylinder (d := d) r hrpos
            (0, GKEK.Phase.mk 0 0), (max (flev j z) 0) ^ 2 ∂volume ≤
            δ' * (volume (GKEK.kineticCylinder (d := d) r hrpos
              (0, GKEK.Phase.mk 0 0))).toReal := by
        change ∫ z in Qr, (max (flev j z) 0) ^ 2 ∂volume ≤ δ' * (volume Qr).toReal at hle'
        simpa [Qr] using hle'
      exact hsmall ⟨j, hj, hsmallForJ⟩
    have hdisj : ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N, i ≠ j →
        Disjoint (E i) (E j) := by
      intro i hi j hj hij
      have hiN : i ≤ N := Nat.le_of_lt (Finset.mem_range.mp hi)
      have hjN : j ≤ N := Nat.le_of_lt (Finset.mem_range.mp hj)
      let dataI := levels i hiN
      let dataJ := levels j hjN
      have hEqI' : E i = {z | 1 - θ ^ i < f z ∧ f z < 1 - θ ^ (i + 1)} := by
        change {z | 0 < flev i z ∧ flev i z < 1 - θ} = _
        exact dataI.layerEq
      have hEqJ' : E j = {z | 1 - θ ^ j < f z ∧ f z < 1 - θ ^ (j + 1)} := by
        change {z | 0 < flev j z ∧ flev j z < 1 - θ} = _
        exact dataJ.layerEq
      rw [hEqI', hEqJ']
      exact dataI.disjoint i j hiN hjN hij
    have hmeas : ∀ i ∈ Finset.range N, NullMeasurableSet (E i) μhalf := by
      intro i hi
      have hiN : i ≤ N := Nat.le_of_lt (Finset.mem_range.mp hi)
      let dataI := levels i hiN
      rcases dataI.H with ⟨Gi, hmemI, _, _⟩
      have hmemHalf : MemLp (flev i) 2 μhalf := by
        have hmemI' : MemLp (flev i) 2
            (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
              (0, GKEK.Phase.mk 0 0))) := by
          exact hmemI
        exact hmemI'.mono_measure
          (Measure.restrict_mono_set volume hQhalfSubOne)
      have hmeasPos : NullMeasurableSet {z | 0 < flev i z} μhalf :=
        nullMeasurableSet_lt aemeasurable_const hmemHalf.aestronglyMeasurable.aemeasurable
      have hmeasTop : NullMeasurableSet {z | flev i z < 1 - θ} μhalf :=
        nullMeasurableSet_lt hmemHalf.aestronglyMeasurable.aemeasurable aemeasurable_const
      exact (hmeasPos.inter hmeasTop).congr (by
        filter_upwards [] with z
        rfl)
    have hIVLcrit := hIVLprops.2.2
    have hδ'lt : δ' < 1 := hSPprops.2.1
    have hνBound : ν ≤ cνRaw * (δ * δ') ^ (6 * d + 14) * r ^ (4 * d + 2) := by
      dsimp [ν]
      gcongr
      exact min_le_left _ _
    have hlayerLower (i : ℕ) (hi : i < N) :
        ENNReal.ofReal ν * volume Qhalf ≤ volume (E i ∩ Qhalf) := by
      have hiN : i ≤ N := le_of_lt hi
      have hnextN : i + 1 ≤ N := by omega
      let dataI := levels i hiN
      let dataNext := levels (i + 1) hnextN
      let Gi := dataI.G
      have hweakI := dataI.weak
      have hHI := dataI.H
      have hupperI := dataI.upper
      have hnormI := dataI.sourceNormBound
      have hsourceI := dataI.sourceCost
      have hpastI := dataI.pastDensity
      have hEqI := dataI.layerEq
      have hHnext := dataNext.H
      have hupperNext := dataNext.upper
      rcases hHnext with ⟨_, hmemNext, _, _⟩
      have hmemQr : MemLp (flev (i + 1)) 2 (volume.restrict Qr) := by
        change MemLp (flev (i + 1)) 2
          (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
            (0, GKEK.Phase.mk 0 0))) at hmemNext
        exact hmemNext.mono_measure
          (Measure.restrict_mono_set volume hQrSubOne)
      have hupperQr : ∀ᵐ z ∂volume.restrict Qr, flev (i + 1) z ≤ 1 := by
        change ∀ᵐ z ∂volume.restrict Qhalf, flev (i + 1) z ≤ 1 at hupperNext
        exact hupperNext.filter_mono
          (ae_mono (Measure.restrict_mono_set volume hQrSubHalf))
      have hnextInt : δ' * (volume Qr).toReal <
          ∫ z, (max (flev (i + 1) z) 0) ^ 2 ∂(volume.restrict Qr) := by
        simpa only [Measure.restrict_apply_univ] using hnot (i + 1) hnextN
      have hnextInt' : δ' * ((volume.restrict Qr) Set.univ).toReal <
          ∫ z, (max (flev (i + 1) z) 0) ^ 2 ∂(volume.restrict Qr) := by
        simpa only [Measure.restrict_apply_univ] using hnextInt
      have hupperDensityNext := dichotomyIntegralForcesDensity
        (volume.restrict Qr) (flev (i + 1)) δ' hδ'pos.le
        (by simpa [Qr, Measure.restrict_apply_univ] using hQrTop)
        hmemQr hupperQr hnextInt'
      have hupperDensity : ENNReal.ofReal δ' * volume Qr ≤
          volume ({z | 1 - θ ≤ flev i z} ∩ Qr) := by
        have hrel : ∀ z, flev (i + 1) z = (flev i z - (1 - θ)) / θ := by
          intro z
          dsimp [flev, dichotomyLevelFunction]
          have hpow : θ ^ (-(↑i + 1 : ℤ)) = θ ^ (-(i : ℤ)) / θ := by
            rw [show -(↑i + 1 : ℤ) = -(i : ℤ) - 1 by omega,
              zpow_sub₀ hθpos.ne']
            simp
          rw [hpow]
          field_simp [hθpos.ne']
          ring
        have hset : {z | 1 - θ ≤ flev i z} = {z | 0 ≤ flev (i + 1) z} := by
          ext z
          change 1 - θ ≤ flev i z ↔ 0 ≤ flev (i + 1) z
          rw [hrel]
          constructor
          · intro hz
            exact div_nonneg (sub_nonneg.mpr hz) hθpos.le
          · intro hz
            rcases div_nonneg_iff.mp hz with hgood | hbad
            · exact sub_nonneg.mp hgood.1
            · exact False.elim ((not_le_of_gt hθpos) hbad.2)
        have hupperDensity' := hupperDensityNext
        rw [Measure.restrict_apply_univ, Measure.restrict_apply' hQrMeas,
          ← hset]
          at hupperDensity'
        exact hupperDensity'
      have hcoefI := dichotomyCoefficientClassScale (a := θ ^ (-(i : ℤ))) hcoef
      have hHbound :
          1 + (eLpNorm (fun z => θ ^ (-(i : ℤ)) * S z) ⊤
            (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
              (0, GKEK.Phase.mk 0 0)))).toReal ≤ 2 := by
        have hnormI' :
            (eLpNorm (fun z => θ ^ (-(i : ℤ)) * S z) ⊤
              (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
                (0, GKEK.Phase.mk 0 0)))).toReal ≤ κ / 2 := by
          change _ ≤ κ / 2 at hnormI
          exact hnormI
        nlinarith only [hnormI', hκle]
      have hthetaBound : θ ≤
          cθRaw * (δ * δ') ^ (6 * d + 14) * r ^ (8 * d + 2) * ((2 : ℝ) ^ 2)⁻¹ := by
        dsimp [θ]
        have hcθle : cθ ≤ cθRaw := min_le_left _ _
        calc
          cθ * (δ * δ') ^ (6 * d + 14) * r ^ (8 * d + 2) / 4 ≤
              cθRaw * (δ * δ') ^ (6 * d + 14) * r ^ (8 * d + 2) / 4 := by
            gcongr
          _ = cθRaw * (δ * δ') ^ (6 * d + 14) * r ^ (8 * d + 2) *
              ((2 : ℝ) ^ 2)⁻¹ := by ring
      have hIVLout := hIVLcrit δ δ' r 2 hδ hδ1 hδ'pos hδ'lt hrpos hrle20
        A B (fun z => θ ^ (-(i : ℤ)) * S z) (flev i) hcoefI hHI
        ⟨Gi, hweakI⟩ hHbound hupperI hsourceI θ hθpos hthetaBound hpastI
        hupperDensity
      have hrawLower :
          ENNReal.ofReal (cνRaw * (δ * δ') ^ (6 * d + 14) * r ^ (4 * d + 2)) *
            volume Qhalf ≤ volume (E i ∩ Qhalf) := by
        change ENNReal.ofReal
            (cνRaw * (δ * δ') ^ (6 * d + 14) * r ^ (4 * d + 2)) *
            volume Qhalf ≤ volume
              ({z | 0 < flev i z ∧ flev i z < 1 - θ} ∩ Qhalf) at hIVLout
        exact hIVLout
      calc
        ENNReal.ofReal ν * volume Qhalf ≤
            ENNReal.ofReal (cνRaw * (δ * δ') ^ (6 * d + 14) * r ^ (4 * d + 2)) *
              volume Qhalf := by
          exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hνBound)
            zero_le
        _ ≤ volume (E i ∩ Qhalf) := hrawLower
    have hlower : ∀ i ∈ Finset.range N,
        ENNReal.ofReal ν * μhalf Set.univ ≤ μhalf (E i) := by
      intro i hi
      have hvol := hlayerLower i (Finset.mem_range.mp hi)
      calc
        ENNReal.ofReal ν * μhalf Set.univ = ENNReal.ofReal ν * volume Qhalf := by
          simp [μhalf]
        _ ≤ volume (E i ∩ Qhalf) := hvol
        _ = μhalf (E i) := by
          rw [Measure.restrict_apply' hQhalfMeas]
    exact False.elim (dichotomyNoManyDisjointLayers μhalf N ν hνpos.le hNν
      hQhalfPos hQhalfTop E hdisj hmeas hlower)

end GKEK.Internal.Regularity

end
