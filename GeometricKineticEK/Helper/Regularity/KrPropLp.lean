/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrLemRep
public import GeometricKineticEK.Helper.Regularity.KrPropLpYoung
public import GeometricKineticEK.Helper.Regularity.KrPropLpKernelThreshold

/-! # Whole-space gain of integrability -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Regularity

private theorem krPropLpRetardedKernel_nonneg {d : ℕ} (t : ℝ) (x : GKEK.Phase d) :
    0 ≤ retardedKernel t x := by
  by_cases ht : 0 < t
  · simp only [retardedKernel]
    split_ifs
    · have hbase : 0 < (3 : ℝ) / (4 * Real.pi ^ 2 * t ^ 4) := by positivity
      exact mul_nonneg (Real.rpow_nonneg hbase.le _) (le_of_lt (Real.exp_pos _))
  · simp [retardedKernel, ht]

private theorem krPropLpLagTime {d : ℕ} (z z' : ℝ × GKEK.Phase d) :
    (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1 = z.1 - z'.1 := by
  simp only [GKEK.kolmogorovMul, GKEK.kolmogorovInv]
  ring

private theorem krPropLpLagWindowIff (t s τ : ℝ) :
    (0 < t - s ∧ t - s ≤ τ) ↔ (s < t ∧ t ≤ τ + s) := by
  constructor
  · intro h
    constructor <;> linarith
  · intro h
    constructor <;> linarith

private theorem krPropLpPowerBound (x q M δ : ℝ) (hq : 1 ≤ q)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hpow : x ^ q ≤ M / δ) :
    x ≤ max 1 M / δ := by
  by_cases hx1 : x ≤ 1
  · calc
      x ≤ 1 := hx1
      _ ≤ 1 / δ := by simpa using one_div_le_one_div_of_le hδ hδ1
      _ ≤ max 1 M / δ := div_le_div_of_nonneg_right (le_max_left 1 M) hδ.le
  · have hxgt : 1 ≤ x := le_of_lt (lt_of_not_ge hx1)
    have hmono : x ≤ x ^ q := by
      calc
        x = x ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ ≤ x ^ q := Real.rpow_le_rpow_of_exponent_le hxgt hq
    calc
      x ≤ x ^ q := hmono
      _ ≤ M / δ := hpow
      _ ≤ max 1 M / δ := div_le_div_of_nonneg_right (le_max_right 1 M) hδ.le

private theorem krPropLpTruncatedKernel_bound {d : ℕ} {k : ℝ × GKEK.Phase d → ℝ}
    {q M δ : ℝ} (hk : MemLp k (ENNReal.ofReal q) volume) (hq : 1 ≤ q)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hpow : (eLpNorm k (ENNReal.ofReal q) volume).toReal ^ q ≤ M / δ) :
    eLpNorm k (ENNReal.ofReal q) volume ≤ ENNReal.ofReal (max 1 M / δ) := by
  apply (ENNReal.le_ofReal_iff_toReal_le hk.eLpNorm_ne_top (by positivity)).2
  exact krPropLpPowerBound _ _ _ _ hq hδ hδ1 hpow

private theorem krPropLpRetardedKernel_nonneg_set {d : ℕ} (τ₀ : ℝ)
    (z z' : ℝ × GKEK.Phase d) :
    0 ≤ (if 0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀ then
      retardedKernel (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1
        (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).2 else 0) := by
  split_ifs with h
  · exact krPropLpRetardedKernel_nonneg _ _
  · exact le_rfl

/- The two scalar convolutions dominate the absolute values of the representation terms. -/
private theorem krPropLpVectorConvolutionBound {d : ℕ} (τ₀ : ℝ)
    (z : ℝ × GKEK.Phase d) (F₁ : ℝ × GKEK.Phase d → GKEK.Pos d)
    (k₁ : ℝ × GKEK.Phase d → GKEK.Pos d)
    (k₁τ : ℝ × GKEK.Phase d → ℝ)
    (hI : Integrable (fun z' => inner ℝ
      (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F₁ z')) volume)
    (hInt : Integrable (fun z' => k₁τ
      (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ‖F₁ z'‖) volume)
    (hτ : ∀ z', k₁τ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) =
      if 0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀ then
        ‖k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)‖ else 0) :
    |∫ z', (if 0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀ then
      inner ℝ (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F₁ z') else 0)
        ∂volume| ≤ ∫ z', k₁τ
          (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ‖F₁ z'‖ ∂volume := by
  let E : Set (ℝ × GKEK.Phase d) :=
    {z' | z'.1 < z.1} ∩ {z' | z.1 ≤ τ₀ + z'.1}
  have hE : MeasurableSet E := by
    dsimp [E]
    exact (measurableSet_lt continuous_fst.measurable measurable_const).inter
      (measurableSet_le measurable_const (measurable_const.add continuous_fst.measurable))
  have htruncEq : (fun z' => if 0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀ then
      inner ℝ (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F₁ z') else 0) =
      E.indicator (fun z' => inner ℝ
        (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F₁ z')) := by
    funext z'
    by_cases hcond : 0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀
    · have hz'E : z' ∈ E := by
        change z'.1 < z.1 ∧ z.1 ≤ τ₀ + z'.1
        exact (krPropLpLagWindowIff z.1 z'.1 τ₀).mp hcond
      rw [Set.indicator_of_mem hz'E]
      simp [hcond]
    · have hz'E : z' ∉ E := by
        change ¬ (z'.1 < z.1 ∧ z.1 ≤ τ₀ + z'.1)
        intro h
        exact hcond ((krPropLpLagWindowIff z.1 z'.1 τ₀).mpr h)
      have hleft : (if 0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀ then
          inner ℝ (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z))
            (F₁ z') else 0) = 0 := ite_eq_right hcond
      rw [hleft, Set.indicator_of_notMem hz'E]
  have hItrunc : Integrable (fun z' => E.indicator (fun z' => inner ℝ
      (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F₁ z')) z') volume :=
    hI.indicator hE
  have hpoint : ∀ z', ‖E.indicator (fun z' => inner ℝ
      (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F₁ z')) z'‖ ≤
      k₁τ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ‖F₁ z'‖ := by
    intro z'
    by_cases hz' : z' ∈ E
    · have hτz := hτ z'
      have hnorm : z'.1 < z.1 ∧ z.1 ≤ τ₀ + z'.1 := by
        change z'.1 < z.1 ∧ z.1 ≤ τ₀ + z'.1 at hz'
        exact hz'
      have hcond : 0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀ :=
        (krPropLpLagWindowIff z.1 z'.1 τ₀).mpr hnorm
      rw [Set.indicator_of_mem hz', hτz]
      simpa [hcond, Real.norm_eq_abs] using abs_real_inner_le_norm
        (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F₁ z')
    · have hcond : ¬ (0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀) := by
        change ¬ (z'.1 < z.1 ∧ z.1 ≤ τ₀ + z'.1) at hz'
        intro h
        exact hz' ((krPropLpLagWindowIff z.1 z'.1 τ₀).mp h)
      have hτz := hτ z'
      rw [Set.indicator_of_notMem hz']
      have hnotnorm : ¬ (z'.1 < z.1 ∧ z.1 ≤ τ₀ + z'.1) := by
        simpa [E] using hz'
      have hkzero : k₁τ
          (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) = 0 := by
        simpa [hnotnorm] using hτz
      rw [hkzero]
      simp
  calc
    |∫ z', (if 0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀ then
        inner ℝ (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F₁ z') else 0)
        ∂volume| =
      |∫ z', E.indicator (fun z' => inner ℝ
          (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F₁ z')) z' ∂volume| := by
          rw [htruncEq]
    _ ≤ ∫ z', ‖E.indicator (fun z' => inner ℝ
          (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F₁ z')) z'‖ ∂volume := by
          simpa only [Real.norm_eq_abs] using
            (norm_integral_le_integral_norm
              (fun z' => E.indicator (fun z' => inner ℝ
                (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F₁ z')) z'))
    _ ≤ ∫ z', k₁τ
        (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ‖F₁ z'‖ ∂volume := by
          apply integral_mono_ae hItrunc.norm hInt
          exact Filter.Eventually.of_forall hpoint
    _ = ∫ z', k₁τ
        (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ‖F₁ z'‖ ∂volume := rfl

private theorem krPropLpScalarConvolutionBound {d : ℕ} (τ₀ : ℝ)
    (z : ℝ × GKEK.Phase d) (F₂ G : ℝ × GKEK.Phase d → ℝ)
    (Gτ : ℝ × GKEK.Phase d → ℝ)
    (hI : Integrable (fun z' => G
      (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * F₂ z') volume)
    (hInt : Integrable (fun z' => Gτ
      (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * |F₂ z'|) volume)
    (hτ : ∀ z', Gτ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) =
      if 0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀ then
        |G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)| else 0) :
    |∫ z', (if 0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀ then
      G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * F₂ z' else 0)
        ∂volume| ≤ ∫ z', Gτ
          (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * |F₂ z'| ∂volume := by
  let E : Set (ℝ × GKEK.Phase d) :=
    {z' | z'.1 < z.1} ∩ {z' | z.1 ≤ τ₀ + z'.1}
  have hE : MeasurableSet E := by
    dsimp [E]
    exact (measurableSet_lt continuous_fst.measurable measurable_const).inter
      (measurableSet_le measurable_const (measurable_const.add continuous_fst.measurable))
  have htruncEq : (fun z' => if 0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀ then
      G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * F₂ z' else 0) =
      E.indicator (fun z' =>
        G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * F₂ z') := by
    funext z'
    by_cases hcond : 0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀
    · have hz'E : z' ∈ E := by
        change z'.1 < z.1 ∧ z.1 ≤ τ₀ + z'.1
        exact (krPropLpLagWindowIff z.1 z'.1 τ₀).mp hcond
      rw [Set.indicator_of_mem hz'E]
      simp [hcond]
    · have hz'E : z' ∉ E := by
        change ¬ (z'.1 < z.1 ∧ z.1 ≤ τ₀ + z'.1)
        intro h
        exact hcond ((krPropLpLagWindowIff z.1 z'.1 τ₀).mpr h)
      have hleft : (if 0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀ then
          G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * F₂ z' else 0) = 0 :=
        ite_eq_right hcond
      rw [hleft, Set.indicator_of_notMem hz'E]
  have hItrunc : Integrable (fun z' => E.indicator (fun z' =>
      G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * F₂ z') z') volume :=
    hI.indicator hE
  have hpoint : ∀ z', ‖E.indicator (fun z' =>
      G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * F₂ z') z'‖ ≤
      Gτ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * |F₂ z'| := by
    intro z'
    by_cases hz' : z' ∈ E
    · have hτz := hτ z'
      have hnorm : z'.1 < z.1 ∧ z.1 ≤ τ₀ + z'.1 := by
        change z'.1 < z.1 ∧ z.1 ≤ τ₀ + z'.1 at hz'
        exact hz'
      have hcond : 0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀ :=
        (krPropLpLagWindowIff z.1 z'.1 τ₀).mpr hnorm
      rw [Set.indicator_of_mem hz', hτz]
      simp [hcond]
    · have hcond : ¬ (0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀) := by
        change ¬ (z'.1 < z.1 ∧ z.1 ≤ τ₀ + z'.1) at hz'
        intro h
        exact hz' ((krPropLpLagWindowIff z.1 z'.1 τ₀).mp h)
      have hτz := hτ z'
      rw [Set.indicator_of_notMem hz']
      have hnotnorm : ¬ (z'.1 < z.1 ∧ z.1 ≤ τ₀ + z'.1) := by
        simpa [E] using hz'
      have hGzero : Gτ
          (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) = 0 := by
        simpa [hnotnorm] using hτz
      rw [hGzero]
      simp
  calc
    |∫ z', (if 0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀ then
        G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * F₂ z' else 0) ∂volume| =
      |∫ z', E.indicator (fun z' =>
        G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * F₂ z') z' ∂volume| := by
          rw [htruncEq]
    _ ≤ ∫ z', ‖E.indicator (fun z' =>
          G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * F₂ z') z'‖ ∂volume := by
          simpa only [Real.norm_eq_abs] using
            (norm_integral_le_integral_norm
              (fun z' => E.indicator (fun z' =>
                G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * F₂ z') z'))
    _ ≤ ∫ z', Gτ
        (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * |F₂ z'| ∂volume := by
          apply integral_mono_ae hItrunc.norm hInt
          exact Filter.Eventually.of_forall hpoint
    _ = ∫ z', Gτ
        (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * |F₂ z'| ∂volume := rfl

/-! The one-dimensional power estimate turns the kernel's threshold bound into the
uniform reciprocal-gap bound needed by Young's inequality. -/

/-- The whole-space gain of integrability, statement; proof follows. -/
theorem wholeSpaceGainOfIntegrability {d : ℕ} (hd : 0 < d) :
    ∀ τ₀ : ℝ, 1 ≤ τ₀ → ∃ C : ℝ, 0 < C ∧
      ∀ (f : ℝ × GKEK.Phase d → ℝ) (F₁ : ℝ × GKEK.Phase d → GKEK.Pos d)
        (F₂ : ℝ × GKEK.Phase d → ℝ) (m : Measure (ℝ × GKEK.Phase d)) [IsFiniteMeasure m],
        Integrable f → Integrable F₁ → Integrable F₂ → MemLp F₁ 2 volume →
        MemLp F₂ 2 volume → HasCompactSupport f → HasCompactSupport F₁ →
        HasCompactSupport F₂ → IsCompact m.support →
        (∀ z ∈ Function.support F₁, -τ₀ < z.1 ∧ z.1 ≤ 0) →
        (∀ z ∈ Function.support F₂, -τ₀ < z.1 ∧ z.1 ≤ 0) →
        (∀ z ∈ m.support, -τ₀ < z.1 ∧ z.1 ≤ 0) →
        (∀ᵐ z ∂volume, 0 ≤ f z) →
        (∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ →
          ∫ z, f z * (-GKEK.kineticTransport φ z - GKEK.lapP φ z) ∂volume =
            -∫ z, inner ℝ (F₁ z) (GKEK.gradP φ z) ∂volume +
              ∫ z, F₂ z * φ z ∂volume - ∫ z, φ z ∂m) →
        ∀ p : ℝ, 2 ≤ p → p < 2 + 1 / (d : ℝ) →
          eLpNorm f (ENNReal.ofReal p)
            (volume.restrict {z : ℝ × GKEK.Phase d | z.1 ≤ 0}) ≤
            ENNReal.ofReal (C * (2 + 1 / (d : ℝ) - p)⁻¹) *
              (eLpNorm F₁ 2 volume + eLpNorm F₂ 2 volume) := by
  intro τ₀ hτ₀
  obtain ⟨C₀, hC₀, hC₀bound⟩ := truncatedKernelThreshold hd τ₀ hτ₀
  let C : ℝ := max 1 C₀
  have hC : 0 < C := by
    dsimp [C]
    exact lt_of_lt_of_le zero_lt_one (le_max_left 1 C₀)
  refine ⟨C, hC, ?_⟩
  intro f F₁ F₂ m instKrPropLpFiniteMeasure hf hF₁ hF₂ hF₁mem hF₂mem
    hcf hcF₁ hcF₂ hcm hτF₁ hτF₂ hτm
    hfnn heq p hp hpgap
  let q : ℝ := (1 / 2 + 1 / p)⁻¹
  let G : ℝ × GKEK.Phase d → ℝ := fun z => retardedKernel z.1 z.2
  let k₁ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    z.1 • GKEK.gradQ G z + GKEK.gradP G z
  let Gτ : ℝ × GKEK.Phase d → ℝ := fun z =>
    if 0 < z.1 ∧ z.1 ≤ τ₀ then |G z| else 0
  let k₁τ : ℝ × GKEK.Phase d → ℝ := fun z =>
    if 0 < z.1 ∧ z.1 ≤ τ₀ then ‖k₁ z‖ else 0
  let u₁ : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∫ z', inner ℝ (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z))
      (F₁ z') ∂volume
  let u₂ : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∫ z', G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * F₂ z' ∂volume
  let uₘ : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∫ z', G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂m
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have hq0 : 0 < q := by
    dsimp [q]
    positivity
  have hqrecip : 1 / q = 1 / 2 + 1 / p := by
    dsimp [q]
    field_simp [hp0.ne']
  have hq1 : 1 ≤ q := by
    apply (one_div_le_one_div hq0 zero_lt_one).mp
    have hpInv : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp
    rw [hqrecip]
    linarith
  have hqrel : 1 + 1 / p = 1 / q + 1 / 2 := by linarith [hqrecip]
  have hgap : 0 < 2 + 1 / (d : ℝ) - p := by linarith
  have hdNat : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hd)
  have hdReal : 1 ≤ (d : ℝ) := by exact_mod_cast hdNat
  have hdinv : 1 / (d : ℝ) ≤ 1 := by
    simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hdReal
  have hgap1 : 2 + 1 / (d : ℝ) - p ≤ 1 := by linarith
  have hF₁norm : MemLp (fun z => ‖F₁ z‖) 2 volume := hF₁mem.norm
  have hF₂abs : MemLp (fun z => |F₂ z|) 2 volume := by
    simpa only [Real.norm_eq_abs] using hF₂mem.norm
  rcases hC₀bound p hp hpgap with ⟨hGτmem, hk₁τmem, hGτpow, hk₁τpow⟩
  have hInvGap : 1 ≤ (2 + 1 / (d : ℝ) - p)⁻¹ := by
    simpa using one_div_le_one_div_of_le hgap hgap1
  have hGτpowGap : (eLpNorm Gτ (ENNReal.ofReal q) volume).toReal ^ q ≤
      C₀ / (2 + 1 / (d : ℝ) - p) := by
    calc
      _ ≤ C₀ := hGτpow
      _ = C₀ * 1 := by ring
      _ ≤ C₀ * (2 + 1 / (d : ℝ) - p)⁻¹ :=
        mul_le_mul_of_nonneg_left hInvGap hC₀.le
      _ = C₀ / (2 + 1 / (d : ℝ) - p) := by simp [div_eq_mul_inv]
  have hGτbound : eLpNorm Gτ (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (C * (2 + 1 / (d : ℝ) - p)⁻¹) := by
    have h := krPropLpTruncatedKernel_bound hGτmem hq1 hgap hgap1 hGτpowGap
    change eLpNorm Gτ (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (max 1 C₀ * (2 + 1 / (d : ℝ) - p)⁻¹)
    simpa only [Gτ, G, q, div_eq_mul_inv] using h
  have hk₁τbound : eLpNorm k₁τ (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (C * (2 + 1 / (d : ℝ) - p)⁻¹) := by
    have h := krPropLpTruncatedKernel_bound hk₁τmem hq1 hgap hgap1 hk₁τpow
    change eLpNorm k₁τ (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (max 1 C₀ * (2 + 1 / (d : ℝ) - p)⁻¹)
    simpa only [k₁τ, k₁, G, q, div_eq_mul_inv] using h
  obtain ⟨c₁, hc₁mem, hc₁rep, hc₁young⟩ :=
    kineticYoungInequality p q hp hqrel k₁τ (fun z => ‖F₁ z‖) hk₁τmem hF₁norm
  obtain ⟨c₂, hc₂mem, hc₂rep, hc₂young⟩ :=
    kineticYoungInequality p q hp hqrel Gτ (fun z => |F₂ z|) hGτmem hF₂abs
  have hF₁normEq : eLpNorm (fun z => ‖F₁ z‖) 2 volume = eLpNorm F₁ 2 volume :=
    eLpNorm_norm F₁ hF₁mem.aestronglyMeasurable
  have hF₂absEq : eLpNorm (fun z => |F₂ z|) 2 volume = eLpNorm F₂ 2 volume := by
    simpa only [Real.norm_eq_abs] using eLpNorm_norm F₂ hF₂mem.aestronglyMeasurable
  have hc₁bound : eLpNorm c₁ (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (C * (2 + 1 / (d : ℝ) - p)⁻¹) * eLpNorm F₁ 2 volume := by
    calc
      eLpNorm c₁ (ENNReal.ofReal p) volume ≤
          eLpNorm k₁τ (ENNReal.ofReal q) volume *
            eLpNorm (fun z => ‖F₁ z‖) 2 volume := hc₁young
      _ ≤ ENNReal.ofReal (C * (2 + 1 / (d : ℝ) - p)⁻¹) *
          eLpNorm (fun z => ‖F₁ z‖) 2 volume :=
            mul_le_mul_of_nonneg_right hk₁τbound (by positivity)
      _ = ENNReal.ofReal (C * (2 + 1 / (d : ℝ) - p)⁻¹) *
          eLpNorm F₁ 2 volume := by rw [hF₁normEq]
  have hc₂bound : eLpNorm c₂ (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (C * (2 + 1 / (d : ℝ) - p)⁻¹) * eLpNorm F₂ 2 volume := by
    calc
      eLpNorm c₂ (ENNReal.ofReal p) volume ≤
          eLpNorm Gτ (ENNReal.ofReal q) volume *
            eLpNorm (fun z => |F₂ z|) 2 volume := hc₂young
      _ ≤ ENNReal.ofReal (C * (2 + 1 / (d : ℝ) - p)⁻¹) *
          eLpNorm (fun z => |F₂ z|) 2 volume :=
            mul_le_mul_of_nonneg_right hGτbound (by positivity)
      _ = ENNReal.ofReal (C * (2 + 1 / (d : ℝ) - p)⁻¹) *
          eLpNorm F₂ 2 volume := by rw [hF₂absEq]
  have hτF₁' : ∀ z ∈ Function.support F₁, -τ₀ ≤ z.1 := by
    intro z hz
    exact le_of_lt (hτF₁ z hz).1
  have hτF₂' : ∀ z ∈ Function.support F₂, -τ₀ ≤ z.1 := by
    intro z hz
    exact le_of_lt (hτF₂ z hz).1
  have hτm' : ∀ z ∈ m.support, -τ₀ ≤ z.1 := by
    intro z hz
    exact le_of_lt (hτm z hz).1
  have hrep := representationLemmaWithHorizon f F₁ F₂ m hf hF₁ hF₂
    hcf hcF₁ hcF₂ hcm heq
  have hrepFormulaPast : ∀ᵐ z ∂(volume.restrict {z : ℝ × GKEK.Phase d | z.1 ≤ 0}),
      ∃ hI₁ : Integrable (fun z' => inner ℝ
        (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F₁ z')) volume,
      ∃ hI₂ : Integrable (fun z' =>
        G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * F₂ z') volume,
      ∃ hIₘ : Integrable (fun z' =>
        G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) m,
      f z = u₁ z + u₂ z - uₘ z := by
    simpa [G, k₁, u₁, u₂, uₘ] using
      (ae_restrict_of_ae hrep.2.1 :
        ∀ᵐ z ∂(volume.restrict {z : ℝ × GKEK.Phase d | z.1 ≤ 0}), _)
  have hrepPast := hrep.2.2 τ₀ (by linarith) hτF₁' hτF₂' hτm'
  have hfnnPast : ∀ᵐ z ∂(volume.restrict {z : ℝ × GKEK.Phase d | z.1 ≤ 0}), 0 ≤ f z :=
    ae_restrict_of_ae hfnn
  have hfinalDom : ∀ᵐ z ∂(volume.restrict {z : ℝ × GKEK.Phase d | z.1 ≤ 0}),
      ‖f z‖ ≤ c₁ z + c₂ z := by
    filter_upwards [hrepFormulaPast, hrepPast, ae_restrict_of_ae hc₁rep,
      ae_restrict_of_ae hc₂rep, hfnnPast] with z hformula hpast hc₁ae hc₂ae hfnnZ
    rcases hformula with ⟨_hI₁, _hI₂, _hIₘ, hfeq⟩
    rcases hpast with ⟨hztime, hI₁, hI₂, hIₘ, hu₁eq, hu₂eq, huₘeq⟩
    rcases hc₁ae with ⟨hconvI₁, hc₁eq⟩
    rcases hc₂ae with ⟨hconvI₂, hc₂eq⟩
    have hτ₁ : ∀ z', k₁τ
        (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) =
        if 0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀ then
          ‖k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)‖ else 0 := by
      intro z'
      simp [k₁τ, krPropLpLagTime]
    have hτ₂ : ∀ z', Gτ
        (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) =
        if 0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀ then
          |G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)| else 0 := by
      intro z'
      simp [Gτ, krPropLpLagTime]
    have hbound₁ := krPropLpVectorConvolutionBound τ₀ z F₁ k₁ k₁τ
      hI₁ hconvI₁ hτ₁
    have hbound₂ := krPropLpScalarConvolutionBound τ₀ z F₂ G Gτ
      hI₂ hconvI₂ hτ₂
    have hu₁bound : |u₁ z| ≤ c₁ z := by
      calc
        |u₁ z| = |∫ z', (if 0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀ then
            inner ℝ (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z))
              (F₁ z') else 0) ∂volume| := by
                simpa [u₁, k₁, G] using congrArg abs hu₁eq
        _ ≤ ∫ z', k₁τ
            (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ‖F₁ z'‖ ∂volume := hbound₁
        _ = c₁ z := by
          simpa [GKEK.Internal.Regularity.groupConvolution] using hc₁eq.symm
    have hu₂bound : |u₂ z| ≤ c₂ z := by
      calc
        |u₂ z| = |∫ z', (if 0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀ then
            G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * F₂ z' else 0)
              ∂volume| := by simpa [u₂] using congrArg abs hu₂eq
        _ ≤ ∫ z', Gτ
            (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * |F₂ z'| ∂volume := hbound₂
        _ = c₂ z := by
          simpa [GKEK.Internal.Regularity.groupConvolution] using hc₂eq.symm
    have humNonneg : 0 ≤ uₘ z := by
      have humEq : uₘ z = ∫ z', (if 0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀ then
          G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) else 0) ∂m := by
        simpa [uₘ, G] using huₘeq
      rw [humEq]
      exact integral_nonneg (fun z' => krPropLpRetardedKernel_nonneg_set τ₀ z z')
    have hc₁nonneg : 0 ≤ c₁ z := le_trans (abs_nonneg _) hu₁bound
    have hc₂nonneg : 0 ≤ c₂ z := le_trans (abs_nonneg _) hu₂bound
    have hsumNonneg : 0 ≤ c₁ z + c₂ z := add_nonneg hc₁nonneg hc₂nonneg
    have hu₁upper : u₁ z ≤ c₁ z := (le_abs_self _).trans hu₁bound
    have hu₂upper : u₂ z ≤ c₂ z := (le_abs_self _).trans hu₂bound
    have hfupper : f z ≤ c₁ z + c₂ z := by
      rw [hfeq]
      linarith
    simpa only [Real.norm_eq_abs, abs_of_nonneg hfnnZ] using hfupper
  have hpENN : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    have hp1 : (1 : ℝ) ≤ p := by linarith
    simpa using ENNReal.ofReal_le_ofReal hp1
  calc
    eLpNorm f (ENNReal.ofReal p)
        (volume.restrict {z : ℝ × GKEK.Phase d | z.1 ≤ 0}) ≤
      eLpNorm (fun z => c₁ z + c₂ z) (ENNReal.ofReal p)
        (volume.restrict {z : ℝ × GKEK.Phase d | z.1 ≤ 0}) :=
          eLpNorm_mono_ae_real (hf.aestronglyMeasurable.restrict) hfinalDom
    _ ≤ eLpNorm c₁ (ENNReal.ofReal p)
          (volume.restrict {z : ℝ × GKEK.Phase d | z.1 ≤ 0}) +
        eLpNorm c₂ (ENNReal.ofReal p)
          (volume.restrict {z : ℝ × GKEK.Phase d | z.1 ≤ 0}) := eLpNorm_add_le hpENN
    _ ≤ eLpNorm c₁ (ENNReal.ofReal p) volume + eLpNorm c₂ (ENNReal.ofReal p) volume :=
      add_le_add (eLpNorm_restrict_le c₁ _ volume _) (eLpNorm_restrict_le c₂ _ volume _)
    _ ≤ ENNReal.ofReal (C * (2 + 1 / (d : ℝ) - p)⁻¹) * eLpNorm F₁ 2 volume +
        ENNReal.ofReal (C * (2 + 1 / (d : ℝ) - p)⁻¹) * eLpNorm F₂ 2 volume :=
          add_le_add hc₁bound hc₂bound
    _ = ENNReal.ofReal (C * (2 + 1 / (d : ℝ) - p)⁻¹) *
        (eLpNorm F₁ 2 volume + eLpNorm F₂ 2 volume) := by rw [mul_add]

end GKEK.Internal.Regularity

end

