/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.DiffProfiles
public import GeometricKineticEK.Helper.Examples.Quadratic.EncDiffusiveProfileSlices
public import GeometricKineticEK.Helper.Diffusive.CgEqFixedComparison

/-!
# Independence of diffusive Laplace profiles
-/

@[expose] public section

open MeasureTheory Filter Topology Set Asymptotics

namespace GKEK.Internal.Examples.Quadratic

private theorem laplace_profile_diff_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
    [BorelSpace E] [OpensMeasurableSpace E]
    [IsFiniteMeasureOnCompacts (volume : Measure E)]
    (K : Set E) (hKopen : IsOpen K)
    (hKbounded : Bornology.IsBounded K)
    (f f' F R : E → ℝ)
    (hFnonneg : ∀ x, 0 ≤ F x) (hfnonneg : ∀ x, 0 ≤ f x)
    (hf'nonneg : ∀ x, 0 ≤ f' x)
    (hFcont : Continuous F) (hfcont : Continuous f) (hf'cont : Continuous f')
    (hFaddR : ∀ x, F x + R x = f x) (hFsubR : ∀ x, F x - R x = f' x)
    (ε : ℝ) (hε : 0 < ε) :
    |(∫ x in K, Real.exp (-f x / ε)) - (∫ x in K, Real.exp (-F x / ε))| ≤
        (∫ x in K, |Real.exp (-R x / ε) - 1| *
          Real.exp (-F x / ε)) ∧
      |(∫ x in K, Real.exp (-f' x / ε)) - (∫ x in K, Real.exp (-F x / ε))| ≤
        (∫ x in K, |Real.exp (-R x / ε) - 1| *
          Real.exp (-F x / ε)) +
          (∫ x in K,
            (Real.exp (-R x / ε) + (Real.exp (-R x / ε))⁻¹ - 2) *
                Real.exp (-F x / ε)) := by
  let B : E → ℝ := fun x => Real.exp (-F x / ε)
  let θ : E → ℝ := fun x => Real.exp (-R x / ε)
  let D : E → ℝ := fun x => (θ x - 1) * B x
  let Eterm : E → ℝ := fun x => (θ x + (θ x)⁻¹ - 2) * B x
  let J : E → ℝ := fun x => (θ x)⁻¹ * B x
  have hLaplaceInt (v : E → ℝ)
      (hvcont : Continuous v) (hvnonneg : ∀ x, 0 ≤ v x) :
      IntegrableOn (fun x => Real.exp (-v x / ε)) K volume := by
    apply Measure.integrableOn_of_bounded (μ := volume) (s := K)
      hKbounded.measure_lt_top.ne
    · exact (Real.continuous_exp.comp (hvcont.neg.div_const ε)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hKopen.measurableSet] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      apply Real.exp_le_one_iff.mpr
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hvnonneg x)) hε.le
  have hFint := hLaplaceInt F hFcont hFnonneg
  have hfint := hLaplaceInt f hfcont hfnonneg
  have hf'int := hLaplaceInt f' hf'cont hf'nonneg
  have hfactor (x : E) : θ x * B x = Real.exp (-f x / ε) := by
    dsimp [θ, B]
    rw [← Real.exp_add]
    congr 1
    rw [← hFaddR x]
    field_simp [ne_of_gt hε]
    ring
  have hinv (x : E) :
      (θ x)⁻¹ = Real.exp (R x / ε) := by
    dsimp [θ]
    calc
      (Real.exp (-R x / ε))⁻¹ = Real.exp (-(-R x / ε)) := (Real.exp_neg _).symm
      _ = Real.exp (R x / ε) := by congr 1; ring
  have hfactor' (x : E) : J x = Real.exp (-f' x / ε) := by
    dsimp [J, B]
    rw [hinv, ← Real.exp_add]
    congr 1
    rw [← hFsubR x]
    field_simp [ne_of_gt hε]
    ring
  have hθB : IntegrableOn (fun x => θ x * B x) K volume := by
    have heq : (fun x => θ x * B x) = fun x => Real.exp (-f x / ε) := funext hfactor
    rw [heq]
    exact hfint
  have hJB : IntegrableOn J K volume := by
    have heq : J = fun x => Real.exp (-f' x / ε) := funext hfactor'
    rw [heq]
    exact hf'int
  have hDraw : IntegrableOn (fun x => θ x * B x - B x) K volume := hθB.sub hFint
  have hD : IntegrableOn D K volume := by
    apply hDraw.congr
    filter_upwards with x
    dsimp [D]
    ring
  have hEraw : IntegrableOn (fun x => θ x * B x + J x - 2 * B x) K volume :=
    (hθB.add hJB).sub (hFint.const_mul 2)
  have hE : IntegrableOn Eterm K volume := by
    apply hEraw.congr
    filter_upwards with x
    dsimp [Eterm, J]
    rw [hinv]
    ring
  have hDabs : IntegrableOn (fun x => |D x|) K volume := hD.abs
  have hDabsEq : (fun x => |D x|) =ᵐ[volume.restrict K]
      fun x => |θ x - 1| * B x := by
    filter_upwards with x
    dsimp [D]
    rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
  have hEnonneg : ∀ x, 0 ≤ Eterm x := by
    intro x
    have h₁ := Real.add_one_le_exp (-R x / ε)
    have h₂ := Real.add_one_le_exp (R x / ε)
    have hcoeff : 0 ≤ θ x + (θ x)⁻¹ - 2 := by
      rw [hinv]
      dsimp [θ]
      calc
        0 ≤ (Real.exp (-R x / ε) - (-R x / ε + 1)) +
            (Real.exp (R x / ε) - (R x / ε + 1)) :=
          add_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
        _ = Real.exp (-R x / ε) + Real.exp (R x / ε) - 2 := by ring
    exact mul_nonneg hcoeff (Real.exp_nonneg _)
  have hEabsEq : (fun x => |Eterm x|) =ᵐ[volume.restrict K] fun x => Eterm x := by
    filter_upwards with x
    exact abs_of_nonneg (hEnonneg x)
  have hZfEq : (∫ x in K, Real.exp (-f x / ε)) = ∫ x in K, θ x * B x := by
    apply integral_congr_ae
    filter_upwards with x
    exact (hfactor x).symm
  have hZf'Eq : (∫ x in K, Real.exp (-f' x / ε)) = ∫ x in K, J x := by
    apply integral_congr_ae
    filter_upwards with x
    exact (hfactor' x).symm
  have hSigned : (∫ x in K, D x) =
      (∫ x in K, θ x * B x) - (∫ x in K, B x) := by
    calc
      (∫ x in K, D x) = ∫ x in K, (θ x * B x - B x) := by
        apply integral_congr_ae
        filter_upwards with x
        dsimp [D]
        ring
      _ = (∫ x in K, θ x * B x) - (∫ x in K, B x) := integral_sub hθB hFint
  have hDabsInt : (∫ x in K, |D x|) = ∫ x in K, |θ x - 1| * B x := by
    apply integral_congr_ae
    exact hDabsEq
  have hPlusBound :
      |(∫ x in K, Real.exp (-f x / ε)) - (∫ x in K, B x)| ≤
        (∫ x in K, |θ x - 1| * B x) := by
    rw [hZfEq, ← hSigned]
    calc
      |∫ x in K, D x| ≤ ∫ x in K, |D x| := abs_integral_le_integral_abs
      _ = ∫ x in K, |θ x - 1| * B x := hDabsInt
  have hEint_nonneg : 0 ≤ ∫ x in K, Eterm x := integral_nonneg (fun x => hEnonneg x)
  have hEabsInt : (∫ x in K, |Eterm x|) = ∫ x in K, Eterm x := by
    apply integral_congr_ae
    exact hEabsEq
  have hMinusSigned : (∫ x in K, (J x - B x)) =
      (∫ x in K, Eterm x) - (∫ x in K, D x) := by
    calc
      (∫ x in K, (J x - B x)) =
          ∫ x in K, (θ x * B x + J x - 2 * B x - D x) := by
        apply integral_congr_ae
        filter_upwards with x
        dsimp [D]
        ring
      _ = (∫ x in K, Eterm x) - (∫ x in K, D x) := by
        rw [← integral_sub hE hD]
        apply integral_congr_ae
        filter_upwards with x
        dsimp [Eterm, D, J]
        ring
  have hDabsIntegral : |∫ x in K, D x| ≤ ∫ x in K, |θ x - 1| * B x := by
    calc
      |∫ x in K, D x| ≤ ∫ x in K, |D x| := abs_integral_le_integral_abs
      _ = ∫ x in K, |θ x - 1| * B x := hDabsInt
  have hMinusBound :
      |(∫ x in K, Real.exp (-f' x / ε)) - (∫ x in K, B x)| ≤
        (∫ x in K, |θ x - 1| * B x) + (∫ x in K, Eterm x) := by
    calc
      |(∫ x in K, Real.exp (-f' x / ε)) - (∫ x in K, B x)| =
          |(∫ x in K, Eterm x) - (∫ x in K, D x)| := by
        congr 1
        calc
          (∫ x in K, Real.exp (-f' x / ε)) - (∫ x in K, B x) =
              (∫ x in K, J x) - (∫ x in K, B x) := by rw [hZf'Eq]
          _ = ∫ x in K, (J x - B x) := (integral_sub hJB hFint).symm
          _ = (∫ x in K, Eterm x) - (∫ x in K, D x) := hMinusSigned
      _ ≤
          |∫ x in K, Eterm x| + |∫ x in K, D x| := abs_sub _ _
      _ ≤ (∫ x in K, Eterm x) + ∫ x in K, |θ x - 1| * B x := by
        rw [abs_of_nonneg hEint_nonneg]
        exact add_le_add (le_of_eq rfl) hDabsIntegral
      _ = (∫ x in K, |θ x - 1| * B x) + (∫ x in K, Eterm x) := by ring
  constructor
  · simpa [B, θ] using hPlusBound
  · simpa [B, θ, Eterm] using hMinusBound

private theorem modulus_bound_at_zero (ω : ℝ → ℝ) (hω0 : ω 0 = 0)
    (hωlim : Tendsto (fun t => ω t / t) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (c : ℝ) (hc : 0 < c) :
    ∃ η > 0, ∀ t, 0 ≤ t → t < η → ω t ≤ c * t := by
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ω t / t < c :=
    hωlim.eventually (Iio_mem_nhds hc)
  obtain ⟨η, hη, hηsub⟩ :=
    (mem_nhdsGT_iff_exists_Ioo_subset' (a := (0 : ℝ)) (u' := 1)
      (s := {t | ω t / t < c}) (by norm_num)).mp hev
  refine ⟨η, hη, ?_⟩
  intro t ht0 htη
  by_cases htz : t = 0
  · simp [htz, hω0]
  · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htz)
    have hratio : ω t / t < c := hηsub ⟨htpos, htη⟩
    exact (div_lt_iff₀ htpos).mp hratio |>.le

private theorem laplace_profile_compare {N : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin N)))
    (hKopen : IsOpen K) (hKbounded : Bornology.IsBounded K)
    (hKconvex : Convex ℝ K) (hKzero : (0 : EuclideanSpace ℝ (Fin N)) ∈ K)
    (f f' : EuclideanSpace ℝ (Fin N) → ℝ)
    (hfconvex : ConvexOn ℝ univ f) (hf'convex : ConvexOn ℝ univ f')
    (hfnonneg : ∀ x, 0 ≤ f x) (hf'nonneg : ∀ x, 0 ≤ f' x)
    (hfzero : f 0 = 0) (hf'zero : f' 0 = 0)
    (hRbound : ∀ x ∈ K,
      |(1 / 2 : ℝ) * (f x - f' x)| ≤ ((1 / 2 : ℝ) * (f x + f' x)) / 8)
    (hRsmall : ∀ δ, 0 < δ → ∃ tδ, 0 < tδ ∧ ∀ x ∈ K,
      ((1 / 2 : ℝ) * (f x + f' x)) ≤ tδ →
        |(1 / 2 : ℝ) * (f x - f' x)| ≤ δ * ((1 / 2 : ℝ) * (f x + f' x))) :
    (fun ε : ℝ => ∫ x in K, Real.exp (-f x / ε)) ~[𝓝[>] (0 : ℝ)]
      (fun ε => ∫ x in K, Real.exp (-f' x / ε)) := by
  let F : EuclideanSpace ℝ (Fin N) → ℝ := fun x => (1 / 2 : ℝ) * (f x + f' x)
  let R : EuclideanSpace ℝ (Fin N) → ℝ := fun x => (1 / 2 : ℝ) * (f x - f' x)
  let θ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun ε x => Real.exp (-R x / ε)
  let Z : ℝ → ℝ := fun ε => ∫ x in K, Real.exp (-F x / ε)
  let A : ℝ → ℝ := fun ε =>
    ∫ x in K, |θ ε x - 1| * Real.exp (-F x / ε)
  let C : ℝ → ℝ := fun ε =>
    ∫ x in K, (θ ε x + (θ ε x)⁻¹ - 2) * Real.exp (-F x / ε)
  have hFconvex : ConvexOn ℝ univ F := by
    change ConvexOn ℝ univ (fun x => (1 / 2 : ℝ) • (f x + f' x))
    exact (hfconvex.add hf'convex).smul (by norm_num)
  have hFnonneg : ∀ x, 0 ≤ F x := by
    intro x
    dsimp [F]
    positivity [hfnonneg x, hf'nonneg x]
  have hFzero : F 0 = 0 := by simp [F, hfzero, hf'zero]
  have hfcont : Continuous f :=
    continuousOn_univ.mp (hfconvex.continuousOn isOpen_univ)
  have hf'cont : Continuous f' :=
    continuousOn_univ.mp (hf'convex.continuousOn isOpen_univ)
  have hRcont : Continuous R := by
    exact continuous_const.mul (hfcont.sub hf'cont)
  have hFcont : Continuous F := by
    exact continuous_const.mul (hfcont.add hf'cont)
  have hcomp := GKEK.Internal.Diffusive.fixedComparison_limit
    K univ hKopen hKbounded hKconvex hKzero isOpen_univ
    (by intro x hx; trivial) convex_univ F hFconvex
    (by intro x hx; exact hFnonneg x) hFzero R
    hRcont.aestronglyMeasurable hRbound hRsmall
  have hZpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < Z ε := by
    simpa [Z, F] using hcomp.1
  have hcomparison : Tendsto (fun ε => A ε / Z ε + C ε / Z ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [A, C, Z, θ, F, R] using hcomp.2
  have hA_nonneg : ∀ ε, 0 ≤ A ε := by
    intro ε
    apply integral_nonneg
    intro x
    exact mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)
  have hC_nonneg : ∀ ε, 0 ≤ C ε := by
    intro ε
    apply integral_nonneg
    intro x
    have h₁ := Real.add_one_le_exp (-R x / ε)
    have h₂ := Real.add_one_le_exp (R x / ε)
    have hcoeff : 0 ≤ θ ε x + (θ ε x)⁻¹ - 2 := by
      have hinv : (θ ε x)⁻¹ = Real.exp (R x / ε) := by
        dsimp [θ]
        calc
          (Real.exp (-R x / ε))⁻¹ = Real.exp (-(-R x / ε)) := (Real.exp_neg _).symm
          _ = Real.exp (R x / ε) := by congr 1; ring
      rw [hinv]
      dsimp [θ]
      calc
        0 ≤ (Real.exp (-R x / ε) - (-R x / ε + 1)) +
            (Real.exp (R x / ε) - (R x / ε + 1)) :=
          add_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
        _ = Real.exp (-R x / ε) + Real.exp (R x / ε) - 2 := by ring
    exact mul_nonneg hcoeff (Real.exp_nonneg _)
  have hAover : Tendsto (fun ε => A ε / Z ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomparison
    · filter_upwards [hZpos] with ε hε
      exact div_nonneg (hA_nonneg ε) hε.le
    · filter_upwards [hZpos] with ε hε
      have hnonneg : 0 ≤ C ε / Z ε := div_nonneg (hC_nonneg ε) hε.le
      exact le_add_of_nonneg_right hnonneg
  have hAoverNeg : Tendsto (fun ε => -(A ε / Z ε))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hAover.neg
  have hCover : Tendsto (fun ε => C ε / Z ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomparison
    · filter_upwards [hZpos] with ε hε
      exact div_nonneg (hC_nonneg ε) hε.le
    · filter_upwards [hZpos] with ε hε
      have hnonneg : 0 ≤ A ε / Z ε := div_nonneg (hA_nonneg ε) hε.le
      exact le_add_of_nonneg_left hnonneg
  have hErrorNeg : Tendsto (fun ε => -(A ε / Z ε + C ε / Z ε))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hcomparison.neg
  have hPlusRatio : Tendsto
      (fun ε => (∫ x in K, Real.exp (-f x / ε)) / Z ε)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hDiff : Tendsto
        (fun ε => ((∫ x in K, Real.exp (-f x / ε)) - Z ε) / Z ε)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hAoverNeg hAover
      · filter_upwards [hZpos, self_mem_nhdsWithin] with ε hZε hε
        have hbound := laplace_profile_diff_bounds K hKopen hKbounded f f' F R
          hFnonneg hfnonneg hf'nonneg hFcont hfcont hf'cont
          (fun x => by dsimp [F, R]; ring)
          (fun x => by dsimp [F, R]; ring) ε hε
        have habs :
            |((∫ x in K, Real.exp (-f x / ε)) - Z ε) / Z ε| ≤ A ε / Z ε := by
          rw [abs_div, abs_of_pos hZε]
          exact div_le_div_of_nonneg_right hbound.1 hZε.le
        exact (abs_le.mp habs).1
      · filter_upwards [hZpos, self_mem_nhdsWithin] with ε hZε hε
        have hbound := laplace_profile_diff_bounds K hKopen hKbounded f f' F R
          hFnonneg hfnonneg hf'nonneg hFcont hfcont hf'cont
          (fun x => by dsimp [F, R]; ring)
          (fun x => by dsimp [F, R]; ring) ε hε
        have habs :
            |((∫ x in K, Real.exp (-f x / ε)) - Z ε) / Z ε| ≤ A ε / Z ε := by
          rw [abs_div, abs_of_pos hZε]
          exact div_le_div_of_nonneg_right hbound.1 hZε.le
        exact (abs_le.mp habs).2
    have hconst : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
      tendsto_const_nhds
    have hadd : Tendsto
        (fun ε => 1 + ((∫ x in K, Real.exp (-f x / ε)) - Z ε) / Z ε)
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa only [add_zero] using hconst.add hDiff
    have heq :
        (fun ε => (∫ x in K, Real.exp (-f x / ε)) / Z ε) =ᶠ[𝓝[>] (0 : ℝ)]
          fun ε => 1 + ((∫ x in K, Real.exp (-f x / ε)) - Z ε) / Z ε := by
      filter_upwards [hZpos] with ε hZε
      field_simp
      ring
    exact Filter.Tendsto.congr' heq.symm hadd
  have hMinusRatio : Tendsto
      (fun ε => (∫ x in K, Real.exp (-f' x / ε)) / Z ε)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hError : Tendsto (fun ε => A ε / Z ε + C ε / Z ε)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := hcomparison
    have hDiff : Tendsto
        (fun ε => ((∫ x in K, Real.exp (-f' x / ε)) - Z ε) / Z ε)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hErrorNeg hError
      · filter_upwards [hZpos, self_mem_nhdsWithin] with ε hZε hε
        have hbound := laplace_profile_diff_bounds K hKopen hKbounded f f' F R
          hFnonneg hfnonneg hf'nonneg hFcont hfcont hf'cont
          (fun x => by dsimp [F, R]; ring)
          (fun x => by dsimp [F, R]; ring) ε hε
        have habs :
            |((∫ x in K, Real.exp (-f' x / ε)) - Z ε) / Z ε| ≤
              A ε / Z ε + C ε / Z ε := by
          rw [abs_div, abs_of_pos hZε]
          calc
            |(∫ x in K, Real.exp (-f' x / ε)) - Z ε| / Z ε ≤
                (A ε + C ε) / Z ε := div_le_div_of_nonneg_right hbound.2 hZε.le
            _ = A ε / Z ε + C ε / Z ε := by rw [add_div]
        exact (abs_le.mp habs).1
      · filter_upwards [hZpos, self_mem_nhdsWithin] with ε hZε hε
        have hbound := laplace_profile_diff_bounds K hKopen hKbounded f f' F R
          hFnonneg hfnonneg hf'nonneg hFcont hfcont hf'cont
          (fun x => by dsimp [F, R]; ring)
          (fun x => by dsimp [F, R]; ring) ε hε
        have habs :
            |((∫ x in K, Real.exp (-f' x / ε)) - Z ε) / Z ε| ≤
              A ε / Z ε + C ε / Z ε := by
          rw [abs_div, abs_of_pos hZε]
          calc
            |(∫ x in K, Real.exp (-f' x / ε)) - Z ε| / Z ε ≤
                (A ε + C ε) / Z ε := div_le_div_of_nonneg_right hbound.2 hZε.le
            _ = A ε / Z ε + C ε / Z ε := by rw [add_div]
        exact (abs_le.mp habs).2
    have hconst : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
      tendsto_const_nhds
    have hadd : Tendsto
        (fun ε => 1 + ((∫ x in K, Real.exp (-f' x / ε)) - Z ε) / Z ε)
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa only [add_zero] using hconst.add hDiff
    have heq :
        (fun ε => (∫ x in K, Real.exp (-f' x / ε)) / Z ε) =ᶠ[𝓝[>] (0 : ℝ)]
          fun ε => 1 + ((∫ x in K, Real.exp (-f' x / ε)) - Z ε) / Z ε := by
      filter_upwards [hZpos] with ε hZε
      field_simp
      ring
    exact Filter.Tendsto.congr' heq.symm hadd
  have hminusRatioPos : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < (∫ x in K, Real.exp (-f' x / ε)) / Z ε := by
    filter_upwards [hMinusRatio.eventually
      (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))]
      with ε hε
    exact lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hε.1
  have hminusPos : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < ∫ x in K, Real.exp (-f' x / ε) := by
    filter_upwards [hZpos, hminusRatioPos] with ε hZ hratio
    have heq : (∫ x in K, Real.exp (-f' x / ε)) =
        ((∫ x in K, Real.exp (-f' x / ε)) / Z ε) * Z ε := by
      field_simp
    rw [heq]
    exact mul_pos hratio hZ
  have hratioQuot : Tendsto
      (fun ε => ((∫ x in K, Real.exp (-f x / ε)) / Z ε) /
        ((∫ x in K, Real.exp (-f' x / ε)) / Z ε))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    convert hPlusRatio.div hMinusRatio (by norm_num) using 1
    norm_num
  have hratioActual : Tendsto
      (fun ε => (∫ x in K, Real.exp (-f x / ε)) /
        (∫ x in K, Real.exp (-f' x / ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    apply Filter.Tendsto.congr' ?_ hratioQuot
    filter_upwards [hZpos, hminusPos] with ε hZ hminus
    field_simp
  exact Asymptotics.isEquivalent_of_tendsto_one hratioActual

private noncomputable def profileIndependenceFinOneIso :
    EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := {
    toFun := fun x => x 0
    invFun := fun r => EuclideanSpace.single 0 r
    left_inv := by
      intro x
      ext i
      fin_cases i
      simp [EuclideanSpace.single]
    right_inv := by intro r; simp
    map_add' := by intro x y; rfl
    map_smul' := by intro c x; rfl
  }
  norm_map' := by
    intro x
    rw [Real.norm_eq_abs, EuclideanSpace.norm_eq]
    change |x.ofLp 0| = √(∑ i : Fin 1, ‖x.ofLp i‖ ^ 2)
    rw [Fin.sum_univ_one]
    rw [Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
    simp

private theorem laplace_profile_compare_real
    (K : Set ℝ) (hKopen : IsOpen K) (hKbounded : Bornology.IsBounded K)
    (hKconvex : Convex ℝ K) (hKzero : (0 : ℝ) ∈ K)
    (f f' : ℝ → ℝ)
    (hfconvex : ConvexOn ℝ univ f) (hf'convex : ConvexOn ℝ univ f')
    (hfnonneg : ∀ x, 0 ≤ f x) (hf'nonneg : ∀ x, 0 ≤ f' x)
    (hfzero : f 0 = 0) (hf'zero : f' 0 = 0)
    (hRbound : ∀ x ∈ K,
      |(1 / 2 : ℝ) * (f x - f' x)| ≤ ((1 / 2 : ℝ) * (f x + f' x)) / 8)
    (hRsmall : ∀ δ, 0 < δ → ∃ tδ, 0 < tδ ∧ ∀ x ∈ K,
      ((1 / 2 : ℝ) * (f x + f' x)) ≤ tδ →
        |(1 / 2 : ℝ) * (f x - f' x)| ≤ δ * ((1 / 2 : ℝ) * (f x + f' x))) :
    (fun ε : ℝ => ∫ x in K, Real.exp (-f x / ε)) ~[𝓝[>] (0 : ℝ)]
      (fun ε => ∫ x in K, Real.exp (-f' x / ε)) := by
  let E := EuclideanSpace ℝ (Fin 1)
  let iso := profileIndependenceFinOneIso
  let K' : Set E := iso ⁻¹' K
  let fE : E → ℝ := fun x => f (iso x)
  let f'E : E → ℝ := fun x => f' (iso x)
  have hK'open : IsOpen K' := hKopen.preimage iso.continuous
  have hK'bounded : Bornology.IsBounded K' := by
    rcases (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hKbounded with ⟨R, hR⟩
    apply (Metric.isBounded_iff_subset_closedBall (0 : E)).2
    refine ⟨R, ?_⟩
    intro x hx
    have hxR := hR hx
    rw [Metric.mem_closedBall, dist_zero_right] at hxR ⊢
    simpa [iso.norm_map] using hxR
  have hK'convex : Convex ℝ K' := by
    intro x hx y hy a b ha hb hab
    change iso (a • x + b • y) ∈ K
    rw [map_add, map_smul, map_smul]
    exact hKconvex hx hy ha hb hab
  have hK'zero : (0 : E) ∈ K' := by
    change iso 0 ∈ K
    simpa using hKzero
  have hfEconvex : ConvexOn ℝ univ fE := by
    have h := hfconvex.comp_linearMap iso.toLinearMap
    simpa [fE, Function.comp_def] using h
  have hf'Econvex : ConvexOn ℝ univ f'E := by
    have h := hf'convex.comp_linearMap iso.toLinearMap
    simpa [f'E, Function.comp_def] using h
  have hfEnonneg : ∀ x, 0 ≤ fE x := fun x => hfnonneg (iso x)
  have hf'Enonneg : ∀ x, 0 ≤ f'E x := fun x => hf'nonneg (iso x)
  have hfEzero : fE 0 = 0 := by simp [fE, hfzero, map_zero]
  have hf'Ezero : f'E 0 = 0 := by simp [f'E, hf'zero, map_zero]
  have hRboundE : ∀ x ∈ K',
      |(1 / 2 : ℝ) * (fE x - f'E x)| ≤ ((1 / 2 : ℝ) * (fE x + f'E x)) / 8 := by
    intro x hx
    exact hRbound (iso x) hx
  have hRsmallE : ∀ δ, 0 < δ → ∃ tδ, 0 < tδ ∧ ∀ x ∈ K',
      ((1 / 2 : ℝ) * (fE x + f'E x)) ≤ tδ →
        |(1 / 2 : ℝ) * (fE x - f'E x)| ≤ δ * ((1 / 2 : ℝ) * (fE x + f'E x)) := by
    intro δ hδ
    obtain ⟨tδ, htδ, hsmall⟩ := hRsmall δ hδ
    refine ⟨tδ, htδ, ?_⟩
    intro x hx hF
    exact hsmall (iso x) hx hF
  have hEuclidean := laplace_profile_compare (N := 1) K' hK'open hK'bounded
    hK'convex hK'zero fE f'E hfEconvex hf'Econvex hfEnonneg hf'Enonneg
    hfEzero hf'Ezero hRboundE hRsmallE
  have hmap (v : ℝ → ℝ) (ε : ℝ) :
      (∫ x in K', Real.exp (-v (iso x) / ε)) =
        ∫ s in K, Real.exp (-v s / ε) := by
    let hmp := iso.measurePreserving.restrict_preimage hKopen.measurableSet
    have hmap := hmp.integral_comp iso.toHomeomorph.measurableEmbedding
      (fun s : ℝ => Real.exp (-v s / ε))
    simpa [K'] using hmap
  have hleft : (fun ε : ℝ => ∫ x in K', Real.exp (-fE x / ε)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε => ∫ x in K, Real.exp (-f x / ε) :=
    Filter.Eventually.of_forall (fun ε => hmap f ε)
  have hright : (fun ε : ℝ => ∫ x in K', Real.exp (-f'E x / ε)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε => ∫ x in K, Real.exp (-f' x / ε) :=
    Filter.Eventually.of_forall (fun ε => hmap f' ε)
  exact (hEuclidean.congr_left hleft).congr_right hright

/-- Two frozen diffusive profile packages on the same bridge yield equivalent axis Laplace integrals and
equivalent model capacities. -/
theorem encDiffusiveProfileIndependence {d : ℕ} (U : GKEK.Pos d → ℝ)
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hs a rs : ℝ) (I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (r₀ r₀' : ℝ) (g g' : ℝ → ℝ)
    (G G' : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (ω ω' : ℝ → ℝ)
    (h : GKEK.DiffProfiles U z P Hs rs I r₀ g G ω)
    (h' : GKEK.DiffProfiles U z P Hs rs I r₀' g' G' ω') :
    ((fun ε : ℝ => ∫ s in I.1, Real.exp (-g s / ε)) ~[𝓝[>] (0 : ℝ)]
      (fun ε => ∫ s in I.1, Real.exp (-g' s / ε))) ∧
    ((fun ε : ℝ => ∫ y in I.2, Real.exp (-G y / ε)) ~[𝓝[>] (0 : ℝ)]
      (fun ε => ∫ y in I.2, Real.exp (-G' y / ε))) ∧
    ((fun ε : ℝ => ε * a * Real.exp (-Hs / ε) *
      (∫ y in I.2, Real.exp (-G y / ε)) / (∫ s in I.1, Real.exp (-g s / ε))) ~[𝓝[>] (0 : ℝ)]
      (fun ε => ε * a * Real.exp (-Hs / ε) *
        (∫ y in I.2, Real.exp (-G' y / ε)) / (∫ s in I.1, Real.exp (-g' s / ε)))) := by
  rcases h with ⟨hr₀, hgconvex, hGconvex, hgnonneg, hGnonneg,
    hgzero, hGzero, hgbounded, hGbounded, hrest⟩
  rcases hrest with ⟨_hheight, _hωmono, _hωnonneg, hωzero, hωlimit,
    hsplit, hrest⟩
  rcases hrest with ⟨hrs, h4rs, hωsmall, hIeq⟩
  rcases h' with ⟨hr₀', hg'convex, hG'convex, hg'nonneg, hG'nonneg,
    hg'zero, hG'zero, hg'bounded, hG'bounded, h'rest⟩
  rcases h'rest with ⟨_h'height, _hω'mono, _hω'nonneg, hω'zero, hω'limit,
    h'split, h'rest⟩
  rcases h'rest with ⟨hrs', h4rs', hω'small, hI'eq⟩
  have hI₁ : I.1 = {s | g s < 4 * rs} := by
    have hproj := congrArg Prod.fst hIeq
    simpa only [Prod.fst] using hproj
  have hI₂ : I.2 = {y | G y < rs} := by
    have hproj := congrArg Prod.snd hIeq
    simpa only [Prod.snd] using hproj
  have hI'₁ : I.1 = {s | g' s < 4 * rs} := by
    have hproj := congrArg Prod.fst hI'eq
    simpa only [Prod.fst] using hproj
  have hI'₂ : I.2 = {y | G' y < rs} := by
    have hproj := congrArg Prod.snd hI'eq
    simpa only [Prod.snd] using hproj
  have hIcommon : I.1 ⊆ {s | g s < r₀} ∩ {s | g' s < r₀'} := by
    intro s hs
    constructor
    · have hgs : g s < 4 * rs := by simpa only [hI₁, Set.mem_ofPred_eq] using hs
      exact lt_trans hgs h4rs
    · have hg's : g' s < 4 * rs := by simpa only [hI'₁, Set.mem_ofPred_eq] using hs
      exact lt_trans hg's h4rs'
  have hYcommon : I.2 ⊆ {y | G y < r₀} ∩ {y | G' y < r₀'} := by
    intro y hy
    constructor
    · have hGy : G y < rs := by simpa only [hI₂, Set.mem_ofPred_eq] using hy
      exact lt_trans hGy (lt_trans (by linarith : rs < 4 * rs) h4rs)
    · have hG'y : G' y < rs := by simpa only [hI'₂, Set.mem_ofPred_eq] using hy
      exact lt_trans hG'y (lt_trans (by linarith [hrs]) h4rs')
  have hAxis := encDiffusiveProfileSlices U z P Hs I r₀ r₀' g g' G G' ω ω'
    hr₀ hr₀' hgzero hg'zero hGzero hG'zero hωzero hω'zero
    hIcommon hYcommon hsplit h'split
  have hgcont : Continuous g := continuousOn_univ.mp (hgconvex.continuousOn isOpen_univ)
  have hg'cont : Continuous g' :=
    continuousOn_univ.mp (hg'convex.continuousOn isOpen_univ)
  have hGcont : Continuous G := continuousOn_univ.mp (hGconvex.continuousOn isOpen_univ)
  have hG'cont : Continuous G' :=
    continuousOn_univ.mp (hG'convex.continuousOn isOpen_univ)
  have hLongOpen : IsOpen I.1 := by
    rw [hI₁]
    exact isOpen_lt hgcont continuous_const
  have hLongBounded : Bornology.IsBounded I.1 := by
    rw [hI₁]
    apply hgbounded.subset
    intro s hs
    exact lt_trans hs h4rs
  have hLongConvex : Convex ℝ I.1 := by
    rw [hI₁]
    simpa only [Set.mem_univ, true_and] using
      hgconvex.quasiconvexOn.convex_lt (4 * rs)
  have hLongZero : (0 : ℝ) ∈ I.1 := by
    rw [hI₁]
    simp only [Set.mem_ofPred_eq, hgzero]
    linarith
  have hTransOpen : IsOpen I.2 := by
    rw [hI₂]
    exact isOpen_lt hGcont continuous_const
  have hTransBounded : Bornology.IsBounded I.2 := by
    rw [hI₂]
    apply hGbounded.subset
    intro y hy
    exact lt_trans hy (lt_trans (by linarith [hrs]) h4rs)
  have hTransConvex : Convex ℝ I.2 := by
    rw [hI₂]
    simpa only [Set.mem_univ, true_and] using
      hGconvex.quasiconvexOn.convex_lt rs
  have hTransZero : (0 : EuclideanSpace ℝ (Fin (2 * d - 1))) ∈ I.2 := by
    rw [hI₂]
    simp only [Set.mem_ofPred_eq, hGzero]
    exact hrs
  have hLongRbound : ∀ s ∈ I.1,
      |(1 / 2 : ℝ) * (g s - g' s)| ≤ ((1 / 2 : ℝ) * (g s + g' s)) / 8 := by
    intro s hs
    have hgs : g s < 4 * rs := by simpa only [hI₁, Set.mem_ofPred_eq] using hs
    have hg's : g' s < 4 * rs := by simpa only [hI'₁, Set.mem_ofPred_eq] using hs
    have hωg := hωsmall (g s) ⟨hgnonneg s, hgs.le⟩
    have hω'g := hω'small (g' s) ⟨hg'nonneg s, hg's.le⟩
    calc
      |(1 / 2 : ℝ) * (g s - g' s)| = |g s - g' s| / 2 := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        ring
      _ ≤ (ω (g s) + ω' (g' s)) / 2 :=
        div_le_div_of_nonneg_right (hAxis.1 s hs) (by norm_num)
      _ ≤ (g s / 8 + g' s / 8) / 2 :=
        div_le_div_of_nonneg_right (add_le_add hωg hω'g) (by norm_num)
      _ = ((1 / 2 : ℝ) * (g s + g' s)) / 8 := by ring
  have hTransRbound : ∀ y ∈ I.2,
      |(1 / 2 : ℝ) * (G y - G' y)| ≤ ((1 / 2 : ℝ) * (G y + G' y)) / 8 := by
    intro y hy
    have hGy : G y < rs := by simpa only [hI₂, Set.mem_ofPred_eq] using hy
    have hG'y : G' y < rs := by simpa only [hI'₂, Set.mem_ofPred_eq] using hy
    have hωG := hωsmall (G y) ⟨hGnonneg y, hGy.le.trans (by linarith [hrs])⟩
    have hω'G := hω'small (G' y) ⟨hG'nonneg y, hG'y.le.trans (by linarith [hrs])⟩
    calc
      |(1 / 2 : ℝ) * (G y - G' y)| = |G y - G' y| / 2 := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        ring
      _ ≤ (ω (G y) + ω' (G' y)) / 2 :=
        div_le_div_of_nonneg_right (hAxis.2 y hy) (by norm_num)
      _ ≤ (G y / 8 + G' y / 8) / 2 :=
        div_le_div_of_nonneg_right (add_le_add hωG hω'G) (by norm_num)
      _ = ((1 / 2 : ℝ) * (G y + G' y)) / 8 := by ring
  have hLongRsmall : ∀ δ, 0 < δ → ∃ tδ, 0 < tδ ∧ ∀ s ∈ I.1,
      ((1 / 2 : ℝ) * (g s + g' s)) ≤ tδ →
        |(1 / 2 : ℝ) * (g s - g' s)| ≤ δ * ((1 / 2 : ℝ) * (g s + g' s)) := by
    intro δ hδ
    obtain ⟨η, hη, hηbound⟩ := modulus_bound_at_zero ω hωzero hωlimit δ hδ
    obtain ⟨η', hη', hη'bound⟩ := modulus_bound_at_zero ω' hω'zero hω'limit δ hδ
    let tδ : ℝ := min η η' / 4
    refine ⟨tδ, by dsimp [tδ]; positivity, ?_⟩
    intro s hs hF
    have hgs : g s < 4 * rs := by simpa only [hI₁, Set.mem_ofPred_eq] using hs
    have hg's : g' s < 4 * rs := by simpa only [hI'₁, Set.mem_ofPred_eq] using hs
    have hgsmall : g s < η := by
      have hg_le : g s ≤ 2 * ((1 / 2 : ℝ) * (g s + g' s)) := by
        calc
          g s ≤ g s + g' s := le_add_of_nonneg_right (hg'nonneg s)
          _ = 2 * ((1 / 2 : ℝ) * (g s + g' s)) := by ring
      calc
        g s ≤ 2 * ((1 / 2 : ℝ) * (g s + g' s)) := hg_le
        _ ≤ 2 * tδ := mul_le_mul_of_nonneg_left hF (by norm_num)
        _ = min η η' / 2 := by dsimp [tδ]; ring
        _ ≤ η / 2 := div_le_div_of_nonneg_right (min_le_left η η') (by norm_num)
        _ < η := by linarith
    have hg'small : g' s < η' := by
      have hg'_le : g' s ≤ 2 * ((1 / 2 : ℝ) * (g s + g' s)) := by
        calc
          g' s ≤ g s + g' s := le_add_of_nonneg_left (hgnonneg s)
          _ = 2 * ((1 / 2 : ℝ) * (g s + g' s)) := by ring
      calc
        g' s ≤ 2 * ((1 / 2 : ℝ) * (g s + g' s)) := hg'_le
        _ ≤ 2 * tδ := mul_le_mul_of_nonneg_left hF (by norm_num)
        _ = min η η' / 2 := by dsimp [tδ]; ring
        _ ≤ η' / 2 := div_le_div_of_nonneg_right (min_le_right η η') (by norm_num)
        _ < η' := by linarith
    have hωg : ω (g s) ≤ δ * g s := hηbound (g s) (hgnonneg s) hgsmall
    have hω'g : ω' (g' s) ≤ δ * g' s := hη'bound (g' s) (hg'nonneg s) hg'small
    calc
      |(1 / 2 : ℝ) * (g s - g' s)| = |g s - g' s| / 2 := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        ring
      _ ≤ (ω (g s) + ω' (g' s)) / 2 :=
        div_le_div_of_nonneg_right (hAxis.1 s hs) (by norm_num)
      _ ≤ (δ * g s + δ * g' s) / 2 :=
        div_le_div_of_nonneg_right (add_le_add hωg hω'g) (by norm_num)
      _ = δ * ((1 / 2 : ℝ) * (g s + g' s)) := by ring
  have hTransRsmall : ∀ δ, 0 < δ → ∃ tδ, 0 < tδ ∧ ∀ y ∈ I.2,
      ((1 / 2 : ℝ) * (G y + G' y)) ≤ tδ →
        |(1 / 2 : ℝ) * (G y - G' y)| ≤ δ * ((1 / 2 : ℝ) * (G y + G' y)) := by
    intro δ hδ
    obtain ⟨η, hη, hηbound⟩ := modulus_bound_at_zero ω hωzero hωlimit δ hδ
    obtain ⟨η', hη', hη'bound⟩ := modulus_bound_at_zero ω' hω'zero hω'limit δ hδ
    let tδ : ℝ := min η η' / 4
    refine ⟨tδ, by dsimp [tδ]; positivity, ?_⟩
    intro y hy hF
    have hGy : G y < rs := by simpa only [hI₂, Set.mem_ofPred_eq] using hy
    have hG'y : G' y < rs := by simpa only [hI'₂, Set.mem_ofPred_eq] using hy
    have hGsmall : G y < η := by
      have hG_le : G y ≤ 2 * ((1 / 2 : ℝ) * (G y + G' y)) := by
        calc
          G y ≤ G y + G' y := le_add_of_nonneg_right (hG'nonneg y)
          _ = 2 * ((1 / 2 : ℝ) * (G y + G' y)) := by ring
      calc
        G y ≤ 2 * ((1 / 2 : ℝ) * (G y + G' y)) := hG_le
        _ ≤ 2 * tδ := mul_le_mul_of_nonneg_left hF (by norm_num)
        _ = min η η' / 2 := by dsimp [tδ]; ring
        _ ≤ η / 2 := div_le_div_of_nonneg_right (min_le_left η η') (by norm_num)
        _ < η := by linarith
    have hG'small : G' y < η' := by
      have hG'_le : G' y ≤ 2 * ((1 / 2 : ℝ) * (G y + G' y)) := by
        calc
          G' y ≤ G y + G' y := le_add_of_nonneg_left (hGnonneg y)
          _ = 2 * ((1 / 2 : ℝ) * (G y + G' y)) := by ring
      calc
        G' y ≤ 2 * ((1 / 2 : ℝ) * (G y + G' y)) := hG'_le
        _ ≤ 2 * tδ := mul_le_mul_of_nonneg_left hF (by norm_num)
        _ = min η η' / 2 := by dsimp [tδ]; ring
        _ ≤ η' / 2 := div_le_div_of_nonneg_right (min_le_right η η') (by norm_num)
        _ < η' := by linarith
    have hωG : ω (G y) ≤ δ * G y := hηbound (G y) (hGnonneg y) hGsmall
    have hω'G : ω' (G' y) ≤ δ * G' y := hη'bound (G' y) (hG'nonneg y) hG'small
    calc
      |(1 / 2 : ℝ) * (G y - G' y)| = |G y - G' y| / 2 := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        ring
      _ ≤ (ω (G y) + ω' (G' y)) / 2 :=
        div_le_div_of_nonneg_right (hAxis.2 y hy) (by norm_num)
      _ ≤ (δ * G y + δ * G' y) / 2 :=
        div_le_div_of_nonneg_right (add_le_add hωG hω'G) (by norm_num)
      _ = δ * ((1 / 2 : ℝ) * (G y + G' y)) := by ring
  have hLong := laplace_profile_compare_real I.1 hLongOpen hLongBounded hLongConvex hLongZero
    g g' hgconvex hg'convex hgnonneg hg'nonneg hgzero hg'zero hLongRbound hLongRsmall
  have hTrans := laplace_profile_compare I.2 hTransOpen hTransBounded hTransConvex hTransZero
    G G' hGconvex hG'convex hGnonneg hG'nonneg hGzero hG'zero hTransRbound hTransRsmall
  have hquotient := hTrans.div hLong
  have hprefactor :
      (fun ε : ℝ => ε * a * Real.exp (-Hs / ε)) ~[𝓝[>] (0 : ℝ)]
        (fun ε => ε * a * Real.exp (-Hs / ε)) := Asymptotics.IsEquivalent.refl
  have hcapacity := hprefactor.mul hquotient
  refine ⟨hLong, hTrans, ?_⟩
  have hcapacityLeft :
      (fun ε : ℝ => ε * a * Real.exp (-Hs / ε)) *
        ((fun ε => ∫ y in I.2, Real.exp (-G y / ε)) /
          fun ε => ∫ s in I.1, Real.exp (-g s / ε)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε => (ε * a * Real.exp (-Hs / ε) *
        (∫ y in I.2, Real.exp (-G y / ε))) / (∫ s in I.1, Real.exp (-g s / ε)) := by
    filter_upwards with ε
    change (ε * a * Real.exp (-Hs / ε)) *
        ((∫ y in I.2, Real.exp (-G y / ε)) / (∫ s in I.1, Real.exp (-g s / ε))) = _
    ring
  have hcapacityRight :
      (fun ε : ℝ => ε * a * Real.exp (-Hs / ε)) *
        ((fun ε => ∫ y in I.2, Real.exp (-G' y / ε)) /
          fun ε => ∫ s in I.1, Real.exp (-g' s / ε)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε => (ε * a * Real.exp (-Hs / ε) *
        (∫ y in I.2, Real.exp (-G' y / ε))) / (∫ s in I.1, Real.exp (-g' s / ε)) := by
    filter_upwards with ε
    change (ε * a * Real.exp (-Hs / ε)) *
        ((∫ y in I.2, Real.exp (-G' y / ε)) / (∫ s in I.1, Real.exp (-g' s / ε))) = _
    ring
  exact (hcapacity.congr_left hcapacityLeft).congr_right hcapacityRight

end GKEK.Internal.Examples.Quadratic

end
