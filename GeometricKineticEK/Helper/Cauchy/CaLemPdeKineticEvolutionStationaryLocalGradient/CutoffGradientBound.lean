/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionStationaryLocalGradient.CutoffEnergyIdentity
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionStationaryLocalGradient.CutoffForceBound
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionStationaryLocalGradient.MollifiedSourceBound
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.PhaseOperatorBounds
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyCutoff.PhaseDifferentialData

import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Local gradient bound from a stationary cutoff
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace GKEK.Internal.Cauchy

private theorem stationaryCutoffGradientBound_gradPEqProjection {d : ℕ}
    (f : Phase d → ℝ) (hf : ContDiff ℝ ∞ f) (x : Phase d) :
    GKEK.gradP (fun z => f z.2) (0, x) = Phase.p (gradient f x) := by
  have hinner (p : Pos d) :
      inner ℝ p (GKEK.gradP (fun z => f z.2) (0, x)) =
        inner ℝ (Phase.p (gradient f x)) p := by
    have hsplit := phase_fderiv_eq_inner_gradQ_add_inner_gradP f
      (hf.of_le (by norm_num)) x 0 p
    have hgrad : inner ℝ (gradient f x) (Phase.mk 0 p) =
        fderiv ℝ f x (Phase.mk 0 p) := inner_gradient_left
    calc
      inner ℝ p (GKEK.gradP (fun z => f z.2) (0, x)) =
          fderiv ℝ f x (Phase.mk 0 p) := by simpa using hsplit.symm
      _ = inner ℝ (gradient f x) (Phase.mk 0 p) := hgrad.symm
      _ = inner ℝ (Phase.p (gradient f x)) p := by
        rw [WithLp.prod_inner_apply]
        simp [Phase.mk, Phase.p]
  let v := GKEK.gradP (fun z => f z.2) (0, x)
  let w := Phase.p (gradient f x)
  have hinner' (p : Pos d) : inner ℝ p v = inner ℝ w p := by
    simpa [v, w] using hinner p
  have hself : inner ℝ (v - w) (v - w) = 0 := by
    simp only [inner_sub_left, inner_sub_right]
    have hv := hinner' v
    have hw := hinner' w
    have hsym := real_inner_comm v w
    nlinarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

private theorem stationaryCutoffGradientBound_gradPContinuous {d : ℕ}
    (f : Phase d → ℝ) (hf : ContDiff ℝ ∞ f) :
    Continuous (fun x => GKEK.gradP (fun z => f z.2) (0, x)) := by
  have hp : Continuous (Phase.p : Phase d → Pos d) := by
    change Continuous ((Prod.snd : Pos d × Pos d → Pos d) ∘ WithLp.ofLp)
    exact continuous_snd.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
  have heq : (fun x : Phase d => GKEK.gradP (fun z => f z.2) (0, x)) =
      fun x => Phase.p (gradient f x) := by
    funext x
    exact stationaryCutoffGradientBound_gradPEqProjection f hf x
  rw [heq]
  change Continuous (Phase.p ∘ gradient f)
  exact hp.comp <| (InnerProductSpace.toDual ℝ (Phase d)).symm.continuous.comp
    (hf.continuous_fderiv (by norm_num))

private theorem stationaryCutoffGradientBound_l2SquareBound {α : Type*}
    [MeasurableSpace α] {μ : Measure α} (b : α → ℝ)
    (hb : MemLp b 2 μ) (hnorm : eLpNorm b 2 μ ≤ 1) :
    ∫ x, b x ^ 2 ∂μ ≤ 1 := by
  have hnonneg : 0 ≤ ∫ x, b x ^ 2 ∂μ :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall fun x => sq_nonneg (b x))
  have hform : (eLpNorm b 2 μ).toReal = Real.sqrt (∫ x, b x ^ 2 ∂μ) := by
    have hnormform : eLpNorm b 2 μ =
        ENNReal.ofReal (Real.sqrt (∫ x, b x ^ 2 ∂μ)) := by
      rw [hb.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top]
      congr 1
      norm_num [Real.sqrt_eq_rpow]
    rw [hnormform, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  have hroot : Real.sqrt (∫ x, b x ^ 2 ∂μ) ≤ 1 := by
    rw [← hform]
    have h := ENNReal.toReal_mono ENNReal.one_ne_top hnorm
    simpa using h
  have hrootSq : Real.sqrt (∫ x, b x ^ 2 ∂μ) ^ 2 ≤ 1 := by
    have hmul := mul_le_mul hroot hroot (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith
  calc
    ∫ x, b x ^ 2 ∂μ = Real.sqrt (∫ x, b x ^ 2 ∂μ) ^ 2 :=
      (Real.sq_sqrt hnonneg).symm
    _ ≤ 1 := by simpa [pow_two] using hrootSq

set_option maxHeartbeats 400000 in -- The deeply nested target needs more than the default heartbeats.
set_option linter.style.haveILetI false in
/-- The stationary local gradient step in the proof of Lemma (ca:lem:pde-kinetic-evolution); a fixed
compact cutoff and the tested stationary equation give a uniform local momentum gradient bound. The
target has a deeply nested dependent universal quantifier, so its declaration elaboration uses the
repository's 400000 heartbeat ceiling. -/
theorem stationary_cutoff_gradient_bound {d : ℕ} (U : Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (r : Phase d → ℝ) (hr : MemLp r ⊤ volume) (B : ℝ) (hB : 0 ≤ B)
    (K : Set (Phase d)) (hK : IsCompact K) :
    ∃ η : Phase d → ℝ, IsPhaseTest η ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (φ : Phase d → ℝ) (_hφ : IsPhaseMollifier φ)
        (δ : {δ : ℝ // 0 < δ}) (f : Phase d → ℝ) (_hf : ContDiff ℝ ∞ f)
        (_hfB : ∀ x ∈ tsupport η, |f x| ≤ B) (b : Phase d → ℝ)
        (F : Phase d → Pos d)
        (_hb : eLpNorm b 2 (volume.restrict (tsupport η)) ≤ 1)
        (_hF : eLpNorm F 2 (volume.restrict (tsupport η)) ≤ 1),
        let a : Phase d → ℝ := fun x => η x ^ 2 * f x
        (∫ x, a x * (-GKEK.generator U γ ε (fun z => f z.2) (0, x)) ∂volume) =
            (∫ y in Set.univ, r y * phaseMollify φ δ a y ∂volume) -
              (∫ x, a x * b x ∂volume) -
                (∫ x, inner ℝ (F x) (GKEK.gradP (fun z => a z.2) (0, x)) ∂volume) →
          (∫ x in K, ‖GKEK.gradP (fun z => f z.2) (0, x)‖ ^ 2 ∂volume) ≤ C := by
  let Sopen : Set (Phase d) := Metric.thickening 1 K
  let Sclosed : Set (Phase d) := Metric.cthickening 1 K
  have hSopen : IsOpen Sopen := by
    simpa [Sopen] using (Metric.isOpen_thickening : IsOpen (Metric.thickening 1 K))
  have hSclosed : IsCompact Sclosed := by
    simpa [Sclosed] using hK.cthickening
  have hKopen : K ⊆ Sopen := by
    exact Metric.self_subset_thickening (by norm_num) K
  obtain ⟨η, hηsmooth, hηrange, hηsupport, hηone⟩ :=
    exists_contDiff_support_eq_eq_one_iff hSopen hK.isClosed hKopen
  have hηcompact : HasCompactSupport η := by
    apply HasCompactSupport.of_support_subset_isCompact hSclosed
    rw [hηsupport]
    exact Metric.thickening_subset_cthickening 1 K
  have hηtest : IsPhaseTest η := ⟨hηsmooth, hηcompact⟩
  let S : Set (Phase d) := tsupport η
  have hSmeas : MeasurableSet S := hηtest.2.measurableSet
  have hScompact : IsCompact S := hηtest.2
  have hSfinite : volume S < ⊤ := hScompact.measure_lt_top
  let μ : Measure (Phase d) := volume.restrict S
  have hμfinite : μ Set.univ < ⊤ := by
    change (volume.restrict S) Set.univ < ⊤
    rw [Measure.restrict_apply MeasurableSet.univ]
    simpa using hSfinite
  letI stationaryCutoffGradientBoundIsFiniteMeasure : IsFiniteMeasure μ := ⟨hμfinite⟩
  let V : ℝ := (volume S).toReal
  have hVnonneg : 0 ≤ V := ENNReal.toReal_nonneg
  have hμmass : μ.real Set.univ = V := by
    change ((volume.restrict S) Set.univ).toReal = (volume S).toReal
    rw [Measure.restrict_apply MeasurableSet.univ]
    simp
  have hKeta : ∀ x ∈ K, η x = 1 := by
    intro x hx
    exact (hηone x).1 hx
  have hη01 (x : Phase d) : 0 ≤ η x ∧ η x ≤ 1 := by
    simpa only [Set.mem_Icc] using hηrange (Set.mem_range_self x)
  have hUloc : LocallyLipschitzOn (Phase.q '' (Set.univ : Set (Phase d))) U := by
    simpa [GKEK.projQ] using hLip.locallyLipschitzOn
  have hκ : 0 < γ * ε := mul_pos hγ hε
  obtain ⟨Cforce, hCforce, hforce⟩ :=
    stationary_cutoff_force_bound (γ * ε) hκ η hηtest B hB
  let χ : Phase d → ℝ := fun x => η x ^ 2
  have hχsupport : tsupport χ ⊆ S := by
    change tsupport (fun x => η x ^ 2) ⊆ tsupport η
    simpa [pow_two] using
      (tsupport_mul_subset_left : tsupport (fun x => η x * η x) ⊆ tsupport η)
  have hχcompact : HasCompactSupport χ := by
    apply HasCompactSupport.of_support_subset_isCompact hScompact
    exact (subset_tsupport χ).trans hχsupport
  have hχtest : IsPhaseTest χ := ⟨hηsmooth.pow 2, hχcompact⟩
  let CopData := weightedTestsEquivalencePhaseOperatorData U γ ε hγ hε
    Set.univ isOpen_univ hUloc .forward χ hχtest (Set.subset_univ _)
  dsimp only at CopData
  obtain ⟨_, hOmeas, _, hOtsupport, ⟨Cop, hCop, hCopAE⟩⟩ := CopData
  let O : Phase d → ℝ := fun x => -GKEK.phaseLebesgueAdjointFor .forward U γ ε χ x
  have hOtsupport' : tsupport O ⊆ S := hOtsupport.trans hχsupport
  have hCopNonneg : 0 ≤ Cop := hCop
  have hCop' : ∀ᵐ x ∂(volume.restrict (tsupport χ)), ‖O x‖ ≤ Cop := by
    filter_upwards [hCopAE] with x hx
    exact hx.2
  have hCopVolume : ∀ᵐ x ∂volume, x ∈ tsupport χ → ‖O x‖ ≤ Cop :=
    (ae_restrict_iff' hχtest.2.measurableSet).1 hCop'
  have hOzeroχ (x : Phase d) (hx : x ∉ tsupport χ) : O x = 0 := by
    by_contra hne
    exact hx (hOtsupport (subset_tsupport O (Function.mem_support.mpr hne)))
  have hOaeVolume : ∀ᵐ x ∂volume, ‖O x‖ ≤ Cop := by
    filter_upwards [hCopVolume] with x hx
    by_cases hxχ : x ∈ tsupport χ
    · exact hx hxχ
    · simpa [hOzeroχ x hxχ] using hCopNonneg
  have hOaeμ : ∀ᵐ x ∂μ, ‖O x‖ ≤ Cop :=
    ae_mono Measure.restrict_le_self hOaeVolume
  let Rnorm : ℝ := (eLpNorm r ⊤ volume).toReal
  have hRnorm : 0 ≤ Rnorm := ENNReal.toReal_nonneg
  let Csource : ℝ := Rnorm * B * V
  let Clinear : ℝ := B * (V + 1)
  let Cadjoint : ℝ := (B ^ 2 * Cop * V) / 2
  let C : ℝ := (2 / (γ * ε)) * (Csource + Clinear + Cadjoint + Cforce)
  have hCsource : 0 ≤ Csource := by dsimp [Csource]; positivity
  have hClinear : 0 ≤ Clinear := by dsimp [Clinear]; positivity
  have hCadjoint : 0 ≤ Cadjoint := by dsimp [Cadjoint]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨η, hηtest, C, hC, ?_⟩
  intro φ hφ δ f hf hfB b F hb hF
  dsimp only
  intro hpair
  let a : Phase d → ℝ := fun x => η x ^ 2 * f x
  have haSmooth : ContDiff ℝ ∞ a := by
    dsimp [a]
    exact (hηsmooth.pow 2).mul hf
  have haCompact : HasCompactSupport a := by
    exact HasCompactSupport.mul_right (f := χ) (f' := f) hχtest.2
  have haInt : Integrable a volume := by
    have haCont : Continuous a := haSmooth.continuous
    exact haCont.integrable_of_hasCompactSupport haCompact
  have haSupport : tsupport a ⊆ S := by
    change tsupport (fun x => χ x * f x) ⊆ S
    exact tsupport_mul_subset_left.trans hχsupport
  have haBound (x : Phase d) (hx : x ∈ S) : |a x| ≤ B := by
    have hηx := hη01 x
    have hηsq : η x ^ 2 ≤ 1 := by nlinarith
    calc
      |a x| = η x ^ 2 * |f x| := by
        simp [a, abs_mul, abs_of_nonneg (sq_nonneg (η x))]
      _ ≤ 1 * B := mul_le_mul (hηsq) (hfB x hx) (abs_nonneg _) (by norm_num)
      _ = B := by ring
  have haAbsIntS : Integrable (fun x => |a x|) μ := haInt.abs.restrict
  have haBoundAE : ∀ᵐ x ∂μ, |a x| ≤ B := by
    filter_upwards [ae_restrict_mem hSmeas] with x hx
    exact haBound x hx
  have haIntegralS : ∫ x, |a x| ∂μ ≤ B * V := by
    calc
      ∫ x, |a x| ∂μ ≤ ∫ _x, B ∂μ :=
        integral_mono_ae haAbsIntS (integrable_const B) haBoundAE
      _ = B * V := by
        rw [integral_const]
        change μ.real Set.univ * B = B * V
        rw [hμmass]
        ring
  have haAbsEq : (∫ x, |a x| ∂μ) = ∫ x, |a x| ∂volume := by
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (μ := volume) (s := S) (f := fun x => |a x|) (fun x hx => by
        have hax : a x = 0 := by
          by_contra hne
          exact hx (haSupport (subset_tsupport a (Function.mem_support.mpr hne)))
        simp [hax])
  have haIntegral : ∫ x, |a x| ∂volume ≤ B * V := by
    rw [← haAbsEq]
    exact haIntegralS
  have hsource := stationary_mollified_source_bound φ hφ δ r hr a haInt
  have hsourceBound :
      |∫ y, r y * phaseMollify φ δ a y ∂volume| ≤ Csource := by
    calc
      |∫ y, r y * phaseMollify φ δ a y ∂volume| ≤ Rnorm * ∫ x, |a x| ∂volume :=
        hsource.2
      _ ≤ Csource := by
        simpa [Csource, Rnorm, mul_assoc] using
          (mul_le_mul_of_nonneg_left haIntegral hRnorm)
  let μb : Measure (Phase d) := volume.restrict S
  have hbFinite : eLpNorm b 2 μb < ⊤ := hb.trans_lt ENNReal.one_lt_top
  have hbmem : MemLp b 2 μb := by
    rw [memLp_iff]
    exact hbFinite
  have hbint : Integrable b μb := hbmem.integrable (by norm_num)
  have hbSqInt : Integrable (fun x => b x ^ 2) μb := hbmem.integrable_sq
  have hbSq : ∫ x, b x ^ 2 ∂μb ≤ 1 :=
    stationaryCutoffGradientBound_l2SquareBound b hbmem hb
  have haAEMeasμ : AEStronglyMeasurable a μb := haSmooth.continuous.aestronglyMeasurable
  have haNormBoundμ : ∀ᵐ x ∂μb, ‖a x‖ ≤ B := by
    filter_upwards [ae_restrict_mem hSmeas] with x hx
    rw [Real.norm_eq_abs]
    exact haBound x hx
  have hlinearIntμ : Integrable (fun x => a x * b x) μb := by
    have h := hbint.mul_bdd haAEMeasμ haNormBoundμ
    exact h.congr (Filter.Eventually.of_forall fun x => by ring)
  have hlinearSupport : Function.support (fun x => a x * b x) ⊆ S := by
    intro x hx
    exact haSupport (tsupport_mul_subset_left (subset_tsupport _ hx))
  have hlinearInt : Integrable (fun x => a x * b x) volume := by
    apply (integrableOn_iff_integrable_of_support_subset hlinearSupport).mp
    exact hlinearIntμ
  have hlinearMajorantInt : Integrable (fun x => B * (1 + b x ^ 2)) μb := by
    have hEq : (fun x => B * (1 + b x ^ 2)) = fun x => B + B * b x ^ 2 := by
      funext x
      ring
    rw [hEq]
    exact (integrable_const B).add (hbSqInt.const_mul B)
  have hlinearPoint : ∀ᵐ x ∂μb, |a x * b x| ≤ B * (1 + b x ^ 2) := by
    filter_upwards [ae_restrict_mem hSmeas] with x hx
    have ha' := haBound x hx
    have hb' : |b x| ≤ 1 + b x ^ 2 := by
      nlinarith [sq_nonneg (|b x| - 1), sq_abs (b x)]
    rw [abs_mul]
    calc
      |a x| * |b x| ≤ B * |b x| := mul_le_mul_of_nonneg_right ha' (abs_nonneg _)
      _ ≤ B * (1 + b x ^ 2) := mul_le_mul_of_nonneg_left hb' hB
  have hlinearAbsμ :
      ∫ x, |a x * b x| ∂μb ≤ B * (V + 1) := by
    have hmono := integral_mono_ae hlinearIntμ.norm hlinearMajorantInt hlinearPoint
    calc
      ∫ x, |a x * b x| ∂μb ≤ ∫ x, B * (1 + b x ^ 2) ∂μb := by
        simpa only [Real.norm_eq_abs] using hmono
      _ = B * (μb.real Set.univ) + B * ∫ x, b x ^ 2 ∂μb := by
        rw [show (fun x => B * (1 + b x ^ 2)) = fun x => B + B * b x ^ 2 by
          funext x; ring]
        rw [integral_add (integrable_const B) (hbSqInt.const_mul B)]
        simp [integral_const, integral_const_mul]
        ring
      _ ≤ Clinear := by
        rw [show μb.real Set.univ = V by
          change ((volume.restrict S) Set.univ).toReal = V
          simp [V, Measure.restrict_apply MeasurableSet.univ]]
        dsimp [Clinear]
        nlinarith [hB, hVnonneg, hbSq]
  have hlinearAbsEq :
      (∫ x, |a x * b x| ∂μb) = ∫ x, |a x * b x| ∂volume := by
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (μ := volume) (s := S) (f := fun x => |a x * b x|) (fun x hx => by
        have hax : a x = 0 := by
          by_contra hne
          exact hx (haSupport (subset_tsupport a (Function.mem_support.mpr hne)))
        simp [hax])
  have hlinearBound :
      |∫ x, a x * b x ∂volume| ≤ Clinear := by
    calc
      |∫ x, a x * b x ∂volume| ≤ ∫ x, |a x * b x| ∂volume :=
        abs_integral_le_integral_abs
      _ = ∫ x, |a x * b x| ∂μb := hlinearAbsEq.symm
      _ ≤ Clinear := hlinearAbsμ
  have hAdjointFunctionIntμ : Integrable (fun x => f x ^ 2 * O x) μ := by
    change IntegrableOn (fun x => f x ^ 2 * O x) S volume
    apply IntegrableOn.of_bound hScompact.measure_lt_top
      (by
        have hOm : Measurable O := by simpa [O] using hOmeas
        exact ((hf.continuous.measurable.pow_const 2).mul hOm).aestronglyMeasurable)
      (B ^ 2 * Cop)
    filter_upwards [hOaeμ, ae_restrict_mem hSmeas] with x hxO hxS
    have hf' := hfB x hxS
    have hfx : |f x ^ 2| ≤ B ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg (f x))]
      have hmul := mul_le_mul hf' hf' (abs_nonneg _) hB
      nlinarith [sq_abs (f x), hmul]
    calc
      ‖f x ^ 2 * O x‖ = |f x ^ 2| * ‖O x‖ := by simp [Real.norm_eq_abs]
      _ ≤ B ^ 2 * Cop := mul_le_mul hfx hxO (norm_nonneg _) (sq_nonneg _)
  have hAdjointFunctionSupport :
      Function.support (fun x => f x ^ 2 * O x) ⊆ S := by
    intro x hx
    exact hOtsupport' (tsupport_mul_subset_right (subset_tsupport _ hx))
  have hAdjointFunctionInt : Integrable (fun x => f x ^ 2 * O x) volume := by
    apply (integrableOn_iff_integrable_of_support_subset hAdjointFunctionSupport).mp
    exact hAdjointFunctionIntμ
  have hAdjointPointμ :
      ∀ᵐ x ∂μ, |f x ^ 2 * O x| ≤ B ^ 2 * Cop := by
    filter_upwards [hOaeμ, ae_restrict_mem hSmeas] with x hxO hxS
    have hf' := hfB x hxS
    have hfx : |f x ^ 2| ≤ B ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg (f x))]
      have hmul := mul_le_mul hf' hf' (abs_nonneg _) hB
      nlinarith [sq_abs (f x), hmul]
    have hOabs : |O x| ≤ Cop := by simpa [Real.norm_eq_abs] using hxO
    calc
      |f x ^ 2 * O x| = |f x ^ 2| * |O x| := abs_mul _ _
      _ ≤ B ^ 2 * Cop := mul_le_mul hfx hOabs (abs_nonneg _) (sq_nonneg _)
  have hAdjointAbsμ :
      ∫ x, |f x ^ 2 * O x| ∂μ ≤ B ^ 2 * Cop * V := by
    have hconst : Integrable (fun _ : Phase d => B ^ 2 * Cop) μ := integrable_const _
    have hmono := integral_mono_ae hAdjointFunctionIntμ.norm hconst hAdjointPointμ
    calc
      ∫ x, |f x ^ 2 * O x| ∂μ ≤ ∫ _x, B ^ 2 * Cop ∂μ := by
        simpa only [Real.norm_eq_abs] using hmono
      _ = B ^ 2 * Cop * V := by
        rw [integral_const]
        change μ.real Set.univ * (B ^ 2 * Cop) = B ^ 2 * Cop * V
        rw [hμmass]
        ring
  have hAdjointAbsEq :
      (∫ x, |f x ^ 2 * O x| ∂μ) = ∫ x, |f x ^ 2 * O x| ∂volume := by
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (μ := volume) (s := S) (f := fun x => |f x ^ 2 * O x|) (fun x hx => by
        have hxχ : x ∉ tsupport χ := fun hx' => hx (hχsupport hx')
        simp [hOzeroχ x hxχ])
  have hAdjointBound :
      |(1 / 2 : ℝ) * ∫ x, f x ^ 2 * O x ∂volume| ≤ Cadjoint := by
    have hIntBound :
        |∫ x, f x ^ 2 * O x ∂volume| ≤ B ^ 2 * Cop * V := by
      calc
        |∫ x, f x ^ 2 * O x ∂volume| ≤ ∫ x, |f x ^ 2 * O x| ∂volume :=
          abs_integral_le_integral_abs
        _ = ∫ x, |f x ^ 2 * O x| ∂μ := hAdjointAbsEq.symm
        _ ≤ B ^ 2 * Cop * V := hAdjointAbsμ
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ))]
    dsimp [Cadjoint]
    nlinarith [hIntBound]
  have hEnergyInt :
      Integrable (fun x => χ x * ‖GKEK.gradP (fun z => f z.2) (0, x)‖ ^ 2) volume := by
    have hGradCont := stationaryCutoffGradientBound_gradPContinuous f hf
    have hCont : Continuous (fun x =>
        χ x * ‖GKEK.gradP (fun z => f z.2) (0, x)‖ ^ 2) := by
      exact hχtest.1.continuous.mul ((continuous_norm.comp hGradCont).pow 2)
    have hCompact : HasCompactSupport
        (fun x => χ x * ‖GKEK.gradP (fun z => f z.2) (0, x)‖ ^ 2) := by
      exact HasCompactSupport.mul_right (f := χ)
        (f' := fun x => ‖GKEK.gradP (fun z => f z.2) (0, x)‖ ^ 2) hχtest.2
    exact hCont.integrable_of_hasCompactSupport hCompact
  have hEnergyNonneg :
      0 ≤ᵐ[volume] fun x => χ x * ‖GKEK.gradP (fun z => f z.2) (0, x)‖ ^ 2 := by
    filter_upwards with x
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hEnergyK :
      (∫ x in K, ‖GKEK.gradP (fun z => f z.2) (0, x)‖ ^ 2 ∂volume) ≤
        ∫ x, χ x * ‖GKEK.gradP (fun z => f z.2) (0, x)‖ ^ 2 ∂volume := by
    have hKpoint (x : Phase d) (hx : x ∈ K) : χ x = 1 := by
      simp [χ, hKeta x hx]
    calc
      ∫ x in K, ‖GKEK.gradP (fun z => f z.2) (0, x)‖ ^ 2 ∂volume =
          ∫ x in K, χ x * ‖GKEK.gradP (fun z => f z.2) (0, x)‖ ^ 2 ∂volume := by
            apply setIntegral_congr_fun hK.measurableSet
            intro x hx
            simp only [hKpoint x hx, one_mul]
      _ ≤ ∫ x, χ x * ‖GKEK.gradP (fun z => f z.2) (0, x)‖ ^ 2 ∂volume :=
        integral_mono_measure volume.restrict_le_self hEnergyNonneg hEnergyInt
  have hEnergy := stationary_cutoff_energy_identity U γ ε hγ hε hLip
    f hf χ hχtest
  have hForce := hforce f hf hfB F hF
  let E : ℝ := ∫ x, χ x * ‖GKEK.gradP (fun z => f z.2) (0, x)‖ ^ 2 ∂volume
  have hAdjointEq :
      (∫ x, f x ^ 2 * GKEK.phaseLebesgueAdjointFor .forward U γ ε χ x ∂volume) =
        -(∫ x, f x ^ 2 * O x ∂volume) := by
    calc
      (∫ x, f x ^ 2 * GKEK.phaseLebesgueAdjointFor .forward U γ ε χ x ∂volume) =
          ∫ x, -(f x ^ 2 * O x) ∂volume := by
            apply integral_congr_ae
            filter_upwards with x
            simp [O]
      _ = -(∫ x, f x ^ 2 * O x ∂volume) := integral_neg _
  have hEnergyEq :
      (∫ x, a x * (-GKEK.generator U γ ε (fun z => f z.2) (0, x)) ∂volume) =
        γ * ε * E +
          (1 / 2 : ℝ) * ∫ x, f x ^ 2 * O x ∂volume := by
    calc
      (∫ x, a x * (-GKEK.generator U γ ε (fun z => f z.2) (0, x)) ∂volume) =
          ∫ x, (χ x * f x) * (-GKEK.generator U γ ε (fun z => f z.2) (0, x)) ∂volume := by
            apply integral_congr_ae
            filter_upwards with x
            simp [a, χ, pow_two, mul_assoc]
      _ = γ * ε * E - (1 / 2 : ℝ) *
            (∫ x, f x ^ 2 * GKEK.phaseLebesgueAdjointFor .forward U γ ε χ x ∂volume) := by
              simpa only [E] using hEnergy
      _ = γ * ε * E + (1 / 2 : ℝ) * ∫ x, f x ^ 2 * O x ∂volume := by
        rw [hAdjointEq]
        ring
  have hpair' :
      (∫ x, a x * (-GKEK.generator U γ ε (fun z => f z.2) (0, x)) ∂volume) =
        (∫ y, r y * phaseMollify φ δ a y ∂volume) -
          (∫ x, a x * b x ∂volume) -
            (∫ x, inner ℝ (F x)
              (GKEK.gradP (fun z => a z.2) (0, x)) ∂volume) := by
    simpa using hpair
  have hEbound :
      γ * ε * E ≤
        Csource + Clinear + Cadjoint + Cforce +
          (γ * ε / 2) * E := by
    have hforceEq :
        |∫ x, inner ℝ (F x) (GKEK.gradP (fun z => a z.2) (0, x)) ∂volume| ≤
          (γ * ε / 2) * E + Cforce := by
      exact hForce
    have hmain :
        γ * ε * E + (1 / 2 : ℝ) * ∫ x, f x ^ 2 * O x ∂volume =
          (∫ y, r y * phaseMollify φ δ a y ∂volume) -
            (∫ x, a x * b x ∂volume) -
              (∫ x, inner ℝ (F x)
                (GKEK.gradP (fun z => a z.2) (0, x)) ∂volume) :=
      hEnergyEq.symm.trans hpair'
    have hsum := hsourceBound
    have hlin := hlinearBound
    have hadj := hAdjointBound
    have hsrcupper := (abs_le.mp hsum).2
    have hlinabs := abs_le.mp hlin
    have hadjabs := abs_le.mp hadj
    have hforceabs := abs_le.mp hforceEq
    linarith
  have hEfinal :
      E ≤ C := by
    have hEhalf : (γ * ε / 2) * E ≤ Csource + Clinear + Cadjoint + Cforce := by
      linarith [hEbound]
    calc
      E = (2 / (γ * ε)) * ((γ * ε / 2) * E) := by
        field_simp [ne_of_gt hκ]
      _ ≤ (2 / (γ * ε)) * (Csource + Clinear + Cadjoint + Cforce) :=
        mul_le_mul_of_nonneg_left hEhalf (by positivity)
      _ = C := rfl
  exact hEnergyK.trans (by simpa [E] using hEfinal)

end GKEK.Internal.Cauchy

end
