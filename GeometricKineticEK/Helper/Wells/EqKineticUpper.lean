/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.LemKineticUpperPhysicalCover
public import GeometricKineticEK.Helper.Wells.LemKineticUpperThermalSubsolution
public import GeometricKineticEK.Helper.Wells.EqKineticUpperUnit
public import GeometricKineticEK.Helper.Wells.EqKineticUpperNorm
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Physical kinetic supremum bound -/

@[expose] public section

open MeasureTheory Set Filter
open Topology
open scoped ENNReal

namespace GKEK.Internal.Wells

private theorem kineticUpperDisplay_phaseNorm_le_components {d : ℕ}
    (x : GKEK.Phase d) : ‖x‖ ≤ ‖x.q‖ + ‖x.p‖ := by
  have hsq : ‖x‖ ^ 2 = ‖x.q‖ ^ 2 + ‖x.p‖ ^ 2 := by
    simpa [GKEK.Phase.q, GKEK.Phase.p] using WithLp.prod_norm_sq_eq_of_L2 x
  have hq : 0 ≤ ‖x.q‖ := norm_nonneg _
  have hp : 0 ≤ ‖x.p‖ := norm_nonneg _
  have hx : 0 ≤ ‖x‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖x‖ - (‖x.q‖ + ‖x.p‖)), mul_nonneg hq hp]

private theorem kineticUpperDisplay_timePhaseNorm_le {d : ℕ}
    (z : ℝ × GKEK.Phase d) : ‖z‖ ≤ ‖z.1‖ + ‖z.2‖ := by
  rw [norm_prod_le_iff]
  exact ⟨le_add_of_nonneg_right (norm_nonneg _),
    le_add_of_nonneg_left (norm_nonneg _)⟩

private theorem kineticUpperDisplay_unitCylinder_bounded {d : ℕ} :
    Bornology.IsBounded (kineticUpperCylinder (d := d) 1) := by
  apply (Metric.isBounded_iff_subset_closedBall (0 : ℝ × GKEK.Phase d)).2
  refine ⟨3, ?_⟩
  intro z hz
  change 1 / 8 - (1 : ℝ) ^ 2 < z.1 ∧ z.1 < 1 / 8 ∧
    ‖z.2.q‖ < (1 : ℝ) ^ 3 ∧ ‖z.2.p‖ < 1 at hz
  rcases hz with ⟨htlo, hthi, hq, hp⟩
  have htime : ‖z.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hphase : ‖z.2‖ ≤ 2 := by
    calc
      ‖z.2‖ ≤ ‖z.2.q‖ + ‖z.2.p‖ := kineticUpperDisplay_phaseNorm_le_components z.2
      _ ≤ 2 := by linarith
  have hnorm : ‖z‖ ≤ 3 := by
    calc
      ‖z‖ ≤ ‖z.1‖ + ‖z.2‖ := kineticUpperDisplay_timePhaseNorm_le z
      _ ≤ 3 := by linarith
  simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm

private theorem kineticUpperDisplay_eLpNorm_toReal {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : MemLp f (2 : ℝ≥0∞) μ) :
    (eLpNorm f 2 μ).toReal = Real.sqrt (∫ x, |f x| ^ 2 ∂μ) := by
  have hform : eLpNorm f 2 μ =
      ENNReal.ofReal (Real.sqrt (∫ x, |f x| ^ 2 ∂μ)) := by
    rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top]
    congr 1
    norm_num [Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs]
  rw [hform, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

private theorem kineticUpperDisplay_continuous_bound {d : ℕ}
    (D : Set (GKEK.Phase d)) (hDopen : IsOpen D)
    (f : GKEK.Phase d → ℝ) (hcont : ContinuousOn f D) (b : ℝ)
    (hae : ∀ᵐ x ∂(volume.restrict D), f x ≤ b) :
    ∀ x ∈ D, f x ≤ b := by
  intro x hx
  by_contra hnot
  have hgt : b < f x := lt_of_not_ge hnot
  have hDnhds : D ∈ 𝓝 x := hDopen.mem_nhds hx
  have hgtNhds : {y | b < f y} ∈ 𝓝 x :=
    (hcont.continuousAt (hDopen.mem_nhds hx)).eventually (Ioi_mem_nhds hgt)
  rcases Metric.mem_nhds_iff.mp (inter_mem hDnhds hgtNhds) with
    ⟨r, hr, hball⟩
  have hballD : Metric.ball x r ⊆ D := fun y hy => (hball hy).1
  have hballBad : Metric.ball x r ⊆ {y | ¬ f y ≤ b} := by
    intro y hy
    exact not_le_of_gt (hball hy |>.2)
  have hbadNull : (volume.restrict D) {y | ¬ f y ≤ b} = 0 := by
    rw [ae_iff] at hae
    exact hae
  have hballNull : (volume.restrict D) (Metric.ball x r) = 0 :=
    measure_mono_null hballBad hbadNull
  have hballVolume : volume (Metric.ball x r) =
      (volume.restrict D) (Metric.ball x r) := by
    rw [MeasureTheory.Measure.restrict_apply (Metric.isOpen_ball.measurableSet)]
    rw [Set.inter_eq_left.mpr hballD]
  have hxinter : x ∈ interior (Metric.ball x r) := by
    rw [Metric.isOpen_ball.interior_eq]
    exact Metric.mem_ball_self hr
  have hballPos : 0 < volume (Metric.ball x r) :=
    MeasureTheory.Measure.measure_pos_of_nonempty_interior volume ⟨x, hxinter⟩
  rw [hballVolume, hballNull] at hballPos
  exact (lt_irrefl 0) hballPos

private theorem kineticUpperDisplay_phaseZero_eq_zero (x : GKEK.Phase 0) :
    x = 0 := by
  apply WithLp.ofLp_injective 2
  exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

private theorem kineticUpperDisplay_phaseZero_volume :
    (volume : Measure (GKEK.Phase 0)) = Measure.dirac 0 := by
  have hpos : (volume : Measure (GKEK.Pos 0)) = Measure.dirac 0 := by
    change (volume : Measure (EuclideanSpace ℝ (Fin 0))) = _
    exact volume_euclideanSpace_eq_dirac (ι := Fin 0)
  calc
    (volume : Measure (GKEK.Phase 0)) =
        Measure.map (WithLp.toLp 2)
          (volume : Measure (GKEK.Pos 0 × GKEK.Pos 0)) :=
      (WithLp.volume_preserving_toLp (GKEK.Pos 0) (GKEK.Pos 0)).map_eq.symm
    _ = Measure.map (WithLp.toLp 2)
          ((volume : Measure (GKEK.Pos 0)).prod
            (volume : Measure (GKEK.Pos 0))) := by
      rw [Measure.volume_eq_prod]
    _ = Measure.dirac 0 := by
      rw [hpos, Measure.dirac_prod_dirac, Measure.map_dirac]
      congr 1

set_option linter.unusedVariables false in
private theorem kineticUpperDisplay_zeroDim
    (U : GKEK.Pos 0 → ℝ) (hU_lip : LocallyLipschitz U)
    (γ : ℝ) (hγ : 0 < γ) (D₀ D₁ : Set (GKEK.Phase 0))
    (hD₀_open : IsOpen D₀) (hD₁_open : IsOpen D₁)
    (hD₀_bounded : Bornology.IsBounded D₀)
    (hD₁_bounded : Bornology.IsBounded D₁)
    (hD₀compact : IsCompact (closure D₀)) (hD₀D₁ : closure D₀ ⊆ D₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ (κ w : GKEK.Phase 0 → ℝ),
        GKEK.EssentiallyBoundedOn volume D₁ κ →
        GKEK.EssentiallyBoundedOn volume D₁ w →
        (∀ᵐ x ∂(volume.restrict D₁), 0 ≤ κ x) →
        (∀ᵐ x ∂(volume.restrict D₁), 0 ≤ w x) →
        GKEK.MomentumSobolevOn D₁ w →
        ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
          GKEK.WeakNegativeGeneratorEquationOn .adjoint D₁ U γ ε w
            (fun x => -κ x * w x) →
          let B := C * ε ^ (-(3 * ((0 : ℕ) : ℝ) / 2)) *
            Real.sqrt (∫ x in D₁, w x ^ 2 ∂volume)
          (∀ᵐ x ∂(volume.restrict D₀), w x ≤ B) ∧
            ∀ wrep : GKEK.Phase 0 → ℝ, ContinuousOn wrep D₀ →
              wrep =ᵐ[volume.restrict D₀] w → ∀ x ∈ D₀, wrep x ≤ B := by
  refine ⟨1, by norm_num, 1, by norm_num, by norm_num, ?_⟩
  intro κ w hκbounded hWbounded hκnonneg hWnonneg hSobolev ε hε hεsmall hEq
  by_cases hD₀empty : D₀ = ∅
  · dsimp
    constructor
    · simp [hD₀empty]
    · intro wrep hcont hrep x hx
      simp [hD₀empty] at hx
  · have hD₀nonempty : D₀.Nonempty := Set.nonempty_iff_ne_empty.mpr hD₀empty
    obtain ⟨x₀, hx₀⟩ := hD₀nonempty
    have hD₀univ : D₀ = Set.univ := Set.eq_univ_iff_forall.mpr fun x => by
      have hxx : x = x₀ := by
        calc
          x = 0 := kineticUpperDisplay_phaseZero_eq_zero x
          _ = x₀ := (kineticUpperDisplay_phaseZero_eq_zero x₀).symm
      simpa [hxx] using hx₀
    have hD₁univ : D₁ = Set.univ := Set.eq_univ_iff_forall.mpr fun x => by
      apply hD₀D₁
      have hxD₀ : x ∈ D₀ := by rw [hD₀univ]; simp
      exact subset_closure hxD₀
    have hWnonnegVolume : ∀ᵐ x ∂volume, 0 ≤ w x := by
      simpa [hD₁univ] using hWnonneg
    have hWbadNull : (Measure.dirac (0 : GKEK.Phase 0))
        {x | ¬ 0 ≤ w x} = 0 := by
      rw [← kineticUpperDisplay_phaseZero_volume]
      exact ae_iff.mp hWnonnegVolume
    have hW₀ : 0 ≤ w 0 := by
      by_contra hnot
      have hbadOne : (Measure.dirac (0 : GKEK.Phase 0)) {x | ¬ 0 ≤ w x} = 1 :=
        Measure.dirac_apply_of_mem hnot
      rw [hWbadNull] at hbadOne
      norm_num at hbadOne
    have hIntegral : ∫ x in D₁, w x ^ 2 ∂volume = w 0 ^ 2 := by
      rw [hD₁univ, kineticUpperDisplay_phaseZero_volume]
      simp
    have hBound : Real.sqrt (∫ x in D₁, w x ^ 2 ∂volume) = w 0 := by
      rw [hIntegral, Real.sqrt_sq_eq_abs, abs_of_nonneg hW₀]
    dsimp
    refine ⟨?_, ?_⟩
    · filter_upwards [] with x
      rw [kineticUpperDisplay_phaseZero_eq_zero x]
      simp [hBound]
    · intro wrep hcont hrep x hx
      have hrepVolume : wrep =ᵐ[volume] w := by
        simpa [hD₀univ] using hrep
      have hrepBadNull : (Measure.dirac (0 : GKEK.Phase 0))
          {y | wrep y ≠ w y} = 0 := by
        rw [← kineticUpperDisplay_phaseZero_volume]
        exact ae_iff.mp hrepVolume
      have hrep₀ : wrep 0 = w 0 := by
        by_contra hne
        have hbadOne : (Measure.dirac (0 : GKEK.Phase 0))
            {y | wrep y ≠ w y} = 1 :=
          Measure.dirac_apply_of_mem hne
        rw [hrepBadNull] at hbadOne
        norm_num at hbadOne
      rw [kineticUpperDisplay_phaseZero_eq_zero x, hrep₀]
      simp [hBound]

set_option linter.unusedVariables false in
private theorem kineticUpperDisplay_posDim {d : ℕ} (hd : 1 ≤ d)
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (γ : ℝ) (hγ : 0 < γ) (D₀ D₁ : Set (GKEK.Phase d))
    (hD₀_open : IsOpen D₀) (hD₁_open : IsOpen D₁)
    (hD₀_bounded : Bornology.IsBounded D₀)
    (hD₁_bounded : Bornology.IsBounded D₁)
    (hD₀compact : IsCompact (closure D₀)) (hD₀D₁ : closure D₀ ⊆ D₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ (κ w : GKEK.Phase d → ℝ),
        GKEK.EssentiallyBoundedOn volume D₁ κ →
        GKEK.EssentiallyBoundedOn volume D₁ w →
        (∀ᵐ x ∂(volume.restrict D₁), 0 ≤ κ x) →
        (∀ᵐ x ∂(volume.restrict D₁), 0 ≤ w x) →
        GKEK.MomentumSobolevOn D₁ w →
        ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
          GKEK.WeakNegativeGeneratorEquationOn .adjoint D₁ U γ ε w
            (fun x => -κ x * w x) →
          let B := C * ε ^ (-(3 * (d : ℝ) / 2)) *
            Real.sqrt (∫ x in D₁, w x ^ 2 ∂volume)
          (∀ᵐ x ∂(volume.restrict D₀), w x ≤ B) ∧
            ∀ wrep : GKEK.Phase d → ℝ, ContinuousOn wrep D₀ →
              wrep =ᵐ[volume.restrict D₀] w → ∀ x ∈ D₀, wrep x ≤ B := by
  obtain ⟨εs, Bstar, hεsle, hεspos, hBstar, hthermal⟩ :=
    kinetic_upper_thermal_subsolution U hU_lip D₀ D₁ hD₀_open hD₁_open
      hD₁_bounded hD₀compact hD₀D₁ γ hγ
  obtain ⟨εn, hεnpos, hεnle, hnorm⟩ :=
    kinetic_upper_norm U hU_lip γ hγ D₀ D₁ hD₀_open hD₁_open
      hD₁_bounded hD₀compact hD₀D₁
  obtain ⟨Cunit, hCunit, hunit⟩ := kinetic_upper_unit hd γ Bstar hγ hBstar
  refine ⟨Cunit, hCunit, min εs εn, lt_min hεspos hεnpos,
    (min_le_left _ _).trans hεsle, ?_⟩
  intro κ w hκbounded hWbounded hκnonneg hWnonneg hSobolev ε hε hεsmall hEq
  have hSobolev' := hSobolev
  obtain ⟨G, hG⟩ := hSobolev
  have hsmallN : ε ≤ εn := hεsmall.trans (min_le_right _ _)
  have hsmallS : ε ≤ εs := hεsmall.trans (min_le_left _ _)
  have hI : ∀ x₀ ∈ closure D₀,
      (∫ z in kineticUpperCylinder (d := d) 1,
        (w (thermalRescaling x₀ 1 ε (Or.inl rfl) hε
          (le_trans hsmallN hεnle) z).2) ^ 2 ∂volume) ≤
        ε ^ (-(3 * (d : ℝ))) * ∫ x in D₁, w x ^ 2 ∂volume := by
    intro x₀ hx₀
    exact hnorm w κ hWbounded hκbounded hWnonneg hκnonneg hSobolev'
      ε hε hsmallN hEq x₀ hx₀
  let M : ℝ := ε ^ (-(3 * (d : ℝ) / 2)) *
    Real.sqrt (∫ x in D₁, w x ^ 2 ∂volume)
  let V : GKEK.Phase d → Set (GKEK.Phase d) := fun x₀ =>
    Set.image (fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2)
      (Metric.ball x₀.q (ε ^ 2 / 16) ×ˢ Metric.ball x₀.p (ε / 2))
  have hV : ∀ x₀, V x₀ = Set.image
      (fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2)
      (Metric.ball x₀.q (ε ^ 2 / 16) ×ˢ Metric.ball x₀.p (ε / 2)) := by
    intro x₀
    rfl
  have hlocal : ∀ x₀ ∈ closure D₀, ∀ᵐ z ∂(volume.restrict
      (kineticUpperCylinder (d := d) (1 / 2))),
      w (thermalRescaling x₀ 1 ε (Or.inl rfl) hε
        (le_trans hsmallS hεsle) z).2 ≤ Cunit * M := by
    intro x₀ hx₀
    let Φ := thermalRescaling x₀ 1 ε (Or.inl rfl) hε
      (le_trans hsmallS hεsle)
    let Z : ℝ × GKEK.Phase d → ℝ := fun z => w (Φ z).2
    let B : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
      gradient U (Φ z).2.q - γ • (Φ z).2.p
    have hthermalHere := hthermal x₀ hx₀ ε hε hsmallS κ w hκnonneg
      hκbounded hWnonneg hWbounded G hG hEq
    have hBbound : ∀ᵐ z ∂(volume.restrict
        (kineticUpperCylinder (d := d) 1)), ‖B z‖ ≤ Bstar := by
      simpa [B, Φ] using hthermalHere.1
    have hsub : GKEK.IsKineticCylinderUpperBoundSubsolution 1 (by norm_num)
        (1 / 8, (0 : GKEK.Phase d)) γ 1 B Z := by
      simpa [B, Z, Φ] using hthermalHere.2
    have hess : essSup (fun z => Z z)
        (volume.restrict (kineticUpperCylinder (d := d) (1 / 2))) ≤
        Cunit * (eLpNorm Z 2
          (volume.restrict (kineticUpperCylinder (d := d) 1))).toReal :=
      hunit B Z hBbound hsub
    rcases hsub with ⟨_, G₀, _, hZbdd, _, _, _⟩
    have hQfinite : volume (kineticUpperCylinder (d := d) 1) < ∞ :=
      Bornology.IsBounded.measure_lt_top kineticUpperDisplay_unitCylinder_bounded
    set_option linter.style.haveILetI false in
    haveI kineticUpperDisplayFiniteCylinder :
        IsFiniteMeasure (volume.restrict (kineticUpperCylinder (d := d) 1)) :=
      isFiniteMeasure_restrict.2 hQfinite.ne
    have hQsub : kineticUpperCylinder (d := d) 1 ⊆
        GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (1 / 8, (0 : GKEK.Phase d)) := by
      intro z hz
      rw [kineticUpperCylinder_eq_kineticOpenCylinder 1 (by norm_num)] at hz
      simp only [GKEK.kineticOpenCylinder, GKEK.kineticCylinder,
        Set.mem_ofPred_eq] at hz ⊢
      exact ⟨hz.1, hz.2.1.le, hz.2.2.1, hz.2.2.2⟩
    have hZmemTop : MemLp Z ⊤
        (volume.restrict (kineticUpperCylinder (d := d) 1)) :=
      hZbdd.mono_measure (MeasureTheory.Measure.restrict_mono hQsub le_rfl)
    have hZmem : MemLp Z 2
        (volume.restrict (kineticUpperCylinder (d := d) 1)) :=
      hZmemTop.mono_exponent (by norm_num)
    have hLpBound : (eLpNorm Z 2
        (volume.restrict (kineticUpperCylinder (d := d) 1))).toReal ≤ M := by
      dsimp [M]
      rw [kineticUpperDisplay_eLpNorm_toReal hZmem]
      have hIntegralBound :
          (∫ z in kineticUpperCylinder (d := d) 1, |Z z| ^ 2 ∂volume) ≤
            ε ^ (-(3 * (d : ℝ))) * ∫ x in D₁, w x ^ 2 ∂volume := by
        simpa [Z, Φ, sq_abs] using hI x₀ hx₀
      have hroot := Real.sqrt_le_sqrt hIntegralBound
      calc
        _ ≤ Real.sqrt (ε ^ (-(3 * (d : ℝ))) *
            ∫ x in D₁, w x ^ 2 ∂volume) := hroot
        _ = ε ^ (-(3 * (d : ℝ) / 2)) *
            Real.sqrt (∫ x in D₁, w x ^ 2 ∂volume) := by
          rw [Real.sqrt_mul (Real.rpow_nonneg hε.le _)]
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hε.le]
          congr 1
          ring
    have hZmemSmall : MemLp Z ⊤
        (volume.restrict (kineticUpperCylinder (d := d) (1 / 2))) :=
      hZmemTop.mono_measure (MeasureTheory.Measure.restrict_mono
        kinetic_upper_cylinder_properties.2 le_rfl)
    have hupper : IsBoundedUnder (· ≤ ·)
        (ae (volume.restrict (kineticUpperCylinder (d := d) (1 / 2))))
        (fun z => Z z) := by
      refine ⟨lpNorm Z ⊤
        (volume.restrict (kineticUpperCylinder (d := d) (1 / 2))), ?_⟩
      change ∀ᶠ z in map Z
        (ae (volume.restrict (kineticUpperCylinder (d := d) (1 / 2)))),
          z ≤ lpNorm Z ⊤
            (volume.restrict (kineticUpperCylinder (d := d) (1 / 2)))
      rw [eventually_map]
      filter_upwards [ae_le_lpNorm_exponent_top hZmemSmall] with z hz
      exact (le_abs_self (Z z)).trans hz
    have hpoint := ae_le_essSup hupper
    filter_upwards [hpoint] with z hz
    have hess' : essSup (fun z => Z z)
        (volume.restrict (kineticUpperCylinder (d := d) (1 / 2))) ≤ Cunit * M :=
      hess.trans (mul_le_mul_of_nonneg_left hLpBound hCunit)
    have hz' := hz.trans hess'
    simpa [Z, Φ, M] using hz'
  have hae := (kinetic_upper_physical_cover ε hε
      (le_trans hsmallS hεsle) D₀ hD₀compact w (Cunit * M)
      (mul_nonneg hCunit (mul_nonneg (Real.rpow_nonneg hε.le _)
        (Real.sqrt_nonneg _))) V hV hlocal).2
  change (∀ᵐ x ∂(volume.restrict D₀), w x ≤ Cunit * M) at hae
  have hB_eq : Cunit * M =
      Cunit * ε ^ (-(3 * (d : ℝ) / 2)) *
        Real.sqrt (∫ x in D₁, w x ^ 2 ∂volume) := by
    simp [M, mul_assoc]
  refine ⟨?_, ?_⟩
  · simpa only [hB_eq] using hae
  · intro wrep hcont hrep x hx
    have haeRep : ∀ᵐ y ∂(volume.restrict D₀), wrep y ≤ Cunit * M := by
      filter_upwards [hae, hrep] with y hy heq
      rw [heq]
      exact hy
    have hpoint := kineticUpperDisplay_continuous_bound D₀ hD₀_open
      wrep hcont (Cunit * M) haeRep
    calc
      wrep x ≤ Cunit * M := hpoint x hx
      _ = Cunit * ε ^ (-(3 * (d : ℝ) / 2)) *
          Real.sqrt (∫ x in D₁, w x ^ 2 ∂volume) := hB_eq

/-- Equation (eq:kinetic-upper): the penalty-uniform physical supremum estimate, obtained from
thermal rescaling, the unit-cylinder estimate, and a finite cover of the compact closure. -/
theorem kinetic_upper_display {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (γ : ℝ) (hγ : 0 < γ) (D₀ D₁ : Set (GKEK.Phase d))
    (hD₀_open : IsOpen D₀) (hD₁_open : IsOpen D₁)
    (hD₀_bounded : Bornology.IsBounded D₀)
    (hD₁_bounded : Bornology.IsBounded D₁)
    (hD₀compact : IsCompact (closure D₀)) (hD₀D₁ : closure D₀ ⊆ D₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ (κ w : GKEK.Phase d → ℝ),
        GKEK.EssentiallyBoundedOn volume D₁ κ →
        GKEK.EssentiallyBoundedOn volume D₁ w →
        (∀ᵐ x ∂(volume.restrict D₁), 0 ≤ κ x) →
        (∀ᵐ x ∂(volume.restrict D₁), 0 ≤ w x) →
        GKEK.MomentumSobolevOn D₁ w →
        ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
          GKEK.WeakNegativeGeneratorEquationOn .adjoint D₁ U γ ε w
            (fun x => -κ x * w x) →
          let B := C * ε ^ (-(3 * (d : ℝ) / 2)) *
            Real.sqrt (∫ x in D₁, w x ^ 2 ∂volume)
          (∀ᵐ x ∂(volume.restrict D₀), w x ≤ B) ∧
            ∀ wrep : GKEK.Phase d → ℝ, ContinuousOn wrep D₀ →
              wrep =ᵐ[volume.restrict D₀] w → ∀ x ∈ D₀, wrep x ≤ B := by
  by_cases hd0 : d = 0
  · subst d
    exact kineticUpperDisplay_zeroDim U hU_lip γ hγ D₀ D₁ hD₀_open hD₁_open
      hD₀_bounded hD₁_bounded hD₀compact hD₀D₁
  · have hd : 1 ≤ d := by omega
    exact kineticUpperDisplay_posDim hd U hU_lip γ hγ D₀ D₁ hD₀_open hD₁_open
      hD₀_bounded hD₁_bounded hD₀compact hD₀D₁

end GKEK.Internal.Wells

end
