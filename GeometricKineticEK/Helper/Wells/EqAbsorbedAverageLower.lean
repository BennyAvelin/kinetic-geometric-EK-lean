/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.PropAbsorbedDecayComparison
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Lower bound for the absorbed time average -/

@[expose] public noncomputable section

open MeasureTheory Set Topology
open scoped ENNReal

namespace GKEK.Internal.Wells

/-- Equation (eq:absorbed-average-lower). The comparison theorem supplies one positive-time
continuous representative that is nonincreasing, and its integral agrees almost everywhere with the
time integral of the given Cauchy solution. -/
theorem absorbed_average_lower {d : ℕ} (hd : 0 < d)
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (q_a q_b : GKEK.Pos d)
    (hqa_min : IsLocalMin U q_a) (hqb_min : IsLocalMin U q_b)
    (hqab : q_a ≠ q_b)
    (hminima : ∀ q, IsLocalMin U q → q = q_a ∨ q = q_b)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hε_le : ε ≤ 1)
    (_lam : ℝ) (A B : Set (GKEK.Phase d))
    (hA_closed : IsClosed A) (hB_closed : IsClosed B)
    (hAB : Disjoint A B) (R : ℝ)
    (hR : max (U q_a) (U q_b) < R)
    (varpi : ℝ → GKEK.Phase d → ℝ)
    (hvarpi : GKEK.Internal.Wells.kineticCauchySolution .forward U hU_lip
      hU_nonneg hU_confined γ hγ ε hε (fun _ => 1) (fun _ => 0)
      (fun x => Set.indicator (interior A ∪ interior B) (fun _ => (1 : ℝ)) x +
        Set.indicator {x | R ≤ GKEK.ham U x} (fun _ => (1 : ℝ)) x) varpi) :
    ∀ t τ, 0 ≤ t → 0 < τ →
      let W : GKEK.Phase d → ℝ := fun x =>
        ∫ s in Set.Icc t (t + τ), varpi s x ∂volume
      ENNReal.ofReal τ * eLpNorm (varpi (t + τ)) 2 (GKEK.gibbs U ε) ≤
        eLpNorm W 2 (GKEK.gibbs U ε) := by
  classical
  have hvarpi_cmp : GKEK.Internal.Wells.kineticCauchySolution .forward U hU_lip
      hU_nonneg hU_confined γ hγ ε hε (fun _ => 1) (fun _ => 0)
      (fun x => (1 : ℝ) * Set.indicator (interior A ∪ interior B)
          (fun _ => (1 : ℝ)) x +
        Set.indicator {x | R ≤ GKEK.ham U x} (fun _ => (1 : ℝ)) x) varpi := by
    simpa only [one_mul] using hvarpi
  have hcmp := absorbed_decay_comparison hd U hU_lip hU_nonneg hU_confined
    q_a q_b hqa_min hqb_min hqab hminima γ ε hγ hε hε_le A B hA_closed
    hB_closed hAB R hR varpi hvarpi_cmp
  obtain ⟨rep, ⟨hrep_cont, hrep_ae, hrep_init, hrep_ae_bounds,
    hrep_bounds, hrep_antitone, _⟩, _⟩ := hcmp
  intro t τ ht hτ
  let W : GKEK.Phase d → ℝ := fun x =>
    ∫ s in Set.Icc t (t + τ), varpi s x ∂volume
  let D : Set (ℝ × GKEK.Phase d) := Set.Ioi 0 ×ˢ Set.univ
  let V : ℝ × GKEK.Phase d → ℝ := fun z => rep z.1 z.2
  let F : ℝ × GKEK.Phase d → ℝ := fun z => varpi z.1 z.2
  have hvarpi_strip := hvarpi
  have hDmeas : MeasurableSet D := by
    simp only [D]
    exact isOpen_Ioi.measurableSet.prod MeasurableSet.univ
  have hV_cont : ContinuousOn V D := by
    apply hrep_cont.mono
    rintro ⟨s, x⟩ hs
    exact ⟨hs.1, Set.mem_univ _⟩
  have hV_sub : Measurable (fun z : D => V z.1) := by
    exact hV_cont.domRestrict.measurable
  obtain ⟨Vext, hVext_meas, hVext_eq⟩ :=
    (MeasurableEmbedding.subtype_coe hDmeas).exists_measurable_extend
      hV_sub (fun _ => ⟨0⟩)
  have hstrip : ∀ T : ℝ, 0 < T →
      GKEK.IsKineticCauchySolution .forward U γ ε T (fun _ => 1) (fun _ => 0)
        (fun x => Set.indicator (interior A ∪ interior B) (fun _ => (1 : ℝ)) x +
          Set.indicator {x | R ≤ GKEK.ham U x} (fun _ => (1 : ℝ)) x) varpi := by
    unfold GKEK.Internal.Wells.kineticCauchySolution at hvarpi_strip
    exact hvarpi_strip.2.2.2.2.2.2.2
  let Tstrip : ℝ := t + τ + 1
  have hTstrip : 0 < Tstrip := by dsimp [Tstrip]; linarith
  have hsol := hstrip Tstrip hTstrip
  have hGibbs_le_volume : GKEK.gibbs U ε ≤ volume := by
    change volume.withDensity
      (fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)) ≤ volume
    calc
      _ ≤ volume.withDensity (fun _ : GKEK.Phase d => (1 : ℝ≥0∞)) := by
        apply withDensity_mono
        filter_upwards [] with x
        apply ENNReal.ofReal_le_one.mpr
        change Real.exp (-GKEK.ham U x / ε) ≤ 1
        rw [Real.exp_le_one_iff]
        have hham : 0 ≤ GKEK.ham U x := by
          rw [GKEK.ham]
          exact add_nonneg (hU_nonneg x.q) (by positivity)
        have hquot : 0 ≤ GKEK.ham U x / ε := div_nonneg hham hε.le
        rw [neg_div]
        linarith
      _ = volume := withDensity_one
  let μt : Measure ℝ := volume.restrict (Set.Ioo t (t + τ))
  let μ : Measure (ℝ × GKEK.Phase d) := μt.prod (GKEK.gibbs U ε)
  have hstrip_subset : Set.Ioo t (t + τ) ×ˢ
      (Set.univ : Set (GKEK.Phase d)) ⊆ Set.Icc 0 Tstrip ×ˢ
      (Set.univ : Set (GKEK.Phase d)) := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    exact ⟨⟨le_trans ht (le_of_lt hs.1), by dsimp [Tstrip]; linarith [hs.2]⟩,
      Set.mem_univ _⟩
  have hμle : μ ≤ volume.restrict (Set.Icc 0 Tstrip ×ˢ
      (Set.univ : Set (GKEK.Phase d))) := by
    calc
      μ ≤ (volume.restrict (Set.Ioo t (t + τ))).prod volume :=
        Measure.prod_mono le_rfl hGibbs_le_volume
      _ = volume.restrict (Set.Ioo t (t + τ) ×ˢ Set.univ) := by
        simpa [Measure.volume_eq_prod] using
          (Measure.prod_restrict (μ := volume) (ν := volume)
            (Set.Ioo t (t + τ)) (Set.univ : Set (GKEK.Phase d)))
      _ ≤ volume.restrict (Set.Icc 0 Tstrip ×ˢ (Set.univ : Set (GKEK.Phase d))) :=
        Measure.restrict_mono_set volume hstrip_subset
  have hraw_aesm : AEStronglyMeasurable F μ := by
    change AEStronglyMeasurable (Function.uncurry varpi) μ
    exact hsol.bounded.mono_measure hμle |>.aestronglyMeasurable
  let Fm : ℝ × GKEK.Phase d → ℝ := hraw_aesm.mk F
  have hFm_meas : Measurable Fm := hraw_aesm.measurable_mk
  have hraw_Fm : F =ᵐ[μ] Fm := hraw_aesm.ae_eq_mk
  set_option linter.style.haveILetI false in
  haveI instEqAbsorbedAverageGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  have hraw_Fm_time : ∀ᵐ s ∂μt,
      (fun x => varpi s x) =ᵐ[GKEK.gibbs U ε] (fun x => Fm (s, x)) := by
    have h := Measure.ae_ae_eq_curry_of_prod hraw_Fm
    filter_upwards [h] with s hs
    filter_upwards [hs] with x hx
    change varpi s x = Fm (s, x) at hx
    exact hx
  have hFm_rep_time : ∀ᵐ s ∂μt,
      ∀ᵐ x ∂GKEK.gibbs U ε, Fm (s, x) = rep s x := by
    filter_upwards [hraw_Fm_time, ae_restrict_mem measurableSet_Ioo] with s hFm hs
    have hspos : 0 < s := lt_of_le_of_lt ht hs.1
    filter_upwards [hFm, hrep_ae s hspos] with x hFm hrep
    exact hFm.symm.trans hrep.symm
  have hEq_meas : MeasurableSet {z | Fm z = Vext z} :=
    measurableSet_eq_fun hFm_meas hVext_meas
  have hEq_time : ∀ᵐ s ∂(volume.restrict (Set.Ioo t (t + τ))),
      ∀ᵐ x ∂GKEK.gibbs U ε, Fm (s, x) = Vext (s, x) := by
    filter_upwards [hFm_rep_time, ae_restrict_mem measurableSet_Ioo] with s hEq hs
    filter_upwards [hEq] with x hx
    have hz : (s, x) ∈ D := ⟨lt_of_le_of_lt ht hs.1, Set.mem_univ _⟩
    have hVval : Vext (s, x) = rep s x := congrFun hVext_eq ⟨(s, x), hz⟩
    rw [hVval]
    exact hx
  have hEq_x_time : ∀ᵐ x ∂GKEK.gibbs U ε,
      ∀ᵐ s ∂μt, Fm (s, x) = Vext (s, x) :=
    (Measure.ae_ae_comm hEq_meas).mp hEq_time
  let Hraw : ℝ × GKEK.Phase d → ℝ≥0∞ := fun z => ‖F z - Fm z‖ₑ
  have hHraw_aem : AEMeasurable Hraw μ := by
    exact (hraw_aesm.sub hFm_meas.aestronglyMeasurable).eNorm
  have hHraw_aesm : AEStronglyMeasurable Hraw μ := hHraw_aem.aestronglyMeasurable
  have hHraw_zero : Hraw =ᵐ[μ] 0 := by
    filter_upwards [hraw_Fm] with z hz
    simp [Hraw, hz]
  have hHraw_total : ∫⁻ z, Hraw z ∂μ = 0 :=
    lintegral_eq_zero_of_ae_eq_zero hHraw_zero
  have hHraw_swap_aem : AEMeasurable
      (fun z : GKEK.Phase d × ℝ => Hraw z.swap)
      ((GKEK.gibbs U ε).prod μt) := hHraw_aem.prod_swap
  have hHraw_iterated :
      ∫⁻ x, ∫⁻ s, Hraw (s, x) ∂μt ∂GKEK.gibbs U ε = 0 := by
    calc
      ∫⁻ x, ∫⁻ s, Hraw (s, x) ∂μt ∂GKEK.gibbs U ε =
          ∫⁻ z, Hraw z.swap ∂(GKEK.gibbs U ε).prod μt := by
        symm
        exact lintegral_prod _ hHraw_swap_aem
      _ = ∫⁻ z, Hraw z ∂μ := by
        simpa [μ, μt] using
          (lintegral_prod_swap (μ := μt) (ν := GKEK.gibbs U ε) Hraw)
      _ = 0 := hHraw_total
  have hHraw_inner_aem : AEMeasurable
      (fun x => ∫⁻ s, Hraw (s, x) ∂μt) (GKEK.gibbs U ε) :=
    hHraw_aem.lintegral_prod_left'
  have hHraw_inner_zero :
      (fun x => ∫⁻ s, Hraw (s, x) ∂μt) =ᵐ[GKEK.gibbs U ε] 0 :=
    (lintegral_eq_zero_iff' hHraw_inner_aem).mp hHraw_iterated
  have hHraw_sections := hHraw_aesm.prodMk_right
  have hraw_Fm_x_time : ∀ᵐ x ∂GKEK.gibbs U ε,
      (fun s => varpi s x) =ᵐ[μt] (fun s => Fm (s, x)) := by
    filter_upwards [hHraw_inner_zero, hHraw_sections] with x hx hsec
    have hz : (fun s => Hraw (s, x)) =ᵐ[μt] 0 :=
      (lintegral_eq_zero_iff' hsec.aemeasurable).mp hx
    filter_upwards [hz] with s hs
    have hsub : F (s, x) - Fm (s, x) = 0 := by
      simpa [Hraw] using hs
    change varpi s x = Fm (s, x)
    exact sub_eq_zero.mp hsub
  have hraw_rep_x_time : ∀ᵐ x ∂GKEK.gibbs U ε,
      (fun s => varpi s x) =ᵐ[μt] (fun s => rep s x) := by
    filter_upwards [hraw_Fm_x_time, hEq_x_time] with x hraw hrep
    filter_upwards [hraw, hrep, ae_restrict_mem measurableSet_Ioo] with s hraw hrep hs
    have hz : (s, x) ∈ D := ⟨lt_of_le_of_lt ht hs.1, Set.mem_univ _⟩
    have hVval : Vext (s, x) = rep s x := congrFun hVext_eq ⟨(s, x), hz⟩
    rw [hVval] at hrep
    exact hraw.trans hrep
  have hW_ae : W =ᵐ[GKEK.gibbs U ε]
      (fun x => ∫ s in Set.Icc t (t + τ), rep s x ∂volume) := by
    filter_upwards [hraw_rep_x_time] with x hraw_rep
    calc
      W x = ∫ s in Set.Ioo t (t + τ), varpi s x ∂volume := by
        simp [W, integral_Icc_eq_integral_Ioo]
      _ = ∫ s in Set.Ioo t (t + τ), rep s x ∂volume :=
        integral_congr_ae hraw_rep
      _ = ∫ s in Set.Icc t (t + τ), rep s x ∂volume := by
        simp [integral_Icc_eq_integral_Ioo]
  have havg_lower : ∀ x, τ * rep (t + τ) x ≤
      ∫ s in Set.Icc t (t + τ), rep s x ∂volume := by
    intro x
    have hanti : AntitoneOn (fun s => rep s x) (Set.Icc t (t + τ)) := by
      intro a ha b hb hab
      exact hrep_antitone x (Set.mem_Ici.mpr (le_trans ht ha.1))
        (Set.mem_Ici.mpr (le_trans ht hb.1)) hab
    have hint : IntegrableOn (fun s => rep s x) (Set.Icc t (t + τ)) volume :=
      hanti.integrableOn_of_measure_ne_top (isLeast_Icc (le_of_lt (lt_add_of_pos_right t hτ)))
        (isGreatest_Icc (le_of_lt (lt_add_of_pos_right t hτ)))
        measure_Icc_lt_top.ne measurableSet_Icc
    have hlow := setIntegral_ge_of_const_le_real (μ := volume)
      (s := Set.Icc t (t + τ)) measurableSet_Icc measure_Icc_lt_top.ne
      (f := fun s => rep s x) (c := rep (t + τ) x)
      (fun s hs => hanti (Set.mem_Icc.mp hs)
        ⟨le_of_lt (lt_add_of_pos_right t hτ), le_rfl⟩ (Set.mem_Icc.mp hs).2)
      hint
    have hvol : volume.real (Set.Icc t (t + τ)) = τ := by
      rw [Real.volume_real_Icc_of_le (le_of_lt (lt_add_of_pos_right t hτ))]
      ring
    simpa [hvol, smul_eq_mul, mul_comm] using hlow
  have hpoint : ∀ᵐ x ∂GKEK.gibbs U ε, τ * rep (t + τ) x ≤ W x := by
    filter_upwards [hW_ae] with x hx
    calc
      τ * rep (t + τ) x ≤ ∫ s in Set.Icc t (t + τ), rep s x ∂volume := havg_lower x
      _ = W x := hx.symm
  have hrep_final : (fun x => rep (t + τ) x) =ᵐ[GKEK.gibbs U ε] varpi (t + τ) :=
    hrep_ae (t + τ) (lt_of_le_of_lt ht (lt_add_of_pos_right t hτ))
  have hfinal_mem : MemLp (varpi (t + τ)) (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
    apply hsol.slice_L2
    constructor
    · exact le_of_lt (lt_of_le_of_lt ht (lt_add_of_pos_right t hτ))
    · dsimp [Tstrip]
      linarith
  have hscaled_meas : AEStronglyMeasurable
      (fun x => τ * rep (t + τ) x) (GKEK.gibbs U ε) := by
    have hraw := hfinal_mem.aestronglyMeasurable.const_smul τ
    apply hraw.congr
    filter_upwards [hrep_final.symm] with x hx
    simp [hx]
  have hnorm : eLpNorm (fun x => τ * rep (t + τ) x) 2 (GKEK.gibbs U ε) ≤
      eLpNorm W 2 (GKEK.gibbs U ε) :=
    eLpNorm_mono_ae (p := (2 : ℝ≥0∞)) hscaled_meas (hpoint.mono fun x hx => by
    have hleft : 0 ≤ τ * rep (t + τ) x :=
      mul_nonneg hτ.le
        (hrep_bounds (t + τ) (le_of_lt (lt_of_le_of_lt ht (lt_add_of_pos_right t hτ))) x).1
    have hright : 0 ≤ W x := le_trans hleft hx
    calc
      ‖τ * rep (t + τ) x‖ = τ * rep (t + τ) x := by
        rw [Real.norm_eq_abs, abs_of_nonneg hleft]
      _ ≤ W x := hx
      _ = ‖W x‖ := by rw [Real.norm_eq_abs, abs_of_nonneg hright])
  change ENNReal.ofReal τ * eLpNorm (varpi (t + τ)) 2 (GKEK.gibbs U ε) ≤
    eLpNorm W 2 (GKEK.gibbs U ε)
  calc
    ENNReal.ofReal τ * eLpNorm (varpi (t + τ)) 2 (GKEK.gibbs U ε) =
        eLpNorm (fun x => τ * rep (t + τ) x) 2 (GKEK.gibbs U ε) := by
      calc
        ENNReal.ofReal τ * eLpNorm (varpi (t + τ)) 2 (GKEK.gibbs U ε) =
            ‖τ‖ₑ * eLpNorm (varpi (t + τ)) 2 (GKEK.gibbs U ε) := by
          congr 1
          rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos hτ]
        _ = ‖τ‖ₑ * eLpNorm (rep (t + τ)) 2 (GKEK.gibbs U ε) := by
          rw [← eLpNorm_congr_ae hrep_final]
        _ = eLpNorm (τ • fun x => rep (t + τ) x) 2 (GKEK.gibbs U ε) :=
          (eLpNorm_const_smul τ (fun x => rep (t + τ) x) 2
            (GKEK.gibbs U ε)).symm
        _ = eLpNorm (fun x => τ * rep (t + τ) x) 2 (GKEK.gibbs U ε) := by
          congr 2
    _ ≤ eLpNorm W 2 (GKEK.gibbs U ε) := hnorm

end GKEK.Internal.Wells
