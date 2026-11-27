/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticLocalUpper
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticDivergenceFiniteWeight
public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution

/-! # Uniform kinetic local upper transfer -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Cauchy

private theorem phaseComponentNorm_le {d : ℕ} (x : Phase d) :
    ‖x.q‖ ≤ ‖x‖ ∧ ‖x.p‖ ≤ ‖x‖ := by
  exact ⟨by simpa [Phase.q, Phase.p] using
      (WithLp.norm_fst_le (p := 2) (α := Pos d) x),
    by simpa [Phase.q, Phase.p] using
      (WithLp.norm_snd_le (p := 2) (α := Pos d) x)⟩

private theorem phaseNorm_le_sum {d : ℕ} (x : Phase d) :
    ‖x‖ ≤ ‖x.q‖ + ‖x.p‖ := by
  have hn : ‖x‖ = √(‖x.q‖ ^ 2 + ‖x.p‖ ^ 2) := by
    simpa [Phase.q, Phase.p] using WithLp.prod_norm_eq_of_L2 x
  rw [hn, Real.sqrt_le_iff]
  constructor
  · positivity
  · have hmul : 0 ≤ ‖x.q‖ * ‖x.p‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith

private theorem kineticCylinder_phase_norm_bound {d : ℕ} {r : ℝ}
    (hr : 0 < r) (c z : ℝ × Phase d)
    (hz : z ∈ GKEK.kineticCylinder r hr c) :
    ‖z.2‖ ≤ 2*‖c.2‖ + r ^ 3 + r ^ 2 * ‖c.2.p‖ + r := by
  change c.1-r^2 < z.1 ∧ z.1 ≤ c.1 ∧
    ‖z.2.q-c.2.q-(z.1-c.1) • c.2.p‖ < r^3 ∧ ‖z.2.p-c.2.p‖ < r at hz
  rcases hz with ⟨ht, htop, hq, hp⟩
  have htime : ‖z.1-c.1‖ ≤ r^2 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hqsplit : z.2.q-c.2.q =
      (z.2.q-c.2.q-(z.1-c.1) • c.2.p) + (z.1-c.1) • c.2.p := by
    abel
  have hqdiff : ‖z.2.q-c.2.q‖ ≤ r^3+r^2*‖c.2.p‖ := by
    rw [hqsplit]
    calc
      ‖(z.2.q-c.2.q-(z.1-c.1) • c.2.p) + (z.1-c.1) • c.2.p‖ ≤
          ‖z.2.q-c.2.q-(z.1-c.1) • c.2.p‖ + ‖(z.1-c.1) • c.2.p‖ := norm_add_le _ _
      _ ≤ r^3+r^2*‖c.2.p‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add (le_of_lt hq)
          (mul_le_mul_of_nonneg_right htime (norm_nonneg _))
  have hpdiff : ‖z.2.p-c.2.p‖ ≤ r := le_of_lt hp
  have hccomp := phaseComponentNorm_le c.2
  have hqz : ‖z.2.q‖ ≤ ‖c.2‖+r^3+r^2*‖c.2.p‖ := by
    calc
      ‖z.2.q‖ = ‖(z.2.q-c.2.q)+c.2.q‖ := by congr 1; abel
      _ ≤ ‖z.2.q-c.2.q‖+‖c.2.q‖ := norm_add_le _ _
      _ ≤ r^3+r^2*‖c.2.p‖+‖c.2‖ := by linarith [hqdiff, hccomp.1]
      _ = ‖c.2‖+r^3+r^2*‖c.2.p‖ := by ring
  have hpz : ‖z.2.p‖ ≤ ‖c.2‖+r := by
    calc
      ‖z.2.p‖ = ‖(z.2.p-c.2.p)+c.2.p‖ := by congr 1; abel
      _ ≤ ‖z.2.p-c.2.p‖+‖c.2.p‖ := norm_add_le _ _
      _ ≤ r+‖c.2‖ := by linarith [hpdiff, hccomp.2]
      _ = ‖c.2‖+r := by ring
  calc
    ‖z.2‖ ≤ ‖z.2.q‖+‖z.2.p‖ := phaseNorm_le_sum _
    _ ≤ 2*‖c.2‖+r^3+r^2*‖c.2.p‖+r := by linarith [hqz, hpz]

private theorem continuous_le_of_ae_le_on_open
    {d : ℕ} {D : Set (ℝ × Phase d)} (hD : IsOpen D)
    {f : ℝ × Phase d → ℝ} {c : ℝ} {y : ℝ × Phase d}
    (hy : y ∈ D) (hcont : ContinuousAt f y)
    (hae : ∀ᵐ x ∂(volume.restrict D), f x ≤ c) : f y ≤ c := by
  by_contra hnot
  have hlt : c < f y := lt_of_not_ge hnot
  have hDnhds : D ∈ 𝓝 y := hD.mem_nhds hy
  have hstrict : ∀ᶠ x in 𝓝 y, c < f x :=
    hcont.eventually (isOpen_Ioi.mem_nhds hlt)
  have hnhds : {x | x ∈ D ∧ c < f x} ∈ 𝓝 y := by
    filter_upwards [hDnhds, hstrict] with x hxD hxf
    exact ⟨hxD,hxf⟩
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨r,hr,hball⟩
  have hballPos : 0 < volume (Metric.ball y r) := by
    apply IsOpen.measure_pos volume Metric.isOpen_ball
    exact ⟨y,Metric.mem_ball_self hr⟩
  have hballSub : Metric.ball y r ⊆ {x | ¬ f x ≤ c} := by
    intro x hx
    exact not_le_of_gt (hball hx).2
  have hzero : (volume.restrict D) {x | ¬ f x ≤ c} = 0 := ae_iff.mp hae
  have hballD : Metric.ball y r ⊆ D := fun x hx => (hball hx).1
  have hballMeasure : (volume.restrict D) (Metric.ball y r) = volume (Metric.ball y r) := by
    rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr hballD]
  have hle : (volume.restrict D) (Metric.ball y r) ≤
      (volume.restrict D) {x | ¬ f x ≤ c} := measure_mono hballSub
  rw [hzero] at hle
  rw [hballMeasure] at hle
  exact (not_lt_of_ge hle) hballPos

private theorem productL2Bound
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    (f : α × β → ℝ) (S : ℝ≥0∞)
    (hprod : AEStronglyMeasurable f (μ.prod ν))
    (hpow : AEMeasurable (fun z => ‖f z‖ₑ ^ (2 : ℝ)) (μ.prod ν))
    (hslice : ∀ᵐ a ∂μ, AEStronglyMeasurable (fun b => f (a, b)) ν)
    (hbound : ∀ᵐ a ∂μ, eLpNorm (fun b => f (a, b)) 2 ν ≤ S) :
    eLpNorm f 2 (μ.prod ν) ≤ S * μ Set.univ ^ (1 / 2 : ℝ) := by
  have hformula : eLpNorm f 2 (μ.prod ν) =
      (∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂(μ.prod ν)) ^ (1 / 2 : ℝ) := by
    simpa using (eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) hprod)
  have hinner : ∀ᵐ a ∂μ,
      ∫⁻ b, ‖f (a,b)‖ₑ ^ (2 : ℝ) ∂ν ≤ S ^ 2 := by
    filter_upwards [hslice,hbound] with a hsa hba
    let I := ∫⁻ b, ‖f (a,b)‖ₑ ^ (2 : ℝ) ∂ν
    have hform := eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) hsa
    have hroot : I ^ (1 / 2 : ℝ) ≤ S := by
      simpa [I,hform] using hba
    have hcancel : (I ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = I := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    calc
      I = (I ^ (1 / 2 : ℝ)) ^ (2 : ℕ) := hcancel.symm
      _ ≤ S ^ 2 := ENNReal.pow_le_pow_left hroot
  have htotal :
      (∫⁻ a, ∫⁻ b, ‖f (a,b)‖ₑ ^ (2 : ℝ) ∂ν ∂μ) ≤ S ^ 2 * μ Set.univ := by
    calc
      _ ≤ ∫⁻ a, S ^ 2 ∂μ := lintegral_mono_ae hinner
      _ = S ^ 2 * μ Set.univ := by rw [lintegral_const]
  rw [hformula, lintegral_prod _ hpow]
  calc
    (∫⁻ a, ∫⁻ b, ‖f (a,b)‖ₑ ^ (2 : ℝ) ∂ν ∂μ) ^ (1 / 2 : ℝ) ≤
        (S ^ 2 * μ Set.univ) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow htotal (by norm_num)
    _ = S * μ Set.univ ^ (1 / 2 : ℝ) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ))]
      congr 1
      · rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num

private noncomputable def kineticPhaseIso {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) : Phase d ≃ₗᵢ[ℝ] Phase d :=
  match direction with
  | .forward =>
      LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.neg ℝ)
        (LinearIsometryEquiv.refl ℝ (Pos d))
  | .adjoint => LinearIsometryEquiv.refl ℝ (Phase d)

private theorem kineticPhaseIso_apply {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (x : Phase d) :
    kineticPhaseIso direction x =
      if direction = .forward then GKEK.Internal.Cauchy.configurationReflection x else x := by
  cases direction with
  | forward =>
      apply WithLp.toLp_injective 2
      simp [kineticPhaseIso, GKEK.Internal.Cauchy.configurationReflection,
        LinearIsometryEquiv.withLpProdCongr_apply, Phase.mk, Phase.q, Phase.p]
  | adjoint => rfl

private theorem kineticPhaseIso_involutive {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (x : Phase d) :
    kineticPhaseIso direction (kineticPhaseIso direction x) = x := by
  cases direction with
  | forward =>
      apply (WithLp.equiv 2 (Pos d × Pos d)).injective
      apply Prod.ext
      · simp [kineticPhaseIso, LinearIsometryEquiv.withLpProdCongr_apply]
      · simp [kineticPhaseIso, LinearIsometryEquiv.withLpProdCongr_apply]
  | adjoint => rfl

private theorem kineticPhaseIso_measurePreserving {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) :
    MeasurePreserving (kineticPhaseIso direction)
      (volume : Measure (Phase d)) (volume : Measure (Phase d)) :=
  LinearIsometryEquiv.measurePreserving (kineticPhaseIso (d := d) direction)

private theorem gibbsVolumeRestrict_le
    {d : ℕ} (U : Pos d → ℝ) (ε a : ℝ) (ha : 0 < a)
    (Kball K' : Set (Phase d)) (hball : MeasurableSet Kball)
    (hsub : Kball ⊆ K')
    (hρ : ∀ x ∈ K', a ≤ GKEK.gibbsDensity U ε x) :
    volume.restrict Kball ≤ (ENNReal.ofReal a)⁻¹ •
      (GKEK.gibbs U ε).restrict K' := by
  let c : ℝ≥0∞ := (ENNReal.ofReal a)⁻¹
  have hc : c ≠ ∞ := by
    dsimp [c]
    exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr ha).ne'
  have hpoint : (fun _ : Phase d => (1 : ℝ≥0∞)) ≤ᵐ[volume.restrict Kball]
      (fun x => c * ENNReal.ofReal (GKEK.gibbsDensity U ε x)) := by
    filter_upwards [ae_restrict_mem hball] with x hx
    have hρx := hρ x (hsub hx)
    have hm : ENNReal.ofReal a ≤ ENNReal.ofReal (GKEK.gibbsDensity U ε x) :=
      ENNReal.ofReal_le_ofReal hρx
    dsimp [c]
    calc
      1 = ENNReal.ofReal a * (ENNReal.ofReal a)⁻¹ := by
        rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (GKEK.gibbsDensity U ε x) * (ENNReal.ofReal a)⁻¹ := by
        gcongr
      _ = (ENNReal.ofReal a)⁻¹ * ENNReal.ofReal (GKEK.gibbsDensity U ε x) := by rw [mul_comm]
  have hwith := withDensity_mono (μ := volume.restrict Kball) hpoint
  have hwith' : volume.restrict Kball ≤
      (volume.restrict Kball).withDensity
        (fun x => c * ENNReal.ofReal (GKEK.gibbsDensity U ε x)) := by
    simpa using hwith
  have hscale := withDensity_smul' (μ := volume.restrict Kball) c
    (fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)) hc
  rw [show (fun x => c * ENNReal.ofReal (GKEK.gibbsDensity U ε x)) =
      c • (fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)) by rfl, hscale] at hwith'
  have hrestrict : (volume.restrict Kball).withDensity
      (fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)) =
      (GKEK.gibbs U ε).restrict Kball := by
    dsimp [GKEK.gibbs, GKEK.gibbsDensity]
    rw [restrict_withDensity hball]
  rw [hrestrict] at hwith'
  calc
    volume.restrict Kball ≤ c • (GKEK.gibbs U ε).restrict Kball := hwith'
    _ ≤ c • (GKEK.gibbs U ε).restrict K' := by
      gcongr
    _ = (ENNReal.ofReal a)⁻¹ • (GKEK.gibbs U ε).restrict K' := by rfl

private theorem kineticOpenCylinder_isOpen {d : ℕ} {r : ℝ} (hr : 0 < r)
    (c : ℝ × Phase d) : IsOpen (GKEK.kineticOpenCylinder r hr c) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  change c.1-r^2 < z.1 ∧ z.1 < c.1 ∧
    ‖z.2.q-c.2.q-(z.1-c.1) • c.2.p‖ < r^3 ∧ ‖z.2.p-c.2.p‖ < r at hz
  rcases hz with ⟨htl,htu,hq,hp⟩
  have hqphase : Continuous (Phase.q : Phase d → Pos d) :=
    continuous_fst.comp (WithLp.homeomorphProd (2 : ℝ≥0∞) (Pos d) (Pos d)).continuous
  have hpphase : Continuous (Phase.p : Phase d → Pos d) :=
    continuous_snd.comp (WithLp.homeomorphProd (2 : ℝ≥0∞) (Pos d) (Pos d)).continuous
  have hqcoord : Continuous (fun w : ℝ × Phase d => w.2.q) := hqphase.comp continuous_snd
  have hpcoord : Continuous (fun w : ℝ × Phase d => w.2.p) := hpphase.comp continuous_snd
  have hqcont : Continuous (fun w : ℝ × Phase d =>
      ‖w.2.q-c.2.q-(w.1-c.1) • c.2.p‖) := by
    exact continuous_norm.comp
      ((hqcoord.sub continuous_const).sub
        ((continuous_fst.sub continuous_const).smul continuous_const))
  have hpcont : Continuous (fun w : ℝ × Phase d => ‖w.2.p-c.2.p‖) :=
    continuous_norm.comp (hpcoord.sub continuous_const)
  have h1 : {w : ℝ × Phase d | c.1-r^2 < w.1} ∈ 𝓝 z :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds htl
  have h2 : {w : ℝ × Phase d | w.1 < c.1} ∈ 𝓝 z :=
    (isOpen_lt continuous_fst continuous_const).mem_nhds htu
  have h3 : {w : ℝ × Phase d | ‖w.2.q-c.2.q-(w.1-c.1) • c.2.p‖ < r^3} ∈ 𝓝 z :=
    (isOpen_lt hqcont continuous_const).mem_nhds hq
  have h4 : {w : ℝ × Phase d | ‖w.2.p-c.2.p‖ < r} ∈ 𝓝 z :=
    (isOpen_lt hpcont continuous_const).mem_nhds hp
  filter_upwards [h1,h2,h3,h4] with w hw1 hw2 hw3 hw4
  exact ⟨hw1,hw2,hw3,hw4⟩

private theorem kineticCylinder_subset_rectangle {d : ℕ} {r : ℝ} (hr : 0 < r)
    (T τ R : ℝ) (hτ : τ = r ^ 2 - 1) (hR : r ^ 3 + r ≤ R) :
    GKEK.kineticCylinder r hr (T+1, (0 : Phase d)) ⊆
      Set.Icc (T-τ) (T+1) ×ˢ Metric.closedBall (0 : Phase d) R := by
  intro z hz
  have hz' : T+1-r^2 < z.1 ∧ z.1 ≤ T+1 ∧
      ‖z.2.q‖ < r^3 ∧ ‖z.2.p‖ < r := by
    simpa [GKEK.kineticCylinder, Phase.q, Phase.p] using hz
  rcases hz' with ⟨ht,htop,hq,hp⟩
  have hphase := kineticCylinder_phase_norm_bound hr (T+1, (0 : Phase d)) z hz
  have hphase' : ‖z.2‖ ≤ r^3+r := by simpa [Phase.p] using hphase
  refine ⟨⟨?_, htop⟩, ?_⟩
  · rw [hτ]
    nlinarith
  · rw [Metric.mem_closedBall]
    simpa using le_trans hphase' hR

private theorem kineticCylinder_measurableSet {d : ℕ} {r : ℝ} (hr : 0 < r)
    (c : ℝ × Phase d) : MeasurableSet (GKEK.kineticCylinder r hr c) := by
  have hqphase : Continuous (Phase.q : Phase d → Pos d) :=
    continuous_fst.comp (WithLp.homeomorphProd (2 : ℝ≥0∞) (Pos d) (Pos d)).continuous
  have hpphase : Continuous (Phase.p : Phase d → Pos d) :=
    continuous_snd.comp (WithLp.homeomorphProd (2 : ℝ≥0∞) (Pos d) (Pos d)).continuous
  have hqcoord : Continuous (fun w : ℝ × Phase d => w.2.q) := hqphase.comp continuous_snd
  have hpcoord : Continuous (fun w : ℝ × Phase d => w.2.p) := hpphase.comp continuous_snd
  have hqcont : Continuous (fun w : ℝ × Phase d =>
      ‖w.2.q-c.2.q-(w.1-c.1) • c.2.p‖) :=
    continuous_norm.comp ((hqcoord.sub continuous_const).sub
      ((continuous_fst.sub continuous_const).smul continuous_const))
  have hpcont : Continuous (fun w : ℝ × Phase d => ‖w.2.p-c.2.p‖) :=
    continuous_norm.comp (hpcoord.sub continuous_const)
  change MeasurableSet {w : ℝ × Phase d | c.1-r^2 < w.1 ∧ w.1 ≤ c.1 ∧
    ‖w.2.q-c.2.q-(w.1-c.1) • c.2.p‖ < r^3 ∧ ‖w.2.p-c.2.p‖ < r}
  rw [Set.ofPred_and]
  exact (isOpen_lt continuous_const continuous_fst).measurableSet.inter
    ((isClosed_le continuous_fst continuous_const).measurableSet.inter
      ((isOpen_lt hqcont continuous_const).measurableSet.inter
        (isOpen_lt hpcont continuous_const).measurableSet))

private noncomputable def kineticSpacetimeIso {d : ℕ} (direction : GKEK.KineticOperatorDirection)
    (z : ℝ × Phase d) : ℝ × Phase d := (z.1, kineticPhaseIso direction z.2)

private theorem kineticRectangle_measurePreserving {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (I : Set ℝ) (R : ℝ)
    (hI : MeasurableSet I) (hR : MeasurableSet (Metric.closedBall (0 : Phase d) R)) :
    MeasurePreserving (kineticSpacetimeIso direction)
      ((volume.restrict I).prod (volume.restrict (Metric.closedBall (0 : Phase d) R)))
      ((volume.restrict I).prod (volume.restrict (Metric.closedBall (0 : Phase d) R))) := by
  let B : Set (ℝ × Phase d) := I ×ˢ Metric.closedBall 0 R
  let μ : Measure (ℝ × Phase d) :=
    (volume : Measure ℝ).prod (volume : Measure (Phase d))
  have hball : ∀ x : Phase d,
      (kineticPhaseIso direction x ∈ Metric.closedBall (0 : Phase d) R) ↔
        x ∈ Metric.closedBall 0 R := by
    intro x
    constructor <;> intro hx
    · simpa [Metric.mem_closedBall, LinearIsometryEquiv.map_zero] using hx
    · simpa [Metric.mem_closedBall, LinearIsometryEquiv.map_zero] using hx
  have hpre : kineticSpacetimeIso direction ⁻¹' B = B := by
    ext z
    simp only [Set.mem_preimage, B, kineticSpacetimeIso, Set.mem_prod]
    exact and_congr_right fun _ => hball z.2
  have hBmeas : MeasurableSet B := hI.prod hR
  have hid : MeasurePreserving (id : ℝ → ℝ) volume volume :=
    ⟨measurable_id, by simp⟩
  have hfull : MeasurePreserving (kineticSpacetimeIso direction) μ μ := by
    have hprod := MeasurePreserving.prod hid
      (kineticPhaseIso_measurePreserving (d := d) direction)
    convert hprod using 1
    funext z
    rfl
  have hmap : Measure.map (kineticSpacetimeIso direction) (μ.restrict B) = μ.restrict B := by
    calc
      Measure.map (kineticSpacetimeIso direction) (μ.restrict B) =
          Measure.map (kineticSpacetimeIso direction)
            (μ.restrict (kineticSpacetimeIso direction ⁻¹' B)) := by rw [hpre]
      _ = (μ.map (kineticSpacetimeIso direction)).restrict B :=
          (Measure.restrict_map hfull.measurable hBmeas).symm
      _ = μ.restrict B := by rw [hfull.map_eq]
  have hrestr : MeasurePreserving (kineticSpacetimeIso direction)
      (μ.restrict B) (μ.restrict B) := ⟨hfull.measurable, hmap⟩
  have hrect : (volume.restrict I).prod
      (volume.restrict (Metric.closedBall (0 : Phase d) R)) = (μ.restrict B) := by
    dsimp [μ, B]
    rw [Measure.prod_restrict]
  simpa [hrect] using hrestr

set_option linter.style.haveILetI false in
private theorem kineticCylinderLocalLpNorm_le
    {d : ℕ} (U : Pos d → ℝ) (ε T₀ T τ r₀ R a : ℝ)
    (direction : GKEK.KineticOperatorDirection) (z : ℝ × Phase d → ℝ)
    (K' : Set (Phase d)) (S : ℝ≥0∞)
    (hT : T₀ < T - τ) (hr₀ : 0 < r₀) (hr : τ = r₀ ^ 2 - 1)
    (hR : r₀ ^ 3 + r₀ ≤ R)
    (ha : 0 < a) (hK'meas : MeasurableSet K')
    (hballK : Metric.closedBall (0 : Phase d) R ⊆ K')
    (hρ : ∀ x ∈ K', a ≤ GKEK.gibbsDensity U ε x)
    (hzcont : ContinuousOn z (Ioi T₀ ×ˢ (Set.univ : Set (Phase d))))
    (hSfinite : S < ⊤)
    (hS : ∀ t ∈ Set.Icc (T - τ) (T + 1),
      eLpNorm (fun x => z (t, x)) 2 ((GKEK.gibbs U ε).restrict K') ≤ S) :
    GKEK.Internal.Cauchy.localLpNorm
      (fun w => z (w.1, kineticPhaseIso direction w.2)) 2
      (GKEK.kineticCylinder r₀ hr₀ (T+1, (0 : Phase d))) ≤
      (((ENNReal.ofReal a)⁻¹) ^ (1/2 : ℝ)).toReal * r₀ * S.toReal := by
  let I : Set ℝ := Set.Icc (T-τ) (T+1)
  let Kball : Set (Phase d) := Metric.closedBall (0 : Phase d) R
  let C : Set (ℝ × Phase d) := GKEK.kineticCylinder r₀ hr₀ (T+1, (0 : Phase d))
  let μrect : Measure (ℝ × Phase d) := (volume.restrict I).prod (volume.restrict Kball)
  let νrect : Measure (ℝ × Phase d) := (volume.restrict I).prod
    ((GKEK.gibbs U ε).restrict K')
  let c : ℝ≥0∞ := (ENNReal.ofReal a)⁻¹
  let croot : ℝ≥0∞ := c ^ (1/2 : ℝ)
  have hI : MeasurableSet I := by simp [I]
  have hKball : MeasurableSet Kball := Metric.isClosed_closedBall.measurableSet
  have hCsub : C ⊆ I ×ˢ Kball := by
    apply kineticCylinder_subset_rectangle hr₀ T τ R hr hR
  have hrectEq : μrect = (volume : Measure (ℝ × Phase d)).restrict (I ×ˢ Kball) := by
    calc
      μrect = (volume.prod volume).restrict (I ×ˢ Kball) := by
        dsimp [μrect, I, Kball]
        rw [Measure.prod_restrict]
      _ = (volume : Measure (ℝ × Phase d)).restrict (I ×ˢ Kball) := by
        rw [← Measure.volume_eq_prod ℝ (Phase d)]
  have hCmeasure : volume.restrict C ≤ μrect := by
    rw [hrectEq]
    exact Measure.restrict_mono_set volume hCsub
  have hspace : volume.restrict Kball ≤ c • (GKEK.gibbs U ε).restrict K' :=
    gibbsVolumeRestrict_le U ε a ha Kball K' hKball hballK hρ
  have hνsfinite : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  haveI kineticUniformTransferGibbsSFinite : SFinite (GKEK.gibbs U ε) := hνsfinite
  haveI kineticUniformTransferScaledGibbsSFinite :
      SFinite (c • ((GKEK.gibbs U ε).restrict K')) := inferInstance
  have hprodMeasure : μrect ≤ c • νrect := by
    calc
      μrect ≤ (volume.restrict I).prod (c • (GKEK.gibbs U ε).restrict K') :=
        Measure.prod_mono le_rfl hspace
      _ = c • νrect := by
        dsimp [νrect]
        rw [Measure.prod_smul_right]
  have hrectMP := kineticRectangle_measurePreserving direction I R hI hKball
  have hrectSM : AEStronglyMeasurable z μrect := by
    have hQsub : I ×ˢ Kball ⊆ Ioi T₀ ×ˢ (Set.univ : Set (Phase d)) := by
      intro w hw
      rcases hw with ⟨ht,hx⟩
      refine ⟨lt_of_lt_of_le hT ht.1, Set.mem_univ _⟩
    have hQmeas : MeasurableSet (I ×ˢ Kball) := hI.prod hKball
    rw [hrectEq]
    exact (hzcont.mono hQsub).aestronglyMeasurable hQmeas
  have hcomp : eLpNorm (fun w => z (w.1, kineticPhaseIso direction w.2)) 2 μrect =
      eLpNorm z 2 μrect := by
    rw [show (fun w => z (w.1, kineticPhaseIso direction w.2)) =
      z ∘ kineticSpacetimeIso direction by rfl]
    exact eLpNorm_comp_measurePreserving hrectSM hrectMP
  have hlocal : eLpNorm (fun w => z (w.1, kineticPhaseIso direction w.2)) 2
      (volume.restrict C) ≤ eLpNorm z 2 μrect := by
    calc
      eLpNorm (fun w => z (w.1, kineticPhaseIso direction w.2)) 2
          (volume.restrict C) ≤
        eLpNorm (fun w => z (w.1, kineticPhaseIso direction w.2)) 2 μrect :=
          eLpNorm_mono_measure _ hCmeasure
      _ = eLpNorm z 2 μrect := hcomp
  have hprodSM : AEStronglyMeasurable z νrect := by
    have hQsub : I ×ˢ K' ⊆ Ioi T₀ ×ˢ (Set.univ : Set (Phase d)) := by
      intro w hw
      rcases hw with ⟨ht,hx⟩
      refine ⟨lt_of_lt_of_le hT ht.1, Set.mem_univ _⟩
    have hQmeas : MeasurableSet (I ×ˢ K') := hI.prod hK'meas
    have hcontQ : AEStronglyMeasurable z
        ((volume.prod (GKEK.gibbs U ε)).restrict (I ×ˢ K')) :=
      (hzcont.mono hQsub).aestronglyMeasurable hQmeas
    change AEStronglyMeasurable z ((volume.restrict I).prod
      ((GKEK.gibbs U ε).restrict K'))
    simpa only [Measure.prod_restrict] using hcontQ
  have hpow : AEMeasurable (fun w : ℝ × Phase d => ‖z w‖ₑ ^ (2 : ℝ)) νrect := by
    have hnorm : AEMeasurable (fun w : ℝ × Phase d => ‖z w‖ₑ) νrect :=
      hprodSM.aemeasurable.eNorm
    exact ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hnorm
  have hslice : ∀ᵐ t ∂(volume.restrict I),
      AEStronglyMeasurable (fun x => z (t,x)) ((GKEK.gibbs U ε).restrict K') := by
    filter_upwards [ae_restrict_mem hI] with t ht
    have ht0 : T₀ < t := lt_of_lt_of_le hT ht.1
    have hmaps : MapsTo (fun x : Phase d => (t,x)) Set.univ
        (Ioi T₀ ×ˢ (Set.univ : Set (Phase d))) := by
      intro x hx
      exact ⟨ht0, Set.mem_univ _⟩
    have hmap : Continuous (fun x : Phase d => (t,x)) :=
      (continuous_const : Continuous fun _ : Phase d => t).prodMk continuous_id
    have hcontSlice : ContinuousOn (fun x : Phase d => z (t,x)) Set.univ :=
      hzcont.comp hmap.continuousOn hmaps
    exact (continuousOn_univ.mp hcontSlice).aestronglyMeasurable
  have hbound : ∀ᵐ t ∂(volume.restrict I),
      eLpNorm (fun x => z (t,x)) 2 ((GKEK.gibbs U ε).restrict K') ≤ S := by
    filter_upwards [ae_restrict_mem hI] with t ht
    exact hS t ht
  have hprodNorm := productL2Bound z S hprodSM hpow hslice hbound
  have hcompMeasure := eLpNorm_le_of_measure_le_smul hprodMeasure (f := z) (p := 2)
  have hprodNorm' : eLpNorm z 2 μrect ≤ croot * S *
      (volume.restrict I Set.univ) ^ (1/2 : ℝ) := by
    calc
      eLpNorm z 2 μrect ≤ croot * eLpNorm z 2 νrect := by
        simpa [μrect, νrect, croot, c, smul_eq_mul] using hcompMeasure
      _ ≤ croot * (S * (volume.restrict I Set.univ) ^ (1/2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hprodNorm bot_le
      _ = croot * S * (volume.restrict I Set.univ) ^ (1/2 : ℝ) := by ring
  have htime : (volume.restrict I Set.univ) ^ (1/2 : ℝ) = ENNReal.ofReal r₀ := by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
    have hlen : T+1-(T-τ) = r₀^2 := by rw [hr]; ring
    rw [hlen, ENNReal.ofReal_rpow_of_nonneg (sq_nonneg r₀) (by norm_num)]
    congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs, abs_of_pos hr₀]
  have hboundLocal : eLpNorm (fun w => z (w.1, kineticPhaseIso direction w.2)) 2
      (volume.restrict C) ≤ croot * S * ENNReal.ofReal r₀ := by
    calc
      _ ≤ eLpNorm z 2 μrect := hlocal
      _ ≤ croot * S * (volume.restrict I Set.univ) ^ (1/2 : ℝ) := hprodNorm'
      _ = croot * S * ENNReal.ofReal r₀ := by rw [htime]
  have hcroot : croot ≠ ∞ := by
    dsimp [croot, c]
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.inv_ne_top.mpr
      (ENNReal.ofReal_pos.mpr ha).ne')
  have hfactorTop : (croot * S * ENNReal.ofReal r₀) ≠ ∞ := by
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hcroot hSfinite.ne) (ENNReal.ofReal_ne_top)
  have hreal := ENNReal.toReal_mono hfactorTop hboundLocal
  change (eLpNorm (fun w => z (w.1, kineticPhaseIso direction w.2)) 2
    (volume.restrict C)).toReal ≤ _ at hreal
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr₀.le] at hreal
  change (eLpNorm (fun w => z (w.1, kineticPhaseIso direction w.2)) 2
    (volume.restrict C)).toReal ≤ (((ENNReal.ofReal a)⁻¹) ^ (1/2 : ℝ)).toReal *
      r₀ * S.toReal
  calc
    _ ≤ croot.toReal * S.toReal * r₀ := by simpa [croot, c] using hreal
    _ = croot.toReal * r₀ * S.toReal := by ring

/-! -/

-- The exact target has a large nested measurable and function-type binder list.
set_option maxHeartbeats 400000 in
-- Raising the limit is needed for the repeated transport and product-measure estimates below.
/-- Equation (ca:eq:kinetic-uniform-transfer): the compact local upper estimate transfers uniformly
to future Gibbs-weighted slice norms. -/
theorem kineticUniformTransfer {d : ℕ} (hd : 1 ≤ d)
    (U : Pos d → ℝ) (γ ε T₀ : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (direction : GKEK.KineticOperatorDirection)
    (z : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (K : Set (Phase d)) (hK : IsCompact K)
    (hzcont : ContinuousOn z (Ioi T₀ ×ˢ (Set.univ : Set (Phase d))))
    (_hznonneg : ∀ t x, T₀ < t → 0 ≤ z (t, x))
    (_hG : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioi T₀ ×ˢ (Set.univ : Set (Phase d))) z G)
    (hBbounded : ∀ K₀ : Set (ℝ × Phase d), IsCompact K₀ →
      K₀ ⊆ Ioi T₀ ×ˢ (Set.univ : Set (Phase d)) →
      GKEK.EssentiallyBoundedVectorOn volume K₀
        (fun z₁ => if direction = .forward then
          -gradient U (-z₁.2.q) - γ • z₁.2.p
        else gradient U z₁.2.q - γ • z₁.2.p))
    (_hphysical : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ →
      tsupport ψ ⊆ Ioi T₀ ×ˢ (Set.univ : Set (Phase d)) →
      (∀ z₁, 0 ≤ ψ z₁) →
      GKEK.OrdinaryParabolicTestPairing direction (Ioi T₀ ×ˢ (Set.univ : Set (Phase d)))
        U γ ε z ψ ≤ 0)
    (htrunc : ∀ r : ℝ, ∀ hr : 0 < r, ∀ z₀ : ℝ × Phase d,
      GKEK.kineticCylinder r hr z₀ ⊆ Ioi T₀ ×ˢ (Set.univ : Set (Phase d)) →
      GKEK.IsKineticCylinderUpperBoundSubsolution r hr z₀ γ ε
        (fun z₁ => if direction = .forward then
          -gradient U (-z₁.2.q) - γ • z₁.2.p
        else gradient U z₁.2.q - γ • z₁.2.p)
        (fun z₁ => z (z₁.1, if direction = .forward then
          Phase.mk (-z₁.2.q) z₁.2.p else z₁.2))) :
    ∃ K' : Set (Phase d), IsCompact K' ∧ K ⊆ K' ∧
      ∃ τ C : ℝ, 0 < τ ∧ 0 < C ∧
        ∀ T, T₀ + τ < T →
          (⨆ t ∈ Ici (T-τ),
            eLpNorm (fun x => z (t,x)) 2 ((GKEK.gibbs U ε).restrict K')) < ⊤ →
          ∀ x ∈ K, z (T,x) ≤ C *
            (⨆ t ∈ Ici (T-τ),
              eLpNorm (fun x => z (t,x)) 2 ((GKEK.gibbs U ε).restrict K')).toReal := by
  obtain ⟨Rraw, hKraw⟩ := hK.isBounded.subset_closedBall (0 : Phase d)
  let RK : ℝ := max 0 Rraw
  have hRKnonneg : 0 ≤ RK := le_max_left _ _
  have hKball : K ⊆ Metric.closedBall (0 : Phase d) RK := by
    intro x hx
    exact Metric.closedBall_subset_closedBall (le_max_right _ _) (hKraw hx)
  let r₁ : ℝ := RK + 2
  let r₀ : ℝ := r₁ + 1
  let τ : ℝ := r₀^2 - 1
  let R : ℝ := r₀^3 + r₀ + 1
  let Kball : Set (Phase d) := Metric.closedBall (0 : Phase d) R
  let K' : Set (Phase d) := K ∪ Kball
  let B : ℝ × Phase d → Pos d := fun w =>
    if direction = .forward then -gradient U (-w.2.q) - γ • w.2.p
    else gradient U w.2.q - γ • w.2.p
  let u : ℝ × Phase d → ℝ := fun w => z (w.1, kineticPhaseIso direction w.2)
  have hr₁ : 0 < r₁ := by dsimp [r₁]; linarith
  have hr₀ : 0 < r₀ := by dsimp [r₀]; linarith
  have hrr : r₁ < r₀ := by dsimp [r₀]; linarith
  have hτ : τ = r₀^2 - 1 := rfl
  have hτpos : 0 < τ := by dsimp [τ]; nlinarith [hr₀]
  have hR : r₀^3+r₀ ≤ R := by dsimp [R]; linarith
  have hKballCompact : IsCompact Kball := by
    dsimp [Kball]
    exact isCompact_closedBall _ _
  have hK'compact : IsCompact K' := by
    dsimp [K']
    exact hK.union hKballCompact
  have hK'sub : K ⊆ K' := Set.subset_union_left
  have hK'meas : MeasurableSet K' := hK'compact.isClosed.measurableSet
  obtain ⟨a, b, ha, hab, hρbounds⟩ :=
    GKEK.Internal.Cauchy.gibbsDensityLocalBounds U ε hε hLip K' hK'compact
  have hρ : ∀ x ∈ K', a ≤ GKEK.gibbsDensity U ε x :=
    fun x hx => (hρbounds x hx).1
  let Rdrift : ℝ := r₀^3+r₀+1
  let Tbase : ℝ := T₀+r₀^2+1
  let K₀ : Set (ℝ × Phase d) :=
    Set.Icc (T₀+1) (T₀+r₀^2+3) ×ˢ Metric.closedBall (0 : Phase d) Rdrift
  have hK₀compact : IsCompact K₀ := by
    dsimp [K₀]
    exact isCompact_Icc.prod (isCompact_closedBall _ _)
  have hK₀domain : K₀ ⊆ Ioi T₀ ×ˢ (Set.univ : Set (Phase d)) := by
    intro w hw
    rcases hw with ⟨ht,hx⟩
    simp only [Set.mem_Icc] at ht
    exact ⟨lt_of_lt_of_le (by linarith) ht.1, Set.mem_univ _⟩
  have hBmem : MemLp B ⊤ (volume.restrict K₀) := by
    simpa [B, GKEK.EssentiallyBoundedVectorOn] using
      hBbounded K₀ hK₀compact hK₀domain
  let M : ℝ := lpNorm B ⊤ (volume.restrict K₀)
  have hM : 0 ≤ M := by dsimp [M]; exact lpNorm_nonneg
  have hBAE : ∀ᵐ w ∂(volume.restrict K₀), ‖B w‖ ≤ M := by
    simpa [M] using ae_le_lpNorm_exponent_top hBmem
  have hK₀meas : MeasurableSet K₀ := hK₀compact.isClosed.measurableSet
  have hBAEglobal : ∀ᵐ w ∂volume, w ∈ K₀ → ‖B w‖ ≤ M :=
    (ae_restrict_iff' hK₀meas).mp hBAE
  have hγε : 0 < γ*ε := mul_pos hγ hε
  obtain ⟨Cup, hCup, hUpper⟩ :=
    GKEK.Internal.Cauchy.kineticLocalUpper hd r₁ r₀ γ ε M hr₁ hr₀ hrr hγε hM
      (0, (0 : Phase d))
  refine ⟨K', hK'compact, hK'sub, τ,
    Cup * (((ENNReal.ofReal a)⁻¹ ^ (1/2 : ℝ)).toReal * r₀), hτpos, ?_, ?_⟩
  · have hcpos : 0 < (((ENNReal.ofReal a)⁻¹ ^ (1/2 : ℝ)).toReal * r₀) := by
      apply mul_pos
      · have hcinv : 0 < (ENNReal.ofReal a)⁻¹ :=
          ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top
        have hcinvTop : (ENNReal.ofReal a)⁻¹ ≠ ∞ :=
          ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr ha).ne'
        have hrootpos : 0 < (ENNReal.ofReal a)⁻¹ ^ (1/2 : ℝ) :=
          ENNReal.rpow_pos hcinv hcinvTop
        have hrootTop : (ENNReal.ofReal a)⁻¹ ^ (1/2 : ℝ) ≠ ∞ :=
          ENNReal.rpow_ne_top_of_nonneg (by norm_num) hcinvTop
        exact ENNReal.toReal_pos hrootpos.ne' hrootTop
      · exact hr₀
    exact mul_pos hCup hcpos
  · intro T hT hSup x hx
    let Couter : Set (ℝ × Phase d) :=
      GKEK.kineticCylinder r₀ hr₀ (T+1, (0 : Phase d))
    let Cinner : Set (ℝ × Phase d) :=
      GKEK.kineticCylinder r₁ hr₁ (T+1, (0 : Phase d))
    let Oinner : Set (ℝ × Phase d) :=
      GKEK.kineticOpenCylinder r₁ hr₁ (T+1, (0 : Phase d))
    let S : ℝ≥0∞ := ⨆ t ∈ Ici (T-τ),
      eLpNorm (fun x => z (t,x)) 2 ((GKEK.gibbs U ε).restrict K')
    have hT0 : T₀ < T-τ := by dsimp [τ] at hT ⊢; linarith
    have hCouterRect : Couter ⊆ Set.Icc (T-τ) (T+1) ×ˢ Kball := by
      simpa [Couter, Kball] using
        kineticCylinder_subset_rectangle hr₀ T τ R hτ hR
    have hCouterDomain : Couter ⊆ Ioi T₀ ×ˢ (Set.univ : Set (Phase d)) := by
      intro w hw
      have hrect := hCouterRect hw
      rcases hrect with ⟨ht,hx'⟩
      exact ⟨lt_of_lt_of_le hT0 ht.1, Set.mem_univ _⟩
    let Δ : ℝ := Tbase+1-(T+1)
    let Cbase : Set (ℝ × Phase d) :=
      GKEK.kineticCylinder r₀ hr₀ (Tbase+1, (0 : Phase d))
    have hCoutermeas : MeasurableSet Couter :=
      kineticCylinder_measurableSet hr₀ (T+1, (0 : Phase d))
    have hCbaseK₀ : Cbase ⊆ K₀ := by
      intro w hw
      have hrect := kineticCylinder_subset_rectangle (d := d) hr₀ Tbase τ Rdrift hτ (by
        dsimp [Rdrift]; linarith)
      have hwr := hrect hw
      rcases hwr with ⟨ht,hx'⟩
      change w ∈ Set.Icc (T₀+1) (T₀+r₀^2+3) ×ˢ Metric.closedBall 0 Rdrift
      rcases ht with ⟨hlo,hhi⟩
      refine ⟨⟨?_, ?_⟩, hx'⟩
      · dsimp [Tbase, τ] at hlo ⊢
        nlinarith [hr₀]
      · dsimp [Tbase] at hhi ⊢
        linarith
    have hshiftC : ∀ w ∈ Couter, (Δ+w.1, w.2) ∈ Cbase := by
      intro w hw
      have hw' : T+1-r₀^2 < w.1 ∧ w.1 ≤ T+1 ∧
          ‖w.2.q‖ < r₀^3 ∧ ‖w.2.p‖ < r₀ := by
        simpa [Couter, GKEK.kineticCylinder, Phase.q, Phase.p] using hw
      rcases hw' with ⟨ht,hb,hq,hp⟩
      have hshifted : Tbase+1-r₀^2 < Δ+w.1 ∧ Δ+w.1 ≤ Tbase+1 ∧
          ‖w.2.q‖ < r₀^3 ∧ ‖w.2.p‖ < r₀ := by
        refine ⟨?_, ?_, hq, hp⟩
        · have hΔ : Δ+(T+1)=Tbase+1 := by dsimp [Δ]; ring
          have ht' := add_lt_add_left ht Δ
          linarith
        · have hΔ : Δ+(T+1)=Tbase+1 := by dsimp [Δ]; ring
          have hb' := add_le_add_left hb Δ
          linarith
      simpa [Cbase, GKEK.kineticCylinder, Phase.q, Phase.p] using hshifted
    have hshiftAE : ∀ᵐ w : ℝ × Phase d ∂volume,
        (Δ+w.1, w.2) ∈ K₀ → ‖B (Δ+w.1,w.2)‖ ≤ M := by
      have htimeMP : MeasurePreserving (fun t : ℝ => Δ+t) volume volume :=
        measurePreserving_add_left volume Δ
      have hidPhase : MeasurePreserving (id : Phase d → Phase d) volume volume :=
        ⟨measurable_id, by simp⟩
      have hshiftMP : MeasurePreserving
          (fun w : ℝ × Phase d => (Δ+w.1,w.2)) (volume.prod volume) (volume.prod volume) := by
        have hprod := MeasurePreserving.prod htimeMP hidPhase
        convert hprod using 1
        funext w
        rfl
      have hBAEprod : ∀ᵐ w ∂(volume.prod volume), w ∈ K₀ → ‖B w‖ ≤ M := by
        simpa only [← Measure.volume_eq_prod ℝ (Phase d)] using hBAEglobal
      have hshiftProd := hshiftMP.quasiMeasurePreserving.ae hBAEprod
      simpa only [Measure.volume_eq_prod ℝ (Phase d)] using hshiftProd
    have hBouterVol : ∀ᵐ w ∂volume, w ∈ Couter → ‖B w‖ ≤ M := by
      filter_upwards [hshiftAE] with w hw
      intro hwC
      have hK₀w := hCbaseK₀ (hshiftC w hwC)
      have hbound := hw hK₀w
      simpa [B] using hbound
    have hBouter : ∀ᵐ w ∂(volume.restrict Couter), ‖B w‖ ≤ M := by
      rw [ae_restrict_iff' hCoutermeas]
      filter_upwards [hBouterVol] with w hw hwC
      exact hw hwC
    have hsub := htrunc r₀ hr₀ (T+1, (0 : Phase d)) hCouterDomain
    have hsub' : GKEK.IsKineticCylinderUpperBoundSubsolution r₀ hr₀
        (T+1, (0 : Phase d)) γ ε B u := by
      simpa [B, u, kineticPhaseIso_apply,
        GKEK.Internal.Cauchy.configurationReflection, Phase.mk, Phase.q, Phase.p] using hsub
    have hBouter' : ∀ᵐ w ∂volume.restrict
        (GKEK.kineticCylinder r₀ hr₀ ((0,(0 : Phase d))+(T+1,0))), ‖B w‖ ≤ M := by
      simpa [Couter] using hBouter
    have hsub'' : GKEK.IsKineticCylinderUpperBoundSubsolution r₀ hr₀
        ((0,(0 : Phase d))+(T+1,0)) γ ε B u := by
      simpa [B,u,kineticPhaseIso_apply,
        GKEK.Internal.Cauchy.configurationReflection, Phase.mk, Phase.q, Phase.p] using hsub'
    have hUpperAE := hUpper (T+1) B u hBouter' hsub''
    have hOsub : Oinner ⊆ Cinner := by
      intro w hw
      have hw' : T+1-r₁^2 < w.1 ∧ w.1 < T+1 ∧
          ‖w.2.q‖ < r₁^3 ∧ ‖w.2.p‖ < r₁ := by
        simpa [Oinner, GKEK.kineticOpenCylinder, Phase.q, Phase.p] using hw
      have hwclosed : T+1-r₁^2 < w.1 ∧ w.1 ≤ T+1 ∧
          ‖w.2.q‖ < r₁^3 ∧ ‖w.2.p‖ < r₁ :=
        ⟨hw'.1, le_of_lt hw'.2.1, hw'.2.2.1, hw'.2.2.2⟩
      simpa [Cinner, GKEK.kineticCylinder, Phase.q, Phase.p] using hwclosed
    have hUpperAE' : ∀ᵐ w ∂(volume.restrict Cinner),
        u w ≤ Cup * GKEK.Internal.Cauchy.localLpNorm u 2 Couter := by
      simpa [Cinner,Couter] using hUpperAE
    have hUpperO : ∀ᵐ w ∂(volume.restrict Oinner),
        u w ≤ Cup * GKEK.Internal.Cauchy.localLpNorm u 2 Couter :=
      Filter.Eventually.filter_mono
        (ae_mono (Measure.restrict_mono_set volume hOsub)) hUpperAE'
    have hOopen : IsOpen Oinner := kineticOpenCylinder_isOpen hr₁ (T+1, (0 : Phase d))
    have hFcont : Continuous
        (kineticSpacetimeIso (d := d) direction : (ℝ × Phase d) → ℝ × Phase d) := by
      exact continuous_fst.prodMk
        ((kineticPhaseIso (d := d) direction).continuous.comp continuous_snd)
    have hFmaps : MapsTo (kineticSpacetimeIso direction)
        (Ioi T₀ ×ˢ (Set.univ : Set (Phase d)))
        (Ioi T₀ ×ˢ (Set.univ : Set (Phase d))) := by
      intro w hw
      exact ⟨hw.1, Set.mem_univ _⟩
    have hucont : ContinuousOn u (Ioi T₀ ×ˢ (Set.univ : Set (Phase d))) := by
      change ContinuousOn (z ∘ kineticSpacetimeIso direction) _
      exact hzcont.comp hFcont.continuousOn hFmaps
    have hxphase : ‖kineticPhaseIso direction x‖ ≤ RK := by
      have hnorm : ‖x‖ ≤ RK := by
        simpa [Metric.mem_closedBall] using hKball hx
      simpa using le_trans (le_of_eq ((kineticPhaseIso direction).norm_map x)) hnorm
    have hxcomp := phaseComponentNorm_le (kineticPhaseIso direction x)
    have hr1cube : RK < r₁^3 := by
      dsimp [r₁]
      nlinarith [hRKnonneg]
    have hr1lin : RK < r₁ := by dsimp [r₁]; linarith
    have hr1time : 1 < r₁^2 := by dsimp [r₁]; nlinarith [hRKnonneg]
    have hyO : (T, kineticPhaseIso direction x) ∈ Oinner := by
      have hyOcoords : T+1-r₁^2 < T ∧ T < T+1 ∧
        ‖(kineticPhaseIso direction x).q‖ < r₁^3 ∧
        ‖(kineticPhaseIso direction x).p‖ < r₁ := by
        refine ⟨by linarith, by linarith, ?_, ?_⟩
        · exact lt_of_le_of_lt (le_trans hxcomp.1 hxphase) hr1cube
        · exact lt_of_le_of_lt (le_trans hxcomp.2 hxphase) hr1lin
      simpa [Oinner, GKEK.kineticOpenCylinder, Phase.q, Phase.p] using hyOcoords
    have hyDomain : (T, kineticPhaseIso direction x) ∈
        Ioi T₀ ×ˢ (Set.univ : Set (Phase d)) := by
      have hTstrict : T₀ < T := by
        dsimp [τ] at hT
        nlinarith [hT, hr₀]
      exact ⟨hTstrict, Set.mem_univ _⟩
    have huAt : ContinuousAt u (T, kineticPhaseIso direction x) :=
      hucont.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hyDomain)
    have huPoint : u (T, kineticPhaseIso direction x) ≤
        Cup * GKEK.Internal.Cauchy.localLpNorm u 2 Couter :=
      continuous_le_of_ae_le_on_open hOopen hyO huAt hUpperO
    have hSbound : ∀ t ∈ Set.Icc (T-τ) (T+1),
        eLpNorm (fun y => z (t,y)) 2 ((GKEK.gibbs U ε).restrict K') ≤ S := by
      intro t ht
      exact le_iSup_of_le t (le_iSup_of_le (show t ∈ Ici (T-τ) from ht.1) le_rfl)
    have hlocalNorm := kineticCylinderLocalLpNorm_le U ε T₀ T τ r₀ R a
      direction z K' S hT0 hr₀ hτ hR ha hK'meas
      (by dsimp [Kball,K']; exact Set.subset_union_right) hρ hzcont hSup hSbound
    have hlocalFinal : GKEK.Internal.Cauchy.localLpNorm u 2 Couter ≤
        (((ENNReal.ofReal a)⁻¹ ^ (1/2 : ℝ)).toReal * r₀) * S.toReal := by
      simpa [u,Couter, kineticPhaseIso_apply,
        GKEK.Internal.Cauchy.configurationReflection, Phase.mk, Phase.q, Phase.p,
        mul_assoc] using hlocalNorm
    have huPoint' : z (T,x) ≤
        Cup * GKEK.Internal.Cauchy.localLpNorm u 2 Couter := by
      have hpointEq : u (T, kineticPhaseIso direction x) = z (T,x) := by
        simp [u, kineticPhaseIso_involutive]
      simpa [hpointEq] using huPoint
    calc
      z (T,x) ≤ Cup * GKEK.Internal.Cauchy.localLpNorm u 2 Couter := huPoint'
      _ ≤ (Cup * (((ENNReal.ofReal a)⁻¹ ^ (1/2 : ℝ)).toReal * r₀)) * S.toReal := by
        calc
          Cup * GKEK.Internal.Cauchy.localLpNorm u 2 Couter ≤
              Cup * ((((ENNReal.ofReal a)⁻¹ ^ (1/2 : ℝ)).toReal * r₀) * S.toReal) :=
            mul_le_mul_of_nonneg_left hlocalFinal hCup.le
          _ = (Cup * (((ENNReal.ofReal a)⁻¹ ^ (1/2 : ℝ)).toReal * r₀)) * S.toReal := by ring

end GKEK.Internal.Cauchy

end
