/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs

/-! # Pointwise section transfer for the recentered regularity route -/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace GKEK.Internal.Capacity

private def kpsOpenCylinder {d : ℕ} : Set (ℝ × GKEK.Phase d) :=
  GKEK.kineticOpenCylinder (1 / 40) (by norm_num) (0, (0 : GKEK.Phase d))

private def kpsCylinder {d : ℕ} : Set (ℝ × GKEK.Phase d) :=
  GKEK.kineticCylinder (1 / 40) (by norm_num) (0, (0 : GKEK.Phase d))

private theorem kpsOpenCylinder_isOpen {d : ℕ} : IsOpen (kpsOpenCylinder (d := d)) := by
  have htime₁ : IsOpen {w : ℝ × GKEK.Phase d | -(1 / 40 : ℝ) ^ 2 < w.1} :=
    isOpen_lt continuous_const continuous_fst
  have htime₂ : IsOpen {w : ℝ × GKEK.Phase d | w.1 < 0} :=
    isOpen_lt continuous_fst continuous_const
  have hq : Continuous fun w : ℝ × GKEK.Phase d => w.2.q := by
    change Continuous (fun w : ℝ × GKEK.Phase d => WithLp.fst w.2)
    exact (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hp : Continuous fun w : ℝ × GKEK.Phase d => w.2.p := by
    change Continuous (fun w : ℝ × GKEK.Phase d => WithLp.snd w.2)
    exact (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hqOpen : IsOpen {w : ℝ × GKEK.Phase d | ‖w.2.q‖ < (1 / 40 : ℝ) ^ 3} :=
    isOpen_lt (continuous_norm.comp hq) continuous_const
  have hpOpen : IsOpen {w : ℝ × GKEK.Phase d | ‖w.2.p‖ < (1 / 40 : ℝ)} :=
    isOpen_lt (continuous_norm.comp hp) continuous_const
  have hset : kpsOpenCylinder (d := d) =
      {w : ℝ × GKEK.Phase d | -(1 / 40 : ℝ) ^ 2 < w.1 ∧ w.1 < 0 ∧
        ‖w.2.q‖ < (1 / 40 : ℝ) ^ 3 ∧ ‖w.2.p‖ < (1 / 40 : ℝ)} := by
    ext w
    simp [kpsOpenCylinder, GKEK.kineticOpenCylinder, GKEK.Phase.q, GKEK.Phase.p]
  rw [hset]
  exact htime₁.inter (htime₂.inter (hqOpen.inter hpOpen))

private theorem kpsCylinder_measurableSet {d : ℕ} : MeasurableSet (kpsCylinder (d := d)) := by
  simp only [kpsCylinder, GKEK.kineticCylinder, Set.ofPred_and]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt (by fun_prop [GKEK.Phase.q]) measurable_const).inter
        (measurableSet_lt (by fun_prop [GKEK.Phase.p]) measurable_const)))

private theorem kpsOpenCylinder_subset {d : ℕ} :
    kpsOpenCylinder (d := d) ⊆ kpsCylinder (d := d) := by
  intro w hw
  have hw' : -(40 ^ 2 : ℝ)⁻¹ < w.1 ∧ w.1 < 0 ∧
      ‖w.2.q‖ < (40 ^ 3 : ℝ)⁻¹ ∧ ‖w.2.p‖ < (40 : ℝ)⁻¹ := by
    simpa [kpsOpenCylinder, GKEK.kineticOpenCylinder,
      GKEK.Phase.q, GKEK.Phase.p] using hw
  rcases hw' with ⟨ht, htop, hq, hp⟩
  simpa [kpsCylinder, GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p] using
    ⟨ht, htop.le, hq, hp⟩

private theorem kps_ae_le_openCylinder {d : ℕ} (g : ℝ × GKEK.Phase d → ℝ)
    (hg : Continuous g) (C : ℝ)
    (hbound : ∀ᵐ w ∂volume.restrict (kpsCylinder (d := d)), g w ≤ C)
    {w : ℝ × GKEK.Phase d} (hw : w ∈ kpsOpenCylinder (d := d)) : g w ≤ C := by
  by_contra hnot
  have hlt : C < g w := lt_of_not_ge hnot
  let O : Set (ℝ × GKEK.Phase d) :=
    kpsOpenCylinder (d := d) ∩ {v | C < g v}
  have hOopen : IsOpen O := by
    dsimp [O]
    exact kpsOpenCylinder_isOpen.inter (isOpen_lt continuous_const hg)
  have hwO : w ∈ O := ⟨hw, hlt⟩
  have hOpos : 0 < volume O := hOopen.measure_pos volume ⟨w, hwO⟩
  have hAE : ∀ᵐ v ∂volume, v ∈ kpsCylinder (d := d) → g v ≤ C :=
    (ae_restrict_iff' kpsCylinder_measurableSet).1 hbound
  have hbadZero : volume {v | ¬ (v ∈ kpsCylinder (d := d) → g v ≤ C)} = 0 :=
    ae_iff.mp hAE
  have hOsub : O ⊆ {v | ¬ (v ∈ kpsCylinder (d := d) → g v ≤ C)} := by
    intro v hv
    have hvK : v ∈ kpsCylinder (d := d) := kpsOpenCylinder_subset hv.1
    exact not_imp_of_and_not ⟨hvK, not_le_of_gt hv.2⟩
  have : volume O = 0 := measure_mono_null hOsub hbadZero
  exact (ne_of_gt hOpos) this

private def kpsScaledPhase {d : ℕ} (z : GKEK.Phase d) (ell : ℝ)
    (w : ℝ × GKEK.Phase d) : GKEK.Phase d :=
  GKEK.Phase.mk (z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q)
    (z.p + ell • w.2.p)

private def kpsSectionPreimage {d : ℕ} (z : GKEK.Phase d) (ell t : ℝ)
    (x : GKEK.Phase d) : ℝ × GKEK.Phase d :=
  (t, GKEK.Phase.mk ((ell ^ 3)⁻¹ • (z.q - (ell ^ 2 * t) • z.p - x.q))
    (ell⁻¹ • (x.p - z.p)))

private theorem kpsPhase_ext {d : ℕ} {x y : GKEK.Phase d}
    (hq : x.q = y.q) (hp : x.p = y.p) : x = y := by
  have hx : x = GKEK.Phase.mk x.q x.p := by
    rw [← WithLp.toLp_ofLp (p := 2) x]
    change WithLp.toLp 2 (WithLp.ofLp x) = WithLp.toLp 2 (x.q, x.p)
    apply WithLp.toLp_injective 2
    rfl
  have hy : y = GKEK.Phase.mk y.q y.p := by
    rw [← WithLp.toLp_ofLp (p := 2) y]
    change WithLp.toLp 2 (WithLp.ofLp y) = WithLp.toLp 2 (y.q, y.p)
    apply WithLp.toLp_injective 2
    rfl
  rw [hx, hy, hq, hp]

private theorem kpsScaledPhase_sectionPreimage {d : ℕ} {z x : GKEK.Phase d}
    {ell t : ℝ} (hell : 0 < ell) :
    kpsScaledPhase z ell (kpsSectionPreimage z ell t x) = x := by
  have hℓ3 : ell ^ 3 * (ell ^ 3)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 3 hell.ne')
  have hℓ : ell * ell⁻¹ = 1 := mul_inv_cancel₀ hell.ne'
  have hq : z.q - (ell ^ 2 * t) • z.p - ell ^ 3 •
      ((ell ^ 3)⁻¹ • (z.q - (ell ^ 2 * t) • z.p - x.q)) = x.q := by
    rw [smul_smul, hℓ3, one_smul]
    abel
  have hp : z.p + ell • (ell⁻¹ • (x.p - z.p)) = x.p := by
    rw [smul_smul, hℓ, one_smul]
    abel
  apply kpsPhase_ext
  · simpa [kpsScaledPhase, kpsSectionPreimage, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p] using hq
  · simpa [kpsScaledPhase, kpsSectionPreimage, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p] using hp

private theorem kpsSectionPreimage_continuous {d : ℕ} (z : GKEK.Phase d)
    (ell t : ℝ) : Continuous (kpsSectionPreimage z ell t) := by
  fun_prop [kpsSectionPreimage, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]

private theorem kpsScaledPhase_continuous {d : ℕ} (z : GKEK.Phase d)
    (ell : ℝ) : Continuous (kpsScaledPhase z ell) := by
  fun_prop [kpsScaledPhase, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]

private theorem kps_section_limit_bound {d : ℕ}
    (D A : Set (GKEK.Phase d)) (z : GKEK.Phase d)
    (hk : {r : ℝ // 0 < r} → {f : C(GKEK.Phase d, ℝ) // ∀ x, 0 ≤ f x ∧ f x ≤ 1})
    (hlimit : GKEK.Phase d → ℝ)
    (hpoint : ∀ x, Tendsto (fun k : {r : ℝ // 0 < r} => (hk k).1 x)
      atTop (𝓝 (hlimit x)))
    (ell₀ : ℝ) (θ₀ : ℝ) (hθ₀ : 0 < θ₀ ∧ θ₀ < 1)
    (M : ℝ → ℝ) (e : ℝ → {r : ℝ // 0 < r} → ℝ)
    (he : ∀ ell, 0 < ell → ell < ell₀ → Tendsto (e ell) atTop (𝓝 0))
    (fScaled : ℝ → {r : ℝ // 0 < r} → ℝ × GKEK.Phase d → ℝ)
    (hscale : ∀ ell j w, 0 < ell → ell < ell₀ →
      fScaled ell j w = if D = A then 1 - (hk j).1
        (GKEK.Phase.mk (z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q)
          (z.p + ell • w.2.p)) else (hk j).1
        (GKEK.Phase.mk (z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q)
          (z.p + ell • w.2.p)))
    (hcontract : ∀ ell (_hell : 0 < ell), ell < ell₀ → ∀ β : ℝ, 0 < β → β < M ell →
      ∀ᶠ j : {r : ℝ // 0 < r} in atTop,
        ∀ᵐ w ∂volume.restrict (kpsCylinder (d := d)),
          fScaled ell j w ≤ (1 - θ₀) * (M ell + e ell j) + θ₀ * β)
    (hzero : ∀ ell (_hell : 0 < ell), ell < ell₀ → M ell = 0 →
      ∀ᶠ j : {r : ℝ // 0 < r} in atTop,
        ∀ᵐ w ∂volume.restrict (kpsCylinder (d := d)), fScaled ell j w ≤ e ell j)
    (ell : ℝ) (hell : 0 < ell) (helllt : ell < ell₀)
    (hM : 0 ≤ M ell) :
    ∃ V, IsOpen V ∧ z ∈ V ∧
      ∀ x ∈ V, (if D = A then 1 - hlimit x else hlimit x) ≤ (1 - θ₀) * M ell := by
  let R : ℝ := 1 / 40
  let τ : ℝ := min (R ^ 2 / 2) (ell * R ^ 3 / (2 * (1 + ‖z.p‖)))
  have hθpos : 0 < θ₀ := hθ₀.1
  have hR : 0 < R := by norm_num [R]
  have hR2 : 0 < R ^ 2 := by positivity
  have hR3 : 0 < R ^ 3 := by positivity
  have hτ₁ : 0 < R ^ 2 / 2 := by positivity
  have hτ₂ : 0 < ell * R ^ 3 / (2 * (1 + ‖z.p‖)) := by positivity
  have hτ : 0 < τ := lt_min hτ₁ hτ₂
  have hτle₁ : τ ≤ R ^ 2 / 2 := min_le_left _ _
  have hτle₂ : τ ≤ ell * R ^ 3 / (2 * (1 + ‖z.p‖)) := min_le_right _ _
  have hτlt : τ < R ^ 2 := by
    calc
      τ ≤ R ^ 2 / 2 := hτle₁
      _ < R ^ 2 := by nlinarith
  have hden : 0 < 2 * (1 + ‖z.p‖) := by positivity
  have hratio : τ / ell ≤ R ^ 3 / (2 * (1 + ‖z.p‖)) := by
    apply (div_le_iff₀ hell).2
    calc
      τ ≤ ell * R ^ 3 / (2 * (1 + ‖z.p‖)) := hτle₂
      _ = (R ^ 3 / (2 * (1 + ‖z.p‖))) * ell := by ring
  have hfrac : ‖z.p‖ / (2 * (1 + ‖z.p‖)) < 1 := by
    apply (div_lt_one hden).2
    nlinarith [norm_nonneg z.p]
  have hqSmall : (τ / ell) * ‖z.p‖ < R ^ 3 := by
    calc
      (τ / ell) * ‖z.p‖ ≤ (R ^ 3 / (2 * (1 + ‖z.p‖))) * ‖z.p‖ :=
        mul_le_mul_of_nonneg_right hratio (norm_nonneg _)
      _ = R ^ 3 * (‖z.p‖ / (2 * (1 + ‖z.p‖))) := by ring
      _ < R ^ 3 * 1 := mul_lt_mul_of_pos_left hfrac hR3
      _ = R ^ 3 := by ring
  have hcoeff : (ell ^ 3)⁻¹ * (ell ^ 2 * τ) = τ / ell := by
    field_simp [ne_of_gt hell]
  have hqsmul : (ell ^ 3)⁻¹ • ((ell ^ 2 * τ) • z.p) = (τ / ell) • z.p := by
    rw [smul_smul, hcoeff]
  have hinner : z.q - (ell ^ 2 * (-τ)) • z.p - z.q = (ell ^ 2 * τ) • z.p := by
    have hneg : ell ^ 2 * (-τ) = -(ell ^ 2 * τ) := by ring
    rw [hneg, neg_smul]
    abel
  have hcenterPhase : (kpsSectionPreimage z ell (-τ) z).2 =
      GKEK.Phase.mk ((τ / ell) • z.p) 0 := by
    apply kpsPhase_ext
    · simpa [kpsSectionPreimage, GKEK.Phase.q, GKEK.Phase.mk,
        WithLp.ofLp_toLp, hinner] using hqsmul
    · simp [kpsSectionPreimage, GKEK.Phase.q, GKEK.Phase.p,
        GKEK.Phase.mk]
  let V : Set (GKEK.Phase d) :=
    (kpsSectionPreimage z ell (-τ)) ⁻¹' kpsOpenCylinder
  have hVopen : IsOpen V := by
    dsimp [V]
    exact kpsOpenCylinder_isOpen.preimage (kpsSectionPreimage_continuous z ell (-τ))
  have hzV : z ∈ V := by
    have htime : -(R ^ 2) < -τ := by linarith
    have htop : -τ < 0 := neg_lt_zero.mpr hτ
    have hqCenterNorm : ‖(ell ^ 3)⁻¹ • ((ell ^ 2 * τ) • z.p)‖ < R ^ 3 := by
      rw [hqsmul, norm_smul,
        Real.norm_of_nonneg (div_nonneg hτ.le hell.le)]
      exact hqSmall
    have hmem : (kpsSectionPreimage z ell (-τ) z) ∈ kpsOpenCylinder := by
      dsimp [kpsOpenCylinder, GKEK.kineticOpenCylinder, kpsSectionPreimage]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [R] using (neg_lt_neg hτlt)
      · exact neg_lt_zero.mpr hτ
      · simpa [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
          WithLp.ofLp_toLp, R] using hqCenterNorm
      · simp [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk, WithLp.ofLp_toLp]
    exact hmem
  have hcontinuous (j : {r : ℝ // 0 < r}) : Continuous (fScaled ell j) := by
    have hcomp : Continuous (fun w : ℝ × GKEK.Phase d =>
        (hk j).1 (kpsScaledPhase z ell w)) :=
      (hk j).1.continuous.comp (kpsScaledPhase_continuous z ell)
    have hC : Continuous (fun w : ℝ × GKEK.Phase d => if D = A then
        1 - (hk j).1 (kpsScaledPhase z ell w) else (hk j).1 (kpsScaledPhase z ell w)) := by
      by_cases hDA : D = A
      · have hone : Continuous (fun _ : ℝ × GKEK.Phase d => (1 : ℝ)) := continuous_const
        have hsub : Continuous (fun w : ℝ × GKEK.Phase d =>
            1 - (hk j).1 (kpsScaledPhase z ell w)) := by
          convert hone.sub hcomp using 1
        simpa [hDA] using hsub
      · simpa [hDA] using hcomp
    have hformula : fScaled ell j = fun w => if D = A then
        1 - (hk j).1 (kpsScaledPhase z ell w) else (hk j).1 (kpsScaledPhase z ell w) := by
      funext w
      simpa [kpsScaledPhase] using hscale ell j w hell helllt
    simpa [hformula] using hC
  have hpointwise (x : GKEK.Phase d) (hxV : x ∈ V) :
      (if D = A then 1 - hlimit x else hlimit x) ≤ (1 - θ₀) * M ell := by
    have hw : kpsSectionPreimage z ell (-τ) x ∈ kpsOpenCylinder := hxV
    have hinverse (j : {r : ℝ // 0 < r}) :
        fScaled ell j (kpsSectionPreimage z ell (-τ) x) =
          if D = A then 1 - (hk j).1 x else (hk j).1 x := by
      have hsc := hscale ell j (kpsSectionPreimage z ell (-τ) x) hell helllt
      calc
        fScaled ell j (kpsSectionPreimage z ell (-τ) x) =
            if D = A then 1 - (hk j).1
                (kpsScaledPhase z ell (kpsSectionPreimage z ell (-τ) x))
              else (hk j).1 (kpsScaledPhase z ell (kpsSectionPreimage z ell (-τ) x)) := by
          simpa [kpsScaledPhase] using hsc
        _ = if D = A then 1 - (hk j).1 x else (hk j).1 x := by
          rw [kpsScaledPhase_sectionPreimage hell]
    have hlimitval : Tendsto (fun j : {r : ℝ // 0 < r} =>
        if D = A then 1 - (hk j).1 x else (hk j).1 x) atTop
        (𝓝 (if D = A then 1 - hlimit x else hlimit x)) := by
      by_cases hDA : D = A
      · simpa [hDA] using (tendsto_const_nhds.sub (hpoint x))
      · simpa [hDA] using hpoint x
    by_cases hzeroM : M ell = 0
    · have hAE : ∀ᶠ j : {r : ℝ // 0 < r} in atTop,
          ∀ᵐ w ∂volume.restrict (kpsCylinder (d := d)), fScaled ell j w ≤ e ell j :=
        hzero ell hell helllt hzeroM
      have hall : ∀ᶠ j : {r : ℝ // 0 < r} in atTop,
          ∀ w ∈ kpsOpenCylinder (d := d), fScaled ell j w ≤ e ell j := by
        filter_upwards [hAE] with j hj w hw
        exact kps_ae_le_openCylinder (fScaled ell j) (hcontinuous j) (e ell j) hj hw
      have hle : ∀ᶠ j : {r : ℝ // 0 < r} in atTop,
          (if D = A then 1 - (hk j).1 x else (hk j).1 x) ≤ e ell j := by
        filter_upwards [hall] with j hj
        rw [← hinverse j]
        exact hj _ hw
      have hlimle := le_of_tendsto_of_tendsto hlimitval (he ell hell helllt) hle
      simpa [hzeroM] using hlimle
    · have hMpos : 0 < M ell := lt_of_le_of_ne hM (Ne.symm hzeroM)
      by_contra hnot
      have hgt : (1 - θ₀) * M ell <
          (if D = A then 1 - hlimit x else hlimit x) := lt_of_not_ge hnot
      let β : ℝ := min (M ell / 2)
        (((if D = A then 1 - hlimit x else hlimit x) - (1 - θ₀) * M ell) /
          (2 * θ₀))
      have hβpos : 0 < β := by
        dsimp [β]
        apply lt_min
        · positivity
        · exact div_pos (by linarith) (mul_pos (by norm_num) hθpos)
      have hβlt : β < M ell := by
        dsimp [β]
        have : min (M ell / 2)
            (((if D = A then 1 - hlimit x else hlimit x) - (1 - θ₀) * M ell) /
              (2 * θ₀)) ≤ M ell / 2 := min_le_left _ _
        linarith
      have hAE : ∀ᶠ j : {r : ℝ // 0 < r} in atTop,
          ∀ᵐ w ∂volume.restrict (kpsCylinder (d := d)),
            fScaled ell j w ≤ (1 - θ₀) * (M ell + e ell j) + θ₀ * β :=
        hcontract ell hell helllt β hβpos hβlt
      have hall : ∀ᶠ j : {r : ℝ // 0 < r} in atTop,
          ∀ w ∈ kpsOpenCylinder (d := d),
            fScaled ell j w ≤ (1 - θ₀) * (M ell + e ell j) + θ₀ * β := by
        filter_upwards [hAE] with j hj w hw
        exact kps_ae_le_openCylinder (fScaled ell j) (hcontinuous j)
          ((1 - θ₀) * (M ell + e ell j) + θ₀ * β) hj hw
      have hle : ∀ᶠ j : {r : ℝ // 0 < r} in atTop,
          (if D = A then 1 - (hk j).1 x else (hk j).1 x) ≤
            (1 - θ₀) * (M ell + e ell j) + θ₀ * β := by
        filter_upwards [hall] with j hj
        rw [← hinverse j]
        exact hj _ hw
      have hright : Tendsto
          (fun j : {r : ℝ // 0 < r} =>
            (1 - θ₀) * (M ell + e ell j) + θ₀ * β) atTop
          (𝓝 ((1 - θ₀) * M ell + θ₀ * β)) := by
        convert (((tendsto_const_nhds.add (he ell hell helllt)).const_mul
          (1 - θ₀)).add tendsto_const_nhds) using 1
        simp
      have hlimle := le_of_tendsto_of_tendsto hlimitval hright hle
      have hβle : β ≤
          ((if D = A then 1 - hlimit x else hlimit x) - (1 - θ₀) * M ell) /
            (2 * θ₀) := by
        dsimp [β]
        exact min_le_right _ _
      have hβle' : 2 * θ₀ * β ≤
          (if D = A then 1 - hlimit x else hlimit x) - (1 - θ₀) * M ell := by
        calc
          2 * θ₀ * β ≤ 2 * θ₀ *
              (((if D = A then 1 - hlimit x else hlimit x) - (1 - θ₀) * M ell) /
                (2 * θ₀)) := mul_le_mul_of_nonneg_left hβle (by positivity)
          _ = _ := by field_simp [ne_of_gt hθpos]
      have hβbound : θ₀ * β ≤
          ((if D = A then 1 - hlimit x else hlimit x) - (1 - θ₀) * M ell) / 2 := by
        nlinarith [hβle']
      nlinarith [hθ₀.1, hθ₀.2, hβbound]
  refine ⟨V, hVopen, hzV, ?_⟩
  intro x hx
  exact hpointwise x hx

/-- Pointwise section transfer for the note pointwise section step in the proof of Lemma
(ca:lem:kinetic-regularity). -/
theorem kineticRegularityNotePointwiseSection {d : ℕ} (hd : 1 ≤ d)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (A B : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (D : Set (GKEK.Phase d)) (hD : D = A.1 ∨ D = B.1)
    (z : GKEK.Phase d) (hz : z ∈ frontier D)
    (hk : {r : ℝ // 0 < r} → {f : C(GKEK.Phase d, ℝ) // ∀ x, 0 ≤ f x ∧ f x ≤ 1})
    (hlimit : GKEK.Phase d → ℝ)
    (hpoint : ∀ x, Tendsto (fun k : {r : ℝ // 0 < r} => (hk k).1 x)
      atTop (𝓝 (hlimit x)))
    (ell₀ : ℝ) (hell₀ : 0 < ell₀) (θ₀ : ℝ) (hθ₀ : 0 < θ₀ ∧ θ₀ < 1)
    (M : ℝ → ℝ) (e : ℝ → {r : ℝ // 0 < r} → ℝ)
    (he : ∀ ell, 0 < ell → ell < ell₀ → Tendsto (e ell) atTop (𝓝 0))
    (fScaled : ℝ → {r : ℝ // 0 < r} → ℝ × GKEK.Phase d → ℝ)
    (hscale : ∀ ell j w, 0 < ell → ell < ell₀ →
      fScaled ell j w = if D = A.1 then 1 - (hk j).1
        (GKEK.Phase.mk (z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q)
          (z.p + ell • w.2.p)) else (hk j).1
        (GKEK.Phase.mk (z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q)
          (z.p + ell • w.2.p)))
    (hMnonneg : ∀ ell, 0 < ell → ell < ell₀ → 0 ≤ M ell)
    (hcontract : ∀ ell (hell : 0 < ell), ell < ell₀ → ∀ β : ℝ,
      0 < β → β < M ell → ∀ᶠ j : {r : ℝ // 0 < r} in atTop,
        ∀ᵐ w ∂volume.restrict
          (GKEK.kineticCylinder (1 / 40) (by norm_num) (0, (0 : GKEK.Phase d))),
          fScaled ell j w ≤ (1 - θ₀) * (M ell + e ell j) + θ₀ * β)
    (hzero : ∀ ell (hell : 0 < ell), ell < ell₀ → M ell = 0 →
      ∀ᶠ j : {r : ℝ // 0 < r} in atTop,
        ∀ᵐ w ∂volume.restrict
          (GKEK.kineticCylinder (1 / 40) (by norm_num) (0, (0 : GKEK.Phase d))),
          fScaled ell j w ≤ e ell j)
    (hrecurrence : ∀ ell (_hell : 0 < ell), ell < ell₀ →
      M ((1 / 20 / 8) * ell) ≤ (1 - θ₀) * M ell) :
    Tendsto hlimit (𝓝 z) (𝓝 (if D = A.1 then 1 else 0)) ∧
      hlimit z = (if D = A.1 then 1 else 0) ∧
      ∀ δ : ℝ, 0 < δ → ∃ V, IsOpen V ∧ z ∈ V ∧
        ∀ x ∈ V, |(if D = A.1 then 1 - hlimit x else hlimit x)| ≤ δ := by
  have _keepHd := hd
  have _keepULip := hUlip
  have _keepU0 := hU0
  have _keepUconf := hUconf
  have _keepGamma := hγ
  have _keepEpsilon := hε
  have _keepB := B
  have _keepAB := hAB
  have _keepD := hD
  have _keepBoundary := hz
  let a : ℝ := 1 / 20 / 8
  let q : ℝ := 1 - θ₀
  let ellSeq : ℕ → ℝ := fun n => a ^ n * (ell₀ / 2)
  have ha : 0 < a := by norm_num [a]
  have haLe : a ≤ 1 := by norm_num [a]
  have hqpos : 0 < q := by dsimp [q]; linarith [hθ₀.2]
  have hqle : q ≤ 1 := by dsimp [q]; linarith [hθ₀.1]
  have hqlt : q < 1 := by dsimp [q]; linarith [hθ₀.1]
  have hellSeq (n : ℕ) : 0 < ellSeq n ∧ ellSeq n < ell₀ := by
    have hpow : a ^ n ≤ 1 := pow_le_one₀ ha.le haLe
    constructor
    · dsimp [ellSeq]
      positivity
    · dsimp [ellSeq]
      have h₀ : 0 ≤ a ^ n := (pow_nonneg ha.le n)
      have hm : a ^ n * (ell₀ / 2) ≤ 1 * (ell₀ / 2) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
      nlinarith [hell₀]
  have hMstart : 0 ≤ M (ellSeq 0) := hMnonneg _ (hellSeq 0).1 (hellSeq 0).2
  have hMiter (n : ℕ) : M (ellSeq n) ≤ q ^ n * M (ellSeq 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
        have hrec := hrecurrence (ellSeq n) (hellSeq n).1 (hellSeq n).2
        have hnext : ellSeq (n + 1) = a * ellSeq n := by
          simp [ellSeq, a, pow_succ]
          ring
        rw [hnext]
        calc
          M (a * ellSeq n) ≤ q * M (ellSeq n) := by simpa [a, q] using hrec
          _ ≤ q * (q ^ n * M (ellSeq 0)) :=
            mul_le_mul_of_nonneg_left ih hqpos.le
          _ = q ^ (n + 1) * M (ellSeq 0) := by rw [pow_succ]; ring
  have hpowTendsto : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hqpos.le hqlt
  have hboundTendsto : Tendsto (fun n : ℕ => q ^ n * M (ellSeq 0)) atTop (𝓝 0) := by
    simpa using hpowTendsto.mul_const (M (ellSeq 0))
  have hlocal : ∀ δ : ℝ, 0 < δ →
      ∃ V, IsOpen V ∧ z ∈ V ∧ ∀ x ∈ V,
        |(if D = A.1 then 1 - hlimit x else hlimit x)| ≤ δ := by
    intro δ hδ
    obtain ⟨n, hn⟩ := (hboundTendsto.eventually (Iio_mem_nhds hδ)).exists
    have hloc := kps_section_limit_bound D A.1 z hk hlimit hpoint ell₀ θ₀ hθ₀
      M e he fScaled hscale hcontract hzero (ellSeq n)
      (hellSeq n).1 (hellSeq n).2 (hMnonneg _ (hellSeq n).1 (hellSeq n).2)
    rcases hloc with ⟨V, hVopen, hzV, hV⟩
    refine ⟨V, hVopen, hzV, ?_⟩
    intro x hx
    have hlimrange : 0 ≤ hlimit x ∧ hlimit x ≤ 1 := by
      constructor
      · exact ge_of_tendsto' (hpoint x) (fun j => ((hk j).2 x).1)
      · exact le_of_tendsto' (hpoint x) (fun j => ((hk j).2 x).2)
    have herrnonneg : 0 ≤ (if D = A.1 then 1 - hlimit x else hlimit x) := by
      by_cases hDA : D = A.1
      · rw [ite_eq_left hDA]
        exact sub_nonneg.mpr hlimrange.2
      · rw [ite_eq_right hDA]
        exact hlimrange.1
    have hMell : 0 ≤ M (ellSeq n) := hMnonneg _ (hellSeq n).1 (hellSeq n).2
    have hdec : (1 - θ₀) * M (ellSeq n) ≤ q ^ n * M (ellSeq 0) := by
      calc
        (1 - θ₀) * M (ellSeq n) = q * M (ellSeq n) := by rfl
        _ ≤ M (ellSeq n) := by
          simpa using (mul_le_mul_of_nonneg_right hqle hMell)
        _ ≤ q ^ n * M (ellSeq 0) := hMiter n
    have hstrict : (if D = A.1 then 1 - hlimit x else hlimit x) < δ := by
      calc
        (if D = A.1 then 1 - hlimit x else hlimit x) ≤
            (1 - θ₀) * M (ellSeq n) := hV x hx
        _ ≤ q ^ n * M (ellSeq 0) := hdec
        _ < δ := hn
    have hval : (if D = A.1 then 1 - hlimit x else hlimit x) ≤ δ := hstrict.le
    simpa [abs_of_nonneg herrnonneg] using hval
  have herrorNonneg : 0 ≤ (if D = A.1 then 1 - hlimit z else hlimit z) := by
    have hrange : 0 ≤ hlimit z ∧ hlimit z ≤ 1 := by
      constructor
      · exact ge_of_tendsto' (hpoint z) (fun j => ((hk j).2 z).1)
      · exact le_of_tendsto' (hpoint z) (fun j => ((hk j).2 z).2)
    by_cases hDA : D = A.1
    · rw [ite_eq_left hDA]
      exact sub_nonneg.mpr hrange.2
    · rw [ite_eq_right hDA]
      exact hrange.1
  have herrorZero : (if D = A.1 then 1 - hlimit z else hlimit z) = 0 := by
    by_contra hne
    have hpos : 0 < (if D = A.1 then 1 - hlimit z else hlimit z) :=
      lt_of_le_of_ne herrorNonneg (Ne.symm hne)
    obtain ⟨V, _, hzV, hV⟩ := hlocal _ (half_pos hpos)
    have hpointbound := hV z hzV
    have hhalf : (if D = A.1 then 1 - hlimit z else hlimit z) ≤
        (if D = A.1 then 1 - hlimit z else hlimit z) / 2 := by
      simpa [abs_of_nonneg herrorNonneg] using hpointbound
    linarith
  have hvalue : hlimit z = (if D = A.1 then 1 else 0) := by
    by_cases hDA : D = A.1
    · rw [ite_eq_left hDA] at herrorZero ⊢
      linarith
    · rw [ite_eq_right hDA] at herrorZero ⊢
      exact herrorZero
  have htendsto : Tendsto hlimit (𝓝 z) (𝓝 (if D = A.1 then 1 else 0)) := by
    apply Metric.tendsto_nhds.2
    intro δ hδ
    obtain ⟨V, hVopen, hzV, hV⟩ := hlocal (δ / 2) (by linarith)
    have hVmem : V ∈ 𝓝 z := hVopen.mem_nhds hzV
    filter_upwards [hVmem] with x hx
    have hrange : 0 ≤ hlimit x ∧ hlimit x ≤ 1 := by
      constructor
      · exact ge_of_tendsto' (hpoint x) (fun j => ((hk j).2 x).1)
      · exact le_of_tendsto' (hpoint x) (fun j => ((hk j).2 x).2)
    have herrnonneg : 0 ≤ (if D = A.1 then 1 - hlimit x else hlimit x) := by
      by_cases hDA : D = A.1
      · rw [ite_eq_left hDA]
        exact sub_nonneg.mpr hrange.2
      · rw [ite_eq_right hDA]
        exact hrange.1
    have hdist : dist (hlimit x) (if D = A.1 then 1 else 0) =
        |(if D = A.1 then 1 - hlimit x else hlimit x)| := by
      by_cases hDA : D = A.1
      · simp only [ite_eq_left hDA, Real.dist_eq, abs_sub_comm]
      · simp only [ite_eq_right hDA, Real.dist_eq, sub_zero]
    rw [hdist]
    calc
      |(if D = A.1 then 1 - hlimit x else hlimit x)| ≤ δ / 2 := hV x hx
      _ < δ := by linarith
  exact ⟨htendsto, hvalue, hlocal⟩

end GKEK.Internal.Capacity

end
