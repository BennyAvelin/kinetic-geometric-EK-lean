/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.KolmogorovGeometry
public import GeometricKineticEK.Frozen.Defs.tiltedEllipsoid
public import GeometricKineticEK.Helper.Regularity.KrSecInterfaceBoundaryCharacteristic
public import GeometricKineticEK.Helper.Regularity.KrSecInterfaceBoundaryNoncharacteristic

/-! # Density on the proof-note past cylinder

The note past fraction step in the proof of Lemma (ca:lem:kinetic-regularity). On the past cylinder
`Q_{r_*}((-2r_*², 0, 0))`, `r_* = 1/20`, a fixed fraction `δ₀ = min (aᵈ) (4⁻ᵈ)` of the volume is
mapped by the ambient `ℓ`-dilation at the boundary point `z` into the interior of the tilted
terminal, with a momentum restriction `η ∈ P` that gives the favourable sign of the divided
expansion. The proof splits on `p̂ = z.p + θ (z.q - qᵢ)` being zero (characteristic) or not
(noncharacteristic) and applies the two boundary lemmas. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal

namespace GKEK.Internal.Capacity

section Volume

variable {d : ℕ}

/-- The product set `I × B(0, ρ) × S` of time, position and momentum in `ℝ × Phase d`. -/
private def npfBox (I : Set ℝ) (ρ : ℝ) (S : Set (GKEK.Pos d)) : Set (ℝ × GKEK.Phase d) :=
  {w | w.1 ∈ I ∧ ‖w.2.q‖ < ρ ∧ w.2.p ∈ S}

private theorem npfBox_eq (I : Set ℝ) (ρ : ℝ) (S : Set (GKEK.Pos d)) :
    npfBox I ρ S =
      (Prod.map id (WithLp.ofLp : GKEK.Phase d → GKEK.Pos d × GKEK.Pos d)) ⁻¹'
        (I ×ˢ (Metric.ball (0 : GKEK.Pos d) ρ ×ˢ S)) := by
  ext w
  simp [npfBox, GKEK.Phase.q, GKEK.Phase.p]

/-- Volume of a time--position--momentum box in `ℝ × Phase d`. -/
private theorem npfBox_volume {I : Set ℝ} (hI : MeasurableSet I) (ρ : ℝ) {S : Set (GKEK.Pos d)}
    (hS : MeasurableSet S) :
    volume (npfBox I ρ S) = volume I * (volume (Metric.ball (0 : GKEK.Pos d) ρ) * volume S) := by
  have hmp : MeasurePreserving
      (Prod.map id (WithLp.ofLp : GKEK.Phase d → GKEK.Pos d × GKEK.Pos d))
      (volume : Measure (ℝ × GKEK.Phase d))
      (volume : Measure (ℝ × (GKEK.Pos d × GKEK.Pos d))) := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod
      (WithLp.volume_preserving_ofLp (GKEK.Pos d) (GKEK.Pos d))
  have hmeas : MeasurableSet (I ×ˢ (Metric.ball (0 : GKEK.Pos d) ρ ×ˢ S)) :=
    hI.prod (Metric.isOpen_ball.measurableSet.prod hS)
  rw [npfBox_eq, hmp.measure_preimage hmeas.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]

/-- Scaling of the volume of a momentum ball. -/
private theorem npf_ball_scale (x : GKEK.Pos d) (ρ : ℝ) {s : ℝ} (hs : 0 < s) :
    volume (Metric.ball x (s * ρ)) =
      ENNReal.ofReal (s ^ d) * volume (Metric.ball (0 : GKEK.Pos d) ρ) := by
  have := Measure.addHaar_ball_mul_of_pos volume x hs ρ
  rwa [finrank_euclideanSpace_fin] at this

/-- The past cylinder `Q_{r_*}((-2r_*², 0, 0))` as a box. -/
private theorem npf_cyl_eq (hr : (0 : ℝ) < 1 / 20) :
    GKEK.kineticCylinder (1 / 20 : ℝ) hr (-2 * (1 / 20 : ℝ) ^ 2, (0 : GKEK.Phase d)) =
      npfBox (Set.Ioc (-2 * (1 / 20 : ℝ) ^ 2 - (1 / 20 : ℝ) ^ 2) (-2 * (1 / 20 : ℝ) ^ 2))
        ((1 / 20 : ℝ) ^ 3) (Metric.ball 0 (1 / 20)) := by
  ext w
  simp [GKEK.kineticCylinder, npfBox, GKEK.Phase.q, GKEK.Phase.p, and_assoc]

/-- On the past cylinder the time lag is in `[2r_*², 3r_*²)`. -/
private theorem npf_time {w : ℝ × GKEK.Phase d}
    (hw : w ∈ GKEK.kineticCylinder (1 / 20 : ℝ) (by norm_num)
      (-2 * (1 / 20 : ℝ) ^ 2, (0 : GKEK.Phase d))) :
    2 * (1 / 20 : ℝ) ^ 2 ≤ -w.1 ∧ -w.1 < 3 * (1 / 20 : ℝ) ^ 2 := by
  rw [npf_cyl_eq] at hw
  obtain ⟨⟨h1, h2⟩, -, -⟩ := hw
  constructor <;> nlinarith

/-- The density estimate on the past cylinder, from a momentum set `P` of relative volume `c`
that is mapped by `Φ` into `S`. -/
private theorem npf_density (Φ : ℝ × GKEK.Phase d → GKEK.Phase d) (S : Set (GKEK.Phase d))
    {P : Set (GKEK.Pos d)} (hP : MeasurableSet P) (hPb : P ⊆ Metric.ball 0 (1 / 20))
    (c : ℝ≥0∞) (hc : c * volume (Metric.ball (0 : GKEK.Pos d) (1 / 20)) ≤ volume P)
    (hmap : ∀ w ∈ GKEK.kineticCylinder (1 / 20 : ℝ) (by norm_num)
      (-2 * (1 / 20 : ℝ) ^ 2, (0 : GKEK.Phase d)), w.2.p ∈ P → Φ w ∈ S) :
    c * volume (GKEK.kineticCylinder (1 / 20 : ℝ) (by norm_num)
      (-2 * (1 / 20 : ℝ) ^ 2, (0 : GKEK.Phase d))) ≤
      volume {w ∈ GKEK.kineticCylinder (1 / 20 : ℝ) (by norm_num)
        (-2 * (1 / 20 : ℝ) ^ 2, (0 : GKEK.Phase d)) | w.2.p ∈ P ∧ Φ w ∈ S} := by
  have hI : MeasurableSet (Set.Ioc (-2 * (1 / 20 : ℝ) ^ 2 - (1 / 20 : ℝ) ^ 2)
      (-2 * (1 / 20 : ℝ) ^ 2)) := measurableSet_Ioc
  have hset : {w ∈ GKEK.kineticCylinder (1 / 20 : ℝ) (by norm_num)
        (-2 * (1 / 20 : ℝ) ^ 2, (0 : GKEK.Phase d)) | w.2.p ∈ P ∧ Φ w ∈ S} =
      npfBox (Set.Ioc (-2 * (1 / 20 : ℝ) ^ 2 - (1 / 20 : ℝ) ^ 2) (-2 * (1 / 20 : ℝ) ^ 2))
        ((1 / 20 : ℝ) ^ 3) P := by
    ext w
    constructor
    · rintro ⟨hw, hwP, -⟩
      rw [npf_cyl_eq] at hw
      exact ⟨hw.1, hw.2.1, hwP⟩
    · intro hw
      have hwE : w ∈ GKEK.kineticCylinder (1 / 20 : ℝ) (by norm_num)
          (-2 * (1 / 20 : ℝ) ^ 2, (0 : GKEK.Phase d)) := by
        rw [npf_cyl_eq]
        exact ⟨hw.1, hw.2.1, hPb hw.2.2⟩
      exact ⟨hwE, hw.2.2, hmap w hwE hw.2.2⟩
  rw [hset, npf_cyl_eq, npfBox_volume hI _ hP,
    npfBox_volume hI _ Metric.isOpen_ball.measurableSet]
  generalize volume (Set.Ioc (-2 * (1 / 20 : ℝ) ^ 2 - (1 / 20 : ℝ) ^ 2)
    (-2 * (1 / 20 : ℝ) ^ 2)) = V1
  generalize volume (Metric.ball (0 : GKEK.Pos d) ((1 / 20 : ℝ) ^ 3)) = V2
  generalize volume (Metric.ball (0 : GKEK.Pos d) (1 / 20)) = B at hc ⊢
  calc c * (V1 * (V2 * B)) = V1 * (V2 * (c * B)) := by ring
    _ ≤ V1 * (V2 * volume P) := by gcongr

end Volume


section Momentum

variable {d : ℕ}

/-- The momentum set `P` of the target: the ball `|η| < a r_*` at a characteristic point, and the
inward ball `|η + (r_*/2) p̂/|p̂|| < r_*/4` otherwise. -/
private def npfP (qi : GKEK.Pos d) (θ r : ℝ) (z : GKEK.Phase d) : Set (GKEK.Pos d) :=
  if ‖z.p + θ • (z.q - qi)‖ = 0 then
    Metric.ball 0 (min (1 / 2) (Real.sqrt θ * r) * (1 / 20))
  else
    Metric.ball (-((1 / 20 : ℝ) / 2) • (‖z.p + θ • (z.q - qi)‖⁻¹ • (z.p + θ • (z.q - qi))))
      ((1 / 20 : ℝ) / 4)

private theorem npfP_measurable (qi : GKEK.Pos d) (θ r : ℝ) (z : GKEK.Phase d) :
    MeasurableSet (npfP qi θ r z) := by
  unfold npfP
  split_ifs <;> exact Metric.isOpen_ball.measurableSet

private theorem npfP_subset {qi : GKEK.Pos d} {θ r : ℝ} (z : GKEK.Phase d) (hθ : 0 < θ)
    (hr : 0 < r) : npfP qi θ r z ⊆ Metric.ball 0 (1 / 20) := by
  have ha0 : 0 < min (1 / 2) (Real.sqrt θ * r) := lt_min (by norm_num) (by positivity)
  have ha1 : min (1 / 2) (Real.sqrt θ * r) ≤ 1 / 2 := min_le_left _ _
  unfold npfP
  split_ifs with hp
  · refine Metric.ball_subset_ball ?_
    nlinarith
  · intro x hx
    rw [mem_ball_zero_iff]
    set c : GKEK.Pos d :=
      -((1 / 20 : ℝ) / 2) • (‖z.p + θ • (z.q - qi)‖⁻¹ • (z.p + θ • (z.q - qi))) with hcdef
    have hc : ‖c‖ = 1 / 40 := by
      rw [hcdef, norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp]
      norm_num
    have h1 : ‖x - c‖ < 1 / 20 / 4 := mem_ball_iff_norm.mp hx
    calc ‖x‖ = ‖(x - c) + c‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - c‖ + ‖c‖ := norm_add_le _ _
      _ < 1 / 20 := by rw [hc]; linarith

/-- The relative volume of the momentum set. -/
private theorem npfP_volume {qi : GKEK.Pos d} {θ r : ℝ} (z : GKEK.Phase d) (hθ : 0 < θ)
    (hr : 0 < r) :
    ENNReal.ofReal (min (min (1 / 2) (Real.sqrt θ * r) ^ d) ((1 / 4 : ℝ) ^ d)) *
        volume (Metric.ball (0 : GKEK.Pos d) (1 / 20)) ≤ volume (npfP qi θ r z) := by
  have ha0 : 0 < min (1 / 2) (Real.sqrt θ * r) := lt_min (by norm_num) (by positivity)
  unfold npfP
  split_ifs with hp
  · rw [npf_ball_scale 0 (1 / 20) ha0]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (min_le_left _ _)) _
  · have : (1 / 20 : ℝ) / 4 = 1 / 4 * (1 / 20) := by ring
    rw [this, npf_ball_scale _ (1 / 20) (by norm_num)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (min_le_right _ _)) _

/-- The favourable sign of the characteristic divided expansion on the past cylinder. -/
private theorem npf_char_ineq {θ r : ℝ} (hθ : 0 < θ) (hr : 0 < r) {η : GKEK.Pos d} {t : ℝ}
    (hη : ‖η‖ < min (1 / 2) (Real.sqrt θ * r) * (1 / 20)) (ht : 2 * (1 / 20 : ℝ) ^ 2 ≤ -t) :
    ‖η‖ ^ 2 - 2 * θ * r ^ 2 * (-t) ≤ -3 * θ * r ^ 2 * (1 / 20 : ℝ) ^ 2 := by
  have h1 : ‖η‖ < Real.sqrt θ * r * (1 / 20) :=
    hη.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (by norm_num))
  have h2 : ‖η‖ ^ 2 ≤ (Real.sqrt θ * r * (1 / 20)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1.le 2
  have h3 : (Real.sqrt θ * r * (1 / 20)) ^ 2 = θ * r ^ 2 * (1 / 20) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hθ.le]
  have h4 : 0 < θ * r ^ 2 := by positivity
  nlinarith

/-- The inward momentum ball makes `⟨p̂, η⟩` negative of size `‖p̂‖ r_*/4`. -/
private theorem npf_inner {phat η : GKEK.Pos d} (hp : ‖phat‖ ≠ 0)
    (hη : η ∈ Metric.ball (-((1 / 20 : ℝ) / 2) • (‖phat‖⁻¹ • phat)) ((1 / 20 : ℝ) / 4)) :
    inner ℝ phat η ≤ -‖phat‖ * (1 / 20 : ℝ) / 4 := by
  set c : GKEK.Pos d := -((1 / 20 : ℝ) / 2) • (‖phat‖⁻¹ • phat) with hc
  have hpc : inner ℝ phat c = -((1 / 20 : ℝ) / 2) * ‖phat‖ := by
    rw [hc, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hsplit : inner ℝ phat η = inner ℝ phat c + inner ℝ phat (η - c) := by
    rw [← inner_add_right, add_sub_cancel]
  have hb : inner ℝ phat (η - c) ≤ ‖phat‖ * ((1 / 20 : ℝ) / 4) := by
    refine (real_inner_le_norm _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (mem_ball_iff_norm.mp hη).le (norm_nonneg _)
  rw [hsplit, hpc]
  nlinarith

end Momentum

section Main

variable {d : ℕ}

/-- If there is no free dimension, the tilted ellipsoid has empty frontier. -/
private theorem npf_one_le {qi : GKEK.Pos d} {θ r : ℝ} {z : GKEK.Phase d}
    (hz : z ∈ frontier (GKEK.tiltedEllipsoid qi θ r)) : 1 ≤ d := by
  by_contra h
  obtain rfl : d = 0 := by omega
  have huniv : GKEK.tiltedEllipsoid qi θ r = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    have h1 : x.q - qi = 0 := Subsingleton.elim _ _
    have h2 : x.p + θ • (x.q - qi) = 0 := Subsingleton.elim _ _
    change ‖x.q - qi‖ ^ 2 + ‖x.p + θ • (x.q - qi)‖ ^ 2 ≤ r ^ 2
    rw [h2, h1, norm_zero]
    nlinarith [sq_nonneg r]
  rw [huniv, frontier_univ] at hz
  exact hz

/-- The interior statement: for small `ℓ`, the momentum set `P` of the past cylinder is mapped by
the ambient `ℓ`-dilation at `z` into the interior of the ellipsoid. -/
private theorem npf_interior {qi : GKEK.Pos d} {θ r : ℝ} (hθ : 0 < θ) (hr : 0 < r)
    {z : GKEK.Phase d} (hz : z ∈ frontier (GKEK.tiltedEllipsoid qi θ r)) :
    ∃ ℓ₀ : ℝ, 0 < ℓ₀ ∧ ∀ ell : ℝ, 0 < ell → ell < ℓ₀ →
      ∀ w ∈ GKEK.kineticCylinder (1 / 20 : ℝ) (by norm_num)
        (-2 * (1 / 20 : ℝ) ^ 2, (0 : GKEK.Phase d)), w.2.p ∈ npfP qi θ r z →
        GKEK.Phase.mk (z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q) (z.p + ell • w.2.p) ∈
          interior (GKEK.tiltedEllipsoid qi θ r) := by
  by_cases hp : ‖z.p + θ • (z.q - qi)‖ = 0
  · obtain ⟨-, -, -, ℓ₀, hℓ₀, hmain⟩ :=
      GKEK.Internal.Regularity.boundaryCharacteristicFraction qi θ r hθ hr z hz
        (norm_eq_zero.mp hp)
    refine ⟨ℓ₀, hℓ₀, fun ell hell hell₀ w hw hwP => ?_⟩
    have hwP' : ‖w.2.p‖ < min (1 / 2) (Real.sqrt θ * r) * (1 / 20) := by
      simpa [npfP, hp] using hwP
    obtain ⟨ht1, ht2⟩ := npf_time hw
    rw [npf_cyl_eq] at hw
    exact (hmain ell hell hell₀ w.1 ht1 ht2 w.2.q hw.2.1 w.2.p hwP').1
  · have hpn : z.p + θ • (z.q - qi) ≠ 0 := fun h => hp (by rw [h, norm_zero])
    obtain ⟨ℓ₀, hℓ₀, hmain⟩ :=
      GKEK.Internal.Regularity.boundaryNoncharacteristicFraction qi θ r hθ hr z hz hpn
    refine ⟨ℓ₀, hℓ₀, fun ell hell hell₀ w hw hwP => ?_⟩
    have hwP' : w.2.p ∈ Metric.ball (-((1 / 20 : ℝ) / 2) •
        (‖z.p + θ • (z.q - qi)‖⁻¹ • (z.p + θ • (z.q - qi)))) ((1 / 20 : ℝ) / 4) := by
      simpa [npfP, hp] using hwP
    obtain ⟨ht1, ht2⟩ := npf_time hw
    rw [npf_cyl_eq] at hw
    exact (hmain ell hell hell₀ w.1 ht1 ht2 w.2.q hw.2.1 w.2.p hwP').1

end Main

/-- **Density on the proof-note past cylinder** (the note past fraction step in the proof of Lemma
(ca:lem:kinetic-regularity)). For the boundary point `z` of the tilted ellipsoid `D`, a fixed
fraction `δ₀ = min (aᵈ) (4⁻ᵈ)` of the past cylinder `Q_{r_*}((-2r_*², 0, 0))`, `r_* = 1/20`, has
momentum in the set `P` and is mapped by the ambient `ℓ`-dilation at `z` into `interior D`, for all
small `ℓ`; on the cylinder the time lag lies in `[2r_*², 3r_*²)`, the characteristic term is at most
`-3θ r² r_*²` for `|η| < a r_*`, and `⟨p̂, η⟩ ≤ -‖p̂‖ r_*/4` on the inward ball otherwise. -/
theorem kineticRegularityNotePastFraction {d : ℕ} (qi : GKEK.Pos d) (θ r : ℝ) (hθ : 0 < θ)
    (hr : 0 < r) (D : Set (GKEK.Phase d)) (hD : D = GKEK.tiltedEllipsoid qi θ r)
    (z : GKEK.Phase d) (hz : z ∈ frontier D) :
    ∃ δ₀ ell₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧ 0 < ell₀ ∧ ell₀ ≤ 1 ∧ ∀ ell, 0 < ell → ell < ell₀ →
      let rstar : ℝ := 1/20
      let E : Set (ℝ × GKEK.Phase d) :=
        GKEK.kineticCylinder rstar (by norm_num) (-2 * rstar ^ 2, (0 : GKEK.Phase d))
      let qhat := z.q - qi
      let phat := z.p + θ • qhat
      let a : ℝ := min (1/2) (Real.sqrt θ * r)
      let P : Set (GKEK.Pos d) :=
        if ‖phat‖ = 0 then Metric.ball 0 (a * rstar)
        else Metric.ball (-(rstar/2) • (‖phat‖⁻¹ • phat)) (rstar/4)
      0 < a ∧ δ₀ ≤ a ^ d ∧ δ₀ ≤ (1/4 : ℝ) ^ d ∧
      ENNReal.ofReal δ₀ * volume E ≤ volume {w ∈ E | w.2.p ∈ P ∧
        GKEK.Phase.mk (z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q) (z.p + ell • w.2.p) ∈
          interior D} ∧
      (∀ w ∈ E, 2 * rstar ^ 2 ≤ -w.1 ∧ -w.1 < 3 * rstar ^ 2) ∧
      (‖phat‖ = 0 → ∀ w ∈ E, ‖w.2.p‖ < a * rstar →
        ‖w.2.p‖ ^ 2 - 2 * θ * r ^ 2 * (-w.1) ≤ -3 * θ * r ^ 2 * rstar ^ 2) ∧
      (‖phat‖ ≠ 0 → ∀ w ∈ E, w.2.p ∈ Metric.ball (-(rstar/2) • (‖phat‖⁻¹ • phat)) (rstar/4) →
        inner ℝ phat w.2.p ≤ -‖phat‖ * rstar / 4) := by
  subst hD
  have hd : 1 ≤ d := npf_one_le hz
  have ha0 : 0 < min (1 / 2) (Real.sqrt θ * r) := lt_min (by norm_num) (by positivity)
  have hδ0 : 0 < min (min (1 / 2) (Real.sqrt θ * r) ^ d) ((1 / 4 : ℝ) ^ d) :=
    lt_min (by positivity) (by positivity)
  have hδ1 : min (min (1 / 2) (Real.sqrt θ * r) ^ d) ((1 / 4 : ℝ) ^ d) < 1 :=
    lt_of_le_of_lt (min_le_right _ _) (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
  obtain ⟨ℓ₀, hℓ₀, hint⟩ := npf_interior hθ hr hz
  refine ⟨_, min 1 ℓ₀, hδ0, hδ1, lt_min one_pos hℓ₀, min_le_left _ _, ?_⟩
  intro ell hell hell₀
  have hell₁ : ell < ℓ₀ := hell₀.trans_le (min_le_right _ _)
  refine ⟨ha0, min_le_left _ _, min_le_right _ _, ?_, fun w hw => npf_time hw, ?_, ?_⟩
  · exact npf_density (fun w => GKEK.Phase.mk (z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q)
      (z.p + ell • w.2.p)) (interior (GKEK.tiltedEllipsoid qi θ r)) (npfP_measurable qi θ r z)
      (npfP_subset z hθ hr) _ (npfP_volume z hθ hr) (hint ell hell hell₁)
  · intro _ w hw hη
    exact npf_char_ineq hθ hr hη (npf_time hw).1
  · intro hp w _ hη
    exact npf_inner hp hη

end GKEK.Internal.Capacity

end
