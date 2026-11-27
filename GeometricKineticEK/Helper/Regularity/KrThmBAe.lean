/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrEqIntrinsic
public import GeometricKineticEK.Helper.Regularity.KrThmBRepresentative
public import GeometricKineticEK.Helper.Regularity.KrThmBCylinderNesting

/-! # Almost-everywhere identification of the Hölder representative -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace GKEK.Internal.Regularity

private def holderAeRadius (j : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (1 / 40 : ℝ) ^ j

private theorem holderAeRadiusPos (j : ℕ) : 0 < holderAeRadius j := by
  dsimp [holderAeRadius]
  positivity

private theorem holderAeHalfRadiusPos (j : ℕ) : 0 < holderAeRadius j / 2 :=
  div_pos (holderAeRadiusPos j) (by norm_num)

private theorem holderAeRadiusLeHalf (j : ℕ) : holderAeRadius j ≤ 1 / 2 := by
  dsimp [holderAeRadius]
  have hpow : (1 / 40 : ℝ) ^ j ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

private theorem holderAeRadius_eq_nesting (j : ℕ) :
    holderAeRadius j = 1 / (2 * (40 : ℝ) ^ j) := by
  dsimp [holderAeRadius]
  rw [div_pow, one_pow]
  field_simp

private def holderAeLowerBounds {d : ℕ} (f : ℝ × GKEK.Phase d → ℝ)
    (Q : Set (ℝ × GKEK.Phase d)) : Set ℝ :=
  {a | ∀ᵐ y ∂volume.restrict Q, a ≤ f y}

private def holderAeUpperBounds {d : ℕ} (f : ℝ × GKEK.Phase d → ℝ)
    (Q : Set (ℝ × GKEK.Phase d)) : Set ℝ :=
  {b | ∀ᵐ y ∂volume.restrict Q, f y ≤ b}

private theorem holderAeEssentialInterval {d : ℕ} (f : ℝ × GKEK.Phase d → ℝ)
    (Q : Set (ℝ × GKEK.Phase d)) (a b : ℝ)
    (hab : ∀ᵐ y ∂volume.restrict Q, a ≤ f y ∧ f y ≤ b) :
    (∀ᵐ y ∂volume.restrict Q,
      sSup (holderAeLowerBounds f Q) ≤ f y ∧
        f y ≤ sInf (holderAeUpperBounds f Q)) := by
  have hlow : IsBoundedUnder (· ≥ ·) (ae (volume.restrict Q)) f :=
    ⟨a, hab.mono fun _ h => h.1⟩
  have hhigh : IsBoundedUnder (· ≤ ·) (ae (volume.restrict Q)) f :=
    ⟨b, hab.mono fun _ h => h.2⟩
  have hessLow : ∀ᵐ y ∂volume.restrict Q, essInf f (volume.restrict Q) ≤ f y :=
    ae_essInf_le hlow
  have hessHigh : ∀ᵐ y ∂volume.restrict Q, f y ≤ essSup f (volume.restrict Q) :=
    ae_le_essSup hhigh
  have hlowEq : essInf f (volume.restrict Q) = sSup (holderAeLowerBounds f Q) := by
    rw [essInf_eq_sSup]
    congr 1
    ext c
    simp only [holderAeLowerBounds, ae_iff, not_le]
  have hhighEq : essSup f (volume.restrict Q) = sInf (holderAeUpperBounds f Q) := by
    rw [essSup_eq_sInf]
    congr 1
    ext c
    simp only [holderAeUpperBounds, ae_iff, not_le]
  filter_upwards [hessLow, hessHigh] with y hylo hyhi
  rw [← hlowEq, ← hhighEq]
  exact ⟨hylo, hyhi⟩

private theorem holderAeLowerLeUpper {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (hμ : μ ≠ 0) (f : α → ℝ) {a b : ℝ}
    (ha : ∀ᵐ x ∂μ, a ≤ f x) (hb : ∀ᵐ x ∂μ, f x ≤ b) : a ≤ b := by
  by_contra hab
  have hba : b < a := not_le.mp hab
  have hfalse : ∀ᵐ x ∂μ, False := by
    filter_upwards [ha, hb] with x hxa hxb
    exact (not_le_of_gt hba) (hxa.trans hxb)
  have hzero : μ Set.univ = 0 := by
    simpa only [ae_iff, not_false_eq_true, Set.ofPred_true] using hfalse
  exact hμ (Measure.measure_univ_eq_zero.mp hzero)

private theorem holderAeLowerBddAbove {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (Q : Set (ℝ × GKEK.Phase d))
    (hμ : volume.restrict Q ≠ 0) {a b : ℝ}
    (hab : ∀ᵐ y ∂volume.restrict Q, a ≤ f y ∧ f y ≤ b) :
    BddAbove (holderAeLowerBounds f Q) := by
  refine ⟨b, ?_⟩
  intro c hc
  change (∀ᵐ y ∂volume.restrict Q, c ≤ f y) at hc
  exact holderAeLowerLeUpper (volume.restrict Q) hμ f hc
    (hab.mono fun _ h => h.2)

private theorem holderAeUpperBddBelow {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (Q : Set (ℝ × GKEK.Phase d))
    (hμ : volume.restrict Q ≠ 0) {a b : ℝ}
    (hab : ∀ᵐ y ∂volume.restrict Q, a ≤ f y ∧ f y ≤ b) :
    BddBelow (holderAeUpperBounds f Q) := by
  refine ⟨a, ?_⟩
  intro c hc
  change (∀ᵐ y ∂volume.restrict Q, f y ≤ c) at hc
  exact holderAeLowerLeUpper (volume.restrict Q) hμ f
    (hab.mono fun _ h => h.1) hc

private theorem holderAeCylinderSubsetRadius {d : ℕ} {r R : ℝ}
    (hr : 0 < r) (hR : r ≤ R) (z₀ : ℝ × GKEK.Phase d) :
    GKEK.kineticCylinder r hr z₀ ⊆
      GKEK.kineticCylinder R (lt_of_lt_of_le hr hR) z₀ := by
  intro z hz
  have hz' : z₀.1 - r ^ 2 < z.1 ∧ z.1 ≤ z₀.1 ∧
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < r ^ 3 ∧
      ‖z.2.p - z₀.2.p‖ < r := by
    simpa [GKEK.kineticCylinder] using hz
  rcases hz' with ⟨ht, htop, hq, hp⟩
  have hr2 : r ^ 2 ≤ R ^ 2 := by gcongr
  have hr3 : r ^ 3 ≤ R ^ 3 := by gcongr
  have hgoal : z₀.1 - R ^ 2 < z.1 ∧ z.1 ≤ z₀.1 ∧
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < R ^ 3 ∧
      ‖z.2.p - z₀.2.p‖ < R :=
    ⟨by nlinarith, htop, lt_of_lt_of_le hq hr3, lt_of_lt_of_le hp hR⟩
  simpa [GKEK.kineticCylinder] using hgoal

private theorem holderAeOpenCylinderIsOpen {d : ℕ} {r : ℝ} (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) : IsOpen (GKEK.kineticOpenCylinder r hr z₀) := by
  have hbottom : IsOpen {z : ℝ × GKEK.Phase d | z₀.1 - r ^ 2 < z.1} :=
    isOpen_lt continuous_const continuous_fst
  have htop : IsOpen {z : ℝ × GKEK.Phase d | z.1 - z₀.1 < 0} :=
    isOpen_lt (continuous_fst.sub continuous_const) continuous_const
  have hqcoord : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) :=
    (WithLp.continuous_fst 2 _ _).comp continuous_snd
  have hpcoord : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) :=
    (WithLp.continuous_snd 2 _ _).comp continuous_snd
  have hqcont : Continuous (fun z : ℝ × GKEK.Phase d =>
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖) := by
    exact continuous_norm.comp
      (hqcoord.sub continuous_const |>.sub ((continuous_fst.sub continuous_const).smul
        continuous_const))
  have hq : IsOpen {z : ℝ × GKEK.Phase d |
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < r ^ 3} :=
    isOpen_lt hqcont continuous_const
  have hpcont : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.p - z₀.2.p‖) :=
    continuous_norm.comp (hpcoord.sub continuous_const)
  have hp : IsOpen {z : ℝ × GKEK.Phase d | ‖z.2.p - z₀.2.p‖ < r} :=
    isOpen_lt hpcont continuous_const
  convert hbottom.inter (htop.inter (hq.inter hp)) using 1
  ext z
  simp [GKEK.kineticOpenCylinder]

private theorem holderAeOpenSubsetClosed {d : ℕ} {r : ℝ}
    (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    GKEK.kineticOpenCylinder r hr z₀ ⊆ GKEK.kineticCylinder r hr z₀ := by
  intro z hz
  have hz' : z₀.1 - r ^ 2 < z.1 ∧ z.1 < z₀.1 ∧
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < r ^ 3 ∧
      ‖z.2.p - z₀.2.p‖ < r := by
    simpa [GKEK.kineticOpenCylinder] using hz
  rcases hz' with ⟨ht, htop, hq, hp⟩
  have hgoal : z₀.1 - r ^ 2 < z.1 ∧ z.1 ≤ z₀.1 ∧
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < r ^ 3 ∧
      ‖z.2.p - z₀.2.p‖ < r := ⟨ht, htop.le, hq, hp⟩
  simpa [GKEK.kineticCylinder] using hgoal

private theorem holderAeCylinderVolumePos {d : ℕ} {r : ℝ} (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) :
    0 < volume (GKEK.kineticCylinder r hr z₀) := by
  let tmid := z₀.1 - r ^ 2 / 2
  let zmid := (tmid, GKEK.Phase.mk
    (z₀.2.q + (tmid - z₀.1) • z₀.2.p) z₀.2.p)
  have hmid : zmid ∈ GKEK.kineticOpenCylinder r hr z₀ := by
    simp only [zmid, tmid, GKEK.kineticOpenCylinder, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_fst, WithLp.ofLp_snd,
      WithLp.toLp_fst, WithLp.toLp_snd, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith [sq_pos_of_pos hr]
    · nlinarith [sq_pos_of_pos hr]
    · have hcancel :
          WithLp.fst z₀.2 + (z₀.1 - r ^ 2 / 2 - z₀.1) • WithLp.snd z₀.2 -
            WithLp.fst z₀.2 -
              (z₀.1 - r ^ 2 / 2 - z₀.1) • WithLp.snd z₀.2 = 0 := by
        module
      rw [hcancel]
      simpa using (show 0 < r ^ 3 by positivity)
    · simp [hr]
  have hopen := holderAeOpenCylinderIsOpen hr z₀
  have hpos : 0 < volume (GKEK.kineticOpenCylinder r hr z₀) :=
    hopen.measure_pos volume ⟨zmid, hmid⟩
  exact lt_of_lt_of_le hpos (measure_mono (holderAeOpenSubsetClosed hr z₀))

private theorem holderAeTopFaceNull {d : ℕ} :
    volume {z : ℝ × GKEK.Phase d | z.1 = 0} = 0 := by
  rw [Measure.volume_eq_prod]
  have hset : {z : ℝ × GKEK.Phase d | z.1 = 0} = ({0} : Set ℝ) ×ˢ Set.univ := by
    ext z
    simp
  rw [hset, Measure.prod_prod]
  simp

set_option linter.unusedVariables false in
set_option linter.style.longLine false in
/-- The a.e. step in the proof of the Hölder regularity of kinetic weak solutions. The pointwise
representative lies in the essential interval on each nested cylinder, so the intrinsic oscillation
decay identifies it with the weak solution almost everywhere on `Q₁`. -/
theorem holderRepresentativeAe {d : ℕ}
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (S f : ℝ × GKEK.Phase d → ℝ)
    (hf : GKEK.IsWeakSolution
      (GKEK.kineticOpenCylinder (d := d) 2 (by norm_num)
        (0, GKEK.Phase.mk 0 0)) A B S f)
    (hH : GKEK.IsKineticCylinderH (d := d) 2 (by norm_num)
      (0, GKEK.Phase.mk 0 0) f)
    (M : ℝ) (hM : 0 ≤ M)
    (hBound : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder (d := d) (3 / 2) (by norm_num)
        (0, GKEK.Phase.mk 0 0)), |f z| ≤ M)
    (A₀ β : ℝ) (hA₀ : 0 ≤ A₀) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (fRep : ℝ × GKEK.Phase d → ℝ)
    (hOsc : ∀ z₀, z₀ ∈ GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0) → ∀ j : ℕ,
      let ρ : ℕ → ℝ := fun i => (1 / 2 : ℝ) * (1 / 40 : ℝ) ^ i
      let Qj : Set (ℝ × GKEK.Phase d) :=
        GKEK.kineticCylinder (d := d) (ρ j) (by positivity) z₀
      Qj ⊆ GKEK.kineticCylinder (d := d) (3 / 2) (by norm_num)
          (0, GKEK.Phase.mk 0 0) ∧
        ∃ a b : ℝ,
          (∀ᵐ y ∂volume.restrict Qj, a ≤ f y ∧ f y ≤ b) ∧
          sInf {a : ℝ | ∀ᵐ y ∂volume.restrict Qj, f y ≤ a} -
              sSup {a : ℝ | ∀ᵐ y ∂volume.restrict Qj, a ≤ f y} ≤
            A₀ * (2 * ρ j) ^ β)
    (hRange : ∀ z₀, z₀ ∈ GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0) → ∀ j : ℕ,
      let ρ : ℕ → ℝ := fun i => (1 / 2 : ℝ) * (1 / 40 : ℝ) ^ i
      let Qj : Set (ℝ × GKEK.Phase d) :=
        GKEK.kineticCylinder (d := d) (ρ j) (by positivity) z₀
      sSup {a : ℝ | ∀ᵐ y ∂volume.restrict Qj, a ≤ f y} ≤ fRep z₀ ∧
        fRep z₀ ≤ sInf {a : ℝ | ∀ᵐ y ∂volume.restrict Qj, f y ≤ a}) :
    ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)), fRep z = f z := by
  classical
  let Q₁ : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0)
  let U₁ : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticOpenCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0)
  have hUopen : IsOpen U₁ := by
    exact holderAeOpenCylinderIsOpen (by norm_num) (0, GKEK.Phase.mk 0 0)
  have hUsubset : U₁ ⊆ Q₁ := holderAeOpenSubsetClosed (by norm_num) _
  have hnest := GKEK.Internal.Regularity.cylinderNesting (d := d)
  dsimp only at hnest
  have hcover : ∀ j : ℕ,
      U₁ ⊆ ⋃ z₀ : U₁,
        GKEK.kineticOpenCylinder (holderAeRadius j / 2)
          (holderAeHalfRadiusPos j) z₀.1 := by
    intro j z hz
    have hz' : -1 < z.1 ∧ z.1 < 0 ∧ ‖z.2.q‖ < 1 ∧ ‖z.2.p‖ < 1 := by
      simpa only [U₁, GKEK.kineticOpenCylinder, one_pow, zero_sub,
        GKEK.Phase.q, WithLp.ofLp_fst, GKEK.Phase.mk, sub_zero,
        GKEK.Phase.p, smul_zero, WithLp.ofLp_snd, Set.mem_ofPred_eq] using hz
    rcases hz' with ⟨hzt, hztop, hzq, hzp⟩
    let s : ℝ := holderAeRadius j / 2
    let δ : ℝ := min (-z.1 / 2) (s ^ 3 / 2)
    let z₀ : ℝ × GKEK.Phase d := (z.1 + δ, z.2)
    have hspos : 0 < s := by dsimp [s]; exact holderAeHalfRadiusPos j
    have hsle : s ≤ 1 / 4 := by
      dsimp [s]
      have := holderAeRadiusLeHalf j
      nlinarith
    have hδpos : 0 < δ := by
      dsimp [δ]
      have htime : 0 < -z.1 / 2 := by linarith
      have hspace : 0 < s ^ 3 / 2 := by positivity
      exact lt_min htime hspace
    have hδtime : δ ≤ -z.1 / 2 := by dsimp [δ]; exact min_le_left _ _
    have hδspace : δ ≤ s ^ 3 / 2 := by dsimp [δ]; exact min_le_right _ _
    have hδsmall : δ < s ^ 2 := by
      have hcube : s ^ 3 ≤ s ^ 2 / 4 := by
        have hmul := mul_le_mul_of_nonneg_left hsle (sq_nonneg s)
        nlinarith
      nlinarith [sq_pos_of_pos hspos]
    have hz₀U : z₀ ∈ U₁ := by
      have htimeTop : z.1 + δ < 0 := by nlinarith
      have htimeBottom : -1 < z.1 + δ := by linarith [hzt, hδpos.le]
      simpa only [z₀, U₁, GKEK.kineticOpenCylinder, one_pow, zero_sub,
        GKEK.Phase.q, WithLp.ofLp_fst, GKEK.Phase.mk, sub_zero,
        GKEK.Phase.p, smul_zero, WithLp.ofLp_snd, Set.mem_ofPred_eq] using
        (show -1 < z₀.1 ∧ z₀.1 < 0 ∧ ‖z₀.2.q‖ < 1 ∧ ‖z₀.2.p‖ < 1 by
          exact ⟨htimeBottom, htimeTop, hzq, hzp⟩)
    have hzO : z ∈ GKEK.kineticOpenCylinder s hspos z₀ := by
      have hqcalc : z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p = δ • z.2.p := by
        simp [z₀]
      have hqbound : ‖δ • z.2.p‖ < s ^ 3 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδpos]
        have hmul : δ * ‖z.2.p‖ ≤ δ := by
          calc
            δ * ‖z.2.p‖ ≤ δ * 1 := mul_le_mul_of_nonneg_left hzp.le hδpos.le
            _ = δ := mul_one δ
        linarith
      have hzconds : z₀.1 - s ^ 2 < z.1 ∧ z.1 < z₀.1 ∧
          ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < s ^ 3 ∧
          ‖z.2.p - z₀.2.p‖ < s := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · dsimp [z₀]
          linarith
        · dsimp [z₀]
          linarith
        · rw [hqcalc]
          exact hqbound
        · simp [z₀, hspos]
      simpa [GKEK.kineticOpenCylinder] using hzconds
    have hzmem : z ∈ ⋃ z₀ : U₁,
        GKEK.kineticOpenCylinder (holderAeRadius j / 2) (holderAeHalfRadiusPos j) z₀.1 := by
      refine Set.mem_iUnion.2 ⟨⟨z₀, hz₀U⟩, ?_⟩
      simpa [s] using hzO
    exact hzmem
  have hlocal : ∀ j : ℕ, ∀ z₀ : U₁,
      ∀ᵐ z ∂volume.restrict
        (U₁ ∩ GKEK.kineticOpenCylinder (holderAeRadius j / 2)
          (holderAeHalfRadiusPos j) z₀.1),
        |fRep z - f z| ≤ A₀ * (2 * holderAeRadius j) ^ β := by
    intro j z₀
    let r : ℝ := holderAeRadius j
    let Qbig : Set (ℝ × GKEK.Phase d) :=
      GKEK.kineticCylinder (d := d) r (holderAeRadiusPos j) z₀.1
    let O : Set (ℝ × GKEK.Phase d) :=
      GKEK.kineticOpenCylinder (d := d) (r / 2) (holderAeHalfRadiusPos j) z₀.1
    let V : Set (ℝ × GKEK.Phase d) := U₁ ∩ O
    have hz₀Q : z₀.1 ∈ Q₁ := hUsubset z₀.2
    have hbigData := hOsc z₀.1 hz₀Q j
    dsimp only at hbigData
    rcases hbigData with ⟨_, a, b, hab, hwidth⟩
    have hbigEndpoints := holderAeEssentialInterval f Qbig a b
      (by simpa [Qbig, r, holderAeRadius] using hab)
    have hbigLower : ∀ᵐ y ∂volume.restrict Qbig,
        sSup (holderAeLowerBounds f Qbig) ≤ f y := hbigEndpoints.mono fun _ h => h.1
    have hbigUpper : ∀ᵐ y ∂volume.restrict Qbig,
        f y ≤ sInf (holderAeUpperBounds f Qbig) := hbigEndpoints.mono fun _ h => h.2
    have hwidth' :
        sInf (holderAeUpperBounds f Qbig) - sSup (holderAeLowerBounds f Qbig) ≤
          A₀ * (2 * r) ^ β := by
      simpa [Qbig, r, holderAeRadius, holderAeLowerBounds, holderAeUpperBounds] using hwidth
    have hVsub : V ⊆ Qbig := by
      intro z hz
      have hzO : z ∈ O := hz.2
      have hzsmall : z ∈ GKEK.kineticCylinder (d := d) (r / 2)
          (holderAeHalfRadiusPos j) z₀.1 :=
        holderAeOpenSubsetClosed (holderAeHalfRadiusPos j) z₀.1 hzO
      have hrle : r / 2 ≤ r := by dsimp [r]; linarith [holderAeRadiusPos j]
      exact holderAeCylinderSubsetRadius (holderAeHalfRadiusPos j) hrle z₀.1 hzsmall
    have hbigOnV : ∀ᵐ y ∂volume.restrict V,
        sSup (holderAeLowerBounds f Qbig) ≤ f y ∧
          f y ≤ sInf (holderAeUpperBounds f Qbig) := by
      exact ae_mono (Measure.restrict_mono_set volume hVsub) hbigEndpoints
    have hrepInterval : ∀ z ∈ V,
        sSup (holderAeLowerBounds f Qbig) ≤ fRep z ∧
          fRep z ≤ sInf (holderAeUpperBounds f Qbig) := by
      intro z hzV
      have hzU : z ∈ U₁ := hzV.1
      have hzQ : z ∈ Q₁ := hUsubset hzU
      have hzO : z ∈ O := hzV.2
      have hzsmall : z ∈ GKEK.kineticCylinder (d := d) (r / 2)
          (holderAeHalfRadiusPos j) z₀.1 :=
        holderAeOpenSubsetClosed (holderAeHalfRadiusPos j) z₀.1 hzO
      have hzsmallNesting : z ∈ GKEK.kineticCylinder (d := d)
          (1 / (2 * (40 : ℝ) ^ j) / 2) (by positivity) z₀.1 := by
        simpa only [r, holderAeRadius_eq_nesting] using hzsmall
      obtain ⟨i₀, hnestSub⟩ := hnest.1 z₀.1 hz₀Q j z hzsmallNesting
      let Qsmall : Set (ℝ × GKEK.Phase d) :=
        GKEK.kineticCylinder (d := d) (holderAeRadius i₀)
          (holderAeRadiusPos i₀) z
      have hsmallSub : Qsmall ⊆ Qbig := by
        have hsmallSub' := hnestSub i₀ le_rfl
        simpa only [Qsmall, Qbig, r, holderAeRadius_eq_nesting] using hsmallSub'
      have hsmallData := hOsc z hzQ i₀
      dsimp only at hsmallData
      rcases hsmallData with ⟨_, ai, bi, habi, _⟩
      have hsmallRange := hRange z hzQ i₀
      dsimp only at hsmallRange
      have hsmallVol : 0 < volume Qsmall := by
        simpa [Qsmall] using holderAeCylinderVolumePos (holderAeRadiusPos i₀) z
      have hsmallMeasure : volume.restrict Qsmall ≠ 0 := by
        intro hzero
        have hmass : (volume.restrict Qsmall) Set.univ = 0 := by rw [hzero]; simp
        have hpos : 0 < (volume.restrict Qsmall) Set.univ := by simpa using hsmallVol
        exact (ne_of_gt hpos) hmass
      have hsmallLowerNonempty : (holderAeLowerBounds f Qsmall).Nonempty := by
        refine ⟨ai, ?_⟩
        change ∀ᵐ y ∂volume.restrict Qsmall, ai ≤ f y
        simpa [Qsmall, holderAeRadius] using habi.mono (fun _ h => h.1)
      have hsmallLowerBdd : BddAbove (holderAeLowerBounds f Qsmall) :=
        holderAeLowerBddAbove f Qsmall hsmallMeasure (by
          simpa [Qsmall, holderAeRadius] using habi)
      have hsmallUpperBdd : BddBelow (holderAeUpperBounds f Qsmall) :=
        holderAeUpperBddBelow f Qsmall hsmallMeasure (by
          simpa [Qsmall, holderAeRadius] using habi)
      have hLmem : sSup (holderAeLowerBounds f Qbig) ∈ holderAeLowerBounds f Qsmall := by
        change ∀ᵐ y ∂volume.restrict Qsmall,
          sSup (holderAeLowerBounds f Qbig) ≤ f y
        exact ae_mono (Measure.restrict_mono_set volume hsmallSub) hbigLower
      have hUmem : sInf (holderAeUpperBounds f Qbig) ∈ holderAeUpperBounds f Qsmall := by
        change ∀ᵐ y ∂volume.restrict Qsmall,
          f y ≤ sInf (holderAeUpperBounds f Qbig)
        exact ae_mono (Measure.restrict_mono_set volume hsmallSub) hbigUpper
      have hLle : sSup (holderAeLowerBounds f Qbig) ≤
          sSup (holderAeLowerBounds f Qsmall) := le_csSup hsmallLowerBdd hLmem
      have hUge : sInf (holderAeUpperBounds f Qsmall) ≤
          sInf (holderAeUpperBounds f Qbig) := csInf_le hsmallUpperBdd hUmem
      exact ⟨hLle.trans hsmallRange.1, hsmallRange.2.trans hUge⟩
    have hVmeas : MeasurableSet V :=
      hUopen.measurableSet.inter (holderAeOpenCylinderIsOpen (holderAeHalfRadiusPos j) z₀.1).measurableSet
    have hVmem : ∀ᵐ z ∂volume.restrict V, z ∈ V := ae_restrict_mem hVmeas
    filter_upwards [hVmem, hbigOnV] with z hzV hz
    have hrep := hrepInterval z hzV
    have hdiff : |fRep z - f z| ≤
        sInf (holderAeUpperBounds f Qbig) - sSup (holderAeLowerBounds f Qbig) := by
      rw [abs_le]
      constructor <;> linarith
    exact hdiff.trans hwidth'
  have hboundOnU : ∀ j : ℕ, ∀ᵐ z ∂volume.restrict U₁,
      |fRep z - f z| ≤ A₀ * (2 * holderAeRadius j) ^ β := by
    intro j
    let O : U₁ → Set (ℝ × GKEK.Phase d) := fun z₀ =>
      GKEK.kineticOpenCylinder (holderAeRadius j / 2) (holderAeHalfRadiusPos j) z₀.1
    have hsubcover : U₁ ⊆ ⋃ z₀ : U₁, O z₀ := by
      simpa [O] using hcover j
    obtain ⟨I, hIcount, hIcover⟩ :=
      (HereditarilyLindelofSpace.isLindelof U₁).elim_countable_subcover
        O (fun z₀ => holderAeOpenCylinderIsOpen (holderAeHalfRadiusPos j) z₀.1) hsubcover
    let V : U₁ → Set (ℝ × GKEK.Phase d) := fun z₀ => U₁ ∩ O z₀
    have hVcover : U₁ ⊆ ⋃ z₀ ∈ I, V z₀ := by
      intro z hz
      obtain ⟨z₀, hz₀I, hzO⟩ := Set.mem_iUnion₂.1 (hIcover hz)
      exact Set.mem_iUnion₂.2 ⟨z₀, hz₀I, ⟨hz, hzO⟩⟩
    have hOnUnion : ∀ᵐ z ∂volume.restrict (⋃ z₀ ∈ I, V z₀),
        |fRep z - f z| ≤ A₀ * (2 * holderAeRadius j) ^ β := by
      rw [ae_restrict_biUnion_iff V hIcount]
      intro z₀ hz₀I
      have hlocal₀ := hlocal j z₀
      have hlocal₁ : ∀ᵐ z ∂volume.restrict (V z₀),
          |fRep z - f z| ≤ A₀ * (2 * holderAeRadius j) ^ β := by
        simpa [V, O] using hlocal₀
      exact hlocal₁
    exact ae_mono (Measure.restrict_mono_set volume hVcover) hOnUnion
  have hboundAll : ∀ᵐ z ∂volume.restrict U₁,
      ∀ j : ℕ, |fRep z - f z| ≤ A₀ * (2 * holderAeRadius j) ^ β := by
    exact ae_all_iff.2 hboundOnU
  have hbasePos : 0 < (1 / 40 : ℝ) ^ β :=
    Real.rpow_pos_of_pos (by norm_num) β
  have hbaseLt : (1 / 40 : ℝ) ^ β < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) hβ
  have hpow : Tendsto (fun j : ℕ => ((1 / 40 : ℝ) ^ β) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hbasePos.le hbaseLt
  have herror : Tendsto (fun j : ℕ => A₀ * (2 * holderAeRadius j) ^ β)
      atTop (𝓝 0) := by
    have heq : ∀ j : ℕ,
        (2 * holderAeRadius j) ^ β = ((1 / 40 : ℝ) ^ β) ^ j := by
      intro j
      have htwo : 2 * holderAeRadius j = (1 / 40 : ℝ) ^ j := by
        dsimp [holderAeRadius]
        ring
      rw [htwo, ← Real.rpow_pow_comm (by norm_num) β j]
    have hprod : Tendsto (fun j : ℕ => A₀ * ((1 / 40 : ℝ) ^ β) ^ j)
        atTop (𝓝 (A₀ * 0)) := tendsto_const_nhds.mul hpow
    simpa only [heq, mul_zero] using hprod
  have hEqOnU : ∀ᵐ z ∂volume.restrict U₁, fRep z = f z := by
    filter_upwards [hboundAll] with z hz
    by_contra hne
    have hpos : 0 < |fRep z - f z| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hev : ∀ᶠ j : ℕ in atTop,
        A₀ * (2 * holderAeRadius j) ^ β < |fRep z - f z| :=
      herror.eventually (Iio_mem_nhds hpos)
    obtain ⟨j, hj⟩ := eventually_atTop.1 hev
    have hj' := hj j le_rfl
    exact (not_lt_of_ge (hz j)) hj'
  have hQoutside : ∀ᵐ z ∂volume.restrict Q₁, z ∈ U₁ := by
    have hbadSubset : Q₁ \ U₁ ⊆
        {z : ℝ × GKEK.Phase d | z.1 = 0} := by
      intro z hz
      have hzQ : z ∈ Q₁ := hz.1
      by_contra hneq
      have hzU : z ∈ U₁ := by
        have hz' : -1 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.q‖ < 1 ∧ ‖z.2.p‖ < 1 := by
          simpa only [Q₁, GKEK.kineticCylinder, one_pow, zero_sub,
            GKEK.Phase.q, WithLp.ofLp_fst, GKEK.Phase.mk, sub_zero,
            GKEK.Phase.p, smul_zero, WithLp.ofLp_snd, Set.mem_ofPred_eq] using hzQ
        rcases hz' with ⟨hzt, hztop, hzq, hzp⟩
        have hneq' : z.1 ≠ 0 := by intro heq; exact hneq heq
        have hztop' : z.1 < 0 := by
          rcases lt_or_eq_of_le hztop with hlt | heq
          · exact hlt
          · exact False.elim (hneq' heq)
        simpa only [U₁, GKEK.kineticOpenCylinder, one_pow, zero_sub,
          GKEK.Phase.q, WithLp.ofLp_fst, GKEK.Phase.mk, sub_zero,
          GKEK.Phase.p, smul_zero, WithLp.ofLp_snd, Set.mem_ofPred_eq] using
          (show -1 < z.1 ∧ z.1 < 0 ∧ ‖z.2.q‖ < 1 ∧ ‖z.2.p‖ < 1 by
            exact ⟨hzt, hztop', hzq, hzp⟩)
      exact hz.2 hzU
    have hdiffNull : volume (Q₁ \ U₁) = 0 :=
      measure_mono_null hbadSubset holderAeTopFaceNull
    have hbadNull : (volume.restrict Q₁) {z : ℝ × GKEK.Phase d | z ∉ U₁} = 0 := by
      change (volume.restrict Q₁) U₁ᶜ = 0
      rw [Measure.restrict_apply hUopen.measurableSet.compl]
      simpa [Set.sdiff_eq, Set.inter_comm] using hdiffNull
    rw [ae_iff]
    simpa only [not_not] using hbadNull
  have hEqOnQ : ∀ᵐ z ∂volume.restrict Q₁, fRep z = f z := by
    have hEqImp : ∀ᵐ z ∂volume, z ∈ U₁ → fRep z = f z :=
      ae_imp_of_ae_restrict hEqOnU
    have hEqOnQ' : ∀ᵐ z ∂volume.restrict Q₁, z ∈ U₁ → fRep z = f z :=
      ae_mono Measure.restrict_le_self hEqImp
    filter_upwards [hQoutside, hEqOnQ'] with z hzU hzEq
    exact hzEq hzU
  simpa [Q₁] using hEqOnQ

end GKEK.Internal.Regularity
