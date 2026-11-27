/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrThmBCylinderNesting
public import GeometricKineticEK.Helper.Regularity.KrEqIntrinsic
public import GeometricKineticEK.Helper.Regularity.KrThmBRepresentative

/-! # Euclidean Hölder estimate from intrinsic oscillation -/

@[expose] public noncomputable section

open Filter MeasureTheory Set

namespace GKEK.Internal.Regularity

private theorem ae_restrict_of_subset {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {U V : Set α} (hVU : V ⊆ U) {P : α → Prop}
    (hP : ∀ᵐ x ∂μ.restrict U, P x) : ∀ᵐ x ∂μ.restrict V, P x := by
  exact hP.filter_mono (ae_mono (Measure.restrict_mono_set μ hVU))

private theorem interval_facts {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (U : Set α) (hpos : 0 < μ U)
    (hRange : ∃ a b : ℝ,
      ∀ᵐ y ∂μ.restrict U, a ≤ f y ∧ f y ≤ b) :
    (let L : Set ℝ := {a | ∀ᵐ y ∂μ.restrict U, a ≤ f y}
     let H : Set ℝ := {b | ∀ᵐ y ∂μ.restrict U, f y ≤ b}
     L.Nonempty ∧ BddAbove L ∧ H.Nonempty ∧ BddBelow H) := by
  rcases hRange with ⟨a, b, hab⟩
  let L : Set ℝ := {c | ∀ᵐ y ∂μ.restrict U, c ≤ f y}
  let H : Set ℝ := {c | ∀ᵐ y ∂μ.restrict U, f y ≤ c}
  have ha : a ∈ L := hab.mono fun y hy => hy.1
  have hb : b ∈ H := hab.mono fun y hy => hy.2
  have hsep : ∀ c ∈ H, ∀ e ∈ L, e ≤ c := by
    intro c hc e he
    by_contra hnot
    have hfalse : ∀ᵐ y ∂μ.restrict U, False := by
      filter_upwards [hc, he] with y hyc hye
      exact (not_lt_of_ge (le_trans hye hyc)) (lt_of_not_ge hnot)
    have hzero : μ U = 0 := by
      have hzero' : (μ.restrict U) Set.univ = 0 := by
        simpa only [ae_iff, not_false_eq_true, ofPred_true] using hfalse
      simpa only [Measure.restrict_apply_univ] using hzero'
    exact (ne_of_gt hpos) hzero
  have hLne : L.Nonempty := ⟨a, ha⟩
  have hHne : H.Nonempty := ⟨b, hb⟩
  have hLbdd : BddAbove L := ⟨b, fun e he => hsep b hb e he⟩
  have hHbdd : BddBelow H := ⟨a, fun c hc => hsep c hc a ha⟩
  exact ⟨hLne, hLbdd, hHne, hHbdd⟩

private theorem interval_transfer {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) {U V : Set α} (hVU : V ⊆ U) (x : ℝ)
    (hposU : 0 < μ U) (hposV : 0 < μ V)
    (hRange : ∃ a b : ℝ,
      ∀ᵐ y ∂μ.restrict U, a ≤ f y ∧ f y ≤ b)
    (hlo : sSup {a : ℝ | ∀ᵐ y ∂μ.restrict V, a ≤ f y} ≤ x)
    (hhi : x ≤ sInf {a : ℝ | ∀ᵐ y ∂μ.restrict V, f y ≤ a}) :
    sSup {a : ℝ | ∀ᵐ y ∂μ.restrict U, a ≤ f y} ≤ x ∧
      x ≤ sInf {a : ℝ | ∀ᵐ y ∂μ.restrict U, f y ≤ a} := by
  let LU : Set ℝ := {a | ∀ᵐ y ∂μ.restrict U, a ≤ f y}
  let HU : Set ℝ := {a | ∀ᵐ y ∂μ.restrict U, f y ≤ a}
  let LV : Set ℝ := {a | ∀ᵐ y ∂μ.restrict V, a ≤ f y}
  let HV : Set ℝ := {a | ∀ᵐ y ∂μ.restrict V, f y ≤ a}
  have hRangeV : ∃ a b : ℝ, ∀ᵐ y ∂μ.restrict V, a ≤ f y ∧ f y ≤ b := by
    rcases hRange with ⟨a, b, hab⟩
    exact ⟨a, b, ae_restrict_of_subset μ hVU hab⟩
  have hFactsU := interval_facts μ f U hposU hRange
  have hFactsV := interval_facts μ f V hposV hRangeV
  change LU.Nonempty ∧ BddAbove LU ∧ HU.Nonempty ∧ BddBelow HU at hFactsU
  change LV.Nonempty ∧ BddAbove LV ∧ HV.Nonempty ∧ BddBelow HV at hFactsV
  have hsup : sSup LU ≤ x := by
    apply csSup_le hFactsU.1
    intro a ha
    have haV : a ∈ LV := ae_restrict_of_subset μ hVU ha
    exact (le_csSup hFactsV.2.1 haV).trans hlo
  have hinf : x ≤ sInf HU := by
    apply le_csInf hFactsU.2.2.1
    intro a ha
    have haV : a ∈ HV := ae_restrict_of_subset μ hVU ha
    exact hhi.trans (csInf_le hFactsV.2.2.2 haV)
  exact ⟨by simpa only [LU] using hsup, by simpa only [HU] using hinf⟩

private theorem euclideanOpenCylinderIsOpen {d : ℕ} {r : ℝ} (hr : 0 < r)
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
  have hpcont : Continuous (fun z : ℝ × GKEK.Phase d =>
      ‖z.2.p - z₀.2.p‖) := continuous_norm.comp (hpcoord.sub continuous_const)
  have hp : IsOpen {z : ℝ × GKEK.Phase d | ‖z.2.p - z₀.2.p‖ < r} :=
    isOpen_lt hpcont continuous_const
  convert hbottom.inter (htop.inter (hq.inter hp)) using 1
  ext z
  simp [GKEK.kineticOpenCylinder]

private theorem euclideanOpenCylinderSubsetClosed {d : ℕ} {r : ℝ}
    (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    GKEK.kineticOpenCylinder r hr z₀ ⊆ GKEK.kineticCylinder r hr z₀ := by
  intro z hz
  have hz' : z₀.1 - r ^ 2 < z.1 ∧ z.1 < z₀.1 ∧
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < r ^ 3 ∧
      ‖z.2.p - z₀.2.p‖ < r := by
    simpa [GKEK.kineticOpenCylinder] using hz
  rcases hz' with ⟨ht, htop, hq, hp⟩
  simpa [GKEK.kineticCylinder] using ⟨ht, htop.le, hq, hp⟩

private theorem euclideanCylinderVolumePos {d : ℕ} {r : ℝ} (hr : 0 < r)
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
  have hopen := euclideanOpenCylinderIsOpen hr z₀
  have hpos : 0 < volume (GKEK.kineticOpenCylinder r hr z₀) :=
    hopen.measure_pos volume ⟨zmid, hmid⟩
  exact lt_of_lt_of_le hpos
    (measure_mono (euclideanOpenCylinderSubsetClosed hr z₀))

private theorem euclideanScale_rpow_bound {s β : ℝ} (hs : 0 < s)
    (hβle : β ≤ 1) :
    (160 * Real.rpow (3 * s) (1 / 3 : ℝ)) ^ β ≤
      480 * Real.rpow s (β / 3) := by
  have h3s : 0 < 3 * s := by positivity
  have h160 : Real.rpow 160 β ≤ 160 := by
    calc
      Real.rpow 160 β ≤ Real.rpow 160 1 :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hβle
      _ = 160 := by simp
  have h3 : Real.rpow 3 (β / 3) ≤ 3 := by
    calc
      Real.rpow 3 (β / 3) ≤ Real.rpow 3 1 :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 3 := by simp
  have hcomp :
      (Real.rpow (3 * s) (1 / 3 : ℝ)) ^ β =
        Real.rpow (3 * s) (β / 3) := by
    calc
      (Real.rpow (3 * s) (1 / 3 : ℝ)) ^ β =
          Real.rpow (3 * s) ((1 / 3 : ℝ) * β) :=
        (Real.rpow_mul (le_of_lt h3s) (1 / 3 : ℝ) β).symm
      _ = Real.rpow (3 * s) (β / 3) := by congr 1; ring
  have hmul160 :
      Real.rpow (160 * Real.rpow (3 * s) (1 / 3 : ℝ)) β =
        Real.rpow 160 β * Real.rpow (Real.rpow (3 * s) (1 / 3 : ℝ)) β := by
    simpa only [Real.rpow_eq_pow] using
      (Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 160)
        (Real.rpow_nonneg (le_of_lt h3s) _))
  have hmul3 : Real.rpow (3 * s) (β / 3) =
      Real.rpow 3 (β / 3) * Real.rpow s (β / 3) := by
    simpa only [Real.rpow_eq_pow] using
      (Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hs.le)
  calc
    (160 * Real.rpow (3 * s) (1 / 3 : ℝ)) ^ β =
        Real.rpow 160 β * Real.rpow (3 * s) (β / 3) := by
          change Real.rpow (160 * Real.rpow (3 * s) (1 / 3 : ℝ)) β = _
          calc
            _ = Real.rpow 160 β *
                Real.rpow (Real.rpow (3 * s) (1 / 3 : ℝ)) β := hmul160
            _ = Real.rpow 160 β * Real.rpow (3 * s) (β / 3) := by
                  congr 1
    _ = Real.rpow 160 β * (Real.rpow 3 (β / 3) * Real.rpow s (β / 3)) := by
          congr 1
    _ ≤ 160 * (3 * Real.rpow s (β / 3)) := by
          have h160nonneg : 0 ≤ Real.rpow 160 β :=
            Real.rpow_nonneg (by norm_num) _
          have hsnonneg : 0 ≤ Real.rpow s (β / 3) :=
            Real.rpow_nonneg hs.le _
          calc
            Real.rpow 160 β *
                (Real.rpow 3 (β / 3) * Real.rpow s (β / 3)) ≤
                Real.rpow 160 β * (3 * Real.rpow s (β / 3)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right h3 hsnonneg) h160nonneg
            _ ≤ 160 * (3 * Real.rpow s (β / 3)) :=
              mul_le_mul_of_nonneg_right h160 (by positivity)
    _ = 480 * Real.rpow s (β / 3) := by ring

/-- The euclidean step in the proof of the Hölder regularity of kinetic weak solutions: the
representative interval bounds and intrinsic oscillation decay imply the Euclidean Hölder estimate,
with one structural constant fixed before the solution. -/
theorem holderEuclideanStep {d : ℕ} (lam Λ : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
        (B : ℝ × GKEK.Phase d → GKEK.Pos d)
        (S f : ℝ × GKEK.Phase d → ℝ),
        GKEK.Internal.Regularity.CoefficientClass lam Λ A B S →
        GKEK.IsWeakSolution
          (GKEK.kineticOpenCylinder 2 (by norm_num)
            (0, GKEK.Phase.mk 0 0)) A B S f →
        GKEK.IsKineticCylinderH 2 (by norm_num)
          (0, GKEK.Phase.mk 0 0) f →
        ∀ (M : ℝ), 0 ≤ M →
        (∀ᵐ z ∂volume.restrict
          (GKEK.kineticCylinder (3 / 2) (by norm_num)
            (0, GKEK.Phase.mk 0 0)), |f z| ≤ M) →
        ∀ A₀ β : ℝ, 0 ≤ A₀ → 0 < β → β ≤ 1 → 2 * M ≤ A₀ →
        (∀ z₀, z₀ ∈ GKEK.kineticCylinder 1 (by norm_num)
            (0, GKEK.Phase.mk 0 0) →
          ∀ j : ℕ,
            let ρ : ℝ := (1 / 2 : ℝ) * (1 / 40 : ℝ) ^ j
            let Qj : Set (ℝ × GKEK.Phase d) :=
              GKEK.kineticCylinder ρ (by positivity) z₀
            Qj ⊆ GKEK.kineticCylinder (d := d) (3 / 2) (by norm_num)
                (0, GKEK.Phase.mk 0 0) ∧
              ∃ a b : ℝ,
                (∀ᵐ y ∂volume.restrict Qj, a ≤ f y ∧ f y ≤ b) ∧
                sInf {a : ℝ | ∀ᵐ y ∂volume.restrict Qj, f y ≤ a} -
                    sSup {a : ℝ | ∀ᵐ y ∂volume.restrict Qj, a ≤ f y} ≤
                  A₀ * (2 * ρ) ^ β) →
        ∀ fRep : ℝ × GKEK.Phase d → ℝ,
          (∀ z₀, z₀ ∈ GKEK.kineticCylinder 1 (by norm_num)
              (0, GKEK.Phase.mk 0 0) →
            ∀ j : ℕ,
              let ρ : ℝ := (1 / 2 : ℝ) * (1 / 40 : ℝ) ^ j
              let Qj : Set (ℝ × GKEK.Phase d) :=
                GKEK.kineticCylinder ρ (by positivity) z₀
              sSup {a : ℝ | ∀ᵐ y ∂volume.restrict Qj, a ≤ f y} ≤ fRep z₀ ∧
                fRep z₀ ≤ sInf {a : ℝ | ∀ᵐ y ∂volume.restrict Qj, f y ≤ a}) →
          let Q₁ : Set (ℝ × GKEK.Phase d) :=
            GKEK.kineticCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0)
          ∀ z₁ z₂, z₁ ∈ Q₁ → z₂ ∈ Q₁ → z₁ ≠ z₂ →
            |fRep z₁ - fRep z₂| ≤
              C * A₀ * Real.sqrt
                (|z₁.1 - z₂.1| ^ 2 + ‖z₁.2.q - z₂.2.q‖ ^ 2 +
                  ‖z₁.2.p - z₂.2.p‖ ^ 2) ^ (β / 3) := by
  refine ⟨1000, by norm_num, ?_⟩
  intro A B S f hcoef hf hH M hMnonneg hMbound A₀ β hA₀ hβ hβle hMA hOsc fRep hRep
  dsimp only at hOsc hRep
  dsimp only
  intro z₁ z₂ hz₁ hz₂ hne
  let Q₁ : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0)
  let Q₃₂ : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) (3 / 2) (by norm_num)
      (0, GKEK.Phase.mk 0 0)
  let ρ : ℕ → ℝ := fun j => (1 / 2 : ℝ) * (1 / 40 : ℝ) ^ j
  have hρ : ∀ j : ℕ, ρ j = 1 / (2 * (40 : ℝ) ^ j) := by
    intro j
    dsimp [ρ]
    rw [div_pow]
    norm_num
    field_simp
  have hNest := cylinderNesting (d := d)
  dsimp only at hNest
  rcases hNest with ⟨hStable₀, hNear₀⟩
  have hStable : ∀ z₀, z₀ ∈ Q₁ → ∀ j : ℕ, ∀ z,
      z ∈ GKEK.kineticCylinder (ρ j / 2) (by positivity) z₀ →
      ∃ i₀ : ℕ, ∀ i ≥ i₀,
        GKEK.kineticCylinder (ρ i) (by positivity) z ⊆
          GKEK.kineticCylinder (ρ j) (by positivity) z₀ := by
    simpa only [hρ] using hStable₀
  have hNear : ∀ z₁ z₂, z₁ ∈ Q₁ → z₂ ∈ Q₁ → z₁.1 ≤ z₂.1 →
      ∀ s : ℝ,
        s = Real.sqrt ((z₁.1 - z₂.1) ^ 2 +
          ‖z₁.2.q - z₂.2.q‖ ^ 2 + ‖z₁.2.p - z₂.2.p‖ ^ 2) →
        0 < s → s ≤ 1 / 192 →
        ∃ j : ℕ,
          ρ (j + 1) < 2 * Real.rpow (3 * s) (1 / 3 : ℝ) ∧
          2 * Real.rpow (3 * s) (1 / 3 : ℝ) ≤ ρ j ∧
          z₁ ∈ GKEK.kineticCylinder (ρ j / 2) (by positivity) z₂ := by
    simpa only [hρ] using hNear₀
  let distance (x y : ℝ × GKEK.Phase d) : ℝ := Real.sqrt
    (|x.1 - y.1| ^ 2 + ‖x.2.q - y.2.q‖ ^ 2 + ‖x.2.p - y.2.p‖ ^ 2)
  have hdist_symm (x y : ℝ × GKEK.Phase d) : distance y x = distance x y := by
    dsimp [distance]
    have hq : ‖y.2.q - x.2.q‖ = ‖x.2.q - y.2.q‖ := norm_sub_rev _ _
    have hp : ‖y.2.p - x.2.p‖ = ‖x.2.p - y.2.p‖ := norm_sub_rev _ _
    rw [abs_sub_comm, hq, hp]
  have hOrdered : ∀ x y : ℝ × GKEK.Phase d,
      x ∈ Q₁ → y ∈ Q₁ → x.1 ≤ y.1 → x ≠ y →
      |fRep x - fRep y| ≤
        1000 * A₀ * distance x y ^ (β / 3) := by
    intro x y hx hy htime hxy
    let s := distance x y
    have hspos : 0 < s := by
      apply Real.sqrt_pos.2
      by_contra hs
      have hsum : |x.1 - y.1| ^ 2 + ‖x.2.q - y.2.q‖ ^ 2 +
          ‖x.2.p - y.2.p‖ ^ 2 ≤ 0 := le_of_not_gt hs
      have ht2 : |x.1 - y.1| ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖x.2.q - y.2.q‖,
          sq_nonneg ‖x.2.p - y.2.p‖]
      have hq2 : ‖x.2.q - y.2.q‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg |x.1 - y.1|,
          sq_nonneg ‖x.2.p - y.2.p‖]
      have hp2 : ‖x.2.p - y.2.p‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg |x.1 - y.1|,
          sq_nonneg ‖x.2.q - y.2.q‖]
      have ht : x.1 = y.1 := by
        have habs : |x.1 - y.1| = 0 := (sq_eq_zero_iff).mp ht2
        exact sub_eq_zero.mp (abs_eq_zero.mp habs)
      have hq : x.2.q = y.2.q := by
        have hnorm : ‖x.2.q - y.2.q‖ = 0 := by nlinarith [norm_nonneg (x.2.q - y.2.q)]
        exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
      have hp : x.2.p = y.2.p := by
        have hnorm : ‖x.2.p - y.2.p‖ = 0 := by nlinarith [norm_nonneg (x.2.p - y.2.p)]
        exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
      apply hxy
      apply Prod.ext ht
      apply (WithLp.ext_iff 2).mpr
      exact Prod.ext hq hp
    have hsGeom : s = Real.sqrt ((x.1 - y.1) ^ 2 +
        ‖x.2.q - y.2.q‖ ^ 2 + ‖x.2.p - y.2.p‖ ^ 2) := by
      dsimp [s, distance]
      rw [sq_abs]
    by_cases hsSmall : s ≤ 1 / 192
    · obtain ⟨j, hjlo, hjhi, hxsmall⟩ :=
        hNear x y hx hy htime s hsGeom hspos hsSmall
      have hOscAt := hOsc y hy j
      rcases hOscAt with ⟨hQsub, a, b, hab, hwidth⟩
      have hStableX := hStable y hy j x hxsmall
      obtain ⟨i₀, hStableX⟩ := hStableX
      have hRepX := hRep x hx i₀
      have hRepY := hRep y hy j
      let Qj : Set (ℝ × GKEK.Phase d) :=
        GKEK.kineticCylinder ((1 / 2 : ℝ) * (1 / 40 : ℝ) ^ j)
          (by positivity) y
      let Qi : Set (ℝ × GKEK.Phase d) :=
        GKEK.kineticCylinder ((1 / 2 : ℝ) * (1 / 40 : ℝ) ^ i₀)
          (by positivity) x
      have hQsmall : Qi ⊆ Qj := by
        have hsubset := hStableX i₀ le_rfl
        exact hsubset
      have hRangeParent : ∃ a b : ℝ,
          ∀ᵐ w ∂volume.restrict Qj, a ≤ f w ∧ f w ≤ b :=
        ⟨a, b, hab⟩
      have hposParent : 0 < volume Qj := by
        exact euclideanCylinderVolumePos (by positivity) y
      have hposChild : 0 < volume Qi := by
        exact euclideanCylinderVolumePos (by positivity) x
      have hBracketX := interval_transfer volume f hQsmall (fRep x)
          hposParent hposChild hRangeParent
          hRepX.1 hRepX.2
      have hlowX : sSup {a : ℝ | ∀ᵐ y ∂volume.restrict Qj, a ≤ f y} ≤ fRep x :=
        hBracketX.1
      have hhighX : fRep x ≤ sInf {a : ℝ | ∀ᵐ y ∂volume.restrict Qj, f y ≤ a} :=
        hBracketX.2
      have hlowY : sSup {a : ℝ | ∀ᵐ y ∂volume.restrict Qj, a ≤ f y} ≤ fRep y := by
        exact hRepY.1
      have hhighY : fRep y ≤ sInf {a : ℝ | ∀ᵐ y ∂volume.restrict Qj, f y ≤ a} := by
        exact hRepY.2
      have hwidth' :
          sInf {a : ℝ | ∀ᵐ y ∂volume.restrict Qj, f y ≤ a} -
            sSup {a : ℝ | ∀ᵐ y ∂volume.restrict Qj, a ≤ f y} ≤
          A₀ * (2 * ρ j) ^ β := by
        exact hwidth
      have hrepBound : |fRep x - fRep y| ≤ A₀ * (2 * ρ j) ^ β := by
        apply abs_le.mpr
        constructor <;> linarith
      have hρscale : 2 * ρ j < 160 * Real.rpow (3 * s) (1 / 3 : ℝ) := by
        have hnext : ρ (j + 1) = ρ j / 40 := by
          dsimp [ρ]
          rw [pow_succ]
          ring
        rw [hnext] at hjlo
        have hpos : 0 < ρ j := by positivity
        nlinarith [hjlo]
      have hpow := Real.rpow_le_rpow (by positivity) hρscale.le hβ.le
      have hpowbound := euclideanScale_rpow_bound hspos hβle
      have hfinal : A₀ * (2 * ρ j) ^ β ≤
          480 * A₀ * s ^ (β / 3) := by
        calc
          A₀ * (2 * ρ j) ^ β ≤ A₀ *
              (160 * Real.rpow (3 * s) (1 / 3 : ℝ)) ^ β :=
            mul_le_mul_of_nonneg_left hpow hA₀
          _ ≤ A₀ * (480 * s ^ (β / 3)) :=
            mul_le_mul_of_nonneg_left hpowbound hA₀
          _ = 480 * A₀ * s ^ (β / 3) := by ring
      calc
        |fRep x - fRep y| ≤ A₀ * (2 * ρ j) ^ β := hrepBound
        _ ≤ 480 * A₀ * s ^ (β / 3) := hfinal
        _ ≤ 1000 * A₀ * s ^ (β / 3) := by
          have hfactor : 0 ≤ A₀ * s ^ (β / 3) :=
            mul_nonneg hA₀ (Real.rpow_nonneg hspos.le _)
          nlinarith [hfactor]
    · have hQbound (z : ℝ × GKEK.Phase d) (hz : z ∈ Q₁) : |fRep z| ≤ M := by
        have hData := hOsc z hz 0
        rcases hData with ⟨hQsub, a, b, hab, hwidth⟩
        have hRep0 := hRep z hz 0
        let Q0 : Set (ℝ × GKEK.Phase d) :=
          GKEK.kineticCylinder ((1 / 2 : ℝ) * (1 / 40 : ℝ) ^ 0)
            (by positivity) z
        have hRange0 : ∃ a b : ℝ,
            ∀ᵐ w ∂volume.restrict Q0, a ≤ f w ∧ f w ≤ b :=
          ⟨a, b, hab⟩
        have hpos0 : 0 < volume Q0 := by
          exact euclideanCylinderVolumePos (by positivity) z
        have hFacts0 := interval_facts volume f Q0 hpos0 hRange0
        change Q0 ⊆ Q₃₂ at hQsub
        have hUpper : ∀ᵐ w ∂volume.restrict Q0, f w ≤ M := by
          have hM' : ∀ᵐ w ∂volume.restrict Q₃₂, f w ≤ M := by
            filter_upwards [hMbound] with w hw
            exact le_trans (abs_le.mp hw).2 le_rfl
          exact ae_restrict_of_subset volume hQsub hM'
        have hLower : ∀ᵐ w ∂volume.restrict Q0, -M ≤ f w := by
          have hM' : ∀ᵐ w ∂volume.restrict Q₃₂, -M ≤ f w := by
            filter_upwards [hMbound] with w hw
            exact (abs_le.mp hw).1
          exact ae_restrict_of_subset volume hQsub hM'
        have hMupper : M ∈ {a : ℝ | ∀ᵐ w ∂volume.restrict Q0, f w ≤ a} := hUpper
        have hMlower : -M ∈ {a : ℝ | ∀ᵐ w ∂volume.restrict Q0, a ≤ f w} := hLower
        have hhi : fRep z ≤ M := by
          exact le_trans hRep0.2 (csInf_le hFacts0.2.2.2 hMupper)
        have hlo : -M ≤ fRep z := by
          exact (le_csSup hFacts0.2.1 hMlower).trans hRep0.1
        exact abs_le.mpr ⟨hlo, hhi⟩
      have hrepBound : |fRep x - fRep y| ≤ A₀ := by
        calc
          |fRep x - fRep y| ≤ |fRep x| + |fRep y| := abs_sub _ _
          _ ≤ M + M := add_le_add (hQbound x hx) (hQbound y hy)
          _ ≤ A₀ := by linarith [hMA]
      have hsLower : 1 / 192 ≤ s := le_of_not_ge hsSmall
      have hsPowerLower : (1 / 192 : ℝ) ≤ s ^ (β / 3) := by
        by_cases hsOne : s ≤ 1
        · have hβdiv : β / 3 ≤ 1 / 3 := by linarith
          have hsmon : s ^ (β / 3) ≥ s ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hspos hsOne hβdiv
          have hsCube : s ^ (1 / 3 : ℝ) ≥ s := by
            have hle : s ^ (1 : ℝ) ≤ s ^ (1 / 3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge hspos hsOne
                (by norm_num : (1 / 3 : ℝ) ≤ 1)
            simpa only [Real.rpow_one] using hle
          exact le_trans hsLower (hsCube.trans hsmon)
        · have hge : 1 ≤ s := le_of_not_ge hsOne
          have hnonneg : 0 ≤ β / 3 := by positivity
          have hgeOne : 1 ≤ s ^ (β / 3) := by
            simpa using (Real.one_le_rpow hge hnonneg)
          exact le_trans (by norm_num : (1 / 192 : ℝ) ≤ 1) hgeOne
      have hpowpos : 0 ≤ s ^ (β / 3) := Real.rpow_nonneg hspos.le _
      calc
        |fRep x - fRep y| ≤ A₀ := hrepBound
        _ ≤ 192 * A₀ * s ^ (β / 3) := by nlinarith [hA₀, hpowpos, hsPowerLower]
        _ ≤ 1000 * A₀ * s ^ (β / 3) := by
          have hfactor : 0 ≤ A₀ * s ^ (β / 3) := mul_nonneg hA₀ hpowpos
          nlinarith [hfactor]
  by_cases htime : z₁.1 ≤ z₂.1
  · simpa only [distance] using hOrdered z₁ z₂ hz₁ hz₂ htime hne
  · have htime' : z₂.1 ≤ z₁.1 := le_of_lt (lt_of_not_ge htime)
    have hswap := hOrdered z₂ z₁ hz₂ hz₁ htime' hne.symm
    have hdist := hdist_symm z₁ z₂
    have hswap' : |fRep z₁ - fRep z₂| ≤
        1000 * A₀ * distance z₁ z₂ ^ (β / 3) := by
      calc
        |fRep z₁ - fRep z₂| = |fRep z₂ - fRep z₁| := by rw [abs_sub_comm]
        _ ≤ 1000 * A₀ * distance z₂ z₁ ^ (β / 3) := hswap
        _ = 1000 * A₀ * distance z₁ z₂ ^ (β / 3) := by rw [hdist]
    simpa only [distance] using hswap'

end GKEK.Internal.Regularity
