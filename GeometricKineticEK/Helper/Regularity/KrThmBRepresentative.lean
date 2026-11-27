/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrEqIntrinsic

/-! # Mean-limit representative for the kinetic Hölder estimate -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Regularity

private theorem holderCylinderSubsetRadius {d : ℕ} {r R : ℝ}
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

private theorem holderOpenCylinderIsOpen {d : ℕ} {r : ℝ} (hr : 0 < r)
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

private theorem holderOpenCylinderSubsetClosed {d : ℕ} {r : ℝ}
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

private theorem holderKineticCylinderVolumePos {d : ℕ} {r : ℝ} (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) : 0 < volume (GKEK.kineticCylinder r hr z₀) := by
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
  have hopen := holderOpenCylinderIsOpen hr z₀
  have hpos : 0 < volume (GKEK.kineticOpenCylinder r hr z₀) :=
    hopen.measure_pos volume ⟨zmid, hmid⟩
  exact lt_of_lt_of_le hpos (measure_mono (holderOpenCylinderSubsetClosed hr z₀))

private theorem holderQThreeHalvesBounded {d : ℕ} :
    Bornology.IsBounded
      (GKEK.kineticCylinder (d := d) (3 / 2) (by norm_num)
        (0, GKEK.Phase.mk 0 0)) := by
  have hball : Bornology.IsBounded
      (Metric.closedBall (0 : ℝ × GKEK.Phase d) 6) := Metric.isBounded_closedBall
  apply hball.subset
  intro z hz
  simp only [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
    GKEK.Phase.mk, Set.mem_ofPred_eq] at hz
  rcases hz with ⟨ht, htop, hq, hp⟩
  have hq' : ‖z.2.q‖ ≤ (3 / 2 : ℝ) ^ 3 := by
    simpa [GKEK.Phase.q] using hq.le
  have hp' : ‖z.2.p‖ ≤ (3 / 2 : ℝ) := by
    simpa [GKEK.Phase.p] using hp.le
  change dist z (0 : ℝ × GKEK.Phase d) ≤ 6
  rw [dist_zero_right]
  change ‖z‖ ≤ 6
  rw [norm_prod_le_iff]
  constructor
  · change |z.1| ≤ 6
    rw [abs_le]
    constructor <;> norm_num at * <;> nlinarith
  · have hadd : GKEK.Phase.mk z.2.q 0 + GKEK.Phase.mk 0 z.2.p =
        GKEK.Phase.mk z.2.q z.2.p := by
      change WithLp.toLp 2 (z.2.q, 0) + WithLp.toLp 2 (0, z.2.p) =
        WithLp.toLp 2 (z.2.q, z.2.p)
      rw [← WithLp.toLp_add]
      congr 1
      ext <;> simp
    have hphase : z.2 = GKEK.Phase.mk z.2.q 0 + GKEK.Phase.mk 0 z.2.p := by
      rw [hadd]
      change z.2 = WithLp.toLp 2 (WithLp.ofLp z.2)
      exact (WithLp.toLp_ofLp 2 z.2).symm
    rw [hphase]
    calc
      ‖GKEK.Phase.mk z.2.q 0 + GKEK.Phase.mk 0 z.2.p‖ ≤
          ‖GKEK.Phase.mk z.2.q 0‖ + ‖GKEK.Phase.mk 0 z.2.p‖ := norm_add_le _ _
      _ = ‖z.2.q‖ + ‖z.2.p‖ := by simp [GKEK.Phase.mk]
      _ ≤ 6 := by norm_num at *; linarith

private def holderLowerBounds {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) : Set ℝ :=
  {a | ∀ᵐ x ∂μ, a ≤ f x}

private def holderUpperBounds {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) : Set ℝ :=
  {b | ∀ᵐ x ∂μ, f x ≤ b}

private theorem holderMeanLowerBound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} {f : α → ℝ} {a : ℝ}
    (hfinite : μ s < ∞) (hpos : 0 < μ s)
    (hInt : IntegrableOn f s μ)
    (ha : ∀ᵐ x ∂μ.restrict s, a ≤ f x) :
    a ≤ (∫ x in s, f x ∂μ) / (μ s).toReal := by
  have hden : 0 < (μ s).toReal :=
    ENNReal.toReal_pos (ne_of_gt hpos) hfinite.ne
  have hmono := setIntegral_mono_ae_restrict
    (integrableOn_const (μ := μ) (s := s) hfinite.ne) hInt ha
  have hconst : ∫ x in s, (fun _ : α => a) x ∂μ =
      a * (μ s).toReal := by
    rw [setIntegral_const]
    simp [MeasureTheory.measureReal_def, smul_eq_mul, mul_comm]
  apply (le_div_iff₀ hden).2
  simpa [hconst] using hmono

private theorem holderMeanUpperBound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} {f : α → ℝ} {b : ℝ}
    (hfinite : μ s < ∞) (hpos : 0 < μ s)
    (hInt : IntegrableOn f s μ)
    (hb : ∀ᵐ x ∂μ.restrict s, f x ≤ b) :
    (∫ x in s, f x ∂μ) / (μ s).toReal ≤ b := by
  have hden : 0 < (μ s).toReal :=
    ENNReal.toReal_pos (ne_of_gt hpos) hfinite.ne
  have hmono := setIntegral_mono_ae_restrict hInt
    (integrableOn_const (μ := μ) (s := s) hfinite.ne) hb
  have hconst : ∫ x in s, (fun _ : α => b) x ∂μ =
      b * (μ s).toReal := by
    rw [setIntegral_const]
    simp [MeasureTheory.measureReal_def, smul_eq_mul, mul_comm]
  apply (div_le_iff₀ hden).2
  simpa [hconst] using hmono

private theorem holderMeanBetweenEssentialBounds {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} {f : α → ℝ}
    (hfinite : μ s < ∞) (hpos : 0 < μ s)
    (hInt : IntegrableOn f s μ)
    (hRange : ∃ a b : ℝ,
      (∀ᵐ x ∂μ.restrict s, a ≤ f x ∧ f x ≤ b)) :
    sSup (holderLowerBounds (μ.restrict s) f) ≤
        (∫ x in s, f x ∂μ) / (μ s).toReal ∧
      (∫ x in s, f x ∂μ) / (μ s).toReal ≤
        sInf (holderUpperBounds (μ.restrict s) f) := by
  rcases hRange with ⟨a, b, hab⟩
  have hLnonempty : (holderLowerBounds (μ.restrict s) f).Nonempty :=
    ⟨a, hab.mono fun x hx => hx.1⟩
  have hUnonempty : (holderUpperBounds (μ.restrict s) f).Nonempty :=
    ⟨b, hab.mono fun x hx => hx.2⟩
  constructor
  · apply csSup_le hLnonempty
    intro c hc
    exact holderMeanLowerBound hfinite hpos hInt hc
  · apply le_csInf hUnonempty
    intro c hc
    exact holderMeanUpperBound hfinite hpos hInt hc

private theorem holderMeanBoundsForSubset {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {small big : Set α} {f : α → ℝ}
    (hsub : small ⊆ big) (hfinite : μ small < ∞) (hpos : 0 < μ small)
    (hInt : IntegrableOn f small μ)
    (hRange : ∃ a b : ℝ,
      (∀ᵐ x ∂μ.restrict big, a ≤ f x ∧ f x ≤ b)) :
    sSup (holderLowerBounds (μ.restrict big) f) ≤
        (∫ x in small, f x ∂μ) / (μ small).toReal ∧
      (∫ x in small, f x ∂μ) / (μ small).toReal ≤
        sInf (holderUpperBounds (μ.restrict big) f) := by
  rcases hRange with ⟨a, b, hab⟩
  have hLnonempty : (holderLowerBounds (μ.restrict big) f).Nonempty :=
    ⟨a, hab.mono fun x hx => hx.1⟩
  have hUnonempty : (holderUpperBounds (μ.restrict big) f).Nonempty :=
    ⟨b, hab.mono fun x hx => hx.2⟩
  constructor
  · apply csSup_le hLnonempty
    intro c hc
    change ∀ᵐ x ∂μ.restrict big, c ≤ f x at hc
    exact holderMeanLowerBound hfinite hpos hInt
      (MeasureTheory.ae_mono (Measure.restrict_mono_set μ hsub) hc)
  · apply le_csInf hUnonempty
    intro c hc
    change ∀ᵐ x ∂μ.restrict big, f x ≤ c at hc
    exact holderMeanUpperBound hfinite hpos hInt
      (MeasureTheory.ae_mono (Measure.restrict_mono_set μ hsub) hc)

private def holderRadius (j : ℕ) : ℝ := (1 / 2 : ℝ) * (1 / 40 : ℝ) ^ j

private theorem holderRadiusMono {j n : ℕ} (hjn : j ≤ n) :
    holderRadius n ≤ holderRadius j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjn
  have hpow : (1 / 40 : ℝ) ^ k ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  dsimp [holderRadius]
  calc
    (1 / 2 : ℝ) * (1 / 40) ^ (j + k) =
        (1 / 2 : ℝ) * ((1 / 40 : ℝ) ^ j * (1 / 40 : ℝ) ^ k) := by rw [pow_add]
    _ ≤ (1 / 2 : ℝ) * ((1 / 40 : ℝ) ^ j * 1) := by
      nlinarith [pow_nonneg (show 0 ≤ (1 / 40 : ℝ) by norm_num) j]
    _ = (1 / 2 : ℝ) * (1 / 40) ^ j := by ring

private theorem holderRadiusPositive (j : ℕ) : 0 < holderRadius j := by
  dsimp [holderRadius]
  positivity

private def holderCylinder {d : ℕ} (z₀ : ℝ × GKEK.Phase d) (j : ℕ) :
    Set (ℝ × GKEK.Phase d) :=
  GKEK.kineticCylinder (holderRadius j) (holderRadiusPositive j) z₀

private def holderCylinderMean {d : ℕ} (f : ℝ × GKEK.Phase d → ℝ)
    (z₀ : ℝ × GKEK.Phase d) (j : ℕ) : ℝ :=
  (∫ y in holderCylinder z₀ j, f y ∂volume) /
    (volume (holderCylinder z₀ j)).toReal

set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
set_option linter.style.emptyLine false in
set_option maxHeartbeats 400000 in
-- The exact dependent target and nested mean-limit estimates exceed the default budget.
set_option linter.style.longLine false in
/-- The representative step in the proof of the Hölder regularity of kinetic weak solutions. The
intrinsic oscillation bounds make the nested normalized cylinder means converge to a representative
whose value remains in every cylinder's essential interval. -/
theorem holderRepresentative {d : ℕ} (hd : 0 < d) (lam Λ : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
        (B : ℝ × GKEK.Phase d → GKEK.Pos d)
        (S f : ℝ × GKEK.Phase d → ℝ),
        (hcoef : CoefficientClass lam Λ A B S) →
        (hf : GKEK.IsWeakSolution
          (GKEK.kineticOpenCylinder 2 (by norm_num)
            (0, GKEK.Phase.mk 0 0)) A B S f) →
        (hH : GKEK.IsKineticCylinderH 2 (by norm_num)
          (0, GKEK.Phase.mk 0 0) f) →
        let hD := GKEK.Internal.Regularity.measureToPointwiseTheorem
          (d := d) hd lam Λ
        let hDspec := Classical.choose_spec hD
        let hDδ := hDspec.2 (1 / 2) (by norm_num) (by norm_num)
        let μ : ℝ := Classical.choose hDδ
        let K : ℝ := 4 / μ
        let β : ℝ := Real.log (1 - μ / 2) / Real.log (1 / 40)
        let hInit := GKEK.Internal.Regularity.holderInitialBound
          (d := d) hd lam Λ
        let Cinit : ℝ := Classical.choose hInit
        let hInitSpec := Classical.choose_spec hInit
        let hData := hInitSpec.2 A B S f hcoef hf hH
        let M : ℝ := Classical.choose hData
        let hM := Classical.choose_spec hData
        let Q₂ : Set (ℝ × GKEK.Phase d) :=
          GKEK.kineticCylinder 2 (by norm_num) (0, GKEK.Phase.mk 0 0)
        let Q₃₂ : Set (ℝ × GKEK.Phase d) :=
          GKEK.kineticCylinder (3 / 2) (by norm_num) (0, GKEK.Phase.mk 0 0)
        let sourceNorm : ℝ := (eLpNorm S ⊤ (volume.restrict Q₂)).toReal
        let A₀ : ℝ := max (2 * M) (K * sourceNorm)
        0 < β ∧ β ≤ 1 ∧ 0 ≤ A₀ ∧
        (∀ᵐ z ∂volume.restrict Q₃₂, |f z| ≤ M) ∧
        ∃ fRep : ℝ × GKEK.Phase d → ℝ,
          ∀ z₀, z₀ ∈ GKEK.kineticCylinder 1 (by norm_num)
              (0, GKEK.Phase.mk 0 0) →
            ∀ j : ℕ,
              let ρ : ℝ := (1 / 2 : ℝ) * (1 / 40 : ℝ) ^ j
              let Qj : Set (ℝ × GKEK.Phase d) :=
                GKEK.kineticCylinder ρ (by positivity) z₀
              let meanj : ℝ := (∫ y in Qj, f y ∂volume) / (volume Qj).toReal
              Qj ⊆ Q₃₂ ∧
              ∃ a b : ℝ,
                (∀ᵐ y ∂volume.restrict Qj, a ≤ f y ∧ f y ≤ b) ∧
                sInf {a : ℝ | ∀ᵐ y ∂volume.restrict Qj, f y ≤ a} -
                    sSup {a : ℝ | ∀ᵐ y ∂volume.restrict Qj, a ≤ f y} ≤
                  A₀ * (2 * ρ) ^ β ∧
                IntegrableOn f Qj volume ∧
                0 < (volume Qj).toReal ∧
                Filter.Tendsto
                  (fun i : ℕ =>
                    ((∫ y in GKEK.kineticCylinder
                      ((1 / 2 : ℝ) * (1 / 40 : ℝ) ^ i) (by positivity) z₀,
                      f y ∂volume) /
                      (volume (GKEK.kineticCylinder
                        ((1 / 2 : ℝ) * (1 / 40 : ℝ) ^ i) (by positivity) z₀)).toReal))
                  Filter.atTop (nhds (fRep z₀)) ∧
                |fRep z₀ - meanj| ≤ C * A₀ * (2 * ρ) ^ β ∧
                sSup {a : ℝ | ∀ᵐ y ∂volume.restrict Qj, a ≤ f y} ≤ fRep z₀ ∧
                fRep z₀ ≤ sInf {a : ℝ | ∀ᵐ y ∂volume.restrict Qj, f y ≤ a} ∧
                |fRep z₀| ≤ M := by
  classical
  refine ⟨1, by norm_num, ?_⟩
  intro A B S f hcoef hf hH
  dsimp only
  let hdec := GKEK.Internal.Regularity.intrinsicOscillationDecay
    (d := d) hd lam Λ
  dsimp only at hdec
  rcases hdec with ⟨hμpos, hμlt, hqpos, hqlt, hβpos, hβle, hKeq, hForall⟩
  have hdecData := hForall A B S f hcoef hf hH
  rcases hdecData with ⟨hMnonneg, hBound32, _, hOsc⟩
  let Q1 : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0)
  let Q2 : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder 2 (by norm_num) (0, GKEK.Phase.mk 0 0)
  let Q32 : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (3 / 2) (by norm_num) (0, GKEK.Phase.mk 0 0)
  let M : ℝ := Classical.choose
    ((Classical.choose_spec (GKEK.Internal.Regularity.holderInitialBound
      (d := d) hd lam Λ)).2 A B S f hcoef hf hH)
  let sourceNorm : ℝ := (eLpNorm S ⊤ (volume.restrict Q2)).toReal
  let A₀ : ℝ := max (2 * M) ((4 / Classical.choose
    ((Classical.choose_spec (GKEK.Internal.Regularity.measureToPointwiseTheorem
      (d := d) hd lam Λ)).2 (1 / 2) (by norm_num) (by norm_num))) * sourceNorm)
  let β : ℝ := Real.log (1 - Classical.choose
    ((Classical.choose_spec (GKEK.Internal.Regularity.measureToPointwiseTheorem
      (d := d) hd lam Λ)).2 (1 / 2) (by norm_num) (by norm_num)) / 2) /
      Real.log (1 / 40)
  have hMnonneg' : 0 ≤ M := by
    simpa only [M] using hMnonneg
  have hA₀nonneg : 0 ≤ A₀ := by
    apply le_max_of_le_left
    exact mul_nonneg (by norm_num) hMnonneg'

  let q : ℝ := 1 - Classical.choose
    ((Classical.choose_spec (GKEK.Internal.Regularity.measureToPointwiseTheorem
      (d := d) hd lam Λ)).2 (1 / 2) (by norm_num) (by norm_num)) / 2
  have hqpos' : 0 < q := by simpa only [q] using hqpos
  have hqlt' : q < 1 := by simpa only [q] using hqlt
  have hlogDen : Real.log (1 / 40 : ℝ) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  have hbasePower : (1 / 40 : ℝ) ^ β = q := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have hlog : Real.log (1 / 40 : ℝ) * β = Real.log q := by
      dsimp only [β, q]
      field_simp [hlogDen]
    rw [hlog, Real.exp_log hqpos']
  have hpowEq (j : ℕ) : (2 * holderRadius j) ^ β = q ^ j := by
    rw [show 2 * holderRadius j = (1 / 40 : ℝ) ^ j by
      dsimp [holderRadius]
      ring]
    rw [← Real.rpow_pow_comm (by norm_num : 0 ≤ (1 / 40 : ℝ)) β j, hbasePower]
  have hqPow : Tendsto (fun j : ℕ => q ^ j) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hqpos'.le hqlt'
  have hwidthSeq : Tendsto
      (fun j : ℕ => A₀ * (2 * holderRadius j) ^ β) atTop (nhds 0) := by
    have hconst : Tendsto (fun _ : ℕ => A₀) atTop (nhds A₀) := tendsto_const_nhds
    have hmul := hconst.mul hqPow
    simpa only [hpowEq, mul_zero] using hmul

  have hQ32Finite : volume Q32 < ∞ := by
    dsimp [Q32]
    exact holderQThreeHalvesBounded.measure_lt_top
  have hQ32Q2 : Q32 ⊆ Q2 := by
    dsimp [Q32, Q2]
    exact holderCylinderSubsetRadius (by norm_num) (by norm_num)
      (0, GKEK.Phase.mk 0 0)
  rcases hH with ⟨G, hfMem, _, _⟩

  have hOscFacts (z₀ : ℝ × GKEK.Phase d) (hz₀ : z₀ ∈ Q1) (j : ℕ) :
      holderCylinder z₀ j ⊆ Q32 ∧
        ∃ a b : ℝ,
          (∀ᵐ y ∂volume.restrict (holderCylinder z₀ j), a ≤ f y ∧ f y ≤ b) ∧
          sInf (holderUpperBounds (volume.restrict (holderCylinder z₀ j)) f) -
              sSup (holderLowerBounds (volume.restrict (holderCylinder z₀ j)) f) ≤
            A₀ * (2 * holderRadius j) ^ β := by
    have h := hOsc z₀ hz₀ j
    simpa only [holderCylinder, holderRadius, Q32,
      holderUpperBounds, holderLowerBounds] using h

  have hFiniteCylinder (z₀ : ℝ × GKEK.Phase d) (hz₀ : z₀ ∈ Q1) (j : ℕ) :
      volume (holderCylinder z₀ j) < ∞ := by
    have hsub := (hOscFacts z₀ hz₀ j).1
    exact (measure_mono hsub).trans_lt hQ32Finite

  have hIntCylinder (z₀ : ℝ × GKEK.Phase d) (hz₀ : z₀ ∈ Q1) (j : ℕ) :
      IntegrableOn f (holderCylinder z₀ j) volume := by
    have hsub32 := (hOscFacts z₀ hz₀ j).1
    have hsubQ2 : holderCylinder z₀ j ⊆ Q2 := hsub32.trans hQ32Q2
    have hMem : MemLp f 2 (volume.restrict (holderCylinder z₀ j)) :=
      hfMem.mono_measure (Measure.restrict_mono_set volume hsubQ2)
    haveI instHolderRepresentativeFiniteCylinder :
        IsFiniteMeasure (volume.restrict (holderCylinder z₀ j)) :=
      ⟨by simpa using hFiniteCylinder z₀ hz₀ j⟩
    have hInt : Integrable f (volume.restrict (holderCylinder z₀ j)) :=
      hMem.integrable (by norm_num)
    exact hInt

  have hPositiveCylinder (z₀ : ℝ × GKEK.Phase d) (j : ℕ) :
      0 < volume (holderCylinder z₀ j) := by
    exact holderKineticCylinderVolumePos (holderRadiusPositive j) z₀

  have hMeanInterval (z₀ : ℝ × GKEK.Phase d) (hz₀ : z₀ ∈ Q1) (j : ℕ) :
      sSup (holderLowerBounds (volume.restrict (holderCylinder z₀ j)) f) ≤
          holderCylinderMean f z₀ j ∧
        holderCylinderMean f z₀ j ≤
          sInf (holderUpperBounds (volume.restrict (holderCylinder z₀ j)) f) := by
    rcases hOscFacts z₀ hz₀ j with ⟨_, ⟨a, b, hab, _⟩⟩
    have h := holderMeanBetweenEssentialBounds
      (hFiniteCylinder z₀ hz₀ j) (hPositiveCylinder z₀ j)
      (hIntCylinder z₀ hz₀ j) ⟨a, b, hab⟩
    simpa only [holderCylinderMean, holderLowerBounds, holderUpperBounds,
      holderCylinder, holderRadius] using h

  have hMeanParent (z₀ : ℝ × GKEK.Phase d) (hz₀ : z₀ ∈ Q1)
      (j n : ℕ) (hjn : j ≤ n) :
      sSup (holderLowerBounds (volume.restrict (holderCylinder z₀ j)) f) ≤
          holderCylinderMean f z₀ n ∧
        holderCylinderMean f z₀ n ≤
          sInf (holderUpperBounds (volume.restrict (holderCylinder z₀ j)) f) := by
    rcases hOscFacts z₀ hz₀ j with ⟨_, ⟨a, b, hab, _⟩⟩
    have hsub : holderCylinder z₀ n ⊆ holderCylinder z₀ j :=
      holderCylinderSubsetRadius (holderRadiusPositive n) (holderRadiusMono hjn) z₀
    have h := holderMeanBoundsForSubset hsub (hFiniteCylinder z₀ hz₀ n)
      (hPositiveCylinder z₀ n) (hIntCylinder z₀ hz₀ n) ⟨a, b, hab⟩
    simpa only [holderCylinderMean, holderLowerBounds, holderUpperBounds,
      holderCylinder, holderRadius] using h

  have hMeanAbs (z₀ : ℝ × GKEK.Phase d) (hz₀ : z₀ ∈ Q1) (j : ℕ) :
      |holderCylinderMean f z₀ j| ≤ M := by
    have hBoundj : ∀ᵐ y ∂volume.restrict (holderCylinder z₀ j), |f y| ≤ M := by
      exact MeasureTheory.ae_mono
        (Measure.restrict_mono_set volume (hOscFacts z₀ hz₀ j).1) hBound32
    have hLower : ∀ᵐ y ∂volume.restrict (holderCylinder z₀ j), -M ≤ f y :=
      hBoundj.mono fun y hy => (abs_le.mp hy).1
    have hUpper : ∀ᵐ y ∂volume.restrict (holderCylinder z₀ j), f y ≤ M :=
      hBoundj.mono fun y hy => (abs_le.mp hy).2
    apply abs_le.mpr
    constructor
    · exact holderMeanLowerBound (hFiniteCylinder z₀ hz₀ j)
        (hPositiveCylinder z₀ j) (hIntCylinder z₀ hz₀ j) hLower
    · exact holderMeanUpperBound (hFiniteCylinder z₀ hz₀ j)
        (hPositiveCylinder z₀ j) (hIntCylinder z₀ hz₀ j) hUpper

  have hMeanCauchy (z₀ : ℝ × GKEK.Phase d) (hz₀ : z₀ ∈ Q1) :
      CauchySeq (fun n : ℕ => holderCylinderMean f z₀ n) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hEventually := hwidthSeq.eventually (Iio_mem_nhds hε)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hEventually
    refine ⟨N, ?_⟩
    intro m hm n hn
    rcases hOscFacts z₀ hz₀ N with ⟨_, ⟨a, b, _, hwidth⟩⟩
    have hmBounds := hMeanParent z₀ hz₀ N m hm
    have hnBounds := hMeanParent z₀ hz₀ N n hn
    have hdist : dist (holderCylinderMean f z₀ m) (holderCylinderMean f z₀ n) ≤
        A₀ * (2 * holderRadius N) ^ β := by
      change |holderCylinderMean f z₀ m - holderCylinderMean f z₀ n| ≤ _
      rw [abs_le]
      constructor <;> linarith
    exact lt_of_le_of_lt hdist (hN N le_rfl)

  have hLimitExists (z₀ : ℝ × GKEK.Phase d) (hz₀ : z₀ ∈ Q1) :
      ∃ l : ℝ, Tendsto (fun n : ℕ => holderCylinderMean f z₀ n)
        atTop (nhds l) :=
    cauchySeq_tendsto_of_complete (hMeanCauchy z₀ hz₀)

  let fRep : ℝ × GKEK.Phase d → ℝ := fun z =>
    if hz : z ∈ Q1 then Classical.choose (hLimitExists z hz) else 0

  have hRepLimit (z₀ : ℝ × GKEK.Phase d) (hz₀ : z₀ ∈ Q1) :
      Tendsto (fun n : ℕ => holderCylinderMean f z₀ n) atTop (nhds (fRep z₀)) := by
    simpa [fRep, hz₀] using Classical.choose_spec (hLimitExists z₀ hz₀)

  refine ⟨hβpos, hβle, hA₀nonneg, hBound32, ?_⟩
  refine ⟨fRep, ?_⟩
  intro z₀ hz₀ j
  rcases hOscFacts z₀ hz₀ j with ⟨hsub, ⟨a, b, hab, hwidth⟩⟩
  have hInt := hIntCylinder z₀ hz₀ j
  have hvolPos := hPositiveCylinder z₀ j
  have hvolFinite := hFiniteCylinder z₀ hz₀ j
  have hvolRealPos : 0 < (volume (holderCylinder z₀ j)).toReal :=
    ENNReal.toReal_pos (ne_of_gt hvolPos) hvolFinite.ne
  have hLimit := hRepLimit z₀ hz₀

  have hEventuallyLower :
      ∀ᶠ i : ℕ in atTop,
        sSup (holderLowerBounds (volume.restrict (holderCylinder z₀ j)) f) ≤
          holderCylinderMean f z₀ i :=
    Filter.eventually_atTop.2 ⟨j, fun i hji =>
      (hMeanParent z₀ hz₀ j i hji).1⟩
  have hEventuallyUpper :
      ∀ᶠ i : ℕ in atTop,
        holderCylinderMean f z₀ i ≤
          sInf (holderUpperBounds (volume.restrict (holderCylinder z₀ j)) f) :=
    Filter.eventually_atTop.2 ⟨j, fun i hji =>
      (hMeanParent z₀ hz₀ j i hji).2⟩
  have hRepLower := ge_of_tendsto hLimit hEventuallyLower
  have hRepUpper := le_of_tendsto hLimit hEventuallyUpper

  have hMeanAtJ := hMeanInterval z₀ hz₀ j
  have hErrorRaw :
      |fRep z₀ - holderCylinderMean f z₀ j| ≤ A₀ * (2 * holderRadius j) ^ β := by
    apply abs_le.mpr
    constructor <;> linarith
  have hMeanBoundEventually :
      ∀ᶠ i : ℕ in atTop,
        -M ≤ holderCylinderMean f z₀ i ∧ holderCylinderMean f z₀ i ≤ M :=
    Filter.Eventually.of_forall fun i => abs_le.mp (hMeanAbs z₀ hz₀ i)
  have hRepBoundEvent :
      (∀ᶠ i : ℕ in atTop, -M ≤ holderCylinderMean f z₀ i) ∧
        (∀ᶠ i : ℕ in atTop, holderCylinderMean f z₀ i ≤ M) := by
    exact ⟨hMeanBoundEventually.mono fun _ hi => hi.1,
      hMeanBoundEventually.mono fun _ hi => hi.2⟩
  have hRepAbs : |fRep z₀| ≤ M := by
    apply abs_le.mpr
    exact ⟨ge_of_tendsto hLimit hRepBoundEvent.1,
      le_of_tendsto hLimit hRepBoundEvent.2⟩

  refine ⟨?_, ⟨a, b, ?_⟩⟩
  · simpa only [holderCylinder, holderRadius] using hsub
  refine ⟨?_, ?_⟩
  · simpa only [holderCylinder, holderRadius, holderUpperBounds,
      holderLowerBounds] using hab
  refine ⟨?_, ?_⟩
  · simpa only [holderCylinder, holderRadius, holderUpperBounds,
      holderLowerBounds] using hwidth
  refine ⟨?_, ?_⟩
  · simpa only [holderCylinder, holderRadius] using hInt
  refine ⟨?_, ?_⟩
  · simpa only [holderCylinder, holderRadius] using hvolRealPos
  refine ⟨?_, ?_⟩
  · simpa only [holderCylinderMean, holderCylinder, holderRadius] using hLimit
  refine ⟨?_, ?_⟩
  · change |fRep z₀ - holderCylinderMean f z₀ j| ≤
      1 * A₀ * (2 * holderRadius j) ^ β
    simpa only [one_mul] using hErrorRaw
  refine ⟨hRepLower, ?_⟩
  exact ⟨hRepUpper, hRepAbs⟩

end GKEK.Internal.Regularity

end
