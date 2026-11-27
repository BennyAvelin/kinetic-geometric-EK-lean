/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrThmCStrong

/-! # Weak and strong Harnack inequalities -/

@[expose] public noncomputable section

open MeasureTheory

namespace GKEK.Internal.Regularity

private theorem cHarnackCylinderSubsetOne {d : ℕ} {r t : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (ht0 : -1 + r ^ 2 ≤ t) (ht1 : t ≤ 0) :
    GKEK.kineticCylinder (d := d) r hr
      (t, GKEK.Phase.mk (0 : GKEK.Pos d) 0) ⊆
      GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk (0 : GKEK.Pos d) 0) := by
  intro z hz
  simp only [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
    GKEK.Phase.mk, Set.mem_ofPred_eq] at hz ⊢
  simp only [sub_zero, smul_zero] at hz ⊢
  rcases hz with ⟨ht, htop, hq, hp⟩
  have hr2 : r ^ 2 ≤ (1 : ℝ) ^ 2 := by gcongr
  have hr3 : r ^ 3 ≤ (1 : ℝ) ^ 3 := by gcongr
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · linarith
  · exact lt_of_lt_of_le hq (by simpa using hr3)
  · exact lt_of_lt_of_le hp hr1

private theorem cHarnackOpenCylinderIsOpen {d : ℕ} (r : ℝ)
    (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    IsOpen (GKEK.kineticOpenCylinder (d := d) r hr z₀) := by
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.fst z.2)
    fun_prop
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.snd z.2)
    fun_prop
  have hshear : Continuous (fun z : ℝ × GKEK.Phase d =>
      (z.1 - z₀.1) • z₀.2.p) :=
    (continuous_fst.sub continuous_const).smul continuous_const
  have hqexpr : Continuous (fun z : ℝ × GKEK.Phase d =>
      z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p) :=
    (hq.sub continuous_const).sub hshear
  have hpexpr : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p - z₀.2.p) :=
    hp.sub continuous_const
  simp only [GKEK.kineticOpenCylinder, Set.ofPred_and]
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt (continuous_norm.comp hqexpr) continuous_const).inter
        (isOpen_lt (continuous_norm.comp hpexpr) continuous_const)))

private theorem cHarnackOpenCylinderSubsetClosed {d : ℕ} {r : ℝ}
    (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    GKEK.kineticOpenCylinder (d := d) r hr z₀ ⊆
      GKEK.kineticCylinder (d := d) r hr z₀ := by
  intro z hz
  simp only [GKEK.kineticOpenCylinder, GKEK.kineticCylinder,
    Set.mem_ofPred_eq] at hz ⊢
  exact ⟨hz.1, hz.2.1.le, hz.2.2.1, hz.2.2.2⟩

private theorem cHarnackPastCylinderVolumePos {d : ℕ} {r t : ℝ}
    (hr : 0 < r) :
    0 < volume (GKEK.kineticCylinder (d := d) r hr
      (t, GKEK.Phase.mk (0 : GKEK.Pos d) 0)) := by
  let U := GKEK.kineticOpenCylinder (d := d) r hr
    (t, GKEK.Phase.mk (0 : GKEK.Pos d) 0)
  have hUopen : IsOpen U := cHarnackOpenCylinderIsOpen r hr _
  have hpoint :
      (t - r ^ 2 / 2, GKEK.Phase.mk (0 : GKEK.Pos d) 0) ∈ U := by
    dsimp [U, GKEK.kineticOpenCylinder]
    simp only [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
      sub_zero, smul_zero, norm_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith [sq_pos_of_pos hr]
    · nlinarith [sq_pos_of_pos hr]
    · exact pow_pos hr 3
    · exact hr
  have hUpos : 0 < volume U := hUopen.measure_pos volume ⟨_, hpoint⟩
  exact lt_of_lt_of_le hUpos
    (measure_mono (cHarnackOpenCylinderSubsetClosed (d := d) hr _))

/-- The weak and strong kinetic Harnack inequalities. The weak and strong Harnack estimates hold
with common structural constants, chosen before the coefficients and solution. -/
theorem weakHarnackTheorem {d : ℕ} (hd : 0 < d) (lam Λ : ℝ) :
    ∃ ζ C : ℝ, 0 < ζ ∧ ζ ≤ 1 ∧ 0 < C ∧
      ∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
        (B : ℝ × GKEK.Phase d → GKEK.Pos d)
        (S f : ℝ × GKEK.Phase d → ℝ),
      CoefficientClass lam Λ A B S →
      (GKEK.IsWeakSupersolution
        (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)) A B S f →
        GKEK.IsKineticCylinderH (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0) f →
        (∀ᵐ z ∂volume.restrict
          (GKEK.kineticCylinder (d := d) 1 (by norm_num)
            (0, GKEK.Phase.mk 0 0)), 0 ≤ f z) →
        let r₀ : ℝ := 1 / 20
        let Qlater : Set (ℝ × GKEK.Phase d) :=
          GKEK.kineticCylinder (d := d) (r₀ / 2) (by positivity)
            (0, GKEK.Phase.mk 0 0)
        let Qpast : Set (ℝ × GKEK.Phase d) :=
          GKEK.kineticCylinder (d := d) (r₀ / 2) (by positivity)
            (-19 / 8 * r₀ ^ 2, GKEK.Phase.mk 0 0)
        Real.rpow (∫ z in Qpast, Real.rpow (f z) ζ ∂volume) (1 / ζ) ≤
          C * (sSup {a : ℝ | ∀ᵐ z ∂volume.restrict Qlater, a ≤ f z} +
            (eLpNorm S ⊤ (volume.restrict
              (GKEK.kineticCylinder (d := d) 1 (by norm_num)
                (0, GKEK.Phase.mk 0 0)))).toReal)) ∧
      (GKEK.IsWeakSolution
        (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)) A B S f →
        GKEK.IsKineticCylinderH (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0) f →
        (∀ᵐ z ∂volume.restrict
          (GKEK.kineticCylinder (d := d) 1 (by norm_num)
            (0, GKEK.Phase.mk 0 0)), 0 ≤ f z) →
        let r₀ : ℝ := 1 / 20
        let Qlater : Set (ℝ × GKEK.Phase d) :=
          GKEK.kineticCylinder (d := d) (r₀ / 4) (by positivity)
            (0, GKEK.Phase.mk 0 0)
        let Qpast : Set (ℝ × GKEK.Phase d) :=
          GKEK.kineticCylinder (d := d) (r₀ / 4) (by positivity)
            (-19 / 8 * r₀ ^ 2, GKEK.Phase.mk 0 0)
        ∀ᵐ z ∂volume.restrict Qpast,
          f z ≤ C * (sSup {a : ℝ | ∀ᵐ z ∂volume.restrict Qlater, a ≤ f z} +
            (eLpNorm S ⊤ (volume.restrict
              (GKEK.kineticCylinder (d := d) 1 (by norm_num)
                (0, GKEK.Phase.mk 0 0)))).toReal)) := by
  classical
  obtain ⟨ζ, Cw, hζ, hζle, hCw, hWeak⟩ :=
    weakHarnackWeakEstimate (d := d) hd lam Λ
  obtain ⟨Cs, hCs, hStrong⟩ :=
    weakHarnackStrongEstimate (d := d) hd lam Λ
  let C : ℝ := Cw + Cs
  refine ⟨ζ, C, hζ, hζle, ?_, ?_⟩
  · dsimp [C]
    linarith
  · intro A B S f hcoef
    constructor
    · intro hsuper hH hnonneg
      let r0 : ℝ := 1 / 20
      let zzero : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 0)
      let zpast : ℝ × GKEK.Phase d :=
        (-19 / 8 * r0 ^ 2, GKEK.Phase.mk 0 0)
      let Qone : Set (ℝ × GKEK.Phase d) :=
        GKEK.kineticCylinder (d := d) 1 (by norm_num) zzero
      let Qlater : Set (ℝ × GKEK.Phase d) :=
        GKEK.kineticCylinder (d := d) (r0 / 2) (by positivity) zzero
      let Qpast : Set (ℝ × GKEK.Phase d) :=
        GKEK.kineticCylinder (d := d) (r0 / 2) (by positivity) zpast
      let X : ℝ := sSup {a : ℝ | ∀ᵐ z ∂volume.restrict Qlater, a ≤ f z} +
        (eLpNorm S ⊤ (volume.restrict Qone)).toReal
      have hQpastSub : Qpast ⊆ Qone := by
        dsimp [Qpast, Qone, zpast, zzero, r0]
        apply cHarnackCylinderSubsetOne <;> norm_num
      have hnonnegPast : ∀ᵐ z ∂volume.restrict Qpast, 0 ≤ f z :=
        ae_mono (Measure.restrict_mono_set volume hQpastSub) hnonneg
      have hIntNonneg : 0 ≤ ∫ z in Qpast, Real.rpow (f z) ζ ∂volume := by
        apply integral_nonneg_of_ae
        filter_upwards [hnonnegPast] with z hz
        exact Real.rpow_nonneg hz ζ
      have hMomentNonneg :
          0 ≤ Real.rpow (∫ z in Qpast, Real.rpow (f z) ζ ∂volume) (1 / ζ) :=
        Real.rpow_nonneg hIntNonneg _
      have hWeakEstimate :
          Real.rpow (∫ z in Qpast, Real.rpow (f z) ζ ∂volume) (1 / ζ) ≤ Cw * X := by
        simpa [X, Qpast, Qlater, Qone, zpast, zzero, r0] using
          hWeak A B S f hcoef hsuper hH hnonneg
      have hX : 0 ≤ X := by
        by_contra hX
        have hXneg : X < 0 := lt_of_not_ge hX
        have hprod : Cw * X < 0 := mul_neg_of_pos_of_neg hCw hXneg
        linarith
      have hFinal :
          Real.rpow (∫ z in Qpast, Real.rpow (f z) ζ ∂volume) (1 / ζ) ≤
            (Cw + Cs) * X := by
        calc
          _ ≤ Cw * X := hWeakEstimate
          _ ≤ (Cw + Cs) * X := by
            nlinarith [mul_nonneg hCs.le hX]
      simpa [C, X, Qpast, Qlater, Qone, zpast, zzero, r0] using hFinal
    · intro hsol hH hnonneg
      let r0 : ℝ := 1 / 20
      let zzero : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 0)
      let zpast : ℝ × GKEK.Phase d :=
        (-19 / 8 * r0 ^ 2, GKEK.Phase.mk 0 0)
      let Qone : Set (ℝ × GKEK.Phase d) :=
        GKEK.kineticCylinder (d := d) 1 (by norm_num) zzero
      let Qlater : Set (ℝ × GKEK.Phase d) :=
        GKEK.kineticCylinder (d := d) (r0 / 4) (by positivity) zzero
      let Qpast : Set (ℝ × GKEK.Phase d) :=
        GKEK.kineticCylinder (d := d) (r0 / 4) (by positivity) zpast
      let X : ℝ := sSup {a : ℝ | ∀ᵐ z ∂volume.restrict Qlater, a ≤ f z} +
        (eLpNorm S ⊤ (volume.restrict Qone)).toReal
      have hQpastSub : Qpast ⊆ Qone := by
        dsimp [Qpast, Qone, zpast, zzero, r0]
        apply cHarnackCylinderSubsetOne <;> norm_num
      have hnonnegPast : ∀ᵐ z ∂volume.restrict Qpast, 0 ≤ f z :=
        ae_mono (Measure.restrict_mono_set volume hQpastSub) hnonneg
      have hQpastPos : 0 < volume Qpast := by
        dsimp [Qpast, zpast, r0]
        simpa only [show (1 / 20 : ℝ) / 4 = 1 / 80 by norm_num] using
          cHarnackPastCylinderVolumePos (d := d) (r := 1 / 80)
            (t := -19 / 8 * (1 / 20 : ℝ) ^ 2) (by norm_num)
      have hStrongEstimate :
          ∀ᵐ z ∂volume.restrict Qpast, f z ≤ Cs * X := by
        simpa [X, Qpast, Qlater, Qone, zpast, zzero, r0] using
          hStrong A B S f hcoef hsol hH hnonneg
      have hboth : ∀ᵐ z ∂volume.restrict Qpast, 0 ≤ f z ∧ f z ≤ Cs * X :=
        hnonnegPast.and hStrongEstimate
      obtain ⟨z, _, hz0, hzf⟩ :=
        Measure.exists_mem_of_measure_ne_zero_of_ae
          (μ := volume) (s := Qpast) (ne_of_gt hQpastPos) hboth
      have hX : 0 ≤ X := by
        by_contra hX
        have hXneg : X < 0 := lt_of_not_ge hX
        have hprod : Cs * X < 0 := mul_neg_of_pos_of_neg hCs hXneg
        linarith
      have hFinal : ∀ᵐ z ∂volume.restrict Qpast, f z ≤ (Cw + Cs) * X := by
        filter_upwards [hStrongEstimate] with z hz
        calc
          f z ≤ Cs * X := hz
          _ ≤ (Cw + Cs) * X := by
            nlinarith [mul_nonneg hCw.le hX]
      simpa [C, X, Qpast, Qlater, Qone, zpast, zzero, r0] using hFinal

end GKEK.Internal.Regularity

end
