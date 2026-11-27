/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrEqThetaNu
public import GeometricKineticEK.Helper.Regularity.KrPropIVLLower
public import GeometricKineticEK.Helper.Regularity.KrPropIVLGradientSplit
public import GeometricKineticEK.Helper.Regularity.KrPropIVLRemoveSource
public import GeometricKineticEK.Helper.Regularity.KrPropIVLRescaledPoincare

/-! # Intermediate value lemma at a given radius -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Regularity

/-- **The kinetic intermediate value lemma**, with. The structural level and density constants are
fixed before the subsolution, radius, and level are chosen. -/
theorem intermediateValueLemma {d : ℕ} (lam Λ : ℝ) :
    ∃ cθ cν : ℝ, 0 < cθ ∧ 0 < cν ∧
      ∀ δ₁ δ₂ r H : ℝ, 0 < δ₁ → δ₁ < 1 → 0 < δ₂ → δ₂ < 1 →
        (hr : 0 < r) → r ≤ 1 / 20 →
        ∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
          (B : ℝ × GKEK.Phase d → GKEK.Pos d)
          (S f : ℝ × GKEK.Phase d → ℝ),
          CoefficientClass lam Λ A B S →
          GKEK.IsKineticCylinderH 1 (by norm_num) (0, GKEK.Phase.mk 0 0) f →
          GKEK.IsWeakSubsolution
            (GKEK.kineticOpenCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0)) A B S f →
          1 + (eLpNorm S ⊤ (volume.restrict
            (GKEK.kineticCylinder (d := d) 1 (by norm_num)
              (0, GKEK.Phase.mk 0 0)))).toReal ≤ H →
          (∀ᵐ z ∂volume.restrict
            (GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num)
              (0, GKEK.Phase.mk 0 0)), f z ≤ 1) →
          25 * r ^ 2 * (eLpNorm S ⊤ (volume.restrict
            (GKEK.kineticCylinder (d := d) 1 (by norm_num)
              (0, GKEK.Phase.mk 0 0)))).toReal ≤ δ₁ / 2 →
          ∀ θ : ℝ, 0 < θ →
            θ ≤ cθ * (δ₁ * δ₂) ^ (6 * d + 14) * r ^ (8 * d + 2) * (H ^ 2)⁻¹ →
            ENNReal.ofReal δ₁ * volume
                (GKEK.kineticCylinder (d := d) r (by exact hr)
                  (-2 * r ^ 2, GKEK.Phase.mk 0 0)) ≤
              volume ({z | f z ≤ 0} ∩ GKEK.kineticCylinder (d := d) r (by exact hr)
                (-2 * r ^ 2, GKEK.Phase.mk 0 0)) →
            ENNReal.ofReal δ₂ * volume
                (GKEK.kineticCylinder (d := d) r (by exact hr)
                  (0, GKEK.Phase.mk 0 0)) ≤
              volume ({z | 1 - θ ≤ f z} ∩ GKEK.kineticCylinder (d := d) r (by exact hr)
                (0, GKEK.Phase.mk 0 0)) →
            ENNReal.ofReal (cν * (δ₁ * δ₂) ^ (6 * d + 14) * r ^ (4 * d + 2)) *
              volume (GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num)
                (0, GKEK.Phase.mk 0 0)) ≤
              volume ({z | 0 < f z ∧ f z < 1 - θ} ∩
                GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num)
                  (0, GKEK.Phase.mk 0 0)) := by
  obtain ⟨Cgrad, hCgrad, hGradientSplit⟩ :=
    intermediateValueGradientSplit (d := d) lam Λ
  obtain ⟨Cpoincare, hCpoincare, hPoincare⟩ :=
    rescaledPoincareForPositivePart (d := d) lam Λ
  let Cprofile : ℝ := max 1 (max Cpoincare (Cpoincare * Cgrad))
  have hCprofile : 1 ≤ Cprofile := by
    dsimp [Cprofile]
    exact le_max_left _ _
  have hCpoincare_le : Cpoincare ≤ Cprofile := by
    dsimp [Cprofile]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hCproduct_le : Cpoincare * Cgrad ≤ Cprofile := by
    dsimp [Cprofile]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨cθ, cν, hcθ, hcν, hProfile⟩ :=
    thetaNuProfile (d := d) Cprofile hCprofile
  refine ⟨cθ, cν, hcθ, hcν, ?_⟩
  intro δ₁ δ₂ r H hδ₁ hδ₁1 hδ₂ hδ₂1 hr hr1 A B S f hcoef hfH hf hH hfUpper hsource
  have hHlower : 1 ≤ H := by
    have hn : 0 ≤ (eLpNorm S ⊤ (volume.restrict
        (GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)))).toReal := ENNReal.toReal_nonneg
    linarith
  have hProfileAt := hProfile δ₁ δ₂ r H hδ₁ hδ₁1 hδ₂ hδ₂1 hr hr1 hHlower
  rcases hProfileAt with ⟨hθstarPos, hθstarLe, hνPos, hνLe, hProfileImp⟩
  intro θ hθ hθbound hdensity₁ hdensity₂
  have hθle1 : θ ≤ 1 := le_trans hθbound hθstarLe
  let Q₁ : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0)
  let Qhalf : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (1 / 2) (by norm_num) (0, GKEK.Phase.mk 0 0)
  let Q₅r : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (5 * r) (by positivity) (0, GKEK.Phase.mk 0 0)
  let U₅r : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticOpenCylinder (5 * r) (by positivity) (0, GKEK.Phase.mk 0 0)
  let Qr : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder r hr (0, GKEK.Phase.mk 0 0)
  let Qpast : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder r hr (-2 * r ^ 2, GKEK.Phase.mk 0 0)
  let s₀ : ℝ := (eLpNorm S ⊤ (volume.restrict Q₁)).toReal
  let gPos : ℝ × GKEK.Phase d → ℝ :=
    fun z => max (f z - (z.1 + 25 * r ^ 2) * s₀) 0
  let Emid : Set (ℝ × GKEK.Phase d) :=
    {z | 0 < f z ∧ f z < 1 - θ} ∩ Qhalf
  let m : ℝ := (volume Emid).toReal
  have hs₀ : 0 ≤ s₀ := ENNReal.toReal_nonneg
  have hremoved := intermediateValueRemoveSource (d := d) lam Λ r hr hr1
    A B S f hcoef hf hfH hfUpper
  dsimp only at hremoved
  have hHpos := hremoved.2.2.1.1
  have hbounds := hremoved.2.2.2
  have hbounds01 : ∀ᵐ z ∂volume.restrict Q₅r, 0 ≤ gPos z ∧ gPos z ≤ 1 := by
    filter_upwards [hbounds] with z hz
    exact ⟨hz.1, le_trans hz.2.1 hz.2.2⟩
  have hcoefZero : CoefficientClass lam Λ A B (fun _ => 0) := by
    rcases hcoef with ⟨hlam, hlamΛ, hA, hB, _, hstruct, _⟩
    refine ⟨hlam, hlamΛ, hA, hB, measurable_const, hstruct, ?_⟩
    simp [GKEK.EssentiallyBoundedOn]
  obtain ⟨Gplus, hGplus, Gpos, hGpos, I₂, I₃, hI₂, hI₃,
      hI₂eq, hI₃eq, hGposIntegral, hI₂bound, hI₃bound⟩ :=
    hGradientSplit δ₁ δ₂ r θ H hδ₁ hδ₁1 hδ₂ hδ₂1 hr hr1 hθ hθle1
      A B S f hcoef hf hfH hH hfUpper hsource hdensity₁ hdensity₂
  have hgradIntegral : (∫ z in Q₅r, ‖Gpos z‖ ∂volume) ≤
      Cgrad * r ^ (2 * d) * Real.sqrt m + Cgrad * H * Real.sqrt θ := by
    calc
      (∫ z in Q₅r, ‖Gpos z‖ ∂volume) ≤ I₂ + I₃ := hGposIntegral
      _ ≤ Cgrad * r ^ (2 * d) * Real.sqrt m + Cgrad * H * Real.sqrt θ :=
        add_le_add hI₂bound hI₃bound
  have hεbase : 0 < (δ₁ * δ₂) / (8 * Cprofile) ∧
      (δ₁ * δ₂) / (8 * Cprofile) < 1 := by
    constructor
    · positivity
    · have hD : δ₁ * δ₂ < 1 := by
        calc
          δ₁ * δ₂ < δ₁ * 1 := mul_lt_mul_of_pos_left hδ₂1 hδ₁
          _ = δ₁ := by ring
          _ < 1 := hδ₁1
      have hden : 1 ≤ 8 * Cprofile := by nlinarith [hCprofile]
      have hdenPos : 0 < 8 * Cprofile := by positivity
      exact (div_lt_one hdenPos).2 (lt_of_lt_of_le hD hden)
  let ε : ℝ := Real.rpow ((δ₁ * δ₂) / (8 * Cprofile)) 3
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε < 1 := by
    let b : ℝ := (δ₁ * δ₂) / (8 * Cprofile)
    have hb : 0 < b ∧ b < 1 := by simpa [b] using hεbase
    have hεpow : ε = b ^ 3 := by
      dsimp [ε, b]
      exact Real.rpow_natCast _ _
    rw [hεpow]
    have hbSq : b ^ 2 ≤ b := by
      have hmul := mul_le_mul_of_nonneg_left hb.2.le hb.1.le
      nlinarith [hmul]
    calc
      b ^ 3 = b * b ^ 2 := by ring
      _ ≤ 1 * b ^ 2 := mul_le_mul_of_nonneg_right hb.2.le (sq_nonneg b)
      _ = b ^ 2 := by ring
      _ ≤ b := hbSq
      _ < 1 := hb.2
  have hPoincareBound := hPoincare r ε hr hr1 hε hε1 A B gPos Gpos
    hcoefZero hHpos ⟨Gpos, hGpos⟩ hGpos.1 hbounds01
  have hLower := intermediateValueLowerAverages δ₁ δ₂ r θ s₀
    hδ₁ hδ₁1 hδ₂ hδ₂1 hr hr1 hθ.le hs₀ hsource f hfH hfUpper
    hdensity₁ hdensity₂
  have hLowerDev :
      δ₁ * δ₂ / 2 ≤ δ₂ * θ +
        (∫ z in Qr, max (gPos z -
          ((∫ w in Qpast, gPos w ∂volume) / (volume Qpast).toReal)) 0
          ∂volume) / (volume Qr).toReal := by
    have hdev := hLower.2
    have hdev' : δ₂ * (δ₁ / 2 - θ) ≤
        (∫ z in Qr, max (gPos z -
          ((∫ w in Qpast, gPos w ∂volume) / (volume Qpast).toReal)) 0
          ∂volume) / (volume Qr).toReal := by
      calc
        δ₂ * (δ₁ / 2 - θ) ≤ δ₂ * max (δ₁ / 2 - θ) 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) hδ₂.le
        _ ≤ _ := hdev
    nlinarith [hdev']
  have hPoincareProfile :
      (∫ z in Qr, max (gPos z -
        ((∫ w in Qpast, gPos w ∂volume) / (volume Qpast).toReal)) 0
        ∂volume) / (volume Qr).toReal ≤
        Cprofile * Real.rpow ε (-(d : ℝ) - 2) *
          r ^ (-(4 * (d : ℝ) + 1)) * H * Real.sqrt θ +
        Cprofile * Real.rpow ε (-(d : ℝ) - 2) *
          r ^ (-(2 * (d : ℝ) + 1)) * Real.sqrt m +
        Cprofile * Real.rpow ε (1 / 3 : ℝ) := by
    have hεpow : Real.rpow ε (-((d : ℝ) + 2)) =
        Real.rpow ε (-(d : ℝ) - 2) := by congr 1; ring
    have hrpow : Real.rpow r (1 - (4 * (d : ℝ) + 2)) =
        r ^ (-(4 * (d : ℝ) + 1)) := by
      congr 1
      ring
    have hrpow2 : Real.rpow r (1 - (4 * (d : ℝ) + 2)) * r ^ (2 * d) =
        r ^ (-(2 * (d : ℝ) + 1)) := by
      rw [hrpow, ← Real.rpow_natCast r (2 * d), ← Real.rpow_add hr]
      congr 1
      push_cast
      ring
    have hm : 0 ≤ m := by dsimp [m]; exact ENNReal.toReal_nonneg
    have hcoeff₁ : 0 ≤ Real.rpow ε (-(d : ℝ) - 2) *
        r ^ (-(4 * (d : ℝ) + 1)) * H * Real.sqrt θ := by
      exact mul_nonneg (mul_nonneg (mul_nonneg
        (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg hr.le _))
        (le_trans (by norm_num) hHlower))
        (Real.sqrt_nonneg _)
    have hcoeff₂ : 0 ≤ Real.rpow ε (-(d : ℝ) - 2) *
        r ^ (-(2 * (d : ℝ) + 1)) * Real.sqrt m := by
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hε.le _)
        (Real.rpow_nonneg hr.le _)) (Real.sqrt_nonneg _)
    have hcoeff₃ : 0 ≤ Real.rpow ε (1 / 3 : ℝ) :=
      Real.rpow_nonneg hε.le _
    have hbound₁ : Cpoincare * Cgrad *
        (Real.rpow ε (-(d : ℝ) - 2) *
          r ^ (-(4 * (d : ℝ) + 1)) * H * Real.sqrt θ) ≤
        Cprofile * (Real.rpow ε (-(d : ℝ) - 2) *
          r ^ (-(4 * (d : ℝ) + 1)) * H * Real.sqrt θ) :=
      mul_le_mul_of_nonneg_right hCproduct_le hcoeff₁
    have hbound₂ : Cpoincare * Cgrad *
        (Real.rpow ε (-(d : ℝ) - 2) *
          r ^ (-(2 * (d : ℝ) + 1)) * Real.sqrt m) ≤
        Cprofile * (Real.rpow ε (-(d : ℝ) - 2) *
          r ^ (-(2 * (d : ℝ) + 1)) * Real.sqrt m) :=
      mul_le_mul_of_nonneg_right hCproduct_le hcoeff₂
    have hbound₃ : Cpoincare * Real.rpow ε (1 / 3 : ℝ) ≤
        Cprofile * Real.rpow ε (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right hCpoincare_le hcoeff₃
    have hgeom : r ^ (-(4 * (d : ℝ) + 1)) * r ^ (2 * d) =
        r ^ (-(2 * (d : ℝ) + 1)) := by
      calc
        r ^ (-(4 * (d : ℝ) + 1)) * r ^ (2 * d) =
            Real.rpow r (1 - (4 * (d : ℝ) + 2)) * r ^ (2 * d) := by
              rw [← hrpow]
        _ = r ^ (-(2 * (d : ℝ) + 1)) := hrpow2
    have hcoeffCombined :
        Cpoincare * Real.rpow ε (-(d : ℝ) - 2) *
            r ^ (-(4 * (d : ℝ) + 1)) *
            (Cgrad * H * Real.sqrt θ) +
          Cpoincare * Real.rpow ε (-(d : ℝ) - 2) *
            r ^ (-(4 * (d : ℝ) + 1)) *
            (Cgrad * r ^ (2 * d) * Real.sqrt m) +
          Cpoincare * Real.rpow ε (1 / 3 : ℝ) ≤
        Cprofile * Real.rpow ε (-(d : ℝ) - 2) *
            r ^ (-(4 * (d : ℝ) + 1)) * H * Real.sqrt θ +
          Cprofile * Real.rpow ε (-(d : ℝ) - 2) *
            r ^ (-(2 * (d : ℝ) + 1)) * Real.sqrt m +
          Cprofile * Real.rpow ε (1 / 3 : ℝ) := by
      have hsecond : Cpoincare * Real.rpow ε (-(d : ℝ) - 2) *
          r ^ (-(4 * (d : ℝ) + 1)) *
          (Cgrad * r ^ (2 * d) * Real.sqrt m) =
          Cpoincare * Cgrad *
            (Real.rpow ε (-(d : ℝ) - 2) *
              r ^ (-(2 * (d : ℝ) + 1)) * Real.sqrt m) := by
        calc
          _ = Cpoincare * Cgrad *
              (Real.rpow ε (-(d : ℝ) - 2) *
                (r ^ (-(4 * (d : ℝ) + 1)) * r ^ (2 * d)) *
                Real.sqrt m) := by ring
          _ = _ := by rw [hgeom]
      have hdecomp :
          Cpoincare * Real.rpow ε (-(d : ℝ) - 2) *
              r ^ (-(4 * (d : ℝ) + 1)) *
              (Cgrad * H * Real.sqrt θ) +
            Cpoincare * Real.rpow ε (-(d : ℝ) - 2) *
              r ^ (-(4 * (d : ℝ) + 1)) *
              (Cgrad * r ^ (2 * d) * Real.sqrt m) +
            Cpoincare * Real.rpow ε (1 / 3 : ℝ) =
          Cpoincare * Cgrad *
              (Real.rpow ε (-(d : ℝ) - 2) *
                r ^ (-(4 * (d : ℝ) + 1)) * H * Real.sqrt θ) +
            Cpoincare * Cgrad *
              (Real.rpow ε (-(d : ℝ) - 2) *
                r ^ (-(2 * (d : ℝ) + 1)) * Real.sqrt m) +
            Cpoincare * Real.rpow ε (1 / 3 : ℝ) := by
        rw [hsecond]
        ring
      calc
        _ = _ := hdecomp
        _ ≤ Cprofile * (Real.rpow ε (-(d : ℝ) - 2) *
              r ^ (-(4 * (d : ℝ) + 1)) * H * Real.sqrt θ) +
            Cprofile * (Real.rpow ε (-(d : ℝ) - 2) *
              r ^ (-(2 * (d : ℝ) + 1)) * Real.sqrt m) +
            Cprofile * Real.rpow ε (1 / 3 : ℝ) := by
              exact add_le_add (add_le_add hbound₁ hbound₂) hbound₃
        _ = _ := by ring
    have hFactor' : 0 ≤ Cpoincare * Real.rpow ε (-(d : ℝ) - 2) *
        r ^ (-(4 * (d : ℝ) + 1)) :=
      mul_nonneg (mul_nonneg hCpoincare.le (Real.rpow_nonneg hε.le _))
        (Real.rpow_nonneg hr.le _)
    have hPoincareBound' :
        (∫ z in Qr, max (gPos z -
          ((∫ w in Qpast, gPos w ∂volume) / (volume Qpast).toReal)) 0
          ∂volume) / (volume Qr).toReal ≤
        Cpoincare * Real.rpow ε (-((d : ℝ) + 2)) *
          Real.rpow r (1 - (4 * (d : ℝ) + 2)) *
            (∫ z in Q₅r, ‖Gpos z‖ ∂volume) +
          Cpoincare * Real.rpow ε (1 / 3 : ℝ) := by
      simpa [Qr, Qpast, Q₅r] using hPoincareBound
    calc
      (∫ z in Qr, max (gPos z -
          ((∫ w in Qpast, gPos w ∂volume) / (volume Qpast).toReal)) 0
          ∂volume) / (volume Qr).toReal ≤
        Cpoincare * Real.rpow ε (-((d : ℝ) + 2)) *
          Real.rpow r (1 - (4 * (d : ℝ) + 2)) *
            (∫ z in Q₅r, ‖Gpos z‖ ∂volume) +
          Cpoincare * Real.rpow ε (1 / 3 : ℝ) := hPoincareBound'
      _ ≤ Cpoincare * Real.rpow ε (-(d : ℝ) - 2) *
            r ^ (-(4 * (d : ℝ) + 1)) *
            (Cgrad * r ^ (2 * d) * Real.sqrt m +
              Cgrad * H * Real.sqrt θ) +
          Cpoincare * Real.rpow ε (1 / 3 : ℝ) := by
        rw [hεpow, hrpow]
        exact add_le_add
          (mul_le_mul_of_nonneg_left hgradIntegral hFactor') le_rfl
      _ ≤ Cprofile * Real.rpow ε (-(d : ℝ) - 2) *
            r ^ (-(4 * (d : ℝ) + 1)) * H * Real.sqrt θ +
          Cprofile * Real.rpow ε (-(d : ℝ) - 2) *
            r ^ (-(2 * (d : ℝ) + 1)) * Real.sqrt m +
          Cprofile * Real.rpow ε (1 / 3 : ℝ) := by
        calc
          _ = Cpoincare * Real.rpow ε (-(d : ℝ) - 2) *
                r ^ (-(4 * (d : ℝ) + 1)) *
                (Cgrad * H * Real.sqrt θ) +
              Cpoincare * Real.rpow ε (-(d : ℝ) - 2) *
                r ^ (-(4 * (d : ℝ) + 1)) *
                (Cgrad * r ^ (2 * d) * Real.sqrt m) +
              Cpoincare * Real.rpow ε (1 / 3 : ℝ) := by
                ring
          _ ≤ _ := hcoeffCombined
  have hFluctuation :
      δ₁ * δ₂ / 2 ≤ δ₂ * θ +
        Cprofile * Real.rpow ε (-(d : ℝ) - 2) *
          r ^ (-(4 * (d : ℝ) + 1)) * H * Real.sqrt θ +
        Cprofile * Real.rpow ε (-(d : ℝ) - 2) *
          r ^ (-(2 * (d : ℝ) + 1)) * Real.sqrt m +
        Cprofile * Real.rpow ε (1 / 3 : ℝ) := by
    linarith [hLowerDev, hPoincareProfile]
  have hprofileConclusion := hProfileImp θ m hθ hθbound (by
    dsimp [m]
    exact ENNReal.toReal_nonneg) hFluctuation
  have hEmidSubset : Emid ⊆ Qhalf := inter_subset_right
  have hQhalfFinite : volume Qhalf < ⊤ := by
    have h := ivlCylinderVolumeBounds (d := d) (1 / 2) (by norm_num)
      (0, GKEK.Phase.mk 0 0)
    exact h.2.2
  have hEmidFinite : volume Emid < ⊤ :=
    (measure_mono hEmidSubset).trans_lt hQhalfFinite
  have hproductFinite : ENNReal.ofReal
      (cν * (δ₁ * δ₂) ^ (6 * d + 14) * r ^ (4 * d + 2)) *
      volume Qhalf < ⊤ := by
    exact ENNReal.mul_lt_top (ENNReal.ofReal_lt_top) hQhalfFinite
  apply (ENNReal.toReal_le_toReal hproductFinite.ne hEmidFinite.ne).mp
  simpa [m, Emid, Qhalf, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (le_of_lt hνPos)] using hprofileConclusion

end GKEK.Internal.Regularity
