/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrPropEECoerciveLimit.EnergyCoercivePointwise
public import GeometricKineticEK.Helper.Regularity.KrPropEECoerciveLimit.EnergyCutoffRhsIntegrable

/-! # Integration of the absorbed coercive energy inequality -/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace GKEK.Internal.Regularity

private theorem energyCoerciveOnTestDomainCoefficientOpNormBound {d : ℕ} {lam Λ : ℝ}
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ)
    (T : GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (hsym : ∀ x y, inner ℝ (T x) y = inner ℝ x (T y))
    (hquad : ∀ x, lam * ‖x‖ ^ 2 ≤ inner ℝ (T x) x ∧
      inner ℝ (T x) x ≤ Λ * ‖x‖ ^ 2) : ‖T‖ ≤ Λ := by
  have hSym : (T : GKEK.Pos d →ₗ[ℝ] GKEK.Pos d).IsSymmetric := hsym
  rw [T.norm_eq_iSup_rayleighQuotient hSym]
  refine ciSup_le fun x => ?_
  by_cases hx : x = 0
  · simpa [hx] using hΛ
  have hxnorm : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hq : T.rayleighQuotient x = inner ℝ (T x) x / ‖x‖ ^ 2 := by
    simp [ContinuousLinearMap.rayleighQuotient,
      ContinuousLinearMap.reApplyInnerSelf_apply]
  rw [hq]
  apply abs_le.mpr
  constructor
  · have hnonneg : 0 ≤ inner ℝ (T x) x / ‖x‖ ^ 2 :=
      div_nonneg (by nlinarith [(hquad x).1]) (le_of_lt hxnorm)
    nlinarith [hnonneg]
  · exact (div_le_iff₀ hxnorm).2 (hquad x).2

/-- The coercive limit step in the proof of the kinetic energy estimate. The pointwise coercive
estimate integrates against the tested balance, using the compact cutoff to make every pairing
integrable. -/
theorem energy_coercive_on_test_domain {d : ℕ} {μ : Measure (ℝ × GKEK.Phase d)}
    {lam Λ C : ℝ}
    {A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d}
    {B g : ℝ × GKEK.Phase d → GKEK.Pos d}
    {S f χ : ℝ × GKEK.Phase d → ℝ} {η : ℝ → ℝ}
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hC : 1 ≤ C)
    (hCΛ : 4 * Λ ^ 2 / lam ≤ C)
    (hcoef : ∀ᵐ z ∂μ,
      (∀ x y, inner ℝ (A z x) y = inner ℝ x (A z y)) ∧
        (∀ x, lam * ‖x‖ ^ 2 ≤ inner ℝ (A z x) x ∧
          inner ℝ (A z x) x ≤ Λ * ‖x‖ ^ 2) ∧ ‖B z‖ ≤ Λ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hS : MemLp S 2 μ)
    (hflux : MemLp (fun z => A z (g z)) 2 μ)
    (hlower : MemLp (fun z => inner ℝ (B z) (g z) + S z) 2 μ)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hη : ContDiff ℝ ∞ η) (hχpos : ∀ z, 0 ≤ χ z)
    (hηrange : ∀ t, 0 ≤ η t ∧ η t ≤ 1)
    (hfpos : ∀ᵐ z ∂μ, 0 ≤ f z) :
    let ψ : ℝ × GKEK.Phase d → ℝ := fun z => η z.1 * χ z
    (∀ z, GKEK.gradP ψ z = η z.1 • GKEK.gradP χ z) →
    (∀ z, GKEK.kineticTransport (fun w => ψ w ^ 2) z ≤
      |GKEK.kineticTransport (fun w => χ w ^ 2) z|) →
    ((-1 / 2 : ℝ) *
        (∫ z, f z ^ 2 * GKEK.kineticTransport (fun w => ψ w ^ 2) z ∂μ) ≤
      -(∫ z, ψ z ^ 2 * inner ℝ (A z (g z)) (g z) ∂μ) -
        2 * (∫ z, ψ z * f z * inner ℝ (A z (g z)) (GKEK.gradP ψ z) ∂μ) +
        ∫ z, ψ z ^ 2 * f z * (inner ℝ (B z) (g z) + S z) ∂μ) →
    (lam / 2) * (∫ z, ψ z ^ 2 * ‖g z‖ ^ 2 ∂μ) ≤
      C * (∫ z, f z ^ 2 *
        (|GKEK.kineticTransport (fun w => χ w ^ 2) z| +
          ‖GKEK.gradP χ z‖ ^ 2 + χ z ^ 2) ∂μ) +
        ∫ z, χ z ^ 2 * f z * |S z| ∂μ := by
  dsimp only
  intro hgrad htransport hbalance
  let ψ : ℝ × GKEK.Phase d → ℝ := fun z => η z.1 * χ z
  let W : ℝ × GKEK.Phase d → ℝ := fun z => ψ z ^ 2 * ‖g z‖ ^ 2
  let T : ℝ × GKEK.Phase d → ℝ := fun z =>
    f z ^ 2 * GKEK.kineticTransport (fun w => ψ w ^ 2) z
  let X : ℝ × GKEK.Phase d → ℝ := fun z =>
    ψ z * f z * inner ℝ (A z (g z)) (GKEK.gradP ψ z)
  let L : ℝ × GKEK.Phase d → ℝ := fun z =>
    ψ z ^ 2 * f z * (inner ℝ (B z) (g z) + S z)
  let E : ℝ × GKEK.Phase d → ℝ := fun z =>
    ψ z ^ 2 * inner ℝ (A z (g z)) (g z)
  let Q : ℝ × GKEK.Phase d → ℝ := fun z =>
    f z ^ 2 * (|GKEK.kineticTransport (fun w => χ w ^ 2) z| +
      ‖GKEK.gradP χ z‖ ^ 2 + χ z ^ 2)
  let V : ℝ × GKEK.Phase d → ℝ := fun z => χ z ^ 2 * f z * |S z|
  have htime : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => η z.1) :=
    hη.comp contDiff_fst
  have hψ : ContDiff ℝ ∞ ψ := by
    dsimp [ψ]
    exact htime.mul hχ
  have hψc : HasCompactSupport ψ := by
    dsimp [ψ]
    exact hχc.mul_left
  obtain ⟨hψtop, hψgradtop, hψtransporttop⟩ := energy_cutoff_memLp_top hψ hψc
  have hψsqtop : MemLp (fun z => ψ z ^ 2) ⊤ μ := by
    convert hψtop.mul hψtop using 1
    · ext z
      simp only [Pi.mul_apply]
      rw [pow_two]
    · exact ENNReal.HolderTriple.instInfty ⊤
  have hpointwise : ∀ᵐ z ∂μ,
      (lam / 2) * W z +
        ((1 / 2 : ℝ) * T z - 2 * X z + L z) ≤
      E z + C * Q z + V z := by
    filter_upwards [hcoef, hfpos] with z hz hfz
    have hAop : ‖A z‖ ≤ Λ :=
      energyCoerciveOnTestDomainCoefficientOpNormBound hlam hΛ (A z) hz.1 hz.2.1
    have hlocal := energy_coercive_pointwise
      (d := d) (lam := lam) (Λ := Λ) (C := C)
      (a := η z.1) (c := χ z) (u := f z) (s := S z)
      (Tψ := GKEK.kineticTransport (fun w => ψ w ^ 2) z)
      (Tχ := GKEK.kineticTransport (fun w => χ w ^ 2) z)
      (A := A z) (B := B z) (g := g z) (D := GKEK.gradP χ z)
      hlam hΛ hC hCΛ
      ⟨(hηrange z.1).1, (hηrange z.1).2⟩ (hχpos z) hfz
      hAop (hz.2.2) (hz.2.1 (g z)).1 (htransport z)
    have hgradz : GKEK.gradP ψ z = η z.1 • GKEK.gradP χ z := hgrad z
    simpa [W, T, X, L, E, Q, V, ψ, hgradz, mul_assoc] using hlocal
  have hgsq : Integrable (fun z => ‖g z‖ ^ 2) μ := by
    convert hg.norm.integrable_mul hg.norm using 1
    ext z
    simp only [Pi.mul_apply]
    rw [pow_two]
  have hW : Integrable W μ := by
    have hmul := hgsq.mul_of_top_right hψsqtop
    convert hmul using 1
  have hfSq : Integrable (fun z => f z ^ 2) μ := by
    convert hf.integrable_mul hf using 1
    ext z
    simp only [Pi.mul_apply]
    rw [pow_two]
  have hT : Integrable T μ := by
    exact (hfSq.mul_of_top_right hψtransporttop).congr
      (Filter.Eventually.of_forall fun z => by simp [T, mul_comm])
  have henergyLp : MemLp (fun z => inner ℝ (A z (g z)) (g z)) 1 μ := by
    apply MemLp.of_bilin (inner ℝ) 1 hflux hg continuous_inner
    filter_upwards with z
    simpa using nnNorm_inner_le_nnNorm (A z (g z)) (g z)
  have henergy : Integrable (fun z => inner ℝ (A z (g z)) (g z)) μ :=
    memLp_one_iff_integrable.1 henergyLp
  have hE : Integrable E μ := by
    have hmul := henergy.mul_of_top_right hψsqtop
    convert hmul using 1
  have hcrossLp : MemLp
      (fun z => inner ℝ (A z (g z)) (GKEK.gradP ψ z)) 2 μ := by
    apply MemLp.of_bilin (inner ℝ) 2 hflux hψgradtop continuous_inner
    filter_upwards with z
    calc
      ‖inner ℝ (A z (g z)) (GKEK.gradP ψ z)‖₊ ≤
          ‖A z (g z)‖₊ * ‖GKEK.gradP ψ z‖₊ :=
        nnNorm_inner_le_nnNorm (A z (g z)) (GKEK.gradP ψ z)
      _ ≤ 2 * ‖A z (g z)‖₊ * ‖GKEK.gradP ψ z‖₊ := by
        calc
          ‖A z (g z)‖₊ * ‖GKEK.gradP ψ z‖₊ =
              1 * (‖A z (g z)‖₊ * ‖GKEK.gradP ψ z‖₊) := by simp
          _ ≤ 2 * (‖A z (g z)‖₊ * ‖GKEK.gradP ψ z‖₊) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = 2 * ‖A z (g z)‖₊ * ‖GKEK.gradP ψ z‖₊ := by simp [mul_assoc]
  have hcross : Integrable
      (fun z => f z * inner ℝ (A z (g z)) (GKEK.gradP ψ z)) μ :=
    hf.integrable_mul hcrossLp
  have hX : Integrable X μ := by
    have hmul := hcross.mul_of_top_left hψtop
    convert hmul using 1
    ext z
    simp only [X, Pi.mul_apply]
    ring
  have hlowerLp : MemLp (fun z => inner ℝ (B z) (g z) + S z) 2 μ := hlower
  have hlowerPair : Integrable
      (fun z => f z * (inner ℝ (B z) (g z) + S z)) μ := hf.integrable_mul hlowerLp
  have hL : Integrable L μ := by
    have hmul := hlowerPair.mul_of_top_left hψsqtop
    convert hmul using 1
    ext z
    simp only [L, Pi.mul_apply]
    ring
  obtain ⟨hQ, hV⟩ := energy_cutoff_rhs_integrable hχ hχc hf hS
  have hleftInt : Integrable
      (fun z => (lam / 2) * W z + ((1 / 2 : ℝ) * T z - 2 * X z + L z)) μ := by
    have hsum : Integrable
        (fun z => (lam / 2) * W z + ((1 / 2 : ℝ) * T z + ((-2 : ℝ) * X z + L z))) μ :=
      (hW.const_mul (lam / 2)).add
        ((hT.const_mul (1 / 2 : ℝ)).add ((hX.const_mul (-2)).add hL))
    convert hsum using 1
    · ext z
      ring
  have hrightInt : Integrable (fun z => E z + C * Q z + V z) μ := by
    have hsum : Integrable (fun z => E z + (C * Q z + V z)) μ :=
      hE.add ((hQ.const_mul C).add hV)
    convert hsum using 1
    · ext z
      ring
  have hmono := integral_mono_ae hleftInt hrightInt hpointwise
  have hmonoExpanded :
      (lam / 2) * (∫ z, W z ∂μ) +
        ((1 / 2 : ℝ) * (∫ z, T z ∂μ) - 2 * (∫ z, X z ∂μ) +
          ∫ z, L z ∂μ) ≤
      (∫ z, E z ∂μ) + C * (∫ z, Q z ∂μ) + ∫ z, V z ∂μ := by
    have hleftEq :
        (∫ z, (lam / 2) * W z + ((1 / 2 : ℝ) * T z - 2 * X z + L z) ∂μ) =
          (lam / 2) * (∫ z, W z ∂μ) +
            ((1 / 2 : ℝ) * (∫ z, T z ∂μ) - 2 * (∫ z, X z ∂μ) +
              ∫ z, L z ∂μ) := by
      have hinner :
          (∫ z, (1 / 2 : ℝ) * T z - 2 * X z + L z ∂μ) =
            (1 / 2 : ℝ) * (∫ z, T z ∂μ) - 2 * (∫ z, X z ∂μ) +
              ∫ z, L z ∂μ := by
        calc
          (∫ z, (1 / 2 : ℝ) * T z - 2 * X z + L z ∂μ) =
              ∫ z, (1 / 2 : ℝ) * T z + ((-2 : ℝ) * X z + L z) ∂μ := by
                congr 1
                funext z
                ring
          _ = (∫ z, (1 / 2 : ℝ) * T z ∂μ) +
              ∫ z, ((-2 : ℝ) * X z + L z) ∂μ :=
                integral_add (hT.const_mul (1 / 2 : ℝ))
                  ((hX.const_mul (-2)).add hL)
          _ = (1 / 2 : ℝ) * (∫ z, T z ∂μ) - 2 * (∫ z, X z ∂μ) +
              ∫ z, L z ∂μ := by
                rw [integral_const_mul, integral_add (hX.const_mul (-2)) hL,
                  integral_const_mul]
                ring
      calc
        _ = (∫ z, (lam / 2) * W z ∂μ) +
            (∫ z, (1 / 2 : ℝ) * T z - 2 * X z + L z ∂μ) :=
              integral_add (hW.const_mul (lam / 2))
                (by
                  have hsum : Integrable
                      (fun z => (1 / 2 : ℝ) * T z + ((-2 : ℝ) * X z + L z)) μ :=
                    (hT.const_mul (1 / 2 : ℝ)).add ((hX.const_mul (-2)).add hL)
                  convert hsum using 1
                  · ext z
                    ring)
        _ = _ := by rw [integral_const_mul, hinner]
    have hrightEq :
        (∫ z, E z + C * Q z + V z ∂μ) =
          (∫ z, E z ∂μ) + C * (∫ z, Q z ∂μ) + ∫ z, V z ∂μ := by
      calc
        _ = ∫ z, E z + (C * Q z + V z) ∂μ := by
          congr 1
          ext z
          ring
        _ = (∫ z, E z ∂μ) + (∫ z, (C * Q z + V z) ∂μ) :=
          integral_add hE ((hQ.const_mul C).add hV)
        _ = (∫ z, E z ∂μ) +
            ((C * (∫ z, Q z ∂μ)) + ∫ z, V z ∂μ) := by
          rw [integral_add (hQ.const_mul C) hV, integral_const_mul]
        _ = _ := by ring
    rw [hleftEq, hrightEq] at hmono
    exact hmono
  have hbalance :
      (-1 / 2 : ℝ) * (∫ z, T z ∂μ) ≤
        -(∫ z, E z ∂μ) - 2 * (∫ z, X z ∂μ) + ∫ z, L z ∂μ := by
    simpa [W, T, X, L, E] using hbalance
  have hresult :
      (lam / 2) * (∫ z, W z ∂μ) ≤ C * (∫ z, Q z ∂μ) + ∫ z, V z ∂μ := by
    linarith
  simpa [W, Q, V, ψ] using hresult

end GKEK.Internal.Regularity
