/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Examples.Defect.LemEkDefectPowersPowerEstimate
public import GeometricKineticEK.Helper.Examples.Defect.LemEkDefectPowersPowerScale
public import GeometricKineticEK.Helper.Examples.Defect.LemEkDefectPowersGibbsDomain
public import GeometricKineticEK.Helper.Examples.Std.StdRealPowerLogLimits

/-!
# Little-o estimate for the power bound on the defect integral
-/

@[expose] public noncomputable section

namespace GKEK.Internal.Examples.Defect

open Filter Topology MeasureTheory Asymptotics

/-- The power estimate little o step in the proof of Lemma (lem:ek-defect-powers). Substituting
`δ = ε^σ` in the power estimate makes its exponential factor bounded and every summand vanish. -/
theorem power_estimate_little_o {d : ℕ} (U : Pos d → ℝ) (z : Phase d)
    (P : Chart (2 * d - 1) ≃L[ℝ] Phase d) (Hs rs r₀ : ℝ)
    (I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (ω : ℝ → ℝ) (hprof : GKEK.DiffProfiles U z P Hs rs I r₀ g G ω)
    (ℓ c h : ℝ) (hℓ : 1 ≤ ℓ) (hc : 0 < c) (hh : 0 < h)
    (hhI : Set.Icc (-h) h ⊆ I.1)
    (hgpow : ∀ s, |s| ≤ h → c * |s| ^ ℓ ≤ g s)
    (C θ κ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hκ : 1 < κ)
    (J : ℕ) (r ν : Fin J → ℝ) (hr : ∀ j, 0 ≤ r j) (hν : ∀ j, 0 ≤ ν j)
    (hR : let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y =>
      GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
      ; ∀ᵐ p ∂(volume.restrict (I.1 ×ˢ I.2)),
        -θ * G p.2 - C * g p.1 ^ κ ≤ R p.1 p.2 ∧
          |deriv (fun s => R s p.2) p.1| ≤ C * ∑ j, |p.1| ^ r j * G p.2 ^ ν j)
    (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hσκ : 1 < σ * κ)
    (hσj : ∀ j, 1 < σ * (r j + 1) / ℓ + ν j) :
    let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y =>
      GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
    (fun ε : ℝ =>
      ∫ p in ({s | g s < 2 * ε ^ σ} ×ˢ I.2),
        Real.exp (-(G p.2 + R p.1 p.2) / ε) *
          |deriv (fun s => R s p.2) p.1|) =o[𝓝[>] 0]
      (fun ε => ε * ∫ y in I.2, Real.exp (-G y / ε)) := by
  dsimp only
  let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y =>
    GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
  have hpower := power_estimate U z P Hs rs r₀ I g G ω hprof
    ℓ c h hℓ hc hh hhI hgpow C θ κ hθ0 hθ1 hκ J r ν hr hν hR
  dsimp only [R] at hpower
  rcases hpower with
    ⟨C₁, C₂, δ₀, _hC₁, _hC₂, hδ₀, _hδrange, hpower⟩
  rcases power_scale σ hσ0 hσ1 with ⟨hσpos, _, hδtend, _⟩
  rcases gibbs_domain U z P Hs rs r₀ I g G ω hprof with
    ⟨_, _, _, _, _, _, _, _, _, _, hGibbs⟩
  let Z : ℝ → ℝ := fun ε => ∫ y in I.2, Real.exp (-G y / ε)
  let D : ℝ → ℝ := fun ε =>
    ∫ p in ({s | g s < 2 * ε ^ σ} ×ˢ I.2),
      Real.exp (-(G p.2 + R p.1 p.2) / ε) *
        |deriv (fun s => R s p.2) p.1|
  let B : ℝ → ℝ := fun ε =>
    C₁ * Real.exp (C₂ * (ε ^ σ) ^ κ / ε) *
      ∑ j, (ε ^ σ) ^ ((r j + 1) / ℓ) * ε ^ (ν j - 1)
  have hZpos (ε : ℝ) (hε : 0 < ε) : 0 < Z ε := by
    dsimp [Z]
    exact (hGibbs ε hε).1
  have hExpPos : 0 < σ * κ - 1 := by linarith only [hσκ]
  have hargEq (ε : ℝ) (hε : 0 < ε) :
      C₂ * (ε ^ σ) ^ κ / ε = C₂ * ε ^ (σ * κ - 1) := by
    calc
      _ = C₂ * (ε ^ (σ * κ) / ε) := by
        rw [← Real.rpow_mul hε.le]
        ring
      _ = C₂ * ε ^ (σ * κ - 1) := by
        congr 1
        symm
        rw [Real.rpow_sub hε (σ * κ) 1, Real.rpow_one]
  have hargTend : Tendsto (fun ε : ℝ => C₂ * Real.rpow ε (σ * κ - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (GKEK.Internal.Examples.Std.realPowerLogLimits hExpPos).1
  have hexpTend : Tendsto (fun ε : ℝ => Real.exp (C₂ * (ε ^ σ) ^ κ / ε))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hcont : Tendsto
        (fun ε : ℝ => Real.exp (C₂ * Real.rpow ε (σ * κ - 1)))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa only [← Real.exp_eq_exp_ℝ, Real.exp_zero] using hargTend.exp
    apply (tendsto_congr' ?_).mpr hcont
    filter_upwards [self_mem_nhdsWithin] with ε hεmem
    have hε : 0 < ε := by simpa using hεmem
    exact congrArg Real.exp (hargEq ε hε)
  have htermTend (j : Fin J) :
      Tendsto
        (fun ε : ℝ => (ε ^ σ) ^ ((r j + 1) / ℓ) * ε ^ (ν j - 1))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hthreshold : 1 < σ * ((r j + 1) / ℓ) + ν j := by
      calc
        1 < σ * (r j + 1) / ℓ + ν j := hσj j
        _ = σ * ((r j + 1) / ℓ) + ν j := by ring
    let a : ℝ := σ * ((r j + 1) / ℓ) + ν j - 1
    have ha : 0 < a := by dsimp [a]; linarith only [hthreshold]
    have hlim := (GKEK.Internal.Examples.Std.realPowerLogLimits ha).1
    have hEq : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        (ε ^ σ) ^ ((r j + 1) / ℓ) * ε ^ (ν j - 1) = ε ^ a := by
      filter_upwards [self_mem_nhdsWithin] with ε hεmem
      have hε : 0 < ε := by simpa using hεmem
      calc
        _ = ε ^ (σ * ((r j + 1) / ℓ)) * ε ^ (ν j - 1) := by
          rw [← Real.rpow_mul hε.le]
        _ = ε ^ (σ * ((r j + 1) / ℓ) + (ν j - 1)) := by
          rw [← Real.rpow_add hε]
        _ = ε ^ a := by congr 1; dsimp [a]; ring
    exact (tendsto_congr' hEq).mpr hlim
  have hsumTend : Tendsto
      (fun ε : ℝ => ∑ j : Fin J,
        (ε ^ σ) ^ ((r j + 1) / ℓ) * ε ^ (ν j - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin J))
      (fun j _ => htermTend j)
  have hBTend : Tendsto B (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    dsimp only [B]
    have hconst : Tendsto (fun _ : ℝ => C₁) (𝓝[>] (0 : ℝ)) (𝓝 C₁) :=
      tendsto_const_nhds
    have hcoef : Tendsto
        (fun ε : ℝ => C₁ * Real.exp (C₂ * (ε ^ σ) ^ κ / ε))
        (𝓝[>] (0 : ℝ)) (𝓝 C₁) := by
      simpa only [mul_one] using hconst.mul hexpTend
    simpa only [mul_zero] using hcoef.mul hsumTend
  have hδsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ^ σ < δ₀ :=
    hδtend.eventually (Iio_mem_nhds hδ₀)
  apply Asymptotics.isLittleO_iff.mpr
  intro η hη
  have hBsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), B ε < η :=
    hBTend.eventually (Iio_mem_nhds hη)
  filter_upwards [self_mem_nhdsWithin, hδsmall, hBsmall] with ε hεmem hδ hBsmall
  have hε : 0 < ε := by simpa using hεmem
  have hδpos : 0 < ε ^ σ := hσpos ε hε
  have hratio : D ε / (ε * Z ε) ≤ B ε := by
    simpa only [D, Z, B, R] using hpower (ε ^ σ) ε hδpos hδ hε
  have hden : 0 < ε * Z ε := mul_pos hε (hZpos ε hε)
  have hDnonneg : 0 ≤ D ε := by
    dsimp only [D]
    apply integral_nonneg_of_ae
    exact ae_of_all _ fun p =>
      mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  calc
    ‖D ε‖ = D ε := by rw [Real.norm_eq_abs, abs_of_nonneg hDnonneg]
    _ ≤ B ε * (ε * Z ε) := (div_le_iff₀ hden).1 hratio
    _ ≤ η * (ε * Z ε) :=
      mul_le_mul_of_nonneg_right (le_of_lt hBsmall) hden.le
    _ = η * ‖ε * Z ε‖ := by rw [Real.norm_eq_abs, abs_of_pos hden]

end GKEK.Internal.Examples.Defect

end
