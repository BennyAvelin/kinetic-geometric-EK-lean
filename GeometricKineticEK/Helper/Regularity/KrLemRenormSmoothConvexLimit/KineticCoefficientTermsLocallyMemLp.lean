/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.Defs

/-! # Local integrability of the coefficient terms in the renormalization limit -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace GKEK.Internal.Regularity

private theorem renormCoefficientOpNormBound {d : ℕ} {lam Λ : ℝ}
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

private theorem renormFluxLocallyMemLp {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (lam Λ : ℝ)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S : ℝ × GKEK.Phase d → ℝ)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (g : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hg : GKEK.LocallyMemLpOn volume U g) :
    GKEK.LocallyMemLpOn volume U (fun z => A z (g z)) := by
  rcases hcoef with ⟨hlam, hlamΛ, hAmeas, _hBmeas, _hSmeas, hcoeffAE, _hSbound⟩
  have hΛ0 : 0 ≤ Λ := (le_of_lt hlam).trans hlamΛ
  have hbound : ∀ᵐ z ∂volume, ‖A z‖ ≤ Λ := by
    filter_upwards [hcoeffAE] with z hz
    exact renormCoefficientOpNormBound hlam hΛ0 (A z) hz.1
      (fun x => hz.2.1 x)
  intro K hK hKU
  have hgK : MemLp g 2 (volume.restrict K) := hg K hK hKU
  have hboundK : ∀ᵐ z ∂(volume.restrict K), ‖A z‖ ≤ Λ :=
    (ae_restrict_iff' hK.measurableSet).2 (hbound.mono fun z hz _ => hz)
  have hAMem : MemLp A ⊤ (volume.restrict K) :=
    memLp_top_of_bound hAmeas.aestronglyMeasurable Λ hboundK
  have hmeas : AEStronglyMeasurable (fun z => A z (g z)) (volume.restrict K) := by
    exact (ContinuousLinearMap.apply ℝ (GKEK.Pos d)).flip.aestronglyMeasurable_comp₂
      hAMem.aestronglyMeasurable hgK.aestronglyMeasurable
  have hnorm : MemLp (fun z => ‖A z‖ * ‖g z‖) 2 (volume.restrict K) :=
    hAMem.norm.mul hgK.norm
  apply hnorm.of_le hmeas
  filter_upwards with z
  simpa only [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using
    ContinuousLinearMap.le_opNorm (A z) (g z)

set_option linter.style.haveILetI false in
private theorem renormLowerLocallyMemLp {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (lam Λ : ℝ)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S : ℝ × GKEK.Phase d → ℝ)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (g : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hg : GKEK.LocallyMemLpOn volume U g) :
    GKEK.LocallyMemLpOn volume U (fun z => inner ℝ (B z) (g z) + S z) := by
  rcases hcoef with ⟨hlam, hlamΛ, _hAmeas, hBmeas, _hSmeas, hcoeffAE, hSbound⟩
  have hΛ0 : 0 ≤ Λ := (le_of_lt hlam).trans hlamΛ
  have hBbound : ∀ᵐ z ∂volume, ‖B z‖ ≤ Λ := by
    filter_upwards [hcoeffAE] with z hz
    exact hz.2.2
  have hSlp : GKEK.LocallyMemLpOn volume U S := by
    have hSvol : MemLp S ⊤ volume := by
      change MemLp S ⊤ (volume.restrict Set.univ) at hSbound
      simpa using hSbound
    intro K hK hKU
    have hSK : MemLp S ⊤ (volume.restrict K) :=
      hSvol.mono_measure Measure.restrict_le_self
    have hKfinite : volume K < (∞ : ℝ≥0∞) := hK.measure_lt_top
    letI instRenormLowerFiniteMeasureOnCompact :
        IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hKfinite⟩
    exact hSK.mono_exponent (by norm_num)
  intro K hK hKU
  have hgK : MemLp g 2 (volume.restrict K) := hg K hK hKU
  have hBboundK : ∀ᵐ z ∂(volume.restrict K), ‖B z‖ ≤ Λ :=
    (ae_restrict_iff' hK.measurableSet).2 (hBbound.mono fun z hz _ => hz)
  have hBMem : MemLp B ⊤ (volume.restrict K) :=
    memLp_top_of_bound hBmeas.aestronglyMeasurable Λ hBboundK
  have hBG : MemLp (fun z => inner ℝ (B z) (g z)) 2 (volume.restrict K) := by
    apply MemLp.of_bilin (inner ℝ) 1 hBMem hgK continuous_inner
    filter_upwards with z
    simpa using nnNorm_inner_le_nnNorm (B z) (g z)
  exact hBG.add (hSlp K hK hKU)

/-- The smooth convex limit step in the proof of the renormalization lemma (using the coefficient
bounds): the flux and lower-order terms formed from a locally `L²` momentum gradient are locally
`L²`. -/
theorem kinetic_coefficient_terms_locally_memLp {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)} {lam Λ : ℝ}
    {A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d}
    {B g : ℝ × GKEK.Phase d → GKEK.Pos d}
    {S : ℝ × GKEK.Phase d → ℝ}
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (hg : GKEK.LocallyMemLpOn volume U g) :
    GKEK.LocallyMemLpOn volume U (fun z => A z (g z)) ∧
      GKEK.LocallyMemLpOn volume U (fun z => inner ℝ (B z) (g z) + S z) := by
  exact ⟨renormFluxLocallyMemLp U lam Λ A B S hcoef g hg,
    renormLowerLocallyMemLp U lam Λ A B S hcoef g hg⟩

end GKEK.Internal.Regularity
