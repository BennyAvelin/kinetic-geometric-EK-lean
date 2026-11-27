/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.MomentumSobolev
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyMomentumCutoff
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyWeakMomentumLines
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyGibbsMultiplier
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Weak momentum derivative of the Gibbs-weighted product
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace GKEK.Internal.Cauchy

set_option linter.style.haveILetI false in
private theorem forceEnergyGibbsProduct_locallyIntegrableOn
    {d : ℕ} {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (D : Set (ℝ × Phase d)) (hD : IsOpen D) (f : ℝ × Phase d → β)
    (hf : GKEK.LocallyMemLpOn volume D f) : LocallyIntegrableOn f D volume := by
  rw [locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  letI instCauchyGibbsProductFiniteRestrict : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  exact (hf K hK hKD).integrable (by norm_num)

private theorem forceEnergyGibbsProduct_continuousLocallyMemLp
    {d : ℕ} {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (D : Set (ℝ × Phase d)) (f : ℝ × Phase d → β)
    (hf : ContinuousOn f D) : GKEK.LocallyMemLpOn volume D f := by
  intro K hK hKD
  exact (hf.mono hKD).memLp_restrict_of_subset_isCompact hK hK.measurableSet
    subset_rfl 2

private theorem forceEnergyGibbsProduct_continuousSmulLocallyMemLp
    {d : ℕ} {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (D : Set (ℝ × Phase d)) (c : ℝ × Phase d → ℝ) (f : ℝ × Phase d → β)
    (hc : ContinuousOn c D) (hf : GKEK.LocallyMemLpOn volume D f) :
    GKEK.LocallyMemLpOn volume D (fun z => c z • f z) := by
  intro K hK hKD
  have hcK : MemLp c ∞ (volume.restrict K) :=
    (hc.mono hKD).memLp_restrict_of_subset_isCompact hK hK.measurableSet
      subset_rfl ∞
  exact MemLp.smul hcK (hf K hK hKD)

private theorem forceEnergyGibbsProduct_coordLocallyMemLp
    {d : ℕ} (D : Set (ℝ × Phase d)) (G : ℝ × Phase d → Pos d)
    (hG : GKEK.LocallyMemLpOn volume D G) (i : Fin d) :
    GKEK.LocallyMemLpOn volume D (fun z => G z i) := by
  intro K hK hKD
  let coord : Pos d →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  have hcoord := (hG K hK hKD).continuousLinearMap_comp coord
  simpa [coord, EuclideanSpace.proj, PiLp.proj_apply] using hcoord

private theorem forceEnergyGibbsProduct_coordContinuousOn
    {d : ℕ} (D : Set (ℝ × Phase d)) (B : ℝ × Phase d → Pos d)
    (hB : ContinuousOn B D) (i : Fin d) :
    ContinuousOn (fun z => B z i) D := by
  let coord : Pos d →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  have hcoord : ContinuousOn (fun z => coord (B z)) D :=
    coord.continuous.comp_continuousOn hB
  simpa [coord, EuclideanSpace.proj, PiLp.proj_apply] using hcoord

/- The coordinatewise product-rule proof uses three factors of exponent two; the continuous
   Gibbs multipliers and their derivatives are locally in every finite exponent. -/
set_option linter.style.haveILetI false in
private theorem forceEnergyGibbsProduct_line
    {d : ℕ} (D : Set (ℝ × Phase d)) (hD : IsOpen D)
    (a : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (ha : GKEK.LocallyMemLpOn volume D a)
    (hG : GKEK.LocallyMemLpOn volume D G)
    (hlineA : ∀ i : Fin d,
      TauCeti.HasWeakLineDerivOn volume ⟨D, hD⟩ a (fun z => G z i)
        (0, Phase.mk 0 (EuclideanSpace.single i 1)))
    (m : ℝ × Phase d → ℝ) (B : ℝ × Phase d → Pos d)
    (hm : ContinuousOn m D) (hB : ContinuousOn B D)
    (hlineM : ∀ i : Fin d,
      TauCeti.HasWeakLineDerivOn volume ⟨D, hD⟩ m (fun z => B z i)
        (0, Phase.mk 0 (EuclideanSpace.single i 1))) :
    ∀ i : Fin d,
      TauCeti.HasWeakLineDerivOn volume ⟨D, hD⟩
        (fun z => a z * m z) (fun z => G z i * m z + a z * B z i)
        (0, Phase.mk 0 (EuclideanSpace.single i 1)) := by
  letI instCauchyGibbsProductLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro i
  have hGcoord : GKEK.LocallyMemLpOn volume D (fun z => G z i) :=
    forceEnergyGibbsProduct_coordLocallyMemLp D G hG i
  have hBcoord : ContinuousOn (fun z => B z i) D :=
    forceEnergyGibbsProduct_coordContinuousOn D B hB i
  have hmLp : GKEK.LocallyMemLpOn volume D m :=
    forceEnergyGibbsProduct_continuousLocallyMemLp D m hm
  have hBLp : GKEK.LocallyMemLpOn volume D (fun z => B z i) :=
    forceEnergyGibbsProduct_continuousLocallyMemLp D (fun z => B z i) hBcoord
  simpa only [ContinuousLinearMap.mul_apply'] using
    (hlineA i).bilin_of_memLp (ContinuousLinearMap.mul ℝ ℝ)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      (by rw [ENNReal.inv_two_add_inv_two])
      (by rw [ENNReal.inv_two_add_inv_two])
      (by rw [ENNReal.inv_two_add_inv_two])
      (hlineM i) ha hGcoord hmLp hBLp

/-- A step in the proof of equation (ca:eq:kinetic-force-energy-error); the Gibbs-weighted product
has the displayed weak momentum gradient, and both the product and its gradient are supported in the
cutoff support (with the multiplier identity). -/
theorem forceEnergyGibbsProduct {d : ℕ} (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (D : Set (ℝ × Phase d))
    (hU : LocallyLipschitzOn (GKEK.projQ (Prod.snd '' D)) U)
    (χ : ℝ × Phase d → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (a : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn D a G) :
    let ρ : ℝ × Phase d → ℝ := fun z => GKEK.gibbsDensity U ε z.2
    let v : ℝ × Phase d → ℝ := fun z => χ z * a z * ρ z
    let Q : ℝ × Phase d → Pos d := fun z =>
      (χ z * ρ z) • G z + (a z * ρ z) • GKEK.gradP χ z -
        (ε⁻¹ * χ z * a z * ρ z) • z.2.p
    ContinuousOn ρ D ∧ GKEK.HasWeakMomentumGradientSpacetimeOn D v Q ∧
      tsupport v ⊆ tsupport χ ∧ tsupport Q ⊆ tsupport χ := by
  dsimp only
  let ρ : ℝ × Phase d → ℝ := fun z => GKEK.gibbsDensity U ε z.2
  let v : ℝ × Phase d → ℝ := fun z => χ z * a z * ρ z
  let Q : ℝ × Phase d → Pos d := fun z =>
    (χ z * ρ z) • G z + (a z * ρ z) • GKEK.gradP χ z -
      (ε⁻¹ * χ z * a z * ρ z) • z.2.p
  have hD : IsOpen D := hweak.1
  have ha : GKEK.LocallyMemLpOn volume D a := hweak.2.2.1
  have hG : GKEK.LocallyMemLpOn volume D G := hweak.2.2.2.1
  have hmult := forceEnergyGibbsMultiplier U ε hε D hD hU χ hχ
  rcases hmult with ⟨hρ, hm, hB, hlineM⟩
  have hcut := forceEnergyMomentumCutoff χ hχ
  have hlineA : ∀ i : Fin d,
      TauCeti.HasWeakLineDerivOn volume ⟨D, hD⟩ a (fun z => G z i)
        (0, Phase.mk 0 (EuclideanSpace.single i 1)) :=
    (forceEnergyWeakMomentumLines D hD a G ha hG).1 hweak
  have hQeq : Q = fun z => (χ z * ρ z) • G z +
      a z • (ρ z • GKEK.gradP χ z - (ε⁻¹ * χ z * ρ z) • z.2.p) := by
    funext z
    dsimp [Q]
    rw [smul_sub, smul_smul, smul_smul]
    have hcoeff₁ : a z * ρ z = ρ z * a z := by ring
    have hcoeff₂ : ε⁻¹ * χ z * a z * ρ z =
        a z * (ε⁻¹ * χ z * ρ z) := by ring
    rw [hcoeff₁, hcoeff₂]
    abel
  have hvLp : GKEK.LocallyMemLpOn volume D v := by
    have hmulLp := forceEnergyGibbsProduct_continuousSmulLocallyMemLp D
      (fun z => χ z * ρ z) a (hm) ha
    have hvEq : v = fun z => (χ z * ρ z) • a z := by
      funext z
      dsimp [v]
      ring
    simpa only [hvEq, smul_eq_mul] using hmulLp
  have hgradCont : ContinuousOn (fun z =>
      ρ z • GKEK.gradP χ z - (ε⁻¹ * χ z * ρ z) • z.2.p) D := by
    have hpc : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.p) := by
      change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
        (WithLp.ofLp z.2).2)
      exact WithLp.contDiff_ofLp.snd.comp (by fun_prop)
    have hcoeff : ContinuousOn (fun z => ε⁻¹ * χ z * ρ z) D := by
      exact (continuousOn_const.mul hχ.continuous.continuousOn).mul hρ
    have hfirst' : ContinuousOn (fun z => ρ z • GKEK.gradP χ z) D :=
      hρ.smul hcut.1.continuousOn
    exact hfirst'.sub (hcoeff.smul hpc.continuous.continuousOn)
  have hQLp : GKEK.LocallyMemLpOn volume D Q := by
    have hfirst := forceEnergyGibbsProduct_continuousSmulLocallyMemLp D
      (fun z => χ z * ρ z) G hm hG
    have hBTop : ∀ K, IsCompact K → K ⊆ D →
        MemLp (fun z => ρ z • GKEK.gradP χ z -
          (ε⁻¹ * χ z * ρ z) • z.2.p) ∞ (volume.restrict K) := by
      intro K hK hKD
      exact (hgradCont.mono hKD).memLp_restrict_of_subset_isCompact hK
        hK.measurableSet subset_rfl ∞
    have hsecond : GKEK.LocallyMemLpOn volume D
        (fun z => a z • (ρ z • GKEK.gradP χ z -
          (ε⁻¹ * χ z * ρ z) • z.2.p)) := by
      intro K hK hKD
      exact MemLp.smul (ha K hK hKD) (hBTop K hK hKD)
    have hsum : GKEK.LocallyMemLpOn volume D
        (fun z => (χ z * ρ z) • G z +
          a z • (ρ z • GKEK.gradP χ z - (ε⁻¹ * χ z * ρ z) • z.2.p)) := by
      intro K hK hKD
      exact (hfirst K hK hKD).add (hsecond K hK hKD)
    simpa only [hQeq] using hsum
  have hlineQ : ∀ i : Fin d,
      TauCeti.HasWeakLineDerivOn volume ⟨D, hD⟩ v (fun z => Q z i)
        (0, Phase.mk 0 (EuclideanSpace.single i 1)) := by
    intro i
    have hprod := forceEnergyGibbsProduct_line D hD a G ha hG hlineA
      (fun z => χ z * ρ z)
      (fun z => ρ z • GKEK.gradP χ z - (ε⁻¹ * χ z * ρ z) • z.2.p)
      hm hgradCont hlineM
    have hprodI := hprod i
    have hvEq : v = fun z => a z * (χ z * ρ z) := by
      funext z
      dsimp [v]
      ring
    have hqCoord : (fun z => Q z i) =
        (fun z => G z i * (χ z * ρ z) +
          a z * (ρ z • GKEK.gradP χ z - (ε⁻¹ * χ z * ρ z) • z.2.p) i) := by
      funext z
      rw [hQeq]
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    simpa only [hvEq, hqCoord] using hprodI
  have hweakQ : GKEK.HasWeakMomentumGradientSpacetimeOn D v Q :=
    (forceEnergyWeakMomentumLines D hD v Q hvLp hQLp).2 hlineQ
  have hvSupport : tsupport v ⊆ tsupport χ := by
    change closure (Function.support v) ⊆ tsupport χ
    apply closure_minimal
    · intro z hz
      by_contra hχz
      have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hχz
      have hv0 : v z = 0 := by simp [v, hχ0]
      exact (Function.mem_support.mp hz) hv0
    · exact isClosed_tsupport (f := χ)
  have hQSupport : tsupport Q ⊆ tsupport χ := by
    change closure (Function.support Q) ⊆ tsupport χ
    apply closure_minimal
    · intro z hz
      by_contra hχz
      have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hχz
      have hgrad0 : GKEK.gradP χ z = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hzgrad
        exact hχz (hcut.2 hzgrad)
      have hQ0 : Q z = 0 := by
        rw [hQeq]
        simp [hχ0, hgrad0]
      exact (Function.mem_support.mp hz) hQ0
    · exact isClosed_tsupport (f := χ)
  exact ⟨hρ, hweakQ, hvSupport, hQSupport⟩

end GKEK.Internal.Cauchy

end
