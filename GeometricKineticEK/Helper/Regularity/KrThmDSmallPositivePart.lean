/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrLemRenorm
public import GeometricKineticEK.Helper.Regularity.KrSecSettingPullback
public import GeometricKineticEK.Helper.Regularity.KrThmA

/-! # Small positive part criterion -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology TestFunction
open scoped ENNReal

namespace GKEK.Internal.Regularity

set_option linter.style.haveILetI false in
private theorem smallPositivePartGradientUnique {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U)
    {f : ℝ × GKEK.Phase d → ℝ}
    {G₁ G₂ : ℝ × GKEK.Phase d → GKEK.Pos d}
    (hG₁ : GKEK.HasWeakMomentumGradientSpacetimeOn U f G₁)
    (hG₂ : GKEK.HasWeakMomentumGradientSpacetimeOn U f G₂) :
    G₁ =ᵐ[volume.restrict U] G₂ := by
  have hcomponent (i : Fin d) : ∀ᵐ z ∂volume, z ∈ U → G₁ z i = G₂ z i := by
    have hlocCoord (G : ℝ × GKEK.Phase d → GKEK.Pos d)
        (hG : GKEK.HasWeakMomentumGradientSpacetimeOn U f G) :
        LocallyIntegrableOn (fun z => G z i) U volume := by
      rw [locallyIntegrableOn_iff hU.isLocallyClosed]
      intro K hKU hK
      have hKmem := hG.2.2.2.1 K hK hKU
      have hKfinite : volume K < (∞ : ℝ≥0∞) := hK.measure_lt_top
      letI instSmallPositivePartCoordinateFinite : IsFiniteMeasure (volume.restrict K) :=
        ⟨by simpa using hKfinite⟩
      have hKcoord : MemLp (fun z => G z i) 2 (volume.restrict K) := by
        change MemLp (fun z => EuclideanSpace.proj (𝕜 := ℝ) i (G z))
          2 (volume.restrict K)
        exact hKmem.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
      exact hKcoord.integrable (by norm_num)
    have hloc : LocallyIntegrableOn (fun z => G₁ z i - G₂ z i) U volume :=
      (hlocCoord G₁ hG₁).sub (hlocCoord G₂ hG₂)
    have hdiff : ∀ᵐ z ∂volume, z ∈ U → G₁ z i - G₂ z i = 0 :=
      hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (by
        intro ψ hψsmooth hψcompact hψsupport
        have hprod (G : ℝ × GKEK.Phase d → GKEK.Pos d)
            (hg : LocallyIntegrableOn (fun z => G z i) U volume) :
            Integrable (fun z => G z i * ψ z) volume := by
          have hlocprod : LocallyIntegrableOn (fun z => G z i * ψ z) U volume :=
            hg.mul_continuousOn hψsmooth.continuous.continuousOn hU.isLocallyClosed
          have hprodK : IntegrableOn (fun z => G z i * ψ z) (tsupport ψ) volume :=
            hlocprod.integrableOn_compact_subset hψsupport hψcompact
          have hsupp : Function.support (fun z => G z i * ψ z) ⊆ tsupport ψ := by
            intro z hz
            apply subset_tsupport ψ
            apply Function.mem_support.mpr
            intro hψz
            apply hz
            simp [hψz]
          exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hprodK
        have hG₁loc : LocallyIntegrableOn (fun z => G₁ z i) U volume := hlocCoord G₁ hG₁
        have hG₂loc : LocallyIntegrableOn (fun z => G₂ z i) U volume := hlocCoord G₂ hG₂
        have hprod₁ := hprod G₁ hG₁loc
        have hprod₂ := hprod G₂ hG₂loc
        have hEq₁ := hG₁.2.2.2.2 ψ ⟨hψsmooth, hψcompact⟩ hψsupport i
        have hEq₂ := hG₂.2.2.2.2 ψ ⟨hψsmooth, hψcompact⟩ hψsupport i
        have hzero : ∫ z, ψ z • (G₁ z i - G₂ z i) ∂volume = 0 := by
          have hset : ∫ z in U, (G₁ z i - G₂ z i) * ψ z ∂volume = 0 := by
            rw [show (fun z => (G₁ z i - G₂ z i) * ψ z) =
              (fun z => G₁ z i * ψ z - G₂ z i * ψ z) by funext z; ring]
            rw [integral_sub hprod₁.integrableOn hprod₂.integrableOn]
            have hEq₁' : ∫ z in U, G₁ z i * ψ z ∂volume =
                -(∫ z in U, f z * GKEK.spacetimeMomentumPartial ψ i z ∂volume) := by
              linarith [hEq₁]
            have hEq₂' : ∫ z in U, G₂ z i * ψ z ∂volume =
                -(∫ z in U, f z * GKEK.spacetimeMomentumPartial ψ i z ∂volume) := by
              linarith [hEq₂]
            rw [hEq₁', hEq₂']
            ring
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)]
          · simpa [smul_eq_mul, mul_comm] using hset
          · intro z hz
            have hψz : ψ z = 0 :=
              image_eq_zero_of_notMem_tsupport (fun hs => hz (hψsupport hs))
            simp [hψz]
        exact hzero)
    filter_upwards [hdiff] with z hz
    intro hzU
    exact sub_eq_zero.mp (hz hzU)
  have hcomponentR (i : Fin d) :
      ∀ᵐ z ∂volume.restrict U, G₁ z i = G₂ z i := by
    exact (ae_restrict_iff' hU.measurableSet).2 (hcomponent i)
  have hall : ∀ᵐ z ∂volume.restrict U, ∀ i : Fin d, G₁ z i = G₂ z i :=
    ae_all_iff.2 hcomponentR
  filter_upwards [hall] with z hz
  ext i
  exact hz i

private theorem smallPositivePartPositiveH {d : ℕ}
    (lam Λ r : ℝ) (hr : 0 < r)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ)
    (hcoef : CoefficientClass lam Λ A B S)
    (hH : GKEK.IsKineticCylinderH r hr (0, GKEK.Phase.mk 0 0) f)
    (hsub : GKEK.IsWeakSubsolution
      (GKEK.kineticOpenCylinder r hr (0, GKEK.Phase.mk 0 0)) A B S f) :
    ∃ Gplus : ℝ × GKEK.Phase d → GKEK.Pos d,
      GKEK.IsKineticCylinderH r hr (0, GKEK.Phase.mk 0 0) (fun z => max (f z) 0) ∧
      GKEK.WeakSubsolutionWithGradient
        (GKEK.kineticOpenCylinder r hr (0, GKEK.Phase.mk 0 0)) A B
        (fun z => max (S z) 0) (fun z => max (f z) 0) Gplus := by
  classical
  let Q : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder r hr (0, GKEK.Phase.mk 0 0)
  let U : Set (ℝ × GKEK.Phase d) := GKEK.kineticOpenCylinder r hr (0, GKEK.Phase.mk 0 0)
  rcases hH with ⟨GH, hfL2, hGHL2, hGHweak⟩
  rcases hsub with ⟨G, hGweak⟩
  have hGae := smallPositivePartGradientUnique hGweak.1.1 hGweak.1 hGHweak
  have hrenorm := (renormalization U hGweak.1.1 lam Λ A B S f hcoef ⟨G, hGweak⟩
    (fun _ => (0 : ℝ)) contDiff_const (convexOn_const _ convex_univ)
    (fun _ _ _ => le_rfl)
    ⟨0, le_rfl, fun x => by simp⟩ ⟨0, le_rfl, fun x => by simp⟩).2
  rcases hrenorm with ⟨Gbase, Gplus, hbase, hGplus, hGplusFormula, hplusWeak, _⟩
  have hGbaseAe := smallPositivePartGradientUnique hbase.1.1 hbase.1 hGweak.1
  let GplusCut : ℝ × GKEK.Phase d → GKEK.Pos d :=
    fun z => if z ∈ U then Gplus z else 0
  have hcutEq : GplusCut =ᵐ[volume.restrict U] Gplus := by
    filter_upwards [ae_restrict_mem hGweak.1.1.measurableSet] with z hz
    simp [GplusCut, hz]
  let T : Set (ℝ × GKEK.Phase d) := U ∩ {z | 0 < f z}
  have hT : NullMeasurableSet T (volume.restrict Q) := by
    have hfMeas : AEStronglyMeasurable f (volume.restrict Q) := hfL2.aestronglyMeasurable
    have hpos : NullMeasurableSet {z | 0 < f z} (volume.restrict Q) :=
      nullMeasurableSet_lt
        (aestronglyMeasurable_const : AEStronglyMeasurable
          (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) (volume.restrict Q)).aemeasurable
        hfMeas.aemeasurable
    exact hGweak.1.1.measurableSet.nullMeasurableSet.inter hpos
  have hGHind : MemLp (T.indicator GH) 2 (volume.restrict Q) := hGHL2.indicator hT
  have hGbaseVol : ∀ᵐ z ∂volume, z ∈ U → Gbase z = GH z := by
    have hBG := (ae_restrict_iff' hbase.1.1.measurableSet).1 hGbaseAe
    have hGH := (ae_restrict_iff' hGweak.1.1.measurableSet).1 hGae
    filter_upwards [hBG, hGH] with z hBGz hGHz
    intro hzU
    exact (hBGz hzU).trans (hGHz hzU)
  have hFormulaQ : ∀ᵐ z ∂volume.restrict Q, z ∈ U →
      Gplus z = if 0 < f z then GH z else 0 := by
    have hFormula' : ∀ᵐ z ∂volume,
        z ∈ U → Gplus z = if 0 < f z then GH z else 0 := by
      have hFormula'' : ∀ᵐ z ∂volume, z ∈ U →
          Gplus z = if 0 < f z then Gbase z else 0 :=
        (ae_restrict_iff' hGweak.1.1.measurableSet).1 hGplusFormula
      filter_upwards [hFormula'', hGbaseVol] with z hform hbaseGH
      intro hzU
      by_cases hpos : 0 < f z
      · calc
          Gplus z = Gbase z := by simpa [hpos] using hform hzU
          _ = GH z := hbaseGH hzU
          _ = if 0 < f z then GH z else 0 := by simp [hpos]
      · simpa [hpos] using hform hzU
    exact ae_restrict_of_ae hFormula'
  have hGplusEq : GplusCut =ᵐ[volume.restrict Q] T.indicator GH := by
    filter_upwards [hFormulaQ] with z hzFormula
    by_cases hzU : z ∈ U
    · by_cases hzf : 0 < f z
      · rw [show GplusCut z = Gplus z by simp [GplusCut, hzU], hzFormula hzU]
        simp [T, hzU, hzf]
      · rw [show GplusCut z = Gplus z by simp [GplusCut, hzU], hzFormula hzU]
        simp [T, hzU, hzf]
    · simp [GplusCut, T, hzU]
  have hGHindMeas : AEStronglyMeasurable (T.indicator GH) (volume.restrict Q) :=
    hGHind.aestronglyMeasurable
  have hGplusMeas : AEStronglyMeasurable GplusCut (volume.restrict Q) :=
    hGHindMeas.congr hGplusEq.symm
  have hGplusL2 : MemLp GplusCut 2 (volume.restrict Q) :=
    hGHind.congr_norm hGplusMeas (hGplusEq.mono fun z hz => by rw [hz])
  have hFplusL2 : MemLp (fun z => max (f z) 0) 2 (volume.restrict Q) := by
    simpa using hfL2.pos_part
  have hGplusCutWeak : GKEK.HasWeakMomentumGradientSpacetimeOn U
      (fun z => max (f z) 0) GplusCut := by
    rcases hGplus with ⟨hopen, hmeas, hfLoc, hGLoc, hidentity⟩
    refine ⟨hopen, hmeas.congr hcutEq.symm, hfLoc, ?_, ?_⟩
    · intro K hK hKU
      have hEqK : GplusCut =ᵐ[volume.restrict K] Gplus :=
        ae_restrict_of_ae_restrict_of_subset hKU hcutEq
      exact (hGLoc K hK hKU).congr_norm
        ((hGLoc K hK hKU).aestronglyMeasurable.congr hEqK.symm)
        (hEqK.mono fun z hz => by rw [hz])
    · intro φ hφ hφU i
      have hEqInt : ∫ z in U, GplusCut z i * φ z ∂volume =
          ∫ z in U, Gplus z i * φ z ∂volume := by
        apply integral_congr_ae
        filter_upwards [hcutEq] with z hz
        rw [hz]
      rw [hidentity φ hφ hφU i, ← hEqInt]
  have hplusWeakCut : GKEK.WeakSubsolutionWithGradient U A B
      (fun z => max (S z) 0) (fun z => max (f z) 0) GplusCut := by
    refine ⟨hGplusCutWeak, ?_⟩
    intro φ hφ hφU hφnonneg
    have hineq := hplusWeak.2 φ hφ hφU hφnonneg
    have hEqD : ∫ z in U, inner ℝ (A z (GplusCut z)) (GKEK.gradP φ z) ∂volume =
        ∫ z in U, inner ℝ (A z (Gplus z)) (GKEK.gradP φ z) ∂volume := by
      apply integral_congr_ae
      filter_upwards [hcutEq] with z hz
      rw [hz]
    have hEqR : ∫ z in U,
        (inner ℝ (B z) (GplusCut z) + max (S z) 0) * φ z ∂volume =
        ∫ z in U,
          (inner ℝ (B z) (Gplus z) + max (S z) 0) * φ z ∂volume := by
      apply integral_congr_ae
      filter_upwards [hcutEq] with z hz
      rw [hz]
    rw [hEqD, hEqR]
    exact hineq
  exact ⟨GplusCut, ⟨⟨GplusCut, ⟨hFplusL2, hGplusL2, hGplusCutWeak⟩⟩,
    hplusWeakCut⟩⟩

private theorem smallPositivePartPositiveSourceClass {d : ℕ}
    (lam Λ : ℝ) (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S : ℝ × GKEK.Phase d → ℝ)
    (hcoef : CoefficientClass lam Λ A B S) :
    CoefficientClass lam Λ A B (fun z => max (S z) 0) := by
  rcases hcoef with ⟨hlam, hlamΛ, hA, hB, hS, hcoeff, hSBound⟩
  have hSmeas : Measurable (fun z => max (S z) 0) := hS.max measurable_const
  have hSMem : MemLp S ⊤ volume := by
    simpa [GKEK.EssentiallyBoundedOn] using hSBound
  have hSplusMem : MemLp (fun z => max (S z) 0) ⊤ volume := by
    simpa using hSMem.pos_part
  refine ⟨hlam, hlamΛ, hA, hB, hSmeas, hcoeff, ?_⟩
  change MemLp (fun z => max (S z) 0) ⊤ (volume.restrict Set.univ)
  simpa using hSplusMem

private theorem smallPositivePartL2NormToRealSqrt {α F : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : α → F) (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal = Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  have hnorm := hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  rw [hnorm, ENNReal.toReal_ofReal]
  · simp [Real.sqrt_eq_rpow]
  · have hI : 0 ≤ ∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ :=
      integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg (f x)) _)
    simpa only [show (2 : ℝ≥0∞).toReal = 2 by norm_num] using
      (Real.rpow_nonneg hI ((2 : ℝ≥0∞).toReal⁻¹))

private theorem smallPositivePartCylinderMeasurable {d : ℕ} (r : ℝ) (hr : 0 < r) :
    MeasurableSet
      (GKEK.kineticCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0)) := by
  simp only [GKEK.kineticCylinder, Set.ofPred_and]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt (by fun_prop [GKEK.Phase.q]) measurable_const).inter
        (measurableSet_lt (by fun_prop [GKEK.Phase.p]) measurable_const)))

/-- **The small positive part step in the proof of the kinetic measure-to-pointwise estimate**. The
structural thresholds follow from the exponent-two local upper bound after positive-part
renormalization and kinetic pullback. -/
theorem smallPositivePart {d : ℕ} (hd : 0 < d) (lam Λ : ℝ) :
    ∃ δ₀ κ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧ 0 < κ ∧ κ ≤ 1 ∧
    ∀ ρ : ℝ, (hρ : 0 < ρ) → ρ ≤ 1 / 4 →
      ∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
        (B : ℝ × GKEK.Phase d → GKEK.Pos d)
        (S F : ℝ × GKEK.Phase d → ℝ),
        CoefficientClass lam Λ A B S →
        GKEK.IsKineticCylinderH ρ hρ (0, GKEK.Phase.mk 0 0) F →
        (∃ G, GKEK.WeakSubsolutionWithGradient
          (GKEK.kineticOpenCylinder ρ hρ (0, GKEK.Phase.mk 0 0)) A B S F G) →
        (∫ z in GKEK.kineticCylinder (d := d) ρ hρ (0, GKEK.Phase.mk 0 0),
          (max (F z) 0) ^ 2 ∂volume ≤ δ₀ *
          (volume (GKEK.kineticCylinder (d := d) ρ hρ
            (0, GKEK.Phase.mk 0 0))).toReal) →
        ρ ^ 2 * (eLpNorm S ⊤ (volume.restrict
          (GKEK.kineticCylinder (d := d) ρ hρ
            (0, GKEK.Phase.mk 0 0)))).toReal ≤ κ →
        ∀ᵐ z ∂volume.restrict
          (GKEK.kineticCylinder (d := d) (ρ / 2) (by positivity)
            (0, GKEK.Phase.mk 0 0)), F z ≤ 1 / 2 := by
  obtain ⟨C, hC, hLocal⟩ :=
    localUpperBound hd lam Λ (1 / 2) 1 2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  let zero : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 0)
  let Qunit : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 1 (by norm_num) zero
  let QhalfUnit : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num) zero
  let V : ℝ := (volume Qunit).toReal
  let δ₀ : ℝ := min (1 / 2) ((1 / (8 * C)) ^ 2 / (V + 1))
  let κ : ℝ := min 1 (1 / (8 * C))
  have hVnonneg : 0 ≤ V := by dsimp [V]; exact ENNReal.toReal_nonneg
  have hδ₀pos : 0 < δ₀ := by
    dsimp [δ₀]
    apply lt_min <;> positivity
  have hδ₀one : δ₀ < 1 := by
    dsimp [δ₀]
    exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hκpos : 0 < κ := by
    dsimp [κ]
    apply lt_min <;> positivity
  have hκone : κ ≤ 1 := by dsimp [κ]; exact min_le_left _ _
  have hκsmall : κ ≤ 1 / (8 * C) := by dsimp [κ]; exact min_le_right _ _
  refine ⟨δ₀, κ, hδ₀pos, hδ₀one, hκpos, hκone, ?_⟩
  intro ρ hρ hρquarter A B S F hcoef hH hsub hmean hsource
  let Fplus : ℝ × GKEK.Phase d → ℝ := fun z => max (F z) 0
  let Splus : ℝ × GKEK.Phase d → ℝ := fun z => max (S z) 0
  let Qρ : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder ρ hρ zero
  let Qhalf : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) (ρ / 2) (by positivity) zero
  let Uρ : Set (ℝ × GKEK.Phase d) := GKEK.kineticOpenCylinder ρ hρ zero
  let Uunit : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticOpenCylinder (d := d) 1 (by norm_num) zero
  let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
    GKEK.kolmogorovMul zero (GKEK.kineticDilation ρ hρ z)
  let Aρ : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d := fun z => A (Φ z)
  let Bρ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => ρ • B (Φ z)
  let Sρ : ℝ × GKEK.Phase d → ℝ := fun z => ρ ^ 2 * Splus (Φ z)
  let Fρ : ℝ × GKEK.Phase d → ℝ := fun z => Fplus (Φ z)
  rcases smallPositivePartPositiveSourceClass lam Λ A B S hcoef with hcoefPlus
  rcases smallPositivePartPositiveH lam Λ ρ hρ A B S F hcoef hH
      hsub with ⟨Gplus, hHplus, hWsgPlus⟩
  rcases hHplus with ⟨GplusH, hFplusL2, hGplusL2, hGplusWeak⟩
  have hplusSub : GKEK.IsWeakSubsolution Uρ A B Splus Fplus := ⟨Gplus, hWsgPlus⟩
  have hPack := kineticPullback lam Λ ρ hρ zero A B Splus Fplus hcoefPlus
    ⟨GplusH, hFplusL2, hGplusL2, hGplusWeak⟩
  rcases hPack with ⟨hmap, hwindow, hcoefρ, hweakIff, hsuperIff, hsolutionIff,
    hFplusHUnit, hFplusSourceMem, hFplusUnitMem, hFplusUnitNorm, hSplusMem,
    hSplusUnitMem, hSplusUnitNorm, hgradients, hsmall⟩
  have hsmallρ := hsmall ρ hρ le_rfl
  rcases hsmallρ with ⟨hFplusInt, hFplusPullInt, hQρrealPos, hQunitrealPos,
    hQρfinite, hQunitFinite, hplusAvg, _hplusLevels⟩
  have hQρmeas : MeasurableSet Qρ := by
    simpa [Qρ, zero] using smallPositivePartCylinderMeasurable (d := d) ρ hρ
  have hFplusSqInt : IntegrableOn (fun z => Fplus z ^ 2) Qρ volume := by
    change Integrable (fun z => Fplus z ^ 2) (volume.restrict Qρ)
    simpa [Fplus] using hFplusL2.integrable_sq
  have hFplusPullSqInt : IntegrableOn (fun z => Fρ z ^ 2) Qunit volume := by
    change Integrable (fun z => Fρ z ^ 2) (volume.restrict Qunit)
    simpa [Fρ, Fplus, Φ] using hFplusUnitMem.integrable_sq
  rcases hwindow Qρ hQρmeas hQρrealPos hQρfinite with
    ⟨hQpreMeas, hQpreRealPos, hQpreFinite, hwindowIntegrals⟩
  have hQpre : Φ ⁻¹' Qρ = Qunit := by
    simpa [Φ, Qρ, Qunit, zero] using
      (pullbackCylinderPreimage ρ hρ zero)
  have hFplusPullSqInt' :
      IntegrableOn (fun z => Fplus (Φ z) ^ 2) (Φ ⁻¹' Qρ) volume := by
    rw [hQpre]
    simpa [Fρ] using hFplusPullSqInt
  have hAvg := hwindowIntegrals (fun z => Fplus z ^ 2) hFplusSqInt (by
    exact hFplusPullSqInt')
  have hAvgUnit :
      (∫ z in Qρ, Fplus z ^ 2 ∂volume) / (volume Qρ).toReal =
        (∫ z in Qunit, Fρ z ^ 2 ∂volume) / V := by
    simpa [Qρ, Qunit, Fρ, Fplus, Φ, V, hQpre] using hAvg
  have hmeanDiv :
      (∫ z in Qρ, Fplus z ^ 2 ∂volume) / (volume Qρ).toReal ≤ δ₀ := by
    exact (div_le_iff₀ hQρrealPos).2 (by simpa [Fplus, Qρ] using hmean)
  have hunitIntegral : ∫ z in Qunit, Fρ z ^ 2 ∂volume ≤ δ₀ * V := by
    have hQunitRealPos : 0 < (volume Qunit).toReal := by
      rw [← hQpre]
      exact hQpreRealPos
    have hmeanUnit :
        (∫ z in Qunit, Fρ z ^ 2 ∂volume) / (volume Qunit).toReal ≤ δ₀ := by
      rw [← hAvgUnit]
      exact hmeanDiv
    exact (div_le_iff₀ hQunitRealPos).1 (by simpa [V] using hmeanUnit)
  have hδ₀upper : δ₀ ≤ (1 / (8 * C)) ^ 2 / (V + 1) := by
    dsimp [δ₀]
    exact min_le_right _ _
  have hVratio : V / (V + 1) ≤ 1 := by
    apply (div_le_one (by linarith [hVnonneg])).2
    linarith
  have hδV : δ₀ * V ≤ (1 / (8 * C)) ^ 2 := by
    calc
      δ₀ * V ≤ ((1 / (8 * C)) ^ 2 / (V + 1)) * V :=
        mul_le_mul_of_nonneg_right hδ₀upper hVnonneg
      _ = (1 / (8 * C)) ^ 2 * (V / (V + 1)) := by ring
      _ ≤ (1 / (8 * C)) ^ 2 :=
        calc
          (1 / (8 * C)) ^ 2 * (V / (V + 1)) ≤
              (1 / (8 * C)) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hVratio (sq_nonneg (1 / (8 * C)))
          _ = (1 / (8 * C)) ^ 2 := by ring
  have hFplusNormBound : (eLpNorm Fρ 2 (volume.restrict Qunit)).toReal ≤ 1 / (8 * C) := by
    rw [smallPositivePartL2NormToRealSqrt Fρ hFplusUnitMem]
    have hunitIntegralNorm :
        ∫ z, ‖Fρ z‖ ^ 2 ∂volume.restrict Qunit ≤ δ₀ * V := by
      have hEq : (fun z => ‖Fρ z‖ ^ 2) = (fun z => Fρ z ^ 2) := by
        funext z
        simp [Real.norm_eq_abs, Fρ, Fplus,
          abs_of_nonneg (le_max_right (F (Φ z)) 0)]
      rw [hEq]
      exact hunitIntegral
    have hbound : 0 < 1 / (8 * C) := by positivity
    calc
      Real.sqrt (∫ z, ‖Fρ z‖ ^ 2 ∂volume.restrict Qunit) ≤
          Real.sqrt (δ₀ * V) := Real.sqrt_le_sqrt hunitIntegralNorm
      _ ≤ 1 / (8 * C) := by
        have hsqrt := Real.sqrt_le_sqrt hδV
        simpa [Real.sqrt_sq_eq_abs, abs_of_pos hbound, abs_of_pos hC,
          div_eq_mul_inv] using hsqrt
  have hSplusSourceNorm :
      (eLpNorm Splus ⊤ (volume.restrict Qρ)).toReal ≤
        (eLpNorm S ⊤ (volume.restrict Qρ)).toReal := by
    have hSplusQ : MemLp Splus ⊤ (volume.restrict Qρ) :=
      hSplusMem
    have hSglobal : MemLp S ⊤ volume := by
      rcases hcoef with ⟨_, _, _, _, _, _, hSBound⟩
      simpa [GKEK.EssentiallyBoundedOn] using hSBound
    have hSQ : MemLp S ⊤ (volume.restrict Qρ) :=
      hSglobal.mono_measure Measure.restrict_le_self
    have hpoint : ∀ᵐ z ∂volume.restrict Qρ, ‖Splus z‖ ≤ ‖S z‖ := by
      filter_upwards with z
      by_cases hz : 0 ≤ S z
      · simp [Splus, hz, Real.norm_eq_abs]
      · have hneg : S z < 0 := lt_of_not_ge hz
        simp [Splus, Real.norm_eq_abs, max_eq_right (le_of_lt hneg)]
    have hnorm : eLpNorm Splus ⊤ (volume.restrict Qρ) ≤
        eLpNorm S ⊤ (volume.restrict Qρ) :=
      eLpNorm_mono_ae (p := ⊤) hSplusQ.aestronglyMeasurable hpoint
    exact ENNReal.toReal_mono hSQ.eLpNorm_ne_top hnorm
  have hSplusUnitNormBound :
      (eLpNorm Sρ ⊤ (volume.restrict Qunit)).toReal ≤ κ := by
    calc
      (eLpNorm Sρ ⊤ (volume.restrict Qunit)).toReal =
          ρ ^ 2 * (eLpNorm Splus ⊤ (volume.restrict Qρ)).toReal := by
            simpa [Sρ, Splus, Φ] using hSplusUnitNorm
      _ ≤ ρ ^ 2 * (eLpNorm S ⊤ (volume.restrict Qρ)).toReal :=
        mul_le_mul_of_nonneg_left hSplusSourceNorm (sq_nonneg ρ)
      _ ≤ κ := hsource
  have hΛpos : 0 < Λ := lt_of_lt_of_le hcoefPlus.1 hcoefPlus.2.1
  have hρle1 : ρ ≤ 1 := le_trans hρquarter (by norm_num)
  have hρΛ : ρ * Λ ≤ Λ := mul_le_of_le_one_left hΛpos.le hρle1
  have hmaxΛ : max Λ (ρ * Λ) = Λ := max_eq_left hρΛ
  have hcoefUnit : CoefficientClass lam Λ Aρ Bρ Sρ := by
    simpa [hmaxΛ, Aρ, Bρ, Sρ, Φ] using hcoefρ
  have hHunit : GKEK.IsKineticCylinderH (d := d) 1 (by norm_num) zero Fρ := by
    simpa [Fρ, Φ, Uunit] using hFplusHUnit
  have hweakUnit : GKEK.IsWeakSubsolution Uunit Aρ Bρ Sρ Fρ := by
    have h := hweakIff.mp hplusSub
    simpa [Uρ, Uunit, Aρ, Bρ, Sρ, Fρ, Φ] using h
  have hnonnegUnit : ∀ᵐ z ∂volume.restrict Qunit, 0 ≤ Fρ z :=
    ae_of_all _ (fun z => le_max_right _ _)
  have hLocalUnit := hLocal zero Aρ Bρ Sρ Fρ hcoefUnit hHunit hweakUnit hnonnegUnit
  have hLocalENN : ∀ᵐ z ∂volume.restrict QhalfUnit,
      ENNReal.ofReal (Fρ z) ≤
        ENNReal.ofReal C * eLpNorm Fρ 2 (volume.restrict Qunit) +
          ENNReal.ofReal C * eLpNorm Sρ ⊤ (volume.restrict Qunit) := by
    simpa [QhalfUnit, Qunit, zero] using hLocalUnit
  have hFtermTop : ENNReal.ofReal C * eLpNorm Fρ 2
      (volume.restrict Qunit) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFplusUnitMem.eLpNorm_lt_top
  have hStermTop : ENNReal.ofReal C * eLpNorm Sρ ⊤
      (volume.restrict Qunit) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hSplusUnitMem.eLpNorm_lt_top
  have hRhsTop : ENNReal.ofReal C * eLpNorm Fρ 2
      (volume.restrict Qunit) + ENNReal.ofReal C * eLpNorm Sρ ⊤
        (volume.restrict Qunit) < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨hFtermTop, hStermTop⟩
  have hrealRhs :
      ((ENNReal.ofReal C * eLpNorm Fρ 2 (volume.restrict Qunit) +
          ENNReal.ofReal C * eLpNorm Sρ ⊤ (volume.restrict Qunit)).toReal) =
        C * ((eLpNorm Fρ 2 (volume.restrict Qunit)).toReal +
          (eLpNorm Sρ ⊤ (volume.restrict Qunit)).toReal) := by
    rw [ENNReal.toReal_add hFtermTop.ne hStermTop.ne,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le]
    ring
  have hrealSumBound :
      C * ((eLpNorm Fρ 2 (volume.restrict Qunit)).toReal +
        (eLpNorm Sρ ⊤ (volume.restrict Qunit)).toReal) ≤ 1 / 2 := by
    calc
      C * ((eLpNorm Fρ 2 (volume.restrict Qunit)).toReal +
          (eLpNorm Sρ ⊤ (volume.restrict Qunit)).toReal) ≤
        C * (1 / (8 * C) + κ) :=
          mul_le_mul_of_nonneg_left
            (add_le_add hFplusNormBound hSplusUnitNormBound) hC.le
      _ ≤ C * (1 / (8 * C) + 1 / (8 * C)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add_right hκsmall (1 / (8 * C))) hC.le
      _ = 1 / 4 := by field_simp; ring
      _ ≤ 1 / 2 := by norm_num
  have hFplusHalfUnit : ∀ᵐ z ∂volume.restrict QhalfUnit, Fρ z ≤ 1 / 2 := by
    filter_upwards [hLocalENN] with z hz
    have hz' := ENNReal.toReal_mono hRhsTop.ne hz
    have hnonneg : 0 ≤ Fρ z := le_max_right _ _
    have hle : Fρ z ≤
        C * ((eLpNorm Fρ 2 (volume.restrict Qunit)).toReal +
          (eLpNorm Sρ ⊤ (volume.restrict Qunit)).toReal) := by
      rw [ENNReal.toReal_ofReal hnonneg, hrealRhs] at hz'
      exact hz'
    exact hle.trans hrealSumBound
  have hhalfPack := hsmall (ρ / 2) (by positivity) (by linarith)
  rcases hhalfPack with ⟨_, _, _, _, _, _, _, hhalfLevels⟩
  have hhalfRatio : (ρ / 2) / ρ = (1 / 2 : ℝ) := by
    field_simp [ne_of_gt hρ]
  have hFplusHalfSrc : ∀ᵐ z ∂volume.restrict Qhalf, Fplus z ≤ 1 / 2 := by
    have hEq := (hhalfLevels (1 / 2)).1.mpr (by
      simpa [hhalfRatio, QhalfUnit] using hFplusHalfUnit)
    simpa [Qhalf, Fplus] using hEq
  filter_upwards [hFplusHalfSrc] with z hz
  exact (le_max_left (F z) 0).trans hz

end GKEK.Internal.Regularity

end
