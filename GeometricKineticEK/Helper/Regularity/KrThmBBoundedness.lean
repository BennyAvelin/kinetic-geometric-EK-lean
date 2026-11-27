/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrSecSettingPullback
public import GeometricKineticEK.Helper.Regularity.KrDefWeak
public import GeometricKineticEK.Helper.Regularity.KrLemRenorm
public import GeometricKineticEK.Helper.Regularity.KrLemRenormPositivePart
public import GeometricKineticEK.Helper.Regularity.KrPropIVLGradientSplit
public import GeometricKineticEK.Helper.Regularity.KrThmA
public import GeometricKineticEK.Helper.Regularity.KrThmD

/-! # Initial boundedness for the Hölder argument -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Regularity

private theorem holderCoefficientClassNeg {d : ℕ} {lam Λ : ℝ}
    {A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d}
    {B : ℝ × GKEK.Phase d → GKEK.Pos d}
    {S : ℝ × GKEK.Phase d → ℝ}
    (hcoef : CoefficientClass lam Λ A B S) :
    CoefficientClass lam Λ A B (fun z => -S z) := by
  rcases hcoef with ⟨hlam, hlamΛ, hA, hB, hS, hcoeff, hSBound⟩
  have hSnegMem : MemLp (fun z => -S z) ⊤ (volume.restrict Set.univ) := by
    change MemLp (-S) ⊤ (volume.restrict Set.univ)
    exact hSBound.neg
  refine ⟨hlam, hlamΛ, hA, hB, hS.neg, hcoeff, ?_⟩
  simpa [GKEK.EssentiallyBoundedOn] using hSnegMem

private theorem holderCoefficientClassAbs {d : ℕ} {lam Λ : ℝ}
    {A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d}
    {B : ℝ × GKEK.Phase d → GKEK.Pos d}
    {S : ℝ × GKEK.Phase d → ℝ}
    (hcoef : CoefficientClass lam Λ A B S) :
    CoefficientClass lam Λ A B (fun z => |S z|) := by
  rcases hcoef with ⟨hlam, hlamΛ, hA, hB, hS, hcoeff, hSBound⟩
  have hSabsMem : MemLp (fun z => |S z|) ⊤ (volume.restrict Set.univ) := by
    simpa [Real.norm_eq_abs] using hSBound.norm
  refine ⟨hlam, hlamΛ, hA, hB, hS.abs, hcoeff, ?_⟩
  simpa [GKEK.EssentiallyBoundedOn] using hSabsMem

private theorem holderNegCylinderH {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) (f : ℝ × GKEK.Phase d → ℝ)
    (hH : GKEK.IsKineticCylinderH r hr z₀ f) :
    GKEK.IsKineticCylinderH r hr z₀ (fun z => -f z) := by
  rcases hH with ⟨G, hfL2, hGL2, hweak⟩
  have hnegWeak : GKEK.HasWeakMomentumGradientSpacetimeOn
      (GKEK.kineticOpenCylinder r hr z₀) (fun z => -f z) (fun z => -G z) := by
    rcases hweak with ⟨hU, hGmeas, hfLoc, hGLoc, htest⟩
    refine ⟨hU, hGmeas.neg, ?_, ?_, ?_⟩
    · intro K hK hKU
      exact (hfLoc K hK hKU).neg
    · intro K hK hKU
      exact (hGLoc K hK hKU).neg
    · intro φ hφ hφU i
      calc
        ∫ z in GKEK.kineticOpenCylinder r hr z₀,
            (-f z) * GKEK.spacetimeMomentumPartial φ i z ∂volume =
          -(∫ z in GKEK.kineticOpenCylinder r hr z₀,
            f z * GKEK.spacetimeMomentumPartial φ i z ∂volume) := by
              simp [neg_mul, integral_neg]
        _ = -(-∫ z in GKEK.kineticOpenCylinder r hr z₀,
            G z i * φ z ∂volume) := by rw [htest φ hφ hφU i]
        _ = -∫ z in GKEK.kineticOpenCylinder r hr z₀,
            (-G z) i * φ z ∂volume := by simp [neg_mul, integral_neg]
  refine ⟨fun z => -G z, ?_, ?_, hnegWeak⟩
  · change MemLp (-f) 2 (volume.restrict (GKEK.kineticCylinder r hr z₀))
    exact hfL2.neg
  · change MemLp (-G) 2 (volume.restrict (GKEK.kineticCylinder r hr z₀))
    exact hGL2.neg

private theorem holderPositivePartCylinderH {d : ℕ} (lam Λ r : ℝ)
    (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ)
    (hcoef : CoefficientClass lam Λ A B S)
    (hH : GKEK.IsKineticCylinderH r hr z₀ f)
    (hsub : GKEK.IsWeakSubsolution
      (GKEK.kineticOpenCylinder r hr z₀) A B S f) :
    GKEK.IsKineticCylinderH r hr z₀ (fun z => max (f z) 0) ∧
      GKEK.IsWeakSubsolution (GKEK.kineticOpenCylinder r hr z₀) A B
        (fun z => |S z|) (fun z => max (f z) 0) := by
  classical
  let Q : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder r hr z₀
  let U : Set (ℝ × GKEK.Phase d) := GKEK.kineticOpenCylinder r hr z₀
  rcases hH with ⟨GH, hfL2, hGHL2, hGHweak⟩
  rcases hsub with ⟨G₀, hsubGrad⟩
  have hUopen : IsOpen U := hsubGrad.1.1
  obtain ⟨G, Gplus, hGweak, hGplus, hGplusFormula, _, hplusSub⟩ :=
    positivePartSubsolution U hUopen lam Λ A B S f hcoef ⟨G₀, hsubGrad⟩
  have hGae := ivlSplitWeakGradientUnique hGweak.1.1 hGweak.1 hGHweak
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
    exact hUopen.measurableSet.nullMeasurableSet.inter hpos
  have hGHind : MemLp (T.indicator GH) 2 (volume.restrict Q) := hGHL2.indicator hT
  have hFormulaU : ∀ᵐ z ∂volume.restrict U,
      Gplus z = if 0 < f z then GH z else 0 := by
    filter_upwards [hGplusFormula, hGae] with z hFormula hG
    by_cases hpos : 0 < f z
    · calc
        Gplus z = G z := by simpa [hpos] using hFormula
        _ = GH z := hG
        _ = if 0 < f z then GH z else 0 := by simp [hpos]
    · simpa [hpos] using hFormula
  have hFormulaQ : ∀ᵐ z ∂volume.restrict Q, z ∈ U →
      Gplus z = if 0 < f z then GH z else 0 := by
    have hFormula' : ∀ᵐ z ∂volume, z ∈ U →
        Gplus z = if 0 < f z then GH z else 0 :=
      (ae_restrict_iff' hUopen.measurableSet).1 hFormulaU
    exact ae_restrict_of_ae hFormula'
  have hGplusEq : GplusCut =ᵐ[volume.restrict Q] T.indicator GH := by
    filter_upwards [hFormulaQ] with z hFormula
    by_cases hzU : z ∈ U
    · by_cases hzf : 0 < f z
      · rw [show GplusCut z = Gplus z by simp [GplusCut, hzU], hFormula hzU]
        simp [T, hzU, hzf]
      · rw [show GplusCut z = Gplus z by simp [GplusCut, hzU], hFormula hzU]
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
  exact ⟨⟨GplusCut, hFplusL2, hGplusL2, hGplusCutWeak⟩, hplusSub⟩

private theorem holderCylinderMono {d : ℕ} {r R : ℝ} (hr : 0 < r)
    (hR : 0 < R) (hrr : r ≤ R) :
    GKEK.kineticCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0) ⊆
      GKEK.kineticCylinder R hR (0, GKEK.Phase.mk 0 0) := by
  intro z hz
  simp only [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
    GKEK.Phase.mk, Set.mem_ofPred_eq] at hz ⊢
  rcases hz with ⟨ht, htop, hq, hp⟩
  refine ⟨?_, htop, ?_, ?_⟩
  · have hr2 : r ^ 2 ≤ R ^ 2 := by gcongr
    nlinarith
  · have hr3 : r ^ 3 ≤ R ^ 3 := by gcongr
    exact hq.trans_le hr3
  · exact hp.trans_le hrr

private theorem holderENNRealBoundToReal {d : ℕ}
    (Qout Qnorm : Set (ℝ × GKEK.Phase d))
    (C : ℝ) (u s : ℝ × GKEK.Phase d → ℝ) (hC : 0 ≤ C)
    (hu : MemLp u 2 (volume.restrict Qnorm))
    (hs : MemLp s ⊤ (volume.restrict Qnorm))
    (hbound : ∀ᵐ z ∂volume.restrict Qout,
      ENNReal.ofReal (max (u z) 0) ≤
        ENNReal.ofReal C * eLpNorm u 2 (volume.restrict Qnorm) +
          ENNReal.ofReal C * eLpNorm s ⊤ (volume.restrict Qnorm)) :
    ∀ᵐ z ∂volume.restrict Qout,
      max (u z) 0 ≤ C * ((eLpNorm u 2 (volume.restrict Qnorm)).toReal +
        (eLpNorm s ⊤ (volume.restrict Qnorm)).toReal) := by
  have huTop := hu.eLpNorm_lt_top
  have hsTop := hs.eLpNorm_lt_top
  have huTermTop : ENNReal.ofReal C * eLpNorm u 2 (volume.restrict Qnorm) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top huTop
  have hsTermTop : ENNReal.ofReal C * eLpNorm s ⊤ (volume.restrict Qnorm) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsTop
  have hsumTop :
      ENNReal.ofReal C * eLpNorm u 2 (volume.restrict Qnorm) +
        ENNReal.ofReal C * eLpNorm s ⊤ (volume.restrict Qnorm) < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨huTermTop, hsTermTop⟩
  have hsumReal :
      (ENNReal.ofReal C * eLpNorm u 2 (volume.restrict Qnorm) +
        ENNReal.ofReal C * eLpNorm s ⊤ (volume.restrict Qnorm)).toReal =
        C * ((eLpNorm u 2 (volume.restrict Qnorm)).toReal +
          (eLpNorm s ⊤ (volume.restrict Qnorm)).toReal) := by
    rw [ENNReal.toReal_add huTermTop.ne hsTermTop.ne,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hC,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]
    ring
  filter_upwards [hbound] with z hz
  have hz' := (ENNReal.ofReal_le_iff_le_toReal hsumTop.ne).1 hz
  rw [hsumReal] at hz'
  exact hz'

private theorem holderPositivePartNorm_le {x : ℝ} : ‖max x 0‖ ≤ ‖x‖ := by
  by_cases hx : 0 ≤ x
  · simp [max_eq_left hx]
  · have hx' : x < 0 := lt_of_not_ge hx
    simp [max_eq_right (le_of_lt hx')]

private theorem holderScaledNormMono {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u v : α → ℝ} {p : ℝ≥0∞} {q : ℝ}
    (hu : MemLp u p μ) (hv : MemLp v p μ)
    (hpoint : ∀ᵐ z ∂μ, ‖u z‖ ≤ ‖v z‖)
    (hscale : (eLpNorm v p μ).toReal ≤ q) :
    (eLpNorm u p μ).toReal ≤ q := by
  have hnorm := MeasureTheory.eLpNorm_mono_ae (p := p) hu.aestronglyMeasurable hpoint
  exact (ENNReal.toReal_mono hv.eLpNorm_ne_top hnorm).trans hscale

/-- **The boundedness step in the proof of the Hölder regularity of kinetic weak solutions**. -/
theorem holderInitialBound {d : ℕ} (hd : 0 < d) (lam Λ : ℝ) :
    let hD := GKEK.Internal.Regularity.measureToPointwiseTheorem (d := d) hd lam Λ
    let hDspec := Classical.choose_spec hD
    let hDδ := hDspec.2 (1 / 2) (by norm_num) (by norm_num)
    let μ : ℝ := Classical.choose hDδ
    let K : ℝ := 4 / μ
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
        (B : ℝ × GKEK.Phase d → GKEK.Pos d)
        (S f : ℝ × GKEK.Phase d → ℝ),
        CoefficientClass lam Λ A B S →
        GKEK.IsWeakSolution
          (GKEK.kineticOpenCylinder (d := d) 2 (by norm_num)
            (0, GKEK.Phase.mk 0 0)) A B S f →
        GKEK.IsKineticCylinderH (d := d) 2 (by norm_num)
          (0, GKEK.Phase.mk 0 0) f →
        let Q32 : Set (ℝ × GKEK.Phase d) :=
          GKEK.kineticCylinder (d := d) (3 / 2) (by norm_num)
            (0, GKEK.Phase.mk 0 0)
        let Q2 : Set (ℝ × GKEK.Phase d) :=
          GKEK.kineticCylinder (d := d) 2 (by norm_num)
            (0, GKEK.Phase.mk 0 0)
        let sourceNorm : ℝ :=
          (eLpNorm S ⊤ (volume.restrict Q2)).toReal
        let fNorm : ℝ :=
          (eLpNorm f 2 (volume.restrict Q2)).toReal
        ∃ M_f : ℝ, 0 ≤ M_f ∧
          (∀ᵐ z ∂volume.restrict Q32, |f z| ≤ M_f) ∧
          M_f ≤ C * (fNorm + sourceNorm) ∧
          let A₀ : ℝ := max (2 * M_f) (K * sourceNorm)
          (A₀ = 0 → ∃ fRep : ℝ × GKEK.Phase d → ℝ,
            ContinuousOn fRep (GKEK.kineticCylinder (d := d) 1 (by norm_num)
              (0, GKEK.Phase.mk 0 0)) ∧
            (∀ᵐ z ∂volume.restrict
              (GKEK.kineticCylinder (d := d) 1 (by norm_num)
                (0, GKEK.Phase.mk 0 0)), fRep z = f z) ∧
            ∀ z ∈ GKEK.kineticCylinder (d := d) 1 (by norm_num)
              (0, GKEK.Phase.mk 0 0), fRep z = 0) := by
  dsimp only
  classical
  let hD := GKEK.Internal.Regularity.measureToPointwiseTheorem (d := d) hd lam Λ
  let hDspec := Classical.choose_spec hD
  let hDδ := hDspec.2 (1 / 2) (by norm_num) (by norm_num)
  let μ : ℝ := Classical.choose hDδ
  let K : ℝ := 4 / μ
  let hDδspec := Classical.choose_spec hDδ
  have hμpos : 0 < μ := hDδspec.1
  have hμlt : μ < 1 := hDδspec.2.1
  let Λ₂ : ℝ := max Λ (2 * Λ)
  let hLocal := localUpperBound (d := d) hd lam Λ₂
    (3 / 4) 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let C₀ : ℝ := Classical.choose hLocal
  have hC₀ : 0 < C₀ := (Classical.choose_spec hLocal).1
  let p : ℝ := 2 ^ (-(2 * (d : ℝ) + 1))
  let C : ℝ := 4 * C₀ * max 1 p
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hp : 0 < p := by
    dsimp [p]
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hLocalBound := (Classical.choose_spec hLocal).2
  refine ⟨C, hC, ?_⟩
  intro A B S f hcoef hf hH
  let zero : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 0)
  let Q1 : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 1 (by norm_num) zero
  let Q32 : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) (3 / 2) (by norm_num) zero
  let Qthree : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) (3 / 4) (by norm_num) zero
  let Q2 : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 2 (by norm_num) zero
  let U2 : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticOpenCylinder (d := d) 2 (by norm_num) zero
  let U1 : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticOpenCylinder (d := d) 1 (by norm_num) zero
  let sourceNorm : ℝ := (eLpNorm S ⊤ (volume.restrict Q2)).toReal
  let fNorm : ℝ := (eLpNorm f 2 (volume.restrict Q2)).toReal
  let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
    GKEK.kolmogorovMul zero (GKEK.kineticDilation 2 (by norm_num) z)
  let Aρ : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d := fun z => A (Φ z)
  let Bρ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => (2 : ℝ) • B (Φ z)
  let Sρ : ℝ × GKEK.Phase d → ℝ := fun z => 2 ^ 2 * S (Φ z)
  let fρ : ℝ × GKEK.Phase d → ℝ := fun z => f (Φ z)
  let hPull := kineticPullback lam Λ 2 (by norm_num) zero A B S f hcoef hH
  rcases hPull with
    ⟨_, _, hcoefρ, _, _, hsolutionIff, hHρ, _, hFρMem, hFρNorm,
      hS2Mem, hSρMem, hSρNorm, _, hsmall⟩
  have hcoefρ' : CoefficientClass lam Λ₂ Aρ Bρ Sρ := by
    simpa [Λ₂, Φ, Aρ, Bρ, Sρ, zero] using hcoefρ
  have hsolutionIff' : GKEK.IsWeakSolution U2 A B S f ↔
      GKEK.IsWeakSolution U1 Aρ Bρ Sρ fρ := by
    simpa [U1, U2, Φ, Aρ, Bρ, Sρ, fρ, zero] using hsolutionIff
  have hsolutionρ : GKEK.IsWeakSolution U1 Aρ Bρ Sρ fρ := by
    exact hsolutionIff'.mp hf
  rcases hHρ with ⟨Gρ, hFρL2, hGρL2, hGρWeak⟩
  have hHρ' : GKEK.IsKineticCylinderH (d := d) 1 (by norm_num) zero fρ :=
    ⟨Gρ, hFρL2, hGρL2, hGρWeak⟩
  have hU1 : IsOpen U1 := hGρWeak.1
  rcases hsolutionρ with ⟨hsubρ, hsuperρ⟩
  have hspaceρ : fρ ∈ GKEK.HSpace U1 := ⟨Gρ, hGρWeak⟩
  have hnegρ : GKEK.IsWeakSubsolution U1 Aρ Bρ (fun z => -Sρ z)
      (fun z => -fρ z) :=
    ((weakClasses U1 hU1 lam Λ₂ Aρ Bρ Sρ hcoefρ').2.1 fρ hspaceρ).mp hsuperρ
  have hplus := holderPositivePartCylinderH lam Λ₂ 1 (by norm_num)
    zero Aρ Bρ Sρ fρ hcoefρ' hHρ' hsubρ
  have hcoefNeg := holderCoefficientClassNeg hcoefρ'
  have hHneg := holderNegCylinderH 1 (by norm_num) zero fρ hHρ'
  have hminus := holderPositivePartCylinderH lam Λ₂ 1 (by norm_num)
    zero Aρ Bρ (fun z => -Sρ z) (fun z => -fρ z) hcoefNeg hHneg hnegρ
  rcases hplus with ⟨hHplus, hsubPlus⟩
  rcases hminus with ⟨hHminus, hsubMinus⟩
  let fPlus : ℝ × GKEK.Phase d → ℝ := fun z => max (fρ z) 0
  let fMinus : ℝ × GKEK.Phase d → ℝ := fun z => max (-fρ z) 0
  let sPlus : ℝ × GKEK.Phase d → ℝ := fun z => |Sρ z|
  let sMinus : ℝ × GKEK.Phase d → ℝ := fun z => |-Sρ z|
  let hcoefPlus := holderCoefficientClassAbs hcoefρ'
  let hcoefMinus := holderCoefficientClassAbs hcoefNeg
  have hupperPlusENN := hLocalBound zero Aρ Bρ sPlus fPlus hcoefPlus
    hHplus hsubPlus (Filter.Eventually.of_forall fun _ => le_max_right _ _)
  have hupperMinusENN := hLocalBound zero Aρ Bρ sMinus fMinus hcoefMinus
    hHminus hsubMinus (Filter.Eventually.of_forall fun _ => le_max_right _ _)
  have hSplusMem : MemLp sPlus ⊤ (volume.restrict Q1) := by
    have h := hSρMem.norm
    simpa [sPlus, Real.norm_eq_abs, Φ, Sρ, Q1, zero] using h
  have hSminusMem : MemLp sMinus ⊤ (volume.restrict Q1) := by
    have h := hSρMem.neg.norm
    simpa [sMinus, Real.norm_eq_abs, Φ, Sρ, Q1, zero] using h
  have hupperPlusReal := holderENNRealBoundToReal Qthree Q1 C₀ fPlus sPlus hC₀.le
    (by simpa [fPlus] using (Classical.choose_spec hHplus).1) hSplusMem
    (by simpa [fPlus, sPlus, C₀, Qthree, Q1] using hupperPlusENN)
  have hupperMinusReal := holderENNRealBoundToReal Qthree Q1 C₀ fMinus sMinus hC₀.le
    (by simpa [fMinus] using (Classical.choose_spec hHminus).1) hSminusMem
    (by simpa [fMinus, sMinus, C₀, Qthree, Q1] using hupperMinusENN)
  let M_f : ℝ := C * (fNorm + sourceNorm)
  have hfnormNonneg : 0 ≤ fNorm := ENNReal.toReal_nonneg
  have hSNormNonneg : 0 ≤ sourceNorm := ENNReal.toReal_nonneg
  have hM_nonneg : 0 ≤ M_f := by
    dsimp [M_f]
    exact mul_nonneg hC.le (add_nonneg hfnormNonneg hSNormNonneg)
  have hFρNormReal :
      (eLpNorm fρ 2 (volume.restrict Q1)).toReal = p * fNorm := by
    simpa [p, fNorm, fρ, Φ, Q1, Q2, zero] using hFρNorm
  have hSρNormReal :
      (eLpNorm Sρ ⊤ (volume.restrict Q1)).toReal = 4 * sourceNorm := by
    calc
      _ = (2 : ℝ) ^ 2 * sourceNorm := by
        simpa [sourceNorm, Sρ, Φ, Q1, Q2, zero] using hSρNorm
      _ = 4 * sourceNorm := by norm_num
  have hFplusPoint : ∀ᵐ z ∂volume.restrict Q1,
      ‖fPlus z‖ ≤ ‖fρ z‖ :=
    Filter.Eventually.of_forall fun z => by
      simpa [fPlus] using (holderPositivePartNorm_le (x := fρ z))
  have hFminusPoint : ∀ᵐ z ∂volume.restrict Q1,
      ‖fMinus z‖ ≤ ‖fρ z‖ :=
    Filter.Eventually.of_forall fun z => by
      simpa [fMinus, norm_neg] using (holderPositivePartNorm_le (x := -fρ z))
  have hFplusNorm :
      (eLpNorm fPlus 2 (volume.restrict Q1)).toReal ≤ p * fNorm :=
    holderScaledNormMono (Classical.choose_spec hHplus).1 hFρMem
      hFplusPoint hFρNormReal.le
  have hFminusNorm :
      (eLpNorm fMinus 2 (volume.restrict Q1)).toReal ≤ p * fNorm :=
    holderScaledNormMono (Classical.choose_spec hHminus).1 hFρMem
      hFminusPoint hFρNormReal.le
  have hSplusPoint : ∀ᵐ z ∂volume.restrict Q1,
      ‖sPlus z‖ ≤ ‖Sρ z‖ :=
    Filter.Eventually.of_forall fun z => by simp [sPlus]
  have hSminusPoint : ∀ᵐ z ∂volume.restrict Q1,
      ‖sMinus z‖ ≤ ‖Sρ z‖ :=
    Filter.Eventually.of_forall fun z => by simp [sMinus]
  have hSplusNorm :
      (eLpNorm sPlus ⊤ (volume.restrict Q1)).toReal ≤ 4 * sourceNorm :=
    holderScaledNormMono hSplusMem hSρMem hSplusPoint hSρNormReal.le
  have hSminusNorm :
      (eLpNorm sMinus ⊤ (volume.restrict Q1)).toReal ≤ 4 * sourceNorm :=
    holderScaledNormMono hSminusMem hSρMem hSminusPoint hSρNormReal.le
  have hpBound : p ≤ 4 * max 1 p := by
    nlinarith [le_max_right 1 p, le_max_left 1 p]
  have hfourBound : 4 ≤ 4 * max 1 p := by
    nlinarith [le_max_left 1 p]
  have hcombinedBound :
      p * fNorm + 4 * sourceNorm ≤
        4 * max 1 p * (fNorm + sourceNorm) := by
    calc
      p * fNorm + 4 * sourceNorm ≤
          (4 * max 1 p) * fNorm + (4 * max 1 p) * sourceNorm :=
        add_le_add (mul_le_mul_of_nonneg_right hpBound hfnormNonneg)
          (mul_le_mul_of_nonneg_right hfourBound hSNormNonneg)
      _ = 4 * max 1 p * (fNorm + sourceNorm) := by ring
  have hplusRhsBound :
      C₀ * ((eLpNorm fPlus 2 (volume.restrict Q1)).toReal +
        (eLpNorm sPlus ⊤ (volume.restrict Q1)).toReal) ≤ M_f := by
    calc
      _ ≤ C₀ * (p * fNorm + 4 * sourceNorm) :=
        mul_le_mul_of_nonneg_left (add_le_add hFplusNorm hSplusNorm) hC₀.le
      _ ≤ C₀ * (4 * max 1 p * (fNorm + sourceNorm)) :=
        mul_le_mul_of_nonneg_left hcombinedBound hC₀.le
      _ = M_f := by simp [M_f, C]; ring
  have hminusRhsBound :
      C₀ * ((eLpNorm fMinus 2 (volume.restrict Q1)).toReal +
        (eLpNorm sMinus ⊤ (volume.restrict Q1)).toReal) ≤ M_f := by
    calc
      _ ≤ C₀ * (p * fNorm + 4 * sourceNorm) :=
        mul_le_mul_of_nonneg_left (add_le_add hFminusNorm hSminusNorm) hC₀.le
      _ ≤ C₀ * (4 * max 1 p * (fNorm + sourceNorm)) :=
        mul_le_mul_of_nonneg_left hcombinedBound hC₀.le
      _ = M_f := by simp [M_f, C]; ring
  have hplusPullBound : ∀ᵐ z ∂volume.restrict Qthree, fρ z ≤ M_f := by
    filter_upwards [hupperPlusReal] with z hz
    calc
      fρ z ≤ max (fρ z) 0 := le_max_left _ _
      _ = fPlus z := by rfl
      _ ≤ C₀ * ((eLpNorm fPlus 2 (volume.restrict Q1)).toReal +
          (eLpNorm sPlus ⊤ (volume.restrict Q1)).toReal) := by simpa [fPlus] using hz
      _ ≤ M_f := hplusRhsBound
  have hminusPullBound : ∀ᵐ z ∂volume.restrict Qthree, -fρ z ≤ M_f := by
    filter_upwards [hupperMinusReal] with z hz
    calc
      -fρ z ≤ max (-fρ z) 0 := le_max_left _ _
      _ = fMinus z := by rfl
      _ ≤ C₀ * ((eLpNorm fMinus 2 (volume.restrict Q1)).toReal +
          (eLpNorm sMinus ⊤ (volume.restrict Q1)).toReal) := by simpa [fMinus] using hz
      _ ≤ M_f := hminusRhsBound
  rcases hsmall (3 / 2) (by norm_num) (by norm_num) with
    ⟨_, _, _, _, _, _, _, hLevels⟩
  rcases hLevels M_f with ⟨hLevelUpper, hLevelLower⟩
  have hrad : (3 / 2 : ℝ) / 2 = 3 / 4 := by norm_num
  have hOrigUpper : ∀ᵐ z ∂volume.restrict Q32, f z ≤ M_f := by
    exact hLevelUpper.mpr (by simpa [Qthree, fρ, Φ, zero, hrad] using hplusPullBound)
  have hminusPullLower : ∀ᵐ z ∂volume.restrict Qthree, -M_f ≤ fρ z := by
    filter_upwards [hminusPullBound] with z hz
    linarith
  have hOrigLower : ∀ᵐ z ∂volume.restrict Q32, -M_f ≤ f z := by
    exact (hLevelLower (-M_f)).mpr
      (by simpa [Qthree, fρ, Φ, zero, hrad] using hminusPullLower)
  have hBound : ∀ᵐ z ∂volume.restrict Q32, |f z| ≤ M_f := by
    filter_upwards [hOrigLower, hOrigUpper] with z hlow hup
    exact (abs_le).2 ⟨hlow, hup⟩
  refine ⟨M_f, hM_nonneg, hBound, le_rfl, ?_⟩
  intro hA₀
  have h2Mle : 2 * M_f ≤ 0 := by
    calc
      2 * M_f ≤ max (2 * M_f) (K * sourceNorm) := le_max_left _ _
      _ = 0 := hA₀
  have hMzero : M_f = 0 := le_antisymm (by linarith) hM_nonneg
  have hzero32 : ∀ᵐ z ∂volume.restrict Q32, f z = 0 := by
    filter_upwards [hBound] with z hz
    have hz' : |f z| ≤ 0 := by simpa [hMzero] using hz
    exact abs_eq_zero.mp (le_antisymm hz' (abs_nonneg _))
  have hQsub : Q1 ⊆ Q32 := by
    exact holderCylinderMono (d := d) (r := 1) (R := 3 / 2)
      (by norm_num) (by norm_num) (by norm_num)
  have hzeroQ1 : ∀ᵐ z ∂volume.restrict Q1, f z = 0 :=
    ae_mono (Measure.restrict_mono hQsub le_rfl) hzero32
  refine ⟨fun _ => 0, continuousOn_const, ?_, ?_⟩
  · filter_upwards [hzeroQ1] with z hz
    exact hz.symm
  · intro z hz
    rfl

end GKEK.Internal.Regularity

end
