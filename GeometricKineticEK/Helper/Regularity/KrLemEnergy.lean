/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrLemRenorm
public import GeometricKineticEK.Helper.Regularity.KrSecSettingPullback
public import GeometricKineticEK.Helper.Regularity.KrPropEE

import Mathlib.MeasureTheory.Function.L2Space

/-! # Rescaled positive-part energy -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology TestFunction
open scoped ContDiff ENNReal

namespace GKEK.Internal.Regularity

private def energyMomentumDirection {d : ℕ} (i : Fin d) : ℝ × GKEK.Phase d :=
  (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))

private theorem energyGradPComponent {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d) :
    GKEK.gradP f z i = GKEK.spacetimeMomentumPartial f i z := by
  unfold GKEK.gradP GKEK.spacetimeMomentumPartial
  calc
    (gradient (fun p : GKEK.Pos d => f (z.1, GKEK.Phase.mk z.2.q p)) z.2.p) i =
        inner ℝ (gradient (fun p : GKEK.Pos d => f (z.1, GKEK.Phase.mk z.2.q p)) z.2.p)
          (EuclideanSpace.single i 1) := by
            rw [EuclideanSpace.inner_single_right]
            simp
    _ = fderiv ℝ (fun p : GKEK.Pos d => f (z.1, GKEK.Phase.mk z.2.q p)) z.2.p
        (EuclideanSpace.single i 1) := inner_gradient_left

private theorem energySpacetimePartialEqLineDeriv {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hφ : ContDiffAt ℝ 1 φ z) (i : Fin d) :
    lineDeriv ℝ φ z (energyMomentumDirection i) =
      GKEK.spacetimeMomentumPartial φ i z := by
  let ψ : GKEK.Pos d → ℝ := fun p => φ (z.1, GKEK.Phase.mk z.2.q p)
  have hPhase : ContDiff ℝ 1
      (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
    change ContDiff ℝ 1 (e.symm ∘ fun p : GKEK.Pos d => (z.2.q, p))
    exact e.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hmap : ContDiff ℝ 1
      (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) :=
    contDiff_const.prodMk hPhase
  have hphaseAt : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
    change WithLp.toLp 2 (WithLp.ofLp z.2) = z.2
    exact WithLp.toLp_ofLp 2 z.2
  have hmapAt : (z.1, GKEK.Phase.mk z.2.q z.2.p) = z := Prod.ext rfl hphaseAt
  have hφAt : ContDiffAt ℝ 1 φ (z.1, GKEK.Phase.mk z.2.q z.2.p) := by
    simpa [hmapAt] using hφ
  have hψ : DifferentiableAt ℝ ψ z.2.p :=
    (ContDiffAt.comp z.2.p hφAt hmap.contDiffAt).differentiableAt (by norm_num)
  have hpath : (fun t : ℝ => z + t • energyMomentumDirection i) =
      (fun t => (z.1, GKEK.Phase.mk z.2.q
        (z.2.p + t • EuclideanSpace.single i 1))) := by
    funext t
    apply Prod.ext
    · simp [energyMomentumDirection]
    · let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
      apply e.injective
      simp only [energyMomentumDirection, GKEK.Phase.mk, e,
        WithLp.prodContinuousLinearEquiv_apply, GKEK.Phase.q, GKEK.Phase.p]
      change (z.2 + t • GKEK.Phase.mk 0 (EuclideanSpace.single i 1)).ofLp = _
      rw [WithLp.ofLp_add, WithLp.ofLp_smul]
      simp only [GKEK.Phase.mk, WithLp.ofLp_toLp]
      apply Prod.ext <;> simp [Prod.smul_mk]
  have hcomp : (fun t : ℝ => φ (z + t • energyMomentumDirection i)) =
      (fun t => ψ (z.2.p + t • EuclideanSpace.single i 1)) := by
    funext t
    simp only [ψ]
    rw [congrFun hpath t]
  change deriv (fun t : ℝ => φ (z + t • energyMomentumDirection i)) 0 = _
  rw [hcomp]
  change lineDeriv ℝ ψ z.2.p (EuclideanSpace.single i 1) = _
  exact hψ.lineDeriv_eq_fderiv

set_option linter.style.haveILetI false in
private theorem energyLocallyIntegrableOfLocallyMemLp {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U)
    {f : ℝ × GKEK.Phase d → ℝ} (hf : GKEK.LocallyMemLpOn volume U f) :
    LocallyIntegrableOn f U volume := by
  apply (locallyIntegrableOn_iff
    (hs := ⟨U, Set.univ, hU, isClosed_univ, by simp⟩)).2
  intro K hKU hK
  letI instEnergyLocalFinite : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  exact (hf K hK hKU).integrable (by norm_num)

private theorem energyWeakGradientLine {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U)
    {f : ℝ × GKEK.Phase d → ℝ} {G : ℝ × GKEK.Phase d → GKEK.Pos d}
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn U f G) (i : Fin d) :
    TauCeti.HasWeakLineDerivOn volume ⟨U, hU⟩ f (fun z => G z i)
      (energyMomentumDirection i) := by
  have hfLoc := energyLocallyIntegrableOfLocallyMemLp hU hweak.2.2.1
  have hGCoord : GKEK.LocallyMemLpOn volume U (fun z => G z i) := by
    intro K hK hKU
    let coord : GKEK.Pos d →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have hproj := (hweak.2.2.2.1 K hK hKU).continuousLinearMap_comp coord
    simpa [coord, EuclideanSpace.proj, PiLp.proj_apply] using hproj
  have hGLoc := energyLocallyIntegrableOfLocallyMemLp hU hGCoord
  apply (TauCeti.hasWeakLineDerivOn_iff_testFunction
    (μ := volume) (Ω := ⟨U, hU⟩) (u := f) (u' := fun z => G z i)
    (v := energyMomentumDirection i)).2
  refine ⟨inferInstance, hfLoc, hGLoc, ?_⟩
  intro φ
  have hφ : GKEK.IsSmoothCompactTimePhaseTest (φ : ℝ × GKEK.Phase d → ℝ) :=
    ⟨φ.contDiff, φ.hasCompactSupport⟩
  have hid := hweak.2.2.2.2 φ hφ φ.tsupport_subset i
  have hid' :
      ∫ z in U, lineDeriv ℝ (φ : ℝ × GKEK.Phase d → ℝ) z
        (energyMomentumDirection i) * f z ∂volume =
        -∫ z in U, φ z * G z i ∂volume := by
    calc
      ∫ z in U, lineDeriv ℝ (φ : ℝ × GKEK.Phase d → ℝ) z
          (energyMomentumDirection i) * f z ∂volume =
          ∫ z in U, f z * GKEK.spacetimeMomentumPartial
            (φ : ℝ × GKEK.Phase d → ℝ) i z ∂volume := by
              apply setIntegral_congr_fun hU.measurableSet
              intro z hz
              calc
                lineDeriv ℝ (φ : ℝ × GKEK.Phase d → ℝ) z
                    (energyMomentumDirection i) * f z =
                    GKEK.spacetimeMomentumPartial
                      (φ : ℝ × GKEK.Phase d → ℝ) i z * f z := by
                      rw [energySpacetimePartialEqLineDeriv
                        (φ : ℝ × GKEK.Phase d → ℝ) z
                        (φ.contDiff.contDiffAt.of_le (by norm_num)) i]
                _ = f z * GKEK.spacetimeMomentumPartial
                      (φ : ℝ × GKEK.Phase d → ℝ) i z := by ring
      _ = -∫ z in U, G z i * φ z ∂volume := hid
      _ = -∫ z in U, φ z * G z i ∂volume := by
          congr 1
          apply setIntegral_congr_fun hU.measurableSet
          intro z hz
          ring
  calc
    ∫ z, lineDeriv ℝ (φ : ℝ × GKEK.Phase d → ℝ) z
        (energyMomentumDirection i) • f z ∂volume =
        ∫ z in U, lineDeriv ℝ (φ : ℝ × GKEK.Phase d → ℝ) z
          (energyMomentumDirection i) • f z ∂volume := by
            symm
            exact TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
              φ (energyMomentumDirection i)
    _ = -∫ z in U, φ z • (G z i) ∂volume := by simpa only [smul_eq_mul] using hid'
    _ = -∫ z, φ z • (G z i) ∂volume := by
        congr 1
        exact TauCeti.setIntegral_smul_eq_integral_smul
          (μ := volume) (Ω := ⟨U, hU⟩) (w := fun z => G z i) φ

private theorem energyWeakGradientAEUnique {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U)
    {f : ℝ × GKEK.Phase d → ℝ}
    {G₁ G₂ : ℝ × GKEK.Phase d → GKEK.Pos d}
    (hG₁ : GKEK.HasWeakMomentumGradientSpacetimeOn U f G₁)
    (hG₂ : GKEK.HasWeakMomentumGradientSpacetimeOn U f G₂) :
    G₁ =ᵐ[volume.restrict U] G₂ := by
  have hcoord (i : Fin d) : ∀ᵐ z ∂volume.restrict U, G₁ z i = G₂ z i :=
    (energyWeakGradientLine hU hG₁ i).ae_eq (energyWeakGradientLine hU hG₂ i)
  have hall : ∀ᵐ z ∂volume.restrict U, ∀ i : Fin d, G₁ z i = G₂ z i :=
    ae_all_iff.2 hcoord
  filter_upwards [hall] with z hz
  ext i
  exact hz i

private theorem energyIntegralEqOfSupportSubset {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {U V : Set α} (hVU : V ⊆ U)
    (hU : MeasurableSet U) (hV : MeasurableSet V)
    (f : α → ℝ) (hfsupp : Function.support f ⊆ V) :
    ∫ x in U, f x ∂μ = ∫ x in V, f x ∂μ := by
  rw [← integral_indicator hU, ← integral_indicator hV]
  congr 1
  funext x
  by_cases hx : x ∈ V
  · simp [hx, hVU hx]
  · have hfx : f x = 0 := by
      by_contra hne
      exact hx (hfsupp (Function.mem_support.2 hne))
    simp [hx, hfx]

private theorem energyWeakGradientRestrict {d : ℕ}
    {U V : Set (ℝ × GKEK.Phase d)} (hUV : V ⊆ U) (hV : IsOpen V)
    {f : ℝ × GKEK.Phase d → ℝ} {G : ℝ × GKEK.Phase d → GKEK.Pos d}
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn U f G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn V f G := by
  refine ⟨hV, hG.2.1.mono_measure (Measure.restrict_mono_set volume hUV), ?_, ?_, ?_⟩
  · intro K hK hKV
    exact hG.2.2.1 K hK (hKV.trans hUV)
  · intro K hK hKV
    exact hG.2.2.2.1 K hK (hKV.trans hUV)
  · intro φ hφ hφV i
    have htest := kinetic_test_derivative_supports hφ.1
    let T := fun z => GKEK.spacetimeMomentumPartial φ i z
    have hTsupp : Function.support (fun z => f z * T z) ⊆ V := by
      apply Function.support_subset_iff'.2
      intro z hzV
      have hgradZero : GKEK.gradP φ z = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hz
        exact hzV (hφV (htest.2.2 hz))
      have hTzero : T z = 0 := by
        dsimp [T]
        rw [← energyGradPComponent]
        simpa using congrArg (fun v : GKEK.Pos d => v i) hgradZero
      simp [hTzero]
    have hRsupp : Function.support (fun z => G z i * φ z) ⊆ V := by
      apply Function.support_subset_iff'.2
      intro z hzV
      have hφzero : φ z = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        exact fun hz => hzV (hφV hz)
      simp [hφzero]
    rw [← energyIntegralEqOfSupportSubset hUV hG.1.measurableSet hV.measurableSet _ hTsupp,
      ← energyIntegralEqOfSupportSubset hUV hG.1.measurableSet hV.measurableSet _ hRsupp]
    exact hG.2.2.2.2 φ hφ (hφV.trans hUV) i

private theorem energyWeakSubsolutionRestrict {d : ℕ}
    {U V : Set (ℝ × GKEK.Phase d)} (hUV : V ⊆ U) (hV : IsOpen V)
    {A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d}
    {B : ℝ × GKEK.Phase d → GKEK.Pos d} {S f : ℝ × GKEK.Phase d → ℝ}
    {G : ℝ × GKEK.Phase d → GKEK.Pos d}
    (hG : GKEK.WeakSubsolutionWithGradient U A B S f G) :
    GKEK.WeakSubsolutionWithGradient V A B S f G := by
  refine ⟨energyWeakGradientRestrict hUV hV hG.1, ?_⟩
  intro φ hφ hφV hφnonneg
  have htest := kinetic_test_derivative_supports hφ.1
  have hT : Function.support (fun z => f z * GKEK.kineticTransport φ z) ⊆ V := by
    apply Function.support_subset_iff'.2
    intro z hzV
    have hzero : GKEK.kineticTransport φ z = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      exact fun hz => hzV (hφV (htest.1.2 hz))
    simp [hzero]
  have hD : Function.support (fun z => inner ℝ (A z (G z)) (GKEK.gradP φ z)) ⊆ V := by
    apply Function.support_subset_iff'.2
    intro z hzV
    have hzero : GKEK.gradP φ z = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      exact fun hz => hzV (hφV (htest.2.2 hz))
    simp [hzero]
  have hR : Function.support
      (fun z => (inner ℝ (B z) (G z) + S z) * φ z) ⊆ V := by
    apply Function.support_subset_iff'.2
    intro z hzV
    have hzero : φ z = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      exact fun hz => hzV (hφV hz)
    simp [hzero]
  have hineq := hG.2 φ hφ (hφV.trans hUV) hφnonneg
  rw [← energyIntegralEqOfSupportSubset hUV hG.1.1.measurableSet hV.measurableSet _ hT,
    ← energyIntegralEqOfSupportSubset hUV hG.1.1.measurableSet hV.measurableSet _ hD,
    ← energyIntegralEqOfSupportSubset hUV hG.1.1.measurableSet hV.measurableSet _ hR]
  exact hineq

private theorem energyOpenCylinderIsOpen {d : ℕ} (R : ℝ) (hR : 0 < R) :
    IsOpen (GKEK.kineticOpenCylinder (d := d) R hR (0, GKEK.Phase.mk 0 0)) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.q‖) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => ‖(e z.2).1‖)
    exact continuous_norm.comp (continuous_fst.comp (e.continuous.comp continuous_snd))
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.p‖) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => ‖(e z.2).2‖)
    exact continuous_norm.comp (continuous_snd.comp (e.continuous.comp continuous_snd))
  have hOpen : IsOpen {z : ℝ × GKEK.Phase d |
      -R ^ 2 < z.1 ∧ z.1 < 0 ∧ ‖z.2.q‖ < R ^ 3 ∧ ‖z.2.p‖ < R} :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt hq continuous_const).inter (isOpen_lt hp continuous_const)))
  simpa [GKEK.kineticOpenCylinder, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hOpen

private theorem energyClosedCylinderMeasurable {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) :
    MeasurableSet (GKEK.kineticCylinder r hr z₀) := by
  simp only [GKEK.kineticCylinder, Set.ofPred_and]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt (by fun_prop [GKEK.Phase.q]) measurable_const).inter
        (measurableSet_lt (by fun_prop [GKEK.Phase.p]) measurable_const)))

private theorem energyClosedCylinderSubset {d : ℕ} {r R : ℝ} (hr : 0 < r)
    (hR : r ≤ R) :
    GKEK.kineticCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0) ⊆
      GKEK.kineticCylinder (d := d) R (lt_of_lt_of_le hr hR)
        (0, GKEK.Phase.mk 0 0) := by
  intro z hz
  have hz' : -r ^ 2 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.q‖ < r ^ 3 ∧ ‖z.2.p‖ < r := by
    simpa [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using hz
  rcases hz' with ⟨ht, ht', hq, hp⟩
  have hR2 : r ^ 2 ≤ R ^ 2 := by gcongr
  have hR3 : r ^ 3 ≤ R ^ 3 := by gcongr
  have hgoal : -R ^ 2 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.q‖ < R ^ 3 ∧ ‖z.2.p‖ < R := by
    exact ⟨by nlinarith, ht', lt_of_lt_of_le hq hR3, lt_of_lt_of_le hp hR⟩
  simpa [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using hgoal

private theorem energyOpenCylinderSubset {d : ℕ} {r R : ℝ} (hr : 0 < r)
    (hR : r ≤ R) :
    GKEK.kineticOpenCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0) ⊆
      GKEK.kineticOpenCylinder (d := d) R (lt_of_lt_of_le hr hR)
        (0, GKEK.Phase.mk 0 0) := by
  intro z hz
  have hz' : -r ^ 2 < z.1 ∧ z.1 < 0 ∧ ‖z.2.q‖ < r ^ 3 ∧ ‖z.2.p‖ < r := by
    simpa [GKEK.kineticOpenCylinder, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using hz
  rcases hz' with ⟨ht, ht', hq, hp⟩
  have hR2 : r ^ 2 ≤ R ^ 2 := by gcongr
  have hR3 : r ^ 3 ≤ R ^ 3 := by gcongr
  have hgoal : -R ^ 2 < z.1 ∧ z.1 < 0 ∧ ‖z.2.q‖ < R ^ 3 ∧ ‖z.2.p‖ < R := by
    exact ⟨by nlinarith, ht', lt_of_lt_of_le hq hR3, lt_of_lt_of_le hp hR⟩
  simpa [GKEK.kineticOpenCylinder, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using hgoal

private theorem energyCylinderHRestrict {d : ℕ} {r R : ℝ} (hr : 0 < r)
    (hR : r ≤ R) (f : ℝ × GKEK.Phase d → ℝ)
    (hH : GKEK.IsKineticCylinderH (d := d) R (lt_of_lt_of_le hr hR)
      (0, GKEK.Phase.mk 0 0) f) :
    GKEK.IsKineticCylinderH (d := d) r hr (0, GKEK.Phase.mk 0 0) f := by
  rcases hH with ⟨G, hf, hG, hweak⟩
  have hclosed := energyClosedCylinderSubset (d := d) hr hR
  have hopen := energyOpenCylinderSubset (d := d) hr hR
  exact ⟨G,
    hf.mono_measure (Measure.restrict_mono hclosed le_rfl),
    hG.mono_measure (Measure.restrict_mono hclosed le_rfl),
    energyWeakGradientRestrict hopen (energyOpenCylinderIsOpen r hr) hweak⟩

private theorem energyCoefficientClassPosSource {d : ℕ} {lam Λ : ℝ}
    {A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d}
    {B : ℝ × GKEK.Phase d → GKEK.Pos d} {S : ℝ × GKEK.Phase d → ℝ}
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S) :
    GKEK.Internal.Regularity.CoefficientClass lam Λ A B (fun z => max (S z) 0) := by
  rcases hcoef with ⟨hlam, hlamΛ, hA, hB, hS, hbounds, hSbound⟩
  refine ⟨hlam, hlamΛ, hA, hB, hS.max measurable_const, hbounds, ?_⟩
  change MemLp (fun z => max (S z) 0) ⊤ (volume.restrict Set.univ)
  apply hSbound.norm.of_le
  · exact (hS.max measurable_const).aestronglyMeasurable
  · filter_upwards with z
    by_cases hz : 0 ≤ S z
    · simp [hz, Real.norm_eq_abs]
    · have hneg : S z < 0 := lt_of_not_ge hz
      simp [Real.norm_eq_abs, max_eq_right (le_of_lt hneg)]

private theorem energyOpenCylinderPullbackCentered {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ) :
    (fun z => GKEK.kolmogorovMul (0, GKEK.Phase.mk 0 0)
      (GKEK.kineticDilation ρ hρ z)) ⁻¹'
        GKEK.kineticOpenCylinder ρ hρ (0, GKEK.Phase.mk 0 0) =
      GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0) := by
  ext z
  simp only [Set.mem_preimage]
  simp only [GKEK.kineticOpenCylinder, GKEK.kolmogorovMul,
    GKEK.kineticDilation, GKEK.Phase.q, WithLp.ofLp_fst,
    GKEK.Phase.p, WithLp.ofLp_snd, GKEK.Phase.mk,
    WithLp.toLp_fst, WithLp.toLp_snd, Set.mem_ofPred_eq,
    zero_sub, sub_zero, smul_zero, zero_add, add_zero, one_pow]
  constructor
  · rintro ⟨ht, htop, hq, hp⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hp2 : 0 < ρ ^ 2 := pow_pos hρ 2
      have hmul : ρ ^ 2 * (-1) < ρ ^ 2 * z.1 := by nlinarith
      exact lt_of_mul_lt_mul_left hmul (le_of_lt hp2)
    · have hp2 : 0 < ρ ^ 2 := pow_pos hρ 2
      have hmul : ρ ^ 2 * z.1 < ρ ^ 2 * 0 := by simpa using htop
      exact lt_of_mul_lt_mul_left hmul (le_of_lt hp2)
    · have hρ3 := pow_pos hρ 3
      have hq0 : ‖ρ ^ 3 • WithLp.fst z.2‖ < ρ ^ 3 := by
        simpa only [zero_add, add_zero] using hq
      have hq' : ρ ^ 3 * ‖WithLp.fst z.2‖ < ρ ^ 3 * 1 := by
        simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hρ3, mul_one] using hq0
      have hqnorm := lt_of_mul_lt_mul_left hq' (le_of_lt hρ3)
      simpa using hqnorm
    · have hp' : ρ * ‖WithLp.snd z.2‖ < ρ * 1 := by
        simpa only [zero_add, norm_smul, Real.norm_eq_abs, abs_of_pos hρ, mul_one] using hp
      have hpnorm := lt_of_mul_lt_mul_left hp' (le_of_lt hρ)
      simpa using hpnorm
  · rintro ⟨ht, htop, hq, hp⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hρ2 := pow_pos hρ 2
      have hmul : ρ ^ 2 * (-1) < ρ ^ 2 * z.1 :=
        mul_lt_mul_of_pos_left ht hρ2
      simpa using hmul
    · have hρ2 := pow_pos hρ 2
      have hmul : ρ ^ 2 * z.1 < ρ ^ 2 * 0 := mul_lt_mul_of_pos_left htop hρ2
      simpa using hmul
    · have hρ3 := pow_pos hρ 3
      have hq' : ρ ^ 3 * ‖WithLp.fst z.2‖ < ρ ^ 3 * 1 :=
        mul_lt_mul_of_pos_left (by simpa only [one_pow] using hq) hρ3
      simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hρ3, mul_one] using hq'
    · have hp' : ρ * ‖WithLp.snd z.2‖ < ρ * 1 := mul_lt_mul_of_pos_left hp hρ
      simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hρ] using hp'

private theorem energyCenteredPullbackCompose {d : ℕ} (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) :
    (fun z : ℝ × GKEK.Phase d => GKEK.kolmogorovMul (0, GKEK.Phase.mk 0 0)
      (GKEK.kineticDilation a ha
        (GKEK.kolmogorovMul (0, GKEK.Phase.mk 0 0)
          (GKEK.kineticDilation b hb z)))) =
      (fun z : ℝ × GKEK.Phase d => GKEK.kolmogorovMul (0, GKEK.Phase.mk 0 0)
        (GKEK.kineticDilation (a * b) (mul_pos ha hb) z)) := by
  funext z
  have hzeroMul : ∀ w : ℝ × GKEK.Phase d,
      GKEK.kolmogorovMul (0, GKEK.Phase.mk 0 0) w = w := by
    intro w
    apply Prod.ext
    · simp [GKEK.kolmogorovMul]
    · let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
      apply e.injective
      simp [GKEK.kolmogorovMul, GKEK.Phase.mk, GKEK.Phase.q,
        GKEK.Phase.p, e]
      rfl
  simp only [hzeroMul]
  apply Prod.ext
  · simp [GKEK.kineticDilation]
    ring
  · let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
    apply e.injective
    simp only [GKEK.kineticDilation, GKEK.Phase.mk, e,
      WithLp.prodContinuousLinearEquiv_apply]
    simp only [GKEK.Phase.q, GKEK.Phase.p, smul_smul]
    apply Prod.ext
    · rw [show a ^ 3 * b ^ 3 = (a * b) ^ 3 by ring]
    · rfl

private theorem energyAEAbsLeTopNorm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : MemLp f ⊤ μ) {M : ℝ}
    (hM : (eLpNorm f ⊤ μ).toReal ≤ M) : ∀ᵐ x ∂μ, |f x| ≤ M := by
  have hfinite : eLpNorm f ⊤ μ ≠ ⊤ := hf.eLpNorm_lt_top.ne
  have hM0 : 0 ≤ M := le_trans ENNReal.toReal_nonneg hM
  have hess : eLpNormEssSup f μ ≤ ENNReal.ofReal M := by
    calc
      eLpNormEssSup f μ ≤ eLpNorm f ⊤ μ := eLpNormEssSup_le_eLpNorm_top
      _ = ENNReal.ofReal (eLpNorm f ⊤ μ).toReal := (ENNReal.ofReal_toReal hfinite).symm
      _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal hM
  filter_upwards [ae_le_eLpNormEssSup (f := f)] with x hx
  have hval : ENNReal.ofReal |f x| ≤ ENNReal.ofReal M := by
    simpa only [Real.eNorm_eq_ofReal_abs] using hx.trans hess
  exact (ENNReal.ofReal_le_ofReal_iff hM0).1 hval

private theorem energyL2NormToRealSqrt {α F : Type*} [MeasurableSpace α]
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

set_option linter.style.haveILetI false in
set_option maxHeartbeats 400000 in
-- The nested pullback and energy estimates require this limit for elaboration.
/-- The rescaled energy bound. The positive-part gradient satisfies the scale-correct energy bound
on every sufficiently small centered cylinder. -/
theorem rescaledPositivePartEnergy {d : ℕ} (lam Λ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, (hr : 0 < r) → (hr20 : r ≤ 1 / 20) →
      ∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
        (B : ℝ × GKEK.Phase d → GKEK.Pos d)
        (S f : ℝ × GKEK.Phase d → ℝ),
        GKEK.Internal.Regularity.CoefficientClass lam Λ A B S →
        GKEK.IsKineticCylinderH (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0) f →
        (∃ G, GKEK.WeakSubsolutionWithGradient
          (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
            (0, GKEK.Phase.mk 0 0)) A B S f G) →
        (∀ᵐ z ∂volume.restrict
          (GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num)
            (0, GKEK.Phase.mk 0 0)), f z ≤ 1) →
        r ^ 2 * (eLpNorm S ⊤ (volume.restrict
          (GKEK.kineticCylinder (d := d) 1 (by norm_num)
            (0, GKEK.Phase.mk 0 0)))).toReal ≤ 1 →
        ∃ Gplus, GKEK.HasWeakMomentumGradientSpacetimeOn
          (GKEK.kineticOpenCylinder (5 * r) (by nlinarith [hr])
            (0, GKEK.Phase.mk 0 0)) (fun z => max (f z) 0) Gplus ∧
          eLpNorm Gplus 2 (volume.restrict
            (GKEK.kineticCylinder (5 * r) (by nlinarith [hr])
              (0, GKEK.Phase.mk 0 0))) ≤ ENNReal.ofReal (C * r ^ (2 * d)) := by
  rcases energyEstimate (d := d) lam Λ with ⟨CE, hCE, hEnergy⟩
  let zero : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 0)
  let Q1 : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 1 (by norm_num) zero
  let Qhalf : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num) zero
  have hQ1data := GKEK.Internal.Regularity.centered_kinetic_cylinder_measure
    (d := d) 1 (by norm_num)
  have hVnonneg : 0 ≤ (volume Q1).toReal := ENNReal.toReal_nonneg
  let V : ℝ := (volume Q1).toReal
  let E : ℝ := CE * (85 / 4) * (V * (1 + (15 / 2) ^ 2) + 1)
  let C : ℝ := (15 / 2) ^ (2 * d) * Real.sqrt E
  have hEpos : 0 < E := by
    dsimp [E]
    have hV : 0 ≤ V := hVnonneg
    positivity
  have hCpos : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hCpos, ?_⟩
  intro r hr hr20 A B S f hcoef hH hsubExists hfBound hSourceBound
  let U1 : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticOpenCylinder (d := d) 1 (by norm_num) zero
  let Splus : ℝ × GKEK.Phase d → ℝ := fun z => max (S z) 0
  let fplus : ℝ × GKEK.Phase d → ℝ := fun z => max (f z) 0
  have hQ1meas : MeasurableSet Q1 :=
    energyClosedCylinderMeasurable 1 (by norm_num) zero
  have hQhalfmeas : MeasurableSet Qhalf :=
    energyClosedCylinderMeasurable (1 / 2) (by norm_num) zero
  have hU1open : IsOpen U1 := energyOpenCylinderIsOpen 1 (by norm_num)
  rcases hH with ⟨GH, hfL2, hGHL2, hweakH⟩
  rcases hsubExists with ⟨Gsub, hsub⟩
  have hpositive := positivePartSubsolution U1 hU1open lam Λ A B S f hcoef
    ⟨Gsub, hsub⟩
  rcases hpositive with ⟨G₀, Gplus, hsub₀, hweakPlus, hplusFormula,
    hsubPlus, _⟩
  have hcenterOpenClosed :=
    GKEK.Internal.Regularity.centered_kinetic_cylinder_measure (d := d) 1 (by norm_num)
  have hOpenEqQ1 : volume.restrict U1 = volume.restrict Q1 := by
    simpa [U1, Q1, zero] using hcenterOpenClosed.1
  have hGHopen : MemLp GH 2 (volume.restrict U1) := by
    rw [hOpenEqQ1]
    exact hGHL2
  have hgradUnique : GH =ᵐ[volume.restrict U1] G₀ :=
    energyWeakGradientAEUnique hU1open hweakH hsub₀.1
  have hgradUniqueClosed : G₀ =ᵐ[volume.restrict Q1] GH := by
    simpa only [hOpenEqQ1] using hgradUnique.symm
  have hG₀L2 : MemLp G₀ 2 (volume.restrict Q1) :=
    (memLp_congr_ae hgradUniqueClosed).mpr hGHL2
  have hGplusMeas : AEStronglyMeasurable Gplus (volume.restrict Q1) := by
    rw [← hOpenEqQ1]
    exact hweakPlus.2.1
  have hplusFormulaClosed : ∀ᵐ z ∂volume.restrict Q1,
      Gplus z = (if 0 < f z then G₀ z else 0) := by
    simpa only [hOpenEqQ1] using hplusFormula
  have hGplusL2 : MemLp Gplus 2 (volume.restrict Q1) := by
    apply hG₀L2.of_le hGplusMeas
    filter_upwards [hplusFormulaClosed] with z hz
    rw [hz]
    split_ifs <;> simp
  have hfplusMeas : AEStronglyMeasurable fplus (volume.restrict Q1) :=
    (continuous_id.max continuous_const).comp_aestronglyMeasurable
      hfL2.aestronglyMeasurable
  have hfplusL2 : MemLp fplus 2 (volume.restrict Q1) := by
    apply hfL2.of_le hfplusMeas
    filter_upwards with z
    by_cases hz : 0 ≤ f z
    · simp [fplus, hz, Real.norm_eq_abs]
    · have hz' : f z < 0 := lt_of_not_ge hz
      simp [fplus, Real.norm_eq_abs, max_eq_right (le_of_lt hz')]
  have hU1subOpen : U1 ⊆ GKEK.kineticOpenCylinder 1 (by norm_num) zero := by
    rfl
  have hweakPlusOne : GKEK.HasWeakMomentumGradientSpacetimeOn U1 fplus Gplus := by
    simpa [U1, fplus] using hweakPlus
  have hplusH : GKEK.IsKineticCylinderH (d := d) 1 (by norm_num) zero fplus :=
    ⟨Gplus, hfplusL2, hGplusL2, hweakPlusOne⟩
  let ρ : ℝ := (15 / 2) * r
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρhalf : ρ ≤ 1 / 2 := by
    dsimp [ρ]
    nlinarith [hr20]
  have hρone : ρ ≤ 1 := by linarith
  have h5r : 0 < 5 * r := by positivity
  have h5rle1 : 5 * r ≤ 1 := by nlinarith [hr20]
  have hQρsubset :
      GKEK.kineticCylinder ρ hρ zero ⊆ Qhalf := by
    have hρle : ρ ≤ 1 / 2 := hρhalf
    simpa [Qhalf] using
      energyClosedCylinderSubset (d := d) hρ hρle
  have hQρQ1 : GKEK.kineticCylinder ρ hρ zero ⊆ Q1 := by
    simpa [Q1] using energyClosedCylinderSubset (d := d) hρ hρone
  have hUρsubset :
      GKEK.kineticOpenCylinder ρ hρ zero ⊆ U1 := by
    have hρle : ρ ≤ 1 := hρone
    simpa [U1] using energyOpenCylinderSubset (d := d) hρ hρle
  have hplusHρ := energyCylinderHRestrict (d := d) hρ hρone fplus hplusH
  let Φρ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
    GKEK.kolmogorovMul zero (GKEK.kineticDilation ρ hρ z)
  let fρ : ℝ × GKEK.Phase d → ℝ := fun z => fplus (Φρ z)
  let Gρ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => ρ • Gplus (Φρ z)
  let Aρ : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d :=
    fun z => A (Φρ z)
  let Bρ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => ρ • B (Φρ z)
  let Sρ : ℝ × GKEK.Phase d → ℝ := fun z => ρ ^ 2 * Splus (Φρ z)
  have hFρ : MemLp fρ 2 (volume.restrict Q1) := by
    rcases pullbackCylinderH ρ hρ zero fplus hplusHρ with
      ⟨_, hFρ, _, _⟩
    simpa [fρ, Φρ, Q1] using hFρ
  have hGplusQρ : MemLp Gplus 2
      (volume.restrict (GKEK.kineticCylinder ρ hρ zero)) :=
    hGplusL2.mono_measure (Measure.restrict_mono hQρQ1 le_rfl)
  have hweakPlusρ : GKEK.HasWeakMomentumGradientSpacetimeOn
      (GKEK.kineticOpenCylinder ρ hρ zero) fplus Gplus :=
    energyWeakGradientRestrict hUρsubset (energyOpenCylinderIsOpen ρ hρ) hweakPlusOne
  rcases pullbackWeakMomentumGradient ρ hρ zero fplus Gplus hGplusQρ hweakPlusρ with
    ⟨hweakρ, hGρL2, _⟩
  have hweakρ' : GKEK.HasWeakMomentumGradientSpacetimeOn
      (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num) zero) fρ Gρ := by
    simpa [fρ, Gρ, Φρ] using hweakρ
  have hGρL2' : MemLp Gρ 2 (volume.restrict Q1) := by
    simpa [Gρ, Φρ, Q1] using hGρL2
  have hHρ : GKEK.IsKineticCylinderH (d := d) 1 (by norm_num) zero fρ :=
    ⟨Gρ, hFρ, hGρL2', hweakρ'⟩
  have hcoefPlus := energyCoefficientClassPosSource hcoef
  have hcoefPull := pullbackCoefficientClass lam Λ ρ hρ zero A B Splus hcoefPlus
  have hΛpos : 0 < Λ := lt_of_lt_of_le hcoef.1 hcoef.2.1
  have hρΛ : ρ * Λ ≤ Λ := by nlinarith [hρone]
  have hmaxΛ : max Λ (ρ * Λ) = Λ := max_eq_left hρΛ
  have hcoefρ : GKEK.Internal.Regularity.CoefficientClass lam Λ Aρ Bρ Sρ := by
    simpa [Aρ, Bρ, Sρ, Splus, Φρ, hmaxΛ] using hcoefPull
  have hsubPlusρ := energyWeakSubsolutionRestrict hUρsubset
    (energyOpenCylinderIsOpen ρ hρ) hsubPlus
  have hsubPull := pullbackWeakSubsolutionOn ρ hρ zero
    (GKEK.kineticOpenCylinder ρ hρ zero) lam Λ A B Splus fplus hcoefPlus Gplus
    hsubPlusρ
  have hsubρ : GKEK.WeakSubsolutionWithGradient
      (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num) zero)
      Aρ Bρ Sρ fρ Gρ := by
    dsimp only at hsubPull
    rw [energyOpenCylinderPullbackCentered] at hsubPull
    simpa [U1, Aρ, Bρ, Sρ, Splus, fρ, fplus, Gρ, Φρ] using hsubPull
  have hSρpack := pullbackCylinderSourceTop ρ hρ zero A B Splus lam Λ hcoefPlus
  rcases hSρpack with ⟨hSplusQρ, hSρTop, hSρNorm⟩
  have hSglobal : MemLp S ⊤ volume := by
    simpa [GKEK.EssentiallyBoundedOn] using hcoef.2.2.2.2.2.2
  have hS1top : MemLp S ⊤ (volume.restrict Q1) :=
    hSglobal.mono_measure Measure.restrict_le_self
  have hSplusmono : (eLpNorm Splus ⊤
      (volume.restrict (GKEK.kineticCylinder ρ hρ zero))).toReal ≤
      (eLpNorm S ⊤ (volume.restrict Q1)).toReal := by
    have hpoint : ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder ρ hρ zero),
        ‖Splus z‖ ≤ ‖S z‖ := by
      filter_upwards with z
      by_cases hz : 0 ≤ S z
      · simp [Splus, hz, Real.norm_eq_abs]
      · have hneg : S z < 0 := lt_of_not_ge hz
        simp [Splus, Real.norm_eq_abs, max_eq_right (le_of_lt hneg)]
    have hSplusMemLp : MemLp Splus ⊤
        (volume.restrict (GKEK.kineticCylinder ρ hρ zero)) := hSplusQρ
    have hnorm : eLpNorm Splus ⊤
        (volume.restrict (GKEK.kineticCylinder ρ hρ zero)) ≤
        eLpNorm S ⊤ (volume.restrict (GKEK.kineticCylinder ρ hρ zero)) := by
      exact eLpNorm_mono_ae (p := ⊤) hSplusMemLp.aestronglyMeasurable hpoint
    apply ENNReal.toReal_mono hS1top.eLpNorm_lt_top.ne
    exact hnorm.trans (eLpNorm_mono_measure S
      (Measure.restrict_mono hQρQ1 le_rfl))
  have hS1Bound : (eLpNorm S ⊤ (volume.restrict Q1)).toReal ≤ r⁻¹ ^ 2 := by
    calc
      (eLpNorm S ⊤ (volume.restrict Q1)).toReal ≤ 1 / (r ^ 2) := by
        rw [le_div_iff₀ (sq_pos_of_pos hr)]
        nlinarith [hSourceBound]
      _ = r⁻¹ ^ 2 := by field_simp
  have hSρBound : (eLpNorm Sρ ⊤ (volume.restrict Q1)).toReal ≤ (15 / 2) ^ 2 := by
    rw [hSρNorm]
    calc
      ρ ^ 2 * (eLpNorm Splus ⊤
          (volume.restrict (GKEK.kineticCylinder ρ hρ zero))).toReal ≤
          ρ ^ 2 * (eLpNorm S ⊤ (volume.restrict Q1)).toReal :=
        mul_le_mul_of_nonneg_left hSplusmono (sq_nonneg ρ)
      _ ≤ ρ ^ 2 * (r⁻¹ ^ 2) :=
        mul_le_mul_of_nonneg_left hS1Bound (sq_nonneg ρ)
      _ = (15 / 2) ^ 2 := by
        dsimp [ρ]
        field_simp
  have hSρAbsBound := energyAEAbsLeTopNorm hSρTop hSρBound
  have hfBoundGlobal : ∀ᵐ z ∂volume, z ∈ Qhalf → f z ≤ 1 :=
    (ae_restrict_iff' hQhalfmeas).1 hfBound
  have hΦρmeas : Measurable Φρ := by
    dsimp [Φρ]
    fun_prop [GKEK.kolmogorovMul, GKEK.kineticDilation,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hΦρqmp : QuasiMeasurePreserving Φρ volume volume := by
    refine ⟨hΦρmeas.aemeasurable, ?_⟩
    rw [pullbackMapVolume ρ hρ zero]
    exact Measure.smul_absolutelyContinuous
  have hfBoundMap : ∀ᵐ z ∂Measure.map Φρ volume,
      z ∈ Qhalf → f z ≤ 1 :=
    hfBoundGlobal.filter_mono
      (Measure.ae_le_iff_absolutelyContinuous.mpr hΦρqmp.absolutelyContinuous)
  have hfBoundPullGlobal : ∀ᵐ z ∂volume,
      Φρ z ∈ Qhalf → f (Φρ z) ≤ 1 :=
    (Measure.tendsto_ae_map hΦρmeas.aemeasurable).eventually hfBoundMap
  have hfρBound : ∀ᵐ z ∂volume.restrict Q1, fρ z ≤ 1 := by
    apply (ae_restrict_iff' hQ1meas).2
    filter_upwards [hfBoundPullGlobal] with z hz hzQ1
    have hzQρ : Φρ z ∈ GKEK.kineticCylinder ρ hρ zero := by
      have : z ∈ Φρ ⁻¹' GKEK.kineticCylinder ρ hρ zero := by
        rw [show Φρ = fun z => GKEK.kolmogorovMul zero
          (GKEK.kineticDilation ρ hρ z) by rfl,
          pullbackCylinderPreimage]
        exact hzQ1
      exact this
    have hzQhalf := hQρsubset hzQρ
    change max (f (Φρ z)) 0 ≤ 1
    exact max_le (hz hzQhalf) (by norm_num)
  have hnonnegρ : ∀ᵐ z ∂volume.restrict Q1, 0 ≤ fρ z :=
    ae_of_all _ fun z => le_max_right _ _
  let s : ℝ := 2 / 3
  have hs : 0 < s := by norm_num [s]
  have hsle1 : s ≤ 1 := by norm_num [s]
  let Qs : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) s hs zero
  let Us : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticOpenCylinder (d := d) s hs zero
  have hQsQ1 : Qs ⊆ Q1 := by
    simpa [Qs, Q1] using energyClosedCylinderSubset (d := d) hs hsle1
  have hUsU1 : Us ⊆ GKEK.kineticOpenCylinder 1 (by norm_num) zero := by
    simpa [Us, U1] using energyOpenCylinderSubset (d := d) hs hsle1
  have hGρQs : MemLp Gρ 2 (volume.restrict Qs) :=
    hGρL2'.mono_measure (Measure.restrict_mono hQsQ1 le_rfl)
  have hweakρs := energyWeakGradientRestrict hUsU1
    (energyOpenCylinderIsOpen s hs) hweakρ'
  have henergy := hEnergy s 1 hs (by norm_num [s]) zero Aρ Bρ Sρ fρ Gρ
    hcoefρ hHρ hsubρ hnonnegρ
  let K : ℝ := (15 / 2) ^ 2
  have hKnonneg : 0 ≤ K := by dsimp [K]; positivity
  have hIntegrandBound : ∀ᵐ z ∂volume.restrict Q1,
      fρ z ^ 2 + fρ z * |Sρ z| ≤ 1 + K := by
    filter_upwards [hfρBound, hSρAbsBound] with z hfz hSz
    have hfnn : 0 ≤ fρ z := le_max_right _ _
    have hsq : fρ z ^ 2 ≤ 1 := by nlinarith [sq_nonneg (fρ z - 1)]
    have hprod : fρ z * |Sρ z| ≤ K := by
      change |Sρ z| ≤ K at hSz
      calc
        fρ z * |Sρ z| ≤ 1 * K :=
          mul_le_mul hfz hSz (abs_nonneg _) (by norm_num)
        _ = K := one_mul K
    nlinarith
  haveI instEnergyQ1Finite : IsFiniteMeasure (volume.restrict Q1) :=
    ⟨by simpa [Q1] using hQ1data.2⟩
  have hFρSqInt : Integrable (fun z => fρ z ^ 2) (volume.restrict Q1) := by
    have h := hFρ.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hSρ2 : MemLp Sρ 2 (volume.restrict Q1) :=
    hSρTop.mono_exponent (by norm_num)
  have hFρProdInt : Integrable (fun z => fρ z * |Sρ z|)
      (volume.restrict Q1) := by
    exact hFρ.integrable_mul hSρ2.abs
  have hIntegrandInt : Integrable
      (fun z => fρ z ^ 2 + fρ z * |Sρ z|) (volume.restrict Q1) :=
    hFρSqInt.add hFρProdInt
  have hConstInt : Integrable (fun _ : ℝ × GKEK.Phase d => 1 + K)
      (volume.restrict Q1) := integrable_const _
  have hIntegralBound :
      ∫ z in Q1, fρ z ^ 2 + fρ z * |Sρ z| ∂volume ≤ V * (1 + K) := by
    calc
      ∫ z in Q1, fρ z ^ 2 + fρ z * |Sρ z| ∂volume ≤
          ∫ z in Q1, (1 + K) ∂volume :=
        integral_mono_ae hIntegrandInt hConstInt hIntegrandBound
      _ = V * (1 + K) := by simp [V, Q1, integral_const, Measure.real]
  have hfactor :
      1 + (1 - s)⁻¹ ^ 2 + 1 / ((1 - s) * s ^ 2) + 1 / ((1 - s) * s) =
        85 / 4 := by norm_num [s]
  have henergyFixed : ∫ z in Qs, ‖Gρ z‖ ^ 2 ∂volume ≤
      CE * (85 / 4) * (∫ z in Q1,
        fρ z ^ 2 + fρ z * |Sρ z| ∂volume) := by
    rw [hfactor] at henergy
    simpa [Qs, Q1, zero] using henergy
  have henergyQ : ∫ z in Qs, ‖Gρ z‖ ^ 2 ∂volume ≤ E := by
    calc
      ∫ z in Qs, ‖Gρ z‖ ^ 2 ∂volume ≤
          CE * (85 / 4) * (∫ z in Q1,
            fρ z ^ 2 + fρ z * |Sρ z| ∂volume) := henergyFixed
      _ ≤ CE * (85 / 4) * (V * (1 + K)) := by
        gcongr
      _ ≤ E := by
        dsimp [E, K]
        nlinarith [hCE]
  have hGρnorm : (eLpNorm Gρ 2 (volume.restrict Qs)).toReal ≤ Real.sqrt E := by
    rw [energyL2NormToRealSqrt Gρ hGρQs]
    exact Real.sqrt_le_sqrt henergyQ
  let Φs : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
    GKEK.kolmogorovMul zero (GKEK.kineticDilation s hs z)
  let Gnested : ℝ × GKEK.Phase d → GKEK.Pos d :=
    fun z => s • Gρ (Φs z)
  rcases pullbackWeakMomentumGradient s hs zero fρ Gρ hGρQs hweakρs with
    ⟨hweakNested, hGnestedL2, hGnestedNorm⟩
  have hGnestedL2' : MemLp Gnested 2 (volume.restrict Q1) := by
    simpa [Gnested, Φs, Q1] using hGnestedL2
  have hGnestedNorm' : (eLpNorm Gnested 2
      (volume.restrict Q1)).toReal =
      s ^ (-(2 * (d : ℝ))) *
        (eLpNorm Gρ 2 (volume.restrict Qs)).toReal := by
    simpa [Gnested, Φs, Q1, Qs, s] using hGnestedNorm
  have hweakNested' : GKEK.HasWeakMomentumGradientSpacetimeOn
      (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num) zero)
      (fun z => fplus (GKEK.kolmogorovMul zero
        (GKEK.kineticDilation (ρ * s) (mul_pos hρ hs) z)))
      (fun z => s • Gρ (Φs z)) := by
    have hcompose := energyCenteredPullbackCompose (d := d) ρ s hρ hs
    have hcomposeAt (z : ℝ × GKEK.Phase d) : Φρ (Φs z) =
        GKEK.kolmogorovMul zero
          (GKEK.kineticDilation (ρ * s) (mul_pos hρ hs) z) := by
      exact congrFun hcompose z
    have hweakExpanded : GKEK.HasWeakMomentumGradientSpacetimeOn
        (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num) zero)
        (fun z => fplus (Φρ (Φs z))) (fun z => s • Gρ (Φs z)) := by
      simpa [Φs, fρ, Gnested] using hweakNested
    have hsourceEq : (fun z => fplus (Φρ (Φs z))) =
        (fun z => fplus (GKEK.kolmogorovMul zero
          (GKEK.kineticDilation (ρ * s) (mul_pos hρ hs) z))) := by
      funext z
      rw [hcomposeAt]
    simpa only [hsourceEq] using hweakExpanded
  have ht_eq : ρ * s = 5 * r := by
    dsimp [ρ, s]
    ring
  have htpos : 0 < ρ * s := mul_pos hρ hs
  have htargetWeak : GKEK.HasWeakMomentumGradientSpacetimeOn
      (GKEK.kineticOpenCylinder (d := d) (5 * r) h5r zero) fplus
      Gplus := energyWeakGradientRestrict
        (energyOpenCylinderSubset (d := d) h5r h5rle1)
        (energyOpenCylinderIsOpen (5 * r) h5r) hweakPlusOne
  have hGplusQ5r : MemLp Gplus 2
      (volume.restrict (GKEK.kineticCylinder (5 * r) h5r zero)) :=
    hGplusL2.mono_measure
      (Measure.restrict_mono (energyClosedCylinderSubset (d := d) h5r h5rle1) le_rfl)
  let Gdirect : ℝ × GKEK.Phase d → GKEK.Pos d :=
    fun z => (5 * r) • Gplus
      (GKEK.kolmogorovMul zero (GKEK.kineticDilation (5 * r) h5r z))
  rcases pullbackWeakMomentumGradient (5 * r) h5r zero fplus Gplus
      hGplusQ5r htargetWeak with ⟨hweakDirect, hGdirectL2, hGdirectNorm⟩
  have hweakNestedEq : GKEK.HasWeakMomentumGradientSpacetimeOn
      (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num) zero)
      (fun z => fplus (GKEK.kolmogorovMul zero
        (GKEK.kineticDilation (5 * r) h5r z))) Gnested := by
    simpa [Gnested, ht_eq] using hweakNested'
  have hgradNestedDirect : Gnested =ᵐ[volume.restrict Q1] Gdirect := by
    have h := energyWeakGradientAEUnique
      (energyOpenCylinderIsOpen 1 (by norm_num)) hweakNestedEq hweakDirect
    simpa only [hcenterOpenClosed.1] using h
  have hnormNestedDirect : eLpNorm Gnested 2 (volume.restrict Q1) =
      eLpNorm Gdirect 2 (volume.restrict Q1) := eLpNorm_congr_ae hgradNestedDirect
  have hGdirectNorm' : (eLpNorm Gdirect 2
      (volume.restrict Q1)).toReal =
      (5 * r) ^ (-(2 * (d : ℝ))) *
        (eLpNorm Gplus 2
          (volume.restrict (GKEK.kineticCylinder (5 * r) h5r zero))).toReal := by
    simpa [Gdirect, Q1] using hGdirectNorm
  have hGplusBound : (eLpNorm Gplus 2
      (volume.restrict (GKEK.kineticCylinder (5 * r) h5r zero))).toReal ≤
        C * r ^ (2 * d) := by
    have hsInv : 0 < s ^ (-(2 * (d : ℝ))) := Real.rpow_pos_of_pos hs _
    have hfactorRatio : (5 * r) ^ (2 * (d : ℝ)) *
        s ^ (-(2 * (d : ℝ))) = ρ ^ (2 * (d : ℝ)) := by
      have hq : (5 * r) / s = ρ := by
        dsimp [s, ρ]
        field_simp
        norm_num
      calc
        (5 * r) ^ (2 * (d : ℝ)) * s ^ (-(2 * (d : ℝ))) =
            (5 * r) ^ (2 * (d : ℝ)) *
              (s ^ (2 * (d : ℝ)))⁻¹ := by rw [Real.rpow_neg (le_of_lt hs)]
        _ = (5 * r) ^ (2 * (d : ℝ)) / s ^ (2 * (d : ℝ)) := by
              simp [div_eq_mul_inv]
        _ = ((5 * r) / s) ^ (2 * (d : ℝ)) :=
              (Real.div_rpow (le_of_lt h5r) (le_of_lt hs) _).symm
        _ = ρ ^ (2 * (d : ℝ)) := by rw [hq]
    have hnormCombine :
        (eLpNorm Gplus 2
          (volume.restrict (GKEK.kineticCylinder (5 * r) h5r zero))).toReal =
          (5 * r) ^ (2 * (d : ℝ)) *
            (eLpNorm Gdirect 2 (volume.restrict Q1)).toReal := by
      have hcancel : (5 * r) ^ (2 * (d : ℝ)) *
          (5 * r) ^ (-(2 * (d : ℝ))) = 1 := by
        rw [← Real.rpow_add h5r]
        simp
      rw [hGdirectNorm']
      calc
        (eLpNorm Gplus 2
          (volume.restrict (GKEK.kineticCylinder (5 * r) h5r zero))).toReal =
            1 * (eLpNorm Gplus 2
              (volume.restrict (GKEK.kineticCylinder (5 * r) h5r zero))).toReal := by ring
        _ = ((5 * r) ^ (2 * (d : ℝ)) *
            (5 * r) ^ (-(2 * (d : ℝ)))) *
              (eLpNorm Gplus 2
                (volume.restrict (GKEK.kineticCylinder (5 * r) h5r zero))).toReal := by
          rw [hcancel]
        _ = (5 * r) ^ (2 * (d : ℝ)) *
            ((5 * r) ^ (-(2 * (d : ℝ))) *
              (eLpNorm Gplus 2
                (volume.restrict (GKEK.kineticCylinder (5 * r) h5r zero))).toReal) := by ring
    have hnormEq := congrArg ENNReal.toReal hnormNestedDirect
    rw [hGnestedNorm', hGdirectNorm'] at hnormEq
    have hnormDirectBound : (eLpNorm Gdirect 2 (volume.restrict Q1)).toReal ≤
        s ^ (-(2 * (d : ℝ))) * Real.sqrt E := by
      calc
        (eLpNorm Gdirect 2 (volume.restrict Q1)).toReal =
            s ^ (-(2 * (d : ℝ))) *
              (eLpNorm Gρ 2 (volume.restrict Qs)).toReal := by
          rw [hGdirectNorm']
          exact hnormEq.symm
        _ ≤ s ^ (-(2 * (d : ℝ))) * Real.sqrt E :=
            mul_le_mul_of_nonneg_left hGρnorm (le_of_lt hsInv)
    rw [hnormCombine]
    calc
      (5 * r) ^ (2 * (d : ℝ)) *
          (eLpNorm Gdirect 2 (volume.restrict Q1)).toReal ≤
        (5 * r) ^ (2 * (d : ℝ)) *
          (s ^ (-(2 * (d : ℝ))) * Real.sqrt E) := by
            gcongr
      _ = ρ ^ (2 * (d : ℝ)) * Real.sqrt E := by
            rw [← mul_assoc, hfactorRatio]
      _ = C * r ^ (2 * d) := by
            dsimp [C]
            rw [show ρ = (15 / 2) * r by rfl,
              show 2 * (d : ℝ) = ((2 * d : ℕ) : ℝ) by simp,
              Real.rpow_natCast, mul_pow]
            ring
  have hGplusFinite : eLpNorm Gplus 2
      (volume.restrict (GKEK.kineticCylinder (5 * r) h5r zero)) ≠ ⊤ :=
    hGplusQ5r.eLpNorm_lt_top.ne
  have hGplusENN : eLpNorm Gplus 2
      (volume.restrict (GKEK.kineticCylinder (5 * r) h5r zero)) ≤
        ENNReal.ofReal (C * r ^ (2 * d)) := by
    rw [← ENNReal.ofReal_toReal hGplusFinite]
    exact ENNReal.ofReal_le_ofReal hGplusBound
  refine ⟨Gplus, htargetWeak, hGplusENN⟩

end GKEK.Internal.Regularity

end
