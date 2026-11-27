/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.Defs
public import GeometricKineticEK.Helper.Regularity.KrSecSettingFluxOperations
public import GeometricKineticEK.Helper.Regularity.KrLemRenorm

/-! # Source removal for the intermediate value lemma

The remove source step in the proof of the kinetic intermediate value lemma. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology TestFunction
open scoped ContDiff ENNReal

namespace GKEK.Internal.Regularity

private theorem ivlCylinderSubset {d : ℕ} {r R : ℝ} (hr : 0 < r)
    (hR : r ≤ R) :
    GKEK.kineticCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0) ⊆
      GKEK.kineticCylinder (d := d) R (lt_of_lt_of_le hr hR) (0, GKEK.Phase.mk 0 0) := by
  intro z hz
  have hz' : -r ^ 2 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.q‖ < r ^ 3 ∧ ‖z.2.p‖ < r := by
    simpa [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using hz
  rcases hz' with ⟨ht, ht', hq, hp⟩
  have hR2 : r ^ 2 ≤ R ^ 2 := by gcongr
  have hR3 : r ^ 3 ≤ R ^ 3 := by gcongr
  have hgoal : -R ^ 2 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.q‖ < R ^ 3 ∧ ‖z.2.p‖ < R := by
    refine ⟨?_, ht', ?_, ?_⟩
    · nlinarith
    · exact lt_of_lt_of_le hq hR3
    · exact lt_of_lt_of_le hp hR
  simpa [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using hgoal

private theorem ivlOpenCylinderSubset {d : ℕ} {r R : ℝ} (hr : 0 < r)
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

private theorem ivlIntegralEqOfSupportSubset {α : Type*} [MeasurableSpace α]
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

set_option linter.style.haveILetI false in
private theorem ivlLocalMemLpMulCompactContinuous {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (u g : ℝ × GKEK.Phase d → ℝ)
    (hu : GKEK.LocallyMemLpOn volume U u) (hg : Continuous g)
    (hgc : HasCompactSupport g) (hgU : tsupport g ⊆ U) :
    IntegrableOn (fun z => u z * g z) U volume := by
  let K := tsupport g
  have huK : MemLp u 2 (volume.restrict K) := hu K hgc hgU
  have hKfinite : volume K < ⊤ := hgc.measure_lt_top
  letI instRegularityIVLRemoveSourceScalarFinite :
      IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hKfinite⟩
  have hgLp : MemLp g ⊤ volume := hg.memLp_of_hasCompactSupport hgc
  have hgLpK : MemLp g 2 (volume.restrict K) :=
    (hgLp.restrict K).mono_exponent (by norm_num)
  have hproductK : IntegrableOn (fun z => u z * g z) K volume := by
    change Integrable (fun z => u z * g z) (volume.restrict K)
    exact huK.integrable_mul hgLpK
  have hsupport : Function.support (fun z => u z * g z) ⊆ K := by
    intro z hz
    by_contra hzK
    have hgzero : g z = 0 := image_eq_zero_of_notMem_tsupport hzK
    have hne : u z * g z ≠ 0 := by simpa [Function.mem_support] using hz
    exact hne (by simp [hgzero])
  have hproduct : Integrable (fun z => u z * g z) volume :=
    (integrableOn_iff_integrable_of_support_subset hsupport).mp hproductK
  exact hproduct.integrableOn

set_option linter.style.haveILetI false in
private theorem ivlLocalMemLpInnerCompactContinuous {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d))
    (u g : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hu : GKEK.LocallyMemLpOn volume U u) (hg : Continuous g)
    (hgc : HasCompactSupport g) (hgU : tsupport g ⊆ U) :
    IntegrableOn (fun z => inner ℝ (u z) (g z)) U volume := by
  let K := tsupport g
  have huK : MemLp u 2 (volume.restrict K) := hu K hgc hgU
  have hKfinite : volume K < ⊤ := hgc.measure_lt_top
  letI instRegularityIVLRemoveSourceInnerFinite :
      IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hKfinite⟩
  have hgLp : MemLp g ⊤ volume := hg.memLp_of_hasCompactSupport hgc
  have hgLpK : MemLp g 2 (volume.restrict K) :=
    (hgLp.restrict K).mono_exponent (by norm_num)
  have hinnerK : MemLp (fun z => inner ℝ (u z) (g z)) 1 (volume.restrict K) := by
    apply MemLp.of_bilin (inner ℝ) 1 huK hgLpK continuous_inner
    exact Eventually.of_forall fun z => by
      simpa using nnNorm_inner_le_nnNorm (𝕜 := ℝ) (u z) (g z)
  have hproductK : IntegrableOn (fun z => inner ℝ (u z) (g z)) K volume :=
    (memLp_one_iff_integrable).1 hinnerK
  have hsupport : Function.support (fun z => inner ℝ (u z) (g z)) ⊆ K := by
    intro z hz
    by_contra hzK
    have hgzero : g z = 0 := image_eq_zero_of_notMem_tsupport hzK
    have hne : inner ℝ (u z) (g z) ≠ 0 := by
      simpa [Function.mem_support] using hz
    exact hne (by simp [hgzero])
  have hproduct : Integrable (fun z => inner ℝ (u z) (g z)) volume :=
    (integrableOn_iff_integrable_of_support_subset hsupport).mp hproductK
  exact hproduct.integrableOn

set_option linter.style.haveILetI false in
private theorem ivlLocallyIntegrableOfLocallyMemLp {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U)
    {f : ℝ × GKEK.Phase d → ℝ} (hf : GKEK.LocallyMemLpOn volume U f) :
    LocallyIntegrableOn f U volume := by
  apply (locallyIntegrableOn_iff
    (hs := ⟨U, Set.univ, hU, isClosed_univ, by simp⟩)).2
  intro K hKU hK
  letI instRegularityIVLRemoveSourceLocalFinite : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  exact (hf K hK hKU).integrable (by norm_num)

private def ivlMomentumDirection {d : ℕ} (i : Fin d) : ℝ × GKEK.Phase d :=
  (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))

private theorem ivlGradPComponent {d : ℕ}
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

private theorem ivlSpacetimePartialEqLineDeriv {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hφ : ContDiffAt ℝ 1 φ z) (i : Fin d) :
    lineDeriv ℝ φ z (ivlMomentumDirection i) = GKEK.spacetimeMomentumPartial φ i z := by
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
  have hpath : (fun t : ℝ => z + t • ivlMomentumDirection i) =
      (fun t => (z.1, GKEK.Phase.mk z.2.q
        (z.2.p + t • EuclideanSpace.single i 1))) := by
    funext t
    apply Prod.ext
    · simp [ivlMomentumDirection]
    · let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
      apply e.injective
      simp only [ivlMomentumDirection, GKEK.Phase.mk, e,
        WithLp.prodContinuousLinearEquiv_apply, GKEK.Phase.q, GKEK.Phase.p]
      change (z.2 + t • GKEK.Phase.mk 0 (EuclideanSpace.single i 1)).ofLp = _
      rw [WithLp.ofLp_add, WithLp.ofLp_smul]
      simp only [GKEK.Phase.mk, WithLp.ofLp_toLp]
      apply Prod.ext <;> simp [Prod.smul_mk]
  have hcomp : (fun t : ℝ => φ (z + t • ivlMomentumDirection i)) =
      (fun t => ψ (z.2.p + t • EuclideanSpace.single i 1)) := by
    funext t
    simp only [ψ]
    rw [congrFun hpath t]
  change deriv (fun t : ℝ => φ (z + t • ivlMomentumDirection i)) 0 = _
  rw [hcomp]
  change lineDeriv ℝ ψ z.2.p (EuclideanSpace.single i 1) = _
  exact hψ.lineDeriv_eq_fderiv

private theorem ivlWeakGradientLine {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U)
    {f : ℝ × GKEK.Phase d → ℝ} {G : ℝ × GKEK.Phase d → GKEK.Pos d}
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn U f G) (i : Fin d) :
    TauCeti.HasWeakLineDerivOn volume ⟨U, hU⟩ f (fun z => G z i)
      (ivlMomentumDirection i) := by
  have hfLoc := ivlLocallyIntegrableOfLocallyMemLp hU hweak.2.2.1
  have hGCoord : GKEK.LocallyMemLpOn volume U (fun z => G z i) := by
    intro K hK hKU
    let coord : GKEK.Pos d →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have hproj := (hweak.2.2.2.1 K hK hKU).continuousLinearMap_comp coord
    simpa [coord, EuclideanSpace.proj, PiLp.proj_apply] using hproj
  have hGLoc := ivlLocallyIntegrableOfLocallyMemLp hU hGCoord
  apply (TauCeti.hasWeakLineDerivOn_iff_testFunction
    (μ := volume) (Ω := ⟨U, hU⟩) (u := f) (u' := fun z => G z i)
    (v := ivlMomentumDirection i)).2
  refine ⟨inferInstance, hfLoc, hGLoc, ?_⟩
  intro φ
  have hφ : GKEK.IsSmoothCompactTimePhaseTest (φ : ℝ × GKEK.Phase d → ℝ) :=
    ⟨φ.contDiff, φ.hasCompactSupport⟩
  have hid := hweak.2.2.2.2 φ hφ φ.tsupport_subset i
  have hid' :
      ∫ z in U, lineDeriv ℝ (φ : ℝ × GKEK.Phase d → ℝ) z
        (ivlMomentumDirection i) * f z ∂volume =
        -∫ z in U, φ z * G z i ∂volume := by
    calc
      ∫ z in U, lineDeriv ℝ (φ : ℝ × GKEK.Phase d → ℝ) z
          (ivlMomentumDirection i) * f z ∂volume =
          ∫ z in U, f z * GKEK.spacetimeMomentumPartial
            (φ : ℝ × GKEK.Phase d → ℝ) i z ∂volume := by
              apply setIntegral_congr_fun hU.measurableSet
              intro z hz
              calc
                lineDeriv ℝ (φ : ℝ × GKEK.Phase d → ℝ) z
                    (ivlMomentumDirection i) * f z =
                    GKEK.spacetimeMomentumPartial (φ : ℝ × GKEK.Phase d → ℝ) i z * f z := by
                      rw [ivlSpacetimePartialEqLineDeriv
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
        (ivlMomentumDirection i) • f z ∂volume =
        ∫ z in U, lineDeriv ℝ (φ : ℝ × GKEK.Phase d → ℝ) z
          (ivlMomentumDirection i) • f z ∂volume := by
            symm
            exact TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
              φ (ivlMomentumDirection i)
    _ = -∫ z in U, φ z • (G z i) ∂volume := by simpa only [smul_eq_mul] using hid'
    _ = -∫ z, φ z • (G z i) ∂volume := by
        congr 1
        exact TauCeti.setIntegral_smul_eq_integral_smul
          (μ := volume) (Ω := ⟨U, hU⟩) (w := fun z => G z i) φ

private theorem ivlWeakGradientAEUnique {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U)
    {f : ℝ × GKEK.Phase d → ℝ}
    {G₁ G₂ : ℝ × GKEK.Phase d → GKEK.Pos d}
    (hG₁ : GKEK.HasWeakMomentumGradientSpacetimeOn U f G₁)
    (hG₂ : GKEK.HasWeakMomentumGradientSpacetimeOn U f G₂) :
    G₁ =ᵐ[volume.restrict U] G₂ := by
  have hcoord (i : Fin d) : ∀ᵐ z ∂volume.restrict U, G₁ z i = G₂ z i :=
    (ivlWeakGradientLine hU hG₁ i).ae_eq (ivlWeakGradientLine hU hG₂ i)
  have hall : ∀ᵐ z ∂volume.restrict U, ∀ i : Fin d, G₁ z i = G₂ z i :=
    ae_all_iff.2 hcoord
  filter_upwards [hall] with z hz
  ext i
  exact hz i

private theorem ivlWeakGradientRestrict {d : ℕ}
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
        rw [← ivlGradPComponent]
        simpa using congrArg (fun v : GKEK.Pos d => v i) hgradZero
      simp [hTzero]
    have hRsupp : Function.support (fun z => G z i * φ z) ⊆ V := by
      apply Function.support_subset_iff'.2
      intro z hzV
      have hφzero : φ z = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        exact fun hz => hzV (hφV hz)
      simp [hφzero]
    rw [← ivlIntegralEqOfSupportSubset hUV hG.1.measurableSet hV.measurableSet _ hTsupp,
      ← ivlIntegralEqOfSupportSubset hUV hG.1.measurableSet hV.measurableSet _ hRsupp]
    exact hG.2.2.2.2 φ hφ (hφV.trans hUV) i

private theorem ivlWeakSubsolutionRestrict {d : ℕ}
    {U V : Set (ℝ × GKEK.Phase d)} (hUV : V ⊆ U) (hV : IsOpen V)
    {A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d}
    {B : ℝ × GKEK.Phase d → GKEK.Pos d} {S f : ℝ × GKEK.Phase d → ℝ}
    {G : ℝ × GKEK.Phase d → GKEK.Pos d}
    (hG : GKEK.WeakSubsolutionWithGradient U A B S f G) :
    GKEK.WeakSubsolutionWithGradient V A B S f G := by
  refine ⟨ivlWeakGradientRestrict hUV hV hG.1, ?_⟩
  intro φ hφ hφV hφnonneg
  have htest := kinetic_test_derivative_supports hφ.1
  have hT : Function.support (fun z => f z * GKEK.kineticTransport φ z) ⊆ V := by
    apply Function.support_subset_iff'.2
    intro z hzV
    have hTzero : GKEK.kineticTransport φ z = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      exact fun hz => hzV (hφV (htest.1.2 hz))
    simp [hTzero]
  have hP : Function.support
      (fun z => inner ℝ (A z (G z)) (GKEK.gradP φ z)) ⊆ V := by
    apply Function.support_subset_iff'.2
    intro z hzV
    have hPzero : GKEK.gradP φ z = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      exact fun hz => hzV (hφV (htest.2.2 hz))
    simp [hPzero]
  have hS : Function.support (fun z =>
      (inner ℝ (B z) (G z) + S z) * φ z) ⊆ V := by
    apply Function.support_subset_iff'.2
    intro z hzV
    have hφzero : φ z = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      exact fun hz => hzV (hφV hz)
    simp [hφzero]
  rw [← ivlIntegralEqOfSupportSubset hUV hG.1.1.measurableSet hV.measurableSet _ hT,
    ← ivlIntegralEqOfSupportSubset hUV hG.1.1.measurableSet hV.measurableSet _ hP,
    ← ivlIntegralEqOfSupportSubset hUV hG.1.1.measurableSet hV.measurableSet _ hS]
  exact hG.2 φ hφ (hφV.trans hUV) hφnonneg

private theorem ivlTopFaceNull {d : ℕ} :
    volume {z : ℝ × GKEK.Phase d | z.1 = 0} = 0 := by
  rw [Measure.volume_eq_prod]
  rw [show {z : ℝ × GKEK.Phase d | z.1 = 0} = ({0} : Set ℝ) ×ˢ Set.univ by
    ext z
    simp]
  rw [Measure.prod_prod]
  simp

private theorem ivlCylinderMeasurable {d : ℕ} (r : ℝ) (hr : 0 < r) :
    MeasurableSet (GKEK.kineticCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0)) := by
  simp only [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]
  measurability

private theorem ivlOpenCylinderOpen {d : ℕ} (r : ℝ) (hr : 0 < r) :
    IsOpen (GKEK.kineticOpenCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0)) := by
  have hset : GKEK.kineticOpenCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0) =
      {z | -r ^ 2 < z.1} ∩ {z | z.1 < 0} ∩
        {z | ‖z.2.q‖ < r ^ 3} ∩ {z | ‖z.2.p‖ < r} := by
    ext z
    simp [GKEK.kineticOpenCylinder, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
      and_assoc]
  rw [hset]
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Continuous (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.fst z.2)
    exact (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.snd z.2)
    exact (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hqnorm : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.q‖) := continuous_norm.comp hq
  have hpnorm : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.p‖) := continuous_norm.comp hp
  simpa only [Set.inter_assoc] using (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt hqnorm continuous_const).inter (isOpen_lt hpnorm continuous_const)))

/- The following time-shift lemmas adapt the private distributional argument in
   KrSecSettingFluxOperations: a function depending only on time has zero
   momentum derivative, so adding it preserves the weak momentum gradient. -/
/- Product-space differentiation through the time projection is the only substantial
   elaboration step in this derivative identity. -/
private instance instRegularityIVLRemoveSourceBoundedSMul {d : ℕ} :
    IsBoundedSMul ℝ (ℝ × GKEK.Phase d) :=
  IsBoundedSMul.of_norm_smul_le (fun r z => norm_smul_le r z)

private instance instRegularityIVLRemoveSourceContinuousSMul {d : ℕ} :
    ContinuousSMul ℝ (ℝ × GKEK.Phase d) := IsBoundedSMul.continuousSMul

private theorem ivlTimeCompFDeriv {d : ℕ}
    (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) (z v : ℝ × GKEK.Phase d) :
    fderiv ℝ (fun y => c y.1) z v = deriv c z.1 * v.1 := by
  let fst : (ℝ × GKEK.Phase d) →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ (GKEK.Phase d)
  have hc' : HasDerivAt c (deriv c z.1) z.1 :=
    (hc.differentiable (by norm_num) z.1).hasDerivAt
  have hcomp := hc'.hasFDerivAt.comp z (fst.hasFDerivAt (x := z))
  have hderiv := congrArg (fun L : (ℝ × GKEK.Phase d) →L[ℝ] ℝ => L v) hcomp.fderiv
  simpa [fst, Function.comp_def, mul_comm] using hderiv

private theorem ivlAffineFDeriv {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : F → G) (L : E →L[ℝ] F) (a : F) (x v : E)
    (hf : DifferentiableAt ℝ f (L x + a)) :
    fderiv ℝ (fun y => f (L y + a)) x v = fderiv ℝ f (L x + a) (L v) := by
  have hA : HasFDerivAt (fun y : E => L y + a) L x :=
    (L.hasFDerivAt (x := x)).add_const a
  rw [show (fun y : E => f (L y + a)) = f ∘ (fun y => L y + a) by rfl,
    fderiv_comp x hf hA.differentiableAt, hA.fderiv]
  simp only [ContinuousLinearMap.comp_apply]

private def ivlPInjection {d : ℕ} : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm :
      GKEK.Pos d × GKEK.Pos d →L[ℝ] GKEK.Phase d).comp
    (ContinuousLinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))

private theorem ivlPInjectionApply {d : ℕ} (p : GKEK.Pos d) :
    ivlPInjection p = GKEK.Phase.mk 0 p := by
  simp [ivlPInjection, GKEK.Phase.mk]

private theorem ivlPhaseMkAdd {d : ℕ}
    (q₁ q₂ p₁ p₂ : GKEK.Pos d) :
    GKEK.Phase.mk (q₁ + q₂) (p₁ + p₂) =
      GKEK.Phase.mk q₁ p₁ + GKEK.Phase.mk q₂ p₂ := by
  apply WithLp.ofLp_injective
  simp [GKEK.Phase.mk, WithLp.ofLp_add]

private theorem ivlPInjectionAdd {d : ℕ} (q p : GKEK.Pos d) :
    ivlPInjection p + GKEK.Phase.mk q 0 = GKEK.Phase.mk q p := by
  rw [ivlPInjectionApply, ← ivlPhaseMkAdd]
  simp

private theorem ivlSpacetimeMomentumPartialEqFDeriv {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (i : Fin d) (z : ℝ × GKEK.Phase d) :
    GKEK.spacetimeMomentumPartial ψ i z = fderiv ℝ ψ z (ivlMomentumDirection i) := by
  let pL : GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) :=
    (0 : GKEK.Pos d →L[ℝ] ℝ).prod ivlPInjection
  let a : ℝ × GKEK.Phase d := (z.1, GKEK.Phase.mk z.2.q 0)
  have hmap (p : GKEK.Pos d) : pL p + a = (z.1, GKEK.Phase.mk z.2.q p) := by
    ext
    · simp [pL, a]
    · change ivlPInjection p + GKEK.Phase.mk z.2.q 0 = _
      exact ivlPInjectionAdd z.2.q p
  have hphase : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
    change WithLp.toLp 2 (WithLp.ofLp z.2) = z.2
    exact WithLp.toLp_ofLp 2 z.2
  have hpoint : pL z.2.p + a = z := by
    rw [hmap, hphase]
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  let slice : GKEK.Pos d → ℝ := fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)
  have hslice : (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) =
      fun p => ψ (pL p + a) := by
    funext p
    rw [hmap]
  have hcomp := ivlAffineFDeriv ψ pL a z.2.p (EuclideanSpace.single i 1)
    (by rw [hpoint]; exact hψd z)
  have hpartial : GKEK.spacetimeMomentumPartial ψ i z =
      fderiv ℝ slice z.2.p (EuclideanSpace.single i 1) := rfl
  calc
    GKEK.spacetimeMomentumPartial ψ i z =
        fderiv ℝ slice z.2.p (EuclideanSpace.single i 1) := hpartial
    _ = fderiv ℝ (fun p : GKEK.Pos d => ψ (pL p + a)) z.2.p
          (EuclideanSpace.single i 1) := by
      dsimp only [slice]
      rw [hslice]
    _ = fderiv ℝ ψ z (ivlMomentumDirection i) := by
      rw [hcomp, hpoint]
      simp [pL, ivlMomentumDirection, ivlPInjection, GKEK.Phase.mk]

private instance instRegularityIVLRemoveSourceTimePhaseHaar {d : ℕ} :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × GKEK.Phase d)) := by
  rw [Measure.volume_eq_prod]
  exact Measure.prod.instIsAddHaarMeasure _ _

private theorem ivlMomentumShiftPartialZero {d : ℕ}
    (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c)
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (i : Fin d) :
    ∫ z, c z.1 * GKEK.spacetimeMomentumPartial φ i z ∂volume = 0 := by
  have hcTime : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => c z.1) :=
    hc.comp (by fun_prop)
  have hcTime1 : ContDiff ℝ 1 (fun z : ℝ × GKEK.Phase d => c z.1) :=
    hcTime.of_le (by norm_num)
  have hparts := TauCeti.integral_bilinear_fderiv_right_eq_neg_left_of_hasCompactSupport
    (E := ℝ × GKEK.Phase d) (μ := (volume : Measure (ℝ × GKEK.Phase d)))
    (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := fun z : ℝ × GKEK.Phase d => c z.1) (g := φ)
    (fun z _ => hcTime1.contDiffAt)
    (hφ.1.of_le (by norm_num)) hφ.2 (ivlMomentumDirection i)
  have hzero (z : ℝ × GKEK.Phase d) :
      fderiv ℝ (fun y : ℝ × GKEK.Phase d => c y.1) z
        (ivlMomentumDirection i) = 0 := by
    rw [ivlTimeCompFDeriv c hc]
    simp [ivlMomentumDirection]
  calc
    (∫ z, c z.1 * GKEK.spacetimeMomentumPartial φ i z ∂volume) =
        ∫ z, c z.1 * fderiv ℝ φ z (ivlMomentumDirection i) ∂volume := by
      apply integral_congr_ae
      filter_upwards with z
      rw [ivlSpacetimeMomentumPartialEqFDeriv φ hφ.1 i z]
    _ = -∫ z, fderiv ℝ (fun y : ℝ × GKEK.Phase d => c y.1) z
          (ivlMomentumDirection i) * φ z ∂volume := hparts
    _ = 0 := by simp [hzero]

private theorem ivlMomentumShiftPartialZeroOn {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c)
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (hφU : tsupport φ ⊆ U) (i : Fin d) :
    ∫ z in U, c z.1 * GKEK.spacetimeMomentumPartial φ i z ∂volume = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact ivlMomentumShiftPartialZero c hc φ hφ i
  · intro z hz
    have hzφ : z ∉ tsupport φ := fun h => hz (hφU h)
    have hpartial : GKEK.spacetimeMomentumPartial φ i z = 0 := by
      rw [ivlSpacetimeMomentumPartialEqFDeriv φ hφ.1 i z]
      rw [fderiv_of_notMem_tsupport ℝ hzφ]
      simp
    simp [hpartial]

set_option linter.style.haveILetI false in
private theorem ivlTimeShiftLocallyMemLp {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) :
    GKEK.LocallyMemLpOn volume U (fun z => c z.1) := by
  have hcont : Continuous (fun z : ℝ × GKEK.Phase d => c z.1) :=
    hc.continuous.comp continuous_fst
  intro K hK hKU
  have hKfinite : volume K < ⊤ := hK.measure_lt_top
  letI instRegularityIVLRemoveSourceCompactFinite :
      IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hKfinite⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  apply MemLp.of_bound hcont.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  exact hC z hz

private theorem ivlShiftWeakMomentumGradient {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (f : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn U f G)
    (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) :
    GKEK.HasWeakMomentumGradientSpacetimeOn U (fun z => f z + c z.1) G := by
  rcases hG with ⟨hU, hGmeas, hfLp, hGLp, htest⟩
  have hcLp := ivlTimeShiftLocallyMemLp U c hc
  have hfShiftLp : GKEK.LocallyMemLpOn volume U (fun z => f z + c z.1) := by
    intro K hK hKU
    exact (hfLp K hK hKU).add (hcLp K hK hKU)
  refine ⟨hU, hGmeas, hfShiftLp, hGLp, ?_⟩
  intro φ hφ hφU i
  have hpartial : Continuous (fun z => GKEK.spacetimeMomentumPartial φ i z) := by
    have hcont := (hφ.1.continuous_fderiv_apply (by norm_num)).comp
      (continuous_id.prodMk (continuous_const :
        Continuous fun _ : ℝ × GKEK.Phase d => ivlMomentumDirection i))
    convert hcont using 1
    funext z
    exact ivlSpacetimeMomentumPartialEqFDeriv φ hφ.1 i z
  have hpartialSupp : HasCompactSupport
      (fun z => GKEK.spacetimeMomentumPartial φ i z) := by
    apply HasCompactSupport.of_support_subset_isCompact hφ.2
    intro z hz
    by_contra hzK
    have hzzero : GKEK.spacetimeMomentumPartial φ i z = 0 := by
      rw [ivlSpacetimeMomentumPartialEqFDeriv φ hφ.1 i z]
      rw [fderiv_of_notMem_tsupport ℝ hzK]
      simp
    have hzne : GKEK.spacetimeMomentumPartial φ i z ≠ 0 := by
      simpa [Function.mem_support] using hz
    exact hzne hzzero
  have hpartialEq : (fun z => GKEK.spacetimeMomentumPartial φ i z) =
      fun z => fderiv ℝ φ z (ivlMomentumDirection i) := by
    funext z
    exact ivlSpacetimeMomentumPartialEqFDeriv φ hφ.1 i z
  have hpartialU : tsupport (fun z => GKEK.spacetimeMomentumPartial φ i z) ⊆ U := by
    rw [hpartialEq]
    exact (tsupport_fderiv_apply_subset ℝ (ivlMomentumDirection i)).trans hφU
  have hfpartial : IntegrableOn
      (fun z => f z * GKEK.spacetimeMomentumPartial φ i z) U volume :=
    ivlLocalMemLpMulCompactContinuous U f _ hfLp hpartial hpartialSupp hpartialU
  have hcpartial : IntegrableOn
      (fun z => c z.1 * GKEK.spacetimeMomentumPartial φ i z) U volume :=
    ivlLocalMemLpMulCompactContinuous U (fun z => c z.1) _ hcLp hpartial
      hpartialSupp hpartialU
  have hzero := ivlMomentumShiftPartialZeroOn U c hc φ hφ hφU i
  have hfun : (fun z => (f z + c z.1) * GKEK.spacetimeMomentumPartial φ i z) =
      fun z => f z * GKEK.spacetimeMomentumPartial φ i z +
        c z.1 * GKEK.spacetimeMomentumPartial φ i z := by
    funext z
    ring
  calc
    ∫ z in U, (f z + c z.1) * GKEK.spacetimeMomentumPartial φ i z ∂volume =
        (∫ z in U, f z * GKEK.spacetimeMomentumPartial φ i z ∂volume) +
          ∫ z in U, c z.1 * GKEK.spacetimeMomentumPartial φ i z ∂volume := by
      rw [hfun]
      exact integral_add hfpartial hcpartial
    _ = -∫ z in U, G z i * φ z ∂volume := by
      rw [htest φ hφ hφU i, hzero]
      simp

/-- **The remove source step in the proof of the kinetic intermediate value lemma**. Subtracting the
cylinder source bound gives a nonpositive-source subsolution; its positive part is a zero-source
subsolution on `Q_{5r}`. -/
theorem intermediateValueRemoveSource {d : ℕ} (lam Λ r : ℝ)
    (hr : 0 < r) (hr1 : r ≤ 1 / 20)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (S f : ℝ × GKEK.Phase d → ℝ)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (hf : GKEK.IsWeakSubsolution
      (GKEK.kineticOpenCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0)) A B S f)
    (hH : GKEK.IsKineticCylinderH (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0) f)
    (hfUpper : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num)
        (0, GKEK.Phase.mk 0 0)), f z ≤ 1) :
    let Q₁ : Set (ℝ × GKEK.Phase d) :=
      GKEK.kineticCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0)
    let Q₅r : Set (ℝ × GKEK.Phase d) :=
      GKEK.kineticCylinder (5 * r) (by positivity) (0, GKEK.Phase.mk 0 0)
    let U₁ : Set (ℝ × GKEK.Phase d) :=
      GKEK.kineticOpenCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0)
    let U₅r : Set (ℝ × GKEK.Phase d) :=
      GKEK.kineticOpenCylinder (5 * r) (by positivity) (0, GKEK.Phase.mk 0 0)
    let s₀ : ℝ := (eLpNorm S ⊤ (volume.restrict Q₁)).toReal
    let g : ℝ × GKEK.Phase d → ℝ := fun z => f z - (z.1 + 25 * r ^ 2) * s₀
    let gPos : ℝ × GKEK.Phase d → ℝ := fun z => max (g z) 0
    (∀ᵐ z ∂volume.restrict U₁, S z - s₀ ≤ 0) ∧
    (∃ G : ℝ × GKEK.Phase d → GKEK.Pos d,
      GKEK.WeakSubsolutionWithGradient U₁ A B (fun z => S z - s₀) g G) ∧
    ((GKEK.IsKineticCylinderH (d := d) (5 * r) (by positivity)
        (0, GKEK.Phase.mk 0 0) gPos ∧
      ∃ Gpos : ℝ × GKEK.Phase d → GKEK.Pos d,
        GKEK.WeakSubsolutionWithGradient U₅r A B (fun _ => 0) gPos Gpos) ∧
      ∀ᵐ z ∂volume.restrict Q₅r,
        0 ≤ gPos z ∧ gPos z ≤ max (f z) 0 ∧ max (f z) 0 ≤ 1) := by
  let Q₁ : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0)
  let Q₅r : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (5 * r) (by positivity) (0, GKEK.Phase.mk 0 0)
  let U₁ : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticOpenCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0)
  let U₅r : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticOpenCylinder (5 * r) (by positivity) (0, GKEK.Phase.mk 0 0)
  let s₀ : ℝ := (eLpNorm S ⊤ (volume.restrict Q₁)).toReal
  let g : ℝ × GKEK.Phase d → ℝ := fun z => f z - (z.1 + 25 * r ^ 2) * s₀
  let gPos : ℝ × GKEK.Phase d → ℝ := fun z => max (g z) 0
  change (∀ᵐ z ∂volume.restrict U₁, S z - s₀ ≤ 0) ∧
    (∃ G : ℝ × GKEK.Phase d → GKEK.Pos d,
      GKEK.WeakSubsolutionWithGradient U₁ A B (fun z => S z - s₀) g G) ∧
    ((GKEK.IsKineticCylinderH (d := d) (5 * r) (by positivity)
        (0, GKEK.Phase.mk 0 0) gPos ∧
      ∃ Gpos : ℝ × GKEK.Phase d → GKEK.Pos d,
        GKEK.WeakSubsolutionWithGradient U₅r A B (fun _ => 0) gPos Gpos) ∧
      ∀ᵐ z ∂volume.restrict Q₅r,
        0 ≤ gPos z ∧ gPos z ≤ max (f z) 0 ∧ max (f z) 0 ≤ 1)
  have hcoefOriginal := hcoef
  rcases hcoef with ⟨hlam, hΛ, hAmeas, hBmeas, hSmeas, hbounds, hSBounded⟩
  change MemLp S ⊤ (volume.restrict Set.univ) at hSBounded
  rcases hf with ⟨Gf, hweakf⟩
  rcases hH with ⟨GH, hfLpQ₁, hGLpQ₁, hHgrad⟩
  have h5r : 0 < 5 * r := by positivity
  have h5r_le_one : 5 * r ≤ 1 := by nlinarith [hr1]
  have h5r_le_half : 5 * r ≤ 1 / 2 := by nlinarith [hr1]
  have hQ₅rQ₁ : Q₅r ⊆ Q₁ := ivlCylinderSubset h5r h5r_le_one
  have hQ₅rQhalf : Q₅r ⊆
      GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num) (0, GKEK.Phase.mk 0 0) :=
    ivlCylinderSubset h5r h5r_le_half
  have hU₅rU₁ : U₅r ⊆ U₁ := ivlOpenCylinderSubset h5r h5r_le_one
  have hU₁Q₁ : U₁ ⊆ Q₁ := by
    intro z hz
    have hz' : -1 < z.1 ∧ z.1 < 0 ∧ ‖z.2.q‖ < 1 ∧ ‖z.2.p‖ < 1 := by
      simpa [U₁, GKEK.kineticOpenCylinder, GKEK.Phase.q, GKEK.Phase.p,
        GKEK.Phase.mk] using hz
    rcases hz' with ⟨ht, ht', hq, hp⟩
    have hzCylinder : z ∈ GKEK.kineticCylinder 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0) := by
      simpa [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
        GKEK.Phase.mk] using ⟨ht, le_of_lt ht', hq, hp⟩
    change z ∈ Q₁
    simpa [Q₁] using hzCylinder
  have hQ₁meas : MeasurableSet Q₁ := ivlCylinderMeasurable 1 (by norm_num)
  have hQ₅rmeas : MeasurableSet Q₅r := ivlCylinderMeasurable (5 * r) h5r
  have hU₁open : IsOpen U₁ := ivlOpenCylinderOpen 1 (by norm_num)
  have hU₅ropen : IsOpen U₅r := ivlOpenCylinderOpen (5 * r) h5r
  have hSBoundedQ₁ : MemLp S ⊤ (volume.restrict Q₁) := by
    simpa [Q₁] using hSBounded.mono_measure
      (Measure.restrict_mono_set volume (subset_univ Q₁))
  have hSbound : ∀ᵐ z ∂volume.restrict Q₁, |S z| ≤ s₀ := by
    simpa [s₀, lpNorm] using ae_le_lpNorm_exponent_top hSBoundedQ₁
  have hSboundU₁ : ∀ᵐ z ∂volume.restrict U₁, |S z| ≤ s₀ :=
    hSbound.filter_mono (ae_mono (Measure.restrict_mono_set volume hU₁Q₁))
  have hs₀_nonneg : 0 ≤ s₀ := ENNReal.toReal_nonneg
  have hSupperU₁ : ∀ᵐ z ∂volume.restrict U₁, S z ≤ s₀ := by
    filter_upwards [hSboundU₁] with z hz
    exact (le_abs_self (S z)).trans hz
  have hsourceNegU₁ : ∀ᵐ z ∂volume.restrict U₁, S z - s₀ ≤ 0 := by
    filter_upwards [hSupperU₁] with z hz
    linarith
  have hSnewLp : MemLp (fun z => S z - s₀) ⊤ (volume.restrict Set.univ) := by
    have hSBoundedGlobal : MemLp S ⊤ volume := by simpa using hSBounded
    have hSglobal : ∀ᵐ z ∂volume, |S z| ≤ (eLpNorm S ⊤ volume).toReal := by
      simpa [lpNorm] using ae_le_lpNorm_exponent_top hSBoundedGlobal
    have hshiftBound : ∀ᵐ z ∂volume,
        |S z - s₀| ≤ (eLpNorm S ⊤ volume).toReal + |s₀| := by
      filter_upwards [hSglobal] with z hz
      calc
        |S z - s₀| ≤ |S z| + |s₀| := abs_sub _ _
        _ ≤ (eLpNorm S ⊤ volume).toReal + |s₀| := by
          exact add_le_add hz le_rfl
    have hmem := memLp_top_of_bound (hSmeas.sub measurable_const).aestronglyMeasurable
      ((eLpNorm S ⊤ volume).toReal + |s₀|) hshiftBound
    convert hmem using 1
    ext z
    simp
  have hcoefShift : GKEK.Internal.Regularity.CoefficientClass lam Λ A B
      (fun z => S z - s₀) := by
    refine ⟨hlam, hΛ, hAmeas, hBmeas, hSmeas.sub measurable_const, hbounds, ?_⟩
    change MemLp (fun z => S z - s₀) ⊤ (volume.restrict Set.univ)
    exact hSnewLp
  let c : ℝ → ℝ := fun t => (t + 25 * r ^ 2) * (-s₀)
  have hc : ContDiff ℝ ∞ c := by dsimp [c]; fun_prop
  have hcd : ∀ t, HasDerivAt c (-s₀) t := by
    intro t
    simpa [c, id_eq, one_mul] using
      ((hasDerivAt_id t).add_const (25 * r ^ 2)).mul_const (-s₀)
  have hcderiv : ∀ t, deriv c t = -s₀ := fun t => (hcd t).deriv
  have hSprime : LocallyIntegrableOn (fun _ : ℝ × GKEK.Phase d => s₀) U₁ volume :=
    locallyIntegrableOn_const s₀
  have hpair : ∀ G, GKEK.WeakSubsolutionWithGradient U₁ A B S f G →
      ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ U₁ →
        IntegrableOn (fun z => f z * GKEK.kineticTransport φ z) U₁ volume ∧
        IntegrableOn (fun z => inner ℝ (A z (G z)) (GKEK.gradP φ z)) U₁ volume ∧
        IntegrableOn (fun z => (inner ℝ (B z) (G z) + S z) * φ z) U₁ volume := by
    intro G hG φ hφ hφU
    have htest := kinetic_test_derivative_supports hφ.1
    have hTcompact : HasCompactSupport (GKEK.kineticTransport φ) :=
      hφ.2.of_isClosed_subset (isClosed_tsupport (f := GKEK.kineticTransport φ)) htest.1.2
    have hPcompact : HasCompactSupport (GKEK.gradP φ) :=
      hφ.2.of_isClosed_subset (isClosed_tsupport (f := GKEK.gradP φ)) htest.2.2
    have hT : tsupport (GKEK.kineticTransport φ) ⊆ U₁ := htest.1.2.trans hφU
    have hP : tsupport (GKEK.gradP φ) ⊆ U₁ := htest.2.2.trans hφU
    have hfLoc := hG.1.2.2.1
    have hGLoc := hG.1.2.2.2.1
    have hterms := kinetic_coefficient_terms_locally_memLp hcoefOriginal hGLoc
    exact ⟨ivlLocalMemLpMulCompactContinuous U₁ f _ hfLoc htest.1.1 hTcompact hT,
      ivlLocalMemLpInnerCompactContinuous U₁ (fun z => A z (G z)) _ hterms.1
        htest.2.1 hPcompact hP,
      ivlLocalMemLpMulCompactContinuous U₁ (fun z => inner ℝ (B z) (G z) + S z)
        φ hterms.2 hφ.1.continuous hφ.2 hφU⟩
  have hflux := fluxOperations U₁ A B S f ⟨Gf, hweakf⟩ hpair c hc 1 (by norm_num)
      (fun _ => s₀) hSprime hSupperU₁
  have hweakShift : GKEK.IsWeakSubsolution U₁ A B (fun z => S z - s₀) g := by
    convert hflux.1 using 1 <;> ext z <;> simp [g, c] <;> ring
  have hrenorm := renormalization U₁ hU₁open lam Λ A B
      (fun z => S z - s₀) g hcoefShift hweakShift
      (fun _ => 0) contDiff_const
      (by simpa using (convexOn_const (0 : ℝ)
        (convex_univ : Convex ℝ (Set.univ : Set ℝ))))
      monotone_const ⟨0, le_rfl, by intro x; simp⟩ ⟨0, le_rfl, by intro x; simp⟩
  rcases hrenorm with ⟨_, ⟨Gbase, Gplus, hbaseWeak, hplusGrad, hplusAE, hplusWeak, _⟩⟩
  have hplusSourceZero : ∀ᵐ z ∂volume.restrict U₁, max (S z - s₀) 0 = 0 := by
    filter_upwards [hsourceNegU₁] with z hz
    exact max_eq_right hz
  have hplusZero : GKEK.WeakSubsolutionWithGradient U₁ A B
      (fun _ => 0) gPos Gplus := by
    refine ⟨hplusGrad, ?_⟩
    intro φ hφ hφU hφnonneg
    have hineq := hplusWeak.2 φ hφ hφU hφnonneg
    have hsourceIntegral :
        ∫ z in U₁, (inner ℝ (B z) (Gplus z) + max (S z - s₀) 0) * φ z ∂volume =
          ∫ z in U₁, inner ℝ (B z) (Gplus z) * φ z ∂volume := by
      apply integral_congr_ae
      filter_upwards [hplusSourceZero] with z hz
      simp [hz]
    rw [hsourceIntegral] at hineq
    simpa [gPos] using hineq
  have hplusZeroU₅r : GKEK.WeakSubsolutionWithGradient U₅r A B
      (fun _ => 0) gPos Gplus :=
    ivlWeakSubsolutionRestrict hU₅rU₁ hU₅ropen hplusZero
  have hHgradShift : GKEK.HasWeakMomentumGradientSpacetimeOn U₁ g GH := by
    have hshift := ivlShiftWeakMomentumGradient U₁ f GH hHgrad c hc
    convert hshift using 1
    ext z
    dsimp [g, c]
    ring
  have hGradEq : Gbase =ᵐ[volume.restrict U₁] GH :=
    ivlWeakGradientAEUnique hU₁open hbaseWeak.1 hHgradShift
  have htopNot : ∀ᵐ z : ℝ × GKEK.Phase d ∂volume, z.1 ≠ 0 := by
    rw [ae_iff]
    simpa using ivlTopFaceNull (d := d)
  have hQ₅rAEU₁ : Q₅r ≤ᵐ[volume] U₁ := by
    filter_upwards [htopNot] with z hztop
    intro hzQ
    have hzQ₁ : z ∈ Q₁ := hQ₅rQ₁ hzQ
    have hzQ₁' : -1 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.q‖ < 1 ∧ ‖z.2.p‖ < 1 := by
      simpa [Q₁, GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
        GKEK.Phase.mk] using hzQ₁
    rcases hzQ₁' with ⟨ht, htle, hq, hp⟩
    have ht0 : z.1 < 0 := lt_of_le_of_ne htle hztop
    change z ∈ U₁
    have hzopen : z ∈ GKEK.kineticOpenCylinder 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0) := by
      simpa [GKEK.kineticOpenCylinder, GKEK.Phase.q, GKEK.Phase.p,
        GKEK.Phase.mk] using ⟨ht, ht0, by simpa [GKEK.Phase.q, GKEK.Phase.p,
          GKEK.Phase.mk] using hq, by simpa [GKEK.Phase.q, GKEK.Phase.p,
          GKEK.Phase.mk] using hp⟩
    change z ∈ U₁
    simpa [U₁] using hzopen
  have hQ₅rMeasureLe : volume.restrict Q₅r ≤ volume.restrict U₁ :=
    Measure.restrict_mono' hQ₅rAEU₁ le_rfl
  have hGradEqQ₅r : Gbase =ᵐ[volume.restrict Q₅r] GH :=
    hGradEq.filter_mono (ae_mono hQ₅rMeasureLe)
  have hGHLpQ₅r : MemLp GH 2 (volume.restrict Q₅r) :=
    hGLpQ₁.mono_measure (Measure.restrict_mono_set volume hQ₅rQ₁)
  have hGbaseLpQ₅r : MemLp Gbase 2 (volume.restrict Q₅r) :=
    hGHLpQ₅r.ae_eq hGradEqQ₅r.symm
  have hplusAEMeasQ₅r : AEStronglyMeasurable Gplus (volume.restrict Q₅r) :=
    hplusGrad.2.1.mono_measure hQ₅rMeasureLe
  have hplusAEQ₅r : ∀ᵐ z ∂volume.restrict Q₅r,
      Gplus z = if 0 < g z then Gbase z else 0 :=
    hplusAE.filter_mono (ae_mono hQ₅rMeasureLe)
  have hplusNormLe : ∀ᵐ z ∂volume.restrict Q₅r, ‖Gplus z‖ ≤ ‖Gbase z‖ := by
    filter_upwards [hplusAEQ₅r] with z hzplus
    rw [hzplus]
    by_cases hgz : 0 < g z <;> simp [hgz]
  have hGplusLpQ₅r : MemLp Gplus 2 (volume.restrict Q₅r) :=
    hGbaseLpQ₅r.norm.mono' hplusAEMeasQ₅r hplusNormLe
  have hfLpQ₅r : MemLp f 2 (volume.restrict Q₅r) :=
    hfLpQ₁.mono_measure (Measure.restrict_mono_set volume hQ₅rQ₁)
  have hfPosLpQ₅r : MemLp (fun z => max (f z) 0) 2 (volume.restrict Q₅r) := by
    simpa using hfLpQ₅r.pos_part
  have hgMeasQ₅r : AEStronglyMeasurable gPos (volume.restrict Q₅r) := by
    have hfMeas : AEStronglyMeasurable f (volume.restrict Q₅r) := hfLpQ₅r.aestronglyMeasurable
    have hcMeas : AEStronglyMeasurable (fun z => c z.1) (volume.restrict Q₅r) :=
      (hc.continuous.comp continuous_fst).aestronglyMeasurable
    have hgMeas : AEStronglyMeasurable g (volume.restrict Q₅r) := by
      have hsumMeas := hfMeas.add hcMeas
      have hsumEq : (fun z => f z + c z.1) =ᵐ[volume.restrict Q₅r] g := by
        filter_upwards with z
        dsimp [g, c]
        ring
      exact AEStronglyMeasurable.congr hsumMeas hsumEq
    have hmaxMeas : AEStronglyMeasurable (fun z => max (g z) 0)
        (volume.restrict Q₅r) :=
      continuous_max.comp_aestronglyMeasurable
        (hgMeas.prodMk aestronglyMeasurable_const)
    simpa [gPos] using hmaxMeas
  have hQ₅rmeas : MeasurableSet Q₅r := ivlCylinderMeasurable (5 * r) h5r
  have hboundQ₅r : ∀ᵐ z ∂volume.restrict Q₅r,
      0 ≤ gPos z ∧ gPos z ≤ max (f z) 0 ∧ max (f z) 0 ≤ 1 := by
    filter_upwards [ae_restrict_mem hQ₅rmeas, hfUpper.filter_mono
      (ae_mono (Measure.restrict_mono_set volume hQ₅rQhalf))] with z hzQ hupper
    rcases hzQ with ⟨ht, htle, hq, hp⟩
    have hsquare : (5 * r) ^ 2 = 25 * r ^ 2 := by ring
    have htime : 0 ≤ z.1 + 25 * r ^ 2 := by nlinarith [ht, hsquare]
    have hshift : 0 ≤ (z.1 + 25 * r ^ 2) * s₀ := mul_nonneg htime hs₀_nonneg
    have hg_le_f : g z ≤ f z := by dsimp [g]; linarith
    refine ⟨le_max_right _ _, max_le_max hg_le_f le_rfl, ?_⟩
    exact max_le_iff.mpr ⟨hupper, by norm_num⟩
  have hGposLpQ₅r' : MemLp gPos 2 (volume.restrict Q₅r) := by
    apply hfPosLpQ₅r.mono' hgMeasQ₅r
    filter_upwards [hboundQ₅r] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg hz.1]
    exact hz.2.1
  have hHplus : GKEK.IsKineticCylinderH (d := d) (5 * r) (by positivity)
      (0, GKEK.Phase.mk 0 0) gPos := by
    refine ⟨Gplus, hGposLpQ₅r', hGplusLpQ₅r, ?_⟩
    exact ivlWeakGradientRestrict hU₅rU₁ hU₅ropen hplusGrad
  exact ⟨hsourceNegU₁, ⟨Gbase, hbaseWeak⟩,
    ⟨hHplus, ⟨Gplus, hplusZeroU₅r⟩⟩, hboundQ₅r⟩

end GKEK.Internal.Regularity

end
