/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrPropIVLRemoveSource
public import GeometricKineticEK.Helper.Regularity.KrLemEnergy
public import GeometricKineticEK.Helper.Regularity.KrPropEE
public import GeometricKineticEK.Helper.Std.StdSobolevChainRule
public import TauCeti.Analysis.Distribution.TestFunction.LinearEquiv

/-! # Intermediate-value gradient split

The gradient split step in the proof of the kinetic intermediate value lemma. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology TestFunction
open scoped ContDiff ENNReal

namespace GKEK.Internal.Regularity

private def ivlSplitFinOneSumEquiv (d : ℕ) : Fin (d + 1) ≃ Fin 1 ⊕ Fin d :=
  (finCongr (by omega : d + 1 = 1 + d)).trans finSumFinEquiv.symm

private def ivlSplitFinOneToReal : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
  { (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toLinearEquiv with
    norm_map' := by
      intro x
      rw [EuclideanSpace.norm_eq]
      simp [PiLp.equivOfUnique, Real.sqrt_sq_eq_abs] }

private noncomputable def ivlSplitFin (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ]
      WithLp 2 (ℝ × GKEK.Pos d) := by
  letI instIVLGradientSplitFinLpFact : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let e1 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (ivlSplitFinOneSumEquiv d)
  let e2 := PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2
    (fun _ : Fin 1 ⊕ Fin d => ℝ)
  let e3 := LinearIsometryEquiv.withLpProdCongr 2 ivlSplitFinOneToReal
    (LinearIsometryEquiv.refl ℝ (GKEK.Pos d))
  exact e1.trans (e2.trans e3)

private noncomputable def ivlSplitTimePositionEquiv (d : ℕ) :
    (ℝ × GKEK.Pos d) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (GKEK.Pos d)).symm.trans
    (ivlSplitFin d).symm.toContinuousLinearEquiv

private noncomputable def ivlSplitStdCoordEquiv (d : ℕ) :
    (ℝ × GKEK.Phase d) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (d + 1)) × GKEK.Pos d :=
  (ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
    (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d))).trans
    ((ContinuousLinearEquiv.prodAssoc ℝ ℝ (GKEK.Pos d) (GKEK.Pos d)).symm.trans
      (ContinuousLinearEquiv.prodCongr (ivlSplitTimePositionEquiv d)
        (ContinuousLinearEquiv.refl ℝ (GKEK.Pos d))))

private theorem ivlSplitTimePositionMeasurePreserving (d : ℕ) :
    MeasurePreserving (ivlSplitTimePositionEquiv d) volume volume := by
  let hToLp : MeasurePreserving (WithLp.toLp 2 : ℝ × GKEK.Pos d →
      WithLp 2 (ℝ × GKEK.Pos d)) := WithLp.volume_preserving_toLp ℝ (GKEK.Pos d)
  let hSplit : MeasurePreserving ((ivlSplitFin d).symm :
      WithLp 2 (ℝ × GKEK.Pos d) → EuclideanSpace ℝ (Fin (d + 1))) :=
    (ivlSplitFin d).symm.measurePreserving
  have h := hSplit.comp hToLp
  change MeasurePreserving ((ivlSplitFin d).symm ∘ WithLp.toLp 2) volume volume
  simpa [ContinuousLinearEquiv.trans_apply] using h

private theorem ivlSplitStdCoordMeasurePreserving (d : ℕ) :
    MeasurePreserving (ivlSplitStdCoordEquiv d) volume volume := by
  let phase : GKEK.Phase d ≃L[ℝ] GKEK.Pos d × GKEK.Pos d :=
    WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  let e1 : ℝ × GKEK.Phase d → ℝ × (GKEK.Pos d × GKEK.Pos d) :=
    Prod.map id phase
  have h1 : MeasurePreserving e1 volume volume := by
    change MeasurePreserving
      (Prod.map id (WithLp.ofLp : GKEK.Phase d → GKEK.Pos d × GKEK.Pos d))
      volume volume
    simpa only [Measure.volume_eq_prod] using
      (MeasurePreserving.prod (MeasurePreserving.id (volume : Measure ℝ))
        (WithLp.volume_preserving_ofLp (GKEK.Pos d) (GKEK.Pos d)))
  let e2 : ℝ × (GKEK.Pos d × GKEK.Pos d) →
      (ℝ × GKEK.Pos d) × GKEK.Pos d := MeasurableEquiv.prodAssoc.symm
  have h2 : MeasurePreserving e2
      (volume : Measure (ℝ × (GKEK.Pos d × GKEK.Pos d)))
      (volume : Measure ((ℝ × GKEK.Pos d) × GKEK.Pos d)) := by
    simpa only [Measure.volume_eq_prod, e2] using
      (measurePreserving_prodAssoc (volume : Measure ℝ)
        (volume : Measure (GKEK.Pos d)) (volume : Measure (GKEK.Pos d))).symm
  let e3 : (ℝ × GKEK.Pos d) × GKEK.Pos d →
      EuclideanSpace ℝ (Fin (d + 1)) × GKEK.Pos d :=
    Prod.map (ivlSplitTimePositionEquiv d) id
  have h3 : MeasurePreserving e3 volume volume := by
    simpa only [Measure.volume_eq_prod, e3] using
      (MeasurePreserving.prod (ivlSplitTimePositionMeasurePreserving d)
        (MeasurePreserving.id (volume : Measure (GKEK.Pos d))))
  have h := h3.comp (h2.comp h1)
  have heq : (ivlSplitStdCoordEquiv d : ℝ × GKEK.Phase d →
      EuclideanSpace ℝ (Fin (d + 1)) × GKEK.Pos d) = e3 ∘ e2 ∘ e1 := by
    funext z
    change (ivlSplitTimePositionEquiv d (z.1, WithLp.fst z.2), WithLp.snd z.2) =
      (ivlSplitTimePositionEquiv d (z.1, WithLp.fst z.2), WithLp.snd z.2)
    rfl
  rw [heq]
  exact h

private def ivlSplitMomentumDirection {d : ℕ} (i : Fin d) : ℝ × GKEK.Phase d :=
  (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))

private instance instRegularityIVLGradientSplitBoundedSMul {d : ℕ} :
    IsBoundedSMul ℝ (ℝ × GKEK.Phase d) :=
  IsBoundedSMul.of_norm_smul_le (fun r z => norm_smul_le r z)

private instance instRegularityIVLGradientSplitContinuousSMul {d : ℕ} :
    ContinuousSMul ℝ (ℝ × GKEK.Phase d) := IsBoundedSMul.continuousSMul

private theorem ivlSplitPartialEqLineDeriv {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hφ : ContDiffAt ℝ 1 φ z) (i : Fin d) :
    lineDeriv ℝ φ z (ivlSplitMomentumDirection i) =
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
  have hpath : (fun t : ℝ => z + t • ivlSplitMomentumDirection i) =
      (fun t => (z.1, GKEK.Phase.mk z.2.q
        (z.2.p + t • EuclideanSpace.single i 1))) := by
    funext t
    apply Prod.ext
    · simp [ivlSplitMomentumDirection]
    · let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
      apply e.injective
      simp only [ivlSplitMomentumDirection, GKEK.Phase.mk, e,
        WithLp.prodContinuousLinearEquiv_apply, GKEK.Phase.q, GKEK.Phase.p]
      change (z.2 + t • GKEK.Phase.mk 0 (EuclideanSpace.single i 1)).ofLp = _
      rw [WithLp.ofLp_add, WithLp.ofLp_smul]
      simp only [GKEK.Phase.mk, WithLp.ofLp_toLp]
      apply Prod.ext <;> simp [Prod.smul_mk]
  have hcomp : (fun t : ℝ => φ (z + t • ivlSplitMomentumDirection i)) =
      (fun t => ψ (z.2.p + t • EuclideanSpace.single i 1)) := by
    funext t
    simp only [ψ]
    rw [congrFun hpath t]
  change deriv (fun t : ℝ => φ (z + t • ivlSplitMomentumDirection i)) 0 = _
  rw [hcomp]
  change lineDeriv ℝ ψ z.2.p (EuclideanSpace.single i 1) = _
  exact hψ.lineDeriv_eq_fderiv

set_option linter.style.haveILetI false in
private theorem ivlSplitLocallyIntegrable {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U)
    {f : ℝ × GKEK.Phase d → ℝ} (hf : GKEK.LocallyMemLpOn volume U f) :
    LocallyIntegrableOn f U volume := by
  apply (locallyIntegrableOn_iff
    (hs := ⟨U, Set.univ, hU, isClosed_univ, by simp⟩)).2
  intro K hKU hK
  letI instIVLGradientSplitLocalFinite : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  exact (hf K hK hKU).integrable (by norm_num)

private theorem ivlSplitWeakGradientLine {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U)
    {f : ℝ × GKEK.Phase d → ℝ} {G : ℝ × GKEK.Phase d → GKEK.Pos d}
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn U f G) (i : Fin d) :
    TauCeti.HasWeakLineDerivOn volume ⟨U, hU⟩ f (fun z => G z i)
      (ivlSplitMomentumDirection i) := by
  have hfLoc := ivlSplitLocallyIntegrable hU hweak.2.2.1
  have hGCoord : GKEK.LocallyMemLpOn volume U (fun z => G z i) := by
    intro K hK hKU
    let coord : GKEK.Pos d →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have hproj := (hweak.2.2.2.1 K hK hKU).continuousLinearMap_comp coord
    simpa [coord, EuclideanSpace.proj, PiLp.proj_apply] using hproj
  have hGLoc := ivlSplitLocallyIntegrable hU hGCoord
  apply (TauCeti.hasWeakLineDerivOn_iff_testFunction
    (μ := volume) (Ω := ⟨U, hU⟩) (u := f) (u' := fun z => G z i)
    (v := ivlSplitMomentumDirection i)).2
  refine ⟨inferInstance, hfLoc, hGLoc, ?_⟩
  intro φ
  have hφ : GKEK.IsSmoothCompactTimePhaseTest (φ : ℝ × GKEK.Phase d → ℝ) :=
    ⟨φ.contDiff, φ.hasCompactSupport⟩
  have hid := hweak.2.2.2.2 φ hφ φ.tsupport_subset i
  have hid' :
      ∫ z in U, lineDeriv ℝ (φ : ℝ × GKEK.Phase d → ℝ) z
        (ivlSplitMomentumDirection i) * f z ∂volume =
        -∫ z in U, φ z * G z i ∂volume := by
    calc
      ∫ z in U, lineDeriv ℝ (φ : ℝ × GKEK.Phase d → ℝ) z
          (ivlSplitMomentumDirection i) * f z ∂volume =
          ∫ z in U, f z * GKEK.spacetimeMomentumPartial
            (φ : ℝ × GKEK.Phase d → ℝ) i z ∂volume := by
              apply setIntegral_congr_fun hU.measurableSet
              intro z hz
              change lineDeriv ℝ (φ : ℝ × GKEK.Phase d → ℝ) z
                (ivlSplitMomentumDirection i) * f z = _
              calc
                _ = GKEK.spacetimeMomentumPartial
                    (φ : ℝ × GKEK.Phase d → ℝ) i z * f z := by
                  rw [ivlSplitPartialEqLineDeriv _ z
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
        (ivlSplitMomentumDirection i) • f z ∂volume =
        ∫ z in U, lineDeriv ℝ (φ : ℝ × GKEK.Phase d → ℝ) z
          (ivlSplitMomentumDirection i) • f z ∂volume := by
            symm
            exact TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
              φ (ivlSplitMomentumDirection i)
    _ = -∫ z in U, φ z • (G z i) ∂volume := by simpa only [smul_eq_mul] using hid'
    _ = -∫ z, φ z • (G z i) ∂volume := by
        congr 1
        exact TauCeti.setIntegral_smul_eq_integral_smul
          (μ := volume) (Ω := ⟨U, hU⟩) (w := fun z => G z i) φ

/-- Support lemma for the gradient split step in the proof of the kinetic intermediate value lemma:
weak momentum-gradient representatives of the same function agree almost everywhere on an open
domain. -/
theorem ivlSplitWeakGradientUnique {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U)
    {f : ℝ × GKEK.Phase d → ℝ}
    {G₁ G₂ : ℝ × GKEK.Phase d → GKEK.Pos d}
    (hG₁ : GKEK.HasWeakMomentumGradientSpacetimeOn U f G₁)
    (hG₂ : GKEK.HasWeakMomentumGradientSpacetimeOn U f G₂) :
    G₁ =ᵐ[volume.restrict U] G₂ := by
  have hcoord (i : Fin d) : ∀ᵐ z ∂volume.restrict U, G₁ z i = G₂ z i :=
    (ivlSplitWeakGradientLine hU hG₁ i).ae_eq (ivlSplitWeakGradientLine hU hG₂ i)
  have hall : ∀ᵐ z ∂volume.restrict U, ∀ i : Fin d, G₁ z i = G₂ z i :=
    ae_all_iff.2 hcoord
  filter_upwards [hall] with z hz
  ext i
  exact hz i

set_option linter.style.haveILetI false in
private theorem ivlSplitLocalMemLpMulCompactContinuous {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (u g : ℝ × GKEK.Phase d → ℝ)
    (hu : GKEK.LocallyMemLpOn volume U u) (hg : Continuous g)
    (hgc : HasCompactSupport g) (hgU : tsupport g ⊆ U) :
    IntegrableOn (fun z => u z * g z) U volume := by
  let K := tsupport g
  have huK : MemLp u 2 (volume.restrict K) := hu K hgc hgU
  letI instIVLGradientSplitCompactFinite : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hgc.measure_lt_top⟩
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
  exact ((integrableOn_iff_integrable_of_support_subset hsupport).mp hproductK).integrableOn

set_option linter.style.haveILetI false in
private theorem ivlSplitLocalMemLpInnerCompactContinuous {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (u g : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hu : GKEK.LocallyMemLpOn volume U u) (hg : Continuous g)
    (hgc : HasCompactSupport g) (hgU : tsupport g ⊆ U) :
    IntegrableOn (fun z => inner ℝ (u z) (g z)) U volume := by
  let K := tsupport g
  have huK : MemLp u 2 (volume.restrict K) := hu K hgc hgU
  letI instIVLGradientSplitInnerFinite : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hgc.measure_lt_top⟩
  have hgLp : MemLp g ⊤ volume := hg.memLp_of_hasCompactSupport hgc
  have hgLpK : MemLp g 2 (volume.restrict K) :=
    (hgLp.restrict K).mono_exponent (by norm_num)
  have hintK : IntegrableOn (fun z => inner ℝ (u z) (g z)) K volume :=
    (memLp_one_iff_integrable).1 <| by
      apply MemLp.of_bilin (inner ℝ) 1 huK hgLpK continuous_inner
      exact Eventually.of_forall fun z => by
        simpa using nnNorm_inner_le_nnNorm (𝕜 := ℝ) (u z) (g z)
  have hsupport : Function.support (fun z => inner ℝ (u z) (g z)) ⊆ K := by
    intro z hz
    by_contra hzK
    have hgzero : g z = 0 := image_eq_zero_of_notMem_tsupport hzK
    have hne : inner ℝ (u z) (g z) ≠ 0 := by
      simpa [Function.mem_support] using hz
    exact hne (by simp [hgzero])
  exact ((integrableOn_iff_integrable_of_support_subset hsupport).mp hintK).integrableOn



private theorem ivlSplitIntegralEqOfSupportSubset {α : Type*} [MeasurableSpace α]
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

private theorem ivlSplitL2NormToRealSqrt {α F : Type*} [MeasurableSpace α]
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

private theorem ivlSplitIntegralNormBound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ]
    (f : α → ℝ) (hf : MemLp f 2 μ) :
    ∫ x, |f x| ∂μ ≤ (eLpNorm f 2 μ).toReal * Real.sqrt (μ Set.univ).toReal := by
  let one : α → ℝ := fun _ => 1
  have hone : MemLp one 2 μ := memLp_const 1
  have hcs := integral_mul_norm_le_Lp_mul_Lq
    (μ := μ) (p := 2) (q := 2) (f := f) (g := one)
      Real.HolderConjugate.two_two
      (by simpa only [show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num] using hf)
      (by simpa only [show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num] using hone)
  have hconst :
      (∫ x, ‖one x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) =
        Real.sqrt (μ Set.univ).toReal := by
    simp [one, Real.sqrt_eq_rpow, Measure.real_def]
  have hpowNorm : (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) =
      (eLpNorm f 2 μ).toReal := by
    have hnorm := ivlSplitL2NormToRealSqrt f hf
    rw [Real.sqrt_eq_rpow] at hnorm
    convert hnorm.symm using 1
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    exact Real.rpow_natCast _ 2
  calc
    ∫ x, |f x| ∂μ = ∫ x, ‖f x‖ * ‖one x‖ ∂μ := by simp [one, Real.norm_eq_abs]
    _ ≤ (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
        (∫ x, ‖one x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := hcs
    _ = (eLpNorm f 2 μ).toReal * Real.sqrt (μ Set.univ).toReal := by
      rw [hpowNorm, hconst]

private instance instRegularityIVLGradientSplitTimePhaseHaar {d : ℕ} :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × GKEK.Phase d)) := by
  rw [Measure.volume_eq_prod]
  exact Measure.prod.instIsAddHaarMeasure _ _

private theorem ivlSplitPartialEqFDeriv {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (i : Fin d) (z : ℝ × GKEK.Phase d) :
    GKEK.spacetimeMomentumPartial φ i z =
      fderiv ℝ φ z (ivlSplitMomentumDirection i) := by
  have hline := ivlSplitPartialEqLineDeriv φ z
    (hφ.contDiffAt.of_le (by norm_num)) i
  have hφAt : ContDiffAt ℝ 1 φ z := hφ.contDiffAt.of_le (by norm_num)
  have hdiff := hφAt.differentiableAt (by norm_num)
  calc
    GKEK.spacetimeMomentumPartial φ i z =
        lineDeriv ℝ φ z (ivlSplitMomentumDirection i) := hline.symm
    _ = fderiv ℝ φ z (ivlSplitMomentumDirection i) := hdiff.lineDeriv_eq_fderiv

set_option maxHeartbeats 400000 in -- Needed to compose the integration-by-parts adapter with the momentum-coordinate derivative.
private theorem ivlSplitMomentumShiftPartialZero {d : ℕ}
    (c : ℝ)
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (i : Fin d) :
    ∫ z, c * GKEK.spacetimeMomentumPartial φ i z ∂volume = 0 := by
  have hparts := TauCeti.integral_bilinear_fderiv_right_eq_neg_left_of_hasCompactSupport
    (E := ℝ × GKEK.Phase d) (μ := (volume : Measure (ℝ × GKEK.Phase d)))
    (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := fun _ : ℝ × GKEK.Phase d => c) (g := φ)
    (fun _ _ => contDiff_const.contDiffAt) (hφ.1.of_le (by norm_num)) hφ.2
    (ivlSplitMomentumDirection i)
  have hzero (z : ℝ × GKEK.Phase d) :
      fderiv ℝ (fun _ : ℝ × GKEK.Phase d => c) z
        (ivlSplitMomentumDirection i) = 0 := by
    simp
  calc
    (∫ z, c * GKEK.spacetimeMomentumPartial φ i z ∂volume) =
        ∫ z, c * fderiv ℝ φ z (ivlSplitMomentumDirection i) ∂volume := by
          apply integral_congr_ae
          filter_upwards with z
          rw [ivlSplitPartialEqFDeriv φ hφ.1 i z]
    _ = -∫ z, fderiv ℝ (fun _ : ℝ × GKEK.Phase d => c) z
          (ivlSplitMomentumDirection i) * φ z ∂volume := hparts
    _ = 0 := by simp

private theorem ivlSplitMomentumShiftPartialZeroOn {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (c : ℝ)
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (hφU : tsupport φ ⊆ U) (i : Fin d) :
    ∫ z in U, c * GKEK.spacetimeMomentumPartial φ i z ∂volume = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact ivlSplitMomentumShiftPartialZero c φ hφ i
  · intro z hz
    have hzφ : z ∉ tsupport φ := fun h => hz (hφU h)
    have hpartial : GKEK.spacetimeMomentumPartial φ i z = 0 := by
      rw [ivlSplitPartialEqFDeriv φ hφ.1 i z]
      rw [fderiv_of_notMem_tsupport ℝ hzφ]
      simp
    simp [hpartial]

set_option linter.style.haveILetI false in
private theorem ivlSplitTimeShiftLocallyMemLp {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (c : ℝ) :
    GKEK.LocallyMemLpOn volume U (fun _ => c) := by
  intro K hK hKU
  have hKfinite : volume K < ⊤ := hK.measure_lt_top
  letI instIVLGradientSplitShiftFinite : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hKfinite⟩
  apply MemLp.of_bound aestronglyMeasurable_const |c|
  exact Eventually.of_forall fun _ => by simp

private theorem ivlSplitShiftWeakMomentumGradient {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (f : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn U f G)
    (c : ℝ) :
    GKEK.HasWeakMomentumGradientSpacetimeOn U (fun z => f z + c) G := by
  rcases hG with ⟨hU, hGmeas, hfLp, hGLp, htest⟩
  have hcLp := ivlSplitTimeShiftLocallyMemLp U c
  have hfShiftLp : GKEK.LocallyMemLpOn volume U (fun z => f z + c) := by
    intro K hK hKU
    exact (hfLp K hK hKU).add (hcLp K hK hKU)
  refine ⟨hU, hGmeas, hfShiftLp, hGLp, ?_⟩
  intro φ hφ hφU i
  have hpartial : Continuous (fun z => GKEK.spacetimeMomentumPartial φ i z) := by
    have hcont := (hφ.1.continuous_fderiv_apply (by norm_num)).comp
      (continuous_id.prodMk (continuous_const :
        Continuous fun _ : ℝ × GKEK.Phase d => ivlSplitMomentumDirection i))
    convert hcont using 1
    funext z
    exact ivlSplitPartialEqFDeriv φ hφ.1 i z
  have hpartialSupp : HasCompactSupport
      (fun z => GKEK.spacetimeMomentumPartial φ i z) := by
    apply HasCompactSupport.of_support_subset_isCompact hφ.2
    intro z hz
    by_contra hzK
    have hzero : GKEK.spacetimeMomentumPartial φ i z = 0 := by
      rw [ivlSplitPartialEqFDeriv φ hφ.1 i z]
      rw [fderiv_of_notMem_tsupport ℝ hzK]
      simp
    have hne : GKEK.spacetimeMomentumPartial φ i z ≠ 0 := by
      simpa [Function.mem_support] using hz
    exact hne hzero
  have hpartialEq : (fun z => GKEK.spacetimeMomentumPartial φ i z) =
      fun z => fderiv ℝ φ z (ivlSplitMomentumDirection i) := by
    funext z
    exact ivlSplitPartialEqFDeriv φ hφ.1 i z
  have hpartialU : tsupport (fun z => GKEK.spacetimeMomentumPartial φ i z) ⊆ U := by
    rw [hpartialEq]
    exact (tsupport_fderiv_apply_subset ℝ (ivlSplitMomentumDirection i)).trans hφU
  have hfpartial : IntegrableOn
      (fun z => f z * GKEK.spacetimeMomentumPartial φ i z) U volume :=
    ivlSplitLocalMemLpMulCompactContinuous U f _ hfLp hpartial hpartialSupp hpartialU
  have hcpartial : IntegrableOn
      (fun z => c * GKEK.spacetimeMomentumPartial φ i z) U volume :=
    ivlSplitLocalMemLpMulCompactContinuous U (fun _ => c) _ hcLp hpartial
      hpartialSupp hpartialU
  have hzero := ivlSplitMomentumShiftPartialZeroOn U c φ hφ hφU i
  have hfun : (fun z => (f z + c) * GKEK.spacetimeMomentumPartial φ i z) =
      fun z => f z * GKEK.spacetimeMomentumPartial φ i z +
        c * GKEK.spacetimeMomentumPartial φ i z := by
    funext z
    ring
  calc
    ∫ z in U, (f z + c) * GKEK.spacetimeMomentumPartial φ i z ∂volume =
        (∫ z in U, f z * GKEK.spacetimeMomentumPartial φ i z ∂volume) +
          ∫ z in U, c * GKEK.spacetimeMomentumPartial φ i z ∂volume := by
      rw [hfun]
      exact integral_add hfpartial hcpartial
    _ = -∫ z in U, G z i * φ z ∂volume := by
      rw [htest φ hφ hφU i, hzero]
      simp

set_option linter.style.haveILetI false in
private theorem ivlSplitShiftWeakSubsolution {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)}
    (hU : IsOpen U)
    {A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d}
    {B : ℝ × GKEK.Phase d → GKEK.Pos d} {S f : ℝ × GKEK.Phase d → ℝ}
    {lam Λ : ℝ} (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (hsub : GKEK.IsWeakSubsolution U A B S f) (a : ℝ) :
    ∃ G, GKEK.WeakSubsolutionWithGradient U A B S (fun z => f z - a) G ∧
      G =ᵐ[volume.restrict U] Classical.choose hsub := by
  let G := Classical.choose hsub
  have hG : GKEK.WeakSubsolutionWithGradient U A B S f G := Classical.choose_spec hsub
  have hpair : ∀ G, GKEK.WeakSubsolutionWithGradient U A B S f G →
      ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ U →
        IntegrableOn (fun z => f z * GKEK.kineticTransport φ z) U volume ∧
        IntegrableOn (fun z => inner ℝ (A z (G z)) (GKEK.gradP φ z)) U volume ∧
        IntegrableOn (fun z => (inner ℝ (B z) (G z) + S z) * φ z) U volume := by
    intro G hG φ hφ hφU
    have htest := kinetic_test_derivative_supports hφ.1
    have hTcompact : HasCompactSupport (GKEK.kineticTransport φ) :=
      hφ.2.of_isClosed_subset (isClosed_tsupport (f := GKEK.kineticTransport φ))
        htest.1.2
    have hPcompact : HasCompactSupport (GKEK.gradP φ) :=
      hφ.2.of_isClosed_subset (isClosed_tsupport (f := GKEK.gradP φ)) htest.2.2
    have hT : tsupport (GKEK.kineticTransport φ) ⊆ U := htest.1.2.trans hφU
    have hP : tsupport (GKEK.gradP φ) ⊆ U := htest.2.2.trans hφU
    have hterms := kinetic_coefficient_terms_locally_memLp hcoef hG.1.2.2.2.1
    exact ⟨ivlSplitLocalMemLpMulCompactContinuous U f _ hG.1.2.2.1
        htest.1.1 hTcompact hT,
      ivlSplitLocalMemLpInnerCompactContinuous U (fun z => A z (G z)) _ hterms.1
        htest.2.1 hPcompact hP,
      ivlSplitLocalMemLpMulCompactContinuous U
        (fun z => inner ℝ (B z) (G z) + S z) φ hterms.2 hφ.1.continuous
        hφ.2 hφU⟩
  have hSlocMem : GKEK.LocallyMemLpOn volume U S := by
    intro K hK hKU
    rcases hcoef with ⟨_, _, _, _, _, _, hSBounded⟩
    change MemLp S ⊤ (volume.restrict Set.univ) at hSBounded
    have hS : MemLp S ⊤ volume := by simpa using hSBounded
    letI instIVLGradientSplitLocalFinite : IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa using hK.measure_lt_top⟩
    exact (hS.mono_measure Measure.restrict_le_self).mono_exponent (by norm_num)
  have hSlocal := ivlSplitLocallyIntegrable hU hSlocMem
  have hshift := (GKEK.Internal.Regularity.fluxOperations U A B S f ⟨G, hG⟩
    hpair (fun _ => -a) contDiff_const 1 (by norm_num) S hSlocal
    (Eventually.of_forall fun _ => le_rfl)).1
  rcases (show GKEK.IsWeakSubsolution U A B S (fun z => f z - a) by
    simpa [sub_eq_add_neg] using hshift) with ⟨Gshift, hGshift⟩
  have hgradShift := ivlSplitShiftWeakMomentumGradient U f G hG.1
    (-a)
  have hgradShift' : GKEK.HasWeakMomentumGradientSpacetimeOn U
      (fun z => f z - a) G := by
    simpa [sub_eq_add_neg] using hgradShift
  have hunique := ivlSplitWeakGradientUnique hU hgradShift' hGshift.1
  exact ⟨Gshift, hGshift, hunique.symm⟩



private theorem ivlSplitOpenCylinderOpen {d : ℕ} (R : ℝ) (hR : 0 < R) :
    IsOpen (GKEK.kineticOpenCylinder (d := d) R hR (0, GKEK.Phase.mk 0 0)) := by
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.q‖) := by
    fun_prop [GKEK.Phase.q]
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.p‖) := by
    fun_prop [GKEK.Phase.p]
  have hset : IsOpen {z : ℝ × GKEK.Phase d |
      -R ^ 2 < z.1 ∧ z.1 < 0 ∧ ‖z.2.q‖ < R ^ 3 ∧ ‖z.2.p‖ < R} :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt hq continuous_const).inter (isOpen_lt hp continuous_const)))
  simpa [GKEK.kineticOpenCylinder, GKEK.Phase.q, GKEK.Phase.p,
    GKEK.Phase.mk, Set.ofPred_and] using hset

private theorem ivlSplitWeakGradientRestrict {d : ℕ}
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
    let T := fun z => f z * GKEK.spacetimeMomentumPartial φ i z
    let R := fun z => G z i * φ z
    have hTsupp : Function.support T ⊆ V := by
      apply Function.support_subset_iff'.2
      intro z hzV
      have hzero : GKEK.spacetimeMomentumPartial φ i z = 0 := by
        have hnotGrad : z ∉ tsupport (GKEK.gradP φ) :=
          fun hzGrad => hzV (hφV (htest.2.2 hzGrad))
        have hzeroGrad : GKEK.gradP φ z = 0 :=
          image_eq_zero_of_notMem_tsupport hnotGrad
        have hcomponent : GKEK.spacetimeMomentumPartial φ i z =
            GKEK.gradP φ z i := by
          let ψ : GKEK.Pos d → ℝ := fun p => φ (z.1, GKEK.Phase.mk z.2.q p)
          unfold GKEK.spacetimeMomentumPartial GKEK.gradP
          change fderiv ℝ ψ z.2.p (EuclideanSpace.single i 1) = _
          calc
            _ = inner ℝ (gradient ψ z.2.p) (EuclideanSpace.single i 1) :=
              inner_gradient_left.symm
            _ = gradient ψ z.2.p i := by
              rw [EuclideanSpace.inner_single_right]
              simp
        have hzeroCoord : GKEK.gradP φ z i = 0 := by
          rw [hzeroGrad]
          simp
        rw [hcomponent, hzeroCoord]
      simp [T, hzero]
    have hRsupp : Function.support R ⊆ V := by
      apply Function.support_subset_iff'.2
      intro z hzV
      have hzero : φ z = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        exact fun hz => hzV (hφV hz)
      simp [R, hzero]
    rw [← ivlSplitIntegralEqOfSupportSubset hUV hG.1.measurableSet hV.measurableSet T hTsupp,
      ← ivlSplitIntegralEqOfSupportSubset hUV hG.1.measurableSet hV.measurableSet R hRsupp]
    exact hG.2.2.2.2 φ hφ (hφV.trans hUV) i

private theorem ivlSplitDirectionMap {d : ℕ} (i : Fin d) :
    ivlSplitStdCoordEquiv d (ivlSplitMomentumDirection i) =
      (0, WithLp.toLp 2 (Pi.single i (1 : ℝ))) := by
  change (ivlSplitTimePositionEquiv d (0, 0), EuclideanSpace.single i 1) = _
  apply Prod.ext
  · simp [ivlSplitTimePositionEquiv, ivlSplitFin, ivlSplitFinOneSumEquiv,
      ivlSplitFinOneToReal]
  · rfl

set_option linter.style.haveILetI false in
private theorem ivlSplitLocallyIntegrableEuclidean {k d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (k + 1)) × GKEK.Pos d)} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin (k + 1)) × GKEK.Pos d → ℝ}
    (hf : ∀ K, IsCompact K → K ⊆ U → MemLp f 2 (volume.restrict K)) :
    LocallyIntegrableOn f U volume := by
  apply (locallyIntegrableOn_iff
    (hs := ⟨U, Set.univ, hU, isClosed_univ, by simp⟩)).2
  intro K hKU hK
  letI instIVLGradientSplitEuclideanLocalFinite :
      IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  exact (hf K hK hKU).integrable (by norm_num)

private theorem ivlSplitLevelSetGradientZero {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U)
    {f : ℝ × GKEK.Phase d → ℝ} {G : ℝ × GKEK.Phase d → GKEK.Pos d}
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn U f G) (a : ℝ) :
    ∀ᵐ z ∂volume.restrict U, f z = a → G z = 0 := by
  let e := ivlSplitStdCoordEquiv d
  let V : Set (EuclideanSpace ℝ (Fin (d + 1)) × GKEK.Pos d) := e.symm ⁻¹' U
  have hV : IsOpen V := hU.preimage e.symm.continuous
  let Ω : TopologicalSpace.Opens
      (EuclideanSpace ℝ (Fin (d + 1)) × GKEK.Pos d) := ⟨V, hV⟩
  let UOpen : TopologicalSpace.Opens (ℝ × GKEK.Phase d) := ⟨U, hU⟩
  let u : EuclideanSpace ℝ (Fin (d + 1)) × GKEK.Pos d → ℝ := fun y => f (e.symm y)
  let g : EuclideanSpace ℝ (Fin (d + 1)) × GKEK.Pos d → Fin d → ℝ :=
    fun y => PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ) (G (e.symm y))
  have hMPsymm := MeasurePreserving.symm e.toHomeomorph.toMeasurableEquiv
    (ivlSplitStdCoordMeasurePreserving d)
  have hMapU : Measure.map e.symm (volume.restrict V) = volume.restrict U := by
    simpa [V] using (hMPsymm.restrict_preimage hU.measurableSet).map_eq
  have hu : ∀ K : Set _, IsCompact K → K ⊆ V →
      MemLp u 2 (volume.restrict K) := by
    intro K hK hKV
    let KX : Set (ℝ × GKEK.Phase d) := e.symm '' K
    have hKX : IsCompact KX := hK.image e.symm.continuous
    have hKXU : KX ⊆ U := by
      rintro x ⟨y, hy, rfl⟩
      simpa [V] using hKV hy
    have hMapK : Measure.map e.symm (volume.restrict K) = volume.restrict KX := by
      have hpre : e.symm ⁻¹' KX = K := by
        ext y
        simp [KX]
      rw [← hpre]
      exact (hMPsymm.restrict_preimage hKX.measurableSet).map_eq
    have hcomp : MemLp f 2 (Measure.map e.symm (volume.restrict K)) := by
      rw [hMapK]
      exact hweak.2.2.1 KX hKX hKXU
    exact hcomp.comp_of_map e.symm.continuous.measurable.aemeasurable
  have hg : ∀ K : Set _, IsCompact K → K ⊆ V →
      MemLp (fun y => fun i : Fin d => g y i) 2 (volume.restrict K) := by
    intro K hK hKV
    let KX : Set (ℝ × GKEK.Phase d) := e.symm '' K
    have hKX : IsCompact KX := hK.image e.symm.continuous
    have hKXU : KX ⊆ U := by
      rintro x ⟨y, hy, rfl⟩
      simpa [V] using hKV hy
    have hMapK : Measure.map e.symm (volume.restrict K) = volume.restrict KX := by
      have hpre : e.symm ⁻¹' KX = K := by
        ext y
        simp [KX]
      rw [← hpre]
      exact (hMPsymm.restrict_preimage hKX.measurableSet).map_eq
    have hcomp : MemLp G 2 (Measure.map e.symm (volume.restrict K)) := by
      rw [hMapK]
      exact hweak.2.2.2.1 KX hKX hKXU
    have hcomp' := hcomp.comp_of_map e.symm.continuous.measurable.aemeasurable
    have hcomp'' := hcomp'.continuousLinearMap_comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toContinuousLinearMap
    simpa [g, PiLp.coe_continuousLinearEquiv] using hcomp''
  have hweakLine (j : Fin d) :
      TauCeti.HasWeakLineDerivOn volume Ω u (fun y => g y j)
        (0, WithLp.toLp 2 (Pi.single j (1 : ℝ))) := by
    have huLoc := ivlSplitLocallyIntegrableEuclidean hV hu
    have hGCoord : ∀ K : Set _, IsCompact K → K ⊆ V →
        MemLp (fun y => g y j) 2 (volume.restrict K) := by
      intro K hK hKV
      let π : (Fin d → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j
      have hπ := (hg K hK hKV).continuousLinearMap_comp π
      have heq : (fun y => π (fun i : Fin d => g y i)) = fun y => g y j := by
        funext y
        rfl
      exact (MeasureTheory.memLp_congr_ae
        (Eventually.of_forall fun y => congrFun heq y)).mp hπ
    have hGLoc := ivlSplitLocallyIntegrableEuclidean hV hGCoord
    apply (TauCeti.hasWeakLineDerivOn_iff_testFunction
      (μ := volume) (Ω := Ω) (u := u) (u' := fun y => g y j)
      (v := (0, WithLp.toLp 2 (Pi.single j (1 : ℝ))))).2
    refine ⟨inferInstance, huLoc, hGLoc, ?_⟩
    intro ψ
    let φ := e.symm.transportTestFunction
      (show MapsTo e.symm (↑Ω) (↑UOpen) from fun _ hy => hy) ψ
    have hφ : GKEK.IsSmoothCompactTimePhaseTest (φ : ℝ × GKEK.Phase d → ℝ) :=
      ⟨φ.contDiff, φ.hasCompactSupport⟩
    have hφU : tsupport (φ : ℝ × GKEK.Phase d → ℝ) ⊆ U := φ.tsupport_subset
    have hidentity := hweak.2.2.2.2 φ hφ hφU j
    have hleft :
        ∫ y in V, lineDeriv ℝ (ψ : _ → ℝ) y
          (0, WithLp.toLp 2 (Pi.single j (1 : ℝ))) * u y ∂volume =
        ∫ x in U, GKEK.spacetimeMomentumPartial
          (φ : ℝ × GKEK.Phase d → ℝ) j x * f x ∂volume := by
      have hcomp : MeasurePreserving e.symm (volume.restrict V) (volume.restrict U) := by
        simpa [V] using hMPsymm.restrict_preimage hU.measurableSet
      have hint := hcomp.integral_comp e.symm.toHomeomorph.measurableEmbedding
        (fun x => GKEK.spacetimeMomentumPartial
          (φ : ℝ × GKEK.Phase d → ℝ) j x * f x)
      calc
        ∫ y in V, lineDeriv ℝ (ψ : _ → ℝ) y
            (0, WithLp.toLp 2 (Pi.single j (1 : ℝ))) * u y ∂volume =
            ∫ y in V, GKEK.spacetimeMomentumPartial
              (φ : ℝ × GKEK.Phase d → ℝ) j (e.symm y) * f (e.symm y) ∂volume := by
                apply setIntegral_congr_fun hV.measurableSet
                intro y hy
                have hψfun : (φ : ℝ × GKEK.Phase d → ℝ) = fun x => ψ (e x) := by
                  funext x
                  simp [φ, ContinuousLinearEquiv.transportTestFunction_apply]
                have hdir := ivlSplitDirectionMap j
                have hline : lineDeriv ℝ (ψ : _ → ℝ) y
                    (0, WithLp.toLp 2 (Pi.single j (1 : ℝ))) =
                    GKEK.spacetimeMomentumPartial
                      (φ : ℝ × GKEK.Phase d → ℝ) j (e.symm y) := by
                  have hcompPath : (fun t : ℝ => (ψ : _ → ℝ)
                      (y + t • (0, WithLp.toLp 2 (Pi.single j 1)))) =
                      (fun t => (φ : ℝ × GKEK.Phase d → ℝ)
                        (e.symm y + t • ivlSplitMomentumDirection j)) := by
                    funext t
                    rw [hψfun]
                    congr 1
                    change y + t • (0, WithLp.toLp 2 (Pi.single j 1)) =
                      e (e.symm y + t • ivlSplitMomentumDirection j)
                    rw [map_add, map_smul, e.apply_symm_apply, hdir]
                  calc
                    lineDeriv ℝ (ψ : _ → ℝ) y
                        (0, WithLp.toLp 2 (Pi.single j 1)) =
                        lineDeriv ℝ (φ : ℝ × GKEK.Phase d → ℝ)
                          (e.symm y) (ivlSplitMomentumDirection j) := by
                            change deriv (fun t : ℝ => (ψ : _ → ℝ)
                                (y + t • (0, WithLp.toLp 2 (Pi.single j 1)))) 0 =
                              deriv (fun t : ℝ => (φ : ℝ × GKEK.Phase d → ℝ)
                                (e.symm y + t • ivlSplitMomentumDirection j)) 0
                            rw [hcompPath]
                    _ = GKEK.spacetimeMomentumPartial
                        (φ : ℝ × GKEK.Phase d → ℝ) j (e.symm y) :=
                          ivlSplitPartialEqLineDeriv φ (e.symm y)
                            (φ.contDiff.contDiffAt.of_le (by norm_num)) j
                calc
                  lineDeriv ℝ (ψ : _ → ℝ) y
                      (0, WithLp.toLp 2 (Pi.single j 1)) * u y =
                      lineDeriv ℝ (ψ : _ → ℝ) y
                        (0, WithLp.toLp 2 (Pi.single j 1)) * f (e.symm y) := rfl
                  _ = GKEK.spacetimeMomentumPartial
                      (φ : ℝ × GKEK.Phase d → ℝ) j (e.symm y) * f (e.symm y) := by
                        rw [hline]
        _ = ∫ x in U, GKEK.spacetimeMomentumPartial
            (φ : ℝ × GKEK.Phase d → ℝ) j x * f x ∂volume := hint
    have hright :
        ∫ y in V, ψ y * g y j ∂volume =
        ∫ x in U, (φ : ℝ × GKEK.Phase d → ℝ) x * G x j ∂volume := by
      have hcomp : MeasurePreserving e.symm (volume.restrict V) (volume.restrict U) := by
        simpa [V] using hMPsymm.restrict_preimage hU.measurableSet
      have hint := hcomp.integral_comp e.symm.toHomeomorph.measurableEmbedding
        (fun x => (φ : ℝ × GKEK.Phase d → ℝ) x * G x j)
      have hψfun : (φ : ℝ × GKEK.Phase d → ℝ) = fun x => ψ (e x) := by
        funext x
        simp [φ, ContinuousLinearEquiv.transportTestFunction_apply]
      calc
        ∫ y in V, ψ y * g y j ∂volume =
            ∫ y in V, (φ : ℝ × GKEK.Phase d → ℝ) (e.symm y) * G (e.symm y) j ∂volume := by
              apply setIntegral_congr_fun hV.measurableSet
              intro y hy
              change ψ y * (G (e.symm y)) j =
                (φ : ℝ × GKEK.Phase d → ℝ) (e.symm y) * (G (e.symm y)) j
              rw [hψfun]
              simp
        _ = ∫ x in U, (φ : ℝ × GKEK.Phase d → ℝ) x * G x j ∂volume := hint
    have hidentity' :
        ∫ x in U, GKEK.spacetimeMomentumPartial
          (φ : ℝ × GKEK.Phase d → ℝ) j x * f x ∂volume =
        -∫ x in U, (φ : ℝ × GKEK.Phase d → ℝ) x * G x j ∂volume := by
      calc
        _ = ∫ x in U, f x * GKEK.spacetimeMomentumPartial
            (φ : ℝ × GKEK.Phase d → ℝ) j x ∂volume := by
              apply setIntegral_congr_fun hU.measurableSet
              intro x hx
              ring
        _ = -∫ x in U, G x j * φ x ∂volume := hidentity
        _ = -∫ x in U, φ x * G x j ∂volume := by
              congr 1
              apply setIntegral_congr_fun hU.measurableSet
              intro x hx
              ring
    have hset :
        ∫ y in V, lineDeriv ℝ (ψ : _ → ℝ) y
          (0, WithLp.toLp 2 (Pi.single j (1 : ℝ))) * u y ∂volume =
        -∫ y in V, ψ y * g y j ∂volume := by
      rw [hleft, hright]
      exact hidentity'
    calc
      ∫ y, lineDeriv ℝ (ψ : _ → ℝ) y
          (0, WithLp.toLp 2 (Pi.single j (1 : ℝ))) • u y ∂volume =
          ∫ y in V, lineDeriv ℝ (ψ : _ → ℝ) y
            (0, WithLp.toLp 2 (Pi.single j (1 : ℝ))) • u y ∂volume := by
              symm
              exact TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
                ψ (0, WithLp.toLp 2 (Pi.single j 1))
      _ = -∫ y in V, ψ y • g y j ∂volume := by simpa only [smul_eq_mul] using hset
      _ = -∫ y, ψ y • g y j ∂volume := by
          congr 1
          exact TauCeti.setIntegral_smul_eq_integral_smul
            (μ := volume) (Ω := Ω) (w := fun y => g y j) ψ
  have hStd := GKEK.Internal.Std.sobolevChainRule Ω u g hu hg hweakLine
  have hlevel := hStd.2.2 a
  have hlevel' : ∀ᵐ y ∂volume.restrict V, u y = a → ∀ j : Fin d, g y j = 0 := by
    exact hlevel
  have hpush : ∀ᵐ z ∂volume.restrict U, f z = a → G z = 0 := by
    have hAEmap : Measure.map e (volume.restrict U) = volume.restrict V := by
      have hpre : e ⁻¹' V = U := by
        ext x
        change e.symm (e x) ∈ U ↔ x ∈ U
        simp
      calc
        Measure.map e (volume.restrict U) =
            Measure.map e (volume.restrict (e ⁻¹' V)) := by rw [hpre]
        _ = volume.restrict V :=
            ((ivlSplitStdCoordMeasurePreserving d).restrict_preimage
              hV.measurableSet).map_eq
    have hlev := hlevel'
    -- Pull the coordinate almost-everywhere statement back through the measure-preserving map.
    have hcomp : ∀ᵐ z ∂volume.restrict U,
        (u (e z) = a → ∀ j : Fin d, g (e z) j = 0) := by
      rw [← hAEmap] at hlev
      exact ae_of_ae_map e.continuous.measurable.aemeasurable hlev
    filter_upwards [hcomp] with z hz hza
    have huEq : u (e z) = f z := by simp [u]
    have hgEq : g (e z) = fun i => G z i := by
      funext i
      simp [g]
    have hzero := hz (by simpa [huEq] using hza)
    ext i
    simpa [hgEq] using hzero i
  exact hpush

private theorem ivlSplitCylinderSubset {d : ℕ} {r R : ℝ} (hr : 0 < r)
    (hR : r ≤ R) :
    GKEK.kineticCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0) ⊆
      GKEK.kineticCylinder (d := d) R (lt_of_lt_of_le hr hR)
        (0, GKEK.Phase.mk 0 0) := by
  intro z hz
  have hz' : -r ^ 2 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.q‖ < r ^ 3 ∧ ‖z.2.p‖ < r := by
    simpa [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
      GKEK.Phase.mk] using hz
  rcases hz' with ⟨ht, ht0, hq, hp⟩
  have hR2 : r ^ 2 ≤ R ^ 2 := by gcongr
  have hR3 : r ^ 3 ≤ R ^ 3 := by gcongr
  have hzR : -R ^ 2 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.q‖ < R ^ 3 ∧ ‖z.2.p‖ < R := by
    refine ⟨?_, ht0, ?_, ?_⟩
    · nlinarith
    · exact lt_of_lt_of_le hq hR3
    · exact lt_of_lt_of_le hp hR
  simpa [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
    GKEK.Phase.mk] using hzR

private theorem ivlSplitCylinderMeasurable {d : ℕ} (r : ℝ) (hr : 0 < r) :
    MeasurableSet (GKEK.kineticCylinder (d := d) r hr
      (0, GKEK.Phase.mk 0 0)) := by
  simp only [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]
  measurability

private theorem ivlSplitOpenCylinderSubset {d : ℕ} {r R : ℝ} (hr : 0 < r)
    (hR : r ≤ R) :
    GKEK.kineticOpenCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0) ⊆
      GKEK.kineticOpenCylinder (d := d) R (lt_of_lt_of_le hr hR)
        (0, GKEK.Phase.mk 0 0) := by
  intro z hz
  have hz' : -r ^ 2 < z.1 ∧ z.1 < 0 ∧ ‖z.2.q‖ < r ^ 3 ∧ ‖z.2.p‖ < r := by
    simpa [GKEK.kineticOpenCylinder, GKEK.Phase.q, GKEK.Phase.p,
      GKEK.Phase.mk] using hz
  rcases hz' with ⟨ht, ht0, hq, hp⟩
  have hR2 : r ^ 2 ≤ R ^ 2 := by gcongr
  have hR3 : r ^ 3 ≤ R ^ 3 := by gcongr
  have hzR : -R ^ 2 < z.1 ∧ z.1 < 0 ∧ ‖z.2.q‖ < R ^ 3 ∧ ‖z.2.p‖ < R := by
    exact ⟨by nlinarith, ht0, lt_of_lt_of_le hq hR3, lt_of_lt_of_le hp hR⟩
  simpa [GKEK.kineticOpenCylinder, GKEK.Phase.q, GKEK.Phase.p,
    GKEK.Phase.mk] using hzR

set_option maxHeartbeats 400000 in -- Integration by parts expands the time-affine shift and momentum derivative.
private theorem ivlSplitTimeAffinePartialZero {d : ℕ}
    (a b : ℝ) (φ : ℝ × GKEK.Phase d → ℝ)
    (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) (i : Fin d) :
    ∫ z, (a * z.1 + b) * GKEK.spacetimeMomentumPartial φ i z ∂volume = 0 := by
  have hparts := TauCeti.integral_bilinear_fderiv_right_eq_neg_left_of_hasCompactSupport
    (E := ℝ × GKEK.Phase d) (μ := (volume : Measure (ℝ × GKEK.Phase d)))
    (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := fun z : ℝ × GKEK.Phase d => a * z.1 + b) (g := φ)
    (by
      intro z hz
      have hc : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => a * z.1 + b) := by
        fun_prop
      exact hc.contDiffAt.of_le (by norm_num))
    (hφ.1.of_le (by norm_num)) hφ.2 (ivlSplitMomentumDirection i)
  have hzero (z : ℝ × GKEK.Phase d) :
      fderiv ℝ (fun z : ℝ × GKEK.Phase d => a * z.1) z
        (ivlSplitMomentumDirection i) = 0 := by
    have hc : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => a * z.1) := by
      fun_prop
    have hcAt : ContDiffAt ℝ 1 (fun z : ℝ × GKEK.Phase d => a * z.1) z :=
      hc.contDiffAt.of_le (by norm_num)
    have hdiff := hcAt.differentiableAt (by norm_num)
    rw [← hdiff.lineDeriv_eq_fderiv]
    change deriv (fun t : ℝ => a * (z + t • ivlSplitMomentumDirection i).1) 0 = 0
    have hpath : (fun t : ℝ => a * (z + t • ivlSplitMomentumDirection i).1) =
        fun _ => a * z.1 := by
      funext t
      simp [ivlSplitMomentumDirection]
    rw [hpath]
    simp
  calc
    (∫ z, (a * z.1 + b) * GKEK.spacetimeMomentumPartial φ i z ∂volume) =
        ∫ z, (a * z.1 + b) *
          fderiv ℝ φ z (ivlSplitMomentumDirection i) ∂volume := by
          apply integral_congr_ae
          filter_upwards with z
          rw [ivlSplitPartialEqFDeriv φ hφ.1 i z]
    _ = -∫ z, fderiv ℝ (fun z : ℝ × GKEK.Phase d => a * z.1 + b) z
          (ivlSplitMomentumDirection i) * φ z ∂volume := hparts
    _ = 0 := by simp [hzero]

private theorem ivlSplitTimeAffinePartialZeroOn {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (a b : ℝ)
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (hφU : tsupport φ ⊆ U) (i : Fin d) :
    ∫ z in U, (a * z.1 + b) * GKEK.spacetimeMomentumPartial φ i z ∂volume = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact ivlSplitTimeAffinePartialZero a b φ hφ i
  · intro z hz
    have hzφ : z ∉ tsupport φ := fun h => hz (hφU h)
    have hpartial : GKEK.spacetimeMomentumPartial φ i z = 0 := by
      rw [ivlSplitPartialEqFDeriv φ hφ.1 i z]
      rw [fderiv_of_notMem_tsupport ℝ hzφ]
      simp
    simp [hpartial]

private theorem ivlSplitTimeAffineShiftWeakGradient {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (a b : ℝ)
    (f : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn U f G)
    (hshift : GKEK.LocallyMemLpOn volume U
      (fun z => f z + (a * z.1 + b))) :
    GKEK.HasWeakMomentumGradientSpacetimeOn U
      (fun z => f z + (a * z.1 + b)) G := by
  rcases hG with ⟨hU, hGmeas, hfLp, hGLp, htest⟩
  have hcLp : GKEK.LocallyMemLpOn volume U (fun z => a * z.1 + b) := by
    intro K hK hKU
    have hsum := (hshift K hK hKU).sub (hfLp K hK hKU)
    convert hsum using 1
    ext z
    dsimp
    ring_nf
  refine ⟨hU, hGmeas, hshift, hGLp, ?_⟩
  intro φ hφ hφU i
  have hpartial : Continuous (fun z => GKEK.spacetimeMomentumPartial φ i z) := by
    have hcont := (hφ.1.continuous_fderiv_apply (by norm_num)).comp
      (continuous_id.prodMk (continuous_const :
        Continuous fun _ : ℝ × GKEK.Phase d => ivlSplitMomentumDirection i))
    convert hcont using 1
    funext z
    exact ivlSplitPartialEqFDeriv φ hφ.1 i z
  have hpartialSupp : HasCompactSupport
      (fun z => GKEK.spacetimeMomentumPartial φ i z) := by
    apply HasCompactSupport.of_support_subset_isCompact hφ.2
    intro z hz
    by_contra hzK
    have hzero : GKEK.spacetimeMomentumPartial φ i z = 0 := by
      rw [ivlSplitPartialEqFDeriv φ hφ.1 i z]
      rw [fderiv_of_notMem_tsupport ℝ hzK]
      simp
    have hne : GKEK.spacetimeMomentumPartial φ i z ≠ 0 := by
      simpa [Function.mem_support] using hz
    exact hne hzero
  have hpartialU : tsupport
      (fun z => GKEK.spacetimeMomentumPartial φ i z) ⊆ U := by
    rw [show (fun z => GKEK.spacetimeMomentumPartial φ i z) =
      fun z => fderiv ℝ φ z (ivlSplitMomentumDirection i) by
        funext z
        exact ivlSplitPartialEqFDeriv φ hφ.1 i z]
    exact (tsupport_fderiv_apply_subset ℝ (ivlSplitMomentumDirection i)).trans hφU
  have hfpartial : IntegrableOn
      (fun z => f z * GKEK.spacetimeMomentumPartial φ i z) U volume :=
    ivlSplitLocalMemLpMulCompactContinuous U f _ hfLp hpartial hpartialSupp hpartialU
  have hcpartial : IntegrableOn
      (fun z => (a * z.1 + b) * GKEK.spacetimeMomentumPartial φ i z) U volume :=
    ivlSplitLocalMemLpMulCompactContinuous U (fun z => a * z.1 + b) _ hcLp
      hpartial hpartialSupp hpartialU
  have hzero := ivlSplitTimeAffinePartialZeroOn U a b φ hφ hφU i
  have hfun :
      (fun z => (f z + (a * z.1 + b)) * GKEK.spacetimeMomentumPartial φ i z) =
        fun z => f z * GKEK.spacetimeMomentumPartial φ i z +
          (a * z.1 + b) * GKEK.spacetimeMomentumPartial φ i z := by
    funext z
    ring
  calc
    ∫ z in U, (f z + (a * z.1 + b)) * GKEK.spacetimeMomentumPartial φ i z ∂volume =
        (∫ z in U, f z * GKEK.spacetimeMomentumPartial φ i z ∂volume) +
          ∫ z in U, (a * z.1 + b) * GKEK.spacetimeMomentumPartial φ i z ∂volume := by
      rw [hfun]
      exact integral_add hfpartial hcpartial
    _ = -∫ z in U, G z i * φ z ∂volume := by
      rw [htest φ hφ hφU i, hzero]
      simp

-- The frozen export has a deeply nested dependent-let target and composes two large energy
-- estimates; a larger budget keeps its elaboration bounded without changing the statement.
set_option linter.unusedVariables false in
set_option linter.style.longLine false in
set_option maxHeartbeats 800000 in
-- reason for change: the exact frozen statement and its two energy estimates exceed the default budget.
/-- **The gradient split step in the proof of the kinetic intermediate value lemma**. -/
theorem intermediateValueGradientSplit {d : ℕ} (lam Λ : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (δ₁ δ₂ r θ H : ℝ) (hδ₁ : 0 < δ₁) (hδ₁1 : δ₁ < 1) (hδ₂ : 0 < δ₂) (hδ₂1 : δ₂ < 1) (hr : 0 < r) (hr1 : r ≤ 1 / 20) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d) (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ) (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S) (hf : GKEK.IsWeakSubsolution (GKEK.kineticOpenCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0)) A B S f) (hfH : GKEK.IsKineticCylinderH (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0) f) (hH : 1 + (eLpNorm S ⊤ (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0)))).toReal ≤ H) (hfUpper : ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num) (0, GKEK.Phase.mk 0 0)), f z ≤ 1) (hsource : 25 * r ^ 2 * (eLpNorm S ⊤ (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0)))).toReal ≤ δ₁ / 2) (hdensity₁ : ENNReal.ofReal δ₁ * volume (GKEK.kineticCylinder (d := d) r hr (-2 * r ^ 2, GKEK.Phase.mk 0 0)) ≤ volume ({z | f z ≤ 0} ∩ GKEK.kineticCylinder (d := d) r hr (-2 * r ^ 2, GKEK.Phase.mk 0 0))) (hdensity₂ : ENNReal.ofReal δ₂ * volume (GKEK.kineticCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0)) ≤ volume ({z | 1 - θ ≤ f z} ∩ GKEK.kineticCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0))), let s₀ : ℝ := (eLpNorm S ⊤ (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0)))).toReal; let Q₁ : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0); let Q₅r : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder (5 * r) (by positivity) (0, GKEK.Phase.mk 0 0); let U₅r : Set (ℝ × GKEK.Phase d) := GKEK.kineticOpenCylinder (5 * r) (by positivity) (0, GKEK.Phase.mk 0 0); let gPos : ℝ × GKEK.Phase d → ℝ := fun z => max (f z - (z.1 + 25 * r ^ 2) * s₀) 0; let M : ℝ := (volume ({z | 0 < f z ∧ f z < 1 - θ} ∩ GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num) (0, GKEK.Phase.mk 0 0))).toReal; ∃ Gplus : ℝ × GKEK.Phase d → GKEK.Pos d, GKEK.HasWeakMomentumGradientSpacetimeOn (GKEK.kineticOpenCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0)) (fun z => max (f z) 0) Gplus ∧ ∃ Gpos : ℝ × GKEK.Phase d → GKEK.Pos d, GKEK.WeakSubsolutionWithGradient U₅r A B (fun _ => 0) gPos Gpos ∧ ∃ I₂ I₃ : ℝ, 0 ≤ I₂ ∧ 0 ≤ I₃ ∧ I₂ = ∫ z in Q₅r ∩ {z | 0 < f z ∧ f z < 1 - θ}, ‖Gplus z‖ ∂volume ∧ I₃ = ∫ z in Q₅r ∩ {z | 1 - θ ≤ f z}, ‖Gplus z‖ ∂volume ∧ (∫ z in Q₅r, ‖Gpos z‖ ∂volume ≤ I₂ + I₃) ∧ I₂ ≤ C * r ^ (2 * d) * Real.sqrt M ∧ I₃ ≤ C * H * Real.sqrt θ := by
  classical
  rcases rescaledPositivePartEnergy (d := d) lam Λ with
    ⟨Csmall, hCsmall, hsmall⟩
  rcases energyEstimate (d := d) lam Λ with
    ⟨Cenergy, hCenergy, henergy⟩
  let Vhalf : ℝ := (volume (GKEK.kineticCylinder (d := d) (1 / 2)
    (by norm_num) (0, GKEK.Phase.mk 0 0))).toReal
  let Vquarter : ℝ := (volume (GKEK.kineticCylinder (d := d) (1 / 4)
    (by norm_num) (0, GKEK.Phase.mk 0 0))).toReal
  let Ktop : ℝ := Cenergy * 65 * Vhalf
  let Dtop : ℝ := Ktop * Vquarter
  let C : ℝ := Csmall + Dtop + 1
  have hVhalf_nonneg : 0 ≤ Vhalf := by positivity
  have hVquarter_nonneg : 0 ≤ Vquarter := by positivity
  have hKtop_nonneg : 0 ≤ Ktop := by dsimp [Ktop]; positivity
  have hDtop_nonneg : 0 ≤ Dtop := by dsimp [Dtop]; positivity
  refine ⟨C, by dsimp [C, Dtop, Ktop]; positivity, ?_⟩
  intro δ₁ δ₂ r θ H hδ₁ hδ₁1 hδ₂ hδ₂1 hr hr1 hθ hθ1 A B S f
    hcoef hf hfH hH hfUpper hsource hdensity₁ hdensity₂
  dsimp
  let z₀ : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 0)
  let Q₁ : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder 1 (by norm_num) z₀
  let Q₅r : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (5 * r) (by positivity) z₀
  let Qhalf : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (1 / 2) (by norm_num) z₀
  let Qquarter : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (1 / 4) (by norm_num) z₀
  let U₁ : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticOpenCylinder 1 (by norm_num) z₀
  let U₅r : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticOpenCylinder (5 * r) (by positivity) z₀
  let Uhalf : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticOpenCylinder (1 / 2) (by norm_num) z₀
  let Uquarter : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticOpenCylinder (1 / 4) (by norm_num) z₀
  let s₀ : ℝ := (eLpNorm S ⊤ (volume.restrict Q₁)).toReal
  let g : ℝ × GKEK.Phase d → ℝ := fun z => f z - (z.1 + 25 * r ^ 2) * s₀
  let gPos : ℝ × GKEK.Phase d → ℝ := fun z => max (g z) 0
  let fTop : ℝ × GKEK.Phase d → ℝ := fun z => max (f z - (1 - θ)) 0
  let Spos : ℝ × GKEK.Phase d → ℝ := fun z => max (S z) 0
  let Emid : Set (ℝ × GKEK.Phase d) := Q₅r ∩ {z | 0 < f z ∧ f z < 1 - θ}
  let Eup : Set (ℝ × GKEK.Phase d) := Q₅r ∩ {z | 1 - θ ≤ f z}
  have hs₀_nonneg : 0 ≤ s₀ := ENNReal.toReal_nonneg
  have h5r : 0 < 5 * r := by positivity
  have h5r_le_quarter : 5 * r ≤ 1 / 4 := by nlinarith [hr1]
  have h5r_le_half : 5 * r ≤ 1 / 2 := by nlinarith [hr1]
  have h5r_le_one : 5 * r ≤ 1 := by nlinarith [hr1]
  have hQ₅rQquarter : Q₅r ⊆ Qquarter := by
    apply ivlSplitCylinderSubset h5r
    simpa [Qquarter] using h5r_le_quarter
  have hQquarterQhalf : Qquarter ⊆ Qhalf := by
    apply ivlSplitCylinderSubset (by norm_num)
    norm_num [Qquarter, Qhalf]
  have hQhalfQ₁ : Qhalf ⊆ Q₁ := by
    apply ivlSplitCylinderSubset (by norm_num)
    norm_num [Qhalf, Q₁]
  have hQ₅rQhalf : Q₅r ⊆ Qhalf := hQ₅rQquarter.trans hQquarterQhalf
  have hU₅rU₁ : U₅r ⊆ U₁ := by
    apply ivlSplitOpenCylinderSubset h5r
    simpa [U₁] using h5r_le_one
  have hUhalfU₁ : Uhalf ⊆ U₁ := by
    apply ivlSplitOpenCylinderSubset (by norm_num)
    norm_num [Uhalf, U₁]
  have hQ₁meas : MeasurableSet Q₁ := by
    simpa [Q₁, z₀] using ivlSplitCylinderMeasurable (d := d) 1 (by norm_num)
  have hQ₅rmeas : MeasurableSet Q₅r := by
    simpa [Q₅r, z₀] using ivlSplitCylinderMeasurable (d := d) (5 * r) h5r
  have hU₁open : IsOpen U₁ := by
    simpa [U₁, z₀] using ivlSplitOpenCylinderOpen (d := d) 1 (by norm_num)
  have hU₅ropen : IsOpen U₅r := by
    simpa [U₅r, z₀] using ivlSplitOpenCylinderOpen (d := d) (5 * r) h5r
  have hsourceSmall : r ^ 2 * s₀ ≤ 1 := by
    have h25 : 25 * r ^ 2 * s₀ ≤ 1 / 2 := by
      exact le_trans hsource (by linarith)
    nlinarith [hr, hs₀_nonneg]
  rcases positivePartSubsolution U₁ hU₁open lam Λ A B S f hcoef hf with
    ⟨Gf, Gplus, hweakF, hplusGrad, hplusFormula, hplusSub, hplusAbs⟩
  rcases hsmall r hr hr1 A B S f hcoef hfH hf hfUpper hsourceSmall with
    ⟨Gsmall, hsmallGrad, hsmallNorm⟩
  have hremoved := intermediateValueRemoveSource
    (d := d) lam Λ r hr hr1 A B S f hcoef hf hfH hfUpper
  dsimp [Q₁, Q₅r, U₁, U₅r, z₀, s₀, g, gPos] at hremoved
  rcases hremoved with ⟨hsourceRemoved, ⟨Gshift, hshift⟩,
    ⟨hHpos, ⟨Gpos, hGpos⟩⟩, hremoveBounds⟩
  have hplusRestrict := ivlSplitWeakGradientRestrict hU₅rU₁ hU₅ropen hplusGrad
  have hsmallUnique := ivlSplitWeakGradientUnique hU₅ropen hplusRestrict hsmallGrad
  have hOC5 := GKEK.Internal.Regularity.centered_kinetic_cylinder_measure
    (d := d) (5 * r) h5r
  have hOpenClosed5 : volume.restrict U₅r = volume.restrict Q₅r := by
    simpa [U₅r, Q₅r, z₀] using hOC5.1
  have hsmallUniqueClosed : Gplus =ᵐ[volume.restrict Q₅r] Gsmall := by
    rw [← hOpenClosed5]
    exact hsmallUnique
  have hsmallMem : MemLp Gsmall 2 (volume.restrict Q₅r) := by
    rw [memLp_iff]
    exact lt_of_le_of_lt hsmallNorm ENNReal.ofReal_lt_top
  have hplusMemQ₅r : MemLp Gplus 2 (volume.restrict Q₅r) :=
    (memLp_congr_ae hsmallUniqueClosed).2 hsmallMem
  have hplusNormQ₅r :
      eLpNorm Gplus 2 (volume.restrict Q₅r) ≤ ENNReal.ofReal (Csmall * r ^ (2 * d)) := by
    rw [eLpNorm_congr_ae hsmallUniqueClosed]
    exact hsmallNorm
  let M : ℝ := (volume ({z | 0 < f z ∧ f z < 1 - θ} ∩ Qhalf)).toReal
  have hMidQhalf : {z | 0 < f z ∧ f z < 1 - θ} ∩ Qhalf ⊆ Qhalf :=
    Set.inter_subset_right
  have hQhalfMeasure :=
    GKEK.Internal.Regularity.centered_kinetic_cylinder_measure (d := d) (1 / 2) (by norm_num)
  have hMidFinite : volume ({z | 0 < f z ∧ f z < 1 - θ} ∩ Qhalf) < ⊤ :=
    lt_of_le_of_lt (measure_mono hMidQhalf) (by simpa [Qhalf, z₀] using hQhalfMeasure.2)
  have hEmidSubset : Emid ⊆ {z | 0 < f z ∧ f z < 1 - θ} ∩ Qhalf := by
    intro z hz
    exact ⟨hz.2, hQ₅rQhalf hz.1⟩
  have hEmidFinite : volume Emid < ⊤ := lt_of_le_of_lt
    (measure_mono hEmidSubset) hMidFinite
  have hVolEmid : (volume Emid).toReal ≤ M := by
    apply ENNReal.toReal_mono hMidFinite.ne
    exact measure_mono hEmidSubset
  set_option linter.style.haveILetI false in
    haveI instIVLGradientSplitEmidFinite : IsFiniteMeasure (volume.restrict Emid) :=
    ⟨by simpa using hEmidFinite⟩
  have hEmidQ₅r : Emid ⊆ Q₅r := Set.inter_subset_left
  have hplusMemEmid : MemLp Gplus 2 (volume.restrict Emid) :=
    hplusMemQ₅r.mono_measure
      (Measure.restrict_mono_set volume hEmidQ₅r)
  have hplusNormEmid :
      eLpNorm Gplus 2 (volume.restrict Emid) ≤ eLpNorm Gplus 2 (volume.restrict Q₅r) :=
    eLpNorm_mono_measure Gplus (Measure.restrict_mono_set volume hEmidQ₅r)
  have hplusNormEmidReal :
      (eLpNorm Gplus 2 (volume.restrict Emid)).toReal ≤ Csmall * r ^ (2 * d) := by
    calc
      (eLpNorm Gplus 2 (volume.restrict Emid)).toReal ≤
          (eLpNorm Gplus 2 (volume.restrict Q₅r)).toReal :=
        ENNReal.toReal_mono hplusMemQ₅r.eLpNorm_ne_top hplusNormEmid
      _ ≤ (ENNReal.ofReal (Csmall * r ^ (2 * d))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hplusNormQ₅r
      _ = Csmall * r ^ (2 * d) :=
        ENNReal.toReal_ofReal (by positivity)
  have hGplusNormMemEmid : MemLp (fun z => ‖Gplus z‖) 2 (volume.restrict Emid) :=
    hplusMemEmid.norm
  have hI₂Cauchy := ivlSplitIntegralNormBound (fun z => ‖Gplus z‖) hGplusNormMemEmid
  have hI₂Cauchy' :
      ∫ z in Emid, ‖Gplus z‖ ∂volume ≤
        (eLpNorm Gplus 2 (volume.restrict Emid)).toReal *
          Real.sqrt (volume Emid).toReal := by
    simpa [eLpNorm_norm Gplus hplusMemEmid.aestronglyMeasurable] using hI₂Cauchy
  let I₂ : ℝ := ∫ z in Emid, ‖Gplus z‖ ∂volume
  let I₃ : ℝ := ∫ z in Eup, ‖Gplus z‖ ∂volume
  have hI₂bound : I₂ ≤ Csmall * r ^ (2 * d) * Real.sqrt M := by
    calc
      I₂ ≤ (eLpNorm Gplus 2 (volume.restrict Emid)).toReal *
          Real.sqrt (volume Emid).toReal := by
        simpa [I₂, Emid] using hI₂Cauchy'
      _ ≤ Csmall * r ^ (2 * d) * Real.sqrt M := by
        gcongr
  have hI₂nonneg : 0 ≤ I₂ := by
    change 0 ≤ ∫ z, ‖Gplus z‖ ∂volume.restrict Emid
    exact integral_nonneg fun z => norm_nonneg _
  have hI₃nonneg : 0 ≤ I₃ := by
    change 0 ≤ ∫ z, ‖Gplus z‖ ∂volume.restrict Eup
    exact integral_nonneg fun z => norm_nonneg _
  have hGpos' : GKEK.WeakSubsolutionWithGradient U₅r A B (fun _ => 0) gPos Gpos := by
    simpa [gPos, g, s₀, Q₁, z₀] using hGpos
  /- Build the upper truncation used in the energy estimate. -/
  let aTop : ℝ := 1 - θ
  have hUquarterU₁ : Uquarter ⊆ U₁ := by
    apply ivlSplitOpenCylinderSubset (by norm_num)
    norm_num [Uquarter, U₁]
  have hUquarterOpen : IsOpen Uquarter := by
    simpa [Uquarter, z₀] using
      ivlSplitOpenCylinderOpen (d := d) (1 / 4) (by norm_num)
  have hUhalfOpen : IsOpen Uhalf := by
    simpa [Uhalf, z₀] using
      ivlSplitOpenCylinderOpen (d := d) (1 / 2) (by norm_num)
  have hOChalf :=
    GKEK.Internal.Regularity.centered_kinetic_cylinder_measure
      (d := d) (1 / 2) (by norm_num)
  have hOCquarter :=
    GKEK.Internal.Regularity.centered_kinetic_cylinder_measure
      (d := d) (1 / 4) (by norm_num)
  have hOpenClosedHalf : volume.restrict Uhalf = volume.restrict Qhalf := by
    simpa [Uhalf, Qhalf, z₀] using hOChalf.1
  have hOpenClosedQuarter : volume.restrict Uquarter = volume.restrict Qquarter := by
    simpa [Uquarter, Qquarter, z₀] using hOCquarter.1
  have hQhalfFinite : volume Qhalf < ⊤ := by
    simpa [Qhalf, z₀] using hOChalf.2
  have hQquarterFinite : volume Qquarter < ⊤ := by
    simpa [Qquarter, z₀] using hOCquarter.2
  set_option linter.style.haveILetI false in
    letI instIVLGradientSplitQhalfFinite : IsFiniteMeasure (volume.restrict Qhalf) :=
      ⟨by simpa using hQhalfFinite⟩
  set_option linter.style.haveILetI false in
    letI instIVLGradientSplitQquarterFinite : IsFiniteMeasure (volume.restrict Qquarter) :=
      ⟨by simpa using hQquarterFinite⟩
  rcases hfH with ⟨GH, hfLpQ₁, hGHLpQ₁, hGHgrad⟩
  have hGfEqGH : Gf =ᵐ[volume.restrict U₁] GH :=
    ivlSplitWeakGradientUnique hU₁open hweakF.1 hGHgrad
  have hshiftTopResult := ivlSplitShiftWeakSubsolution hU₁open hcoef
    ⟨Gf, hweakF⟩ aTop
  rcases hshiftTopResult with ⟨GshiftTop, hshiftTopWeak, _⟩
  have hshiftGradGf : GKEK.HasWeakMomentumGradientSpacetimeOn U₁
      (fun z => f z - aTop) Gf := by
    simpa [sub_eq_add_neg] using
      ivlSplitShiftWeakMomentumGradient U₁ f Gf hweakF.1 (-aTop)
  have hshiftTopEqGf : GshiftTop =ᵐ[volume.restrict U₁] Gf :=
    ivlSplitWeakGradientUnique hU₁open hshiftTopWeak.1 hshiftGradGf
  rcases positivePartSubsolution U₁ hU₁open lam Λ A B S
      (fun z => f z - aTop) hcoef ⟨GshiftTop, hshiftTopWeak⟩ with
    ⟨GshiftForTop, Gtop, hshiftForTopWeak, hTopGrad, hTopFormula,
      htopSub, _⟩
  have hshiftForTopEq : GshiftForTop =ᵐ[volume.restrict U₁] Gf := by
    exact (ivlSplitWeakGradientUnique hU₁open hshiftForTopWeak.1
      hshiftTopWeak.1).trans hshiftTopEqGf
  have hfLpQhalf : MemLp f 2 (volume.restrict Qhalf) :=
    hfLpQ₁.mono_measure (Measure.restrict_mono_set volume hQhalfQ₁)
  have hGHLpQhalf : MemLp GH 2 (volume.restrict Qhalf) :=
    hGHLpQ₁.mono_measure (Measure.restrict_mono_set volume hQhalfQ₁)
  have hTopValueLp : MemLp fTop 2 (volume.restrict Qhalf) := by
    have hshiftValue : MemLp (fun z => f z - aTop) 2
        (volume.restrict Qhalf) := hfLpQhalf.sub (memLp_const aTop)
    simpa [fTop, aTop, sub_eq_add_neg] using hshiftValue.pos_part
  have htopFormulaUhalf : ∀ᵐ z ∂volume.restrict Uhalf,
      Gtop z = (if 0 < f z - aTop then GshiftForTop z else 0) :=
    hTopFormula.filter_mono (ae_mono (Measure.restrict_mono_set volume hUhalfU₁))
  have hshiftForTopEqUhalf : ∀ᵐ z ∂volume.restrict Uhalf,
      GshiftForTop z = GH z := by
    filter_upwards
      [hshiftForTopEq.filter_mono
          (ae_mono (Measure.restrict_mono_set volume hUhalfU₁)),
        hGfEqGH.filter_mono
          (ae_mono (Measure.restrict_mono_set volume hUhalfU₁))]
      with z h₁ h₂
    exact h₁.trans h₂
  have hTopNormBoundUhalf : ∀ᵐ z ∂volume.restrict Uhalf,
      ‖Gtop z‖ ≤ ‖GH z‖ := by
    filter_upwards [htopFormulaUhalf, hshiftForTopEqUhalf] with z hformula hgrad
    by_cases hz : 0 < f z - aTop
    · simp [hformula, hz, hgrad]
    · simp [hformula, hz]
  have hTopNormBoundQhalf : ∀ᵐ z ∂volume.restrict Qhalf,
      ‖Gtop z‖ ≤ ‖GH z‖ := by
    rw [← hOpenClosedHalf]
    exact hTopNormBoundUhalf
  have hTopGradMeasQhalf : AEStronglyMeasurable Gtop
      (volume.restrict Qhalf) := by
    rw [← hOpenClosedHalf]
    exact hTopGrad.2.1.mono_measure
      (Measure.restrict_mono_set volume hUhalfU₁)
  have hTopGradLpQhalf : MemLp Gtop 2 (volume.restrict Qhalf) :=
    hGHLpQhalf.of_le_mul (c := 1) hTopGradMeasQhalf (by
      filter_upwards [hTopNormBoundQhalf] with z hz
      simpa using hz)
  have htopSubHalf : GKEK.WeakSubsolutionWithGradient Uhalf A B Spos fTop Gtop := by
    refine ⟨ivlSplitWeakGradientRestrict hUhalfU₁ hUhalfOpen hTopGrad, ?_⟩
    intro φ hφ hφU hφnonneg
    have htest := kinetic_test_derivative_supports hφ.1
    have hTsupport : Function.support (GKEK.kineticTransport φ) ⊆ Uhalf := by
      intro z hz
      by_contra hzU
      have hzT : z ∉ tsupport (GKEK.kineticTransport φ) :=
        fun ht => hzU (hφU (htest.1.2 ht))
      have hzero := image_eq_zero_of_notMem_tsupport hzT
      have hne : GKEK.kineticTransport φ z ≠ 0 := by
        simpa [Function.mem_support] using hz
      exact hne hzero
    have hPsupport : Function.support (GKEK.gradP φ) ⊆ Uhalf := by
      intro z hz
      by_contra hzU
      have hzP : z ∉ tsupport (GKEK.gradP φ) :=
        fun ht => hzU (hφU (htest.2.2 ht))
      have hzero := image_eq_zero_of_notMem_tsupport hzP
      have hne : GKEK.gradP φ z ≠ 0 := by
        simpa [Function.mem_support] using hz
      exact hne hzero
    have hRsupport : Function.support
        (fun z => (inner ℝ (B z) (Gtop z) + Spos z) * φ z) ⊆ Uhalf := by
      intro z hz
      by_contra hzU
      have hzφ : z ∉ tsupport φ := fun ht => hzU (hφU ht)
      have hzero := image_eq_zero_of_notMem_tsupport hzφ
      have hne : (inner ℝ (B z) (Gtop z) + Spos z) * φ z ≠ 0 := by
        simpa [Function.mem_support] using hz
      exact hne (by simp [hzero])
    have hTIntSupport : Function.support
        (fun z => fTop z * GKEK.kineticTransport φ z) ⊆ Uhalf := by
      intro z hz
      by_contra hzU
      have hzT : z ∉ tsupport (GKEK.kineticTransport φ) :=
        fun ht => hzU (hφU (htest.1.2 ht))
      have hzero := image_eq_zero_of_notMem_tsupport hzT
      have hne : fTop z * GKEK.kineticTransport φ z ≠ 0 := by
        simpa [Function.mem_support] using hz
      exact hne (by simp [hzero])
    have hAIntSupport : Function.support
        (fun z => inner ℝ (A z (Gtop z)) (GKEK.gradP φ z)) ⊆ Uhalf := by
      intro z hz
      by_contra hzU
      have hzP : z ∉ tsupport (GKEK.gradP φ) :=
        fun ht => hzU (hφU (htest.2.2 ht))
      have hzero := image_eq_zero_of_notMem_tsupport hzP
      have hne : inner ℝ (A z (Gtop z)) (GKEK.gradP φ z) ≠ 0 := by
        simpa [Function.mem_support] using hz
      exact hne (by simp [hzero])
    have hTInt : ∫ z in Uhalf,
        fTop z * GKEK.kineticTransport φ z ∂volume =
        ∫ z in U₁, fTop z * GKEK.kineticTransport φ z ∂volume := by
      symm
      exact ivlSplitIntegralEqOfSupportSubset hUhalfU₁
        hU₁open.measurableSet hUhalfOpen.measurableSet _ hTIntSupport
    have hAInt : ∫ z in Uhalf,
        inner ℝ (A z (Gtop z)) (GKEK.gradP φ z) ∂volume =
        ∫ z in U₁, inner ℝ (A z (Gtop z)) (GKEK.gradP φ z) ∂volume := by
      symm
      exact ivlSplitIntegralEqOfSupportSubset hUhalfU₁
        hU₁open.measurableSet hUhalfOpen.measurableSet _ hAIntSupport
    have hRInt : ∫ z in Uhalf,
        (inner ℝ (B z) (Gtop z) + Spos z) * φ z ∂volume =
        ∫ z in U₁,
          (inner ℝ (B z) (Gtop z) + Spos z) * φ z ∂volume := by
      symm
      exact ivlSplitIntegralEqOfSupportSubset hUhalfU₁
        hU₁open.measurableSet hUhalfOpen.measurableSet _ hRsupport
    calc
      _ = -∫ z in U₁, fTop z * GKEK.kineticTransport φ z ∂volume := by rw [hTInt]
      _ ≤ (-∫ z in U₁, inner ℝ (A z (Gtop z)) (GKEK.gradP φ z) ∂volume) +
          ∫ z in U₁, (inner ℝ (B z) (Gtop z) + Spos z) * φ z ∂volume :=
        htopSub.2 φ hφ (hφU.trans hUhalfU₁) hφnonneg
      _ = (-∫ z in Uhalf, inner ℝ (A z (Gtop z)) (GKEK.gradP φ z) ∂volume) +
          ∫ z in Uhalf, (inner ℝ (B z) (Gtop z) + Spos z) * φ z ∂volume := by
        rw [← hAInt, ← hRInt]
  have hfTopH : GKEK.IsKineticCylinderH (d := d) (1 / 2) (by norm_num)
      z₀ fTop := ⟨Gtop, hTopValueLp, hTopGradLpQhalf,
        by simpa [Uhalf, Qhalf, z₀] using
          ivlSplitWeakGradientRestrict hUhalfU₁
            (by simpa [Uhalf, z₀] using
              ivlSplitOpenCylinderOpen (d := d) (1 / 2) (by norm_num)) hTopGrad⟩
  have htopNonneg : ∀ᵐ z ∂volume.restrict Qhalf, 0 ≤ fTop z :=
    Eventually.of_forall fun z => by simp [fTop]
  /- Raise the source to its positive part and bound its integral. -/
  rcases hcoef with ⟨hLamPos, hΛ, hAmeas, hBmeas, hSmeas, hcoeffBounds, hSBounded⟩
  change MemLp S ⊤ (volume.restrict Set.univ) at hSBounded
  have hSglobal : MemLp S ⊤ volume := by simpa using hSBounded
  have hSposGlobal : MemLp Spos ⊤ volume := by
    simpa [Spos] using hSBounded.pos_part
  have hcoefPos : GKEK.Internal.Regularity.CoefficientClass lam Λ A B Spos := by
    refine ⟨hLamPos, hΛ, hAmeas, hBmeas, hSmeas.max measurable_const,
      hcoeffBounds, ?_⟩
    change MemLp Spos ⊤ (volume.restrict Set.univ)
    simpa using hSposGlobal
  have hSposLpQhalf : MemLp Spos 2 (volume.restrict Qhalf) := by
    have htop : MemLp Spos ⊤ (volume.restrict Qhalf) :=
      hSposGlobal.mono_measure Measure.restrict_le_self
    exact htop.mono_exponent (by norm_num)
  have hSboundQ₁ : ∀ᵐ z ∂volume.restrict Q₁, |S z| ≤ s₀ := by
    have htop : MemLp S ⊤ (volume.restrict Q₁) :=
      hSglobal.mono_measure Measure.restrict_le_self
    have hbound := ae_le_lpNorm_exponent_top htop
    convert hbound using 1; rfl
  have hSboundQhalf : ∀ᵐ z ∂volume.restrict Qhalf, |S z| ≤ s₀ :=
    hSboundQ₁.filter_mono (ae_mono (Measure.restrict_mono_set volume hQhalfQ₁))
  have hSposBoundQhalf : ∀ᵐ z ∂volume.restrict Qhalf,
      |Spos z| ≤ s₀ := by
    filter_upwards [hSboundQhalf] with z hz
    have hp : 0 ≤ Spos z := le_max_right _ _
    rw [abs_of_nonneg hp]
    have hle : Spos z ≤ |S z| := by
      change max (S z) 0 ≤ |S z|
      exact max_le (le_abs_self _) (abs_nonneg _)
    exact hle.trans hz
  have hTopUpperQhalf : ∀ᵐ z ∂volume.restrict Qhalf, fTop z ≤ θ := by
    have hfUpperQhalf : ∀ᵐ z ∂volume.restrict Qhalf, f z ≤ 1 := by
      simpa [Qhalf, z₀] using hfUpper
    filter_upwards [hfUpperQhalf] with z hz
    simp only [fTop]
    exact max_le (by linarith [hz]) hθ.le
  have hTopIntegrandBound : ∀ᵐ z ∂volume.restrict Qhalf,
      fTop z ^ 2 + fTop z * |Spos z| ≤ θ * H := by
    filter_upwards [hTopUpperQhalf, hSposBoundQhalf] with z hfz hSz
    have hfz0 : 0 ≤ fTop z := by simp [fTop]
    have hθsq : fTop z ^ 2 ≤ θ := by nlinarith [hθ.le, hθ1]
    have hprod : fTop z * |Spos z| ≤ θ * s₀ :=
      mul_le_mul hfz hSz (abs_nonneg _) hθ.le
    have hHsource : 1 + s₀ ≤ H := by simpa [s₀, Q₁, z₀] using hH
    have hlast : θ * (1 + s₀) ≤ θ * H :=
      mul_le_mul_of_nonneg_left hHsource hθ.le
    nlinarith [hTopUpperQhalf, hθ, hθ1, hs₀_nonneg, hHsource, hlast]
  have hTopSqInt : Integrable (fun z => fTop z ^ 2)
      (volume.restrict Qhalf) := by
    have hmul := hTopValueLp.integrable_mul hTopValueLp
    change Integrable (fun z => fTop z * fTop z) (volume.restrict Qhalf) at hmul
    simpa [pow_two] using hmul
  have hTopSourceInt : Integrable (fun z => fTop z * |Spos z|)
      (volume.restrict Qhalf) := by
    have hmul := hTopValueLp.integrable_mul hSposLpQhalf.norm
    change Integrable (fun z => fTop z * |Spos z|)
      (volume.restrict Qhalf) at hmul
    exact hmul
  have hTopEnergyIntegrandInt : Integrable
      (fun z => fTop z ^ 2 + fTop z * |Spos z|) (volume.restrict Qhalf) :=
    hTopSqInt.add hTopSourceInt
  have hTopMajorInt : Integrable (fun _ : ℝ × GKEK.Phase d => θ * H)
      (volume.restrict Qhalf) := integrable_const (θ * H)
  have hTopSourceIntegral :
      ∫ z in Qhalf, fTop z ^ 2 + fTop z * |Spos z| ∂volume ≤
        θ * H * Vhalf := by
    calc
      _ ≤ ∫ z in Qhalf, θ * H ∂volume :=
        integral_mono_ae hTopEnergyIntegrandInt hTopMajorInt hTopIntegrandBound
      _ = θ * H * Vhalf := by
        calc
          _ = (volume Qhalf).toReal * (θ * H) := by simp [Measure.real_def]
          _ = θ * H * Vhalf := by dsimp [Vhalf]; ring
  have henergyTop := henergy (1 / 4) (1 / 2) (by norm_num) (by norm_num)
    z₀ A B Spos fTop Gtop hcoefPos hfTopH htopSubHalf htopNonneg
  have henergyTop' :
      ∫ z in Qquarter, ‖Gtop z‖ ^ 2 ∂volume ≤
        Cenergy * 65 * (∫ z in Qhalf,
          fTop z ^ 2 + fTop z * |Spos z| ∂volume) := by
    have henergyTop₀ :
        ∫ z in Qquarter, ‖Gtop z‖ ^ 2 ∂volume ≤
          Cenergy * (1 + (1 / 2 - 1 / 4)⁻¹ ^ 2 +
            (1 / 2 : ℝ) / ((1 / 2 - 1 / 4) * (1 / 4 : ℝ) ^ 2) +
            1 / ((1 / 2 - 1 / 4) * (1 / 4 : ℝ))) *
            (∫ z in Qhalf, fTop z ^ 2 + fTop z * |Spos z| ∂volume) := by
      simpa [Qquarter, Qhalf, z₀] using henergyTop
    have hfactor : 1 + (1 / 2 - 1 / 4)⁻¹ ^ 2 +
        (1 / 2 : ℝ) / ((1 / 2 - 1 / 4) * (1 / 4 : ℝ) ^ 2) +
        1 / ((1 / 2 - 1 / 4) * (1 / 4 : ℝ)) = 65 := by
      norm_num [div_eq_mul_inv]
    norm_num at henergyTop₀
    simpa [hfactor] using henergyTop₀
  have hGtopEnergy :
      ∫ z in Qquarter, ‖Gtop z‖ ^ 2 ∂volume ≤ Ktop * H * θ := by
    calc
      _ ≤ Cenergy * 65 * (θ * H * Vhalf) :=
        le_trans henergyTop'
          (mul_le_mul_of_nonneg_left hTopSourceIntegral (by positivity))
      _ = Ktop * H * θ := by dsimp [Ktop, Vhalf]; ring
  have hEupQquarter : Eup ⊆ Qquarter := by
    intro z hz
    exact hQ₅rQquarter hz.1
  have hGtopLpQquarter : MemLp Gtop 2 (volume.restrict Qquarter) :=
    hTopGradLpQhalf.mono_measure
      (Measure.restrict_mono_set volume hQquarterQhalf)
  have hEupFinite : volume Eup < ⊤ := lt_of_le_of_lt
    (measure_mono hEupQquarter) hQquarterFinite
  set_option linter.style.haveILetI false in
    letI instIVLGradientSplitEupFinite : IsFiniteMeasure (volume.restrict Eup) :=
      ⟨by simpa using hEupFinite⟩
  have hTopFormulaUquarter : ∀ᵐ z ∂volume.restrict Uquarter,
      Gtop z = (if 0 < f z - aTop then GshiftForTop z else 0) :=
    hTopFormula.filter_mono (ae_mono (Measure.restrict_mono_set volume hUquarterU₁))
  have hshiftForTopEqUquarter : ∀ᵐ z ∂volume.restrict Uquarter,
      GshiftForTop z = Gf z :=
    hshiftForTopEq.filter_mono (ae_mono (Measure.restrict_mono_set volume hUquarterU₁))
  have hGfEqGHEUquarter : ∀ᵐ z ∂volume.restrict Uquarter, Gf z = GH z :=
    hGfEqGH.filter_mono (ae_mono (Measure.restrict_mono_set volume hUquarterU₁))
  have hplusFormulaUquarter : ∀ᵐ z ∂volume.restrict Uquarter,
      Gplus z = (if 0 < f z then Gf z else 0) :=
    hplusFormula.filter_mono (ae_mono (Measure.restrict_mono_set volume hUquarterU₁))
  have hlevelUquarter := ivlSplitLevelSetGradientZero hU₁open hweakF.1 aTop
  have hlevelUquarter' : ∀ᵐ z ∂volume.restrict Uquarter,
      f z = aTop → Gf z = 0 :=
    hlevelUquarter.filter_mono
      (ae_mono (Measure.restrict_mono_set volume hUquarterU₁))
  have hGplusEqTopUquarter : ∀ᵐ z ∂volume.restrict Uquarter,
      f z ≥ aTop → Gplus z = Gtop z := by
    filter_upwards [hTopFormulaUquarter, hshiftForTopEqUquarter,
      hGfEqGHEUquarter, hplusFormulaUquarter, hlevelUquarter']
      with z htop hshift hGH hplus hlevel hz
    by_cases heq : f z = aTop
    · have hGfz : Gf z = 0 := hlevel heq
      have htopzero : ¬ 0 < f z - aTop := by linarith
      by_cases hfz : 0 < f z
      · simp [htop, htopzero, hplus, hfz, hGfz]
      · simp [htop, htopzero, hplus, hfz]
    · have hgt : 0 < f z - aTop := by
        have : aTop < f z := lt_of_le_of_ne hz (Ne.symm heq)
        linarith
      have ha0 : 0 ≤ aTop := by dsimp [aTop]; linarith [hθ1]
      have hfpos : 0 < f z := by linarith
      simp [htop, hgt, hshift, hplus, hfpos]
  have hGplusEqTopQquarter : ∀ᵐ z ∂volume.restrict Qquarter,
      f z ≥ aTop → Gplus z = Gtop z := by
    rw [← hOpenClosedQuarter]
    exact hGplusEqTopUquarter
  have hEupNullQ₁ : NullMeasurableSet Eup (volume.restrict Q₁) := by
    have hfAEMeas : AEMeasurable f (volume.restrict Q₁) :=
      hfLpQ₁.aestronglyMeasurable.aemeasurable
    have hlevelNull : NullMeasurableSet {z | aTop ≤ f z}
        (volume.restrict Q₁) :=
      hfAEMeas.nullMeasurableSet_preimage measurableSet_Ici
    change NullMeasurableSet (Q₅r ∩ {z | aTop ≤ f z}) (volume.restrict Q₁)
    exact hQ₅rmeas.nullMeasurableSet.inter hlevelNull
  have hEupQ₁ : Eup ⊆ Q₁ := hEupQquarter.trans hQquarterQhalf |>.trans hQhalfQ₁
  have hEupMem : ∀ᵐ z ∂volume.restrict Eup, z ∈ Eup := by
    rw [← Measure.restrict_restrict_of_subset hEupQ₁]
    exact ae_restrict_mem₀ hEupNullQ₁
  have hGplusEqTopEup : Gplus =ᵐ[volume.restrict Eup] Gtop := by
    filter_upwards [hGplusEqTopQquarter.filter_mono
        (ae_mono (Measure.restrict_mono_set volume hEupQquarter)), hEupMem]
      with z hz hmem
    exact hz (by simpa [Eup, aTop] using hmem.2)
  have hplusMemEup : MemLp Gplus 2 (volume.restrict Eup) := by
    have htopEup : MemLp Gtop 2 (volume.restrict Eup) :=
      hGtopLpQquarter.mono_measure
        (Measure.restrict_mono_set volume hEupQquarter)
    exact (memLp_congr_ae hGplusEqTopEup).2 htopEup
  have hplusNormEup :
      eLpNorm Gplus 2 (volume.restrict Eup) ≤
        eLpNorm Gtop 2 (volume.restrict Qquarter) := by
    rw [eLpNorm_congr_ae hGplusEqTopEup]
    exact eLpNorm_mono_measure Gtop
      (Measure.restrict_mono_set volume hEupQquarter)
  have hplusNormEupReal :
      (eLpNorm Gplus 2 (volume.restrict Eup)).toReal ≤
        Real.sqrt (Ktop * H * θ) := by
    calc
      _ ≤ (eLpNorm Gtop 2 (volume.restrict Qquarter)).toReal :=
        ENNReal.toReal_mono hGtopLpQquarter.eLpNorm_ne_top hplusNormEup
      _ = Real.sqrt (∫ z in Qquarter, ‖Gtop z‖ ^ 2 ∂volume) :=
        ivlSplitL2NormToRealSqrt Gtop hGtopLpQquarter
      _ ≤ Real.sqrt (Ktop * H * θ) := by
        exact Real.sqrt_le_sqrt hGtopEnergy
  have hI₃Cauchy := ivlSplitIntegralNormBound (fun z => ‖Gplus z‖)
    hplusMemEup.norm
  have hI₃Cauchy' : I₃ ≤ (eLpNorm Gplus 2 (volume.restrict Eup)).toReal *
      Real.sqrt (volume Eup).toReal := by
    simpa [I₃, eLpNorm_norm Gplus hplusMemEup.aestronglyMeasurable] using hI₃Cauchy
  have hVolEup : (volume Eup).toReal ≤ Vquarter := by
    apply ENNReal.toReal_mono hQquarterFinite.ne
    exact measure_mono hEupQquarter
  have hHone : 1 ≤ H := by
    have hs0 : 0 ≤ s₀ := hs₀_nonneg
    linarith [show 1 + s₀ ≤ H by simpa [s₀, Q₁, z₀] using hH]
  have hI₃bound : I₃ ≤ (Dtop + 1) * H * Real.sqrt θ := by
    have hsqrtH : Real.sqrt H ≤ H := by
      rw [Real.sqrt_le_iff]
      constructor
      · linarith [hHone]
      · nlinarith
    have hsqrtD : Real.sqrt Dtop ≤ Dtop + 1 := by
      rw [Real.sqrt_le_iff]
      constructor
      · linarith [hDtop_nonneg]
      · nlinarith [hDtop_nonneg]
    calc
      I₃ ≤ Real.sqrt (Ktop * H * θ) * Real.sqrt (volume Eup).toReal := by
        exact le_trans hI₃Cauchy'
          (mul_le_mul_of_nonneg_right hplusNormEupReal (Real.sqrt_nonneg _))
      _ ≤ Real.sqrt (Ktop * H * θ) * Real.sqrt Vquarter :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hVolEup)
          (Real.sqrt_nonneg _)
      _ = Real.sqrt (Dtop * H * θ) := by
        rw [← Real.sqrt_mul (by positivity : 0 ≤ Ktop * H * θ)]
        congr 1
        dsimp [Dtop]
        ring
      _ = Real.sqrt Dtop * Real.sqrt H * Real.sqrt θ := by
        calc
          Real.sqrt (Dtop * H * θ) = Real.sqrt (Dtop * (H * θ)) := by
            congr 1
            ring
          _ = Real.sqrt Dtop * Real.sqrt (H * θ) :=
            Real.sqrt_mul hDtop_nonneg _
          _ = Real.sqrt Dtop * Real.sqrt H * Real.sqrt θ := by
            rw [Real.sqrt_mul (by positivity : 0 ≤ H)]
            ring
      _ ≤ (Dtop + 1) * H * Real.sqrt θ := by
        calc
          Real.sqrt Dtop * Real.sqrt H * Real.sqrt θ ≤
              ((Dtop + 1) * H) * Real.sqrt θ := by
            apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg θ)
            exact mul_le_mul hsqrtD hsqrtH (Real.sqrt_nonneg H)
              (by linarith [hDtop_nonneg])
          _ = (Dtop + 1) * H * Real.sqrt θ := by ring
  /- Compare the shifted positive-part gradient with the positive gradient. -/
  rcases hHpos with ⟨GposH, hGposValueLp, hGposHLp, hGposHGrad⟩
  have hGposEqHOpen : Gpos =ᵐ[volume.restrict U₅r] GposH :=
    ivlSplitWeakGradientUnique hU₅ropen hGpos.1 hGposHGrad
  have hGposEqHClosed : Gpos =ᵐ[volume.restrict Q₅r] GposH := by
    rw [← hOpenClosed5]
    exact hGposEqHOpen
  have hGposMemQ₅r : MemLp Gpos 2 (volume.restrict Q₅r) :=
    (memLp_congr_ae hGposEqHClosed).2 hGposHLp
  set_option linter.style.haveILetI false in
    letI instIVLGradientSplitQ5rFinite : IsFiniteMeasure (volume.restrict Q₅r) :=
      ⟨by simpa using hOC5.2⟩
  let Sshift : ℝ × GKEK.Phase d → ℝ := fun z => S z - s₀
  have hSshiftGlobal : MemLp Sshift ⊤ volume := by
    have hconst : MemLp (fun _ : ℝ × GKEK.Phase d => s₀) ⊤ volume :=
      memLp_top_of_bound aestronglyMeasurable_const |s₀|
        (Eventually.of_forall fun _ => by simp)
    convert hSglobal.sub hconst using 1
  have hcoefShift : GKEK.Internal.Regularity.CoefficientClass lam Λ A B Sshift := by
    refine ⟨hLamPos, hΛ, hAmeas, hBmeas, hSmeas.sub measurable_const,
      hcoeffBounds, ?_⟩
    change MemLp Sshift ⊤ (volume.restrict Set.univ)
    simpa using hSshiftGlobal
  have hshiftWeak : GKEK.IsWeakSubsolution U₁ A B Sshift g := by
    have hsub : GKEK.IsWeakSubsolution U₁ A B
        (fun z => S z - s₀) g := ⟨Gshift, hshift⟩
    simpa [Sshift, s₀, Q₁, z₀, g] using hsub
  rcases positivePartSubsolution U₁ hU₁open lam Λ A B Sshift g hcoefShift
      hshiftWeak with
    ⟨Gbase, Gcand, hbaseWeak, hGcandGrad, hGcandFormula, _, _⟩
  have hGcandGrad₅r := ivlSplitWeakGradientRestrict hU₅rU₁ hU₅ropen hGcandGrad
  have hGposEqCandOpen : Gpos =ᵐ[volume.restrict U₅r] Gcand :=
    ivlSplitWeakGradientUnique hU₅ropen hGpos.1 hGcandGrad₅r
  have hGposEqCandClosed : Gpos =ᵐ[volume.restrict Q₅r] Gcand := by
    rw [← hOpenClosed5]
    exact hGposEqCandOpen
  have hGbaseEqGshift : Gbase =ᵐ[volume.restrict U₁] Gshift :=
    ivlSplitWeakGradientUnique hU₁open hbaseWeak.1 hshift.1
  have hshiftAffineGrad : GKEK.HasWeakMomentumGradientSpacetimeOn U₁ g Gf := by
    have hshiftLoc : GKEK.LocallyMemLpOn volume U₁
        (fun z => f z + (-s₀ * z.1 + -25 * r ^ 2 * s₀)) := by
      convert hshift.1.2.2.1 using 1
      ext z
      dsimp [s₀, Q₁, z₀]
      ring
    have hgrad := ivlSplitTimeAffineShiftWeakGradient U₁ (-s₀)
      (-25 * r ^ 2 * s₀)
      f Gf hweakF.1 hshiftLoc
    convert hgrad using 1
    ext z
    dsimp [g, s₀, Q₁, z₀]
    ring
  have hGshiftEqGf : Gshift =ᵐ[volume.restrict U₁] Gf :=
    ivlSplitWeakGradientUnique hU₁open hshift.1 hshiftAffineGrad
  have hGbaseEqGf : Gbase =ᵐ[volume.restrict U₁] Gf :=
    hGbaseEqGshift.trans hGshiftEqGf
  have hGcandFormulaU₅r : ∀ᵐ z ∂volume.restrict U₅r,
      Gcand z = (if 0 < g z then Gf z else 0) := by
    filter_upwards
      [hGcandFormula.filter_mono (ae_mono (Measure.restrict_mono_set volume hU₅rU₁)),
        hGbaseEqGf.filter_mono (ae_mono (Measure.restrict_mono_set volume hU₅rU₁))]
      with z hformula hbase
    simpa [hbase] using hformula
  have hGcandFormulaQ₅r : ∀ᵐ z ∂volume.restrict Q₅r,
      Gcand z = (if 0 < g z then Gf z else 0) := by
    rw [← hOpenClosed5]
    exact hGcandFormulaU₅r
  have hplusFormulaU₅r : ∀ᵐ z ∂volume.restrict U₅r,
      Gplus z = (if 0 < f z then Gf z else 0) :=
    hplusFormula.filter_mono (ae_mono (Measure.restrict_mono_set volume hU₅rU₁))
  have hplusFormulaQ₅r : ∀ᵐ z ∂volume.restrict Q₅r,
      Gplus z = (if 0 < f z then Gf z else 0) := by
    rw [← hOpenClosed5]
    exact hplusFormulaU₅r
  have hGposBoundQ₅r : ∀ᵐ z ∂volume.restrict Q₅r,
      ‖Gpos z‖ ≤ ‖Gplus z‖ := by
    filter_upwards [hGposEqCandClosed, hGcandFormulaQ₅r, hplusFormulaQ₅r,
      hremoveBounds] with z hpos hcandidate hplus hbounds
    by_cases hg : 0 < g z
    · have hgpos : 0 < gPos z := by simp [gPos, hg]
      have hfpos : 0 < f z := by
        have hmaxpos : 0 < max (f z) 0 := lt_of_lt_of_le hgpos hbounds.2.1
        by_contra hnot
        have hfle : f z ≤ 0 := le_of_not_gt hnot
        simp [max_eq_right hfle] at hmaxpos
      simp [hpos, hcandidate, hplus, hg, hfpos]
    · simp [hpos, hcandidate, hg]
  /- Integrate over the two disjoint positive layers. -/
  let Elayers : Set (ℝ × GKEK.Phase d) := Emid ∪ Eup
  let Erest : Set (ℝ × GKEK.Phase d) := Q₅r \ Elayers
  have hEmidQ₁ : Emid ⊆ Q₁ := hEmidQ₅r.trans hQ₅rQquarter |>.trans
    hQquarterQhalf |>.trans hQhalfQ₁
  have hEmidEupDisjoint : Disjoint Emid Eup := by
    apply Set.disjoint_left.mpr
    intro z hzmid hzup
    exact (not_lt_of_ge hzup.2) hzmid.2.2
  have hEmidNullQ₁ : NullMeasurableSet Emid (volume.restrict Q₁) := by
    have hfAEMeas : AEMeasurable f (volume.restrict Q₁) :=
      hfLpQ₁.aestronglyMeasurable.aemeasurable
    have hinterval : {z | 0 < f z ∧ f z < 1 - θ} =
        f ⁻¹' Set.Ioo (0 : ℝ) (1 - θ) := by
      ext z
      simp [Set.mem_Ioo]
    have hmidLevel : NullMeasurableSet {z | 0 < f z ∧ f z < 1 - θ}
        (volume.restrict Q₁) := by
      rw [hinterval]
      exact hfAEMeas.nullMeasurableSet_preimage measurableSet_Ioo
    change NullMeasurableSet (Q₅r ∩ {z | 0 < f z ∧ f z < 1 - θ})
      (volume.restrict Q₁)
    exact hQ₅rmeas.nullMeasurableSet.inter hmidLevel
  have hLayerNullQ₁ : NullMeasurableSet Elayers (volume.restrict Q₁) := by
    exact hEmidNullQ₁.union hEupNullQ₁
  have hLayerSubsetQ₅r : Elayers ⊆ Q₅r := by
    intro z hz
    rcases hz with hz | hz
    · exact hz.1
    · exact hz.1
  have hLayerQ₁ : Elayers ⊆ Q₁ := hLayerSubsetQ₅r.trans hQ₅rQquarter |>.trans
    hQquarterQhalf |>.trans hQhalfQ₁
  have hLayerFinite : volume Elayers < ⊤ := lt_of_le_of_lt
    (measure_mono hLayerSubsetQ₅r) hOC5.2
  set_option linter.style.haveILetI false in
    letI instIVLGradientSplitLayerFinite : IsFiniteMeasure (volume.restrict Elayers) :=
      ⟨by simpa using hLayerFinite⟩
  have hGposMemLayer : MemLp Gpos 2 (volume.restrict Elayers) :=
    hGposMemQ₅r.mono_measure (Measure.restrict_mono_set volume hLayerSubsetQ₅r)
  have hGplusMemLayer : MemLp Gplus 2 (volume.restrict Elayers) :=
    hplusMemQ₅r.mono_measure (Measure.restrict_mono_set volume hLayerSubsetQ₅r)
  have hGposIntLayer : Integrable (fun z => ‖Gpos z‖)
      (volume.restrict Elayers) := hGposMemLayer.norm.integrable (by norm_num)
  have hGplusIntLayer : Integrable (fun z => ‖Gplus z‖)
      (volume.restrict Elayers) := hGplusMemLayer.norm.integrable (by norm_num)
  have hGposBoundLayer : ∀ᵐ z ∂volume.restrict Elayers,
      ‖Gpos z‖ ≤ ‖Gplus z‖ :=
    hGposBoundQ₅r.filter_mono
      (ae_mono (Measure.restrict_mono_set volume hLayerSubsetQ₅r))
  have hLayerIntegralBound :
      ∫ z in Elayers, ‖Gpos z‖ ∂volume ≤ ∫ z in Elayers, ‖Gplus z‖ ∂volume :=
    integral_mono_ae hGposIntLayer hGplusIntLayer hGposBoundLayer
  have hEmidIntQ₁ : IntegrableOn (fun z => ‖Gplus z‖) Emid
      (volume.restrict Q₁) := by
    change Integrable (fun z => ‖Gplus z‖)
      ((volume.restrict Q₁).restrict Emid)
    rw [Measure.restrict_restrict_of_subset hEmidQ₁]
    exact hplusMemEmid.norm.integrable (by norm_num)
  have hEupIntQ₁ : IntegrableOn (fun z => ‖Gplus z‖) Eup
      (volume.restrict Q₁) := by
    change Integrable (fun z => ‖Gplus z‖)
      ((volume.restrict Q₁).restrict Eup)
    rw [Measure.restrict_restrict_of_subset hEupQ₁]
    exact hplusMemEup.norm.integrable (by norm_num)
  have hLayerIntegralBase := setIntegral_union₀
    (μ := volume.restrict Q₁) hEmidEupDisjoint.aedisjoint
    hEupNullQ₁ hEmidIntQ₁ hEupIntQ₁
  have hLayerIntegralVol :
      ∫ z in Elayers, ‖Gplus z‖ ∂volume =
        ∫ z in Elayers, ‖Gplus z‖ ∂(volume.restrict Q₁) := by
    rw [Measure.restrict_restrict_of_subset hLayerQ₁]
  have hI₂Base : I₂ = ∫ z in Emid, ‖Gplus z‖ ∂(volume.restrict Q₁) := by
    change ∫ z, ‖Gplus z‖ ∂volume.restrict Emid = _
    rw [← Measure.restrict_restrict_of_subset hEmidQ₁]
  have hI₃Base : I₃ = ∫ z in Eup, ‖Gplus z‖ ∂(volume.restrict Q₁) := by
    change ∫ z, ‖Gplus z‖ ∂volume.restrict Eup = _
    rw [← Measure.restrict_restrict_of_subset hEupQ₁]
  have hLayerIntegralEq :
      ∫ z in Elayers, ‖Gplus z‖ ∂volume = I₂ + I₃ := by
    rw [hLayerIntegralVol, hLayerIntegralBase, ← hI₂Base, ← hI₃Base]
  /- The shifted positive part has zero gradient off the positive layers. -/
  have hErestNullQ₁ : NullMeasurableSet Erest (volume.restrict Q₁) := by
    change NullMeasurableSet (Q₅r \ Elayers) (volume.restrict Q₁)
    exact hQ₅rmeas.nullMeasurableSet.diff hLayerNullQ₁
  have hErestQ₁ : Erest ⊆ Q₁ := by
    intro z hz
    exact (hQ₅rQquarter.trans hQquarterQhalf |>.trans hQhalfQ₁) hz.1
  have hErestMem : ∀ᵐ z ∂volume.restrict Erest, z ∈ Erest := by
    rw [← Measure.restrict_restrict_of_subset hErestQ₁]
    exact ae_restrict_mem₀ hErestNullQ₁
  have hGposZeroRest : ∀ᵐ z ∂volume.restrict Erest, ‖Gpos z‖ = 0 := by
    filter_upwards
      [hGposEqCandClosed.filter_mono (ae_mono (Measure.restrict_mono_set volume
          (Set.sdiff_subset : Erest ⊆ Q₅r))),
        hGcandFormulaQ₅r.filter_mono (ae_mono (Measure.restrict_mono_set volume
          (Set.sdiff_subset : Erest ⊆ Q₅r))),
        hremoveBounds.filter_mono (ae_mono (Measure.restrict_mono_set volume
          (Set.sdiff_subset : Erest ⊆ Q₅r))), hErestMem]
      with z hpos hformula hbounds hz
    have hfnotpos : ¬ 0 < f z := by
      by_contra hfpos
      by_cases hhigh : 1 - θ ≤ f z
      · exact hz.2 (Or.inr ⟨hz.1, hhigh⟩)
      · exact hz.2 (Or.inl ⟨hz.1, hfpos, lt_of_not_ge hhigh⟩)
    have hgnotpos : ¬ 0 < g z := by
      intro hg
      have hgpos : 0 < gPos z := by simp [gPos, hg]
      have hmaxpos : 0 < max (f z) 0 := lt_of_lt_of_le hgpos hbounds.2.1
      have hfnonpos : f z ≤ 0 := le_of_not_gt hfnotpos
      simp [max_eq_right hfnonpos] at hmaxpos
    have hcandzero : Gcand z = 0 := by simp [hformula, hgnotpos]
    simp [hpos, hcandzero]
  have hQ₅rSplit : Q₅r = Elayers ∪ Erest := by
    ext z
    by_cases hz : z ∈ Q₅r
    · simp [Erest, hz]
    · have hnot : z ∉ Elayers := fun h => hz (hLayerSubsetQ₅r h)
      simp [Erest, hz, hnot]
  have hGposIntegralSupport :
      ∫ z in Q₅r, ‖Gpos z‖ ∂volume = ∫ z in Elayers, ‖Gpos z‖ ∂volume := by
    rw [hQ₅rSplit]
    exact integral_union_eq_left_of_ae hGposZeroRest
  have hfinalIntegralBound :
      ∫ z in Q₅r, ‖Gpos z‖ ∂volume ≤ I₂ + I₃ := by
    calc
      _ = ∫ z in Elayers, ‖Gpos z‖ ∂volume := hGposIntegralSupport
      _ ≤ ∫ z in Elayers, ‖Gplus z‖ ∂volume := hLayerIntegralBound
      _ = I₂ + I₃ := hLayerIntegralEq
  refine ⟨Gplus, hplusGrad, Gpos, hGpos', I₂, I₃, ?_, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · exact hI₂nonneg
  · exact hI₃nonneg
  · exact hfinalIntegralBound
  · calc
      I₂ ≤ Csmall * r ^ (2 * d) * Real.sqrt M := hI₂bound
      _ ≤ C * r ^ (2 * d) * Real.sqrt M := by
        have hsmallC : Csmall ≤ C := by dsimp [C]; linarith [hDtop_nonneg]
        have hfactor : 0 ≤ r ^ (2 * d) * Real.sqrt M :=
          mul_nonneg (by positivity) (Real.sqrt_nonneg _)
        calc
          Csmall * r ^ (2 * d) * Real.sqrt M =
              Csmall * (r ^ (2 * d) * Real.sqrt M) := by ring
          _ ≤ C * (r ^ (2 * d) * Real.sqrt M) :=
            mul_le_mul_of_nonneg_right hsmallC hfactor
          _ = C * r ^ (2 * d) * Real.sqrt M := by ring
  · calc
      I₃ ≤ (Dtop + 1) * H * Real.sqrt θ := hI₃bound
      _ ≤ C * H * Real.sqrt θ := by
        have hbound : Dtop + 1 ≤ C := by dsimp [C]; linarith [hCsmall]
        have hfactor : 0 ≤ H * Real.sqrt θ :=
          mul_nonneg (le_trans (by norm_num) hHone) (Real.sqrt_nonneg _)
        calc
          (Dtop + 1) * H * Real.sqrt θ = (Dtop + 1) * (H * Real.sqrt θ) := by ring
          _ ≤ C * (H * Real.sqrt θ) := mul_le_mul_of_nonneg_right hbound hfactor
          _ = C * H * Real.sqrt θ := by ring

end GKEK.Internal.Regularity
