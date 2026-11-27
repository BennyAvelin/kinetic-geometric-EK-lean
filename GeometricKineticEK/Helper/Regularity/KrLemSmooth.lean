/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrEqSmoothEq
public import GeometricKineticEK.Helper.Regularity.KrLemSmoothApproximateIdentity

/-! # Defect measure and group smoothing

The defect measure and group smoothing lemma. -/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace GKEK.Internal.Regularity


set_option linter.style.haveILetI false in
private theorem krLemSmoothLocallyMemLpToIntegrableOn {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set (ℝ × GKEK.Phase d)) (hU : IsOpen U)
    (f : ℝ × GKEK.Phase d → F)
    (hf : GKEK.LocallyMemLpOn volume U f) : LocallyIntegrableOn f U volume := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed]
  intro K hKU hK
  have hmem := hf K hK hKU
  have hKfinite : volume K < (∞ : ℝ≥0∞) := hK.measure_lt_top
  letI instKrLemSmoothFiniteMeasureOnCompact : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hKfinite⟩
  exact hmem.integrable (by norm_num)

private theorem krLemSmoothCoefficientOpNormBound {d : ℕ} {lam Λ : ℝ}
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

set_option linter.style.haveILetI false in
private theorem krLemSmoothFluxLocallyMemLp {d : ℕ}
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
    exact krLemSmoothCoefficientOpNormBound hlam hΛ0 (A z) hz.1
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
private theorem krLemSmoothLowerLocallyMemLp {d : ℕ}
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
    letI instKrLemSmoothLowerFiniteMeasureOnCompact :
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

private theorem krLemSmoothIndicatorIntegrable {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set (ℝ × GKEK.Phase d))
    (f : ℝ × GKEK.Phase d → F) (hf : LocallyIntegrableOn f U volume)
    (C : Set (ℝ × GKEK.Phase d)) (hC : IsCompact C) (hCU : C ⊆ U) :
    Integrable (C.indicator f) volume := by
  classical
  have hCint : IntegrableOn f C volume := hf.integrableOn_compact_subset hCU hC
  have hcutOn : IntegrableOn (C.indicator f) C volume := by
    apply hCint.congr_fun ?_ hC.measurableSet
    intro z hz
    change f z = if z ∈ C then f z else 0
    simp [hz]
  exact hcutOn.integrable_of_forall_notMem_eq_zero (by
    intro z hz
    simp [Set.indicator, hz])

private theorem krLemSmoothIndicatorHasCompactSupport {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (C : Set (ℝ × GKEK.Phase d)) (hC : IsCompact C)
    (f : ℝ × GKEK.Phase d → F) : HasCompactSupport (C.indicator f) := by
  classical
  have hsupport : Function.support (C.indicator f) ⊆ C := by
    intro z hz
    by_contra hzC
    apply hz
    simp [Set.indicator, hzC]
  have htsupport : tsupport (C.indicator f) ⊆ C :=
    closure_minimal hsupport hC.isClosed
  exact hC.of_isClosed_subset (isClosed_tsupport (f := C.indicator f)) htsupport

private def krLemSmoothDilationFormula {d : ℕ} (r : ℝ)
    (z : ℝ × GKEK.Phase d) : ℝ × GKEK.Phase d :=
  (r ^ 2 * z.1, GKEK.Phase.mk (r ^ 3 • z.2.q) (r • z.2.p))

private theorem krLemSmoothPhaseMkContDiff {d : ℕ} :
    ContDiff ℝ ∞ (fun p : GKEK.Pos d × GKEK.Pos d =>
      GKEK.Phase.mk p.1 p.2) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  change ContDiff ℝ ∞ e.symm
  exact e.symm.contDiff

private theorem krLemSmoothDilationFormulaContDiff {d : ℕ} :
    ContDiff ℝ ∞ (Function.uncurry (krLemSmoothDilationFormula (d := d))) := by
  change ContDiff ℝ ∞ (fun p : ℝ × (ℝ × GKEK.Phase d) =>
    (p.1 ^ 2 * p.2.1,
      GKEK.Phase.mk (p.1 ^ 3 • p.2.2.q) (p.1 • p.2.2.p)))
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  have hq : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × GKEK.Phase d) =>
      p.1 ^ 3 • p.2.2.q) := by
    change ContDiff ℝ ∞ (fun p : ℝ × (ℝ × GKEK.Phase d) =>
      p.1 ^ 3 • (e p.2.2).1)
    fun_prop
  have hp : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × GKEK.Phase d) =>
      p.1 • p.2.2.p) := by
    change ContDiff ℝ ∞ (fun p : ℝ × (ℝ × GKEK.Phase d) =>
      p.1 • (e p.2.2).2)
    fun_prop
  exact (by fun_prop : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × GKEK.Phase d) =>
      p.1 ^ 2 * p.2.1)).prodMk
    (krLemSmoothPhaseMkContDiff.comp (hq.prodMk hp))

private theorem krLemSmoothDilationContDiff {d : ℕ} (r : ℝ) (hr : 0 < r) :
    ContDiff ℝ ∞ (GKEK.kineticDilation (d := d) r hr) := by
  rw [show GKEK.kineticDilation r hr = krLemSmoothDilationFormula r by
    funext z
    rfl]
  exact (krLemSmoothDilationFormulaContDiff (d := d)).comp
    (contDiff_const.prodMk contDiff_id)

private theorem krLemSmoothScaledKernelContDiff {d : ℕ}
    (δ : ℝ) (hδ : 0 < δ) (ρ : ℝ × GKEK.Phase d → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (fun z => Real.rpow δ (-(4 * (d : ℝ) + 2)) *
      ρ (GKEK.kineticDilation δ⁻¹ (by positivity) z)) := by
  have hδinv : 0 < δ⁻¹ := inv_pos.mpr hδ
  exact contDiff_const.mul (hρ.comp
    (krLemSmoothDilationContDiff δ⁻¹ hδinv))

private theorem krLemSmoothGroupMulContDiff {d : ℕ} :
    ContDiff ℝ ∞ (Function.uncurry (GKEK.kolmogorovMul (d := d))) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  have hq0 : ContDiff ℝ ∞ (fun x : (ℝ × GKEK.Phase d) ×
      (ℝ × GKEK.Phase d) => x.1.2.q) := by
    change ContDiff ℝ ∞ (fun x : (ℝ × GKEK.Phase d) ×
      (ℝ × GKEK.Phase d) => (e x.1.2).1)
    fun_prop
  have hp0 : ContDiff ℝ ∞ (fun x : (ℝ × GKEK.Phase d) ×
      (ℝ × GKEK.Phase d) => x.1.2.p) := by
    change ContDiff ℝ ∞ (fun x : (ℝ × GKEK.Phase d) ×
      (ℝ × GKEK.Phase d) => (e x.1.2).2)
    fun_prop
  have hq1 : ContDiff ℝ ∞ (fun x : (ℝ × GKEK.Phase d) ×
      (ℝ × GKEK.Phase d) => x.2.2.q) := by
    change ContDiff ℝ ∞ (fun x : (ℝ × GKEK.Phase d) ×
      (ℝ × GKEK.Phase d) => (e x.2.2).1)
    fun_prop
  have hp1 : ContDiff ℝ ∞ (fun x : (ℝ × GKEK.Phase d) ×
      (ℝ × GKEK.Phase d) => x.2.2.p) := by
    change ContDiff ℝ ∞ (fun x : (ℝ × GKEK.Phase d) ×
      (ℝ × GKEK.Phase d) => (e x.2.2).2)
    fun_prop
  have htime0 : ContDiff ℝ ∞ (fun x : (ℝ × GKEK.Phase d) ×
      (ℝ × GKEK.Phase d) => x.1.1) := contDiff_fst.comp contDiff_fst
  have htime1 : ContDiff ℝ ∞ (fun x : (ℝ × GKEK.Phase d) ×
      (ℝ × GKEK.Phase d) => x.2.1) := contDiff_fst.comp contDiff_snd
  have hq : ContDiff ℝ ∞ (fun x : (ℝ × GKEK.Phase d) ×
      (ℝ × GKEK.Phase d) => x.1.2.q + x.2.2.q + x.2.1 • x.1.2.p) := by
    fun_prop
  have hp : ContDiff ℝ ∞ (fun x : (ℝ × GKEK.Phase d) ×
      (ℝ × GKEK.Phase d) => x.1.2.p + x.2.2.p) := by
    fun_prop
  have hphase : ContDiff ℝ ∞ (fun x : (ℝ × GKEK.Phase d) ×
      (ℝ × GKEK.Phase d) => GKEK.Phase.mk
        (x.1.2.q + x.2.2.q + x.2.1 • x.1.2.p) (x.1.2.p + x.2.2.p)) :=
    krLemSmoothPhaseMkContDiff.comp (hq.prodMk hp)
  change ContDiff ℝ ∞ (fun x : (ℝ × GKEK.Phase d) ×
    (ℝ × GKEK.Phase d) => (x.1.1 + x.2.1,
      GKEK.Phase.mk (x.1.2.q + x.2.2.q + x.2.1 • x.1.2.p)
        (x.1.2.p + x.2.2.p)))
  exact (htime0.add htime1).prodMk hphase

private theorem krLemSmoothGroupInvContDiff {d : ℕ} :
    ContDiff ℝ ∞ (GKEK.kolmogorovInv (d := d)) := by
  obtain ⟨⟨_, _, _, _, _, hinv, _⟩, _, _⟩ :=
    GKEK.Internal.Regularity.group (0, GKEK.Phase.mk 0 0)
      (fun _ => 1) (fun _ => 1) measurable_const measurable_const
      (fun _ => 0) contDiff_const
  exact hinv

private theorem krLemSmoothGroupMulInvContDiff {d : ℕ} :
    ContDiff ℝ ∞ (Function.uncurry (fun z w : ℝ × GKEK.Phase d =>
      GKEK.kolmogorovMul z (GKEK.kolmogorovInv w))) := by
  exact krLemSmoothGroupMulContDiff.comp
    (contDiff_fst.prodMk (krLemSmoothGroupInvContDiff.comp contDiff_snd))

private theorem krLemSmoothInvMulMeasurePreserving {d : ℕ}
    (z : ℝ × GKEK.Phase d) :
    MeasurePreserving (fun a : ℝ × GKEK.Phase d =>
      GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) volume volume := by
  have hmapCD : ContDiff ℝ ∞ (fun a : ℝ × GKEK.Phase d =>
      GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) :=
    krLemSmoothGroupMulContDiff.comp
      ((krLemSmoothGroupInvContDiff.prodMk contDiff_const))
  have hmapMeas : Measurable (fun a : ℝ × GKEK.Phase d =>
      GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) := hmapCD.continuous.measurable
  refine ⟨hmapMeas, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hmapMeas hs]
  let k : (ℝ × GKEK.Phase d) → ℝ≥0∞ := s.indicator fun _ => (1 : ℝ≥0∞)
  have hk : Measurable k := measurable_const.indicator hs
  have hgroup := GKEK.Internal.Regularity.group
    (a := (0, GKEK.Phase.mk 0 0)) k (fun _ => 1) hk measurable_const
    (fun _ => 0) (contDiff_const :
      ContDiff ℝ (2 : ℕ∞ω) (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)))
  rcases hgroup with ⟨_, ⟨_, hright⟩, _⟩
  have h := hright z
  calc
    volume ((fun a : ℝ × GKEK.Phase d =>
        GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) ⁻¹' s) =
        ∫⁻ a, k (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) ∂volume := by
      simpa [k] using
        (lintegral_indicator_const_comp hmapMeas hs (1 : ℝ≥0∞)).symm
    _ = ∫⁻ a, k a ∂volume := h
    _ = volume s := by
      convert (lintegral_indicator_one (μ := volume) hs) using 1

private theorem krLemSmoothMulInvLeft {d : ℕ}
    (a z : ℝ × GKEK.Phase d) :
    GKEK.kolmogorovMul z
      (GKEK.kolmogorovInv (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)) = a := by
  apply Prod.ext
  · simp [GKEK.kolmogorovMul, GKEK.kolmogorovInv]
  · apply WithLp.ofLp_injective 2
    apply Prod.ext
    · ext i
      simp only [GKEK.kolmogorovMul, GKEK.kolmogorovInv,
        GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
        WithLp.ofLp_toLp, PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply]
      ring
    · ext i
      simp only [GKEK.kolmogorovMul, GKEK.kolmogorovInv,
        GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
        WithLp.ofLp_toLp, PiLp.add_apply, PiLp.neg_apply]
      ring

private theorem krLemSmoothMulInvMul {d : ℕ}
    (z w : ℝ × GKEK.Phase d) :
    GKEK.kolmogorovMul
      (GKEK.kolmogorovInv (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w))) z = w := by
  apply Prod.ext
  · simp [GKEK.kolmogorovMul, GKEK.kolmogorovInv]
  · apply WithLp.ofLp_injective 2
    apply Prod.ext
    · ext i
      simp only [GKEK.kolmogorovMul, GKEK.kolmogorovInv,
        GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
        WithLp.ofLp_toLp, PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply]
      ring
    · ext i
      simp only [GKEK.kolmogorovMul, GKEK.kolmogorovInv,
        GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
        WithLp.ofLp_toLp, PiLp.add_apply, PiLp.neg_apply]
      ring

private theorem krLemSmoothPhaseMkEta {d : ℕ} (x : GKEK.Phase d) :
    GKEK.Phase.mk x.q x.p = x := by
  apply WithLp.ofLp_injective 2
  rfl

private theorem krLemSmoothConvolutionIntegrable {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U C : Set (ℝ × GKEK.Phase d)) (hCU : C ⊆ U)
    (f f₀ : ℝ × GKEK.Phase d → F)
    (ρδ : ℝ × GKEK.Phase d → ℝ) (hρδ : Continuous ρδ)
    (hρδbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ a, ‖ρδ a‖ ≤ M)
    (z : ℝ × GKEK.Phase d)
    (hinside : ∀ a ∈ tsupport ρδ,
      GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z ∈ C)
    (hf₀ : ∀ w, w ∈ U → f₀ w = f w)
    (hfC : Integrable (C.indicator f) volume) :
    Integrable (fun a => ρδ a •
      f₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)) volume := by
  classical
  let T : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Phase d) := fun a =>
    GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z
  let g : (ℝ × GKEK.Phase d) → F := fun w =>
    ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) • (C.indicator f) w
  have hmp := krLemSmoothInvMulMeasurePreserving z
  have hkernelCont : Continuous (fun w : ℝ × GKEK.Phase d =>
      ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w))) := by
    exact hρδ.comp (krLemSmoothGroupMulContDiff.continuous.comp
      (continuous_const.prodMk krLemSmoothGroupInvContDiff.continuous))
  have hgMeas : AEStronglyMeasurable g volume := by
    exact hkernelCont.aestronglyMeasurable.smul hfC.aestronglyMeasurable
  rcases hρδbound with ⟨M, hM0, hM⟩
  have hgInt : Integrable g volume := by
    exact hfC.bdd_smul M hkernelCont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => hM _)
  have hpoint (a : ℝ × GKEK.Phase d) : ρδ a • f₀ (T a) = g (T a) := by
    dsimp [g, T]
    have halgebra := krLemSmoothMulInvLeft a z
    by_cases ha : ρδ a = 0
    · rw [ha, zero_smul, halgebra]
      simp [ha]
    · have haSupport : a ∈ tsupport ρδ :=
        subset_closure (Function.mem_support.mpr ha)
      have haC := hinside a haSupport
      have haU := hCU haC
      rw [hf₀ _ haU, halgebra]
      simp [Set.indicator, haC]
  have hcomp : Integrable (fun a => g (T a)) volume :=
    hmp.integrable_comp_of_integrable hgInt
  apply hcomp.congr
  exact Filter.Eventually.of_forall fun a => (hpoint a).symm

set_option linter.style.haveILetI false in
private theorem krLemSmoothMeasureConvolutionIntegrable {d : ℕ}
    (U C : Set (ℝ × GKEK.Phase d)) (hCU : C ⊆ U) (hC : IsCompact C)
    (m : Measure {w : ℝ × GKEK.Phase d // w ∈ U})
    (hm : IsFiniteMeasureOnCompacts m)
    (ρδ : ℝ × GKEK.Phase d → ℝ) (hρδ : Continuous ρδ)
    (z : ℝ × GKEK.Phase d)
    (hinside : ∀ a ∈ tsupport ρδ,
      GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z ∈ C) :
    Integrable (fun w : {w : ℝ × GKEK.Phase d // w ∈ U} =>
      ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w.1))) m := by
  classical
  let incl : C → {w : ℝ × GKEK.Phase d // w ∈ U} :=
    fun x => ⟨x.1, hCU x.2⟩
  have hincl : Continuous incl := by fun_prop
  letI instKrLemSmoothMeasureCompactCarrier : CompactSpace C :=
    isCompact_iff_compactSpace.mp hC
  let V : Set {w : ℝ × GKEK.Phase d // w ∈ U} := incl '' Set.univ
  have hVcompact : IsCompact V := isCompact_univ.image hincl
  let k : {w : ℝ × GKEK.Phase d // w ∈ U} → ℝ := fun w =>
    ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w.1))
  have hkcont : Continuous k := by
    exact hρδ.comp (krLemSmoothGroupMulContDiff.continuous.comp
      (continuous_const.prodMk
        (krLemSmoothGroupInvContDiff.continuous.comp continuous_subtype_val)))
  have hksupport : Function.support k ⊆ V := by
    intro w hw
    have hne : ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w.1)) ≠ 0 :=
      Function.mem_support.mp hw
    have ha : GKEK.kolmogorovMul z (GKEK.kolmogorovInv w.1) ∈ tsupport ρδ :=
      subset_closure (Function.mem_support.mpr hne)
    have hwC := hinside _ ha
    have hwC' : w.1 ∈ C := by
      rw [← krLemSmoothMulInvMul z w.1]
      exact hwC
    refine ⟨⟨w.1, hwC'⟩, Set.mem_univ _, ?_⟩
    rfl
  have hktsupport : tsupport k ⊆ V := closure_minimal hksupport hVcompact.isClosed
  have hkcompact : HasCompactSupport k :=
    hVcompact.of_isClosed_subset (isClosed_tsupport (f := k)) hktsupport
  letI instKrLemSmoothMeasureFiniteOnCompacts : IsFiniteMeasureOnCompacts m := hm
  exact hkcont.integrable_of_hasCompactSupport hkcompact

private theorem krLemSmoothDilationInverse {d : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (z : ℝ × GKEK.Phase d) :
    GKEK.kineticDilation δ hδ
        (GKEK.kineticDilation δ⁻¹ (by positivity) z) = z := by
  apply Prod.ext
  · simp only [GKEK.kineticDilation]
    have hpow : δ ^ 2 * δ⁻¹ ^ 2 = 1 := by field_simp [hδ.ne']
    rw [← mul_assoc, hpow, one_mul]
  · apply WithLp.ofLp_injective 2
    simp only [GKEK.kineticDilation, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_toLp]
    apply Prod.ext
    · rw [smul_smul]
      have hpow : δ ^ 3 * δ⁻¹ ^ 3 = 1 := by field_simp [hδ.ne']
      rw [hpow, one_smul]
    · simp [smul_smul, mul_inv_cancel₀ hδ.ne']

private theorem krLemSmoothScaledSupport {d : ℕ}
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρc : HasCompactSupport ρ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ a : ℝ × GKEK.Phase d,
      a ∈ tsupport (fun z => Real.rpow δ (-(4 * (d : ℝ) + 2)) *
        ρ (GKEK.kineticDilation δ⁻¹ (by positivity) z)) →
      ∃ s ∈ tsupport ρ, a = GKEK.kineticDilation δ hδ s := by
  let ρδ : ℝ × GKEK.Phase d → ℝ := fun z =>
    Real.rpow δ (-(4 * (d : ℝ) + 2)) *
      ρ (GKEK.kineticDilation δ⁻¹ (by positivity) z)
  let D : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d :=
    GKEK.kineticDilation δ hδ
  have hDc : Continuous D := by
    rw [show D = krLemSmoothDilationFormula δ by
      funext s
      rfl]
    exact (krLemSmoothDilationFormulaContDiff (d := d)).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hImage : IsCompact (D '' tsupport ρ) := hρc.isCompact.image hDc
  have hSupport : Function.support ρδ ⊆ D '' tsupport ρ := by
    intro a ha
    have hρa : ρ (GKEK.kineticDilation δ⁻¹ (by positivity) a) ≠ 0 := by
      have hne : ρδ a ≠ 0 := Function.mem_support.mp ha
      exact (mul_ne_zero_iff.mp hne).2
    have hs : GKEK.kineticDilation δ⁻¹ (by positivity) a ∈ tsupport ρ :=
      subset_closure (Function.mem_support.mpr hρa)
    refine ⟨GKEK.kineticDilation δ⁻¹ (by positivity) a, hs, ?_⟩
    change GKEK.kineticDilation δ hδ
      (GKEK.kineticDilation δ⁻¹ (by positivity) a) = a
    exact krLemSmoothDilationInverse δ hδ a
  intro a ha
  change a ∈ closure (Function.support ρδ) at ha
  have haImage : a ∈ D '' tsupport ρ :=
    closure_minimal hSupport hImage.isClosed ha
  rcases haImage with ⟨s, hs, hsa⟩
  exact ⟨s, hs, hsa.symm⟩

private theorem krLemSmoothScaledKernelHasCompactSupport {d : ℕ}
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρc : HasCompactSupport ρ)
    (δ : ℝ) (hδ : 0 < δ) :
    HasCompactSupport (fun z => Real.rpow δ (-(4 * (d : ℝ) + 2)) *
      ρ (GKEK.kineticDilation δ⁻¹ (by positivity) z)) := by
  let ρδ : ℝ × GKEK.Phase d → ℝ := fun z =>
    Real.rpow δ (-(4 * (d : ℝ) + 2)) *
      ρ (GKEK.kineticDilation δ⁻¹ (by positivity) z)
  let D : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d :=
    GKEK.kineticDilation δ hδ
  have hDc : Continuous D := by
    rw [show D = krLemSmoothDilationFormula δ by funext z; rfl]
    exact (krLemSmoothDilationFormulaContDiff (d := d)).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hImage : IsCompact (D '' tsupport ρ) := hρc.isCompact.image hDc
  have hSupport : tsupport ρδ ⊆ D '' tsupport ρ := by
    intro z hz
    rcases krLemSmoothScaledSupport ρ hρc δ hδ z hz with ⟨s, hs, hzs⟩
    exact ⟨s, hs, hzs.symm⟩
  exact hImage.of_isClosed_subset (isClosed_tsupport (f := ρδ)) hSupport

private theorem krLemSmoothSmallDilation {d : ℕ}
    (K : Set (ℝ × GKEK.Phase d)) (hK : IsCompact K)
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρc : HasCompactSupport ρ)
    (η : ℝ) (hη : 0 < η) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ : ℝ, (hδ : 0 < δ) → δ < δ₀ →
        ∀ s ∈ tsupport ρ, ∀ z ∈ K,
          dist (GKEK.kolmogorovMul
            (GKEK.kolmogorovInv
              (GKEK.kineticDilation δ hδ s)) z) z < η := by
  let D : ℝ × ((ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d)) →
      ℝ × GKEK.Phase d := fun x =>
    GKEK.kolmogorovMul
      (GKEK.kolmogorovInv (krLemSmoothDilationFormula x.1 x.2.1)) x.2.2
  let C : Set (ℝ × ((ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d))) :=
    Set.Icc 0 1 ×ˢ (tsupport ρ ×ˢ K)
  have hC : IsCompact C := isCompact_Icc.prod (hρc.isCompact.prod hK)
  have houter : ContDiff ℝ ∞ (fun p : (ℝ × GKEK.Phase d) ×
      (ℝ × GKEK.Phase d) => GKEK.kolmogorovMul
        (GKEK.kolmogorovInv p.1) p.2) := by
    exact krLemSmoothGroupMulContDiff.comp
      ((krLemSmoothGroupInvContDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hinner : ContDiff ℝ ∞ (fun x : ℝ ×
      ((ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d)) =>
        (krLemSmoothDilationFormula x.1 x.2.1, x.2.2)) := by
    exact (krLemSmoothDilationFormulaContDiff.comp
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk
        (contDiff_snd.comp contDiff_snd)
  have hDcontinuous : Continuous D := (houter.comp hinner).continuous
  have hUC : UniformContinuousOn D C :=
    hC.uniformContinuousOn_of_continuous hDcontinuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hUC
  obtain ⟨r₀, hr₀, hmod⟩ := hUC η hη
  refine ⟨min r₀ 1, lt_min hr₀ (by norm_num), min_le_right .., ?_⟩
  intro δ hδ hδ₀ s hs z hz
  have hδ1 : δ ≤ 1 := (lt_of_lt_of_le hδ₀ (min_le_right ..)).le
  have hx : (δ, (s, z)) ∈ C := by
    simp only [C, Set.mem_prod, Set.mem_Icc]
    exact ⟨⟨le_of_lt hδ, hδ1⟩, hs, hz⟩
  have hy : (0, (s, z)) ∈ C := by simp [C, hs, hz]
  have hdist : dist (δ, (s, z)) (0, (s, z)) < r₀ := by
    rw [dist_prod_same_right, Real.dist_eq, sub_zero, abs_of_pos hδ]
    exact lt_of_lt_of_le hδ₀ (min_le_left ..)
  have hclose := hmod (δ, (s, z)) hx (0, (s, z)) hy hdist
  have hzero : krLemSmoothDilationFormula 0 s = 0 := by
    ext
    · simp [krLemSmoothDilationFormula]
    · apply WithLp.ofLp_injective 2
      simp [krLemSmoothDilationFormula, GKEK.Phase.mk,
        GKEK.Phase.q, GKEK.Phase.p]
  have hpointδ : D (δ, (s, z)) = GKEK.kolmogorovMul
      (GKEK.kolmogorovInv (GKEK.kineticDilation δ hδ s)) z := by
    simp [D, krLemSmoothDilationFormula, GKEK.kineticDilation]
  have hpoint0 : D (0, (s, z)) = z := by
    change GKEK.kolmogorovMul
      (GKEK.kolmogorovInv (krLemSmoothDilationFormula 0 s)) z = z
    rw [hzero]
    have hmul : GKEK.kolmogorovMul
        (0, GKEK.Phase.mk 0 0) z = z := by
      simp only [GKEK.kolmogorovMul]
      ext
      · simp
      · apply WithLp.ofLp_injective 2
        simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
        rfl
    have hinv0 : GKEK.kolmogorovInv (0 : ℝ × GKEK.Phase d) =
        (0, GKEK.Phase.mk 0 0) := by
      apply Prod.ext
      · simp [GKEK.kolmogorovInv]
      · apply WithLp.ofLp_injective 2
        simp [GKEK.kolmogorovInv, GKEK.Phase.mk,
          GKEK.Phase.q, GKEK.Phase.p]
    rw [hinv0]
    exact hmul
  rw [hpointδ, hpoint0] at hclose
  exact hclose

private theorem krLemSmoothSmallKernelInside {d : ℕ}
    (K : Set (ℝ × GKEK.Phase d)) (hK : IsCompact K)
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρc : HasCompactSupport ρ)
    (η : ℝ) (hη : 0 < η) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, (hδ : 0 < δ) → δ < δ₀ →
        ∀ a ∈ tsupport (fun z => Real.rpow δ (-(4 * (d : ℝ) + 2)) *
          ρ (GKEK.kineticDilation δ⁻¹ (by exact inv_pos.mpr hδ) z)),
          ∀ z ∈ K, GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z ∈
            Metric.cthickening η K := by
  obtain ⟨δ₀, hδ₀, hδ₀one, hsmall⟩ :=
    krLemSmoothSmallDilation K hK ρ hρc η hη
  refine ⟨δ₀, hδ₀, fun δ hδ hδlt => ?_⟩
  intro a ha z hz
  rcases krLemSmoothScaledSupport ρ hρc δ hδ a ha with ⟨s, hs, rfl⟩
  have hdist := hsmall δ hδ hδlt s hs z hz
  have hthick : GKEK.kolmogorovMul
      (GKEK.kolmogorovInv (GKEK.kineticDilation δ hδ s)) z ∈
        Metric.thickening η K :=
    (Metric.mem_thickening_iff).2 ⟨z, hz, hdist⟩
  exact Metric.thickening_subset_cthickening_of_le le_rfl K hthick
/-- Adapted from the private kernel calculus helpers in `KrEqSmoothEq.lean`. -/
private def krLemSmoothKernel {d : ℕ}
    (ρ : ℝ × GKEK.Phase d → ℝ) (z w : ℝ × GKEK.Phase d) : ℝ :=
  ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w))

private theorem krLemSmoothKernelJointContDiff {d : ℕ}
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (Function.uncurry (krLemSmoothKernel ρ)) :=
  hρ.comp krLemSmoothGroupMulInvContDiff

private theorem krLemSmoothKernelArgMomentum {d : ℕ}
    (z w : ℝ × GKEK.Phase d) (v : GKEK.Pos d) :
    GKEK.kolmogorovMul z
        (GKEK.kolmogorovInv (w.1, GKEK.Phase.mk w.2.q v)) =
      GKEK.kolmogorovMul
        (z.1, GKEK.Phase.mk z.2.q (z.2.p + w.2.p - v))
        (GKEK.kolmogorovInv w) := by
  apply Prod.ext
  · simp [GKEK.kolmogorovMul, GKEK.kolmogorovInv]
  · apply WithLp.ofLp_injective 2
    simp only [GKEK.kolmogorovMul, GKEK.kolmogorovInv,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_toLp]
    apply Prod.ext <;> module

private theorem krLemSmoothGradientReflection {d : ℕ}
    (A : GKEK.Pos d → ℝ) (hA : ContDiff ℝ 1 A)
    (c y : GKEK.Pos d) :
    gradient A (c - y) = -gradient (fun v => A (c - v)) y := by
  ext i
  have hgradCoord (f : GKEK.Pos d → ℝ) (x : GKEK.Pos d) :
      gradient f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
    calc
      gradient f x i = inner ℝ (gradient f x) (EuclideanSpace.single i 1) := by
        rw [EuclideanSpace.inner_single_right]
        simp
      _ = fderiv ℝ f x (EuclideanSpace.single i 1) := inner_gradient_left
  let L : GKEK.Pos d → GKEK.Pos d := fun v => c - v
  have hL : HasFDerivAt L (-ContinuousLinearMap.id ℝ (GKEK.Pos d)) y := by
    have hneg : HasFDerivAt (fun v : GKEK.Pos d => -v)
        (-ContinuousLinearMap.id ℝ (GKEK.Pos d)) y := by
      fun_prop
    simpa [L, sub_eq_add_neg, add_comm] using hneg.const_add c
  have hcomp := (hA.differentiable (by norm_num) (c - y)).hasFDerivAt.comp y hL
  have hfd : fderiv ℝ (fun v => A (c - v)) y =
      fderiv ℝ A (c - y) ∘L (-ContinuousLinearMap.id ℝ (GKEK.Pos d)) := by
    simpa [L, Function.comp_def] using hcomp.fderiv
  rw [hgradCoord A]
  simp only [PiLp.neg_apply]
  rw [hgradCoord (fun v => A (c - v))]
  change fderiv ℝ A (c - y) (EuclideanSpace.single i 1) =
    -fderiv ℝ (fun v => A (c - v)) y (EuclideanSpace.single i 1)
  rw [hfd]
  simp only [ContinuousLinearMap.comp_apply]
  simp

private theorem krLemSmoothKernelMomentumIdentity {d : ℕ}
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (z w : ℝ × GKEK.Phase d) :
    GKEK.gradP (fun a => krLemSmoothKernel ρ a w) z =
      -GKEK.gradP (fun b => krLemSmoothKernel ρ z b) w := by
  let A : GKEK.Pos d → ℝ := fun p =>
    krLemSmoothKernel ρ (z.1, GKEK.Phase.mk z.2.q p) w
  let B : GKEK.Pos d → ℝ := fun v =>
    krLemSmoothKernel ρ z (w.1, GKEK.Phase.mk w.2.q v)
  let c := z.2.p + w.2.p
  have hA : ContDiff ℝ 1 A := by
    have hjoint := (krLemSmoothKernelJointContDiff ρ hρ).of_le
      (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    have hphase : ContDiff ℝ 1 (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
      have hmk : ContDiff ℝ 1
          (fun pq : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk pq.1 pq.2) :=
        krLemSmoothPhaseMkContDiff.of_le
          (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
      exact hmk.comp (contDiff_const.prodMk contDiff_id)
    exact hjoint.comp ((contDiff_const.prodMk hphase).prodMk contDiff_const)
  have hslice : B = fun v => A (c - v) := by
    funext v
    dsimp [A, B, c, krLemSmoothKernel]
    rw [krLemSmoothKernelArgMomentum]
  have hpoint : c - w.2.p = z.2.p := by dsimp [c]; module
  change gradient A z.2.p = -gradient B w.2.p
  rw [hslice, ← hpoint]
  exact krLemSmoothGradientReflection A hA c w.2.p

private theorem krLemSmoothKernelHasCompactSupport {d : ℕ}
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρ : HasCompactSupport ρ)
    (z : ℝ × GKEK.Phase d) :
    HasCompactSupport (fun w => krLemSmoothKernel ρ z w) := by
  let D : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Phase d) := fun a =>
    GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z
  have hDc : Continuous D := by
    change Continuous (fun a =>
      GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)
    exact krLemSmoothGroupMulContDiff.continuous.comp
      (krLemSmoothGroupInvContDiff.continuous.prodMk continuous_const)
  have hImage : IsCompact (D '' tsupport ρ) := hρ.isCompact.image hDc
  have hsupport : Function.support (fun w => krLemSmoothKernel ρ z w) ⊆
      D '' tsupport ρ := by
    intro w hw
    let a := GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)
    have ha : a ∈ tsupport ρ :=
      subset_closure (Function.mem_support.mpr (by
        simpa [a, krLemSmoothKernel] using Function.mem_support.mp hw))
    refine ⟨a, ha, ?_⟩
    exact krLemSmoothMulInvMul z w
  have htsupport : tsupport (fun w => krLemSmoothKernel ρ z w) ⊆
      D '' tsupport ρ := closure_minimal hsupport hImage.isClosed
  exact hImage.of_isClosed_subset
    (isClosed_tsupport (f := fun w => krLemSmoothKernel ρ z w)) htsupport

private theorem krLemSmoothWeightedIntegralHasFDerivAt
    {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (f : ℝ × GKEK.Phase d → ℝ) (hf : Integrable f)
    (hfc : HasCompactSupport f) (k : E → (ℝ × GKEK.Phase d) → ℝ)
    (hk : ContDiff ℝ 1 (Function.uncurry k))
    (hfunc : ∀ y, Integrable (fun w => f w * k y w)) (x : E) :
    Integrable (fun w => f w • fderiv ℝ (fun y => k y w) x) ∧
      HasFDerivAt (fun y => ∫ w, f w * k y w ∂volume)
        (∫ w, f w • fderiv ℝ (fun y => k y w) x ∂volume) x := by
  let K := tsupport f
  let D : E → (ℝ × GKEK.Phase d) → E →L[ℝ] ℝ := fun y w =>
    f w • fderiv ℝ (fun v => k v w) y
  have hJ : Continuous (fun p : E × (ℝ × GKEK.Phase d) =>
      fderiv ℝ (fun y => k y p.2) p.1) := by
    have hC1 : ContDiffOn ℝ 1 (Function.uncurry k) Set.univ := hk.contDiffOn
    have hC1' : ContDiffOn ℝ (0 + 1) k.uncurry (Set.univ ×ˢ Set.univ) := by
      simpa using hC1
    have hpartial := hC1'.fderiv_left isOpen_univ
    exact continuousOn_univ.mp (by simpa using hpartial.continuousOn_zero)
  have hDmeas : AEStronglyMeasurable (D x) volume := by
    have hJslice : Continuous (fun w => fderiv ℝ (fun y => k y w) x) :=
      hJ.comp (continuous_const.prodMk continuous_id)
    exact hf.aestronglyMeasurable.smul hJslice.aestronglyMeasurable
  have hKcompact : IsCompact K := by change IsCompact (tsupport f); exact hfc
  have hcompact : IsCompact (Metric.closedBall x 1 ×ˢ K) :=
    IsCompact.prod (isCompact_closedBall x 1) hKcompact
  have hboundExists : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Metric.closedBall x 1,
      ∀ w ∈ K, ‖fderiv ℝ (fun y => k y w) y‖ ≤ M := by
    obtain ⟨M, hM⟩ := hcompact.bddAbove_image hJ.norm.continuousOn
    refine ⟨max M 0, le_max_right .., ?_⟩
    intro y hy w hw
    exact (hM ⟨(y, w), ⟨hy, hw⟩, rfl⟩).trans (le_max_left ..)
  obtain ⟨M, hM0, hM⟩ := hboundExists
  have hbound : ∀ᵐ w ∂volume, ∀ y ∈ Metric.ball x 1, ‖D y w‖ ≤ ‖f w‖ * M := by
    filter_upwards with w
    intro y hy
    by_cases hw : w ∈ K
    · calc
        ‖D y w‖ = ‖f w‖ * ‖fderiv ℝ (fun v => k v w) y‖ := by
          simp [D, norm_smul]
        _ ≤ ‖f w‖ * M :=
          mul_le_mul_of_nonneg_left
            (hM y (Metric.mem_closedBall.mpr (le_of_lt hy)) w hw) (norm_nonneg _)
    · have hfw : f w = 0 := by
        by_contra hn
        exact hw (subset_closure (Function.mem_support.mpr hn))
      simp [D, hfw]
  have hboundInt : Integrable (fun w => ‖f w‖ * M) volume := by
    simpa [mul_comm] using hf.norm.const_mul M
  have hdiff : ∀ᵐ w ∂volume, ∀ y ∈ Metric.ball x 1,
      HasFDerivAt (fun y => f w * k y w) (D y w) y := by
    filter_upwards with w y hy
    have hkw : ContDiff ℝ 1 (fun y => k y w) :=
      hk.comp (contDiff_id.prodMk contDiff_const)
    simpa [D, smul_eq_mul] using
      ((hkw.differentiable (by norm_num) y).hasFDerivAt.const_mul (f w))
  have hboundX : ∀ᵐ w ∂volume, ‖D x w‖ ≤ ‖f w‖ * M := by
    filter_upwards [hbound] with w hw
    exact hw x (Metric.mem_ball_self zero_lt_one)
  have hDint : Integrable (D x) volume := Integrable.mono' hboundInt hDmeas hboundX
  refine ⟨hDint, ?_⟩
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (bound := fun w => ‖f w‖ * M) (F' := D)
    (Metric.ball_mem_nhds x zero_lt_one)
    (Filter.Eventually.of_forall fun y => hf.aestronglyMeasurable.mul
      ((hk.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable))
    (hfunc x) hDmeas hbound hboundInt hdiff

private theorem krLemSmoothMollifyScalarChange {d : ℕ}
    (U K C : Set (ℝ × GKEK.Phase d)) (hCU : C ⊆ U)
    (f f₀ : ℝ × GKEK.Phase d → ℝ) (ρδ : ℝ × GKEK.Phase d → ℝ)
    (hρδ : ContDiff ℝ ∞ ρδ) (hf₀ : ∀ z, z ∈ U → f₀ z = f z)
    (hinside : ∀ a ∈ tsupport ρδ, ∀ z ∈ K,
      GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z ∈ C)
    (hfC : Integrable (C.indicator f) volume) :
    ∀ z ∈ K,
      (∫ a, f₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) * ρδ a ∂volume) =
        ∫ w, (C.indicator f) w *
          ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂volume := by
  classical
  intro z hz
  let T : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Phase d) := fun a =>
    GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z
  let g : (ℝ × GKEK.Phase d) → ℝ := fun w =>
    ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) • (C.indicator f) w
  have hmp := krLemSmoothInvMulMeasurePreserving z
  have hkernelCont : Continuous (fun w : ℝ × GKEK.Phase d =>
      ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w))) :=
    hρδ.continuous.comp (krLemSmoothGroupMulInvContDiff.continuous.comp
      (continuous_const.prodMk continuous_id))
  have hgMeas : AEStronglyMeasurable g volume :=
    hkernelCont.aestronglyMeasurable.smul hfC.aestronglyMeasurable
  have hpoint (a : ℝ × GKEK.Phase d) :
      f₀ (T a) * ρδ a = g (T a) := by
    by_cases ha : ρδ a = 0
    · have halgebra := krLemSmoothMulInvLeft a z
      simp [g, T, ha, halgebra]
    · have haSupport : a ∈ tsupport ρδ :=
        subset_closure (Function.mem_support.mpr ha)
      have haC := hinside a haSupport z hz
      have haU := hCU haC
      have hvalue₀ := hf₀ (T a) haU
      have hvalueC : (C.indicator f) (T a) = f (T a) := by
        change (if T a ∈ C then f (T a) else 0) = f (T a)
        simp [T, haC]
      have halgebra := krLemSmoothMulInvLeft a z
      dsimp [g, T]
      rw [hvalue₀, hvalueC, halgebra]
      simp [mul_comm]
  calc
    _ = ∫ a, g (T a) ∂volume := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hpoint
    _ = ∫ w, (C.indicator f) w *
        ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂volume := by
      have hgmap : AEStronglyMeasurable g (Measure.map T volume) := by
        rw [hmp.map_eq]
        exact hgMeas
      have hchange := (integral_map hmp.measurable.aemeasurable hgmap).symm
      rw [hmp.map_eq] at hchange
      calc
        _ = ∫ w, g w ∂volume := hchange
        _ = ∫ w, (C.indicator f) w *
            ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂volume := by
          apply integral_congr_ae
          filter_upwards with w
          simp [g, smul_eq_mul, mul_comm]

private theorem krLemSmoothMollifyVectorChange {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U K C : Set (ℝ × GKEK.Phase d)) (hCU : C ⊆ U)
    (f f₀ : ℝ × GKEK.Phase d → F) (ρδ : ℝ × GKEK.Phase d → ℝ)
    (hρδ : ContDiff ℝ ∞ ρδ) (hf₀ : ∀ z, z ∈ U → f₀ z = f z)
    (hinside : ∀ a ∈ tsupport ρδ, ∀ z ∈ K,
      GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z ∈ C)
    (hfC : Integrable (C.indicator f) volume) :
    ∀ z ∈ K,
      (∫ a, ρδ a • f₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) ∂volume) =
        ∫ w, ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) •
          (C.indicator f) w ∂volume := by
  classical
  intro z hz
  let T : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Phase d) := fun a =>
    GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z
  let g : (ℝ × GKEK.Phase d) → F := fun w =>
    ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) • (C.indicator f) w
  have hmp := krLemSmoothInvMulMeasurePreserving z
  have hkernelCont : Continuous (fun w : ℝ × GKEK.Phase d =>
      ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w))) :=
    hρδ.continuous.comp (krLemSmoothGroupMulInvContDiff.continuous.comp
      (continuous_const.prodMk continuous_id))
  have hgMeas : AEStronglyMeasurable g volume :=
    hkernelCont.aestronglyMeasurable.smul hfC.aestronglyMeasurable
  have hpoint (a : ℝ × GKEK.Phase d) :
      ρδ a • f₀ (T a) = g (T a) := by
    by_cases ha : ρδ a = 0
    · have halgebra := krLemSmoothMulInvLeft a z
      simp [g, T, ha, halgebra]
    · have haSupport : a ∈ tsupport ρδ :=
        subset_closure (Function.mem_support.mpr ha)
      have haC := hinside a haSupport z hz
      have haU := hCU haC
      have hvalue₀ := hf₀ (T a) haU
      have hvalueC : (C.indicator f) (T a) = f (T a) := by
        change (if T a ∈ C then f (T a) else 0) = f (T a)
        simp [T, haC]
      have halgebra := krLemSmoothMulInvLeft a z
      dsimp [g, T]
      rw [hvalue₀, hvalueC, halgebra]
  calc
    _ = ∫ a, g (T a) ∂volume := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hpoint
    _ = ∫ w, g w ∂volume := by
      have hgmap : AEStronglyMeasurable g (Measure.map T volume) := by
        rw [hmp.map_eq]
        exact hgMeas
      have hchange := (integral_map hmp.measurable.aemeasurable hgmap).symm
      rw [hmp.map_eq] at hchange
      simpa [g] using hchange

private theorem krLemSmoothGradPZero {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport φ) : GKEK.gradP φ z = 0 := by
  let ψ : GKEK.Pos d → ℝ := fun p => φ (z.1, GKEK.Phase.mk z.2.q p)
  let m : GKEK.Pos d → ℝ × GKEK.Phase d :=
    fun p => (z.1, GKEK.Phase.mk z.2.q p)
  have hphase : Continuous (fun p : GKEK.Pos d =>
      GKEK.Phase.mk z.2.q p) :=
    (krLemSmoothPhaseMkContDiff.comp
      (contDiff_const.prodMk contDiff_id)).continuous
  have hm : Continuous m := continuous_const.prodMk hphase
  have hpoint : m z.2.p = z := by
    apply Prod.ext
    · rfl
    · exact krLemSmoothPhaseMkEta z.2
  have hpreclosed : IsClosed (m ⁻¹' tsupport φ) :=
    (isClosed_tsupport φ).preimage hm
  have hsupport : Function.support ψ ⊆ m ⁻¹' tsupport φ := by
    intro p hp
    change m p ∈ tsupport φ
    exact subset_closure (Function.mem_support.mpr (Function.mem_support.mp hp))
  have hts : tsupport ψ ⊆ m ⁻¹' tsupport φ := by
    change closure (Function.support ψ) ⊆ m ⁻¹' tsupport φ
    exact closure_minimal hsupport hpreclosed
  have hnot : z.2.p ∉ tsupport ψ := by
    intro hp
    have hz' := hts hp
    exact hz (hpoint ▸ hz')
  ext i
  change gradient ψ z.2.p i = 0
  have hcoord : gradient ψ z.2.p i =
      fderiv ℝ ψ z.2.p (EuclideanSpace.single i 1) := by
    calc
      gradient ψ z.2.p i =
          inner ℝ (gradient ψ z.2.p) (EuclideanSpace.single i 1) := by
        rw [EuclideanSpace.inner_single_right]
        simp
      _ = fderiv ℝ ψ z.2.p (EuclideanSpace.single i 1) := inner_gradient_left
  rw [hcoord, fderiv_of_notMem_tsupport ℝ hnot]
  simp

private theorem krLemSmoothEuclideanNormLeSum {d : ℕ} (v : GKEK.Pos d) :
    ‖v‖ ≤ ∑ i : Fin d, ‖v i‖ := by
  let a : Fin d → ℝ := fun i => ‖v i‖
  let s : ℝ := ∑ i : Fin d, a i
  have ha (i : Fin d) : 0 ≤ a i := norm_nonneg _
  have hs : 0 ≤ s := Finset.sum_nonneg fun i hi => ha i
  have hsq : ∑ i : Fin d, a i ^ 2 ≤ s ^ 2 := by
    calc
      ∑ i : Fin d, a i ^ 2 ≤ ∑ i : Fin d, a i * s := by
        apply Finset.sum_le_sum
        intro i hi
        rw [pow_two]
        apply mul_le_mul_of_nonneg_left _ (ha i)
        exact Finset.single_le_sum (fun j hj => ha j) (Finset.mem_univ i)
      _ = s ^ 2 := by
        simp only [s, ← Finset.sum_mul]
        ring
  calc
    ‖v‖ = Real.sqrt (∑ i : Fin d, ‖v i‖ ^ 2) := PiLp.norm_eq_of_L2 v
    _ ≤ s := (Real.sqrt_le_iff).2 ⟨hs, by simpa [a] using hsq⟩
    _ = ∑ i : Fin d, ‖v i‖ := by simp [s, a]

private theorem krLemSmoothVectorApproximateIdentityL2 {d : ℕ}
    (U U' : Set (ℝ × GKEK.Phase d)) (hU : IsOpen U) (hU' : IsOpen U')
    (hcompact : IsCompact (closure U')) (hclosure : closure U' ⊆ U)
    (C : Set (ℝ × GKEK.Phase d)) (hCU : C ⊆ U)
    (h : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hLoc : GKEK.LocallyMemLpOn volume U h)
    (hCutInt : Integrable (C.indicator h) volume)
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρsmooth : ContDiff ℝ ∞ ρ)
    (hρcompact : HasCompactSupport ρ) (hρnonneg : ∀ z, 0 ≤ ρ z)
    (hρmass : ∫ z, ρ z ∂volume = 1)
    (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hsmall : ∀ ε (hε : 0 < ε), ε < δ₀ →
      ∀ a ∈ tsupport (fun z => Real.rpow ε (-(4 * (d : ℝ) + 2)) *
        ρ (GKEK.kineticDilation ε⁻¹ (by positivity) z)),
      ∀ z ∈ closure U',
        GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z ∈ C) :
    Filter.Tendsto
      (fun ε : ℝ => if hε : 0 < ε then
        eLpNorm (fun z =>
          (∫ a, (Real.rpow ε (-(4 * (d : ℝ) + 2)) *
            ρ (GKEK.kineticDilation ε⁻¹ (by positivity) a)) •
            h (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) ∂volume) - h z)
          2 (volume.restrict U') else 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  classical
  let κ (ε : ℝ) (hε : 0 < ε) : ℝ × GKEK.Phase d → ℝ := fun a =>
    Real.rpow ε (-(4 * (d : ℝ) + 2)) *
      ρ (GKEK.kineticDilation ε⁻¹ (by positivity) a)
  let V (ε : ℝ) (hε : 0 < ε) (z : ℝ × GKEK.Phase d) : GKEK.Pos d :=
    ∫ a, κ ε hε a • h (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) ∂volume
  have hsmallEventually : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), ε < δ₀ := by
    exact Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Iio_mem_nhds hδ₀)
  have hcut (i : Fin d) := approximateIdentityL2 U U' hU hU' hcompact hclosure
    (fun z => h z i) (fun K hK hKU => (hLoc K hK hKU).eval_piLp i)
    ρ hρsmooth hρcompact hρnonneg hρmass
  have hcoordEq (ε : ℝ) (hε : 0 < ε) (hε₀ : ε < δ₀)
      (z : ℝ × GKEK.Phase d) (hz : z ∈ U') (i : Fin d) :
      (V ε hε z) i = ∫ a,
        (if GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z ∈ U then
          h (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) i else 0) * κ ε hε a
          ∂volume := by
    have hρeSmooth : ContDiff ℝ ∞ (κ ε hε) :=
      krLemSmoothScaledKernelContDiff ε hε ρ hρsmooth
    have hρeCompact : HasCompactSupport (κ ε hε) :=
      krLemSmoothScaledKernelHasCompactSupport ρ hρcompact ε hε
    have hρeBound : ∃ M : ℝ, 0 ≤ M ∧ ∀ a, ‖κ ε hε a‖ ≤ M := by
      obtain ⟨M, hM⟩ := hρeCompact.bddAbove_image
        hρeSmooth.continuous.norm.continuousOn
      refine ⟨max M 0, le_max_right .., ?_⟩
      intro a
      by_cases ha : a ∈ tsupport (κ ε hε)
      · exact (hM ⟨a, ha, rfl⟩).trans (le_max_left ..)
      · have ha0 : κ ε hε a = 0 := by
          by_contra hn
          exact ha (subset_closure (Function.mem_support.mpr hn))
        simp [ha0]
    have hInt : Integrable (fun a => κ ε hε a •
        h (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)) volume := by
      exact krLemSmoothConvolutionIntegrable U C hCU h h (κ ε hε)
        hρeSmooth.continuous hρeBound z
        (fun a ha => hsmall ε hε hε₀ a ha z (subset_closure hz))
        (fun _ _ => rfl) hCutInt
    let proj : GKEK.Pos d →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
    have hproj (v : GKEK.Pos d) : proj v = v i := by simp [proj]
    calc
      (V ε hε z) i = proj (V ε hε z) := (hproj _).symm
      _ = ∫ a, proj (κ ε hε a •
          h (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)) ∂volume :=
        (proj.integral_comp_comm hInt).symm
      _ = _ := by
        apply integral_congr_ae
        apply ae_of_all
        intro a
        by_cases ha0 : κ ε hε a = 0
        · simp [ha0]
        · have ha : a ∈ tsupport (κ ε hε) :=
            subset_closure (Function.mem_support.mpr ha0)
          have haC := hsmall ε hε hε₀ a ha z (subset_closure hz)
          have haU := hCU haC
          simp [proj, haU, smul_eq_mul, mul_comm]
  have hcoordLim (i : Fin d) : Filter.Tendsto
      (fun ε : ℝ => if hε : 0 < ε then
        eLpNorm (fun z => (V ε hε z) i - h z i) 2 (volume.restrict U') else 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    apply (hcut i).congr'
    filter_upwards [hsmallEventually, self_mem_nhdsWithin] with ε hε₀ hεmem
    have hε : 0 < ε := hεmem
    rw [dite_eq_left hε, dite_eq_left hε]
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hU'.measurableSet] with z hz
    rw [hcoordEq ε hε hε₀ z hz i]
  have hcoordSmall (i : Fin d) : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      (if hε : 0 < ε then
        eLpNorm (fun z => (V ε hε z) i - h z i) 2 (volume.restrict U') else 0) < 1 :=
    (hcoordLim i).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
  have hcoordSmallAll : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), ∀ i : Fin d,
      (if hε : 0 < ε then
        eLpNorm (fun z => (V ε hε z) i - h z i) 2 (volume.restrict U') else 0) < 1 := by
    rw [eventually_all]
    exact hcoordSmall
  have hcoordMem : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), ∀ hε : 0 < ε, ∀ i : Fin d,
      MemLp (fun z => (V ε hε z) i - h z i) 2 (volume.restrict U') := by
    filter_upwards [hcoordSmallAll] with ε hbound
    intro hε i
    rw [memLp_iff]
    have hlt : eLpNorm (fun z => (V ε hε z) i - h z i)
        2 (volume.restrict U') < 1 := by simpa [hε] using hbound i
    exact hlt.trans (by norm_num)
  have hvecMem : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), ∀ hε : 0 < ε,
      MemLp (fun z => V ε hε z - h z) 2 (volume.restrict U') := by
    filter_upwards [hcoordMem] with ε hcoord hε
    apply MemLp.of_eval_piLp
    intro i
    simpa using hcoord hε i
  have hsumLim : Filter.Tendsto
      (fun ε : ℝ => ∑ i : Fin d, (if hε : 0 < ε then
        eLpNorm (fun z => (V ε hε z) i - h z i) 2 (volume.restrict U') else 0))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i hi => hcoordLim i)
  have hnormLe : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      (if hε : 0 < ε then
        eLpNorm (fun z => V ε hε z - h z) 2 (volume.restrict U') else 0) ≤
      ∑ i : Fin d, (if hε : 0 < ε then
        eLpNorm (fun z => (V ε hε z) i - h z i) 2 (volume.restrict U') else 0) := by
    filter_upwards [hvecMem, self_mem_nhdsWithin] with ε hmem hεmem
    have hε : 0 < ε := hεmem
    have hmem := hmem hε
    rw [dite_eq_left hε]
    simp only [dite_eq_left hε]
    calc
      eLpNorm (fun z => V ε hε z - h z) 2 (volume.restrict U') ≤
          eLpNorm (fun z => ∑ i : Fin d, ‖(V ε hε z - h z) i‖)
            2 (volume.restrict U') := by
        apply eLpNorm_mono_ae_real hmem.aestronglyMeasurable
        filter_upwards [] with z
        exact krLemSmoothEuclideanNormLeSum (V ε hε z - h z)
      _ ≤ ∑ i : Fin d, eLpNorm
          (fun z => ‖(V ε hε z - h z) i‖) 2 (volume.restrict U') := by
        have hsumFun : (fun z => ∑ i : Fin d, ‖(V ε hε z - h z) i‖) =
            ∑ i : Fin d, (fun z => ‖(V ε hε z - h z) i‖) := by
          funext z
          simp
        rw [hsumFun]
        simpa using (eLpNorm_sum_le (p := 2) (s := Finset.univ)
          (f := fun i z => ‖(V ε hε z - h z) i‖)
          (by norm_num : (1 : ℝ≥0∞) ≤ 2))
      _ = ∑ i : Fin d, eLpNorm
          (fun z => (V ε hε z) i - h z i) 2 (volume.restrict U') := by
        apply Finset.sum_congr rfl
        intro i hi
        simpa only [PiLp.sub_apply] using eLpNorm_norm
          (fun z => (V ε hε z - h z) i)
          ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp_aestronglyMeasurable
            hmem.aestronglyMeasurable)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hsumLim (.of_forall fun _ => zero_le) ?_
  filter_upwards [hnormLe] with ε hε
  exact hε

set_option linter.style.longLine false in
open Classical in
/-- The defect measure and group smoothing lemma: constructs the positive defect and its smooth
group mollifications, identifies the mollified momentum gradient, and records the local strong `L²`
limits. -/
theorem groupSmoothingLemma {d : ℕ} (U : Set (ℝ × GKEK.Phase d)) (hU : IsOpen U) (lam Λ : ℝ) (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d) (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ) (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S) (hfH : f ∈ GKEK.HSpace U) (hf : GKEK.IsWeakSubsolution U A B S f) (ρ : ℝ × GKEK.Phase d → ℝ) (hρsmooth : ContDiff ℝ ∞ ρ) (hρcompact : HasCompactSupport ρ) (hρnonneg : ∀ z, 0 ≤ ρ z) (hρmass : ∫ z, ρ z ∂volume = 1) : ∃ g : ℝ × GKEK.Phase d → GKEK.Pos d, ∃ m : Measure {z : ℝ × GKEK.Phase d // z ∈ U}, GKEK.WeakSubsolutionWithGradient U A B S f g ∧ Measure.Regular m ∧ IsFiniteMeasureOnCompacts m ∧ (∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ U → -∫ z in U, f z * GKEK.kineticTransport φ z ∂volume = -∫ z in U, inner ℝ (A z (g z)) (GKEK.gradP φ z) ∂volume + ∫ z in U, (inner ℝ (B z) (g z) + S z) * φ z ∂volume - ∫ z : {z : ℝ × GKEK.Phase d // z ∈ U}, φ z.1 ∂m) ∧ ∀ (U' : Set (ℝ × GKEK.Phase d)), IsOpen U' → IsCompact (closure U') → closure U' ⊆ U → ∃ δ₀ : ℝ, 0 < δ₀ ∧ let f₀ : ℝ × GKEK.Phase d → ℝ := fun z => if z ∈ U then f z else 0; let F₀ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => if z ∈ U then A z (g z) else 0; let G₀ : ℝ × GKEK.Phase d → ℝ := fun z => if z ∈ U then inner ℝ (B z) (g z) + S z else 0; ∀ δ : ℝ, (hδ : 0 < δ) → δ < δ₀ → let ρδ : ℝ × GKEK.Phase d → ℝ := fun z => Real.rpow δ (-(4 * (d : ℝ) + 2)) * ρ (GKEK.kineticDilation δ⁻¹ (by positivity) z); let fδ : ℝ × GKEK.Phase d → ℝ := fun z => ∫ z', f₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρδ z' ∂volume; let Fδ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => ∫ z', ρδ z' • F₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂volume; let Gδ : ℝ × GKEK.Phase d → ℝ := fun z => ∫ z', G₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρδ z' ∂volume; let mδ : ℝ × GKEK.Phase d → ℝ := fun z => ∫ w : {w : ℝ × GKEK.Phase d // w ∈ U}, ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w.1)) ∂m; let divFδ : ℝ × GKEK.Phase d → ℝ := fun z => ∑ i : Fin d, fderiv ℝ (fun p : GKEK.Pos d => Fδ (z.1, GKEK.Phase.mk z.2.q p) i) z.2.p (EuclideanSpace.single i 1) ; (∀ z ∈ U', Integrable (fun z' => f₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρδ z') volume ∧ Integrable (fun z' => ρδ z' • F₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) volume ∧ Integrable (fun z' => G₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρδ z') volume ∧ Integrable (fun w : {w : ℝ × GKEK.Phase d // w ∈ U} => ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w.1))) m) ∧ ContDiffOn ℝ ∞ fδ U' ∧ ContDiffOn ℝ ∞ Fδ U' ∧ ContDiffOn ℝ ∞ Gδ U' ∧ ContDiffOn ℝ ∞ mδ U' ∧ (∀ z ∈ U', 0 ≤ mδ z) ∧ (∀ z ∈ U', GKEK.gradP fδ z = ∫ z', ρδ z' • g (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂volume) ∧ (∀ z ∈ U', GKEK.kineticTransport fδ z = divFδ z + Gδ z - mδ z) ∧ Filter.Tendsto (fun δ : ℝ => (if hδ : 0 < δ then (eLpNorm (fun z => (∫ z', f₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * (Real.rpow δ (-(4 * (d : ℝ) + 2)) * ρ (GKEK.kineticDilation δ⁻¹ (by positivity) z')) ∂volume - f z)) 2 (volume.restrict U')) else 0)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧ Filter.Tendsto (fun δ : ℝ => (if hδ : 0 < δ then (eLpNorm (fun z => (∫ z', (Real.rpow δ (-(4 * (d : ℝ) + 2)) * ρ (GKEK.kineticDilation δ⁻¹ (by positivity) z')) • g (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂volume - g z)) 2 (volume.restrict U')) else 0)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧ Filter.Tendsto (fun δ : ℝ => (if hδ : 0 < δ then (eLpNorm (fun z => (∫ z', (Real.rpow δ (-(4 * (d : ℝ) + 2)) * ρ (GKEK.kineticDilation δ⁻¹ (by positivity) z')) • A (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) (g (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) ∂volume) - F₀ z) 2 (volume.restrict U')) else 0)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧ Filter.Tendsto (fun δ : ℝ => (if hδ : 0 < δ then (eLpNorm (fun z => (∫ z', G₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * (Real.rpow δ (-(4 * (d : ℝ) + 2)) * ρ (GKEK.kineticDilation δ⁻¹ (by positivity) z')) ∂volume) - G₀ z) 2 (volume.restrict U')) else 0)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧ ((∀ᵐ z ∂volume.restrict U, 0 ≤ f z) → ∀ z ∈ U', 0 ≤ fδ z) := by
  classical
  obtain ⟨g, m, hweak, hmregular, hmfinite, hequation, hsubdomains⟩ :=
    GKEK.Internal.Regularity.mollifiedDefectEquation_allSubdomains
      U hU lam Λ A B S f hcoef hfH hf ρ hρsmooth hρcompact hρnonneg hρmass
  refine ⟨g, m, hweak, hmregular, hmfinite, hequation, ?_⟩
  intro U' hU' hcompact hclosure
  obtain ⟨δsmooth, hδsmooth, hsmall⟩ :=
    hsubdomains U' hU' hcompact hclosure
  let K : Set (ℝ × GKEK.Phase d) := closure U'
  obtain ⟨η₁, hη₁, hη₁U⟩ :=
    hcompact.exists_cthickening_subset_open hU hclosure
  obtain ⟨η₂, hη₂, hη₂compact⟩ := hcompact.exists_isCompact_cthickening
  let η : ℝ := min η₁ η₂
  have hη : 0 < η := lt_min hη₁ hη₂
  let C : Set (ℝ × GKEK.Phase d) := Metric.cthickening η K
  have hCU : C ⊆ U := by
    exact (Metric.cthickening_mono (min_le_left η₁ η₂) K).trans hη₁U
  have hCcompact : IsCompact C := by
    exact hη₂compact.of_isClosed_subset Metric.isClosed_cthickening
      (Metric.cthickening_mono (min_le_right η₁ η₂) K)
  have hKcompact : IsCompact K := by simpa [K] using hcompact
  obtain ⟨δinside, hδinside, hsmallInside⟩ :=
    krLemSmoothSmallKernelInside K hKcompact ρ hρcompact η hη
  let δ₀ : ℝ := min δsmooth δinside
  have hδ₀ : 0 < δ₀ := lt_min hδsmooth hδinside
  refine ⟨δ₀, hδ₀, ?_⟩
  dsimp only
  intro δ hδ hδlt
  have hδsmooth' : δ < δsmooth := lt_of_lt_of_le hδlt (min_le_left ..)
  have hδinside' : δ < δinside := lt_of_lt_of_le hδlt (min_le_right ..)
  have hsmoothData := hsmall δ hδ hδsmooth'
  rcases hsmoothData with ⟨hfSmooth, hFSmooth, hGSmooth, hmSmooth, hEquation⟩
  let ρδ : ℝ × GKEK.Phase d → ℝ := fun z =>
    Real.rpow δ (-(4 * (d : ℝ) + 2)) *
      ρ (GKEK.kineticDilation δ⁻¹ (by positivity) z)
  let f₀ : ℝ × GKEK.Phase d → ℝ := fun z => if z ∈ U then f z else 0
  let F₀ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    if z ∈ U then A z (g z) else 0
  let G₀ : ℝ × GKEK.Phase d → ℝ := fun z =>
    if z ∈ U then inner ℝ (B z) (g z) + S z else 0
  let fδ : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∫ z', f₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρδ z' ∂volume
  let Fδ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    ∫ z', ρδ z' • F₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂volume
  let Gδ : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∫ z', G₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρδ z' ∂volume
  let mδ : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∫ w : {w : ℝ × GKEK.Phase d // w ∈ U},
      ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w.1)) ∂m
  have hρδsmooth : ContDiff ℝ ∞ ρδ :=
    krLemSmoothScaledKernelContDiff δ hδ ρ hρsmooth
  have hρδcompact : HasCompactSupport ρδ :=
    krLemSmoothScaledKernelHasCompactSupport ρ hρcompact δ hδ
  have hkernelBound : ∃ M : ℝ, 0 ≤ M ∧ ∀ a, ‖ρδ a‖ ≤ M := by
    obtain ⟨M, hM⟩ := hρδcompact.bddAbove_image
      hρδsmooth.continuous.norm.continuousOn
    refine ⟨max M 0, le_max_right .., ?_⟩
    intro a
    by_cases ha : a ∈ tsupport ρδ
    · exact (hM ⟨a, ha, rfl⟩).trans (le_max_left ..)
    · have ha0 : ρδ a = 0 := by
        by_contra hn
        exact ha (subset_closure (Function.mem_support.mpr hn))
      simp [ha0]
  have hsmallδ : ∀ a ∈ tsupport ρδ, ∀ z ∈ K,
      GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z ∈ C := by
    intro a ha z hz
    simpa [C] using hsmallInside δ hδ hδinside' a ha z hz
  have hsmallLimit : ∀ ε (hε : 0 < ε), ε < δinside →
      ∀ a ∈ tsupport (fun z => Real.rpow ε (-(4 * (d : ℝ) + 2)) *
        ρ (GKEK.kineticDilation ε⁻¹ (by positivity) z)),
      ∀ z ∈ K, GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z ∈ C := by
    intro ε hε hεlt a ha z hz
    simpa [C] using hsmallInside ε hε hεlt a ha z hz
  have hf₀agree : ∀ z, z ∈ U → f₀ z = f z := by
    intro z hz
    simp [f₀, hz]
  have hF₀agree : ∀ z, z ∈ U → F₀ z = A z (g z) := by
    intro z hz
    simp [F₀, hz]
  have hG₀agree : ∀ z, z ∈ U → G₀ z = inner ℝ (B z) (g z) + S z := by
    intro z hz
    simp [G₀, hz]
  have hgrad := hweak.1
  have hfLocal : GKEK.LocallyMemLpOn volume U f := hgrad.2.2.1
  have hgLocal : GKEK.LocallyMemLpOn volume U g := hgrad.2.2.2.1
  have hFLocal := krLemSmoothFluxLocallyMemLp U lam Λ A B S hcoef g hgLocal
  have hGLocal := krLemSmoothLowerLocallyMemLp U lam Λ A B S hcoef g hgLocal
  have hfCutInt := krLemSmoothIndicatorIntegrable U f
    (krLemSmoothLocallyMemLpToIntegrableOn U hU f hfLocal) C hCcompact hCU
  have hFCutInt := krLemSmoothIndicatorIntegrable U (fun z => A z (g z))
    (krLemSmoothLocallyMemLpToIntegrableOn U hU (fun z => A z (g z)) hFLocal)
    C hCcompact hCU
  have hGCutInt := krLemSmoothIndicatorIntegrable U
    (fun z => inner ℝ (B z) (g z) + S z)
    (krLemSmoothLocallyMemLpToIntegrableOn U hU
      (fun z => inner ℝ (B z) (g z) + S z) hGLocal) C hCcompact hCU
  have hintegrable1 : ∀ z ∈ U', Integrable
      (fun z' => f₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρδ z') volume := by
    intro z hz
    have h := krLemSmoothConvolutionIntegrable U C hCU f f₀ ρδ
      hρδsmooth.continuous hkernelBound z
      (fun a ha => hsmallδ a ha z (subset_closure hz)) hf₀agree hfCutInt
    simpa [smul_eq_mul, mul_comm] using h
  have hintegrable2 : ∀ z ∈ U', Integrable
      (fun z' => ρδ z' • F₀
        (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) volume := by
    intro z hz
    exact krLemSmoothConvolutionIntegrable U C hCU (fun w => A w (g w)) F₀ ρδ
      hρδsmooth.continuous hkernelBound z
      (fun a ha => hsmallδ a ha z (subset_closure hz)) hF₀agree hFCutInt
  have hintegrable3 : ∀ z ∈ U', Integrable
      (fun z' => G₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρδ z') volume := by
    intro z hz
    have h := krLemSmoothConvolutionIntegrable U C hCU
      (fun w => inner ℝ (B w) (g w) + S w) G₀ ρδ
      hρδsmooth.continuous hkernelBound z
      (fun a ha => hsmallδ a ha z (subset_closure hz)) hG₀agree hGCutInt
    simpa [smul_eq_mul, mul_comm] using h
  have hintegrable4 : ∀ z ∈ U', Integrable
      (fun w : {w : ℝ × GKEK.Phase d // w ∈ U} =>
        ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w.1))) m := by
    intro z hz
    exact krLemSmoothMeasureConvolutionIntegrable U C hCU hCcompact m hmfinite
      ρδ hρδsmooth.continuous z
      (fun a ha => hsmallδ a ha z (subset_closure hz))
  have hρδnonneg (a : ℝ × GKEK.Phase d) : 0 ≤ ρδ a := by
    dsimp [ρδ]
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt hδ) _)
      (hρnonneg (GKEK.kineticDilation δ⁻¹ (by positivity) a))
  have hmNonneg : ∀ z ∈ U', 0 ≤ mδ z := by
    intro z hz
    apply integral_nonneg_of_ae
    exact Filter.Eventually.of_forall fun w => hρδnonneg _
  have hfNonneg : (∀ᵐ z ∂volume.restrict U, 0 ≤ f z) →
      ∀ z ∈ U', 0 ≤ fδ z := by
    intro hpos z hz
    have hposGlobal : ∀ᵐ w ∂volume, 0 ≤ f₀ w := by
      have hposOn : ∀ᵐ w ∂volume, w ∈ U → 0 ≤ f w :=
        (ae_restrict_iff' hU.measurableSet).1 hpos
      filter_upwards [hposOn] with w hw
      by_cases hwU : w ∈ U
      · simpa [f₀, hwU] using hw hwU
      · simp [f₀, hwU]
    let T : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Phase d) := fun a =>
      GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z
    have hmp := krLemSmoothInvMulMeasurePreserving z
    have hposT : 0 ≤ᵐ[volume] fun a => f₀ (T a) := by
      exact hmp.quasiMeasurePreserving.ae hposGlobal
    apply integral_nonneg_of_ae
    filter_upwards [hposT] with a ha
    exact mul_nonneg ha (hρδnonneg a)
  have hlimf := approximateIdentityL2 U U' hU hU' hcompact hclosure
    f hfLocal ρ hρsmooth hρcompact hρnonneg hρmass
  have hlimG := approximateIdentityL2 U U' hU hU' hcompact hclosure
    (fun z => inner ℝ (B z) (g z) + S z) hGLocal
    ρ hρsmooth hρcompact hρnonneg hρmass
  have hlimG' : Filter.Tendsto
      (fun ε : ℝ => if hε : 0 < ε then
        eLpNorm (fun z =>
          (∫ z', G₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) *
            (Real.rpow ε (-(4 * (d : ℝ) + 2)) *
              ρ (GKEK.kineticDilation ε⁻¹ (by positivity) z')) ∂volume) - G₀ z)
          2 (volume.restrict U') else 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    apply hlimG.congr'
    filter_upwards with ε
    by_cases hε : 0 < ε
    · rw [dite_eq_left hε, dite_eq_left hε]
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem hU'.measurableSet] with z hz
      have hzU : z ∈ U := hclosure (subset_closure hz)
      simp [G₀, hzU]
    · simp [hε]
  have hgcCutInt := krLemSmoothIndicatorIntegrable U g
    (krLemSmoothLocallyMemLpToIntegrableOn U hU g hgLocal) C hCcompact hCU
  have hgcCutCompact := krLemSmoothIndicatorHasCompactSupport C hCcompact g
  have hfChange := krLemSmoothMollifyScalarChange U K C hCU f f₀ ρδ
    hρδsmooth hf₀agree hsmallδ hfCutInt
  have hgradIdentity : ∀ z ∈ U',
      GKEK.gradP fδ z =
        ∫ z', ρδ z' • g (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)
          ∂volume := by
    intro z hz
    ext i
    let fc : ℝ × GKEK.Phase d → ℝ := C.indicator f
    let gc : ℝ × GKEK.Phase d → GKEK.Pos d := C.indicator g
    let I : ℝ × GKEK.Phase d → ℝ := fun x =>
      ∫ w, fc w * krLemSmoothKernel ρδ x w ∂volume
    let φ : ℝ × GKEK.Phase d → ℝ := fun w => krLemSmoothKernel ρδ z w
    have hzK : z ∈ K := subset_closure hz
    have hIeq : fδ z = I z := by
      simpa [fδ, I, fc, krLemSmoothKernel] using hfChange z hzK
    have hφsmooth : ContDiff ℝ ∞ φ := by
      exact (krLemSmoothKernelJointContDiff ρδ hρδsmooth).comp
        (contDiff_const.prodMk contDiff_id)
    have hφcompact : HasCompactSupport φ :=
      krLemSmoothKernelHasCompactSupport ρδ hρδcompact z
    have hφsupportC : tsupport φ ⊆ C := by
      apply closure_minimal ?_ hCcompact.isClosed
      intro w hw
      have hne : ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ≠ 0 := by
        simpa [φ, krLemSmoothKernel] using Function.mem_support.mp hw
      have ha : GKEK.kolmogorovMul z (GKEK.kolmogorovInv w) ∈ tsupport ρδ :=
        subset_closure (Function.mem_support.mpr hne)
      have hc := hsmallδ _ ha z hzK
      rw [krLemSmoothMulInvMul z w] at hc
      exact hc
    have hφsupport : tsupport φ ⊆ U := hφsupportC.trans hCU
    have hφtest : GKEK.IsSmoothCompactTimePhaseTest φ :=
      ⟨hφsmooth, hφcompact⟩
    have hgradPartial (x : ℝ × GKEK.Phase d) :
        GKEK.gradP φ x i = GKEK.spacetimeMomentumPartial φ i x := by
      change gradient (fun p => φ (x.1, GKEK.Phase.mk x.2.q p)) x.2.p i =
        fderiv ℝ (fun p => φ (x.1, GKEK.Phase.mk x.2.q p)) x.2.p
          (EuclideanSpace.single i 1)
      rw [← inner_gradient_left]
      rw [EuclideanSpace.inner_single_right]
      simp
    have hweakTest := hgrad.2.2.2.2 φ hφtest hφsupport i
    have hweakEq :
        ∫ w in U, f w * GKEK.gradP φ w i ∂volume =
          -∫ w in U, g w i * φ w ∂volume := by
      calc
        _ = ∫ w in U, f w * GKEK.spacetimeMomentumPartial φ i w ∂volume := by
          apply setIntegral_congr_fun hU.measurableSet
          intro w hw
          exact congrArg (fun q : ℝ => f w * q) (hgradPartial w)
        _ = _ := hweakTest
    have hgradZero : ∀ w, w ∉ C → GKEK.gradP φ w = 0 := by
      intro w hw
      apply krLemSmoothGradPZero φ w
      intro hs
      exact hw (hφsupportC hs)
    have hφZero : ∀ w, w ∉ C → φ w = 0 := by
      intro w hw
      exact image_eq_zero_of_notMem_tsupport (fun hs => hw (hφsupportC hs))
    have hleftSet :
        ∫ w in U, f w * GKEK.gradP φ w i ∂volume =
          ∫ w, fc w * GKEK.gradP φ w i ∂volume := by
      calc
        _ = ∫ w, f w * GKEK.gradP φ w i ∂volume :=
          setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (by
            intro w hw
            have hwC : w ∉ C := fun hc => hw (hCU hc)
            simp [hgradZero w hwC])
        _ = _ := by
          apply integral_congr_ae
          filter_upwards with w
          by_cases hw : w ∈ C
          · simp [fc, hw]
          · simp [fc, hw, hgradZero w hw]
    have hrightSet :
        ∫ w in U, g w i * φ w ∂volume =
          ∫ w, gc w i * φ w ∂volume := by
      calc
        _ = ∫ w, g w i * φ w ∂volume :=
          setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (by
            intro w hw
            have hwC : w ∉ C := fun hc => hw (hCU hc)
            simp [hφZero w hwC])
        _ = _ := by
          apply integral_congr_ae
          filter_upwards with w
          by_cases hw : w ∈ C
          · simp [gc, hw]
          · simp [gc, hw, hφZero w hw]
    let k : GKEK.Pos d → (ℝ × GKEK.Phase d) → ℝ := fun p w =>
      krLemSmoothKernel ρδ (z.1, GKEK.Phase.mk z.2.q p) w
    have hk : ContDiff ℝ 1 (Function.uncurry k) := by
      have hjoint := (krLemSmoothKernelJointContDiff ρδ hρδsmooth).of_le
        (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
      have hphase : ContDiff ℝ 1
          (fun p : GKEK.Pos d × (ℝ × GKEK.Phase d) =>
            GKEK.Phase.mk z.2.q p.1) := by
        have hmk : ContDiff ℝ 1
            (fun pq : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk pq.1 pq.2) :=
          krLemSmoothPhaseMkContDiff.of_le
            (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
        exact hmk.comp ((contDiff_const.prodMk contDiff_id).comp contDiff_fst)
      have hfirst : ContDiff ℝ 1
          (fun p : GKEK.Pos d × (ℝ × GKEK.Phase d) =>
            (z.1, GKEK.Phase.mk z.2.q p.1)) := contDiff_const.prodMk hphase
      exact hjoint.comp (hfirst.prodMk contDiff_snd)
    obtain ⟨M, hM0, hM⟩ := hkernelBound
    have hfunc (p : GKEK.Pos d) : Integrable (fun w => fc w * k p w) := by
      have hkcont : Continuous (k p) := hk.continuous.comp
        (continuous_const.prodMk continuous_id)
      have hbound : ∀ w, ‖k p w‖ ≤ M := by
        intro w
        exact hM (GKEK.kolmogorovMul
          (z.1, GKEK.Phase.mk z.2.q p) (GKEK.kolmogorovInv w))
      have hsmul := hfCutInt.bdd_smul M hkcont.aestronglyMeasurable
        (Filter.Eventually.of_forall hbound)
      have hEq : (fun w => k p w * C.indicator f w) =ᵐ[volume]
          fun w => fc w * k p w := by
        filter_upwards [] with w
        simp [fc, mul_comm]
      have hsmul' : Integrable (fun w => k p w * C.indicator f w) volume := by
        change Integrable (k p • C.indicator f) volume
        exact hsmul
      exact (integrable_congr hEq).mp hsmul'
    have hderivData := krLemSmoothWeightedIntegralHasFDerivAt
      fc hfCutInt (krLemSmoothIndicatorHasCompactSupport C hCcompact f)
      k hk hfunc z.2.p
    have hIderiv : HasFDerivAt
        (fun p : GKEK.Pos d => I (z.1, GKEK.Phase.mk z.2.q p))
        (∫ w, fc w • fderiv ℝ (fun p => k p w) z.2.p ∂volume) z.2.p := by
      simpa [I, k] using hderivData.2
    have hmap : Continuous (fun p : GKEK.Pos d =>
        (z.1, GKEK.Phase.mk z.2.q p)) :=
      continuous_const.prodMk
        ((krLemSmoothPhaseMkContDiff.continuous.comp
          (continuous_const.prodMk continuous_id)))
    have hpoint : (z.1, GKEK.Phase.mk z.2.q z.2.p) = z := by
      apply Prod.ext
      · rfl
      · exact krLemSmoothPhaseMkEta z.2
    have hnear : ∀ᶠ p in 𝓝 z.2.p,
        (z.1, GKEK.Phase.mk z.2.q p) ∈ U' :=
      hmap.continuousAt.eventually (by simpa [hpoint] using hU'.mem_nhds hz)
    have hsliceEq :
        (fun p : GKEK.Pos d => fδ (z.1, GKEK.Phase.mk z.2.q p)) =ᶠ[𝓝 z.2.p]
          fun p => I (z.1, GKEK.Phase.mk z.2.q p) := by
      filter_upwards [hnear] with p hp
      have heq := hfChange (z.1, GKEK.Phase.mk z.2.q p) (subset_closure hp)
      simpa [fδ, I, fc, krLemSmoothKernel] using heq
    have hderivF := hIderiv.congr_of_eventuallyEq hsliceEq
    have hgradCoord : GKEK.gradP fδ z i =
        fderiv ℝ (fun p : GKEK.Pos d => fδ (z.1, GKEK.Phase.mk z.2.q p))
          z.2.p (EuclideanSpace.single i 1) := by
      change gradient (fun p => fδ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p i = _
      rw [← inner_gradient_left]
      rw [EuclideanSpace.inner_single_right]
      simp
    have hgradKernel (w : ℝ × GKEK.Phase d) :
        fderiv ℝ (fun p : GKEK.Pos d => k p w) z.2.p
            (EuclideanSpace.single i 1) =
          -GKEK.gradP φ w i := by
      have hcoord :
          fderiv ℝ (fun p : GKEK.Pos d => k p w) z.2.p
              (EuclideanSpace.single i 1) =
            GKEK.gradP (fun x => krLemSmoothKernel ρδ x w) z i := by
        change fderiv ℝ (fun p =>
          krLemSmoothKernel ρδ (z.1, GKEK.Phase.mk z.2.q p) w) z.2.p
            (EuclideanSpace.single i 1) =
          gradient (fun p =>
            krLemSmoothKernel ρδ (z.1, GKEK.Phase.mk z.2.q p) w) z.2.p i
        rw [← inner_gradient_left]
        rw [EuclideanSpace.inner_single_right]
        simp
      calc
        _ = GKEK.gradP (fun x => krLemSmoothKernel ρδ x w) z i := hcoord
        _ = -GKEK.gradP (fun y => krLemSmoothKernel ρδ z y) w i := by
          exact congrArg (fun v : GKEK.Pos d => v i)
            (krLemSmoothKernelMomentumIdentity ρδ hρδsmooth z w)
        _ = -GKEK.gradP φ w i := by rfl
    have hcoordDerivative :
        fderiv ℝ (fun p : GKEK.Pos d => I (z.1, GKEK.Phase.mk z.2.q p))
            z.2.p (EuclideanSpace.single i 1) =
          -∫ w, fc w * GKEK.gradP φ w i ∂volume := by
      calc
        _ = (∫ w, fc w • fderiv ℝ (fun p => k p w) z.2.p ∂volume)
              (EuclideanSpace.single i 1) := by rw [hIderiv.fderiv]
        _ = ∫ w, (fc w • fderiv ℝ (fun p => k p w) z.2.p)
              (EuclideanSpace.single i 1) ∂volume :=
            ContinuousLinearMap.integral_apply hderivData.1 (EuclideanSpace.single i 1)
        _ = ∫ w, fc w *
              fderiv ℝ (fun p => k p w) z.2.p (EuclideanSpace.single i 1) ∂volume := by
            apply integral_congr_ae
            filter_upwards with w
            simp [smul_eq_mul]
        _ = ∫ w, fc w * (-GKEK.gradP φ w i) ∂volume := by
            apply integral_congr_ae
            filter_upwards with w
            rw [hgradKernel]
        _ = -∫ w, fc w * GKEK.gradP φ w i ∂volume := by
            simp [integral_neg, mul_neg]
    have hkernelGInt : Integrable
        (fun w => ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) • gc w)
        volume := by
      have hkernelCont : Continuous (fun w : ℝ × GKEK.Phase d =>
          ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w))) :=
        hρδsmooth.continuous.comp
          (krLemSmoothGroupMulInvContDiff.continuous.comp
            (continuous_const.prodMk continuous_id))
      have hkernelBound' : ∀ w,
          ‖ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w))‖ ≤ M :=
        fun w => hM (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w))
      exact hgcCutInt.bdd_smul M hkernelCont.aestronglyMeasurable
        (Filter.Eventually.of_forall hkernelBound')
    have hGchange := krLemSmoothMollifyVectorChange U K C hCU g g ρδ
      hρδsmooth (fun _ _ => rfl) hsmallδ hgcCutInt z hzK
    have hleftWeak :
        -∫ w, fc w * GKEK.gradP φ w i ∂volume =
          ∫ w in U, g w i * φ w ∂volume := by
      rw [← hleftSet]
      rw [hweakEq]
      ring
    have hgradPoint : GKEK.gradP fδ z i =
        ∫ w, gc w i * φ w ∂volume := by
      calc
        GKEK.gradP fδ z i =
            fderiv ℝ (fun p : GKEK.Pos d => fδ (z.1, GKEK.Phase.mk z.2.q p))
              z.2.p (EuclideanSpace.single i 1) := hgradCoord
        _ = fderiv ℝ
              (fun p : GKEK.Pos d => I (z.1, GKEK.Phase.mk z.2.q p))
              z.2.p (EuclideanSpace.single i 1) := by
            rw [hderivF.fderiv, hIderiv.fderiv]
        _ = -∫ w, fc w * GKEK.gradP φ w i ∂volume := hcoordDerivative
        _ = ∫ w in U, g w i * φ w ∂volume := hleftWeak
        _ = ∫ w, gc w i * φ w ∂volume := hrightSet
    let hproj : GKEK.Pos d →L[ℝ] ℝ :=
      EuclideanSpace.proj (𝕜 := ℝ) i
    have hproject :
        hproj (∫ w, ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) •
          gc w ∂volume) = ∫ w, gc w i *
            ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂volume := by
      calc
        _ = ∫ w, hproj
            (ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) • gc w) ∂volume :=
          (hproj.integral_comp_comm hkernelGInt).symm
        _ = _ := by
          apply integral_congr_ae
          filter_upwards with w
          simp [hproj, smul_eq_mul, mul_comm]
    have hchangeCoord :
        ∫ w, gc w i * φ w ∂volume =
          (∫ a, ρδ a • g
            (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) ∂volume) i := by
      calc
        _ = ∫ w, ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) * gc w i
              ∂volume := by
            apply integral_congr_ae
            filter_upwards with w
            simp [φ, krLemSmoothKernel, mul_comm]
        _ = ∫ w, gc w i * ρδ
              (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂volume := by
            apply integral_congr_ae
            filter_upwards with w
            ring
        _ = hproj (∫ w, ρδ
              (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) • gc w ∂volume) :=
            hproject.symm
        _ = (∫ a, ρδ a •
              g (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) ∂volume) i := by
            rw [hGchange.symm]
            simp [hproj]
    exact hgradPoint.trans hchangeCoord
  refine ⟨?_, hfSmooth, hFSmooth, hGSmooth, hmSmooth, hmNonneg,
    ?_, hEquation, ?_, ?_, ?_, hlimG', hfNonneg⟩
  · intro z hz
    exact ⟨hintegrable1 z hz, hintegrable2 z hz,
      hintegrable3 z hz, hintegrable4 z hz⟩
  · simpa [fδ, ρδ, f₀] using hgradIdentity
  · simpa [f₀] using hlimf
  · simpa [ρδ] using krLemSmoothVectorApproximateIdentityL2
      U U' hU hU' hcompact hclosure C hCU g hgLocal hgcCutInt
      ρ hρsmooth hρcompact hρnonneg hρmass δinside hδinside hsmallLimit
  · have hlimF := krLemSmoothVectorApproximateIdentityL2
      U U' hU hU' hcompact hclosure C hCU (fun w => A w (g w)) hFLocal hFCutInt
      ρ hρsmooth hρcompact hρnonneg hρmass δinside hδinside hsmallLimit
    apply hlimF.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hεmem
    have hε : 0 < ε := hεmem
    rw [dite_eq_left hε, dite_eq_left hε]
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hU'.measurableSet] with z hz
    have hzU : z ∈ U := hclosure (subset_closure hz)
    simp [hzU]

end GKEK.Internal.Regularity

end
