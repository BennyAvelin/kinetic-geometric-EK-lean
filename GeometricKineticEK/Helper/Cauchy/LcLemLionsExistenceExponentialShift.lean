/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

/-!
# Exponential shift in Lions' finite-strip equation
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Laplacian

namespace GKEK.Internal.Cauchy

private theorem lionsSlicePContDiff {d : ℕ} (φ : ℝ × GKEK.Phase d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (z : ℝ × GKEK.Phase d) :
    ContDiff ℝ ∞ (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) := by
  have hpair : ContDiff ℝ ∞ (fun p : GKEK.Pos d => (z.2.q, p)) := by fun_prop
  have hphase : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
    change ContDiff ℝ ∞ (fun p : GKEK.Pos d => WithLp.toLp 2 (z.2.q, p))
    exact WithLp.contDiff_toLp.comp hpair
  have hmap : ContDiff ℝ ∞ (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) :=
    contDiff_const.prodMk hphase
  exact hφ.comp hmap

private theorem lionsSliceQContDiff {d : ℕ} (φ : ℝ × GKEK.Phase d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (z : ℝ × GKEK.Phase d) :
    ContDiff ℝ ∞ (fun q : GKEK.Pos d => φ (z.1, GKEK.Phase.mk q z.2.p)) := by
  have hpair : ContDiff ℝ ∞ (fun q : GKEK.Pos d => (q, z.2.p)) := by fun_prop
  have hphase : ContDiff ℝ ∞ (fun q : GKEK.Pos d => GKEK.Phase.mk q z.2.p) := by
    change ContDiff ℝ ∞ (fun q : GKEK.Pos d => WithLp.toLp 2 (q, z.2.p))
    exact WithLp.contDiff_toLp.comp hpair
  have hmap : ContDiff ℝ ∞ (fun q : GKEK.Pos d => (z.1, GKEK.Phase.mk q z.2.p)) :=
    contDiff_const.prodMk hphase
  exact hφ.comp hmap

private theorem lionsGradPExpScale {d : ℕ} (φ : ℝ × GKEK.Phase d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (c : ℝ) (z : ℝ × GKEK.Phase d) :
    GKEK.gradP (fun z => Real.exp (c * z.1) * φ z) z =
      Real.exp (c * z.1) • GKEK.gradP φ z := by
  unfold GKEK.gradP
  let f : GKEK.Pos d → ℝ := fun p => φ (z.1, GKEK.Phase.mk z.2.q p)
  let b : ℝ := Real.exp (c * z.1)
  have hf : ContDiff ℝ ∞ f := by simpa [f] using lionsSlicePContDiff φ hφ z
  have hfd : DifferentiableAt ℝ f z.2.p := hf.contDiffAt.differentiableAt (by norm_num)
  change gradient (fun p => b * f p) z.2.p = b • gradient f z.2.p
  simp [gradient, fderiv_const_mul hfd, b]

private theorem lionsGradQExpScale {d : ℕ} (φ : ℝ × GKEK.Phase d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (c : ℝ) (z : ℝ × GKEK.Phase d) :
    GKEK.gradQ (fun z => Real.exp (c * z.1) * φ z) z =
      Real.exp (c * z.1) • GKEK.gradQ φ z := by
  unfold GKEK.gradQ
  let f : GKEK.Pos d → ℝ := fun q => φ (z.1, GKEK.Phase.mk q z.2.p)
  let b : ℝ := Real.exp (c * z.1)
  have hf : ContDiff ℝ ∞ f := by simpa [f] using lionsSliceQContDiff φ hφ z
  have hfd : DifferentiableAt ℝ f z.2.q := hf.contDiffAt.differentiableAt (by norm_num)
  change gradient (fun q => b * f q) z.2.q = b • gradient f z.2.q
  simp [gradient, fderiv_const_mul hfd, b]

private theorem lionsLapPExpScale {d : ℕ} (φ : ℝ × GKEK.Phase d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (c : ℝ) (z : ℝ × GKEK.Phase d) :
    GKEK.lapP (fun z => Real.exp (c * z.1) * φ z) z =
      Real.exp (c * z.1) * GKEK.lapP φ z := by
  unfold GKEK.lapP
  let f : GKEK.Pos d → ℝ := fun p => φ (z.1, GKEK.Phase.mk z.2.q p)
  let b : ℝ := Real.exp (c * z.1)
  have hf : ContDiff ℝ ∞ f := by simpa [f] using lionsSlicePContDiff φ hφ z
  have hf2 : ContDiffAt ℝ 2 f z.2.p := hf.contDiffAt.of_le (by norm_num)
  change Δ (fun p => b * f p) z.2.p = b * Δ f z.2.p
  calc
    Δ (fun p => b * f p) z.2.p = Δ (b • f) z.2.p := by congr 1
    _ = b * Δ f z.2.p := by
      simpa [smul_eq_mul] using InnerProductSpace.laplacian_smul b hf2

private theorem lionsMomentumPartialExpScale {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (c : ℝ)
    (i : Fin d) (z : ℝ × GKEK.Phase d) :
    GKEK.spacetimeMomentumPartial (fun z => Real.exp (c * z.1) * φ z) i z =
      Real.exp (c * z.1) * GKEK.spacetimeMomentumPartial φ i z := by
  unfold GKEK.spacetimeMomentumPartial
  let f : GKEK.Pos d → ℝ := fun p => φ (z.1, GKEK.Phase.mk z.2.q p)
  let b : ℝ := Real.exp (c * z.1)
  have hf : ContDiff ℝ ∞ f := by simpa [f] using lionsSlicePContDiff φ hφ z
  have hfd : DifferentiableAt ℝ f z.2.p := hf.contDiffAt.differentiableAt (by norm_num)
  change fderiv ℝ (fun p => b * f p) z.2.p (EuclideanSpace.single i 1) =
    b * fderiv ℝ f z.2.p (EuclideanSpace.single i 1)
  rw [fderiv_const_mul hfd]
  simp [smul_eq_mul]

private theorem lionsTimeDerivativeExpScale {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (c : ℝ)
    (z : ℝ × GKEK.Phase d) :
    GKEK.dT (fun z => Real.exp (c * z.1) * φ z) z =
      Real.exp (c * z.1) * (c * φ z + GKEK.dT φ z) := by
  let f : ℝ → ℝ := fun t => φ (t, z.2)
  let e : ℝ → ℝ := fun t => Real.exp (c * t)
  have hf : ContDiff ℝ ∞ f := by
    dsimp [f]
    exact hφ.comp (by fun_prop)
  have he : HasDerivAt e (c * Real.exp (c * z.1)) z.1 := by
    have he' := (Real.hasDerivAt_exp (c * z.1)).comp z.1 (hasDerivAt_const_mul c)
    simpa [e, Function.comp_def, mul_comm] using he'
  have hfd : HasDerivAt f (GKEK.dT φ z) z.1 := by
    have hdiff : HasDerivAt f (deriv f z.1) z.1 :=
      (hf.contDiffAt.differentiableAt (by norm_num)).hasDerivAt
    simpa [GKEK.dT, f] using hdiff
  have hprod := he.mul hfd
  calc
    deriv (fun t => e t * f t) z.1 = deriv (e * f) z.1 := rfl
    _ = c * Real.exp (c * z.1) * f z.1 + e z.1 * GKEK.dT φ z := hprod.deriv
    _ = Real.exp (c * z.1) * (c * φ z + GKEK.dT φ z) := by
      simp [e, f, GKEK.dT]
      ring

private theorem lionsAdjOpExpScale {d : ℕ} (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (c : ℝ)
    (z : ℝ × GKEK.Phase d) :
    GKEK.adjOp U γ ε (fun z => Real.exp (c * z.1) * φ z) z =
      Real.exp (c * z.1) * GKEK.adjOp U γ ε φ z := by
  simp [GKEK.adjOp, lionsGradQExpScale φ hφ c z,
    lionsGradPExpScale φ hφ c z, lionsLapPExpScale φ hφ c z,
    inner_smul_right]; ring

private theorem lionsTimeDerivativeExpNeg {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (z : ℝ × GKEK.Phase d) :
    GKEK.dT (fun z => Real.exp (-z.1) * φ z) z =
      Real.exp (-z.1) * (GKEK.dT φ z - φ z) := by
  convert lionsTimeDerivativeExpScale φ hφ (-1) z using 1 <;> ring_nf

private theorem lionsTimeDerivativeExpPos {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (z : ℝ × GKEK.Phase d) :
    GKEK.dT (fun z => Real.exp z.1 * φ z) z =
      Real.exp z.1 * (φ z + GKEK.dT φ z) := by
  let f : ℝ → ℝ := fun t => φ (t, z.2)
  have hf : ContDiff ℝ ∞ f := by
    dsimp [f]
    exact hφ.comp (by fun_prop)
  have hfd : HasDerivAt f (GKEK.dT φ z) z.1 := by
    have hdiff : HasDerivAt f (deriv f z.1) z.1 :=
      (hf.contDiffAt.differentiableAt (by norm_num)).hasDerivAt
    simpa [GKEK.dT, f] using hdiff
  have hprod := (Real.hasDerivAt_exp z.1).mul hfd
  calc
    GKEK.dT (fun z => Real.exp z.1 * φ z) z =
        deriv (fun t => Real.exp t * f t) z.1 := rfl
    _ = Real.exp z.1 * f z.1 + Real.exp z.1 * GKEK.dT φ z := hprod.deriv
    _ = Real.exp z.1 * (φ z + GKEK.dT φ z) := by simp [f]; ring_nf

private theorem lionsAdjOpExpNeg {d : ℕ} (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (z : ℝ × GKEK.Phase d) :
    GKEK.adjOp U γ ε (fun z => Real.exp (-z.1) * φ z) z =
      Real.exp (-z.1) * GKEK.adjOp U γ ε φ z := by
  simpa [neg_mul] using lionsAdjOpExpScale U γ ε φ hφ (-1) z

private theorem lionsAdjOpExpPos {d : ℕ} (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (z : ℝ × GKEK.Phase d) :
    GKEK.adjOp U γ ε (fun z => Real.exp z.1 * φ z) z =
      Real.exp z.1 * GKEK.adjOp U γ ε φ z := by
  simpa only [one_mul] using lionsAdjOpExpScale U γ ε φ hφ 1 z

private theorem lionsFiniteStripTestExp {d : ℕ} (T c : ℝ)
    (φ : ℝ × GKEK.Phase d → ℝ)
    (hφ : GKEK.IsFiniteStripCauchyTest T φ) :
    GKEK.IsFiniteStripCauchyTest T (fun z => Real.exp (c * z.1) * φ z) := by
  rcases hφ with ⟨⟨hφsmooth, hφcompact⟩, hφterminal⟩
  refine ⟨⟨?_, hφcompact.mul_left⟩, ?_⟩
  · have hw : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => Real.exp (c * z.1)) := by
      exact Real.contDiff_exp.comp (by fun_prop)
    exact hw.mul hφsmooth
  · exact hφterminal.mono_left tsupport_mul_subset_right

private theorem lionsTestExpIff {d : ℕ} (T : ℝ) (φ : ℝ × GKEK.Phase d → ℝ) :
    GKEK.IsFiniteStripCauchyTest T φ ↔
      GKEK.IsFiniteStripCauchyTest T (fun z => Real.exp (-z.1) * φ z) := by
  constructor
  · simpa [neg_mul] using lionsFiniteStripTestExp T (-1) φ
  · intro hφ
    have h := lionsFiniteStripTestExp T 1 (fun z => Real.exp (-z.1) * φ z) hφ
    have hmul : (fun z => Real.exp z.1 * (Real.exp (-z.1) * φ z)) = φ := by
      funext z
      have hcancel : Real.exp z.1 * Real.exp (-z.1) = 1 := by
        rw [← Real.exp_add]
        simp
      calc
        Real.exp z.1 * (Real.exp (-z.1) * φ z) =
            (Real.exp z.1 * Real.exp (-z.1)) * φ z := by ring
        _ = φ z := by rw [hcancel]; simp
    simpa only [neg_one_mul, one_mul, hmul] using h

private theorem lionsExpBound {t T c : ℝ} (hT : 0 < T)
    (hc : c = 1 ∨ c = -1) (ht : t ∈ Ioo 0 T) :
    ‖Real.exp (c * t)‖ ≤ Real.exp T := by
  rcases hc with rfl | rfl
  · rw [one_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (le_of_lt ht.2)
  · have hneg : -t ≤ 0 := neg_nonpos.mpr (le_of_lt ht.1)
    have h₁ : Real.exp (-t) ≤ 1 := by
      simpa using Real.exp_le_exp.mpr hneg
    have h₂ : 1 ≤ Real.exp T := by
      simpa using Real.exp_le_exp.mpr (le_of_lt hT)
    calc
      ‖Real.exp (-1 * t)‖ = Real.exp (-t) := by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        congr 1
        ring
      _ ≤ 1 := h₁
      _ ≤ Real.exp T := h₂

set_option linter.style.haveILetI false in
private theorem lionsExpWeightMemLp {d : ℕ} (U : GKEK.Pos d → ℝ)
    (ε T c : ℝ) (hT : 0 < T) (hc : c = 1 ∨ c = -1) :
    MemLp (fun z : ℝ × GKEK.Phase d => Real.exp (c * z.1)) ⊤
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
  letI cauchyLionsExpShiftVolumeSFinite : SFinite (volume : Measure (GKEK.Phase d)) := by
    infer_instance
  letI cauchyLionsExpShiftGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    unfold GKEK.gibbs
    infer_instance
  let μ := (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  have hcont : Continuous (fun z : ℝ × GKEK.Phase d => Real.exp (c * z.1)) := by fun_prop
  apply memLp_top_of_bound hcont.aestronglyMeasurable (Real.exp T)
  have hdom : ∀ᵐ z ∂μ, z.1 ∈ Ioo 0 T := by
    have hmem : ∀ᵐ z ∂μ, z ∈ Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)) := by
      rw [Measure.ae_prod_mem_iff_ae_ae_mem
        (measurableSet_Ioo.prod MeasurableSet.univ)]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact Filter.Eventually.of_forall fun x => ⟨ht, Set.mem_univ x⟩
    filter_upwards [hmem] with z hz
    exact hz.1
  filter_upwards [hdom] with z hz
  exact lionsExpBound hT hc hz

private theorem lionsExpWeightMemLpOn {d : ℕ} (T c : ℝ) (hT : 0 < T)
    (hc : c = 1 ∨ c = -1) :
    MemLp (fun z : ℝ × GKEK.Phase d => Real.exp (c * z.1)) ⊤
      (volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))) := by
  let D := Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))
  let w : ℝ × GKEK.Phase d → ℝ := fun z => Real.exp (c * z.1)
  have hw : Continuous w := by fun_prop
  apply memLp_top_of_bound hw.aestronglyMeasurable (Real.exp T)
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with z hz
  exact lionsExpBound hT hc hz.1

private theorem lionsWeakMomentumGradientExp {d : ℕ}
    (T c : ℝ) (hT : 0 < T)
    (hc : c = 1 ∨ c = -1) (u : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (huG : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) u G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))
      (fun z => Real.exp (c * z.1) * u z)
      (fun z => Real.exp (c * z.1) • G z) := by
  let D := Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))
  let w : ℝ × GKEK.Phase d → ℝ := fun z => Real.exp (c * z.1)
  rcases huG with ⟨hDopen, hGmeas, huLoc, hGLoc, hweak⟩
  have hwcont : Continuous w := by fun_prop
  have hwmeas : Measurable w := by fun_prop
  have hwD : MemLp w ⊤ (volume.restrict D) := by
    simpa [w, D] using lionsExpWeightMemLpOn (d := d) T c hT hc
  refine ⟨hDopen, ?_, ?_, ?_, ?_⟩
  · have hm := hwmeas.aestronglyMeasurable.smul hGmeas
    change AEStronglyMeasurable (fun z => w z • G z) (volume.restrict D) at hm
    exact hm
  · intro K hK hKD
    have hwK : MemLp w ⊤ (volume.restrict K) :=
      hwD.mono_measure (Measure.restrict_mono hKD le_rfl)
    have hmul : MemLp (w • u) (2 : ℝ≥0∞) (volume.restrict K) :=
      hwK.smul (huLoc K hK hKD)
    change MemLp (fun z => w z * u z) (2 : ℝ≥0∞) (volume.restrict K) at hmul
    exact hmul
  · intro K hK hKD
    have hwK : MemLp w ⊤ (volume.restrict K) :=
      hwD.mono_measure (Measure.restrict_mono hKD le_rfl)
    have hmul : MemLp (w • G) (2 : ℝ≥0∞) (volume.restrict K) :=
      hwK.smul (hGLoc K hK hKD)
    change MemLp (fun z => w z • G z) (2 : ℝ≥0∞) (volume.restrict K) at hmul
    exact hmul
  · intro φ hφ hφD i
    let ψ : ℝ × GKEK.Phase d → ℝ := fun z => w z * φ z
    have hψ : GKEK.IsSmoothCompactTimePhaseTest ψ := by
      rcases hφ with ⟨hφsmooth, hφcompact⟩
      refine ⟨?_, hφcompact.mul_left⟩
      have hw : ContDiff ℝ ∞ w := by fun_prop
      simpa [ψ] using hw.mul hφsmooth
    have hψD : tsupport ψ ⊆ D := by
      exact (tsupport_mul_subset_right).trans hφD
    have hleft :
        ∫ z in D, (w z * u z) * GKEK.spacetimeMomentumPartial φ i z ∂volume =
          ∫ z in D, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with z
      change (w z * u z) * GKEK.spacetimeMomentumPartial φ i z =
        u z * GKEK.spacetimeMomentumPartial (fun z => w z * φ z) i z
      rw [show (fun z => w z * φ z) =
        (fun z => Real.exp (c * z.1) * φ z) by rfl,
        lionsMomentumPartialExpScale φ hφ.1 c i z]
      ring
    have hright :
        ∫ z in D, (w z • G z) i * φ z ∂volume =
          ∫ z in D, G z i * ψ z ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with z
      simp [ψ, smul_eq_mul]
      ring
    calc
      ∫ z in D, (w z * u z) * GKEK.spacetimeMomentumPartial φ i z ∂volume =
          ∫ z in D, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume := hleft
      _ = -∫ z in D, G z i * ψ z ∂volume := hweak ψ hψ hψD i
      _ = -∫ z in D, (w z • G z) i * φ z ∂volume := by rw [← hright]

private theorem lionsGraphExp {d : ℕ} (U : GKEK.Pos d → ℝ)
    (ε T c : ℝ) (hT : 0 < T) (hc : c = 1 ∨ c = -1)
    (v : ℝ → GKEK.Phase d → ℝ)
    (hv : GKEK.KineticCauchyGraphSpace U ε T v) :
    GKEK.KineticCauchyGraphSpace U ε T (fun t x => Real.exp (c * t) * v t x) := by
  rcases hv with ⟨G, hvMem, hGMem, hG⟩
  let w : ℝ × GKEK.Phase d → ℝ := fun z => Real.exp (c * z.1)
  let G' : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => w z • G z
  have hw : MemLp w ⊤ ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
    simpa [w] using lionsExpWeightMemLp (d := d) U ε T c hT hc
  have huncurry :
      Function.uncurry (fun t x => Real.exp (c * t) * v t x) =
        fun z => w z • Function.uncurry v z := by
    funext z
    simp [w, Function.uncurry, smul_eq_mul]
  have hG' : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))
      (Function.uncurry (fun t x => Real.exp (c * t) * v t x)) G' := by
    change GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))
      (fun z => Real.exp (c * z.1) * Function.uncurry v z)
      (fun z => Real.exp (c * z.1) • G z)
    exact lionsWeakMomentumGradientExp T c hT hc (Function.uncurry v) G hG
  refine ⟨G', ?_, ?_, hG'⟩
  · rw [huncurry]
    have hmul : MemLp (w • Function.uncurry v) (2 : ℝ≥0∞)
        ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := hw.smul hvMem
    change MemLp (fun z => w z • Function.uncurry v z) (2 : ℝ≥0∞)
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) at hmul
    exact hmul
  · have hmul : MemLp (w • G) (2 : ℝ≥0∞)
        ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := hw.smul hGMem
    change MemLp (fun z => w z • G z) (2 : ℝ≥0∞)
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) at hmul
    simpa [G', w] using hmul

private theorem lionsGraphExpPosIff {d : ℕ} (U : GKEK.Pos d → ℝ)
    (ε T : ℝ) (hT : 0 < T) (v : ℝ → GKEK.Phase d → ℝ) :
    GKEK.KineticCauchyGraphSpace U ε T v ↔
      GKEK.KineticCauchyGraphSpace U ε T (fun t x => Real.exp t * v t x) := by
  constructor
  · simpa only [one_mul] using lionsGraphExp U ε T 1 hT (Or.inl rfl) v
  · intro hv
    have h := lionsGraphExp U ε T (-1) hT (Or.inr rfl)
      (fun t x => Real.exp t * v t x) hv
    have hmul : (fun t x => Real.exp (-t) * (Real.exp t * v t x)) = v := by
      funext t x
      have hcancel : Real.exp (-t) * Real.exp t = 1 := by
        rw [← Real.exp_add]
        simp
      calc
        Real.exp (-t) * (Real.exp t * v t x) =
            (Real.exp (-t) * Real.exp t) * v t x := by ring
        _ = v t x := by rw [hcancel]; simp
    simpa only [neg_one_mul, one_mul, hmul] using h

private theorem lionsGraphExpNegIff {d : ℕ} (U : GKEK.Pos d → ℝ)
    (ε T : ℝ) (hT : 0 < T) (v : ℝ → GKEK.Phase d → ℝ) :
    GKEK.KineticCauchyGraphSpace U ε T v ↔
      GKEK.KineticCauchyGraphSpace U ε T (fun t x => Real.exp (-t) * v t x) := by
  constructor
  · simpa only [neg_one_mul] using lionsGraphExp U ε T (-1) hT (Or.inr rfl) v
  · intro hv
    have h := lionsGraphExp U ε T 1 hT (Or.inl rfl)
      (fun t x => Real.exp (-t) * v t x) hv
    have hmul : (fun t x => Real.exp t * (Real.exp (-t) * v t x)) = v := by
      funext t x
      have hcancel : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add]
        simp
      calc
        Real.exp t * (Real.exp (-t) * v t x) =
            (Real.exp t * Real.exp (-t)) * v t x := by ring
        _ = v t x := by rw [hcancel]; simp
    simpa only [one_mul, hmul] using h

private theorem lionsShiftedWeakEquation {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε T : ℝ) (f : GKEK.Phase d → ℝ)
    (g : ℝ × GKEK.Phase d → ℝ) (κ : GKEK.Phase d → ℝ)
    (u v : ℝ → GKEK.Phase d → ℝ)
    (hv : ∀ t x, u t x = Real.exp t * v t x) :
    GKEK.LionsWeakForm U γ ε T f g κ u ↔
      ∀ φ : ℝ × GKEK.Phase d → ℝ, GKEK.IsFiniteStripCauchyTest T φ →
        ∫ t in Ioo 0 T, ∫ x,
          v t x * (-GKEK.dT φ (t, x) - GKEK.adjOp U γ ε φ (t, x)
            + (κ x + 1) * φ (t, x)) ∂GKEK.gibbs U ε ∂volume =
        ∫ t in Ioo 0 T, ∫ x, Real.exp (-t) * g (t, x) * φ (t, x)
          ∂GKEK.gibbs U ε ∂volume + ∫ x, f x * φ (0, x) ∂GKEK.gibbs U ε := by
  constructor
  · intro hweak φ hφ
    have hψtest : GKEK.IsFiniteStripCauchyTest T
        (fun z => Real.exp (-z.1) * φ z) := by
      simpa [neg_mul] using lionsFiniteStripTestExp T (-1) φ hφ
    have hweak' := hweak (fun z => Real.exp (-z.1) * φ z) hψtest
    have hleft :
        ∫ t in Ioo 0 T, ∫ x,
          v t x * (-GKEK.dT φ (t, x) - GKEK.adjOp U γ ε φ (t, x)
            + (κ x + 1) * φ (t, x)) ∂GKEK.gibbs U ε ∂volume =
        ∫ t in Ioo 0 T, ∫ x,
          u t x * (-GKEK.dT (fun z => Real.exp (-z.1) * φ z) (t, x)
            - GKEK.adjOp U γ ε (fun z => Real.exp (-z.1) * φ z) (t, x)
            + κ x * (Real.exp (-t) * φ (t, x))) ∂GKEK.gibbs U ε ∂volume := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      apply integral_congr_ae
      filter_upwards [] with x
      rw [hv t x, lionsTimeDerivativeExpNeg φ hφ.1.1 (t, x),
        lionsAdjOpExpNeg U γ ε φ hφ.1.1 (t, x)]
      rw [Real.exp_neg]
      field_simp [Real.exp_ne_zero]
      ring
    have hrhs :
        ∫ t in Ioo 0 T, ∫ x, Real.exp (-t) * g (t, x) * φ (t, x)
            ∂GKEK.gibbs U ε ∂volume + ∫ x, f x * φ (0, x) ∂GKEK.gibbs U ε =
          ∫ t in Ioo 0 T, ∫ x, g (t, x) * (Real.exp (-t) * φ (t, x))
            ∂GKEK.gibbs U ε ∂volume +
            ∫ x, f x * (Real.exp (-(0 : ℝ)) * φ (0, x)) ∂GKEK.gibbs U ε := by
      congr 1
      · apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        apply integral_congr_ae
        filter_upwards [] with x
        ring
      · apply integral_congr_ae
        filter_upwards [] with x
        simp
    change _ = _ at hweak'
    calc
      _ = ∫ t in Ioo 0 T, ∫ x,
          u t x * (-GKEK.dT (fun z => Real.exp (-z.1) * φ z) (t, x)
            - GKEK.adjOp U γ ε (fun z => Real.exp (-z.1) * φ z) (t, x)
            + κ x * (Real.exp (-t) * φ (t, x))) ∂GKEK.gibbs U ε ∂volume := hleft
      _ = ∫ t in Ioo 0 T, ∫ x, g (t, x) * (Real.exp (-t) * φ (t, x))
            ∂GKEK.gibbs U ε ∂volume +
            ∫ x, f x * (Real.exp (-(0 : ℝ)) * φ (0, x)) ∂GKEK.gibbs U ε := hweak'
      _ = _ := hrhs.symm
  · intro hshift ψ hψ
    let φ : ℝ × GKEK.Phase d → ℝ := fun z => Real.exp z.1 * ψ z
    have hφtest : GKEK.IsFiniteStripCauchyTest T φ := by
      simpa [φ] using lionsFiniteStripTestExp T 1 ψ hψ
    have hshift' := hshift φ hφtest
    have hleft :
        ∫ t in Ioo 0 T, ∫ x,
          u t x * (-GKEK.dT ψ (t, x) - GKEK.adjOp U γ ε ψ (t, x)
            + κ x * ψ (t, x)) ∂GKEK.gibbs U ε ∂volume =
        ∫ t in Ioo 0 T, ∫ x,
          v t x * (-GKEK.dT φ (t, x) - GKEK.adjOp U γ ε φ (t, x)
            + (κ x + 1) * φ (t, x)) ∂GKEK.gibbs U ε ∂volume := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      apply integral_congr_ae
      filter_upwards [] with x
      rw [hv t x, lionsTimeDerivativeExpPos ψ hψ.1.1 (t, x),
        lionsAdjOpExpPos U γ ε ψ hψ.1.1 (t, x)]
      simp only [φ]
      ring
    have hrhs :
        ∫ t in Ioo 0 T, ∫ x, g (t, x) * ψ (t, x)
            ∂GKEK.gibbs U ε ∂volume + ∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε =
          ∫ t in Ioo 0 T, ∫ x, Real.exp (-t) * g (t, x) * φ (t, x)
            ∂GKEK.gibbs U ε ∂volume + ∫ x, f x * φ (0, x) ∂GKEK.gibbs U ε := by
      congr 1
      · apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        apply integral_congr_ae
        filter_upwards [] with x
        have hcancel : Real.exp (-t) * Real.exp t = 1 := by
          rw [← Real.exp_add]
          simp
        rw [Real.exp_neg]
        field_simp [Real.exp_ne_zero]
        ring
      · apply integral_congr_ae
        filter_upwards [] with x
        simp [φ]
    change _ = _ at hshift'
    calc
      _ = ∫ t in Ioo 0 T, ∫ x,
          v t x * (-GKEK.dT φ (t, x) - GKEK.adjOp U γ ε φ (t, x)
            + (κ x + 1) * φ (t, x)) ∂GKEK.gibbs U ε ∂volume := hleft
      _ = ∫ t in Ioo 0 T, ∫ x, Real.exp (-t) * g (t, x) * φ (t, x)
            ∂GKEK.gibbs U ε ∂volume + ∫ x, f x * φ (0, x) ∂GKEK.gibbs U ε := hshift'
      _ = _ := hrhs.symm

/-- The exponential shift step in the proof of the whole-space weak existence theorem in L². -/
theorem lionsExponentialShift {d : ℕ} (U : GKEK.Pos d → ℝ) (γ ε T : ℝ)
    (_hγ : 0 < γ) (_hε : 0 < ε) (hT : 0 < T)
    (_hLip : LocallyLipschitz U) (_hU0 : ∀ q, 0 ≤ U q)
    (_hConf : QuadraticallyConfined U)
    (u v : ℝ → GKEK.Phase d → ℝ) (f : GKEK.Phase d → ℝ)
    (g : ℝ × GKEK.Phase d → ℝ) (κ : GKEK.Phase d → ℝ)
    (_hf : MemLp f 2 (GKEK.gibbs U ε))
    (_hg : MemLp g 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (_hκ : EssentiallyBoundedOn volume Set.univ κ)
    (_hκnonneg : ∀ᵐ x ∂volume, 0 ≤ κ x)
    (hv : ∀ t x, u t x = Real.exp t * v t x) :
    (GKEK.KineticCauchyGraphSpace U ε T v →
      (GKEK.LionsWeakForm U γ ε T f g κ u ↔
        ∀ φ : ℝ × GKEK.Phase d → ℝ,
          GKEK.IsFiniteStripCauchyTest T φ →
            ∫ t in Ioo 0 T, ∫ x,
              v t x * (-GKEK.dT φ (t, x) - GKEK.adjOp U γ ε φ (t, x)
                + (κ x + 1) * φ (t, x)) ∂GKEK.gibbs U ε ∂volume =
            ∫ t in Ioo 0 T, ∫ x, Real.exp (-t) * g (t, x) * φ (t, x)
              ∂GKEK.gibbs U ε ∂volume + ∫ x, f x * φ (0, x) ∂GKEK.gibbs U ε)) ∧
      (∀ v₀ : ℝ → GKEK.Phase d → ℝ, GKEK.KineticCauchyGraphSpace U ε T v₀ ↔
        GKEK.KineticCauchyGraphSpace U ε T (fun t x => Real.exp t * v₀ t x)) ∧
      (∀ v₀ : ℝ → GKEK.Phase d → ℝ, GKEK.KineticCauchyGraphSpace U ε T v₀ ↔
        GKEK.KineticCauchyGraphSpace U ε T (fun t x => Real.exp (-t) * v₀ t x)) ∧
      (∀ φ : ℝ × GKEK.Phase d → ℝ, GKEK.IsFiniteStripCauchyTest T φ ↔
        GKEK.IsFiniteStripCauchyTest T (fun z => Real.exp (-z.1) * φ z)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _
    exact lionsShiftedWeakEquation U γ ε T f g κ u v hv
  · intro v₀
    exact lionsGraphExpPosIff U ε T hT v₀
  · intro v₀
    exact lionsGraphExpNegIff U ε T hT v₀
  · exact lionsTestExpIff T

end GKEK.Internal.Cauchy
