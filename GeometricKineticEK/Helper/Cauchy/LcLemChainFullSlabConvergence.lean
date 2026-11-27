/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
import GeometricKineticEK.Helper.Cauchy.CaEqKineticCommutator
import GeometricKineticEK.Helper.Std.StdApproximateIdentity
import GeometricKineticEK.Helper.Cauchy.LcLemChainFullSlabConvergence.SpacetimeMollifiedGradient
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Sets.Opens
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Full-slab convergence of spatial mollifications and commutators
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open TopologicalSpace
open TestFunction
open scoped ENNReal ContDiff Convolution
open scoped Distributions

namespace GKEK.Internal.Cauchy

private instance instLionsFullSlabPhaseVolumeNegInvariant {d : ℕ} :
    Measure.IsNegInvariant (volume : Measure (Phase d)) := by
  refine ⟨?_⟩
  change Measure.map Neg.neg (volume : Measure (Phase d)) = volume
  have hmap := Measure.map_addHaar_smul (volume : Measure (Phase d))
    (r := -1) (by norm_num)
  have hfun : (fun x : Phase d => (-1 : ℝ) • x) = Neg.neg := by
    funext x
    simp
  rw [← hfun, hmap]
  simp

/-- The dilated phase mollifier is smooth, nonnegative, normalized, and supported in its radius-`δ`
ball (the full slab convergence step in the proof of the initial-value chain rule for the L² weak
class). -/
private theorem lionsFullSlabPhaseMollifierProperties {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    ContDiff ℝ ∞ (phaseMollifier φ δ) ∧
      (∀ x, 0 ≤ phaseMollifier φ δ x) ∧
      (∫ x, phaseMollifier φ δ x ∂volume = 1) ∧
      tsupport (phaseMollifier φ δ) ⊆ Metric.closedBall 0 δ.1 := by
  let a : ℝ := δ.1⁻¹
  let c : ℝ := (δ.1⁻¹) ^ (2 * d)
  have ha : 0 < a := by simp [a, δ.2]
  have hcont : ContDiff ℝ ∞ (fun y : Phase d => φ (a • y)) :=
    hφ.1.1.comp (by fun_prop)
  have hsmooth : ContDiff ℝ ∞ (phaseMollifier φ δ) := by
    change ContDiff ℝ ∞ (c • fun y : Phase d => φ (a • y))
    exact ContDiff.const_smul c hcont
  have hnonneg : ∀ x, 0 ≤ phaseMollifier φ δ x := by
    intro x
    simp only [phaseMollifier]
    exact mul_nonneg (pow_nonneg (inv_nonneg.mpr δ.2.le) _) (hφ.2.1 _)
  have hfinrank : Module.finrank ℝ (Phase d) = 2 * d := by
    calc
      Module.finrank ℝ (Phase d) = Module.finrank ℝ (Pos d × Pos d) :=
        (WithLp.linearEquiv 2 ℝ (Pos d × Pos d)).finrank_eq
      _ = Module.finrank ℝ (Pos d) + Module.finrank ℝ (Pos d) :=
        Module.finrank_prod
      _ = 2 * d := by simp [Pos, two_mul]
  have hintegral : ∫ x, phaseMollifier φ δ x ∂volume = 1 := by
    have ha0 : a ≠ 0 := ha.ne'
    have hscale := Measure.integral_comp_smul (μ := (volume : Measure (Phase d))) φ a
    have hp : 0 < a ^ (2 * d) := pow_pos ha _
    rw [show (∫ x, phaseMollifier φ δ x ∂volume) =
        a ^ (2 * d) * ∫ x, φ (a • x) ∂volume by
          simp [phaseMollifier, a, ← integral_const_mul]]
    rw [hscale, hfinrank, hφ.2.2.2.2]
    rw [abs_of_pos (inv_pos.mpr hp)]
    simp only [smul_eq_mul]
    simp [mul_inv_cancel₀ (pow_ne_zero _ ha0)]
  have hsupport : tsupport (phaseMollifier φ δ) ⊆ Metric.closedBall 0 δ.1 := by
    change tsupport (fun y : Phase d => c • φ (a • y)) ⊆ _
    have hcomp : Continuous (fun y : Phase d => a • y) := by fun_prop
    have hpre : tsupport (fun y : Phase d => φ (a • y)) ⊆
        (fun y : Phase d => a • y) ⁻¹' tsupport φ :=
      tsupport_comp_subset_preimage φ hcomp
    intro x hx
    have hx' : a • x ∈ tsupport φ := hpre
      (tsupport_smul_subset_right (fun _ : Phase d => c)
        (fun y => φ (a • y)) hx)
    have hnorm : ‖a • x‖ ≤ 1 := by
      have hb := Metric.mem_closedBall.mp (hφ.2.2.2.1 hx')
      simpa only [dist_zero_right] using hb
    have hnorm' : a * ‖x‖ ≤ 1 := by
      simpa [norm_smul, abs_of_pos ha] using hnorm
    have hmul : δ.1 * (a * ‖x‖) ≤ δ.1 := by
      simpa using mul_le_mul_of_nonneg_left hnorm' δ.2.le
    have hδa : δ.1 * a = 1 := by simp [a, δ.2.ne']
    have hxnorm : ‖x‖ ≤ δ.1 := by nlinarith [hmul]
    exact Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hxnorm)
  exact ⟨hsmooth, hnonneg, hintegral, hsupport⟩

private theorem lionsFullSlabDensityLowerBound {d : ℕ} (U : Pos d → ℝ)
    (ε : ℝ) (hLip : LocallyLipschitz U) {K : Set (Phase d)}
    (hK : IsCompact K) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ K, a ≤ GKEK.gibbsDensity U ε x := by
  let ρ : Phase d → ℝ := GKEK.gibbsDensity U ε
  have hρcont : Continuous ρ := by
    have hU : Continuous U := hLip.continuous
    have hq : Continuous (fun x : Phase d => x.q) := by
      change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).1)
      fun_prop
    have hp : Continuous (fun x : Phase d => x.p) := by
      change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).2)
      fun_prop
    dsimp [ρ]
    unfold GKEK.gibbsDensity GKEK.ham
    fun_prop
  have hρpos (x : Phase d) : 0 < ρ x := by
    simpa [ρ, GKEK.gibbsDensity] using Real.exp_pos (-GKEK.ham U x / ε)
  rcases K.eq_empty_or_nonempty with hempty | hnonempty
  · subst K
    exact ⟨1, by norm_num, by simp⟩
  · obtain ⟨a, ha, hρlower⟩ :=
      hK.exists_forall_le' hρcont.continuousOn (fun x _ => hρpos x)
    exact ⟨a, ha, fun x hx => by simpa [ρ] using hρlower x hx⟩

private theorem lionsFullSlabVolumeLeGibbsOnCompact {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U)
    {K : Set (Phase d)} (hK : IsCompact K) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧
      volume.restrict K ≤ c • GKEK.gibbs U ε := by
  obtain ⟨a, ha, hρ⟩ := lionsFullSlabDensityLowerBound U ε hLip hK
  let ρ : Phase d → ℝ := GKEK.gibbsDensity U ε
  let ρₑ : Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (ρ x)
  have hρcont : Continuous ρ := by
    have hU : Continuous U := hLip.continuous
    have hq : Continuous (fun x : Phase d => x.q) := by
      change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).1)
      fun_prop
    have hp : Continuous (fun x : Phase d => x.p) := by
      change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).2)
      fun_prop
    dsimp [ρ]
    unfold GKEK.gibbsDensity GKEK.ham
    fun_prop
  have hρmeas : Measurable ρₑ := ENNReal.measurable_ofReal.comp hρcont.measurable
  have hleft : volume.withDensity (K.indicator fun _ => (1 : ℝ≥0∞)) =
      volume.restrict K := by
    change volume.withDensity (K.indicator (fun _ => (1 : ℝ≥0∞))) = volume.restrict K
    exact MeasureTheory.withDensity_indicator_one hK.measurableSet
  have hpoint : ∀ x : Phase d,
      K.indicator (fun _ => (1 : ℝ≥0∞)) x ≤ ENNReal.ofReal a⁻¹ * ρₑ x := by
    intro x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      have hreal : 1 ≤ a⁻¹ * ρ x := by
        calc
          1 = a⁻¹ * a := by field_simp [ne_of_gt ha]
          _ ≤ a⁻¹ * ρ x :=
            mul_le_mul_of_nonneg_left (hρ x hx) (inv_nonneg.mpr ha.le)
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)]
      exact ENNReal.ofReal_le_ofReal hreal
    · simp [Set.indicator, hx]
  have hmeasure : volume.restrict K ≤ ENNReal.ofReal a⁻¹ • GKEK.gibbs U ε := by
    calc
      volume.restrict K = volume.withDensity (K.indicator fun _ => (1 : ℝ≥0∞)) := hleft.symm
      _ ≤ volume.withDensity (fun x => ENNReal.ofReal a⁻¹ * ρₑ x) :=
        MeasureTheory.withDensity_mono (ae_of_all _ hpoint)
      _ = ENNReal.ofReal a⁻¹ • volume.withDensity ρₑ := by
        change volume.withDensity (ENNReal.ofReal a⁻¹ • ρₑ) = _
        exact MeasureTheory.withDensity_smul (ENNReal.ofReal a⁻¹) hρmeas
      _ = ENNReal.ofReal a⁻¹ • GKEK.gibbs U ε := by
        simp [ρₑ, ρ, GKEK.gibbs, GKEK.gibbsDensity]
  exact ⟨ENNReal.ofReal a⁻¹, by simp, hmeasure⟩

private theorem lionsFullSlabMollifySwap {d : ℕ} (φ : Phase d → ℝ)
    (δ : {δ : ℝ // 0 < δ}) (f : Phase d → ℝ) (x : Phase d) :
    phaseMollify φ δ f x =
      ∫ y, phaseMollifier φ δ y * f (x - y) ∂(volume : Measure (Phase d)) := by
  have hchange :
      (∫ y, (fun z : Phase d => phaseMollifier φ δ z * f (x - z)) (x - y)
        ∂(volume : Measure (Phase d))) =
        ∫ y, phaseMollifier φ δ y * f (x - y) ∂(volume : Measure (Phase d)) := by
    simpa using integral_sub_left_eq_self
      (fun z : Phase d => phaseMollifier φ δ z * f (x - z))
      (volume : Measure (Phase d)) x
  calc
    phaseMollify φ δ f x =
        ∫ y, phaseMollifier φ δ (x - y) * f y ∂(volume : Measure (Phase d)) := by
          rw [phaseMollify]
          exact integral_congr_ae (ae_of_all _ fun y => by ring)
    _ = ∫ y, phaseMollifier φ δ y * f (x - y) ∂(volume : Measure (Phase d)) := by
      simpa using hchange

private theorem lionsFullSlabMollifyConvergesGlobalSequence {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (f : ℝ × Phase d → ℝ) (hf : MemLp f 2 volume)
    (δ : ℕ → {δ : ℝ // 0 < δ})
    (hδ : Tendsto (fun n => (δ n).1) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      (fun z => spacetimePhaseMollify φ (δ n) f z.1 z.2 - f z) 2 volume)
      atTop (𝓝 0) := by
  let η : ℕ → Phase d → ℝ := fun n => phaseMollifier φ (δ n)
  let r : ℕ → ℝ := fun n => (δ n).1
  have hprops (n : ℕ) := lionsFullSlabPhaseMollifierProperties φ hφ (δ n)
  have hlocal : ∀ K' : Set (ℝ × Phase d), IsCompact K' →
      K' ⊆ (⊤ : Opens (ℝ × Phase d)) →
        MemLp f 2 (volume.restrict K') := by
    intro K' hK' _
    exact hf.mono_measure (Measure.restrict_le_self (μ := volume) (s := K'))
  have hAI := GKEK.Internal.Std.approximateIdentity
    (A := ℝ) (E := Phase d) (F := ℝ) (p := (2 : ℝ≥0∞))
    (by norm_num) (by norm_num) (⊤ : Opens (ℝ × Phase d)) (∅ : Set (ℝ × Phase d))
    isCompact_empty (by simp) f hlocal
  have hconv := hAI.2 η r
    (fun n => (hprops n).1)
    (fun n z => (hprops n).2.1 z)
    (fun n => (hprops n).2.2.1)
    (fun n z hz => by
      have hz' := (hprops n).2.2.2 hz
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz')
    (fun n => (δ n).2) hδ
  have hglobal := hconv.2.1 hf
  refine hglobal.congr' (Filter.Eventually.of_forall fun n => ?_)
  apply eLpNorm_congr_ae
  apply ae_of_all
  intro z
  have hswap := lionsFullSlabMollifySwap φ (δ n) (fun y => f (z.1, y)) z.2
  simpa [η, spacetimePhaseMollify, smul_eq_mul] using
    congrArg (fun a : ℝ => a - f z) hswap.symm

set_option linter.style.haveILetI false in
private theorem lionsFullSlabWeightedLocalMemLp {d : ℕ}
    {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (U : Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U)
    {K : Set (Phase d)} (hK : IsCompact K) (f : ℝ × Phase d → β)
    (hf : MemLp f 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))) :
    MemLp f 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) := by
  obtain ⟨c, hc, hmeasure⟩ :=
    lionsFullSlabVolumeLeGibbsOnCompact U ε hLip hK
  have hgibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    unfold GKEK.gibbs
    infer_instance
  letI instLionsFullSlabGibbsSFinite : SFinite (GKEK.gibbs U ε) := hgibbsSFinite
  have hprod :
      (volume.restrict (Ioo 0 T)).prod (volume.restrict K) ≤
        c • ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
    calc
      (volume.restrict (Ioo 0 T)).prod (volume.restrict K) ≤
          (volume.restrict (Ioo 0 T)).prod (c • GKEK.gibbs U ε) :=
        Measure.prod_mono le_rfl hmeasure
      _ = c • ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) :=
        Measure.prod_smul_right c
  exact hf.of_measure_le_smul hc hprod

private theorem lionsFullSlabLocalOfWeightedMemLp {d : ℕ}
    {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (U : Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U)
    (f : ℝ × Phase d → β)
    (hf : MemLp f 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))) :
    LocallyMemLpOn volume (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (Phase d))) f := by
  intro C hC hCD
  let K : Set (Phase d) := Prod.snd '' C
  have hK : IsCompact K := hC.image continuous_snd
  have hsubset : C ⊆ Ioo (0 : ℝ) T ×ˢ K := by
    intro z hz
    exact ⟨(hCD hz).1, ⟨z, hz, rfl⟩⟩
  have hrestrict :
      (volume.restrict (Ioo (0 : ℝ) T)).prod (volume.restrict K) =
        (volume : Measure (ℝ × Phase d)).restrict (Ioo (0 : ℝ) T ×ˢ K) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ (Phase d)]
  have hlocal := lionsFullSlabWeightedLocalMemLp U ε T hLip hK f hf
  have hmeasure : volume.restrict C ≤
      (volume.restrict (Ioo (0 : ℝ) T)).prod (volume.restrict K) := by
    rw [hrestrict]
    exact Measure.restrict_mono hsubset le_rfl
  exact hlocal.mono_measure hmeasure

private theorem lionsFullSlabMemLpIndicator {d : ℕ}
    {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (U : Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U)
    {K : Set (Phase d)} (hK : IsCompact K) (f : ℝ × Phase d → β)
    (hf : MemLp f 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))) :
    MemLp ((Ioo (0 : ℝ) T ×ˢ K).indicator f) 2 (volume : Measure (ℝ × Phase d)) := by
  have hD : MeasurableSet (Ioo (0 : ℝ) T ×ˢ K) :=
    measurableSet_Ioo.prod hK.measurableSet
  have hlocal := lionsFullSlabWeightedLocalMemLp U ε T hLip hK f hf
  have hrestrict :
      (volume.restrict (Ioo (0 : ℝ) T)).prod (volume.restrict K) =
        (volume : Measure (ℝ × Phase d)).restrict (Ioo (0 : ℝ) T ×ˢ K) := by
    rw [Measure.prod_restrict]
    rw [← Measure.volume_eq_prod ℝ (Phase d)]
  rw [memLp_indicator_iff_restrict hD.nullMeasurableSet]
  rw [← hrestrict]
  exact hlocal

/-- Along every sequence of positive radii tending to zero, spatial mollification converges in `L²`
on the full open time slab and a compact phase set, for any function with the weighted `L²` bound
(the full slab convergence step in the proof of the initial-value chain rule for the L² weak class).
-/
theorem lionsFullSlabMollifyConvergesLocalSequence {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U)
    {K : Set (Phase d)} (hK : IsCompact K) (f : ℝ × Phase d → ℝ)
    (hf : MemLp f 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : ℕ → {δ : ℝ // 0 < δ})
    (hδ : Tendsto (fun n => (δ n).1) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      (fun z => spacetimePhaseMollify φ (δ n) f z.1 z.2 - f z) 2
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict K))) atTop (𝓝 0) := by
  let C : Set (Phase d) := Metric.cthickening 1 K
  let D : Set (ℝ × Phase d) := Ioo (0 : ℝ) T ×ˢ C
  let fcut : ℝ × Phase d → ℝ := D.indicator f
  have hCcompact : IsCompact C := by
    change IsCompact (Metric.cthickening 1 K)
    exact hK.cthickening
  have hfcut : MemLp fcut 2 (volume : Measure (ℝ × Phase d)) := by
    exact lionsFullSlabMemLpIndicator U ε T hLip hCcompact f hf
  have hglobal := lionsFullSlabMollifyConvergesGlobalSequence φ hφ fcut hfcut δ hδ
  have hD0 : MeasurableSet (Ioo (0 : ℝ) T ×ˢ K) :=
    measurableSet_Ioo.prod hK.measurableSet
  have hμeq :
      (volume.restrict (Ioo (0 : ℝ) T)).prod (volume.restrict K) =
        (volume : Measure (ℝ × Phase d)).restrict (Ioo (0 : ℝ) T ×ˢ K) := by
    rw [Measure.prod_restrict]
    rw [← Measure.volume_eq_prod ℝ (Phase d)]
  have hsmall : ∀ᶠ n in atTop, (δ n).1 < 1 :=
    hδ.eventually (Iio_mem_nhds (by norm_num))
  have hbound : ∀ᶠ n in atTop,
      eLpNorm (fun z => spacetimePhaseMollify φ (δ n) f z.1 z.2 - f z) 2
          ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) ≤
        eLpNorm (fun z => spacetimePhaseMollify φ (δ n) fcut z.1 z.2 - fcut z) 2
          (volume : Measure (ℝ × Phase d)) := by
    filter_upwards [hsmall] with n hn
    rw [hμeq]
    calc
      eLpNorm (fun z => spacetimePhaseMollify φ (δ n) f z.1 z.2 - f z) 2
          (volume.restrict (Ioo 0 T ×ˢ K)) =
        eLpNorm (fun z => spacetimePhaseMollify φ (δ n) fcut z.1 z.2 - fcut z) 2
          (volume.restrict (Ioo 0 T ×ˢ K)) := by
            apply eLpNorm_congr_ae
            filter_upwards [ae_restrict_mem hD0] with z hz
            have ht : z.1 ∈ Ioo (0 : ℝ) T := hz.1
            have hx : z.2 ∈ K := hz.2
            have hcut : fcut z = f z := by
              change (Ioo (0 : ℝ) T ×ˢ C).indicator f z = f z
              rw [Set.indicator_of_mem
                (show z ∈ Ioo (0 : ℝ) T ×ˢ C from
                  ⟨ht, Metric.self_subset_cthickening K hx⟩)]
            have hconv : spacetimePhaseMollify φ (δ n) fcut z.1 z.2 =
                spacetimePhaseMollify φ (δ n) f z.1 z.2 := by
              rw [spacetimePhaseMollify, lionsFullSlabMollifySwap,
                spacetimePhaseMollify, lionsFullSlabMollifySwap]
              apply integral_congr_ae
              apply ae_of_all
              intro y
              by_cases hη : phaseMollifier φ (δ n) y = 0
              · simp [hη]
              · have hyts : y ∈ tsupport (phaseMollifier φ (δ n)) :=
                  subset_tsupport _ hη
                have hyball := (hφ |> fun _ => (lionsFullSlabPhaseMollifierProperties
                  φ hφ (δ n)).2.2.2 hyts)
                have hynorm : ‖y‖ ≤ (δ n).1 := by
                  have := Metric.mem_closedBall.mp hyball
                  simpa only [dist_zero_right] using this
                have hxy : z.2 - y ∈ C := by
                  apply Metric.mem_cthickening_of_dist_le (z.2 - y) z.2 1 K hx
                  calc
                    dist (z.2 - y) z.2 = ‖y‖ := by
                      rw [dist_eq_norm]
                      simp
                    _ ≤ (δ n).1 := hynorm
                    _ ≤ 1 := hn.le
                have hcuty : fcut (z.1, z.2 - y) = f (z.1, z.2 - y) := by
                  change (Ioo (0 : ℝ) T ×ˢ C).indicator f (z.1, z.2 - y) = _
                  rw [Set.indicator_of_mem
                    (show (z.1, z.2 - y) ∈ Ioo (0 : ℝ) T ×ˢ C from ⟨ht, hxy⟩)]
                simp only [hcuty]
            rw [hconv, hcut]
      _ ≤ eLpNorm (fun z => spacetimePhaseMollify φ (δ n) fcut z.1 z.2 - fcut z) 2
          (volume : Measure (ℝ × Phase d)) :=
        eLpNorm_mono_measure _ (Measure.restrict_le_self)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hglobal (.of_forall fun _ => zero_le) hbound

private theorem lionsFullSlabMollifyConvergesLocalDelta {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U)
    {K : Set (Phase d)} (hK : IsCompact K) (f : ℝ × Phase d → ℝ)
    (hf : MemLp f 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) :
    ∀ η : ℝ, 0 < η → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : {δ : ℝ // 0 < δ}, δ.1 < δ₀ →
        eLpNorm (fun z => spacetimePhaseMollify φ δ f z.1 z.2 - f z) 2
          ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) < ENNReal.ofReal η := by
  intro η hη
  by_contra hno
  push Not at hno
  let rₙ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let δₙ : ℕ → {δ : ℝ // 0 < δ} := fun n =>
    Classical.choose (hno (rₙ n) (by dsimp [rₙ]; positivity))
  have hδₙ_spec (n : ℕ) :=
    Classical.choose_spec (hno (rₙ n) (by dsimp [rₙ]; positivity))
  have hδₙ_small (n : ℕ) : (δₙ n).1 < rₙ n := (hδₙ_spec n).1
  have hrₙ : Tendsto rₙ atTop (𝓝 0) := by
    simpa [rₙ] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hδₙ_lim : Tendsto (fun n => (δₙ n).1) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hrₙ
      (Filter.Eventually.of_forall fun n => (δₙ n).2.le)
      (Filter.Eventually.of_forall fun n => (hδₙ_small n).le)
  have hconv := lionsFullSlabMollifyConvergesLocalSequence
    U ε T hLip hK f hf φ hφ δₙ hδₙ_lim
  have hgood : ∀ᶠ n in atTop,
      eLpNorm (fun z => spacetimePhaseMollify φ (δₙ n) f z.1 z.2 - f z) 2
        ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) < ENNReal.ofReal η :=
    hconv.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hη))
  obtain ⟨n, hn⟩ := hgood.exists
  exact (not_lt_of_ge (hδₙ_spec n).2) hn

private theorem lionsFullSlabValueSourceDelta {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U)
    (u : ℝ → Phase d → ℝ) (r : ℝ × Phase d → ℝ)
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hr : MemLp r 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    {K : Set (Phase d)} (hK : IsCompact K) :
    ∀ η : ℝ, 0 < η → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : {δ : ℝ // 0 < δ}, δ.1 < δ₀ →
        eLpNorm (fun z => spacetimePhaseMollify φ δ (Function.uncurry u) z.1 z.2 -
          u z.1 z.2) 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) <
            ENNReal.ofReal η ∧
        eLpNorm (fun z => spacetimePhaseMollify φ δ r z.1 z.2 - r z) 2
          ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) < ENNReal.ofReal η := by
  intro η hη
  obtain ⟨_, hu, _, _⟩ := hgraph
  obtain ⟨δu, hδu, hEu⟩ := lionsFullSlabMollifyConvergesLocalDelta
    U ε T hLip hK (Function.uncurry u) hu φ hφ η hη
  obtain ⟨δr, hδr, hEr⟩ := lionsFullSlabMollifyConvergesLocalDelta
    U ε T hLip hK r hr φ hφ η hη
  refine ⟨min δu δr, lt_min hδu hδr, ?_⟩
  intro δ hδ
  exact ⟨hEu δ (lt_of_lt_of_le hδ (min_le_left _ _)),
    hEr δ (lt_of_lt_of_le hδ (min_le_right _ _))⟩

private def lionsFullSlabVecMollify {d : ℕ} {β : Type*}
    [NormedAddCommGroup β] [NormedSpace ℝ β]
    (φ : Phase d → ℝ) (δ : {δ : ℝ // 0 < δ})
    (f : ℝ × Phase d → β) (t : ℝ) (x : Phase d) : β :=
  ∫ y, phaseMollifier φ δ y • f (t, x - y) ∂(volume : Measure (Phase d))

private theorem lionsFullSlabVecMollifyConvergesGlobalSequence {d : ℕ}
    {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β] [CompleteSpace β]
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (f : ℝ × Phase d → β) (hf : MemLp f 2 volume)
    (δ : ℕ → {δ : ℝ // 0 < δ})
    (hδ : Tendsto (fun n => (δ n).1) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      (fun z => lionsFullSlabVecMollify φ (δ n) f z.1 z.2 - f z) 2 volume)
      atTop (𝓝 0) := by
  let η : ℕ → Phase d → ℝ := fun n => phaseMollifier φ (δ n)
  let r : ℕ → ℝ := fun n => (δ n).1
  have hprops (n : ℕ) := lionsFullSlabPhaseMollifierProperties φ hφ (δ n)
  have hlocal : ∀ K' : Set (ℝ × Phase d), IsCompact K' →
      K' ⊆ (⊤ : Opens (ℝ × Phase d)) →
        MemLp f 2 (volume.restrict K') := by
    intro K' hK' _
    exact hf.mono_measure (Measure.restrict_le_self (μ := volume) (s := K'))
  have hAI := GKEK.Internal.Std.approximateIdentity
    (A := ℝ) (E := Phase d) (F := β) (p := (2 : ℝ≥0∞))
    (by norm_num) (by norm_num) (⊤ : Opens (ℝ × Phase d)) (∅ : Set (ℝ × Phase d))
    isCompact_empty (by simp) f hlocal
  have hconv := hAI.2 η r
    (fun n => (hprops n).1)
    (fun n z => (hprops n).2.1 z)
    (fun n => (hprops n).2.2.1)
    (fun n z hz => by
      have hz' := (hprops n).2.2.2 hz
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz')
    (fun n => (δ n).2) hδ
  have hglobal := hconv.2.1 hf
  refine hglobal.congr' (Filter.Eventually.of_forall fun n => ?_)
  apply eLpNorm_congr_ae
  apply ae_of_all
  intro z
  rfl

private theorem lionsFullSlabVecMollifyConvergesLocalSequence {d : ℕ}
    {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β] [CompleteSpace β]
    (U : Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U)
    {K : Set (Phase d)} (hK : IsCompact K) (f : ℝ × Phase d → β)
    (hf : MemLp f 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : ℕ → {δ : ℝ // 0 < δ})
    (hδ : Tendsto (fun n => (δ n).1) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      (fun z => lionsFullSlabVecMollify φ (δ n) f z.1 z.2 - f z) 2
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict K))) atTop (𝓝 0) := by
  let C : Set (Phase d) := Metric.cthickening 1 K
  let D : Set (ℝ × Phase d) := Ioo (0 : ℝ) T ×ˢ C
  let fcut : ℝ × Phase d → β := D.indicator f
  have hCcompact : IsCompact C := by
    change IsCompact (Metric.cthickening 1 K)
    exact hK.cthickening
  have hfcut : MemLp fcut 2 (volume : Measure (ℝ × Phase d)) := by
    exact lionsFullSlabMemLpIndicator U ε T hLip hCcompact f hf
  have hglobal := lionsFullSlabVecMollifyConvergesGlobalSequence φ hφ fcut hfcut δ hδ
  have hD0 : MeasurableSet (Ioo (0 : ℝ) T ×ˢ K) :=
    measurableSet_Ioo.prod hK.measurableSet
  have hμeq :
      (volume.restrict (Ioo (0 : ℝ) T)).prod (volume.restrict K) =
        (volume : Measure (ℝ × Phase d)).restrict (Ioo (0 : ℝ) T ×ˢ K) := by
    rw [Measure.prod_restrict]
    rw [← Measure.volume_eq_prod ℝ (Phase d)]
  have hsmall : ∀ᶠ n in atTop, (δ n).1 < 1 :=
    hδ.eventually (Iio_mem_nhds (by norm_num))
  have hbound : ∀ᶠ n in atTop,
      eLpNorm (fun z => lionsFullSlabVecMollify φ (δ n) f z.1 z.2 - f z) 2
          ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) ≤
        eLpNorm (fun z => lionsFullSlabVecMollify φ (δ n) fcut z.1 z.2 - fcut z) 2
          (volume : Measure (ℝ × Phase d)) := by
    filter_upwards [hsmall] with n hn
    rw [hμeq]
    calc
      eLpNorm (fun z => lionsFullSlabVecMollify φ (δ n) f z.1 z.2 - f z) 2
          (volume.restrict (Ioo 0 T ×ˢ K)) =
        eLpNorm (fun z => lionsFullSlabVecMollify φ (δ n) fcut z.1 z.2 - fcut z) 2
          (volume.restrict (Ioo 0 T ×ˢ K)) := by
            apply eLpNorm_congr_ae
            filter_upwards [ae_restrict_mem hD0] with z hz
            have ht : z.1 ∈ Ioo (0 : ℝ) T := hz.1
            have hx : z.2 ∈ K := hz.2
            have hcut : fcut z = f z := by
              change (Ioo (0 : ℝ) T ×ˢ C).indicator f z = f z
              rw [Set.indicator_of_mem
                (show z ∈ Ioo (0 : ℝ) T ×ˢ C from
                  ⟨ht, Metric.self_subset_cthickening K hx⟩)]
            have hconv : lionsFullSlabVecMollify φ (δ n) fcut z.1 z.2 =
                lionsFullSlabVecMollify φ (δ n) f z.1 z.2 := by
              unfold lionsFullSlabVecMollify
              apply integral_congr_ae
              apply ae_of_all
              intro y
              by_cases hη : phaseMollifier φ (δ n) y = 0
              · simp [hη]
              · have hyts : y ∈ tsupport (phaseMollifier φ (δ n)) :=
                  subset_tsupport _ hη
                have hyball := (lionsFullSlabPhaseMollifierProperties φ hφ (δ n)).2.2.2 hyts
                have hynorm : ‖y‖ ≤ (δ n).1 := by
                  have := Metric.mem_closedBall.mp hyball
                  simpa only [dist_zero_right] using this
                have hxy : z.2 - y ∈ C := by
                  apply Metric.mem_cthickening_of_dist_le (z.2 - y) z.2 1 K hx
                  calc
                    dist (z.2 - y) z.2 = ‖y‖ := by rw [dist_eq_norm]; simp
                    _ ≤ (δ n).1 := hynorm
                    _ ≤ 1 := hn.le
                have hcuty : fcut (z.1, z.2 - y) = f (z.1, z.2 - y) := by
                  change (Ioo (0 : ℝ) T ×ˢ C).indicator f (z.1, z.2 - y) = _
                  rw [Set.indicator_of_mem
                    (show (z.1, z.2 - y) ∈ Ioo (0 : ℝ) T ×ˢ C from ⟨ht, hxy⟩)]
                simp only [hcuty]
            rw [hconv, hcut]
      _ ≤ eLpNorm (fun z => lionsFullSlabVecMollify φ (δ n) fcut z.1 z.2 - fcut z) 2
          (volume : Measure (ℝ × Phase d)) :=
        eLpNorm_mono_measure _ (Measure.restrict_le_self)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hglobal (.of_forall fun _ => zero_le) hbound

private theorem lionsFullSlabVecMollifyConvergesLocalDelta {d : ℕ}
    {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β] [CompleteSpace β]
    (U : Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U)
    {K : Set (Phase d)} (hK : IsCompact K) (f : ℝ × Phase d → β)
    (hf : MemLp f 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) :
    ∀ η : ℝ, 0 < η → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : {δ : ℝ // 0 < δ}, δ.1 < δ₀ →
        eLpNorm (fun z => lionsFullSlabVecMollify φ δ f z.1 z.2 - f z) 2
          ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) < ENNReal.ofReal η := by
  intro η hη
  by_contra hno
  push Not at hno
  let rₙ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let δₙ : ℕ → {δ : ℝ // 0 < δ} := fun n =>
    Classical.choose (hno (rₙ n) (by dsimp [rₙ]; positivity))
  have hδₙ_spec (n : ℕ) :=
    Classical.choose_spec (hno (rₙ n) (by dsimp [rₙ]; positivity))
  have hδₙ_small (n : ℕ) : (δₙ n).1 < rₙ n := (hδₙ_spec n).1
  have hrₙ : Tendsto rₙ atTop (𝓝 0) := by
    simpa [rₙ] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hδₙ_lim : Tendsto (fun n => (δₙ n).1) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hrₙ
      (Filter.Eventually.of_forall fun n => (δₙ n).2.le)
      (Filter.Eventually.of_forall fun n => (hδₙ_small n).le)
  have hconv := lionsFullSlabVecMollifyConvergesLocalSequence
    U ε T hLip hK f hf φ hφ δₙ hδₙ_lim
  have hgood : ∀ᶠ n in atTop,
      eLpNorm (fun z => lionsFullSlabVecMollify φ (δₙ n) f z.1 z.2 - f z) 2
        ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) < ENNReal.ofReal η :=
    hconv.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hη))
  obtain ⟨n, hn⟩ := hgood.exists
  exact (not_lt_of_ge (hδₙ_spec n).2) hn

private theorem lionsFullSlabVecMollifyUnweightedLocalSequence {d : ℕ}
    {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β] [CompleteSpace β]
    (T : ℝ) {K : Set (Phase d)} (hK : IsCompact K) (f : ℝ × Phase d → β)
    (hf : MemLp f 2 ((volume.restrict (Ioo 0 T)).prod
      (volume.restrict (Metric.cthickening 1 K))))
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : ℕ → {δ : ℝ // 0 < δ})
    (hδ : Tendsto (fun n => (δ n).1) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      (fun z => lionsFullSlabVecMollify φ (δ n) f z.1 z.2 - f z) 2
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict K))) atTop (𝓝 0) := by
  let C : Set (Phase d) := Metric.cthickening 1 K
  let D : Set (ℝ × Phase d) := Ioo (0 : ℝ) T ×ˢ C
  let fcut : ℝ × Phase d → β := D.indicator f
  have hCcompact : IsCompact C := by
    change IsCompact (Metric.cthickening 1 K)
    exact hK.cthickening
  have hDmeas : MeasurableSet D := measurableSet_Ioo.prod hCcompact.measurableSet
  have hfcut : MemLp fcut 2 (volume : Measure (ℝ × Phase d)) := by
    rw [memLp_indicator_iff_restrict hDmeas.nullMeasurableSet]
    have hrestrict :
        (volume : Measure (ℝ × Phase d)).restrict D =
          (volume.restrict (Ioo 0 T)).prod (volume.restrict C) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ (Phase d)]
    rw [hrestrict]
    exact hf
  have hglobal := lionsFullSlabVecMollifyConvergesGlobalSequence φ hφ fcut hfcut δ hδ
  have hD₀ : MeasurableSet (Ioo (0 : ℝ) T ×ˢ K) := measurableSet_Ioo.prod hK.measurableSet
  have hμeq :
      (volume.restrict (Ioo (0 : ℝ) T)).prod (volume.restrict K) =
        (volume : Measure (ℝ × Phase d)).restrict (Ioo (0 : ℝ) T ×ˢ K) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ (Phase d)]
  have hsmall : ∀ᶠ n in atTop, (δ n).1 < 1 :=
    hδ.eventually (Iio_mem_nhds (by norm_num))
  have hbound : ∀ᶠ n in atTop,
      eLpNorm (fun z => lionsFullSlabVecMollify φ (δ n) f z.1 z.2 - f z) 2
          ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) ≤
        eLpNorm (fun z => lionsFullSlabVecMollify φ (δ n) fcut z.1 z.2 - fcut z) 2
          (volume : Measure (ℝ × Phase d)) := by
    filter_upwards [hsmall] with n hn
    rw [hμeq]
    calc
      eLpNorm (fun z => lionsFullSlabVecMollify φ (δ n) f z.1 z.2 - f z) 2
          (volume.restrict (Ioo 0 T ×ˢ K)) =
        eLpNorm (fun z => lionsFullSlabVecMollify φ (δ n) fcut z.1 z.2 - fcut z) 2
          (volume.restrict (Ioo 0 T ×ˢ K)) := by
            apply eLpNorm_congr_ae
            filter_upwards [ae_restrict_mem hD₀] with z hz
            have ht : z.1 ∈ Ioo (0 : ℝ) T := hz.1
            have hx : z.2 ∈ K := hz.2
            have hcut : fcut z = f z := by
              change (Ioo (0 : ℝ) T ×ˢ C).indicator f z = f z
              rw [Set.indicator_of_mem
                (show z ∈ Ioo (0 : ℝ) T ×ˢ C from
                  ⟨ht, Metric.self_subset_cthickening K hx⟩)]
            have hconv : lionsFullSlabVecMollify φ (δ n) fcut z.1 z.2 =
                lionsFullSlabVecMollify φ (δ n) f z.1 z.2 := by
              unfold lionsFullSlabVecMollify
              apply integral_congr_ae
              apply ae_of_all
              intro y
              by_cases hη : phaseMollifier φ (δ n) y = 0
              · simp [hη]
              · have hyts : y ∈ tsupport (phaseMollifier φ (δ n)) :=
                  subset_tsupport _ hη
                have hyball := (lionsFullSlabPhaseMollifierProperties φ hφ (δ n)).2.2.2 hyts
                have hynorm : ‖y‖ ≤ (δ n).1 := by
                  have := Metric.mem_closedBall.mp hyball
                  simpa only [dist_zero_right] using this
                have hxy : z.2 - y ∈ C := by
                  apply Metric.mem_cthickening_of_dist_le (z.2 - y) z.2 1 K hx
                  calc
                    dist (z.2 - y) z.2 = ‖y‖ := by rw [dist_eq_norm]; simp
                    _ ≤ (δ n).1 := hynorm
                    _ ≤ 1 := hn.le
                have hcuty : fcut (z.1, z.2 - y) = f (z.1, z.2 - y) := by
                  change (Ioo (0 : ℝ) T ×ˢ C).indicator f (z.1, z.2 - y) = _
                  rw [Set.indicator_of_mem
                    (show (z.1, z.2 - y) ∈ Ioo (0 : ℝ) T ×ˢ C from ⟨ht, hxy⟩)]
                simp only [hcuty]
            rw [hconv, hcut]
      _ ≤ eLpNorm (fun z => lionsFullSlabVecMollify φ (δ n) fcut z.1 z.2 - fcut z) 2
          (volume : Measure (ℝ × Phase d)) :=
        eLpNorm_mono_measure _ (Measure.restrict_le_self)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hglobal (.of_forall fun _ => zero_le) hbound

private theorem lionsFullSlabPartialEqLineDeriv {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (i : Fin d)
    (z : ℝ × Phase d) :
    spacetimeMomentumPartial ψ i z =
      lineDeriv ℝ ψ z (0, Phase.mk 0 (EuclideanSpace.single i 1)) := by
  let e : Pos d := EuclideanSpace.single i 1
  let slice : Pos d → ℝ := fun p => ψ (z.1, Phase.mk z.2.q p)
  let direction : ℝ × Phase d := (0, Phase.mk 0 e)
  have hphase : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk z.2.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hmap : ContDiff ℝ ∞ (fun p : Pos d => (z.1, Phase.mk z.2.q p)) :=
    contDiff_const.prodMk hphase
  have hsliceCD : ContDiff ℝ ∞ slice := hψ.comp hmap
  have hslice : DifferentiableAt ℝ slice z.2.p :=
    (hsliceCD.differentiable (by simp)).differentiableAt
  have hcurve : HasDerivAt (fun t : ℝ => z.2.p + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z.2.p
  have hslice0 : z.2.p + (0 : ℝ) • e = z.2.p := by simp
  have hslice' : DifferentiableAt ℝ slice (z.2.p + (0 : ℝ) • e) := by
    simpa only [hslice0] using hslice
  have hcomp := hslice'.hasFDerivAt.comp_hasDerivAt 0 hcurve
  have hpath (t : ℝ) :
      z + t • direction = (z.1, Phase.mk z.2.q (z.2.p + t • e)) := by
    apply Prod.ext
    · simp [direction]
    · apply (WithLp.equiv 2 (Pos d × Pos d)).injective
      apply Prod.ext <;> simp [direction, Phase.mk, Phase.q, Phase.p, e,
        WithLp.ofLp_add, WithLp.ofLp_smul]
  have hline : HasDerivAt (fun t : ℝ => ψ (z + t • direction))
      (fderiv ℝ slice z.2.p e) 0 := by
    convert hcomp using 1
    · funext t
      exact congrArg ψ (hpath t)
    · simp
  change fderiv ℝ slice z.2.p e = _
  rw [← hline.deriv]
  rfl

set_option linter.style.haveILetI false in
private theorem lionsFullSlabLocallyIntegrableOfLocallyMemLp {d : ℕ}
    {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (D : Set (ℝ × Phase d)) (hD : IsOpen D) (f : ℝ × Phase d → β)
    (hf : LocallyMemLpOn volume D f) : LocallyIntegrableOn f D volume := by
  apply (locallyIntegrableOn_iff
    (hs := ⟨D, Set.univ, hD, isClosed_univ, by simp⟩)).2
  intro K hKD hK
  haveI instLionsFullSlabFiniteRestrict : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  exact (hf K hK hKD).integrable (by norm_num)

private theorem lionsFullSlabCoordinateLocallyMemLp {d : ℕ}
    (D : Set (ℝ × Phase d)) (G : ℝ × Phase d → Pos d)
    (hG : LocallyMemLpOn volume D G) (i : Fin d) :
    LocallyMemLpOn volume D (fun z => G z i) := by
  intro K hK hKD
  let coord : Pos d →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  have hcoord := (hG K hK hKD).continuousLinearMap_comp coord
  simpa [coord, EuclideanSpace.proj, PiLp.proj_apply] using hcoord

private theorem lionsFullSlabWeakMomentumLine {d : ℕ}
    (D : Set (ℝ × Phase d)) (hD : IsOpen D)
    (u : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hu : LocallyMemLpOn volume D u) (hG : LocallyMemLpOn volume D G)
    (hweak : HasWeakMomentumGradientSpacetimeOn D u G) (i : Fin d) :
    TauCeti.HasWeakLineDerivOn volume ⟨D, hD⟩ u (fun z => G z i)
      (0, Phase.mk 0 (EuclideanSpace.single i 1)) := by
  have huLoc := lionsFullSlabLocallyIntegrableOfLocallyMemLp D hD u hu
  have hGCoordMem := lionsFullSlabCoordinateLocallyMemLp D G hG i
  have hGCoordLoc := lionsFullSlabLocallyIntegrableOfLocallyMemLp D hD
    (fun z => G z i) hGCoordMem
  apply (TauCeti.hasWeakLineDerivOn_iff_testFunction (μ := volume)
    (Ω := ⟨D, hD⟩) (u := u) (u' := fun z => G z i)
    (v := (0, Phase.mk 0 (EuclideanSpace.single i 1))).2)
  refine ⟨inferInstance, huLoc, hGCoordLoc, ?_⟩
  intro ψ
  have hψ : IsSmoothCompactTimePhaseTest (ψ : ℝ × Phase d → ℝ) :=
    ⟨ψ.contDiff, ψ.hasCompactSupport⟩
  have hid := hweak.2.2.2.2 ψ hψ ψ.tsupport_subset i
  have hid' :
      ∫ z in D, lineDeriv ℝ (ψ : ℝ × Phase d → ℝ) z
        (0, Phase.mk 0 (EuclideanSpace.single i 1)) * u z ∂volume =
        -∫ z in D, ψ z * G z i ∂volume := by
    calc
      ∫ z in D, lineDeriv ℝ (ψ : ℝ × Phase d → ℝ) z
          (0, Phase.mk 0 (EuclideanSpace.single i 1)) * u z ∂volume =
          ∫ z in D, u z * spacetimeMomentumPartial
            (ψ : ℝ × Phase d → ℝ) i z ∂volume := by
        apply setIntegral_congr_fun hD.measurableSet
        intro z hz
        have hpart := lionsFullSlabPartialEqLineDeriv
          (ψ : ℝ × Phase d → ℝ) ψ.contDiff i z
        change lineDeriv ℝ (ψ : ℝ × Phase d → ℝ) z
            (0, Phase.mk 0 (EuclideanSpace.single i 1)) * u z =
          u z * spacetimeMomentumPartial (ψ : ℝ × Phase d → ℝ) i z
        rw [← hpart]
        ring
      _ = -∫ z in D, G z i * ψ z ∂volume := hid
      _ = -∫ z in D, ψ z * G z i ∂volume := by
        congr 1
        apply setIntegral_congr_fun hD.measurableSet
        intro z hz
        ring
  calc
    ∫ z, lineDeriv ℝ (ψ : ℝ × Phase d → ℝ) z
        (0, Phase.mk 0 (EuclideanSpace.single i 1)) • u z ∂volume =
        ∫ z in D, lineDeriv ℝ (ψ : ℝ × Phase d → ℝ) z
          (0, Phase.mk 0 (EuclideanSpace.single i 1)) • u z ∂volume := by
      symm
      exact TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
        ψ (0, Phase.mk 0 (EuclideanSpace.single i 1))
    _ = -∫ z in D, ψ z • (G z i) ∂volume := by
      simpa only [smul_eq_mul] using hid'
    _ = -∫ z, ψ z • (G z i) ∂volume := by
      apply congrArg Neg.neg
      exact TauCeti.setIntegral_smul_eq_integral_smul
        (μ := volume) (Ω := ⟨D, hD⟩) (w := fun z => G z i) ψ

private theorem lionsFullSlabWeakGradientAeEq {d : ℕ}
    (D : Set (ℝ × Phase d)) (hD : IsOpen D)
    (u : ℝ × Phase d → ℝ) (G₁ G₂ : ℝ × Phase d → Pos d)
    (hu : LocallyMemLpOn volume D u)
    (hG₁ : LocallyMemLpOn volume D G₁) (hG₂ : LocallyMemLpOn volume D G₂)
    (hweak₁ : HasWeakMomentumGradientSpacetimeOn D u G₁)
    (hweak₂ : HasWeakMomentumGradientSpacetimeOn D u G₂) :
    G₁ =ᵐ[volume.restrict D] G₂ := by
  have hcoord : ∀ i : Fin d,
      (fun z => G₁ z i) =ᵐ[volume.restrict D] (fun z => G₂ z i) := by
    intro i
    exact (lionsFullSlabWeakMomentumLine D hD u G₁ hu hG₁ hweak₁ i).ae_eq
      (lionsFullSlabWeakMomentumLine D hD u G₂ hu hG₂ hweak₂ i)
  filter_upwards [ae_all_iff.2 hcoord] with z hz
  ext i
  exact hz i

private theorem lionsFullSlabGradientBoundOnCompact {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U)
    {K : Set (Phase d)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖gradient U x.q‖ ≤ C := by
  let Q : Set (Pos d) := (fun x : Phase d => x.q) '' K
  have hq : Continuous (fun x : Phase d => x.q) := by
    change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).1)
    fun_prop
  have hQcompact : IsCompact Q := hK.image hq
  let Qext : Set (Pos d) := Metric.cthickening 1 Q
  have hQextcompact : IsCompact Qext := by
    change IsCompact (Metric.cthickening 1 Q)
    exact hQcompact.cthickening
  obtain ⟨C, hUlip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    hQextcompact (hLip.locallyLipschitzOn (s := Qext))
  refine ⟨C, C.2, ?_⟩
  intro x hx
  have hqx : x.q ∈ Q := ⟨x, hx, rfl⟩
  have hqInterior : x.q ∈ interior Qext := by
    apply Metric.thickening_subset_interior_cthickening
    apply Metric.mem_thickening_iff.mpr
    refine ⟨x.q, hqx, ?_⟩
    norm_num [Qext]
  have hUlipInterior : LipschitzOnWith C U (interior Qext) :=
    hUlip.mono interior_subset
  have hderiv := norm_fderiv_le_of_lipschitzOn ℝ
    (isOpen_interior.mem_nhds hqInterior) hUlipInterior
  calc
    ‖gradient U x.q‖ = ‖fderiv ℝ U x.q‖ := by
      rw [gradient]
      exact (InnerProductSpace.toDual ℝ (Pos d)).symm.norm_map _
    _ ≤ C := hderiv

private theorem lionsFullSlabForceFieldLocalMemLp {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U)
    (u : ℝ → Phase d → ℝ) (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    {K : Set (Phase d)} (hK : IsCompact K) :
    MemLp (fun z : ℝ × Phase d => Function.uncurry u z • gradient U z.2.q) 2
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) := by
  obtain ⟨_, hu, _, _⟩ := hgraph
  have huLocal := lionsFullSlabWeightedLocalMemLp U ε T hLip hK
    (Function.uncurry u) hu
  obtain ⟨C, hC, hgradBound⟩ := lionsFullSlabGradientBoundOnCompact U hLip hK
  have hq : Measurable (fun z : ℝ × Phase d => z.2.q) := by
    change Measurable (fun z : ℝ × WithLp 2 (Pos d × Pos d) => (WithLp.ofLp z.2).1)
    fun_prop
  have hgradMeas : Measurable (fun q : Pos d => gradient U q) := by
    change Measurable (fun q => (InnerProductSpace.toDual ℝ (Pos d)).symm
      (fderiv ℝ U q))
    exact ((InnerProductSpace.toDual ℝ (Pos d)).symm.continuous.measurable).comp
      (measurable_fderiv ℝ U)
  have hgradMeas' : Measurable (fun z : ℝ × Phase d => gradient U z.2.q) :=
    hgradMeas.comp hq
  have hforceMeas : AEStronglyMeasurable
      (fun z : ℝ × Phase d => Function.uncurry u z • gradient U z.2.q)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) := by
    exact huLocal.aestronglyMeasurable.smul hgradMeas'.aestronglyMeasurable
  have hmajorant : MemLp (fun z : ℝ × Phase d => C * |Function.uncurry u z|) 2
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) := by
    have hnorm : MemLp (fun z : ℝ × Phase d => |Function.uncurry u z|) 2
        ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) := by
      exact huLocal.norm
    exact hnorm.const_mul C
  apply hmajorant.mono' hforceMeas
  have hμeq :
      (volume.restrict (Ioo 0 T)).prod (volume.restrict K) =
        (volume : Measure (ℝ × Phase d)).restrict (Ioo 0 T ×ˢ K) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ (Phase d)]
  have hmem : ∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod (volume.restrict K)),
      z ∈ Ioo 0 T ×ˢ K := by
    rw [hμeq]
    exact ae_restrict_mem (measurableSet_Ioo.prod hK.measurableSet)
  filter_upwards [hmem] with z hz
  rw [norm_smul, Real.norm_eq_abs]
  calc
    |Function.uncurry u z| * ‖gradient U z.2.q‖ ≤
        |Function.uncurry u z| * C :=
          mul_le_mul_of_nonneg_left (hgradBound z.2 hz.2) (abs_nonneg _)
    _ = C * |Function.uncurry u z| := mul_comm _ _

private theorem lionsFullSlabForceCommutatorDecomp {d : ℕ}
    (U : Pos d → ℝ) (φ : Phase d → ℝ) (δ : {δ : ℝ // 0 < δ})
    (u : ℝ → Phase d → ℝ) (t : ℝ) (x : Phase d) :
    forceCommutator U φ δ (Function.uncurry u) t x =
      (spacetimePhaseMollify φ δ (Function.uncurry u) t x - u t x) • gradient U x.q +
        (Function.uncurry u (t, x) • gradient U x.q) -
          lionsFullSlabVecMollify φ δ
            (fun z : ℝ × Phase d => Function.uncurry u z • gradient U z.2.q) t x := by
  let g : ℝ × Phase d → Pos d := fun z => Function.uncurry u z • gradient U z.2.q
  have hconv :
      (∫ y, (Function.uncurry u (t, y) * phaseMollifier φ δ (x - y)) • gradient U y.q
        ∂(volume : Measure (Phase d))) = lionsFullSlabVecMollify φ δ g t x := by
    have hchange := integral_sub_left_eq_self
      (fun y : Phase d => phaseMollifier φ δ y • g (t, x - y))
      (volume : Measure (Phase d)) x
    calc
      (∫ y, (Function.uncurry u (t, y) * phaseMollifier φ δ (x - y)) • gradient U y.q
          ∂(volume : Measure (Phase d))) =
        ∫ y, phaseMollifier φ δ (x - y) • g (t, y) ∂(volume : Measure (Phase d)) := by
          apply integral_congr_ae
          apply ae_of_all
          intro y
          simp [g, smul_smul, mul_comm]
      _ = lionsFullSlabVecMollify φ δ g t x := by
        simpa [lionsFullSlabVecMollify, g] using hchange
  have huconv : spacetimePhaseMollify φ δ (Function.uncurry u) t x =
      ∫ y, phaseMollifier φ δ y * Function.uncurry u (t, x - y)
        ∂(volume : Measure (Phase d)) := by
    exact lionsFullSlabMollifySwap φ δ (fun y => Function.uncurry u (t, y)) x
  rw [forceCommutator, huconv, hconv]
  simp [g, Function.uncurry, sub_smul]

private theorem lionsFullSlabVecMollifyUnweightedLocalDelta {d : ℕ}
    {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β] [CompleteSpace β]
    (T : ℝ) {K : Set (Phase d)} (hK : IsCompact K) (f : ℝ × Phase d → β)
    (hf : MemLp f 2 ((volume.restrict (Ioo 0 T)).prod
      (volume.restrict (Metric.cthickening 1 K))))
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) :
    ∀ η : ℝ, 0 < η → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : {δ : ℝ // 0 < δ}, δ.1 < δ₀ →
        eLpNorm (fun z => lionsFullSlabVecMollify φ δ f z.1 z.2 - f z) 2
          ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) < ENNReal.ofReal η := by
  intro η hη
  by_contra hno
  push Not at hno
  let rₙ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let δₙ : ℕ → {δ : ℝ // 0 < δ} := fun n =>
    Classical.choose (hno (rₙ n) (by dsimp [rₙ]; positivity))
  have hδₙ_spec (n : ℕ) :=
    Classical.choose_spec (hno (rₙ n) (by dsimp [rₙ]; positivity))
  have hδₙ_small (n : ℕ) : (δₙ n).1 < rₙ n := (hδₙ_spec n).1
  have hrₙ : Tendsto rₙ atTop (𝓝 0) := by
    simpa [rₙ] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hδₙ_lim : Tendsto (fun n => (δₙ n).1) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hrₙ
      (Filter.Eventually.of_forall fun n => (δₙ n).2.le)
      (Filter.Eventually.of_forall fun n => (hδₙ_small n).le)
  have hconv := lionsFullSlabVecMollifyUnweightedLocalSequence
    T hK f hf φ hφ δₙ hδₙ_lim
  have hgood : ∀ᶠ n in atTop,
      eLpNorm (fun z => lionsFullSlabVecMollify φ (δₙ n) f z.1 z.2 - f z) 2
        ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) < ENNReal.ofReal η :=
    hconv.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hη))
  obtain ⟨n, hn⟩ := hgood.exists
  exact (not_lt_of_ge (hδₙ_spec n).2) hn

private theorem lionsFullSlabGraphGradientMemLp {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U)
    (u : ℝ → Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hG : HasWeakMomentumGradientSpacetimeOn
      (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (Phase d))) (Function.uncurry u) G) :
    MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
  obtain ⟨G₀, hu, hG₀, hweak₀⟩ := hgraph
  let D : Set (ℝ × Phase d) := Ioo (0 : ℝ) T ×ˢ Set.univ
  have hD : IsOpen D := isOpen_Ioo.prod isOpen_univ
  have huLoc := lionsFullSlabLocalOfWeightedMemLp U ε T hLip
    (Function.uncurry u) hu
  have hG₀Loc := lionsFullSlabLocalOfWeightedMemLp U ε T hLip G₀ hG₀
  have hG₁Loc : LocallyMemLpOn volume D G := by
    simpa [D] using hG.2.2.2.1
  have hG₀Loc' : LocallyMemLpOn volume D G₀ := by
    simpa [D] using hG₀Loc
  have hweak₀' : HasWeakMomentumGradientSpacetimeOn D
      (Function.uncurry u) G₀ := by
    simpa [D] using hweak₀
  have hweak' : HasWeakMomentumGradientSpacetimeOn D
      (Function.uncurry u) G := by
    simpa [D] using hG
  have hae := lionsFullSlabWeakGradientAeEq D hD (Function.uncurry u) G₀ G
    huLoc hG₀Loc' hG₁Loc hweak₀' hweak'
  have hgibbsAC : GKEK.gibbs U ε ≪ (volume : Measure (Phase d)) := by
    rw [GKEK.gibbs]
    exact withDensity_absolutelyContinuous _ _
  have hproductAC :
      (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε) ≪
        (volume : Measure (ℝ × Phase d)).restrict D := by
    have hprod := Measure.AbsolutelyContinuous.prod
      (Measure.AbsolutelyContinuous.rfl :
        volume.restrict (Ioo 0 T) ≪ volume.restrict (Ioo 0 T))
      hgibbsAC
    have hmeasure :
        (volume.restrict (Ioo 0 T)).prod (volume : Measure (Phase d)) =
          (volume : Measure (ℝ × Phase d)).restrict D := by
      dsimp [D]
      rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod ℝ (Phase d)]
    rw [hmeasure] at hprod
    exact hprod
  have haeWeighted := hae.filter_mono hproductAC.ae_le
  exact (memLp_congr_ae haeWeighted).1 hG₀

private theorem lionsFullSlabForceCommutatorLocalDelta {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U)
    (u : ℝ → Phase d → ℝ) (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    {K : Set (Phase d)} (hK : IsCompact K)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) :
    ∀ η : ℝ, 0 < η → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : {δ : ℝ // 0 < δ}, δ.1 < δ₀ →
        eLpNorm (fun z => ‖forceCommutator U φ δ (Function.uncurry u) z.1 z.2‖) 2
          ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) < ENNReal.ofReal η := by
  intro η hη
  obtain ⟨C, hC, hgrad⟩ := lionsFullSlabGradientBoundOnCompact U hLip hK
  let g : ℝ × Phase d → Pos d :=
    fun z => Function.uncurry u z • gradient U z.2.q
  have hg := lionsFullSlabForceFieldLocalMemLp U ε T hLip u hgraph
    (K := Metric.cthickening 1 K) hK.cthickening
  have hcutg : MemLp g 2 ((volume.restrict (Ioo 0 T)).prod
      (volume.restrict (Metric.cthickening 1 K))) := by
    simpa [g] using hg
  obtain ⟨_, huGraph, _, _⟩ := hgraph
  let α : ℝ := η / (2 * (C + 1))
  have hα : 0 < α := by
    dsimp [α]
    positivity
  obtain ⟨δu, hδu, hu⟩ := lionsFullSlabMollifyConvergesLocalDelta
    U ε T hLip hK (Function.uncurry u)
    huGraph φ hφ α hα
  obtain ⟨δg, hδg, hgconv⟩ := lionsFullSlabVecMollifyUnweightedLocalDelta
    T hK g hcutg φ hφ α hα
  refine ⟨min δu δg, lt_min hδu hδg, ?_⟩
  intro δ hδ
  have huδ := hu δ (lt_of_lt_of_le hδ (min_le_left _ _))
  have hgδ := hgconv δ (lt_of_lt_of_le hδ (min_le_right _ _))
  let μ := (volume.restrict (Ioo 0 T)).prod (volume.restrict K)
  let a : ℝ × Phase d → Pos d := fun z =>
    (spacetimePhaseMollify φ δ (Function.uncurry u) z.1 z.2 - Function.uncurry u z) •
      gradient U z.2.q
  let b : ℝ × Phase d → Pos d := fun z =>
    g z - lionsFullSlabVecMollify φ δ g z.1 z.2
  have hμeq : μ = (volume : Measure (ℝ × Phase d)).restrict (Ioo 0 T ×ˢ K) := by
    simp only [μ, Measure.prod_restrict]
    rw [← Measure.volume_eq_prod ℝ (Phase d)]
  have hmemK : ∀ᵐ z ∂μ, z.2 ∈ K := by
    rw [hμeq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hK.measurableSet)] with z hz
    exact hz.2
  have hdecomp (z : ℝ × Phase d) :
      forceCommutator U φ δ (Function.uncurry u) z.1 z.2 = a z + b z := by
    simpa [a, b, g, Function.uncurry, sub_smul] using
      lionsFullSlabForceCommutatorDecomp U φ δ u z.1 z.2
  have hgradMeas : Measurable (fun z : ℝ × Phase d => gradient U z.2.q) := by
    have hq : Measurable (fun z : ℝ × Phase d => z.2.q) := by
      change Measurable (fun z : ℝ × WithLp 2 (Pos d × Pos d) => (WithLp.ofLp z.2).1)
      fun_prop
    have hgrad' : Measurable (fun q : Pos d => gradient U q) := by
      change Measurable (fun q => (InnerProductSpace.toDual ℝ (Pos d)).symm
        (fderiv ℝ U q))
      exact ((InnerProductSpace.toDual ℝ (Pos d)).symm.continuous.measurable).comp
        (measurable_fderiv ℝ U)
    exact hgrad'.comp hq
  have ha : eLpNorm (fun z => ‖a z‖) 2 μ ≤
      ENNReal.ofReal C * eLpNorm
        (fun z => spacetimePhaseMollify φ δ (Function.uncurry u) z.1 z.2 -
          Function.uncurry u z) 2 μ := by
    let e : ℝ × Phase d → ℝ := fun z =>
      spacetimePhaseMollify φ δ (Function.uncurry u) z.1 z.2 - Function.uncurry u z
    have he : AEStronglyMeasurable e μ := by
      apply aestronglyMeasurable_of_eLpNorm_ne_top
      exact (ne_of_lt (lt_trans (by simpa [e, μ] using huδ) ENNReal.ofReal_lt_top))
    have haVecMeas : AEStronglyMeasurable a μ := by
      change AEStronglyMeasurable (fun z => e z • gradient U z.2.q) μ
      exact he.smul hgradMeas.aestronglyMeasurable
    have haMeas : AEStronglyMeasurable (fun z => ‖a z‖) μ := haVecMeas.norm
    have hmono : eLpNorm (fun z => ‖a z‖) 2 μ ≤ eLpNorm (C • e) 2 μ := by
      apply eLpNorm_mono_ae haMeas
      filter_upwards [hmemK] with z hz
      have hpoint : ‖a z‖ ≤ ‖C • e z‖ := by
        calc
          ‖a z‖ = |e z| * ‖gradient U z.2.q‖ := by
            simp [a, e, norm_smul, Real.norm_eq_abs]
          _ ≤ |e z| * C :=
            mul_le_mul_of_nonneg_left (hgrad z.2 hz) (abs_nonneg _)
          _ = C * |e z| := by ring
          _ = ‖C • e z‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC, Real.norm_eq_abs]
      have hpoint' : ‖a z‖ ≤ ‖(C • e) z‖ := by
        simpa only [Pi.smul_apply] using hpoint
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hpoint'
    calc
      eLpNorm (fun z => ‖a z‖) 2 μ ≤ eLpNorm (C • e) 2 μ := hmono
      _ ≤ ‖C‖ₑ * eLpNorm e 2 μ := eLpNorm_const_smul_le
      _ = ENNReal.ofReal C * eLpNorm
          (fun z => spacetimePhaseMollify φ δ (Function.uncurry u) z.1 z.2 -
            Function.uncurry u z) 2 μ := by
        rw [Real.eNorm_of_nonneg hC, ENNReal.ofReal_eq_coe_nnreal hC]
  have hbMeas : AEStronglyMeasurable b μ := by
    have he : AEStronglyMeasurable
        (fun z => lionsFullSlabVecMollify φ δ g z.1 z.2 - g z) μ := by
      apply aestronglyMeasurable_of_eLpNorm_ne_top
      exact (ne_of_lt (lt_trans (by simpa [μ] using hgδ) ENNReal.ofReal_lt_top))
    have hfun : b = fun z => -(lionsFullSlabVecMollify φ δ g z.1 z.2 - g z) := by
      funext z
      simp [b]
    rw [hfun]
    exact he.neg
  have hb : eLpNorm (fun z => ‖b z‖) 2 μ ≤
      eLpNorm (fun z => lionsFullSlabVecMollify φ δ g z.1 z.2 - g z) 2 μ := by
    apply eLpNorm_mono_ae hbMeas.norm
    filter_upwards [] with z
    simp [b, norm_sub_rev]
  have htriangle : eLpNorm (fun z => ‖a z + b z‖) 2 μ ≤
      eLpNorm (fun z => ‖a z‖) 2 μ + eLpNorm (fun z => ‖b z‖) 2 μ := by
    have haVecMeas : AEStronglyMeasurable a μ := by
      have he : AEStronglyMeasurable
          (fun z => spacetimePhaseMollify φ δ (Function.uncurry u) z.1 z.2 -
            Function.uncurry u z) μ := by
        apply aestronglyMeasurable_of_eLpNorm_ne_top
        exact ne_of_lt (lt_trans huδ ENNReal.ofReal_lt_top)
      change AEStronglyMeasurable
        (fun z => (spacetimePhaseMollify φ δ (Function.uncurry u) z.1 z.2 -
          Function.uncurry u z) • gradient U z.2.q) μ
      exact he.smul hgradMeas.aestronglyMeasurable
    have hnormMeas : AEStronglyMeasurable (fun z => ‖a z + b z‖) μ :=
      (haVecMeas.add hbMeas).norm
    calc
      eLpNorm (fun z => ‖a z + b z‖) 2 μ ≤
          eLpNorm (fun z => ‖a z‖ + ‖b z‖) 2 μ := by
        apply eLpNorm_mono_ae hnormMeas
        filter_upwards [] with z
        change |‖a z + b z‖| ≤ |‖a z‖ + ‖b z‖|
        rw [abs_of_nonneg (norm_nonneg _),
          abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact norm_add_le (a z) (b z)
      _ = eLpNorm ((fun z => ‖a z‖) + fun z => ‖b z‖) 2 μ := by rfl
      _ ≤ eLpNorm (fun z => ‖a z‖) 2 μ + eLpNorm (fun z => ‖b z‖) 2 μ :=
        eLpNorm_add_le (p := (2 : ℝ≥0∞)) (μ := μ) (by norm_num)
  have hforce : eLpNorm
      (fun z => ‖forceCommutator U φ δ (Function.uncurry u) z.1 z.2‖) 2 μ ≤
        eLpNorm (fun z => ‖a z‖) 2 μ + eLpNorm (fun z => ‖b z‖) 2 μ := by
    rw [show (fun z => ‖forceCommutator U φ δ (Function.uncurry u) z.1 z.2‖) =
      (fun z => ‖a z + b z‖) by funext z; rw [hdecomp]]
    exact htriangle
  calc
    eLpNorm (fun z => ‖forceCommutator U φ δ (Function.uncurry u) z.1 z.2‖) 2 μ ≤
        ENNReal.ofReal C * eLpNorm
          (fun z => spacetimePhaseMollify φ δ (Function.uncurry u) z.1 z.2 -
            Function.uncurry u z) 2 μ +
          eLpNorm (fun z => lionsFullSlabVecMollify φ δ g z.1 z.2 - g z) 2 μ :=
      hforce.trans (add_le_add ha hb)
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal α + ENNReal.ofReal α :=
      by gcongr
    _ < ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ C), ← ENNReal.ofReal_add (by positivity : 0 ≤ C * α) (by positivity : 0 ≤ α)]
      have hreal : C * α + α < η := by
        dsimp [α]
        have hden : 0 < 2 * (C + 1) := by positivity
        field_simp
        nlinarith [hC]
      exact (ENNReal.ofReal_lt_ofReal_iff hη).2 hreal

private theorem lionsFullSlabSignedKernelL2Estimate {d : ℕ}
    (f : ℝ × Phase d → ℝ) (hf : MemLp f 2 (volume : Measure (ℝ × Phase d)))
    (k : Phase d → ℝ) (hk : AEStronglyMeasurable k (volume : Measure (Phase d)))
    (hki : Integrable k (volume : Measure (Phase d)))
    (C₀ α : ℝ)
    (hL1 : ∫ y, |k y| ∂(volume : Measure (Phase d)) ≤ C₀)
    (hnear : ∀ y ∈ tsupport k,
      eLpNorm (fun z => f (z.1, z.2 - y) - f z) 2
        (volume : Measure (ℝ × Phase d)) < ENNReal.ofReal α) :
    eLpNorm (fun z => ∫ y, (f (z.1, z.2 - y) - f z) * k y
      ∂(volume : Measure (Phase d))) 2 (volume : Measure (ℝ × Phase d)) ≤
      ENNReal.ofReal C₀ * ENNReal.ofReal α := by
  let μQ : Measure (ℝ × Phase d) := volume
  let ν : Measure (Phase d) := volume
  let F : ℝ × Phase d → Phase d → ℝ≥0∞ := fun z y =>
    ENNReal.ofReal |k y| * ‖f (z.1, z.2 - y) - f z‖ₑ
  let B : ℝ × Phase d → ℝ≥0∞ := fun z => ∫⁻ y, F z y ∂ν
  let H : (ℝ × Phase d) × Phase d → ℝ := fun p =>
    f (p.1.1, p.1.2 - p.2) - f p.1
  have hshear : MeasurePreserving
      (fun p : (ℝ × Phase d) × Phase d => ((p.1.1, p.1.2 - p.2), p.2))
      ((μQ.prod ν)) ((μQ.prod ν)) := by
    have hAssoc := measurePreserving_prodAssoc (volume : Measure ℝ)
      (volume : Measure (Phase d)) (volume : Measure (Phase d))
    have hMiddle : MeasurePreserving
        (fun p : ℝ × (Phase d × Phase d) =>
          (p.1, (p.2.1 - p.2.2, p.2.2)))
        ((volume : Measure ℝ).prod (volume.prod volume))
        ((volume : Measure ℝ).prod (volume.prod volume)) :=
      (MeasurePreserving.id volume).prod (measurePreserving_sub_prod volume volume)
    have hcomp := hAssoc.symm.comp (hMiddle.comp hAssoc)
    convert hcomp using 1
    ext ⟨⟨t, x⟩, y⟩
    all_goals simp [Function.comp_apply, MeasurableEquiv.prodAssoc]
  have hshift : QuasiMeasurePreserving
      (fun p : (ℝ × Phase d) × Phase d => (p.1.1, p.1.2 - p.2))
      (μQ.prod ν) μQ := by
    have h := Measure.quasiMeasurePreserving_fst.comp hshear.quasiMeasurePreserving
    convert h using 1
    ext ⟨⟨t, x⟩, y⟩ <;> simp [Function.comp_apply]
  have hproj : QuasiMeasurePreserving
      (fun p : (ℝ × Phase d) × Phase d => p.1) (μQ.prod ν) μQ :=
    Measure.quasiMeasurePreserving_fst
  have hH : AEStronglyMeasurable H (μQ.prod ν) := by
    have h₁ : AEStronglyMeasurable
        (fun p : (ℝ × Phase d) × Phase d => f (p.1.1, p.1.2 - p.2))
        (μQ.prod ν) := by
      have h := hf.aestronglyMeasurable.comp_quasiMeasurePreserving hshift
      convert h using 1
      ext ⟨⟨t, x⟩, y⟩
      rfl
    have h₂ : AEStronglyMeasurable
        (fun p : (ℝ × Phase d) × Phase d => f p.1) (μQ.prod ν) := by
      have h := hf.aestronglyMeasurable.comp_quasiMeasurePreserving hproj
      convert h using 1
      ext ⟨⟨t, x⟩, y⟩
      rfl
    exact h₁.sub h₂
  have hk' : AEMeasurable
      (fun p : (ℝ × Phase d) × Phase d => ENNReal.ofReal |k p.2|) (μQ.prod ν) := by
    have h := hk.eNorm.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd :
        QuasiMeasurePreserving Prod.snd (μQ.prod ν) ν)
    convert h using 1
    ext p
    simp [Real.eNorm_eq_ofReal_abs]
  have hF : AEMeasurable (Function.uncurry F) (μQ.prod ν) := by
    change AEMeasurable
      (fun p : (ℝ × Phase d) × Phase d =>
        ENNReal.ofReal |k p.2| * ‖H p‖ₑ) (μQ.prod ν)
    exact hk'.mul hH.eNorm
  have hB : AEStronglyMeasurable B μQ :=
    hF.lintegral_prod_right'.aestronglyMeasurable
  have hcomm : AEStronglyMeasurable
      (fun z : ℝ × Phase d => ∫ y, H (z, y) * k y ∂ν) μQ := by
    have hprod : AEStronglyMeasurable
        (Function.uncurry fun z : ℝ × Phase d => fun y : Phase d => H (z,y) * k y)
        (μQ.prod ν) := by
      change AEStronglyMeasurable
        (fun p : (ℝ × Phase d) × Phase d => H p * k p.2) (μQ.prod ν)
      exact hH.mul (hk.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    exact hprod.integral_prod_right'
  have hmink := TauCeti.lintegral_Lp_lintegral_le
    (f := F) hF (p := (2 : ℝ)) (by norm_num)
  obtain ⟨Fm, hFm, hFae⟩ := hF
  have hFsection : ∀ᵐ y ∂ν, ∀ᵐ z ∂μQ, Fm (z,y) = F z y := by
    have hsw := (Measure.measurePreserving_swap (μ := ν) (ν := μQ)).quasiMeasurePreserving.ae hFae
    have hswap : ∀ᵐ p ∂(ν.prod μQ), F p.2 p.1 = Fm (p.2,p.1) := by
      filter_upwards [hsw] with p hp
      rcases p with ⟨y, z⟩
      simpa [Function.uncurry] using hp
    filter_upwards [Measure.ae_ae_of_ae_prod hswap] with y hy
    exact hy.mono fun z hz => hz.symm
  obtain ⟨Hm, hHm, hHae⟩ := hH.aemeasurable
  have hHsection : ∀ᵐ y ∂ν, ∀ᵐ z ∂μQ, Hm (z,y) = H (z,y) := by
    have hsw := (Measure.measurePreserving_swap (μ := ν) (ν := μQ)).quasiMeasurePreserving.ae hHae
    have hswap : ∀ᵐ p ∂(ν.prod μQ), H (p.2,p.1) = Hm (p.2,p.1) := by
      filter_upwards [hsw] with p hp
      rcases p with ⟨y, z⟩
      simpa using hp
    filter_upwards [Measure.ae_ae_of_ae_prod hswap] with y hy
    exact hy.mono fun z hz => hz.symm
  have hMinkowski : eLpNorm B 2 μQ ≤
      ∫⁻ y, ENNReal.ofReal |k y| *
        eLpNorm (fun z => f (z.1, z.2 - y) - f z) 2 μQ ∂ν := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hB]
    change (∫⁻ z, (∫⁻ y, F z y ∂ν) ^ (2 : ℝ) ∂μQ) ^ (1 / (2 : ℝ)) ≤ _
    calc
      (∫⁻ z, (∫⁻ y, F z y ∂ν) ^ (2 : ℝ) ∂μQ) ^ (1 / (2 : ℝ)) ≤
          ∫⁻ y, (∫⁻ z, F z y ^ (2 : ℝ) ∂μQ) ^ (1 / (2 : ℝ)) ∂ν := hmink
      _ = ∫⁻ y, ENNReal.ofReal |k y| *
          eLpNorm (fun z => f (z.1, z.2 - y) - f z) 2 μQ ∂ν := by
        apply lintegral_congr_ae
        filter_upwards [hFsection, hHsection] with y hFyEq hHyEq
        have hFy : AEStronglyMeasurable (fun z => F z y) μQ := by
          have hm : AEStronglyMeasurable (fun z : ℝ × Phase d => Fm (z,y)) μQ :=
            (hFm.comp (measurable_prodMk_right (y := y))).aestronglyMeasurable
          have hEq : (fun z : ℝ × Phase d => Fm (z,y)) =ᵐ[μQ] (fun z => F z y) := by
            filter_upwards [hFyEq] with z hz
            exact hz
          exact hm.congr hEq
        have hEqNorm : (∫⁻ z, F z y ^ (2 : ℝ) ∂μQ) ^ (1 / (2 : ℝ)) =
            eLpNorm (fun z => F z y) 2 μQ := by
          simpa using (eLpNorm_eq_lintegral_rpow_eNorm_toReal
            (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) hFy).symm
        have hdiff : AEStronglyMeasurable
            (fun z => f (z.1, z.2 - y) - f z) μQ := by
          have hm : AEStronglyMeasurable (fun z : ℝ × Phase d => Hm (z,y)) μQ :=
            (hHm.comp (measurable_prodMk_right (y := y))).aestronglyMeasurable
          have hEq : (fun z : ℝ × Phase d => Hm (z,y)) =ᵐ[μQ] (fun z => H (z,y)) := by
            filter_upwards [hHyEq] with z hz
            exact hz
          exact hm.congr hEq
        have hscale : eLpNorm (fun z => F z y) 2 μQ =
            ENNReal.ofReal |k y| * eLpNorm
              (fun z => f (z.1, z.2 - y) - f z) 2 μQ := by
          change eLpNorm (fun z => ENNReal.ofReal |k y| *
            ‖f (z.1, z.2 - y) - f z‖ₑ) 2 μQ = _
          rw [eLpNorm_const_mul_ennreal hdiff.eNorm.aestronglyMeasurable,
            eLpNorm_eNorm _ hdiff]
        rw [hEqNorm, hscale]
  have hbound : ∀ᵐ z ∂μQ,
      ‖∫ y, H (z,y) * k y ∂ν‖ₑ ≤ B z := by
    filter_upwards [] with z
    calc
      ‖∫ y, H (z,y) * k y ∂ν‖ₑ ≤ ∫⁻ y, ‖H (z,y) * k y‖ₑ ∂ν :=
        eNorm_integral_le_lintegral_eNorm _
      _ = B z := by
        apply lintegral_congr_ae
        filter_upwards [] with y
        simp [F, H, mul_comm, Real.eNorm_eq_ofReal_abs]
  have hmono : eLpNorm
      (fun z : ℝ × Phase d => ∫ y, H (z,y) * k y ∂ν) 2 μQ ≤ eLpNorm B 2 μQ :=
    eLpNorm_mono_eNorm_ae hcomm hbound
  calc
    eLpNorm (fun z : ℝ × Phase d => ∫ y, H (z,y) * k y ∂ν) 2 μQ ≤ eLpNorm B 2 μQ := hmono
    _ ≤ ∫⁻ y, ENNReal.ofReal |k y| *
        eLpNorm (fun z => f (z.1, z.2 - y) - f z) 2 μQ ∂ν := hMinkowski
    _ ≤ ENNReal.ofReal α * ∫⁻ y, ENNReal.ofReal |k y| ∂ν := by
      have hA : AEMeasurable (fun y : Phase d => ENNReal.ofReal |k y|) ν := by
        convert hk.eNorm using 1
        funext y
        simp [Real.eNorm_eq_ofReal_abs]
      rw [← lintegral_const_mul'' (ENNReal.ofReal α) hA]
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ tsupport k
      · have hn := hnear y hy
        calc
          ENNReal.ofReal |k y| * eLpNorm
              (fun z => f (z.1, z.2 - y) - f z) 2 μQ ≤
              ENNReal.ofReal |k y| * ENNReal.ofReal α :=
            mul_le_mul_of_nonneg_left hn.le (by positivity)
          _ = ENNReal.ofReal α * ENNReal.ofReal |k y| := by ring
      · have hk0 : k y = 0 := by
          by_contra hne
          exact hy (subset_tsupport k hne)
        simp [hk0]
    _ ≤ ENNReal.ofReal α * ENNReal.ofReal C₀ := by
      gcongr
      rw [← ofReal_integral_eq_lintegral_ofReal hki.abs
        (ae_of_all _ (fun y => abs_nonneg (k y)))]
      exact ENNReal.ofReal_le_ofReal hL1
    _ = ENNReal.ofReal C₀ * ENNReal.ofReal α := by ring

private theorem lionsFullSlabKineticCommutatorDelta {d : ℕ}
    (U : Pos d → ℝ) (γ ε T : ℝ) (hLip : LocallyLipschitz U)
    (u : ℝ → Phase d → ℝ)
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    {K : Set (Phase d)} (hK : IsCompact K) :
    ∀ η : ℝ, 0 < η → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : {δ : ℝ // 0 < δ}, δ.1 < δ₀ →
        eLpNorm (fun z => commutator (Function.uncurry u) .forward γ φ δ z.1 z.2) 2
          ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) < ENNReal.ofReal η := by
  intro η hη
  rcases hgraph with ⟨G, hu, hG, hweak⟩
  let C : Set (Phase d) := Metric.cthickening 1 K
  let D : Set (ℝ × Phase d) := Ioo (0 : ℝ) T ×ˢ C
  let f : ℝ × Phase d → ℝ := (Ioo (0 : ℝ) T ×ˢ C).indicator (Function.uncurry u)
  have hC : IsCompact C := by
    change IsCompact (Metric.cthickening 1 K)
    exact hK.cthickening
  have hf : MemLp f 2 (volume : Measure (ℝ × Phase d)) := by
    exact lionsFullSlabMemLpIndicator U ε T hLip hC (Function.uncurry u) hu
  have htrans := GKEK.Internal.Std.approximateIdentity_globalTranslation
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) f hf
  obtain ⟨C₀, hC₀, hL1⟩ := commutatorKernel_uniformL1 γ φ hφ
  let α : ℝ := η / (C₀ + 1)
  have hα : 0 < α := by dsimp [α]; positivity
  have hnearEvent := htrans.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hα))
  obtain ⟨r, hr, hnear⟩ := Metric.eventually_nhds_iff.mp hnearEvent
  have hδ₀ : 0 < min 1 r := lt_min zero_lt_one hr
  refine ⟨min 1 r, hδ₀, ?_⟩
  intro δ hδ
  let k : Phase d → ℝ := commutatorKernel .forward γ φ δ
  have hksupport : tsupport k ⊆ Metric.closedBall 0 δ.1 := by
    simpa [k] using commutatorKernel_support .forward γ φ hφ δ
  have hkcont : Continuous k := by
    have hφδ := (lionsFullSlabPhaseMollifierProperties φ hφ δ).1
    have hgrad : Continuous (gradient (phaseMollifier φ δ)) := by
      change Continuous ((InnerProductSpace.toDual ℝ (Phase d)).symm ∘
        fderiv ℝ (phaseMollifier φ δ))
      exact (InnerProductSpace.toDual ℝ (Phase d)).symm.continuous.comp
        (hφδ.continuous_fderiv (by simp))
    have hmk : Continuous (fun z : Pos d × Pos d => Phase.mk z.1 z.2) := by
      change Continuous ((WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm)
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm.continuous
    have hp : Continuous (fun x : Phase d => x.p) := by
      change Continuous (WithLp.snd (p := (2 : ℝ≥0∞)) (α := Pos d) (β := Pos d))
      exact WithLp.continuous_snd 2 (Pos d) (Pos d)
    have hdrift : Continuous (fun x : Phase d => linearDrift .forward γ x) := by
      change Continuous (fun x : Phase d => Phase.mk x.p ((-γ) • x.p))
      exact hmk.comp (hp.prodMk (hp.const_smul (-γ)))
    unfold k commutatorKernel linearDriftDerivative linearDrift
    fun_prop
  have hkcompact : HasCompactSupport k := by
    apply (ProperSpace.isCompact_closedBall (0 : Phase d) δ.1).of_isClosed_subset
      (isClosed_tsupport k)
    exact hksupport
  have hki : Integrable k (volume : Measure (Phase d)) :=
    hkcont.integrable_of_hasCompactSupport hkcompact
  have hk : AEStronglyMeasurable k (volume : Measure (Phase d)) :=
    hki.aestronglyMeasurable
  have hL1δ : ∫ y, |k y| ∂(volume : Measure (Phase d)) ≤ C₀ := by
    simpa [k] using hL1 .forward δ
  have hnearδ : ∀ y ∈ tsupport k,
      eLpNorm (fun z => f (z.1, z.2 - y) - f z) 2
        (volume : Measure (ℝ × Phase d)) < ENNReal.ofReal α := by
    intro y hy
    have hyδ : ‖y‖ ≤ δ.1 := by
      have hyclosed := hksupport hy
      have := Metric.mem_closedBall.mp hyclosed
      simpa only [dist_zero_right] using this
    have hydist : dist y 0 ≤ δ.1 := by simpa [dist_eq_norm] using hyδ
    exact hnear (lt_of_le_of_lt hydist (lt_of_lt_of_le hδ (min_le_right 1 r)))
  have hestimate := lionsFullSlabSignedKernelL2Estimate f hf k hk hki C₀ α hL1δ hnearδ
  have hsmall : ENNReal.ofReal C₀ * ENNReal.ofReal α < ENNReal.ofReal η := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ C₀)]
    apply (ENNReal.ofReal_lt_ofReal_iff hη).2
    dsimp [α]
    have hden : 0 < C₀ + 1 := by linarith [hC₀]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hden).2
    nlinarith [mul_nonneg hC₀ (le_of_lt hη)]
  let S : Set (ℝ × Phase d) := Ioo (0 : ℝ) T ×ˢ K
  have hS : MeasurableSet S := measurableSet_Ioo.prod hK.measurableSet
  have hEq : (fun z => commutator (Function.uncurry u) .forward γ φ δ z.1 z.2) =ᵐ[
      (volume : Measure (ℝ × Phase d)).restrict S]
      (fun z => ∫ y, (f (z.1, z.2 - y) - f z) * k y ∂(volume : Measure (Phase d))) := by
    filter_upwards [ae_restrict_mem hS] with z hz
    have ht : z.1 ∈ Ioo (0 : ℝ) T := hz.1
    have hx : z.2 ∈ K := hz.2
    have hcut : f z = u z.1 z.2 := by
      change (Ioo (0 : ℝ) T ×ˢ C).indicator (Function.uncurry u) z = _
      rw [Set.indicator_of_mem]
      · rfl
      exact ⟨ht, Metric.self_subset_cthickening K hx⟩
    have hshift :
        commutator (Function.uncurry u) .forward γ φ δ z.1 z.2 =
          ∫ y, (Function.uncurry u (z.1, z.2 - y) - Function.uncurry u z) * k y ∂volume := by
      unfold commutator
      simpa [k] using (integral_sub_left_eq_self
        (fun y => (Function.uncurry u (z.1, z.2 - y) -
          Function.uncurry u z) * k y) (volume : Measure (Phase d)) z.2)
    rw [hshift]
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hky : k y = 0
    · simp [hky]
    · have hyts : y ∈ tsupport k := subset_tsupport k hky
      have hyball := hksupport hyts
      have hynorm : ‖y‖ ≤ δ.1 := by
        have := Metric.mem_closedBall.mp hyball
        simpa only [dist_zero_right] using this
      have hxy : z.2 - y ∈ C := by
        apply Metric.mem_cthickening_of_dist_le (z.2 - y) z.2 1 K hx
        calc
          dist (z.2 - y) z.2 = ‖y‖ := by rw [dist_eq_norm]; simp
          _ ≤ δ.1 := hynorm
          _ ≤ 1 := hδ.le.trans (min_le_left 1 r)
      have hcuty : f (z.1, z.2 - y) = u z.1 (z.2 - y) := by
        change (Ioo (0 : ℝ) T ×ˢ C).indicator (Function.uncurry u) (z.1,z.2-y) = _
        rw [Set.indicator_of_mem]
        · rfl
        exact ⟨ht, hxy⟩
      rw [hcuty, hcut]
      rfl
  have hrestrict : eLpNorm
      (fun z => commutator (Function.uncurry u) .forward γ φ δ z.1 z.2) 2
      ((volume : Measure (ℝ × Phase d)).restrict S) ≤ eLpNorm
        (fun z => ∫ y, (f (z.1, z.2 - y) - f z) * k y ∂volume) 2
        (volume : Measure (ℝ × Phase d)) := by
    calc
      _ = eLpNorm
          (fun z => ∫ y, (f (z.1, z.2 - y) - f z) * k y ∂volume) 2
          ((volume : Measure (ℝ × Phase d)).restrict S) := eLpNorm_congr_ae hEq
      _ ≤ _ := eLpNorm_mono_measure _ Measure.restrict_le_self
  have htarget : (volume.restrict (Ioo 0 T)).prod (volume.restrict K) =
      (volume : Measure (ℝ × Phase d)).restrict S := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ (Phase d)]
  rw [htarget]
  exact lt_of_le_of_lt hrestrict (lt_of_le_of_lt hestimate hsmall)

private theorem lionsFullSlabValueSourceForceDelta {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U)
    (u : ℝ → Phase d → ℝ) (r : ℝ × Phase d → ℝ)
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hr : MemLp r 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    {K : Set (Phase d)} (hK : IsCompact K) :
    ∀ η : ℝ, 0 < η → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : {δ : ℝ // 0 < δ}, δ.1 < δ₀ →
        eLpNorm (fun z => spacetimePhaseMollify φ δ (Function.uncurry u) z.1 z.2 -
          Function.uncurry u z) 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) <
            ENNReal.ofReal η ∧
        eLpNorm (fun z => spacetimePhaseMollify φ δ r z.1 z.2 - r z) 2
          ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) < ENNReal.ofReal η ∧
        eLpNorm (fun z => ‖forceCommutator U φ δ (Function.uncurry u) z.1 z.2‖) 2
          ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) < ENNReal.ofReal η := by
  intro η hη
  obtain ⟨δv, hδv, hv⟩ := lionsFullSlabValueSourceDelta
    U ε T hLip u r hgraph hr φ hφ hK η hη
  obtain ⟨δf, hδf, hf⟩ := lionsFullSlabForceCommutatorLocalDelta
    U ε T hLip u hgraph hK φ hφ η hη
  refine ⟨min δv δf, lt_min hδv hδf, ?_⟩
  intro δ hδ
  have hvδ := hv δ (lt_of_lt_of_le hδ (min_le_left _ _))
  have hfδ := hf δ (lt_of_lt_of_le hδ (min_le_right _ _))
  exact ⟨hvδ.1, hvδ.2, hfδ⟩

private theorem lionsFullSlabConvergenceExceptGradientDelta {d : ℕ}
    (U : Pos d → ℝ) (γ ε T : ℝ) (hLip : LocallyLipschitz U)
    (u : ℝ → Phase d → ℝ) (r : ℝ × Phase d → ℝ)
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hr : MemLp r 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    {K : Set (Phase d)} (hK : IsCompact K) :
    ∀ η : ℝ, 0 < η → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : {δ : ℝ // 0 < δ}, δ.1 < δ₀ →
        eLpNorm (fun z => spacetimePhaseMollify φ δ (Function.uncurry u) z.1 z.2 -
          Function.uncurry u z) 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) <
            ENNReal.ofReal η ∧
        eLpNorm (fun z => spacetimePhaseMollify φ δ r z.1 z.2 - r z) 2
          ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) < ENNReal.ofReal η ∧
        eLpNorm (fun z => ‖forceCommutator U φ δ (Function.uncurry u) z.1 z.2‖) 2
          ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) < ENNReal.ofReal η ∧
        eLpNorm (fun z => commutator (Function.uncurry u) .forward γ φ δ z.1 z.2) 2
          ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) < ENNReal.ofReal η := by
  intro η hη
  obtain ⟨δ₁, hδ₁, h₁⟩ := lionsFullSlabValueSourceForceDelta
    U ε T hLip u r hgraph hr φ hφ hK η hη
  obtain ⟨δ₂, hδ₂, h₂⟩ := lionsFullSlabKineticCommutatorDelta
    U γ ε T hLip u hgraph φ hφ hK η hη
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro δ hδ
  have h₁δ := h₁ δ (lt_of_lt_of_le hδ (min_le_left _ _))
  have h₂δ := h₂ δ (lt_of_lt_of_le hδ (min_le_right _ _))
  exact ⟨h₁δ.1, h₁δ.2.1, h₁δ.2.2, h₂δ⟩

private theorem lionsFullSlabGradientDelta {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U)
    (u : ℝ → Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ Set.univ) (Function.uncurry u) G)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    {K : Set (Phase d)} (hK : IsCompact K) :
    ∀ η : ℝ, 0 < η → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : {δ : ℝ // 0 < δ}, δ.1 < δ₀ →
        eLpNorm (fun z => ‖GKEK.gradP
          (fun y => spacetimePhaseMollify φ δ (Function.uncurry u) y.1 y.2) z - G z‖)
          2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) <
            ENNReal.ofReal η := by
  have hGmem := lionsFullSlabGraphGradientMemLp U ε T hLip u G hgraph hG
  intro η hη
  obtain ⟨δ₀, hδ₀, hvec⟩ := lionsFullSlabVecMollifyConvergesLocalDelta
    U ε T hLip hK G hGmem φ hφ η hη
  refine ⟨δ₀, hδ₀, ?_⟩
  intro δ hδ
  have hvecδ := hvec δ hδ
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  let μK : Measure (Phase d) := volume.restrict K
  have hgradTime := lionsSpacetimePhaseMollifyGradP T (Function.uncurry u) G hG φ hφ δ
  have hgradAE : (fun z => GKEK.gradP
      (fun y => spacetimePhaseMollify φ δ (Function.uncurry u) y.1 y.2) z) =ᵐ[
        μt.prod μK]
      (fun z => lionsFullSlabVecMollify φ δ G z.1 z.2) := by
    have hgood :=
      (Measure.quasiMeasurePreserving_fst (μ := μt) (ν := μK)).ae hgradTime
    filter_upwards [hgood] with z hz
    simpa [lionsFullSlabVecMollify] using hz z.2
  have hvecMeas : AEStronglyMeasurable
      (fun z => lionsFullSlabVecMollify φ δ G z.1 z.2 - G z) (μt.prod μK) := by
    apply aestronglyMeasurable_of_eLpNorm_ne_top
    exact ne_of_lt (lt_trans hvecδ ENNReal.ofReal_lt_top)
  have hnormAE : (fun z => ‖GKEK.gradP
      (fun y => spacetimePhaseMollify φ δ (Function.uncurry u) y.1 y.2) z - G z‖) =ᵐ[
        μt.prod μK]
      (fun z => ‖lionsFullSlabVecMollify φ δ G z.1 z.2 - G z‖) := by
    filter_upwards [hgradAE] with z hz
    rw [hz]
  have htarget : (volume.restrict (Ioo 0 T)).prod (volume.restrict K) = μt.prod μK := rfl
  rw [htarget, eLpNorm_congr_ae hnormAE, eLpNorm_norm _ hvecMeas]
  exact hvecδ

/-- Full-slab convergence for the value, weak momentum gradient, source, kinetic commutator, and
force commutator (the full slab convergence step in the proof of the initial-value chain rule for
the L² weak class ). -/
theorem lionsFullSlabConvergence {d : ℕ}
    (U : Pos d → ℝ) (γ ε T : ℝ) (_hγ : 0 < γ) (_hε : 0 < ε) (_hT : 0 < T)
    (hLip : LocallyLipschitz U)
    (u : ℝ → Phase d → ℝ) (r : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ Set.univ) (Function.uncurry u) G)
    (hr : MemLp r 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (K K₁ : Set (Phase d)) (_hK : IsCompact K) (hK₁ : IsCompact K₁)
    (_hKsub : K ⊆ interior K₁) :
    ∀ η : ℝ, 0 < η → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : {δ : ℝ // 0 < δ}, δ.1 < δ₀ →
        eLpNorm (fun z => spacetimePhaseMollify φ δ (Function.uncurry u) z.1 z.2 -
          u z.1 z.2) 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K₁)) <
            ENNReal.ofReal η ∧
        eLpNorm (fun z => ‖GKEK.gradP
          (fun y => spacetimePhaseMollify φ δ (Function.uncurry u) y.1 y.2) z - G z‖)
          2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K₁)) <
            ENNReal.ofReal η ∧
        eLpNorm (fun z => spacetimePhaseMollify φ δ r z.1 z.2 - r z) 2
          ((volume.restrict (Ioo 0 T)).prod (volume.restrict K₁)) < ENNReal.ofReal η ∧
        eLpNorm (fun z => commutator (Function.uncurry u) .forward γ φ δ z.1 z.2) 2
          ((volume.restrict (Ioo 0 T)).prod (volume.restrict K₁)) < ENNReal.ofReal η ∧
        eLpNorm (fun z => ‖forceCommutator U φ δ (Function.uncurry u) z.1 z.2‖) 2
          ((volume.restrict (Ioo 0 T)).prod (volume.restrict K₁)) < ENNReal.ofReal η := by
  intro η hη
  obtain ⟨δ₁, hδ₁, h₁⟩ := lionsFullSlabConvergenceExceptGradientDelta
    U γ ε T hLip u r hgraph hr φ hφ hK₁ η hη
  obtain ⟨δ₂, hδ₂, h₂⟩ := lionsFullSlabGradientDelta
    U ε T hLip u G hgraph hG φ hφ hK₁ η hη
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro δ hδ
  have h₁δ := h₁ δ (lt_of_lt_of_le hδ (min_le_left _ _))
  have h₂δ := h₂ δ (lt_of_lt_of_le hδ (min_le_right _ _))
  exact ⟨h₁δ.1, h₂δ, h₁δ.2.1, h₁δ.2.2.2, h₁δ.2.2.1⟩


end GKEK.Internal.Cauchy

end
