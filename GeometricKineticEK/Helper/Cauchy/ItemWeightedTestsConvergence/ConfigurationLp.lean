/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Phase_p
public import GeometricKineticEK.Frozen.Defs.Phase_q
public import GeometricKineticEK.Helper.Std.StdApproximateIdentity
public import Mathlib.Topology.Sets.Opens

/-!
# Configuration convolution convergence on phase space
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace GKEK.Internal.Cauchy

private def configurationLpPhaseCoordinates {d : ℕ} :
    GKEK.Phase d ≃ₜ GKEK.Pos d × GKEK.Pos d :=
  (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).trans
    (Homeomorph.prodComm (GKEK.Pos d) (GKEK.Pos d))

set_option linter.style.haveILetI false in
/-- A step in the proof of item (item:weighted-tests-convergence): configuration mollification
converges in local finite `L^r`, transported to phase space by the volume-preserving
momentum-position coordinate map. -/
theorem configurationConvolution_tendsto_phase_eLpNorm {d : ℕ}
    (S : Set (GKEK.Phase d)) (hS : IsCompact S)
    (g : GKEK.Pos d → GKEK.Pos d) (hg : Measurable g) (M : ℝ)
    (hgBound : ∀ q, ‖g q‖ ≤ M)
    (η : ℕ → GKEK.Pos d → ℝ) (a : ℕ → ℝ)
    (hηsmooth : ∀ j, ContDiff ℝ ∞ (η j))
    (hηnonneg : ∀ j y, 0 ≤ η j y)
    (hηmass : ∀ j, (∫ y, η j y ∂volume) = 1)
    (hηsupport : ∀ j, tsupport (η j) ⊆ Metric.closedBall 0 (a j))
    (hapos : ∀ j, 0 < a j) (ha : Tendsto a atTop (𝓝 0))
    (r : ℝ≥0∞) (hr : 1 ≤ r) (hrTop : r < ⊤) :
    Tendsto
      (fun j : ℕ => eLpNorm
        (fun x : GKEK.Phase d =>
          (∫ y, η j y • g (x.q - y) ∂volume) - g x.q)
        r (volume.restrict S)) atTop (𝓝 0) := by
  let e : GKEK.Phase d ≃ₜ GKEK.Pos d × GKEK.Pos d :=
    configurationLpPhaseCoordinates
  let F : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d := fun z => g z.2
  let Fη : ℕ → GKEK.Pos d × GKEK.Pos d → GKEK.Pos d := fun j z =>
    (∫ y, η j y • g (z.2 - y) ∂volume) - F z
  let FηPhase : ℕ → GKEK.Phase d → GKEK.Pos d := fun j x =>
    (∫ y, η j y • g (x.q - y) ∂volume) - g x.q
  have he_apply (x : GKEK.Phase d) : e x = (x.p, x.q) := by
    rfl
  have hpres : MeasurePreserving e volume (volume.prod volume) := by
    change MeasurePreserving
      (fun x : GKEK.Phase d => ((WithLp.ofLp x).2, (WithLp.ofLp x).1))
      volume (volume.prod volume)
    exact MeasureTheory.Measure.measurePreserving_swap.comp
      (WithLp.volume_preserving_ofLp (GKEK.Pos d) (GKEK.Pos d))
  have hpresS : MeasurePreserving e (volume.restrict S)
      (volume.restrict (e '' S)) :=
    hpres.restrict_image_emb e.measurableEmbedding S
  have hcompact : IsCompact (e '' S) := e.isCompact_image.mpr hS
  have hloc : ∀ K : Set (GKEK.Pos d × GKEK.Pos d), IsCompact K →
      K ⊆ (Set.univ : Set (GKEK.Pos d × GKEK.Pos d)) →
      MemLp F r (volume.restrict K) := by
    intro K hK _
    have hFmeas : AEStronglyMeasurable F (volume.restrict K) :=
      (hg.comp measurable_snd).aestronglyMeasurable
    have hFbound : ∀ᵐ z ∂(volume.restrict K), ‖F z‖ ≤ |M| := by
      filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
      exact (hgBound z.2).trans (le_abs_self M)
    letI instCauchyWeightedTestsConfigurationLpFiniteMeasure :
        IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa using hK.measure_lt_top⟩
    exact MemLp.of_bound hFmeas |M| hFbound
  have hconvSm (j : ℕ) : StronglyMeasurable (fun z : GKEK.Pos d × GKEK.Pos d =>
      ∫ y, η j y • g (z.2 - y) ∂volume) := by
    have harg : Measurable (fun z : (GKEK.Pos d × GKEK.Pos d) × GKEK.Pos d =>
        z.1.2 - z.2) := (measurable_snd.comp measurable_fst).sub measurable_snd
    have hηm : Measurable (fun z : (GKEK.Pos d × GKEK.Pos d) × GKEK.Pos d =>
        η j z.2) := (hηsmooth j).continuous.measurable.comp measurable_snd
    have hgm : Measurable (fun z : (GKEK.Pos d × GKEK.Pos d) × GKEK.Pos d =>
        g (z.1.2 - z.2)) := hg.comp harg
    have hjoint : Measurable (fun z : (GKEK.Pos d × GKEK.Pos d) × GKEK.Pos d =>
        η j z.2 • g (z.1.2 - z.2)) := hηm.smul hgm
    exact hjoint.stronglyMeasurable.integral_prod_right'
  have hpairErrorSm (j : ℕ) : StronglyMeasurable (Fη j) := by
    exact (hconvSm j).sub (hg.comp measurable_snd).stronglyMeasurable
  have hnorm (j : ℕ) :
      eLpNorm (FηPhase j) r (volume.restrict S) =
        eLpNorm (Fη j) r (volume.restrict (e '' S)) := by
    have hcomp : Fη j ∘ e = FηPhase j := by
      funext x
      simp [Fη, FηPhase, F, he_apply]
    rw [← hcomp]
    exact eLpNorm_comp_measurePreserving
      (hpairErrorSm j).aestronglyMeasurable hpresS
  have hstd := GKEK.Internal.Std.approximateIdentity_localConvolutionLp
    (A := GKEK.Pos d) (E := GKEK.Pos d) (F := GKEK.Pos d)
    hr (ne_of_lt hrTop) ⟨Set.univ, isOpen_univ⟩
    (e '' S) hcompact (Set.subset_univ _) F hloc
    η a (by simpa using hηsmooth) hηnonneg hηmass
    (by
      intro j y hy
      simpa [Metric.mem_closedBall, dist_zero_right] using hηsupport j hy)
    hapos ha
  apply hstd.congr'
  filter_upwards [] with j
  exact (hnorm j).symm

end GKEK.Internal.Cauchy

end
