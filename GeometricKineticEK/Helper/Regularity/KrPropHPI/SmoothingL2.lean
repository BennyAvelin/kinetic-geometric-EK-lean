/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrLemRenormSmoothConvexLimit.SmoothConvexMollificationSequence
public import GeometricKineticEK.Helper.Regularity.KrPropIVLGradientSplit

/-! # Local L² smoothing data for the kinetic Poincaré proof -/

@[expose] public section

open Filter MeasureTheory Topology
open scoped ContDiff ENNReal

namespace GKEK.Internal.Regularity

/-- The fixed weak-gradient witness admits smooth approximants with the matching local `L²` limits
and a nonnegative transport defect (a step in the proof of the kinetic Poincaré inequality with
error). -/
theorem hpi_group_smoothing_l2 {d : ℕ}
    (U V : Set (ℝ × GKEK.Phase d)) (hU : IsOpen U) (hV : IsOpen V)
    (hVcompact : IsCompact (closure V)) (hVU : closure V ⊆ U) (lam Λ : ℝ)
    (A : (ℝ × GKEK.Phase d) → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : (ℝ × GKEK.Phase d) → GKEK.Pos d)
    (f : (ℝ × GKEK.Phase d) → ℝ)
    (G : (ℝ × GKEK.Phase d) → GKEK.Pos d)
    (hcoef : CoefficientClass lam Λ A B (fun _ => 0))
    (hweak : GKEK.WeakSubsolutionWithGradient U A B (fun _ => 0) f G)
    (ρ : (ℝ × GKEK.Phase d) → ℝ) (hρsmooth : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) (hρnonneg : ∀ z, 0 ≤ ρ z)
    (hρmass : (∫ z, ρ z ∂volume) = 1) :
    let F : (ℝ × GKEK.Phase d) → GKEK.Pos d := fun z => A z (G z)
    let b₀ : (ℝ × GKEK.Phase d) → ℝ := fun z => inner ℝ (B z) (G z)
    MemLp f 2 (volume.restrict V) ∧
      MemLp G 2 (volume.restrict V) ∧
      MemLp F 2 (volume.restrict V) ∧
      MemLp b₀ 2 (volume.restrict V) ∧
      ∀ κ : ℝ≥0∞, 0 < κ →
        ∃ (u : (ℝ × GKEK.Phase d) → ℝ)
          (J : (ℝ × GKEK.Phase d) → GKEK.Pos d)
          (b m : (ℝ × GKEK.Phase d) → ℝ),
          ContDiffOn ℝ 1 u V ∧ ContDiffOn ℝ 1 J V ∧ ContinuousOn b V ∧
            (∀ z, 0 ≤ m z) ∧
            (∀ z ∈ V, GKEK.kineticTransport u z =
              (∑ i : Fin d,
                fderiv ℝ (fun p : GKEK.Pos d =>
                  J (z.1, GKEK.Phase.mk z.2.q p) i) z.2.p
                    (EuclideanSpace.single i 1)) + b z - m z) ∧
            eLpNorm (fun z => u z - f z) 2 (volume.restrict V) < κ ∧
            eLpNorm (fun z => GKEK.gradP u z - G z) 2 (volume.restrict V) < κ ∧
            eLpNorm (fun z => J z - F z) 2 (volume.restrict V) < κ ∧
            eLpNorm (fun z => b z - b₀ z) 2 (volume.restrict V) < κ := by
  classical
  let μ : Measure (ℝ × GKEK.Phase d) := volume.restrict V
  let F : (ℝ × GKEK.Phase d) → GKEK.Pos d := fun z => A z (G z)
  let b₀ : (ℝ × GKEK.Phase d) → ℝ := fun z => inner ℝ (B z) (G z)
  have hf : GKEK.IsWeakSubsolution U A B (fun _ => 0) f := ⟨G, hweak⟩
  obtain ⟨g, hgweak, happrox⟩ :=
    smooth_convex_mollification_sequence hU hcoef hf hρsmooth hρc hρnonneg hρmass
  have hgradEq : g =ᵐ[volume.restrict U] G :=
    ivlSplitWeakGradientUnique hU hgweak.1 hweak.1
  have hgradEqV : g =ᵐ[μ] G :=
    ae_mono (Measure.restrict_mono_set volume (subset_closure.trans hVU)) hgradEq
  have happroxV := happrox V hV hVcompact hVU
  dsimp only at happroxV
  rcases happroxV with ⟨hfV, hF₀V, hgV, hR₀V, useq, Jseq, bseq,
    hsmooth, hmemSeq, hlimu, hlimJ₀, hlimgrad₀, hlimb₀⟩
  have hFAE : F =ᵐ[μ] fun z => A z (g z) := by
    filter_upwards [hgradEqV] with z hz
    simp [F, hz]
  have hbAE : b₀ =ᵐ[μ] fun z => inner ℝ (B z) (g z) + 0 := by
    filter_upwards [hgradEqV] with z hz
    simp [b₀, hz]
  have hFV : MemLp F 2 μ := (memLp_congr_ae hFAE).2 hF₀V
  have hbV : MemLp b₀ 2 μ := (memLp_congr_ae hbAE).2 hR₀V
  have hGV : MemLp G 2 μ := (memLp_congr_ae hgradEqV).1 hgV
  have hlimJ : Tendsto (fun n => eLpNorm (Jseq n - F) 2 μ)
      atTop (𝓝 0) := by
    apply hlimJ₀.congr'
    filter_upwards [] with n
    apply eLpNorm_congr_ae
    filter_upwards [hFAE] with z hz
    simp [hz]
  have hlimgrad : Tendsto
      (fun n => eLpNorm (GKEK.gradP (useq n) - G) 2 μ) atTop (𝓝 0) := by
    apply hlimgrad₀.congr'
    filter_upwards [] with n
    apply eLpNorm_congr_ae
    filter_upwards [hgradEqV] with z hz
    simp [hz]
  have hlimb : Tendsto (fun n => eLpNorm (bseq n - b₀) 2 μ)
      atTop (𝓝 0) := by
    apply hlimb₀.congr'
    filter_upwards [] with n
    apply eLpNorm_congr_ae
    filter_upwards [hbAE] with z hz
    simp [hz]
  refine ⟨hfV, hGV, hFV, hbV, ?_⟩
  intro κ hκ
  have heU : ∀ᶠ n : ℕ in atTop, eLpNorm (useq n - f) 2 μ < κ :=
    hlimu.eventually (Iio_mem_nhds hκ)
  have hegrad : ∀ᶠ n : ℕ in atTop,
      eLpNorm (GKEK.gradP (useq n) - G) 2 μ < κ :=
    hlimgrad.eventually (Iio_mem_nhds hκ)
  have heJ : ∀ᶠ n : ℕ in atTop, eLpNorm (Jseq n - F) 2 μ < κ :=
    hlimJ.eventually (Iio_mem_nhds hκ)
  have heb : ∀ᶠ n : ℕ in atTop, eLpNorm (bseq n - b₀) 2 μ < κ :=
    hlimb.eventually (Iio_mem_nhds hκ)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 heU
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hegrad
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.1 heJ
  obtain ⟨N₄, hN₄⟩ := eventually_atTop.1 heb
  let n : ℕ := max (max N₁ N₂) (max N₃ N₄)
  have hn₁ : N₁ ≤ n := by dsimp [n]; omega
  have hn₂ : N₂ ≤ n := by dsimp [n]; omega
  have hn₃ : N₃ ≤ n := by dsimp [n]; omega
  have hn₄ : N₄ ≤ n := by dsimp [n]; omega
  have hnu := hN₁ n hn₁
  have hngrad := hN₂ n hn₂
  have hnJ := hN₃ n hn₃
  have hnb := hN₄ n hn₄
  rcases hsmooth n with ⟨hu, hJ, hb, hineq⟩
  let divJ : (ℝ × GKEK.Phase d) → ℝ := fun z =>
    ∑ i : Fin d, fderiv ℝ (fun p : GKEK.Pos d =>
      Jseq n (z.1, GKEK.Phase.mk z.2.q p) i) z.2.p
        (EuclideanSpace.single i 1)
  let m : (ℝ × GKEK.Phase d) → ℝ := fun z =>
    if z ∈ V then
      max (divJ z + bseq n z - GKEK.kineticTransport (useq n) z) 0
    else 0
  have hineq' : ∀ z ∈ V,
      GKEK.kineticTransport (useq n) z ≤ divJ z + bseq n z := by
    intro z hz
    simpa [divJ, GKEK.spacetimeMomentumPartial] using hineq z hz
  refine ⟨useq n, Jseq n, bseq n, m, hu, hJ, hb, ?_, ?_, hnu, hngrad, hnJ, hnb⟩
  · intro z
    by_cases hz : z ∈ V <;> simp [m, hz]
  · intro z hz
    have hdiff : 0 ≤
        divJ z + bseq n z - GKEK.kineticTransport (useq n) z := by
      linarith [hineq' z hz]
    simp only [m, ite_eq_left hz, max_eq_left hdiff]
    dsimp [divJ]
    ring

end GKEK.Internal.Regularity

end
