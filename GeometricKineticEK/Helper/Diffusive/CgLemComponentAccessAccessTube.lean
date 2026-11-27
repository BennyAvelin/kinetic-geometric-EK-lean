/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.Defs
public import GeometricKineticEK.Helper.Diffusive.CgEqAccessCollarGap
public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessSimpleAccessArcs
public import GeometricKineticEK.Helper.Std.StdTubularNeighborhood
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessAccessTube.AccessTubeSourceBounds
public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessAccessTube.AccessTubeAxisParameters
public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessAccessTube.AccessTubeExtendIncreasingParameter
public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessAccessTube.AccessTubeReparametrizeArcs
public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessAccessTube.AccessTubeSpliceCenterline
public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessAccessTube.AccessTubeTransportStep
public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessAccessTube.AccessTubeTransportAlongInterval
public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessAccessTube.AccessTubeContinuousAnchoredFrame
public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessAccessTube.AccessTubeProfileWindows
public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessAccessTube.AccessTubeCenterlineEstimates
public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessAccessTube.AccessTubeThinRadius
public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessAccessTube.AccessTubeTaperInjective
public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessAccessTube.AccessTubeTaperLocalDiffeomorph
public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessAccessTube.AccessTubeTaperedMap
public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessAccessTube.AccessTubeOpenDiffeomorphism
public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessAccessTube.AccessTubeTransportInverse

/-!
# Access tube for the reduced bridge

This module constructs the full chart tube from the supplied access arcs.
-/

@[expose] public section

namespace GKEK.Internal.Diffusive

open Filter Set
open scoped ContDiff

/-- The access tube step in the proof of Lemma (cg:lem:component-access): a bounded strict
convex-profile sublevel has compact closure after passing to a strictly larger level. -/
theorem componentAccessTubeCompactClosureSublevel {m : ℕ}
    (G : EuclideanSpace ℝ (Fin m) → ℝ) (rtilde r₀ : ℝ)
    (hGconv : ConvexOn ℝ Set.univ G)
    (hGbounded : Bornology.IsBounded {y | G y < r₀})
    (hr : rtilde < r₀) (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hY : Y = {y | G y < rtilde}) : IsCompact (closure Y) := by
  have hGcont : Continuous G :=
    continuousOn_univ.mp (hGconv.continuousOn isOpen_univ)
  have hclosed : IsClosed {y | G y ≤ rtilde} :=
    isClosed_le hGcont continuous_const
  have hclosure : closure Y ⊆ {y | G y ≤ rtilde} := by
    apply closure_minimal ?_ hclosed
    rw [hY]
    intro y hy
    change G y < rtilde at hy
    exact hy.le
  have hbelow : {y | G y ≤ rtilde} ⊆ {y | G y < r₀} := by
    intro y hy
    exact lt_of_le_of_lt hy hr
  exact Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_closure, hGbounded.subset (hclosure.trans hbelow)⟩

/-- The access tube step in the proof of Lemma (cg:lem:component-access): the reduced transverse
section has compact closure, using the bounded profile sublevel supplied by the geometry. -/
theorem componentAccessTubeCompactY {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar r₀ : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (omegaMod : ℝ → ℝ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource
      hd U γ qa qb z n E P Hstar a rstar r₀ IY g G omegaMod)
    (rtilde δ : ℝ) (hScale : 0 < rtilde ∧ 100 * rtilde < min rstar δ)
    (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hY : Y = {y | G y < rtilde}) : IsCompact (closure Y) := by
  have hrtR : rtilde < r₀ := by
    have h100 : 100 * rtilde < rstar := lt_of_lt_of_le hScale.2 (min_le_left rstar δ)
    nlinarith [hGeometry.profiles5.1, hScale.1]
  exact componentAccessTubeCompactClosureSublevel G rtilde r₀
    hGeometry.profiles1.2.2.1 hGeometry.profiles3.1 hrtR Y hY

/-- The access tube step in the proof of Lemma (cg:lem:component-access): the reduced longitudinal
sublevel has compact closure. -/
theorem componentAccessTubeCompactI {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar r₀ : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (omegaMod : ℝ → ℝ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource
      hd U γ qa qb z n E P Hstar a rstar r₀ IY g G omegaMod)
    (rtilde δ : ℝ) (hScale : 0 < rtilde ∧ 100 * rtilde < min rstar δ)
    (I : Set ℝ) (hI : I = {s | g s < 4 * rtilde}) : IsCompact (closure I) := by
  have h4r : 4 * rtilde < r₀ := by
    have h100 : 100 * rtilde < rstar :=
      lt_of_lt_of_le hScale.2 (min_le_left rstar δ)
    nlinarith [hGeometry.profiles5.1]
  have hgcont : Continuous g :=
    continuousOn_univ.mp (hGeometry.profiles1.2.1.continuousOn isOpen_univ)
  have hclosure : closure I ⊆ {s | g s ≤ 4 * rtilde} := by
    apply closure_minimal ?_ (isClosed_le hgcont continuous_const)
    rw [hI]
    intro s hs
    change g s < 4 * rtilde at hs
    exact hs.le
  have hbelow : {s | g s ≤ 4 * rtilde} ⊆ {s | g s < r₀} := by
    intro s hs
    exact lt_of_le_of_lt hs h4r
  exact Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_closure, hGeometry.profiles2.2.2.2.subset (hclosure.trans hbelow)⟩

/-- The access tube step in the proof of Lemma (cg:lem:component-access): the closed reduced bridge
parameter product is compact. -/
theorem componentAccessTubeCompactBridgeDomain {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar r₀ : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (omegaMod : ℝ → ℝ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource
      hd U γ qa qb z n E P Hstar a rstar r₀ IY g G omegaMod)
    (rtilde δ : ℝ) (hScale : 0 < rtilde ∧ 100 * rtilde < min rstar δ)
    (I : Set ℝ) (hI : I = {s | g s < 4 * rtilde})
    (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hY : Y = {y | G y < rtilde}) : IsCompact (closure I ×ˢ closure Y) := by
  exact (componentAccessTubeCompactI hd U γ qa qb z n E P Hstar a rstar r₀ IY g G
      omegaMod hGeometry rtilde δ hScale I hI).prod
    (componentAccessTubeCompactY hd U γ qa qb z n E P Hstar a rstar r₀ IY g G
      omegaMod hGeometry rtilde δ hScale Y hY)

/-- The access tube step in the proof of Lemma (cg:lem:component-access): combine the early
non-strict centerline height and the later strict lower-sublevel height into one full-arc bound. -/
theorem componentAccessTubeArcHeight {E : Type*} [NormedAddCommGroup E]
    (H : E → ℝ) (Hstar δ rtilde τ : ℝ) (α : ℝ → E)
    (hδ : rtilde ≤ δ)
    (hprefix : ∀ t ∈ Set.Icc (0 : ℝ) τ, H (α t) ≤ Hstar - rtilde)
    (htail : ∀ t ∈ Set.Ioc τ 1, H (α t) < Hstar - δ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, H (α t) ≤ Hstar - rtilde := by
  intro t ht
  by_cases hle : t ≤ τ
  · exact hprefix t ⟨ht.1, hle⟩
  · have htail' := htail t ⟨lt_of_not_ge hle, ht.2⟩
    linarith

/-- The access tube step in the proof of Lemma (cg:lem:component-access): the strict collar and tail
estimates give one non-strict full-arc height bound. -/
theorem componentAccessTubeFullArcHeight {E : Type*} [NormedAddCommGroup E]
    (H : E → ℝ) (Hstar δ rtilde τ : ℝ) (α : ℝ → E)
    (hScale : 0 < rtilde ∧ 100 * rtilde < δ)
    (hprefix : ∀ t ∈ Set.Icc (0 : ℝ) τ,
      H (α t) ≤ Hstar - 19 * rtilde / 8)
    (htail : ∀ t ∈ Set.Ioc τ 1, H (α t) < Hstar - δ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, H (α t) ≤ Hstar - rtilde := by
  apply componentAccessTubeArcHeight H Hstar δ rtilde τ α ?_ ?_ htail
  · have h100 : 100 * rtilde < δ := hScale.2
    nlinarith [hScale.1]
  · intro t ht
    have h := hprefix t ht
    nlinarith

/-- The access tube step in the proof of Lemma (cg:lem:component-access): the source collar margin
and strict tail estimate place the whole centerline strictly below the tube height. -/
theorem componentAccessTubeStrictArcHeight {E : Type*} [NormedAddCommGroup E]
    (H : E → ℝ) (Hstar δ rtilde τ : ℝ) (α : ℝ → E)
    (hScale : 0 < rtilde ∧ 100 * rtilde < δ)
    (hprefix : ∀ t ∈ Set.Icc (0 : ℝ) τ,
      H (α t) ≤ Hstar - 19 * rtilde / 8)
    (htail : ∀ t ∈ Set.Ioc τ 1, H (α t) < Hstar - δ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, H (α t) < Hstar - rtilde := by
  intro t ht
  by_cases hle : t ≤ τ
  · have h := hprefix t ⟨ht.1, hle⟩
    nlinarith [hScale.1]
  · have h := htail t ⟨lt_of_not_ge hle, ht.2⟩
    nlinarith [hScale.2]

/-- The access tube step in the proof of Lemma (cg:lem:component-access): a continuous framed tube
over a compact centerline has some uniform positive radius that preserves any strict energy sublevel
containing that centerline. -/
theorem componentAccessTubeExistsUniformEnergyRadius
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (energy : E → ℝ) (hEnergy : Continuous energy) (bound a b : ℝ)
    (α : ℝ → E) (hα : Continuous α)
    (frame : ℝ → H →L[ℝ] E) (hframe : Continuous frame)
    (hcenter : ∀ t ∈ Set.Icc a b, energy (α t) < bound) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ t ∈ Set.Icc a b, ∀ y : H,
      ‖y‖ ≤ ρ → energy (α t + frame t y) < bound := by
  let F : ℝ × H → E := fun p => α p.1 + frame p.1 p.2
  have hF : Continuous F := by
    dsimp [F]
    fun_prop
  let K : Set (ℝ × H) := Set.Icc a b ×ˢ ({0} : Set H)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_singleton
  let V : Set (ℝ × H) := {p | energy (F p) < bound}
  have hV : IsOpen V := isOpen_lt (hEnergy.comp hF) continuous_const
  have hKV : K ⊆ V := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    have hy0 : y = 0 := by simpa using hy
    subst y
    simpa [V, F] using hcenter t ht
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hV hKV
  let ρ : ℝ := δ / 2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hρδ : ρ < δ := by dsimp [ρ]; linarith
  refine ⟨ρ, hρ, ?_⟩
  intro t ht y hy
  have htube : (t, y) ∈ Metric.thickening δ K := by
    rw [Metric.mem_thickening_iff]
    refine ⟨(t, 0), ⟨ht, Set.mem_singleton 0⟩, ?_⟩
    have hdist : dist (t, y) (t, 0) = ‖y‖ := by
      simp [Prod.dist_eq]
    rw [hdist]
    exact lt_of_le_of_lt hy hρδ
  have hInV := hthick htube
  simpa [V, F] using hInV

/-- The access tube step in the proof of Lemma (cg:lem:component-access): a compact framed subarc
disjoint from a closed set has a uniform positive tube radius whose image avoids it. -/
theorem componentAccessTubeExistsUniformAvoidanceRadius
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (K : Set E) (hK : IsClosed K) (a b : ℝ)
    (α : ℝ → E) (hα : Continuous α)
    (frame : ℝ → H →L[ℝ] E) (hframe : Continuous frame)
    (hcenter : ∀ t ∈ Set.Icc a b, α t ∉ K) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ t ∈ Set.Icc a b, ∀ y : H,
      ‖y‖ ≤ ρ → α t + frame t y ∉ K := by
  let F : ℝ × H → E := fun p => α p.1 + frame p.1 p.2
  have hF : Continuous F := by
    dsimp [F]
    fun_prop
  let C : Set (ℝ × H) := Set.Icc a b ×ˢ ({0} : Set H)
  have hC : IsCompact C := isCompact_Icc.prod isCompact_singleton
  let V : Set (ℝ × H) := F ⁻¹' Kᶜ
  have hV : IsOpen V := hK.isOpen_compl.preimage hF
  have hCV : C ⊆ V := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    have hy0 : y = 0 := by simpa using hy
    subst y
    simpa [V, F] using hcenter t ht
  obtain ⟨δ, hδ, hthick⟩ := hC.exists_thickening_subset_open hV hCV
  let ρ : ℝ := δ / 2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hρδ : ρ < δ := by dsimp [ρ]; linarith
  refine ⟨ρ, hρ, ?_⟩
  intro t ht y hy
  have htube : (t, y) ∈ Metric.thickening δ C := by
    rw [Metric.mem_thickening_iff]
    refine ⟨(t, 0), ⟨ht, Set.mem_singleton 0⟩, ?_⟩
    have hdist : dist (t, y) (t, 0) = ‖y‖ := by
      simp [Prod.dist_eq]
    rw [hdist]
    exact lt_of_le_of_lt hy hρδ
  have hInV := hthick htube
  simpa [V, F] using hInV

/-- The access tube step in the proof of Lemma (cg:lem:component-access): continuity extends a
strict energy bound on the right-open arc tail to its joining endpoint as a non-strict bound. -/
theorem componentAccessTubeTailEndpointEnergy {E : Type*} [TopologicalSpace E]
    (energy : E → ℝ) (hEnergy : Continuous energy) (bound τ : ℝ)
    (α : ℝ → E) (hα : Continuous α) (hτ : τ < 1)
    (hTail : ∀ t ∈ Set.Ioc τ 1, energy (α t) < bound) :
    energy (α τ) ≤ bound := by
  have hτclosure : τ ∈ closure (Set.Ioc τ 1) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let s : ℝ := τ + min (ε / 2) ((1 - τ) / 2)
    have hminpos : 0 < min (ε / 2) ((1 - τ) / 2) :=
      lt_min (by positivity) (by linarith)
    have hs : s ∈ Set.Ioc τ 1 := by
      constructor
      · dsimp [s]
        linarith
      · dsimp [s]
        have hminle := min_le_right (ε / 2) ((1 - τ) / 2)
        linarith
    refine ⟨s, hs, ?_⟩
    have hdist : dist τ s = min (ε / 2) ((1 - τ) / 2) := by
      rw [Real.dist_eq, abs_of_nonpos (by dsimp [s]; linarith)]
      dsimp [s]
      ring
    rw [hdist]
    exact (min_le_left _ _).trans_lt (by linarith)
  have himage : α τ ∈ closure (α '' Set.Ioc τ 1) := by
    have h := image_closure_subset_closure_image hα (s := Set.Ioc τ 1)
    exact h ⟨τ, hτclosure, rfl⟩
  have hclosed : IsClosed {x | energy x ≤ bound} :=
    isClosed_le hEnergy continuous_const
  have hsubset : α '' Set.Ioc τ 1 ⊆ {x | energy x ≤ bound} := by
    rintro x ⟨t, ht, rfl⟩
    exact (hTail t ht).le
  have hclosure := closure_minimal hsubset hclosed
  exact hclosure himage

/-- The access tube step in the proof of Lemma (cg:lem:component-access): the neck gap controls the
Hamiltonian on a contracted affine collar, uniformly over its closed transverse section. -/
theorem componentAccessTubeAffineCollarHeight {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar r₀ : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (omegaMod : ℝ → ℝ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource
      hd U γ qa qb z n E P Hstar a rstar r₀ IY g G omegaMod)
    (rtilde δ : ℝ)
    (hScale : 0 < rtilde ∧ 100 * rtilde < min rstar δ)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin (2 * d - 1))) (α : ℝ)
    (hgs : 4 * rtilde ≤ g s ∧ g s ≤ 4 * rstar)
    (hGy : 0 ≤ G y ∧ G y ≤ rtilde)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    GKEK.ham U (z + P (WithLp.toLp 2 (s, α • y))) ≤ Hstar - 19 * rtilde / 8 := by
  let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y =>
    GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hstar - g s + G y)
  have hrstar : 0 < rstar := hGeometry.profiles4.2.2.2
  have hrt : 0 < rtilde ∧ 100 * rtilde < rstar := by
    refine ⟨hScale.1, ?_⟩
    exact lt_of_lt_of_le hScale.2 (min_le_left rstar δ)
  have h4r : 4 * rstar < r₀ := hGeometry.profiles5.1
  have hH : Hstar = GKEK.ham U z := hGeometry.profiles3.2.1
  have hGconv : ConvexOn ℝ Set.univ G := hGeometry.profiles1.2.2.1
  have hGnonneg : ∀ y, 0 ≤ G y := hGeometry.profiles2.1
  have hGzero : G 0 = 0 := hGeometry.profiles2.2.2.1
  have hsplit : ∀ s y, g s < r₀ → G y < r₀ →
      GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) =
        Hstar - g s + G y + R s y := by
    intro s y _ _
    dsimp [R]
    ring
  have hR : ∀ s y, g s < r₀ → G y < r₀ →
      |R s y| ≤ omegaMod (g s) + omegaMod (G y) := by
    intro s y hs hy
    simpa [R] using hGeometry.profiles4.2.2.1 s y hs hy
  have homega : ∀ t, 0 ≤ t → t ≤ 4 * rstar → omegaMod t ≤ t / 8 := by
    intro t ht0 ht
    exact hGeometry.profiles5.2.1 t ⟨ht0, ht⟩
  have hcontract : G (α • y) ≤ α * G y := by
    have hcv := hGconv.2 (Set.mem_univ (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))
      (Set.mem_univ y) (by linarith [hα.2]) hα.1 (by ring : (1 - α) + α = 1)
    simpa [hGzero] using hcv
  have hGα : G (α • y) ≤ rtilde := by
    calc
      G (α • y) ≤ α * G y := hcontract
      _ ≤ α * rtilde := mul_le_mul_of_nonneg_left hGy.2 hα.1
      _ ≤ rtilde := by nlinarith [hScale.1, hα.2]
  have hrtR : rtilde < r₀ := by nlinarith [h4r, hrt.1, hrt.2]
  have hgsR : g s < r₀ := lt_of_le_of_lt hgs.2 (by nlinarith)
  have hGyR : G (α • y) < r₀ := lt_of_le_of_lt hGα hrtR
  exact GKEK.Internal.Diffusive.accessCollarGap U z P g G R omegaMod r₀ rstar rtilde
    Hstar hrstar hrt h4r hH hGconv hGnonneg hGzero hsplit hR homega s y α hgs
    ⟨hGnonneg y, hGy.2⟩ hα

/-- The access tube step in the proof of Lemma (cg:lem:component-access): the closed reduced bridge
stays above the tail energy level, uniformly over its closed coordinate product. -/
theorem componentAccessTubeClosedBridgeEnergyLower {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar r₀ : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (omegaMod : ℝ → ℝ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource
      hd U γ qa qb z n E P Hstar a rstar r₀ IY g G omegaMod)
    (rtilde δ : ℝ) (hScale : 0 < rtilde ∧ 100 * rtilde < min rstar δ)
    (I : Set ℝ) (hI : I = {s | g s < 4 * rtilde})
    (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hY : Y = {y | G y < rtilde}) :
    ∀ s ∈ closure I, ∀ y ∈ closure Y,
      Hstar - 9 * rtilde / 2 ≤ GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) := by
  have hGcont : Continuous G := continuousOn_univ.mp
    (hGeometry.profiles1.2.2.1.continuousOn isOpen_univ)
  have hgcont : Continuous g := continuousOn_univ.mp
    (hGeometry.profiles1.2.1.continuousOn isOpen_univ)
  have hgsClosed : closure I ⊆ {s | g s ≤ 4 * rtilde} := by
    apply closure_minimal ?_ (isClosed_le hgcont continuous_const)
    rw [hI]
    intro s hs
    change g s < 4 * rtilde at hs
    exact hs.le
  have hGyClosed : closure Y ⊆ {y | G y ≤ rtilde} := by
    apply closure_minimal ?_ (isClosed_le hGcont continuous_const)
    rw [hY]
    intro y hy
    change G y < rtilde at hy
    exact hy.le
  let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y =>
    GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hstar - g s + G y)
  have hrstar : 0 < rstar := hGeometry.profiles4.2.2.2
  have h100r : 100 * rtilde < rstar :=
    lt_of_lt_of_le hScale.2 (min_le_left rstar δ)
  have h4r : 4 * rstar < r₀ := hGeometry.profiles5.1
  have hsplit : ∀ s y, g s < r₀ → G y < r₀ →
      GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) =
        Hstar - g s + G y + R s y := by
    intro s y _ _
    dsimp [R]
    ring
  have hR : ∀ s y, g s < r₀ → G y < r₀ →
      |R s y| ≤ omegaMod (g s) + omegaMod (G y) := by
    intro s y hs hy
    simpa [R] using hGeometry.profiles4.2.2.1 s y hs hy
  have homega : ∀ t, 0 ≤ t → t ≤ 4 * rstar → omegaMod t ≤ t / 8 := by
    intro t ht0 ht
    exact hGeometry.profiles5.2.1 t ⟨ht0, ht⟩
  have hgNonneg : ∀ s, 0 ≤ g s := hGeometry.profiles1.2.2.2
  have hGNonneg : ∀ y, 0 ≤ G y := hGeometry.profiles2.1
  have hrtR : rtilde < r₀ := by nlinarith [hScale.1, h100r, h4r]
  intro s hs y hy
  have hgs : g s ≤ 4 * rtilde := hgsClosed hs
  have hGy : G y ≤ rtilde := hGyClosed hy
  have hgsR : g s < r₀ := lt_of_le_of_lt (le_trans hgs (by nlinarith [hScale.1])) h4r
  have hGyR : G y < r₀ := lt_of_le_of_lt hGy hrtR
  have hmodg := homega (g s) (hgNonneg s) (by nlinarith [hgs, hScale.1])
  have hmodG := homega (G y) (hGNonneg y) (by nlinarith [hGy, hScale.1, h100r])
  have hRbound : |R s y| ≤ g s / 8 + G y / 8 := by
    calc
      |R s y| ≤ omegaMod (g s) + omegaMod (G y) := hR s y hgsR hGyR
      _ ≤ g s / 8 + G y / 8 := add_le_add hmodg hmodG
  have hRlower : -(g s / 8 + G y / 8) ≤ R s y :=
    (neg_le_neg hRbound).trans (neg_abs_le (R s y))
  have henergy : Hstar - 9 * g s / 8 + 7 * G y / 8 ≤
      GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) := by
    calc
      Hstar - 9 * g s / 8 + 7 * G y / 8 =
          Hstar - g s + G y - (g s / 8 + G y / 8) := by ring
      _ ≤ Hstar - g s + G y + R s y := by linarith
      _ = GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) := (hsplit s y hgsR hGyR).symm
  have hmargin : Hstar - 9 * rtilde / 2 ≤ Hstar - 9 * g s / 8 + 7 * G y / 8 := by
    nlinarith [hgs, hGy, hGNonneg y]
  exact hmargin.trans henergy

/-- The access tube step in the proof of Lemma (cg:lem:component-access): a strict low-energy tail
cannot meet the closed reduced bridge. -/
theorem componentAccessTube_arcTailAvoidsClosedBridge {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar r₀ : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (omegaMod : ℝ → ℝ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource
      hd U γ qa qb z n E P Hstar a rstar r₀ IY g G omegaMod)
    (δ rtilde τ : ℝ) (hScale : 0 < rtilde ∧ 100 * rtilde < min rstar δ)
    (I : Set ℝ) (hI : I = {s | g s < 4 * rtilde})
    (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hY : Y = {y | G y < rtilde}) (α : ℝ → GKEK.Phase d)
    (hTail : ∀ t ∈ Set.Ioc τ 1, GKEK.ham U (α t) < Hstar - δ) :
    ∀ t ∈ Set.Ioc τ 1,
      α t ∉ closure ((fun c : GKEK.Chart (2 * d - 1) => z + P c) ''
        ((WithLp.toLp 2) '' (I ×ˢ Y))) := by
  intro t ht hIn
  rw [GKEK.Internal.Diffusive.accessChartImage_closure] at hIn
  rcases hIn with ⟨c, ⟨p, hp, rfl⟩, hα⟩
  rcases hp with ⟨hs, hy⟩
  have hLower := componentAccessTubeClosedBridgeEnergyLower hd U γ qa qb z n E P
    Hstar a rstar r₀ IY g G omegaMod hGeometry rtilde δ hScale I hI Y hY p.1 hs p.2 hy
  have hGap : Hstar - δ < Hstar - 9 * rtilde / 2 := by
    have h100δ : 100 * rtilde < δ :=
      lt_of_lt_of_le hScale.2 (min_le_right rstar δ)
    nlinarith [h100δ]
  have hTail' := hTail t ht
  rw [← hα] at hTail'
  linarith

/-- The access tube step in the proof of Lemma (cg:lem:component-access): the strict low-energy tail
cannot meet the closed bridge, including its joining time. -/
theorem componentAccessTube_arcTailIncludingJoinAvoidsClosedBridge {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (hLip : LocallyLipschitz U)
    (γ : ℝ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar r₀ : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (omegaMod : ℝ → ℝ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource
      hd U γ qa qb z n E P Hstar a rstar r₀ IY g G omegaMod)
    (δ rtilde τ : ℝ) (hScale : 0 < rtilde ∧ 100 * rtilde < min rstar δ)
    (I : Set ℝ) (hI : I = {s | g s < 4 * rtilde})
    (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hY : Y = {y | G y < rtilde}) (α : ℝ → GKEK.Phase d)
    (hα : Continuous α) (hτ : τ < 1)
    (hTail : ∀ t ∈ Set.Ioc τ 1, GKEK.ham U (α t) < Hstar - δ) :
    ∀ t ∈ Set.Icc τ 1,
      α t ∉ closure ((fun c : GKEK.Chart (2 * d - 1) => z + P c) ''
        ((WithLp.toLp 2) '' (I ×ˢ Y))) := by
  have hHam : Continuous (GKEK.ham U) := by
    have hUcont : Continuous U := LocallyLipschitz.continuous hLip
    unfold GKEK.ham
    have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
      change Continuous (WithLp.fst : GKEK.Phase d → GKEK.Pos d)
      exact WithLp.continuous_fst 2 _ _
    have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
      change Continuous (WithLp.snd : GKEK.Phase d → GKEK.Pos d)
      exact WithLp.continuous_snd 2 _ _
    exact (hUcont.comp hq).add (((continuous_norm.comp hp).pow 2).div_const (2 : ℝ))
  have hδGap : Hstar - δ < Hstar - 9 * rtilde / 2 := by
    have h100δ : 100 * rtilde < δ :=
      lt_of_lt_of_le hScale.2 (min_le_right rstar δ)
    nlinarith [h100δ]
  intro t ht
  by_cases htτ : t = τ
  · subst t
    intro hIn
    rw [GKEK.Internal.Diffusive.accessChartImage_closure] at hIn
    rcases hIn with ⟨c, ⟨p, hp, rfl⟩, hpoint⟩
    rcases hp with ⟨hs, hy⟩
    have hLower := componentAccessTubeClosedBridgeEnergyLower hd U γ qa qb z n E P
      Hstar a rstar r₀ IY g G omegaMod hGeometry rtilde δ hScale I hI Y hY
      p.1 hs p.2 hy
    have hEndpoint := componentAccessTubeTailEndpointEnergy (GKEK.ham U) hHam
      (Hstar - δ) τ α hα hτ hTail
    rw [← hpoint] at hEndpoint
    linarith
  · have ht' : t ∈ Set.Ioc τ 1 :=
      ⟨lt_of_le_of_ne ht.1 (Ne.symm htτ), ht.2⟩
    exact componentAccessTube_arcTailAvoidsClosedBridge hd U γ qa qb z n E P Hstar a
      rstar r₀ IY g G omegaMod hGeometry δ rtilde τ hScale I hI Y hY α hTail t ht'

/-- The access tube step in the proof of Lemma (cg:lem:component-access): a uniform framed tail
radius avoids the closed reduced bridge. -/
theorem componentAccessTubeHamiltonianTailAvoidanceRadius {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (hLip : LocallyLipschitz U)
    (γ : ℝ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar r₀ : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (omegaMod : ℝ → ℝ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource
      hd U γ qa qb z n E P Hstar a rstar r₀ IY g G omegaMod)
    (δ rtilde τ : ℝ) (hScale : 0 < rtilde ∧ 100 * rtilde < min rstar δ)
    (I : Set ℝ) (hI : I = {s | g s < 4 * rtilde})
    (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hY : Y = {y | G y < rtilde}) (α : ℝ → GKEK.Phase d)
    (hα : Continuous α) (hτ : τ < 1)
    (hTail : ∀ t ∈ Set.Ioc τ 1,
      GKEK.ham U (α t) < Hstar - δ)
    (frame : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) →L[ℝ] GKEK.Phase d)
    (hframe : Continuous frame) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ t ∈ Set.Icc τ 1, ∀ y,
      ‖y‖ ≤ ρ → α t + frame t y ∉ closure ((fun c : GKEK.Chart (2 * d - 1) => z + P c) ''
        ((WithLp.toLp 2) '' (I ×ˢ Y))) := by
  have hcenter := componentAccessTube_arcTailIncludingJoinAvoidsClosedBridge hd U hLip γ
    qa qb z n E P Hstar a rstar r₀ IY g G omegaMod hGeometry δ rtilde τ hScale I hI Y hY
    α hα hτ hTail
  exact componentAccessTubeExistsUniformAvoidanceRadius
    (closure ((fun c : GKEK.Chart (2 * d - 1) => z + P c) ''
      ((WithLp.toLp 2) '' (I ×ˢ Y)))) isClosed_closure τ 1 α hα frame hframe hcenter

/-- The access tube step in the proof of Lemma (cg:lem:component-access): the supplied straight
access-arc overlap satisfies the strict affine-collar energy margin. -/
theorem componentAccessTubeInitialCollarHeight {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar r₀ : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (omegaMod : ℝ → ℝ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource
      hd U γ qa qb z n E P Hstar a rstar r₀ IY g G omegaMod)
    (rtilde δ τ : ℝ) (hScale : 0 < rtilde ∧ 100 * rtilde < min rstar δ)
    (α : ℝ → GKEK.Phase d)
    (hAxis : ∀ t ∈ Set.Icc (0 : ℝ) τ,
      ∃ s, 4 * rtilde ≤ g s ∧ g s ≤ 4 * rstar ∧
        α t = z + P (WithLp.toLp 2 (s, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))))) :
    ∀ t ∈ Set.Icc (0 : ℝ) τ,
      GKEK.ham U (α t) ≤ Hstar - 19 * rtilde / 8 := by
  intro t ht
  obtain ⟨s, hgsLower, hgsUpper, hα⟩ := hAxis t ht
  have hGzero : G 0 = 0 := hGeometry.profiles2.2.2.1
  have hbound := componentAccessTubeAffineCollarHeight hd U γ qa qb z n E P
    Hstar a rstar r₀ IY g G omegaMod hGeometry rtilde δ hScale s 0 1
    ⟨hgsLower, hgsUpper⟩
    ⟨by simp [hGzero], by simpa [hGzero] using hScale.1.le⟩
    ⟨by norm_num, by norm_num⟩
  rw [hα]
  simpa using hbound

/-- The access tube step in the proof of Lemma (cg:lem:component-access): the axis data and strict
tail energy hypothesis put the entire supplied access arc strictly below the reduced bridge height.
-/
theorem componentAccessTubeHamiltonianArcHeight {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar r₀ : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (omegaMod : ℝ → ℝ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource
      hd U γ qa qb z n E P Hstar a rstar r₀ IY g G omegaMod)
    (δ rtilde τ : ℝ) (hScale : 0 < rtilde ∧ 100 * rtilde < min rstar δ)
    (α : ℝ → GKEK.Phase d)
    (hAxis : ∀ t ∈ Set.Icc (0 : ℝ) τ,
      ∃ s, 4 * rtilde ≤ g s ∧ g s ≤ 4 * rstar ∧
        α t = z + P (WithLp.toLp 2 (s, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))))
    (hTail : ∀ t ∈ Set.Ioc τ 1,
      GKEK.ham U (α t) < Hstar - δ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, GKEK.ham U (α t) < Hstar - rtilde := by
  have hprefix := componentAccessTubeInitialCollarHeight hd U γ qa qb z n E P
    Hstar a rstar r₀ IY g G omegaMod hGeometry rtilde δ τ hScale α hAxis
  have hrtδ : 100 * rtilde < δ :=
    lt_of_lt_of_le hScale.2 (min_le_right rstar δ)
  exact componentAccessTubeStrictArcHeight (GKEK.ham U) Hstar δ rtilde τ α
    ⟨hScale.1, hrtδ⟩ hprefix hTail

/-- The access tube step in the proof of Lemma (cg:lem:component-access): once a smooth frame is
supplied, one uniform radius keeps the entire framed access arc below the required energy. -/
theorem componentAccessTubeHamiltonianTubeRadius {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (hLip : LocallyLipschitz U)
    (γ : ℝ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar r₀ : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (omegaMod : ℝ → ℝ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource
      hd U γ qa qb z n E P Hstar a rstar r₀ IY g G omegaMod)
    (δ rtilde τ : ℝ) (hScale : 0 < rtilde ∧ 100 * rtilde < min rstar δ)
    (α : ℝ → GKEK.Phase d) (hα : Continuous α)
    (hAxis : ∀ t ∈ Set.Icc (0 : ℝ) τ,
      ∃ s, 4 * rtilde ≤ g s ∧ g s ≤ 4 * rstar ∧
        α t = z + P (WithLp.toLp 2 (s, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))))
    (hTail : ∀ t ∈ Set.Ioc τ 1,
      GKEK.ham U (α t) < Hstar - δ)
    (frame : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) →L[ℝ] GKEK.Phase d)
    (hframe : Continuous frame) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ y, ‖y‖ ≤ ρ → GKEK.ham U (α t + frame t y) < Hstar - rtilde := by
  have hHam : Continuous (GKEK.ham U) := by
    have hUcont : Continuous U := LocallyLipschitz.continuous hLip
    unfold GKEK.ham
    have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
      change Continuous (WithLp.fst : GKEK.Phase d → GKEK.Pos d)
      exact WithLp.continuous_fst 2 _ _
    have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
      change Continuous (WithLp.snd : GKEK.Phase d → GKEK.Pos d)
      exact WithLp.continuous_snd 2 _ _
    exact (hUcont.comp hq).add (((continuous_norm.comp hp).pow 2).div_const (2 : ℝ))
  have hcenter := componentAccessTubeHamiltonianArcHeight hd U γ qa qb z n E P
    Hstar a rstar r₀ IY g G omegaMod hGeometry δ rtilde τ hScale α hAxis hTail
  exact componentAccessTubeExistsUniformEnergyRadius (GKEK.ham U) hHam (Hstar - rtilde)
    0 1 α hα frame hframe hcenter

/-- The access tube step in the proof of Lemma (cg:lem:component-access): relative smooth
approximation preserves a transverse frame when a uniform perturbation margin is available. -/
theorem componentAccessTubeTransversalityMargin
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (a b : ℝ) (hab : a ≤ b) (α : ℝ → E)
    (hαderiv : ContinuousOn (deriv α) (Set.Icc a b))
    (F : ℝ → H →L[ℝ] E) (hF : Continuous F)
    (htrans : ∀ t ∈ Set.Icc a b, ∃ L : (ℝ × H) ≃L[ℝ] E,
      ∀ τ y, L (τ, y) = τ • deriv α t + F t y) :
    ∃ ε : ℝ → ℝ, Continuous ε ∧ (∀ t, 0 < ε t) ∧
      ∀ F' : ℝ → H →L[ℝ] E,
        (∀ t ∈ Set.Icc a b, dist (F' t) (F t) < ε t) →
        ∀ t ∈ Set.Icc a b, ∃ L : (ℝ × H) ≃L[ℝ] E,
          ∀ τ y, L (τ, y) = τ • deriv α t + F' t y := by
  let X := ℝ × H
  let B : ℝ → X →L[ℝ] E := fun t =>
    ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ H) (deriv α t) +
      (F t).comp (ContinuousLinearMap.snd ℝ ℝ H)
  have hBase := htrans a ⟨le_rfl, hab⟩
  obtain ⟨Lbase, hLbase⟩ := hBase
  let clamp : ℝ → ℝ := fun t => max a (min b t)
  have hclamp : Continuous clamp := by
    change Continuous (fun t => max a (min b t))
    fun_prop
  have hclamp_mem (t : ℝ) : clamp t ∈ Set.Icc a b := by
    change a ≤ max a (min b t) ∧ max a (min b t) ≤ b
    exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hclamp_eq {t : ℝ} (ht : t ∈ Set.Icc a b) : clamp t = t := by
    dsimp [clamp]
    rw [min_eq_right ht.2, max_eq_right ht.1]
  let M : ℝ → X →L[ℝ] X := fun t => Lbase.symm.toContinuousLinearMap.comp (B (clamp t))
  have hM : Continuous M := by
    have hderiv : Continuous (fun t => deriv α (clamp t)) :=
      hαderiv.comp_continuous hclamp hclamp_mem
    have hFclamp : Continuous (fun t => F (clamp t)) := hF.comp hclamp
    have hsmul : Continuous (fun t => ContinuousLinearMap.smulRight
        (ContinuousLinearMap.fst ℝ ℝ H) (deriv α (clamp t))) := by
      exact ((ContinuousLinearMap.smulRightL ℝ X E)
        (ContinuousLinearMap.fst ℝ ℝ H)).continuous.comp hderiv
    have hFcomp : Continuous (fun t =>
        (F (clamp t)).comp (ContinuousLinearMap.snd ℝ ℝ H)) :=
      (ContinuousLinearMap.isBoundedLinearMap_comp_right
        (ContinuousLinearMap.snd ℝ ℝ H)).continuous.comp hFclamp
    change Continuous (fun t => Lbase.symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ H)
          (deriv α (clamp t)) +
        (F (clamp t)).comp (ContinuousLinearMap.snd ℝ ℝ H)))
    exact (ContinuousLinearMap.isBoundedLinearMap_comp_left
      Lbase.symm.toContinuousLinearMap).continuous.comp (hsmul.add hFcomp)
  have hMunit (t : ℝ) : IsUnit (M t) := by
    obtain ⟨L, hL⟩ := htrans (clamp t) (hclamp_mem t)
    have hB : B (clamp t) = L := by
      apply ContinuousLinearMap.ext
      intro p
      rcases p with ⟨τ, y⟩
      change τ • deriv α (clamp t) + (F (clamp t)) y = L (τ, y)
      exact (hL τ y).symm
    have hBij : Function.Bijective (M t) := by
      change Function.Bijective
        (Lbase.symm.toContinuousLinearMap.comp (B (clamp t)))
      rw [hB]
      exact (L.trans Lbase.symm).bijective
    exact ContinuousLinearMap.isUnit_iff_bijective.mpr hBij
  have hNonunitsClosed : IsClosed (nonunits (X →L[ℝ] X)) := by
    change IsClosed ({x : X →L[ℝ] X | IsUnit x}ᶜ)
    exact (Units.isOpen (R := X →L[ℝ] X)).isClosed_compl
  have hNonunitsNonempty : (nonunits (X →L[ℝ] X)).Nonempty := by
    refine ⟨0, ?_⟩
    simp [nonunits]
  let η : ℝ → ℝ := fun t => Metric.infDist (M t) (nonunits (X →L[ℝ] X))
  have hη : Continuous η := Metric.continuous_infDist_pt _ |>.comp hM
  have hηpos (t : ℝ) : 0 < η t := by
    apply (hNonunitsClosed.notMem_iff_infDist_pos hNonunitsNonempty).mp
    simp [nonunits, hMunit t]
  let C : ℝ := ‖Lbase.symm.toContinuousLinearMap‖ *
    ‖ContinuousLinearMap.snd ℝ ℝ H‖ + 1
  let ε : ℝ → ℝ := fun t => η t / C
  have hC : 0 < C := by positivity
  have hε : Continuous ε := by
    dsimp [ε]
    exact hη.div_const _
  have hεpos (t : ℝ) : 0 < ε t := div_pos (hηpos t) hC
  refine ⟨ε, hε, hεpos, ?_⟩
  intro F' hclose t ht
  let B' : X →L[ℝ] E :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ H) (deriv α t) +
      (F' t).comp (ContinuousLinearMap.snd ℝ ℝ H)
  let M' : X →L[ℝ] X := Lbase.symm.toContinuousLinearMap.comp B'
  have hBDiff : B' - B t = (F' t - F t).comp (ContinuousLinearMap.snd ℝ ℝ H) := by
    apply ContinuousLinearMap.ext
    intro p
    rcases p with ⟨τ, y⟩
    simp [B', B]
  have hMDiff : M' - M t = Lbase.symm.toContinuousLinearMap.comp (B' - B t) := by
    have hclamp' := hclamp_eq ht
    simp only [M', M, hclamp']
    apply ContinuousLinearMap.ext
    intro p
    simp [B', B]
  have hMdist_norm : ‖M' - M t‖ < η t := by
    rw [hMDiff]
    calc
      ‖Lbase.symm.toContinuousLinearMap.comp (B' - B t)‖ ≤
          ‖Lbase.symm.toContinuousLinearMap‖ * ‖B' - B t‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖Lbase.symm.toContinuousLinearMap‖ *
          (‖F' t - F t‖ * ‖ContinuousLinearMap.snd ℝ ℝ H‖) := by
        gcongr
        rw [hBDiff]
        exact ContinuousLinearMap.opNorm_comp_le _ _
      _ < η t := by
        have hdistF : ‖F' t - F t‖ < ε t := by simpa [dist_eq_norm] using hclose t ht
        have hcoeff : ‖Lbase.symm.toContinuousLinearMap‖ *
            ‖ContinuousLinearMap.snd ℝ ℝ H‖ ≤ C := by
          dsimp [C]
          nlinarith
        have hmul : ‖F' t - F t‖ * C < η t := by
          dsimp [ε] at hdistF
          exact (lt_div_iff₀ hC).mp hdistF
        calc
          ‖Lbase.symm.toContinuousLinearMap‖ *
              (‖F' t - F t‖ * ‖ContinuousLinearMap.snd ℝ ℝ H‖) =
              ‖F' t - F t‖ *
                (‖Lbase.symm.toContinuousLinearMap‖ *
                  ‖ContinuousLinearMap.snd ℝ ℝ H‖) := by ring
          _ ≤ ‖F' t - F t‖ * C := mul_le_mul_of_nonneg_left hcoeff (norm_nonneg _)
          _ < η t := hmul
  have hMdist : dist M' (M t) < η t := by
    have hd : dist M' (M t) = ‖M' - M t‖ := by
      change ‖-M' + M t‖ = ‖M' - M t‖
      calc
        ‖-M' + M t‖ = ‖-(M' - M t)‖ := by congr 1; abel
        _ = ‖M' - M t‖ := ContinuousLinearMap.opNorm_neg _
    rw [hd]
    exact hMdist_norm
  have hM'unit : IsUnit M' := by
    by_contra h
    have hM'nonunit : M' ∈ nonunits (X →L[ℝ] X) := by simpa [nonunits] using h
    have hle := Metric.infDist_le_dist_of_mem (x := M t) hM'nonunit
    exact (not_le_of_gt hMdist) (by simpa [dist_comm] using hle)
  have hM'bij : Function.Bijective M' :=
    ContinuousLinearMap.isUnit_iff_bijective.mp hM'unit
  let eM : X ≃L[ℝ] X := ContinuousLinearEquiv.ofBijective M'
    (LinearMap.ker_eq_bot.mpr hM'bij.1) (LinearMap.range_eq_top.mpr hM'bij.2)
  have hM'eq : (eM : X →L[ℝ] X) = M' := rfl
  have hBeq : eM.trans Lbase = B' := by
    apply ContinuousLinearMap.ext
    intro p
    have hp := congrArg (fun T : X →L[ℝ] X => T p) hM'eq
    change eM p = Lbase.symm (B' p) at hp
    simp [ContinuousLinearEquiv.trans_apply, hp]
  refine ⟨eM.trans Lbase, ?_⟩
  intro τ y
  have := congrArg (fun L : X →L[ℝ] E => L (τ, y)) hBeq
  exact this

/-- The access tube step in the proof of Lemma (cg:lem:component-access): relative smooth
approximation preserves a transverse frame when a uniform perturbation margin is available. -/
theorem componentAccessTubeSmoothApproximationOfTransverseFrame
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (a b : ℝ) (J S : Set ℝ) (hS : IsClosed S) (hJ : J ∈ nhdsSet S)
    (α : ℝ → E) (F : ℝ → H →L[ℝ] E)
    (hF : Continuous F) (hFJ : ContDiffOn ℝ (⊤ : ℕ∞) F J)
    (frame0 : H →L[ℝ] E) (hF0 : ∀ t ∈ S, F t = frame0)
    (ε : ℝ → ℝ) (hε : Continuous ε) (hεpos : ∀ t, 0 < ε t)
    (hstable : ∀ F' : ℝ → H →L[ℝ] E,
      (∀ t ∈ Set.Icc a b, dist (F' t) (F t) < ε t) →
      ∀ t ∈ Set.Icc a b, ∃ L : (ℝ × H) ≃L[ℝ] E,
        ∀ τ y, L (τ, y) = τ • deriv α t + F' t y) :
    ∃ F' : ℝ → H →L[ℝ] E,
      ContDiff ℝ (⊤ : ℕ∞) F' ∧ (∀ t ∈ S, F' t = frame0) ∧
        ∀ t ∈ Set.Icc a b, ∃ L : (ℝ × H) ≃L[ℝ] E,
          ∀ τ y, L (τ, y) = τ • deriv α t + F' t y := by
  obtain ⟨F', hF'smooth, hclose, hF'eq, _⟩ :=
    hF.exists_contDiff_approx_and_eqOn (⊤ : ℕ∞) hε (fun t => hεpos t) hS hJ hFJ
  refine ⟨F', hF'smooth, ?_, hstable F' (fun t _ => hclose t)⟩
  intro t ht
  exact (hF'eq ht).trans (hF0 t ht)

/-- The access tube step in the proof of Lemma (cg:lem:component-access): an anchored continuous
transverse frame that is already smooth near its anchor has a smooth anchored transverse
approximation on a neighborhood of the whole arc. -/
theorem componentAccessTubeSmoothAnchoredTransverseFrame
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (a b : ℝ) (hab : a ≤ b) (J S : Set ℝ) (hS : IsClosed S) (hJ : J ∈ nhdsSet S)
    (α : ℝ → E) (hαderiv : ContinuousOn (deriv α) (Set.Icc a b))
    (F : ℝ → H →L[ℝ] E) (hF : Continuous F)
    (hFJ : ContDiffOn ℝ (⊤ : ℕ∞) F J)
    (frame0 : H →L[ℝ] E) (hF0 : ∀ t ∈ S, F t = frame0)
    (htrans : ∀ t ∈ Set.Icc a b, ∃ L : (ℝ × H) ≃L[ℝ] E,
      ∀ τ y, L (τ, y) = τ • deriv α t + F t y) :
    ∃ frame : ℝ → H →L[ℝ] E,
      ContDiff ℝ (⊤ : ℕ∞) frame ∧ (∀ t ∈ S, frame t = frame0) ∧
        ∀ t ∈ Set.Icc a b, ∃ L : (ℝ × H) ≃L[ℝ] E,
          ∀ τ y, L (τ, y) = τ • deriv α t + frame t y := by
  obtain ⟨ε, hε, hεpos, hstable⟩ := componentAccessTubeTransversalityMargin
    a b hab α hαderiv F hF htrans
  exact componentAccessTubeSmoothApproximationOfTransverseFrame
    a b J S hS hJ α F hF hFJ frame0 hF0 ε hε hεpos hstable

set_option maxHeartbeats 400000 in
-- The composed chart and inverse witnesses exceed the default budget when checked together.
/-- The access tube step in the proof of Lemma (cg:lem:component-access): the supplied access arcs
extend to one smooth open chart tube around the closed reduced bridge, with terminal faces and the
required energy bound. -/
theorem componentAccessTube {d : ℕ} (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1) (U :
    GKEK.Pos d → ℝ) (γ : ℝ) (qa qb : GKEK.Pos d) (z n : GKEK.Phase d) (E : EuclideanSpace ℝ (Fin (2
    * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (Hstar a rstar :
    ℝ) (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))) (hStanding : GKEK.Standing U qa qb)
    (lam : ℝ) (hLevel : GKEK.IsLevel U qa qb lam) (A B : Set (GKEK.Phase d)) (hA : GKEK.IsTerminal U
    lam qa A) (hB : GKEK.IsTerminal U lam qb B) (r₀ : ℝ) (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 *
    d - 1)) → ℝ) (omegaMod : ℝ → ℝ) (hγ : 0 < γ) (hGeometry :
    GKEK.Internal.Diffusive.DiffusiveGeometrySource hd U γ qa qb z n E P Hstar a rstar r₀ IY g G
    omegaMod) (δ₀ δ : ℝ) (Ominus Oplus : Set (GKEK.Phase d)) (sOldMinus sOldPlus : ℝ) (hIslands : 0
    < δ₀ ∧ 0 < δ ∧ δ < δ₀ ∧ δ < rstar ∧ Ominus = connectedComponentIn {x | GKEK.ham U x < Hstar -
    δ₀} (GKEK.Phase.mk qa 0) ∧ Oplus = connectedComponentIn {x | GKEK.ham U x < Hstar - δ₀}
    (GKEK.Phase.mk qb 0) ∧ IY.1 = Set.Ioo sOldMinus sOldPlus ∧ (fun c => z + P c) '' ((WithLp.toLp
    2) '' ({sOldMinus} ×ˢ closure IY.2)) ⊆ Ominus ∧ (fun c => z + P c) '' ((WithLp.toLp 2) ''
    ({sOldPlus} ×ˢ closure IY.2)) ⊆ Oplus ∧ Ominus ⊆ {x | GKEK.ham U x < Hstar - δ} ∧ Oplus ⊆ {x |
    GKEK.ham U x < Hstar - δ}) (rtilde : ℝ) (hScale : 0 < rtilde ∧ 100 * rtilde < min rstar δ) (I :
    Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1)))) (hI : I = {s | (g) s < 4 * rtilde}) (hY :
    Y = {y | (G) y < rtilde}) (sMinus sPlus : ℝ) (hEnds : I = Set.Ioo sMinus sPlus ∧ I = {s | (g) s
    < 4 * rtilde}) (τminus τplus : ℝ) (hTau : 0 < τminus ∧ τminus < 1 ∧ 0 < τplus ∧ τplus < 1) (α β
    : ℝ → GKEK.Phase d) (hArcs : ContDiff ℝ ∞ α ∧ ContDiff ℝ ∞ β ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasFDerivWithinAt α (fderiv ℝ α t) (Set.Icc (0 : ℝ) 1) t
      ∧ fderiv ℝ α t ≠ 0) ∧ (∀ t ∈ Set.Icc (0 :
    ℝ) 1, HasFDerivWithinAt β (fderiv ℝ β t) (Set.Icc (0 : ℝ) 1) t ∧ fderiv ℝ β t ≠ 0) ∧ Set.InjOn α
    (Set.Icc (0 : ℝ) 1) ∧ Set.InjOn β (Set.Icc (0 : ℝ) 1) ∧ Disjoint (Set.range α) (Set.range β) ∧ α
    0 = z + P (WithLp.toLp 2 (sMinus, 0)) ∧ β 0 = z + P (WithLp.toLp 2 (sPlus, 0)) ∧ α 1 ∈ interior
    A ∧ β 1 ∈ interior B ∧ (∀ t ∈ Set.Ioo 0 τminus, α t ∉ closure ((fun c => z + P c) ''
    ((WithLp.toLp 2) '' (I ×ˢ Y)))) ∧ (∀ t ∈ Set.Ioo 0 τplus, β t ∉ closure ((fun c => z + P c) ''
    ((WithLp.toLp 2) '' (I ×ˢ Y)))) ∧ (∀ t ∈ Set.Icc (0 : ℝ) τminus, GKEK.ham U (α t) ≤ Hstar -
    rtilde) ∧ (∀ t ∈ Set.Icc (0 : ℝ) τplus, GKEK.ham U (β t) ≤ Hstar - rtilde) ∧ (∀ t ∈ Set.Ioc
    τminus 1,
    α t ∉ closure ((fun c => z + P c) '' ((WithLp.toLp 2) '' ({s | 4 * rtilde ≤ (g) s ∧ (g)
    s ≤ 8 * rtilde} ×ˢ {y | (G) y ≤ rtilde}))) ∧ GKEK.ham U (α t) < Hstar - δ) ∧ (∀ t ∈ Set.Ioc
    τplus 1,
    β t ∉ closure ((fun c => z + P c) '' ((WithLp.toLp 2) '' ({s | 4 * rtilde ≤ (g) s ∧ (g)
    s ≤ 8 * rtilde} ×ˢ {y | (G) y ≤ rtilde}))) ∧ GKEK.ham U (β t) < Hstar - δ) ∧ (∀ t ∈ Set.Icc (0 :
    ℝ) τminus, ∃ s, 4 * rtilde ≤ (g) s ∧ (g) s ≤ 4 * rstar ∧ α t = z + P (WithLp.toLp 2 (s, 0))) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) τplus, ∃ s, 4 * rtilde ≤ (g) s ∧ (g) s ≤ 4 * rstar ∧ β t = z + P
    (WithLp.toLp 2 (s, 0))) ∧ ∃ tOldMinus tOldPlus : ℝ, τminus < tOldMinus ∧ tOldMinus < 1 ∧ τplus <
    tOldPlus ∧ tOldPlus < 1 ∧ α tOldMinus = z + P (WithLp.toLp 2 (sOldMinus, 0)) ∧ β tOldPlus = z +
    P (WithLp.toLp 2 (sOldPlus, 0))) : ∃ tMinus tPlus : ℝ, tMinus < sMinus ∧ sPlus < tPlus ∧ ∃ Ψ :
    GKEK.Chart (2 * d - 1) → GKEK.Phase d, ∃ Ψinv : GKEK.Phase d → GKEK.Chart (2 * d - 1), ∃ O : Set
    (GKEK.Chart (2 * d - 1)), ∃ V : Set (GKEK.Phase d), IsOpen O ∧ IsOpen V ∧ (WithLp.toLp 2 ''
    (Set.Icc tMinus tPlus ×ˢ closure Y)) ⊆ O ∧ MapsTo Ψ O V ∧ MapsTo Ψinv V O ∧ (∀ c ∈ O, Ψinv (Ψ c)
    = c) ∧ (∀ x ∈ V, Ψ (Ψinv x) = x) ∧ ContDiffOn ℝ 1 Ψ O ∧ ContDiffOn ℝ 1 Ψinv V ∧ (∀ c ∈
    WithLp.toLp 2 '' (closure I ×ˢ closure Y), Ψ c = z + P c) ∧ Ψ '' (WithLp.toLp 2 '' ({tMinus} ×ˢ
    closure Y)) ⊆ interior A ∧ Ψ '' (WithLp.toLp 2 '' ({tPlus} ×ˢ closure Y)) ⊆ interior B ∧ (∀ s ∈
    Set.Icc tMinus sMinus, ∀ y ∈ closure Y, GKEK.ham U (Ψ (WithLp.toLp 2 (s, y))) ≤ Hstar - rtilde)
    ∧ (∀ s ∈ Set.Icc sPlus tPlus, ∀ y ∈ closure Y, GKEK.ham U (Ψ (WithLp.toLp 2 (s, y))) ≤ Hstar -
    rtilde) := by
  classical
  have _hLevelUsed := hLevel
  have _hAUsed := hA
  have _hBUsed := hB
  have _hIslandsUsed := hIslands
  let H := EuclideanSpace ℝ (Fin (2 * d - 1))
  let Ccoord : GKEK.Chart (2 * d - 1) ≃L[ℝ] ℝ × H :=
    WithLp.prodContinuousLinearEquiv 2 ℝ ℝ H
  let L : (ℝ × H) ≃L[ℝ] GKEK.Phase d := Ccoord.symm.trans P
  have hLcoord (s : ℝ) (y : H) : L (s, y) = P (WithLp.toLp 2 (s, y)) := by
    simp [L, Ccoord]
  have hIset : {s | g s < 4 * rtilde} = Set.Ioo sMinus sPlus :=
    hEnds.2.symm.trans hEnds.1
  have hSourceScale : 0 < rtilde ∧ 2 * rtilde ≤ rstar := by
    refine ⟨hScale.1, ?_⟩
    have h100 : 100 * rtilde < rstar := lt_of_lt_of_le hScale.2 (min_le_left _ _)
    nlinarith
  rcases accessTubeSourceBounds hd U hStanding.lip γ hγ qa qb z n E P Hstar a rstar r₀
      IY g G omegaMod hGeometry rtilde hSourceScale sMinus sPlus hIset with
    ⟨hlneg, huPos, hgCont, hgConv, hgl, hgu, hzeroK, hGbounds, hKradial,
      hHamCont, hHamLower⟩
  have hlu : sMinus < sPlus := lt_trans hlneg huPos
  let K : Set H := closure Y
  have hKcompact : IsCompact K := by
    dsimp [K]
    exact componentAccessTubeCompactY hd U γ qa qb z n E P Hstar a rstar r₀ IY
      g G omegaMod hGeometry rtilde δ hScale Y hY
  have hKradial' : ∀ y ∈ K, ∀ k ∈ Set.Icc (0 : ℝ) 1, k • y ∈ K := by
    intro y hy k hk
    have hy' : y ∈ closure {y | G y < rtilde} := by simpa [K, hY] using hy
    have hmem := hKradial y hy' k hk
    simpa [K, hY] using hmem
  have hGbounds' : ∀ y ∈ K, 0 ≤ G y ∧ G y ≤ rtilde := by
    intro y hy
    have hy' : y ∈ closure {y | G y < rtilde} := by simpa [K, hY] using hy
    exact hGbounds y hy'
  have hzeroY : (0 : H) ∈ closure Y := by simpa [hY] using hzeroK
  have hclosureI : closure I = Set.Icc sMinus sPlus := by
    rw [hEnds.1]
    exact closure_Ioo (ne_of_lt hlu)
  rcases hArcs with ⟨hαsmooth, hβsmooth, hαreg, hβreg, hαinj, hβinj,
    hdisj, hα0raw, hβ0raw, hαend, hβend, hαavoid, hβavoid, hαheight,
    hβheight, hαwide, hβwide, hαaxisRaw, hβaxisRaw, hOld⟩
  have hα0 : α 0 = z + L (sMinus, (0 : H)) := by simpa only [hLcoord] using hα0raw
  have hβ0 : β 0 = z + L (sPlus, (0 : H)) := by simpa only [hLcoord] using hβ0raw
  have hαaxis : ∀ t ∈ Set.Icc (0 : ℝ) τminus,
      ∃ s ∉ Set.Ioo sMinus sPlus, α t = z + L (s, (0 : H)) := by
    intro t ht
    obtain ⟨s, hslo, hshi, hEq⟩ := hαaxisRaw t ht
    refine ⟨s, ?_, ?_⟩
    · intro hs
      have hsI : s ∈ I := by rw [hEnds.1]; exact hs
      rw [hEnds.2] at hsI
      exact (not_lt_of_ge hslo) hsI
    · simpa only [hLcoord] using hEq
  have hβaxis : ∀ t ∈ Set.Icc (0 : ℝ) τplus,
      ∃ s ∉ Set.Ioo sMinus sPlus, β t = z + L (s, (0 : H)) := by
    intro t ht
    obtain ⟨s, hslo, hshi, hEq⟩ := hβaxisRaw t ht
    refine ⟨s, ?_, ?_⟩
    · intro hs
      have hsI : s ∈ I := by rw [hEnds.1]; exact hs
      rw [hEnds.2] at hsI
      exact (not_lt_of_ge hslo) hsI
    · simpa only [hLcoord] using hEq
  obtain ⟨p, q, hp, hq, hp0, hq0, hpAxis, hqAxis, hpDeriv, hqDeriv⟩ :=
    accessTubeAxisParameters L z sMinus sPlus τminus τplus hlu hTau.1 hTau.2.2.1
      α β hαsmooth hβsmooth
      (fun t ht => (hαreg t ⟨ht.1, le_trans ht.2 hTau.2.1.le⟩).2)
      (fun t ht => (hβreg t ⟨ht.1, le_trans ht.2 hTau.2.2.2.le⟩).2)
      hα0 hβ0 hαaxis hβaxis
  obtain ⟨aTube, c0, d0, bTube, pm, pp, hac, hcl, hud, hdb, hpm, hpp,
      hpmanti, hppmono, hpmreg, hppreg, hpmA, hpmC, hpmL, hppU, hppD, hppB,
      hpmInv, hppInv⟩ :=
    accessTubeReparametrizeArcs sMinus sPlus τminus τplus
      ⟨hTau.1, hTau.2.1⟩ ⟨hTau.2.2.1, hTau.2.2.2⟩ p q hp hq hp0 hq0
      hpDeriv hqDeriv
  have hαjoined := componentAccessTube_arcTailIncludingJoinAvoidsClosedBridge
    hd U hStanding.lip γ qa qb z n E P Hstar a rstar r₀ IY g G omegaMod hGeometry
    δ rtilde τminus hScale I hI Y hY α hαsmooth.continuous hTau.2.1
    (fun t ht => (hαwide t ht).2)
  have hβjoined := componentAccessTube_arcTailIncludingJoinAvoidsClosedBridge
    hd U hStanding.lip γ qa qb z n E P Hstar a rstar r₀ IY g G omegaMod hGeometry
    δ rtilde τplus hScale I hI Y hY β hβsmooth.continuous hTau.2.2.2
    (fun t ht => (hβwide t ht).2)
  have hαAvoidAll : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      α t ∉ closure ((fun c => z + P c) ''
        ((WithLp.toLp 2) '' (I ×ˢ Y))) := by
    intro t ht
    by_cases htτ : t < τminus
    · exact hαavoid t ⟨ht.1, htτ⟩
    · exact hαjoined t ⟨le_of_not_gt htτ, ht.2⟩
  have hβAvoidAll : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      β t ∉ closure ((fun c => z + P c) ''
        ((WithLp.toLp 2) '' (I ×ˢ Y))) := by
    intro t ht
    by_cases htτ : t < τplus
    · exact hβavoid t ⟨ht.1, htτ⟩
    · exact hβjoined t ⟨le_of_not_gt htτ, ht.2⟩
  have hAxisBridge :
      (fun s => z + L (s, (0 : H))) '' Set.Icc sMinus sPlus ⊆
        closure ((fun c => z + P c) ''
          ((WithLp.toLp 2) '' (I ×ˢ Y))) := by
    intro x hx
    rcases hx with ⟨s, hs, rfl⟩
    rw [accessChartImage_closure]
    refine ⟨WithLp.toLp 2 (s, (0 : H)), ?_, rfl⟩
    refine ⟨(s, (0 : H)), ⟨?_, ?_⟩, rfl⟩
    · simpa [hclosureI] using hs
    · exact hzeroY
  have hαAvoidSegment : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      α t ∉ (fun s => z + L (s, (0 : H))) '' Set.Icc sMinus sPlus := by
    intro t ht hmem
    exact hαAvoidAll t ht (hAxisBridge hmem)
  have hβAvoidSegment : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      β t ∉ (fun s => z + L (s, (0 : H))) '' Set.Icc sMinus sPlus := by
    intro t ht hmem
    exact hβAvoidAll t ht (hAxisBridge hmem)
  have hαregFull : ∀ t ∈ Set.Icc (0 : ℝ) 1, fderiv ℝ α t ≠ 0 :=
    fun t ht => (hαreg t ht).2
  have hβregFull : ∀ t ∈ Set.Icc (0 : ℝ) 1, fderiv ℝ β t ≠ 0 :=
    fun t ht => (hβreg t ht).2
  obtain ⟨curve, hCurveSmooth, hCurveInj, hCurveReg,
      hCurveLeft, hCurveRight, hCurveAxis⟩ :=
    accessTubeSpliceCenterline L z aTube c0 sMinus sPlus d0 bTube
      hac hcl hlu hud hdb α β hαsmooth hβsmooth hαregFull hβregFull
      hαinj hβinj hdisj pm pp hpm hpp hpmanti hppmono hpmreg hppreg
      hpmA hpmL hppU hppB
      (by
        intro s hs
        have htAxis := hpAxis (pm s) (hpmInv s hs).1
        have hparam := (hpmInv s hs).2
        calc
          α (pm s) = z + L (p (pm s), (0 : H)) := htAxis
          _ = z + L (s, (0 : H)) := by rw [hparam])
      (by
        intro s hs
        have htAxis := hqAxis (pp s) (hppInv s hs).1
        have hparam := (hppInv s hs).2
        calc
          β (pp s) = z + L (q (pp s), (0 : H)) := htAxis
          _ = z + L (s, (0 : H)) := by rw [hparam])
      hαAvoidSegment hβAvoidSegment
  have hCurveDerivCont : ContinuousOn (deriv curve) (Set.Icc aTube bTube) :=
    (hCurveSmooth.continuous_deriv (by simp)).continuousOn
  obtain ⟨frame0, hframe0Cont, hframe0Eq, hframe0Trans⟩ :=
    accessTubeContinuousAnchoredFrame L z aTube c0 d0 bTube
      hac.le (lt_trans hcl (lt_trans hlu hud)) hdb.le
      curve hCurveSmooth hCurveReg hCurveAxis
  let frameBase : H →L[ℝ] GKEK.Phase d :=
    (L : (ℝ × H) →L[ℝ] GKEK.Phase d).comp
      (ContinuousLinearMap.inr ℝ ℝ H)
  let J : Set ℝ := Set.Ioo c0 d0
  have hProfileWindows := accessTubeProfileWindows c0 sMinus sPlus d0 rtilde
    hcl hlu hud hScale.1 g hgCont hgConv hgl hgu
  rcases hProfileWindows with
    ⟨cWin, dWin, eWin, fWin, hacWin, hcdWin, hdWinL, huWinE, heWin,
      hfWinB, hProfileBound⟩
  have hFrameSmoothOnJ : ContDiffOn ℝ (⊤ : ℕ∞) frame0 J := by
    have heq : EqOn frame0 (fun _ : ℝ => frameBase) J := by
      intro t ht
      apply hframe0Eq t
      exact ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have hconst : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : ℝ => frameBase) J := contDiffOn_const
    exact hconst.congr heq
  have hJnearS : J ∈ nhdsSet (Set.Icc cWin fWin) := by
    rw [mem_nhdsSet]
    refine ⟨J, subset_rfl, isOpen_Ioo, ?_⟩
    intro t ht
    exact ⟨lt_of_lt_of_le hacWin ht.1, lt_of_le_of_lt ht.2 hfWinB⟩
  obtain ⟨frame, hFrameSmooth, hFrameAnchor, hFrameTrans⟩ :=
    componentAccessTubeSmoothAnchoredTransverseFrame aTube bTube
      (le_of_lt (lt_trans hac (lt_trans hcl (lt_trans hlu (lt_trans hud hdb))))) J
      (Set.Icc cWin fWin) isClosed_Icc hJnearS curve hCurveDerivCont
      frame0 hframe0Cont hFrameSmoothOnJ frameBase
      (by
        intro t ht
        have h := hframe0Eq t ⟨le_trans (le_of_lt hacWin) ht.1,
          le_trans ht.2 (le_of_lt hfWinB)⟩
        simpa [frameBase] using h)
      hframe0Trans
  have hKradial'': ∀ y ∈ K, ∀ k ∈ Set.Icc (0 : ℝ) 1, k • y ∈ K := hKradial'
  have hCurveAxisWin : EqOn curve (fun s => z + L (s, (0 : H)))
      (Set.Icc cWin fWin) := by
    intro s hs
    exact hCurveAxis ⟨le_trans (le_of_lt hacWin) hs.1, le_trans hs.2 (le_of_lt hfWinB)⟩
  have hLower : ∀ s ∈ Set.Icc dWin eWin, ∀ y ∈ K,
      Hstar - 9 * rtilde ≤ GKEK.ham U (z + L (s, y)) := by
    intro s hs y hy
    have hgs := hProfileBound s ⟨le_trans (le_of_lt hcdWin) hs.1,
      le_trans hs.2 (le_of_lt heWin)⟩
    have hlow := hHamLower s hgs y (by simpa [K, hY] using hy)
    simpa [hLcoord] using hlow
  have hArcMinusFull := componentAccessTubeHamiltonianArcHeight hd U γ qa qb z n E P
    Hstar a rstar r₀ IY g G omegaMod hGeometry δ rtilde τminus hScale α
    hαaxisRaw (fun t ht => (hαwide t ht).2)
  have hArcPlusFull := componentAccessTubeHamiltonianArcHeight hd U γ qa qb z n E P
    Hstar a rstar r₀ IY g G omegaMod hGeometry δ rtilde τplus hScale β
    hβaxisRaw (fun t ht => (hβwide t ht).2)
  have hCenterEstimates := accessTubeCenterlineEstimates L z aTube c0 cWin dWin
    sMinus sPlus eWin fWin d0 bTube hac hacWin hcdWin hdWinL hlu huWinE heWin hfWinB
    hdb K (GKEK.ham U) (Hstar - rtilde) (Hstar - δ) (Hstar - 9 * rtilde)
    τminus τplus (by
      have h100δ : 100 * rtilde < δ :=
        lt_of_lt_of_le hScale.2 (min_le_right rstar δ)
      nlinarith only [hScale.1, h100δ]) hLower curve α β pm pp
    hpmanti hppmono hpmA hpmC hpmL hppU hppD hppB hCurveLeft hCurveRight hCurveAxis
    hArcMinusFull hArcPlusFull (fun t ht => (hαwide t ht).2)
    (fun t ht => (hβwide t ht).2)
  have hCenterHeight : ∀ t ∈ Set.Icc aTube sMinus ∪ Set.Icc sPlus bTube,
      GKEK.ham U (curve t) < Hstar - rtilde := hCenterEstimates.1
  have hCenterAvoid : ∀ t ∈ Set.Icc aTube cWin ∪ Set.Icc fWin bTube,
      curve t ∉ (fun p : ℝ × H => z + L p) '' (Set.Icc dWin eWin ×ˢ K) :=
    hCenterEstimates.2
  have hCollarHeight : ∀ t ∈ Set.Icc dWin sMinus ∪ Set.Icc sPlus eWin,
      ∀ y ∈ K, GKEK.ham U (z + L (t, y)) ≤ Hstar - rtilde := by
    intro t ht y hy
    have htProfile : t ∈ Set.Icc cWin fWin := by
      rcases ht with ht | ht
      · exact ⟨le_trans (le_of_lt hcdWin) ht.1,
          le_trans ht.2 (le_of_lt (lt_trans hlu (lt_trans huWinE heWin)))⟩
      · exact ⟨le_trans (le_of_lt (lt_trans hcdWin (lt_trans hdWinL hlu))) ht.1,
          le_trans ht.2 (le_of_lt heWin)⟩
    have hgUpper := hProfileBound t htProfile
    have htNotI : t ∉ I := by
      intro htI
      rw [hEnds.1] at htI
      rcases ht with ht | ht
      · have hts : t ≤ sMinus := ht.2
        exact not_lt_of_ge hts htI.1
      · have hts : sPlus ≤ t := ht.1
        exact not_lt_of_ge hts htI.2
    have hgLower : 4 * rtilde ≤ g t := by
      have : ¬ g t < 4 * rtilde := by
        intro hlt
        exact htNotI (by rw [hEnds.2]; exact hlt)
      exact le_of_not_gt this
    have h100star : 100 * rtilde < rstar :=
      lt_of_lt_of_le hScale.2 (min_le_left rstar δ)
    have h8star : 8 * rtilde ≤ 4 * rstar := by
      nlinarith only [hScale.1, h100star]
    have hgTop : g t ≤ 4 * rstar := le_trans hgUpper h8star
    have hGy := hGbounds' y hy
    have hraw := componentAccessTubeAffineCollarHeight hd U γ qa qb z n E P
      Hstar a rstar r₀ IY g G omegaMod hGeometry rtilde δ hScale t y 1
      ⟨hgLower, hgTop⟩ hGy ⟨by norm_num, by norm_num⟩
    have hgap : Hstar - 19 * rtilde / 8 ≤ Hstar - rtilde := by
      nlinarith only [hScale.1]
    have hraw' : GKEK.ham U (z + L (t, y)) ≤ Hstar - 19 * rtilde / 8 := by
      simpa [hLcoord] using hraw
    exact hraw'.trans hgap
  have hCurveA : curve aTube ∈ interior A := by
    have hEq : curve aTube = α 1 := by
      calc
        curve aTube = (α ∘ pm) aTube := hCurveLeft ⟨le_rfl, le_of_lt (lt_trans hac hcl)⟩
        _ = α 1 := by simp [Function.comp_apply, hpmA]
    rw [hEq]
    exact hαend
  have hCurveB : curve bTube ∈ interior B := by
    have hEq : curve bTube = β 1 := by
      calc
        curve bTube = (β ∘ pp) bTube := hCurveRight ⟨le_of_lt (lt_trans hud hdb), le_rfl⟩
        _ = β 1 := by simp [Function.comp_apply, hppB]
    rw [hEq]
    exact hβend
  obtain ⟨T, hTsmooth, hTinj, hTlocal, hTcore, hTfaces, hTenergy⟩ :=
    accessTubeTaperedMap L z aTube cWin dWin sMinus sPlus eWin fWin bTube
      (lt_trans hac hacWin) hcdWin hdWinL hlu huWinE heWin
      (lt_trans hfWinB hdb) K hKcompact hKradial''
      curve hCurveSmooth hCurveInj hCurveAxisWin frame hFrameSmooth
      (by
        intro t ht y
        have hEq := hFrameAnchor t ht
        simpa [frameBase] using congrArg (fun f : H →L[ℝ] GKEK.Phase d => f y) hEq)
      hFrameTrans hCenterAvoid (GKEK.ham U) hHamCont (Hstar - rtilde)
      hCenterHeight hCollarHeight (interior A) (interior B)
      isOpen_interior isOpen_interior hCurveA hCurveB
  let Kparam : Set (ℝ × H) := Set.Icc aTube bTube ×ˢ K
  have hKparam : IsCompact Kparam := by
    dsimp [Kparam]
    exact isCompact_Icc.prod hKcompact
  have hTcontinuous : Continuous T := hTsmooth.continuous
  obtain ⟨Φ, hKΦ, hΦT⟩ :=
    accessTubeOpenDiffeomorphism Kparam hKparam T hTcontinuous hTinj hTlocal
  let e : (ℝ × H) ≃L[ℝ] GKEK.Chart (2 * d - 1) := Ccoord.symm
  obtain ⟨Ψ, Ψinv, O, V, hO, hV, hOK, hMaps, hMapsInv, hInvL, hInvR,
      hΨsmooth, hΨinvSmooth, hΨT⟩ :=
    accessTubeTransportInverse e Kparam T Φ hKΦ hΦT
  have he (s : ℝ) (y : H) : e (s, y) = WithLp.toLp 2 (s, y) := by
    simp [e, Ccoord]
  have hOinc : (WithLp.toLp 2) '' (Set.Icc aTube bTube ×ˢ closure Y) ⊆ O := by
    rintro c ⟨p, hp, rfl⟩
    rcases p with ⟨s, y⟩
    rcases hp with ⟨hs, hy⟩
    have h := hOK ⟨(s, y), ⟨hs, by simpa [K] using hy⟩, rfl⟩
    simpa only [he] using h
  have hTaffineCore : ∀ s ∈ Set.Icc sMinus sPlus, ∀ y ∈ K,
      T (s, y) = z + L (s, y) := by
    intro s hs y hy
    exact hTcore ⟨hs, hy⟩
  have hΨaffine : ∀ c ∈ (WithLp.toLp 2) '' (closure I ×ˢ closure Y),
      Ψ c = z + P c := by
    rintro c ⟨p, hp, rfl⟩
    rcases p with ⟨s, y⟩
    rcases hp with ⟨hs, hy⟩
    have hs' : s ∈ Set.Icc sMinus sPlus := by simpa [hclosureI] using hs
    have hy' : y ∈ K := by simpa [K] using hy
    have hΨeq : Ψ (WithLp.toLp 2 (s, y)) = T (s, y) := by
      rw [← he]
      exact hΨT (s, y)
    calc
      Ψ (WithLp.toLp 2 (s, y)) = T (s, y) := hΨeq
      _ = z + L (s, y) := hTaffineCore s hs' y hy'
      _ = z + P (WithLp.toLp 2 (s, y)) := by rw [hLcoord]
  have hΨleftFace : Ψ '' ((WithLp.toLp 2) '' ({aTube} ×ˢ closure Y)) ⊆ interior A := by
    rintro x ⟨c, hc, rfl⟩
    rcases hc with ⟨p, hp, rfl⟩
    rcases p with ⟨s, y⟩
    rcases hp with ⟨hs, hy⟩
    have hsEq : s = aTube := Set.mem_singleton_iff.mp hs
    subst s
    have hy' : y ∈ K := by simpa [K] using hy
    have hΨeq : Ψ (WithLp.toLp 2 (aTube, y)) = T (aTube, y) := by
      rw [← he]
      exact hΨT (aTube, y)
    rw [hΨeq]
    exact (hTfaces y hy').1
  have hΨrightFace : Ψ '' ((WithLp.toLp 2) '' ({bTube} ×ˢ closure Y)) ⊆ interior B := by
    rintro x ⟨c, hc, rfl⟩
    rcases hc with ⟨p, hp, rfl⟩
    rcases p with ⟨s, y⟩
    rcases hp with ⟨hs, hy⟩
    have hsEq : s = bTube := Set.mem_singleton_iff.mp hs
    subst s
    have hy' : y ∈ K := by simpa [K] using hy
    have hΨeq : Ψ (WithLp.toLp 2 (bTube, y)) = T (bTube, y) := by
      rw [← he]
      exact hΨT (bTube, y)
    rw [hΨeq]
    exact (hTfaces y hy').2
  have hΨenergyLeft : ∀ s ∈ Set.Icc aTube sMinus, ∀ y ∈ closure Y,
      GKEK.ham U (Ψ (WithLp.toLp 2 (s, y))) ≤ Hstar - rtilde := by
    intro s hs y hy
    have hy' : y ∈ K := by simpa [K] using hy
    have hΨeq : Ψ (WithLp.toLp 2 (s, y)) = T (s, y) := by
      rw [← he]
      exact hΨT (s, y)
    rw [hΨeq]
    exact hTenergy s (Or.inl ⟨hs.1, hs.2⟩) y hy'
  have hΨenergyRight : ∀ s ∈ Set.Icc sPlus bTube, ∀ y ∈ closure Y,
      GKEK.ham U (Ψ (WithLp.toLp 2 (s, y))) ≤ Hstar - rtilde := by
    intro s hs y hy
    have hy' : y ∈ K := by simpa [K] using hy
    have hΨeq : Ψ (WithLp.toLp 2 (s, y)) = T (s, y) := by
      rw [← he]
      exact hΨT (s, y)
    rw [hΨeq]
    exact hTenergy s (Or.inr ⟨hs.1, hs.2⟩) y hy'
  refine ⟨aTube, bTube, hac.trans hcl, hud.trans hdb, ?_⟩
  exact ⟨Ψ, Ψinv, O, V, hO, hV, hOinc, hMaps, hMapsInv, hInvL, hInvR,
    hΨsmooth, hΨinvSmooth, hΨaffine, hΨleftFace, hΨrightFace,
    hΨenergyLeft, hΨenergyRight⟩

end GKEK.Internal.Diffusive

end
