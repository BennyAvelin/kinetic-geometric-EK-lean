/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.Defs
public import GeometricKineticEK.Helper.Std.StdC1HypersurfaceLocalGraph

/-!
# Local graph characterizations for C¹ hypersurfaces and domains
-/

@[expose] public section

open Set Topology
open scoped Manifold

namespace GKEK.Internal.Assembly

/-- The agreement of the local-graph definitions of C¹ hypersurfaces and domains with the source
notions: closed subsets with a boundaryless embedded subtype structure are exactly the frozen C¹
hypersurfaces, and frozen C¹ domains are exactly the stated local one-sided graph domains (frozen
`ek_cusp`; manuscript definitions `ek-geometry`, and Definition (sh:def:cuts)). -/
theorem c1LocalGraphs {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (hm : Module.finrank ℝ E = m + 1) :
    (∀ S : Set E,
      ((IsClosed S ∧ ∃ cs : ChartedSpace (EuclideanSpace ℝ (Fin m)) {x : E // x ∈ S},
        GKEK.Internal.Assembly.c1EmbeddedSubtype S cs) ↔
        GKEK.IsC1Hypersurface S hm)) ∧
    (∀ O : Set E,
      GKEK.IsC1Domain O hm ↔
        IsOpen O ∧ ∀ z ∈ frontier O,
          ∃ Ψ : E ≃ᵃⁱ[ℝ] GKEK.Chart m,
          ∃ h : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ 1 h ∧
          ∃ V ∈ 𝓝 z,
            ((∀ y ∈ V,
                (y ∈ O ↔ (WithLp.ofLp (Ψ y)).1 < h (WithLp.ofLp (Ψ y)).2) ∧
                (y ∈ frontier O ↔ (WithLp.ofLp (Ψ y)).1 = h (WithLp.ofLp (Ψ y)).2)) ∨
             (∀ y ∈ V,
                (y ∈ O ↔ h (WithLp.ofLp (Ψ y)).2 < (WithLp.ofLp (Ψ y)).1) ∧
                (y ∈ frontier O ↔ (WithLp.ofLp (Ψ y)).1 = h (WithLp.ofLp (Ψ y)).2)))) := by
  refine ⟨?_, ?_⟩
  · intro S
    rcases GKEK.Internal.Std.c1HypersurfaceLocalGraph hm S with
      ⟨hemb, hhyp, _⟩
    constructor
    · rintro ⟨hclosed, hcs⟩
      have hcs' : ∃ cs : ChartedSpace (EuclideanSpace ℝ (Fin m)) {x : E // x ∈ S},
          letI : ChartedSpace (EuclideanSpace ℝ (Fin m)) {x : E // x ∈ S} := cs
          IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) 1 {x : E // x ∈ S} ∧
          Manifold.IsSmoothEmbedding (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (𝓘(ℝ, E)) 1
            (fun x : {x : E // x ∈ S} ↦ x.1) := by
        simpa only [GKEK.Internal.Assembly.c1EmbeddedSubtype] using hcs
      exact hhyp.mpr ⟨hclosed, hemb.mp hcs'⟩
    · intro hS
      rcases hhyp.mp hS with ⟨hclosed, hgraph⟩
      refine ⟨hclosed, ?_⟩
      simpa only [GKEK.Internal.Assembly.c1EmbeddedSubtype] using hemb.mpr hgraph
  · intro O
    exact GKEK.Internal.Std.c1DomainOneSidedGraphCharacterization hm O

end GKEK.Internal.Assembly

end
