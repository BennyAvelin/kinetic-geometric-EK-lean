/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Potential extension near a compact phase set
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace GKEK.Internal.Cauchy

private theorem potentialExtension_projQ_isOpen {d : ℕ} (D : Set (GKEK.Phase d))
    (hD : IsOpen D) : IsOpen (GKEK.projQ D) := by
  have hqOpen : IsOpenMap (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
    change IsOpenMap ((Prod.fst : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d) ∘
      WithLp.ofLp)
    exact isOpenMap_fst.comp
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).isOpenMap
  exact hqOpen D hD

/-- A step in the proof of equation (ca:eq:kinetic-mollified-equation); extend the local potential
to a globally locally Lipschitz function agreeing near the compact phase set. -/
theorem exists_locallyLipschitz_eventuallyEq_on_phaseCompact {d : ℕ}
    (U : GKEK.Pos d → ℝ) (D K : Set (GKEK.Phase d)) (hD : IsOpen D)
    (hK : IsCompact K) (hKD : K ⊆ D)
    (hU : LocallyLipschitzOn (GKEK.projQ D) U) :
    ∃ V : GKEK.Pos d → ℝ, LocallyLipschitz V ∧
      ∀ x ∈ K, U =ᶠ[𝓝 x.q] V := by
  classical
  have hqcont : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous ((Prod.fst : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d) ∘
      WithLp.ofLp)
    exact continuous_fst.comp
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).continuous
  let Q : Set (GKEK.Pos d) := GKEK.Phase.q '' K
  have hQcompact : IsCompact Q := by
    dsimp [Q]
    exact hK.image hqcont
  have hQproj : Q ⊆ GKEK.projQ D := by
    rintro q ⟨x, hx, rfl⟩
    exact ⟨x, hKD hx, rfl⟩
  have hprojOpen : IsOpen (GKEK.projQ D) := potentialExtension_projQ_isOpen D hD
  obtain ⟨L, hLcompact, _hLclosed, hQL, hLU⟩ :=
    exists_compact_closed_between hQcompact hprojOpen hQproj
  obtain ⟨C, hLip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    hLcompact (hU.mono hLU)
  obtain ⟨V, hVlip, hVU⟩ := hLip.extend_real
  refine ⟨V, hVlip.locallyLipschitz, ?_⟩
  intro x hx
  have hxQ : x.q ∈ Q := ⟨x, hx, rfl⟩
  have hxInterior : x.q ∈ interior L := hQL hxQ
  filter_upwards [isOpen_interior.mem_nhds hxInterior] with q hq
  exact hVU (interior_subset hq)

end GKEK.Internal.Cauchy

end
