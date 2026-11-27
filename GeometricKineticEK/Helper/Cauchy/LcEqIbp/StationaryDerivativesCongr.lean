/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

/-!
# Germ congruence for stationary derivatives
-/

@[expose] public noncomputable section

open Filter Topology
open scoped Laplacian

namespace GKEK.Internal.Cauchy

private theorem lionsStationaryPhaseMkQ_continuous {d : ℕ} (p : Pos d) :
    Continuous (fun q : Pos d => Phase.mk q p) := by
  change Continuous (fun q : Pos d => WithLp.toLp 2 (q, p))
  exact (WithLp.prod_continuous_toLp 2 (Pos d) (Pos d)).comp
    (continuous_id.prodMk continuous_const)

private theorem lionsStationaryPhaseMkP_continuous {d : ℕ} (q : Pos d) :
    Continuous (fun p : Pos d => Phase.mk q p) := by
  change Continuous (fun p : Pos d => WithLp.toLp 2 (q, p))
  exact (WithLp.prod_continuous_toLp 2 (Pos d) (Pos d)).comp
    (continuous_const.prodMk continuous_id)

/-- Germ stability of the stationary derivatives used in the localized weighted integration by
parts. -/
theorem lionsStationaryDerivatives_congr {d : ℕ} (f g : Phase d → ℝ) (x : Phase d)
    (hf : ContDiffAt ℝ 2 f x) (heq : f =ᶠ[𝓝 x] g) :
    GKEK.gradQ (fun z => f z.2) (0, x) = GKEK.gradQ (fun z => g z.2) (0, x) ∧
      GKEK.gradP (fun z => f z.2) (0, x) = GKEK.gradP (fun z => g z.2) (0, x) ∧
      GKEK.lapP (fun z => f z.2) (0, x) = GKEK.lapP (fun z => g z.2) (0, x) := by
  have _hfG : ContDiffAt ℝ 2 g x := hf.congr_of_eventuallyEq heq.symm
  have hcenter : Phase.mk x.q x.p = x := by
    apply WithLp.ofLp_injective
    rfl
  have hmapQ : Tendsto (fun q : Pos d => Phase.mk q x.p) (𝓝 x.q) (𝓝 x) := by
    rw [← hcenter]
    exact (lionsStationaryPhaseMkQ_continuous x.p).continuousAt.tendsto
  have hmapP : Tendsto (fun p : Pos d => Phase.mk x.q p) (𝓝 x.p) (𝓝 x) := by
    rw [← hcenter]
    exact (lionsStationaryPhaseMkP_continuous x.q).continuousAt.tendsto
  have hq : (fun q : Pos d => f (Phase.mk q x.p)) =ᶠ[𝓝 x.q]
      fun q => g (Phase.mk q x.p) := by
    exact heq.comp_tendsto hmapQ
  have hp : (fun p : Pos d => f (Phase.mk x.q p)) =ᶠ[𝓝 x.p]
      fun p => g (Phase.mk x.q p) := by
    exact heq.comp_tendsto hmapP
  constructor
  · change gradient (fun q : Pos d => f (Phase.mk q x.p)) x.q =
      gradient (fun q : Pos d => g (Phase.mk q x.p)) x.q
    exact hq.gradient_eq
  constructor
  · change gradient (fun p : Pos d => f (Phase.mk x.q p)) x.p =
      gradient (fun p : Pos d => g (Phase.mk x.q p)) x.p
    exact hp.gradient_eq
  · change Δ (fun p : Pos d => f (Phase.mk x.q p)) x.p =
      Δ (fun p : Pos d => g (Phase.mk x.q p)) x.p
    exact (InnerProductSpace.laplacian_congr_nhds hp).eq_of_nhds

end GKEK.Internal.Cauchy

end
