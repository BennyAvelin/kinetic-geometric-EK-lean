/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseFDeriv
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseHessian
public import GeometricKineticEK.Helper.Cauchy.LcEqIbp.StationaryDerivativesCongr

import TauCeti.Analysis.Calculus.Gradient

/-!
# Differential data for phase tests
-/

@[expose] public noncomputable section

open Filter Set Topology
open scoped ContDiff Laplacian

namespace GKEK.Internal.Cauchy

private theorem cauchyPhaseGradQ_eq_phaseQ_gradient {d : ℕ}
    (g : Phase d → ℝ) (hg : ContDiff ℝ 1 g) (x : Phase d) :
    GKEK.gradQ (fun z => g z.2) (0, x) = Phase.q (gradient g x) := by
  have hinner (q : Pos d) :
      inner ℝ q (GKEK.gradQ (fun z => g z.2) (0, x)) =
        inner ℝ (Phase.q (gradient g x)) q := by
    have hsplit := phase_fderiv_eq_inner_gradQ_add_inner_gradP g hg x q 0
    have hgrad : inner ℝ (gradient g x) (Phase.mk q 0) =
        fderiv ℝ g x (Phase.mk q 0) := inner_gradient_left
    calc
      inner ℝ q (GKEK.gradQ (fun z => g z.2) (0, x)) =
          fderiv ℝ g x (Phase.mk q 0) := by simpa using hsplit.symm
      _ = inner ℝ (gradient g x) (Phase.mk q 0) := hgrad.symm
      _ = inner ℝ (Phase.q (gradient g x)) q := by
        rw [WithLp.prod_inner_apply]
        simp [Phase.mk, Phase.q]
  let v := GKEK.gradQ (fun z => g z.2) (0, x)
  let w := Phase.q (gradient g x)
  have hinner' (q : Pos d) : inner ℝ q v = inner ℝ w q := by
    simpa [v, w] using hinner q
  have hself : inner ℝ (v - w) (v - w) = 0 := by
    simp only [inner_sub_left, inner_sub_right]
    have hv := hinner' v
    have hw := hinner' w
    have hsym := real_inner_comm v w
    nlinarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

private theorem cauchyPhaseGradP_eq_phaseP_gradient {d : ℕ}
    (g : Phase d → ℝ) (hg : ContDiff ℝ 1 g) (x : Phase d) :
    GKEK.gradP (fun z => g z.2) (0, x) = Phase.p (gradient g x) := by
  have hinner (p : Pos d) :
      inner ℝ p (GKEK.gradP (fun z => g z.2) (0, x)) =
        inner ℝ (Phase.p (gradient g x)) p := by
    have hsplit := phase_fderiv_eq_inner_gradQ_add_inner_gradP g hg x 0 p
    have hgrad : inner ℝ (gradient g x) (Phase.mk 0 p) =
        fderiv ℝ g x (Phase.mk 0 p) := inner_gradient_left
    calc
      inner ℝ p (GKEK.gradP (fun z => g z.2) (0, x)) =
          fderiv ℝ g x (Phase.mk 0 p) := by simpa using hsplit.symm
      _ = inner ℝ (gradient g x) (Phase.mk 0 p) := hgrad.symm
      _ = inner ℝ (Phase.p (gradient g x)) p := by
        rw [WithLp.prod_inner_apply]
        simp [Phase.mk, Phase.p]
  let v := GKEK.gradP (fun z => g z.2) (0, x)
  let w := Phase.p (gradient g x)
  have hinner' (p : Pos d) : inner ℝ p v = inner ℝ w p := by
    simpa [v, w] using hinner p
  have hself : inner ℝ (v - w) (v - w) = 0 := by
    simp only [inner_sub_left, inner_sub_right]
    have hv := hinner' v
    have hw := hinner' w
    have hsym := real_inner_comm v w
    nlinarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

private theorem cauchyContinuousGradient {d : ℕ} (g : Phase d → ℝ)
    (hg : ContDiff ℝ ∞ g) : Continuous (gradient g) := by
  change Continuous ((InnerProductSpace.toDual ℝ (Phase d)).symm ∘ fderiv ℝ g)
  exact (InnerProductSpace.toDual ℝ (Phase d)).symm.continuous.comp
    (hg.continuous_fderiv (by norm_num))

private theorem cauchyPhaseQContinuous {d : ℕ} (g : Phase d → ℝ)
    (hg : ContDiff ℝ ∞ g) :
    Continuous (fun x => GKEK.gradQ (fun z => g z.2) (0, x)) := by
  have hq : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous ((Prod.fst : Pos d × Pos d → Pos d) ∘ WithLp.ofLp)
    exact continuous_fst.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
  have heq : (fun x : Phase d => GKEK.gradQ (fun z => g z.2) (0, x)) =
      fun x => Phase.q (gradient g x) := by
    funext x
    exact cauchyPhaseGradQ_eq_phaseQ_gradient g (hg.of_le (by norm_num)) x
  rw [heq]
  exact hq.comp (cauchyContinuousGradient g hg)

private theorem cauchyPhasePContinuous {d : ℕ} (g : Phase d → ℝ)
    (hg : ContDiff ℝ ∞ g) :
    Continuous (fun x => GKEK.gradP (fun z => g z.2) (0, x)) := by
  have hp : Continuous (Phase.p : Phase d → Pos d) := by
    change Continuous ((Prod.snd : Pos d × Pos d → Pos d) ∘ WithLp.ofLp)
    exact continuous_snd.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
  have heq : (fun x : Phase d => GKEK.gradP (fun z => g z.2) (0, x)) =
      fun x => Phase.p (gradient g x) := by
    funext x
    exact cauchyPhaseGradP_eq_phaseP_gradient g (hg.of_le (by norm_num)) x
  rw [heq]
  exact hp.comp (cauchyContinuousGradient g hg)

private theorem cauchyPhaseLapPContinuous {d : ℕ} (g : Phase d → ℝ)
    (hg : ContDiff ℝ 2 g) :
    Continuous (fun x => GKEK.lapP (fun z => g z.2) (0, x)) := by
  have hiter : Continuous (iteratedFDeriv ℝ 2 g) :=
    hg.continuous_iteratedFDeriv (by norm_num)
  have heq : (fun x : Phase d => GKEK.lapP (fun z => g z.2) (0, x)) =
      fun x => ∑ i : Fin d, iteratedFDeriv ℝ 2 g x
        ![Phase.mk 0 (EuclideanSpace.single i 1),
          Phase.mk 0 (EuclideanSpace.single i 1)] := by
    funext x
    exact lapP_eq_sum_iteratedFDeriv g hg x
  rw [heq]
  have hterm (i : Fin d) : Continuous (fun x : Phase d =>
      iteratedFDeriv ℝ 2 g x
        ![Phase.mk 0 (EuclideanSpace.single i 1),
          Phase.mk 0 (EuclideanSpace.single i 1)]) := by
    let v : Fin 2 → Phase d :=
      ![Phase.mk 0 (EuclideanSpace.single i 1), Phase.mk 0 (EuclideanSpace.single i 1)]
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Phase d) ℝ v).continuous).comp
      hiter
  have hsum : ∀ s : Finset (Fin d), Continuous (fun x : Phase d =>
      ∑ i ∈ s, iteratedFDeriv ℝ 2 g x
        ![Phase.mk 0 (EuclideanSpace.single i 1),
          Phase.mk 0 (EuclideanSpace.single i 1)]) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (continuous_const : Continuous (fun _ : Phase d => (0 : ℝ)))
    | @insert i s hi ih =>
        apply Continuous.congr ((hterm i).add ih)
        intro x
        rw [Finset.sum_insert hi]
        simp only [Pi.add_apply]
  simpa using hsum Finset.univ

private theorem cauchyPhaseDifferentialSupport {d : ℕ} (g : Phase d → ℝ)
    (hg : ContDiff ℝ 2 g) :
    Function.support (fun x => GKEK.gradQ (fun z => g z.2) (0, x)) ⊆ tsupport g ∧
      Function.support (fun x => GKEK.gradP (fun z => g z.2) (0, x)) ⊆ tsupport g ∧
      Function.support (fun x => GKEK.lapP (fun z => g z.2) (0, x)) ⊆ tsupport g := by
  have hzero (x : Phase d) (hx : x ∉ tsupport g) := by
    have hloc : g =ᶠ[𝓝 x] fun _ : Phase d => 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hx
    exact lionsStationaryDerivatives_congr g (fun _ : Phase d => 0) x
      hg.contDiffAt hloc
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    by_contra hxg
    have hq : GKEK.gradQ (fun z => g z.2) (0, x) = 0 := by
      simpa [GKEK.gradQ] using (hzero x hxg).1
    exact (Function.mem_support.mp hx) hq
  · intro x hx
    by_contra hxg
    have hp : GKEK.gradP (fun z => g z.2) (0, x) = 0 := by
      simpa [GKEK.gradP] using (hzero x hxg).2.1
    exact (Function.mem_support.mp hx) hp
  · intro x hx
    by_contra hxg
    have hD : GKEK.lapP (fun z => g z.2) (0, x) = 0 := by
      simpa [GKEK.lapP] using (hzero x hxg).2.2
    exact (Function.mem_support.mp hx) hD

/-- A step in the proof of equation (ca:eq:kinetic-cauchy-cutoff); smooth phase tests have
continuous stationary first and second momentum derivatives supported in the test support. -/
theorem kineticCauchyPhaseDifferentialData {d : ℕ} (g : Phase d → ℝ)
    (hg : IsPhaseTest g) :
    let Q : Phase d → Pos d := fun x => GKEK.gradQ (fun z => g z.2) (0, x)
    let P : Phase d → Pos d := fun x => GKEK.gradP (fun z => g z.2) (0, x)
    let D : Phase d → ℝ := fun x => GKEK.lapP (fun z => g z.2) (0, x)
    (Continuous Q ∧ Function.support Q ⊆ tsupport g) ∧
      (Continuous P ∧ Function.support P ⊆ tsupport g) ∧
      (Continuous D ∧ Function.support D ⊆ tsupport g) := by
  dsimp only
  let Q : Phase d → Pos d := fun x => GKEK.gradQ (fun z => g z.2) (0, x)
  let P : Phase d → Pos d := fun x => GKEK.gradP (fun z => g z.2) (0, x)
  let D : Phase d → ℝ := fun x => GKEK.lapP (fun z => g z.2) (0, x)
  have hQ : Continuous Q := cauchyPhaseQContinuous g hg.1
  have hP : Continuous P := cauchyPhasePContinuous g hg.1
  have hD : Continuous D := cauchyPhaseLapPContinuous g (hg.1.of_le (by norm_num))
  have hs := cauchyPhaseDifferentialSupport g (hg.1.of_le (by norm_num))
  exact ⟨⟨hQ, hs.1⟩, ⟨hP, hs.2.1⟩, ⟨hD, hs.2.2⟩⟩

end GKEK.Internal.Cauchy

end
