/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convex.Continuous
public import GeometricKineticEK.Frozen.Defs.Chart
public import GeometricKineticEK.Frozen.Defs.ham

/-!
# Local Lipschitz regularity of the chart remainder
-/

@[expose] public section

namespace GKEK.Internal.Diffusive

private theorem kineticCsChartRemainderLocallyLipschitzProof {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar : ℝ) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (hg : ConvexOn ℝ Set.univ g) (hG : ConvexOn ℝ Set.univ G) :
    LocallyLipschitz (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
      GKEK.ham U (z + P (WithLp.toLp 2 c)) - (Hstar - g c.1 + G c.2)) := by
  have hqLip : LocallyLipschitz (fun x : GKEK.Phase d => x.q) := by
    let L : GKEK.Phase d →L[ℝ] GKEK.Pos d := WithLp.fstL 2 ℝ _ _
    have hL : LocallyLipschitz (fun x : GKEK.Phase d => L x) :=
      L.lipschitzWith.locallyLipschitz
    simpa [L, GKEK.Phase.q] using hL
  have hpLip : LocallyLipschitz (fun x : GKEK.Phase d => x.p) := by
    let L : GKEK.Phase d →L[ℝ] GKEK.Pos d := WithLp.sndL 2 ℝ _ _
    have hL : LocallyLipschitz (fun x : GKEK.Phase d => L x) :=
      L.lipschitzWith.locallyLipschitz
    simpa [L, GKEK.Phase.p] using hL
  have hnorm : LipschitzWith 1 (fun p : GKEK.Pos d => ‖p‖) :=
    LipschitzWith.of_dist_le_mul fun p q => by
      rw [Real.dist_eq]
      simpa [dist_eq_norm] using abs_norm_sub_norm_le p q
  have hkineticLip : LocallyLipschitz (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) := by
    have hnormLip := hnorm.locallyLipschitz.comp hpLip
    have hsquare : ContDiff ℝ 1 (fun t : ℝ => t ^ 2) := by fun_prop
    have hdivide : ContDiff ℝ 1 (fun t : ℝ => t / 2) := by fun_prop
    simpa [Function.comp_def] using
      hdivide.locallyLipschitz.comp (hsquare.locallyLipschitz.comp hnormLip)
  have hhamLip : LocallyLipschitz (GKEK.ham U) := by
    change LocallyLipschitz (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    exact (hUlip.comp hqLip).add hkineticLip
  have hchartLip : LocallyLipschitz
      (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
        z + P (WithLp.toLp 2 c)) := by
    let L : (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) →L[ℝ] GKEK.Phase d :=
      P.toContinuousLinearMap.comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
          (EuclideanSpace ℝ (Fin (2 * d - 1)))).symm.toContinuousLinearMap)
    have hL : LocallyLipschitz (fun c => z + L c) :=
      (LocallyLipschitz.const z).add L.lipschitzWith.locallyLipschitz
    simpa [L, WithLp.prodContinuousLinearEquiv_symm_apply] using hL
  have hfst : LocallyLipschitz
      (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => c.1) := by
    exact (show ContDiff ℝ 1 (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => c.1)
      by fun_prop).locallyLipschitz
  have hsnd : LocallyLipschitz
      (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => c.2) := by
    exact (show ContDiff ℝ 1 (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => c.2)
      by fun_prop).locallyLipschitz
  exact (hhamLip.comp hchartLip).sub
    ((LocallyLipschitz.const Hstar).sub (hg.locallyLipschitz.comp hfst) |>.add
      (hG.locallyLipschitz.comp hsnd))

/-- A step in the proof of equation (cp:eq:kinetic-cs-path-mass): the charted Hamiltonian remainder
is locally Lipschitz. -/
theorem kineticCsChartRemainderLocallyLipschitz {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar : ℝ) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (hg : ConvexOn ℝ Set.univ g) (hG : ConvexOn ℝ Set.univ G) :
    LocallyLipschitz (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
      GKEK.ham U (z + P (WithLp.toLp 2 c)) - (Hstar - g c.1 + G c.2)) := by
  exact kineticCsChartRemainderLocallyLipschitzProof U hUlip z P Hstar g G hg hG

end GKEK.Internal.Diffusive
