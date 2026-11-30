/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Helper.Examples.Defect.LemEkDefectPowersGibbsDomain

/-!
# Integrability of transverse defect moments
-/

@[expose] public noncomputable section

namespace GKEK.Internal.Examples.Defect

open MeasureTheory

/-- The transverse moment integrability step in the proof of Lemma (lem:ek-defect-powers). -/
theorem transverse_moment_integrability {d : ℕ} (U : Pos d → ℝ) (z : Phase d)
    (P : Chart (2 * d - 1) ≃L[ℝ] Phase d) (Hs rs r₀ : ℝ)
    (I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (ω : ℝ → ℝ)
    (hprof : GKEK.DiffProfiles U z P Hs rs I r₀ g G ω)
    (ν b ε : ℝ) (hν : 0 ≤ ν) (_hb : 0 < b) (_hε : 0 < ε) :
    IntegrableOn (fun y => G y ^ ν * Real.exp (-b * G y / ε)) I.2 := by
  have hdomain := GKEK.Internal.Examples.Defect.gibbs_domain U z P Hs rs r₀ I g G ω hprof
  rcases hdomain with
    ⟨_, _, _, _, _, hI₂_bounded, _, _, _, hG_cont, _⟩
  have hpow_cont : Continuous (fun y : EuclideanSpace ℝ (Fin (2 * d - 1)) => G y ^ ν) :=
    (Real.continuous_rpow_const hν).comp hG_cont
  have hexp_cont : Continuous
      (fun y : EuclideanSpace ℝ (Fin (2 * d - 1)) => Real.exp (-b * G y / ε)) := by
    exact Real.continuous_exp.comp ((continuous_const.mul hG_cont).div_const ε)
  have hf_cont : Continuous
      (fun y : EuclideanSpace ℝ (Fin (2 * d - 1)) =>
        G y ^ ν * Real.exp (-b * G y / ε)) := hpow_cont.mul hexp_cont
  obtain ⟨R, hR⟩ := hI₂_bounded.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))
  exact (hf_cont.continuousOn.integrableOn_compact (isCompact_closedBall _ R)).mono_set hR

end GKEK.Internal.Examples.Defect

end
