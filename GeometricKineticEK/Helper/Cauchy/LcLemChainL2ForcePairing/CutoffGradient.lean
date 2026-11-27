/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseFDeriv

/-!
# Momentum gradient of the phase cutoff
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace GKEK.Internal.Cauchy

private theorem lionsForcePairingGradPCoord {d : ℕ}
    (χ : Phase d → ℝ) (hχ : ContDiff ℝ 1 χ) (x : Phase d) (i : Fin d) :
    GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0, x) i =
      fderiv ℝ χ x (Phase.mk 0 (EuclideanSpace.single i 1)) := by
  have hsplit := phase_fderiv_eq_inner_gradQ_add_inner_gradP
    χ hχ x 0 (EuclideanSpace.single i 1)
  have hsplit' : fderiv ℝ χ x (Phase.mk 0 (EuclideanSpace.single i 1)) =
      inner ℝ (EuclideanSpace.single i 1)
        (GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0, x)) := by
    simpa using hsplit
  calc
    GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0, x) i =
        inner ℝ (EuclideanSpace.single i 1)
          (GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0, x)) := by
            rw [EuclideanSpace.inner_single_left]
            simp
    _ = fderiv ℝ χ x (Phase.mk 0 (EuclideanSpace.single i 1)) := hsplit'.symm

private theorem lionsForcePairingGradPContinuous {d : ℕ}
    (χ : Phase d → ℝ) (hχ : ContDiff ℝ 1 χ) :
    Continuous (fun x : Phase d =>
      GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0, x)) := by
  have hF : ContDiff ℝ 0 (fun y : Phase d × Phase d => fderiv ℝ χ y.1 y.2) :=
    hχ.contDiff_fderiv_apply (m := 0) (by norm_num)
  have hdir (i : Fin d) : Continuous (fun x : Phase d =>
      fderiv ℝ χ x (Phase.mk 0 (EuclideanSpace.single i 1))) := by
    have hmap : ContDiff ℝ 0 (fun x : Phase d =>
        (x, Phase.mk 0 (EuclideanSpace.single i 1))) := by fun_prop
    exact (hF.comp hmap).continuous
  apply (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
  apply continuous_pi
  intro i
  exact (hdir i).congr fun x => (lionsForcePairingGradPCoord χ hχ x i).symm

private theorem lionsForcePairingGradPSupport {d : ℕ}
    (χ : Phase d → ℝ) (hχ : ContDiff ℝ 1 χ) :
    tsupport (fun x : Phase d =>
      GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0, x)) ⊆ tsupport χ := by
  change closure (Function.support (fun x : Phase d =>
    GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0, x))) ⊆ tsupport χ
  apply closure_minimal
  · intro x hx
    by_contra hxχ
    have hfd : fderiv ℝ χ x = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hxχ
    have hgrad : GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0, x) = 0 := by
      ext i
      rw [lionsForcePairingGradPCoord χ hχ x i, hfd]
      simp
    exact (Function.mem_support.mp hx) hgrad
  · exact isClosed_tsupport (f := χ)

/-- The momentum gradient of a `C¹` phase cutoff is continuous and supported in its support (the L²
force pairing step in the proof of the initial-value chain rule for the L² weak class). -/
theorem lionsForcePairingCutoffGradient {d : ℕ}
    (χ : Phase d → ℝ) (hχ : ContDiff ℝ 1 χ) :
    Continuous (fun x : Phase d =>
      GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0, x)) ∧
      tsupport (fun x : Phase d =>
        GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0, x)) ⊆ tsupport χ := by
  exact ⟨lionsForcePairingGradPContinuous χ hχ, lionsForcePairingGradPSupport χ hχ⟩

end GKEK.Internal.Cauchy

end
