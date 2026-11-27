/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrPropTranslShiftBound.RetardedRegularity

/-! # Regularity of the spatial derivative kernel at positive times -/

@[expose] public section

open scoped ContDiff
open Set Filter

namespace GKEK.Internal.Regularity

private def derivativePhasePairLinear {d : ℕ}
    (A B : GKEK.Pos d →L[ℝ] GKEK.Pos d) : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm :
    GKEK.Pos d × GKEK.Pos d →L[ℝ] GKEK.Phase d).comp (A.prod B)

private theorem derivativePhasePairLinear_apply {d : ℕ}
    (A B : GKEK.Pos d →L[ℝ] GKEK.Pos d) (v : GKEK.Pos d) :
    derivativePhasePairLinear A B v = GKEK.Phase.mk (A v) (B v) := rfl

private def derivativeTimePhaseQInsert {d : ℕ} :
    GKEK.Pos d →L[ℝ] ℝ × GKEK.Phase d :=
  (0 : GKEK.Pos d →L[ℝ] ℝ).prod
    (derivativePhasePairLinear (1 : GKEK.Pos d →L[ℝ] GKEK.Pos d) 0)

private def derivativeTimePhasePInsert {d : ℕ} :
    GKEK.Pos d →L[ℝ] ℝ × GKEK.Phase d :=
  (0 : GKEK.Pos d →L[ℝ] ℝ).prod
    (derivativePhasePairLinear 0 (1 : GKEK.Pos d →L[ℝ] GKEK.Pos d))

private theorem derivativePhaseQInsert_add {d : ℕ} (q p : GKEK.Pos d) :
    derivativePhasePairLinear (1 : GKEK.Pos d →L[ℝ] GKEK.Pos d) 0 q +
      GKEK.Phase.mk 0 p = GKEK.Phase.mk q p := by
  apply WithLp.ofLp_injective
  simp [derivativePhasePairLinear_apply, GKEK.Phase.mk, WithLp.ofLp_add]

private theorem derivativePhasePInsert_add {d : ℕ} (q p : GKEK.Pos d) :
    derivativePhasePairLinear 0 (1 : GKEK.Pos d →L[ℝ] GKEK.Pos d) p +
      GKEK.Phase.mk q 0 = GKEK.Phase.mk q p := by
  apply WithLp.ofLp_injective
  simp [derivativePhasePairLinear_apply, GKEK.Phase.mk, WithLp.ofLp_add]

private theorem derivativeTimePhaseQTranslate {d : ℕ} (t : ℝ)
    (q p : GKEK.Pos d) :
    derivativeTimePhaseQInsert q + (t, GKEK.Phase.mk 0 p) =
      (t, GKEK.Phase.mk q p) := by
  apply Prod.ext
  · simp [derivativeTimePhaseQInsert]
  · exact derivativePhaseQInsert_add q p

private theorem derivativeTimePhasePTranslate {d : ℕ} (t : ℝ)
    (q p : GKEK.Pos d) :
    derivativeTimePhasePInsert p + (t, GKEK.Phase.mk q 0) =
      (t, GKEK.Phase.mk q p) := by
  apply Prod.ext
  · simp [derivativeTimePhasePInsert]
  · exact derivativePhasePInsert_add q p

private theorem derivativePhaseEta {d : ℕ} (x : GKEK.Phase d) :
    GKEK.Phase.mk x.q x.p = x := by
  apply WithLp.ofLp_injective
  change ((WithLp.ofLp x).1, (WithLp.ofLp x).2) = WithLp.ofLp x
  rfl

private theorem derivativeAffineCompFderivApply {E F H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (g : F → H) (L : E →L[ℝ] F) (a : F) (x v : E)
    (hg : DifferentiableAt ℝ g (L x + a)) :
    fderiv ℝ (fun u => g (L u + a)) x v = fderiv ℝ g (L x + a) (L v) := by
  have hA : HasFDerivAt (fun u : E => L u + a) L x :=
    (L.hasFDerivAt (x := x)).add_const a
  rw [show (fun u : E => g (L u + a)) = g ∘ (fun u => L u + a) by rfl,
    fderiv_comp x hg hA.differentiableAt, hA.fderiv]
  rfl

private theorem derivativeKernelGradQ_eq_riesz {d : ℕ}
    (G : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hG : DifferentiableAt ℝ G z) :
    GKEK.gradQ G z = (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm
      ((fderiv ℝ G z).comp derivativeTimePhaseQInsert) := by
  change gradient (fun q : GKEK.Pos d => G (z.1, GKEK.Phase.mk q z.2.p)) z.2.q = _
  apply congrArg ((InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm)
  ext v
  have hfun : (fun q : GKEK.Pos d => G (z.1, GKEK.Phase.mk q z.2.p)) =
      fun q => G (derivativeTimePhaseQInsert q + (z.1, GKEK.Phase.mk 0 z.2.p)) := by
    funext q
    rw [derivativeTimePhaseQTranslate]
  have hpoint : derivativeTimePhaseQInsert z.2.q +
      (z.1, GKEK.Phase.mk 0 z.2.p) = z := by
    rw [derivativeTimePhaseQTranslate]
    apply Prod.ext
    · rfl
    · exact derivativePhaseEta z.2
  have hG' : DifferentiableAt ℝ G
      (derivativeTimePhaseQInsert z.2.q + (z.1, GKEK.Phase.mk 0 z.2.p)) := by
    rw [hpoint]
    exact hG
  rw [hfun, derivativeAffineCompFderivApply G derivativeTimePhaseQInsert
    (z.1, GKEK.Phase.mk 0 z.2.p) z.2.q v hG']
  rw [hpoint]
  rfl

private theorem derivativeKernelGradP_eq_riesz {d : ℕ}
    (G : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hG : DifferentiableAt ℝ G z) :
    GKEK.gradP G z = (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm
      ((fderiv ℝ G z).comp derivativeTimePhasePInsert) := by
  change gradient (fun p : GKEK.Pos d => G (z.1, GKEK.Phase.mk z.2.q p)) z.2.p = _
  apply congrArg ((InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm)
  ext v
  have hfun : (fun p : GKEK.Pos d => G (z.1, GKEK.Phase.mk z.2.q p)) =
      fun p => G (derivativeTimePhasePInsert p + (z.1, GKEK.Phase.mk z.2.q 0)) := by
    funext p
    rw [derivativeTimePhasePTranslate]
  have hpoint : derivativeTimePhasePInsert z.2.p +
      (z.1, GKEK.Phase.mk z.2.q 0) = z := by
    rw [derivativeTimePhasePTranslate]
    apply Prod.ext
    · rfl
    · exact derivativePhaseEta z.2
  have hG' : DifferentiableAt ℝ G
      (derivativeTimePhasePInsert z.2.p + (z.1, GKEK.Phase.mk z.2.q 0)) := by
    rw [hpoint]
    exact hG
  rw [hfun, derivativeAffineCompFderivApply G derivativeTimePhasePInsert
    (z.1, GKEK.Phase.mk z.2.q 0) z.2.p v hG']
  rw [hpoint]
  rfl

/-- The shift bound step in the proof of the whole-space translation estimate, translation estimate
proof. -/
theorem derivativeKernel_contDiffOn_posTime {d : ℕ} :
    let G : ℝ × GKEK.Phase d → ℝ := fun z => retardedKernel z.1 z.2
    ContDiffOn ℝ 1
      (fun z : ℝ × GKEK.Phase d => z.1 • GKEK.gradQ G z + GKEK.gradP G z)
      {z | 0 < z.1} := by
  dsimp only
  let Ω : Set (ℝ × GKEK.Phase d) := {z | 0 < z.1}
  let G : ℝ × GKEK.Phase d → ℝ := fun z => retardedKernel z.1 z.2
  have hΩopen : IsOpen Ω := isOpen_Ioi.preimage continuous_fst
  have hG : ContDiffOn ℝ 2 G Ω := by
    simpa [G, Ω] using (retardedKernel_contDiffOn_posTime (d := d))
  have hGderiv : ContDiffOn ℝ 1 (fderiv ℝ G) Ω := by
    apply hG.fderiv_of_isOpen hΩopen
    norm_num
  have hQcomp : ContDiffOn ℝ 1
      (fun z : ℝ × GKEK.Phase d => (fderiv ℝ G z).comp derivativeTimePhaseQInsert) Ω :=
    hGderiv.clm_comp contDiffOn_const
  have hPcomp : ContDiffOn ℝ 1
      (fun z : ℝ × GKEK.Phase d => (fderiv ℝ G z).comp derivativeTimePhasePInsert) Ω :=
    hGderiv.clm_comp contDiffOn_const
  have hQgrad : ContDiffOn ℝ 1 (fun z : ℝ × GKEK.Phase d =>
      (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm
        ((fderiv ℝ G z).comp derivativeTimePhaseQInsert)) Ω := by
    exact ((InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.toContinuousLinearEquiv.contDiff
      (n := 1)).comp_contDiffOn hQcomp
  have hPgrad : ContDiffOn ℝ 1 (fun z : ℝ × GKEK.Phase d =>
      (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm
        ((fderiv ℝ G z).comp derivativeTimePhasePInsert)) Ω := by
    exact ((InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.toContinuousLinearEquiv.contDiff
      (n := 1)).comp_contDiffOn hPcomp
  have hQ : ContDiffOn ℝ 1 (fun z : ℝ × GKEK.Phase d => GKEK.gradQ G z) Ω := by
    apply hQgrad.congr
    intro z hz
    exact (derivativeKernelGradQ_eq_riesz G z
      (((hG z hz).differentiableWithinAt (by norm_num : (2 : ℕ∞ω) ≠ 0)).differentiableAt
        (hΩopen.mem_nhds hz)))
  have hP : ContDiffOn ℝ 1 (fun z : ℝ × GKEK.Phase d => GKEK.gradP G z) Ω := by
    apply hPgrad.congr
    intro z hz
    exact (derivativeKernelGradP_eq_riesz G z
      (((hG z hz).differentiableWithinAt (by norm_num : (2 : ℕ∞ω) ≠ 0)).differentiableAt
        (hΩopen.mem_nhds hz)))
  have ht : ContDiffOn ℝ 1 (fun z : ℝ × GKEK.Phase d => z.1) Ω := by
    exact contDiff_fst.contDiffOn
  exact (ht.smul hQ).add hP

end GKEK.Internal.Regularity
