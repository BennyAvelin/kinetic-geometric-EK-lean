/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

/-!
# Weighted divergence identity for the kinetic generator
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Laplacian ContDiff

namespace GKEK.Internal.Cauchy

private def kineticQDirection {d : ℕ} (i : Fin d) : GKEK.Phase d :=
  GKEK.Phase.mk (EuclideanSpace.single i 1) 0

private def kineticPDirection {d : ℕ} (i : Fin d) : GKEK.Phase d :=
  GKEK.Phase.mk 0 (EuclideanSpace.single i 1)

private theorem kineticPhaseQ_lipschitz {d : ℕ} :
    LipschitzWith 1 (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change ‖(WithLp.ofLp x).1 - (WithLp.ofLp y).1‖ ≤ 1 * ‖x - y‖
  rw [one_mul, ← WithLp.ofLp_sub (p := (2 : ℝ≥0∞))]
  exact WithLp.norm_fst_le (p := (2 : ℝ≥0∞)) (α := GKEK.Pos d)
    (β := GKEK.Pos d) (x - y)

private theorem kineticPhaseP_lipschitz {d : ℕ} :
    LipschitzWith 1 (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change ‖(WithLp.ofLp x).2 - (WithLp.ofLp y).2‖ ≤ 1 * ‖x - y‖
  rw [one_mul, ← WithLp.ofLp_sub (p := (2 : ℝ≥0∞))]
  exact WithLp.norm_snd_le (p := (2 : ℝ≥0∞)) (α := GKEK.Pos d)
    (β := GKEK.Pos d) (x - y)

private theorem kineticPhaseDensityLocallyLipschitz {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U) :
    LocallyLipschitz (GKEK.gibbsDensity U ε) := by
  have hUq : LocallyLipschitz (fun x : GKEK.Phase d => U x.q) :=
    hLip.comp (kineticPhaseQ_lipschitz (d := d)).locallyLipschitz
  have hnormLip : LipschitzWith 1 (fun x : GKEK.Pos d => ‖x‖) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change ‖‖x‖ - ‖y‖‖ ≤ 1 * ‖x - y‖
    rw [one_mul]
    exact abs_norm_sub_norm_le x y
  have hnorm : LocallyLipschitz (fun x : GKEK.Phase d => ‖x.p‖) :=
    hnormLip.locallyLipschitz.comp
      (kineticPhaseP_lipschitz (d := d)).locallyLipschitz
  have hsquare : ContDiff ℝ 1 (fun r : ℝ => r ^ 2) := by fun_prop
  have hkinetic : LocallyLipschitz (fun x : GKEK.Phase d => ‖x.p‖ ^ 2) :=
    hsquare.locallyLipschitz.comp hnorm
  have hhalf : ContDiff ℝ 1 (fun r : ℝ => r / 2) := by fun_prop
  have hsum : LocallyLipschitz (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2) :=
    hUq.add (hhalf.locallyLipschitz.comp hkinetic)
  have houter : ContDiff ℝ 1 (fun y : ℝ => Real.exp (-y / ε)) := by fun_prop
  change LocallyLipschitz (fun x : GKEK.Phase d => Real.exp (-GKEK.ham U x / ε))
  exact houter.locallyLipschitz.comp (by
    convert hsum using 1
    ext x
    simp [GKEK.ham])

private theorem kineticGibbsDensity_continuous {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U) :
    Continuous (GKEK.gibbsDensity U ε) := by
  exact (kineticPhaseDensityLocallyLipschitz U ε hLip).continuous

private theorem kineticIntegral_gibbs_eq_density {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U)
    (f : GKEK.Phase d → ℝ) :
    (∫ x, f x ∂GKEK.gibbs U ε) =
      ∫ x, GKEK.gibbsDensity U ε x * f x ∂volume := by
  rw [GKEK.gibbs, integral_withDensity_eq_integral_toReal_smul]
  · apply integral_congr_ae
    filter_upwards with x
    have hρ : 0 ≤ GKEK.gibbsDensity U ε x := le_of_lt (Real.exp_pos _)
    change (ENNReal.ofReal (GKEK.gibbsDensity U ε x)).toReal * f x = _
    rw [ENNReal.toReal_ofReal hρ]
  · exact (kineticGibbsDensity_continuous U ε hLip).measurable.ennreal_ofReal
  · filter_upwards with x
    exact ENNReal.ofReal_lt_top

private theorem kineticGibbsDensity_lineDeriv_q {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : ε ≠ 0) (i : Fin d)
    (x : GKEK.Phase d) (hU : DifferentiableAt ℝ U x.q) :
    lineDeriv ℝ (GKEK.gibbsDensity U ε) x (kineticQDirection i) =
      -GKEK.gibbsDensity U ε x * gradient U x.q i / ε := by
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  have hqPath : HasDerivAt (fun t : ℝ => x.q + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.q
  have hUPath : HasDerivAt (fun t : ℝ => U (x.q + t • e))
      (fderiv ℝ U x.q e) 0 := by
    have hU0 : HasFDerivAt U (fderiv ℝ U x.q) (x.q + (0 : ℝ) • e) := by
      simpa using hU.hasFDerivAt
    simpa [Function.comp_def] using hU0.comp_hasDerivAt 0 hqPath
  have hphasePath (t : ℝ) :
      x + t • kineticQDirection i = GKEK.Phase.mk (x.q + t • e) x.p := by
    apply WithLp.ofLp_injective (p := (2 : ℝ≥0∞))
    apply Prod.ext <;> simp [kineticQDirection, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hhamFun : (fun t : ℝ => GKEK.ham U (x + t • kineticQDirection i)) =
      (fun t => U (x.q + t • e) + ‖x.p‖ ^ 2 / 2) := by
    funext t
    rw [hphasePath]
    simp [GKEK.ham, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk, e]
  have hham : HasDerivAt
      (fun t : ℝ => GKEK.ham U (x + t • kineticQDirection i))
      (fderiv ℝ U x.q e) 0 := by
    exact (hUPath.add_const (‖x.p‖ ^ 2 / 2)).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq hhamFun)
  have hNeg : HasDerivAt (fun r : ℝ => -r / ε) (-1 / ε) (GKEK.ham U x) := by
    simpa using (hasDerivAt_id (GKEK.ham U x)).neg.div_const ε
  have hOuter : HasDerivAt (fun r : ℝ => Real.exp (-r / ε))
      (Real.exp (-GKEK.ham U x / ε) * (-1 / ε)) (GKEK.ham U x) := by
    have h := (Real.hasDerivAt_exp (-GKEK.ham U x / ε)).comp
      (GKEK.ham U x) hNeg
    simpa [Function.comp_def, mul_comm] using h
  have hDensityLine : HasDerivAt
      (fun t : ℝ => GKEK.gibbsDensity U ε (x + t • kineticQDirection i))
      (GKEK.gibbsDensity U ε x * (-1 / ε) * fderiv ℝ U x.q e) 0 := by
    have hOuter0 : HasDerivAt (fun r : ℝ => Real.exp (-r / ε))
        (Real.exp (-GKEK.ham U x / ε) * (-1 / ε))
        (GKEK.ham U (x + (0 : ℝ) • kineticQDirection i)) := by
      simpa using hOuter
    have h := hOuter0.comp 0 hham
    simpa [GKEK.gibbsDensity, Function.comp_def] using h
  have hgrad : fderiv ℝ U x.q e = gradient U x.q i := by
    calc
      fderiv ℝ U x.q e = inner ℝ (gradient U x.q) e := inner_gradient_left.symm
      _ = gradient U x.q i := by
        rw [EuclideanSpace.inner_single_right]
        simp
  have hline : HasLineDerivAt ℝ (GKEK.gibbsDensity U ε)
      (GKEK.gibbsDensity U ε x * (-1 / ε) * fderiv ℝ U x.q e) x
      (kineticQDirection i) := by
    change HasDerivAt (fun t : ℝ => GKEK.gibbsDensity U ε
      (x + t • kineticQDirection i)) _ 0
    exact hDensityLine
  rw [hline.lineDeriv, hgrad]
  field_simp [hε]

private theorem kineticGibbsDensity_lineDeriv_p {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : ε ≠ 0) (i : Fin d)
    (x : GKEK.Phase d) :
    lineDeriv ℝ (GKEK.gibbsDensity U ε) x (kineticPDirection i) =
      -GKEK.gibbsDensity U ε x * x.p i / ε := by
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  have hpPath : HasDerivAt (fun t : ℝ => x.p + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.p
  have hkin : HasDerivAt (fun t : ℝ => ‖x.p + t • e‖ ^ 2 / 2)
      (inner ℝ x.p e) 0 := by
    have h := hpPath.norm_sq.div_const (2 : ℝ)
    simpa [e, EuclideanSpace.inner_single_right] using h
  have hphasePath (t : ℝ) :
      x + t • kineticPDirection i = GKEK.Phase.mk x.q (x.p + t • e) := by
    apply WithLp.ofLp_injective (p := (2 : ℝ≥0∞))
    apply Prod.ext <;> simp [kineticPDirection, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hhamFun : (fun t : ℝ => GKEK.ham U (x + t • kineticPDirection i)) =
      (fun t => U x.q + ‖x.p + t • e‖ ^ 2 / 2) := by
    funext t
    rw [hphasePath]
    simp [GKEK.ham, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk, e]
  have hham : HasDerivAt
      (fun t : ℝ => GKEK.ham U (x + t • kineticPDirection i))
      (inner ℝ x.p e) 0 := by
    exact (hkin.const_add (U x.q)).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq hhamFun)
  have hNeg : HasDerivAt (fun r : ℝ => -r / ε) (-1 / ε) (GKEK.ham U x) := by
    simpa using (hasDerivAt_id (GKEK.ham U x)).neg.div_const ε
  have hOuter : HasDerivAt (fun r : ℝ => Real.exp (-r / ε))
      (Real.exp (-GKEK.ham U x / ε) * (-1 / ε)) (GKEK.ham U x) := by
    have h := (Real.hasDerivAt_exp (-GKEK.ham U x / ε)).comp
      (GKEK.ham U x) hNeg
    simpa [Function.comp_def, mul_comm] using h
  have hDensityLine : HasDerivAt
      (fun t : ℝ => GKEK.gibbsDensity U ε (x + t • kineticPDirection i))
      (GKEK.gibbsDensity U ε x * (-1 / ε) * inner ℝ x.p e) 0 := by
    have hOuter0 : HasDerivAt (fun r : ℝ => Real.exp (-r / ε))
        (Real.exp (-GKEK.ham U x / ε) * (-1 / ε))
        (GKEK.ham U (x + (0 : ℝ) • kineticPDirection i)) := by
      simpa using hOuter
    have h := hOuter0.comp 0 hham
    simpa [GKEK.gibbsDensity, Function.comp_def] using h
  have hcoord : inner ℝ x.p e = x.p i := by
    simp [e, EuclideanSpace.inner_single_right]
  have hline : HasLineDerivAt ℝ (GKEK.gibbsDensity U ε)
      (GKEK.gibbsDensity U ε x * (-1 / ε) * inner ℝ x.p e) x
      (kineticPDirection i) := by
    change HasDerivAt (fun t : ℝ => GKEK.gibbsDensity U ε
      (x + t • kineticPDirection i)) _ 0
    exact hDensityLine
  rw [hline.lineDeriv, hcoord]
  field_simp [hε]

private theorem kineticPhaseQEmbeddingContDiff {d : ℕ} (p : GKEK.Pos d) :
    ContDiff ℝ ∞ (fun q : GKEK.Pos d => GKEK.Phase.mk q p) := by
  let L : GKEK.Pos d →ₗ[ℝ] GKEK.Phase d :=
    (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).symm.toLinearMap.comp
      (LinearMap.inl ℝ (GKEK.Pos d) (GKEK.Pos d))
  let f : GKEK.Pos d → GKEK.Phase d := fun q => GKEK.Phase.mk q p
  have hmap (q : GKEK.Pos d) : f q = L q + f 0 := by
    change WithLp.toLp 2 (q, p) =
      WithLp.toLp 2 (q, 0) + WithLp.toLp 2 (0, p)
    rw [← WithLp.toLp_add]
    congr 1
    ext <;> simp
  let A : GKEK.Pos d →ᵃ[ℝ] GKEK.Phase d := AffineMap.mk' f L 0 (by
    intro q
    simpa [f] using hmap q)
  have hcont : Continuous (A : GKEK.Pos d → GKEK.Phase d) :=
    A.continuous_of_finiteDimensional
  let Ac : GKEK.Pos d →ᴬ[ℝ] GKEK.Phase d := ⟨A, hcont⟩
  have hA : ContDiff ℝ ∞ (A : GKEK.Pos d → GKEK.Phase d) := Ac.contDiff
  simpa [A, f] using hA

private theorem kineticPhasePEmbeddingContDiff {d : ℕ} (q : GKEK.Pos d) :
    ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk q p) := by
  let L : GKEK.Pos d →ₗ[ℝ] GKEK.Phase d :=
    (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).symm.toLinearMap.comp
      (LinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))
  let f : GKEK.Pos d → GKEK.Phase d := fun p => GKEK.Phase.mk q p
  have hmap (p : GKEK.Pos d) : f p = L p + f 0 := by
    change WithLp.toLp 2 (q, p) =
      WithLp.toLp 2 (0, p) + WithLp.toLp 2 (q, 0)
    rw [← WithLp.toLp_add]
    congr 1
    ext <;> simp
  let A : GKEK.Pos d →ᵃ[ℝ] GKEK.Phase d := AffineMap.mk' f L 0 (by
    intro p
    simpa [f] using hmap p)
  have hcont : Continuous (A : GKEK.Pos d → GKEK.Phase d) :=
    A.continuous_of_finiteDimensional
  let Ac : GKEK.Pos d →ᴬ[ℝ] GKEK.Phase d := ⟨A, hcont⟩
  have hA : ContDiff ℝ ∞ (A : GKEK.Pos d → GKEK.Phase d) := Ac.contDiff
  simpa [A, f] using hA

private theorem kineticGibbsDensity_differentiableAt_implies_U {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : ε ≠ 0) (x : GKEK.Phase d)
    (hρ : DifferentiableAt ℝ (GKEK.gibbsDensity U ε) x) :
    DifferentiableAt ℝ U x.q := by
  have hmk : GKEK.Phase.mk x.q x.p = x := by
    apply WithLp.ofLp_injective (p := (2 : ℝ≥0∞))
    rfl
  have hembed : DifferentiableAt ℝ
      (fun q : GKEK.Pos d => GKEK.Phase.mk q x.p) x.q :=
    (kineticPhaseQEmbeddingContDiff x.p).differentiable (by norm_num) |>.differentiableAt
  have hslice : DifferentiableAt ℝ
      (fun q : GKEK.Pos d => GKEK.gibbsDensity U ε (GKEK.Phase.mk q x.p)) x.q := by
    simpa [Function.comp_def, hmk] using hρ.comp x.q hembed
  have hlog : DifferentiableAt ℝ
      (fun q : GKEK.Pos d => Real.log
        (GKEK.gibbsDensity U ε (GKEK.Phase.mk q x.p))) x.q :=
    hslice.log (by simp [GKEK.gibbsDensity, Real.exp_ne_zero])
  have hformula : U = fun q : GKEK.Pos d =>
      -ε * Real.log (GKEK.gibbsDensity U ε (GKEK.Phase.mk q x.p)) -
        ‖x.p‖ ^ 2 / 2 := by
    funext q
    simp [GKEK.gibbsDensity, GKEK.ham, GKEK.Phase.mk, GKEK.Phase.q,
      GKEK.Phase.p, Real.log_exp]
    field_simp [hε]
    ring
  rw [hformula]
  exact (hlog.const_mul (-ε)).sub (differentiableAt_const _)

private theorem kineticPhaseLineCoordQ {d : ℕ} (i : Fin d)
    (x : GKEK.Phase d) (t : ℝ) :
    x + t • kineticQDirection i =
      GKEK.Phase.mk (x.q + t • EuclideanSpace.single i 1) x.p := by
  apply WithLp.ofLp_injective (p := (2 : ℝ≥0∞))
  apply Prod.ext <;> simp [kineticQDirection, GKEK.Phase.mk, GKEK.Phase.q,
    GKEK.Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul]

private theorem kineticPhaseLineCoordP {d : ℕ} (i : Fin d)
    (x : GKEK.Phase d) (t : ℝ) :
    x + t • kineticPDirection i =
      GKEK.Phase.mk x.q (x.p + t • EuclideanSpace.single i 1) := by
  apply WithLp.ofLp_injective (p := (2 : ℝ≥0∞))
  apply Prod.ext <;> simp [kineticPDirection, GKEK.Phase.mk, GKEK.Phase.q,
    GKEK.Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul]

private theorem kineticTest_eq_zero_of_notMem_tsupport {d : ℕ}
    {ψ : GKEK.Phase d → ℝ} {x : GKEK.Phase d}
    (hx : x ∉ tsupport ψ) : ψ x = 0 := by
  have hxSup : x ∉ Function.support ψ := fun h => hx (subset_tsupport ψ h)
  have hnot : ¬ ψ x ≠ 0 := by simpa [Function.mem_support] using hxSup
  exact not_ne_iff.mp hnot

private theorem kineticTest_lineDeriv_zero_of_notMem_tsupport {d : ℕ}
    {ψ : GKEK.Phase d → ℝ} {x v : GKEK.Phase d}
    (hx : x ∉ tsupport ψ) : lineDeriv ℝ ψ x v = 0 := by
  have hψzero : ψ =ᶠ[𝓝 x] fun _ : GKEK.Phase d => 0 := by
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hx] with y hy
    exact kineticTest_eq_zero_of_notMem_tsupport hy
  have hderiv : HasFDerivAt ψ 0 x :=
    (hasFDerivAt_const (𝕜 := ℝ) (E := GKEK.Phase d) (F := ℝ) (0 : ℝ) x).congr_of_eventuallyEq
      hψzero
  rw [(hderiv.hasLineDerivAt v).lineDeriv]
  simp

private theorem kineticTest_lineDeriv_neg {d : ℕ} (ψ : GKEK.Phase d → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (x v : GKEK.Phase d) :
    lineDeriv ℝ ψ x (-v) = -lineDeriv ℝ ψ x v := by
  have hdiff : DifferentiableAt ℝ ψ x :=
    (hψ.differentiable (by norm_num)).differentiableAt
  rw [(hdiff.hasFDerivAt.hasLineDerivAt (-v)).lineDeriv,
    (hdiff.hasFDerivAt.hasLineDerivAt v).lineDeriv]
  simp

private theorem kineticGradQ_coord_eq_lineDeriv {d : ℕ}
    (ψ : GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (i : Fin d) (x : GKEK.Phase d) :
    GKEK.gradQ (fun z => ψ z.2) (0, x) i =
      lineDeriv ℝ ψ x (kineticQDirection i) := by
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  let qslice : GKEK.Pos d → ℝ := fun q => ψ (GKEK.Phase.mk q x.p)
  have hslice : ContDiff ℝ ∞ qslice := by
    simpa [qslice, Function.comp_def] using hψ.comp (kineticPhaseQEmbeddingContDiff x.p)
  have hqd : DifferentiableAt ℝ qslice x.q :=
    (hslice.differentiable (by norm_num)).differentiableAt
  have hψd : DifferentiableAt ℝ ψ x :=
    (hψ.differentiable (by norm_num)).differentiableAt
  have hcoord : HasDerivAt (fun t : ℝ => qslice (x.q + t • e))
      (fderiv ℝ qslice x.q e) 0 := by
    have hline : HasDerivAt (fun t : ℝ => x.q + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.q
    have hqd0 : HasFDerivAt qslice (fderiv ℝ qslice x.q)
        (x.q + (0 : ℝ) • e) := by simpa using hqd.hasFDerivAt
    simpa [Function.comp_def] using hqd0.comp_hasDerivAt 0 hline
  have hphaseLine : HasDerivAt
      (fun t : ℝ => ψ (x + t • kineticQDirection i))
      (fderiv ℝ ψ x (kineticQDirection i)) 0 :=
    hψd.hasFDerivAt.hasLineDerivAt (kineticQDirection i)
  have hphaseCoord (t : ℝ) :
      GKEK.Phase.mk (x.q + t • e) x.p = x + t • kineticQDirection i := by
    exact (kineticPhaseLineCoordQ i x t).symm
  have hfun : (fun t : ℝ => qslice (x.q + t • e)) =
      (fun t => ψ (x + t • kineticQDirection i)) := by
    funext t
    exact congrArg ψ (hphaseCoord t)
  rw [GKEK.gradQ]
  change gradient qslice x.q i = lineDeriv ℝ ψ x (kineticQDirection i)
  rw [show gradient qslice x.q i = fderiv ℝ qslice x.q e by
    calc
      gradient qslice x.q i = inner ℝ (gradient qslice x.q) e := by
        rw [EuclideanSpace.inner_single_right]
        simp
      _ = fderiv ℝ qslice x.q e := inner_gradient_left]
  rw [lineDeriv, ← hfun]
  exact hcoord.deriv.symm

private theorem kineticPhaseMomentumPartial_eq_lineDeriv {d : ℕ}
    (ψ : GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (i : Fin d) (x : GKEK.Phase d) :
    GKEK.phaseMomentumPartial ψ i x =
      lineDeriv ℝ ψ x (kineticPDirection i) := by
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  let pslice : GKEK.Pos d → ℝ := fun p => ψ (GKEK.Phase.mk x.q p)
  let L : GKEK.Pos d →ₗ[ℝ] GKEK.Phase d :=
    (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).symm.toLinearMap.comp
      (LinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))
  let f : GKEK.Pos d → GKEK.Phase d := fun p => GKEK.Phase.mk x.q p
  have hmap (p : GKEK.Pos d) : f p = L p + f 0 := by
    change WithLp.toLp 2 (x.q, p) =
      WithLp.toLp 2 (0, p) + WithLp.toLp 2 (x.q, 0)
    rw [← WithLp.toLp_add]
    congr 1
    ext <;> simp
  let A : GKEK.Pos d →ᵃ[ℝ] GKEK.Phase d := AffineMap.mk' f L 0 (by
    intro p
    simpa [f] using hmap p)
  have hcont : Continuous (A : GKEK.Pos d → GKEK.Phase d) :=
    A.continuous_of_finiteDimensional
  let Ac : GKEK.Pos d →ᴬ[ℝ] GKEK.Phase d := ⟨A, hcont⟩
  have hA : ContDiff ℝ ∞ (A : GKEK.Pos d → GKEK.Phase d) := Ac.contDiff
  have hslice : ContDiff ℝ ∞ pslice := by
    simpa [Function.comp_def, pslice, A, f] using hψ.comp hA
  have hpd : DifferentiableAt ℝ pslice x.p :=
    (hslice.differentiable (by norm_num)).differentiableAt
  have hψd : DifferentiableAt ℝ ψ x :=
    (hψ.differentiable (by norm_num)).differentiableAt
  have hcoord : HasDerivAt (fun t : ℝ => pslice (x.p + t • e))
      (fderiv ℝ pslice x.p e) 0 := by
    have hline : HasDerivAt (fun t : ℝ => x.p + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.p
    have hpd0 : HasFDerivAt pslice (fderiv ℝ pslice x.p)
        (x.p + (0 : ℝ) • e) := by simpa using hpd.hasFDerivAt
    simpa [Function.comp_def] using hpd0.comp_hasDerivAt 0 hline
  have hphaseLine : HasDerivAt
      (fun t : ℝ => ψ (x + t • kineticPDirection i))
      (fderiv ℝ ψ x (kineticPDirection i)) 0 :=
    hψd.hasFDerivAt.hasLineDerivAt (kineticPDirection i)
  have hphaseCoord (t : ℝ) :
      GKEK.Phase.mk x.q (x.p + t • e) = x + t • kineticPDirection i :=
    (kineticPhaseLineCoordP i x t).symm
  have hfun : (fun t : ℝ => pslice (x.p + t • e)) =
      (fun t => ψ (x + t • kineticPDirection i)) := by
    funext t
    exact congrArg ψ (hphaseCoord t)
  rw [GKEK.phaseMomentumPartial]
  change fderiv ℝ pslice x.p e = lineDeriv ℝ ψ x (kineticPDirection i)
  rw [lineDeriv, ← hfun]
  exact hcoord.deriv.symm

private theorem kineticGradP_coord_eq_lineDeriv {d : ℕ}
    (ψ : GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (i : Fin d) (x : GKEK.Phase d) :
    GKEK.gradP (fun z => ψ z.2) (0, x) i =
      lineDeriv ℝ ψ x (kineticPDirection i) := by
  change gradient (fun p : GKEK.Pos d => ψ (GKEK.Phase.mk x.q p)) x.p i = _
  calc
    gradient (fun p : GKEK.Pos d => ψ (GKEK.Phase.mk x.q p)) x.p i =
        inner ℝ (gradient (fun p : GKEK.Pos d => ψ (GKEK.Phase.mk x.q p)) x.p)
          (EuclideanSpace.single i 1) := by
            rw [EuclideanSpace.inner_single_right]
            simp
    _ = fderiv ℝ (fun p : GKEK.Pos d => ψ (GKEK.Phase.mk x.q p)) x.p
          (EuclideanSpace.single i 1) := inner_gradient_left
    _ = GKEK.phaseMomentumPartial ψ i x := rfl
    _ = lineDeriv ℝ ψ x (kineticPDirection i) :=
      kineticPhaseMomentumPartial_eq_lineDeriv ψ hψ i x

private theorem kineticGibbsDensity_weighted_q {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (i : Fin d) (ψ : GKEK.Phase d → ℝ) (hψ : GKEK.IsPhaseTest ψ) :
    ∫ x, GKEK.gibbsDensity U ε x *
        GKEK.gradQ (fun z => ψ z.2) (0, x) i ∂volume =
      ∫ x, ψ x * GKEK.gibbsDensity U ε x *
        (gradient U x.q i / ε) ∂volume := by
  classical
  have hScompact : IsCompact (tsupport ψ) := hψ.2
  obtain ⟨δ, hδ, _hKsub⟩ := hScompact.exists_cthickening_subset_open isOpen_univ
    (by intro x hx; trivial)
  let K : Set (GKEK.Phase d) := Metric.cthickening δ (tsupport ψ)
  have hKcompact : IsCompact K := hScompact.cthickening
  have hSinter : tsupport ψ ⊆ interior K := by
    intro x hx
    apply Metric.thickening_subset_interior_cthickening
    exact Metric.mem_thickening_iff.mpr ⟨x, hx, by simpa using hδ⟩
  have hρloc : LocallyLipschitz (GKEK.gibbsDensity U ε) :=
    kineticPhaseDensityLocallyLipschitz U ε hLip
  have hρK : LocallyLipschitzOn K (GKEK.gibbsDensity U ε) :=
    hρloc.locallyLipschitzOn
  obtain ⟨_, hρon⟩ :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hKcompact hρK
  obtain ⟨ρext, hρlip, hρeq⟩ := hρon.extend_real
  obtain ⟨_, hψlip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hψ.2 hψ.1 (by norm_num)
  let v := kineticQDirection i
  have hIBP : ∫ x, lineDeriv ℝ ρext x v * ψ x ∂volume =
      ∫ x, lineDeriv ℝ ψ x (-v) * ρext x ∂volume :=
    LipschitzWith.integral_lineDeriv_mul_eq hρlip hψlip hψ.2 v
  have hLeftAE : ∀ᵐ x ∂volume,
      lineDeriv ℝ ρext x v * ψ x =
        (-GKEK.gibbsDensity U ε x * gradient U x.q i / ε) * ψ x := by
    filter_upwards [hρlip.ae_differentiableAt] with x hρdiffExt
    by_cases hxS : x ∈ tsupport ψ
    · have hxInt : x ∈ interior K := hSinter hxS
      have hρeqLocal : GKEK.gibbsDensity U ε =ᶠ[𝓝 x] ρext := by
        filter_upwards [(isOpen_interior.mem_nhds hxInt)] with y hy
        exact hρeq (interior_subset hy)
      have hρdiff : DifferentiableAt ℝ (GKEK.gibbsDensity U ε) x :=
        hρdiffExt.congr_of_eventuallyEq hρeqLocal
      have hUdiff := kineticGibbsDensity_differentiableAt_implies_U U ε hε.ne' x hρdiff
      have hρline := kineticGibbsDensity_lineDeriv_q U ε hε.ne' i x hUdiff
      have hρextLine : lineDeriv ℝ ρext x v =
          -GKEK.gibbsDensity U ε x * gradient U x.q i / ε := by
        calc
          lineDeriv ℝ ρext x v = lineDeriv ℝ (GKEK.gibbsDensity U ε) x v :=
            hρeqLocal.lineDeriv_eq.symm
          _ = -GKEK.gibbsDensity U ε x * gradient U x.q i / ε := hρline
      rw [hρextLine]
    · simp [kineticTest_eq_zero_of_notMem_tsupport hxS]
  have hRightAE : ∀ᵐ x ∂volume,
      lineDeriv ℝ ψ x (-v) * ρext x =
        -GKEK.gradQ (fun z => ψ z.2) (0, x) i * GKEK.gibbsDensity U ε x := by
    filter_upwards with x
    by_cases hxS : x ∈ tsupport ψ
    · have hxK : x ∈ K := interior_subset (hSinter hxS)
      rw [← hρeq hxK, kineticTest_lineDeriv_neg ψ hψ.1 x v,
        ← kineticGradQ_coord_eq_lineDeriv ψ hψ.1 i x]
    · have hline0 := kineticTest_lineDeriv_zero_of_notMem_tsupport (v := -v) hxS
      have hgrad0 : GKEK.gradQ (fun z => ψ z.2) (0, x) i = 0 := by
        rw [kineticGradQ_coord_eq_lineDeriv ψ hψ.1 i x]
        exact kineticTest_lineDeriv_zero_of_notMem_tsupport (v := v) hxS
      simp [hline0, hgrad0]
  have hLeft := integral_congr_ae hLeftAE
  have hRight := integral_congr_ae hRightAE
  have h := hLeft.symm.trans (hIBP.trans hRight)
  have hneg := congrArg (fun r : ℝ => -r) h
  simpa [integral_neg, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm,
    mul_neg, neg_mul] using hneg.symm

private theorem kineticGibbsDensity_weighted_p {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (i : Fin d) (ψ : GKEK.Phase d → ℝ) (hψ : GKEK.IsPhaseTest ψ) :
    ∫ x, GKEK.gibbsDensity U ε x * GKEK.phaseMomentumPartial ψ i x ∂volume =
      ∫ x, ψ x * GKEK.gibbsDensity U ε x * x.p i / ε ∂volume := by
  classical
  have hScompact : IsCompact (tsupport ψ) := hψ.2
  obtain ⟨δ, hδ, _hKsub⟩ := hScompact.exists_cthickening_subset_open isOpen_univ
    (by intro x hx; trivial)
  let K : Set (GKEK.Phase d) := Metric.cthickening δ (tsupport ψ)
  have hKcompact : IsCompact K := hScompact.cthickening
  have hSinter : tsupport ψ ⊆ interior K := by
    intro x hx
    apply Metric.thickening_subset_interior_cthickening
    exact Metric.mem_thickening_iff.mpr ⟨x, hx, by simpa using hδ⟩
  have hρloc : LocallyLipschitz (GKEK.gibbsDensity U ε) :=
    kineticPhaseDensityLocallyLipschitz U ε hLip
  have hρK : LocallyLipschitzOn K (GKEK.gibbsDensity U ε) :=
    hρloc.locallyLipschitzOn
  obtain ⟨_, hρon⟩ :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hKcompact hρK
  obtain ⟨ρext, hρlip, hρeq⟩ := hρon.extend_real
  obtain ⟨_, hψlip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hψ.2 hψ.1 (by norm_num)
  let v := kineticPDirection i
  have hIBP : ∫ x, lineDeriv ℝ ρext x v * ψ x ∂volume =
      ∫ x, lineDeriv ℝ ψ x (-v) * ρext x ∂volume :=
    LipschitzWith.integral_lineDeriv_mul_eq hρlip hψlip hψ.2 v
  have hLeftAE : ∀ᵐ x ∂volume,
      lineDeriv ℝ ρext x v * ψ x =
        (-GKEK.gibbsDensity U ε x * x.p i / ε) * ψ x := by
    filter_upwards with x
    by_cases hxS : x ∈ tsupport ψ
    · have hxInt : x ∈ interior K := hSinter hxS
      have hρeqLocal : GKEK.gibbsDensity U ε =ᶠ[𝓝 x] ρext := by
        filter_upwards [(isOpen_interior.mem_nhds hxInt)] with y hy
        exact hρeq (interior_subset hy)
      have hρline := kineticGibbsDensity_lineDeriv_p U ε hε.ne' i x
      have hρextLine : lineDeriv ℝ ρext x v =
          -GKEK.gibbsDensity U ε x * x.p i / ε := by
        calc
          lineDeriv ℝ ρext x v = lineDeriv ℝ (GKEK.gibbsDensity U ε) x v :=
            hρeqLocal.lineDeriv_eq.symm
          _ = -GKEK.gibbsDensity U ε x * x.p i / ε := hρline
      rw [hρextLine]
    · simp [kineticTest_eq_zero_of_notMem_tsupport hxS]
  have hRightAE : ∀ᵐ x ∂volume,
      lineDeriv ℝ ψ x (-v) * ρext x =
        -GKEK.phaseMomentumPartial ψ i x * GKEK.gibbsDensity U ε x := by
    filter_upwards with x
    by_cases hxS : x ∈ tsupport ψ
    · have hxK : x ∈ K := interior_subset (hSinter hxS)
      rw [← hρeq hxK, kineticTest_lineDeriv_neg ψ hψ.1 x v,
        ← kineticPhaseMomentumPartial_eq_lineDeriv ψ hψ.1 i x]
    · have hline0 := kineticTest_lineDeriv_zero_of_notMem_tsupport (v := -v) hxS
      have hpzero : GKEK.phaseMomentumPartial ψ i x = 0 := by
        rw [kineticPhaseMomentumPartial_eq_lineDeriv ψ hψ.1 i x]
        exact kineticTest_lineDeriv_zero_of_notMem_tsupport (v := v) hxS
      simp [hline0, hpzero]
  have hLeft := integral_congr_ae hLeftAE
  have hRight := integral_congr_ae hRightAE
  have h := hLeft.symm.trans (hIBP.trans hRight)
  have hneg := congrArg (fun r : ℝ => -r) h
  simpa [integral_neg, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm,
    mul_neg, neg_mul] using hneg.symm

private def kineticQPartial {d : ℕ} (f : GKEK.Phase d → ℝ)
    (i : Fin d) (x : GKEK.Phase d) : ℝ :=
  fderiv ℝ f x (kineticQDirection i)

private def kineticPPartial {d : ℕ} (f : GKEK.Phase d → ℝ)
    (i : Fin d) (x : GKEK.Phase d) : ℝ :=
  fderiv ℝ f x (kineticPDirection i)

private theorem kineticPartial_contDiff {d : ℕ} (f : GKEK.Phase d → ℝ)
    (hf : ContDiff ℝ ∞ f) (v : GKEK.Phase d) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ f x v) := by
  have hfd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  change ContDiff ℝ ∞ (fun x => (fderiv ℝ f x) v)
  exact hfd.clm_apply contDiff_const

private theorem kineticPartial_hasCompactSupport {d : ℕ}
    (f : GKEK.Phase d → ℝ) (hf : HasCompactSupport f) (v : GKEK.Phase d) :
    HasCompactSupport (fun x => fderiv ℝ f x v) :=
  HasCompactSupport.fderiv_apply ℝ hf v

private theorem kineticPartial_isPhaseTest {d : ℕ}
    (f : GKEK.Phase d → ℝ) (hf : GKEK.IsPhaseTest f) (v : GKEK.Phase d) :
    GKEK.IsPhaseTest (fun x => fderiv ℝ f x v) :=
  ⟨kineticPartial_contDiff f hf.1 v, kineticPartial_hasCompactSupport f hf.2 v⟩

private theorem kineticQPartial_eq_gradQ {d : ℕ} (f : GKEK.Phase d → ℝ)
    (hf : ContDiff ℝ ∞ f) (i : Fin d) (x : GKEK.Phase d) :
    GKEK.gradQ (fun z => f z.2) (0, x) i = kineticQPartial f i x := by
  rw [kineticGradQ_coord_eq_lineDeriv f hf i x]
  exact (hf.differentiable (by norm_num)).differentiableAt.lineDeriv_eq_fderiv

private theorem kineticPPartial_eq_phaseMomentumPartial {d : ℕ}
    (f : GKEK.Phase d → ℝ) (hf : ContDiff ℝ ∞ f)
    (i : Fin d) (x : GKEK.Phase d) :
    kineticPPartial f i x = GKEK.phaseMomentumPartial f i x := by
  calc
    kineticPPartial f i x = lineDeriv ℝ f x (kineticPDirection i) :=
      (hf.differentiable (by norm_num)).differentiableAt.lineDeriv_eq_fderiv.symm
    _ = GKEK.phaseMomentumPartial f i x :=
      (kineticPhaseMomentumPartial_eq_lineDeriv f hf i x).symm

private theorem kineticPPartial_eq_gradP {d : ℕ} (f : GKEK.Phase d → ℝ)
    (hf : ContDiff ℝ ∞ f) (i : Fin d) (x : GKEK.Phase d) :
    GKEK.gradP (fun z => f z.2) (0, x) i = kineticPPartial f i x := by
  rw [kineticGradP_coord_eq_lineDeriv f hf i x]
  exact (hf.differentiable (by norm_num)).differentiableAt.lineDeriv_eq_fderiv

private theorem kineticLapP_eq_sum_secondPPartial {d : ℕ}
    (f : GKEK.Phase d → ℝ) (hf : ContDiff ℝ ∞ f) (x : GKEK.Phase d) :
    GKEK.lapP (fun z => f z.2) (0, x) =
      ∑ i : Fin d,
        GKEK.phaseMomentumPartial
          (fun y => GKEK.phaseMomentumPartial f i y) i x := by
  let slice : GKEK.Pos d → ℝ := fun p => f (GKEK.Phase.mk x.q p)
  have hslice : ContDiff ℝ ∞ slice := by
    simpa [slice, Function.comp_def] using
      hf.comp (kineticPhasePEmbeddingContDiff x.q)
  have hsum : Laplacian.laplacian slice x.p =
      ∑ i : Fin d, fderiv ℝ (fderiv ℝ slice) x.p
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis slice
      (EuclideanSpace.basisFun (Fin d) ℝ)]
    simp only [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]
    rfl
  rw [GKEK.lapP]
  change Laplacian.laplacian slice x.p = _
  rw [hsum]
  apply Finset.sum_congr rfl
  intro i hi
  have hfd : DifferentiableAt ℝ (fderiv ℝ slice) x.p :=
    (contDiff_infty_iff_fderiv.mp hslice).2.differentiable (by simp) x.p
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  have happ := fderiv_clm_apply (c := fun y : GKEK.Pos d => fderiv ℝ slice y)
    (u := fun _ : GKEK.Pos d => e) hfd (differentiableAt_const e)
  have heval := congrArg (fun L : GKEK.Pos d →L[ℝ] ℝ => L e) happ
  have hsecond :
      fderiv ℝ (fun y => fderiv ℝ slice y e) x.p e =
        fderiv ℝ (fderiv ℝ slice) x.p e e := by
    simpa using heval
  change fderiv ℝ (fderiv ℝ slice) x.p e e = _
  rw [← hsecond]
  rfl

private theorem kineticQPartial_mul {d : ℕ} (f g : GKEK.Phase d → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin d) (x : GKEK.Phase d) :
    kineticQPartial (fun y => f y * g y) i x =
      kineticQPartial f i x * g x + f x * kineticQPartial g i x := by
  change fderiv ℝ (fun y => f y * g y) x (kineticQDirection i) = _
  rw [fderiv_fun_mul ((hf.differentiable (by norm_num)).differentiableAt)
      ((hg.differentiable (by norm_num)).differentiableAt)]
  simp [kineticQPartial]
  ring

private theorem kineticPPartial_mul {d : ℕ} (f g : GKEK.Phase d → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin d) (x : GKEK.Phase d) :
    kineticPPartial (fun y => f y * g y) i x =
      kineticPPartial f i x * g x + f x * kineticPPartial g i x := by
  change fderiv ℝ (fun y => f y * g y) x (kineticPDirection i) = _
  rw [fderiv_fun_mul ((hf.differentiable (by norm_num)).differentiableAt)
      ((hg.differentiable (by norm_num)).differentiableAt)]
  simp [kineticPPartial]
  ring

private theorem kineticFDeriv_apply_const {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E → E →L[ℝ] ℝ)
    (x : E) (hf : DifferentiableAt ℝ f x) (v w : E) :
    fderiv ℝ (fun y => f y v) x w = fderiv ℝ f x w v := by
  have happ := fderiv_clm_apply (c := f) (u := fun _ : E => v) hf
    (differentiableAt_const v)
  have heval := congrArg (fun L : E →L[ℝ] ℝ => L w) happ
  simpa using heval

private theorem kineticMixedPartial_commute {d : ℕ} (f : GKEK.Phase d → ℝ)
    (hf : ContDiff ℝ ∞ f) (i j : Fin d) (x : GKEK.Phase d) :
    kineticQPartial (fun y => kineticPPartial f j y) i x =
      kineticPPartial (fun y => kineticQPartial f i y) j x := by
  let v := kineticQDirection i
  let w := kineticPDirection j
  have hfdcont : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hfdcont.differentiable (by norm_num)).differentiableAt
  have hmin : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    simp
  have hsym : IsSymmSndFDerivAt ℝ f x :=
    (hf.contDiffAt (x := x)).isSymmSndFDerivAt (n := ∞) hmin
  have hleft : kineticQPartial (fun y => kineticPPartial f j y) i x =
      iteratedFDeriv ℝ 2 f x ![v, w] := by
    rw [iteratedFDeriv_two_apply]
    simpa [kineticQPartial, kineticPPartial] using
      kineticFDeriv_apply_const (fderiv ℝ f) x hfd w v
  have hright : kineticPPartial (fun y => kineticQPartial f i y) j x =
      iteratedFDeriv ℝ 2 f x ![w, v] := by
    rw [iteratedFDeriv_two_apply]
    simpa [kineticQPartial, kineticPPartial] using
      kineticFDeriv_apply_const (fderiv ℝ f) x hfd v w
  rw [hleft, hright]
  exact hsym.iteratedFDeriv_cons

private theorem kineticExistsNormBoundOnCompact {α β : Type*} [TopologicalSpace α]
    [T2Space α] [NormedAddCommGroup β] [NormedSpace ℝ β]
    {K : Set α} (hK : IsCompact K) (f : α → β)
    (hf : Continuous f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨R, hR⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : β)).mp (hK.image hf).isBounded
  refine ⟨max R 0, le_max_right _ _, ?_⟩
  intro x hx
  have hxf : f x ∈ Metric.closedBall (0 : β) R := hR ⟨x, hx, rfl⟩
  have hdist : dist (f x) 0 ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hxf
  simpa [dist_zero_right] using le_trans hdist (le_max_left R 0)

private theorem kineticIntegrableOfSupportSubsetCompactBound {α : Type*}
    [MeasurableSpace α] [TopologicalSpace α] [T2Space α] [OpensMeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasureOnCompacts μ]
    {K : Set α} (hK : IsCompact K) {g : α → ℝ}
    (hg : Measurable g) (hsupp : Function.support g ⊆ K)
    (C : ℝ) (hbound : ∀ x ∈ K, ‖g x‖ ≤ C) : Integrable g μ := by
  apply (integrableOn_iff_integrable_of_support_subset hsupp).mp
  refine IntegrableOn.of_bound hK.measure_lt_top hg.aestronglyMeasurable C ?_
  exact (ae_restrict_iff' hK.measurableSet).2
    (Filter.Eventually.of_forall fun x hx => hbound x hx)

private theorem kineticGradientNormBoundOnCompact {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hLip : LocallyLipschitz U)
    {K : Set (GKEK.Phase d)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖gradient U x.q‖ ≤ C := by
  let Q : Set (GKEK.Pos d) := GKEK.Phase.q '' K
  have hQcompact : IsCompact Q :=
    hK.image (kineticPhaseQ_lipschitz (d := d)).continuous
  obtain ⟨δ, hδ, _hQext⟩ :=
    hQcompact.exists_cthickening_subset_open isOpen_univ (by intro q hq; trivial)
  let Qext : Set (GKEK.Pos d) := Metric.cthickening δ Q
  have hQextCompact : IsCompact Qext := hQcompact.cthickening
  obtain ⟨C, hUlip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    hQextCompact (hLip.locallyLipschitzOn (s := Qext))
  refine ⟨C, C.2, ?_⟩
  intro x hx
  have hqx : x.q ∈ Q := ⟨x, hx, rfl⟩
  have hqInterior : x.q ∈ interior Qext := by
    apply Metric.thickening_subset_interior_cthickening
    apply Metric.mem_thickening_iff.mpr
    refine ⟨x.q, hqx, ?_⟩
    simp [hδ]
  have hUlipInterior : LipschitzOnWith C U (interior Qext) :=
    hUlip.mono interior_subset
  have hderiv := norm_fderiv_le_of_lipschitzOn ℝ
    (isOpen_interior.mem_nhds hqInterior) hUlipInterior
  calc
    ‖gradient U x.q‖ = ‖fderiv ℝ U x.q‖ := by
      rw [gradient]
      exact (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.norm_map _
    _ ≤ C := hderiv

private theorem kineticMeasurableGradient {d : ℕ} (U : GKEK.Pos d → ℝ) :
    Measurable (fun x : GKEK.Phase d => gradient U x.q) := by
  change Measurable (fun x : GKEK.Phase d =>
    (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm (fderiv ℝ U x.q))
  exact (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.continuous.measurable.comp
    ((measurable_fderiv ℝ U).comp
      (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).measurable)

private theorem kineticMeasurableGradientCoord {d : ℕ}
    (U : GKEK.Pos d → ℝ) (i : Fin d) :
    Measurable (fun x : GKEK.Phase d => gradient U x.q i) := by
  have hEval : Continuous (fun q : GKEK.Pos d => (WithLp.ofLp q) i) := by
    change Continuous (fun q : WithLp (2 : ℝ≥0∞) (Fin d → ℝ) => q.ofLp i)
    exact (continuous_apply i).comp
      (PiLp.continuous_ofLp (p := (2 : ℝ≥0∞)) (β := fun _ : Fin d => ℝ))
  exact hEval.measurable.comp (kineticMeasurableGradient U)

private theorem kineticIntegrableDensityMulTest {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U)
    (ψ : GKEK.Phase d → ℝ) (hψ : GKEK.IsPhaseTest ψ) :
    Integrable (fun x => GKEK.gibbsDensity U ε x * ψ x) := by
  have hcont := (kineticGibbsDensity_continuous U ε hLip).mul hψ.1.continuous
  exact hcont.integrable_of_hasCompactSupport hψ.2.mul_left

private theorem kineticIntegrableDensityTestForce {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U)
    (ψ : GKEK.Phase d → ℝ) (hψ : GKEK.IsPhaseTest ψ) (i : Fin d) :
    Integrable (fun x => GKEK.gibbsDensity U ε x * ψ x * gradient U x.q i) := by
  let K := tsupport ψ
  have hK : IsCompact K := hψ.2
  have hρcont := kineticGibbsDensity_continuous U ε hLip
  obtain ⟨Cρ, hCρ, hρbound⟩ := kineticExistsNormBoundOnCompact hK _ hρcont
  obtain ⟨Cψ, hCψ, hψbound⟩ := kineticExistsNormBoundOnCompact hK ψ hψ.1.continuous
  obtain ⟨Cgrad, hCgrad, hgradbound⟩ := kineticGradientNormBoundOnCompact U hLip hK
  have hmeas : Measurable (fun x : GKEK.Phase d =>
      GKEK.gibbsDensity U ε x * ψ x * gradient U x.q i) :=
    (hρcont.measurable.mul hψ.1.continuous.measurable).mul
      (kineticMeasurableGradientCoord U i)
  have hsupp : Function.support (fun x : GKEK.Phase d =>
      GKEK.gibbsDensity U ε x * ψ x * gradient U x.q i) ⊆ K := by
    intro x hx
    by_contra hxK
    have hψ0 : ψ x = 0 :=
      kineticTest_eq_zero_of_notMem_tsupport (by simpa [K] using hxK)
    exact (Function.mem_support.mp hx) (by simp [hψ0])
  apply kineticIntegrableOfSupportSubsetCompactBound hK hmeas hsupp
    (Cρ * Cψ * Cgrad)
  intro x hx
  have hcoord : ‖gradient U x.q i‖ ≤ ‖gradient U x.q‖ := PiLp.norm_apply_le _ _
  calc
    ‖GKEK.gibbsDensity U ε x * ψ x * gradient U x.q i‖ =
        ‖GKEK.gibbsDensity U ε x‖ * ‖ψ x‖ * ‖gradient U x.q i‖ := by simp [norm_mul]
    _ ≤ Cρ * Cψ * Cgrad := by
      gcongr
      · exact hρbound x hx
      · exact hψbound x hx
      · exact hcoord.trans (hgradbound x hx)

private theorem kineticGradientQCoord {d : ℕ} (f : GKEK.Phase d → ℝ)
    (_hf : ContDiff ℝ ∞ f) (i : Fin d) (x : GKEK.Phase d) :
    (gradient f x).q i = kineticQPartial f i x := by
  have hcoord : inner ℝ (gradient f x) (kineticQDirection i) = (gradient f x).q i := by
    rw [WithLp.prod_inner_apply]
    change inner ℝ (gradient f x).q (EuclideanSpace.single i 1) +
        inner ℝ (gradient f x).p (0 : GKEK.Pos d) = (gradient f x).q i
    rw [inner_zero_right, EuclideanSpace.inner_single_right]
    simp
  calc
    (gradient f x).q i = inner ℝ (gradient f x) (kineticQDirection i) := hcoord.symm
    _ = fderiv ℝ f x (kineticQDirection i) := inner_gradient_left
    _ = kineticQPartial f i x := rfl

private theorem kineticGradientPCoord {d : ℕ} (f : GKEK.Phase d → ℝ)
    (_hf : ContDiff ℝ ∞ f) (i : Fin d) (x : GKEK.Phase d) :
    (gradient f x).p i = kineticPPartial f i x := by
  have hcoord : inner ℝ (gradient f x) (kineticPDirection i) = (gradient f x).p i := by
    rw [WithLp.prod_inner_apply]
    change inner ℝ (gradient f x).q (0 : GKEK.Pos d) +
        inner ℝ (gradient f x).p (EuclideanSpace.single i 1) = (gradient f x).p i
    rw [inner_zero_right, EuclideanSpace.inner_single_right]
    simp
  calc
    (gradient f x).p i = inner ℝ (gradient f x) (kineticPDirection i) := hcoord.symm
    _ = fderiv ℝ f x (kineticPDirection i) := inner_gradient_left
    _ = kineticPPartial f i x := rfl

private theorem kineticProductPhaseTest {d : ℕ} (f g : GKEK.Phase d → ℝ)
    (hf : GKEK.IsPhaseTest f) (hg : ContDiff ℝ ∞ g) :
    GKEK.IsPhaseTest (fun x => f x * g x) := by
  exact ⟨hf.1.mul hg, hf.2.mul_right⟩

private theorem kineticMomentumCoordinate_contDiff {d : ℕ} (i : Fin d) :
    ContDiff ℝ ∞ (fun x : GKEK.Phase d => x.p i) := by
  have hp : ContDiff ℝ ∞ (fun x : GKEK.Phase d => x.p) := by
    change ContDiff ℝ ∞
      (fun x : WithLp (2 : ℝ≥0∞) (GKEK.Pos d × GKEK.Pos d) => (WithLp.ofLp x).2)
    exact contDiff_snd.comp (WithLp.contDiff_ofLp (p := (2 : ℝ≥0∞)))
  have hi : ContDiff ℝ ∞ (fun p : GKEK.Pos d => p i) := by
    change ContDiff ℝ ∞
      (fun p : PiLp (2 : ℝ≥0∞) (fun _ : Fin d => ℝ) => p i)
    exact (contDiff_piLp_apply (p := (2 : ℝ≥0∞)) (i := i))
  exact hi.comp hp

private theorem kineticMomentumCoordinate_continuous {d : ℕ} (i : Fin d) :
    Continuous (fun x : GKEK.Phase d => x.p i) := by
  exact (kineticMomentumCoordinate_contDiff i).continuous

private theorem kineticHamiltonianCoordinate {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (f : GKEK.Phase d → ℝ)
    (hf : ContDiff ℝ ∞ f) (φ : GKEK.Phase d → ℝ)
    (hφ : GKEK.IsPhaseTest φ) (i : Fin d) :
    ∫ x, GKEK.gibbsDensity U ε x * φ x *
        (x.p i * kineticQPartial f i x - gradient U x.q i * kineticPPartial f i x)
      ∂volume =
    -ε * ∫ x, GKEK.gibbsDensity U ε x *
      (kineticQPartial φ i x * kineticPPartial f i x -
        kineticPPartial φ i x * kineticQPartial f i x) ∂volume := by
  let A : GKEK.Phase d → ℝ := fun x => φ x * kineticPPartial f i x
  let B : GKEK.Phase d → ℝ := fun x => φ x * kineticQPartial f i x
  let forceDiff : GKEK.Phase d → ℝ := fun x =>
    GKEK.gibbsDensity U ε x * A x * gradient U x.q i -
      GKEK.gibbsDensity U ε x * B x * x.p i
  let qRight : GKEK.Phase d → ℝ := fun x =>
    (GKEK.gibbsDensity U ε x * A x * gradient U x.q i) / ε
  let pRight : GKEK.Phase d → ℝ := fun x =>
    (GKEK.gibbsDensity U ε x * B x * x.p i) / ε
  have hPf : ContDiff ℝ ∞ (kineticPPartial f i) :=
    kineticPartial_contDiff f hf (kineticPDirection i)
  have hQf : ContDiff ℝ ∞ (kineticQPartial f i) :=
    kineticPartial_contDiff f hf (kineticQDirection i)
  have hA : GKEK.IsPhaseTest A := by
    simpa [A] using kineticProductPhaseTest φ (kineticPPartial f i) hφ hPf
  have hB : GKEK.IsPhaseTest B := by
    simpa [B] using kineticProductPhaseTest φ (kineticQPartial f i) hφ hQf
  have hAq : GKEK.IsPhaseTest (kineticQPartial A i) :=
    kineticPartial_isPhaseTest A hA (kineticQDirection i)
  have hBpTest : GKEK.IsPhaseTest (kineticPPartial B i) :=
    kineticPartial_isPhaseTest B hB (kineticPDirection i)
  have hBpm : GKEK.IsPhaseTest (fun x => B x * x.p i) := by
    simpa [B] using kineticProductPhaseTest B (fun x => x.p i) hB
      (kineticMomentumCoordinate_contDiff i)
  have hqIBP := kineticGibbsDensity_weighted_q U ε hε hLip i A hA
  have hpIBP := kineticGibbsDensity_weighted_p U ε hε hLip i B hB
  have hq :
      ∫ x, GKEK.gibbsDensity U ε x * kineticQPartial A i x ∂volume =
        ∫ x, A x * GKEK.gibbsDensity U ε x *
          (gradient U x.q i / ε) ∂volume := by
    calc
      _ = ∫ x, GKEK.gibbsDensity U ε x *
          GKEK.gradQ (fun z => A z.2) (0, x) i ∂volume := by
        apply integral_congr_ae
        filter_upwards with x
        rw [← kineticQPartial_eq_gradQ A hA.1 i x]
      _ = _ := hqIBP
  have hp :
      ∫ x, GKEK.gibbsDensity U ε x * kineticPPartial B i x ∂volume =
        ∫ x, B x * GKEK.gibbsDensity U ε x * x.p i / ε ∂volume := by
    calc
      _ = ∫ x, GKEK.gibbsDensity U ε x *
          GKEK.phaseMomentumPartial B i x ∂volume := by
        apply integral_congr_ae
        filter_upwards with x
        exact congrArg (fun y : ℝ => GKEK.gibbsDensity U ε x * y)
          (kineticPPartial_eq_phaseMomentumPartial B hB.1 i x)
      _ = _ := hpIBP
  have hforceA : Integrable (fun x =>
      GKEK.gibbsDensity U ε x * A x * gradient U x.q i) :=
    kineticIntegrableDensityTestForce U ε hLip A hA i
  have hBpParenthesized : Integrable (fun x =>
      GKEK.gibbsDensity U ε x * (B x * x.p i)) :=
    kineticIntegrableDensityMulTest U ε hLip (fun x => B x * x.p i) hBpm
  have hBp : Integrable (fun x => GKEK.gibbsDensity U ε x * B x * x.p i) := by
    exact hBpParenthesized.congr (Filter.Eventually.of_forall fun x => by ring)
  have hqRight : Integrable qRight := by
    change Integrable (fun x =>
      (GKEK.gibbsDensity U ε x * A x * gradient U x.q i) / ε)
    exact hforceA.div_const ε
  have hpRight : Integrable pRight := by
    change Integrable (fun x =>
      (GKEK.gibbsDensity U ε x * B x * x.p i) / ε)
    exact hBp.div_const ε
  have hqL : Integrable (fun x =>
      GKEK.gibbsDensity U ε x * kineticQPartial A i x) :=
    kineticIntegrableDensityMulTest U ε hLip (kineticQPartial A i) hAq
  have hpL : Integrable (fun x =>
      GKEK.gibbsDensity U ε x * kineticPPartial B i x) :=
    kineticIntegrableDensityMulTest U ε hLip (kineticPPartial B i) hBpTest
  have hqEq : (∫ x, GKEK.gibbsDensity U ε x * kineticQPartial A i x ∂volume) =
      ∫ x, qRight x ∂volume := by
    calc
      _ = ∫ x, A x * GKEK.gibbsDensity U ε x *
          (gradient U x.q i / ε) ∂volume := hq
      _ = ∫ x, qRight x ∂volume := by
        apply integral_congr_ae
        filter_upwards with x
        dsimp [qRight]
        ring
  have hpEq : (∫ x, GKEK.gibbsDensity U ε x * kineticPPartial B i x ∂volume) =
      ∫ x, pRight x ∂volume := by
    calc
      _ = ∫ x, B x * GKEK.gibbsDensity U ε x * x.p i / ε ∂volume := hp
      _ = ∫ x, pRight x ∂volume := by
        apply integral_congr_ae
        filter_upwards with x
        dsimp [pRight]
        ring
  have hprod (x : GKEK.Phase d) :
      kineticQPartial A i x - kineticPPartial B i x =
        kineticQPartial φ i x * kineticPPartial f i x -
          kineticPPartial φ i x * kineticQPartial f i x := by
    have hqa := kineticQPartial_mul φ (kineticPPartial f i) hφ.1 hPf i x
    have hpb := kineticPPartial_mul φ (kineticQPartial f i) hφ.1 hQf i x
    have hqa' : kineticQPartial A i x =
        kineticQPartial φ i x * kineticPPartial f i x +
          φ x * kineticQPartial (kineticPPartial f i) i x := by
      simpa [A] using hqa
    have hpb' : kineticPPartial B i x =
        kineticPPartial φ i x * kineticQPartial f i x +
          φ x * kineticPPartial (kineticQPartial f i) i x := by
      simpa [B] using hpb
    rw [hqa', hpb', kineticMixedPartial_commute f hf i i]
    ring
  have hcross :
      ∫ x, GKEK.gibbsDensity U ε x *
        (kineticQPartial φ i x * kineticPPartial f i x -
          kineticPPartial φ i x * kineticQPartial f i x) ∂volume =
      ∫ x, qRight x - pRight x ∂volume := by
    calc
      _ = ∫ x, GKEK.gibbsDensity U ε x *
          (kineticQPartial A i x - kineticPPartial B i x) ∂volume := by
        apply integral_congr_ae
        filter_upwards with x
        rw [hprod x]
      _ = ∫ x, (GKEK.gibbsDensity U ε x * kineticQPartial A i x -
          GKEK.gibbsDensity U ε x * kineticPPartial B i x) ∂volume := by
        apply integral_congr_ae
        filter_upwards with x
        ring
      _ = (∫ x, GKEK.gibbsDensity U ε x * kineticQPartial A i x ∂volume) -
          ∫ x, GKEK.gibbsDensity U ε x * kineticPPartial B i x ∂volume :=
        integral_sub hqL hpL
      _ = (∫ x, qRight x ∂volume) - ∫ x, pRight x ∂volume := by rw [hqEq, hpEq]
      _ = ∫ x, qRight x - pRight x ∂volume := (integral_sub hqRight hpRight).symm
  have hforce :
      ∫ x, qRight x - pRight x ∂volume = ∫ x, forceDiff x / ε ∂volume := by
    apply integral_congr_ae
    filter_upwards with x
    dsimp [qRight, pRight, forceDiff]
    ring
  calc
    _ = ∫ x, -forceDiff x ∂volume := by
      apply integral_congr_ae
      filter_upwards with x
      dsimp [forceDiff, A, B]
      ring
    _ = -∫ x, forceDiff x ∂volume := by rw [integral_neg]
    _ = -ε * ∫ x, GKEK.gibbsDensity U ε x *
        (kineticQPartial φ i x * kineticPPartial f i x -
          kineticPPartial φ i x * kineticQPartial f i x) ∂volume := by
      rw [hcross, hforce, integral_div]
      field_simp [hε.ne']

private theorem kineticPPartialTwice_eq_phase {d : ℕ}
    (f : GKEK.Phase d → ℝ) (hf : ContDiff ℝ ∞ f)
    (i : Fin d) (x : GKEK.Phase d) :
    kineticPPartial (fun y => kineticPPartial f i y) i x =
      GKEK.phaseMomentumPartial
        (fun y => GKEK.phaseMomentumPartial f i y) i x := by
  have hinner : (fun y => kineticPPartial f i y) =
      fun y => GKEK.phaseMomentumPartial f i y := by
    funext y
    exact kineticPPartial_eq_phaseMomentumPartial f hf i y
  calc
    kineticPPartial (fun y => kineticPPartial f i y) i x =
        GKEK.phaseMomentumPartial (fun y => kineticPPartial f i y) i x :=
      kineticPPartial_eq_phaseMomentumPartial
        (fun y => kineticPPartial f i y)
        (kineticPartial_contDiff f hf (kineticPDirection i)) i x
    _ = GKEK.phaseMomentumPartial
        (fun y => GKEK.phaseMomentumPartial f i y) i x := by rw [hinner]

private theorem kineticOUCoordinate {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (f : GKEK.Phase d → ℝ)
    (hf : ContDiff ℝ ∞ f) (φ : GKEK.Phase d → ℝ)
    (hφ : GKEK.IsPhaseTest φ) (i : Fin d) :
    ∫ x, GKEK.gibbsDensity U ε x * φ x *
        (ε * kineticPPartial (fun y => kineticPPartial f i y) i x -
          x.p i * kineticPPartial f i x) ∂volume =
      -ε * ∫ x, GKEK.gibbsDensity U ε x *
        kineticPPartial f i x * kineticPPartial φ i x ∂volume := by
  let Pf : GKEK.Phase d → ℝ := kineticPPartial f i
  let P2f : GKEK.Phase d → ℝ := kineticPPartial Pf i
  let A : GKEK.Phase d → ℝ := fun x => φ x * Pf x
  let firstTerm : GKEK.Phase d → ℝ := fun x =>
    GKEK.gibbsDensity U ε x * (kineticPPartial φ i x * Pf x)
  let secondTerm : GKEK.Phase d → ℝ := fun x =>
    GKEK.gibbsDensity U ε x * (φ x * P2f x)
  let momentumTerm : GKEK.Phase d → ℝ := fun x =>
    GKEK.gibbsDensity U ε x * (φ x * Pf x * x.p i)
  let scaledMomentumTerm : GKEK.Phase d → ℝ := fun x => momentumTerm x / ε
  have hPf : ContDiff ℝ ∞ Pf := kineticPartial_contDiff f hf (kineticPDirection i)
  have hP2f : ContDiff ℝ ∞ P2f := kineticPartial_contDiff Pf hPf (kineticPDirection i)
  have hA : GKEK.IsPhaseTest A := by
    simpa [A, Pf] using kineticProductPhaseTest φ (kineticPPartial f i) hφ hPf
  have hAp : GKEK.IsPhaseTest (kineticPPartial A i) :=
    kineticPartial_isPhaseTest A hA (kineticPDirection i)
  have hPφ : GKEK.IsPhaseTest (kineticPPartial φ i) :=
    kineticPartial_isPhaseTest φ hφ (kineticPDirection i)
  have hFirstTest : GKEK.IsPhaseTest (fun x => kineticPPartial φ i x * Pf x) := by
    simpa [Pf] using
      kineticProductPhaseTest (kineticPPartial φ i) (kineticPPartial f i) hPφ hPf
  have hSecondTest : GKEK.IsPhaseTest (fun x => φ x * P2f x) := by
    simpa [P2f] using kineticProductPhaseTest φ
      (kineticPPartial (kineticPPartial f i) i) hφ hP2f
  have hMomentumCoef : ContDiff ℝ ∞ (fun x => x.p i * Pf x) :=
    (kineticMomentumCoordinate_contDiff i).mul hPf
  have hMomentumTest : GKEK.IsPhaseTest (fun x => φ x * (x.p i * Pf x)) := by
    simpa [Pf] using kineticProductPhaseTest φ (fun x => x.p i * kineticPPartial f i x)
      hφ ((kineticMomentumCoordinate_contDiff i).mul
        (kineticPartial_contDiff f hf (kineticPDirection i)))
  have hpIBP := kineticGibbsDensity_weighted_p U ε hε hLip i A hA
  have hp :
      ∫ x, GKEK.gibbsDensity U ε x * kineticPPartial A i x ∂volume =
        ∫ x, A x * GKEK.gibbsDensity U ε x * x.p i / ε ∂volume := by
    calc
      _ = ∫ x, GKEK.gibbsDensity U ε x *
          GKEK.phaseMomentumPartial A i x ∂volume := by
        apply integral_congr_ae
        filter_upwards with x
        exact congrArg (fun y : ℝ => GKEK.gibbsDensity U ε x * y)
          (kineticPPartial_eq_phaseMomentumPartial A hA.1 i x)
      _ = _ := hpIBP
  have hFirstInt : Integrable firstTerm := by
    exact (kineticIntegrableDensityMulTest U ε hLip
      (fun x => kineticPPartial φ i x * Pf x) hFirstTest).congr
        (Filter.Eventually.of_forall fun x => by simp [firstTerm])
  have hSecondInt : Integrable secondTerm := by
    exact (kineticIntegrableDensityMulTest U ε hLip
      (fun x => φ x * P2f x) hSecondTest).congr
        (Filter.Eventually.of_forall fun x => by simp [secondTerm])
  have hMomentumInt : Integrable momentumTerm := by
    exact (kineticIntegrableDensityMulTest U ε hLip
      (fun x => φ x * (x.p i * Pf x)) hMomentumTest).congr
        (Filter.Eventually.of_forall fun x => by
          dsimp [momentumTerm, Pf]
          ring)
  have hScaledMomentumInt : Integrable scaledMomentumTerm := by
    exact hMomentumInt.div_const ε
  let I₁ : ℝ := ∫ x, firstTerm x ∂volume
  let I₂ : ℝ := ∫ x, secondTerm x ∂volume
  let I₃ : ℝ := ∫ x, scaledMomentumTerm x ∂volume
  have hbase : I₁ + I₂ = I₃ := by
    calc
      I₁ + I₂ = ∫ x, (firstTerm x + secondTerm x) ∂volume :=
        (integral_add hFirstInt hSecondInt).symm
      _ = ∫ x, GKEK.gibbsDensity U ε x *
          (kineticPPartial φ i x * Pf x + φ x * P2f x) ∂volume := by
        apply integral_congr_ae
        filter_upwards with x
        dsimp [firstTerm, secondTerm]
        ring
      _ = ∫ x, GKEK.gibbsDensity U ε x * kineticPPartial A i x ∂volume := by
        apply integral_congr_ae
        filter_upwards with x
        have hprod := kineticPPartial_mul φ Pf hφ.1 hPf i x
        have hprod' : kineticPPartial A i x =
            kineticPPartial φ i x * Pf x + φ x * P2f x := by
          simpa [A, Pf, P2f] using hprod
        rw [hprod']
      _ = ∫ x, A x * GKEK.gibbsDensity U ε x * x.p i / ε ∂volume := hp
      _ = I₃ := by
        dsimp [I₃]
        apply integral_congr_ae
        filter_upwards with x
        dsimp [scaledMomentumTerm, momentumTerm, A, Pf]
        ring
  have htarget :
      ∫ x, GKEK.gibbsDensity U ε x * φ x *
        (ε * P2f x - x.p i * Pf x) ∂volume = ε * I₂ - ε * I₃ := by
    have hscaled : ∫ x, momentumTerm x ∂volume = ε * I₃ := by
      dsimp [I₃, scaledMomentumTerm]
      rw [integral_div]
      field_simp [hε.ne']
    calc
      _ = ∫ x, (ε * secondTerm x - momentumTerm x) ∂volume := by
        apply integral_congr_ae
        filter_upwards with x
        simp [secondTerm, momentumTerm, P2f]
        ring
      _ = ε * I₂ - ∫ x, momentumTerm x ∂volume := by
        rw [integral_sub (hSecondInt.const_mul ε) hMomentumInt,
          integral_const_mul]
      _ = ε * I₂ - ε * I₃ := by rw [hscaled]
  calc
    _ = ε * I₂ - ε * I₃ := htarget
    _ = -ε * I₁ := by
      have hbase' : I₂ - I₃ = -I₁ := by linarith [hbase]
      calc
        ε * I₂ - ε * I₃ = ε * (I₂ - I₃) := by ring
        _ = ε * (-I₁) := by rw [hbase']
        _ = -ε * I₁ := by ring
    _ = -ε * ∫ x, GKEK.gibbsDensity U ε x *
        kineticPPartial f i x * kineticPPartial φ i x ∂volume := by
      congr 1
      dsimp [I₁]
      apply integral_congr_ae
      filter_upwards with x
      dsimp [firstTerm, Pf]
      ring

private theorem kineticPInner_eq_sum {d : ℕ} (u v : GKEK.Pos d) :
    inner ℝ u v = ∑ i : Fin d, u i * v i := by
  simp [PiLp.inner_apply, mul_comm]

private theorem kineticGenerator_eq_coordinate_sum {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (f : GKEK.Phase d → ℝ)
    (hf : ContDiff ℝ ∞ f) (x : GKEK.Phase d) :
    GKEK.generator U γ ε (fun z => f z.2) (0, x) =
      ∑ i : Fin d,
        (x.p i * kineticQPartial f i x -
          gradient U x.q i * kineticPPartial f i x +
          γ * (ε * kineticPPartial (fun y => kineticPPartial f i y) i x -
            x.p i * kineticPPartial f i x)) := by
  have hq : inner ℝ x.p (GKEK.gradQ (fun z => f z.2) (0, x)) =
      ∑ i : Fin d, x.p i * kineticQPartial f i x := by
    rw [kineticPInner_eq_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [kineticQPartial_eq_gradQ f hf i x]
  have hp : inner ℝ (gradient U x.q + γ • x.p)
      (GKEK.gradP (fun z => f z.2) (0, x)) =
      ∑ i : Fin d, (gradient U x.q i + γ * x.p i) * kineticPPartial f i x := by
    rw [kineticPInner_eq_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [kineticPPartial_eq_gradP f hf i x]
    rfl
  have hlap : GKEK.lapP (fun z => f z.2) (0, x) =
      ∑ i : Fin d, kineticPPartial (fun y => kineticPPartial f i y) i x := by
    rw [kineticLapP_eq_sum_secondPPartial f hf x]
    apply Finset.sum_congr rfl
    intro i hi
    exact (kineticPPartialTwice_eq_phase f hf i x).symm
  rw [GKEK.generator, hq, hp, hlap]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

private theorem kineticMInner_eq_coordinate_sum {d : ℕ}
    (γ : ℝ) (f φ : GKEK.Phase d → ℝ)
    (hf : ContDiff ℝ ∞ f) (hφ : ContDiff ℝ ∞ φ) (x : GKEK.Phase d) :
    inner ℝ (GKEK.Mγ γ (gradient f x)) (gradient φ x) =
      ∑ i : Fin d,
        (kineticPPartial f i x * kineticQPartial φ i x -
          kineticQPartial f i x * kineticPPartial φ i x +
          γ * kineticPPartial f i x * kineticPPartial φ i x) := by
  rw [GKEK.Mγ, WithLp.prod_inner_apply]
  rw [kineticPInner_eq_sum, kineticPInner_eq_sum]
  rw [← Finset.sum_add_distrib]
  change ∑ i : Fin d,
      ((gradient f x).p i * (gradient φ x).q i +
        (-(gradient f x).q i + γ * (gradient f x).p i) * (gradient φ x).p i) = _
  apply Finset.sum_congr rfl
  intro i hi
  rw [kineticGradientPCoord f hf i x, kineticGradientQCoord φ hφ i x,
    kineticGradientQCoord f hf i x, kineticGradientPCoord φ hφ i x]
  ring

private theorem kineticHamiltonianDensityTerm_integrable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U)
    (f : GKEK.Phase d → ℝ) (hf : ContDiff ℝ ∞ f)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (i : Fin d) :
    Integrable (fun x => GKEK.gibbsDensity U ε x * φ x *
      (x.p i * kineticQPartial f i x - gradient U x.q i * kineticPPartial f i x)) := by
  let qprod : GKEK.Phase d → ℝ := fun x => x.p i * kineticQPartial f i x
  let pprod : GKEK.Phase d → ℝ := kineticPPartial f i
  have hqprod : ContDiff ℝ ∞ qprod := by
    exact (kineticMomentumCoordinate_contDiff i).mul
      (kineticPartial_contDiff f hf (kineticQDirection i))
  have hpprod : ContDiff ℝ ∞ pprod := kineticPartial_contDiff f hf (kineticPDirection i)
  have hqtest : GKEK.IsPhaseTest (fun x => φ x * qprod x) :=
    kineticProductPhaseTest φ qprod hφ hqprod
  have hpforce : GKEK.IsPhaseTest (fun x => φ x * pprod x) := by
    simpa [pprod] using kineticProductPhaseTest φ (kineticPPartial f i) hφ hpprod
  have hqInt : Integrable (fun x => GKEK.gibbsDensity U ε x * (φ x * qprod x)) :=
    kineticIntegrableDensityMulTest U ε hLip (fun x => φ x * qprod x) hqtest
  have hforceInt : Integrable (fun x =>
      GKEK.gibbsDensity U ε x * (φ x * pprod x) * gradient U x.q i) := by
    simpa [pprod, mul_assoc] using
      kineticIntegrableDensityTestForce U ε hLip (fun x => φ x * pprod x) hpforce i
  have hsub : Integrable (fun x =>
      GKEK.gibbsDensity U ε x * (φ x * qprod x) -
        GKEK.gibbsDensity U ε x * (φ x * pprod x) * gradient U x.q i) :=
    hqInt.sub hforceInt
  exact hsub.congr (Filter.Eventually.of_forall fun x => by
    dsimp [qprod, pprod]
    ring)

private theorem kineticOUDensityTerm_integrable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U)
    (f : GKEK.Phase d → ℝ) (hf : ContDiff ℝ ∞ f)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (i : Fin d) :
    Integrable (fun x => GKEK.gibbsDensity U ε x * φ x *
      (ε * kineticPPartial (fun y => kineticPPartial f i y) i x -
        x.p i * kineticPPartial f i x)) := by
  let Pf : GKEK.Phase d → ℝ := kineticPPartial f i
  let P2f : GKEK.Phase d → ℝ := kineticPPartial Pf i
  have hPf : ContDiff ℝ ∞ Pf := kineticPartial_contDiff f hf (kineticPDirection i)
  have hP2f : ContDiff ℝ ∞ P2f := kineticPartial_contDiff Pf hPf (kineticPDirection i)
  have hsecondTest : GKEK.IsPhaseTest (fun x => φ x * P2f x) := by
    simpa [P2f] using kineticProductPhaseTest φ
      (kineticPPartial Pf i) hφ hP2f
  have hfrictionTest : GKEK.IsPhaseTest (fun x => φ x * (x.p i * Pf x)) := by
    exact kineticProductPhaseTest φ (fun x => x.p i * Pf x) hφ
      ((kineticMomentumCoordinate_contDiff i).mul hPf)
  have hsecondInt : Integrable (fun x =>
      GKEK.gibbsDensity U ε x * (φ x * P2f x)) :=
    kineticIntegrableDensityMulTest U ε hLip (fun x => φ x * P2f x) hsecondTest
  have hfrictionInt : Integrable (fun x =>
      GKEK.gibbsDensity U ε x * (φ x * (x.p i * Pf x))) :=
    kineticIntegrableDensityMulTest U ε hLip
      (fun x => φ x * (x.p i * Pf x)) hfrictionTest
  have hsub : Integrable (fun x =>
      ε * (GKEK.gibbsDensity U ε x * (φ x * P2f x)) -
        GKEK.gibbsDensity U ε x * (φ x * (x.p i * Pf x))) :=
    (hsecondInt.const_mul ε).sub hfrictionInt
  exact hsub.congr (Filter.Eventually.of_forall fun x => by
    dsimp [Pf, P2f]
    ring)

private theorem kineticMatrixDensityTerm_integrable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε γ : ℝ) (hLip : LocallyLipschitz U)
    (f : GKEK.Phase d → ℝ) (hf : ContDiff ℝ ∞ f)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (i : Fin d) :
    Integrable (fun x => GKEK.gibbsDensity U ε x *
      (kineticPPartial f i x * kineticQPartial φ i x -
        kineticQPartial f i x * kineticPPartial φ i x +
        γ * kineticPPartial f i x * kineticPPartial φ i x)) := by
  let Pf := kineticPPartial f i
  let Qf := kineticQPartial f i
  let Qφ := kineticQPartial φ i
  let Pφ := kineticPPartial φ i
  have hPf : ContDiff ℝ ∞ Pf := kineticPartial_contDiff f hf (kineticPDirection i)
  have hQf : ContDiff ℝ ∞ Qf := kineticPartial_contDiff f hf (kineticQDirection i)
  have hQφ : GKEK.IsPhaseTest Qφ :=
    kineticPartial_isPhaseTest φ hφ (kineticQDirection i)
  have hPφ : GKEK.IsPhaseTest Pφ :=
    kineticPartial_isPhaseTest φ hφ (kineticPDirection i)
  have ht₁ : GKEK.IsPhaseTest (fun x => Qφ x * Pf x) := by
    simpa [Qφ, Pf] using kineticProductPhaseTest (kineticQPartial φ i)
      (kineticPPartial f i) hQφ hPf
  have ht₂ : GKEK.IsPhaseTest (fun x => Pφ x * Qf x) := by
    simpa [Pφ, Qf] using kineticProductPhaseTest (kineticPPartial φ i)
      (kineticQPartial f i) hPφ hQf
  have ht₃ : GKEK.IsPhaseTest (fun x => Pφ x * Pf x) := by
    simpa [Pφ, Pf] using kineticProductPhaseTest (kineticPPartial φ i)
      (kineticPPartial f i) hPφ hPf
  have h₁ : Integrable (fun x => GKEK.gibbsDensity U ε x * (Qφ x * Pf x)) :=
    kineticIntegrableDensityMulTest U ε hLip (fun x => Qφ x * Pf x) ht₁
  have h₂ : Integrable (fun x => GKEK.gibbsDensity U ε x * (Pφ x * Qf x)) :=
    kineticIntegrableDensityMulTest U ε hLip (fun x => Pφ x * Qf x) ht₂
  have h₃ : Integrable (fun x => GKEK.gibbsDensity U ε x * (Pφ x * Pf x)) :=
    kineticIntegrableDensityMulTest U ε hLip (fun x => Pφ x * Pf x) ht₃
  have hcomb : Integrable (fun x =>
      GKEK.gibbsDensity U ε x * (Qφ x * Pf x) -
        GKEK.gibbsDensity U ε x * (Pφ x * Qf x) +
        γ * (GKEK.gibbsDensity U ε x * (Pφ x * Pf x))) :=
    (h₁.sub h₂).add (h₃.const_mul γ)
  exact hcomb.congr (Filter.Eventually.of_forall fun x => by
    dsimp [Pf, Qf, Qφ, Pφ]
    ring)

/-- The kinetic generator has the weighted divergence identity (equation
(ca:eq:kinetic-divergence)). -/
theorem kineticDivergence {d : ℕ} (hd : 1 ≤ d)
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U)
    (f : GKEK.Phase d → ℝ) (hf : ContDiff ℝ ∞ f)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    ∫ x, (GKEK.generator U γ ε (fun z => f z.2) (0, x)) * φ x
      ∂GKEK.gibbs U ε =
    -ε * ∫ x, inner ℝ (GKEK.Mγ γ (gradient f x)) (gradient φ x)
      ∂GKEK.gibbs U ε := by
  classical
  have _hdWitness : 1 ≤ d := hd
  have _hγWitness : 0 < γ := hγ
  have _hU0Witness : ∀ q, 0 ≤ U q := hU0
  have _hConfWitness : QuadraticallyConfined U := hConf
  let ρ : GKEK.Phase d → ℝ := GKEK.gibbsDensity U ε
  let hamPart : Fin d → GKEK.Phase d → ℝ := fun i x =>
    x.p i * kineticQPartial f i x - gradient U x.q i * kineticPPartial f i x
  let ouPart : Fin d → GKEK.Phase d → ℝ := fun i x =>
    ε * kineticPPartial (fun y => kineticPPartial f i y) i x -
      x.p i * kineticPPartial f i x
  let coordTerm : Fin d → GKEK.Phase d → ℝ := fun i x =>
    ρ x * φ x * (hamPart i x + γ * ouPart i x)
  let matrixTerm : Fin d → GKEK.Phase d → ℝ := fun i x =>
    kineticPPartial f i x * kineticQPartial φ i x -
      kineticQPartial f i x * kineticPPartial φ i x +
      γ * kineticPPartial f i x * kineticPPartial φ i x
  have hcoordInt (i : Fin d) : Integrable (coordTerm i) := by
    let hterm : GKEK.Phase d → ℝ := fun x => ρ x * φ x * hamPart i x
    let oterm : GKEK.Phase d → ℝ := fun x => ρ x * φ x * ouPart i x
    have hham : Integrable hterm := by
      simpa [hterm, ρ, hamPart] using
        kineticHamiltonianDensityTerm_integrable U ε hLip f hf φ hφ i
    have hou : Integrable oterm := by
      simpa [oterm, ρ, ouPart] using
        kineticOUDensityTerm_integrable U ε hLip f hf φ hφ i
    have hcombined : Integrable (fun x => hterm x + γ * oterm x) :=
      hham.add (hou.const_mul γ)
    exact hcombined.congr (Filter.Eventually.of_forall fun x => by
      dsimp [coordTerm, hterm, oterm, ρ, hamPart, ouPart]
      ring)
  have hmatrixInt (i : Fin d) : Integrable (fun x => ρ x * matrixTerm i x) := by
    simpa [ρ, matrixTerm] using
      kineticMatrixDensityTerm_integrable U ε γ hLip f hf φ hφ i
  have hcoord (i : Fin d) :
      ∫ x, coordTerm i x ∂volume =
        -ε * ∫ x, ρ x * matrixTerm i x ∂volume := by
    let hamInt : GKEK.Phase d → ℝ := fun x => ρ x * φ x * hamPart i x
    let ouInt : GKEK.Phase d → ℝ := fun x => ρ x * φ x * ouPart i x
    let cross : GKEK.Phase d → ℝ := fun x =>
      kineticQPartial φ i x * kineticPPartial f i x -
        kineticPPartial φ i x * kineticQPartial f i x
    let friction : GKEK.Phase d → ℝ := fun x =>
      kineticPPartial f i x * kineticPPartial φ i x
    have hhamInt : Integrable hamInt := by
      simpa [hamInt, ρ, hamPart] using
        kineticHamiltonianDensityTerm_integrable U ε hLip f hf φ hφ i
    have houInt : Integrable ouInt := by
      simpa [ouInt, ρ, ouPart] using
        kineticOUDensityTerm_integrable U ε hLip f hf φ hφ i
    have hQf : ContDiff ℝ ∞ (kineticQPartial f i) :=
      kineticPartial_contDiff f hf (kineticQDirection i)
    have hPf : ContDiff ℝ ∞ (kineticPPartial f i) :=
      kineticPartial_contDiff f hf (kineticPDirection i)
    have hQφ : GKEK.IsPhaseTest (kineticQPartial φ i) :=
      kineticPartial_isPhaseTest φ hφ (kineticQDirection i)
    have hPφ : GKEK.IsPhaseTest (kineticPPartial φ i) :=
      kineticPartial_isPhaseTest φ hφ (kineticPDirection i)
    have hcrossLeft : GKEK.IsPhaseTest
        (fun x => kineticQPartial φ i x * kineticPPartial f i x) :=
      kineticProductPhaseTest (kineticQPartial φ i) (kineticPPartial f i) hQφ hPf
    have hcrossRight : GKEK.IsPhaseTest
        (fun x => kineticPPartial φ i x * kineticQPartial f i x) :=
      kineticProductPhaseTest (kineticPPartial φ i) (kineticQPartial f i) hPφ hQf
    have hfrictionTest : GKEK.IsPhaseTest
        (fun x => kineticPPartial f i x * kineticPPartial φ i x) :=
      by
        simpa [mul_comm] using kineticProductPhaseTest (kineticPPartial φ i)
          (kineticPPartial f i) hPφ hPf
    have hcross : Integrable (fun x => ρ x * cross x) := by
      have hleft := kineticIntegrableDensityMulTest U ε hLip
        (fun x => kineticQPartial φ i x * kineticPPartial f i x) hcrossLeft
      have hright := kineticIntegrableDensityMulTest U ε hLip
        (fun x => kineticPPartial φ i x * kineticQPartial f i x) hcrossRight
      exact (hleft.sub hright).congr (Filter.Eventually.of_forall fun x => by
        dsimp [cross]
        ring)
    have hfriction : Integrable (fun x => ρ x * friction x) := by
      simpa [friction] using kineticIntegrableDensityMulTest U ε hLip
        (fun x => kineticPPartial f i x * kineticPPartial φ i x) hfrictionTest
    have hfrictionScaled : Integrable (fun x => ρ x * (γ * friction x)) := by
      exact (hfriction.const_mul γ).congr
        (Filter.Eventually.of_forall fun x => by ring)
    have hham := kineticHamiltonianCoordinate U ε hε hLip f hf φ hφ i
    have hou := kineticOUCoordinate U ε hε hLip f hf φ hφ i
    have hRexpand :
        ∫ x, ρ x * matrixTerm i x ∂volume =
          ∫ x, ρ x * cross x ∂volume +
            γ * ∫ x, ρ x * friction x ∂volume := by
      calc
        _ = ∫ x, ρ x * (cross x + γ * friction x) ∂volume := by
          apply integral_congr_ae
          filter_upwards with x
          dsimp [matrixTerm, cross, friction]
          ring
        _ = ∫ x, ρ x * cross x + ρ x * (γ * friction x) ∂volume := by
          apply integral_congr_ae
          filter_upwards with x
          ring
        _ = (∫ x, ρ x * cross x ∂volume) +
            ∫ x, ρ x * (γ * friction x) ∂volume :=
          integral_add hcross hfrictionScaled
        _ = (∫ x, ρ x * cross x ∂volume) +
            γ * ∫ x, ρ x * friction x ∂volume := by
          rw [show (fun x => ρ x * (γ * friction x)) =
              fun x => γ * (ρ x * friction x) by
                funext x
                ring,
            integral_const_mul]
    have hLexpand :
        ∫ x, coordTerm i x ∂volume =
          (∫ x, hamInt x ∂volume) + γ * ∫ x, ouInt x ∂volume := by
      calc
        _ = ∫ x, hamInt x + γ * ouInt x ∂volume := by
          apply integral_congr_ae
          filter_upwards with x
          dsimp [coordTerm, hamInt, ouInt]
          ring
        _ = (∫ x, hamInt x ∂volume) +
            ∫ x, γ * ouInt x ∂volume := integral_add hhamInt (houInt.const_mul γ)
        _ = _ := by rw [integral_const_mul]
    have hham' : ∫ x, hamInt x ∂volume =
        -ε * ∫ x, ρ x * cross x ∂volume := by
      simpa [hamInt, ρ, hamPart, cross, mul_comm, mul_left_comm, mul_assoc] using hham
    have hou' : ∫ x, ouInt x ∂volume =
        -ε * ∫ x, ρ x * friction x ∂volume := by
      simpa [ouInt, ρ, ouPart, friction, mul_comm, mul_left_comm, mul_assoc] using hou
    calc
      _ = (∫ x, hamInt x ∂volume) + γ * ∫ x, ouInt x ∂volume := hLexpand
      _ = (-ε * ∫ x, ρ x * cross x ∂volume) +
          γ * (-ε * ∫ x, ρ x * friction x ∂volume) := by rw [hham', hou']
      _ = -ε * ((∫ x, ρ x * cross x ∂volume) +
          γ * ∫ x, ρ x * friction x ∂volume) := by ring
      _ = -ε * ∫ x, ρ x * matrixTerm i x ∂volume := by rw [hRexpand]
  have hdensity :
      ∫ x, ρ x *
        (GKEK.generator U γ ε (fun z => f z.2) (0, x) * φ x) ∂volume =
      -ε * ∫ x, ρ x *
        inner ℝ (GKEK.Mγ γ (gradient f x)) (gradient φ x) ∂volume := by
    have hgenPoint (x : GKEK.Phase d) :
        ρ x * (GKEK.generator U γ ε (fun z => f z.2) (0, x) * φ x) =
          ∑ i : Fin d, coordTerm i x := by
      rw [kineticGenerator_eq_coordinate_sum U γ ε f hf x]
      calc
        _ = (ρ x * φ x) *
            ∑ i : Fin d, (hamPart i x + γ * ouPart i x) := by
          dsimp [ρ, hamPart, ouPart]
          ring
        _ = ∑ i : Fin d, (ρ x * φ x) *
            (hamPart i x + γ * ouPart i x) := Finset.mul_sum _ _ _
        _ = _ := by simp [coordTerm]
    have hmatrixPoint (x : GKEK.Phase d) :
        ρ x * inner ℝ (GKEK.Mγ γ (gradient f x)) (gradient φ x) =
          ∑ i : Fin d, ρ x * matrixTerm i x := by
      rw [kineticMInner_eq_coordinate_sum γ f φ hf hφ.1 x]
      rw [Finset.mul_sum]
    have hsumL :
        ∫ x, ρ x *
          (GKEK.generator U γ ε (fun z => f z.2) (0, x) * φ x) ∂volume =
          ∑ i : Fin d, ∫ x, coordTerm i x ∂volume := by
      calc
        _ = ∫ x, ∑ i : Fin d, coordTerm i x ∂volume := by
          apply integral_congr_ae
          filter_upwards with x
          exact hgenPoint x
        _ = _ := by
          simpa using (integral_finsetSum (Finset.univ : Finset (Fin d))
            (fun i hi => hcoordInt i))
    have hsumR :
        ∫ x, ρ x * inner ℝ (GKEK.Mγ γ (gradient f x)) (gradient φ x) ∂volume =
          ∑ i : Fin d, ∫ x, ρ x * matrixTerm i x ∂volume := by
      calc
        _ = ∫ x, ∑ i : Fin d, ρ x * matrixTerm i x ∂volume := by
          apply integral_congr_ae
          filter_upwards with x
          exact hmatrixPoint x
        _ = _ := by
          simpa using (integral_finsetSum (Finset.univ : Finset (Fin d))
            (fun i hi => hmatrixInt i))
    calc
      _ = ∑ i : Fin d, ∫ x, coordTerm i x ∂volume := hsumL
      _ = ∑ i : Fin d, (-ε * ∫ x, ρ x * matrixTerm i x ∂volume) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hcoord i
      _ = -ε * ∑ i : Fin d, ∫ x, ρ x * matrixTerm i x ∂volume := by
        rw [← Finset.mul_sum]
      _ = -ε * ∫ x, ρ x *
          inner ℝ (GKEK.Mγ γ (gradient f x)) (gradient φ x) ∂volume := by
        rw [hsumR]
  calc
    _ = ∫ x, ρ x *
        ((GKEK.generator U γ ε (fun z => f z.2) (0, x)) * φ x) ∂volume :=
      kineticIntegral_gibbs_eq_density U ε hLip _
    _ = -ε * ∫ x, ρ x *
        inner ℝ (GKEK.Mγ γ (gradient f x)) (gradient φ x) ∂volume := hdensity
    _ = -ε * ∫ x, inner ℝ (GKEK.Mγ γ (gradient f x)) (gradient φ x)
        ∂GKEK.gibbs U ε := by
      rw [← kineticIntegral_gibbs_eq_density U ε hLip]

end GKEK.Internal.Cauchy

end



