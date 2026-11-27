/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

/-!
# Weak Gibbs derivatives and Hamiltonian transport cancellation
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Laplacian ContDiff

namespace GKEK.Internal.Cauchy

private instance instCauchyWeightIdentitiesPhaseLpTwoFact :
    Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem phaseQ_lipschitz {d : ℕ} :
    LipschitzWith 1 (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change ‖(WithLp.ofLp x).1 - (WithLp.ofLp y).1‖ ≤ 1 * ‖x - y‖
  rw [one_mul, ← WithLp.ofLp_sub (p := (2 : ℝ≥0∞))]
  exact WithLp.norm_fst_le (p := (2 : ℝ≥0∞)) (α := GKEK.Pos d)
    (β := GKEK.Pos d) (x - y)

private theorem phaseP_lipschitz {d : ℕ} :
    LipschitzWith 1 (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change ‖(WithLp.ofLp x).2 - (WithLp.ofLp y).2‖ ≤ 1 * ‖x - y‖
  rw [one_mul, ← WithLp.ofLp_sub (p := (2 : ℝ≥0∞))]
  exact WithLp.norm_snd_le (p := (2 : ℝ≥0∞)) (α := GKEK.Pos d)
    (β := GKEK.Pos d) (x - y)

private def phaseQRestrict {d : ℕ} (D : Set (GKEK.Phase d)) :
    D → GKEK.projQ D := fun x => ⟨x.1.q, ⟨x.1, x.2, rfl⟩⟩

private theorem phaseQRestrict_lipschitz {d : ℕ} (D : Set (GKEK.Phase d)) :
    LipschitzWith 1 (phaseQRestrict D) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist x.1.q y.1.q ≤ 1 * dist x y
  calc
    dist x.1.q y.1.q ≤ (1 : ℝ) * dist x.1 y.1 :=
      (phaseQ_lipschitz (d := d)).dist_le_mul x.1 y.1
    _ = 1 * dist x y := by rfl

private theorem phasePotentialLocallyLipschitzOn {d : ℕ}
    (U : GKEK.Pos d → ℝ) (D : Set (GKEK.Phase d))
    (hU : LocallyLipschitzOn (GKEK.projQ D) U) :
    LocallyLipschitzOn D (fun x => U x.q) := by
  rw [locallyLipschitzOn_iff_restrict]
  change LocallyLipschitz (fun x : D => U (phaseQRestrict D x))
  exact hU.restrict.comp (phaseQRestrict_lipschitz (d := d) D).locallyLipschitz

private theorem phasePKineticLocallyLipschitz {d : ℕ} :
    LocallyLipschitz (fun x : GKEK.Phase d => ‖x.p‖ ^ 2) := by
  have hp : LipschitzWith 1 (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
    phaseP_lipschitz
  have hn : LipschitzWith 1 (fun x : GKEK.Pos d => ‖x‖) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change |‖x‖ - ‖y‖| ≤ 1 * ‖x - y‖
    rw [one_mul]
    exact abs_norm_sub_norm_le x y
  have hsquare : ContDiff ℝ 1 (fun r : ℝ => r ^ 2) := by fun_prop
  exact hsquare.locallyLipschitz.comp (hn.locallyLipschitz.comp hp.locallyLipschitz)

private theorem phaseHamLocallyLipschitzOn {d : ℕ}
    (U : GKEK.Pos d → ℝ) (D : Set (GKEK.Phase d))
    (hU : LocallyLipschitzOn (GKEK.projQ D) U) :
    LocallyLipschitzOn D (GKEK.ham U) := by
  rw [locallyLipschitzOn_iff_restrict]
  have hUq : LocallyLipschitz (fun x : D => U x.1.q) :=
    (phasePotentialLocallyLipschitzOn U D hU).restrict
  have hp2 : LocallyLipschitz (fun x : D => ‖x.1.p‖ ^ 2) :=
    (phasePKineticLocallyLipschitz (d := d)).locallyLipschitzOn.restrict
  have hcombine : ContDiff ℝ 1 (fun z : ℝ × ℝ => z.1 + z.2 / 2) := by fun_prop
  have h := hcombine.locallyLipschitz.comp (hUq.prodMk hp2)
  convert h using 1
  ext x
  simp [GKEK.ham]

private theorem gibbsDensityLocallyLipschitzOn {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (D : Set (GKEK.Phase d))
    (hU : LocallyLipschitzOn (GKEK.projQ D) U) :
    LocallyLipschitzOn D (GKEK.gibbsDensity U ε) := by
  rw [locallyLipschitzOn_iff_restrict]
  have hExp : ContDiff ℝ 1 (Real.exp : ℝ → ℝ) := by fun_prop
  have hDiv : ContDiff ℝ 1 (fun x : ℝ => -x / ε) := by fun_prop
  have hOuter : LocallyLipschitz (fun x : ℝ => Real.exp (-x / ε)) :=
    (hExp.comp hDiv).locallyLipschitz
  change LocallyLipschitz (fun x : D => Real.exp (-GKEK.ham U x.1 / ε))
  exact hOuter.comp (phaseHamLocallyLipschitzOn U D hU).restrict

private def phaseQDirection {d : ℕ} (i : Fin d) : GKEK.Phase d :=
  GKEK.Phase.mk (EuclideanSpace.single i 1) 0

private def phasePDirection {d : ℕ} (i : Fin d) : GKEK.Phase d :=
  GKEK.Phase.mk 0 (EuclideanSpace.single i 1)

private theorem phaseQSliceContDiff {d : ℕ} (ψ : GKEK.Phase d → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (p : GKEK.Pos d) :
    ContDiff ℝ ∞ (fun q : GKEK.Pos d => ψ (GKEK.Phase.mk q p)) := by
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
  simpa [Function.comp_def, A, f] using hψ.comp hA

private theorem phaseQEmbeddingContDiff {d : ℕ} (p : GKEK.Pos d) :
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

private theorem gibbsDensity_differentiableAt_implies_potential {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : ε ≠ 0) (x : GKEK.Phase d)
    (hρ : DifferentiableAt ℝ (GKEK.gibbsDensity U ε) x) :
    DifferentiableAt ℝ U x.q := by
  have hmk : GKEK.Phase.mk x.q x.p = x := by
    apply WithLp.ofLp_injective (p := (2 : ℝ≥0∞))
    rfl
  have hembed : DifferentiableAt ℝ (fun q : GKEK.Pos d => GKEK.Phase.mk q x.p) x.q :=
    (phaseQEmbeddingContDiff x.p).differentiable (by norm_num) |>.differentiableAt
  have hslice : DifferentiableAt ℝ
      (fun q : GKEK.Pos d => GKEK.gibbsDensity U ε (GKEK.Phase.mk q x.p)) x.q := by
    simpa [Function.comp_def, hmk] using hρ.comp x.q hembed
  have hlog : DifferentiableAt ℝ
      (fun q : GKEK.Pos d => Real.log (GKEK.gibbsDensity U ε
        (GKEK.Phase.mk q x.p))) x.q :=
    hslice.log (by
      simp [GKEK.gibbsDensity, Real.exp_ne_zero])
  have hformula : U = fun q : GKEK.Pos d =>
      -ε * Real.log (GKEK.gibbsDensity U ε (GKEK.Phase.mk q x.p)) -
        ‖x.p‖ ^ 2 / 2 := by
    funext q
    simp [GKEK.gibbsDensity, GKEK.ham, GKEK.Phase.mk, GKEK.Phase.q,
      GKEK.Phase.p, Real.log_exp]
    field_simp [hε]
    ring
  have hR : DifferentiableAt ℝ
      (fun q : GKEK.Pos d =>
        -ε * Real.log (GKEK.gibbsDensity U ε (GKEK.Phase.mk q x.p)) -
          ‖x.p‖ ^ 2 / 2) x.q :=
    (hlog.const_mul (-ε)).sub_const (‖x.p‖ ^ 2 / 2)
  exact hR.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hformula)

private theorem phaseQLineCoord {d : ℕ} (i : Fin d) (x : GKEK.Phase d) (t : ℝ) :
    GKEK.Phase.mk (x.q + t • EuclideanSpace.single i 1) x.p =
      x + t • phaseQDirection i := by
  apply WithLp.ofLp_injective (p := (2 : ℝ≥0∞))
  apply Prod.ext <;>
    simp [phaseQDirection, GKEK.Phase.mk, GKEK.Phase.q,
      GKEK.Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul]

private theorem phasePLineCoord {d : ℕ} (i : Fin d) (x : GKEK.Phase d) (t : ℝ) :
    GKEK.Phase.mk x.q (x.p + t • EuclideanSpace.single i 1) =
      x + t • phasePDirection i := by
  apply WithLp.ofLp_injective (p := (2 : ℝ≥0∞))
  apply Prod.ext <;>
    simp [phasePDirection, GKEK.Phase.mk, GKEK.Phase.q,
      GKEK.Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul]

private theorem gibbsDensity_lineDeriv_q {d : ℕ} (U : GKEK.Pos d → ℝ)
    (ε : ℝ) (hε : ε ≠ 0) (i : Fin d) (x : GKEK.Phase d)
    (hU : DifferentiableAt ℝ U x.q) :
    lineDeriv ℝ (GKEK.gibbsDensity U ε) x (phaseQDirection i) =
      -GKEK.gibbsDensity U ε x * gradient U x.q i / ε := by
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  have hqPath : HasDerivAt (fun t : ℝ => x.q + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.q
  have hUPath : HasDerivAt (fun t : ℝ => U (x.q + t • e))
      (fderiv ℝ U x.q e) 0 := by
    have hU0 : HasFDerivAt U (fderiv ℝ U x.q) (x.q + (0 : ℝ) • e) := by
      simpa using hU.hasFDerivAt
    simpa [Function.comp_def] using hU0.comp_hasDerivAt 0 hqPath
  have hhamFun : (fun t : ℝ => GKEK.ham U (x + t • phaseQDirection i)) =
      (fun t => U (x.q + t • e) + ‖x.p‖ ^ 2 / 2) := by
    funext t
    rw [← phaseQLineCoord i x t]
    simp [GKEK.ham, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk, e]
  have hham : HasDerivAt (fun t : ℝ => GKEK.ham U (x + t • phaseQDirection i))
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
      (fun t : ℝ => GKEK.gibbsDensity U ε (x + t • phaseQDirection i))
      (GKEK.gibbsDensity U ε x * (-1 / ε) * fderiv ℝ U x.q e) 0 := by
    have hOuter0 : HasDerivAt (fun r : ℝ => Real.exp (-r / ε))
        (Real.exp (-GKEK.ham U x / ε) * (-1 / ε))
        (GKEK.ham U (x + (0 : ℝ) • phaseQDirection i)) := by
      simpa using hOuter
    have h := hOuter0.comp 0 hham
    simpa [GKEK.gibbsDensity, Function.comp_def] using h
  have hgrad : fderiv ℝ U x.q e = gradient U x.q i := by
    calc
      fderiv ℝ U x.q e = inner ℝ (gradient U x.q) e := inner_gradient_left.symm
      _ = gradient U x.q i := by
        rw [show e = EuclideanSpace.single i 1 from rfl]
        rw [EuclideanSpace.inner_single_right]
        simp
  have hline : HasLineDerivAt ℝ (GKEK.gibbsDensity U ε)
      (GKEK.gibbsDensity U ε x * (-1 / ε) * fderiv ℝ U x.q e) x
      (phaseQDirection i) := by
    change HasDerivAt (fun t : ℝ => GKEK.gibbsDensity U ε
      (x + t • phaseQDirection i)) _ 0
    exact hDensityLine
  rw [hline.lineDeriv, hgrad]
  field_simp [hε]

private theorem gibbsDensity_lineDeriv_p {d : ℕ} (U : GKEK.Pos d → ℝ)
    (ε : ℝ) (hε : ε ≠ 0) (i : Fin d) (x : GKEK.Phase d) :
    lineDeriv ℝ (GKEK.gibbsDensity U ε) x (phasePDirection i) =
      -GKEK.gibbsDensity U ε x * x.p i / ε := by
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  have hpPath : HasDerivAt (fun t : ℝ => x.p + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.p
  have hkin : HasDerivAt (fun t : ℝ => ‖x.p + t • e‖ ^ 2 / 2)
      (inner ℝ x.p e) 0 := by
    have h := hpPath.norm_sq.div_const (2 : ℝ)
    simpa [e, EuclideanSpace.inner_single_right] using h
  have hhamFun : (fun t : ℝ => GKEK.ham U (x + t • phasePDirection i)) =
      (fun t => U x.q + ‖x.p + t • e‖ ^ 2 / 2) := by
    funext t
    rw [← phasePLineCoord i x t]
    simp [GKEK.ham, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk, e]
  have hham : HasDerivAt (fun t : ℝ => GKEK.ham U (x + t • phasePDirection i))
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
      (fun t : ℝ => GKEK.gibbsDensity U ε (x + t • phasePDirection i))
      (GKEK.gibbsDensity U ε x * (-1 / ε) * inner ℝ x.p e) 0 := by
    have hOuter0 : HasDerivAt (fun r : ℝ => Real.exp (-r / ε))
        (Real.exp (-GKEK.ham U x / ε) * (-1 / ε))
        (GKEK.ham U (x + (0 : ℝ) • phasePDirection i)) := by
      simpa using hOuter
    have h := hOuter0.comp 0 hham
    simpa [GKEK.gibbsDensity, Function.comp_def] using h
  have hcoord : inner ℝ x.p e = x.p i := by
    simp [e, EuclideanSpace.inner_single_right]
  have hline : HasLineDerivAt ℝ (GKEK.gibbsDensity U ε)
      (GKEK.gibbsDensity U ε x * (-1 / ε) * inner ℝ x.p e) x
      (phasePDirection i) := by
    change HasDerivAt (fun t : ℝ => GKEK.gibbsDensity U ε
      (x + t • phasePDirection i)) _ 0
    exact hDensityLine
  rw [hline.lineDeriv, hcoord]
  field_simp [hε]

private theorem phaseTest_eq_zero_of_notMem_tsupport {d : ℕ}
    {ψ : GKEK.Phase d → ℝ} {x : GKEK.Phase d}
    (hx : x ∉ tsupport ψ) : ψ x = 0 := by
  have hxSup : x ∉ Function.support ψ := fun h => hx (subset_tsupport ψ h)
  have hnot : ¬ ψ x ≠ 0 := by simpa [Function.mem_support] using hxSup
  exact not_ne_iff.mp hnot

private theorem phaseTest_lineDeriv_eq_zero_of_notMem_tsupport {d : ℕ}
    {ψ : GKEK.Phase d → ℝ} {x : GKEK.Phase d}
    (hx : x ∉ tsupport ψ) (v : GKEK.Phase d) :
    lineDeriv ℝ ψ x v = 0 := by
  have hψzero : ψ =ᶠ[𝓝 x] fun _ : GKEK.Phase d => 0 := by
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hx] with y hy
    exact phaseTest_eq_zero_of_notMem_tsupport hy
  have hderiv : HasFDerivAt ψ 0 x :=
    (hasFDerivAt_const (𝕜 := ℝ) (E := GKEK.Phase d) (F := ℝ)
      (0 : ℝ) x).congr_of_eventuallyEq hψzero
  rw [(hderiv.hasLineDerivAt v).lineDeriv]
  simp

private theorem phaseTest_lineDeriv_neg {d : ℕ} (ψ : GKEK.Phase d → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (x v : GKEK.Phase d) :
    lineDeriv ℝ ψ x (-v) = -lineDeriv ℝ ψ x v := by
  have hdiff : DifferentiableAt ℝ ψ x :=
    (hψ.differentiable (by norm_num)).differentiableAt
  rw [(hdiff.hasFDerivAt.hasLineDerivAt (-v)).lineDeriv,
    (hdiff.hasFDerivAt.hasLineDerivAt v).lineDeriv]
  simp

private theorem gradP_eq_phaseMomentumPartial {d : ℕ}
    (ψ : GKEK.Phase d → ℝ) (i : Fin d) (x : GKEK.Phase d) :
    GKEK.gradP (fun z => ψ z.2) (0, x) i =
      GKEK.phaseMomentumPartial ψ i x := by
  change (gradient (fun p : GKEK.Pos d => ψ (GKEK.Phase.mk x.q p)) x.p) i = _
  rw [GKEK.phaseMomentumPartial]
  calc
    (gradient (fun p : GKEK.Pos d => ψ (GKEK.Phase.mk x.q p)) x.p) i =
        inner ℝ (gradient (fun p : GKEK.Pos d => ψ (GKEK.Phase.mk x.q p)) x.p)
          (EuclideanSpace.single i 1) := by
            rw [EuclideanSpace.inner_single_right]
            simp
    _ = fderiv ℝ (fun p : GKEK.Pos d => ψ (GKEK.Phase.mk x.q p)) x.p
          (EuclideanSpace.single i 1) := inner_gradient_left

private theorem integral_restrict_eq_of_eq_zero_off {α β : Type*}
    [MeasurableSpace α] [NormedAddCommGroup β] [NormedSpace ℝ β]
    {μ : Measure α} {D : Set α} (hD : MeasurableSet D) (f : α → β)
    (hzero : ∀ x, x ∉ D → f x = 0) :
    ∫ x in D, f x ∂μ = ∫ x, f x ∂μ := by
  rw [← integral_indicator hD]
  congr 1
  funext x
  by_cases hx : x ∈ D
  · simp [hx]
  · simp [hx, hzero x hx]

private theorem gradQ_eq_lineDerivEarly {d : ℕ} (ψ : GKEK.Phase d → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (i : Fin d) (x : GKEK.Phase d) :
    GKEK.gradQ (fun z => ψ z.2) (0, x) i =
      lineDeriv ℝ ψ x (phaseQDirection i) := by
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  let qslice : GKEK.Pos d → ℝ := fun q => ψ (GKEK.Phase.mk q x.p)
  have hq : ContDiff ℝ ∞ qslice := phaseQSliceContDiff ψ hψ x.p
  have hqd : DifferentiableAt ℝ qslice x.q :=
    (hq.differentiable (by norm_num)).differentiableAt
  have hphase : DifferentiableAt ℝ ψ x :=
    (hψ.differentiable (by norm_num)).differentiableAt
  have hcoord : HasDerivAt (fun t : ℝ => qslice (x.q + t • e))
      (fderiv ℝ qslice x.q e) 0 := by
    have hline : HasDerivAt (fun t : ℝ => x.q + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.q
    have hqd0 : HasFDerivAt qslice (fderiv ℝ qslice x.q)
        (x.q + (0 : ℝ) • e) := by simpa using hqd.hasFDerivAt
    simpa [Function.comp_def] using hqd0.comp_hasDerivAt 0 hline
  have hphaseLine : HasDerivAt (fun t : ℝ => ψ (x + t • phaseQDirection i))
      (fderiv ℝ ψ x (phaseQDirection i)) 0 := by
    exact hphase.hasFDerivAt.hasLineDerivAt (phaseQDirection i)
  have hphaseCoord (t : ℝ) :
      GKEK.Phase.mk (x.q + t • e) x.p = x + t • phaseQDirection i := by
    apply WithLp.ofLp_injective (p := (2 : ℝ≥0∞))
    apply Prod.ext <;>
      simp [phaseQDirection, GKEK.Phase.mk, GKEK.Phase.q,
        GKEK.Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hfun : (fun t : ℝ => qslice (x.q + t • e)) =
      (fun t => ψ (x + t • phaseQDirection i)) := by
    funext t
    change ψ (GKEK.Phase.mk (x.q + t • e) x.p) = _
    rw [hphaseCoord t]
  have hderiv : fderiv ℝ qslice x.q e =
      fderiv ℝ ψ x (phaseQDirection i) := by
    exact (hcoord.congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq hfun.symm)).unique hphaseLine
  change (gradient qslice x.q) i = _
  calc
    (gradient qslice x.q) i =
        inner ℝ (gradient qslice x.q) (EuclideanSpace.single i 1) := by
          rw [EuclideanSpace.inner_single_right]
          simp
    _ = fderiv ℝ qslice x.q (EuclideanSpace.single i 1) := inner_gradient_left
    _ = lineDeriv ℝ ψ x (phaseQDirection i) := by
      rw [hderiv]
      exact (hphase.hasFDerivAt.hasLineDerivAt (phaseQDirection i)).lineDeriv.symm

-- This compact-support reduction combines phase-space Rademacher with the local derivative chain.
set_option maxHeartbeats 400000 in
-- Rademacher, support thickening, and the restricted integral conversion need this cap.
private theorem gibbsDensity_weighted_q_integral {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (GKEK.projQ D) U)
    (i : Fin d) (ψ : GKEK.Phase d → ℝ) (hψ : GKEK.IsPhaseTest ψ)
    (hψD : tsupport ψ ⊆ D) :
    ∫ x in D, GKEK.gibbsDensity U ε x *
      GKEK.gradQ (fun z => ψ z.2) (0, x) i ∂volume =
    ∫ x in D, ψ x * GKEK.gibbsDensity U ε x *
      (gradient U x.q i / ε) ∂volume := by
  classical
  have hScompact : IsCompact (tsupport ψ) := hψ.2
  obtain ⟨δ, hδ, hKsub⟩ := hScompact.exists_cthickening_subset_open hD hψD
  let K : Set (GKEK.Phase d) := Metric.cthickening δ (tsupport ψ)
  have hKcompact : IsCompact K := by
    exact hScompact.cthickening
  have hSinter : tsupport ψ ⊆ interior K := by
    intro x hx
    apply Metric.thickening_subset_interior_cthickening
    exact Metric.mem_thickening_iff.mpr ⟨x, hx, by simpa using hδ⟩
  have hρloc : LocallyLipschitzOn D (GKEK.gibbsDensity U ε) :=
    gibbsDensityLocallyLipschitzOn U ε D hUloc
  have hρK : LocallyLipschitzOn K (GKEK.gibbsDensity U ε) :=
    hρloc.mono hKsub
  obtain ⟨_, hρon⟩ :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hKcompact hρK
  obtain ⟨ρext, hρlip, hρeq⟩ := hρon.extend_real
  obtain ⟨_, hψlip⟩ :=
    ContDiff.lipschitzWith_of_hasCompactSupport hψ.2 hψ.1 (by norm_num)
  let v := phaseQDirection i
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
      have hUdiff := gibbsDensity_differentiableAt_implies_potential U ε hε.ne' x hρdiff
      have hρline := gibbsDensity_lineDeriv_q U ε hε.ne' i x hUdiff
      have hρextLine : lineDeriv ℝ ρext x v =
          -GKEK.gibbsDensity U ε x * gradient U x.q i / ε := by
        calc
          lineDeriv ℝ ρext x v = lineDeriv ℝ (GKEK.gibbsDensity U ε) x v :=
            hρeqLocal.lineDeriv_eq.symm
          _ = -GKEK.gibbsDensity U ε x * gradient U x.q i / ε := hρline
      rw [hρextLine]
    · simp [phaseTest_eq_zero_of_notMem_tsupport hxS]
  have hRightAE : ∀ᵐ x ∂volume,
      lineDeriv ℝ ψ x (-v) * ρext x =
        -GKEK.gradQ (fun z => ψ z.2) (0, x) i * GKEK.gibbsDensity U ε x := by
    filter_upwards with x
    by_cases hxS : x ∈ tsupport ψ
    · have hxK : x ∈ K := interior_subset (hSinter hxS)
      rw [← hρeq hxK, phaseTest_lineDeriv_neg ψ hψ.1 x v,
        ← gradQ_eq_lineDerivEarly ψ hψ.1 i x]
    · have hline0 := phaseTest_lineDeriv_eq_zero_of_notMem_tsupport hxS (-v)
      have hgrad0 : GKEK.gradQ (fun z => ψ z.2) (0, x) i = 0 := by
        rw [gradQ_eq_lineDerivEarly ψ hψ.1 i x]
        exact phaseTest_lineDeriv_eq_zero_of_notMem_tsupport hxS v
      simp [hline0, hgrad0]
  have hLeft := integral_congr_ae hLeftAE
  have hRight := integral_congr_ae hRightAE
  have hGlobal :
      ∫ x, GKEK.gibbsDensity U ε x * GKEK.gradQ (fun z => ψ z.2) (0, x) i ∂volume =
        ∫ x, ψ x * GKEK.gibbsDensity U ε x * (gradient U x.q i / ε) ∂volume := by
    have h := hLeft.symm.trans (hIBP.trans hRight)
    have hneg := congrArg (fun r : ℝ => -r) h
    simpa [integral_neg, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm,
      mul_neg, neg_mul] using hneg.symm
  have hgrad0 : ∀ x ∉ D, GKEK.gradQ (fun z => ψ z.2) (0, x) i = 0 := by
    intro x hx
    have hxS : x ∉ tsupport ψ := fun h => hx (hψD h)
    rw [gradQ_eq_lineDerivEarly ψ hψ.1 i x]
    exact phaseTest_lineDeriv_eq_zero_of_notMem_tsupport hxS v
  have hψ0 : ∀ x ∉ D, ψ x = 0 := by
    intro x hx
    exact phaseTest_eq_zero_of_notMem_tsupport (fun h => hx (hψD h))
  calc
    ∫ x in D, GKEK.gibbsDensity U ε x *
        GKEK.gradQ (fun z => ψ z.2) (0, x) i ∂volume
      = ∫ x, GKEK.gibbsDensity U ε x *
          GKEK.gradQ (fun z => ψ z.2) (0, x) i ∂volume :=
        integral_restrict_eq_of_eq_zero_off hD.measurableSet _ (fun x hx => by simp [hgrad0 x hx])
    _ = ∫ x, ψ x * GKEK.gibbsDensity U ε x *
          (gradient U x.q i / ε) ∂volume := hGlobal
    _ = ∫ x in D, ψ x * GKEK.gibbsDensity U ε x *
          (gradient U x.q i / ε) ∂volume :=
        (integral_restrict_eq_of_eq_zero_off hD.measurableSet _
          (fun x hx => by simp [hψ0 x hx])).symm

private theorem phasePSliceContDiffEarly {d : ℕ} (ψ : GKEK.Phase d → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (q : GKEK.Pos d) :
    ContDiff ℝ ∞ (fun p : GKEK.Pos d => ψ (GKEK.Phase.mk q p)) := by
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
  simpa [Function.comp_def, A, f] using hψ.comp hA

private theorem phaseMomentumPartial_eq_lineDerivEarly {d : ℕ}
    (ψ : GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (i : Fin d) (x : GKEK.Phase d) :
    GKEK.phaseMomentumPartial ψ i x =
      lineDeriv ℝ ψ x (phasePDirection i) := by
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  let pslice : GKEK.Pos d → ℝ := fun p => ψ (GKEK.Phase.mk x.q p)
  have hp : ContDiff ℝ ∞ pslice := phasePSliceContDiffEarly ψ hψ x.q
  have hpd : DifferentiableAt ℝ pslice x.p :=
    (hp.differentiable (by norm_num)).differentiableAt
  have hphase : DifferentiableAt ℝ ψ x :=
    (hψ.differentiable (by norm_num)).differentiableAt
  have hcoord : HasDerivAt (fun t : ℝ => pslice (x.p + t • e))
      (fderiv ℝ pslice x.p e) 0 := by
    have hline : HasDerivAt (fun t : ℝ => x.p + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.p
    have hpd0 : HasFDerivAt pslice (fderiv ℝ pslice x.p)
        (x.p + (0 : ℝ) • e) := by simpa using hpd.hasFDerivAt
    simpa [Function.comp_def] using hpd0.comp_hasDerivAt 0 hline
  have hphaseLine : HasDerivAt (fun t : ℝ => ψ (x + t • phasePDirection i))
      (fderiv ℝ ψ x (phasePDirection i)) 0 := by
    exact hphase.hasFDerivAt.hasLineDerivAt (phasePDirection i)
  have hphaseCoord (t : ℝ) :
      GKEK.Phase.mk x.q (x.p + t • e) = x + t • phasePDirection i := by
    apply WithLp.ofLp_injective (p := (2 : ℝ≥0∞))
    apply Prod.ext <;>
      simp [phasePDirection, GKEK.Phase.mk, GKEK.Phase.q,
        GKEK.Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hfun : (fun t : ℝ => pslice (x.p + t • e)) =
      (fun t => ψ (x + t • phasePDirection i)) := by
    funext t
    change ψ (GKEK.Phase.mk x.q (x.p + t • e)) = _
    rw [hphaseCoord t]
  have hderiv : fderiv ℝ pslice x.p e =
      fderiv ℝ ψ x (phasePDirection i) := by
    exact (hcoord.congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq hfun.symm)).unique hphaseLine
  change fderiv ℝ pslice x.p e = _
  rw [hderiv]
  exact (hphase.hasFDerivAt.hasLineDerivAt (phasePDirection i)).lineDeriv.symm

-- The same compact-support reduction for momentum uses only the explicit Gaussian derivative.
set_option maxHeartbeats 400000 in
-- Support thickening and the Gaussian-weighted integral conversion need this cap.
private theorem gibbsDensity_weighted_p_integral {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (GKEK.projQ D) U)
    (i : Fin d) (ψ : GKEK.Phase d → ℝ) (hψ : GKEK.IsPhaseTest ψ)
    (hψD : tsupport ψ ⊆ D) :
    ∫ x in D, GKEK.gibbsDensity U ε x * GKEK.phaseMomentumPartial ψ i x ∂volume =
    ∫ x in D, ψ x * GKEK.gibbsDensity U ε x * x.p i / ε ∂volume := by
  classical
  have hScompact : IsCompact (tsupport ψ) := hψ.2
  obtain ⟨δ, hδ, hKsub⟩ := hScompact.exists_cthickening_subset_open hD hψD
  let K : Set (GKEK.Phase d) := Metric.cthickening δ (tsupport ψ)
  have hKcompact : IsCompact K := hScompact.cthickening
  have hSinter : tsupport ψ ⊆ interior K := by
    intro x hx
    apply Metric.thickening_subset_interior_cthickening
    exact Metric.mem_thickening_iff.mpr ⟨x, hx, by simpa using hδ⟩
  have hρloc : LocallyLipschitzOn D (GKEK.gibbsDensity U ε) :=
    gibbsDensityLocallyLipschitzOn U ε D hUloc
  have hρK : LocallyLipschitzOn K (GKEK.gibbsDensity U ε) := hρloc.mono hKsub
  obtain ⟨_, hρon⟩ :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hKcompact hρK
  obtain ⟨ρext, hρlip, hρeq⟩ := hρon.extend_real
  obtain ⟨_, hψlip⟩ :=
    ContDiff.lipschitzWith_of_hasCompactSupport hψ.2 hψ.1 (by norm_num)
  let v := phasePDirection i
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
      have hρline : lineDeriv ℝ ρext x v =
          -GKEK.gibbsDensity U ε x * x.p i / ε := by
        calc
          lineDeriv ℝ ρext x v = lineDeriv ℝ (GKEK.gibbsDensity U ε) x v :=
            hρeqLocal.lineDeriv_eq.symm
          _ = -GKEK.gibbsDensity U ε x * x.p i / ε :=
            gibbsDensity_lineDeriv_p U ε hε.ne' i x
      rw [hρline]
    · simp [phaseTest_eq_zero_of_notMem_tsupport hxS]
  have hRightAE : ∀ᵐ x ∂volume,
      lineDeriv ℝ ψ x (-v) * ρext x =
        -GKEK.phaseMomentumPartial ψ i x * GKEK.gibbsDensity U ε x := by
    filter_upwards with x
    by_cases hxS : x ∈ tsupport ψ
    · have hxK : x ∈ K := interior_subset (hSinter hxS)
      rw [← hρeq hxK, phaseTest_lineDeriv_neg ψ hψ.1 x v,
        ← phaseMomentumPartial_eq_lineDerivEarly ψ hψ.1 i x]
    · have hline0 := phaseTest_lineDeriv_eq_zero_of_notMem_tsupport hxS (-v)
      have hpzero : GKEK.phaseMomentumPartial ψ i x = 0 := by
        rw [phaseMomentumPartial_eq_lineDerivEarly ψ hψ.1 i x]
        exact phaseTest_lineDeriv_eq_zero_of_notMem_tsupport hxS v
      simp [hline0, hpzero]
  have hLeft := integral_congr_ae hLeftAE
  have hRight := integral_congr_ae hRightAE
  have hGlobal :
      ∫ x, GKEK.gibbsDensity U ε x * GKEK.phaseMomentumPartial ψ i x ∂volume =
        ∫ x, ψ x * GKEK.gibbsDensity U ε x * x.p i / ε ∂volume := by
    have h := hLeft.symm.trans (hIBP.trans hRight)
    have hneg := congrArg (fun r : ℝ => -r) h
    simpa [integral_neg, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm,
      mul_neg, neg_mul] using hneg.symm
  have hpzero : ∀ x ∉ D, GKEK.phaseMomentumPartial ψ i x = 0 := by
    intro x hx
    have hxS : x ∉ tsupport ψ := fun h => hx (hψD h)
    rw [phaseMomentumPartial_eq_lineDerivEarly ψ hψ.1 i x]
    exact phaseTest_lineDeriv_eq_zero_of_notMem_tsupport hxS v
  have hψ0 : ∀ x ∉ D, ψ x = 0 := by
    intro x hx
    exact phaseTest_eq_zero_of_notMem_tsupport (fun h => hx (hψD h))
  calc
    ∫ x in D, GKEK.gibbsDensity U ε x * GKEK.phaseMomentumPartial ψ i x ∂volume
      = ∫ x, GKEK.gibbsDensity U ε x * GKEK.phaseMomentumPartial ψ i x ∂volume :=
        integral_restrict_eq_of_eq_zero_off hD.measurableSet _
          (fun x hx => by simp [hpzero x hx])
    _ = ∫ x, ψ x * GKEK.gibbsDensity U ε x * x.p i / ε ∂volume := hGlobal
    _ = ∫ x in D, ψ x * GKEK.gibbsDensity U ε x * x.p i / ε ∂volume :=
        (integral_restrict_eq_of_eq_zero_off hD.measurableSet _
          (fun x hx => by simp [hψ0 x hx])).symm

set_option maxHeartbeats 400000 in
-- The product-topology open-map proof expands the phase-space homeomorphism.
private theorem phaseQ_isOpenMap {d : ℕ} :
    IsOpenMap (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
  have hqeq : (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) =
      Prod.fst ∘ (WithLp.homeomorphProd (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d) :
        GKEK.Phase d ≃ₜ GKEK.Pos d × GKEK.Pos d) := by
    funext x
    rfl
  rw [hqeq]
  exact isOpenMap_fst.comp
    (WithLp.homeomorphProd (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d)).isOpenMap

private theorem projQ_isOpen {d : ℕ} (D : Set (GKEK.Phase d))
    (hD : IsOpen D) : IsOpen (GKEK.projQ D) := by
  change IsOpen (GKEK.Phase.q '' D)
  exact phaseQ_isOpenMap (d := d) D hD

private theorem gradient_coordinate_eq_fderiv {d : ℕ}
    (U : GKEK.Pos d → ℝ) (i : Fin d) (q : GKEK.Pos d) :
    gradient U q i = fderiv ℝ U q (EuclideanSpace.single i 1) := by
  calc
    gradient U q i = inner ℝ (gradient U q) (EuclideanSpace.single i 1) := by
      rw [EuclideanSpace.inner_single_right]
      simp
    _ = fderiv ℝ U q (EuclideanSpace.single i 1) := inner_gradient_left

private theorem measurable_gradient_coordinate {d : ℕ}
    (U : GKEK.Pos d → ℝ) (i : Fin d) :
    Measurable (fun q : GKEK.Pos d => gradient U q i) := by
  rw [show (fun q : GKEK.Pos d => gradient U q i) =
      fun q => fderiv ℝ U q (EuclideanSpace.single i 1) by
        funext q
        exact gradient_coordinate_eq_fderiv U i q]
  exact measurable_fderiv_apply_const ℝ U (EuclideanSpace.single i 1)

private theorem gradient_coordinate_bounded_on_compact {d : ℕ}
    (U : GKEK.Pos d → ℝ) (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (GKEK.projQ D) U)
    {K : Set (GKEK.Phase d)} (hK : IsCompact K) (hKD : K ⊆ D) (i : Fin d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ‖gradient U x.q i‖ ≤ B := by
  let Q : Set (GKEK.Pos d) := GKEK.projQ K
  have hQcompact : IsCompact Q := hK.image (phaseQ_lipschitz (d := d)).continuous
  have hQD : Q ⊆ GKEK.projQ D := by
    rintro q ⟨x, hx, rfl⟩
    exact ⟨x, hKD hx, rfl⟩
  obtain ⟨δ, hδ, hQextD⟩ := hQcompact.exists_cthickening_subset_open
    (projQ_isOpen D hD) hQD
  let Qext : Set (GKEK.Pos d) := Metric.cthickening δ Q
  have hQextCompact : IsCompact Qext := hQcompact.cthickening
  obtain ⟨C, hUlip⟩ :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hQextCompact
      (hUloc.mono hQextD)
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
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  have he : ‖e‖ = 1 := by simp [e]
  rw [gradient_coordinate_eq_fderiv]
  calc
    ‖fderiv ℝ U x.q e‖ ≤ ‖fderiv ℝ U x.q‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ C * ‖e‖ := mul_le_mul_of_nonneg_right hderiv (norm_nonneg _)
    _ = C := by rw [he, mul_one]

private theorem exists_norm_bound_on_compact {α β : Type*} [TopologicalSpace α]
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

private theorem integrable_of_support_subset_compact_bound {α : Type*}
    [MeasurableSpace α] [TopologicalSpace α] [T2Space α] [OpensMeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasureOnCompacts μ]
    {K : Set α} (hK : IsCompact K) {f : α → ℝ}
    (hf : Measurable f) (hsupp : Function.support f ⊆ K)
    (C : ℝ) (hbound : ∀ x ∈ K, ‖f x‖ ≤ C) : Integrable f μ := by
  apply (integrableOn_iff_integrable_of_support_subset hsupp).mp
  refine IntegrableOn.of_bound hK.measure_lt_top hf.aestronglyMeasurable C ?_
  exact (ae_restrict_iff' hK.measurableSet).2
    (Filter.Eventually.of_forall fun x hx => hbound x hx)

private theorem lipschitz_growth_bound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : NNReal} {f : E → F} (hf : LipschitzWith C f)
    {R : ℝ} {x : E} (hx : ‖x‖ ≤ R) :
    ‖f x‖ ≤ ‖f 0‖ + (C : ℝ) * R := by
  calc
    ‖f x‖ = ‖(f x - f 0) + f 0‖ := by congr 1; abel
    _ ≤ ‖f x - f 0‖ + ‖f 0‖ := norm_add_le _ _
    _ ≤ (C : ℝ) * ‖x‖ + ‖f 0‖ := by
      simpa using add_le_add (hf.norm_sub_le x 0) (le_rfl : ‖f 0‖ ≤ ‖f 0‖)
    _ = ‖f 0‖ + (C : ℝ) * ‖x‖ := by ring
    _ ≤ ‖f 0‖ + (C : ℝ) * R := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hx C.2)

-- This extends Lipschitz integration by parts to a bounded measurable coefficient
-- invariant along the chosen translation direction.
set_option maxHeartbeats 400000 in
-- The translation limit proof combines several compact-support integrability bounds.
private theorem integral_lineDeriv_mul_eq_of_invariant_coefficient {d : ℕ}
    {f ψ H : GKEK.Phase d → ℝ} {v : GKEK.Phase d} {K : Set (GKEK.Phase d)}
    {δ : ℝ} (hδ : 0 < δ) (hKcompact : IsCompact K)
    {Lf Lψ : NNReal} {BH : ℝ} (hBH : 0 ≤ BH)
    (hf : LipschitzWith Lf f)
    (hψ : LipschitzWith Lψ ψ) (hψcompact : HasCompactSupport ψ)
    (hψK : tsupport ψ ⊆ K)
    (hψshift : ∀ t, 0 < t → t ≤ δ → ∀ x,
      ψ (x + t • (-v)) ≠ 0 → x ∈ K)
    (hHmeas : Measurable H)
    (hHbound : ∀ x ∈ K, ‖H x‖ ≤ BH)
    (hHinvariant : ∀ x (t : ℝ), H (x + t • v) = H x) :
    ∫ x, lineDeriv ℝ f x v * (H x * ψ x) ∂volume =
      ∫ x, lineDeriv ℝ ψ x (-v) * (H x * f x) ∂volume := by
  classical
  have hKbound := exists_norm_bound_on_compact hKcompact (fun x : GKEK.Phase d => x)
    continuous_id
  obtain ⟨R, hRnonneg, hR⟩ := hKbound
  have hψbound := exists_norm_bound_on_compact hψcompact (fun x => ψ x) hψ.continuous
  obtain ⟨Bψ, hBψnonneg, hBψ⟩ := hψbound
  have hψboundGlobal : ∀ x, ‖ψ x‖ ≤ Bψ := by
    intro x
    by_cases hx : x ∈ Function.support ψ
    · exact hBψ x (subset_tsupport ψ hx)
    · have hxzero : ψ x = 0 := by
        by_contra hne
        exact hx (Function.mem_support.mpr hne)
      simpa [hxzero] using hBψnonneg
  have hfbound := exists_norm_bound_on_compact hKcompact f hf.continuous
  obtain ⟨Bf, hBfnonneg, hBf⟩ := hfbound
  have hHψ : Integrable (fun x => H x * ψ x) volume := by
    apply integrable_of_support_subset_compact_bound hKcompact
      (hHmeas.mul hψ.continuous.measurable) ?_ (BH * Bψ) ?_
    · intro x hx
      rw [Function.mem_support] at hx
      exact hψK (subset_tsupport ψ (Function.mem_support.mpr
        ((mul_ne_zero_iff.mp hx).2)))
    · intro x hx
      calc
        ‖H x * ψ x‖ = ‖H x‖ * ‖ψ x‖ := norm_mul _ _
        _ ≤ BH * Bψ := mul_le_mul (hHbound x hx) (hψboundGlobal x)
          (norm_nonneg _) hBH
  let g₂ : GKEK.Phase d → ℝ := K.indicator (fun x => H x * f x)
  have hg₂meas : Measurable g₂ := (hHmeas.mul hf.continuous.measurable).indicator
    hKcompact.measurableSet
  have hg₂support : Function.support g₂ ⊆ K := by
    intro x hx
    by_contra hxK
    have hg₂zero : g₂ x = 0 := by simp [g₂, hxK]
    exact (Function.mem_support.mp hx) hg₂zero
  have hg₂ : Integrable g₂ volume := by
    apply integrable_of_support_subset_compact_bound hKcompact hg₂meas
      hg₂support (BH * Bf) ?_
    intro x hx
    have hg₂x : g₂ x = H x * f x := by simp [g₂, hx]
    rw [hg₂x]
    calc
      ‖H x * f x‖ = ‖H x‖ * ‖f x‖ := norm_mul _ _
      _ ≤ BH * Bf := mul_le_mul (hHbound x hx) (hBf x hx)
        (norm_nonneg _) hBH
  let slopeF : ℝ → ℝ := fun t =>
    ∫ x, (t⁻¹ • (f (x + t • v) - f x)) * (H x * ψ x) ∂volume
  let slopeψ : ℝ → ℝ := fun t =>
    ∫ x, (t⁻¹ • (ψ (x + t • (-v)) - ψ x)) * g₂ x ∂volume
  have hlimF : Tendsto slopeF (𝓝[>] 0)
      (𝓝 (∫ x, lineDeriv ℝ f x v * (H x * ψ x) ∂volume)) := by
    simpa [slopeF] using
      LipschitzWith.integral_inv_smul_sub_mul_tendsto_integral_lineDeriv_mul
        hf hHψ v
  have hlimψ : Tendsto slopeψ (𝓝[>] 0)
      (𝓝 (∫ x, lineDeriv ℝ ψ x (-v) * g₂ x ∂volume)) := by
    simpa [slopeψ] using
      LipschitzWith.integral_inv_smul_sub_mul_tendsto_integral_lineDeriv_mul
        hψ hg₂ (-v)
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), slopeF t = slopeψ t := by
    filter_upwards [Ioc_mem_nhdsGT hδ] with t ht
    have ht0 : 0 < t := ht.1
    have hRadius : 0 ≤ R + δ * ‖v‖ :=
      add_nonneg hRnonneg (mul_nonneg hδ.le (norm_nonneg _))
    have hboundFshift : ∀ x ∈ K, ‖f (x + t • v)‖ ≤
        ‖f 0‖ + (Lf : ℝ) * (R + δ * ‖v‖) := by
      intro x hx
      apply lipschitz_growth_bound hf
      calc
        ‖x + t • v‖ ≤ ‖x‖ + ‖t • v‖ := norm_add_le _ _
        _ ≤ R + δ * ‖v‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
          exact add_le_add (hR x hx) (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _))
    have hboundψshift : ∀ x ∈ K, ‖ψ (x + t • (-v))‖ ≤
        ‖ψ 0‖ + (Lψ : ℝ) * (R + δ * ‖v‖) := by
      intro x hx
      apply lipschitz_growth_bound hψ
      calc
        ‖x + t • (-v)‖ ≤ ‖x‖ + ‖t • (-v)‖ := norm_add_le _ _
        _ ≤ R + δ * ‖v‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, norm_neg]
          exact add_le_add (hR x hx) (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _))
    have hA1 : Integrable (fun x => f (x + t • v) * (H x * ψ x)) volume := by
      apply integrable_of_support_subset_compact_bound hKcompact
        ((hf.continuous.comp (continuous_id.add continuous_const)).measurable
          |>.mul (hHmeas.mul hψ.continuous.measurable)) ?_
        ((‖f 0‖ + (Lf : ℝ) * (R + δ * ‖v‖)) * (BH * Bψ)) ?_
      · intro x hx
        rw [Function.mem_support] at hx
        exact hψK (subset_tsupport ψ (by
          have : f (x + t • v) * (H x * ψ x) ≠ 0 := hx
          exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp this).2).2))
      · intro x hx
        have hFboundnonneg :
            0 ≤ ‖f 0‖ + (Lf : ℝ) * (R + δ * ‖v‖) :=
          add_nonneg (norm_nonneg _) (mul_nonneg Lf.2 hRadius)
        calc
          ‖f (x + t • v) * (H x * ψ x)‖ =
              ‖f (x + t • v)‖ * (‖H x‖ * ‖ψ x‖) := by simp [norm_mul]
          _ ≤ (‖f 0‖ + (Lf : ℝ) * (R + δ * ‖v‖)) * (BH * Bψ) := by
            have hinner : ‖H x‖ * ‖ψ x‖ ≤ BH * Bψ :=
              mul_le_mul (hHbound x hx) (hψboundGlobal x) (norm_nonneg _) hBH
            exact mul_le_mul (hboundFshift x hx) hinner
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hFboundnonneg
    have hA0 : Integrable (fun x => f x * (H x * ψ x)) volume := by
      apply integrable_of_support_subset_compact_bound hKcompact
        (hf.continuous.measurable.mul (hHmeas.mul hψ.continuous.measurable)) ?_
        (Bf * (BH * Bψ)) ?_
      · intro x hx
        rw [Function.mem_support] at hx
        exact hψK (subset_tsupport ψ (by
          have : f x * (H x * ψ x) ≠ 0 := hx
          exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp this).2).2))
      · intro x hx
        calc
          ‖f x * (H x * ψ x)‖ = ‖f x‖ * (‖H x‖ * ‖ψ x‖) := by simp [norm_mul]
          _ ≤ Bf * (BH * Bψ) := by
            have hinner : ‖H x‖ * ‖ψ x‖ ≤ BH * Bψ :=
              mul_le_mul (hHbound x hx) (hψboundGlobal x) (norm_nonneg _) hBH
            exact mul_le_mul (hBf x hx) hinner
                (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hBfnonneg
    have hB1 : Integrable (fun x => ψ (x + t • (-v)) * g₂ x) volume := by
      apply integrable_of_support_subset_compact_bound hKcompact
        (((hψ.continuous.comp (continuous_id.add continuous_const)).measurable).mul hg₂meas) ?_
        ((‖ψ 0‖ + (Lψ : ℝ) * (R + δ * ‖v‖)) * (BH * Bf)) ?_
      · intro x hx
        by_contra hxK
        have hg₂zero : g₂ x = 0 := by simp [g₂, hxK]
        exact (Function.mem_support.mp hx) (by simp [hg₂zero])
      · intro x hx
        by_cases hxK : x ∈ K
        · have hg₂x : g₂ x = H x * f x := by simp [g₂, hxK]
          change ‖ψ (x + t • (-v)) * g₂ x‖ ≤ _
          rw [hg₂x]
          calc
            ‖ψ (x + t • (-v)) * (H x * f x)‖ =
                ‖ψ (x + t • (-v))‖ * (‖H x‖ * ‖f x‖) := by simp [norm_mul]
            _ ≤ (‖ψ 0‖ + (Lψ : ℝ) * (R + δ * ‖v‖)) * (BH * Bf) := by
              have hinner : ‖H x‖ * ‖f x‖ ≤ BH * Bf :=
                mul_le_mul (hHbound x hxK) (hBf x hxK) (norm_nonneg _) hBH
              have hψboundnonneg :
                  0 ≤ ‖ψ 0‖ + (Lψ : ℝ) * (R + δ * ‖v‖) :=
                add_nonneg (norm_nonneg _) (mul_nonneg Lψ.2 hRadius)
              exact mul_le_mul (hboundψshift x hxK) hinner
                (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hψboundnonneg
        · have hg₂x : g₂ x = 0 := by simp [g₂, hxK]
          change ‖ψ (x + t • (-v)) * g₂ x‖ ≤ _
          have hboundnonneg :
              0 ≤ (‖ψ 0‖ + (Lψ : ℝ) * (R + δ * ‖v‖)) * (BH * Bf) :=
            mul_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg Lψ.2 hRadius))
              (mul_nonneg hBH hBfnonneg)
          simpa [hg₂x] using hboundnonneg
    have hB0 : Integrable (fun x => ψ x * g₂ x) volume := by
      apply integrable_of_support_subset_compact_bound hKcompact
        (hψ.continuous.measurable.mul hg₂meas) ?_ (Bψ * (BH * Bf)) ?_
      · intro x hx
        by_contra hxK
        have hg₂zero : g₂ x = 0 := by simp [g₂, hxK]
        exact (Function.mem_support.mp hx) (by simp [hg₂zero])
      · intro x hx
        have hg₂x : g₂ x = H x * f x := by simp [g₂, hx]
        calc
          ‖ψ x * g₂ x‖ = ‖ψ x * (H x * f x)‖ := by rw [hg₂x]
          _ = ‖ψ x‖ * (‖H x‖ * ‖f x‖) := by simp [norm_mul]
          _ ≤ Bψ * (BH * Bf) := by
            have hinner : ‖H x‖ * ‖f x‖ ≤ BH * Bf :=
              mul_le_mul (hHbound x hx) (hBf x hx) (norm_nonneg _) hBH
            exact mul_le_mul (hψboundGlobal x) hinner
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hBψnonneg
    have htranslate :
        ∫ x, f (x + t • v) * (H x * ψ x) ∂volume =
          ∫ x, f x * (H x * ψ (x + t • (-v))) ∂volume := by
      have h := integral_add_right_eq_self
        (μ := (volume : Measure (GKEK.Phase d)))
        (fun x : GKEK.Phase d => f x * (H x * ψ (x + t • (-v)))) (t • v)
      calc
        ∫ x, f (x + t • v) * (H x * ψ x) ∂volume =
            ∫ x, (fun y : GKEK.Phase d =>
              f y * (H y * ψ (y + t • (-v)))) (x + t • v) ∂volume := by
          apply integral_congr_ae
          filter_upwards with x
          simp [hHinvariant x t, smul_neg, add_assoc]
        _ = ∫ x, f x * (H x * ψ (x + t • (-v))) ∂volume := h
    have hcut1 : ∀ x, f x * (H x * ψ (x + t • (-v))) =
        ψ (x + t • (-v)) * g₂ x := by
      intro x
      by_cases hxK : x ∈ K
      · simp [g₂, hxK, mul_assoc, mul_comm]
      · have hψ0 : ψ (x + t • (-v)) = 0 := by
          by_contra hne
          exact hxK (hψshift t ht0 ht.2 x hne)
        have hψ0' : ψ (x + -(t • v)) = 0 := by
          simpa [smul_neg] using hψ0
        simp [g₂, hxK, hψ0']
    have hcut0 : ∀ x, f x * (H x * ψ x) = ψ x * g₂ x := by
      intro x
      by_cases hxK : x ∈ K
      · simp [g₂, hxK]
        ring
      · have hψ0 : ψ x = 0 := by
          by_contra hne
          have hxS : x ∈ Function.support ψ := Function.mem_support.mpr hne
          exact hxK (hψK (subset_tsupport ψ hxS))
        simp [g₂, hxK, hψ0]
    have hA :
        ∫ x, (f (x + t • v) - f x) * (H x * ψ x) ∂volume =
          ∫ x, (ψ (x + t • (-v)) - ψ x) * g₂ x ∂volume := by
      calc
        ∫ x, (f (x + t • v) - f x) * (H x * ψ x) ∂volume =
            ∫ x, f (x + t • v) * (H x * ψ x) - f x * (H x * ψ x) ∂volume := by
              apply integral_congr_ae
              filter_upwards with x
              ring
        _ = (∫ x, f (x + t • v) * (H x * ψ x) ∂volume) -
            ∫ x, f x * (H x * ψ x) ∂volume := integral_sub hA1 hA0
        _ = (∫ x, ψ (x + t • (-v)) * g₂ x ∂volume) -
            ∫ x, ψ x * g₂ x ∂volume := by
              rw [htranslate]
              rw [integral_congr_ae (Filter.Eventually.of_forall hcut1)]
              rw [integral_congr_ae (Filter.Eventually.of_forall hcut0)]
        _ = ∫ x, (ψ (x + t • (-v)) - ψ x) * g₂ x ∂volume := by
              rw [← integral_sub hB1 hB0]
              apply integral_congr_ae
              filter_upwards with x
              ring
    have hscaled :
        ∫ x, (t⁻¹ * ((f (x + t • v) - f x) * (H x * ψ x))) ∂volume =
          ∫ x, (t⁻¹ * ((ψ (x + t • (-v)) - ψ x) * g₂ x)) ∂volume := by
      rw [integral_const_mul, integral_const_mul, hA]
    simpa [slopeF, slopeψ, smul_eq_mul, mul_assoc] using hscaled
  have hlimF' : Tendsto slopeψ (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x, lineDeriv ℝ f x v * (H x * ψ x) ∂volume)) := hlimF.congr' hnear
  have hfinal := tendsto_nhds_unique hlimF' hlimψ
  have hright : ∫ x, lineDeriv ℝ ψ x (-v) * g₂ x ∂volume =
      ∫ x, lineDeriv ℝ ψ x (-v) * (H x * f x) ∂volume := by
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ tsupport ψ
    · simp [g₂, hψK hx]
    · simp [g₂, phaseTest_lineDeriv_eq_zero_of_notMem_tsupport hx (-v)]
  exact hfinal.trans hright

set_option maxHeartbeats 400000 in
-- The locally bounded force coefficient requires a second translated integral limit.
private theorem gibbsDensity_weighted_p_force_integral {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (GKEK.projQ D) U)
    (i : Fin d) (ψ : GKEK.Phase d → ℝ) (hψ : GKEK.IsPhaseTest ψ)
    (hψD : tsupport ψ ⊆ D) :
    ∫ x in D, GKEK.gibbsDensity U ε x * gradient U x.q i *
      GKEK.phaseMomentumPartial ψ i x ∂volume =
    ∫ x in D, ψ x * GKEK.gibbsDensity U ε x * gradient U x.q i * x.p i / ε ∂volume := by
  classical
  have hScompact : IsCompact (tsupport ψ) := hψ.2
  obtain ⟨δ, hδ, hKsub⟩ := hScompact.exists_cthickening_subset_open hD hψD
  let K : Set (GKEK.Phase d) := Metric.cthickening δ (tsupport ψ)
  have hKcompact : IsCompact K := hScompact.cthickening
  have hSinter : tsupport ψ ⊆ interior K := by
    intro x hx
    apply Metric.thickening_subset_interior_cthickening
    exact Metric.mem_thickening_iff.mpr ⟨x, hx, by simpa using hδ⟩
  have hρloc : LocallyLipschitzOn D (GKEK.gibbsDensity U ε) :=
    gibbsDensityLocallyLipschitzOn U ε D hUloc
  have hρK : LocallyLipschitzOn K (GKEK.gibbsDensity U ε) := hρloc.mono hKsub
  obtain ⟨_, hρon⟩ :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hKcompact hρK
  obtain ⟨ρext, hρlip, hρeq⟩ := hρon.extend_real
  obtain ⟨_, hψlip⟩ :=
    ContDiff.lipschitzWith_of_hasCompactSupport hψ.2 hψ.1 (by norm_num)
  obtain ⟨BH, hBH, hHbound⟩ :=
    gradient_coordinate_bounded_on_compact U D hD hUloc hKcompact hKsub i
  let H : GKEK.Phase d → ℝ := fun x => gradient U x.q i
  have hHmeas : Measurable H := by
    change Measurable (fun x : GKEK.Phase d => gradient U x.q i)
    exact (measurable_gradient_coordinate U i).comp
      (phaseQ_lipschitz (d := d)).continuous.measurable
  have hHbound' : ∀ x ∈ K, ‖H x‖ ≤ BH := hHbound
  have hHinvariant : ∀ x (t : ℝ), H (x + t • phasePDirection i) = H x := by
    intro x t
    simp [H, phasePDirection, GKEK.Phase.q, GKEK.Phase.mk]
  have hVnorm : ‖phasePDirection i‖ = 1 := by
    change ‖WithLp.toLp (2 : ℝ≥0∞) (0, EuclideanSpace.single i 1)‖ = 1
    rw [WithLp.norm_toLp_snd]
    simp
  have hψshift : ∀ t, 0 < t → t ≤ δ → ∀ x,
      ψ (x + t • (-(phasePDirection i))) ≠ 0 → x ∈ K := by
    intro t ht htδ x hψne
    have hyS : x + t • (-(phasePDirection i)) ∈ tsupport ψ :=
      subset_tsupport ψ (Function.mem_support.mpr hψne)
    apply Metric.mem_cthickening_of_dist_le x (x + t • (-(phasePDirection i))) δ
      (tsupport ψ) hyS
    have hsub : x - (x + t • (-(phasePDirection i))) = t • phasePDirection i := by
      simp [smul_neg]
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht, hVnorm, mul_one]
    exact htδ
  have hψK : tsupport ψ ⊆ K := by
    change tsupport ψ ⊆ Metric.cthickening δ (tsupport ψ)
    exact Metric.self_subset_cthickening (δ := δ) (tsupport ψ)
  have hIBP :
      ∫ x, lineDeriv ℝ ρext x (phasePDirection i) * (H x * ψ x) ∂volume =
      ∫ x, lineDeriv ℝ ψ x (-(phasePDirection i)) * (H x * ρext x) ∂volume :=
    integral_lineDeriv_mul_eq_of_invariant_coefficient hδ hKcompact hBH
      hρlip hψlip hψ.2 hψK hψshift
      hHmeas hHbound' hHinvariant
  have hLeftAE : ∀ᵐ x ∂volume,
      lineDeriv ℝ ρext x (phasePDirection i) * (H x * ψ x) =
        -(ψ x * GKEK.gibbsDensity U ε x * H x * x.p i / ε) := by
    filter_upwards [hρlip.ae_differentiableAt] with x hρdiffExt
    by_cases hxS : x ∈ tsupport ψ
    · have hxInt : x ∈ interior K := hSinter hxS
      have hxK : x ∈ K := interior_subset hxInt
      have hρeqLocal : GKEK.gibbsDensity U ε =ᶠ[𝓝 x] ρext := by
        filter_upwards [isOpen_interior.mem_nhds hxInt] with y hy
        exact hρeq (interior_subset hy)
      have hρdiff : DifferentiableAt ℝ (GKEK.gibbsDensity U ε) x :=
        hρdiffExt.congr_of_eventuallyEq hρeqLocal
      have hρline : lineDeriv ℝ ρext x (phasePDirection i) =
          -GKEK.gibbsDensity U ε x * x.p i / ε := by
        calc
          lineDeriv ℝ ρext x (phasePDirection i) =
              lineDeriv ℝ (GKEK.gibbsDensity U ε) x (phasePDirection i) :=
            hρeqLocal.lineDeriv_eq.symm
          _ = -GKEK.gibbsDensity U ε x * x.p i / ε :=
            gibbsDensity_lineDeriv_p U ε hε.ne' i x
      rw [hρline]
      simp only [H]
      ring
    · have hψzero := phaseTest_eq_zero_of_notMem_tsupport hxS
      simp [hψzero]
  have hRightAE : ∀ᵐ x ∂volume,
      lineDeriv ℝ ψ x (-(phasePDirection i)) * (H x * ρext x) =
        -(GKEK.gibbsDensity U ε x * H x *
          GKEK.phaseMomentumPartial ψ i x) := by
    filter_upwards with x
    by_cases hxS : x ∈ tsupport ψ
    · have hxK : x ∈ K := interior_subset (hSinter hxS)
      rw [← hρeq hxK, phaseTest_lineDeriv_neg ψ hψ.1 x (phasePDirection i),
        ← phaseMomentumPartial_eq_lineDerivEarly ψ hψ.1 i x]
      simp [H, mul_left_comm, mul_comm]
    · have hline0 := phaseTest_lineDeriv_eq_zero_of_notMem_tsupport hxS
      have hpzero : GKEK.phaseMomentumPartial ψ i x = 0 := by
        rw [phaseMomentumPartial_eq_lineDerivEarly ψ hψ.1 i x]
        exact phaseTest_lineDeriv_eq_zero_of_notMem_tsupport hxS _
      simp [hline0, hpzero]
  have hLeft := integral_congr_ae hLeftAE
  have hRight := integral_congr_ae hRightAE
  have hGlobal :
      ∫ x, GKEK.gibbsDensity U ε x * H x *
        GKEK.phaseMomentumPartial ψ i x ∂volume =
      ∫ x, ψ x * GKEK.gibbsDensity U ε x * H x * x.p i / ε ∂volume := by
    have hL :
        ∫ x, lineDeriv ℝ ρext x (phasePDirection i) * (H x * ψ x) ∂volume =
          -(∫ x, ψ x * GKEK.gibbsDensity U ε x * H x * x.p i / ε ∂volume) := by
      rw [hLeft, integral_neg]
    have hR :
        ∫ x, lineDeriv ℝ ψ x (-(phasePDirection i)) * (H x * ρext x) ∂volume =
          -(∫ x, GKEK.gibbsDensity U ε x * H x *
            GKEK.phaseMomentumPartial ψ i x ∂volume) := by
      rw [hRight, integral_neg]
    rw [hL, hR] at hIBP
    exact (neg_injective hIBP).symm
  have hpzero : ∀ x ∉ D, GKEK.phaseMomentumPartial ψ i x = 0 := by
    intro x hx
    have hxS : x ∉ tsupport ψ := fun h => hx (hψD h)
    rw [phaseMomentumPartial_eq_lineDerivEarly ψ hψ.1 i x]
    exact phaseTest_lineDeriv_eq_zero_of_notMem_tsupport hxS _
  have hψzero : ∀ x ∉ D, ψ x = 0 := by
    intro x hx
    exact phaseTest_eq_zero_of_notMem_tsupport (fun h => hx (hψD h))
  calc
    ∫ x in D, GKEK.gibbsDensity U ε x * gradient U x.q i *
        GKEK.phaseMomentumPartial ψ i x ∂volume
      = ∫ x, GKEK.gibbsDensity U ε x * H x *
          GKEK.phaseMomentumPartial ψ i x ∂volume := by
        apply integral_restrict_eq_of_eq_zero_off hD.measurableSet
        intro x hx
        simp [hpzero x hx]
    _ = ∫ x, ψ x * GKEK.gibbsDensity U ε x * H x * x.p i / ε ∂volume := hGlobal
    _ = ∫ x in D, ψ x * GKEK.gibbsDensity U ε x * gradient U x.q i *
        x.p i / ε ∂volume := by
          symm
          apply integral_restrict_eq_of_eq_zero_off hD.measurableSet
          intro x hx
          simp [hψzero x hx]

private theorem gradQ_mul_phaseP {d : ℕ} (ψ : GKEK.Phase d → ℝ)
    (hψ : GKEK.IsPhaseTest ψ) (i : Fin d) (x : GKEK.Phase d) :
    GKEK.gradQ (fun z => ψ z.2 * z.2.p i) (0, x) =
      x.p i • GKEK.gradQ (fun z => ψ z.2) (0, x) := by
  ext j
  let f : GKEK.Pos d → ℝ := fun q => ψ (GKEK.Phase.mk q x.p)
  have hf : DifferentiableAt ℝ f x.q :=
    (phaseQSliceContDiff ψ hψ.1 x.p).differentiable (by norm_num) |>.differentiableAt
  change gradient (fun q => ψ (GKEK.Phase.mk q x.p) * x.p i) x.q j = _
  change gradient (fun q => f q * x.p i) x.q j = _
  unfold gradient
  rw [fderiv_mul_const hf]
  change ((InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm
      ((x.p i) • fderiv ℝ f x.q)) j =
    x.p i * ((InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm
      (fderiv ℝ f x.q)) j
  simp [map_smul, smul_eq_mul]

private theorem phasePcoordinateContDiff {d : ℕ} (i : Fin d) :
    ContDiff ℝ ∞ (fun x : GKEK.Phase d => x.p i) := by
  let pCLM : GKEK.Phase d →L[ℝ] GKEK.Pos d :=
    WithLp.sndL (2 : ℝ≥0∞) ℝ (GKEK.Pos d) (GKEK.Pos d)
  let pEval : GKEK.Pos d →L[ℝ] ℝ :=
    PiLp.proj (p := (2 : ℝ≥0∞)) (β := fun _ : Fin d => ℝ) i
  have hpEq : (fun x : GKEK.Phase d => x.p i) = fun x => pEval (pCLM x) := by
    funext x
    rfl
  rw [hpEq]
  exact pEval.contDiff.comp pCLM.contDiff

private theorem integrableOn_gibbsDensity_mul_of_compact_support {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (GKEK.projQ D) U)
    {K : Set (GKEK.Phase d)} (hK : IsCompact K) (hKD : K ⊆ D)
    (H g : GKEK.Phase d → ℝ)
    (hHmeas : Measurable H) (BH : ℝ) (hBH : 0 ≤ BH)
    (hHbound : ∀ x ∈ K, ‖H x‖ ≤ BH)
    (hgmeas : Measurable g) (hgK : Function.support g ⊆ K)
    (BG : ℝ) (hgBound : ∀ x ∈ K, ‖g x‖ ≤ BG) :
    IntegrableOn (fun x => GKEK.gibbsDensity U ε x * H x * g x) D volume := by
  have hρloc : LocallyLipschitzOn D (GKEK.gibbsDensity U ε) :=
    gibbsDensityLocallyLipschitzOn U ε D hUloc
  have hρK : LocallyLipschitzOn K (GKEK.gibbsDensity U ε) := hρloc.mono hKD
  obtain ⟨_, hρon⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK hρK
  obtain ⟨ρext, hρlip, hρeq⟩ := hρon.extend_real
  have hρbound := exists_norm_bound_on_compact hK (fun x => ρext x) hρlip.continuous
  obtain ⟨Bρ, hBρ, hρbound⟩ := hρbound
  let f : GKEK.Phase d → ℝ := fun x => ρext x * H x * g x
  have hfmeas : Measurable f := by
    change Measurable (fun x => ρext x * H x * g x)
    exact (hρlip.continuous.measurable.mul hHmeas).mul hgmeas
  have hfK : Function.support f ⊆ K := by
    intro x hx
    by_contra hxK
    have hg0 : g x = 0 := by
      by_contra hne
      exact hxK (hgK (Function.mem_support.mpr hne))
    exact (Function.mem_support.mp hx) (by simp [f, hg0])
  have hfbound : ∀ x ∈ K, ‖f x‖ ≤ Bρ * (BH * BG) := by
    intro x hx
    have hinner : ‖H x‖ * ‖g x‖ ≤ BH * BG :=
      mul_le_mul (hHbound x hx) (hgBound x hx) (norm_nonneg _) hBH
    calc
      ‖f x‖ = ‖ρext x‖ * (‖H x‖ * ‖g x‖) := by simp [f, norm_mul, mul_assoc]
      _ ≤ Bρ * (BH * BG) :=
        mul_le_mul (hρbound x hx) hinner (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hBρ
  have hfint : Integrable f volume :=
    integrable_of_support_subset_compact_bound hK hfmeas hfK
      (Bρ * (BH * BG)) hfbound
  have hEq :
      (fun x => GKEK.gibbsDensity U ε x * H x * g x) =ᵐ[volume.restrict D] f := by
    apply (ae_restrict_iff' hD.measurableSet).2
    filter_upwards with x hxD
    by_cases hxK : x ∈ K
    · simp [f, hρeq hxK]
    · have hg0 : g x = 0 := by
        by_contra hne
        exact hxK (hgK (Function.mem_support.mpr hne))
      simp [f, hg0]
  exact hfint.integrableOn.congr hEq.symm

/-- The two weak Gibbs derivative identities and transport cancellation (the weight identities step
in the proof of equation (ca:eq:pde-k1-core-energy)). -/
theorem pdeK1CoreEnergyWeightIdentities {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (GKEK.projQ D) U) :
    (∀ i : Fin d, ∀ ψ : GKEK.Phase d → ℝ,
      GKEK.IsPhaseTest ψ → tsupport ψ ⊆ D →
      ∫ x in D, GKEK.gibbsDensity U ε x *
        GKEK.gradQ (fun z => ψ z.2) (0, x) i ∂volume =
      ∫ x in D, ψ x * GKEK.gibbsDensity U ε x *
        (gradient U x.q i / ε) ∂volume) ∧
    (∀ i : Fin d, ∀ ψ : GKEK.Phase d → ℝ,
      GKEK.IsPhaseTest ψ → tsupport ψ ⊆ D →
      ∫ x in D, GKEK.gibbsDensity U ε x *
        GKEK.phaseMomentumPartial ψ i x ∂volume =
      ∫ x in D, ψ x * GKEK.gibbsDensity U ε x * x.p i / ε ∂volume) ∧
    (∀ ψ : GKEK.Phase d → ℝ, GKEK.IsPhaseTest ψ → tsupport ψ ⊆ D →
      ∫ x in D, GKEK.gibbsDensity U ε x *
        GKEK.Internal.Cauchy.hamiltonianTransport U (fun z => ψ z.2) (0, x)
        ∂volume = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i ψ hψ hψD
    exact gibbsDensity_weighted_q_integral U ε hε D hD hUloc i ψ hψ hψD
  · intro i ψ hψ hψD
    exact gibbsDensity_weighted_p_integral U ε hε D hD hUloc i ψ hψ hψD
  · intro ψ hψ hψD
    classical
    have hScompact : IsCompact (tsupport ψ) := hψ.2
    obtain ⟨δ, hδ, hKsub⟩ := hScompact.exists_cthickening_subset_open hD hψD
    let K : Set (GKEK.Phase d) := Metric.cthickening δ (tsupport ψ)
    have hKcompact : IsCompact K := hScompact.cthickening
    have hKself : tsupport ψ ⊆ K := by
      change tsupport ψ ⊆ Metric.cthickening δ (tsupport ψ)
      exact Metric.self_subset_cthickening (δ := δ) (tsupport ψ)
    let qgrad : Fin d → GKEK.Phase d → ℝ := fun i x =>
      GKEK.gradQ (fun z => ψ z.2) (0, x) i
    let pgrad : Fin d → GKEK.Phase d → ℝ := fun i x =>
      GKEK.phaseMomentumPartial ψ i x
    let qterm : Fin d → GKEK.Phase d → ℝ := fun i x =>
      GKEK.gibbsDensity U ε x * x.p i * qgrad i x
    let pterm : Fin d → GKEK.Phase d → ℝ := fun i x =>
      GKEK.gibbsDensity U ε x * gradient U x.q i * pgrad i x
    have hMomentumCoordCont (i : Fin d) : Continuous (fun x : GKEK.Phase d => x.p i) := by
      have hEval : Continuous (fun q : GKEK.Pos d => (WithLp.ofLp q) i) := by
        change Continuous (fun q : WithLp (2 : ℝ≥0∞) (Fin d → ℝ) => q.ofLp i)
        exact (continuous_apply i).comp
          (PiLp.continuous_ofLp (p := (2 : ℝ≥0∞))
            (β := fun _ : Fin d => ℝ))
      exact hEval.comp (phaseP_lipschitz (d := d)).continuous
    have hQcoordCont (i : Fin d) : Continuous (fun x : GKEK.Phase d => qgrad i x) := by
      have hEq : (fun x => qgrad i x) = fun x => fderiv ℝ ψ x (phaseQDirection i) := by
        funext x
        change GKEK.gradQ (fun z => ψ z.2) (0, x) i = _
        rw [gradQ_eq_lineDerivEarly ψ hψ.1 i x]
        exact (hψ.1.differentiable (by norm_num)).differentiableAt |>.hasFDerivAt
          |>.hasLineDerivAt (phaseQDirection i) |>.lineDeriv
      rw [hEq]
      exact (hψ.1.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hPcoordEq (i : Fin d) (x : GKEK.Phase d) :
        pgrad i x = fderiv ℝ ψ x (phasePDirection i) := by
      change GKEK.phaseMomentumPartial ψ i x = _
      rw [phaseMomentumPartial_eq_lineDerivEarly ψ hψ.1 i x]
      exact (hψ.1.differentiable (by norm_num)).differentiableAt |>.hasFDerivAt
        |>.hasLineDerivAt (phasePDirection i) |>.lineDeriv
    have hPgradCont (i : Fin d) : Continuous (pgrad i) := by
      have hEq : pgrad i = fun x => fderiv ℝ ψ x (phasePDirection i) := by
        funext x
        exact hPcoordEq i x
      rw [hEq]
      exact (hψ.1.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hQcoordK : ∀ i, ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ‖qgrad i x‖ ≤ B := by
      intro i
      exact exists_norm_bound_on_compact hKcompact (qgrad i) (hQcoordCont i)
    have hPcoordK : ∀ i, ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ‖pgrad i x‖ ≤ B := by
      intro i
      exact exists_norm_bound_on_compact hKcompact (pgrad i) (hPgradCont i)
    have hPboundK : ∀ i, ∃ B : ℝ, 0 ≤ B ∧
        ∀ x ∈ K, ‖(fun y : GKEK.Phase d => y.p i) x‖ ≤ B := by
      intro i
      exact exists_norm_bound_on_compact hKcompact (fun x : GKEK.Phase d => x.p i)
        (hMomentumCoordCont i)
    have hHboundK : ∀ i, ∃ B : ℝ, 0 ≤ B ∧
        ∀ x ∈ K, ‖gradient U x.q i‖ ≤ B := by
      intro i
      exact gradient_coordinate_bounded_on_compact U D hD hUloc hKcompact hKsub i
    have hQintegrable : ∀ i, IntegrableOn (qterm i) D volume := by
      intro i
      obtain ⟨BH, hBH, hHB⟩ := hPboundK i
      obtain ⟨BG, _, hGB⟩ := hQcoordK i
      have hqK : Function.support (qgrad i) ⊆ K := by
        intro x hx
        by_contra hxK
        have hxS : x ∉ tsupport ψ := fun h => hxK (hKself h)
        have hzero : qgrad i x = 0 := by
          change GKEK.gradQ (fun z => ψ z.2) (0, x) i = 0
          rw [gradQ_eq_lineDerivEarly ψ hψ.1 i x]
          exact phaseTest_lineDeriv_eq_zero_of_notMem_tsupport hxS
            (phaseQDirection i)
        exact (Function.mem_support.mp hx) hzero
      exact integrableOn_gibbsDensity_mul_of_compact_support U ε D hD hUloc
        hKcompact hKsub (fun x : GKEK.Phase d => x.p i) (qgrad i)
        (hMomentumCoordCont i).measurable BH hBH hHB (hQcoordCont i).measurable hqK BG hGB
    have hPintegrable : ∀ i, IntegrableOn (pterm i) D volume := by
      intro i
      obtain ⟨BH, hBH, hHB⟩ := hHboundK i
      obtain ⟨BG, _, hGB⟩ := hPcoordK i
      exact integrableOn_gibbsDensity_mul_of_compact_support U ε D hD hUloc
        hKcompact hKsub (fun x : GKEK.Phase d => gradient U x.q i) (pgrad i)
        (measurable_gradient_coordinate U i |>.comp
          (phaseQ_lipschitz (d := d)).continuous.measurable) BH hBH hHB
        (hPgradCont i).measurable (by
          intro x hx
          by_contra hxS
          have hxψ : x ∉ tsupport ψ := fun h => hxS (hKself h)
          have hxzero : pgrad i x = 0 := by
            change GKEK.phaseMomentumPartial ψ i x = 0
            rw [phaseMomentumPartial_eq_lineDerivEarly ψ hψ.1 i x]
            exact phaseTest_lineDeriv_eq_zero_of_notMem_tsupport
              hxψ _
          exact (Function.mem_support.mp hx) hxzero)
        BG hGB
    have hcomponent : ∀ i,
        ∫ x in D, qterm i x ∂volume = ∫ x in D, pterm i x ∂volume := by
      intro i
      let ψp : GKEK.Phase d → ℝ := fun x => ψ x * x.p i
      have hpSmooth : ContDiff ℝ ∞ (fun x : GKEK.Phase d => x.p i) :=
        phasePcoordinateContDiff i
      have hψp : GKEK.IsPhaseTest ψp := by
        have hψpcompact : HasCompactSupport
            (fun x : GKEK.Phase d => ψ x * x.p i) :=
          hψ.2.mul_right
        refine ⟨?_, ?_⟩
        · simpa [ψp] using hψ.1.mul hpSmooth
        · simpa [ψp] using hψpcompact
      have hψpD : tsupport ψp ⊆ D := by
        have hmul : tsupport (fun x : GKEK.Phase d => ψ x * x.p i) ⊆ tsupport ψ :=
          by
            simpa only [Pi.mul_apply] using
              (tsupport_mul_subset_left (f := ψ)
                (g := fun x : GKEK.Phase d => x.p i))
        simpa [ψp] using hmul.trans hψD
      have hqId := gibbsDensity_weighted_q_integral U ε hε D hD hUloc i ψp hψp hψpD
      have hqPoint (x : GKEK.Phase d) :
          GKEK.gradQ (fun z => ψp z.2) (0, x) i = x.p i * qgrad i x := by
        have h := congrArg (fun w : GKEK.Pos d => w i)
          (gradQ_mul_phaseP ψ hψ i x)
        simpa [ψp, qgrad, smul_eq_mul] using h
      have hqLeft :
          ∫ x in D, GKEK.gibbsDensity U ε x *
            GKEK.gradQ (fun z => ψp z.2) (0, x) i ∂volume =
          ∫ x in D, qterm i x ∂volume := by
        apply integral_congr_ae
        filter_upwards with x
        simp only [qterm, hqPoint]
        ring
      have hrightEq :
          ∫ x in D, ψp x * GKEK.gibbsDensity U ε x *
            (gradient U x.q i / ε) ∂volume =
          ∫ x in D, ψ x * GKEK.gibbsDensity U ε x * gradient U x.q i * x.p i / ε
            ∂volume := by
        apply integral_congr_ae
        filter_upwards with x
        simp [ψp]
        ring
      have hforce := gibbsDensity_weighted_p_force_integral
        U ε hε D hD hUloc i ψ hψ hψD
      exact hqLeft.symm.trans (hqId.trans (hrightEq.trans hforce.symm))
    have hcomponentZero : ∀ i,
        ∫ x in D, (qterm i x - pterm i x) ∂volume = 0 := by
      intro i
      calc
        ∫ x in D, (qterm i x - pterm i x) ∂volume =
            (∫ x in D, qterm i x ∂volume) - ∫ x in D, pterm i x ∂volume :=
              integral_sub (hQintegrable i) (hPintegrable i)
        _ = 0 := by rw [hcomponent i]; ring
    have hsumIntegrable : ∀ i ∈ Finset.univ,
        Integrable (fun x => qterm i x - pterm i x) (volume.restrict D) := by
      intro i hi
      exact (hQintegrable i).sub (hPintegrable i)
    have htransportPoint (x : GKEK.Phase d) :
        GKEK.gibbsDensity U ε x *
            GKEK.Internal.Cauchy.hamiltonianTransport U (fun z => ψ z.2) (0, x) =
          ∑ i : Fin d, (qterm i x - pterm i x) := by
      rw [GKEK.Internal.Cauchy.hamiltonianTransport]
      have hqinner : inner ℝ x.p
          (GKEK.gradQ (fun z => ψ z.2) (0, x)) =
          ∑ i : Fin d, x.p i * qgrad i x := by
        simp only [PiLp.inner_apply]
        apply Finset.sum_congr rfl
        intro j hj
        simp [qgrad, GKEK.Phase.p, mul_comm]
      have hpinner : inner ℝ (gradient U x.q)
          (GKEK.gradP (fun z => ψ z.2) (0, x)) =
          ∑ i : Fin d, gradient U x.q i * pgrad i x := by
        simp only [PiLp.inner_apply]
        apply Finset.sum_congr rfl
        intro j hj
        simp [pgrad, gradP_eq_phaseMomentumPartial, mul_comm]
      rw [hqinner, hpinner]
      calc
        GKEK.gibbsDensity U ε x *
            (∑ i : Fin d, x.p i * qgrad i x -
              ∑ i : Fin d, gradient U x.q i * pgrad i x) =
          GKEK.gibbsDensity U ε x *
              (∑ i : Fin d, x.p i * qgrad i x) -
            GKEK.gibbsDensity U ε x *
              (∑ i : Fin d, gradient U x.q i * pgrad i x) := by ring
        _ = (∑ i : Fin d, GKEK.gibbsDensity U ε x * (x.p i * qgrad i x)) -
              ∑ i : Fin d, GKEK.gibbsDensity U ε x *
                (gradient U x.q i * pgrad i x) := by rw [Finset.mul_sum, Finset.mul_sum]
        _ = ∑ i : Fin d,
              (GKEK.gibbsDensity U ε x * (x.p i * qgrad i x) -
                GKEK.gibbsDensity U ε x * (gradient U x.q i * pgrad i x)) := by
                rw [Finset.sum_sub_distrib]
        _ = ∑ i : Fin d, (qterm i x - pterm i x) := by
              apply Finset.sum_congr rfl
              intro i hi
              simp [qterm, pterm]
              ring
    calc
      ∫ x in D, GKEK.gibbsDensity U ε x *
          GKEK.Internal.Cauchy.hamiltonianTransport U (fun z => ψ z.2) (0, x)
          ∂volume
        = ∫ x in D, ∑ i : Fin d, (qterm i x - pterm i x) ∂volume := by
            apply integral_congr_ae
            filter_upwards with x
            exact htransportPoint x
      _ = ∑ i : Fin d, ∫ x in D, (qterm i x - pterm i x) ∂volume := by
            rw [integral_finsetSum Finset.univ hsumIntegrable]
      _ = 0 := by simp [hcomponentZero]

end GKEK.Internal.Cauchy

end
