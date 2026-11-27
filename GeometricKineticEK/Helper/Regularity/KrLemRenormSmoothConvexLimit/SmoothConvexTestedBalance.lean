/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrLemRenormSmoothConvexLimit.KineticTestDerivativeSupports
public import GeometricKineticEK.Helper.Regularity.KrLemRenormSmoothConvexLimit.KineticTransportIntegralByPartsOn
public import GeometricKineticEK.Helper.Regularity.KrLemRenormSmoothConvexLimit.MomentumDivergenceIntegralByPartsOn

/-! # Tested balance for smooth convex renormalizations -/

@[expose] public section

open MeasureTheory Set Topology
open scoped ContDiff

namespace GKEK.Internal.Regularity

private noncomputable def testedBalanceTimeDirection {d : ℕ} : ℝ × GKEK.Phase d :=
  (1, 0)

private noncomputable def testedBalanceConfigurationDirection {d : ℕ} (i : Fin d) :
    ℝ × GKEK.Phase d :=
  (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0)

private noncomputable def testedBalanceMomentumDirection {d : ℕ} (i : Fin d) :
    ℝ × GKEK.Phase d :=
  (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))

private theorem testedBalanceDTEqLineDeriv {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) :
    GKEK.dT f z = lineDeriv ℝ f z (testedBalanceTimeDirection (d := d)) := by
  let ψ : ℝ → ℝ := fun t => f (t, z.2)
  have hpath : (fun t : ℝ => z + t • testedBalanceTimeDirection (d := d)) =
      (fun t => (z.1 + t, z.2)) := by
    funext t
    apply Prod.ext <;> simp [testedBalanceTimeDirection]
  have hline : (fun t : ℝ => f (z + t • testedBalanceTimeDirection (d := d))) =
      (fun t => ψ (z.1 + t)) := by
    funext t
    simp only [ψ]
    rw [congrFun hpath t]
  rw [GKEK.dT]
  change deriv ψ z.1 = deriv (fun t : ℝ => f
    (z + t • testedBalanceTimeDirection (d := d))) 0
  rw [hline]
  symm
  simpa using (deriv_comp_const_add ψ z.1 0)

private theorem testedBalanceGradQComponentEqPartial {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d) :
    GKEK.gradQ f z i =
      fderiv ℝ (fun q : GKEK.Pos d => f (z.1, GKEK.Phase.mk q z.2.p))
        z.2.q (EuclideanSpace.single i 1) := by
  unfold GKEK.gradQ
  change (gradient (fun q : GKEK.Pos d => f (z.1, GKEK.Phase.mk q z.2.p)) z.2.q) i = _
  calc
    _ = inner ℝ (gradient (fun q : GKEK.Pos d => f (z.1, GKEK.Phase.mk q z.2.p)) z.2.q)
          (EuclideanSpace.single i 1) := by
            rw [EuclideanSpace.inner_single_right]
            simp
    _ = _ := inner_gradient_left

private theorem testedBalanceGradQComponentEqLineDeriv {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (i : Fin d) (hf : ContDiffAt ℝ 1 f z) :
    GKEK.gradQ f z i =
      lineDeriv ℝ f z (testedBalanceConfigurationDirection i) := by
  let ψ : GKEK.Pos d → ℝ := fun q => f (z.1, GKEK.Phase.mk q z.2.p)
  have hPhase : ContDiff ℝ 1
      (fun q : GKEK.Pos d => GKEK.Phase.mk q z.2.p) := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
    change ContDiff ℝ 1 (e.symm ∘ fun q : GKEK.Pos d => (q, z.2.p))
    exact e.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)
  have hmap : ContDiff ℝ 1
      (fun q : GKEK.Pos d => (z.1, GKEK.Phase.mk q z.2.p)) :=
    contDiff_const.prodMk hPhase
  have hphaseAt : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
    change WithLp.toLp 2 (WithLp.ofLp z.2) = z.2
    exact WithLp.toLp_ofLp 2 z.2
  have hmapAt : (z.1, GKEK.Phase.mk z.2.q z.2.p) = z := Prod.ext rfl hphaseAt
  have hfAt : ContDiffAt ℝ 1 f (z.1, GKEK.Phase.mk z.2.q z.2.p) := by
    simpa [hmapAt] using hf
  have hψ : DifferentiableAt ℝ ψ z.2.q :=
    (ContDiffAt.comp z.2.q hfAt hmap.contDiffAt).differentiableAt (by norm_num)
  have hpath :
      (fun t : ℝ => z + t • testedBalanceConfigurationDirection i) =
        (fun t => (z.1, GKEK.Phase.mk
          (z.2.q + t • EuclideanSpace.single i 1) z.2.p)) := by
    funext t
    apply Prod.ext
    · simp [testedBalanceConfigurationDirection]
    · let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
      apply e.injective
      simp only [testedBalanceConfigurationDirection, GKEK.Phase.mk, e,
        WithLp.prodContinuousLinearEquiv_apply, GKEK.Phase.q, GKEK.Phase.p]
      change (z.2 + t • GKEK.Phase.mk (EuclideanSpace.single i 1) 0).ofLp = _
      rw [WithLp.ofLp_add, WithLp.ofLp_smul]
      simp only [GKEK.Phase.mk, WithLp.ofLp_toLp]
      apply Prod.ext <;> simp [Prod.smul_mk]
  have hcomp :
      (fun t : ℝ => f (z + t • testedBalanceConfigurationDirection i)) =
        (fun t => ψ (z.2.q + t • EuclideanSpace.single i 1)) := by
    funext t
    simp only [ψ]
    rw [congrFun hpath t]
  calc
    GKEK.gradQ f z i =
        fderiv ℝ ψ z.2.q (EuclideanSpace.single i 1) :=
      testedBalanceGradQComponentEqPartial f z i
    _ = lineDeriv ℝ ψ z.2.q (EuclideanSpace.single i 1) :=
      hψ.lineDeriv_eq_fderiv.symm
    _ = lineDeriv ℝ f z (testedBalanceConfigurationDirection i) := by
      change deriv (fun t : ℝ => ψ (z.2.q + t • EuclideanSpace.single i 1)) 0 = _
      rw [← hcomp]
      rfl

private theorem testedBalanceGradPComponentEqPartial {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d) :
    GKEK.gradP f z i = GKEK.spacetimeMomentumPartial f i z := by
  unfold GKEK.gradP GKEK.spacetimeMomentumPartial
  calc
    (gradient (fun p : GKEK.Pos d => f (z.1, GKEK.Phase.mk z.2.q p)) z.2.p) i =
        inner ℝ (gradient (fun p : GKEK.Pos d => f (z.1, GKEK.Phase.mk z.2.q p)) z.2.p)
          (EuclideanSpace.single i 1) := by
            rw [EuclideanSpace.inner_single_right]
            simp
    _ = fderiv ℝ (fun p : GKEK.Pos d => f (z.1, GKEK.Phase.mk z.2.q p))
          z.2.p (EuclideanSpace.single i 1) := inner_gradient_left

private theorem testedBalanceMomentumPartialEqLineDeriv {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hf : ContDiffAt ℝ 1 f z) (i : Fin d) :
    lineDeriv ℝ f z (testedBalanceMomentumDirection i) =
      GKEK.spacetimeMomentumPartial f i z := by
  let ψ : GKEK.Pos d → ℝ := fun p => f (z.1, GKEK.Phase.mk z.2.q p)
  have hPhase : ContDiff ℝ 1
      (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
    change ContDiff ℝ 1 (e.symm ∘ fun p : GKEK.Pos d => (z.2.q, p))
    exact e.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hmap : ContDiff ℝ 1
      (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) :=
    contDiff_const.prodMk hPhase
  have hphaseAt : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
    change WithLp.toLp 2 (WithLp.ofLp z.2) = z.2
    exact WithLp.toLp_ofLp 2 z.2
  have hmapAt : (z.1, GKEK.Phase.mk z.2.q z.2.p) = z := Prod.ext rfl hphaseAt
  have hfAt : ContDiffAt ℝ 1 f (z.1, GKEK.Phase.mk z.2.q z.2.p) := by
    simpa [hmapAt] using hf
  have hψ : DifferentiableAt ℝ ψ z.2.p :=
    (ContDiffAt.comp z.2.p hfAt hmap.contDiffAt).differentiableAt (by norm_num)
  have hpath : (fun t : ℝ => z + t • testedBalanceMomentumDirection i) =
      (fun t => (z.1, GKEK.Phase.mk z.2.q
        (z.2.p + t • EuclideanSpace.single i 1))) := by
    funext t
    apply Prod.ext
    · simp [testedBalanceMomentumDirection]
    · let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
      apply e.injective
      simp only [testedBalanceMomentumDirection, GKEK.Phase.mk, e,
        WithLp.prodContinuousLinearEquiv_apply, GKEK.Phase.q, GKEK.Phase.p]
      change (z.2 + t • GKEK.Phase.mk 0 (EuclideanSpace.single i 1)).ofLp = _
      rw [WithLp.ofLp_add, WithLp.ofLp_smul]
      simp only [GKEK.Phase.mk, WithLp.ofLp_toLp]
      apply Prod.ext <;> simp [Prod.smul_mk]
  have hcomp :
      (fun t : ℝ => f (z + t • testedBalanceMomentumDirection i)) =
        (fun t => ψ (z.2.p + t • EuclideanSpace.single i 1)) := by
    funext t
    simp only [ψ]
    rw [congrFun hpath t]
  change deriv (fun t : ℝ => f (z + t • testedBalanceMomentumDirection i)) 0 = _
  rw [hcomp]
  change lineDeriv ℝ ψ z.2.p (EuclideanSpace.single i 1) = _
  exact hψ.lineDeriv_eq_fderiv

private theorem testedBalanceLineDerivContinuousOn {d : ℕ}
    {V : Set (ℝ × GKEK.Phase d)} (hV : IsOpen V)
    (f : ℝ × GKEK.Phase d → ℝ) (hf : ContDiffOn ℝ 1 f V)
    (v : ℝ × GKEK.Phase d) : ContinuousOn (fun z => lineDeriv ℝ f z v) V := by
  have hfd : ContinuousOn (fderiv ℝ f) V :=
    hf.continuousOn_fderiv_of_isOpen hV (by norm_num)
  have hev : ContinuousOn (fun z => fderiv ℝ f z v) V := hfd.clm_apply continuousOn_const
  apply hev.congr
  intro z hz
  have hdiff : DifferentiableAt ℝ f z :=
    ((hf z hz).differentiableWithinAt (by norm_num : (1 : ℕ∞ω) ≠ 0)).differentiableAt
      (hV.mem_nhds hz)
  exact hdiff.lineDeriv_eq_fderiv

private theorem testedBalanceFiniteSumContinuousOn {ι X : Type*}
    [TopologicalSpace X] {V : Set X} (s : Finset ι) (f : ι → X → ℝ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) V) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) V := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : X => (0 : ℝ)) V)
  | @insert a s ha ih =>
      have htail : ContinuousOn (fun x => ∑ i ∈ s, f i x) V :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hsum : (fun x => ∑ i ∈ insert a s, f i x) =
          fun x => f a x + ∑ i ∈ s, f i x := by
        funext x
        rw [Finset.sum_insert ha]
      rw [hsum]
      exact (hf a (Finset.mem_insert_self ..)).add htail

private theorem testedBalanceMomentumCoordinateContDiff {d : ℕ} (i : Fin d) :
    ContDiff ℝ 1 (fun z : ℝ × GKEK.Phase d => z.2.p i) := by
  let proj : GKEK.Pos d →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  have hp : ContDiff ℝ 1 (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change ContDiff ℝ 1
      (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) => (WithLp.ofLp z.2).2)
    exact (WithLp.contDiff_ofLp.snd.comp (by fun_prop)).comp (by fun_prop)
  change ContDiff ℝ 1 (proj ∘ fun z : ℝ × GKEK.Phase d => z.2.p)
  exact proj.contDiff.comp hp

private theorem testedBalanceMomentumPartialContinuousOn {d : ℕ}
    {V : Set (ℝ × GKEK.Phase d)} (hV : IsOpen V)
    (f : ℝ × GKEK.Phase d → ℝ) (hf : ContDiffOn ℝ 1 f V) (i : Fin d) :
    ContinuousOn (fun z => GKEK.spacetimeMomentumPartial f i z) V := by
  have hline : ContinuousOn
      (fun z => lineDeriv ℝ f z (testedBalanceMomentumDirection i)) V :=
    testedBalanceLineDerivContinuousOn hV f hf _
  apply hline.congr
  intro z hz
  exact (testedBalanceMomentumPartialEqLineDeriv f z
    (hf.contDiffAt (hV.mem_nhds hz)) i).symm

private theorem testedBalanceKineticTransportContinuousOn {d : ℕ}
    {V : Set (ℝ × GKEK.Phase d)} (hV : IsOpen V)
    (f : ℝ × GKEK.Phase d → ℝ) (hf : ContDiffOn ℝ 1 f V) :
    ContinuousOn (GKEK.kineticTransport f) V := by
  have htime : ContinuousOn (GKEK.dT f) V := by
    have hline := testedBalanceLineDerivContinuousOn hV f hf
      (testedBalanceTimeDirection (d := d))
    apply hline.congr
    intro z hz
    exact testedBalanceDTEqLineDeriv f z
  have hgrad (i : Fin d) : ContinuousOn (fun z => GKEK.gradQ f z i) V := by
    have hline := testedBalanceLineDerivContinuousOn hV f hf
      (testedBalanceConfigurationDirection i)
    apply hline.congr
    intro z hz
    exact testedBalanceGradQComponentEqLineDeriv f z i
      (hf.contDiffAt (hV.mem_nhds hz))
  have hp (i : Fin d) : ContinuousOn (fun z => z.2.p i) V :=
    (testedBalanceMomentumCoordinateContDiff i).continuous.continuousOn
  have hterm (i : Fin d) : ContinuousOn (fun z => z.2.p i * GKEK.gradQ f z i) V :=
    (hp i).mul (hgrad i)
  have hsum : ContinuousOn
      (fun z => ∑ i : Fin d, z.2.p i * GKEK.gradQ f z i) V := by
    apply testedBalanceFiniteSumContinuousOn Finset.univ
    intro i hi
    exact hterm i
  have hinner (z : ℝ × GKEK.Phase d) :
      inner ℝ z.2.p (GKEK.gradQ f z) =
        ∑ i : Fin d, z.2.p i * GKEK.gradQ f z i := by
    rw [PiLp.inner_apply]
    simp only [Real.inner_apply]
  apply (htime.add hsum).congr
  intro z hz
  change GKEK.dT f z + inner ℝ z.2.p (GKEK.gradQ f z) =
    GKEK.dT f z + ∑ i : Fin d, z.2.p i * GKEK.gradQ f z i
  rw [hinner z]

private theorem testedBalanceKineticChainRule {d : ℕ}
    {u : ℝ × GKEK.Phase d → ℝ} {β : ℝ → ℝ}
    (z : ℝ × GKEK.Phase d) (hu : ContDiffAt ℝ 1 u z)
    (hβ : ContDiff ℝ 2 β) :
    GKEK.kineticTransport (fun w => β (u w)) z =
      deriv β (u z) * GKEK.kineticTransport u z := by
  let ut : ℝ → ℝ := fun t => u (t, z.2)
  have htimeMap : ContDiff ℝ 1 (fun t : ℝ => (t, z.2)) :=
    contDiff_id.prodMk contDiff_const
  have huAtTime : ContDiffAt ℝ 1 u (z.1, z.2) := by simpa using hu
  have hut : ContDiffAt ℝ 1 ut z.1 := ContDiffAt.comp z.1 huAtTime htimeMap.contDiffAt
  have hutDiff : DifferentiableAt ℝ ut z.1 := hut.differentiableAt (by norm_num)
  have hβDiff : DifferentiableAt ℝ β (ut z.1) := hβ.differentiable (by norm_num) (ut z.1)
  have htime : GKEK.dT (fun w => β (u w)) z = deriv β (u z) * GKEK.dT u z := by
    rw [GKEK.dT, GKEK.dT]
    change deriv (β ∘ ut) z.1 = deriv β (u z) * deriv ut z.1
    have hcomp := deriv_comp z.1 hβDiff hutDiff
    simpa [ut] using hcomp
  have hphaseQ : ContDiff ℝ 1
      (fun q : GKEK.Pos d => GKEK.Phase.mk q z.2.p) := by
    change ContDiff ℝ 1
      (WithLp.toLp 2 ∘ fun q : GKEK.Pos d => (q, z.2.p))
    exact WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const)
  let uq : GKEK.Pos d → ℝ := fun q => u (z.1, GKEK.Phase.mk q z.2.p)
  have hqMap : ContDiff ℝ 1
      (fun q : GKEK.Pos d => (z.1, GKEK.Phase.mk q z.2.p)) :=
    contDiff_const.prodMk hphaseQ
  have hphaseAt : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
    change WithLp.toLp 2 (WithLp.ofLp z.2) = z.2
    exact WithLp.toLp_ofLp 2 z.2
  have hqMapAt : (z.1, GKEK.Phase.mk z.2.q z.2.p) = z := Prod.ext rfl hphaseAt
  have huAtQ : ContDiffAt ℝ 1 u (z.1, GKEK.Phase.mk z.2.q z.2.p) := by
    simpa [hqMapAt] using hu
  have huq : ContDiffAt ℝ 1 uq z.2.q := ContDiffAt.comp z.2.q huAtQ hqMap.contDiffAt
  have huqDiff : DifferentiableAt ℝ uq z.2.q := huq.differentiableAt (by norm_num)
  have hβqDiff : DifferentiableAt ℝ β (uq z.2.q) :=
    hβ.differentiable (by norm_num) (uq z.2.q)
  have hgradQ : GKEK.gradQ (fun w => β (u w)) z =
      deriv β (u z) • GKEK.gradQ u z := by
    change gradient (β ∘ uq) z.2.q = deriv β (u z) • gradient uq z.2.q
    have hcomp := hβqDiff.hasDerivAt.comp_hasGradientAt huqDiff.hasGradientAt
    simpa [uq, hqMapAt] using hcomp.gradient
  dsimp [GKEK.kineticTransport]
  rw [htime, hgradQ]
  simp only [real_inner_smul_right]
  ring

private theorem testedBalanceMomentumPartialMul {d : ℕ}
    (f g : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hf : ContDiffAt ℝ 1 f z) (hg : ContDiffAt ℝ 1 g z) (i : Fin d) :
    GKEK.spacetimeMomentumPartial (f * g) i z =
      f z * GKEK.spacetimeMomentumPartial g i z +
        g z * GKEK.spacetimeMomentumPartial f i z := by
  let σ : GKEK.Pos d → ℝ × GKEK.Phase d :=
    fun p => (z.1, GKEK.Phase.mk z.2.q p)
  have hPhase : ContDiff ℝ 1
      (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
    change ContDiff ℝ 1 (e.symm ∘ fun p : GKEK.Pos d => (z.2.q, p))
    exact e.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hσ : ContDiff ℝ 1 σ := by
    change ContDiff ℝ 1 (fun p => (z.1, GKEK.Phase.mk z.2.q p))
    exact contDiff_const.prodMk hPhase
  have hf' : DifferentiableAt ℝ (f ∘ σ) z.2.p :=
    ((ContDiffAt.comp z.2.p hf hσ.contDiffAt).differentiableAt (by norm_num))
  have hg' : DifferentiableAt ℝ (g ∘ σ) z.2.p :=
    ((ContDiffAt.comp z.2.p hg hσ.contDiffAt).differentiableAt (by norm_num))
  change fderiv ℝ ((f * g) ∘ σ) z.2.p (EuclideanSpace.single i 1) = _
  change fderiv ℝ ((f ∘ σ) * (g ∘ σ)) z.2.p (EuclideanSpace.single i 1) = _
  rw [fderiv_mul hf' hg']
  have hphaseAt : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
    change WithLp.toLp 2 (WithLp.ofLp z.2) = z.2
    exact WithLp.toLp_ofLp 2 z.2
  simp [GKEK.spacetimeMomentumPartial, Function.comp_def, σ, hphaseAt]

private theorem testedBalanceMomentumPartialDerivComp {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hf : ContDiffAt ℝ 1 f z) {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β)
    (i : Fin d) :
    GKEK.spacetimeMomentumPartial (fun w => deriv β (f w)) i z =
      deriv (deriv β) (f z) * GKEK.spacetimeMomentumPartial f i z := by
  let σ : GKEK.Pos d → ℝ × GKEK.Phase d :=
    fun p => (z.1, GKEK.Phase.mk z.2.q p)
  have hPhase : ContDiff ℝ 1
      (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
    change ContDiff ℝ 1 (e.symm ∘ fun p : GKEK.Pos d => (z.2.q, p))
    exact e.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hσ : ContDiff ℝ 1 σ := by
    change ContDiff ℝ 1 (fun p => (z.1, GKEK.Phase.mk z.2.q p))
    exact contDiff_const.prodMk hPhase
  have hf' : DifferentiableAt ℝ (f ∘ σ) z.2.p :=
    ((ContDiffAt.comp z.2.p hf hσ.contDiffAt).differentiableAt (by norm_num))
  have hβ' : DifferentiableAt ℝ (deriv β) ((f ∘ σ) z.2.p) :=
    hβ.differentiable_deriv_two ((f ∘ σ) z.2.p)
  have hcomp : fderiv ℝ ((deriv β) ∘ (f ∘ σ)) z.2.p
      (EuclideanSpace.single i 1) =
      deriv (deriv β) ((f ∘ σ) z.2.p) *
        fderiv ℝ (f ∘ σ) z.2.p (EuclideanSpace.single i 1) := by
    rw [fderiv_comp (f := f ∘ σ) (g := deriv β) z.2.p hβ' hf',
      ← toSpanSingleton_deriv]
    simp [ContinuousLinearMap.toSpanSingleton_apply, mul_comm]
  have hphaseAt : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
    change WithLp.toLp 2 (WithLp.ofLp z.2) = z.2
    exact WithLp.toLp_ofLp 2 z.2
  simpa [GKEK.spacetimeMomentumPartial, Function.comp_def, σ, hphaseAt] using hcomp

private theorem testedBalanceInnerCoordinateExpansion {d : ℕ}
    (v w : GKEK.Pos d) : inner ℝ v w = ∑ i : Fin d, v i * w i := by
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply]

private theorem testedBalanceMomentumDivergenceProductRule {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (F : ℝ × GKEK.Phase d → GKEK.Pos d)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β) (z : ℝ × GKEK.Phase d)
    (hf : ContDiffAt ℝ 1 f z) (hF : ContDiffAt ℝ 1 F z) :
    (∑ i : Fin d, GKEK.spacetimeMomentumPartial
      (fun w => deriv β (f w) * F w i) i z) =
      deriv β (f z) * (∑ i : Fin d,
        GKEK.spacetimeMomentumPartial (fun w => F w i) i z) +
      deriv (deriv β) (f z) * inner ℝ (F z) (GKEK.gradP f z) := by
  have hcoord (i : Fin d) : ContDiffAt ℝ 1 (fun w => F w i) z := by
    have hproj : ContDiff ℝ 1 (fun x : GKEK.Pos d => x i) := by fun_prop
    simpa only [Function.comp_def] using hproj.contDiffAt.comp z hF
  have hβf : ContDiffAt ℝ 1 (fun w => deriv β (f w)) z :=
    (hβ.deriv').contDiffAt.comp z hf
  have hprod (i : Fin d) := testedBalanceMomentumPartialMul
    (fun w => deriv β (f w)) (fun w => F w i) z hβf (hcoord i) i
  have hchain := testedBalanceMomentumPartialDerivComp f z hf hβ
  have hcoordSum :
      (∑ i : Fin d, F z i * GKEK.spacetimeMomentumPartial f i z) =
        inner ℝ (F z) (GKEK.gradP f z) := by
    calc
      (∑ i : Fin d, F z i * GKEK.spacetimeMomentumPartial f i z) =
          ∑ i : Fin d, F z i * GKEK.gradP f z i := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [testedBalanceGradPComponentEqPartial]
      _ = inner ℝ (F z) (GKEK.gradP f z) :=
        (testedBalanceInnerCoordinateExpansion (F z) (GKEK.gradP f z)).symm
  calc
    (∑ i : Fin d, GKEK.spacetimeMomentumPartial
        (fun w => deriv β (f w) * F w i) i z) =
        ∑ i : Fin d, (deriv β (f z) * GKEK.spacetimeMomentumPartial
          (fun w => F w i) i z + F z i *
            (deriv (deriv β) (f z) * GKEK.spacetimeMomentumPartial f i z)) := by
              apply Finset.sum_congr rfl
              intro i hi
              have heq : (fun w => deriv β (f w) * F w i) =
                  (fun w => deriv β (f w)) * (fun w => F w i) := by
                funext w
                rfl
              rw [heq, hprod i, hchain]
    _ = deriv β (f z) * (∑ i : Fin d,
          GKEK.spacetimeMomentumPartial (fun w => F w i) i z) +
        deriv (deriv β) (f z) * inner ℝ (F z) (GKEK.gradP f z) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          have hsecond :
              (∑ i : Fin d, F z i *
                (deriv (deriv β) (f z) * GKEK.spacetimeMomentumPartial f i z)) =
                  deriv (deriv β) (f z) * inner ℝ (F z) (GKEK.gradP f z) := by
            calc
              _ = ∑ i : Fin d, deriv (deriv β) (f z) *
                    (F z i * GKEK.spacetimeMomentumPartial f i z) := by
                      apply Finset.sum_congr rfl
                      intro i hi
                      ring
              _ = deriv (deriv β) (f z) *
                    (∑ i : Fin d, F z i * GKEK.spacetimeMomentumPartial f i z) := by
                      rw [← Finset.mul_sum]
              _ = _ := by rw [hcoordSum]
          rw [hsecond]

private theorem testedBalanceIntegrableTestProduct {d : ℕ}
    {K V : Set (ℝ × GKEK.Phase d)} (hK : IsCompact K) (hKV : K ⊆ V)
    {φ g : ℝ × GKEK.Phase d → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφK : tsupport φ ⊆ K)
    (hg : ContinuousOn g V) : Integrable (fun z => φ z * g z) volume := by
  have hsupp : Function.support (fun z => φ z * g z) ⊆ K := by
    exact (Function.support_mul_subset_left φ g).trans (subset_closure.trans hφK)
  have hcont : ContinuousOn (fun z => φ z * g z) K :=
    hφ.continuous.continuousOn.mul (hg.mono hKV)
  apply (integrableOn_iff_integrable_of_support_subset hsupp).mp
  exact hcont.integrableOn_compact hK

private theorem testedBalanceMomentumPartialContinuousOn' {d : ℕ}
    {V : Set (ℝ × GKEK.Phase d)} (hV : IsOpen V)
    (F : ℝ × GKEK.Phase d → GKEK.Pos d) (hF : ContDiffOn ℝ 1 F V) :
    ContinuousOn (fun z => ∑ i : Fin d,
      GKEK.spacetimeMomentumPartial (fun w => F w i) i z) V := by
  apply testedBalanceFiniteSumContinuousOn Finset.univ
  intro i hi
  have hproj : ContDiff ℝ 1 (fun x : GKEK.Pos d => x i) := by fun_prop
  have hFi : ContDiffOn ℝ 1 (fun z => F z i) V := by
    simpa only [Function.comp_def] using hproj.comp_contDiffOn hF
  exact testedBalanceMomentumPartialContinuousOn hV _ hFi i

/-- **The smooth convex limit step in the proof of the renormalization lemma**. Testing the
pointwise flux inequality against a nonnegative compactly supported test and integrating by parts
gives the smooth convex renormalized balance, including its momentum-gradient defect term. -/
theorem smooth_convex_tested_balance {d : ℕ} {V : Set (ℝ × GKEK.Phase d)}
    (hV : IsOpen V) {u R : ℝ × GKEK.Phase d → ℝ}
    {F : ℝ × GKEK.Phase d → GKEK.Pos d}
    (hu : ContDiffOn ℝ 1 u V) (hF : ContDiffOn ℝ 1 F V)
    (hR : ContinuousOn R V)
    (hbal : ∀ z ∈ V, GKEK.kineticTransport u z ≤
      (∑ i : Fin d, GKEK.spacetimeMomentumPartial (fun w => F w i) i z) + R z)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β) (hβpos : ∀ x, 0 ≤ deriv β x)
    {φ : ℝ × GKEK.Phase d → ℝ} (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (hφV : tsupport φ ⊆ V) (hφpos : ∀ z, 0 ≤ φ z) :
    -∫ z in V, β (u z) * GKEK.kineticTransport φ z ∂volume ≤
      -(∫ z in V, inner ℝ (deriv β (u z) • F z) (GKEK.gradP φ z) ∂volume) +
        (∫ z in V, (deriv β (u z) * R z) * φ z ∂volume) -
        (∫ z in V, (deriv (deriv β) (u z) * inner ℝ (F z) (GKEK.gradP u z)) *
          φ z ∂volume) := by
  classical
  let K : Set (ℝ × GKEK.Phase d) := tsupport φ
  let a : ℝ × GKEK.Phase d → ℝ := fun z => β (u z)
  let b : ℝ × GKEK.Phase d → ℝ := fun z => deriv β (u z)
  let b₂ : ℝ × GKEK.Phase d → ℝ := fun z => deriv (deriv β) (u z)
  let H : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => b z • F z
  have hK : IsCompact K := by
    change IsCompact (tsupport φ)
    exact hφ.2.isCompact
  have hKV : K ⊆ V := hφV
  have hβ₁ : ContDiff ℝ 1 β := hβ.of_le (by norm_num)
  have hβ' : ContDiff ℝ 1 (deriv β) := hβ.deriv'
  have ha : ContDiffOn ℝ 1 a V := by
    change ContDiffOn ℝ 1 (β ∘ u) V
    exact hβ₁.comp_contDiffOn hu
  have hb : ContDiffOn ℝ 1 b V := by
    change ContDiffOn ℝ 1 (deriv β ∘ u) V
    exact hβ'.comp_contDiffOn hu
  have hH : ContDiffOn ℝ 1 H V := by
    change ContDiffOn ℝ 1 (fun z => b z • F z) V
    exact hb.smul hF
  have hTa : ContinuousOn (GKEK.kineticTransport a) V :=
    testedBalanceKineticTransportContinuousOn hV a ha
  have hDivF : ContinuousOn (fun z => ∑ i : Fin d,
      GKEK.spacetimeMomentumPartial (fun w => F w i) i z) V :=
    testedBalanceMomentumPartialContinuousOn' hV F hF
  have hDivH : ContinuousOn (fun z => ∑ i : Fin d,
      GKEK.spacetimeMomentumPartial (fun w => H w i) i z) V :=
    testedBalanceMomentumPartialContinuousOn' hV H hH
  have hbCont : ContinuousOn b V := hb.continuousOn
  have hb₂Cont : ContinuousOn b₂ V := by
    change ContinuousOn (fun z => deriv (deriv β) (u z)) V
    exact hβ'.continuous_deriv_one.continuousOn.comp hu.continuousOn
      (by intro z hz; exact Set.mem_univ _)
  have hinnerFu : ContinuousOn (fun z => inner ℝ (F z) (GKEK.gradP u z)) V := by
    -- The momentum derivative of a C¹ function is continuous, component by component.
    have hgrad (i : Fin d) : ContinuousOn (fun z => GKEK.gradP u z i) V := by
      have hpartial := testedBalanceMomentumPartialContinuousOn hV u hu i
      apply hpartial.congr
      intro z hz
      exact testedBalanceGradPComponentEqPartial u z i
    have hp (i : Fin d) : ContinuousOn (fun z => F z i) V := by
      have hproj : ContDiff ℝ 1 (fun x : GKEK.Pos d => x i) := by fun_prop
      exact (hproj.comp_contDiffOn hF).continuousOn
    have hterm (i : Fin d) : ContinuousOn (fun z => F z i * GKEK.gradP u z i) V :=
      (hp i).mul (hgrad i)
    have hsum : ContinuousOn
        (fun z => ∑ i : Fin d, F z i * GKEK.gradP u z i) V := by
      apply testedBalanceFiniteSumContinuousOn Finset.univ
      intro i hi
      exact hterm i
    apply hsum.congr
    intro z hz
    exact testedBalanceInnerCoordinateExpansion (F z) (GKEK.gradP u z)
  have hsourceCont : ContinuousOn (fun z => b z * R z) V := hbCont.mul hR
  have hdissCont : ContinuousOn (fun z => b₂ z * inner ℝ (F z) (GKEK.gradP u z)) V :=
    hb₂Cont.mul hinnerFu
  have hweightedRhsCont : ContinuousOn
      (fun z => b z * (∑ i : Fin d,
        GKEK.spacetimeMomentumPartial (fun w => F w i) i z) + b z * R z) V :=
    (hbCont.mul hDivF).add hsourceCont
  have hpointwise (z : ℝ × GKEK.Phase d) (hz : z ∈ V) :
      GKEK.kineticTransport a z ≤
        b z * (∑ i : Fin d,
          GKEK.spacetimeMomentumPartial (fun w => F w i) i z) + b z * R z := by
    have huAt : ContDiffAt ℝ 1 u z := hu.contDiffAt (hV.mem_nhds hz)
    have hFAt : ContDiffAt ℝ 1 F z := hF.contDiffAt (hV.mem_nhds hz)
    have hchain := testedBalanceKineticChainRule z huAt hβ
    have hmul : b z * GKEK.kineticTransport u z ≤
        b z * ((∑ i : Fin d,
          GKEK.spacetimeMomentumPartial (fun w => F w i) i z) + R z) := by
      exact mul_le_mul_of_nonneg_left (hbal z hz) (hβpos (u z))
    calc
      GKEK.kineticTransport a z = deriv β (u z) * GKEK.kineticTransport u z := by
        simpa [a] using hchain
      _ ≤ deriv β (u z) *
          ((∑ i : Fin d, GKEK.spacetimeMomentumPartial
            (fun w => F w i) i z) + R z) := hmul
      _ = b z * (∑ i : Fin d,
          GKEK.spacetimeMomentumPartial (fun w => F w i) i z) + b z * R z := by
            dsimp [b]
            ring
  have hLInt : Integrable (fun z => φ z * GKEK.kineticTransport a z) volume := by
    exact testedBalanceIntegrableTestProduct hK hKV hφ.1 (by rfl) hTa
  have hRInt : Integrable (fun z => φ z *
      (b z * (∑ i : Fin d,
        GKEK.spacetimeMomentumPartial (fun w => F w i) i z) + b z * R z)) volume := by
    exact testedBalanceIntegrableTestProduct hK hKV hφ.1 (by rfl) hweightedRhsCont
  have hglobal : ∫ z, φ z * GKEK.kineticTransport a z ∂volume ≤
      ∫ z, φ z * (b z * (∑ i : Fin d,
        GKEK.spacetimeMomentumPartial (fun w => F w i) i z) + b z * R z) ∂volume := by
    apply integral_mono_ae hLInt hRInt
    filter_upwards with z
    by_cases hz : z ∈ V
    · exact mul_le_mul_of_nonneg_left (hpointwise z hz) (hφpos z)
    · have hφzero : φ z = 0 := by
        by_contra hne
        exact hz (hφV (subset_tsupport φ (Function.mem_support.mpr hne)))
      simp [hφzero]
  have hleftOff (z : ℝ × GKEK.Phase d) (hz : z ∉ V) :
      φ z * GKEK.kineticTransport a z = 0 := by
    have hφzero : φ z = 0 := by
      by_contra hne
      exact hz (hφV (subset_tsupport φ (Function.mem_support.mpr hne)))
    simp [hφzero]
  have hrightOff (z : ℝ × GKEK.Phase d) (hz : z ∉ V) :
      φ z * (b z * (∑ i : Fin d,
        GKEK.spacetimeMomentumPartial (fun w => F w i) i z) + b z * R z) = 0 := by
    have hφzero : φ z = 0 := by
      by_contra hne
      exact hz (hφV (subset_tsupport φ (Function.mem_support.mpr hne)))
    simp [hφzero]
  have hlocal : ∫ z in V, φ z * GKEK.kineticTransport a z ∂volume ≤
      ∫ z in V, φ z * (b z * (∑ i : Fin d,
        GKEK.spacetimeMomentumPartial (fun w => F w i) i z) + b z * R z) ∂volume := by
    calc
      _ = ∫ z, φ z * GKEK.kineticTransport a z ∂volume :=
        setIntegral_eq_integral_of_forall_compl_eq_zero hleftOff
      _ ≤ ∫ z, φ z * (b z * (∑ i : Fin d,
          GKEK.spacetimeMomentumPartial (fun w => F w i) i z) + b z * R z) ∂volume := hglobal
      _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero hrightOff).symm
  have htransport := GKEK.Internal.Regularity.kinetic_transport_integral_by_parts_on
    hV ha hφ hφV
  have hmomentum := GKEK.Internal.Regularity.momentum_divergence_integral_by_parts_on
    hV hH hφ hφV
  have hprod (z : ℝ × GKEK.Phase d) (hz : z ∈ V) :
      (∑ i : Fin d, GKEK.spacetimeMomentumPartial
        (fun w => H w i) i z) =
        b z * (∑ i : Fin d,
          GKEK.spacetimeMomentumPartial (fun w => F w i) i z) +
          b₂ z * inner ℝ (F z) (GKEK.gradP u z) := by
    dsimp [H, b, b₂]
    exact testedBalanceMomentumDivergenceProductRule u F hβ z
      (hu.contDiffAt (hV.mem_nhds hz)) (hF.contDiffAt (hV.mem_nhds hz))
  have hDivIntegrable : Integrable (fun z => φ z *
      (∑ i : Fin d, GKEK.spacetimeMomentumPartial (fun w => H w i) i z)) volume :=
    testedBalanceIntegrableTestProduct hK hKV hφ.1 (by rfl) hDivH
  have hSourceIntegrable : Integrable (fun z => φ z * (b z * R z)) volume :=
    testedBalanceIntegrableTestProduct hK hKV hφ.1 (by rfl) hsourceCont
  have hDissIntegrable : Integrable (fun z => φ z *
      (b₂ z * inner ℝ (F z) (GKEK.gradP u z))) volume :=
    testedBalanceIntegrableTestProduct hK hKV hφ.1 (by rfl) hdissCont
  have hDivOn : Integrable (fun z => φ z *
      (∑ i : Fin d, GKEK.spacetimeMomentumPartial (fun w => H w i) i z))
      (volume.restrict V) :=
    hDivIntegrable.mono_measure (Measure.restrict_le_self (μ := volume) (s := V))
  have hSourceOn : Integrable (fun z => φ z * (b z * R z)) (volume.restrict V) :=
    hSourceIntegrable.mono_measure (Measure.restrict_le_self (μ := volume) (s := V))
  have hDissOn : Integrable (fun z => φ z *
      (b₂ z * inner ℝ (F z) (GKEK.gradP u z))) (volume.restrict V) :=
    hDissIntegrable.mono_measure (Measure.restrict_le_self (μ := volume) (s := V))
  let divTerm : ℝ × GKEK.Phase d → ℝ := fun z =>
    φ z * (∑ i : Fin d, GKEK.spacetimeMomentumPartial (fun w => H w i) i z)
  let sourceTerm : ℝ × GKEK.Phase d → ℝ := fun z => φ z * (b z * R z)
  let dissTerm : ℝ × GKEK.Phase d → ℝ := fun z =>
    φ z * (b₂ z * inner ℝ (F z) (GKEK.gradP u z))
  have hsumOn :
      ∫ z in V, (divTerm + sourceTerm) z ∂volume =
        (∫ z in V, divTerm z ∂volume) + (∫ z in V, sourceTerm z ∂volume) := by
    simpa [divTerm, sourceTerm, Pi.add_apply] using
      (integral_add hDivOn hSourceOn)
  have hsubOn :
      ∫ z in V, ((divTerm + sourceTerm) z - dissTerm z) ∂volume =
        (∫ z in V, (divTerm + sourceTerm) z ∂volume) -
          (∫ z in V, dissTerm z ∂volume) := by
    simpa [divTerm, sourceTerm, dissTerm, Pi.add_apply, Pi.sub_apply] using
      (integral_sub (hDivOn.add hSourceOn) hDissOn)
  have hlinear :
      ∫ z, (divTerm z + sourceTerm z) - dissTerm z ∂(volume.restrict V) =
      (∫ z, φ z *
        (∑ i : Fin d, GKEK.spacetimeMomentumPartial (fun w => H w i) i z)
        ∂(volume.restrict V)) +
      (∫ z, φ z * (b z * R z) ∂(volume.restrict V)) -
      (∫ z, φ z * (b₂ z * inner ℝ (F z) (GKEK.gradP u z))
        ∂(volume.restrict V)) := by
    calc
      _ = (∫ z, (divTerm + sourceTerm) z ∂(volume.restrict V)) -
          (∫ z, dissTerm z ∂(volume.restrict V)) := by
            simpa [Pi.add_apply, Pi.sub_apply] using hsubOn
      _ = _ := by
        rw [hsumOn]
  have hsplit : ∫ z in V, φ z *
      (b z * (∑ i : Fin d,
        GKEK.spacetimeMomentumPartial (fun w => F w i) i z) + b z * R z) ∂volume =
      (∫ z in V, φ z *
        (∑ i : Fin d, GKEK.spacetimeMomentumPartial (fun w => H w i) i z) ∂volume) +
      (∫ z in V, φ z * (b z * R z) ∂volume) -
      (∫ z in V, φ z * (b₂ z * inner ℝ (F z) (GKEK.gradP u z)) ∂volume) := by
    calc
      _ = ∫ z in V,
          (φ z * (∑ i : Fin d,
            GKEK.spacetimeMomentumPartial (fun w => H w i) i z) +
            φ z * (b z * R z)) -
            φ z * (b₂ z * inner ℝ (F z) (GKEK.gradP u z)) ∂volume := by
              apply setIntegral_congr_fun hV.measurableSet
              intro z hz
              change φ z * (b z *
                  (∑ i : Fin d,
                    GKEK.spacetimeMomentumPartial (fun w => F w i) i z) +
                  b z * R z) =
                (φ z * (∑ i : Fin d,
                    GKEK.spacetimeMomentumPartial (fun w => H w i) i z) +
                  φ z * (b z * R z)) -
                  φ z * (b₂ z * inner ℝ (F z) (GKEK.gradP u z))
              have hdivprod := hprod z hz
              have hdiv : b z * (∑ i : Fin d,
                  GKEK.spacetimeMomentumPartial (fun w => F w i) i z) =
                  (∑ i : Fin d,
                    GKEK.spacetimeMomentumPartial (fun w => H w i) i z) -
                    b₂ z * inner ℝ (F z) (GKEK.gradP u z) := by
                linarith
              rw [hdiv]
              ring
      _ = _ := by
        change ∫ z, (divTerm z + sourceTerm z) - dissTerm z
            ∂(volume.restrict V) = _
        exact hlinear
  rw [htransport] at hlocal
  rw [hsplit, hmomentum] at hlocal
  simpa [a, b, b₂, mul_comm, mul_left_comm, mul_assoc] using hlocal

end GKEK.Internal.Regularity

end
