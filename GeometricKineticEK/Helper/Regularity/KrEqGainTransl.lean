/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrPropLocGainWholeSpaceApplications
public import GeometricKineticEK.Helper.Regularity.KrLemGroup

/-! # Localized position translation estimate -/

@[expose] public section

open MeasureTheory Set
open Filter TopologicalSpace
open scoped ContDiff ENNReal Topology

set_option linter.style.haveILetI false

namespace GKEK.Internal.Regularity

private def gainTransMap {d : ℕ} (z₀ : ℝ × GKEK.Phase d) :
    ℝ × GKEK.Phase d → ℝ × GKEK.Phase d :=
  fun z => GKEK.kolmogorovMul z₀ z

private def gainTransMapInv {d : ℕ} (z₀ : ℝ × GKEK.Phase d) :
    ℝ × GKEK.Phase d → ℝ × GKEK.Phase d :=
  fun z => GKEK.kolmogorovMul (GKEK.kolmogorovInv z₀) z

private theorem gainTransInvMulLeft {d : ℕ} (z₀ z : ℝ × GKEK.Phase d) :
    GKEK.kolmogorovMul (GKEK.kolmogorovInv z₀)
      (GKEK.kolmogorovMul z₀ z) = z := by
  ext
  · simp [GKEK.kolmogorovMul, GKEK.kolmogorovInv]
  · apply WithLp.ofLp_injective 2
    simp only [GKEK.kolmogorovMul, GKEK.kolmogorovInv, GKEK.Phase.mk,
      GKEK.Phase.q, WithLp.ofLp_fst, GKEK.Phase.p, WithLp.ofLp_snd,
      neg_add_cancel_left, smul_neg]
    apply Prod.ext
    · change -WithLp.fst z₀.2 + z₀.1 • WithLp.snd z₀.2 +
        (WithLp.fst z₀.2 + WithLp.fst z.2 + z.1 • WithLp.snd z₀.2) +
        -((z₀.1 + z.1) • WithLp.snd z₀.2) = WithLp.fst z.2
      module
    · rfl

private theorem gainTransMulInvLeft {d : ℕ} (z₀ z : ℝ × GKEK.Phase d) :
    GKEK.kolmogorovMul z₀
      (GKEK.kolmogorovMul (GKEK.kolmogorovInv z₀) z) = z := by
  ext
  · simp [GKEK.kolmogorovMul, GKEK.kolmogorovInv]
  · apply (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).injective
    simp only [GKEK.kolmogorovMul, GKEK.kolmogorovInv, GKEK.Phase.mk,
      GKEK.Phase.q, WithLp.ofLp_fst, GKEK.Phase.p, WithLp.ofLp_snd, smul_neg,
      add_neg_cancel_left, WithLp.linearEquiv_apply, AddEquiv.toEquiv_eq_coe,
      Equiv.toFun_as_coe, EquivLike.coe_coe, WithLp.addEquiv_apply]
    apply Prod.ext
    · change (WithLp.fst z₀.2 +
          (-WithLp.fst z₀.2 + z₀.1 • WithLp.snd z₀.2 + WithLp.fst z.2 +
            -(z.1 • WithLp.snd z₀.2)) +
          (-z₀.1 + z.1) • WithLp.snd z₀.2) = WithLp.fst z.2
      module
    · rfl

private def gainTransHomeomorph {d : ℕ} (z₀ : ℝ × GKEK.Phase d) :
    Homeomorph (ℝ × GKEK.Phase d) (ℝ × GKEK.Phase d) where
  toFun := gainTransMap z₀
  invFun := gainTransMapInv z₀
  left_inv := gainTransInvMulLeft z₀
  right_inv := gainTransMulInvLeft z₀
  continuous_toFun := by
    fun_prop [gainTransMap, GKEK.kolmogorovMul,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  continuous_invFun := by
    fun_prop [gainTransMapInv, GKEK.kolmogorovMul, GKEK.kolmogorovInv,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]

private theorem gainTransMeasurePreserving {d : ℕ} (z₀ : ℝ × GKEK.Phase d) :
    MeasurePreserving (gainTransMap z₀) volume volume := by
  let g : ℝ → GKEK.Phase d → GKEK.Phase d := fun t x =>
    GKEK.Phase.mk (z₀.2.q + t • z₀.2.p) z₀.2.p + x
  let F : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
    (z₀.1 + z.1, g z.1 z.2)
  have hprod : MeasurePreserving F
      ((volume : Measure ℝ).prod (volume : Measure (GKEK.Phase d)))
      ((volume : Measure ℝ).prod (volume : Measure (GKEK.Phase d))) := by
    refine MeasurePreserving.skew_product
      (MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) z₀.1)
      (by
        change Measurable (Function.uncurry (fun (t : ℝ) (x : GKEK.Phase d) =>
          GKEK.Phase.mk (z₀.2.q + t • z₀.2.p) z₀.2.p + x))
        fun_prop [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]) ?_
    exact Filter.Eventually.of_forall fun t =>
      (MeasureTheory.measurePreserving_add_left (volume : Measure (GKEK.Phase d))
        (GKEK.Phase.mk (z₀.2.q + t • z₀.2.p) z₀.2.p)).map_eq
  have hfun : gainTransMap z₀ = F := by
    funext z
    have hm := (GKEK.Internal.Regularity.groupLaw z₀ z).1
    change (GKEK.kolmogorovMul z₀ z) =
      (z₀.1 + z.1, GKEK.Phase.mk
        (z₀.2.q + z.1 • z₀.2.p) z₀.2.p + z.2)
    change GKEK.kolmogorovMul z₀ z = F z
    rw [hm]
    apply Prod.ext
    · rfl
    · apply WithLp.ofLp_injective 2
      simp only [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
        WithLp.ofLp_fst, WithLp.ofLp_snd]
      apply Prod.ext
      · change WithLp.fst z₀.2 + WithLp.fst z.2 +
          z.1 • WithLp.snd z₀.2 =
          (WithLp.fst z₀.2 + z.1 • WithLp.snd z₀.2) + WithLp.fst z.2
        module
      · rfl
  refine ⟨?_, ?_⟩
  · rw [hfun]
    change Measurable (fun z : ℝ × GKEK.Phase d =>
      (z₀.1 + z.1,
        GKEK.Phase.mk (z₀.2.q + z.1 • z₀.2.p) z₀.2.p + z.2))
    fun_prop [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  · rw [MeasureTheory.Measure.volume_eq_prod, hfun]
    exact hprod.map_eq

private theorem gainTransCylinderMeasurable {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) :
    MeasurableSet (GKEK.kineticCylinder r hr z₀) := by
  simp only [GKEK.kineticCylinder, Set.ofPred_and]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt (by fun_prop [GKEK.Phase.q]) measurable_const).inter
        (measurableSet_lt (by fun_prop [GKEK.Phase.p]) measurable_const)))

private theorem gainTransCylinderPreimage {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) :
    gainTransMap z₀ ⁻¹' GKEK.kineticCylinder r hr z₀ =
      GKEK.kineticCylinder r hr (0, GKEK.Phase.mk 0 0) := by
  ext z
  have hm := (GKEK.Internal.Regularity.groupLaw z₀ z).1
  simp only [gainTransMap, Set.mem_preimage, GKEK.kineticCylinder]
  rw [hm]
  simp only [GKEK.Phase.q, WithLp.ofLp_fst, GKEK.Phase.p, WithLp.ofLp_snd,
    GKEK.Phase.mk, WithLp.toLp_fst, WithLp.toLp_snd, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ht, htop, hq, hp⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · have hq' : WithLp.fst z₀.2 + WithLp.fst z.2 + z.1 • WithLp.snd z₀.2 -
          WithLp.fst z₀.2 - z.1 • WithLp.snd z₀.2 = WithLp.fst z.2 := by module
      have ht' : z₀.1 + z.1 - z₀.1 = z.1 := by ring
      rw [ht'] at hq
      rw [hq'] at hq
      simpa using hq
    · have hp' : WithLp.snd z₀.2 + WithLp.snd z.2 - WithLp.snd z₀.2 =
          WithLp.snd z.2 := by module
      rw [hp'] at hp
      simpa using hp
  · rintro ⟨ht, htop, hq, hp⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · have hq' : WithLp.fst z₀.2 + WithLp.fst z.2 + z.1 • WithLp.snd z₀.2 -
          WithLp.fst z₀.2 - z.1 • WithLp.snd z₀.2 = WithLp.fst z.2 := by module
      have ht' : z₀.1 + z.1 - z₀.1 = z.1 := by ring
      rw [ht']
      rw [hq']
      simpa using hq
    · have hp' : WithLp.snd z₀.2 + WithLp.snd z.2 - WithLp.snd z₀.2 =
          WithLp.snd z.2 := by module
      rw [hp']
      simpa using hp

private theorem gainTransOpenCylinderPreimage {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) :
    gainTransMap z₀ ⁻¹' GKEK.kineticOpenCylinder r hr z₀ =
      GKEK.kineticOpenCylinder r hr (0, GKEK.Phase.mk 0 0) := by
  ext z
  have hm := (GKEK.Internal.Regularity.groupLaw z₀ z).1
  simp only [gainTransMap, Set.mem_preimage, GKEK.kineticOpenCylinder]
  rw [hm]
  simp only [GKEK.Phase.q, WithLp.ofLp_fst, GKEK.Phase.p, WithLp.ofLp_snd,
    GKEK.Phase.mk, WithLp.toLp_fst, WithLp.toLp_snd, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ht, htop, hq, hp⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · have ht' : z₀.1 + z.1 - z₀.1 = z.1 := by ring
      rw [ht'] at hq
      have hq' : WithLp.fst z₀.2 + WithLp.fst z.2 + z.1 • WithLp.snd z₀.2 -
          WithLp.fst z₀.2 - z.1 • WithLp.snd z₀.2 = WithLp.fst z.2 := by module
      rw [hq'] at hq
      simpa using hq
    · have hp' : WithLp.snd z₀.2 + WithLp.snd z.2 - WithLp.snd z₀.2 =
          WithLp.snd z.2 := by module
      rw [hp'] at hp
      simpa using hp
  · rintro ⟨ht, htop, hq, hp⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · have ht' : z₀.1 + z.1 - z₀.1 = z.1 := by ring
      rw [ht']
      have hq' : WithLp.fst z₀.2 + WithLp.fst z.2 + z.1 • WithLp.snd z₀.2 -
          WithLp.fst z₀.2 - z.1 • WithLp.snd z₀.2 = WithLp.fst z.2 := by module
      rw [hq']
      simpa using hq
    · have hp' : WithLp.snd z₀.2 + WithLp.snd z.2 - WithLp.snd z₀.2 =
          WithLp.snd z.2 := by module
      rw [hp']
      simpa using hp

private theorem gainTransMapInvContDiff {d : ℕ} (z₀ : ℝ × GKEK.Phase d) :
    ContDiff ℝ ∞ (gainTransMapInv z₀) := by
  have hqcoord : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    have hqphase : ContDiff ℝ ∞ (fun x : GKEK.Phase d => x.q) := by
      change ContDiff ℝ ∞ (fun x : GKEK.Phase d => (WithLp.ofLp x).1)
      exact WithLp.contDiff_ofLp.fst
    change ContDiff ℝ ∞ ((fun x : GKEK.Phase d => x.q) ∘ Prod.snd)
    exact hqphase.comp contDiff_snd
  have hpcoord : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    have hpphase : ContDiff ℝ ∞ (fun x : GKEK.Phase d => x.p) := by
      change ContDiff ℝ ∞ (fun x : GKEK.Phase d => (WithLp.ofLp x).2)
      exact WithLp.contDiff_ofLp.snd
    change ContDiff ℝ ∞ ((fun x : GKEK.Phase d => x.p) ∘ Prod.snd)
    exact hpphase.comp contDiff_snd
  have hq : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      (GKEK.kolmogorovInv z₀).2.q + z.2.q + z.1 • (GKEK.kolmogorovInv z₀).2.p) := by
    have hsmul : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
        z.1 • (GKEK.kolmogorovInv z₀).2.p) := by fun_prop
    exact (contDiff_const.add hqcoord).add hsmul
  have hp : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      (GKEK.kolmogorovInv z₀).2.p + z.2.p) := by
    exact contDiff_const.add hpcoord
  have hphase : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      ((GKEK.kolmogorovInv z₀).2.q + z.2.q + z.1 • (GKEK.kolmogorovInv z₀).2.p,
        (GKEK.kolmogorovInv z₀).2.p + z.2.p)) := hq.prodMk hp
  have hphase' : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      GKEK.Phase.mk
        ((GKEK.kolmogorovInv z₀).2.q + z.2.q + z.1 • (GKEK.kolmogorovInv z₀).2.p)
        ((GKEK.kolmogorovInv z₀).2.p + z.2.p)) := by
    change ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => WithLp.toLp 2
      ((GKEK.kolmogorovInv z₀).2.q + z.2.q + z.1 • (GKEK.kolmogorovInv z₀).2.p,
        (GKEK.kolmogorovInv z₀).2.p + z.2.p))
    exact WithLp.contDiff_toLp.comp hphase
  have htime : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      (GKEK.kolmogorovInv z₀).1 + z.1) := by fun_prop
  change ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
    ((GKEK.kolmogorovInv z₀).1 + z.1, GKEK.Phase.mk
      ((GKEK.kolmogorovInv z₀).2.q + z.2.q + z.1 • (GKEK.kolmogorovInv z₀).2.p)
      ((GKEK.kolmogorovInv z₀).2.p + z.2.p)))
  exact htime.prodMk hphase'

private theorem gainTransTest {d : ℕ} (z₀ : ℝ × GKEK.Phase d)
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) :
    GKEK.IsSmoothCompactTimePhaseTest (fun z => φ (gainTransMapInv z₀ z)) ∧
      tsupport (fun z => φ (gainTransMapInv z₀ z)) =
        gainTransMap z₀ '' tsupport φ := by
  rcases hφ with ⟨hφsmooth, hφcompact⟩
  let H := gainTransHomeomorph z₀
  have hsupport : Function.support (fun z => φ (H.symm z)) =
      gainTransMap z₀ '' Function.support φ := by
    ext z
    change (φ (H.symm z) ≠ 0) ↔ ∃ x, φ x ≠ 0 ∧ gainTransMap z₀ x = z
    constructor
    · intro hz
      exact ⟨H.symm z, hz, by change H (H.symm z) = z; exact H.apply_symm_apply z⟩
    · rintro ⟨x, hx, hxz⟩
      rw [← hxz]
      have hleft : H.symm (gainTransMap z₀ x) = x := by
        change gainTransMapInv z₀ (gainTransMap z₀ x) = x
        exact gainTransInvMulLeft z₀ x
      rw [hleft]
      exact hx
  have htsupport : tsupport (fun z => φ (H.symm z)) =
      gainTransMap z₀ '' tsupport φ := by
    calc
      tsupport (fun z => φ (H.symm z)) =
          closure (Function.support (fun z => φ (H.symm z)) : Set (ℝ × GKEK.Phase d)) := rfl
      _ = closure (gainTransMap z₀ '' Function.support φ) := by rw [hsupport]
      _ = gainTransMap z₀ '' closure (Function.support φ) :=
        H.image_closure (Function.support φ) |>.symm
      _ = gainTransMap z₀ '' tsupport φ := rfl
  refine ⟨?_, htsupport⟩
  constructor
  · exact hφsmooth.comp (gainTransMapInvContDiff z₀)
  · change HasCompactSupport (fun z => φ (H.symm z))
    rw [HasCompactSupport, htsupport]
    exact hφcompact.image H.continuous

private theorem gainTransPartialGradP {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d) :
    GKEK.gradP φ z i = GKEK.spacetimeMomentumPartial φ i z := by
  change gradient (fun p => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p i =
    fderiv ℝ (fun p => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p
      (EuclideanSpace.single i 1)
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right]
  simp

private theorem gainTransMomentumPartial {d : ℕ}
    (z₀ : ℝ × GKEK.Phase d) (φ : ℝ × GKEK.Phase d → ℝ)
    (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) (z : ℝ × GKEK.Phase d)
    (i : Fin d) :
    GKEK.spacetimeMomentumPartial
        (fun y => φ (gainTransMapInv z₀ y)) i (gainTransMap z₀ z) =
      GKEK.spacetimeMomentumPartial φ i z := by
  let ψ := fun y => φ (gainTransMapInv z₀ y)
  have hφeq : φ = fun y => ψ (gainTransMap z₀ y) := by
    funext y
    change φ y = φ (gainTransMapInv z₀ (gainTransMap z₀ y))
    have hinv : gainTransMapInv z₀ (gainTransMap z₀ y) = y := by
      simpa [gainTransMap, gainTransMapInv] using gainTransInvMulLeft z₀ y
    exact (congrArg φ hinv).symm
  have hψ := (gainTransTest z₀ φ hφ).1.1
  have hψtwo : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have hgrad := (GKEK.Internal.Regularity.groupLeftInvariance z₀ ψ hψtwo).1 z
  have hgradEq : GKEK.gradP φ z = GKEK.gradP ψ (gainTransMap z₀ z) := by
    rw [hφeq]
    exact hgrad.2.1
  calc
    GKEK.spacetimeMomentumPartial ψ i (gainTransMap z₀ z) =
        GKEK.gradP ψ (gainTransMap z₀ z) i :=
          (gainTransPartialGradP ψ (gainTransMap z₀ z) i).symm
    _ = GKEK.gradP φ z i := congrArg (fun g : GKEK.Pos d => g i) hgradEq.symm
    _ = GKEK.spacetimeMomentumPartial φ i z := gainTransPartialGradP φ z i

private theorem gainTransCoefficientClass {d : ℕ}
    (z₀ : ℝ × GKEK.Phase d) (lam Λ : ℝ)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S : ℝ × GKEK.Phase d → ℝ)
    (hcoef : CoefficientClass lam Λ A B S) :
    CoefficientClass lam Λ (fun z => A (gainTransMap z₀ z))
      (fun z => B (gainTransMap z₀ z)) (fun z => S (gainTransMap z₀ z)) := by
  rcases hcoef with ⟨hlam, hlamΛ, hA, hB, hS, hprops, hSbound⟩
  let H := gainTransHomeomorph z₀
  have hMP := gainTransMeasurePreserving z₀
  have hSglobal : MemLp S ⊤ volume := by
    simpa [GKEK.EssentiallyBoundedOn] using hSbound
  have hScomp : MemLp (fun z => S (gainTransMap z₀ z)) ⊤ volume := by
    simpa only [Function.comp_def] using hSglobal.comp_measurePreserving hMP
  refine ⟨hlam, hlamΛ, ?_, ?_, ?_, ?_, ?_⟩
  · exact hA.comp H.continuous_toFun.measurable
  · exact hB.comp H.continuous_toFun.measurable
  · exact hS.comp H.continuous_toFun.measurable
  · simpa only [Function.comp_def] using hMP.quasiMeasurePreserving.ae hprops
  · change MemLp (fun z => S (gainTransMap z₀ z)) ⊤
      (volume.restrict Set.univ)
    simpa using hScomp

private theorem gainTransWeakGradientOn {d : ℕ}
    (z₀ : ℝ × GKEK.Phase d) (U : Set (ℝ × GKEK.Phase d))
    (f : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn U f G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn (gainTransMap z₀ ⁻¹' U)
      (fun z => f (gainTransMap z₀ z)) (fun z => G (gainTransMap z₀ z)) := by
  rcases hweak with ⟨hU, hGmeas, hfLoc, hGLoc, hIBP⟩
  let Φ := gainTransMap z₀
  let H := gainTransHomeomorph z₀
  have hMP := gainTransMeasurePreserving z₀
  let hEmb : MeasurableEmbedding Φ := H.measurableEmbedding
  have hUpreopen : IsOpen (Φ ⁻¹' U) := hU.preimage H.continuous_toFun
  have hMPU := hMP.restrict_preimage hU.measurableSet
  have hGmeas' : AEStronglyMeasurable (fun z => G (Φ z))
      (volume.restrict (Φ ⁻¹' U)) := by
    change AEStronglyMeasurable (G ∘ Φ) (volume.restrict (Φ ⁻¹' U))
    exact hGmeas.comp_quasiMeasurePreserving hMPU.quasiMeasurePreserving
  have hfLoc' : GKEK.LocallyMemLpOn volume (Φ ⁻¹' U) (fun z => f (Φ z)) := by
    intro K hK hKU
    let P := Φ '' K
    have hPcompact : IsCompact P := hK.image H.continuous_toFun
    have hPsub : P ⊆ U := by
      rintro y ⟨x, hx, rfl⟩
      exact hKU hx
    have hpreP : Φ ⁻¹' P = K := by
      ext x
      constructor
      · rintro ⟨y, hy, hxy⟩
        have hEq : y = x := H.injective hxy
        simpa [P, hEq] using hy
      · intro hx
        exact ⟨x, hx, rfl⟩
    have hMPK := hMP.restrict_preimage hPcompact.measurableSet
    have hmem := (hfLoc P hPcompact hPsub).comp_measurePreserving hMPK
    simpa [Φ, hpreP, Function.comp_def] using hmem
  have hGLoc' : GKEK.LocallyMemLpOn volume (Φ ⁻¹' U) (fun z => G (Φ z)) := by
    intro K hK hKU
    let P := Φ '' K
    have hPcompact : IsCompact P := hK.image H.continuous_toFun
    have hPsub : P ⊆ U := by
      rintro y ⟨x, hx, rfl⟩
      exact hKU hx
    have hpreP : Φ ⁻¹' P = K := by
      ext x
      constructor
      · rintro ⟨y, hy, hxy⟩
        have hEq : y = x := H.injective hxy
        simpa [P, hEq] using hy
      · intro hx
        exact ⟨x, hx, rfl⟩
    have hMPK := hMP.restrict_preimage hPcompact.measurableSet
    have hmem := (hGLoc P hPcompact hPsub).comp_measurePreserving hMPK
    simpa [Φ, hpreP, Function.comp_def] using hmem
  refine ⟨hUpreopen, hGmeas', hfLoc', hGLoc', ?_⟩
  intro φ hφ hφU i
  let ψ := fun y => φ (gainTransMapInv z₀ y)
  have htest := gainTransTest z₀ φ hφ
  have hψtest : GKEK.IsSmoothCompactTimePhaseTest ψ := by
    simpa [ψ] using htest.1
  have hψsupport : tsupport ψ = Φ '' tsupport φ := by
    simpa [ψ, Φ] using htest.2
  have hψU : tsupport ψ ⊆ U := by
    rw [hψsupport]
    rintro y ⟨x, hx, rfl⟩
    exact hφU hx
  have hψeval : ∀ z, ψ (Φ z) = φ z := by
    intro z
    have hinv : gainTransMapInv z₀ (gainTransMap z₀ z) = z := by
      simpa [gainTransMap, gainTransMapInv] using gainTransInvMulLeft z₀ z
    change φ (gainTransMapInv z₀ (gainTransMap z₀ z)) = φ z
    rw [hinv]
  have hpartial (z : ℝ × GKEK.Phase d) :
      GKEK.spacetimeMomentumPartial ψ i (Φ z) =
        GKEK.spacetimeMomentumPartial φ i z :=
    gainTransMomentumPartial z₀ φ hφ z i
  have hleft :
      (∫ z in Φ ⁻¹' U, f (Φ z) * GKEK.spacetimeMomentumPartial φ i z ∂volume) =
        ∫ y in U, f y * GKEK.spacetimeMomentumPartial ψ i y ∂volume := by
    calc
      _ = ∫ z in Φ ⁻¹' U, f (Φ z) *
          GKEK.spacetimeMomentumPartial ψ i (Φ z) ∂volume := by
            apply setIntegral_congr_fun hUpreopen.measurableSet
            intro z hz
            change f (Φ z) * GKEK.spacetimeMomentumPartial φ i z =
              f (Φ z) * GKEK.spacetimeMomentumPartial ψ i (Φ z)
            rw [← hpartial z]
      _ = _ := by
        change (∫ z, (fun y => f y * GKEK.spacetimeMomentumPartial ψ i y) (Φ z)
          ∂(volume.restrict (Φ ⁻¹' U))) = _
        exact hMPU.integral_comp hEmb
          (fun y => f y * GKEK.spacetimeMomentumPartial ψ i y)
  have hright :
      (∫ z in Φ ⁻¹' U, G (Φ z) i * φ z ∂volume) =
        ∫ y in U, G y i * ψ y ∂volume := by
    calc
      _ = ∫ z in Φ ⁻¹' U, G (Φ z) i * ψ (Φ z) ∂volume := by
            apply setIntegral_congr_fun hUpreopen.measurableSet
            intro z hz
            change G (Φ z) i * φ z = G (Φ z) i * ψ (Φ z)
            rw [← hψeval z]
      _ = _ := by
        change (∫ z, (fun y => G y i * ψ y) (Φ z)
          ∂(volume.restrict (Φ ⁻¹' U))) = _
        exact hMPU.integral_comp hEmb (fun y => G y i * ψ y)
  have hIBP' := hIBP ψ hψtest hψU i
  change (∫ z in Φ ⁻¹' U, f (Φ z) *
      GKEK.spacetimeMomentumPartial φ i z ∂volume) =
    -∫ z in Φ ⁻¹' U, G (Φ z) i * φ z ∂volume
  rw [hleft, hright]
  exact hIBP'

private theorem gainTransWeakSubsolutionOn {d : ℕ}
    (z₀ : ℝ × GKEK.Phase d) (U : Set (ℝ × GKEK.Phase d))
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ)
    (hsub : GKEK.IsWeakSubsolution U A B S f) :
    GKEK.IsWeakSubsolution (gainTransMap z₀ ⁻¹' U)
      (fun z => A (gainTransMap z₀ z)) (fun z => B (gainTransMap z₀ z))
      (fun z => S (gainTransMap z₀ z)) (fun z => f (gainTransMap z₀ z)) := by
  rcases hsub with ⟨G, hG, hineq⟩
  have hG' := gainTransWeakGradientOn z₀ U f G hG
  let Φ := gainTransMap z₀
  let H := gainTransHomeomorph z₀
  have hMPU := (gainTransMeasurePreserving z₀).restrict_preimage hG.1.measurableSet
  let hEmb : MeasurableEmbedding Φ := H.measurableEmbedding
  refine ⟨fun z => G (Φ z), hG', ?_⟩
  intro φ hφ hφU hφnonneg
  let ψ := fun y => φ (gainTransMapInv z₀ y)
  have htest := gainTransTest z₀ φ hφ
  have hψtest : GKEK.IsSmoothCompactTimePhaseTest ψ := by
    simpa [ψ] using htest.1
  have hψsupport : tsupport ψ = Φ '' tsupport φ := by
    simpa [ψ, Φ] using htest.2
  have hψU : tsupport ψ ⊆ U := by
    rw [hψsupport]
    rintro y ⟨x, hx, rfl⟩
    exact hφU hx
  have hψeval : ∀ z, ψ (Φ z) = φ z := by
    intro z
    have hinv : gainTransMapInv z₀ (gainTransMap z₀ z) = z := by
      simpa [gainTransMap, gainTransMapInv] using gainTransInvMulLeft z₀ z
    change φ (gainTransMapInv z₀ (gainTransMap z₀ z)) = φ z
    rw [hinv]
  have hψnonneg : ∀ y, 0 ≤ ψ y := by
    intro y
    exact hφnonneg (gainTransMapInv z₀ y)
  have hψtwo : ContDiff ℝ 2 ψ := hψtest.1.of_le (by norm_num)
  have hOp := (GKEK.Internal.Regularity.groupLeftInvariance z₀ ψ hψtwo).1
  have hφeq : φ = fun y => ψ (Φ y) := by
    funext y
    have hinv : gainTransMapInv z₀ (gainTransMap z₀ y) = y := by
      simpa [gainTransMap, gainTransMapInv] using gainTransInvMulLeft z₀ y
    change φ y = φ (gainTransMapInv z₀ (gainTransMap z₀ y))
    exact (congrArg φ hinv).symm
  have htransport (z : ℝ × GKEK.Phase d) :
      GKEK.kineticTransport φ z = GKEK.kineticTransport ψ (Φ z) := by
    rw [hφeq]
    simpa [Φ, gainTransMap] using (hOp z).1
  have hgrad (z : ℝ × GKEK.Phase d) :
      GKEK.gradP φ z = GKEK.gradP ψ (Φ z) := by
    rw [hφeq]
    simpa [Φ, gainTransMap] using (hOp z).2.1
  have hT :
      (∫ z in Φ ⁻¹' U, f (Φ z) * GKEK.kineticTransport φ z ∂volume) =
        ∫ y in U, f y * GKEK.kineticTransport ψ y ∂volume := by
    calc
      _ = ∫ z in Φ ⁻¹' U, f (Φ z) * GKEK.kineticTransport ψ (Φ z) ∂volume := by
            apply setIntegral_congr_fun hG'.1.measurableSet
            intro z hz
            change f (Φ z) * GKEK.kineticTransport φ z =
              f (Φ z) * GKEK.kineticTransport ψ (Φ z)
            rw [htransport z]
      _ = _ := by
        change (∫ z, (fun y => f y * GKEK.kineticTransport ψ y) (Φ z)
          ∂(volume.restrict (Φ ⁻¹' U))) = _
        exact hMPU.integral_comp hEmb (fun y => f y * GKEK.kineticTransport ψ y)
  have hD :
      (∫ z in Φ ⁻¹' U, inner ℝ (A (Φ z) (G (Φ z))) (GKEK.gradP φ z) ∂volume) =
        ∫ y in U, inner ℝ (A y (G y)) (GKEK.gradP ψ y) ∂volume := by
    calc
      _ = ∫ z in Φ ⁻¹' U,
          inner ℝ (A (Φ z) (G (Φ z))) (GKEK.gradP ψ (Φ z)) ∂volume := by
            apply setIntegral_congr_fun hG'.1.measurableSet
            intro z hz
            change inner ℝ (A (Φ z) (G (Φ z))) (GKEK.gradP φ z) =
              inner ℝ (A (Φ z) (G (Φ z))) (GKEK.gradP ψ (Φ z))
            rw [hgrad z]
      _ = _ := by
        change (∫ z, (fun y => inner ℝ (A y (G y)) (GKEK.gradP ψ y)) (Φ z)
          ∂(volume.restrict (Φ ⁻¹' U))) = _
        exact hMPU.integral_comp hEmb
          (fun y => inner ℝ (A y (G y)) (GKEK.gradP ψ y))
  have hR :
      (∫ z in Φ ⁻¹' U,
        (inner ℝ (B (Φ z)) (G (Φ z)) + S (Φ z)) * φ z ∂volume) =
        ∫ y in U, (inner ℝ (B y) (G y) + S y) * ψ y ∂volume := by
    calc
      _ = ∫ z in Φ ⁻¹' U,
          (inner ℝ (B (Φ z)) (G (Φ z)) + S (Φ z)) * ψ (Φ z) ∂volume := by
            apply setIntegral_congr_fun hG'.1.measurableSet
            intro z hz
            change (inner ℝ (B (Φ z)) (G (Φ z)) + S (Φ z)) * φ z =
              (inner ℝ (B (Φ z)) (G (Φ z)) + S (Φ z)) * ψ (Φ z)
            rw [← hψeval z]
      _ = _ := by
        change (∫ z, (fun y => (inner ℝ (B y) (G y) + S y) * ψ y) (Φ z)
          ∂(volume.restrict (Φ ⁻¹' U))) = _
        exact hMPU.integral_comp hEmb
          (fun y => (inner ℝ (B y) (G y) + S y) * ψ y)
  have hsource := hineq ψ hψtest hψU hψnonneg
  change -∫ z in Φ ⁻¹' U, f (Φ z) * GKEK.kineticTransport φ z ∂volume ≤
    -∫ z in Φ ⁻¹' U, inner ℝ (A (Φ z) (G (Φ z))) (GKEK.gradP φ z) ∂volume +
      ∫ z in Φ ⁻¹' U,
        (inner ℝ (B (Φ z)) (G (Φ z)) + S (Φ z)) * φ z ∂volume
  rw [hT, hD, hR]
  exact hsource

private def gainTransPositionShift {d : ℕ} (a : GKEK.Pos d)
    (z : ℝ × GKEK.Phase d) : ℝ × GKEK.Phase d :=
  (z.1, GKEK.Phase.mk (z.2.q + a) z.2.p)

private theorem gainTransPositionShiftContinuous {d : ℕ} (a : GKEK.Pos d) :
    Continuous (gainTransPositionShift a) := by
  fun_prop [gainTransPositionShift, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]

private theorem gainTransPositionShiftMeasurePreserving {d : ℕ} (a : GKEK.Pos d) :
    MeasurePreserving (gainTransPositionShift a) volume volume := by
  have hphase (x : GKEK.Phase d) :
      GKEK.Phase.mk (x.q + a) x.p = GKEK.Phase.mk a 0 + x := by
    apply WithLp.ofLp_injective
    simp only [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
      WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.ofLp_add]
    apply Prod.ext
    · change x.q + a = a + x.q
      abel
    · change x.p = 0 + x.p
      simp
  have hfun : gainTransPositionShift a =
      Prod.map id (fun x : GKEK.Phase d => GKEK.Phase.mk a 0 + x) := by
    funext z
    apply Prod.ext
    · rfl
    · exact hphase z.2
  rw [hfun, Measure.volume_eq_prod]
  exact MeasurePreserving.prod (MeasurePreserving.id (volume : Measure ℝ))
    (MeasureTheory.measurePreserving_add_left (volume : Measure (GKEK.Phase d))
      (GKEK.Phase.mk a 0))

private theorem gainTransMapPositionShift {d : ℕ} (z₀ : ℝ × GKEK.Phase d)
    (a : GKEK.Pos d) (z : ℝ × GKEK.Phase d) :
    gainTransMap z₀ (gainTransPositionShift a z) =
      gainTransPositionShift a (gainTransMap z₀ z) := by
  apply Prod.ext
  · rfl
  · apply WithLp.ofLp_injective
    simp only [gainTransMap, gainTransPositionShift, GKEK.kolmogorovMul,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_fst,
      WithLp.ofLp_snd]
    apply Prod.ext
    · change WithLp.fst z₀.2 + (WithLp.fst z.2 + a) +
        z.1 • WithLp.snd z₀.2 =
        (WithLp.fst z₀.2 + WithLp.fst z.2 + z.1 • WithLp.snd z₀.2) + a
      abel
    · rfl

private theorem gainTransOverlapPreimage {d : ℕ} (z₀ : ℝ × GKEK.Phase d)
    (r : ℝ) (hr : 0 < r) (a : GKEK.Pos d) :
    gainTransMap z₀ ⁻¹' {z | z ∈ GKEK.kineticCylinder r hr z₀ ∧
        gainTransPositionShift a z ∈ GKEK.kineticCylinder r hr z₀} =
      {z | z ∈ GKEK.kineticCylinder r hr (0, GKEK.Phase.mk 0 0) ∧
        gainTransPositionShift a z ∈ GKEK.kineticCylinder r hr
          (0, GKEK.Phase.mk 0 0)} := by
  ext z
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [← gainTransMapPositionShift z₀ a z]
  have hQ := gainTransCylinderPreimage r hr z₀
  change (z ∈ gainTransMap z₀ ⁻¹' GKEK.kineticCylinder r hr z₀ ∧
      gainTransPositionShift a z ∈ gainTransMap z₀ ⁻¹'
        GKEK.kineticCylinder r hr z₀) ↔ _
  rw [hQ]

private theorem gainTransCylinderSubset {d : ℕ} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (z₀ : ℝ × GKEK.Phase d) :
    GKEK.kineticCylinder r hr z₀ ⊆
      GKEK.kineticCylinder R (lt_trans hr hrR) z₀ := by
  intro z hz
  rcases hz with ⟨ht, ht0, hq, hp⟩
  refine ⟨?_, ht0, ?_, ?_⟩
  · nlinarith
  · exact lt_of_lt_of_le hq (by gcongr)
  · exact lt_of_lt_of_le hp (by linarith)

private theorem gainTransTimeZeroNull {d : ℕ} :
    volume {z : ℝ × GKEK.Phase d | z.1 = 0} = 0 := by
  have hset : {z : ℝ × GKEK.Phase d | z.1 = 0} =
      ({0} : Set ℝ) ×ˢ Set.univ := by
    ext z
    simp
  rw [hset, Measure.volume_eq_prod, Measure.prod_prod]
  simp

private theorem gainTransPositionShift_zero {d : ℕ} (a : GKEK.Pos d)
    (ha : a = 0) (z : ℝ × GKEK.Phase d) :
    gainTransPositionShift a z = z := by
  subst a
  have hphase : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
    apply WithLp.ofLp_injective
    rfl
  simp only [gainTransPositionShift, add_zero]
  exact Prod.ext rfl hphase

/-- The localized position-translation estimate. -/
theorem localizedTranslationEstimate {d : ℕ} (lam Λ : ℝ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (R : ℝ) (_hR : 0 < R),
      ∃ C_R : ℝ, 0 < C_R ∧ (R ≤ 1 → C_R ≤ C₀) ∧
        ∀ (r : ℝ) (hr : 0 < r) (hrR : r < R),
          ∀ z₀ : ℝ × GKEK.Phase d,
            ∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
              (B : ℝ × GKEK.Phase d → GKEK.Pos d)
              (S f : ℝ × GKEK.Phase d → ℝ),
              CoefficientClass lam Λ A B S →
              GKEK.IsKineticCylinderH R (lt_trans hr hrR) z₀ f →
              GKEK.IsWeakSubsolution
                (GKEK.kineticOpenCylinder R (lt_trans hr hrR) z₀) A B S f →
              (∀ᵐ z ∂volume.restrict
                (GKEK.kineticCylinder R (lt_trans hr hrR) z₀), 0 ≤ f z) →
              ∀ a : GKEK.Pos d, ‖a‖ ≤ 1 →
                let Qr : Set (ℝ × GKEK.Phase d) :=
                  GKEK.kineticCylinder r hr z₀
                let QR : Set (ℝ × GKEK.Phase d) :=
                  GKEK.kineticCylinder R (lt_trans hr hrR) z₀
                let Qra : Set (ℝ × GKEK.Phase d) :=
                  {z | z ∈ Qr ∧
                    (z.1, GKEK.Phase.mk (z.2.q + a) z.2.p) ∈ Qr}
                let Cprime : ℝ :=
                  (1 + (R - r)⁻¹) *
                    (1 + (R - r)⁻¹ ^ 2 + R / ((R - r) * r ^ 2) +
                      1 / ((R - r) * r))
                ∫ z in Qra,
                    |f (z.1, GKEK.Phase.mk (z.2.q + a) z.2.p) - f z| ∂volume ≤
                  C_R * ‖a‖ ^ (1 / 3 : ℝ) * R ^ (2 * d + 1) * Cprime *
                    ((eLpNorm f 2 (volume.restrict QR)).toReal +
                      (eLpNorm S 2 (volume.restrict QR)).toReal) := by
  classical
  by_cases hd : d = 0
  · subst d
    refine ⟨1, by norm_num, ?_⟩
    intro R _hR
    refine ⟨1, by norm_num, ?_, ?_⟩
    · intro _
      norm_num
    · intro r hr hrR z₀ A B S f hcoef hH hsub hnonneg a ha
      have ha0 : a = 0 := Subsingleton.elim _ _
      have hpair0 : ∀ z : ℝ × GKEK.Phase 0,
          (z.1, GKEK.Phase.mk z.2.q z.2.p) = z := by
        intro z
        apply Prod.ext rfl
        apply WithLp.ofLp_injective
        rfl
      simp [ha0, hpair0]
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    obtain ⟨C₀a, hC₀a, hApplications⟩ :=
      localizedWholeSpaceApplications hdpos lam Λ
    refine ⟨C₀a ^ 2, by positivity, ?_⟩
    intro R _hR
    obtain ⟨C_Ra, hC_Ra, hC_Rasmall, hApplicationsR⟩ :=
      hApplications R _hR
    refine ⟨C_Ra ^ 2, by positivity, ?_, ?_⟩
    · intro hRsmall
      have hle := hC_Rasmall hRsmall
      nlinarith [sq_nonneg (C₀a - C_Ra)]
    · intro r hr hrR z₀ A B S f hcoef hH hsub hnonneg a ha
      let Φ := gainTransMap z₀
      let Qr := GKEK.kineticCylinder (d := d) r hr z₀
      let QR := GKEK.kineticCylinder (d := d) R (lt_trans hr hrR) z₀
      let Qr₀ := GKEK.kineticCylinder (d := d) r hr
        (0, GKEK.Phase.mk 0 0)
      let QR₀ := GKEK.kineticCylinder (d := d) R (lt_trans hr hrR)
        (0, GKEK.Phase.mk 0 0)
      let Qra := {z | z ∈ Qr ∧ gainTransPositionShift a z ∈ Qr}
      let Qra₀ := {z | z ∈ Qr₀ ∧ gainTransPositionShift a z ∈ Qr₀}
      let Cprime : ℝ := (1 + (R - r)⁻¹) *
        (1 + (R - r)⁻¹ ^ 2 + R / ((R - r) * r ^ 2) +
          1 / ((R - r) * r))
      let fc : ℝ × GKEK.Phase d → ℝ := fun z => f (Φ z)
      let Ac : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d :=
        fun z => A (Φ z)
      let Bc : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => B (Φ z)
      let Sc : ℝ × GKEK.Phase d → ℝ := fun z => S (Φ z)
      have hQrMeas : MeasurableSet Qr :=
        gainTransCylinderMeasurable r hr z₀
      have hQRMeas : MeasurableSet QR :=
        gainTransCylinderMeasurable R (lt_trans hr hrR) z₀
      have hQr₀Meas : MeasurableSet Qr₀ :=
        gainTransCylinderMeasurable r hr (0, GKEK.Phase.mk 0 0)
      have hQR₀Meas : MeasurableSet QR₀ :=
        gainTransCylinderMeasurable R (lt_trans hr hrR)
          (0, GKEK.Phase.mk 0 0)
      have hQraMeas : MeasurableSet Qra := by
        dsimp [Qra]
        exact hQrMeas.inter (hQrMeas.preimage
          (gainTransPositionShiftContinuous a).measurable)
      have hQra₀Meas : MeasurableSet Qra₀ := by
        dsimp [Qra₀]
        exact hQr₀Meas.inter (hQr₀Meas.preimage
          (gainTransPositionShiftContinuous a).measurable)
      have hMPQR := (gainTransMeasurePreserving z₀).restrict_preimage hQRMeas
      have hcoefc : CoefficientClass lam Λ Ac Bc Sc := by
        simpa [Ac, Bc, Sc, Φ] using gainTransCoefficientClass z₀ lam Λ A B S hcoef
      rcases hH with ⟨G, hfH, hGH, hweakG⟩
      have hfcH : MemLp fc 2 (volume.restrict QR₀) := by
        have h := hfH.comp_measurePreserving hMPQR
        change MemLp (f ∘ gainTransMap z₀) 2
          (volume.restrict (gainTransMap z₀ ⁻¹' QR)) at h
        rw [gainTransCylinderPreimage R (lt_trans hr hrR) z₀] at h
        change MemLp (f ∘ gainTransMap z₀) 2 (volume.restrict QR₀)
        exact h
      have hGcH : MemLp (fun z => G (Φ z)) 2
          (volume.restrict QR₀) := by
        have h := hGH.comp_measurePreserving hMPQR
        change MemLp (G ∘ gainTransMap z₀) 2
          (volume.restrict (gainTransMap z₀ ⁻¹' QR)) at h
        rw [gainTransCylinderPreimage R (lt_trans hr hrR) z₀] at h
        change MemLp (G ∘ gainTransMap z₀) 2 (volume.restrict QR₀)
        exact h
      have hweakc := gainTransWeakGradientOn z₀
        (GKEK.kineticOpenCylinder R (lt_trans hr hrR) z₀) f G hweakG
      have hweakc' : GKEK.HasWeakMomentumGradientSpacetimeOn
          (GKEK.kineticOpenCylinder R (lt_trans hr hrR)
            (0, GKEK.Phase.mk 0 0)) fc (fun z => G (Φ z)) := by
        simpa [fc, gainTransOpenCylinderPreimage] using hweakc
      have hHc : GKEK.IsKineticCylinderH R (lt_trans hr hrR)
          (0, GKEK.Phase.mk 0 0) fc := ⟨fun z => G (Φ z), hfcH, hGcH, hweakc'⟩
      have hsubc := gainTransWeakSubsolutionOn z₀
        (GKEK.kineticOpenCylinder R (lt_trans hr hrR) z₀) A B S f hsub
      have hsubc' : GKEK.IsWeakSubsolution
          (GKEK.kineticOpenCylinder R (lt_trans hr hrR)
            (0, GKEK.Phase.mk 0 0)) Ac Bc Sc fc := by
        simpa [Ac, Bc, Sc, fc, gainTransOpenCylinderPreimage] using hsubc
      have hnonnegc : ∀ᵐ z ∂volume.restrict QR₀, 0 ≤ fc z := by
        have h := hMPQR.quasiMeasurePreserving.ae hnonneg
        change ∀ᵐ z ∂volume.restrict (gainTransMap z₀ ⁻¹' QR),
          0 ≤ f (gainTransMap z₀ z) at h
        rw [gainTransCylinderPreimage R (lt_trans hr hrR) z₀] at h
        change ∀ᵐ z ∂volume.restrict QR₀, 0 ≤ f (gainTransMap z₀ z)
        simpa [fc, Φ] using h
      have hfnorm : eLpNorm fc 2 (volume.restrict QR₀) =
          eLpNorm f 2 (volume.restrict QR) := by
        have h := eLpNorm_comp_measurePreserving (p := (2 : ℝ≥0∞))
          hfH.aestronglyMeasurable hMPQR
        change eLpNorm (f ∘ gainTransMap z₀) 2
          (volume.restrict (gainTransMap z₀ ⁻¹' QR)) = _ at h
        rw [gainTransCylinderPreimage R (lt_trans hr hrR) z₀] at h
        change eLpNorm (f ∘ gainTransMap z₀) 2
          (volume.restrict QR₀) = _
        exact h
      have hSnorm : eLpNorm Sc 2 (volume.restrict QR₀) =
          eLpNorm S 2 (volume.restrict QR) := by
        have h := eLpNorm_comp_measurePreserving (p := (2 : ℝ≥0∞))
          hcoef.2.2.2.2.1.aestronglyMeasurable hMPQR
        change eLpNorm (S ∘ gainTransMap z₀) 2
          (volume.restrict (gainTransMap z₀ ⁻¹' QR)) = _ at h
        rw [gainTransCylinderPreimage R (lt_trans hr hrR) z₀] at h
        change eLpNorm (S ∘ gainTransMap z₀) 2
          (volume.restrict QR₀) = _
        exact h
      have hApplicationsCentered := hApplicationsR r hr hrR Ac Bc Sc fc
        hcoefc hHc hsubc' hnonnegc
      have hAppApprox (σ : ℝ) (hσ : 0 < σ) (hσr : σ < r ^ 2 / 4) :=
        hApplicationsCentered σ hσ hσr
      let N₀ : ℝ := (eLpNorm fc 2 (volume.restrict QR₀)).toReal +
        (eLpNorm Sc 2 (volume.restrict QR₀)).toReal
      let σseq : ℕ → ℝ := fun n =>
        (r ^ 2 / 8) * (1 / ((n : ℝ) + 1))
      have hσseq : Tendsto σseq atTop (𝓝 0) := by
        simpa [σseq] using (tendsto_const_nhds.mul
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      have hApprox (n : ℕ) :
          ∃ g : ℝ × GKEK.Phase d → ℝ,
            Integrable g volume ∧
            (∀ z ∈ Qr₀, z.1 ≤ -2 * σseq n → g z = fc z) ∧
            (∀ b : GKEK.Pos d, ‖b‖ ≤ 1 →
              ∫ z in {z : ℝ × GKEK.Phase d | z.1 ≤ 0},
                |g (gainTransPositionShift b z) - g z| ∂volume ≤
                  C_Ra ^ 2 * Real.rpow ‖b‖ (1 / 3 : ℝ) *
                    R ^ (2 * d + 1) * Cprime * N₀) := by
        have hσpos : 0 < σseq n := by
          dsimp [σseq]
          positivity
        have hσsmall : σseq n < r ^ 2 / 4 := by
          dsimp [σseq]
          have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by
            have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            linarith
          have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
          have hden : 8 ≤ 8 * ((n : ℝ) + 1) := by nlinarith
          have hdenpos : 0 < 8 * ((n : ℝ) + 1) := by positivity
          have hinv : 0 < 1 / ((n : ℝ) + 1) ∧
              1 / ((n : ℝ) + 1) ≤ 1 := by
            constructor
            · positivity
            · exact div_le_one_of_le₀ hn (by positivity)
          calc
            (r ^ 2 / 8) * (1 / ((n : ℝ) + 1)) ≤ r ^ 2 / 8 := by
              have hscale : 0 ≤ r ^ 2 / 8 := by positivity
              simpa using mul_le_mul_of_nonneg_left hinv.2 hscale
            _ < r ^ 2 / 4 := by nlinarith [hr2]
        rcases hAppApprox (σseq n) hσpos hσsmall with
          ⟨g, F₁, F₂, m,
            hCompactg, hCompactF₁, hCompactF₂, hgint, hF₁int, hF₂int,
            hF₁mem, hF₂mem, hmfinite, hmcompact, hsuppg, hsuppF₁, hsuppF₂,
            hmsupp, htimeg, htimeF₁, htimeF₂, htimem, hgnonneg, hagree,
            hequation, hL2, hL1, hLp, htrans⟩
        have hagree' : ∀ z ∈ Qr₀, z.1 ≤ -2 * σseq n → g z = fc z := by
          simpa [Qr₀] using hagree
        have hL1' :
            ∫ z, ‖F₁ z‖ ∂volume + ∫ z, |F₂ z| ∂volume +
                (m Set.univ).toReal ≤
              C_Ra * R ^ (2 * d + 1) * Cprime * N₀ := by
          simpa [Cprime, QR₀, N₀] using hL1
        refine ⟨g, hgint, hagree', ?_⟩
        intro b hb
        have ht := htrans b hb
        have hfactor : 0 ≤ C_Ra * Real.rpow ‖b‖ (1 / 3 : ℝ) := by
          exact mul_nonneg hC_Ra.le
            (Real.rpow_nonneg (norm_nonneg b) _)
        calc
          _ ≤ C_Ra * Real.rpow ‖b‖ (1 / 3 : ℝ) *
              (∫ z, ‖F₁ z‖ ∂volume + ∫ z, |F₂ z| ∂volume +
                (m Set.univ).toReal) := ht
          _ ≤ C_Ra * Real.rpow ‖b‖ (1 / 3 : ℝ) *
              (C_Ra * R ^ (2 * d + 1) * Cprime * N₀) :=
                mul_le_mul_of_nonneg_left hL1' hfactor
          _ = C_Ra ^ 2 * Real.rpow ‖b‖ (1 / 3 : ℝ) *
              R ^ (2 * d + 1) * Cprime * N₀ := by ring
      let gseq : ℕ → ℝ × GKEK.Phase d → ℝ :=
        fun n => Classical.choose (hApprox n)
      have hgseq n : Integrable (gseq n) volume :=
        (Classical.choose_spec (hApprox n)).1
      have hagreeSeq n : ∀ z ∈ Qr₀,
          z.1 ≤ -2 * σseq n → gseq n z = fc z :=
        (Classical.choose_spec (hApprox n)).2.1
      have htransSeq n (b : GKEK.Pos d) (hb : ‖b‖ ≤ 1) :
          ∫ z in {z : ℝ × GKEK.Phase d | z.1 ≤ 0},
              |gseq n (gainTransPositionShift b z) - gseq n z| ∂volume ≤
            C_Ra ^ 2 * Real.rpow ‖b‖ (1 / 3 : ℝ) *
              R ^ (2 * d + 1) * Cprime * N₀ :=
        (Classical.choose_spec (hApprox n)).2.2 b hb
      have hQr₀SubsetQR₀ : Qr₀ ⊆ QR₀ :=
        gainTransCylinderSubset hr hrR (0, GKEK.Phase.mk 0 0)
      have hQra₀SubsetQR₀ : Qra₀ ⊆ QR₀ := fun z hz =>
        hQr₀SubsetQR₀ hz.1
      have hQra₀SubsetShiftQR₀ :
          Qra₀ ⊆ gainTransPositionShift a ⁻¹' QR₀ := by
        intro z hz
        exact hQr₀SubsetQR₀ hz.2
      have hQR₀measure := centered_kinetic_cylinder_measure (d := d) R _hR
      have hQra₀measure : volume Qra₀ < (⊤ : ℝ≥0∞) := by
        exact (measure_mono hQra₀SubsetQR₀).trans_lt hQR₀measure.2
      letI instGainTransOverlapFinite :
          IsFiniteMeasure (volume.restrict Qra₀) :=
        ⟨by simpa [Measure.restrict_apply, hQra₀Meas] using hQra₀measure⟩
      have hfcMemQra : MemLp fc 2 (volume.restrict Qra₀) :=
        hfcH.mono_measure (Measure.restrict_mono_set volume hQra₀SubsetQR₀)
      have hshiftMP := gainTransPositionShiftMeasurePreserving a
      have hshiftMPQR := hshiftMP.restrict_preimage hQR₀Meas
      have hfcShiftQR : MemLp (fun z => fc (gainTransPositionShift a z)) 2
          (volume.restrict (gainTransPositionShift a ⁻¹' QR₀)) := by
        have h := hfcH.comp_measurePreserving hshiftMPQR
        change MemLp (fc ∘ gainTransPositionShift a) 2
          (volume.restrict (gainTransPositionShift a ⁻¹' QR₀))
        exact h
      have hfcShiftQra : MemLp (fun z => fc (gainTransPositionShift a z)) 2
          (volume.restrict Qra₀) :=
        hfcShiftQR.mono_measure
          (Measure.restrict_mono_set volume hQra₀SubsetShiftQR₀)
      have hfcIntQra : Integrable fc (volume.restrict Qra₀) :=
        memLp_one_iff_integrable.mp
          (hfcMemQra.mono_exponent (by norm_num))
      have hfcShiftIntQra :
          Integrable (fun z => fc (gainTransPositionShift a z))
            (volume.restrict Qra₀) :=
        memLp_one_iff_integrable.mp
          (hfcShiftQra.mono_exponent (by norm_num))
      have htargetInt :
          Integrable (fun z =>
            |fc (gainTransPositionShift a z) - fc z|)
            (volume.restrict Qra₀) := by
        exact (hfcShiftIntQra.sub hfcIntQra).norm
      have htargetNonneg : ∀ᵐ z ∂volume.restrict Qra₀,
          0 ≤ |fc (gainTransPositionShift a z) - fc z| :=
        ae_of_all _ fun _ => abs_nonneg _
      let Fn : ℕ → ℝ × GKEK.Phase d → ℝ≥0∞ := fun n z =>
        ENNReal.ofReal
          |gseq n (gainTransPositionShift a z) - gseq n z|
      have hFnMeas (n : ℕ) : AEMeasurable (Fn n)
          (volume.restrict Qra₀) := by
        have hg : AEMeasurable (gseq n) volume :=
          (hgseq n).aestronglyMeasurable.aemeasurable
        have hshiftg := hg.comp_quasiMeasurePreserving
          hshiftMP.quasiMeasurePreserving
        have hdiff : AEMeasurable
            (fun z => gseq n (gainTransPositionShift a z) - gseq n z) volume :=
          hshiftg.sub hg
        have hnonneg := hdiff.abs.ennreal_ofReal
        exact hnonneg.mono_measure Measure.restrict_le_self
      have hFnLimit : ∀ᵐ z ∂volume.restrict Qra₀,
          Filter.liminf (fun n => Fn n z) atTop =
            ENNReal.ofReal |fc (gainTransPositionShift a z) - fc z| := by
        have htimeNe : ∀ᵐ z : ℝ × GKEK.Phase d ∂volume, z.1 ≠ 0 := by
          rw [ae_iff]
          simpa using gainTransTimeZeroNull (d := d)
        apply (ae_restrict_iff' hQra₀Meas).2
        filter_upwards [htimeNe] with z hne hz
        have htz : z.1 < 0 := by
          rcases lt_or_eq_of_le hz.1.2.1 with hlt | heq
          · exact hlt
          · exact (hne heq).elim
        have hev : ∀ᶠ n in atTop, σseq n < -z.1 / 2 :=
          hσseq.eventually (Iio_mem_nhds (by linarith))
        have hevEq : ∀ᶠ n in atTop,
            Fn n z = ENNReal.ofReal
              |fc (gainTransPositionShift a z) - fc z| := by
          filter_upwards [hev] with n hn
          have htime : z.1 ≤ -2 * σseq n := by linarith
          have hz' : z ∈ Qr₀ := hz.1
          have hza : gainTransPositionShift a z ∈ Qr₀ := hz.2
          have heq₁ := hagreeSeq n z hz' htime
          have heq₂ := hagreeSeq n (gainTransPositionShift a z) hza (by
            simpa [gainTransPositionShift] using htime)
          simp [Fn, heq₁, heq₂]
        simpa using Filter.liminf_congr hevEq
      have hTpastAll (n : ℕ) :
          ∫ z in {z : ℝ × GKEK.Phase d | z.1 ≤ 0},
              |gseq n (gainTransPositionShift a z) - gseq n z| ∂volume ≤
            C_Ra ^ 2 * Real.rpow ‖a‖ (1 / 3 : ℝ) *
              R ^ (2 * d + 1) * Cprime * N₀ := htransSeq n a ha
      have hboundLintegral (n : ℕ) :
          ∫⁻ z, Fn n z ∂(volume.restrict Qra₀) ≤
            ENNReal.ofReal
              (C_Ra ^ 2 * Real.rpow ‖a‖ (1 / 3 : ℝ) *
                R ^ (2 * d + 1) * Cprime * N₀) := by
        let Dn : ℝ × GKEK.Phase d → ℝ := fun z =>
          |gseq n (gainTransPositionShift a z) - gseq n z|
        have hshiftInt : Integrable (fun z => gseq n (gainTransPositionShift a z))
            volume := by
          have hmem : MemLp (gseq n) 1 volume :=
            memLp_one_iff_integrable.mpr (hgseq n)
          exact memLp_one_iff_integrable.mp (hmem.comp_measurePreserving hshiftMP)
        have hDint : Integrable Dn volume := by
          exact (hshiftInt.sub (hgseq n)).norm
        have hDnPastInt : IntegrableOn Dn
            {z : ℝ × GKEK.Phase d | z.1 ≤ 0} volume := hDint.integrableOn
        have hDnPastNonneg : ∀ᵐ z ∂volume.restrict
            {z : ℝ × GKEK.Phase d | z.1 ≤ 0}, 0 ≤ Dn z :=
          ae_of_all _ fun _ => abs_nonneg _
        have hQpast : Qra₀ ≤ᵐ[volume]
            {z : ℝ × GKEK.Phase d | z.1 ≤ 0} := by
          exact Eventually.of_forall fun z hz => hz.1.2.1
        have hsetbound := setIntegral_mono_set hDnPastInt hDnPastNonneg hQpast
        have hbound := hTpastAll n
        have hEq : (fun z => Dn z) =
            fun z => |gseq n (gainTransPositionShift a z) - gseq n z| := by
          rfl
        rw [hEq] at hsetbound
        have hDintQra : Integrable Dn (volume.restrict Qra₀) :=
          hDint.mono_measure Measure.restrict_le_self
        have hDnonneg : 0 ≤ᵐ[volume.restrict Qra₀] Dn :=
          ae_of_all _ fun _ => abs_nonneg _
        have hOfReal := ofReal_integral_eq_lintegral_ofReal hDintQra hDnonneg
        have hsetbound' :
            ∫ z, Dn z ∂(volume.restrict Qra₀) ≤
              C_Ra ^ 2 * Real.rpow ‖a‖ (1 / 3 : ℝ) *
                R ^ (2 * d + 1) * Cprime * N₀ := by
          calc
            _ = ∫ z in Qra₀, Dn z ∂volume := rfl
            _ ≤ ∫ z in {z : ℝ × GKEK.Phase d | z.1 ≤ 0}, Dn z ∂volume :=
              hsetbound
            _ ≤ _ := by simpa [Dn] using hbound
        calc
          _ = ENNReal.ofReal (∫ z, Dn z ∂(volume.restrict Qra₀)) := by
            simpa [Fn, Dn] using hOfReal.symm
          _ ≤ _ := ENNReal.ofReal_le_ofReal hsetbound'
      have hFatou := lintegral_liminf_le'
        (f := Fn) (u := atTop) (μ := volume.restrict Qra₀) hFnMeas
      have hlimBound : Filter.liminf
          (fun n => ∫⁻ z, Fn n z ∂(volume.restrict Qra₀)) atTop ≤
            ENNReal.ofReal
              (C_Ra ^ 2 * Real.rpow ‖a‖ (1 / 3 : ℝ) *
                R ^ (2 * d + 1) * Cprime * N₀) :=
        Filter.liminf_le_of_frequently_le'
          (Frequently.of_forall hboundLintegral)
      have hFatouTarget :
          ∫⁻ z, ENNReal.ofReal
              |fc (gainTransPositionShift a z) - fc z|
              ∂(volume.restrict Qra₀) ≤
            ENNReal.ofReal
              (C_Ra ^ 2 * Real.rpow ‖a‖ (1 / 3 : ℝ) *
                R ^ (2 * d + 1) * Cprime * N₀) := by
        calc
          _ = ∫⁻ z, Filter.liminf (fun n => Fn n z) atTop
                ∂(volume.restrict Qra₀) := by
                  apply lintegral_congr_ae
                  filter_upwards [hFnLimit] with z hz
                  exact hz.symm
          _ ≤ Filter.liminf
                (fun n => ∫⁻ z, Fn n z ∂(volume.restrict Qra₀)) atTop := hFatou
          _ ≤ _ := hlimBound
      have hleftBound :
          ∫ z in Qra₀,
              |fc (gainTransPositionShift a z) - fc z| ∂volume ≤
            C_Ra ^ 2 * Real.rpow ‖a‖ (1 / 3 : ℝ) *
              R ^ (2 * d + 1) * Cprime * N₀ := by
        have hOfReal := ofReal_integral_eq_lintegral_ofReal htargetInt htargetNonneg
        have hOfReal' :
            ENNReal.ofReal
                (∫ z, |fc (gainTransPositionShift a z) - fc z|
                  ∂(volume.restrict Qra₀)) =
              ∫⁻ z, ENNReal.ofReal
                |fc (gainTransPositionShift a z) - fc z|
                  ∂(volume.restrict Qra₀) := by
          exact hOfReal
        have hreal :
            ENNReal.ofReal
                (∫ z, |fc (gainTransPositionShift a z) - fc z|
                  ∂(volume.restrict Qra₀)) ≤
              ENNReal.ofReal
                (C_Ra ^ 2 * Real.rpow ‖a‖ (1 / 3 : ℝ) *
                  R ^ (2 * d + 1) * Cprime * N₀) := by
          rw [hOfReal']
          exact hFatouTarget
        change (∫ z, |fc (gainTransPositionShift a z) - fc z|
            ∂(volume.restrict Qra₀)) ≤ _
        have hRpow : 0 ≤ R ^ (2 * d + 1) := pow_nonneg _hR.le _
        have hCprime : 0 ≤ Cprime := by positivity
        have hN₀ : 0 ≤ N₀ := by positivity
        have hTnonneg :
            0 ≤ C_Ra ^ 2 * Real.rpow ‖a‖ (1 / 3 : ℝ) *
              R ^ (2 * d + 1) * Cprime * N₀ := by
          exact mul_nonneg
            (mul_nonneg
              (mul_nonneg
                (mul_nonneg (sq_nonneg C_Ra)
                  (Real.rpow_nonneg (norm_nonneg a) _)) hRpow)
              hCprime) hN₀
        exact (ENNReal.ofReal_le_ofReal_iff hTnonneg).1 hreal
      have hMPQra := (gainTransMeasurePreserving z₀).restrict_preimage hQraMeas
      let H := gainTransHomeomorph z₀
      let hEmb : MeasurableEmbedding Φ := H.measurableEmbedding
      have hIntegralTransport :
          ∫ z in Qra₀,
              |fc (gainTransPositionShift a z) - fc z| ∂volume =
            ∫ z in Qra,
              |f (gainTransPositionShift a z) - f z| ∂volume := by
        have hcomp (z : ℝ × GKEK.Phase d) :
            |f (gainTransPositionShift a (Φ z)) - f (Φ z)| =
              |fc (gainTransPositionShift a z) - fc z| := by
          rw [← gainTransMapPositionShift z₀ a z]
        have h := hMPQra.integral_comp hEmb
          (fun z => |f (gainTransPositionShift a z) - f z|)
        rw [gainTransOverlapPreimage z₀ r hr a] at h
        calc
          _ = ∫ z, |fc (gainTransPositionShift a z) - fc z|
                ∂(volume.restrict Qra₀) := by rfl
          _ = ∫ z, |f (gainTransPositionShift a (Φ z)) - f (Φ z)|
                ∂(volume.restrict Qra₀) := by
                  apply integral_congr_ae
                  exact ae_of_all _ fun z => (hcomp z).symm
          _ = _ := by
            simpa [Qra₀, Qr₀, Φ] using h
      have hIntegralTransport' :
          ∫ z in Qra,
              |f (z.1, GKEK.Phase.mk (z.2.q + a) z.2.p) - f z| ∂volume =
            ∫ z in Qra₀,
              |fc (gainTransPositionShift a z) - fc z| ∂volume := by
        simpa [Qra, Qra₀, Qr, Qr₀, gainTransPositionShift] using
          hIntegralTransport.symm
      calc
        _ = ∫ z in Qra₀,
              |fc (gainTransPositionShift a z) - fc z| ∂volume :=
            hIntegralTransport'
        _ ≤ _ := by
          rw [← hfnorm, ← hSnorm]
          simpa [Cprime, N₀] using hleftBound

end GKEK.Internal.Regularity

end
