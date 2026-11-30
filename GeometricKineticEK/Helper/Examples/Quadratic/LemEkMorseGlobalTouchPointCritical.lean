/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.Connected.LocallyPathConnected
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Frozen.Defs.ham
public import GeometricKineticEK.Frozen.Defs.Phase_mk
public import GeometricKineticEK.Frozen.Defs.commHeight
import GeometricKineticEK.Helper.Examples.Quadratic.LemEkMorseGlobalClosuresTouch
import GeometricKineticEK.Helper.Examples.Quadratic.LemEkMorseGlobalSublevelClosure
import GeometricKineticEK.Helper.Examples.Std.StdImplicitFunctionLocalConnectivity
import GeometricKineticEK.Helper.Standing.AssmStandingHamiltonianSublevels
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The closures of the Morse sublevel components touch only at the critical point
-/

@[expose] public section

open Filter Set Topology

namespace GKEK.Internal.Examples.Quadratic

private instance instP4QuadraticTouchPointCriticalPhaseContinuousSMul (d : ℕ) :
    ContinuousSMul ℝ (GKEK.Phase d) := IsBoundedSMul.continuousSMul

private def touchPointCriticalQMap {d : ℕ} :
    GKEK.Phase d →L[ℝ] GKEK.Pos d := WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)

private def touchPointCriticalPMap {d : ℕ} :
    GKEK.Phase d →L[ℝ] GKEK.Pos d := WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)

private theorem touchPointCritical_hamFDeriv {d : ℕ} (U : GKEK.Pos d → ℝ)
    (x v : GKEK.Phase d) (hU : DifferentiableAt ℝ U x.q) :
    fderiv ℝ (GKEK.ham U) x v =
      fderiv ℝ U x.q v.q + inner ℝ x.p v.p := by
  let qMap := touchPointCriticalQMap (d := d)
  let pMap := touchPointCriticalPMap (d := d)
  have hHamEq : GKEK.ham U =
      (fun w : GKEK.Phase d => U (qMap w)) +
        (fun w : GKEK.Phase d => (2 : ℝ)⁻¹ * ‖pMap w‖ ^ 2) := by
    funext w
    change GKEK.ham U w = U (qMap w) + (2 : ℝ)⁻¹ * ‖pMap w‖ ^ 2
    have hq : qMap w = w.q := rfl
    have hp : pMap w = w.p := rfl
    rw [hq, hp]
    simp only [GKEK.ham, GKEK.Phase.q, GKEK.Phase.p, div_eq_mul_inv]
    ring
  have hU' : DifferentiableAt ℝ U (qMap x) := by
    simpa [qMap, touchPointCriticalQMap, GKEK.Phase.q, WithLp.fstL] using hU
  have hUcomp : DifferentiableAt ℝ (fun w : GKEK.Phase d => U (qMap w)) x :=
    hU'.comp x qMap.differentiableAt
  have hnorm : DifferentiableAt ℝ (fun p : GKEK.Pos d => ‖p‖ ^ 2) (pMap x) :=
    (differentiableAt_id.norm_sq ℝ)
  have hPcomp : DifferentiableAt ℝ
      (fun w : GKEK.Phase d => (2 : ℝ)⁻¹ * ‖pMap w‖ ^ 2) x :=
    (hnorm.comp x pMap.differentiableAt).const_mul _
  have hQderiv : fderiv ℝ (fun w : GKEK.Phase d => U (qMap w)) x =
      (fderiv ℝ U (qMap x)).comp qMap := by
    change fderiv ℝ (U ∘ qMap) x = _
    rw [fderiv_comp (f := qMap) (x := x) hU' qMap.differentiableAt, qMap.fderiv]
  have hPderiv : fderiv ℝ (fun w : GKEK.Phase d => (2 : ℝ)⁻¹ * ‖pMap w‖ ^ 2) x =
      (fderiv ℝ (fun p : GKEK.Pos d => (2 : ℝ)⁻¹ * ‖p‖ ^ 2) (pMap x)).comp
        pMap := by
    change fderiv ℝ ((fun p : GKEK.Pos d => (2 : ℝ)⁻¹ * ‖p‖ ^ 2) ∘ pMap) x = _
    rw [fderiv_comp (f := pMap) (x := x) (hnorm.const_mul (2 : ℝ)⁻¹)
      pMap.differentiableAt, pMap.fderiv]
  have hnormDeriv : fderiv ℝ (fun p : GKEK.Pos d => (2 : ℝ)⁻¹ * ‖p‖ ^ 2) (pMap x) =
      (2 : ℝ)⁻¹ • (2 • innerSL ℝ (pMap x)) := by
    change fderiv ℝ ((2 : ℝ)⁻¹ • (fun p : GKEK.Pos d => ‖p‖ ^ 2)) (pMap x) = _
    rw [fderiv_const_smul hnorm (2 : ℝ)⁻¹, fderiv_norm_sq_apply]
  rw [hHamEq, fderiv_add hUcomp hPcomp, hQderiv, hPderiv, hnormDeriv]
  have hqx : qMap x = x.q := rfl
  have hqv : qMap v = v.q := rfl
  have hpx : pMap x = x.p := rfl
  have hpv : pMap v = v.p := rfl
  simp only [add_apply, ContinuousLinearMap.comp_apply]
  rw [hqx, hqv, hpx, hpv]
  simp [innerSL_apply_apply]

private theorem touchPointCritical_intersectionPoint {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb qs : GKEK.Pos d)
    (hStanding : GKEK.Standing U qa qb) (hC2 : ContDiff ℝ 2 U)
    (hUnique : ∀ q, fderiv ℝ U q = 0 →
      U q = GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0) → q = qs) :
    let Hs := GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)
    let L : Set (GKEK.Phase d) := {x | GKEK.ham U x < Hs}
    let Ca : Set (GKEK.Phase d) := connectedComponentIn L (GKEK.Phase.mk qa 0)
    let Cb : Set (GKEK.Phase d) := connectedComponentIn L (GKEK.Phase.mk qb 0)
    ∀ y, y ∈ closure Ca ∩ closure Cb → y = GKEK.Phase.mk qs 0 := by
  dsimp only
  let xa : GKEK.Phase d := GKEK.Phase.mk qa 0
  let xb : GKEK.Phase d := GKEK.Phase.mk qb 0
  let z : GKEK.Phase d := GKEK.Phase.mk qs 0
  let Hs : ℝ := GKEK.Raw.commHeight U xa xb
  let L : Set (GKEK.Phase d) := {x | GKEK.ham U x < Hs}
  let Ca : Set (GKEK.Phase d) := connectedComponentIn L xa
  let Cb : Set (GKEK.Phase d) := connectedComponentIn L xb
  have hSub := GKEK.Internal.Examples.Quadratic.lemEkMorseGlobalSublevelClosure U qa qb hStanding
  dsimp only [xa, xb, Hs, L, Ca, Cb] at hSub
  have hDisjoint : Disjoint Ca Cb := hSub.1.2.2.1
  have hCover : ∀ x, x ∈ L ↔ x ∈ Ca ∨ x ∈ Cb := hSub.1.2.2.2
  let qMap := touchPointCriticalQMap (d := d)
  let pMap := touchPointCriticalPMap (d := d)
  have hHamEq : GKEK.ham U = fun x : GKEK.Phase d =>
      U (qMap x) + (2 : ℝ)⁻¹ * ‖pMap x‖ ^ 2 := by
    funext x
    have hq : qMap x = x.q := rfl
    have hp : pMap x = x.p := rfl
    rw [hq, hp]
    simp only [GKEK.ham, GKEK.Phase.q, GKEK.Phase.p, div_eq_mul_inv]
    ring
  have hUcont : Continuous U := hStanding.lip.continuous
  have hHamcont : Continuous (GKEK.ham U) := by
    rw [hHamEq]
    exact (hUcont.comp qMap.continuous).add
      (continuous_const.mul ((continuous_norm.comp pMap.continuous).pow 2))
  have hLopen : IsOpen L := isOpen_lt hHamcont continuous_const
  have hCaopen : IsOpen Ca := hLopen.connectedComponentIn
  have hCbopen : IsOpen Cb := hLopen.connectedComponentIn
  have hCay : GKEK.Phase.mk qa 0 ∈ Ca := hSub.1.1
  have hCby : GKEK.Phase.mk qb 0 ∈ Cb := hSub.1.2.1
  have hU1 : ContDiff ℝ 1 U := hC2.of_le (by norm_num)
  have hKinC1 : ContDiff ℝ 1 (fun x : GKEK.Phase d => ‖pMap x‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp pMap.contDiff
  have hKinHalfC1 : ContDiff ℝ 1
      (fun x : GKEK.Phase d => (2 : ℝ)⁻¹ * ‖pMap x‖ ^ 2) := by
    have h := hKinC1.const_smul (2 : ℝ)⁻¹
    simpa only [smul_eq_mul] using h
  have hHamC1 : ContDiff ℝ 1 (GKEK.ham U) := by
    rw [hHamEq]
    exact (hU1.comp qMap.contDiff).add hKinHalfC1
  have hDim : Module.finrank ℝ (GKEK.Phase d) = 2 * d := by
    calc
      Module.finrank ℝ (GKEK.Phase d) = Module.finrank ℝ (GKEK.Pos d × GKEK.Pos d) :=
        (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).finrank_eq
      _ = Module.finrank ℝ (GKEK.Pos d) + Module.finrank ℝ (GKEK.Pos d) :=
        Module.finrank_prod
      _ = 2 * d := by simp [GKEK.Pos, two_mul]
  have hEfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * d))) = 2 * d := by
    simp
  let e : GKEK.Phase d ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * d)) :=
    ContinuousLinearEquiv.ofFinrankEq (hDim.trans hEfinrank.symm)
  let Hc : EuclideanSpace ℝ (Fin (2 * d)) → ℝ := fun x => GKEK.ham U (e.symm x)
  have hHcC1 : ContDiff ℝ 1 Hc := by
    dsimp [Hc]
    exact hHamC1.comp e.symm.contDiff
  intro y hy
  have hHdiff : DifferentiableAt ℝ (GKEK.ham U) y :=
    (hHamC1.contDiffAt (x := y)).differentiableAt (by norm_num)
  have hUdiff : DifferentiableAt ℝ U y.q :=
    (hC2.contDiffAt (x := y.q)).differentiableAt (by norm_num)
  have hYle : GKEK.ham U y ≤ Hs := by
    have hyUnion : y ∈ closure Ca ∪ closure Cb := Or.inl hy.1
    rw [← hSub.2] at hyUnion
    exact hyUnion
  have hYnotlt : ¬ GKEK.ham U y < Hs := by
    intro hYlt
    have hyL : y ∈ L := hYlt
    rcases (hCover y).mp hyL with hyCa | hyCb
    · have hNhds : Ca ∈ 𝓝 y := hCaopen.mem_nhds hyCa
      have hMeet : (Ca ∩ Cb).Nonempty := (mem_closure_iff_nhds.mp hy.2) Ca hNhds
      rcases hMeet with ⟨x, hxCa, hxCb⟩
      exact (Set.disjoint_left.mp hDisjoint) hxCa hxCb
    · have hNhds : Cb ∈ 𝓝 y := hCbopen.mem_nhds hyCb
      have hMeet : (Cb ∩ Ca).Nonempty := (mem_closure_iff_nhds.mp hy.1) Cb hNhds
      rcases hMeet with ⟨x, hxCb, hxCa⟩
      exact (Set.disjoint_left.mp hDisjoint) hxCa hxCb
  have hYheight : GKEK.ham U y = Hs := le_antisymm hYle (le_of_not_gt hYnotlt)
  by_cases hYcrit : fderiv ℝ (GKEK.ham U) y = 0
  · have hUcrit : fderiv ℝ U y.q = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      have hv := congrArg (fun D : GKEK.Phase d →L[ℝ] ℝ => D (GKEK.Phase.mk v 0)) hYcrit
      rw [touchPointCritical_hamFDeriv U y (GKEK.Phase.mk v 0) hUdiff] at hv
      simpa [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using hv
    have hPnormSq : ‖y.p‖ ^ 2 = 0 := by
      have hp := congrArg (fun D : GKEK.Phase d →L[ℝ] ℝ => D (GKEK.Phase.mk 0 y.p)) hYcrit
      rw [touchPointCritical_hamFDeriv U y (GKEK.Phase.mk 0 y.p) hUdiff] at hp
      simpa [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
        real_inner_self_eq_norm_sq] using hp
    have hPzero : y.p = 0 := by
      apply norm_eq_zero.mp
      nlinarith [sq_nonneg ‖y.p‖]
    have hYmk : y = GKEK.Phase.mk y.q 0 := by
      apply (WithLp.ext_iff 2).mpr
      exact Prod.ext rfl (by change y.p = 0; exact hPzero)
    have hUheight : U y.q = Hs := by
      have hEval : GKEK.ham U y = U y.q := by
        change U y.q + ‖y.p‖ ^ 2 / 2 = U y.q
        simp [hPzero]
      rw [hEval] at hYheight
      exact hYheight
    have hq : y.q = qs := hUnique y.q hUcrit (by simpa [Hs] using hUheight)
    rw [hYmk, hq]
  · let HcY : EuclideanSpace ℝ (Fin (2 * d)) := e y
    have hHcAt : ContDiffAt ℝ 1 Hc HcY := hHcC1.contDiffAt
    have hHcDeriv : fderiv ℝ Hc HcY =
        (fderiv ℝ (GKEK.ham U) y).comp e.symm.toContinuousLinearMap := by
      dsimp [Hc, HcY]
      change fderiv ℝ (GKEK.ham U ∘ e.symm) (e y) = _
      rw [fderiv_comp (f := e.symm) (x := e y)
        (by simpa using hHdiff) e.symm.differentiableAt, e.symm.fderiv]
      simp
    have hHcCrit : fderiv ℝ Hc HcY ≠ 0 := by
      intro hzero
      apply hYcrit
      apply ContinuousLinearMap.ext
      intro v
      have hv := congrArg (fun D : EuclideanSpace ℝ (Fin (2 * d)) →L[ℝ] ℝ => D (e v)) hzero
      rw [hHcDeriv] at hv
      simpa [HcY] using hv
    obtain ⟨V, hVopen, hHcYV, hVuniv, hVconn, hVne⟩ :=
      GKEK.Internal.Examples.Std.implicitFunctionLocalConnectivity Hc HcY hHcAt hHcCrit
        univ (by simp)
    let W : Set (GKEK.Phase d) := e ⁻¹' V
    let T : Set (EuclideanSpace ℝ (Fin (2 * d))) := V ∩ {x | Hc x < Hc HcY}
    have hWopen : IsOpen W := hVopen.preimage e.continuous
    have hYinW : y ∈ W := hHcYV
    have hWnhds : W ∈ 𝓝 y := hWopen.mem_nhds hYinW
    have hTimage : W ∩ L = e.symm '' T := by
      ext x
      constructor
      · rintro ⟨hxW, hxL⟩
        have hxH : GKEK.ham U x < GKEK.ham U y := by
          change GKEK.ham U x < Hs at hxL
          rw [← hYheight] at hxL
          exact hxL
        have hxCoord : Hc (e x) < Hc HcY := by
          simpa [Hc, HcY] using hxH
        exact ⟨e x, ⟨hxW, hxCoord⟩, e.symm_apply_apply x⟩
      · rintro ⟨u, ⟨huV, huH⟩, rfl⟩
        constructor
        · change e (e.symm u) ∈ V
          rw [e.apply_symm_apply]
          exact huV
        · change GKEK.ham U (e.symm u) < Hs
          simpa [Hc, HcY, hYheight] using huH
    have hWconn : IsConnected (W ∩ L) := by
      rw [hTimage]
      exact hVconn.image e.symm e.symm.continuous.continuousOn
    have hMeetCa : (W ∩ Ca).Nonempty := (mem_closure_iff_nhds.mp hy.1) W hWnhds
    have hMeetCb : (W ∩ Cb).Nonempty := (mem_closure_iff_nhds.mp hy.2) W hWnhds
    rcases hMeetCa with ⟨a, haW, haCa⟩
    rcases hMeetCb with ⟨b, hbW, hbCb⟩
    have haT : a ∈ W ∩ L := ⟨haW, connectedComponentIn_subset L xa haCa⟩
    have hTsub : W ∩ L ⊆ L := fun _ hx => hx.2
    have hTa : W ∩ L ⊆ connectedComponentIn L a :=
      hWconn.isPreconnected.subset_connectedComponentIn haT hTsub
    have hTca : W ∩ L ⊆ Ca := by
      have haCa' : a ∈ connectedComponentIn L xa := by simpa [Ca] using haCa
      have hEq : connectedComponentIn L xa = connectedComponentIn L a :=
        connectedComponentIn_eq haCa'
      change W ∩ L ⊆ connectedComponentIn L xa
      rw [hEq]
      exact hTa
    have hbT : b ∈ W ∩ L := ⟨hbW, connectedComponentIn_subset L xb hbCb⟩
    have hFalse : False := (Set.disjoint_left.mp hDisjoint) (hTca hbT) hbCb
    exact hFalse.elim

/-- The touch point critical step in the proof of Lemma (lem:ek-morse-global), sourced: the closures
of the two strict-sublevel components meet only at the phase point over the unique critical point at
the communication height. -/
theorem lemEkMorseGlobalTouchPointCritical {d : ℕ} (U : GKEK.Pos d → ℝ)
    (qa qb qs : GKEK.Pos d) (hStanding : GKEK.Standing U qa qb)
    (hC2 : ContDiff ℝ 2 U) (_hCrit : fderiv ℝ U qs = 0)
    (_hHeight : U qs = GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0))
    (hUnique : ∀ q, fderiv ℝ U q = 0 →
      U q = GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0) → q = qs) :
    let Hs := GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)
    let L : Set (GKEK.Phase d) := {x | GKEK.ham U x < Hs}
    let Ca : Set (GKEK.Phase d) := connectedComponentIn L (GKEK.Phase.mk qa 0)
    let Cb : Set (GKEK.Phase d) := connectedComponentIn L (GKEK.Phase.mk qb 0)
    closure Ca ∩ closure Cb = {GKEK.Phase.mk qs 0} := by
  dsimp only
  let xa : GKEK.Phase d := GKEK.Phase.mk qa 0
  let xb : GKEK.Phase d := GKEK.Phase.mk qb 0
  let z : GKEK.Phase d := GKEK.Phase.mk qs 0
  let Hs : ℝ := GKEK.Raw.commHeight U xa xb
  let L : Set (GKEK.Phase d) := {x | GKEK.ham U x < Hs}
  let Ca : Set (GKEK.Phase d) := connectedComponentIn L xa
  let Cb : Set (GKEK.Phase d) := connectedComponentIn L xb
  have hPoint := touchPointCritical_intersectionPoint U qa qb qs hStanding hC2 hUnique
  dsimp only [xa, xb, Hs, L, Ca, Cb] at hPoint
  have hTouch := GKEK.Internal.Examples.Quadratic.lemEkMorseGlobalClosuresTouch U qa qb hStanding
  dsimp only [xa, xb, Hs, L, Ca, Cb] at hTouch
  have hz : z ∈ closure Ca ∩ closure Cb := by
    rcases hTouch with ⟨y, hy⟩
    have hyz : y = GKEK.Phase.mk qs 0 := hPoint y hy
    simpa [z] using hyz ▸ hy
  ext y
  constructor
  · intro hy
    have hyz : y = GKEK.Phase.mk qs 0 := hPoint y hy
    simpa using hyz
  · intro hy
    have hyz : y = GKEK.Phase.mk qs 0 := by simpa using hy
    subst y
    exact hz

end GKEK.Internal.Examples.Quadratic

end
