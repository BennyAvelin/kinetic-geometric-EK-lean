/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.DiffPlacement
public import GeometricKineticEK.Frozen.Defs.DiffusiveSaddle
public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.Phase_mk
public import GeometricKineticEK.Frozen.Defs.cornerU
public import GeometricKineticEK.Frozen.Defs.ham
public import GeometricKineticEK.Frozen.Defs.psNormal
public import GeometricKineticEK.Helper.Examples.Corner.EqTerminalsShrink
public import GeometricKineticEK.Helper.Examples.Corner.PropEkGlobalCornerExampleCommHeight
public import GeometricKineticEK.Helper.Examples.Corner.PropEkGlobalCornerExampleComponents

/-! # Target placement for the global corner example -/

@[expose] public section

open Set Topology

namespace GKEK.Internal.Examples.Corner

private lemma cornerTargetSaddleFacts
    (hd : Module.finrank ℝ (GKEK.Phase 1) = (2 * 1 - 1) + 1)
    (γ rstar : ℝ)
    (E : EuclideanSpace ℝ (Fin 1) →ₗᵢ[ℝ] GKEK.Phase 1)
    (P : GKEK.Chart 1 ≃L[ℝ] GKEK.Phase 1)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin 1)))
    (hSaddle : GKEK.DiffusiveSaddle hd
      GKEK.cornerU γ (EuclideanSpace.single 0 (-1)) (EuclideanSpace.single 0 1)
      0 (GKEK.psNormal γ (EuclideanSpace.single 0 1)) E P 1
      (γ / (1 + γ ^ 2)) rstar IY) :
    0 < rstar ∧ rstar < 1 / 2 ∧
      GKEK.Phase.mk (EuclideanSpace.single 0 1) 0 ∉
        closure (@GKEK.bridge 1 0 P IY) := by
  rcases hSaddle.profiles with ⟨r₀, g, G, ω, hprofile⟩
  rcases hprofile with ⟨hr₀, hgConvex, _, _, _, hgZero, hGZero, hgBounded, _, hrest⟩
  rcases hrest with ⟨_, _, _, hωZero, _, happrox, hrest⟩
  rcases hrest with ⟨hnonneg, hrest⟩
  rcases hrest with ⟨h4rs, hrest⟩
  rcases hrest with ⟨hωsmall, hrest⟩
  rcases hrest with ⟨_, hrest⟩
  rcases hrest with ⟨hglobal, _⟩
  have hbridgeAvoid :
      GKEK.Phase.mk (EuclideanSpace.single 0 1) 0 ∉
        closure (@GKEK.bridge 1 0 P IY) := by
    simpa only [GKEK.bridge, zero_add] using hglobal.2.1
  have hgContinuous : ContinuousOn g Set.univ := hgConvex.continuousOn isOpen_univ
  have hhalf : rstar < 1 / 2 := by
    by_contra hnot
    have hrhalf : (1 / 2 : ℝ) ≤ rstar := le_of_not_gt hnot
    have htwoLt : (2 : ℝ) < r₀ := by
      linarith only [hrhalf, h4rs]
    obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hgBounded
    have hzeroSub : (0 : ℝ) ∈ {s | g s < r₀} := by
      change g 0 < r₀
      rw [hgZero]
      exact hr₀
    have hCnonneg : 0 ≤ C := by
      have hball := hC hzeroSub
      simpa only [Metric.mem_closedBall, dist_self] using hball
    let t : ℝ := C + 1
    have htpos : 0 < t := by
      dsimp [t]
      linarith only [hCnonneg]
    have htge : r₀ ≤ g t := by
      by_contra ht
      have htlt : g t < r₀ := lt_of_not_ge ht
      have hball := Metric.mem_closedBall.mp (hC htlt)
      have hdist : dist t (0 : ℝ) = C + 1 := by
        simp [t, abs_of_nonneg (show 0 ≤ C + 1 by linarith)]
      linarith only [hball, hdist]
    have hgIcc : ContinuousOn g (Icc (0 : ℝ) t) :=
      hgContinuous.mono (by intro s hs; exact Set.mem_univ s)
    have htwoRange : (2 : ℝ) ∈ Icc (g 0) (g t) := by
      rw [hgZero]
      exact ⟨by norm_num, le_trans htwoLt.le htge⟩
    obtain ⟨s, _, hgs⟩ :=
      intermediate_value_Icc htpos.le hgIcc htwoRange
    have hgsLt : g s < r₀ := by
      rw [hgs]
      exact htwoLt
    have hG0Lt : G (0 : EuclideanSpace ℝ (Fin 1)) < r₀ := by
      rw [hGZero]
      exact hr₀
    have happ :
        |GKEK.ham GKEK.cornerU
            (0 + P (WithLp.toLp 2 (s, (0 : EuclideanSpace ℝ (Fin 1))))) -
            (1 - g s + G 0)| ≤ ω (g s) + ω (G 0) := by
      exact happrox s 0 hgsLt hG0Lt
    have hω2 : ω 2 ≤ 1 / 4 := by
      have h := hωsmall 2 ⟨by norm_num, by nlinarith only [hrhalf]⟩
      norm_num at h ⊢
      exact h
    have hsum : ω 2 + ω 0 ≤ 1 / 4 := by
      simpa [hωZero] using hω2
    have henergy :
        0 ≤ GKEK.ham GKEK.cornerU
          (0 + P (WithLp.toLp 2 (s, (0 : EuclideanSpace ℝ (Fin 1))))) := by
      simp only [GKEK.ham, GKEK.cornerU]
      positivity
    have herr'' :
        |GKEK.ham GKEK.cornerU
            (0 + P (WithLp.toLp 2 (s, (0 : EuclideanSpace ℝ (Fin 1))))) + 1| ≤
          ω 2 + ω 0 := by
      rw [hgs, hGZero] at happ
      norm_num at happ
      simpa only [zero_add] using happ
    have herr' :
        |GKEK.ham GKEK.cornerU
            (0 + P (WithLp.toLp 2 (s, (0 : EuclideanSpace ℝ (Fin 1))))) + 1| ≤ 1 / 4 := by
      exact le_trans herr'' hsum
    have hlarge :
        1 ≤ |GKEK.ham GKEK.cornerU
            (0 + P (WithLp.toLp 2 (s, (0 : EuclideanSpace ℝ (Fin 1))))) + 1| := by
      have hinner : 1 ≤ GKEK.ham GKEK.cornerU
          (0 + P (WithLp.toLp 2 (s, (0 : EuclideanSpace ℝ (Fin 1))))) + 1 := by
        linarith only [henergy]
      exact hinner.trans (le_abs_self _)
    linarith only [hlarge, herr']
  exact ⟨hnonneg, hhalf, hbridgeAvoid⟩

private lemma cornerTargetQContinuous :
    Continuous (fun x : GKEK.Phase 1 => WithLp.ofLp x.q 0) := by
  change Continuous (fun x : WithLp 2 (GKEK.Pos 1 × GKEK.Pos 1) => (WithLp.fst x) 0)
  exact (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp
    (WithLp.continuous_fst 2 (GKEK.Pos 1) (GKEK.Pos 1))

private lemma cornerTargetHamContinuous :
    Continuous (GKEK.ham GKEK.cornerU : GKEK.Phase 1 → ℝ) := by
  change Continuous (fun x : GKEK.Phase 1 =>
    GKEK.cornerU x.q + ‖x.p‖ ^ 2 / 2)
  have hU : Continuous (GKEK.cornerU : GKEK.Pos 1 → ℝ) := by
    change Continuous (fun q : GKEK.Pos 1 => |1 - WithLp.ofLp q 0 ^ 4|)
    fun_prop
  fun_prop [GKEK.Phase.q, GKEK.Phase.p]

/-- Proves the target placement step in the proof of Proposition (prop:ek-global-corner-example). -/
theorem targetPlacement (γ θB : ℝ) (hγ : 0 < γ) (hθB : 0 < θB)
    (W V₀ : Set (GKEK.Phase 1))
    (hW : IsClosed W ∧
      GKEK.Phase.mk (EuclideanSpace.single 0 1) 0 ∈ interior W)
    (hV : IsOpen V₀ ∧ GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0 ∈ V₀ ∧
      Disjoint (closure V₀) W)
    (hd : Module.finrank ℝ (GKEK.Phase 1) = (2 * 1 - 1) + 1)
    (E : EuclideanSpace ℝ (Fin 1) →ₗᵢ[ℝ] GKEK.Phase 1)
    (P : GKEK.Chart 1 ≃L[ℝ] GKEK.Phase 1) (rstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin 1)))
    (hSaddle : GKEK.DiffusiveSaddle hd GKEK.cornerU γ
      (EuclideanSpace.single 0 (-1)) (EuclideanSpace.single 0 1) 0
      (GKEK.psNormal γ (EuclideanSpace.single 0 1)) E P 1
      (γ / (1 + γ ^ 2)) rstar IY) :
    ∀ lam ∈ Ioo (0 : ℝ) 1, ∃ ϱB, 0 < ϱB ∧ ∀ rB ∈ Ioo 0 ϱB,
      let B := GKEK.tiltedEllipsoid (EuclideanSpace.single 0 1) θB rB
      GKEK.IsTerminal GKEK.cornerU lam (EuclideanSpace.single 0 1) B ∧
      GKEK.DiffPlacement GKEK.cornerU 0 P 1 rstar IY B ∧
      Disjoint (closure V₀) B ∧ B ⊆ W ∧
      ∀ x ∈ B, GKEK.ham GKEK.cornerU x < 1 - 2 * rstar := by
  intro lam hlam
  have _hγ := hγ
  rcases hlam with ⟨hlam₀, hlam₁⟩
  let qa : GKEK.Pos 1 := EuclideanSpace.single 0 (-1)
  let qb : GKEK.Pos 1 := EuclideanSpace.single 0 1
  let xa : GKEK.Phase 1 := GKEK.Phase.mk qa 0
  let xb : GKEK.Phase 1 := GKEK.Phase.mk qb 0
  have hcomm :
      GKEK.Raw.commHeight GKEK.cornerU (GKEK.Phase.mk qa 0)
        (GKEK.Phase.mk qb 0) = 1 := by
    simpa [qa, qb] using GKEK.Internal.Examples.Corner.commHeight
  have hUqa : GKEK.cornerU qa = 0 := by
    norm_num [qa, GKEK.cornerU]
  have hUqb : GKEK.cornerU qb = 0 := by
    norm_num [qb, GKEK.cornerU]
  have hmax : max (GKEK.cornerU qa) (GKEK.cornerU qb) = 0 := by
    rw [hUqa, hUqb]
    simp
  have hLevel : GKEK.IsLevel GKEK.cornerU qa qb lam := by
    change max (GKEK.cornerU qa) (GKEK.cornerU qb) < lam ∧
      lam < GKEK.Raw.commHeight GKEK.cornerU
        (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)
    rw [hmax, hcomm]
    exact ⟨hlam₀, hlam₁⟩
  have hlam₀' : 0 < lam := by
    have h := hLevel.1
    rw [hmax] at h
    exact h
  have hlam₁' : lam < 1 := by
    have h := hLevel.2
    rw [hcomm] at h
    exact h
  have hcomponents := GKEK.Internal.Examples.Corner.components lam hlam₀' hlam₁'
  rcases hcomponents with ⟨_, _, _, hxbPos, _, _, hposComponent, _⟩
  have hxbHam : GKEK.ham GKEK.cornerU xb = 0 := by
    norm_num [GKEK.ham, GKEK.cornerU, xb, qb, GKEK.Phase.q, GKEK.Phase.p,
      GKEK.Phase.mk]
  have hxbQ : WithLp.ofLp xb.q 0 = 1 := by
    simp [xb, qb, GKEK.Phase.q, GKEK.Phase.mk]
  have ⟨hrstar, hrstarHalf, hxbBridge⟩ :=
    cornerTargetSaddleFacts hd γ rstar E P IY hSaddle
  let Hlt : Set (GKEK.Phase 1) := {x | GKEK.ham GKEK.cornerU x < lam}
  let Hpos : Set (GKEK.Phase 1) :=
    {x | GKEK.ham GKEK.cornerU x < lam ∧ 0 < WithLp.ofLp x.q 0}
  have hxbPos' : xb ∈ Hpos := by
    simpa only [Hpos, xb, qb, GKEK.Phase.q, GKEK.Phase.mk] using hxbPos
  have hposComponent' :
      ∀ x ∈ Hpos, connectedComponentIn Hlt x = Hpos := by
    simpa only [Hpos, Hlt, GKEK.cornerU, qb, qa] using hposComponent
  have hcomponentAtXb := hposComponent' xb hxbPos'
  let qcoord : GKEK.Phase 1 → ℝ := fun x => WithLp.ofLp x.q 0
  let V : Set (GKEK.Phase 1) := interior W ∩
    ({x | GKEK.ham GKEK.cornerU x < lam} ∩
      ({x | 0 < qcoord x} ∩
        ({x | GKEK.ham GKEK.cornerU x < 1 - 2 * rstar} ∩
          (closure (@GKEK.bridge 1 0 P IY))ᶜ)))
  have hVopen : IsOpen V := by
    have hEnergyLam : IsOpen {x : GKEK.Phase 1 | GKEK.ham GKEK.cornerU x < lam} :=
      isOpen_lt cornerTargetHamContinuous continuous_const
    have hQpos : IsOpen {x : GKEK.Phase 1 | 0 < qcoord x} := by
      exact isOpen_lt continuous_const (by simpa [qcoord] using cornerTargetQContinuous)
    have hEnergyGap :
        IsOpen {x : GKEK.Phase 1 | GKEK.ham GKEK.cornerU x < 1 - 2 * rstar} :=
      isOpen_lt cornerTargetHamContinuous continuous_const
    exact isOpen_interior.inter (hEnergyLam.inter (hQpos.inter
      (hEnergyGap.inter isClosed_closure.isOpen_compl)))
  have hVcenter : xb ∈ V := by
    change xb ∈ interior W ∧
      (GKEK.ham GKEK.cornerU xb < lam ∧
        (0 < qcoord xb ∧
          (GKEK.ham GKEK.cornerU xb < 1 - 2 * rstar ∧
            xb ∉ closure (@GKEK.bridge 1 0 P IY)))
      )
    refine ⟨hW.2, ?_⟩
    refine ⟨?_, ?_⟩
    · rw [hxbHam]
      exact hlam₀
    · refine ⟨?_, ?_⟩
      · simpa [qcoord] using hxbQ ▸ (show (0 : ℝ) < 1 by norm_num)
      · refine ⟨?_, hxbBridge⟩
        rw [hxbHam]
        linarith only [hrstarHalf]
  have hVnhds : V ∈ 𝓝 xb := hVopen.mem_nhds hVcenter
  obtain ⟨ϱB, hϱB, hsmall⟩ :=
    GKEK.Internal.Examples.Corner.terminalsShrink qb θB hθB V hVnhds
  refine ⟨ϱB, hϱB, ?_⟩
  intro rB hrB
  rcases hrB with ⟨hrB₀, hrBϱ⟩
  let B : Set (GKEK.Phase 1) := GKEK.tiltedEllipsoid qb θB rB
  have hshrink := hsmall rB hrB₀ hrBϱ
  have hBsubsetV : B ⊆ V := by simpa [B] using hshrink.2.2
  have hBsubsetHpos : B ⊆ Hpos := by
    intro x hx
    have hxV := hBsubsetV hx
    exact ⟨hxV.2.1, by simpa [qcoord] using hxV.2.2.1⟩
  have hBsubsetHcomp : B ⊆ connectedComponentIn Hlt xb := by
    intro x hx
    rw [hcomponentAtXb]
    exact hBsubsetHpos hx
  have hHltSubset : Hlt ⊆ {x | GKEK.ham GKEK.cornerU x ≤ lam} := by
    intro x hx
    change GKEK.ham GKEK.cornerU x < lam at hx
    exact le_of_lt hx
  have hBsubsetWell : B ⊆ GKEK.well GKEK.cornerU lam xb := by
    intro x hx
    change x ∈ connectedComponentIn {x | GKEK.ham GKEK.cornerU x ≤ lam} xb
    exact (connectedComponentIn_mono xb hHltSubset) (hBsubsetHcomp hx)
  have hTerminal : GKEK.IsTerminal GKEK.cornerU lam qb B := by
    change (∃ θ r, 0 < θ ∧ 0 < r ∧ B = GKEK.tiltedEllipsoid qb θ r) ∧
      B ⊆ GKEK.well GKEK.cornerU lam xb
    exact ⟨⟨θB, rB, hθB, hrB₀, rfl⟩, hBsubsetWell⟩
  have hDiff : GKEK.DiffPlacement GKEK.cornerU 0 P 1 rstar IY B := by
    change Disjoint B (closure (@GKEK.bridge 1 0 P IY)) ∧
      ∀ x ∈ B, GKEK.ham GKEK.cornerU x ≤ 1 - rstar
    constructor
    · rw [Set.disjoint_left]
      intro x hxB hxBridge
      exact (hBsubsetV hxB).2.2.2.2 hxBridge
    · intro x hxB
      have hxEnergy := (hBsubsetV hxB).2.2.2.1
      change GKEK.ham GKEK.cornerU x < 1 - 2 * rstar at hxEnergy
      linarith only [hxEnergy, hrstar]
  have hBsubsetW : B ⊆ W := by
    intro x hx
    exact interior_subset (hBsubsetV hx).1
  have hV0Disjoint : Disjoint (closure V₀) B := by
    rw [Set.disjoint_left]
    intro x hxV₀ hxB
    exact (Set.disjoint_left.mp hV.2.2) hxV₀ (hBsubsetW hxB)
  change GKEK.IsTerminal GKEK.cornerU lam qb B ∧
    GKEK.DiffPlacement GKEK.cornerU 0 P 1 rstar IY B ∧
    Disjoint (closure V₀) B ∧ B ⊆ W ∧
    ∀ x ∈ B, GKEK.ham GKEK.cornerU x < 1 - 2 * rstar
  refine ⟨hTerminal, hDiff, hV0Disjoint, hBsubsetW, ?_⟩
  intro x hx
  exact (hBsubsetV hx).2.2.2.1

end GKEK.Internal.Examples.Corner

end
