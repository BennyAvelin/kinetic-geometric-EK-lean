/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Thm.Provider.ek_diffusive_quadratic_well
public import GeometricKineticEK.Helper.Examples.Quadratic.EncDiffusiveSaddleAssembly
public import GeometricKineticEK.Helper.Examples.Quadratic.PropEkQuadraticCapacity
public import GeometricKineticEK.Helper.Examples.Quadratic.PropEkQuadraticCommonNeighborhood
public import GeometricKineticEK.Helper.Examples.Quadratic.PropEkQuadraticProfiles
public import GeometricKineticEK.Helper.Examples.Quadratic.PropEkQuadraticDefect

/-! # Mean hitting-time asymptotics at a quadratic saddle -/

@[expose] public section

open Filter Topology Set Asymptotics
open scoped Asymptotics Matrix

namespace GKEK.Internal.Examples.Quadratic

/-- The time step in the proof of Proposition (prop:ek-quadratic), from manuscript equation
2707--2716: the quadratic-well hitting-time equivalent and the explicit saddle-capacity equivalent
give the mean hitting-time scale. -/
theorem propEkQuadraticTime {d : ℕ} (hd0 : 0 < d)
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (qa qb qs : GKEK.Pos d)
    (hStanding : GKEK.Standing U qa qb)
    (Qa : Matrix (Fin d) (Fin d) ℝ) (hQa : GKEK.QuadMin U qa Qa)
    (γ : ℝ) (hγ : 0 < γ) (lam1 : ℝ) (e : GKEK.Pos d)
    (Astar : Matrix (Fin d) (Fin d) ℝ)
    (hAstar : GKEK.MorseIndexOne Astar lam1 e)
    (Hs : ℝ) (hExp : GKEK.QuadSaddleExpansion U qs Hs Astar)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (hChart : GKEK.DiffChart γ (GKEK.qsNormal γ lam1 e) E P
      (GKEK.qsDiff γ lam1))
    (r₀ C rs₀ rsDef : ℝ) (hr₀ : 0 < r₀) (hC : 0 ≤ C)
    (hrs₀ : 0 < rs₀) (h4rs₀ : 4 * rs₀ < r₀) (hrsDef : 0 < rsDef)
    (hProfiles : ∀ rs ∈ Ioc 0 rs₀,
      GKEK.DiffProfiles U (GKEK.Phase.mk qs 0) P Hs rs
        ({s | GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2 < 4 * rs},
          {y | (1 / 2) * GKEK.hamHessForm Astar (E y) < rs})
        r₀ (fun s => GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2)
        (fun y => (1 / 2) * GKEK.hamHessForm Astar (E y))
        (fun t => C * t ^ (3 / 2 : ℝ)))
    (hDefect : ∀ rs ∈ Ioc 0 rsDef,
      GKEK.DiffDefect U (GKEK.Phase.mk qs 0) P Hs
        ({s | GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2 < 4 * rs},
          {y | (1 / 2) * GKEK.hamHessForm Astar (E y) < rs})
        (fun s => GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2)
        (fun y => (1 / 2) * GKEK.hamHessForm Astar (E y))
        (fun ε => ε ^ (3 / 4 : ℝ)))
    (B : Set (GKEK.Phase d)) :
    ∃ V₀ ∈ 𝓝 (GKEK.Phase.mk qa 0), IsOpen V₀ ∧
      ((¬ (∃ lam, GKEK.IsLevel U qa qb lam ∧ GKEK.IsTerminal U lam qb B)) ∨
        V₀ ⊆ Bᶜ) ∧
      ∀ rs ∈ Ioc 0 rs₀ ∩ Ioc 0 rsDef,
        GKEK.DiffGlobal U qa qb (GKEK.Phase.mk qs 0)
          (GKEK.qsNormal γ lam1 e) P Hs rs
          ({s | GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2 < 4 * rs},
            {y | (1 / 2) * GKEK.hamHessForm Astar (E y) < rs})
          (fun s => GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2) →
        ∀ lam, GKEK.IsLevel U qa qb lam → GKEK.IsTerminal U lam qb B →
        GKEK.DiffPlacement U (GKEK.Phase.mk qs 0) P Hs rs
          ({s | GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2 < 4 * rs},
            {y | (1 / 2) * GKEK.hamHessForm Astar (E y) < rs}) B →
        ∀ A : Set (GKEK.Phase d), A ⊆ V₀ → GKEK.IsTerminal U lam qa A →
        GKEK.DiffPlacement U (GKEK.Phase.mk qs 0) P Hs rs
          ({s | GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2 < 4 * rs},
            {y | (1 / 2) * GKEK.hamHessForm Astar (E y) < rs}) A →
        ∀ w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ,
          (∀ ε > 0, ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) →
          (fun ε => (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0)).toReal) ~[
            𝓝[>] (0 : ℝ)]
            (fun ε => 2 * Real.pi / GKEK.qsRate γ lam1 *
              Real.sqrt (|Astar.det| / Qa.det) * Real.exp ((Hs - U qa) / ε)) := by
  classical
  let xa : GKEK.Phase d := GKEK.Phase.mk qa 0
  let z : GKEK.Phase d := GKEK.Phase.mk qs 0
  let n : GKEK.Phase d := GKEK.qsNormal γ lam1 e
  let a : ℝ := GKEK.qsDiff γ lam1
  let g : ℝ → ℝ := fun s => GKEK.qsRate γ lam1 / (2 * a) * s ^ 2
  let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
    fun y => (1 / 2) * GKEK.hamHessForm Astar (E y)
  let ω : ℝ → ℝ := fun t => C * t ^ (3 / 2 : ℝ)
  let δ : ℝ → ℝ := fun ε => ε ^ (3 / 4 : ℝ)
  obtain ⟨Vbase, hVbase, hBase⟩ :=
    GKEK.Internal.ek_diffusive_quadratic_well d hd0 hd U qa qb hStanding Qa hQa B
  obtain ⟨Vcommon, hVcommon, hVcommonOpen, hCommonBranch⟩ :=
    GKEK.Internal.Examples.Quadratic.propEkQuadraticCommonNeighborhood
      hd0 hd U qa qb qs hStanding Qa hQa B γ hγ lam1 e Hs E P hChart
  have hxaInterior : xa ∈ interior Vbase :=
    mem_interior_iff_mem_nhds.mpr hVbase
  have hVbaseOpen : IsOpen (interior Vbase) := isOpen_interior
  let V₀ : Set (GKEK.Phase d) := interior Vbase ∩ Vcommon
  have hxaCommon : xa ∈ Vcommon := mem_of_mem_nhds hVcommon
  have hxaV₀ : xa ∈ V₀ := ⟨hxaInterior, hxaCommon⟩
  have hV₀Open : IsOpen V₀ := hVbaseOpen.inter hVcommonOpen
  have hV₀ : V₀ ∈ 𝓝 xa := hV₀Open.mem_nhds hxaV₀
  have hV₀base : V₀ ⊆ Vbase := Set.inter_subset_left.trans interior_subset
  rcases hCommonBranch with hNoLevel | ⟨hVcommonAvoid, _hCommonGeometry⟩
  · refine ⟨V₀, hV₀, hV₀Open, Or.inl hNoLevel, ?_⟩
    intro rs hrs hGlobal lam hLevel hBterminal hBplace A hAsub hAterminal
      hAplace w hw
    exact False.elim (hNoLevel ⟨lam, hLevel, hBterminal⟩)
  · refine ⟨V₀, hV₀, hV₀Open, Or.inr (Set.inter_subset_right.trans hVcommonAvoid), ?_⟩
    intro rs hrs hGlobal lam hLevel hBterminal hBplace A hAsub hAterminal
      hAplace w hw
    have hrs₀' : rs ∈ Ioc 0 rs₀ := hrs.1
    have hrsDef' : rs ∈ Ioc 0 rsDef := hrs.2
    have hProfile : GKEK.DiffProfiles U z P Hs rs
        ({s | g s < 4 * rs}, {y | G y < rs}) r₀ g G ω := by
      simpa only [z, g, G, ω] using hProfiles rs hrs₀'
    have hDefect' : GKEK.DiffDefect U z P Hs
        ({s | g s < 4 * rs}, {y | G y < rs}) g G δ := by
      simpa only [z, g, G, δ] using hDefect rs hrsDef'
    let Irs : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))) :=
      ({s | g s < 4 * rs}, {y | G y < rs})
    have hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs Irs := by
      apply (GKEK.Internal.Examples.Quadratic.encDiffusiveSaddleAssembly
        hd U γ qa qb z n E P Hs a rs Irs).2
      exact ⟨hChart, ⟨r₀, g, G, ω, ⟨hProfile, hGlobal, ⟨δ, hDefect'⟩⟩⟩⟩
    have hBPlacement : Disjoint B (closure (GKEK.bridge z P Irs)) ∧
        ∀ x ∈ B, GKEK.ham U x ≤ Hs - rs := by
      simpa only [GKEK.DiffPlacement] using hBplace
    have hAPlacement : Disjoint A (closure (GKEK.bridge z P Irs)) ∧
        ∀ x ∈ A, GKEK.ham U x ≤ Hs - rs := by
      simpa only [GKEK.DiffPlacement] using hAplace
    have hTimeBase := hBase lam hLevel hBterminal γ hγ z n E P Hs a rs Irs hSaddle
      hBPlacement.1 hBPlacement.2 A (hAsub.trans hV₀base) hAterminal
      hAPlacement.1 hAPlacement.2 w hw
    rcases hTimeBase with ⟨_hFinite, _hCapacity, hTimeRatio, _hDrift⟩
    have hCapacity := GKEK.Internal.Examples.Quadratic.propEkQuadraticCapacity
      hd U qa qb qs hStanding γ hγ lam1 e Astar hAstar Hs hExp E P hChart
      r₀ C rs₀ hr₀ hC hrs₀ h4rs₀ hProfiles rsDef hrsDef hDefect rs hrs hGlobal
      lam hLevel A B hAterminal hBterminal hAplace hBplace
    rcases hCapacity with ⟨_ηA, _ηB, _hSource, _hMass, hCapRaw⟩
    let capScale : ℝ → ℝ := fun ε =>
      GKEK.qsRate γ lam1 / (2 * Real.pi) * (2 * Real.pi * ε) ^ (d : ℝ) /
        Real.sqrt |Astar.det| * Real.exp (-Hs / ε)
    have hCap : (fun ε => (GKEK.capDiff hd U P (Hs) a A B ε).toReal) ~[
        𝓝[>] (0 : ℝ)] capScale := by
      simpa only [capScale, a] using hCapRaw
    let timeScale : ℝ → ℝ := fun ε =>
      2 * Real.pi / GKEK.qsRate γ lam1 *
        Real.sqrt (|Astar.det| / Qa.det) * Real.exp ((Hs - U qa) / ε)
    have hMu : 0 < GKEK.qsRate γ lam1 := by
      unfold GKEK.qsRate
      have hRoot : γ < Real.sqrt (γ ^ 2 + 4 * lam1) := by
        apply Real.lt_sqrt_of_sq_lt
        have hFour : 0 < 4 * lam1 := mul_pos (by norm_num) hAstar.2.1
        nlinarith only [hFour, hγ]
      linarith only [hRoot]
    have hQaDet : 0 < Qa.det := hQa.1.det_pos
    have hE : ∀ y, inner ℝ n (E y) = 0 := hChart.2.2.1
    have hDet := GKEK.Internal.quadratic_saddle_det hd0 γ hγ Astar lam1 e hAstar E hE
    have hAstarDetFormula :
        (GKEK.qsTransverseMatrix Astar E).det = a / GKEK.qsRate γ lam1 *
          |Astar.det| := by
      simpa only [a] using hDet.2
    have hAstarDet : 0 < |Astar.det| := by
      have hQDet : 0 < (GKEK.qsTransverseMatrix Astar E).det := hDet.1.det_pos
      rw [hAstarDetFormula] at hQDet
      have hFactor : 0 < a / GKEK.qsRate γ lam1 := by
        rw [show a = γ * ‖n.p‖ ^ 2 by exact hChart.2.2.2.1]
        exact div_pos (mul_pos hγ (sq_pos_of_pos (norm_pos_iff.mpr hChart.2.1))) hMu
      by_contra hNot
      have hNonpos : |Astar.det| ≤ 0 := le_of_not_gt hNot
      have hProd : a / GKEK.qsRate γ lam1 * |Astar.det| ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hFactor.le hNonpos
      linarith only [hQDet, hProd]
    have hExact : ∀ ε, 0 < ε →
        GKEK.quadNumer U qa Qa ε / capScale ε = timeScale ε := by
      intro ε hε
      have hRootA : 0 < Real.sqrt |Astar.det| := Real.sqrt_pos.2 hAstarDet
      have hRootQ : 0 < Real.sqrt Qa.det := Real.sqrt_pos.2 hQaDet
      have hX : 0 < 2 * Real.pi * ε := by positivity
      have hPow : 0 < (2 * Real.pi * ε) ^ (d : ℝ) := Real.rpow_pos_of_pos hX _
      calc
        GKEK.quadNumer U qa Qa ε / capScale ε =
            2 * Real.pi / GKEK.qsRate γ lam1 *
              (Real.sqrt |Astar.det| / Real.sqrt Qa.det) *
              (Real.exp (-U qa / ε) / Real.exp (-Hs / ε)) := by
          rw [GKEK.quadNumer]
          dsimp [capScale]
          field_simp [ne_of_gt hε, hMu.ne', hQaDet.ne', hRootA.ne', hRootQ.ne',
            hPow.ne', ne_of_gt (Real.exp_pos (-Hs / ε))]
        _ = timeScale ε := by
          dsimp [timeScale]
          rw [← Real.sqrt_div (abs_nonneg Astar.det) Qa.det]
          rw [← Real.exp_sub]
          rw [show -U qa / ε - -Hs / ε = (Hs - U qa) / ε by ring]
    have hQuotient := (Asymptotics.IsEquivalent.refl :
      (fun ε => GKEK.quadNumer U qa Qa ε) ~[𝓝[>] (0 : ℝ)]
        (fun ε => GKEK.quadNumer U qa Qa ε)).div hCap
    have hQuotient' :
        (fun ε => GKEK.quadNumer U qa Qa ε /
          (GKEK.capDiff hd U P Hs a A B ε).toReal) ~[𝓝[>] (0 : ℝ)]
          timeScale := by
      exact hQuotient.trans_eventuallyEq (by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        exact hExact ε hε)
    exact hTimeRatio.trans hQuotient'

end GKEK.Internal.Examples.Quadratic

end
