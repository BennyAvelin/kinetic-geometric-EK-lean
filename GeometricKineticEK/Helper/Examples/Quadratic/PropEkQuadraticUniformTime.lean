/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Examples.Quadratic.EncDiffusiveSaddleAssembly
public import GeometricKineticEK.Helper.Examples.Quadratic.PropEkQuadraticCommonNeighborhood
public import GeometricKineticEK.Helper.Examples.Quadratic.PropEkQuadraticTime
public import GeometricKineticEK.Helper.Examples.WellMass.RemEkUniform

/-! # Uniform hitting-time asymptotics at a quadratic saddle -/

@[expose] public section

open Filter Topology Set Asymptotics
open scoped Asymptotics Matrix

namespace GKEK.Internal.Examples.Quadratic

/-- The uniform time step in the proof of Proposition (prop:ek-quadratic) and the frozen: combine
the center-time equivalent with the uniform relative-time estimate on the common neighborhood. -/
theorem propEkQuadraticUniformTime {d : ℕ} (hd0 : 0 < d)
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
          ((fun ε => (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0)).toReal) ~[
            𝓝[>] (0 : ℝ)]
            (fun ε => 2 * Real.pi / GKEK.qsRate γ lam1 *
              Real.sqrt (|Astar.det| / Qa.det) * Real.exp ((Hs - U qa) / ε))) ∧
          ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V₀,
            GKEK.Raw.hitTime (w ε) x < ⊤ ∧
              |(GKEK.Raw.hitTime (w ε) x).toReal /
                (2 * Real.pi / GKEK.qsRate γ lam1 *
                  Real.sqrt (|Astar.det| / Qa.det) * Real.exp ((Hs - U qa) / ε)) - 1| ≤ η := by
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
  let timeScale : ℝ → ℝ := fun ε =>
    2 * Real.pi / GKEK.qsRate γ lam1 *
      Real.sqrt (|Astar.det| / Qa.det) * Real.exp ((Hs - U qa) / ε)
  obtain ⟨Vtime, hVtime, hVtimeOpen, _hTimeBranch, hTimeCallback⟩ :=
    GKEK.Internal.Examples.Quadratic.propEkQuadraticTime hd0 hd U qa qb qs hStanding Qa hQa
      γ hγ lam1 e Astar hAstar Hs hExp E P hChart r₀ C rs₀ rsDef hr₀ hC hrs₀ h4rs₀
      hrsDef hProfiles hDefect B
  obtain ⟨Vcommon, hVcommon, hVcommonOpen, hCommonBranch⟩ :=
    GKEK.Internal.Examples.Quadratic.propEkQuadraticCommonNeighborhood
      hd0 hd U qa qb qs hStanding Qa hQa B γ hγ lam1 e Hs E P hChart
  let V₀ : Set (GKEK.Phase d) := Vtime ∩ Vcommon
  have hxaTime : xa ∈ Vtime := mem_of_mem_nhds hVtime
  have hxaCommon : xa ∈ Vcommon := mem_of_mem_nhds hVcommon
  have hxaV₀ : xa ∈ V₀ := ⟨hxaTime, hxaCommon⟩
  have hV₀Open : IsOpen V₀ := hVtimeOpen.inter hVcommonOpen
  have hV₀ : V₀ ∈ 𝓝 xa := hV₀Open.mem_nhds hxaV₀
  have hV₀time : V₀ ⊆ Vtime := Set.inter_subset_left
  have hV₀common : V₀ ⊆ Vcommon := Set.inter_subset_right
  rcases hCommonBranch with hNoLevel | ⟨hCommonAvoid, hCommonGeometry⟩
  · refine ⟨V₀, hV₀, hV₀Open, Or.inl hNoLevel, ?_⟩
    intro rs hrs hGlobal lam hLevel hBterminal hBplace A hAsub hAterminal
      hAplace w hw
    exact False.elim (hNoLevel ⟨lam, hLevel, hBterminal⟩)
  · rcases hCommonGeometry with
      ⟨Vquad, Vlev, hVquad, hVquadOpen, hVcommonQuad, hVcommonLev,
        ρ, b₁, b₂, b₃, rq, rp, Q₀, Δ₀, hGeometry⟩
    rcases hGeometry with ⟨_hClosedB, hRest⟩
    rcases hRest with ⟨_hXaNotB, hRest⟩
    rcases hRest with ⟨_hRho, hRest⟩
    rcases hRest with ⟨_hDisjoint, hRest⟩
    rcases hRest with ⟨_hMinimum, hRest⟩
    rcases hRest with ⟨_hCenterLess, hRest⟩
    rcases hRest with ⟨_hb₁₂, hRest⟩
    rcases hRest with ⟨_hb₂₃, hRest⟩
    rcases hRest with ⟨_hb₃Sphere, hRest⟩
    rcases hRest with ⟨_hrq, hRest⟩
    rcases hRest with ⟨_hrp, hRest⟩
    rcases hRest with ⟨_hQeq, hRest⟩
    rcases hRest with ⟨_hQopen, hRest⟩
    rcases hRest with ⟨_hVlevOpen, hRest⟩
    rcases hRest with ⟨_hXaVlev, hRest⟩
    rcases hRest with ⟨_hVlevClosure, hRest⟩
    rcases hRest with ⟨_hVlevAvoid, hRest⟩
    rcases hRest with ⟨_hQclosure, hRest⟩
    rcases hRest with ⟨_hDeltaEq, hRest⟩
    rcases hRest with ⟨hDeltaPos, hRest⟩
    rcases hRest with ⟨_hQuadraticCallback, hLevelCallback⟩
    have hV₀lev : V₀ ⊆ Vlev := hV₀common.trans hVcommonLev
    have hVB : V₀ ⊆ Bᶜ := hV₀common.trans hCommonAvoid
    refine ⟨V₀, hV₀, hV₀Open, Or.inr hVB, ?_⟩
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
    have hCase :
        (∃ hdP : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1,
          GKEK.CuspSaddle hdP U qa qb) ∨
        (∃ hdP : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1,
          GKEK.Internal.Assembly.SeparableCuspSaddle hdP U qa qb) ∨
        ∃ hdΦ : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1,
          ∃ z' n' : GKEK.Phase d,
          ∃ E' : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d,
          ∃ P' : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d,
          ∃ Hs' a' rs' : ℝ, ∃ I' : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))),
            GKEK.DiffusiveSaddle hdΦ U γ qa qb z' n' E' P' Hs' a' rs' I' := by
      exact Or.inr (Or.inr ⟨hd, z, n, E, P, Hs, a, rs, Irs, hSaddle⟩)
    let c : ℝ := Δ₀ / 8
    have hc : 0 < c := by
      dsimp [c]
      exact div_pos hDeltaPos (by norm_num)
    have hcDelta : c < Δ₀ / 4 := by
      dsimp [c]
      linarith only [hDeltaPos]
    obtain ⟨C₀, ε₀, _hC₀, hε₀, hBound⟩ :=
      hLevelCallback lam hLevel hBterminal rs Irs hSaddle c hc hcDelta
    have hCenterTarget :=
      hTimeCallback rs hrs hGlobal lam hLevel hBterminal hBplace A
        (hAsub.trans hV₀time) hAterminal hAplace w hw
    have hCenter : (fun ε => (GKEK.Raw.hitTime (w ε) xa).toReal) ~[
        𝓝[>] (0 : ℝ)] timeScale := by
      simpa only [xa, timeScale] using hCenterTarget
    have hmain := hBound w hw
    have hsmall : ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        C₀ * Real.exp (-c / ε) < η := by
      intro η hη
      have h1 : Tendsto (fun ε : ℝ => c * ε⁻¹) (𝓝[>] 0) atTop :=
        tendsto_inv_nhdsGT_zero.const_mul_atTop hc
      have h2 : Tendsto (fun ε : ℝ => -(c * ε⁻¹)) (𝓝[>] 0) atBot :=
        tendsto_neg_atTop_atBot.comp h1
      have h3 : Tendsto (fun ε : ℝ => Real.exp (-(c * ε⁻¹)))
          (𝓝[>] 0) (𝓝 0) := Real.tendsto_exp_atBot.comp h2
      have h4 := h3.const_mul C₀
      have h5 : Tendsto (fun ε : ℝ => C₀ * Real.exp (-c / ε))
          (𝓝[>] 0) (𝓝 0) := by
        simpa [neg_div, div_eq_mul_inv] using h4
      exact h5.eventually (Iio_mem_nhds hη)
    have hIoo : Set.Ioo (0 : ℝ) ε₀ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hε₀
    have hfinite : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V₀,
        GKEK.Raw.hitTime (w ε) x < ⊤ := by
      filter_upwards [hIoo] with ε hε x hx
      obtain ⟨_, _, _, hpoint⟩ := hmain ε hε.1 hε.2
      exact (hpoint x (hV₀common hx)).1
    have hpositive : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        0 < (GKEK.Raw.hitTime (w ε) xa).toReal := by
      filter_upwards [hIoo] with ε hε
      exact (hmain ε hε.1 hε.2).2.1
    have hrelative : ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V₀,
        |(GKEK.Raw.hitTime (w ε) x).toReal /
            (GKEK.Raw.hitTime (w ε) xa).toReal - 1| ≤ η := by
      intro η hη
      filter_upwards [hIoo, hsmall η hη] with ε hε herror x hx
      obtain ⟨_, _, _, hpoint⟩ := hmain ε hε.1 hε.2
      exact le_of_lt ((hpoint x (hV₀common hx)).2.trans_lt herror)
    have hUniform := GKEK.Internal.Examples.WellMass.remEkUniform B V₀ hVB xa
      (fun ε x => GKEK.Raw.hitTime (w ε) x) timeScale hfinite hpositive hrelative hCenter
    refine ⟨hCenterTarget, ?_⟩
    intro η hη
    filter_upwards [hfinite, hUniform η hη] with ε hfiniteε hUniformε x hx
    exact ⟨hfiniteε x hx, hUniformε x hx⟩

end GKEK.Internal.Examples.Quadratic

end
