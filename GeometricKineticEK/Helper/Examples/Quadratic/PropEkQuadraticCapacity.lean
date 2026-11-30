/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Examples.Quadratic.PropEkQuadraticCapacityApplication
public import GeometricKineticEK.Helper.Examples.Quadratic.PropEkQuadraticProfileIntegrals

/-! # Capacity asymptotics at a quadratic saddle -/

@[expose] public section

open Asymptotics Filter MeasureTheory Set Topology
open scoped Asymptotics Matrix ENNReal

namespace GKEK.Internal.Examples.Quadratic

private theorem quadraticCapacityProfileFormula {d : ℕ} (hd0 : 0 < d)
    (γ lam1 Hs ε : ℝ) (hγ : 0 < γ) (Astar : Matrix (Fin d) (Fin d) ℝ)
    (e : GKEK.Pos d) (hAstar : GKEK.MorseIndexOne Astar lam1 e)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (hE : ∀ y, inner ℝ (GKEK.qsNormal γ lam1 e) (E y) = 0)
    (a μ : ℝ) (ha : 0 < a) (hμ : 0 < μ)
    (ha_eq : a = GKEK.qsDiff γ lam1) (hμ_eq : μ = GKEK.qsRate γ lam1)
    (hε : 0 < ε) :
    let Q := GKEK.qsTransverseMatrix Astar E
    ε * a * Real.exp (-Hs / ε) *
        ((2 * Real.pi * ε) ^ ((2 * d - 1 : ℝ) / 2) / Real.sqrt Q.det) /
        Real.sqrt (2 * Real.pi * a * ε / μ) =
      μ / (2 * Real.pi) * (2 * Real.pi * ε) ^ (d : ℝ) /
        Real.sqrt |Astar.det| * Real.exp (-Hs / ε) := by
  let δ : ℝ := |Astar.det|
  let Q : Matrix (Fin (2 * d - 1)) (Fin (2 * d - 1)) ℝ :=
    GKEK.qsTransverseMatrix Astar E
  let x : ℝ := 2 * Real.pi * ε
  have hdet := GKEK.Internal.quadratic_saddle_det hd0 γ hγ Astar lam1 e hAstar E hE
  have hQdet : Q.det = a / μ * δ := by
    rw [ha_eq, hμ_eq]
    simpa only [Q, δ] using hdet.2
  have hδ : 0 < δ := by
    have hq : 0 < Q.det := hdet.1.det_pos
    rw [hQdet] at hq
    have hfactor : 0 < a / μ := div_pos ha hμ
    by_contra hn
    have hnonpos : δ ≤ 0 := le_of_not_gt hn
    have := mul_nonpos_of_nonneg_of_nonpos hfactor.le hnonpos
    linarith
  have hx : 0 < x := by dsimp [x]; positivity
  have hfactor : 0 < a / μ := div_pos ha hμ
  have hroot : Real.sqrt Q.det * Real.sqrt (a * x / μ) =
      (a / μ) * Real.sqrt δ * Real.sqrt x := by
    rw [hQdet, show a * x / μ = (a / μ) * x by ring,
      Real.sqrt_mul hfactor.le δ, Real.sqrt_mul hfactor.le x]
    calc
      (Real.sqrt (a / μ) * Real.sqrt δ) *
          (Real.sqrt (a / μ) * Real.sqrt x) =
          (Real.sqrt (a / μ) * Real.sqrt (a / μ)) * Real.sqrt δ * Real.sqrt x := by ring
      _ = (a / μ) * Real.sqrt δ * Real.sqrt x := by
        rw [← pow_two (Real.sqrt (a / μ)), Real.sq_sqrt hfactor.le]
  have hroot' : Real.sqrt (a / μ * |Astar.det|) * Real.sqrt (a * x / μ) =
      (a / μ) * Real.sqrt |Astar.det| * Real.sqrt x := by
    have hArg : a / μ * |Astar.det| = Q.det := by rw [hQdet]
    calc
      Real.sqrt (a / μ * |Astar.det|) * Real.sqrt (a * x / μ) =
          Real.sqrt Q.det * Real.sqrt (a * x / μ) := by rw [hArg]
      _ = _ := hroot
  have hExp : 1 + ((2 * d - 1 : ℝ) / 2) - 1 / 2 = (d : ℝ) := by
    ring
  have hPow : x * x ^ ((2 * d - 1 : ℝ) / 2) / Real.sqrt x = x ^ (d : ℝ) := by
    calc
      x * x ^ ((2 * d - 1 : ℝ) / 2) / Real.sqrt x =
          x ^ (1 + ((2 * d - 1 : ℝ) / 2)) / x ^ (1 / 2) := by
        rw [Real.sqrt_eq_rpow x]
        field_simp [ne_of_gt hx, ne_of_gt (Real.rpow_pos_of_pos hx (1 / 2 : ℝ))]
        calc
          x * x ^ ((2 * d - 1 : ℝ) / 2) =
              x ^ (1 : ℝ) * x ^ ((2 * d - 1 : ℝ) / 2) := by rw [Real.rpow_one]
          _ = x ^ (1 + ((2 * d - 1 : ℝ) / 2)) :=
            (Real.rpow_add hx 1 ((2 * d - 1 : ℝ) / 2)).symm
          _ = x ^ ((2 + (2 * d - 1 : ℝ)) / 2) := by congr 1; ring
      _ = x ^ (1 + ((2 * d - 1 : ℝ) / 2) - 1 / 2) :=
        (Real.rpow_sub hx _ _).symm
      _ = x ^ (d : ℝ) := by rw [hExp]
  have hεeq : ε = x / (2 * Real.pi) := by
    dsimp [x]
    field_simp
  have hscale : ε * x ^ ((2 * d - 1 : ℝ) / 2) / Real.sqrt x =
      (1 / (2 * Real.pi)) * x ^ (d : ℝ) := by
    rw [hεeq]
    rw [← hPow]
    field_simp
  dsimp [δ, Q, x]
  rw [hQdet]
  rw [show 2 * Real.pi * a * ε / μ = a * (2 * Real.pi * ε) / μ by ring]
  calc
    ε * a * Real.exp (-Hs / ε) *
        ((2 * Real.pi * ε) ^ ((2 * d - 1 : ℝ) / 2) /
          Real.sqrt (a / μ * |Astar.det|)) /
        Real.sqrt (a * (2 * Real.pi * ε) / μ) =
      ε * a * Real.exp (-Hs / ε) *
        ((2 * Real.pi * ε) ^ ((2 * d - 1 : ℝ) / 2) /
          (a / μ * Real.sqrt |Astar.det| * Real.sqrt (2 * Real.pi * ε))) := by
            calc
              _ = ε * a * Real.exp (-Hs / ε) *
                  ((2 * Real.pi * ε) ^ ((2 * d - 1 : ℝ) / 2) /
                    (Real.sqrt (a / μ * |Astar.det|) *
                      Real.sqrt (a * (2 * Real.pi * ε) / μ))) := by ring
              _ = _ := by rw [hroot']
    _ = μ / (2 * Real.pi) * (2 * Real.pi * ε) ^ (d : ℝ) /
        Real.sqrt |Astar.det| * Real.exp (-Hs / ε) := by
          have hmain : ε * a * Real.exp (-Hs / ε) *
              ((2 * Real.pi * ε) ^ ((2 * d - 1 : ℝ) / 2) /
                (a / μ * Real.sqrt |Astar.det| * Real.sqrt (2 * Real.pi * ε))) =
              μ * Real.exp (-Hs / ε) / Real.sqrt |Astar.det| *
                (ε * (2 * Real.pi * ε) ^ ((2 * d - 1 : ℝ) / 2) /
                  Real.sqrt (2 * Real.pi * ε)) := by
            field_simp [ne_of_gt ha, ne_of_gt hμ, ne_of_gt hδ]
          rw [hmain]
          have hscale' : ε * (2 * Real.pi * ε) ^ ((2 * d - 1 : ℝ) / 2) /
              Real.sqrt (2 * Real.pi * ε) =
              (1 / (2 * Real.pi)) * (2 * Real.pi * ε) ^ (d : ℝ) := by
            simpa only [x] using hscale
          rw [hscale']
          ring

/-- The capacity step in the proof of Proposition (prop:ek-quadratic): manuscript equation
2702--2706. The profile capacity and determinant identity give the explicit quadratic saddle
capacity equivalent. -/
theorem propEkQuadraticCapacity {d : ℕ} (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (qa qb qs : GKEK.Pos d)
    (hStanding : GKEK.Standing U qa qb) (γ : ℝ) (hγ : 0 < γ) (lam1 : ℝ)
    (e : GKEK.Pos d) (Astar : Matrix (Fin d) (Fin d) ℝ)
    (hAstar : GKEK.MorseIndexOne Astar lam1 e) (Hs : ℝ)
    (hExp : GKEK.QuadSaddleExpansion U qs Hs Astar)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (hChart : GKEK.DiffChart γ (GKEK.qsNormal γ lam1 e) E P
      (GKEK.qsDiff γ lam1))
    (r₀ C rs₀ : ℝ) (hr₀ : 0 < r₀) (hC : 0 ≤ C) (hrs₀ : 0 < rs₀)
    (h4rs₀ : 4 * rs₀ < r₀)
    (hProfiles : ∀ rs ∈ Ioc 0 rs₀,
      GKEK.DiffProfiles U (GKEK.Phase.mk qs 0) P Hs rs
        ({s | GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2 < 4 * rs},
          {y | (1 / 2) * GKEK.hamHessForm Astar (E y) < rs})
        r₀ (fun s => GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2)
        (fun y => (1 / 2) * GKEK.hamHessForm Astar (E y)) (fun t => C * t ^ (3 / 2 : ℝ)))
    (rsDef : ℝ) (hrsDef : 0 < rsDef)
    (hDefect : ∀ rs ∈ Ioc 0 rsDef,
      GKEK.DiffDefect U (GKEK.Phase.mk qs 0) P Hs
        ({s | GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2 < 4 * rs},
          {y | (1 / 2) * GKEK.hamHessForm Astar (E y) < rs})
        (fun s => GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2)
        (fun y => (1 / 2) * GKEK.hamHessForm Astar (E y))
        (fun ε => ε ^ (3 / 4 : ℝ)))
    (rs : ℝ) (hrs : rs ∈ Ioc 0 rs₀ ∩ Ioc 0 rsDef)
    (hGlobal : GKEK.DiffGlobal U qa qb (GKEK.Phase.mk qs 0)
      (GKEK.qsNormal γ lam1 e) P Hs rs
      ({s | GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2 < 4 * rs},
        {y | (1 / 2) * GKEK.hamHessForm Astar (E y) < rs})
      (fun s => GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2))
    (lam : ℝ) (hLevel : GKEK.IsLevel U qa qb lam) (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (hAplace : GKEK.DiffPlacement U (GKEK.Phase.mk qs 0) P Hs rs
      ({s | GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2 < 4 * rs},
        {y | (1 / 2) * GKEK.hamHessForm Astar (E y) < rs}) A)
    (hBplace : GKEK.DiffPlacement U (GKEK.Phase.mk qs 0) P Hs rs
      ({s | GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2 < 4 * rs},
        {y | (1 / 2) * GKEK.hamHessForm Astar (E y) < rs}) B) :
    let F : ℝ → ℝ := fun ε => GKEK.qsRate γ lam1 / (2 * Real.pi) *
      (2 * Real.pi * ε) ^ (d : ℝ) / Real.sqrt |Astar.det| * Real.exp (-Hs / ε)
    ∃ ηA ηB : ℝ → Measure (GKEK.Phase d),
      (∀ ε, 0 < ε → GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
        (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) (ηA ε) (ηB ε)) ∧
      (fun ε => (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal) ~[
        𝓝[>] (0 : ℝ)] F ∧
      (fun ε => (GKEK.capDiff hd U P Hs (GKEK.qsDiff γ lam1) A B ε).toReal) ~[
        𝓝[>] (0 : ℝ)] F := by
  classical
  have hdim : Module.finrank ℝ (GKEK.Phase d) = 2 * d := by
    calc
      _ = Module.finrank ℝ (GKEK.Pos d × GKEK.Pos d) :=
        (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).finrank_eq
      _ = d + d := by simp [GKEK.Pos, Module.finrank_prod]
      _ = 2 * d := by omega
  have hd0 : 0 < d := by rw [hdim] at hd; omega
  have h4rs : 4 * rs < r₀ := by
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hrs.1.2 (by norm_num)) h4rs₀
  let a : ℝ := GKEK.qsDiff γ lam1
  let μ : ℝ := GKEK.qsRate γ lam1
  let g : ℝ → ℝ := fun s => μ / (2 * a) * s ^ 2
  let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
    fun y => (1 / 2) * GKEK.hamHessForm Astar (E y)
  let I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))) :=
    ({s | g s < 4 * rs}, {y | G y < rs})
  let M : ℝ → ℝ := fun ε => GKEK.Internal.Diffusive.modelCapacity ε a Hs
    (GKEK.Internal.Diffusive.transverseProfileIntegral G I.2 ε)
    (GKEK.Internal.Diffusive.profileIntegral g I.1 ε)
  let F : ℝ → ℝ := fun ε => μ / (2 * Real.pi) * (2 * Real.pi * ε) ^ (d : ℝ) /
    Real.sqrt |Astar.det| * Real.exp (-Hs / ε)
  have hApp := GKEK.Internal.Examples.Quadratic.propEkQuadraticCapacityApplication
    hd U qa qb qs hStanding γ hγ lam1 e Astar hAstar Hs hExp E P hChart
    r₀ C rs₀ hr₀ hC hrs₀ h4rs₀ hProfiles rsDef hrsDef hDefect rs hrs hGlobal
    lam hLevel A B hA hB hAplace hBplace
  have hIntegrals := GKEK.Internal.Examples.Quadratic.propEkQuadraticProfileIntegrals
    hd0 γ hγ Astar lam1 e hAstar E P hChart r₀ rs hr₀ hrs.1.1 h4rs
  rcases hIntegrals with ⟨hIg, hZG⟩
  have hlam1 : 0 < lam1 := hAstar.2.1
  have hμ : 0 < μ := by
    unfold μ GKEK.qsRate
    have hsqrt : γ < Real.sqrt (γ ^ 2 + 4 * lam1) := by
      apply Real.lt_sqrt_of_sq_lt
      have hfour : 0 < 4 * lam1 := mul_pos (by norm_num) hlam1
      linarith only [hfour]
    linarith only [hsqrt]
  have ha : 0 < a := by
    unfold a GKEK.qsDiff
    positivity
  have hE : ∀ y, inner ℝ (GKEK.qsNormal γ lam1 e) (E y) = 0 := hChart.2.2.1
  have hDet := GKEK.Internal.quadratic_saddle_det hd0 γ hγ Astar lam1 e hAstar E hE
  have hQDet : Matrix.det (GKEK.qsTransverseMatrix Astar E) = a / μ *
      |Astar.det| := by simpa [a, μ] using hDet.2
  let L : ℝ → ℝ := fun ε => Real.sqrt (2 * Real.pi * a * ε / μ)
  let T : ℝ → ℝ := fun ε => (2 * Real.pi * ε) ^ ((2 * d - 1 : ℝ) / 2) /
    Real.sqrt (Matrix.det (GKEK.qsTransverseMatrix Astar E))
  have hIg' : GKEK.Internal.Diffusive.profileIntegral g I.1 ~[𝓝[>] (0 : ℝ)] L := by
    change (fun ε => ∫ s in I.1, Real.exp (-g s / ε)) ~[𝓝[>] (0 : ℝ)] L
    simpa only [L, I, g, μ, a] using hIg
  have hZG' : GKEK.Internal.Diffusive.transverseProfileIntegral G I.2 ~[
      𝓝[>] (0 : ℝ)] T := by
    change (fun ε => ∫ y in I.2, Real.exp (-G y / ε)) ~[𝓝[>] (0 : ℝ)] T
    simpa only [T, G, I] using hZG
  have hModel : M ~[𝓝[>] (0 : ℝ)] fun ε =>
      (ε * a * Real.exp (-Hs / ε) * T ε) / L ε := by
    have hquot := hZG'.div hIg'
    have hPref : (fun ε : ℝ => ε * a * Real.exp (-Hs / ε)) ~[𝓝[>] (0 : ℝ)]
        (fun ε => ε * a * Real.exp (-Hs / ε)) := Asymptotics.IsEquivalent.refl
    have hscaled := hPref.mul hquot
    convert hscaled using 1 <;> ext ε <;>
      simp only [M, GKEK.Internal.Diffusive.modelCapacity, Pi.mul_apply,
        Pi.inv_apply, div_eq_mul_inv] <;> ring
  have hFormula (ε : ℝ) (hε : 0 < ε) :
      (ε * a * Real.exp (-Hs / ε) * T ε) / L ε = F ε := by
    simpa only [T, L, F, a, μ] using
      quadraticCapacityProfileFormula hd0 γ lam1 Hs ε hγ Astar e hAstar E hE
        (GKEK.qsDiff γ lam1) (GKEK.qsRate γ lam1)
        (by simpa [a] using ha) (by simpa [μ] using hμ) rfl rfl hε
  have hFormula' : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (ε * a * Real.exp (-Hs / ε) * T ε) / L ε = F ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hFormula ε hε
  have hMFinal : M ~[𝓝[>] (0 : ℝ)] F := hModel.congr_right hFormula'
  rcases hApp with ⟨ηA, ηB, hSource, _hGuard, hMass, hCapacity⟩
  exact ⟨ηA, ηB, hSource, hMass.trans hMFinal, hCapacity.trans hMFinal⟩

end GKEK.Internal.Examples.Quadratic

end
