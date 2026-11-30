/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Examples.Corner.PropEkGlobalCornerExampleChartProfiles
public import GeometricKineticEK.Helper.Examples.Corner.PropEkGlobalCornerExampleBridgeChoice
public import GeometricKineticEK.Helper.Examples.Corner.PropEkGlobalCornerExampleGlobalConditions
public import GeometricKineticEK.Helper.Examples.Corner.PropEkGlobalCornerExampleCenterClearance
public import GeometricKineticEK.Helper.Examples.Corner.PropEkGlobalCornerExampleConnection
public import GeometricKineticEK.Helper.Examples.Corner.PropEkGlobalCornerExampleAxisTrapping
public import GeometricKineticEK.Helper.Examples.Corner.PropEkGlobalCornerExampleCutoff
public import GeometricKineticEK.Helper.Examples.Corner.PropEkGlobalCornerExampleBoundarySigns
public import GeometricKineticEK.Helper.Examples.Corner.PropEkGlobalCornerExampleSeparation
public import GeometricKineticEK.Helper.Examples.Quadratic.EncDiffusiveSaddleAssembly

/-! # The frozen diffusive saddle of the corner example -/

@[expose] public section

open Set Topology Asymptotics

namespace GKEK.Internal.Examples.Corner

private theorem cornerRpowFour (x : ℝ) : x ^ (4 : ℝ) = x ^ 4 := by
  change x ^ ((4 : ℕ) : ℝ) = x ^ 4
  exact Real.rpow_natCast x 4

private theorem cornerAbsPowFour (x : ℝ) : |x| ^ 4 = x ^ 4 := by
  calc
    |x| ^ 4 = |x ^ 4| := (abs_pow x 4).symm
    _ = x ^ 4 := abs_of_nonneg (by positivity)

private theorem cornerBoundarySmall (γ r : ℝ) (hγ : 0 < γ) (hr : 0 < r)
    (hbound : r < γ ^ 4 / 64) :
    Real.sqrt (2 * r) / γ < (r / 8) ^ (1 / 4 : ℝ) := by
  have h64' : r * 64 < γ ^ 4 :=
    (lt_div_iff₀ (by norm_num : (0 : ℝ) < 64)).mp hbound
  have h64 : 64 * r < γ ^ 4 := by
    calc
      64 * r = r * 64 := by ring
      _ < γ ^ 4 := h64'
  have h32 : 32 * r < γ ^ 4 := by linarith
  let x : ℝ := Real.sqrt (2 * r) / γ
  let y : ℝ := (r / 8) ^ (1 / 4 : ℝ)
  have hx : 0 < x := by positivity
  have hy : 0 < y := Real.rpow_pos_of_pos (by positivity) _
  have hxpow : x ^ 4 = 4 * r ^ 2 / γ ^ 4 := by
    dsimp [x]
    rw [div_pow]
    have hsqrt : (Real.sqrt (2 * r)) ^ 4 = (2 * r) ^ 2 := by
      calc
        (Real.sqrt (2 * r)) ^ 4 = ((Real.sqrt (2 * r)) ^ 2) ^ 2 := by ring
        _ = (2 * r) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
    rw [hsqrt]
    ring
  have hypow : y ^ 4 = r / 8 := by
    dsimp [y]
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ r / 8) (1 / 4 : ℝ) 4]
    norm_num
  have hmul : 32 * r ^ 2 < γ ^ 4 * r := by
    calc
      32 * r ^ 2 = (32 * r) * r := by ring
      _ < γ ^ 4 * r := mul_lt_mul_of_pos_right h32 hr
  have hpow : x ^ 4 < y ^ 4 := by
    rw [hxpow, hypow]
    rw [div_lt_div_iff₀ (by positivity : 0 < γ ^ 4)
      (by norm_num : (0 : ℝ) < 8)]
    nlinarith only [hmul]
  simpa [x, y] using lt_of_pow_lt_pow_left₀ 4 hy.le hpow

private theorem cornerPsProfilesEq (γ : ℝ)
    (Ψ : GKEK.Pos 1 ≃ᵃⁱ[ℝ] GKEK.Chart 0)
    (E : EuclideanSpace ℝ (Fin 1) →ₗᵢ[ℝ] GKEK.Phase 1)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin 1) → ℝ)
    (hDir : GKEK.psDir Ψ = EuclideanSpace.single 0 1)
    (hE : ∀ y, E y = (WithLp.ofLp y 0) •
      GKEK.psTransverse γ (EuclideanSpace.single (0 : Fin 1) 1))
    (hCanonical : (∀ s, g s = (Real.sqrt (1 + γ ^ 2) / γ) ^ 4 * s ^ 4) ∧
      (∀ y, G y = γ ^ 2 / (2 * (1 + γ ^ 2)) * (WithLp.ofLp y 0) ^ 2)) :
    (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).1 = g ∧
      (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).2 = G := by
  have htransNorm :
      ‖GKEK.psTransverse γ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ = 1 := by
    have h := E.norm_map
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1))
    rw [hE] at h
    simpa using h
  have hinner (y : EuclideanSpace ℝ (Fin 1)) :
      inner ℝ (E y)
        (GKEK.psTransverse γ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) =
          WithLp.ofLp y 0 := by
    rw [hE y, real_inner_smul_left, real_inner_self_eq_norm_sq, htransNorm]
    simp
  constructor
  · funext s
    change 1 * (GKEK.psL γ / γ) ^ (4 : ℝ) * |s| ^ (4 : ℝ) = g s
    calc
      1 * (GKEK.psL γ / γ) ^ (4 : ℝ) * |s| ^ (4 : ℝ) =
          (Real.sqrt (1 + γ ^ 2) / γ) ^ 4 * s ^ 4 := by
        rw [cornerRpowFour, cornerRpowFour, cornerAbsPowFour s]
        simp only [one_mul, GKEK.psL]
      _ = g s := (hCanonical.1 s).symm
  · funext y
    unfold GKEK.psProfiles
    change γ ^ 2 / (2 * GKEK.psL γ ^ 2) *
        (inner ℝ (E y) (GKEK.psTransverse γ (GKEK.psDir Ψ))) ^ 2 +
        (fun _ : EuclideanSpace ℝ (Fin 0) => 0)
          (WithLp.ofLp (Ψ.linearIsometryEquiv (E y).q)).2 +
        ‖(WithLp.ofLp (Ψ.linearIsometryEquiv (E y).p)).2‖ ^ 2 / 2 = G y
    have hqtail :
        (WithLp.ofLp (Ψ.linearIsometryEquiv (E y).q)).2 = 0 := Subsingleton.elim _ _
    have hptail :
        (WithLp.ofLp (Ψ.linearIsometryEquiv (E y).p)).2 = 0 := Subsingleton.elim _ _
    rw [hDir, hinner y, hqtail, hptail, hCanonical.2 y]
    simp [GKEK.psL, Real.sq_sqrt (by positivity : 0 ≤ 1 + γ ^ 2)]

/-- The saddle package step in the proof of Proposition (prop:ek-global-corner-example), sourced
from `GeometricKineticEK/Frozen/Thm/example_global_corner.lean`: assemble the corner chart, fixed
bridge, global clauses, and capacity callback with one shared choice of scale. -/
theorem saddlePackage (hd : Module.finrank ℝ (GKEK.Phase 1) = (2 * 1 - 1) + 1) (γ : ℝ) (hγ : 0 < γ)
      : let qa : GKEK.Pos 1 := EuclideanSpace.single 0 (-1)
        let qb : GKEK.Pos 1 := EuclideanSpace.single 0 1
        ∃ (Ψ : GKEK.Pos 1 ≃ᵃⁱ[ℝ] GKEK.Chart 0) (O : Set (GKEK.Pos 1)) (E : EuclideanSpace ℝ (Fin 1)
      →ₗᵢ[ℝ] GKEK.Phase 1) (P : GKEK.Chart 1 ≃L[ℝ] GKEK.Phase 1) (r₀ rs₀ C rstar : ℝ) (IY : Set ℝ ×
      Set (EuclideanSpace ℝ (Fin 1))) (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin 1) → ℝ),
      GKEK.DiffusiveSaddle hd GKEK.cornerU γ qa qb 0 (GKEK.psNormal γ (EuclideanSpace.single 0
      1)) E P 1 (γ / (1 + γ ^ 2)) rstar IY ∧ GKEK.DiffGlobal GKEK.cornerU qa qb 0
      (GKEK.psNormal γ (EuclideanSpace.single 0 1)) P 1 rstar IY (GKEK.psProfiles γ 1 4 Ψ (fun
      _ => 0) E).1 ∧ @GKEK.DiffChart 1 γ (GKEK.psNormal γ (EuclideanSpace.single 0 1)) E P (γ
      / (1 + γ ^ 2)) ∧ IsOpen O ∧ GKEK.psDir Ψ = EuclideanSpace.single 0 1 ∧ Ψ.symm 0 = 0 ∧
      Ψ.symm 0 ∈ O ∧ EqOn GKEK.cornerU (fun q => 1 - |(WithLp.ofLp (Ψ q)).1| ^ (4 : ℝ)) O ∧ 0 <
      r₀ ∧ 0 < rs₀ ∧ 4 * rs₀ < r₀ ∧ 0 ≤ C ∧ rstar ∈ Ioc (0 : ℝ) rs₀ ∧ Real.sqrt (2 * rstar) / γ <
      (rstar / 8) ^ (1 / 4 : ℝ) ∧ IY = ({s | g s < 4 * rstar}, {y | G y < rstar}) ∧ IY = ({s |
      (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).1 s < 4 * rstar}, {y | (GKEK.psProfiles γ 1 4 Ψ
      (fun _ => 0) E).2 y < rstar}) ∧ (∀ s, g s = (Real.sqrt (1 + γ ^ 2) / γ) ^ 4 * s ^ 4) ∧ (∀ y, G
      y = γ ^ 2 / (2 * (1 + γ ^ 2)) * (WithLp.ofLp y 0) ^ 2) ∧ (∀ s y, (GKEK.psProfiles γ 1 4 Ψ
      (fun _ => 0) E).1 s < r₀ → (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).2 y < r₀ →
      (GKEK.Phase.mk (Ψ.symm 0) 0 + P (WithLp.toLp 2 (s, y))).q ∈ O) ∧ (∀ rs ∈ Ioc (0 : ℝ) rs₀,
      GKEK.DiffProfiles GKEK.cornerU (GKEK.Phase.mk (Ψ.symm 0) 0) P 1 rs ({s |
      (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).1 s < 4 * rs}, {y | (GKEK.psProfiles γ 1 4 Ψ
      (fun _ => 0) E).2 y < rs}) r₀ (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).1
      (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).2 (fun t => C * t ^ (5 / 4 : ℝ)) ∧
      GKEK.DiffDefect GKEK.cornerU (GKEK.Phase.mk (Ψ.symm 0) 0) P 1 ({s | (GKEK.psProfiles
      γ 1 4 Ψ (fun _ => 0) E).1 s < 4 * rs}, {y | (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).2 y <
      rs}) (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).1 (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0)
      E).2 (fun ε => ε ^ (3 / 4 : ℝ))) ∧ (∀ rs ∈ Ioc (0 : ℝ) rs₀, ∀ qa qb : GKEK.Pos 1,
      GKEK.Standing GKEK.cornerU qa qb → GKEK.DiffGlobal GKEK.cornerU qa qb (GKEK.Phase.mk
      (Ψ.symm 0) 0) (GKEK.psNormal γ (GKEK.psDir Ψ)) P 1 rs ({s | (GKEK.psProfiles γ 1 4 Ψ
      (fun _ => 0) E).1 s < 4 * rs}, {y | (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).2 y < rs})
      (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).1 → ∀ lam, GKEK.IsLevel GKEK.cornerU qa qb lam
      → ∀ A B : Set (GKEK.Phase 1), GKEK.IsTerminal GKEK.cornerU lam qa A → GKEK.IsTerminal
      GKEK.cornerU lam qb B → GKEK.DiffPlacement GKEK.cornerU (GKEK.Phase.mk (Ψ.symm 0) 0)
      P 1 rs ({s | (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).1 s < 4 * rs}, {y |
      (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).2 y < rs}) A → GKEK.DiffPlacement
      GKEK.cornerU (GKEK.Phase.mk (Ψ.symm 0) 0) P 1 rs ({s | (GKEK.psProfiles γ 1 4 Ψ (fun _
      => 0) E).1 s < 4 * rs}, {y | (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).2 y < rs}) B → ∃ ρ₀ >
      0, ∀ ρ ∈ Set.Ioo 0 ρ₀, (fun ε => (GKEK.capDiff hd GKEK.cornerU P 1 (γ / (1 + γ ^ 2)) A B
      ε).toReal) ~[𝓝[>] (0 : ℝ)] (fun ε => Real.sqrt (2 * Real.pi) * (1 : ℝ) ^ (1 / 4 : ℝ) / (2 * γ
      * Real.Gamma (1 + 1 / 4 : ℝ)) * ε ^ (5 / 4 : ℝ) * Real.exp (-1 / ε) * GKEK.psZtr (d := 1)
      (fun _ => 0) ρ ε)) := by
  dsimp only
  let O : Set (GKEK.Pos 1) :=
    {q | -1 < WithLp.ofLp q 0 ∧ WithLp.ofLp q 0 < 1}
  have hChartPack := chartProfiles γ hγ
  dsimp only at hChartPack
  rcases hChartPack with ⟨Ψ, E, P, r₀, g, G, ω, hChartPack⟩
  rcases hChartPack with
    ⟨hDir, hSymm, hOpen, hCenter, hLoc, hChart, hE, hChartPack⟩
  rcases hChartPack with ⟨hCoords, hgCanonical, hGCanonical, hChartPack⟩
  rcases hChartPack with ⟨hr₀, hChartPack⟩
  rcases hChartPack with ⟨hConvexg, hChartPack⟩
  rcases hChartPack with ⟨hConvexG, hChartPack⟩
  rcases hChartPack with ⟨hNonnegG, hChartPack⟩
  rcases hChartPack with ⟨hNonnegY, hChartPack⟩
  rcases hChartPack with ⟨hgzero, hChartPack⟩
  rcases hChartPack with ⟨hGzero, hChartPack⟩
  rcases hChartPack with ⟨hBoundedg, hChartPack⟩
  rcases hChartPack with ⟨hBoundedG, hChartPack⟩
  rcases hChartPack with ⟨hωMono, hChartPack⟩
  rcases hChartPack with ⟨hωNonneg, hChartPack⟩
  rcases hChartPack with ⟨hωzero, hChartPack⟩
  rcases hChartPack with ⟨hωTendsto, hChartPack⟩
  rcases hChartPack with ⟨hProjectionIdentity, hChartPack⟩
  rcases hChartPack with ⟨hError, hOmega⟩
  have hCanonical' :
      (∀ s, g s = (Real.sqrt (1 + γ ^ 2) / γ) ^ 4 * s ^ 4) ∧
        (∀ y, G y = γ ^ 2 / (2 * (1 + γ ^ 2)) * (WithLp.ofLp y 0) ^ 2) := by
    constructor
    · exact hgCanonical
    · intro y
      simpa only [Real.sq_sqrt (by positivity : 0 ≤ 1 + γ ^ 2)] using hGCanonical y
  have hLocalProjection : ∀ s y, g s < r₀ → G y < r₀ →
      (GKEK.Phase.mk (Ψ.symm 0) 0 + P (WithLp.toLp 2 (s, y))).q ∈ O := by
    intro s y hs hy
    exact (hProjectionIdentity s y hs hy).2.2.1
  have hHamBound : ∀ s y, g s < r₀ → G y < r₀ →
      |GKEK.ham GKEK.cornerU (P (WithLp.toLp 2 (s, y))) - (1 - g s + G y)| ≤
        ω (g s) + ω (G y) := by
    intro s y hs hy
    have hIdentity := (hProjectionIdentity s y hs hy).2.2.2
    rw [hIdentity]
    calc
          |(1 - g s + G y + (g s -
          |Real.sqrt (1 + γ ^ 2) / γ * s -
              (1 / Real.sqrt (1 + γ ^ 2)) * WithLp.ofLp y 0| ^ 4)) -
            (1 - g s + G y)| =
          |g s - |Real.sqrt (1 + γ ^ 2) / γ * s -
              (1 / Real.sqrt (1 + γ ^ 2)) * WithLp.ofLp y 0| ^ 4| := by
            exact congrArg (fun z : ℝ => |z|) (by ring)
      _ ≤ ω (g s) + ω (G y) := hError s y hs hy
  have hQError : ∀ s y, g s < r₀ → G y < r₀ →
      |g s - |WithLp.ofLp (P (WithLp.toLp 2 (s, y))).q 0| ^ 4| ≤
        ω (g s) + ω (G y) := by
    intro s y hs hy
    rw [(hCoords s y).1]
    exact hError s y hs hy
  have hHamZero : 1 = GKEK.ham GKEK.cornerU 0 := by
    simp [GKEK.ham, GKEK.cornerU, GKEK.Phase.q, GKEK.Phase.p]
  have hBase :
      0 < r₀ ∧ ConvexOn ℝ univ g ∧ ConvexOn ℝ univ G ∧
        (∀ s, 0 ≤ g s) ∧ (∀ y, 0 ≤ G y) ∧ g 0 = 0 ∧ G 0 = 0 ∧
          1 = GKEK.ham GKEK.cornerU 0 ∧ Bornology.IsBounded {s | g s < r₀} ∧
            Bornology.IsBounded {y | G y < r₀} ∧ MonotoneOn ω (Icc 0 r₀) ∧
              (∀ t ∈ Icc 0 r₀, 0 ≤ ω t) ∧ ω 0 = 0 ∧
                Filter.Tendsto (fun t => ω t / t) (𝓝[>] 0) (𝓝 0) ∧
                  (∀ s y, g s < r₀ → G y < r₀ →
                    |GKEK.ham GKEK.cornerU (P (WithLp.toLp 2 (s, y))) -
                      (1 - g s + G y)| ≤ ω (g s) + ω (G y)) ∧
                    (∀ s y, g s < r₀ → G y < r₀ →
                      |g s - |WithLp.ofLp (P (WithLp.toLp 2 (s, y))).q 0| ^ 4| ≤
                        ω (g s) + ω (G y)) := by
    exact ⟨hr₀, hConvexg, hConvexG, hNonnegG, hNonnegY, hgzero, hGzero,
      hHamZero, hBoundedg, hBoundedG, hωMono, hωNonneg, hωzero, hωTendsto,
      hHamBound, hQError⟩
  have hBridgePack := bridgeChoice hd γ hγ Ψ hDir hSymm O hOpen hCenter hLoc E P
    r₀ g G ω hChart hLocalProjection hCoords hCanonical' hBase hOmega
  rcases hBridgePack with
    ⟨rs₀, C, hrs₀, h4rs₀, hC, hLocalAll, hGlobalAll, hBridgeClosure⟩
  let α : ℝ := Real.sqrt (1 + γ ^ 2) / γ
  have hα : 0 < α := by
    dsimp [α]
    exact div_pos (Real.sqrt_pos.2 (by positivity)) hγ
  have hPq : ∀ s y, WithLp.ofLp (P (WithLp.toLp 2 (s, y))).q 0 =
      (Real.sqrt (1 + γ ^ 2) / γ) * s -
        (1 / Real.sqrt (1 + γ ^ 2)) * WithLp.ofLp y 0 := fun s y => (hCoords s y).1
  have hPp : ∀ s y, WithLp.ofLp (P (WithLp.toLp 2 (s, y))).p 0 =
      γ * WithLp.ofLp y 0 / Real.sqrt (1 + γ ^ 2) := fun s y => (hCoords s y).2
  have hClearPack := centerClearance γ rs₀ hγ hrs₀ P hPq hPp
  rcases hClearPack with ⟨rClear, hrClear, hrClearLe, hClearAll⟩
  have hConnPack := connection γ hγ rs₀ r₀ α hrs₀ hα P g G
      (fun t => C * t ^ (5 / 4 : ℝ)) hPq hPp hCanonical'.1 hCanonical'.2
      (fun rs hrs hrsle => (hLocalAll rs hrs hrsle).1)
  rcases hConnPack with ⟨rConn, hrConn, hrConnLe, hConnAll⟩
  have hAxisPack := axisTrapping γ hγ rs₀ hrs₀ P hPq hPp
  rcases hAxisPack with ⟨rAxis, hrAxis, hrAxisLe, hAxisAll⟩
  let rLimit : ℝ := min rClear (min rConn (min rAxis (γ ^ 4 / 64)))
  have hrLimit : 0 < rLimit := by positivity
  let rstar : ℝ := rLimit / 2
  have hhalf : rstar < rLimit := by
    dsimp [rstar]
    linarith only [hrLimit]
  have hlimClear : rLimit ≤ rClear := by
    dsimp [rLimit]
    exact min_le_left _ _
  have hlimConn : rLimit ≤ rConn := by
    dsimp [rLimit]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hlimAxis : rLimit ≤ rAxis := by
    dsimp [rLimit]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hlimGamma : rLimit ≤ γ ^ 4 / 64 := by
    dsimp [rLimit]
    exact le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_right _ _))
  have hrstar : 0 < rstar := by positivity
  have hrstarClear : rstar < rClear := lt_of_lt_of_le hhalf hlimClear
  have hrstarConn : rstar < rConn := lt_of_lt_of_le hhalf hlimConn
  have hrstarAxis : rstar < rAxis := lt_of_lt_of_le hhalf hlimAxis
  have hrstarBound : rstar < γ ^ 4 / 64 := lt_of_lt_of_le hhalf hlimGamma
  have hrstarLeRs₀ : rstar ≤ rs₀ := le_of_lt (lt_of_lt_of_le hhalf (le_trans hlimClear hrClearLe))
  have hsmall := cornerBoundarySmall γ rstar hγ hrstar hrstarBound
  have hIoc : rstar ∈ Ioc (0 : ℝ) rs₀ := ⟨hrstar, hrstarLeRs₀⟩
  let IY : Set ℝ × Set (EuclideanSpace ℝ (Fin 1)) :=
    ({s | (Real.sqrt (1 + γ ^ 2) / γ) ^ 4 * s ^ 4 < 4 * rstar},
      {y : EuclideanSpace ℝ (Fin 1) |
        γ ^ 2 * (WithLp.ofLp y (0 : Fin 1)) ^ 2 / (2 * (1 + γ ^ 2)) < rstar})
  have hIYg : IY = ({s | g s < 4 * rstar}, {y | G y < rstar}) := by
    dsimp [IY]
    apply Prod.ext
    · ext s
      simp only [Set.mem_ofPred_eq]
      rw [hCanonical'.1 s]
    · ext y
      simp only [Set.mem_ofPred_eq]
      have hcoeff :
          γ ^ 2 * (WithLp.ofLp y 0) ^ 2 / (2 * (1 + γ ^ 2)) =
            γ ^ 2 / (2 * (1 + γ ^ 2)) * (WithLp.ofLp y 0) ^ 2 := by ring
      rw [hcoeff, hCanonical'.2 y]
  have hPsProfiles := cornerPsProfilesEq γ Ψ E g G hDir hE hCanonical'
  have hIYProfiles : IY =
      ({s | (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).1 s < 4 * rstar},
        {y | (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).2 y < rstar}) := by
    calc
      IY = ({s | g s < 4 * rstar}, {y | G y < rstar}) := hIYg
      _ = ({s | (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).1 s < 4 * rstar},
            {y | (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).2 y < rstar}) := by
        apply Prod.ext
        · ext s
          simp only [Set.mem_ofPred_eq]
          rw [hPsProfiles.1]
        · ext y
          simp only [Set.mem_ofPred_eq]
          rw [hPsProfiles.2]
  have hClearAt := hClearAll rstar hrstar hrstarClear
  dsimp only at hClearAt
  have hCenters : GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0 ∉
        closure (@GKEK.bridge 1 0 P IY) ∧
      GKEK.Phase.mk (EuclideanSpace.single 0 1) 0 ∉
        closure (@GKEK.bridge 1 0 P IY) ∧
      max (GKEK.cornerU (EuclideanSpace.single 0 (-1)))
        (GKEK.cornerU (EuclideanSpace.single 0 1)) < 1 - rstar := by
    refine ⟨hClearAt.1, hClearAt.2.1, ?_⟩
    have hmax : max (GKEK.cornerU (EuclideanSpace.single 0 (-1)))
        (GKEK.cornerU (EuclideanSpace.single 0 1)) = 0 := by
      rw [hClearAt.2.2.1, hClearAt.2.2.2.1]
      simp
    rw [hmax]
    exact hClearAt.2.2.2.2
  have hConnAt := hConnAll rstar hrstar (le_of_lt hrstarConn)
  dsimp only at hConnAt
  rcases hConnAt with ⟨_, hConnRest⟩
  rcases hConnRest with ⟨hConnInterval, hConnRest⟩
  rcases hConnRest with ⟨_, _, _, _, _, _, hConnMinus, hConnPlus⟩
  have hConnection :
      ∃ δ₀ > 0, ∃ sm sp : ℝ, IY.1 = Ioo sm sp ∧
        let Y := {y : EuclideanSpace ℝ (Fin 1) | G y < rstar}
        let Fm := (fun c : GKEK.Chart 1 => P c) ''
          (WithLp.toLp 2 '' ({sm} ×ˢ closure Y))
        let Fp := (fun c : GKEK.Chart 1 => P c) ''
          (WithLp.toLp 2 '' ({sp} ×ˢ closure Y))
        Fm ⊆ connectedComponentIn
          {x | GKEK.ham GKEK.cornerU x < 1 - δ₀}
          (GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0) ∧
        Fp ⊆ connectedComponentIn
          {x | GKEK.ham GKEK.cornerU x < 1 - δ₀}
          (GKEK.Phase.mk (EuclideanSpace.single 0 1) 0) := by
    let sm : ℝ := -((4 * rstar) ^ (1 / 4 : ℝ)) / α
    let sp : ℝ := ((4 * rstar) ^ (1 / 4 : ℝ)) / α
    refine ⟨2 * rstar, by positivity, sm, sp, ?_, ?_, ?_⟩
    · calc
        IY.1 = ({s | g s < 4 * rstar}, {y | G y < rstar}).1 :=
          congrArg Prod.fst hIYg
        _ = Ioo sm sp := by simpa only [sm, sp] using hConnInterval
    · exact hConnMinus
    · exact hConnPlus
  have hAxisAt := hAxisAll rstar hrstar hrstarAxis
  dsimp only at hAxisAt
  have hαBoundary : α = Real.sqrt (1 + γ ^ 2) / γ := rfl
  have hIYBoundary : IY =
      ({s | α ^ 4 * s ^ 4 < 4 * rstar},
        {y : EuclideanSpace ℝ (Fin 1) |
          γ ^ 2 * (WithLp.ofLp y (0 : Fin 1)) ^ 2 / (2 * (1 + γ ^ 2)) < rstar}) := by
    dsimp [IY, α]
  have hCutPack := cutoff γ rstar α hγ hrstar hα
  dsimp only at hCutPack
  rcases hCutPack with ⟨hIc, hCutPack⟩
  rcases hCutPack with ⟨η, φ₀, hCutPack⟩
  rcases hCutPack with ⟨_, _, _, _, _, _, hφSmooth, hCutPack⟩
  rcases hCutPack with ⟨hRange, hLeft, hRight, hStrict, hCutTail⟩
  have hCutGlobal :
      (∀ s, φ₀ s ∈ Icc (0 : ℝ) 1) ∧
        (∀ s, s ≤ -((rstar / 8) ^ (1 / 4 : ℝ) / α) → φ₀ s = 1) ∧
          (∀ s, (rstar / 8) ^ (1 / 4 : ℝ) / α ≤ s → φ₀ s = 0) ∧
            StrictAntiOn φ₀ (Ioo (-((rstar / 8) ^ (1 / 4 : ℝ) / α))
              ((rstar / 8) ^ (1 / 4 : ℝ) / α)) :=
    ⟨hRange, hLeft, hRight, hStrict⟩
  have hIcBoundary : {s | α ^ 4 * s ^ 4 < rstar / 8} = Ioo
      (-(rstar / 8) ^ (1 / 4 : ℝ) / α)
      ((rstar / 8) ^ (1 / 4 : ℝ) / α) := by
    simpa only [neg_div] using hIc
  have hCutBoundary :
      (∀ s, φ₀ s ∈ Icc (0 : ℝ) 1) ∧
        (∀ s, s ≤ -(rstar / 8) ^ (1 / 4 : ℝ) / α → φ₀ s = 1) ∧
          (∀ s, (rstar / 8) ^ (1 / 4 : ℝ) / α ≤ s → φ₀ s = 0) ∧
            StrictAntiOn φ₀ (Ioo (-(rstar / 8) ^ (1 / 4 : ℝ) / α)
              ((rstar / 8) ^ (1 / 4 : ℝ) / α)) := by
    simpa only [neg_div] using hCutGlobal
  have hBoundaryAll := boundarySigns γ rstar α hγ hrstar hαBoundary hsmall E P IY
    (GKEK.psNormal γ (EuclideanSpace.single 0 1)) φ₀ hChart rfl hCoords
    hIYBoundary hIcBoundary hCutBoundary
  dsimp only at hBoundaryAll
  have hBoundary :
      (∀ x ∈ frontier (@GKEK.bridge 1 0 P IY) ∩
        {x | GKEK.ham GKEK.cornerU x < 1 + rstar / 8},
        φ₀ (inner ℝ (GKEK.psNormal γ (EuclideanSpace.single 0 1)) x) = 1 →
          WithLp.ofLp x.q 0 < 0) ∧
      (∀ x ∈ frontier (@GKEK.bridge 1 0 P IY) ∩
        {x | GKEK.ham GKEK.cornerU x < 1 + rstar / 8},
        φ₀ (inner ℝ (GKEK.psNormal γ (EuclideanSpace.single 0 1)) x) = 0 →
          0 < WithLp.ofLp x.q 0) := ⟨hBoundaryAll.2.2.1, hBoundaryAll.2.2.2⟩
  have hSeparation := separation γ rstar hγ hrstar P IY
    (GKEK.psNormal γ (EuclideanSpace.single 0 1)) φ₀ hAxisAt hBoundary
  dsimp only at hSeparation
  have hProfilesAt : @GKEK.DiffProfiles 1 GKEK.cornerU 0 P 1 rstar IY
      r₀ g G (fun t => C * t ^ (5 / 4 : ℝ)) := by
    simpa only [hIYg] using (hLocalAll rstar hrstar hrstarLeRs₀).1
  have hDefectAt : @GKEK.DiffDefect 1 GKEK.cornerU 0 P 1 IY g G
      (fun ε => ε ^ (3 / 4 : ℝ)) := by
    simpa only [hIYg] using (hLocalAll rstar hrstar hrstarLeRs₀).2
  have hIcGlobal : {s | g s < rstar / 8} = Ioo
      (-(rstar / 8) ^ (1 / 4 : ℝ) / (Real.sqrt (1 + γ ^ 2) / γ))
      ((rstar / 8) ^ (1 / 4 : ℝ) / (Real.sqrt (1 + γ ^ 2) / γ)) := by
      simpa only [hCanonical'.1, α, neg_div] using hIc
  have hGlobalRaw := globalConditions γ rstar hγ hrstar P IY g G
      (fun t => C * t ^ (5 / 4 : ℝ)) r₀ (GKEK.psNormal γ (EuclideanSpace.single 0 1)) φ₀
      rfl hProfilesAt hIYg hCenters hConnection hSeparation.2.2 hIcGlobal
      (by simpa only [α, neg_div] using hCutGlobal)
  have hGlobal : GKEK.DiffGlobal GKEK.cornerU
      (EuclideanSpace.single 0 (-1)) (EuclideanSpace.single 0 1) 0
      (GKEK.psNormal γ (EuclideanSpace.single 0 1)) P 1 rstar IY
      (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).1 := by
    simpa only [hPsProfiles.1] using hGlobalRaw
  have hSaddle : GKEK.DiffusiveSaddle hd GKEK.cornerU γ
      (EuclideanSpace.single 0 (-1)) (EuclideanSpace.single 0 1) 0
      (GKEK.psNormal γ (EuclideanSpace.single 0 1)) E P 1
      (γ / (1 + γ ^ 2)) rstar IY := by
    apply (GKEK.Internal.Examples.Quadratic.encDiffusiveSaddleAssembly hd GKEK.cornerU γ
      (EuclideanSpace.single 0 (-1)) (EuclideanSpace.single 0 1) 0
      (GKEK.psNormal γ (EuclideanSpace.single 0 1)) E P 1
      (γ / (1 + γ ^ 2)) rstar IY).2
    refine ⟨hChart, r₀, g, G, (fun t => C * t ^ (5 / 4 : ℝ)), hProfilesAt,
      hGlobalRaw, ?_⟩
    exact ⟨fun ε => ε ^ (3 / 4 : ℝ), hDefectAt⟩
  have hLocalProjectionPs : ∀ s y,
      (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).1 s < r₀ →
      (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).2 y < r₀ →
      (GKEK.Phase.mk (Ψ.symm 0) 0 + P (WithLp.toLp 2 (s, y))).q ∈ O := by
    intro s y hs hy
    apply hLocalProjection s y
    · rw [hPsProfiles.1] at hs
      exact hs
    · rw [hPsProfiles.2] at hy
      exact hy
  have hLocalAllPs : ∀ rs ∈ Ioc (0 : ℝ) rs₀,
      GKEK.DiffProfiles GKEK.cornerU (GKEK.Phase.mk (Ψ.symm 0) 0) P 1 rs
        ({s | (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).1 s < 4 * rs},
          {y | (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).2 y < rs})
        r₀ (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).1
        (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).2 (fun t => C * t ^ (5 / 4 : ℝ)) ∧
      GKEK.DiffDefect GKEK.cornerU (GKEK.Phase.mk (Ψ.symm 0) 0) P 1
        ({s | (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).1 s < 4 * rs},
          {y | (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).2 y < rs})
        (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).1
        (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).2 (fun ε => ε ^ (3 / 4 : ℝ)) := by
    intro rs hrs
    have hLocal := hLocalAll rs hrs.1 hrs.2
    have hCenterZero : GKEK.Phase.mk (Ψ.symm 0) 0 = 0 := by
      rw [hSymm, GKEK.Phase.mk]
      exact WithLp.toLp_zero 2
    constructor
    · simpa only [hIYProfiles, hCenterZero, hPsProfiles.1,
        hPsProfiles.2] using hLocal.1
    · simpa only [hIYProfiles, hCenterZero, hPsProfiles.1,
        hPsProfiles.2] using hLocal.2
  have hCapacity := hGlobalAll
  refine ⟨Ψ, O, E, P, r₀, rs₀, C, rstar, IY, g, G, ?_⟩
  refine ⟨hSaddle, ?_⟩
  refine ⟨hGlobal, ?_⟩
  refine ⟨hChart, ?_⟩
  refine ⟨hOpen, ?_⟩
  refine ⟨hDir, ?_⟩
  refine ⟨hSymm, ?_⟩
  refine ⟨hCenter, ?_⟩
  refine ⟨hLoc, ?_⟩
  refine ⟨hr₀, ?_⟩
  refine ⟨hrs₀, ?_⟩
  refine ⟨h4rs₀, ?_⟩
  refine ⟨hC, ?_⟩
  refine ⟨hIoc, ?_⟩
  refine ⟨hsmall, ?_⟩
  refine ⟨hIYg, ?_⟩
  refine ⟨hIYProfiles, ?_⟩
  refine ⟨hCanonical'.1, ?_⟩
  refine ⟨hCanonical'.2, ?_⟩
  refine ⟨hLocalProjectionPs, ?_⟩
  refine ⟨hLocalAllPs, hCapacity⟩

end GKEK.Internal.Examples.Corner

end
