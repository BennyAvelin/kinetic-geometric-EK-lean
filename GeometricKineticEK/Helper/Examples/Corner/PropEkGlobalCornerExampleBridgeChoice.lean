/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Examples.Corner.PropEkGlobalCornerExampleChartProfiles
public import GeometricKineticEK.Helper.Examples.Power.CpCorKineticQuarticLocalSpecialization
public import GeometricKineticEK.Helper.Assembly.EqEkNeck

/-!
# Fixed bridge for the global corner example
-/

@[expose] public section

open Filter Set Topology Asymptotics

set_option linter.style.longLine false

namespace GKEK.Internal.Examples.Corner

private theorem cornerRpowFour (x : ℝ) : x ^ (4 : ℝ) = x ^ 4 := by
  have hcast : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
  calc
    x ^ (4 : ℝ) = x ^ ((4 : ℕ) : ℝ) := by rw [hcast]
    _ = x ^ (4 : ℕ) := Real.rpow_natCast x 4

private theorem cornerProfilesEq (γ : ℝ) (Ψ : GKEK.Pos 1 ≃ᵃⁱ[ℝ] GKEK.Chart 0)
    (E : EuclideanSpace ℝ (Fin 1) →ₗᵢ[ℝ] GKEK.Phase 1)
    (P : GKEK.Chart 1 ≃L[ℝ] GKEK.Phase 1) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin 1) → ℝ)
    (hDir : GKEK.psDir Ψ = EuclideanSpace.single 0 1)
    (hChart : @GKEK.DiffChart 1 γ (GKEK.psNormal γ (EuclideanSpace.single 0 1)) E P
      (γ / (1 + γ ^ 2)))
    (hCoordinates : ∀ s y,
      WithLp.ofLp (P (WithLp.toLp 2 (s, y))).q 0 =
        (Real.sqrt (1 + γ ^ 2) / γ) * s - (1 / Real.sqrt (1 + γ ^ 2)) * WithLp.ofLp y 0 ∧
      WithLp.ofLp (P (WithLp.toLp 2 (s, y))).p 0 =
        γ * WithLp.ofLp y 0 / Real.sqrt (1 + γ ^ 2))
    (hCanonical : (∀ s, g s = (Real.sqrt (1 + γ ^ 2) / γ) ^ 4 * s ^ 4) ∧
      ∀ y, G y = γ ^ 2 / (2 * (1 + γ ^ 2)) * (WithLp.ofLp y 0) ^ 2) :
    (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).1 = g ∧
      (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).2 = G := by
  constructor
  · funext s
    dsimp only [GKEK.psProfiles, GKEK.psL]
    have hAbs : |s| ^ 4 = s ^ 4 := by
      rw [← abs_pow]
      exact abs_of_nonneg (by positivity)
    simp only [cornerRpowFour]
    rw [hAbs, one_mul]
    exact (hCanonical.1 s).symm
  · funext y
    have hPdecomp : P (WithLp.toLp 2 (0, y)) = E y := by
      simpa only [zero_smul, zero_add] using hChart.2.2.2.2 0 y
    have hq : (E y).q 0 = -(1 / Real.sqrt (1 + γ ^ 2)) * y 0 := by
      have h := (hCoordinates 0 y).1
      rw [hPdecomp] at h
      change (E y).q 0 =
        (Real.sqrt (1 + γ ^ 2) / γ) * 0 - (1 / Real.sqrt (1 + γ ^ 2)) * y 0 at h
      rw [mul_zero, zero_sub] at h
      calc
        (E y).q 0 = -(1 / Real.sqrt (1 + γ ^ 2) * y 0) := h
        _ = -(1 / Real.sqrt (1 + γ ^ 2)) * y 0 := by ring
    have hp : (E y).p 0 = γ * y 0 / Real.sqrt (1 + γ ^ 2) := by
      have h := (hCoordinates 0 y).2
      rw [hPdecomp] at h
      exact h
    let v : GKEK.Phase 1 :=
      GKEK.psTransverse γ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    have hqv : v.q (0 : Fin 1) = -(1 / Real.sqrt (1 + γ ^ 2)) := by
      simp [v, GKEK.psTransverse, GKEK.psL, GKEK.Phase.q, GKEK.Phase.mk]
    have hpv : v.p (0 : Fin 1) = γ / Real.sqrt (1 + γ ^ 2) := by
      simp [v, GKEK.psTransverse, GKEK.psL, GKEK.Phase.p, GKEK.Phase.mk]
      ring_nf
    have hInnerFormula (x : GKEK.Phase 1) :
        inner ℝ x v = x.q 0 * v.q 0 + x.p 0 * v.p 0 := by
      calc
        inner ℝ x v = inner ℝ x.q v.q + inner ℝ x.p v.p := by
          change inner ℝ x.q v.q + inner ℝ x.p v.p = _
          rfl
        _ = x.q 0 * v.q 0 + x.p 0 * v.p 0 := by
          simp [PiLp.inner_apply]
          ring_nf
    have hInnerBase : inner ℝ (E y) v = y 0 := by
      rw [hInnerFormula, hq, hqv, hp, hpv]
      have hL : Real.sqrt (1 + γ ^ 2) ^ 2 = 1 + γ ^ 2 := Real.sq_sqrt (by positivity)
      field_simp [(Real.sqrt_pos.2 (by positivity : 0 < 1 + γ ^ 2)).ne']
      rw [hL]
    have hInner : inner ℝ (E y) (GKEK.psTransverse γ (GKEK.psDir Ψ)) = y 0 := by
      rw [hDir]
      simpa [v] using hInnerBase
    have hL : Real.sqrt (1 + γ ^ 2) ^ 2 = 1 + γ ^ 2 := Real.sq_sqrt (by positivity)
    have htailP : WithLp.snd (Ψ.linearIsometryEquiv (E y).p) = 0 :=
      Subsingleton.elim _ _
    calc
      (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).2 y =
          γ ^ 2 / (2 * (Real.sqrt (1 + γ ^ 2)) ^ 2) *
            (inner ℝ (E y) (GKEK.psTransverse γ (GKEK.psDir Ψ))) ^ 2 := by
        simp [GKEK.psProfiles, GKEK.psL, htailP]
      _ = G y := by
        rw [hInner, hCanonical.2 y, hL]

private theorem cornerPosSingle (q : GKEK.Pos 1) :
    q = EuclideanSpace.single 0 (WithLp.ofLp q 0) := by
  ext i
  fin_cases i
  simp

private theorem cornerPosNorm (q : GKEK.Pos 1) :
    ‖q‖ = |WithLp.ofLp q 0| := by
  have hsq := EuclideanSpace.norm_sq_eq q
  rw [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at hsq
  have habs : |WithLp.ofLp q 0| ^ 2 = (WithLp.ofLp q 0) ^ 2 := sq_abs _
  nlinarith only [hsq, habs, norm_nonneg q, abs_nonneg (WithLp.ofLp q 0)]

private theorem cornerOpen_subset_interval (O : Set (GKEK.Pos 1)) (hO : IsOpen O)
    (hloc : EqOn GKEK.cornerU
      (fun q => 1 - |WithLp.ofLp q 0| ^ (4 : ℝ)) O) :
    O ⊆ {q | -1 < WithLp.ofLp q 0 ∧ WithLp.ofLp q 0 < 1} := by
  have hnonneg (q : GKEK.Pos 1) (hq : q ∈ O) :
      0 ≤ 1 - |WithLp.ofLp q 0| ^ 4 := by
    have hlocq := hloc hq
    change |1 - (WithLp.ofLp q 0) ^ 4| = 1 - |WithLp.ofLp q 0| ^ 4 at hlocq
    have htemp : 0 ≤ |1 - (WithLp.ofLp q 0) ^ 4| := abs_nonneg _
    rw [hlocq] at htemp
    simpa only [cornerRpowFour] using htemp
  intro q hq
  have hpow : |WithLp.ofLp q 0| ^ 4 ≤ 1 := by
    linarith [hnonneg q hq]
  have habs : |WithLp.ofLp q 0| ≤ 1 := by
    by_contra h
    have hgt : 1 < |WithLp.ofLp q 0| := lt_of_not_ge h
    have hgtpow : 1 < |WithLp.ofLp q 0| ^ 4 :=
      one_lt_pow₀ hgt (by norm_num : (4 : ℕ) ≠ 0)
    linarith
  have hclosed : -1 ≤ WithLp.ofLp q 0 ∧ WithLp.ofLp q 0 ≤ 1 := abs_le.mp habs
  constructor
  · by_contra hnot
    have hleft : WithLp.ofLp q 0 = -1 := by
      apply le_antisymm
      · exact le_of_not_gt hnot
      · exact hclosed.1
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hO q hq
    let q' : GKEK.Pos 1 := EuclideanSpace.single 0 (-1 - δ / 2)
    have hcoord : WithLp.ofLp q' 0 = -1 - δ / 2 := by simp [q']
    have hdist : dist q q' < δ := by
      rw [dist_eq_norm, cornerPosNorm]
      change |WithLp.ofLp q 0 - WithLp.ofLp q' 0| < δ
      rw [hleft, hcoord]
      have hval : |(-1 : ℝ) - (-1 - δ / 2)| = δ / 2 := by
        rw [show (-1 : ℝ) - (-1 - δ / 2) = δ / 2 by ring, abs_of_nonneg (by positivity)]
      rw [hval]
      linarith
    have hq' : q' ∈ O := hball (Metric.mem_ball.mpr (by simpa [dist_comm] using hdist))
    have hgtabs : 1 < |WithLp.ofLp q' 0| := by
      rw [hcoord, abs_of_neg (by linarith : -1 - δ / 2 < 0)]
      linarith
    have hgtpow : 1 < |WithLp.ofLp q' 0| ^ 4 :=
      one_lt_pow₀ hgtabs (by norm_num : (4 : ℕ) ≠ 0)
    have hq'nonneg := hnonneg q' hq'
    linarith
  · by_contra hnot
    have hright : WithLp.ofLp q 0 = 1 := by
      apply le_antisymm
      · exact hclosed.2
      · exact le_of_not_gt hnot
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hO q hq
    let q' : GKEK.Pos 1 := EuclideanSpace.single 0 (1 + δ / 2)
    have hcoord : WithLp.ofLp q' 0 = 1 + δ / 2 := by simp [q']
    have hdist : dist q q' < δ := by
      rw [dist_eq_norm, cornerPosNorm]
      change |WithLp.ofLp q 0 - WithLp.ofLp q' 0| < δ
      rw [hright, hcoord]
      have hval : |(1 : ℝ) - (1 + δ / 2)| = δ / 2 := by
        rw [show (1 : ℝ) - (1 + δ / 2) = -(δ / 2) by ring,
          abs_of_neg (by linarith : -(δ / 2) < 0)]
        simp
      rw [hval]
      linarith
    have hq' : q' ∈ O := hball (Metric.mem_ball.mpr (by simpa [dist_comm] using hdist))
    have hgtabs : 1 < |WithLp.ofLp q' 0| := by
      rw [hcoord, abs_of_pos (by linarith : 0 < 1 + δ / 2)]
      linarith
    have hgtpow : 1 < |WithLp.ofLp q' 0| ^ 4 :=
      one_lt_pow₀ hgtabs (by norm_num : (4 : ℕ) ≠ 0)
    have hq'nonneg := hnonneg q' hq'
    linarith

private theorem cornerPsiCoordinate (Ψ : GKEK.Pos 1 ≃ᵃⁱ[ℝ] GKEK.Chart 0)
    (hDir : GKEK.psDir Ψ = EuclideanSpace.single 0 1)
    (hΨcenter : Ψ.symm 0 = 0) (q : GKEK.Pos 1) :
    (WithLp.ofLp (Ψ q)).1 = WithLp.ofLp q 0 := by
  have hΨ0 : Ψ 0 = 0 := by
    have h := Ψ.apply_symm_apply (0 : GKEK.Chart 0)
    rw [hΨcenter] at h
    exact h
  have hmap : Ψ.linearIsometryEquiv q = Ψ q := by
    have h := Ψ.map_vsub q 0
    simpa [hΨ0] using h
  let e := Ψ.linearIsometryEquiv
  have haxis : e (GKEK.psDir Ψ) = WithLp.toLp 2 (1, 0) := by
    simp [e, GKEK.psDir]
  have hinner := e.inner_map_map (GKEK.psDir Ψ) q
  rw [haxis, WithLp.prod_inner_apply] at hinner
  have hcoord : inner ℝ (GKEK.psDir Ψ) q = (WithLp.ofLp (e q)).1 := by
    simpa [WithLp.toLp_ofLp] using hinner.symm
  calc
    (WithLp.ofLp (Ψ q)).1 = (WithLp.ofLp (e q)).1 := by rw [← hmap]
    _ = inner ℝ (GKEK.psDir Ψ) q := hcoord.symm
    _ = WithLp.ofLp q 0 := by rw [hDir]; simp [EuclideanSpace.inner_single_left]

private theorem cornerSublevelClosureBounds (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin 1) → ℝ) (γ rs₀ rs : ℝ)
    (hCanonical : (∀ s, g s = (Real.sqrt (1 + γ ^ 2) / γ) ^ 4 * s ^ 4) ∧
      ∀ y, G y = γ ^ 2 / (2 * (1 + γ ^ 2)) * (WithLp.ofLp y 0) ^ 2)
    (hrs : rs ≤ rs₀) :
    closure (WithLp.toLp 2 '' ({s | g s < 4 * rs} ×ˢ {y | G y < rs})) ⊆
      {c : GKEK.Chart 1 | g (WithLp.ofLp c).1 ≤ 4 * rs₀ ∧
        G (WithLp.ofLp c).2 ≤ rs₀} := by
  have hg : Continuous g := by
    rw [show g = fun s => (Real.sqrt (1 + γ ^ 2) / γ) ^ 4 * s ^ 4 from funext hCanonical.1]
    fun_prop
  have hG : Continuous G := by
    rw [show G = fun y => γ ^ 2 / (2 * (1 + γ ^ 2)) * ((WithLp.ofLp y) 0) ^ 2
      from funext hCanonical.2]
    fun_prop
  have hcoord₁ : Continuous (fun c : GKEK.Chart 1 => (WithLp.ofLp c).1) := by fun_prop
  have hcoord₂ : Continuous (fun c : GKEK.Chart 1 => (WithLp.ofLp c).2) := by fun_prop
  have hclosed₁ : IsClosed {c : GKEK.Chart 1 | g (WithLp.ofLp c).1 ≤ 4 * rs₀} :=
    isClosed_Iic.preimage (hg.comp hcoord₁)
  have hclosed₂ : IsClosed {c : GKEK.Chart 1 | G (WithLp.ofLp c).2 ≤ rs₀} :=
    isClosed_Iic.preimage (hG.comp hcoord₂)
  have hclosed : IsClosed {c : GKEK.Chart 1 |
      g (WithLp.ofLp c).1 ≤ 4 * rs₀ ∧ G (WithLp.ofLp c).2 ≤ rs₀} :=
    hclosed₁.inter hclosed₂
  apply closure_minimal ?_ hclosed
  rintro c ⟨⟨s, y⟩, hsy, rfl⟩
  rcases Set.mem_prod.mp hsy with ⟨hs, hy⟩
  constructor
  · simpa using le_of_lt (lt_of_lt_of_le hs (by linarith))
  · simpa using le_of_lt (lt_of_lt_of_le hy hrs)

/-- The bridge choice step in the proof of Proposition (prop:ek-global-corner-example): choose a
fixed corner bridge and transfer the local quartic profile, defect, and capacity data. -/
theorem bridgeChoice (hd : Module.finrank ℝ (GKEK.Phase 1) = (2 * 1 - 1) + 1) (γ : ℝ) (hγ : 0 < γ) (Ψ : GKEK.Pos 1 ≃ᵃⁱ[ℝ] GKEK.Chart 0) (hDir : GKEK.psDir Ψ = EuclideanSpace.single 0 1) (hΨcenter : Ψ.symm 0 = 0) (O : Set (GKEK.Pos 1)) (hO : IsOpen O) (hcenter : Ψ.symm 0 ∈ O) (hloc : EqOn GKEK.cornerU (fun q => 1 - |(WithLp.ofLp (Ψ q)).1| ^ (4 : ℝ)) O) (E : EuclideanSpace ℝ (Fin 1) →ₗᵢ[ℝ] GKEK.Phase 1) (P : GKEK.Chart 1 ≃L[ℝ] GKEK.Phase 1) (r₀ : ℝ) (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin 1) → ℝ) (ω : ℝ → ℝ) (hChart : @GKEK.DiffChart 1 γ (GKEK.psNormal γ (EuclideanSpace.single 0 1)) E P (γ / (1 + γ ^ 2))) (hLocalProjection : ∀ s y, g s < r₀ → G y < r₀ → (GKEK.Phase.mk (Ψ.symm 0) 0 + P (WithLp.toLp 2 (s, y))).q ∈ O) (hCoordinates : ∀ (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)), WithLp.ofLp (P (WithLp.toLp 2 (s, y))).q 0 = (Real.sqrt (1 + γ ^ 2) / γ) * s - (1 / Real.sqrt (1 + γ ^ 2)) * WithLp.ofLp y 0 ∧ WithLp.ofLp (P (WithLp.toLp 2 (s, y))).p 0 = γ * WithLp.ofLp y 0 / Real.sqrt (1 + γ ^ 2)) (hCanonical : (∀ s, g s = (Real.sqrt (1 + γ ^ 2) / γ) ^ 4 * s ^ 4) ∧ (∀ y, G y = γ ^ 2 / (2 * (1 + γ ^ 2)) * (WithLp.ofLp y 0) ^ 2)) (hBase : 0 < r₀ ∧ ConvexOn ℝ univ g ∧ ConvexOn ℝ univ G ∧ (∀ s, 0 ≤ g s) ∧ (∀ y, 0 ≤ G y) ∧ g 0 = 0 ∧ G 0 = 0 ∧ 1 = GKEK.ham GKEK.cornerU 0 ∧ Bornology.IsBounded {s | g s < r₀} ∧ Bornology.IsBounded {y | G y < r₀} ∧ MonotoneOn ω (Icc 0 r₀) ∧ (∀ t ∈ Icc 0 r₀, 0 ≤ ω t) ∧ ω 0 = 0 ∧ Tendsto (fun t => ω t / t) (𝓝[>] 0) (𝓝 0) ∧ (∀ s y, g s < r₀ → G y < r₀ → |GKEK.ham GKEK.cornerU (P (WithLp.toLp 2 (s, y))) - (1 - g s + G y)| ≤ ω (g s) + ω (G y)) ∧ (∀ s y, g s < r₀ → G y < r₀ → |g s - |WithLp.ofLp (P (WithLp.toLp 2 (s, y))).q 0| ^ 4| ≤ ω (g s) + ω (G y))) (hOmega : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 r₀, ω t ≤ M * t ^ (5 / 4 : ℝ)) : ∃ rs₀ C : ℝ, 0 < rs₀ ∧ 4 * rs₀ < r₀ ∧ 0 ≤ C ∧ (∀ rs, 0 < rs → rs ≤ rs₀ → @GKEK.DiffProfiles 1 GKEK.cornerU 0 P 1 rs ({s | g s < 4 * rs}, {y | G y < rs}) r₀ g G (fun t => C * t ^ (5 / 4 : ℝ)) ∧ @GKEK.DiffDefect 1 GKEK.cornerU 0 P 1 ({s | g s < 4 * rs}, {y | G y < rs}) g G (fun ε => ε ^ (3 / 4 : ℝ))) ∧ (∀ rs ∈ Ioc (0 : ℝ) rs₀, ∀ qa qb : GKEK.Pos 1, GKEK.Standing GKEK.cornerU qa qb → GKEK.DiffGlobal GKEK.cornerU qa qb (GKEK.Phase.mk (Ψ.symm 0) 0) (GKEK.psNormal γ (GKEK.psDir Ψ)) P 1 rs ({s | (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).1 s < 4 * rs}, {y | (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).2 y < rs}) (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).1 → ∀ lam, GKEK.IsLevel GKEK.cornerU qa qb lam → ∀ A B : Set (GKEK.Phase 1), GKEK.IsTerminal GKEK.cornerU lam qa A → GKEK.IsTerminal GKEK.cornerU lam qb B → GKEK.DiffPlacement GKEK.cornerU (GKEK.Phase.mk (Ψ.symm 0) 0) P 1 rs ({s | (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).1 s < 4 * rs}, {y | (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).2 y < rs}) A → GKEK.DiffPlacement GKEK.cornerU (GKEK.Phase.mk (Ψ.symm 0) 0) P 1 rs ({s | (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).1 s < 4 * rs}, {y | (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).2 y < rs}) B → ∃ ρ₀ > 0, ∀ ρ ∈ Set.Ioo 0 ρ₀, (fun ε => (GKEK.capDiff hd GKEK.cornerU P 1 (γ / (1 + γ ^ 2)) A B ε).toReal) ~[𝓝[>] (0 : ℝ)] (fun ε => Real.sqrt (2 * Real.pi) * (1 : ℝ) ^ (1 / 4 : ℝ) / (2 * γ * Real.Gamma (1 + 1 / 4 : ℝ)) * ε ^ (5 / 4 : ℝ) * Real.exp (-1 / ε) * GKEK.psZtr (d := 1) (fun _ => 0) ρ ε)) ∧ (∀ rs, 0 < rs → rs ≤ rs₀ → closure (@GKEK.bridge 1 0 P ({s | g s < 4 * rs}, {y | G y < rs})) ⊆ {x | -1 < WithLp.ofLp x.q 0 ∧ WithLp.ofLp x.q 0 < 1}) := by
  classical
  have _ := hOmega
  have hlocPhysical : EqOn GKEK.cornerU
      (fun q => 1 - |WithLp.ofLp q 0| ^ (4 : ℝ)) O := by
    intro q hq
    calc
      GKEK.cornerU q = 1 - |(WithLp.ofLp (Ψ q)).1| ^ (4 : ℝ) := hloc hq
      _ = 1 - |WithLp.ofLp q 0| ^ (4 : ℝ) := by rw [cornerPsiCoordinate Ψ hDir hΨcenter]
  have hchart : GKEK.DiffChart γ
      (GKEK.psNormal γ (GKEK.psDir Ψ)) E P (γ / (1 + γ ^ 2)) := by
    simpa [hDir] using hChart
  have hprofiles := cornerProfilesEq γ Ψ E P g G hDir hChart hCoordinates hCanonical
  have hprojection : ∀ s y,
      (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).1 s < r₀ →
      (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).2 y < r₀ →
      (GKEK.Phase.mk (Ψ.symm 0) 0 + P (WithLp.toLp 2 (s, y))).q ∈ O := by
    intro s y hs hy
    apply hLocalProjection s y
    · rw [← hprofiles.1]
      exact hs
    · rw [← hprofiles.2]
      exact hy
  have hlocalInput : EqOn GKEK.cornerU
      (fun q => 1 - 1 * |(WithLp.ofLp (Ψ q)).1| ^ (4 : ℝ)) O := by
    intro q hq
    simpa only [one_mul] using hloc hq
  have hspecialized := GKEK.Internal.Examples.Power.quarticLocalSpecialization
    hd GKEK.cornerU γ 1 1 hγ (by norm_num) Ψ O hO hcenter hlocalInput E P hchart
    r₀ hBase.1 hprojection
  dsimp only at hspecialized
  rcases hspecialized with ⟨rs₀, hrs₀, C, h4rs₀, hC, hlocalAll, hcapacityAll⟩
  have hz : GKEK.Phase.mk (Ψ.symm 0) 0 = (0 : GKEK.Phase 1) := by
    rw [hΨcenter, GKEK.Phase.mk]
    exact WithLp.toLp_zero 2
  have hlocal : ∀ rs, 0 < rs → rs ≤ rs₀ →
      @GKEK.DiffProfiles 1 GKEK.cornerU 0 P 1 rs
        ({s | g s < 4 * rs}, {y | G y < rs}) r₀ g G (fun t => C * t ^ (5 / 4 : ℝ)) ∧
      @GKEK.DiffDefect 1 GKEK.cornerU 0 P 1
        ({s | g s < 4 * rs}, {y | G y < rs}) g G (fun ε => ε ^ (3 / 4 : ℝ)) := by
    intro rs hrs hrsle
    obtain ⟨hprof, hdefect⟩ := hlocalAll rs ⟨hrs, hrsle⟩
    refine ⟨?_, ?_⟩
    · simpa [hprofiles.1, hprofiles.2, hz] using hprof
    · simpa [hprofiles.1, hprofiles.2, hz] using hdefect
  refine ⟨rs₀, C, hrs₀, h4rs₀, hC, hlocal, hcapacityAll.2, ?_⟩
  intro rs hrs hrsle
  let A : Set ℝ := {s | g s < 4 * rs}
  let B : Set (EuclideanSpace ℝ (Fin 1)) := {y | G y < rs}
  let D : Set (GKEK.Chart 1) := WithLp.toLp 2 '' (A ×ˢ B)
  have hbridge : @GKEK.bridge 1 0 P (A, B) = P '' D := by
    simp [GKEK.bridge, A, B, D]
  intro x hx
  rw [hbridge] at hx
  have himage : P.symm '' (P '' D) = D := by
    ext c
    constructor
    · rintro ⟨y, ⟨d, hd, rfl⟩, rfl⟩
      simpa using hd
    · intro hc
      exact ⟨P c, ⟨c, hc, rfl⟩, by simp⟩
  have hclosure : P.symm x ∈ closure (P.symm '' (P '' D)) := by
    have hm : P.symm '' closure (P '' D) ⊆ closure (P.symm '' (P '' D)) :=
      image_closure_subset_closure_image P.symm.continuous
    exact hm ⟨x, hx, rfl⟩
  rw [himage] at hclosure
  let c := P.symm x
  have hc : c ∈ closure D := hclosure
  have hbounds := cornerSublevelClosureBounds g G γ rs₀ rs hCanonical hrsle
  have hcBounds : g (WithLp.ofLp c).1 ≤ 4 * rs₀ ∧
      G (WithLp.ofLp c).2 ≤ rs₀ := by
    simpa [D, A, B] using hbounds hc
  let s := (WithLp.ofLp c).1
  let y := (WithLp.ofLp c).2
  have hs : g s < r₀ := lt_of_le_of_lt hcBounds.1 h4rs₀
  have hrs₀r₀ : rs₀ < r₀ := by linarith
  have hy : G y < r₀ := lt_of_le_of_lt hcBounds.2 hrs₀r₀
  have hcEq : WithLp.toLp 2 (s, y) = c := WithLp.toLp_ofLp 2 c
  have hproj := hLocalProjection s y hs hy
  have hPcO : (P c).q ∈ O := by
    simpa [hz, hcEq] using hproj
  have hxEq : x = P c := (P.apply_symm_apply x).symm
  rw [hxEq]
  exact cornerOpen_subset_interval O hO hlocPhysical hPcO

end GKEK.Internal.Examples.Corner

end
