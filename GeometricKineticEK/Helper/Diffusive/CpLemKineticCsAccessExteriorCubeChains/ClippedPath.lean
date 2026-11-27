/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.Defs

/-! # Clipped bridge paths for exterior cube chains -/

@[expose] public section

namespace GKEK.Internal.Diffusive

open Set Topology

private theorem kineticCsExteriorChartPointInClosure {d : ℕ}
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    {s : ℝ} {y : EuclideanSpace ℝ (Fin (2 * d - 1))}
    (hs : s ∈ closure I) (hy : y ∈ closure Y) :
    z + P (WithLp.toLp 2 (s, y)) ∈
      closure ((fun c => z + P c) '' ((WithLp.toLp 2) '' (I ×ˢ Y))) := by
  have hpair : (s, y) ∈ closure (I ×ˢ Y) := by
    rw [closure_prod_eq]
    exact ⟨hs, hy⟩
  have hcoord : WithLp.toLp 2 (s, y) ∈
      closure ((WithLp.toLp 2) '' (I ×ˢ Y)) := by
    have hcont : Continuous
        (fun p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => WithLp.toLp 2 p) := by
      fun_prop
    have hmaps : Set.MapsTo
        (fun p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => WithLp.toLp 2 p)
        (I ×ˢ Y) ((WithLp.toLp 2) '' (I ×ˢ Y)) := by
      intro p hp
      exact ⟨p, hp, rfl⟩
    exact map_mem_closure hcont hpair hmaps
  have hcont : Continuous (fun c : GKEK.Chart (2 * d - 1) => z + P c) := by
    fun_prop
  have hmaps : Set.MapsTo (fun c : GKEK.Chart (2 * d - 1) => z + P c)
      ((WithLp.toLp 2) '' (I ×ˢ Y))
      ((fun c => z + P c) '' ((WithLp.toLp 2) '' (I ×ˢ Y))) := by
    intro c hc
    exact ⟨c, hc, rfl⟩
  exact map_mem_closure (f := fun c : GKEK.Chart (2 * d - 1) => z + P c)
    hcont hcoord hmaps

/-- The exterior cube chains step in the proof of Lemma (cp:lem:kinetic-cs-access): clip the
supplied low path at the point where its chart fiber has contracted to the face, retaining the
bridge and height bounds. -/
theorem kineticCsExteriorClippedPath {d : ℕ}
    (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hI : Convex ℝ (closure I)) (hY : Convex ℝ Y) (hYzero : 0 ∈ Y)
    (height : GKEK.Phase d → ℝ) (level : ℝ)
    (K D : Set (GKEK.Phase d))
    (hBridge : K ∩ closure ((fun c => z + P c) ''
      ((WithLp.toLp 2) '' (I ×ˢ Y))) ⊆ D)
    (x xFace : GKEK.Phase d) (s sFace : ℝ)
    (y : EuclideanSpace ℝ (Fin (2 * d - 1)))
    (hs : s ∈ closure I) (hFace : sFace ∈ closure I) (hy : y ∈ Y)
    (hFacePoint : xFace = z + P (WithLp.toLp 2 (sFace, 0)))
    (σ : ℝ → GKEK.Phase d) (τfiber τface : ℝ)
    (hτfiber : 0 < τfiber) (hτface : τfiber < τface) (hτone : τface ≤ 1)
    (hσ : ContinuousOn σ (Set.Icc (0 : ℝ) 1)) (hStart : σ 0 = x)
    (hValues : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      σ t ∈ K ∧ height (σ t) ≤ level)
    (hfirst : ∀ t ∈ Set.Icc (0 : ℝ) τfiber,
      σ t = z + P (WithLp.toLp 2
        (s + (sFace - s) * t / τfiber, y)))
    (hsecond : ∀ t ∈ Set.Icc τfiber τface,
      σ t = z + P (WithLp.toLp 2
        (sFace, (1 - (t - τfiber) / (τface - τfiber)) • y))) :
    ∃ (τ : ℝ) (path : ℝ → GKEK.Phase d),
      0 ≤ τ ∧ ContinuousOn path (Set.Icc (0 : ℝ) τ) ∧ path 0 = x ∧
      path τ = xFace ∧ ∀ t ∈ Set.Icc (0 : ℝ) τ,
        path t ∈ D ∧ height (path t) ≤ level := by
  refine ⟨τface, σ, ?_, ?_, hStart, ?_, ?_⟩
  · exact le_trans hτfiber.le hτface.le
  · exact hσ.mono (Set.Icc_subset_Icc le_rfl hτone)
  · have htime : τface ∈ Set.Icc τfiber τface := ⟨hτface.le, le_rfl⟩
    rw [hsecond τface htime, hFacePoint]
    have hquot : (τface - τfiber) / (τface - τfiber) = 1 :=
      div_self (ne_of_gt (sub_pos.mpr hτface))
    rw [hquot]
    simp
  · intro t ht
    have htone' : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨ht.1, ht.2.trans hτone⟩
    have hvalue := hValues t htone'
    have hclosure : σ t ∈ closure ((fun c => z + P c) ''
        ((WithLp.toLp 2) '' (I ×ˢ Y))) := by
      by_cases hfirstTime : t ≤ τfiber
      · have htime : t ∈ Set.Icc (0 : ℝ) τfiber := ⟨ht.1, hfirstTime⟩
        let θ : ℝ := t / τfiber
        have hθ0 : 0 ≤ θ := div_nonneg ht.1 hτfiber.le
        have hθ1 : θ ≤ 1 := (div_le_one₀ hτfiber).2 hfirstTime
        have hθ' : 0 ≤ 1 - θ := by linarith
        have hcoord : s + (sFace - s) * t / τfiber =
            θ • sFace + (1 - θ) • s := by
          dsimp [θ]
          ring
        have hs' : θ • sFace + (1 - θ) • s ∈ closure I :=
          hI hFace hs hθ0 hθ' (by ring)
        rw [hfirst t htime, hcoord]
        exact kineticCsExteriorChartPointInClosure z P I Y hs'
          (subset_closure hy)
      · have htime : t ∈ Set.Icc τfiber τface := ⟨le_of_not_ge hfirstTime, ht.2⟩
        have hden : 0 < τface - τfiber := sub_pos.mpr hτface
        have hquot0 : 0 ≤ (t - τfiber) / (τface - τfiber) :=
          div_nonneg (by linarith [htime.1]) hden.le
        have hquot1 : (t - τfiber) / (τface - τfiber) ≤ 1 :=
          (div_le_one₀ hden).2 (by linarith [htime.2])
        let θ : ℝ := 1 - (t - τfiber) / (τface - τfiber)
        have hθ0 : 0 ≤ θ := by dsimp [θ]; linarith
        have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith
        have hθ' : 0 ≤ 1 - θ := by linarith
        have hy' : θ • y ∈ Y := by
          have hconv := hY hy hYzero hθ0 hθ' (by ring : θ + (1 - θ) = 1)
          have heq : θ • y + (1 - θ) • (0 : EuclideanSpace ℝ (Fin (2 * d - 1))) =
              θ • y := by simp
          simpa [heq] using hconv
        rw [hsecond t htime]
        exact kineticCsExteriorChartPointInClosure z P I Y hFace
          (subset_closure hy')
    exact ⟨hBridge ⟨hvalue.1, hclosure⟩, hvalue.2⟩

end GKEK.Internal.Diffusive

end
