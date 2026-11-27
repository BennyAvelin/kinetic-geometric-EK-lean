/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.EqEkNeckBounds
public import GeometricKineticEK.Helper.Diffusive.Defs

/-!
# Profile and energy bounds for the access tube
-/

@[expose] public section

namespace GKEK.Internal.Diffusive

open Set

/-- The access tube step in the proof of Lemma (cg:lem:component-access): convexity controls the
reduced bridge sections, and the neck estimate gives a uniform lower Hamiltonian bound on the
access-tube parameter range. -/
theorem accessTubeSourceBounds {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (hLip : LocallyLipschitz U) (γ : ℝ) (hγ : 0 < γ)
    (qa qb : GKEK.Pos d) (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar r₀ : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (omegaMod : ℝ → ℝ)
    (hGeometry : DiffusiveGeometrySource hd U γ qa qb z n E P Hstar a rstar r₀ IY g G omegaMod)
    (r : ℝ) (hScale : 0 < r ∧ 2 * r ≤ rstar) (l u : ℝ)
    (hI : {s | g s < 4 * r} = Ioo l u) :
    let K := closure {y | G y < r}
    let h := GKEK.ham U
    let Φ := fun s (y : EuclideanSpace ℝ (Fin (2 * d - 1))) =>
      z + P (WithLp.toLp 2 (s, y))
    l < 0 ∧ 0 < u ∧ Continuous g ∧ ConvexOn ℝ univ g ∧
      g l = 4 * r ∧ g u = 4 * r ∧
      (0 ∈ K) ∧ (∀ y ∈ K, 0 ≤ G y ∧ G y ≤ r) ∧
      (∀ y ∈ K, ∀ k ∈ Icc (0 : ℝ) 1, k • y ∈ K) ∧
      Continuous h ∧ (∀ s, g s ≤ 8 * r → ∀ y ∈ K,
        Hstar - 9 * r ≤ h (Φ s y)) := by
  have _hγpositive : 0 < γ := hγ
  let K : Set (EuclideanSpace ℝ (Fin (2 * d - 1))) := closure {y | G y < r}
  let h : GKEK.Phase d → ℝ := GKEK.ham U
  let Φ : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → GKEK.Phase d :=
    fun s y => z + P (WithLp.toLp 2 (s, y))
  have hgcont : Continuous g :=
    continuousOn_univ.mp (hGeometry.profiles1.2.1.continuousOn isOpen_univ)
  have hGcont : Continuous G :=
    continuousOn_univ.mp (hGeometry.profiles1.2.2.1.continuousOn isOpen_univ)
  have hgzero : g 0 = 0 := hGeometry.profiles2.2.1
  have hGzero : G 0 = 0 := hGeometry.profiles2.2.2.1
  have hzero : (0 : EuclideanSpace ℝ (Fin (2 * d - 1))) ∈ K := by
    apply subset_closure
    change G 0 < r
    rw [hGzero]
    exact hScale.1
  have hGclosed : K ⊆ {y | G y ≤ r} := by
    apply closure_minimal ?_ (isClosed_le hGcont continuous_const)
    intro y hy
    change G y < r at hy
    exact hy.le
  have hKconv : Convex ℝ K := by
    change Convex ℝ (closure {y | G y < r})
    simpa using (hGeometry.profiles1.2.2.1.convex_lt r).closure
  have hKradial : ∀ y ∈ K, ∀ k ∈ Icc (0 : ℝ) 1, k • y ∈ K := by
    intro y hy k hk
    have hcomb := hKconv hzero hy (sub_nonneg.mpr hk.2) hk.1
      (by ring : (1 - k) + k = 1)
    simpa using hcomb
  have hsublevelZero : (0 : ℝ) ∈ {s | g s < 4 * r} := by
    change g 0 < 4 * r
    rw [hgzero]
    linarith [hScale.1]
  have hzeroInterval : (0 : ℝ) ∈ Ioo l u := by
    rw [← hI]
    exact hsublevelZero
  have hl : l < 0 := hzeroInterval.1
  have hu : 0 < u := hzeroInterval.2
  have hlu : l < u := lt_trans hl hu
  have hinside : Ioo l u ⊆ {s | g s ≤ 4 * r} := by
    intro s hs
    have hs' : s ∈ {s | g s < 4 * r} := by rw [hI]; exact hs
    change g s < 4 * r at hs'
    exact hs'.le
  have hclosed : IsClosed {s | g s ≤ 4 * r} :=
    isClosed_le hgcont continuous_const
  have hlclose : l ∈ closure (Ioo l u) := by
    rw [closure_Ioo (ne_of_lt hlu)]
    exact ⟨le_rfl, le_of_lt hlu⟩
  have huclose : u ∈ closure (Ioo l u) := by
    rw [closure_Ioo (ne_of_lt hlu)]
    exact ⟨le_of_lt hlu, le_rfl⟩
  have hleL : g l ≤ 4 * r := by
    have hm := closure_minimal hinside hclosed hlclose
    exact hm
  have hleU : g u ≤ 4 * r := by
    have hm := closure_minimal hinside hclosed huclose
    exact hm
  have hnotL : ¬ g l < 4 * r := by
    intro hgl
    have hmem : l ∈ Ioo l u := by
      rw [← hI]
      exact hgl
    exact (not_lt_of_ge le_rfl) hmem.1
  have hnotU : ¬ g u < 4 * r := by
    intro hgu
    have hmem : u ∈ Ioo l u := by
      rw [← hI]
      exact hgu
    exact (not_lt_of_ge le_rfl) hmem.2
  have hgl : g l = 4 * r := le_antisymm hleL (le_of_not_gt hnotL)
  have hgu : g u = 4 * r := le_antisymm hleU (le_of_not_gt hnotU)
  have hUcont : Continuous U := LocallyLipschitz.continuous hLip
  have hhamcont : Continuous h := by
    change Continuous (GKEK.ham U)
    change Continuous (fun x : GKEK.Phase d =>
      U ((WithLp.ofLp x).1) + ‖(WithLp.ofLp x).2‖ ^ 2 / 2)
    fun_prop
  have hrstar : 0 < rstar := hGeometry.profiles4.2.2.2
  have h4r0 : 4 * rstar < r₀ := hGeometry.profiles5.1
  have hmodulus : ∀ t, 0 ≤ t → t ≤ 4 * rstar → omegaMod t ≤ t / 8 := by
    intro t ht0 ht
    exact hGeometry.profiles5.2.1 t ⟨ht0, ht⟩
  let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y =>
    GKEK.ham U (Φ s y) - (Hstar - g s + G y)
  have hsplit : ∀ s y, g s < r₀ → G y < r₀ →
      GKEK.ham U (Φ s y) = Hstar - g s + G y + R s y := by
    intro s y _ _
    simp [R, Φ]
  have hR : ∀ s y, g s < r₀ → G y < r₀ →
      |R s y| ≤ omegaMod (g s) + omegaMod (G y) := by
    intro s y hs hy
    simpa [R, Φ] using hGeometry.profiles4.2.2.1 s y hs hy
  have hGnonneg : ∀ y, 0 ≤ G y := hGeometry.profiles2.1
  have hgNonneg : ∀ s, 0 ≤ g s := hGeometry.profiles1.2.2.2
  have hbound : ∀ s, g s ≤ 8 * r → ∀ y ∈ K,
      Hstar - 9 * r ≤ h (Φ s y) := by
    intro s hgs y hy
    have hGy : G y ≤ r := hGclosed hy
    have hgs4 : g s ≤ 4 * rstar := by nlinarith [hgs, hScale.2]
    have hGyStar : G y ≤ rstar := by nlinarith [hGy, hScale.2]
    have hneck := GKEK.Internal.Assembly.neckEnergy_bounds U g G R omegaMod
      r₀ rstar Hstar hrstar h4r0 (fun c => z + P c) hsplit hR hmodulus
      (s := s) (y := y) (hgNonneg s) hgs4 (hGnonneg y) hGyStar
    calc
      Hstar - 9 * r = Hstar - 9 * (8 * r) / 8 := by ring
      _ ≤ Hstar - 9 * g s / 8 + 7 * G y / 8 := by nlinarith [hgs, hGnonneg y]
      _ ≤ GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) := by
        simpa [Φ] using hneck.1
      _ = h (Φ s y) := by rfl
  exact ⟨hl, hu, hgcont, hGeometry.profiles1.2.1, hgl, hgu, hzero,
    (fun y hy => ⟨hGnonneg y, hGclosed hy⟩), hKradial, hhamcont, hbound⟩

end GKEK.Internal.Diffusive
