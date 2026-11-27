/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.KolmogorovGeometry

/-! # Support of the scaled kinetic mollifier -/

@[expose] public section

open Set Topology Metric

namespace GKEK.Internal.Regularity

private def smoothConvexSupportDilationFormula {d : ℕ} (r : ℝ)
    (z : ℝ × GKEK.Phase d) : ℝ × GKEK.Phase d :=
  (r ^ 2 * z.1, GKEK.Phase.mk (r ^ 3 • z.2.q) (r • z.2.p))

private theorem smoothConvexSupportDilationInverse {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z : ℝ × GKEK.Phase d) :
    GKEK.kineticDilation r hr (GKEK.kineticDilation r⁻¹ (inv_pos.mpr hr) z) = z := by
  apply Prod.ext
  · simp only [GKEK.kineticDilation]
    have hp : r ^ 2 * r⁻¹ ^ 2 = 1 := by field_simp [hr.ne']
    rw [← mul_assoc, hp, one_mul]
  · apply WithLp.ofLp_injective 2
    simp only [GKEK.kineticDilation, GKEK.Phase.mk, GKEK.Phase.q,
      GKEK.Phase.p, WithLp.ofLp_toLp]
    apply Prod.ext
    · rw [smul_smul]
      have hp : r ^ 3 * r⁻¹ ^ 3 = 1 := by field_simp [hr.ne']
      rw [hp, one_smul]
    · simp [smul_smul, mul_inv_cancel₀ hr.ne']

private theorem smoothConvexSupportScaledKernel {d : ℕ}
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρc : HasCompactSupport ρ)
    (r : ℝ) (hr : 0 < r) :
    ∀ a ∈ tsupport (fun z => Real.rpow r (-(4 * (d : ℝ) + 2)) *
      ρ (GKEK.kineticDilation r⁻¹ (inv_pos.mpr hr) z)),
      ∃ s ∈ tsupport ρ, a = GKEK.kineticDilation r hr s := by
  let k : ℝ × GKEK.Phase d → ℝ := fun z =>
    Real.rpow r (-(4 * (d : ℝ) + 2)) *
      ρ (GKEK.kineticDilation r⁻¹ (inv_pos.mpr hr) z)
  let D : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d :=
    GKEK.kineticDilation r hr
  have hD : Continuous D := by
    change Continuous (fun z : ℝ × GKEK.Phase d =>
      (r ^ 2 * z.1, GKEK.Phase.mk (r ^ 3 • z.2.q) (r • z.2.p)))
    fun_prop [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have himage : IsCompact (D '' tsupport ρ) := hρc.isCompact.image hD
  have hsupp : Function.support k ⊆ D '' tsupport ρ := by
    intro a ha
    have hρa : ρ (GKEK.kineticDilation r⁻¹ (inv_pos.mpr hr) a) ≠ 0 := by
      have hka : k a ≠ 0 := Function.mem_support.mp ha
      exact (mul_ne_zero_iff.mp hka).2
    have hs : GKEK.kineticDilation r⁻¹ (inv_pos.mpr hr) a ∈ tsupport ρ :=
      subset_closure (Function.mem_support.mpr hρa)
    refine ⟨GKEK.kineticDilation r⁻¹ (inv_pos.mpr hr) a, hs, ?_⟩
    exact smoothConvexSupportDilationInverse r hr a
  intro a ha
  have him : a ∈ D '' tsupport ρ := closure_minimal hsupp himage.isClosed ha
  rcases him with ⟨s, hs, hsa⟩
  exact ⟨s, hs, hsa.symm⟩

private theorem smoothConvexSupportKernelInside {d : ℕ}
    (U K : Set (ℝ × GKEK.Phase d)) (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρc : HasCompactSupport ρ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r (hr : 0 < r), r < r₀ →
      ∀ a ∈ tsupport (fun z => Real.rpow r (-(4 * (d : ℝ) + 2)) *
        ρ (GKEK.kineticDilation r⁻¹ (inv_pos.mpr hr) z)),
      ∀ z ∈ K, GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z ∈ U := by
  obtain ⟨η, hη, hηU⟩ := hK.exists_cthickening_subset_open hU hKU
  let Φ : ℝ × ((ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d)) →
      ℝ × GKEK.Phase d := fun x =>
    GKEK.kolmogorovMul
      (GKEK.kolmogorovInv (smoothConvexSupportDilationFormula x.1 x.2.1)) x.2.2
  let C : Set (ℝ × ((ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d))) :=
    Set.Icc 0 1 ×ˢ (tsupport ρ ×ˢ K)
  have hC : IsCompact C := isCompact_Icc.prod (hρc.isCompact.prod hK)
  have hΦ : Continuous Φ := by
    change Continuous (fun x : ℝ × ((ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d)) =>
      GKEK.kolmogorovMul
        (GKEK.kolmogorovInv (smoothConvexSupportDilationFormula x.1 x.2.1)) x.2.2)
    fun_prop [smoothConvexSupportDilationFormula, GKEK.kolmogorovMul,
      GKEK.kolmogorovInv, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hUC : UniformContinuousOn Φ C := hC.uniformContinuousOn_of_continuous hΦ.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hUC
  obtain ⟨r₁, hr₁, hmod⟩ := hUC η hη
  refine ⟨min r₁ 1, lt_min hr₁ (by norm_num), ?_⟩
  intro r hr hr₀ a ha z hz
  rcases smoothConvexSupportScaledKernel ρ hρc r hr a ha with ⟨s, hs, has⟩
  have hr1 : r ≤ 1 := (lt_of_lt_of_le hr₀ (min_le_right ..)).le
  have hx : (r, (s, z)) ∈ C := by
    simp only [C, Set.mem_prod, Set.mem_Icc]
    exact ⟨⟨le_of_lt hr, hr1⟩, hs, hz⟩
  have hy : (0, (s, z)) ∈ C := by simp [C, hs, hz]
  have hdist : dist (r, (s, z)) (0, (s, z)) < r₁ := by
    rw [dist_prod_same_right, Real.dist_eq, sub_zero, abs_of_pos hr]
    exact lt_of_lt_of_le hr₀ (min_le_left ..)
  have hclose := hmod (r, (s, z)) hx (0, (s, z)) hy hdist
  have hzero : smoothConvexSupportDilationFormula 0 s = 0 := by
    apply Prod.ext
    · simp [smoothConvexSupportDilationFormula]
    · apply WithLp.ofLp_injective 2
      simp [smoothConvexSupportDilationFormula, GKEK.Phase.mk,
        GKEK.Phase.q, GKEK.Phase.p]
  have hmul0 : GKEK.kolmogorovMul (0, GKEK.Phase.mk 0 0) z = z := by
    apply Prod.ext
    · simp [GKEK.kolmogorovMul]
    · apply WithLp.ofLp_injective 2
      simp only [GKEK.kolmogorovMul, GKEK.Phase.mk, WithLp.ofLp_toLp,
        GKEK.Phase.q, GKEK.Phase.p]
      exact Prod.ext (by simp) (by simp)
  have hinv0 : GKEK.kolmogorovInv (0 : ℝ × GKEK.Phase d) =
      (0, GKEK.Phase.mk 0 0) := by
    apply Prod.ext
    · simp [GKEK.kolmogorovInv]
    · apply WithLp.ofLp_injective 2
      simp [GKEK.kolmogorovInv, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hΦr : Φ (r, (s, z)) = GKEK.kolmogorovMul
      (GKEK.kolmogorovInv (GKEK.kineticDilation r hr s)) z := by
    simp [Φ, smoothConvexSupportDilationFormula, GKEK.kineticDilation]
  have hΦ0 : Φ (0, (s, z)) = z := by simp [Φ, hzero, hinv0, hmul0]
  rw [hΦr, hΦ0] at hclose
  have hthick : GKEK.kolmogorovMul
      (GKEK.kolmogorovInv (GKEK.kineticDilation r hr s)) z ∈
        Metric.thickening η K := (Metric.mem_thickening_iff).2 ⟨z, hz, hclose⟩
  have hcthick := Metric.thickening_subset_cthickening_of_le le_rfl K hthick
  have hcthick' : GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z ∈
      Metric.cthickening η K := by simpa [has] using hcthick
  exact hηU hcthick'

/-- The smooth convex limit step in the proof of the renormalization lemma: for sufficiently small
kinetic scales, the group translates generated by the compactly supported mollifier stay inside the
open set. -/
theorem small_kinetic_mollifier_support {d : ℕ}
    {U K : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {ρ : ℝ × GKEK.Phase d → ℝ} (hρc : HasCompactSupport ρ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r (hr : 0 < r), r < r₀ →
      ∀ a ∈ tsupport (fun z => Real.rpow r (-(4 * (d : ℝ) + 2)) *
        ρ (GKEK.kineticDilation r⁻¹ (inv_pos.mpr hr) z)),
      ∀ z ∈ K, GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z ∈ U := by
  exact smoothConvexSupportKernelInside U K hU hK hKU ρ hρc

end GKEK.Internal.Regularity

end
