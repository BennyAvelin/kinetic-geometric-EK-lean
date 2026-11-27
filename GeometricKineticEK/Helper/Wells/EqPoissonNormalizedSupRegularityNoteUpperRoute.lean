/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrSecInterfacePoissonUpper

/-! # Regularity-note upper route for normalized Poisson bounds -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Wells

private theorem wellsAeLeContinuousOnOpen {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure]
    {V : Set X} {f g : X → ℝ} (hV : IsOpen V)
    (hf : ContinuousOn f V) (hg : ContinuousOn g V)
    (hle : ∀ᵐ x ∂μ.restrict V, f x ≤ g x) :
    ∀ x ∈ V, f x ≤ g x := by
  have hmin : ContinuousOn (fun x => min (f x) (g x)) V := hf.inf hg
  have hae : (fun x => min (f x) (g x)) =ᵐ[μ.restrict V] f := by
    filter_upwards [hle] with x hx
    exact min_eq_left hx
  have heq := Measure.eqOn_open_of_ae_eq hae hV hmin hf
  intro x hx
  rw [← heq hx]
  exact min_le_right (f x) (g x)

private theorem wellsKineticOpenCylinderIsOpen {d : ℕ} (r : ℝ)
    (hr : 0 < r) (t : ℝ) :
    IsOpen (GKEK.kineticOpenCylinder r hr (t, (0 : GKEK.Phase d))) := by
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.fst z.2)
    fun_prop
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.snd z.2)
    fun_prop
  have hqexpr : Continuous (fun z : ℝ × GKEK.Phase d =>
      z.2.q - (0 : GKEK.Pos d) - (z.1 - t) • (0 : GKEK.Pos d)) := by
    exact hq.sub continuous_const |>.sub
      ((continuous_fst.sub continuous_const).smul continuous_const)
  have hpexpr : Continuous (fun z : ℝ × GKEK.Phase d =>
      z.2.p - (0 : GKEK.Pos d)) := hp.sub continuous_const
  simp only [GKEK.kineticOpenCylinder, Set.ofPred_and]
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt (continuous_norm.comp hqexpr) continuous_const).inter
        (isOpen_lt (continuous_norm.comp hpexpr) continuous_const)))

private theorem wellsKineticOpenCylinderSubset {d : ℕ} (r : ℝ)
    (hr : 0 < r) (t : ℝ) :
    GKEK.kineticOpenCylinder r hr (t, (0 : GKEK.Phase d)) ⊆
      GKEK.kineticCylinder r hr (t, (0 : GKEK.Phase d)) := by
  intro z hz
  simp only [GKEK.kineticOpenCylinder, GKEK.kineticCylinder,
    Set.mem_ofPred_eq] at hz ⊢
  exact ⟨hz.1, le_of_lt hz.2.1, hz.2.2.1, hz.2.2.2⟩

/-- The regularity note upper route step in the proof of equation (eq:poisson-normalized-sup),
source the application of the kinetic regularity estimates to the manuscript. Theorem A gives the
two almost-everywhere upper estimates with one constant; continuity transfers the bounds to the
origin in the open inner cylinder. -/
theorem poisson_normalized_sup_regularity_note_upper_route {d : ℕ}
    (hd : 0 < d) (γ Λ : ℝ) (hγ : 0 < γ) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (B : ℝ × GKEK.Phase d → GKEK.Pos d)
        (f₁ f₂ : ℝ × GKEK.Phase d → ℝ),
        GKEK.Internal.Regularity.CoefficientClass γ Λ
          (fun _ => γ • ContinuousLinearMap.id ℝ (GKEK.Pos d)) B (fun _ => 0) →
        GKEK.IsKineticCylinderH 1 (by norm_num)
          (1 / 8, (0 : GKEK.Phase d)) f₁ →
        GKEK.IsKineticCylinderH 1 (by norm_num)
          (1 / 8, (0 : GKEK.Phase d)) f₂ →
        GKEK.IsWeakSubsolution
          (GKEK.kineticOpenCylinder 1 (by norm_num)
            (1 / 8, (0 : GKEK.Phase d)))
          (fun _ => γ • ContinuousLinearMap.id ℝ (GKEK.Pos d)) B (fun _ => 0) f₁ →
        GKEK.IsWeakSubsolution
          (GKEK.kineticOpenCylinder 1 (by norm_num)
            (1 / 8, (0 : GKEK.Phase d)))
          (fun _ => γ • ContinuousLinearMap.id ℝ (GKEK.Pos d)) B (fun _ => 0) f₂ →
        (∀ᵐ z ∂volume.restrict
          (GKEK.kineticCylinder 1 (by norm_num) (1 / 8, (0 : GKEK.Phase d))),
          0 ≤ f₁ z ∧ 0 ≤ f₂ z) →
        (∀ᵐ z ∂volume.restrict
          (GKEK.kineticCylinder (1 / 2) (by norm_num)
            (1 / 8, (0 : GKEK.Phase d))),
          f₁ z ≤ C * (eLpNorm f₁ 2 (volume.restrict
            (GKEK.kineticCylinder 1 (by norm_num)
              (1 / 8, (0 : GKEK.Phase d))))).toReal) ∧
        (∀ᵐ z ∂volume.restrict
          (GKEK.kineticCylinder (1 / 2) (by norm_num)
            (1 / 8, (0 : GKEK.Phase d))),
          f₂ z ≤ C * (eLpNorm f₂ 2 (volume.restrict
            (GKEK.kineticCylinder 1 (by norm_num)
              (1 / 8, (0 : GKEK.Phase d))))).toReal) ∧
        ∀ g₁ g₂ : ℝ × GKEK.Phase d → ℝ,
          ContinuousOn g₁ (GKEK.kineticCylinder (1 / 2) (by norm_num)
            (1 / 8, (0 : GKEK.Phase d))) →
          ContinuousOn g₂ (GKEK.kineticCylinder (1 / 2) (by norm_num)
            (1 / 8, (0 : GKEK.Phase d))) →
          (∀ᵐ z ∂volume.restrict
            (GKEK.kineticCylinder (1 / 2) (by norm_num)
              (1 / 8, (0 : GKEK.Phase d))),
            g₁ z = f₁ z ∧ g₂ z = f₂ z) →
          (0, (0 : GKEK.Phase d)) ∈ interior
            (GKEK.kineticCylinder (1 / 2) (by norm_num)
              (1 / 8, (0 : GKEK.Phase d))) ∧
          |g₁ (0, (0 : GKEK.Phase d))| ≤ C * (eLpNorm f₁ 2 (volume.restrict
            (GKEK.kineticCylinder 1 (by norm_num)
              (1 / 8, (0 : GKEK.Phase d))))).toReal ∧
          |g₂ (0, (0 : GKEK.Phase d))| ≤ C * (eLpNorm f₂ 2 (volume.restrict
            (GKEK.kineticCylinder 1 (by norm_num)
              (1 / 8, (0 : GKEK.Phase d))))).toReal := by
  obtain ⟨C₁, hC₁, hA⟩ := GKEK.Internal.Regularity.localUpperBound
    (d := d) hd γ Λ (1 / 2) 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂, hInterface⟩ :=
    GKEK.Internal.Regularity.poissonUpperInterface (d := d) hd γ Λ
      (1 / 2) 1 hγ hΛ (by norm_num) (by norm_num)
      (1 / 8, (0 : GKEK.Phase d))
  let C : ℝ := max C₁ C₂
  have hC : 0 < C := by
    dsimp [C]
    exact lt_of_lt_of_le hC₁ (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro B f₁ f₂ hcoef hH₁ hH₂ hsub₁ hsub₂ hnonneg
  let A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d :=
    fun _ => γ • ContinuousLinearMap.id ℝ (GKEK.Pos d)
  let S : ℝ × GKEK.Phase d → ℝ := fun _ => 0
  let z₀ : ℝ × GKEK.Phase d := (1 / 8, (0 : GKEK.Phase d))
  let Q₁ : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (1 / 2) (by norm_num) z₀
  let Q₂ : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder 1 (by norm_num) z₀
  have hnonneg₁ : ∀ᵐ z ∂volume.restrict Q₂, 0 ≤ f₁ z := by
    filter_upwards [hnonneg] with z hz
    exact hz.1
  have hnonneg₂ : ∀ᵐ z ∂volume.restrict Q₂, 0 ≤ f₂ z := by
    filter_upwards [hnonneg] with z hz
    exact hz.2
  have hH₁' := hH₁
  have hH₂' := hH₂
  have hA₁ := hA z₀ A B S f₁ hcoef hH₁ hsub₁ hnonneg₁
  have hA₂ := hA z₀ A B S f₂ hcoef hH₂ hsub₂ hnonneg₂
  rcases hH₁ with ⟨G₁, hf₁, _, _⟩
  rcases hH₂ with ⟨G₂, hf₂, _, _⟩
  have hsource₁ : eLpNorm S ⊤ (volume.restrict Q₂) = 0 := by
    simp [S]
  have hsource₂ : eLpNorm S ⊤ (volume.restrict Q₂) = 0 := hsource₁
  have hENN₁ : ∀ᵐ z ∂volume.restrict Q₁,
      ENNReal.ofReal (max (f₁ z) 0) ≤
        ENNReal.ofReal C₁ * eLpNorm f₁ 2 (volume.restrict Q₂) := by
    filter_upwards [hA₁] with z hz
    simpa [A, S, Q₁, Q₂, z₀, hsource₁] using hz
  have hENN₂ : ∀ᵐ z ∂volume.restrict Q₁,
      ENNReal.ofReal (max (f₂ z) 0) ≤
        ENNReal.ofReal C₁ * eLpNorm f₂ 2 (volume.restrict Q₂) := by
    filter_upwards [hA₂] with z hz
    simpa [A, S, Q₁, Q₂, z₀, hsource₂] using hz
  have hnorm₁ : eLpNorm f₁ 2 (volume.restrict Q₂) ≠ ⊤ :=
    hf₁.eLpNorm_lt_top.ne
  have hnorm₂ : eLpNorm f₂ 2 (volume.restrict Q₂) ≠ ⊤ :=
    hf₂.eLpNorm_lt_top.ne
  have hupper₁ : ∀ᵐ z ∂volume.restrict Q₁,
      f₁ z ≤ C * (eLpNorm f₁ 2 (volume.restrict Q₂)).toReal := by
    filter_upwards [hENN₁] with z hz
    have hreal := (ENNReal.ofReal_le_iff_le_toReal
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hnorm₁)).mp hz
    have hmax : max (f₁ z) 0 ≤ C₁ * (eLpNorm f₁ 2
        (volume.restrict Q₂)).toReal := by
      simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₁.le] using hreal
    have hC₁le : C₁ * (eLpNorm f₁ 2 (volume.restrict Q₂)).toReal ≤
        C * (eLpNorm f₁ 2 (volume.restrict Q₂)).toReal := by
      apply mul_le_mul_of_nonneg_right (le_max_left _ _)
      exact ENNReal.toReal_nonneg
    exact le_trans (le_max_left _ _) (le_trans hmax hC₁le)
  have hupper₂ : ∀ᵐ z ∂volume.restrict Q₁,
      f₂ z ≤ C * (eLpNorm f₂ 2 (volume.restrict Q₂)).toReal := by
    filter_upwards [hENN₂] with z hz
    have hreal := (ENNReal.ofReal_le_iff_le_toReal
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hnorm₂)).mp hz
    have hmax : max (f₂ z) 0 ≤ C₁ * (eLpNorm f₂ 2
        (volume.restrict Q₂)).toReal := by
      simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₁.le] using hreal
    have hC₁le : C₁ * (eLpNorm f₂ 2 (volume.restrict Q₂)).toReal ≤
        C * (eLpNorm f₂ 2 (volume.restrict Q₂)).toReal := by
      apply mul_le_mul_of_nonneg_right (le_max_left _ _)
      exact ENNReal.toReal_nonneg
    exact le_trans (le_max_left _ _) (le_trans hmax hC₁le)
  have hQ₁ : Q₁ = GKEK.kineticCylinder (1 / 2) (by norm_num)
      (1 / 8, (0 : GKEK.Phase d)) := rfl
  have hQ₂ : Q₂ = GKEK.kineticCylinder 1 (by norm_num)
      (1 / 8, (0 : GKEK.Phase d)) := rfl
  refine ⟨?_, ?_, ?_⟩
  · simpa [hQ₁, hQ₂] using hupper₁
  · simpa [hQ₁, hQ₂] using hupper₂
  · intro g₁ g₂ hg₁ hg₂ heq
    have hI := hInterface B f₁ f₂ g₁ g₂ hcoef hH₁' hH₂' hsub₁ hsub₂
      hnonneg hg₁ hg₂ heq
    rcases hI with ⟨_, _, _, _, habs₁, habs₂⟩
    let V : Set (ℝ × GKEK.Phase d) :=
      GKEK.kineticOpenCylinder (1 / 2) (by norm_num) z₀
    have hVopen : IsOpen V := by
      simpa [V, z₀] using
        wellsKineticOpenCylinderIsOpen (d := d) (1 / 2) (by norm_num) (1 / 8)
    have hVsub : V ⊆ Q₁ := by
      simpa [V, Q₁, z₀] using
        wellsKineticOpenCylinderSubset (d := d) (1 / 2) (by norm_num) (1 / 8)
    have hzV : (0, (0 : GKEK.Phase d)) ∈ V := by
      norm_num [V, z₀, GKEK.kineticOpenCylinder,
        GKEK.Phase.q, GKEK.Phase.p]
    have hzInterior : (0, (0 : GKEK.Phase d)) ∈ interior Q₁ := by
      apply (mem_interior_iff_mem_nhds).2
      filter_upwards [hVopen.mem_nhds hzV] with z hz
      exact hVsub hz
    have heq₁ : ∀ᵐ z ∂volume.restrict V, g₁ z = f₁ z := by
      apply ae_mono (Measure.restrict_mono_set volume hVsub)
      filter_upwards [heq] with z hz
      exact hz.1
    have heq₂ : ∀ᵐ z ∂volume.restrict V, g₂ z = f₂ z := by
      apply ae_mono (Measure.restrict_mono_set volume hVsub)
      filter_upwards [heq] with z hz
      exact hz.2
    have habsV₁ : ∀ᵐ z ∂volume.restrict V,
        |f₁ z| ≤ C₂ * (eLpNorm f₁ 2 (volume.restrict Q₂)).toReal :=
      ae_mono (Measure.restrict_mono_set volume hVsub) habs₁
    have habsV₂ : ∀ᵐ z ∂volume.restrict V,
        |f₂ z| ≤ C₂ * (eLpNorm f₂ 2 (volume.restrict Q₂)).toReal :=
      ae_mono (Measure.restrict_mono_set volume hVsub) habs₂
    have hgabsV₁ : ∀ᵐ z ∂volume.restrict V,
        |g₁ z| ≤ C₂ * (eLpNorm f₁ 2 (volume.restrict Q₂)).toReal := by
      filter_upwards [heq₁, habsV₁] with z hEq hBound
      simpa [hEq] using hBound
    have hgabsV₂ : ∀ᵐ z ∂volume.restrict V,
        |g₂ z| ≤ C₂ * (eLpNorm f₂ 2 (volume.restrict Q₂)).toReal := by
      filter_upwards [heq₂, habsV₂] with z hEq hBound
      simpa [hEq] using hBound
    have hg₁abs : ContinuousOn (fun z => |g₁ z|) V :=
      (hg₁.mono hVsub).abs
    have hg₂abs : ContinuousOn (fun z => |g₂ z|) V :=
      (hg₂.mono hVsub).abs
    have hpoint₁ := wellsAeLeContinuousOnOpen hVopen hg₁abs continuousOn_const hgabsV₁
    have hpoint₂ := wellsAeLeContinuousOnOpen hVopen hg₂abs continuousOn_const hgabsV₂
    have hC₂le₁ : C₂ * (eLpNorm f₁ 2 (volume.restrict Q₂)).toReal ≤
        C * (eLpNorm f₁ 2 (volume.restrict Q₂)).toReal := by
      apply mul_le_mul_of_nonneg_right (le_max_right _ _)
      exact ENNReal.toReal_nonneg
    have hC₂le₂ : C₂ * (eLpNorm f₂ 2 (volume.restrict Q₂)).toReal ≤
        C * (eLpNorm f₂ 2 (volume.restrict Q₂)).toReal := by
      apply mul_le_mul_of_nonneg_right (le_max_right _ _)
      exact ENNReal.toReal_nonneg
    refine ⟨?_, ?_, ?_⟩
    · simpa [Q₁, z₀] using hzInterior
    · exact le_trans (hpoint₁ _ hzV) hC₂le₁
    · exact le_trans (hpoint₂ _ hzV) hC₂le₂

end GKEK.Internal.Wells

end
