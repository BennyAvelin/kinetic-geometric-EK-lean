/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Analysis.Calculus.Rademacher
public import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# A.e. classical derivatives and weak derivatives for locally Lipschitz functions
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff Asymptotics Distributions NNReal

namespace GKEK.Internal.Assembly

private theorem locallyLipschitzOn_of_lipschitz_on_compacts
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (O : TopologicalSpace.Opens E) (f : E → ℝ)
    (hf : ∀ (K : Set E), IsCompact K → K ⊆ (O : Set E) →
      ∃ C : ℝ≥0, LipschitzOnWith C f K) :
    LocallyLipschitzOn (O : Set E) f := by
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp O.isOpen x hx
  obtain ⟨C, hC⟩ := hf (Metric.closedBall x (r / 2)) (isCompact_closedBall x _)
    ((Metric.closedBall_subset_ball (by linarith)).trans hball)
  refine ⟨C, (O : Set E) ∩ Metric.ball x (r / 2),
    inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x (by positivity)), ?_⟩
  apply hC.mono
  intro y hy
  exact Metric.ball_subset_closedBall hy.2

private theorem locallyLipschitzOn_line
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (O : Set E) (f : E → ℝ) (hf : LocallyLipschitzOn O f)
    (x v : E) :
    LocallyLipschitzOn {t : ℝ | x + t • v ∈ O} (fun t => f (x + t • v)) := by
  intro t ht
  obtain ⟨C, u, hu, hLip⟩ := hf ht
  obtain ⟨V, hV, hVu⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hu
  have hcurveLip : LipschitzWith ‖v‖₊ (fun s : ℝ => x + s • v) :=
    LipschitzWith.of_dist_le_mul fun s₁ s₂ => by
    rw [dist_eq_norm]
    calc
      ‖(x + s₁ • v) - (x + s₂ • v)‖ = ‖(s₁ - s₂) • v‖ := by congr 1; module
      _ = ‖v‖ * dist s₁ s₂ := by
        rw [norm_smul, Real.norm_eq_abs, Real.dist_eq]
        ring
      _ = (‖v‖₊ : ℝ) * dist s₁ s₂ := by simp
      _ ≤ (‖v‖₊ : ℝ) * dist s₁ s₂ := le_rfl
  have hpre : (fun s : ℝ => x + s • v) ⁻¹' V ∈ 𝓝 t :=
    hcurveLip.continuous.continuousAt.preimage_mem_nhds hV
  refine ⟨C * ‖v‖₊, (fun s : ℝ => x + s • v) ⁻¹' V ∩ {s : ℝ | x + s • v ∈ O},
    (by simpa [inter_comm] using inter_mem_nhdsWithin {s : ℝ | x + s • v ∈ O} hpre), ?_⟩
  intro s hs t' ht'
  have hsU : x + s • v ∈ u := hVu ⟨hs.1, hs.2⟩
  have htU : x + t' • v ∈ u := hVu ⟨ht'.1, ht'.2⟩
  calc
    edist (f (x + s • v)) (f (x + t' • v)) ≤
        (C : ENNReal) * edist (x + s • v) (x + t' • v) := hLip hsU htU
    _ ≤ (C : ENNReal) * ((‖v‖₊ : ENNReal) * edist s t') := by
      gcongr
      exact hcurveLip.edist_le_mul s t'
    _ = ((C * ‖v‖₊ : ℝ≥0) : ENNReal) * edist s t' := by simp [mul_assoc]

private theorem ae_line_weak_identity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (O : TopologicalSpace.Opens E) (f : E → ℝ)
    (hloc : LocallyLipschitzOn (O : Set E) f) :
    ∀ i, ∀ᵐ x ∂(volume.restrict (O : Set E)),
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ {t | x + t • b i ∈ O} →
        (∫ t in {t | x + t • b i ∈ O}, f (x + t • b i) * deriv φ t ∂volume =
          -∫ t in {t | x + t • b i ∈ O}, fderiv ℝ f (x + t • b i) (b i) * φ t ∂volume) := by
  intro i
  let good : Set E := (O : Set E)ᶜ ∪ {y | DifferentiableAt ℝ f y}
  have hgoodMeas : MeasurableSet good :=
    O.isOpen.measurableSet.compl.union (measurableSet_of_differentiableAt ℝ f)
  have hgood : ∀ᵐ y ∂volume, y ∈ good := by
    filter_upwards [hloc.ae_differentiableAt_of_mem (μ := volume) O.isOpen] with y hy
    by_cases hyO : y ∈ (O : Set E)
    · exact Or.inr (hy hyO)
    · exact Or.inl hyO
  have htranslate : ∀ c : E, ∀ᵐ y ∂volume, y + c ∈ good := by
    intro c
    have hmap : volume.map (fun y : E => y + c) = volume := map_add_right_eq_self volume c
    have hgoodMap : ∀ᵐ y ∂volume.map (fun y : E => y + c), y ∈ good := by
      rw [hmap]
      exact hgood
    exact (ae_map_iff (f := fun y : E => y + c) (by fun_prop) hgoodMeas).mp hgoodMap
  have hgraphMeas : MeasurableSet
      {z : E × ℝ | z.1 + z.2 • b i ∈ good} := by
    exact hgoodMeas.preimage (by fun_prop)
  have hgoodSlices : ∀ᵐ (x : E) ∂(volume : Measure E),
      ∀ᵐ (t : ℝ) ∂(volume : Measure ℝ), x + t • b i ∈ good := by
    have htx : ∀ᵐ (t : ℝ) ∂(volume : Measure ℝ),
        ∀ᵐ (x : E) ∂(volume : Measure E), x + t • b i ∈ good := by
      filter_upwards [] with t
      exact htranslate (t • b i)
    have hxt : ∀ᵐ (x : E) ∂(volume : Measure E),
        ∀ᵐ (t : ℝ) ∂(volume : Measure ℝ), x + t • b i ∈ good :=
      (Measure.ae_ae_comm (μ := (volume : Measure E)) (ν := (volume : Measure ℝ))
        hgraphMeas).2 htx
    have hprod : ∀ᵐ z ∂((volume : Measure E).prod (volume : Measure ℝ)),
        z.1 + z.2 • b i ∈ good := by
      rw [Measure.ae_prod_iff_ae_ae hgraphMeas]
      exact hxt
    exact Measure.ae_ae_of_ae_prod hprod
  rw [ae_restrict_iff' O.isOpen.measurableSet]
  filter_upwards [hgoodSlices] with x hx hxO
  let S : Set ℝ := {t | x + t • b i ∈ (O : Set E)}
  let g : ℝ → ℝ := fun t => f (x + t • b i)
  let g' : ℝ → ℝ := fun t => fderiv ℝ f (x + t • b i) (b i)
  have hSopen : IsOpen S := by
    exact O.isOpen.preimage (by fun_prop)
  have hgloc : LocallyLipschitzOn S g := by
    simpa only [S, g] using locallyLipschitzOn_line (O : Set E) f hloc x (b i)
  have hline : ∀ᵐ t ∂volume, t ∈ S → HasLineDerivAt ℝ g (g' t) t 1 := by
    filter_upwards [hx] with t ht htS
    have htO : x + t • b i ∈ (O : Set E) := htS
    have hdiff : DifferentiableAt ℝ f (x + t • b i) := by
      rcases ht with ht | ht
      · exact (ht htO).elim
      · exact ht
    have hcurve : HasDerivAt (fun s : ℝ => x + s • b i) (b i) t := by
      convert (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const (b i)) using 1
      · funext s
        rfl
      · simp
    have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt t hcurve
    change HasLineDerivAt ℝ g (g' t) t 1
    have hcomp' : HasDerivAt g (g' t) t := by
      change HasDerivAt (f ∘ (fun s : ℝ => x + s • b i)) (g' t) t
      exact hcomp
    simpa using hcomp'.hasFDerivAt.hasLineDerivAt 1
  have hweak : TauCeti.HasWeakLineDerivOn volume ⟨S, hSopen⟩ g g' 1 :=
    hgloc.hasWeakLineDerivOn hline
  have hlineIntegral (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
      (hsupp : tsupport φ ⊆ S) :
      ∫ t in S, g t * deriv φ t ∂volume = -∫ t in S, g' t * φ t ∂volume := by
    let ψ : 𝓓(⟨S, hSopen⟩, ℝ) := ⟨φ, hφ, hc, hsupp⟩
    have hraw := hweak.integral_lineDeriv_smul_eq_neg_integral_smul ψ
    have hset := hraw
    rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul ψ (1 : ℝ),
      ← TauCeti.setIntegral_smul_eq_integral_smul ψ] at hset
    simp only [smul_eq_mul] at hset
    have hφline (t : ℝ) : lineDeriv ℝ φ t (1 : ℝ) = deriv φ t := by
      rw [((hφ.differentiable (by norm_num)).differentiableAt).lineDeriv_eq_fderiv]
      simp
    have hset' : ∫ t in S, lineDeriv ℝ φ t (1 : ℝ) * g t ∂volume =
        -∫ t in S, φ t * g' t ∂volume := by
      exact hset
    calc
      ∫ t in S, g t * deriv φ t ∂volume =
          ∫ t in S, lineDeriv ℝ φ t (1 : ℝ) * g t ∂volume := by
        apply setIntegral_congr_fun hSopen.measurableSet
        intro t ht
        calc
          g t * deriv φ t = g t * lineDeriv ℝ φ t 1 := by rw [hφline t]
          _ = lineDeriv ℝ φ t 1 * g t := mul_comm _ _
      _ = -∫ t in S, φ t * g' t ∂volume := hset'
      _ = -∫ t in S, g' t * φ t ∂volume := by
        congr 1
        apply setIntegral_congr_fun hSopen.measurableSet
        intro t ht
        exact mul_comm _ _
  intro φ hφ hc hsupp
  change (∫ t in {t | x + t • b i ∈ (O : Set E)}, f (x + t • b i) * deriv φ t ∂volume) =
    -∫ t in {t | x + t • b i ∈ (O : Set E)},
      fderiv ℝ f (x + t • b i) (b i) * φ t ∂volume
  exact hlineIntegral φ hφ hc hsupp

/-- The agreement of a.e. partial derivatives with weak derivatives: a locally Lipschitz function on
an open Euclidean domain has a fixed weak Fréchet derivative represented a.e. by its classical
derivative, with the corresponding ambient and basis-slice integration-by-parts identities. -/
theorem aePartialDerivatives {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (O : TopologicalSpace.Opens E)
    (f : E → ℝ)
    (hf : ∀ K, IsCompact K → K ⊆ (O : Set E) → ∃ C : ℝ≥0, LipschitzOnWith C f K) :
    ∃ D : E → E →L[ℝ] ℝ,
      TauCeti.HasWeakFDerivOn volume O f D ∧
      (∀ᵐ x ∂(volume.restrict (O : Set E)), fderiv ℝ f x = D x) ∧
      (∀ v : E, ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ (O : Set E) →
        ∫ x in O, f x * fderiv ℝ φ x v ∂volume = -∫ x in O, D x v * φ x ∂volume) ∧
      (∀ i, (∀ᵐ x ∂(volume.restrict (O : Set E)), fderiv ℝ f x (b i) = D x (b i)) ∧
        (∀ᵐ x ∂(volume.restrict (O : Set E)),
          HasDerivAt (fun s : ℝ => f (x + s • b i)) (D x (b i)) 0) ∧
        (∀ j, ∀ᵐ x ∂(volume.restrict (O : Set E)), ∀ φ : ℝ → ℝ,
          ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ {t | x + t • b j ∈ O} →
          (∫ t in {t | x + t • b j ∈ O}, f (x + t • b j) * deriv φ t ∂volume =
            -∫ t in {t | x + t • b j ∈ O}, D (x + t • b j) (b j) * φ t ∂volume))) ∧
      (∀ v : E, ∀ᵐ x ∂(volume.restrict (O : Set E)),
        HasDerivAt (fun t : ℝ => f (x + t • v)) (D x v) 0) := by
  classical
  let D : E → E →L[ℝ] ℝ := fun x => fderiv ℝ f x
  have hloc : LocallyLipschitzOn (O : Set E) f :=
    locallyLipschitzOn_of_lipschitz_on_compacts O f hf
  have hweak : TauCeti.HasWeakFDerivOn volume O f D := by
    simpa only [D] using hloc.hasWeakFDerivOn_fderiv (μ := volume)
  have hdiff : ∀ᵐ x ∂(volume.restrict (O : Set E)), DifferentiableAt ℝ f x := by
    rw [ae_restrict_iff' O.isOpen.measurableSet]
    filter_upwards [hloc.ae_differentiableAt_of_mem (μ := volume) O.isOpen] with x hx hxO
    exact hx hxO
  have hweakIntegral : ∀ v : E, ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (O : Set E) →
      ∫ x in O, f x * fderiv ℝ φ x v ∂volume = -∫ x in O, D x v * φ x ∂volume := by
    intro v φ hφ hc hsupp
    let ψ : 𝓓(O, ℝ) := ⟨φ, hφ, hc, hsupp⟩
    have hweakLine := TauCeti.hasWeakFDerivOn_iff.mp hweak v
    have hraw := hweakLine.integral_lineDeriv_smul_eq_neg_integral_smul ψ
    have hset := hraw
    rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul ψ v,
      ← TauCeti.setIntegral_smul_eq_integral_smul ψ] at hset
    simp only [smul_eq_mul] at hset
    have hφline (x : E) : lineDeriv ℝ φ x v = fderiv ℝ φ x v :=
      ((hφ.differentiable (by norm_num)).differentiableAt).lineDeriv_eq_fderiv
    calc
      ∫ x in O, f x * fderiv ℝ φ x v ∂volume =
          ∫ x in O, lineDeriv ℝ φ x v * f x ∂volume := by
        apply setIntegral_congr_fun O.isOpen.measurableSet
        intro x hx
        calc
          f x * fderiv ℝ φ x v = f x * lineDeriv ℝ φ x v := by rw [hφline x]
          _ = lineDeriv ℝ φ x v * f x := mul_comm _ _
      _ = -∫ x in O, φ x * D x v ∂volume := hset
      _ = -∫ x in O, D x v * φ x ∂volume := by
        congr 1
        apply setIntegral_congr_fun O.isOpen.measurableSet
        intro x hx
        exact mul_comm _ _
  have hdir : ∀ v : E, ∀ᵐ x ∂(volume.restrict (O : Set E)),
      HasDerivAt (fun t : ℝ => f (x + t • v)) (D x v) 0 := by
    intro v
    filter_upwards [hdiff] with x hx
    change HasLineDerivAt ℝ f (D x v) x v
    simpa only [D] using hx.hasFDerivAt.hasLineDerivAt v
  have hSlices := ae_line_weak_identity b O f hloc
  refine ⟨D, hweak, ?_, hweakIntegral, ?_, hdir⟩
  · filter_upwards [] with x
    rfl
  · intro i
    refine ⟨?_, hdir (b i), hSlices⟩
    filter_upwards [] with x
    rfl

end GKEK.Internal.Assembly

end
