/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs

/-! # Compact-band integrability for the positive cusp flux -/

@[expose] public section

open MeasureTheory Set

namespace GKEK.Internal.Cusp

private noncomputable def cuspPositiveFluxCompactBandCoordinatesHomeomorph {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) :
    Phase d ≃ₜ ℝ × (EuclideanSpace ℝ (Fin (d - 1)) ×
      (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let h₀ := WithLp.homeomorphProd 2 (Pos d) (Pos d)
  let h₁ := (Ψ.toHomeomorph).prodCongr Ψ.linearIsometryEquiv.toHomeomorph
  let h₂ := (WithLp.homeomorphProd 2 ℝ E).prodCongr
    (WithLp.homeomorphProd 2 ℝ E)
  exact h₀.trans (h₁.trans (h₂.trans (Homeomorph.prodAssoc ℝ E (ℝ × E))))

private noncomputable def cuspPositiveFluxCompactBandCoordinates {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) (x : Phase d) :
    ℝ × (EuclideanSpace ℝ (Fin (d - 1)) ×
      (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
  let q := WithLp.ofLp (Ψ x.q)
  let p := WithLp.ofLp (Ψ.linearIsometryEquiv x.p)
  (q.1, (q.2, (p.1, p.2)))

private theorem cuspPositiveFluxCompactBandCoordinates_homeomorph_apply {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) (x : Phase d) :
    cuspPositiveFluxCompactBandCoordinatesHomeomorph Ψ x =
      cuspPositiveFluxCompactBandCoordinates Ψ x := rfl

private theorem cuspPositiveFluxCompactBandChartCoordinates {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (s : ℝ) (y : EuclideanSpace ℝ (Fin (d - 1)))
    (p₁ : ℝ) (p' : EuclideanSpace ℝ (Fin (d - 1))) :
    cuspPositiveFluxCompactBandCoordinates Ψ (cuspChartPhase Ψ s y p₁ p') =
      (s, (y, (p₁, p'))) := by
  simp [cuspPositiveFluxCompactBandCoordinates, cuspChartPhase, Phase.mk, Phase.q, Phase.p]

/-- A step in the proof of equation (sh:eq:positive-flux): a locally integrable function times a
continuous function is integrable on the positive cusp region when their product is supported in a
compact longitudinal-transverse band. -/
theorem cuspPositiveFluxCompactBandIntegrability {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) (ζ : ℝ) (I : Set ℝ)
    (hI : IsCompact I) (hIζ : I ⊆ Ioi ζ)
    (K : Set (EuclideanSpace ℝ (Fin (d - 1)) × ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (hK : IsCompact K) (f g : Phase d → ℝ)
    (hf : LocallyIntegrableOn f {x | ζ < (WithLp.ofLp (Ψ x.q)).1} volume)
    (hg : ContinuousOn g {x | ζ < (WithLp.ofLp (Ψ x.q)).1})
    (hfzero : ∀ x, (WithLp.ofLp (Ψ x.q)).1 ∈ I →
      ((WithLp.ofLp (Ψ x.q)).2,
        (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1,
        (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).2) ∉ K → f x = 0)
    (hgzero : ∀ x, (WithLp.ofLp (Ψ x.q)).1 ∉ I → g x = 0) :
    IntegrableOn (fun x => f x * g x) {x | ζ < (WithLp.ofLp (Ψ x.q)).1} volume := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let D : Set (Phase d) := {x | ζ < (WithLp.ofLp (Ψ x.q)).1}
  let chartMap : ℝ × (E × ℝ × E) → Phase d := fun z =>
    cuspChartPhase Ψ z.1 z.2.1 z.2.2.1 z.2.2.2
  let C : Set (Phase d) := chartMap '' (I ×ˢ K)
  have hchartMap : Continuous chartMap := by
    let H := cuspPositiveFluxCompactBandCoordinatesHomeomorph Ψ
    have heq : chartMap = H.symm := by
      funext z
      apply H.injective
      rw [cuspPositiveFluxCompactBandCoordinates_homeomorph_apply,
        H.apply_symm_apply]
      simpa [chartMap] using cuspPositiveFluxCompactBandChartCoordinates Ψ
        z.1 z.2.1 z.2.2.1 z.2.2.2
    rw [heq]
    exact H.symm.continuous
  have hCcompact : IsCompact C := by
    exact (hI.prod hK).image hchartMap
  have hCsubset : C ⊆ D := by
    rintro x ⟨z, hz, rfl⟩
    change ζ < (cuspPositiveFluxCompactBandCoordinates Ψ
      (cuspChartPhase Ψ z.1 z.2.1 z.2.2.1 z.2.2.2)).1
    rw [cuspPositiveFluxCompactBandChartCoordinates]
    exact hIζ hz.1
  have hfgC : IntegrableOn (fun x => f x * g x) C volume := by
    have hfC : IntegrableOn f C volume := hf.integrableOn_compact_subset hCsubset hCcompact
    have hgC : ContinuousOn g C := hg.mono hCsubset
    exact hfC.mul_continuousOn hgC hCcompact
  have hsupport : Function.support (fun x => f x * g x) ⊆ C := by
    intro x hx
    change f x * g x ≠ 0 at hx
    let q := WithLp.ofLp (Ψ x.q)
    let p := WithLp.ofLp (Ψ.linearIsometryEquiv x.p)
    have hqI : q.1 ∈ I := by
      by_contra hqI
      have hgx : g x = 0 := hgzero x (by simpa [q] using hqI)
      exact hx (by simp [hgx])
    have hq'K : (q.2, p.1, p.2) ∈ K := by
      by_contra hq'K
      have hfx : f x = 0 := hfzero x (by simpa [q] using hqI)
        (by simpa [q, p] using hq'K)
      exact hx (by simp [hfx])
    have hxchart : x = cuspChartPhase Ψ q.1 q.2 p.1 p.2 := by
      apply (cuspPositiveFluxCompactBandCoordinatesHomeomorph Ψ).injective
      change cuspPositiveFluxCompactBandCoordinates Ψ x =
        cuspPositiveFluxCompactBandCoordinates Ψ (cuspChartPhase Ψ q.1 q.2 p.1 p.2)
      simp [cuspPositiveFluxCompactBandCoordinates, cuspChartPhase, q, p,
        Phase.q, Phase.p, Phase.mk, Ψ.apply_symm_apply,
        Ψ.linearIsometryEquiv.apply_symm_apply]
    change ∃ z ∈ I ×ˢ K, chartMap z = x
    refine ⟨(q.1, (q.2, p.1, p.2)), ⟨hqI, hq'K⟩, ?_⟩
    simpa [chartMap, q, p] using hxchart.symm
  have hfg : Integrable (fun x => f x * g x) volume :=
    (integrableOn_iff_integrable_of_support_subset hsupport).mp hfgC
  exact hfg.integrableOn

end GKEK.Internal.Cusp
