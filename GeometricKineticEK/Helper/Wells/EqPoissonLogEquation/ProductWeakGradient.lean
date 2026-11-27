/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.MomentumSobolev
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-! # Product coordinates for the weak momentum gradient -/

@[expose] public noncomputable section

open MeasureTheory Set Topology
open scoped ContDiff ENNReal

set_option linter.style.haveILetI false

namespace GKEK.Internal.Wells

private def poissonProductLinearEquiv {d : ℕ} :
    (GKEK.Pos d × GKEK.Pos d) ≃L[ℝ] GKEK.Phase d :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm

private def poissonProductHomeomorph {d : ℕ} :
    GKEK.Pos d × GKEK.Pos d ≃ₜ GKEK.Phase d :=
  (poissonProductLinearEquiv (d := d)).toHomeomorph

private theorem poissonProductMap_measurePreserving (d : ℕ) :
    MeasurePreserving (poissonProductLinearEquiv (d := d)) volume volume := by
  exact WithLp.volume_preserving_toLp (GKEK.Pos d) (GKEK.Pos d)

private theorem poissonProductMap_memLpOn_compact {d : ℕ} {β : Type*}
    [NormedAddCommGroup β] [NormedSpace ℝ β] [MeasurableSpace β] [BorelSpace β]
    (D : Set (GKEK.Phase d))
    (f : GKEK.Phase d → β) (hf : GKEK.LocallyMemLpOn volume D f)
    (K : Set (GKEK.Pos d × GKEK.Pos d)) (hK : IsCompact K)
    (hKD : K ⊆ (poissonProductLinearEquiv (d := d)) ⁻¹' D) :
    MemLp (fun z => f (poissonProductLinearEquiv z)) 2 (volume.restrict K) := by
  let e := poissonProductLinearEquiv (d := d)
  let E := e '' K
  have hEcompact : IsCompact E := hK.image e.continuous
  have hED : E ⊆ D := by
    rintro x ⟨z, hz, rfl⟩
    exact hKD hz
  have hLp : MemLp f 2 (volume.restrict E) := hf E hEcompact hED
  have hmp : MeasurePreserving e (volume.restrict K) (volume.restrict E) := by
    simpa [E] using (poissonProductMap_measurePreserving d).restrict_image_emb
      e.toHomeomorph.measurableEmbedding K
  exact hLp.comp_measurePreserving hmp

private theorem poissonProductMap_locallyIntegrableOn {d : ℕ} {β : Type*}
    [NormedAddCommGroup β] [NormedSpace ℝ β] [MeasurableSpace β] [BorelSpace β]
    (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (f : GKEK.Phase d → β) (hf : GKEK.LocallyMemLpOn volume D f) :
    LocallyIntegrableOn (fun z => f (poissonProductLinearEquiv z))
      ((poissonProductLinearEquiv (d := d)) ⁻¹' D) volume := by
  let e := poissonProductLinearEquiv (d := d)
  have hΩ : IsOpen (e ⁻¹' D) := hD.preimage e.continuous
  rw [locallyIntegrableOn_iff hΩ.isLocallyClosed]
  intro K hKΩ hK
  have hLp : MemLp (fun z => f (e z)) 2 (volume.restrict K) :=
    poissonProductMap_memLpOn_compact D f hf K hK hKΩ
  have hKfinite : volume K < (∞ : ℝ≥0∞) := hK.measure_lt_top
  letI instPoissonProductWeakGradientFiniteCompactRestrict :
      IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hKfinite⟩
  exact hLp.integrable (by norm_num)

private theorem phaseMomentumPartial_pullback {d : ℕ}
    (φ : GKEK.Pos d × GKEK.Pos d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (z : GKEK.Pos d × GKEK.Pos d) (i : Fin d) :
    GKEK.phaseMomentumPartial (φ ∘ (poissonProductLinearEquiv (d := d)).symm) i
        (poissonProductLinearEquiv z) =
      lineDeriv ℝ φ z (0, EuclideanSpace.single i 1) := by
  let e := poissonProductLinearEquiv (d := d)
  have hq : (e z).q = z.1 := rfl
  have hp : (e z).p = z.2 := rfl
  have hfun :
      (fun p : GKEK.Pos d => φ (e.symm (GKEK.Phase.mk z.1 p))) =
        fun p => φ (z.1, p) := by
    funext p
    simp [e, poissonProductLinearEquiv, GKEK.Phase.mk]
  change fderiv ℝ (fun p : GKEK.Pos d =>
      φ (e.symm (GKEK.Phase.mk (e z).q p)))
      (e z).p (EuclideanSpace.single i 1) = _
  rw [hq, hp, hfun]
  have hcomp : HasFDerivAt (fun p : GKEK.Pos d => φ (z.1, p))
      ((fderiv ℝ φ z).comp (ContinuousLinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))) z.2 := by
    have hφ' : HasFDerivAt φ (fderiv ℝ φ z) z :=
      (hφ.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt
    exact hφ'.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)
  have hline : lineDeriv ℝ φ z (0, EuclideanSpace.single i 1) =
      fderiv ℝ φ z (0, EuclideanSpace.single i 1) :=
    DifferentiableAt.lineDeriv_eq_fderiv
      (hφ.contDiffAt.differentiableAt (by norm_num))
  calc
    fderiv ℝ (fun p : GKEK.Pos d => φ (z.1, p)) z.2 (EuclideanSpace.single i 1) =
        ((fderiv ℝ φ z).comp (ContinuousLinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d)))
          (EuclideanSpace.single i 1) := by rw [hcomp.fderiv]
    _ = fderiv ℝ φ z (0, EuclideanSpace.single i 1) := by rfl
    _ = lineDeriv ℝ φ z (0, EuclideanSpace.single i 1) := hline.symm

/-- **A step in the proof of equation (eq:poisson-log-equation)**: the phase-space weak
momentum-gradient identity is equivalent to the coordinate weak directional derivative in the
product representation. -/
theorem poisson_momentum_gradient_prod_iff {d : ℕ}
    (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (u : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d)
    (hu : GKEK.LocallyMemLpOn volume D u)
    (hG : GKEK.LocallyMemLpOn volume D G) :
    let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm
    let Ω : TopologicalSpace.Opens (GKEK.Pos d × GKEK.Pos d) :=
      ⟨e ⁻¹' D, hD.preimage e.continuous⟩
    (∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ D → ∀ i : Fin d,
      ∫ x in D, u x * GKEK.phaseMomentumPartial φ i x ∂volume =
        -∫ x in D, G x i * φ x ∂volume) ↔
      ∀ i : Fin d, TauCeti.HasWeakLineDerivOn volume Ω
        (fun z => u (e z)) (fun z => G (e z) i) (0, EuclideanSpace.single i 1) := by
  dsimp only
  let e := poissonProductLinearEquiv (d := d)
  let eH := poissonProductHomeomorph (d := d)
  let Ω : TopologicalSpace.Opens (GKEK.Pos d × GKEK.Pos d) :=
    ⟨e ⁻¹' D, hD.preimage e.continuous⟩
  have hmp : MeasurePreserving e volume volume := by
    exact WithLp.volume_preserving_toLp (GKEK.Pos d) (GKEK.Pos d)
  have huProd : LocallyIntegrableOn (fun z => u (e z)) (e ⁻¹' D) volume :=
    poissonProductMap_locallyIntegrableOn D hD u hu
  have hGProd : GKEK.LocallyMemLpOn volume (e ⁻¹' D) (fun z => G (e z)) := by
    intro K hK hKΩ
    exact poissonProductMap_memLpOn_compact D G hG K hK hKΩ
  have hGCoordLoc (i : Fin d) :
      LocallyIntegrableOn (fun z => G (e z) i) (e ⁻¹' D) volume := by
    change LocallyIntegrableOn (fun z => G (e z) i) (↑Ω) volume
    rw [locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]
    intro K hKΩ hK
    have hLp : MemLp (fun z => G (e z)) 2 (volume.restrict K) := hGProd K hK hKΩ
    have hLpCoord : MemLp (fun z => G (e z) i) 2 (volume.restrict K) := by
      change MemLp (fun z => EuclideanSpace.proj (𝕜 := ℝ) i (G (e z))) 2 _
      exact hLp.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
    have hKfinite : volume K < (∞ : ℝ≥0∞) := hK.measure_lt_top
    letI instPoissonProductWeakGradientCoordinateFiniteCompactRestrict :
        IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hKfinite⟩
    exact hLpCoord.integrable (by norm_num)
  have hphaseToProd :
      (∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ D → ∀ i : Fin d,
        ∫ x in D, u x * GKEK.phaseMomentumPartial φ i x ∂volume =
          -∫ x in D, G x i * φ x ∂volume) →
      ∀ i : Fin d, TauCeti.HasWeakLineDerivOn volume Ω
        (fun z => u (e z)) (fun z => G (e z) i) (0, EuclideanSpace.single i 1) := by
    intro hphase i
    apply (TauCeti.hasWeakLineDerivOn_iff huProd (hGCoordLoc i)).2
    intro φ hφ hφcompact hφΩ
    let ψ : GKEK.Phase d → ℝ := φ ∘ e.symm
    have hψ : GKEK.IsPhaseTest ψ := by
      constructor
      · exact hφ.comp e.symm.contDiff
      · exact hφcompact.comp_homeomorph eH.symm
    have hψD : tsupport ψ ⊆ D := by
      intro x hx
      have hx' : e.symm x ∈ tsupport φ := by
        change x ∈ tsupport (φ ∘ eH.symm) at hx
        rw [tsupport_comp_eq_preimage φ eH.symm] at hx
        exact hx
      have hxΩ : e.symm x ∈ (Ω : Set (GKEK.Pos d × GKEK.Pos d)) := hφΩ hx'
      have hxD : e (e.symm x) ∈ D := by simpa [Ω] using hxΩ
      simpa using hxD
    have hweak := hphase ψ hψ hψD i
    have hleft := hmp.setIntegral_preimage_emb
      eH.measurableEmbedding (fun x => u x * GKEK.phaseMomentumPartial ψ i x) D
    have hright := hmp.setIntegral_preimage_emb
      eH.measurableEmbedding (fun x => G x i * ψ x) D
    have hderiv : ∀ z, GKEK.phaseMomentumPartial ψ i (e z) =
        lineDeriv ℝ φ z (0, EuclideanSpace.single i 1) := by
      intro z
      exact phaseMomentumPartial_pullback φ hφ z i
    have hset :
        ∫ z in e ⁻¹' D, lineDeriv ℝ φ z (0, EuclideanSpace.single i 1) * u (e z) ∂volume =
          -∫ z in e ⁻¹' D, G (e z) i * φ z ∂volume := by
      calc
        _ = ∫ z in e ⁻¹' D, u (e z) * GKEK.phaseMomentumPartial ψ i (e z) ∂volume := by
          congr 1
          funext z
          rw [hderiv z]
          ring
        _ = ∫ x in D, u x * GKEK.phaseMomentumPartial ψ i x ∂volume := hleft
        _ = -∫ x in D, G x i * ψ x ∂volume := hweak
        _ = -∫ z in e ⁻¹' D, G (e z) i * φ z ∂volume := by
          rw [← hright]
          simp [ψ, e]
    let φΩ : TestFunction Ω ℝ ⊤ := ⟨φ, hφ, hφcompact, hφΩ⟩
    calc
      ∫ z, lineDeriv ℝ φ z (0, EuclideanSpace.single i 1) • u (e z) ∂volume =
          ∫ z in e ⁻¹' D, lineDeriv ℝ φ z (0, EuclideanSpace.single i 1) * u (e z) ∂volume := by
        simpa [Ω, φΩ, smul_eq_mul] using
          (TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
            (w := fun z => u (e z)) φΩ (0, EuclideanSpace.single i 1)).symm
      _ = -∫ z in e ⁻¹' D, φ z * G (e z) i ∂volume := by
        simpa [mul_comm] using hset
      _ = -∫ z, φ z • G (e z) i ∂volume := by
        simpa [Ω, φΩ, smul_eq_mul] using congrArg Neg.neg
          (TauCeti.setIntegral_smul_eq_integral_smul (w := fun z => G (e z) i) φΩ)
  constructor
  · exact hphaseToProd
  · intro hline φ hφ hφD i
    obtain ⟨hφsmooth, hφcompact⟩ := hφ
    let φprod : GKEK.Pos d × GKEK.Pos d → ℝ := φ ∘ e
    have hφprod : ContDiff ℝ ∞ φprod := hφsmooth.comp e.contDiff
    have hφprodcompact : HasCompactSupport φprod := hφcompact.comp_homeomorph eH
    have hφprodΩ : tsupport φprod ⊆ (Ω : Set (GKEK.Pos d × GKEK.Pos d)) := by
      intro z hz
      have hz' : e z ∈ tsupport φ := by
        change z ∈ tsupport (φ ∘ eH) at hz
        rw [tsupport_comp_eq_preimage φ eH] at hz
        exact hz
      have hzD := hφD hz'
      simpa [Ω] using hzD
    let φΩ : TestFunction Ω ℝ ⊤ := ⟨φprod, hφprod, hφprodcompact, hφprodΩ⟩
    have hlineTest := (hline i).integral_lineDeriv_smul_eq_neg_integral_smul φΩ
    have hlineSet :
        ∫ z in e ⁻¹' D, lineDeriv ℝ φprod z (0, EuclideanSpace.single i 1) * u (e z) ∂volume =
          -∫ z in e ⁻¹' D, φprod z * G (e z) i ∂volume := by
      have h1 := TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
        (μ := volume)
        (w := fun z => u (e z)) φΩ
        (0, EuclideanSpace.single i 1)
      have h2 := TauCeti.setIntegral_smul_eq_integral_smul
        (μ := volume)
        (w := fun z => G (e z) i) φΩ
      have h1' :
          ∫ z in e ⁻¹' D, lineDeriv ℝ φprod z (0, EuclideanSpace.single i 1) * u (e z) ∂volume =
            ∫ z, lineDeriv ℝ (φΩ : (GKEK.Pos d × GKEK.Pos d) → ℝ) z
              (0, EuclideanSpace.single i 1) • u (e z) ∂volume := by
        simpa [Ω, φΩ, smul_eq_mul] using h1
      have h2' :
          ∫ z in e ⁻¹' D, φprod z * G (e z) i ∂volume =
            ∫ z, (φΩ : (GKEK.Pos d × GKEK.Pos d) → ℝ) z • G (e z) i ∂volume := by
        simpa [Ω, φΩ, smul_eq_mul] using h2
      calc
        _ = ∫ z, lineDeriv ℝ (φΩ : (GKEK.Pos d × GKEK.Pos d) → ℝ) z
              (0, EuclideanSpace.single i 1) • u (e z) ∂volume := h1'
        _ = -∫ z, (φΩ : (GKEK.Pos d × GKEK.Pos d) → ℝ) z • G (e z) i ∂volume := by
          change (∫ z, lineDeriv ℝ φprod z (0, EuclideanSpace.single i 1) * u (e z)
              ∂volume) = -∫ z, φprod z * G (e z) i ∂volume at hlineTest
          exact hlineTest
        _ = _ := by exact (congrArg Neg.neg h2'.symm)
    have hleft := hmp.setIntegral_preimage_emb
      eH.measurableEmbedding (fun x => u x * GKEK.phaseMomentumPartial φ i x) D
    have hright := hmp.setIntegral_preimage_emb
      eH.measurableEmbedding (fun x => G x i * φ x) D
    have hderiv : ∀ z, lineDeriv ℝ φprod z (0, EuclideanSpace.single i 1) =
        GKEK.phaseMomentumPartial φ i (e z) := by
      intro z
      have h := phaseMomentumPartial_pullback φprod hφprod z i
      simpa [φprod, e, Function.comp_def] using h.symm
    have hlineSet' :
        ∫ z in e ⁻¹' D, u (e z) * GKEK.phaseMomentumPartial φ i (e z) ∂volume =
          -∫ z in e ⁻¹' D, G (e z) i * φ (e z) ∂volume := by
      simpa [hderiv, φprod, mul_comm] using hlineSet
    calc
      ∫ x in D, u x * GKEK.phaseMomentumPartial φ i x ∂volume =
          ∫ z in e ⁻¹' D, u (e z) * GKEK.phaseMomentumPartial φ i (e z) ∂volume := hleft.symm
      _ = -∫ z in e ⁻¹' D, G (e z) i * φ (e z) ∂volume := hlineSet'
      _ = -∫ x in D, G x i * φ x ∂volume := by
        exact congrArg Neg.neg hright

end GKEK.Internal.Wells

end
