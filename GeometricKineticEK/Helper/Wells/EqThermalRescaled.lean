/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqThermalNorm
public import GeometricKineticEK.Helper.Wells.ItemThermalProjection
public import GeometricKineticEK.Helper.Wells.EqThermalRescaled.FluxPairing
public import GeometricKineticEK.Helper.Wells.EqThermalRescaled.StationarySlices
public import TauCeti.Analysis.Calculus.Gradient

/-!
# Thermal rescaling of local weak equations
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff

namespace GKEK.Internal.Wells

private theorem thermalRescaled_gradientBound {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU : LocallyLipschitz U) (K : Set (GKEK.Pos d)) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖gradient U x‖ ≤ C := by
  classical
  have hcover : ∀ i : K, ∃ c : ℝ≥0, ∃ V : Set (GKEK.Pos d), IsOpen V ∧
      i.1 ∈ V ∧ LipschitzOnWith c U V := by
    intro i
    obtain ⟨c, t, ht, hLip⟩ := hU i.1
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ht
    exact ⟨c, Metric.ball i.1 r, Metric.isOpen_ball, Metric.mem_ball_self hr,
      hLip.mono hball⟩
  choose c V hVopen hxV hLip using hcover
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hVopen (by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
  let C : ℝ := ∑ i ∈ s, (c i).val
  refine ⟨C, ?_, ?_⟩
  · exact Finset.sum_nonneg fun i _ => (c i).2
  · intro x hx
    have hxcover : x ∈ ⋃ y ∈ s, V y := hs hx
    simp only [mem_iUnion, mem_iUnion] at hxcover
    obtain ⟨y, hy, hxy⟩ := hxcover
    have hgrad : ‖gradient U x‖ ≤ (c y : ℝ) := by
      rw [TauCeti.norm_gradient_eq_norm_fderiv]
      exact norm_fderiv_le_of_lipschitzOn ℝ ((hVopen y).mem_nhds hxy) (hLip y)
    have hle : (c y : ℝ) ≤ C := by
      dsimp [C]
      exact Finset.single_le_sum (fun z hz => (c z).2) hy
    exact hgrad.trans hle

private theorem thermalRescaled_phaseMomentumNormBound {d : ℕ}
    (x : GKEK.Phase d) : ‖x.p‖ ≤ ‖x‖ := by
  have hsq : ‖x‖ ^ 2 = ‖x.q‖ ^ 2 + ‖x.p‖ ^ 2 := by
    simpa [GKEK.Phase.q, GKEK.Phase.p] using WithLp.prod_norm_sq_eq_of_L2 x
  have hq : 0 ≤ ‖x.q‖ := norm_nonneg _
  have hp : 0 ≤ ‖x.p‖ := norm_nonneg _
  have hx : 0 ≤ ‖x‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖x‖ - ‖x.p‖)]

private theorem thermalRescaled_phaseMomentumBound {d : ℕ}
    (K : Set (GKEK.Phase d)) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖x.p‖ ≤ C := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.1 (hK.isBounded.insert (0 : GKEK.Phase d))
  refine ⟨C, ?_, ?_⟩
  · have h := hC (x := (0 : GKEK.Phase d)) (by simp) (y := 0) (by simp)
    simpa using h
  · intro x hx
    have hdist := hC (x := x) (Or.inr hx) (y := 0) (by simp)
    have hnorm : ‖x‖ ≤ C := by simpa using hdist
    exact (thermalRescaled_phaseMomentumNormBound x).trans hnorm

private theorem thermalRescaled_phaseMap_le {d : ℕ}
    (x₀ : GKEK.Phase d) (σ ε ℓ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε) (hε_le : ε ≤ 1) (hℓ : 0 < ℓ)
    (Q : Set (ℝ × GKEK.Phase d)) (hQ_open : IsOpen Q)
    (hQ_bounded : Bornology.IsBounded Q)
    (hQ_time : volume (Prod.fst '' Q) ≤ ENNReal.ofReal ℓ)
    (Ephase : Set (GKEK.Phase d))
    (hprojection : ∀ z ∈ Q,
      (GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le z).2 ∈ Ephase) :
    let F : ℝ × GKEK.Phase d → GKEK.Phase d := fun z =>
      (GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le z).2
    Measure.map F (volume.restrict Q) ≤
      ENNReal.ofReal (ℓ / ε ^ (3 * d)) • (volume.restrict Ephase) := by
  classical
  let F : ℝ × GKEK.Phase d → GKEK.Phase d := fun z =>
    (GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le z).2
  have hF : Measurable F := by
    have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
      change Continuous (fun z : ℝ × GKEK.Phase d =>
        (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d) z.2).1)
      fun_prop
    have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
      change Continuous (fun z : ℝ × GKEK.Phase d =>
        (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d) z.2).2)
      fun_prop
    have hc : Continuous F := by
      change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.toLp 2
        (x₀.q + (σ * ε * z.1) • x₀.p + (σ * ε ^ 2) • z.2.q,
          x₀.p + ε • z.2.p))
      fun_prop
    exact hc.measurable
  rw [Measure.le_iff]
  intro s hs
  let φ : GKEK.Phase d → ℝ≥0∞ := s.indicator 1
  have hφ : AEMeasurable φ (volume.restrict Ephase) :=
    (measurable_const.indicator hs).aemeasurable
  have hthermal := thermal_norm x₀ σ ε ℓ hσ hε hε_le hℓ Q hQ_open
    hQ_bounded hQ_time Ephase hprojection φ hφ
  have hleft : ∫⁻ z, φ (F z) ∂(volume.restrict Q) =
      Measure.map F (volume.restrict Q) s := by
    change ∫⁻ z, (F ⁻¹' s).indicator 1 z ∂(volume.restrict Q) = _
    rw [lintegral_indicator_one (hs.preimage hF), Measure.map_apply hF hs]
  have hright : ∫⁻ x, φ x ∂(volume.restrict Ephase) =
      (volume.restrict Ephase) s := by
    change ∫⁻ x, s.indicator 1 x ∂(volume.restrict Ephase) = _
    exact lintegral_indicator_one hs
  rw [hleft, hright] at hthermal
  simpa [F, smul_apply, smul_eq_mul] using hthermal

private theorem thermalRescaled_memLp_phase {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : GKEK.Phase d) (σ ε ℓ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε) (hε_le : ε ≤ 1) (hℓ : 0 < ℓ)
    (Q : Set (ℝ × GKEK.Phase d)) (hQ_open : IsOpen Q)
    (hQ_bounded : Bornology.IsBounded Q)
    (hQ_time : volume (Prod.fst '' Q) ≤ ENNReal.ofReal ℓ)
    (Ephase : Set (GKEK.Phase d))
    (hprojection : ∀ z ∈ Q,
      (GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le z).2 ∈ Ephase)
    (p : ℝ≥0∞)
    (f : GKEK.Phase d → E)
    (hf : MemLp f p (volume.restrict Ephase)) :
    MemLp (fun z => f (GKEK.Internal.Wells.thermalRescaling
      x₀ σ ε hσ hε hε_le z).2) p (volume.restrict Q) := by
  classical
  let F : ℝ × GKEK.Phase d → GKEK.Phase d := fun z =>
    (GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le z).2
  have hF : Measurable F := by
    have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
      change Continuous (fun z : ℝ × GKEK.Phase d =>
        (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d) z.2).1)
      fun_prop
    have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
      change Continuous (fun z : ℝ × GKEK.Phase d =>
        (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d) z.2).2)
      fun_prop
    have hc : Continuous F := by
      change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.toLp 2
        (x₀.q + (σ * ε * z.1) • x₀.p + (σ * ε ^ 2) • z.2.q,
          x₀.p + ε • z.2.p))
      fun_prop
    exact hc.measurable
  let μQ : Measure (ℝ × GKEK.Phase d) := volume.restrict Q
  let μE : Measure (GKEK.Phase d) := volume.restrict Ephase
  have hmap : Measure.map F μQ ≤
      ENNReal.ofReal (ℓ / ε ^ (3 * d)) • μE := by
    simpa [F, μQ, μE] using
      thermalRescaled_phaseMap_le x₀ σ ε ℓ hσ hε hε_le hℓ Q hQ_open
        hQ_bounded hQ_time Ephase hprojection
  have hsmul : MemLp f p
      (ENNReal.ofReal (ℓ / ε ^ (3 * d)) • μE) := by
    apply hf.smul_measure
    exact ENNReal.ofReal_ne_top
  have hmapMemLp : MemLp f p (Measure.map F μQ) :=
    hsmul.mono_measure hmap
  exact hmapMemLp.comp_of_map hF.aemeasurable

private theorem thermalRescaled_locallyBoundedPullback {d : ℕ}
    (x₀ : GKEK.Phase d) (σ ε ℓ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε) (hε_le : ε ≤ 1) (hℓ : 0 < ℓ)
    (Q : Set (ℝ × GKEK.Phase d)) (hQ_open : IsOpen Q)
    (hQ_bounded : Bornology.IsBounded Q)
    (hQ_time : volume (Prod.fst '' Q) ≤ ENNReal.ofReal ℓ)
    (Ephase : Set (GKEK.Phase d)) (hEcompact : IsCompact Ephase)
    (hprojection : ∀ z ∈ Q,
      (GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le z).2 ∈ Ephase)
    (D : Set (GKEK.Phase d)) (hED : Ephase ⊆ D)
    (g : GKEK.Phase d → ℝ)
    (hg : GKEK.LocallyEssentiallyBoundedOn volume D g) :
    MemLp (fun z => ε * g (GKEK.Internal.Wells.thermalRescaling
      x₀ σ ε hσ hε hε_le z).2) (⊤ : ℝ≥0∞) (volume.restrict Q) := by
  have hgE : MemLp g (⊤ : ℝ≥0∞) (volume.restrict Ephase) :=
    hg Ephase hEcompact hED
  have hgQ := thermalRescaled_memLp_phase x₀ σ ε ℓ hσ hε hε_le hℓ Q
    hQ_open hQ_bounded hQ_time Ephase hprojection (⊤ : ℝ≥0∞) g hgE
  have hscaled := hgQ.const_smul ε
  convert hscaled using 1

private noncomputable def thermalRescaled_affinePosHomeomorph {d : ℕ} (a : ℝ) (ha : a ≠ 0)
    (b : GKEK.Pos d) : GKEK.Pos d ≃ₜ GKEK.Pos d :=
  Homeomorph.mk
    { toFun := fun x => b + a • x
      invFun := fun x => a⁻¹ • (x - b)
      left_inv := by
        intro x
        simp [smul_smul, ha]
      right_inv := by
        intro x
        simp [smul_smul, ha] }

private noncomputable def thermalRescaled_affinePosScale (d : ℕ) (a : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal |(a ^ d)⁻¹|

private theorem thermalRescaled_affinePos_map {d : ℕ} (a : ℝ) (ha : a ≠ 0)
    (b : GKEK.Pos d) :
    Measure.map (thermalRescaled_affinePosHomeomorph a ha b) volume =
      thermalRescaled_affinePosScale d a • (volume : Measure (GKEK.Pos d)) := by
  have hscale : Measure.map (fun x : GKEK.Pos d => a • x) volume =
      thermalRescaled_affinePosScale d a • (volume : Measure (GKEK.Pos d)) := by
    rw [Measure.map_addHaar_smul (μ := volume) ha]
    congr 1
    simp [thermalRescaled_affinePosScale, GKEK.Pos]
  change Measure.map (fun x : GKEK.Pos d => b + a • x) volume = _
  calc
    Measure.map (fun x : GKEK.Pos d => b + a • x) volume =
        Measure.map (fun x : GKEK.Pos d => b + x)
          (Measure.map (fun x : GKEK.Pos d => a • x) volume) := by
            rw [show (fun x : GKEK.Pos d => b + a • x) =
              (fun x => b + x) ∘ (fun x : GKEK.Pos d => a • x) by rfl]
            rw [Measure.map_map (by fun_prop) (by fun_prop)]
    _ = Measure.map (fun x : GKEK.Pos d => b + x)
          (thermalRescaled_affinePosScale d a • (volume : Measure (GKEK.Pos d))) := by
            rw [hscale]
    _ = thermalRescaled_affinePosScale d a • (volume : Measure (GKEK.Pos d)) := by
          rw [Measure.map_smul _ (by fun_prop),
            (measurePreserving_add_left volume b).map_eq]

private noncomputable def thermalRescaled_phaseHomeomorph {d : ℕ} (x₀ : GKEK.Phase d)
    (σ ε : ℝ) (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε) (τ : ℝ) :
    GKEK.Phase d ≃ₜ GKEK.Phase d := by
  let aq : ℝ := σ * ε ^ 2
  have haq : aq ≠ 0 := by
    dsimp [aq]
    rcases hσ with hσ | hσ <;> simp [hσ, hε.ne']
  let e := WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)
  exact (e.trans
    ((Homeomorph.prodCongr
      (thermalRescaled_affinePosHomeomorph aq haq (x₀.q + (σ * ε * τ) • x₀.p))
      (thermalRescaled_affinePosHomeomorph ε hε.ne' x₀.p)).trans e.symm))

private theorem thermalRescaled_phase_map {d : ℕ} (x₀ : GKEK.Phase d)
    (σ ε : ℝ) (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε) (τ : ℝ) :
    Measure.map (thermalRescaled_phaseHomeomorph x₀ σ ε hσ hε τ) volume =
      (thermalRescaled_affinePosScale d (σ * ε ^ 2) *
        thermalRescaled_affinePosScale d ε) • (volume : Measure (GKEK.Phase d)) := by
  let aq : ℝ := σ * ε ^ 2
  have haq : aq ≠ 0 := by
    dsimp [aq]
    rcases hσ with hσ | hσ <;> simp [hσ, hε.ne']
  let e := WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)
  let fq := thermalRescaled_affinePosHomeomorph aq haq (x₀.q + (σ * ε * τ) • x₀.p)
  let fp := thermalRescaled_affinePosHomeomorph ε hε.ne' x₀.p
  have hq := thermalRescaled_affinePos_map aq haq (x₀.q + (σ * ε * τ) • x₀.p)
  have hp := thermalRescaled_affinePos_map ε hε.ne' x₀.p
  have he : Measure.map e volume =
      (volume.prod volume : Measure (GKEK.Pos d × GKEK.Pos d)) := by
    change Measure.map (WithLp.ofLp) volume = _
    simpa only [Measure.volume_eq_prod] using
      (WithLp.volume_preserving_ofLp (GKEK.Pos d) (GKEK.Pos d)).map_eq
  have hesym : Measure.map e.symm
      (volume.prod volume : Measure (GKEK.Pos d × GKEK.Pos d)) =
        (volume : Measure (GKEK.Phase d)) := by
    change Measure.map (WithLp.toLp 2) (volume.prod volume) = _
    simpa only [Measure.volume_eq_prod] using
      (WithLp.volume_preserving_toLp (GKEK.Pos d) (GKEK.Pos d)).map_eq
  calc
    Measure.map (thermalRescaled_phaseHomeomorph x₀ σ ε hσ hε τ) volume =
        Measure.map e.symm
          (Measure.map (Homeomorph.prodCongr fq fp) (Measure.map e volume)) := by
            change Measure.map (e.symm ∘ (Homeomorph.prodCongr fq fp) ∘ e) volume = _
            rw [← Measure.map_map (by fun_prop) (by fun_prop)]
            rw [← Measure.map_map (by fun_prop) (by fun_prop)]
    _ = Measure.map e.symm
          (Measure.map (Homeomorph.prodCongr fq fp) (volume.prod volume)) := by rw [he]
    _ = Measure.map e.symm
          ((Measure.map fq volume).prod (Measure.map fp volume)) := by
            congr 1
            change Measure.map (Prod.map fq fp) (volume.prod volume) = _
            rw [← Measure.map_prod_map volume volume (by fun_prop) (by fun_prop)]
    _ = Measure.map e.symm
          ((thermalRescaled_affinePosScale d aq • (volume : Measure (GKEK.Pos d))).prod
            (thermalRescaled_affinePosScale d ε • (volume : Measure (GKEK.Pos d)))) := by
            rw [hq, hp]
    _ = Measure.map e.symm
          ((thermalRescaled_affinePosScale d aq * thermalRescaled_affinePosScale d ε) •
            (volume.prod volume)) := by
            rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
    _ = (thermalRescaled_affinePosScale d aq * thermalRescaled_affinePosScale d ε) •
          (volume : Measure (GKEK.Phase d)) := by
            rw [Measure.map_smul _ (by fun_prop), hesym]

private theorem thermalRescaled_phaseHomeomorph_apply {d : ℕ}
    (x₀ : GKEK.Phase d) (σ ε : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hε : 0 < ε) (hε_le : ε ≤ 1) (τ : ℝ) (x : GKEK.Phase d) :
    thermalRescaled_phaseHomeomorph x₀ σ ε hσ hε τ x =
      (GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le (τ, x)).2 := by
  apply (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).injective
  change Prod.map
      (fun y => x₀.q + (σ * ε * τ) • x₀.p + (σ * ε ^ 2) • y)
      (fun ν => x₀.p + ε • ν)
      ((WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)) x) =
    (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d))
      ((GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le (τ, x)).2)
  apply Prod.ext
  · simp [GKEK.Internal.Wells.thermalRescaling, GKEK.Phase.mk, GKEK.Phase.q,
      GKEK.Phase.p, WithLp.homeomorphProd, WithLp.equiv_apply, WithLp.ofLp_fst]
  · simp [GKEK.Internal.Wells.thermalRescaling, GKEK.Phase.mk, GKEK.Phase.q,
      GKEK.Phase.p, WithLp.homeomorphProd, WithLp.equiv_apply, WithLp.ofLp_snd]

private theorem thermalRescaled_symm_slice {d : ℕ}
    (x₀ z₂ : GKEK.Phase d) (σ ε : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε) (hε_le : ε ≤ 1)
    (τ : ℝ) (p : GKEK.Pos d) :
    (GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le).symm
      (((GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le) (τ, z₂)).1,
       GKEK.Phase.mk
         ((GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le (τ, z₂)).2.q) p) =
      (τ, GKEK.Phase.mk z₂.q (ε⁻¹ • (p - x₀.p))) := by
  apply Prod.ext
  · simp [GKEK.Internal.Wells.thermalRescaling, hε.ne']
  · apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
    apply Prod.ext
    · ext i
      simp only [GKEK.Internal.Wells.thermalRescaling, GKEK.Phase.mk,
        GKEK.Phase.q, inv_pow, WithLp.equiv_apply, WithLp.ofLp_fst]
      rcases hσ with hσ | hσ <;> subst σ <;>
        simp [hε.ne'] <;> field_simp <;> ring
    · ext i
      simp [GKEK.Internal.Wells.thermalRescaling, GKEK.Phase.mk,
        GKEK.Phase.p, hε.ne']

private theorem thermalRescaled_pullbackTest {d : ℕ}
    (x₀ : GKEK.Phase d) (σ ε : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε) (hε_le : ε ≤ 1)
    (ψ : ℝ × GKEK.Phase d → ℝ)
    (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ) :
    GKEK.IsSmoothCompactTimePhaseTest
        (fun z => ψ ((GKEK.Internal.Wells.thermalRescaling
          x₀ σ ε hσ hε hε_le).symm z)) ∧
    tsupport (fun z => ψ ((GKEK.Internal.Wells.thermalRescaling
      x₀ σ ε hσ hε hε_le).symm z)) =
        GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le '' tsupport ψ := by
  rcases hψ with ⟨hψsmooth, hψcompact⟩
  let Φ := GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le
  have hq : ContDiff ℝ ∞ (fun x : GKEK.Phase d => x.q) := by
    change ContDiff ℝ ∞ (fun x : GKEK.Phase d => (WithLp.ofLp x).1)
    exact WithLp.contDiff_ofLp.fst
  have hp : ContDiff ℝ ∞ (fun x : GKEK.Phase d => x.p) := by
    change ContDiff ℝ ∞ (fun x : GKEK.Phase d => (WithLp.ofLp x).2)
    exact WithLp.contDiff_ofLp.snd
  have hqz : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.q) :=
    hq.comp (by fun_prop)
  have hpz : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.p) :=
    hp.comp (by fun_prop)
  have hΦsmooth : ContDiff ℝ ∞ Φ := by
    change ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      (ε * z.1, WithLp.toLp 2
        (x₀.q + (σ * ε * z.1) • x₀.p + (σ * ε ^ 2) • z.2.q,
          x₀.p + ε • z.2.p)))
    have hinner : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
        (x₀.q + (σ * ε * z.1) • x₀.p + (σ * ε ^ 2) • z.2.q,
          x₀.p + ε • z.2.p)) := by fun_prop
    exact (by fun_prop : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => ε * z.1)).prodMk
      (WithLp.contDiff_toLp.comp hinner)
  have hΦsymmsmooth : ContDiff ℝ ∞ Φ.symm := by
    change ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      let τ := z.1 / ε
      (τ, WithLp.toLp 2
        ((ε⁻¹) ^ 2 • (σ⁻¹ • (z.2.q - x₀.q) - (ε * τ) • x₀.p),
          ε⁻¹ • (z.2.p - x₀.p))))
    have hτ : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.1 / ε) := by fun_prop
    have hinner : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
        ((ε⁻¹) ^ 2 • (σ⁻¹ • (z.2.q - x₀.q) - (ε * (z.1 / ε)) • x₀.p),
          ε⁻¹ • (z.2.p - x₀.p))) := by fun_prop
    exact hτ.prodMk (WithLp.contDiff_toLp.comp hinner)
  let H : Homeomorph (ℝ × GKEK.Phase d) (ℝ × GKEK.Phase d) :=
    Homeomorph.mk Φ hΦsmooth.continuous hΦsymmsmooth.continuous
  have hsupport : Function.support (fun z => ψ (Φ.symm z)) = Φ '' Function.support ψ := by
    ext z
    simp [Function.support]
  have htsupport : tsupport (fun z => ψ (Φ.symm z)) = Φ '' tsupport ψ := by
    calc
      tsupport (fun z => ψ (Φ.symm z)) = closure (Function.support (fun z => ψ (Φ.symm z))) := rfl
      _ = closure (Φ '' Function.support ψ) := by rw [hsupport]
      _ = Φ '' closure (Function.support ψ) := (H.image_closure (Function.support ψ)).symm
      _ = Φ '' tsupport ψ := rfl
  refine ⟨?_, htsupport⟩
  constructor
  · exact hψsmooth.comp hΦsymmsmooth
  · rw [HasCompactSupport, htsupport]
    exact hψcompact.image hΦsmooth.continuous

private theorem thermalRescaled_pullbackMomentumPartial {d : ℕ}
    (x₀ : GKEK.Phase d) (σ ε : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε) (hε_le : ε ≤ 1)
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (z : ℝ × GKEK.Phase d) (i : Fin d) :
    GKEK.spacetimeMomentumPartial
        (fun y => ψ ((GKEK.Internal.Wells.thermalRescaling
          x₀ σ ε hσ hε hε_le).symm y)) i
        (GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le z) =
      ε⁻¹ * GKEK.spacetimeMomentumPartial ψ i z := by
  let Φ := GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le
  have harg : (fun p : GKEK.Pos d =>
      ψ (Φ.symm ((Φ z).1, GKEK.Phase.mk (Φ z).2.q p))) =
      fun p => ψ (z.1, GKEK.Phase.mk z.2.q (ε⁻¹ • (p - x₀.p))) := by
    funext p
    congr 1
    exact thermalRescaled_symm_slice x₀ z.2 σ ε hσ hε hε_le z.1 p
  have hmapdiff : DifferentiableAt ℝ (fun p : GKEK.Pos d => ε⁻¹ • (p - x₀.p))
      (Φ z).2.p := by fun_prop
  have houterdiff : DifferentiableAt ℝ (fun p : GKEK.Pos d =>
      ψ (z.1, GKEK.Phase.mk z.2.q p)) (z.2.p) := by
    have hψdiff : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
    have hpair : ContDiff ℝ ∞ (fun p : GKEK.Pos d => (z.2.q, p)) := by fun_prop
    have hphase : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
      change ContDiff ℝ ∞ (fun p : GKEK.Pos d => WithLp.toLp 2 (z.2.q, p))
      exact WithLp.contDiff_toLp.comp hpair
    have hline : ContDiff ℝ ∞
        (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) :=
      contDiff_const.prodMk hphase
    exact hψdiff.differentiableAt.comp z.2.p
      ((hline.differentiable (by norm_num)).differentiableAt)
  have hpoint : ε⁻¹ • ((Φ z).2.p - x₀.p) = z.2.p := by
    simp [Φ, GKEK.Internal.Wells.thermalRescaling, GKEK.Phase.p,
      GKEK.Phase.mk, hε.ne']
  have houterdiffAt : DifferentiableAt ℝ (fun p : GKEK.Pos d =>
      ψ (z.1, GKEK.Phase.mk z.2.q p))
      (ε⁻¹ • ((Φ z).2.p - x₀.p)) := by rw [hpoint]; exact houterdiff
  have hchain := fderiv_comp (f := fun p : GKEK.Pos d => ε⁻¹ • (p - x₀.p))
    (x := (Φ z).2.p) houterdiffAt hmapdiff
  have hmapderiv : fderiv ℝ (fun p : GKEK.Pos d => ε⁻¹ • (p - x₀.p))
      (Φ z).2.p = ε⁻¹ • ContinuousLinearMap.id ℝ (GKEK.Pos d) := by
    change fderiv ℝ (ε⁻¹ • (fun p : GKEK.Pos d => p - x₀.p))
      (Φ z).2.p = _
    rw [fderiv_const_smul (f := fun p : GKEK.Pos d => p - x₀.p) (by fun_prop)]
    rw [fderiv_sub_const (f := fun p : GKEK.Pos d => p) x₀.p]
    simp
  unfold GKEK.spacetimeMomentumPartial
  rw [harg]
  change (fderiv ℝ ((fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) ∘
      (fun p => ε⁻¹ • (p - x₀.p))) (Φ z).2.p (EuclideanSpace.single i 1)) = _
  rw [hchain, hmapderiv]
  simp [smul_eq_mul, hpoint]

private theorem thermalRescaled_partial_zero_of_not_mem_tsupport {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d)
    (hz : z ∉ tsupport ψ) : GKEK.spacetimeMomentumPartial ψ i z = 0 := by
  have hslice : z.2.p ∉ tsupport
      (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) := by
    intro hp
    have hpair : ContDiff ℝ ∞ (fun p : GKEK.Pos d => (z.2.q, p)) := by fun_prop
    have hphasecont : Continuous (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
      change Continuous (fun p : GKEK.Pos d => WithLp.toLp 2 (z.2.q, p))
      exact ((WithLp.contDiff_toLp (𝕜 := ℝ) (n := ∞)).comp hpair).continuous
    have hslicecont : Continuous
        (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) :=
      (Continuous.prodMk_right z.1).comp hphasecont
    have hp' := tsupport_comp_subset_preimage
      (f := fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) ψ hslicecont hp
    have hmk : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
      apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
      apply Prod.ext
      · simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
          WithLp.equiv_apply, WithLp.ofLp_fst]
      · simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
          WithLp.equiv_apply, WithLp.ofLp_snd]
    exact hz (by simpa [hmk] using hp')
  change fderiv ℝ (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p))
    z.2.p (EuclideanSpace.single i 1) = 0
  have hfd : fderiv ℝ (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p))
      z.2.p = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hslice
  rw [hfd]
  simp

private theorem thermalRescaled_partial_tsupport_subset {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (i : Fin d) :
    tsupport (fun z => GKEK.spacetimeMomentumPartial ψ i z) ⊆ tsupport ψ := by
  change closure (Function.support fun z => GKEK.spacetimeMomentumPartial ψ i z) ⊆
    tsupport ψ
  apply closure_minimal
  · intro z hz
    by_contra hzψ
    have hzero := thermalRescaled_partial_zero_of_not_mem_tsupport ψ z i hzψ
    have hne : GKEK.spacetimeMomentumPartial ψ i z ≠ 0 := by
      simpa [Function.mem_support] using hz
    exact hne hzero
  · exact isClosed_tsupport (f := ψ)

private theorem thermalRescaled_partial_continuous {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (i : Fin d) :
    Continuous (fun z => GKEK.spacetimeMomentumPartial ψ i z) := by
  let f : (ℝ × GKEK.Phase d) → GKEK.Pos d → ℝ := fun z p =>
    ψ (z.1, GKEK.Phase.mk z.2.q p)
  have hq : ContDiff ℝ ∞ (fun x : GKEK.Phase d => x.q) := by
    change ContDiff ℝ ∞ (fun x : GKEK.Phase d => (WithLp.ofLp x).1)
    exact WithLp.contDiff_ofLp.fst
  have hp : ContDiff ℝ ∞ (fun x : GKEK.Phase d => x.p) := by
    change ContDiff ℝ ∞ (fun x : GKEK.Phase d => (WithLp.ofLp x).2)
    exact WithLp.contDiff_ofLp.snd
  have hpair : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => (zp.1.2.q, zp.2)) := by
    exact (hq.comp (by fun_prop)).prodMk (by fun_prop)
  have hphase : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => GKEK.Phase.mk zp.1.2.q zp.2) := by
    change ContDiff ℝ ∞ (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
      WithLp.toLp 2 (zp.1.2.q, zp.2))
    exact WithLp.contDiff_toLp.comp hpair
  have hslice : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
        (zp.1.1, GKEK.Phase.mk zp.1.2.q zp.2)) := by
    have htime : ContDiff ℝ ∞
        (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => zp.1.1) := by fun_prop
    exact htime.prodMk hphase
  have hjoint : ContDiff ℝ ∞ (Function.uncurry f) := hψ.comp hslice
  have hpz : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.p) :=
    hp.comp (by fun_prop)
  have hpz0 : ContDiff ℝ 0 (fun z : ℝ × GKEK.Phase d => z.2.p) :=
    hpz.of_le (by simp)
  have hpartial : ContDiff ℝ 0 (fun z : ℝ × GKEK.Phase d =>
      fderiv ℝ (f z) z.2.p (EuclideanSpace.single i 1)) :=
    hjoint.fderiv_apply hpz0 contDiff_const (by norm_num)
  change Continuous (fun z : ℝ × GKEK.Phase d =>
    fderiv ℝ (f z) z.2.p (EuclideanSpace.single i 1))
  exact hpartial.continuous

private theorem thermalRescaled_spacetime_map {d : ℕ}
    (x₀ : GKEK.Phase d) (σ ε : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε) :
    Measure.map (fun z : ℝ × GKEK.Phase d =>
      (ε * z.1, thermalRescaled_phaseHomeomorph x₀ σ ε hσ hε z.1 z.2))
        (volume.prod volume) =
      (ENNReal.ofReal ε⁻¹ * thermalRescaled_affinePosScale d (σ * ε ^ 2) *
        thermalRescaled_affinePosScale d ε) • (volume.prod volume) := by
  let ctime : ℝ≥0∞ := ENNReal.ofReal ε⁻¹
  let cphase : ℝ≥0∞ :=
    thermalRescaled_affinePosScale d (σ * ε ^ 2) *
      thermalRescaled_affinePosScale d ε
  let f : ℝ → ℝ := fun t => ε * t
  let g : ℝ → GKEK.Phase d → GKEK.Phase d := fun t x =>
    thermalRescaled_phaseHomeomorph x₀ σ ε hσ hε t x
  have hf : MeasurePreserving f volume (ctime • volume) := by
    refine ⟨by fun_prop, ?_⟩
    change Measure.map (fun t : ℝ => ε • t) volume = ctime • volume
    rw [Measure.map_addHaar_smul (μ := volume) hε.ne']
    simp [ctime, abs_of_pos hε]
  have hgmeas : Measurable (Function.uncurry g) := by
    have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
      change Continuous (fun z : ℝ × GKEK.Phase d =>
        (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d) z.2).1)
      fun_prop
    have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
      change Continuous (fun z : ℝ × GKEK.Phase d =>
        (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d) z.2).2)
      fun_prop
    have hcont : Continuous (Function.uncurry g) := by
      change Continuous (fun z : ℝ × GKEK.Phase d =>
        WithLp.toLp 2
          (x₀.q + (σ * ε * z.1) • x₀.p + (σ * ε ^ 2) • z.2.q,
            x₀.p + ε • z.2.p))
      fun_prop
    exact hcont.measurable
  have hg : ∀ᵐ t ∂volume, Measure.map (g t) volume = cphase • volume := by
    filter_upwards with t
    simpa [g, cphase] using thermalRescaled_phase_map x₀ σ ε hσ hε t
  have hskew := hf.skew_product hgmeas hg
  have hprod : (ctime • (volume : Measure ℝ)).prod
      (cphase • (volume : Measure (GKEK.Phase d))) =
      (ctime * cphase) • (volume.prod volume) := by
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  calc
    Measure.map (fun z : ℝ × GKEK.Phase d =>
      (ε * z.1, thermalRescaled_phaseHomeomorph x₀ σ ε hσ hε z.1 z.2))
        (volume.prod volume) =
      (ctime • (volume : Measure ℝ)).prod
        (cphase • (volume : Measure (GKEK.Phase d))) := by
          simpa [f, g, ctime, cphase] using hskew.map_eq
    _ = (ctime * cphase) • (volume.prod volume) := by
          exact hprod
    _ = (ENNReal.ofReal ε⁻¹ * thermalRescaled_affinePosScale d (σ * ε ^ 2) *
        thermalRescaled_affinePosScale d ε) • (volume.prod volume) := by
          congr 1
          dsimp [ctime, cphase]
          ac_rfl

private theorem thermalRescaled_map_volume {d : ℕ}
    (x₀ : GKEK.Phase d) (σ ε : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε) (hε_le : ε ≤ 1) :
    Measure.map (fun z : ℝ × GKEK.Phase d =>
      GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le z)
        (volume.prod volume) =
      (ENNReal.ofReal ε⁻¹ * thermalRescaled_affinePosScale d (σ * ε ^ 2) *
        thermalRescaled_affinePosScale d ε) • (volume.prod volume) := by
  have heq : (fun z : ℝ × GKEK.Phase d =>
      GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le z) =
      fun z => (ε * z.1, thermalRescaled_phaseHomeomorph x₀ σ ε hσ hε z.1 z.2) := by
    funext z
    apply Prod.ext
    · rfl
    · exact (thermalRescaled_phaseHomeomorph_apply x₀ σ ε hσ hε hε_le z.1 z.2).symm
  rw [heq]
  exact thermalRescaled_spacetime_map x₀ σ ε hσ hε

private theorem thermalRescaled_map_restrict {d : ℕ}
    (x₀ : GKEK.Phase d) (σ ε : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε) (hε_le : ε ≤ 1)
    (S : Set (ℝ × GKEK.Phase d)) (hS : IsCompact S) :
    let Φ := GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le
    let c := ENNReal.ofReal ε⁻¹ * thermalRescaled_affinePosScale d (σ * ε ^ 2) *
      thermalRescaled_affinePosScale d ε
    Measure.map Φ (volume.restrict S) = c • (volume.restrict (Φ '' S)) := by
  classical
  let Φ := GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le
  let c := ENNReal.ofReal ε⁻¹ * thermalRescaled_affinePosScale d (σ * ε ^ 2) *
    thermalRescaled_affinePosScale d ε
  have hΦcont : Continuous Φ := by
    have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
      change Continuous (fun z : ℝ × GKEK.Phase d =>
        (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d) z.2).1)
      fun_prop
    have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
      change Continuous (fun z : ℝ × GKEK.Phase d =>
        (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d) z.2).2)
      fun_prop
    change Continuous (fun z : ℝ × GKEK.Phase d =>
      (ε * z.1, WithLp.toLp 2
        (x₀.q + (σ * ε * z.1) • x₀.p + (σ * ε ^ 2) • z.2.q,
          x₀.p + ε • z.2.p)))
    fun_prop
  have hΦmeas : Measurable Φ := hΦcont.measurable
  have hglobal : Measure.map Φ (volume.prod volume) = c • (volume.prod volume) := by
    simpa [Φ, c, mul_assoc] using thermalRescaled_map_volume x₀ σ ε hσ hε hε_le
  have hΦScompact : IsCompact (Φ '' S) := hS.image hΦcont
  have hΦSmeas : MeasurableSet (Φ '' S) := hΦScompact.isClosed.measurableSet
  ext A hA
  rw [Measure.map_apply hΦmeas hA, Measure.restrict_apply (hA.preimage hΦmeas)]
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply hA]
  have hmapImage : (volume.prod volume) (Φ ⁻¹' (Φ '' S ∩ A)) =
      c * (volume.prod volume) (Φ '' S ∩ A) := by
    calc
      (volume.prod volume) (Φ ⁻¹' (Φ '' S ∩ A)) =
          (Measure.map Φ (volume.prod volume)) (Φ '' S ∩ A) := by
            rw [Measure.map_apply hΦmeas (hΦSmeas.inter hA)]
      _ = (c • (volume.prod volume)) (Φ '' S ∩ A) := by rw [hglobal]
      _ = c * (volume.prod volume) (Φ '' S ∩ A) := by rw [smul_apply, smul_eq_mul]
  have hpre : Φ ⁻¹' (Φ '' S ∩ A) = S ∩ Φ ⁻¹' A := by
    ext z
    constructor
    · rintro ⟨⟨y, hy, hzy⟩, hzA⟩
      have hyz : y = z := Φ.injective hzy
      subst z
      exact ⟨hy, hzA⟩
    · rintro ⟨hzS, hzA⟩
      exact ⟨⟨z, hzS, rfl⟩, hzA⟩
  rw [hpre] at hmapImage
  simpa [c, Measure.volume_eq_prod, inter_comm] using hmapImage

private theorem thermalRescaled_integral_restrict {d : ℕ}
    (x₀ : GKEK.Phase d) (σ ε : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε) (hε_le : ε ≤ 1)
    (S : Set (ℝ × GKEK.Phase d)) (hS : IsCompact S)
    (f : ℝ × GKEK.Phase d → ℝ)
    (hf : AEStronglyMeasurable f
      ((ENNReal.ofReal ε⁻¹ * thermalRescaled_affinePosScale d (σ * ε ^ 2) *
        thermalRescaled_affinePosScale d ε) •
        (volume.restrict
          (GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le '' S)))) :
    (ENNReal.ofReal ε⁻¹ * thermalRescaled_affinePosScale d (σ * ε ^ 2) *
      thermalRescaled_affinePosScale d ε).toReal *
        ∫ y in GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le '' S,
          f y ∂volume =
      ∫ z in S, f (GKEK.Internal.Wells.thermalRescaling
        x₀ σ ε hσ hε hε_le z) ∂volume := by
  classical
  let Φ := GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le
  let c := ENNReal.ofReal ε⁻¹ * thermalRescaled_affinePosScale d (σ * ε ^ 2) *
    thermalRescaled_affinePosScale d ε
  have hΦmeas : Measurable Φ := by
    have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
      change Continuous (fun z : ℝ × GKEK.Phase d =>
        (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d) z.2).1)
      fun_prop
    have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
      change Continuous (fun z : ℝ × GKEK.Phase d =>
        (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d) z.2).2)
      fun_prop
    have hcont : Continuous Φ := by
      change Continuous (fun z : ℝ × GKEK.Phase d =>
        (ε * z.1, WithLp.toLp 2
          (x₀.q + (σ * ε * z.1) • x₀.p + (σ * ε ^ 2) • z.2.q,
            x₀.p + ε • z.2.p)))
      fun_prop
    exact hcont.measurable
  have hmap : Measure.map Φ (volume.restrict S) =
      c • volume.restrict (Φ '' S) := by
    simpa [Φ, c, mul_assoc] using
      thermalRescaled_map_restrict x₀ σ ε hσ hε hε_le S hS
  have hfmap : AEStronglyMeasurable f (Measure.map Φ (volume.restrict S)) := by
    rw [hmap]
    exact hf
  rw [← MeasureTheory.integral_map hΦmeas.aemeasurable hfmap]
  rw [hmap, MeasureTheory.integral_smul_measure, smul_eq_mul]

private theorem thermalRescaled_memLp_spacetime {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : GKEK.Phase d) (σ ε : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε) (hε_le : ε ≤ 1)
    (Q : Set (ℝ × GKEK.Phase d))
    (Espace : Set (ℝ × GKEK.Phase d)) (hEcompact : IsCompact Espace)
    (hprojection : ∀ z ∈ Q,
      GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le z ∈ Espace)
    (f : ℝ × GKEK.Phase d → E)
    (hf : MemLp f (2 : ℝ≥0∞) (volume.restrict Espace)) :
    MemLp (fun z => f (GKEK.Internal.Wells.thermalRescaling
      x₀ σ ε hσ hε hε_le z)) (2 : ℝ≥0∞) (volume.restrict Q) := by
  classical
  let F : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
    GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le z
  have hF : Measurable F := by
    have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
      change Continuous (fun z : ℝ × GKEK.Phase d =>
        (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d) z.2).1)
      fun_prop
    have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
      change Continuous (fun z : ℝ × GKEK.Phase d =>
        (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d) z.2).2)
      fun_prop
    have hcont : Continuous F := by
      change Continuous (fun z : ℝ × GKEK.Phase d =>
        (ε * z.1, WithLp.toLp 2
          (x₀.q + (σ * ε * z.1) • x₀.p + (σ * ε ^ 2) • z.2.q,
            x₀.p + ε • z.2.p)))
      fun_prop
    exact hcont.measurable
  let c : ℝ≥0∞ :=
    ENNReal.ofReal ε⁻¹ * thermalRescaled_affinePosScale d (σ * ε ^ 2) *
      thermalRescaled_affinePosScale d ε
  have hc_ne_top : c ≠ ⊤ := by
    apply ENNReal.mul_ne_top
    · apply ENNReal.mul_ne_top
      · exact ENNReal.ofReal_ne_top
      · exact ENNReal.ofReal_ne_top
    · exact ENNReal.ofReal_ne_top
  have hmap : Measure.map F (volume.restrict Q) ≤
      c • (volume.restrict Espace) := by
    have hglobal : Measure.map F (volume.prod volume) = c • (volume.prod volume) := by
      simpa [F, c, mul_assoc] using
        thermalRescaled_map_volume x₀ σ ε hσ hε hε_le
    rw [Measure.le_iff]
    intro s hs
    have hEmeas : MeasurableSet Espace := hEcompact.isClosed.measurableSet
    have hpre : MeasurableSet (F ⁻¹' s) := hs.preimage hF
    have hpreE : MeasurableSet (F ⁻¹' (Espace ∩ s)) :=
      (hEmeas.inter hs).preimage hF
    have hleft : (Measure.map F (volume.restrict Q)) s =
        volume (Q ∩ F ⁻¹' s) := by
      rw [Measure.map_apply hF hs, Measure.restrict_apply hpre]
      simp only [Set.preimage, Set.inter_comm]
    have hsubset : Q ∩ F ⁻¹' s ⊆ F ⁻¹' (Espace ∩ s) := by
      intro z hz
      exact ⟨hprojection z hz.1, hz.2⟩
    calc
      (Measure.map F (volume.restrict Q)) s = volume (Q ∩ F ⁻¹' s) := hleft
      _ ≤ volume (F ⁻¹' (Espace ∩ s)) := measure_mono hsubset
      _ = (Measure.map F (volume.prod volume)) (Espace ∩ s) := by
        rw [Measure.map_apply hF (hEmeas.inter hs)]
        rfl
      _ = (c • (volume.prod volume)) (Espace ∩ s) := by rw [hglobal]
      _ = (c • (volume.restrict Espace)) s := by
        calc
          (c • (volume.prod volume)) (Espace ∩ s) =
              c * (volume.prod volume) (Espace ∩ s) := by rw [smul_apply, smul_eq_mul]
          _ = c * volume (s ∩ Espace) := by
              rw [Measure.volume_eq_prod, inter_comm Espace s]
          _ = (c • (volume.restrict Espace)) s := by
              rw [smul_apply, smul_eq_mul, Measure.restrict_apply hs]
  let μQ : Measure (ℝ × GKEK.Phase d) := volume.restrict Q
  let μE : Measure (ℝ × GKEK.Phase d) := volume.restrict Espace
  have hsmul : MemLp f (2 : ℝ≥0∞) (c • μE) := hf.smul_measure hc_ne_top
  have hmapMemLp : MemLp f (2 : ℝ≥0∞) (Measure.map F μQ) := by
    apply hsmul.mono_measure
    simpa [c, μQ, μE] using hmap
  exact hmapMemLp.comp_of_map hF.aemeasurable

private theorem thermalRescaled_spacetimeSobolev_memLp {d : ℕ}
    (x₀ : GKEK.Phase d) (σ ε : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε) (hε_le : ε ≤ 1)
    (Q : Set (ℝ × GKEK.Phase d)) (_hQ_open : IsOpen Q)
    (hQ_bounded : Bornology.IsBounded Q)
    (Dst : Set (ℝ × GKEK.Phase d)) (_hDst_open : IsOpen Dst)
    (hΦclosureQ :
      GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le '' closure Q ⊆ Dst)
    (w : ℝ × GKEK.Phase d → ℝ) (Gw : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn Dst w Gw) :
    MemLp (fun z => w (GKEK.Internal.Wells.thermalRescaling
      x₀ σ ε hσ hε hε_le z)) (2 : ℝ≥0∞) (volume.restrict Q) ∧
    MemLp (fun z => ε • Gw (GKEK.Internal.Wells.thermalRescaling
      x₀ σ ε hσ hε hε_le z)) (2 : ℝ≥0∞) (volume.restrict Q) := by
  classical
  have hclosure : IsCompact (closure Q) := hQ_bounded.isCompact_closure
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Continuous (fun z : ℝ × GKEK.Phase d =>
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d) z.2).1)
    fun_prop
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × GKEK.Phase d =>
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d) z.2).2)
    fun_prop
  have hcont : Continuous (fun z : ℝ × GKEK.Phase d =>
      GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le z) := by
    change Continuous (fun z : ℝ × GKEK.Phase d =>
      (ε * z.1, WithLp.toLp 2
        (x₀.q + (σ * ε * z.1) • x₀.p + (σ * ε ^ 2) • z.2.q,
          x₀.p + ε • z.2.p)))
    fun_prop
  let Espace : Set (ℝ × GKEK.Phase d) :=
    GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le '' closure Q
  have hEcompact : IsCompact Espace := hclosure.image hcont
  have hED : Espace ⊆ Dst := hΦclosureQ
  rcases hweak with ⟨hDst, hGmeas, hwlocal, hGwlocal, hderiv⟩
  have hwE : MemLp w (2 : ℝ≥0∞) (volume.restrict Espace) :=
    hwlocal Espace hEcompact hED
  have hGwE : MemLp Gw (2 : ℝ≥0∞) (volume.restrict Espace) :=
    hGwlocal Espace hEcompact hED
  have hprojection : ∀ z ∈ Q,
      GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le z ∈ Espace := by
    intro z hz
    exact ⟨z, subset_closure hz, rfl⟩
  have hwQ := thermalRescaled_memLp_spacetime x₀ σ ε hσ hε hε_le Q
    Espace hEcompact hprojection w hwE
  have hGwQ := thermalRescaled_memLp_spacetime x₀ σ ε hσ hε hε_le Q
    Espace hEcompact hprojection Gw hGwE
  refine ⟨hwQ, ?_⟩
  change MemLp (ε • (fun z => Gw
    (GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le z)))
    (2 : ℝ≥0∞) (volume.restrict Q)
  exact hGwQ.const_smul ε

private theorem thermalRescaled_spacetimeWeakGradient {d : ℕ}
    (x₀ : GKEK.Phase d) (σ ε : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hε : 0 < ε) (hε_le : ε ≤ 1)
    (Q : Set (ℝ × GKEK.Phase d)) (hQ_open : IsOpen Q)
    (hQ_bounded : Bornology.IsBounded Q)
    (Dst : Set (ℝ × GKEK.Phase d)) (hDst_open : IsOpen Dst)
    (hΦclosureQ : GKEK.Internal.Wells.thermalRescaling
      x₀ σ ε hσ hε hε_le '' closure Q ⊆ Dst)
    (w : ℝ × GKEK.Phase d → ℝ) (Gw : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn Dst w Gw) :
    GKEK.HasWeakMomentumGradientSpacetimeOn Q
      (fun z => w (GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le z))
      (fun z => ε • Gw
        (GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le z)) := by
  classical
  let Φ : ℝ × GKEK.Phase d ≃ ℝ × GKEK.Phase d :=
    GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Continuous (fun z : ℝ × GKEK.Phase d =>
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d) z.2).1)
    fun_prop
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × GKEK.Phase d =>
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d) z.2).2)
    fun_prop
  have hΦcont : Continuous Φ := by
    change Continuous (fun z : ℝ × GKEK.Phase d =>
      (ε * z.1, WithLp.toLp 2
        (x₀.q + (σ * ε * z.1) • x₀.p + (σ * ε ^ 2) • z.2.q,
          x₀.p + ε • z.2.p)))
    fun_prop
  rcases hweak with ⟨_, hGwmeas, hwlocal, hGwlocal, hderiv⟩
  have hglobalLp := thermalRescaled_spacetimeSobolev_memLp x₀ σ ε hσ hε hε_le
    Q hQ_open hQ_bounded Dst hDst_open hΦclosureQ w Gw
    ⟨hDst_open, hGwmeas, hwlocal, hGwlocal, hderiv⟩
  refine ⟨hQ_open, hglobalLp.2.aestronglyMeasurable, ?_, ?_, ?_⟩
  · intro S hScompact hSQ
    let E := Φ '' S
    have hEcompact : IsCompact E := hScompact.image hΦcont
    have hED : E ⊆ Dst := by
      rintro y ⟨z, hzS, rfl⟩
      apply hΦclosureQ
      exact ⟨z, subset_closure (hSQ hzS), rfl⟩
    have hsource := hwlocal E hEcompact hED
    have hpull := thermalRescaled_memLp_spacetime x₀ σ ε hσ hε hε_le
      S E hEcompact (by
          intro z hz
          exact ⟨z, hz, rfl⟩) w hsource
    simpa [Φ, E] using hpull
  · intro S hScompact hSQ
    let E := Φ '' S
    have hEcompact : IsCompact E := hScompact.image hΦcont
    have hED : E ⊆ Dst := by
      rintro y ⟨z, hzS, rfl⟩
      apply hΦclosureQ
      exact ⟨z, subset_closure (hSQ hzS), rfl⟩
    have hsource := hGwlocal E hEcompact hED
    have hpull := thermalRescaled_memLp_spacetime x₀ σ ε hσ hε hε_le
      S E hEcompact (by
          intro z hz
          exact ⟨z, hz, rfl⟩) Gw hsource
    change MemLp (fun z => ε • Gw (Φ z)) (2 : ℝ≥0∞) (volume.restrict S)
    exact hpull.const_smul ε
  · intro φ hφ hφQ i
    let S : Set (ℝ × GKEK.Phase d) := tsupport φ
    let P : Set (ℝ × GKEK.Phase d) := Φ '' S
    let ψ : ℝ × GKEK.Phase d → ℝ := fun y => φ (Φ.symm y)
    have hScompact : IsCompact S := by
      simpa [S, HasCompactSupport] using hφ.2
    have hPcompact : IsCompact P := by
      exact hScompact.image hΦcont
    have hSsubQ : S ⊆ Q := hφQ
    have hPsubDst : P ⊆ Dst := by
      rintro y ⟨z, hzS, rfl⟩
      apply hΦclosureQ
      exact ⟨z, subset_closure (hSsubQ hzS), rfl⟩
    have hpull := thermalRescaled_pullbackTest x₀ σ ε hσ hε hε_le φ hφ
    have hψtest : GKEK.IsSmoothCompactTimePhaseTest ψ := by
      simpa [ψ, Φ] using hpull.1
    have hψsupp : tsupport ψ = P := by
      simpa [ψ, Φ, S, P] using hpull.2
    have hpartialCont := thermalRescaled_partial_continuous ψ hψtest.1 i
    have hpartialSupport :
        tsupport (fun y => GKEK.spacetimeMomentumPartial ψ i y) ⊆ tsupport ψ :=
      thermalRescaled_partial_tsupport_subset ψ i
    have hpartialCompact : HasCompactSupport
        (fun y => GKEK.spacetimeMomentumPartial ψ i y) := by
      apply HasCompactSupport.of_support_subset_isCompact
        (by simpa [HasCompactSupport] using hψtest.2)
      exact (subset_tsupport _).trans hpartialSupport
    have hφLp : MemLp φ (2 : ℝ≥0∞) volume :=
      hφ.1.continuous.memLp_of_hasCompactSupport hφ.2
    have hψLp : MemLp ψ (2 : ℝ≥0∞) volume :=
      hψtest.1.continuous.memLp_of_hasCompactSupport hψtest.2
    have hpartialLp : MemLp (fun y => GKEK.spacetimeMomentumPartial ψ i y)
        (2 : ℝ≥0∞) volume := hpartialCont.memLp_of_hasCompactSupport hpartialCompact
    have hφP : MemLp φ (2 : ℝ≥0∞) (volume.restrict P) := by
      apply hφLp.mono_measure
      exact Measure.restrict_le_self
    have hψP : MemLp ψ (2 : ℝ≥0∞) (volume.restrict P) := by
      apply hψLp.mono_measure
      exact Measure.restrict_le_self
    have hpartialP : MemLp (fun y => GKEK.spacetimeMomentumPartial ψ i y)
        (2 : ℝ≥0∞) (volume.restrict P) := by
      apply hpartialLp.mono_measure
      exact Measure.restrict_le_self
    have hGwP : MemLp Gw (2 : ℝ≥0∞) (volume.restrict P) :=
      hGwlocal P hPcompact hPsubDst
    let coordL : GKEK.Pos d →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have hcoordP : MemLp (fun y => Gw y i) (2 : ℝ≥0∞) (volume.restrict P) := by
      have h := hGwP.continuousLinearMap_comp coordL
      simpa [coordL, EuclideanSpace.proj, PiLp.proj_apply] using h
    let c : ℝ≥0∞ := ENNReal.ofReal ε⁻¹ *
      thermalRescaled_affinePosScale d (σ * ε ^ 2) * thermalRescaled_affinePosScale d ε
    have hcne : c ≠ ⊤ := by
      apply ENNReal.mul_ne_top
      · apply ENNReal.mul_ne_top
        · exact ENNReal.ofReal_ne_top
        · simp [thermalRescaled_affinePosScale]
      · simp [thermalRescaled_affinePosScale]
    have hψscaled : MemLp ψ (2 : ℝ≥0∞)
        (c • (volume.restrict P)) := hψP.smul_measure hcne
    have hpartialScaled : MemLp (fun y => GKEK.spacetimeMomentumPartial ψ i y)
        (2 : ℝ≥0∞) (c • (volume.restrict P)) := hpartialP.smul_measure hcne
    have hcoordScaled : MemLp (fun y => Gw y i) (2 : ℝ≥0∞)
        (c • (volume.restrict P)) := hcoordP.smul_measure hcne
    have hleftAEM : AEStronglyMeasurable
        (fun y => w y * GKEK.spacetimeMomentumPartial ψ i y)
        (c • (volume.restrict P)) := by
      have hwP : MemLp w (2 : ℝ≥0∞) (volume.restrict P) :=
        hwlocal P hPcompact hPsubDst
      have hwScaled := hwP.smul_measure hcne
      have hprod : MemLp (fun y => w y * GKEK.spacetimeMomentumPartial ψ i y)
          (1 : ℝ≥0∞) (c • (volume.restrict P)) :=
        MemLp.mul (hpqr := ENNReal.HolderConjugate.instTwoTwo) hwScaled hpartialScaled
      exact hprod.aestronglyMeasurable
    have hrightAEM : AEStronglyMeasurable (fun y => Gw y i * ψ y)
        (c • (volume.restrict P)) := by
      have hprod : MemLp (fun y => Gw y i * ψ y)
          (1 : ℝ≥0∞) (c • (volume.restrict P)) :=
        MemLp.mul (hpqr := ENNReal.HolderConjugate.instTwoTwo) hcoordScaled hψscaled
      exact hprod.aestronglyMeasurable
    have hDmeas : MeasurableSet Dst := hDst_open.measurableSet
    have hderivP : ∫ y in P, w y * GKEK.spacetimeMomentumPartial ψ i y ∂volume =
        -∫ y in P, Gw y i * ψ y ∂volume := by
      have hderivDst := hderiv ψ hψtest (by rw [hψsupp]; exact hPsubDst) i
      rw [MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        hDmeas hPsubDst (by
          intro y hy
          have hyψ : y ∉ tsupport ψ := by
            rw [hψsupp]
            exact hy.2
          have hzero := thermalRescaled_partial_zero_of_not_mem_tsupport ψ y i hyψ
          simp [hzero]),
        MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
          hDmeas hPsubDst (by
            intro y hy
            have hyψ : y ∉ tsupport ψ := by
              rw [hψsupp]
              exact hy.2
            have hzero : ψ y = 0 := by
              exact image_eq_zero_of_notMem_tsupport hyψ
            simp [hzero])] at hderivDst
      exact hderivDst
    have hleftCV := thermalRescaled_integral_restrict x₀ σ ε hσ hε hε_le
      S hScompact (fun y => w y * GKEK.spacetimeMomentumPartial ψ i y) hleftAEM
    have hrightCV := thermalRescaled_integral_restrict x₀ σ ε hσ hε hε_le
      S hScompact (fun y => Gw y i * ψ y) hrightAEM
    have hψcomp (z : ℝ × GKEK.Phase d) : ψ (Φ z) = φ z := by
      simp [ψ, Φ]
    have hrightCV' : c.toReal * ∫ y in P, Gw y i * ψ y ∂volume =
        ∫ z in S, Gw (Φ z) i * φ z ∂volume := by
      rw [hrightCV]
      apply integral_congr_ae
      filter_upwards [] with z
      rw [hψcomp]
    have hleftQ : ∫ z in Q, w (Φ z) * GKEK.spacetimeMomentumPartial φ i z ∂volume =
        ∫ z in S, w (Φ z) * GKEK.spacetimeMomentumPartial φ i z ∂volume :=
      MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        hQ_open.measurableSet hSsubQ (by
          intro z hz
          have hzφ : z ∉ tsupport φ := hz.2
          have hzero := thermalRescaled_partial_zero_of_not_mem_tsupport φ z i hzφ
          simp [hzero])
    have hrightQ : ∫ z in Q, ε • Gw (Φ z) i * φ z ∂volume =
        ∫ z in S, ε • Gw (Φ z) i * φ z ∂volume :=
      MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        hQ_open.measurableSet hSsubQ (by
          intro z hz
          have hzφ : z ∉ tsupport φ := hz.2
          have hzero : φ z = 0 := by
            exact image_eq_zero_of_notMem_tsupport hzφ
          simp [hzero])
    have hrightQ' : ∫ z in Q, ε * (Gw (Φ z)).ofLp i * φ z ∂volume =
        ∫ z in S, ε * (Gw (Φ z)).ofLp i * φ z ∂volume := by
      simpa only [smul_eq_mul] using hrightQ
    change (∫ z in Q, w (Φ z) * GKEK.spacetimeMomentumPartial φ i z ∂volume) =
      -∫ z in Q, ε * (Gw (Φ z)).ofLp i * φ z ∂volume
    rw [hleftQ, hrightQ']
    have hchain (z : ℝ × GKEK.Phase d) :
        GKEK.spacetimeMomentumPartial ψ i (Φ z) =
          ε⁻¹ * GKEK.spacetimeMomentumPartial φ i z := by
      simpa [ψ, Φ] using thermalRescaled_pullbackMomentumPartial
        x₀ σ ε hσ hε hε_le φ hφ.1 z i
    have hscale : ε ≠ 0 := ne_of_gt hε
    calc
      ∫ z in S, w (Φ z) * GKEK.spacetimeMomentumPartial φ i z ∂volume
          = ε * ∫ z in S,
              w (Φ z) * GKEK.spacetimeMomentumPartial ψ i (Φ z) ∂volume := by
              rw [← integral_const_mul]
              apply integral_congr_ae
              filter_upwards [] with z
              rw [hchain]
              field_simp [hscale]
      _ = ε * (c.toReal * ∫ y in P,
              w y * GKEK.spacetimeMomentumPartial ψ i y ∂volume) := by
              rw [← hleftCV]
      _ = ε * (c.toReal *
            (-∫ y in P, Gw y i * ψ y ∂volume)) := by rw [hderivP]
      _ = -(ε * ∫ z in S, Gw (Φ z) i * φ z ∂volume) := by
          rw [← hrightCV']
          simp
      _ = -∫ z in S, ε * (Gw (Φ z)).ofLp i * φ z ∂volume := by
          simp only [mul_assoc]
          change -(ε * ∫ z, (Gw (Φ z)).ofLp i * φ z ∂(volume.restrict S)) =
            -∫ z, ε * ((Gw (Φ z)).ofLp i * φ z) ∂(volume.restrict S)
          rw [integral_const_mul]

set_option linter.style.haveILetI false in
private theorem thermalRescaled_memLp_snd_compact {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Set (GKEK.Phase d)) (f : GKEK.Phase d → E)
    (hf : GKEK.LocallyMemLpOn volume D f)
    (S : Set (ℝ × GKEK.Phase d)) (hScompact : IsCompact S)
    (hSphase : Prod.snd '' S ⊆ D) :
    MemLp (fun z => f z.2) (2 : ℝ≥0∞) (volume.restrict S) := by
  classical
  let T : Set ℝ := Prod.fst '' S
  let P : Set (GKEK.Phase d) := Prod.snd '' S
  let μT : Measure ℝ := volume.restrict T
  let μP : Measure (GKEK.Phase d) := volume.restrict P
  have hTcompact : IsCompact T := hScompact.image continuous_fst
  have hPcompact : IsCompact P := hScompact.image continuous_snd
  have hPmem : MemLp f (2 : ℝ≥0∞) μP := hf P hPcompact hSphase
  have hTfinite : IsFiniteMeasure μT := by
    apply (isFiniteMeasure_restrict).2
    exact hTcompact.measure_lt_top.ne
  letI instThermalRescaledSndCompactFiniteTime : IsFiniteMeasure μT := hTfinite
  have hprod : MemLp (fun z : ℝ × GKEK.Phase d => f z.2)
      (2 : ℝ≥0∞) (μT.prod μP) := by
    exact hPmem.comp_snd μT
  have hsubset : S ⊆ T ×ˢ P := by
    rintro z hz
    exact ⟨⟨z, hz, rfl⟩, ⟨z, hz, rfl⟩⟩
  have hmeasure : volume.restrict S ≤ μT.prod μP := by
    rw [show μT.prod μP = (volume.prod volume).restrict (T ×ˢ P) by
      simp [μT, μP, Measure.prod_restrict]]
    exact Measure.restrict_mono hsubset le_rfl
  exact hprod.mono_measure hmeasure

set_option linter.style.haveILetI false in
private theorem thermalRescaled_liftStationaryWeakGradient {d : ℕ}
    (D : Set (GKEK.Phase d)) (hDopen : IsOpen D)
    (w : GKEK.Phase d → ℝ) (Gp : GKEK.Phase d → GKEK.Pos d)
    (hweak : GKEK.HasWeakMomentumGradientOn D w Gp) :
    GKEK.HasWeakMomentumGradientSpacetimeOn ((Set.univ : Set ℝ) ×ˢ D)
      (fun z => w z.2) (fun z => Gp z.2) := by
  classical
  rcases hweak with ⟨_, hGpmeas, hwlocal, hGplocal, hderiv⟩
  have hmeasure : (volume : Measure ℝ).prod (volume.restrict D) =
      (volume : Measure (ℝ × GKEK.Phase d)).restrict
        ((Set.univ : Set ℝ) ×ˢ D) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure ℝ))]
    rw [Measure.prod_restrict]
    rw [← Measure.volume_eq_prod]
  have hGmeas : AEStronglyMeasurable (fun z : ℝ × GKEK.Phase d => Gp z.2)
      (volume.restrict ((Set.univ : Set ℝ) ×ˢ D)) := by
    rw [← hmeasure]
    exact hGpmeas.comp_snd
  have hlocal :
      GKEK.LocallyMemLpOn volume ((Set.univ : Set ℝ) ×ˢ D) (fun z => w z.2) ∧
      GKEK.LocallyMemLpOn volume ((Set.univ : Set ℝ) ×ˢ D) (fun z => Gp z.2) := by
    constructor
    · intro S hScompact hSD
      apply thermalRescaled_memLp_snd_compact D w hwlocal S hScompact
      rintro x ⟨z, hzS, rfl⟩
      exact (hSD hzS).2
    · intro S hScompact hSD
      apply thermalRescaled_memLp_snd_compact D Gp hGplocal S hScompact
      rintro x ⟨z, hzS, rfl⟩
      exact (hSD hzS).2
  refine ⟨isOpen_univ.prod hDopen, hGmeas, hlocal.1, hlocal.2, ?_⟩
  intro φ hφ hφD i
  let S : Set (ℝ × GKEK.Phase d) := tsupport φ
  let T : Set ℝ := Prod.fst '' S
  let P : Set (GKEK.Phase d) := Prod.snd '' S
  let μT : Measure ℝ := volume.restrict T
  let μP : Measure (GKEK.Phase d) := volume.restrict P
  let μprod : Measure (ℝ × GKEK.Phase d) := μT.prod μP
  let fL : ℝ × GKEK.Phase d → ℝ := fun z => w z.2 *
    GKEK.spacetimeMomentumPartial φ i z
  let fR : ℝ × GKEK.Phase d → ℝ := fun z => Gp z.2 i * φ z
  have hScompact : IsCompact S := by
    simpa [S, HasCompactSupport] using hφ.2
  have hTcompact : IsCompact T := hScompact.image continuous_fst
  have hPcompact : IsCompact P := hScompact.image continuous_snd
  have hPsub : P ⊆ D := by
    rintro x ⟨z, hz, rfl⟩
    exact (hφD hz).2
  have hGpP : MemLp Gp (2 : ℝ≥0∞) μP := hGplocal P hPcompact hPsub
  have hwP : MemLp w (2 : ℝ≥0∞) μP := hwlocal P hPcompact hPsub
  have hTfinite : IsFiniteMeasure μT := by
    apply (isFiniteMeasure_restrict).2
    exact hTcompact.measure_lt_top.ne
  have hPfinite : IsFiniteMeasure μP := by
    apply (isFiniteMeasure_restrict).2
    exact hPcompact.measure_lt_top.ne
  letI instThermalRescaledStationaryTimeFinite : IsFiniteMeasure μT := hTfinite
  letI instThermalRescaledStationaryPhaseFinite : IsFiniteMeasure μP := hPfinite
  have hGpProd : MemLp (fun z : ℝ × GKEK.Phase d => Gp z.2)
      (2 : ℝ≥0∞) μprod := by
    exact hGpP.comp_snd μT
  have hwProd : MemLp (fun z : ℝ × GKEK.Phase d => w z.2)
      (2 : ℝ≥0∞) μprod := by
    exact hwP.comp_snd μT
  have hφsmooth : ContDiff ℝ ∞ φ := hφ.1
  have hφcont : Continuous φ := hφsmooth.continuous
  have hpartialCont := thermalRescaled_partial_continuous φ hφsmooth i
  have hpartialSupport := thermalRescaled_partial_tsupport_subset φ i
  have hpartialCompact : HasCompactSupport
      (fun z => GKEK.spacetimeMomentumPartial φ i z) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (by simpa [HasCompactSupport] using hφ.2)
    exact (subset_tsupport _).trans hpartialSupport
  have hpartialTop : MemLp (fun z => GKEK.spacetimeMomentumPartial φ i z)
      (⊤ : ℝ≥0∞) (volume.prod volume) :=
    hpartialCont.memLp_of_hasCompactSupport hpartialCompact
  have hφTop : MemLp φ (⊤ : ℝ≥0∞) (volume.prod volume) :=
    hφcont.memLp_of_hasCompactSupport hφ.2
  have hprodle : μprod ≤ volume.prod volume := by
    rw [show μprod = (volume.prod volume).restrict (T ×ˢ P) by
      simp [μprod, μT, μP, Measure.prod_restrict]]
    exact Measure.restrict_le_self
  have hpartialProd := hpartialTop.mono_measure hprodle
  have hφProd := hφTop.mono_measure hprodle
  have hGpCoordProd : MemLp (fun z : ℝ × GKEK.Phase d => Gp z.2 i)
      (2 : ℝ≥0∞) μprod := by
    have hcoord : MemLp (fun x => Gp x i) (2 : ℝ≥0∞) μP := by
      let L : GKEK.Pos d →L[ℝ] ℝ :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
      have h := hGpP.continuousLinearMap_comp L
      simpa [L, EuclideanSpace.proj, PiLp.proj_apply] using h
    exact hcoord.comp_snd μT
  haveI instThermalRescaledStationaryHolder :
      ENNReal.HolderTriple (2 : ℝ≥0∞) ⊤ 2 := ENNReal.HolderTriple.instInfty 2
  have hleftProductLp : MemLp fL (2 : ℝ≥0∞) μprod := by
    have h := hwProd.mul hpartialProd (r := (2 : ℝ≥0∞))
    change MemLp ((fun z => w z.2) *
      (fun z => GKEK.spacetimeMomentumPartial φ i z)) (2 : ℝ≥0∞) μprod
    exact h
  have hrightProductLp : MemLp fR (2 : ℝ≥0∞) μprod := by
    have h := hGpCoordProd.mul hφProd (r := (2 : ℝ≥0∞))
    change MemLp ((fun z => (Gp z.2).ofLp i) * φ) (2 : ℝ≥0∞) μprod
    exact h
  letI instThermalRescaledStationaryProductFinite : IsFiniteMeasure μprod := by
    infer_instance
  have hleftIntegrable : Integrable fL μprod :=
    memLp_one_iff_integrable.mp (hleftProductLp.mono_exponent (by norm_num))
  have hrightIntegrable : Integrable fR μprod :=
    memLp_one_iff_integrable.mp (hrightProductLp.mono_exponent (by norm_num))
  have hleftFubini := integral_prod fL hleftIntegrable
  have hrightFubini := integral_prod fR hrightIntegrable
  have hslice : ∀ t : ℝ,
      ∫ x in P, w x * GKEK.spacetimeMomentumPartial φ i (t, x) ∂volume =
        -∫ x in P, Gp x i * φ (t, x) ∂volume := by
    intro t
    let φt : GKEK.Phase d → ℝ := fun x => φ (t, x)
    have hφtSmooth : ContDiff ℝ ∞ φt := by
      change ContDiff ℝ ∞ (φ ∘ fun x : GKEK.Phase d => (t, x))
      exact hφsmooth.comp (by fun_prop)
    have hφtSupport : tsupport φt ⊆ P := by
      intro x hx
      have hmap := tsupport_comp_subset_preimage
        (f := fun x : GKEK.Phase d => (t, x)) φ (by fun_prop) hx
      exact ⟨(t, x), hmap, rfl⟩
    have hφtCompact : HasCompactSupport φt := by
      apply HasCompactSupport.of_support_subset_isCompact hPcompact
      exact (subset_tsupport _).trans hφtSupport
    have hφtD : tsupport φt ⊆ D := hφtSupport.trans hPsub
    have hphase := hderiv φt ⟨hφtSmooth, hφtCompact⟩ hφtD i
    have hleft : ∫ x in D, w x * GKEK.phaseMomentumPartial φt i x ∂volume =
        ∫ x in P, w x * GKEK.phaseMomentumPartial φt i x ∂volume :=
      MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        hDopen.measurableSet hPsub (by
          intro x hx
          have hnot : (t, x) ∉ tsupport φ := by
            intro hmem
            exact hx.2 ⟨(t, x), hmem, rfl⟩
          have hz := thermalRescaled_partial_zero_of_not_mem_tsupport φ (t, x) i hnot
          have hz' : GKEK.phaseMomentumPartial φt i x = 0 := by
            simpa [GKEK.phaseMomentumPartial, GKEK.spacetimeMomentumPartial, φt] using hz
          exact mul_eq_zero.mpr (Or.inr hz'))
    have hright : ∫ x in D, Gp x i * φt x ∂volume =
        ∫ x in P, Gp x i * φt x ∂volume :=
      MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        hDopen.measurableSet hPsub (by
          intro x hx
          have hnot : (t, x) ∉ tsupport φ := by
            intro hmem
            exact hx.2 ⟨(t, x), hmem, rfl⟩
          have hz : φ (t, x) = 0 := image_eq_zero_of_notMem_tsupport hnot
          simp [φt, hz])
    calc
      ∫ x in P, w x * GKEK.spacetimeMomentumPartial φ i (t, x) ∂volume =
          ∫ x in D, w x * GKEK.phaseMomentumPartial φt i x ∂volume := by
            symm
            simpa [φt, GKEK.phaseMomentumPartial, GKEK.spacetimeMomentumPartial] using hleft
      _ = -∫ x in D, (Gp x).ofLp i * φt x ∂volume := hphase
      _ = -∫ x in P, (Gp x).ofLp i * φ (t, x) ∂volume := by
            rw [hright]
  have hiter :
      (∫ t, ∫ x, fL (t, x) ∂μP ∂μT) =
        -(∫ t, ∫ x, fR (t, x) ∂μP ∂μT) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [] with t
    simpa [fL, fR, μP] using hslice t
  have hSdomain : S ⊆ (Set.univ : Set ℝ) ×ˢ D := hφD
  have hSTE : S ⊆ T ×ˢ P := by
    intro z hz
    exact ⟨⟨z, hz, rfl⟩, ⟨z, hz, rfl⟩⟩
  have hdomainmeas : MeasurableSet ((Set.univ : Set ℝ) ×ˢ D) :=
    (isOpen_univ.prod hDopen).measurableSet
  have hTEmeas : MeasurableSet (T ×ˢ P) := (hTcompact.isClosed.prod hPcompact.isClosed).measurableSet
  have hleftReduce : ∫ z in Set.univ ×ˢ D, fL z ∂(volume.prod volume) =
      ∫ z in S, fL z ∂(volume.prod volume) := by
    apply MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      hdomainmeas hSdomain
    intro z hz
    have hznot : z ∉ tsupport φ := hz.2
    simp [fL, thermalRescaled_partial_zero_of_not_mem_tsupport φ z i hznot]
  have hrightReduce : ∫ z in Set.univ ×ˢ D, fR z ∂(volume.prod volume) =
      ∫ z in S, fR z ∂(volume.prod volume) := by
    apply MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      hdomainmeas hSdomain
    intro z hz
    have hznot : z ∉ tsupport φ := hz.2
    simp [fR, image_eq_zero_of_notMem_tsupport hznot]
  have hleftTE : ∫ z in T ×ˢ P, fL z ∂(volume.prod volume) =
      ∫ z in S, fL z ∂(volume.prod volume) :=
    MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      hTEmeas hSTE (by
        intro z hz
        have hznot : z ∉ tsupport φ := by
          intro hmem
          exact hz.2 hmem
        simp [fL, thermalRescaled_partial_zero_of_not_mem_tsupport φ z i hznot])
  have hrightTE : ∫ z in T ×ˢ P, fR z ∂(volume.prod volume) =
      ∫ z in S, fR z ∂(volume.prod volume) :=
    MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      hTEmeas hSTE (by
        intro z hz
        have hznot : z ∉ tsupport φ := by
          intro hmem
          exact hz.2 hmem
        simp [fR, image_eq_zero_of_notMem_tsupport hznot])
  have hleftTrans : ∫ z in T ×ˢ P, fL z ∂(volume.prod volume) = ∫ z, fL z ∂μprod := by
    rw [← Measure.prod_restrict T P]
  have hrightTrans : ∫ z in T ×ˢ P, fR z ∂(volume.prod volume) = ∫ z, fR z ∂μprod := by
    rw [← Measure.prod_restrict T P]
  calc
    ∫ z in Set.univ ×ˢ D, fL z ∂(volume.prod volume) =
        ∫ z in T ×ˢ P, fL z ∂(volume.prod volume) := hleftReduce.trans hleftTE.symm
    _ = ∫ z, fL z ∂μprod := hleftTrans
    _ = ∫ t, ∫ x, fL (t, x) ∂μP ∂μT := by
          simpa [μprod] using hleftFubini
    _ = -(∫ t, ∫ x, fR (t, x) ∂μP ∂μT) := hiter
    _ = -(∫ z, fR z ∂μprod) := by
          congr 1
          simpa [μprod] using hrightFubini.symm
    _ = -(∫ z in T ×ˢ P, fR z ∂(volume.prod volume)) := by rw [hrightTrans]
    _ = -(∫ z in Set.univ ×ˢ D, fR z ∂(volume.prod volume)) :=
      congrArg Neg.neg (hrightTE.trans hrightReduce.symm)

private theorem thermalRescaled_memLp_locallyIntegrableOn {d : ℕ}
    (Q : Set (ℝ × GKEK.Phase d)) (f : ℝ × GKEK.Phase d → ℝ)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (hf : MemLp f p (volume.restrict Q)) :
    LocallyIntegrableOn f Q volume := by
  exact locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable hp)

private theorem thermalRescaled_boundedDrift_inner_locallyIntegrable {d : ℕ}
    (Q : Set (ℝ × GKEK.Phase d)) (B G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hQmeas : MeasurableSet Q)
    (hB : AEStronglyMeasurable B (volume.restrict Q))
    (hG : MemLp G (2 : ℝ≥0∞) (volume.restrict Q)) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ z ∈ Q, ‖B z‖ ≤ C) :
    LocallyIntegrableOn (fun z => inner ℝ (B z) (G z)) Q volume := by
  have hinner : MemLp (fun z => inner ℝ (B z) (G z)) (2 : ℝ≥0∞)
      (volume.restrict Q) := by
    apply (hG.norm.const_mul C).of_le
      (AEStronglyMeasurable.inner hB hG.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem hQmeas] with z hz
    calc
      ‖inner ℝ (B z) (G z)‖ ≤ ‖B z‖ * ‖G z‖ := norm_inner_le_norm _ _
      _ ≤ C * ‖G z‖ := by gcongr; exact hbound z hz
      _ = ‖C * ‖G z‖‖ := by rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC (norm_nonneg _))]
  exact thermalRescaled_memLp_locallyIntegrableOn Q _ 2 (by norm_num) hinner

private theorem thermalRescaled_gradient_measurable {d : ℕ} (U : GKEK.Pos d → ℝ) :
    Measurable (gradient U) := by
  unfold gradient
  fun_prop

private theorem thermalRescaled_drift_measurable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (x₀ : GKEK.Phase d) (σ ε γ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε) (hε_le : ε ≤ 1) :
    Measurable (fun z : ℝ × GKEK.Phase d =>
      σ • gradient U
        (GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le z).2.q -
      γ • (GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le z).2.p) := by
  let Φ := GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le
  have hqcont : Continuous (fun x : GKEK.Phase d => x.q) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d) x).1)
    fun_prop
  have hpcont : Continuous (fun x : GKEK.Phase d => x.p) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d) x).2)
    fun_prop
  have hqZ : Measurable (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    exact hqcont.measurable.comp measurable_snd
  have hpZ : Measurable (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    exact hpcont.measurable.comp measurable_snd
  have hΦ : Measurable Φ := by
    change Measurable (fun z : ℝ × GKEK.Phase d =>
      (ε * z.1, WithLp.toLp 2
        (x₀.q + (σ * ε * z.1) • x₀.p + (σ * ε ^ 2) • z.2.q,
          x₀.p + ε • z.2.p)))
    fun_prop
  have hq := hqcont.measurable.comp hΦ.snd
  have hp := hpcont.measurable.comp hΦ.snd
  exact (thermalRescaled_gradient_measurable U).comp hq |>.const_smul σ |>.sub
    (hp.const_smul γ)

private theorem thermalRescaled_kineticLocalIntegrability {d : ℕ}
    (U : GKEK.Pos d → ℝ) (x₀ : GKEK.Phase d) (σ ε γ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε) (hε_le : ε ≤ 1)
    (Q : Set (ℝ × GKEK.Phase d)) (hQopen : IsOpen Q) (Bstar : ℝ)
    (hBstar : 0 ≤ Bstar)
    (hB : ∀ z ∈ Q, ‖σ • gradient U
      (GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le z).2.q -
      γ • (GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le z).2.p‖ ≤ Bstar)
    (s : ℝ × GKEK.Phase d → ℝ)
    (hs : MemLp s (⊤ : ℝ≥0∞) (volume.restrict Q))
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : MemLp G (2 : ℝ≥0∞) (volume.restrict Q)) :
    LocallyIntegrableOn (fun z => inner ℝ
      (σ • gradient U
        (GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le z).2.q -
        γ • (GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le z).2.p)
      (G z)) Q volume ∧ LocallyIntegrableOn s Q volume := by
  let B : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    σ • gradient U
      (GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le z).2.q -
      γ • (GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le z).2.p
  have hBmeas : AEStronglyMeasurable B (volume.restrict Q) := by
    exact (thermalRescaled_drift_measurable U x₀ σ ε γ hσ hε hε_le).aestronglyMeasurable
  refine ⟨thermalRescaled_boundedDrift_inner_locallyIntegrable Q B G
      hQopen.measurableSet hBmeas hG Bstar hBstar hB, ?_⟩
  exact thermalRescaled_memLp_locallyIntegrableOn Q s ⊤ le_top hs

private theorem thermalRescaled_momentumSobolev_memLp {d : ℕ}
    (x₀ : GKEK.Phase d) (σ ε ℓ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε) (hε_le : ε ≤ 1) (hℓ : 0 < ℓ)
    (Q : Set (ℝ × GKEK.Phase d)) (hQ_open : IsOpen Q)
    (hQ_bounded : Bornology.IsBounded Q)
    (hQ_time : volume (Prod.fst '' Q) ≤ ENNReal.ofReal ℓ)
    (Ephase : Set (GKEK.Phase d)) (hEcompact : IsCompact Ephase)
    (hprojection : ∀ z ∈ Q,
      (GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le z).2 ∈ Ephase)
    (D : Set (GKEK.Phase d)) (hED : Ephase ⊆ D)
    (w : GKEK.Phase d → ℝ) (hSob : GKEK.MomentumSobolevOn D w) :
    ∃ Gp : GKEK.Phase d → GKEK.Pos d,
      GKEK.HasWeakMomentumGradientOn D w Gp ∧
      MemLp (fun z => w (GKEK.Internal.Wells.thermalRescaling
        x₀ σ ε hσ hε hε_le z).2) (2 : ℝ≥0∞) (volume.restrict Q) ∧
      MemLp (fun z => ε • Gp (GKEK.Internal.Wells.thermalRescaling
        x₀ σ ε hσ hε hε_le z).2) (2 : ℝ≥0∞) (volume.restrict Q) := by
  rcases hSob with ⟨Gp, hGp⟩
  rcases hGp with ⟨hDopen, hGmeas, hwlocal, hGlocal, hderiv⟩
  have hwE : MemLp w (2 : ℝ≥0∞) (volume.restrict Ephase) :=
    hwlocal Ephase hEcompact hED
  have hGE : MemLp Gp (2 : ℝ≥0∞) (volume.restrict Ephase) :=
    hGlocal Ephase hEcompact hED
  have hwQ := thermalRescaled_memLp_phase x₀ σ ε ℓ hσ hε hε_le hℓ Q
    hQ_open hQ_bounded hQ_time Ephase hprojection (2 : ℝ≥0∞) w hwE
  have hGQ := thermalRescaled_memLp_phase x₀ σ ε ℓ hσ hε hε_le hℓ Q
    hQ_open hQ_bounded hQ_time Ephase hprojection (2 : ℝ≥0∞) Gp hGE
  refine ⟨Gp, ?_, hwQ, ?_⟩
  · exact ⟨hDopen, hGmeas, hwlocal, hGlocal, hderiv⟩
  · change MemLp (ε • (fun z => Gp
      (GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le z).2))
      (2 : ℝ≥0∞) (volume.restrict Q)
    exact hGQ.const_smul ε

private theorem thermalRescaled_stationaryGradient_memLp {d : ℕ}
    (x₀ : GKEK.Phase d) (σ ε ℓ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε) (hε_le : ε ≤ 1) (hℓ : 0 < ℓ)
    (Q : Set (ℝ × GKEK.Phase d)) (hQ_open : IsOpen Q)
    (hQ_bounded : Bornology.IsBounded Q)
    (hQ_time : volume (Prod.fst '' Q) ≤ ENNReal.ofReal ℓ)
    (K' D : Set (GKEK.Phase d)) (hK'compact : IsCompact K') (hK'D : K' ⊆ D)
    (hprojection : ∀ z ∈ Q,
      (GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le z).2 ∈ K')
    (w : GKEK.Phase d → ℝ) (hSob : GKEK.MomentumSobolevOn D w) :
    ∃ G : ℝ × GKEK.Phase d → GKEK.Pos d,
      MemLp (fun z => w
        (GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le z).2)
        (2 : ℝ≥0∞) (volume.restrict Q) ∧
      MemLp G (2 : ℝ≥0∞) (volume.restrict Q) ∧
      GKEK.HasWeakMomentumGradientSpacetimeOn Q
        (fun z => w
          (GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le z).2) G := by
  obtain ⟨Gp, hweak, hwQ, hGQ⟩ := thermalRescaled_momentumSobolev_memLp
    x₀ σ ε ℓ hσ hε hε_le hℓ Q hQ_open hQ_bounded hQ_time K' hK'compact
    hprojection D hK'D w hSob
  let Φ := GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Continuous (fun z : ℝ × GKEK.Phase d =>
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d) z.2).1)
    fun_prop
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × GKEK.Phase d =>
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d) z.2).2)
    fun_prop
  have hΦcont : Continuous Φ := by
    change Continuous (fun z : ℝ × GKEK.Phase d =>
      (ε * z.1, WithLp.toLp 2
        (x₀.q + (σ * ε * z.1) • x₀.p + (σ * ε ^ 2) • z.2.q,
          x₀.p + ε • z.2.p)))
    fun_prop
  have hpreclosed : IsClosed {z : ℝ × GKEK.Phase d | (Φ z).2 ∈ K'} :=
    hK'compact.isClosed.preimage (continuous_snd.comp hΦcont)
  have hQpre : Q ⊆ {z : ℝ × GKEK.Phase d | (Φ z).2 ∈ K'} := by
    intro z hz
    exact hprojection z hz
  have hclosure : closure Q ⊆ {z : ℝ × GKEK.Phase d | (Φ z).2 ∈ K'} :=
    closure_minimal hQpre hpreclosed
  have hΦclosure : Φ '' closure Q ⊆ (Set.univ : Set ℝ) ×ˢ D := by
    rintro y ⟨z, hz, rfl⟩
    exact ⟨Set.mem_univ _, hK'D (hclosure hz)⟩
  have hlift := thermalRescaled_liftStationaryWeakGradient D
    hweak.1 w Gp hweak
  have htransport := thermalRescaled_spacetimeWeakGradient x₀ σ ε
    hσ hε hε_le Q hQ_open hQ_bounded (Set.univ ×ˢ D)
    (isOpen_univ.prod hweak.1) hΦclosure (fun z => w z.2)
    (fun z => Gp z.2) hlift
  refine ⟨fun z => ε • Gp (Φ z).2, hwQ, ?_, ?_⟩
  · change MemLp (ε • (fun z => Gp (Φ z).2)) (2 : ℝ≥0∞)
      (volume.restrict Q)
    exact hGQ
  · simpa [Φ] using htransport

/-- The common projection and drift bound for equation (eq:thermal-rescaled). The compact
projection, smallness threshold, and drift bound are fixed before the center, sign, and temperature.
-/
theorem thermal_rescaled_geometry {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (γ : ℝ) (hγ : 0 < γ)
    (K D : Set (GKEK.Phase d)) (hK : IsCompact K) (hKD : K ⊆ D)
    (hD_open : IsOpen D) (Q : Set (ℝ × GKEK.Phase d)) (hQ_open : IsOpen Q)
    (hQ_bounded : Bornology.IsBounded Q) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hQ_time : volume (Prod.fst '' Q) ≤ ENNReal.ofReal ℓ) :
    ∃ K' : Set (GKEK.Phase d), IsCompact K' ∧ K' ⊆ D ∧
      ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∃ (hε₁_le : ε₁ ≤ 1), ∃ Bstar : ℝ, 0 ≤ Bstar ∧
        ∀ x₀ ∈ K, ∀ σ : ℝ, ∀ hσ : σ = 1 ∨ σ = -1, ∀ ε : ℝ,
          ∀ hε : 0 < ε, ∀ hεsmall : ε ≤ ε₁, ∀ z ∈ Q,
            let Φ := GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε
              (le_trans hεsmall hε₁_le);
            let B : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
              σ • gradient U (Φ z).2.q - γ • (Φ z).2.p;
            (Φ z).2 ∈ K' ∧ ‖B z‖ ≤ Bstar := by
  classical
  obtain ⟨K₀, hK₀compact, hK₀sub, ε₁, hε₁, hε₁le, hprojection⟩ :=
    thermal_projection K D hK hKD hD_open Q hQ_open hQ_bounded ℓ hℓ hQ_time
  have hqcont : Continuous (fun x : GKEK.Phase d => x.q) := by
    change Continuous (fun x : GKEK.Phase d =>
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d) x).1)
    fun_prop
  let Kq : Set (GKEK.Pos d) := GKEK.Phase.q '' K₀
  have hKq : IsCompact Kq := hK₀compact.image hqcont
  obtain ⟨Cq, hCq, hgrad⟩ := thermalRescaled_gradientBound U hU_lip Kq hKq
  obtain ⟨Cp, hCp, hpBound⟩ := thermalRescaled_phaseMomentumBound K₀ hK₀compact
  let Bstar : ℝ := Cq + γ * Cp
  have hBstar : 0 ≤ Bstar := by
    dsimp [Bstar]
    positivity
  refine ⟨K₀, hK₀compact, hK₀sub, ε₁, hε₁, hε₁le, Bstar, hBstar, ?_⟩
  intro x₀ hx₀ σ hσ ε hε hεsmall z hz
  dsimp
  let Φ := GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε
    (le_trans hεsmall hε₁le)
  have hphase : (Φ z).2 ∈ K₀ := hprojection x₀ hx₀ σ hσ ε hε hεsmall z hz
  refine ⟨hphase, ?_⟩
  have hgrad' : ‖gradient U (Φ z).2.q‖ ≤ Cq := hgrad _ ⟨(Φ z).2, hphase, rfl⟩
  have hp : ‖(Φ z).2.p‖ ≤ Cp := hpBound _ hphase
  have hσabs : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
  calc
    ‖σ • gradient U (Φ z).2.q - γ • (Φ z).2.p‖ ≤
        ‖σ • gradient U (Φ z).2.q‖ + ‖γ • (Φ z).2.p‖ := norm_sub_le _ _
    _ = |σ| * ‖gradient U (Φ z).2.q‖ + |γ| * ‖(Φ z).2.p‖ := by simp [norm_smul]
    _ ≤ Cq + γ * Cp := by rw [hσabs, abs_of_pos hγ]; nlinarith
    _ = Bstar := rfl

set_option linter.style.haveILetI false in
private theorem thermalRescaled_stationaryLiftLocalBounded {d : ℕ}
    (D : Set (GKEK.Phase d))
    (g : GKEK.Phase d → ℝ)
    (hg : GKEK.LocallyEssentiallyBoundedOn volume D g) :
    GKEK.LocallyEssentiallyBoundedOn volume
      ((Set.univ : Set ℝ) ×ˢ D) (fun z : ℝ × GKEK.Phase d => g z.2) := by
  intro C hC hCO
  let T : Set ℝ := Prod.fst '' C
  let P : Set (GKEK.Phase d) := Prod.snd '' C
  have hTcompact : IsCompact T := hC.image continuous_fst
  have hPcompact : IsCompact P := hC.image continuous_snd
  have hPD : P ⊆ D := by
    rintro x ⟨z, hz, rfl⟩
    exact (hCO hz).2
  have hgP : MemLp g (⊤ : ℝ≥0∞) (volume.restrict P) := hg P hPcompact hPD
  have hTfinite : IsFiniteMeasure (volume.restrict T) := by
    apply (isFiniteMeasure_restrict).2
    exact hTcompact.measure_lt_top.ne
  letI instThermalRescaledStationaryLiftFiniteTime :
      IsFiniteMeasure (volume.restrict T) := hTfinite
  have hprod : MemLp (fun z : ℝ × GKEK.Phase d => g z.2) (⊤ : ℝ≥0∞)
      ((volume.restrict T).prod (volume.restrict P)) := hgP.comp_snd (volume.restrict T)
  have hsubset : C ⊆ T ×ˢ P := by
    rintro z hz
    exact ⟨⟨z, hz, rfl⟩, ⟨z, hz, rfl⟩⟩
  have hmeasure : volume.restrict C ≤
      (volume.restrict T).prod (volume.restrict P) := by
    rw [show (volume.restrict T).prod (volume.restrict P) =
        (volume.prod volume).restrict (T ×ˢ P) by
      simp [Measure.prod_restrict]]
    exact Measure.restrict_mono hsubset le_rfl
  exact hprod.mono_measure hmeasure

set_option linter.unusedVariables false in
/-- Equation (eq:thermal-rescaled). One compact phase set, temperature threshold, and drift bound
work for every centre and both operator directions; the three weak-form conclusions use the same
pulled-back momentum-gradient witness. -/
theorem thermal_rescaled_equation {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (γ : ℝ) (hγ : 0 < γ)
    (K D : Set (GKEK.Phase d)) (hK : IsCompact K) (hKD : K ⊆ D)
    (hD_open : IsOpen D) (Q : Set (ℝ × GKEK.Phase d)) (hQ_open : IsOpen Q)
    (hQ_bounded : Bornology.IsBounded Q) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hQ_time : volume (Prod.fst '' Q) ≤ ENNReal.ofReal ℓ) :
    ∃ K' : Set (GKEK.Phase d), IsCompact K' ∧ K' ⊆ D ∧
      ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∃ hε₁_le : ε₁ ≤ 1, ∃ Bstar : ℝ, 0 ≤ Bstar ∧
        ∀ x₀ ∈ K, ∀ direction : GKEK.KineticOperatorDirection,
          ∀ σ : ℝ, ∀ hσ : σ = 1 ∨ σ = -1,
          ∀ hdir : (direction = .forward ∧ σ = -1) ∨
            (direction = .adjoint ∧ σ = 1),
          ∀ ε : ℝ, ∀ hε : 0 < ε, ∀ hsmall : ε ≤ ε₁,
            let Φ := GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε
              (le_trans hsmall hε₁_le)
            let B : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
              σ • gradient U (Φ z).2.q - γ • (Φ z).2.p
            (∀ z ∈ Q, (Φ z).2 ∈ K') ∧
            (∀ᵐ z ∂(volume.restrict Q), ‖B z‖ ≤ Bstar) ∧
            (∀ w g : GKEK.Phase d → ℝ,
              GKEK.MomentumSobolevOn D w →
              GKEK.LocallyEssentiallyBoundedOn volume D g →
              GKEK.WeakNegativeGeneratorEquationOn direction D U γ ε w g →
              ∃ G : ℝ × GKEK.Phase d → GKEK.Pos d,
                MemLp (fun z => w (Φ z).2) (2 : ℝ≥0∞) (volume.restrict Q) ∧
                MemLp G (2 : ℝ≥0∞) (volume.restrict Q) ∧
                GKEK.KineticLocalWeakEquation Q γ 1 B
                  (fun z => ε * g (Φ z).2) (fun z => w (Φ z).2) G) ∧
            (∀ w g : GKEK.Phase d → ℝ,
              GKEK.MomentumSobolevOn D w →
              GKEK.LocallyEssentiallyBoundedOn volume D g →
              (∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ D →
                (∀ x, 0 ≤ φ x) →
                ∫ x in D, w x *
                  (-GKEK.phaseLebesgueAdjointFor direction U γ ε φ x) ∂volume ≤
                  ∫ x in D, g x * φ x ∂volume) →
              ∃ G : ℝ × GKEK.Phase d → GKEK.Pos d,
                MemLp (fun z => w (Φ z).2) (2 : ℝ≥0∞) (volume.restrict Q) ∧
                MemLp G (2 : ℝ≥0∞) (volume.restrict Q) ∧
                GKEK.WeakSubsolutionWithGradient Q
                  (fun _ => γ • ContinuousLinearMap.id ℝ (GKEK.Pos d)) B
                  (fun z => ε * g (Φ z).2) (fun z => w (Φ z).2) G) ∧
            ∀ Dst : Set (ℝ × GKEK.Phase d), IsOpen Dst →
              ∀ hΦclosureQ : Φ '' closure Q ⊆ Dst,
              ∀ w g : ℝ × GKEK.Phase d → ℝ,
              ∀ Gw : ℝ × GKEK.Phase d → GKEK.Pos d,
              GKEK.HasWeakMomentumGradientSpacetimeOn Dst w Gw →
              GKEK.LocallyEssentiallyBoundedOn (volume.prod volume) Dst g →
              (∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ Dst →
                (∀ z, 0 ≤ φ z) →
                ∫ z in Dst, w z *
                  (-dT φ z - GKEK.spacetimeLebesgueAdjointFor direction U γ ε φ z)
                    ∂(volume.prod volume) ≤
                  ∫ z in Dst, g z * φ z ∂(volume.prod volume)) →
              let Z : ℝ × GKEK.Phase d → ℝ := fun z => w (Φ z)
              let G : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => ε • Gw (Φ z)
              MemLp Z (2 : ℝ≥0∞) (volume.restrict Q) ∧
                MemLp G (2 : ℝ≥0∞) (volume.restrict Q) ∧
                GKEK.WeakSubsolutionWithGradient Q
                  (fun _ => γ • ContinuousLinearMap.id ℝ (GKEK.Pos d)) B
                  (fun z => ε * g (Φ z)) Z G := by
  classical
  obtain ⟨K', hK'compact, hK'D, ε₁, hε₁pos, hε₁_le, Bstar, hBstar,
      hgeometry⟩ := thermal_rescaled_geometry U hU_lip γ hγ K D hK hKD hD_open
        Q hQ_open hQ_bounded ℓ hℓ hQ_time
  refine ⟨K', hK'compact, hK'D, ε₁, hε₁pos, hε₁_le, Bstar, hBstar, ?_⟩
  intro x₀ hx₀ direction σ hσ hdir ε hε hsmall
  dsimp only
  let Φ := GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε
    (le_trans hsmall hε₁_le)
  let B : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    σ • gradient U (Φ z).2.q - γ • (Φ z).2.p
  have hgeom : ∀ z ∈ Q, (Φ z).2 ∈ K' ∧ ‖B z‖ ≤ Bstar := by
    simpa [Φ, B] using hgeometry x₀ hx₀ σ hσ ε hε hsmall
  have hprojection : ∀ z ∈ Q, (Φ z).2 ∈ K' := fun z hz => (hgeom z hz).1
  have hBbound : ∀ z ∈ Q, ‖B z‖ ≤ Bstar := fun z hz => (hgeom z hz).2
  have hBae : ∀ᵐ z ∂(volume.restrict Q), ‖B z‖ ≤ Bstar := by
    filter_upwards [ae_restrict_mem hQ_open.measurableSet] with z hz
    exact hBbound z hz
  have hσne : σ ≠ 0 := by
    rcases hσ with hσ | hσ <;> simp [hσ]
  have hσεne : σ * ε ^ 2 ≠ 0 := mul_ne_zero hσne (pow_ne_zero 2 hε.ne')
  let c : ℝ≥0∞ := ENNReal.ofReal ε⁻¹ *
    thermalRescaled_affinePosScale d (σ * ε ^ 2) *
    thermalRescaled_affinePosScale d ε
  have hcpos : 0 < c := by
    have ht : 0 < ENNReal.ofReal ε⁻¹ := ENNReal.ofReal_pos.mpr (inv_pos.mpr hε)
    have hq : 0 < thermalRescaled_affinePosScale d (σ * ε ^ 2) := by
      unfold thermalRescaled_affinePosScale
      apply ENNReal.ofReal_pos.mpr
      exact abs_pos.mpr (inv_ne_zero (pow_ne_zero d hσεne))
    have hp : 0 < thermalRescaled_affinePosScale d ε := by
      unfold thermalRescaled_affinePosScale
      apply ENNReal.ofReal_pos.mpr
      exact abs_pos.mpr (inv_ne_zero (pow_ne_zero d hε.ne'))
    dsimp [c]
    exact ENNReal.mul_pos (ENNReal.mul_pos ht.ne' hq.ne').ne' hp.ne'
  have hcTop : c ≠ ⊤ := by
    dsimp [c]
    apply ENNReal.mul_ne_top
    · apply ENNReal.mul_ne_top
      · exact ENNReal.ofReal_ne_top
      · simp [thermalRescaled_affinePosScale]
    · simp [thermalRescaled_affinePosScale]
  have hc : 0 < c.toReal := ENNReal.toReal_pos hcpos.ne' hcTop
  have hqcont : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Continuous (fun z : ℝ × GKEK.Phase d =>
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d) z.2).1)
    fun_prop
  have hpcont : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × GKEK.Phase d =>
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d) z.2).2)
    fun_prop
  have hΦcont : Continuous Φ := by
    change Continuous (fun z : ℝ × GKEK.Phase d =>
      (ε * z.1, WithLp.toLp 2
        (x₀.q + (σ * ε * z.1) • x₀.p + (σ * ε ^ 2) • z.2.q,
          x₀.p + ε • z.2.p)))
    fun_prop
  have hΦmeas : Measurable Φ := hΦcont.measurable
  refine ⟨hprojection, hBae, ?_, ?_, ?_⟩
  · intro w g hSob hg hEq
    obtain ⟨G, hZmem, hGmem, hweakQ⟩ := thermalRescaled_stationaryGradient_memLp
      x₀ σ ε ℓ hσ hε (le_trans hsmall hε₁_le) hℓ Q hQ_open hQ_bounded hQ_time
      K' D hK'compact hK'D hprojection w hSob
    have hsourceMem := thermalRescaled_locallyBoundedPullback x₀ σ ε ℓ hσ hε
      (le_trans hsmall hε₁_le) hℓ Q hQ_open hQ_bounded hQ_time K' hK'compact
      hprojection D hK'D g hg
    have hLI := thermalRescaled_kineticLocalIntegrability U x₀ σ ε γ hσ hε
      (le_trans hsmall hε₁_le) Q hQ_open Bstar hBstar hBbound
      (fun z => ε * g (Φ z).2) hsourceMem G hGmem
    rcases hSob with ⟨Gp, hGp⟩
    rcases hGp with ⟨_, _, hwlocal, _, _⟩
    rcases hEq with ⟨_, _, _, hEqTest⟩
    let O : Set (ℝ × GKEK.Phase d) := (Set.univ : Set ℝ) ×ˢ D
    let wO : ℝ × GKEK.Phase d → ℝ := fun z => w z.2
    let gO : ℝ × GKEK.Phase d → ℝ := fun z => g z.2
    have hwO : GKEK.LocallyMemLpOn volume O wO := by
      intro S hScompact hSO
      have hSD : Prod.snd '' S ⊆ D := by
        rintro x ⟨z, hz, rfl⟩
        exact (hSO hz).2
      exact thermalRescaled_memLp_snd_compact D w hwlocal S hScompact hSD
    have hgO : GKEK.LocallyEssentiallyBoundedOn volume O gO := by
      simpa [O, gO] using thermalRescaled_stationaryLiftLocalBounded D g hg
    refine ⟨G, hZmem, hGmem, hweakQ, hLI.1, hLI.2, ?_⟩
    intro φ hφ hφQ
    let ψ : ℝ × GKEK.Phase d → ℝ := fun y => φ (Φ.symm y)
    have hφcompact : IsCompact (tsupport φ) := by
      simpa [HasCompactSupport] using hφ.2
    have hpull := thermalRescaled_pullbackTest x₀ σ ε hσ hε
      (le_trans hsmall hε₁_le) φ hφ
    have hψtest : GKEK.IsSmoothCompactTimePhaseTest ψ := by
      simpa [ψ, Φ] using hpull.1
    have hψsupport : tsupport ψ = Φ '' tsupport φ := by
      simpa [ψ, Φ] using hpull.2
    have hψO : tsupport ψ ⊆ O := by
      rw [hψsupport]
      rintro y ⟨z, hz, rfl⟩
      exact ⟨Set.mem_univ _, hK'D (hprojection z (hφQ hz))⟩
    let lhs : ℝ → ℝ := fun t =>
      ∫ x in D, w x * (-GKEK.phaseLebesgueAdjointFor direction U γ ε
        (fun y => ψ (t, y)) x) ∂volume
    let rhs : ℝ → ℝ := fun t => ∫ x in D, g x * ψ (t, x) ∂volume
    have hSlices := thermal_stationary_test_slices direction U hU_lip γ ε hγ hε
      D hD_open w g hwlocal hg ψ hψtest hψO
    rcases hSlices with ⟨hslice, hlhs, hrhs, hleft, hright⟩
    have htime : (∫ t, lhs t) = ∫ t, rhs t := by
      apply integral_congr_ae
      filter_upwards with t
      exact hEqTest (fun y => ψ (t, y)) (hslice t).1 (hslice t).2
    have hleft' : (∫ z in O, wO z *
        (-GKEK.dT ψ z - GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ z)
          ∂volume) = ∫ t, lhs t := by
      simpa only [O, wO, lhs, Measure.volume_eq_prod] using hleft
    have hright' : (∫ z in O, gO z * ψ z ∂volume) = ∫ t, rhs t := by
      simpa only [O, gO, rhs, Measure.volume_eq_prod] using hright
    have hphysical : (∫ z in O, wO z *
        (-GKEK.dT ψ z - GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ z)
          ∂volume) = ∫ z in O, gO z * ψ z ∂volume := by
      calc
        _ = ∫ t, lhs t := hleft'
        _ = ∫ t, rhs t := htime
        _ = _ := hright'.symm
    have hmap : Measure.map Φ (volume.restrict (tsupport φ)) =
        c • volume.restrict (Φ '' tsupport φ) := by
      simpa [Φ, c, mul_assoc] using
        thermalRescaled_map_restrict x₀ σ ε hσ hε (le_trans hsmall hε₁_le)
          (tsupport φ) hφcompact
    have hflux := thermal_rescaled_flux_pairing U hU_lip γ hγ x₀ direction σ ε
      hσ hdir hε (le_trans hsmall hε₁_le) Q O (isOpen_univ.prod hD_open)
      wO gO G hwO hgO φ hφ hφQ c hc hweakQ
      hΦmeas hψtest hψsupport hψO hmap
    have hfluxzero :
        -(∫ z in Q, (w (Φ z).2) * GKEK.kineticTransport φ z ∂volume) +
          γ * (∫ z in Q, inner ℝ (G z) (GKEK.gradP φ z) ∂volume) -
          (∫ z in Q,
            (inner ℝ (B z) (G z) + ε * g (Φ z).2) * φ z ∂volume) = 0 := by
      have hscaled : (ε * c.toReal) *
          ((∫ z in O, wO z *
            (-GKEK.dT ψ z -
              GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ z) ∂volume) -
           (∫ z in O, gO z * ψ z ∂volume)) = 0 := by
        rw [hphysical]
        ring
      rw [← hflux]
      exact hscaled
    calc
      -∫ z in Q, (w (Φ z).2) * GKEK.kineticTransport φ z ∂volume =
          (-(∫ z in Q, (w (Φ z).2) * GKEK.kineticTransport φ z ∂volume) +
            γ * (∫ z in Q, inner ℝ (G z) (GKEK.gradP φ z) ∂volume) -
            (∫ z in Q,
              (inner ℝ (B z) (G z) + ε * g (Φ z).2) * φ z ∂volume)) -
            γ * (∫ z in Q, inner ℝ (G z) (GKEK.gradP φ z) ∂volume) +
            (∫ z in Q,
              (inner ℝ (B z) (G z) + ε * g (Φ z).2) * φ z ∂volume) := by ring
      _ = 0 - γ * (∫ z in Q, inner ℝ (G z) (GKEK.gradP φ z) ∂volume) +
            (∫ z in Q,
              (inner ℝ (B z) (G z) + ε * g (Φ z).2) * φ z ∂volume) := by
              rw [hfluxzero]
      _ = -γ * 1 * (∫ z in Q, inner ℝ (G z) (GKEK.gradP φ z) ∂volume) +
            (∫ z in Q,
              (inner ℝ (B z) (G z) + ε * g (Φ z).2) * φ z ∂volume) := by ring
  · intro w g hSob hg hSub
    obtain ⟨G, hZmem, hGmem, hweakQ⟩ := thermalRescaled_stationaryGradient_memLp
      x₀ σ ε ℓ hσ hε (le_trans hsmall hε₁_le) hℓ Q hQ_open hQ_bounded hQ_time
      K' D hK'compact hK'D hprojection w hSob
    rcases hSob with ⟨Gp, hGp⟩
    rcases hGp with ⟨_, _, hwlocal, _, _⟩
    let O : Set (ℝ × GKEK.Phase d) := (Set.univ : Set ℝ) ×ˢ D
    let wO : ℝ × GKEK.Phase d → ℝ := fun z => w z.2
    let gO : ℝ × GKEK.Phase d → ℝ := fun z => g z.2
    have hwO : GKEK.LocallyMemLpOn volume O wO := by
      intro S hScompact hSO
      have hSD : Prod.snd '' S ⊆ D := by
        rintro x ⟨z, hz, rfl⟩
        exact (hSO hz).2
      exact thermalRescaled_memLp_snd_compact D w hwlocal S hScompact hSD
    have hgO : GKEK.LocallyEssentiallyBoundedOn volume O gO := by
      simpa [O, gO] using thermalRescaled_stationaryLiftLocalBounded D g hg
    refine ⟨G, hZmem, hGmem, hweakQ, ?_⟩
    intro φ hφ hφD hφnonneg
    let ψ : ℝ × GKEK.Phase d → ℝ := fun y => φ (Φ.symm y)
    have hφcompact : IsCompact (tsupport φ) := by
      simpa [HasCompactSupport] using hφ.2
    have hpull := thermalRescaled_pullbackTest x₀ σ ε hσ hε
      (le_trans hsmall hε₁_le) φ hφ
    have hψtest : GKEK.IsSmoothCompactTimePhaseTest ψ := by
      simpa [ψ, Φ] using hpull.1
    have hψsupport : tsupport ψ = Φ '' tsupport φ := by
      simpa [ψ, Φ] using hpull.2
    have hψO : tsupport ψ ⊆ O := by
      rw [hψsupport]
      rintro y ⟨z, hz, rfl⟩
      exact ⟨Set.mem_univ _, hK'D (hprojection z (hφD hz))⟩
    have hψnonneg : ∀ z, 0 ≤ ψ z := by
      intro z
      exact hφnonneg (Φ.symm z)
    let lhs : ℝ → ℝ := fun t =>
      ∫ x in D, w x * (-GKEK.phaseLebesgueAdjointFor direction U γ ε
        (fun y => ψ (t, y)) x) ∂volume
    let rhs : ℝ → ℝ := fun t => ∫ x in D, g x * ψ (t, x) ∂volume
    have hSlices := thermal_stationary_test_slices direction U hU_lip γ ε hγ hε
      D hD_open w g hwlocal hg ψ hψtest hψO
    rcases hSlices with ⟨hslice, hlhs, hrhs, hleft, hright⟩
    have htime : (∫ t, lhs t) ≤ ∫ t, rhs t := by
      apply integral_mono_ae hlhs hrhs
      filter_upwards with t
      exact hSub (fun y => ψ (t, y)) (hslice t).1 (hslice t).2
        (fun y => hψnonneg (t, y))
    have hleft' : (∫ z in O, wO z *
        (-GKEK.dT ψ z - GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ z)
          ∂volume) = ∫ t, lhs t := by
      simpa only [O, wO, lhs, Measure.volume_eq_prod] using hleft
    have hright' : (∫ z in O, gO z * ψ z ∂volume) = ∫ t, rhs t := by
      simpa only [O, gO, rhs, Measure.volume_eq_prod] using hright
    have hphysical : (∫ z in O, wO z *
        (-GKEK.dT ψ z - GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ z)
          ∂volume) ≤ ∫ z in O, gO z * ψ z ∂volume := by
      calc
        _ = ∫ t, lhs t := hleft'
        _ ≤ ∫ t, rhs t := htime
        _ = _ := hright'.symm
    have hmap : Measure.map Φ (volume.restrict (tsupport φ)) =
        c • volume.restrict (Φ '' tsupport φ) := by
      simpa [Φ, c, mul_assoc] using
        thermalRescaled_map_restrict x₀ σ ε hσ hε (le_trans hsmall hε₁_le)
          (tsupport φ) hφcompact
    have hflux := thermal_rescaled_flux_pairing U hU_lip γ hγ x₀ direction σ ε
      hσ hdir hε (le_trans hsmall hε₁_le) Q O (isOpen_univ.prod hD_open)
      wO gO G hwO hgO φ hφ hφD c hc hweakQ
      hΦmeas hψtest hψsupport hψO hmap
    have hscaled : (ε * c.toReal) *
        ((∫ z in O, wO z *
          (-GKEK.dT ψ z -
            GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ z) ∂volume) -
         (∫ z in O, gO z * ψ z ∂volume)) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos (le_of_lt (mul_pos hε hc))
      exact sub_nonpos.mpr hphysical
    have hfluxle :
        -(∫ z in Q, (w (Φ z).2) * GKEK.kineticTransport φ z ∂volume) +
          γ * (∫ z in Q, inner ℝ (G z) (GKEK.gradP φ z) ∂volume) -
          (∫ z in Q,
            (inner ℝ (B z) (G z) + ε * g (Φ z).2) * φ z ∂volume) ≤ 0 := by
      rw [← hflux]
      exact hscaled
    have hAint :
        (∫ z in Q, inner ℝ
          ((γ • ContinuousLinearMap.id ℝ (GKEK.Pos d)) (G z))
          (GKEK.gradP φ z) ∂volume) =
          γ * (∫ z in Q, inner ℝ (G z) (GKEK.gradP φ z) ∂volume) := by
      simp [inner_smul_left, integral_const_mul]
    calc
      -∫ z in Q, (w (Φ z).2) * GKEK.kineticTransport φ z ∂volume =
          (-(∫ z in Q, (w (Φ z).2) * GKEK.kineticTransport φ z ∂volume) +
            γ * (∫ z in Q, inner ℝ (G z) (GKEK.gradP φ z) ∂volume) -
            (∫ z in Q,
              (inner ℝ (B z) (G z) + ε * g (Φ z).2) * φ z ∂volume)) -
            γ * (∫ z in Q, inner ℝ (G z) (GKEK.gradP φ z) ∂volume) +
            (∫ z in Q,
              (inner ℝ (B z) (G z) + ε * g (Φ z).2) * φ z ∂volume) := by ring
      _ ≤ 0 - γ * (∫ z in Q, inner ℝ (G z) (GKEK.gradP φ z) ∂volume) +
            (∫ z in Q,
              (inner ℝ (B z) (G z) + ε * g (Φ z).2) * φ z ∂volume) := by
              nlinarith [hfluxle]
      _ = -∫ z in Q, inner ℝ
            ((γ • ContinuousLinearMap.id ℝ (GKEK.Pos d)) (G z))
            (GKEK.gradP φ z) ∂volume +
          ∫ z in Q,
            (inner ℝ (B z) (G z) + ε * g (Φ z).2) * φ z ∂volume := by
              rw [hAint]
              ring
  · intro Dst hDst_open hΦclosureQ w g Gw hweak hg hineq
    have hmem := thermalRescaled_spacetimeSobolev_memLp x₀ σ ε hσ hε
      (le_trans hsmall hε₁_le) Q hQ_open hQ_bounded Dst hDst_open
      hΦclosureQ w Gw hweak
    have hweakQ := thermalRescaled_spacetimeWeakGradient x₀ σ ε hσ hε
      (le_trans hsmall hε₁_le) Q hQ_open hQ_bounded Dst hDst_open
      hΦclosureQ w Gw hweak
    have hwlocal : GKEK.LocallyMemLpOn volume Dst w := hweak.2.2.1
    have hgbound : GKEK.LocallyEssentiallyBoundedOn volume Dst g := by
      simpa only [Measure.volume_eq_prod] using hg
    refine ⟨?_, ?_, ?_⟩
    · simpa [Φ] using hmem.1
    · simpa [Φ] using hmem.2
    · refine ⟨hweakQ, ?_⟩
      intro φ hφ hφQ hφnonneg
      let ψ : ℝ × GKEK.Phase d → ℝ := fun y => φ (Φ.symm y)
      have hφcompact : IsCompact (tsupport φ) := by
        simpa [HasCompactSupport] using hφ.2
      have hpull := thermalRescaled_pullbackTest x₀ σ ε hσ hε
        (le_trans hsmall hε₁_le) φ hφ
      have hψtest : GKEK.IsSmoothCompactTimePhaseTest ψ := by
        simpa [ψ, Φ] using hpull.1
      have hψsupport : tsupport ψ = Φ '' tsupport φ := by
        simpa [ψ, Φ] using hpull.2
      have hψO : tsupport ψ ⊆ Dst := by
        rw [hψsupport]
        rintro y ⟨z, hz, rfl⟩
        apply hΦclosureQ
        exact ⟨z, subset_closure (hφQ hz), rfl⟩
      have hψnonneg : ∀ z, 0 ≤ ψ z := by
        intro z
        exact hφnonneg (Φ.symm z)
      have hphysical :
          (∫ y in Dst, w y *
            (-GKEK.dT ψ y -
              GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ y) ∂volume) ≤
          ∫ y in Dst, g y * ψ y ∂volume := by
        simpa only [Measure.volume_eq_prod] using
          hineq ψ hψtest hψO hψnonneg
      have hmap : Measure.map Φ (volume.restrict (tsupport φ)) =
          c • volume.restrict (Φ '' tsupport φ) := by
        simpa [Φ, c, mul_assoc] using
          thermalRescaled_map_restrict x₀ σ ε hσ hε (le_trans hsmall hε₁_le)
            (tsupport φ) hφcompact
      have hflux := thermal_rescaled_flux_pairing U hU_lip γ hγ x₀ direction σ ε
        hσ hdir hε (le_trans hsmall hε₁_le) Q Dst hDst_open w g
        (fun z => ε • Gw (Φ z))
        hwlocal hgbound φ hφ hφQ c hc (by simpa [Φ] using hweakQ)
        hΦmeas hψtest hψsupport hψO hmap
      have hscaled : (ε * c.toReal) *
          ((∫ y in Dst, w y *
            (-GKEK.dT ψ y -
              GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ y) ∂volume) -
           (∫ y in Dst, g y * ψ y ∂volume)) ≤ 0 := by
        apply mul_nonpos_of_nonneg_of_nonpos (le_of_lt (mul_pos hε hc))
        exact sub_nonpos.mpr hphysical
      have hfluxle :
          -(∫ z in Q, (w (Φ z)) * GKEK.kineticTransport φ z ∂volume) +
            γ * (∫ z in Q, inner ℝ (ε • Gw (Φ z))
              (GKEK.gradP φ z) ∂volume) -
            (∫ z in Q,
              (inner ℝ (B z) (ε • Gw (Φ z)) + ε * g (Φ z)) * φ z ∂volume) ≤ 0 := by
        rw [← hflux]
        exact hscaled
      have hAint :
          (∫ z in Q, inner ℝ
            ((γ • ContinuousLinearMap.id ℝ (GKEK.Pos d)) (ε • Gw (Φ z)))
            (GKEK.gradP φ z) ∂volume) =
            γ * (∫ z in Q, inner ℝ (ε • Gw (Φ z))
              (GKEK.gradP φ z) ∂volume) := by
        simp [inner_smul_left, integral_const_mul]
        ring
      calc
        -∫ z in Q, (w (Φ z)) * GKEK.kineticTransport φ z ∂volume =
            (-(∫ z in Q, (w (Φ z)) * GKEK.kineticTransport φ z ∂volume) +
              γ * (∫ z in Q, inner ℝ (ε • Gw (Φ z))
                (GKEK.gradP φ z) ∂volume) -
              (∫ z in Q,
                (inner ℝ (B z) (ε • Gw (Φ z)) + ε * g (Φ z)) * φ z ∂volume)) -
              γ * (∫ z in Q, inner ℝ (ε • Gw (Φ z))
                (GKEK.gradP φ z) ∂volume) +
              (∫ z in Q,
                (inner ℝ (B z) (ε • Gw (Φ z)) + ε * g (Φ z)) * φ z ∂volume) := by ring
        _ ≤ 0 - γ * (∫ z in Q, inner ℝ (ε • Gw (Φ z))
              (GKEK.gradP φ z) ∂volume) +
              (∫ z in Q,
                (inner ℝ (B z) (ε • Gw (Φ z)) + ε * g (Φ z)) * φ z ∂volume) := by
                nlinarith [hfluxle]
        _ = -∫ z in Q, inner ℝ
              ((γ • ContinuousLinearMap.id ℝ (GKEK.Pos d)) (ε • Gw (Φ z)))
              (GKEK.gradP φ z) ∂volume +
            ∫ z in Q,
              (inner ℝ (B z) (ε • Gw (Φ z)) + ε * g (Φ z)) * φ z ∂volume := by
                rw [hAint]
                ring
end GKEK.Internal.Wells

end
