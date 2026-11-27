/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Helper.Regularity.KrEqScaling
public import GeometricKineticEK.Helper.Regularity.KrKPos

/-!
# Terminal concentration for the retarded kinetic kernel

The terminal limit step in the proof of the fundamental identity. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ContDiff

namespace GKEK.Internal.Regularity

private instance instKrLemFundTerminalLimitBoundedSMul {d : ℕ} :
    IsBoundedSMul ℝ (GKEK.Phase d) :=
  IsBoundedSMul.of_norm_smul_le NormedSpace.norm_smul_le

private instance instKrLemFundTerminalLimitContinuousSMul {d : ℕ} :
    ContinuousSMul ℝ (GKEK.Phase d) := IsBoundedSMul.continuousSMul

private def terminalPhaseQEmbedding (d : ℕ) : GKEK.Pos d →ₗ[ℝ] GKEK.Phase d where
  toFun q := GKEK.Phase.mk q 0
  map_add' q r := by exact (WithLp.ext_iff 2).2 (by simp [GKEK.Phase.mk])
  map_smul' c q := by exact (WithLp.ext_iff 2).2 (by simp [GKEK.Phase.mk])

private def terminalPhaseQAxis (d : ℕ) : Submodule ℝ (GKEK.Phase d) :=
  LinearMap.range (terminalPhaseQEmbedding d)

private def terminalPhaseDilation {d : ℕ} (a b : ℝ) :
    GKEK.Phase d →ₗ[ℝ] GKEK.Phase d :=
  let e := WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)
  e.symm.toLinearMap.comp
    ((LinearMap.prodMap (a • (LinearMap.id : GKEK.Pos d →ₗ[ℝ] GKEK.Pos d))
        (b • (LinearMap.id : GKEK.Pos d →ₗ[ℝ] GKEK.Pos d))).comp e.toLinearMap)

private theorem terminalPhaseDilation_det {d : ℕ} (a b : ℝ) :
    LinearMap.det (terminalPhaseDilation (d := d) a b) = a ^ d * b ^ d := by
  let e := (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).symm
  let f := LinearMap.prodMap (a • (LinearMap.id : GKEK.Pos d →ₗ[ℝ] GKEK.Pos d))
    (b • (LinearMap.id : GKEK.Pos d →ₗ[ℝ] GKEK.Pos d))
  change LinearMap.det (e.toLinearMap.comp (f.comp e.symm.toLinearMap)) = _
  rw [LinearMap.det_conj f e]
  rw [LinearMap.det_prodMap]
  simp [GKEK.Pos]

private theorem terminalPhaseDilation_rpow_det {d : ℕ} {τ : ℝ} (hτ : 0 < τ) :
    LinearMap.det (terminalPhaseDilation (d := d)
      (Real.rpow τ (3 / 2 : ℝ)) (Real.rpow τ (1 / 2 : ℝ))) =
        Real.rpow τ (2 * (d : ℝ)) := by
  rw [terminalPhaseDilation_det]
  have hp : ∀ r : ℝ, (Real.rpow τ r) ^ d = Real.rpow τ (r * (d : ℝ)) := by
    intro r
    calc
      (Real.rpow τ r) ^ d = Real.rpow (Real.rpow τ r) (d : ℝ) :=
        (Real.rpow_natCast _ _).symm
      _ = Real.rpow τ (r * (d : ℝ)) := (Real.rpow_mul hτ.le _ _).symm
  rw [hp (3 / 2 : ℝ), hp (1 / 2 : ℝ)]
  calc
    Real.rpow τ (3 / 2 * (d : ℝ)) * Real.rpow τ (1 / 2 * (d : ℝ)) =
        Real.rpow τ (3 / 2 * (d : ℝ) + 1 / 2 * (d : ℝ)) :=
      (Real.rpow_add hτ _ _).symm
    _ = Real.rpow τ (2 * (d : ℝ)) := by congr 1; ring

private theorem integral_terminalPhaseDilation {d : ℕ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (f : GKEK.Phase d → ℝ) (hf : Continuous f) :
    ∫ y, f y ∂volume =
      LinearMap.det (terminalPhaseDilation (d := d) a b) *
        ∫ x, f (terminalPhaseDilation (d := d) a b x) ∂volume := by
  let L := terminalPhaseDilation (d := d) a b
  have hJ : 0 < LinearMap.det L := by
    rw [terminalPhaseDilation_det]
    positivity
  have hmap : Measure.map L volume =
      ENNReal.ofReal ((LinearMap.det L)⁻¹) • volume := by
    have h₀ := Measure.map_linearMap_addHaar_eq_smul_addHaar
      (μ := (volume : Measure (GKEK.Phase d))) (show LinearMap.det L ≠ 0 from hJ.ne')
    rw [abs_of_pos (inv_pos.mpr hJ)] at h₀
    exact h₀
  have hcomp := MeasureTheory.integral_map
    (L.continuous_of_finiteDimensional.measurable.aemeasurable)
    (hf.measurable.aestronglyMeasurable (μ := Measure.map L volume))
  rw [hmap, integral_smul_measure] at hcomp
  have hcomp' : (LinearMap.det L)⁻¹ * ∫ y, f y ∂volume =
      ∫ x, f (L x) ∂volume := by
    simpa [ENNReal.toReal_ofReal (inv_nonneg.mpr hJ.le), smul_eq_mul] using hcomp
  calc
    ∫ y, f y ∂volume =
        LinearMap.det L * ((LinearMap.det L)⁻¹ * ∫ y, f y ∂volume) := by
          rw [← mul_assoc, mul_inv_cancel₀ hJ.ne', one_mul]
    _ = LinearMap.det L * ∫ x, f (L x) ∂volume := by rw [hcomp']

private theorem terminalKernelDilationScaling {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (u : GKEK.Phase d) :
    retardedKernel τ (GKEK.Phase.mk
      (Real.rpow τ (3 / 2 : ℝ) • u.q)
      (Real.rpow τ (1 / 2 : ℝ) • u.p)) =
      Real.rpow τ (-(2 * (d : ℝ))) * retardedKernel 1 u := by
  have hq : Real.rpow τ (-(3 / 2 : ℝ)) * Real.rpow τ (3 / 2 : ℝ) = 1 := by
    calc
      _ = Real.rpow τ (-(3 / 2 : ℝ) + 3 / 2) := (Real.rpow_add hτ _ _).symm
      _ = 1 := by norm_num [Real.rpow_zero]
  have hp : Real.rpow τ (-(1 / 2 : ℝ)) * Real.rpow τ (1 / 2 : ℝ) = 1 := by
    calc
      _ = Real.rpow τ (-(1 / 2 : ℝ) + 1 / 2) := (Real.rpow_add hτ _ _).symm
      _ = 1 := by norm_num [Real.rpow_zero]
  have hphase : GKEK.Phase.mk
      (Real.rpow τ (-(3 / 2 : ℝ)) • (Real.rpow τ (3 / 2 : ℝ) • u.q))
      (Real.rpow τ (-(1 / 2 : ℝ)) • (Real.rpow τ (1 / 2 : ℝ) • u.p)) = u := by
    apply (WithLp.ext_iff 2).2
    simp only [GKEK.Phase.mk, WithLp.ofLp_toLp]
    simp only [smul_smul, hq, hp, one_smul]
    rfl
  rw [kernelScaling hτ (Real.rpow τ (3 / 2 : ℝ) • u.q)
      (Real.rpow τ (1 / 2 : ℝ) • u.p), hphase]

private def terminalPhaseShear {d : ℕ} (c : ℝ) : GKEK.Phase d →ₗ[ℝ] GKEK.Phase d where
  toFun z := GKEK.Phase.mk (z.q + c • z.p) z.p
  map_add' z w := by
    apply (WithLp.ext_iff 2).2
    simp [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]
    module
  map_smul' a z := by
    apply (WithLp.ext_iff 2).2
    simp [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]
    module

private theorem terminalPhaseShear_det {d : ℕ} (c : ℝ) :
    LinearMap.det (terminalPhaseShear (d := d) c) = 1 := by
  let W := terminalPhaseQAxis d
  have hW : W ≤ W.comap (terminalPhaseShear (d := d) c) := by
    intro z hz
    rcases hz with ⟨q, hq⟩
    rw [← hq]
    refine ⟨q, ?_⟩
    exact (WithLp.ext_iff 2).2 (by simp [terminalPhaseShear, terminalPhaseQEmbedding,
      GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk])
  have hres : (terminalPhaseShear (d := d) c).restrict hW = LinearMap.id := by
    ext z
    change terminalPhaseShear (d := d) c z.1 = z.1
    have hz : z.1 ∈ W := z.2
    rcases hz with ⟨q, hq⟩
    rw [← hq]
    exact (WithLp.ext_iff 2).2 (by simp [terminalPhaseShear,
      terminalPhaseQEmbedding, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk])
  have hquot : W.mapQ W (terminalPhaseShear (d := d) c) hW = LinearMap.id := by
    ext z
    apply (Submodule.Quotient.eq W).2
    change terminalPhaseShear (d := d) c z - z ∈ W
    refine ⟨c • z.p, ?_⟩
    apply (WithLp.ext_iff 2).2
    change (c • z.p, 0) = (z.q + c • z.p - z.q, z.p - z.p)
    apply Prod.ext <;> abel_nf
  calc
    LinearMap.det (terminalPhaseShear (d := d) c) =
        LinearMap.det ((terminalPhaseShear (d := d) c).restrict hW) *
          LinearMap.det (W.mapQ W (terminalPhaseShear (d := d) c) hW) :=
      LinearMap.det_eq_det_mul_det W (terminalPhaseShear (d := d) c) hW
    _ = 1 := by rw [hres, hquot]; simp

private def terminalPhaseShearEquiv {d : ℕ} (c : ℝ) :
    GKEK.Phase d ≃ₗ[ℝ] GKEK.Phase d where
  toFun := terminalPhaseShear c
  invFun := terminalPhaseShear (-c)
  left_inv z := by
    apply (WithLp.ext_iff 2).2
    simp [terminalPhaseShear, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]
    exact Prod.eta z.ofLp
  right_inv z := by
    apply (WithLp.ext_iff 2).2
    simp [terminalPhaseShear, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]
    exact Prod.eta z.ofLp
  map_add' z w := (terminalPhaseShear c).map_add z w
  map_smul' a z := (terminalPhaseShear c).map_smul a z

private theorem terminalPhaseShearMeasurePreserving {d : ℕ} (c : ℝ) :
    MeasurePreserving (terminalPhaseShear (d := d) c) volume volume := by
  have hdet : LinearMap.det (terminalPhaseShear (d := d) c) ≠ 0 := by
    rw [terminalPhaseShear_det]
    norm_num
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (μ := (volume : Measure (GKEK.Phase d))) hdet
  have hmap' : Measure.map (terminalPhaseShear (d := d) c) volume = volume := by
    rw [terminalPhaseShear_det] at hmap
    simpa using hmap
  refine ⟨(terminalPhaseShear (d := d) c).continuous_of_finiteDimensional.measurable, ?_⟩
  exact hmap'

private theorem integral_center_sub_shear {d : ℕ} (c₀ : GKEK.Phase d) (c : ℝ)
    (g : GKEK.Phase d → ℝ) :
    ∫ w, g (c₀ - terminalPhaseShear c w) ∂volume = ∫ y, g y ∂volume := by
  calc
    ∫ w, g (c₀ - terminalPhaseShear c w) ∂volume =
        ∫ w, (fun y => g (c₀ - y)) (terminalPhaseShear c w) ∂volume := rfl
    _ = ∫ y, g (c₀ - y) ∂volume := (terminalPhaseShearMeasurePreserving (d := d) c).integral_comp
      ((terminalPhaseShear c).continuous_of_finiteDimensional.measurableEmbedding
        (terminalPhaseShearEquiv (d := d) c).injective)
      (fun y => g (c₀ - y))
    _ = ∫ y, g (c₀ + y) ∂volume := by
      simpa [sub_eq_add_neg] using
        ((LinearIsometryEquiv.measurePreserving
          (LinearIsometryEquiv.neg ℝ : GKEK.Phase d ≃ₗᵢ[ℝ] GKEK.Phase d)).integral_comp
          (LinearIsometryEquiv.neg ℝ).toHomeomorph.measurableEmbedding
          (fun y => g (c₀ + y)))
    _ = ∫ y, g y ∂volume := integral_add_left_eq_self c₀ (μ := volume) (f := g)

private theorem terminalTestZeroBeforeSupport {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) :
    ∃ s₀ : ℝ, ∀ s < s₀, ∀ w, φ (s, w) = 0 := by
  have hcompact : IsCompact (tsupport φ) := by
    simpa [GKEK.IsSmoothCompactTimePhaseTest, GKEK.IsTest, HasCompactSupport] using hφ.2
  have himage : IsCompact (Prod.fst '' tsupport φ) := hcompact.image continuous_fst
  rcases himage.bddBelow with ⟨s₀, hs₀⟩
  refine ⟨s₀, fun s hs w => ?_⟩
  by_contra hne
  have hmem : (s, w) ∈ tsupport φ := subset_closure (by simpa using hne)
  have hs₀' : s₀ ≤ s := hs₀ ⟨(s, w), hmem, rfl⟩
  exact (not_lt_of_ge hs₀') hs

private noncomputable def terminalAveragePoint {d : ℕ} (z : ℝ × GKEK.Phase d) (τ : ℝ)
    (u : GKEK.Phase d) : ℝ × GKEK.Phase d :=
  (z.1 - τ, terminalPhaseShear (-τ)
    (z.2 - terminalPhaseDilation (d := d) (Real.rpow τ (3 / 2 : ℝ))
      (Real.rpow τ (1 / 2 : ℝ)) u))

private theorem terminalPhaseMkContinuous {d : ℕ} :
    Continuous (fun p : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk p.1 p.2) := by
  let e := WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)
  change Continuous (fun p => e.symm p)
  exact e.symm.toLinearMap.continuous_of_finiteDimensional

private theorem terminalPhaseQContinuous {d : ℕ} :
    Continuous (fun x : GKEK.Phase d => x.q) := by
  let e := WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)
  change Continuous (fun x => (e x).1)
  exact continuous_fst.comp e.toLinearMap.continuous_of_finiteDimensional

private theorem terminalPhasePContinuous {d : ℕ} :
    Continuous (fun x : GKEK.Phase d => x.p) := by
  let e := WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)
  change Continuous (fun x => (e x).2)
  exact continuous_snd.comp e.toLinearMap.continuous_of_finiteDimensional

private theorem terminalPhaseShearJointContinuous {d : ℕ} :
    Continuous (fun p : ℝ × GKEK.Phase d => terminalPhaseShear p.1 p.2) := by
  have hq : Continuous (fun p : ℝ × GKEK.Phase d => p.2.q + p.1 • p.2.p) := by
    exact (terminalPhaseQContinuous (d := d)).comp continuous_snd |>.add
      (continuous_fst.smul ((terminalPhasePContinuous (d := d)).comp continuous_snd))
  have hp : Continuous (fun p : ℝ × GKEK.Phase d => p.2.p) :=
    (terminalPhasePContinuous (d := d)).comp continuous_snd
  exact terminalPhaseMkContinuous (d := d) |>.comp (hq.prodMk hp)

private theorem terminalPhaseDilationJointContinuous {d : ℕ} :
    Continuous (fun p : (ℝ × ℝ) × GKEK.Phase d =>
      terminalPhaseDilation (d := d) p.1.1 p.1.2 p.2) := by
  have hq : Continuous (fun p : (ℝ × ℝ) × GKEK.Phase d => p.1.1 • p.2.q) := by
    exact (continuous_fst.comp continuous_fst).smul
      ((terminalPhaseQContinuous (d := d)).comp continuous_snd)
  have hp : Continuous (fun p : (ℝ × ℝ) × GKEK.Phase d => p.1.2 • p.2.p) := by
    exact (continuous_snd.comp continuous_fst).smul
      ((terminalPhasePContinuous (d := d)).comp continuous_snd)
  exact terminalPhaseMkContinuous (d := d) |>.comp (hq.prodMk hp)

private theorem terminalAveragePoint_tendsto {d : ℕ} (z : ℝ × GKEK.Phase d)
    (u : GKEK.Phase d) :
    Tendsto (fun τ : ℝ => terminalAveragePoint z τ u) (nhdsWithin 0 (Set.Ioi 0))
      (nhds z) := by
  let l : Filter ℝ := nhdsWithin 0 (Set.Ioi 0)
  have hτ : Tendsto (fun τ : ℝ => τ) l (nhds 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl : l ≤ nhds 0 := nhdsWithin_le_nhds
  have hpow32 : Tendsto (fun τ : ℝ => Real.rpow τ (3 / 2 : ℝ))
      l (nhds 0) := by
    change Tendsto (fun τ : ℝ => τ ^ (3 / 2 : ℝ)) l (nhds 0)
    have h := (Real.continuous_rpow_const (by norm_num : 0 ≤ (3 / 2 : ℝ))).tendsto 0
    simpa only [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)] using h.mono_left hl
  have hpow12 : Tendsto (fun τ : ℝ => Real.rpow τ (1 / 2 : ℝ))
      l (nhds 0) := by
    change Tendsto (fun τ : ℝ => τ ^ (1 / 2 : ℝ)) l (nhds 0)
    have h := (Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 2 : ℝ))).tendsto 0
    simpa only [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using h.mono_left hl
  have hdil : Tendsto (fun τ : ℝ => terminalPhaseDilation (d := d)
      (Real.rpow τ (3 / 2 : ℝ)) (Real.rpow τ (1 / 2 : ℝ)) u) l (nhds 0) := by
    have hcoeff := hpow32.prodMk hpow12
    have hinput : Tendsto (fun τ : ℝ =>
        ((Real.rpow τ (3 / 2 : ℝ), Real.rpow τ (1 / 2 : ℝ)), u)) l
        (nhds ((0, 0), u)) := by
          simpa only [nhds_prod_eq] using hcoeff.prodMk
            (tendsto_const_nhds : Tendsto (fun _ : ℝ => u) l (nhds u))
    have hcont := terminalPhaseDilationJointContinuous (d := d)
    have h := hcont.continuousAt.tendsto.comp hinput
    change Tendsto (fun τ : ℝ => terminalPhaseDilation (d := d)
      (Real.rpow τ (3 / 2 : ℝ)) (Real.rpow τ (1 / 2 : ℝ)) u) l
      (nhds (terminalPhaseDilation (d := d) 0 0 u)) at h
    have hzero : terminalPhaseDilation (d := d) 0 0 u = 0 := by
      apply (WithLp.ext_iff 2).2
      simp [terminalPhaseDilation]
    simpa only [Function.comp_apply, hzero] using h
  have hshear : Tendsto (fun τ : ℝ => terminalPhaseShear (-τ) (z.2 -
      terminalPhaseDilation (d := d) (Real.rpow τ (3 / 2 : ℝ))
        (Real.rpow τ (1 / 2 : ℝ)) u)) l (nhds z.2) := by
    have hinput : Tendsto (fun τ : ℝ => (-τ, z.2 -
        terminalPhaseDilation (d := d) (Real.rpow τ (3 / 2 : ℝ))
          (Real.rpow τ (1 / 2 : ℝ)) u)) l (nhds (0, z.2)) := by
      have hneg : Tendsto (fun τ : ℝ => -τ) l (nhds 0) := by simpa using hτ.neg
      have hsub : Tendsto (fun τ : ℝ => z.2 -
          terminalPhaseDilation (d := d) (Real.rpow τ (3 / 2 : ℝ))
            (Real.rpow τ (1 / 2 : ℝ)) u) l (nhds z.2) := by
        simpa only [sub_zero] using
          (tendsto_const_nhds : Tendsto (fun _ : ℝ => z.2) l (nhds z.2)).sub hdil
      simpa only [nhds_prod_eq] using hneg.prodMk hsub
    have hcont := terminalPhaseShearJointContinuous (d := d)
    have h := hcont.continuousAt.tendsto.comp hinput
    change Tendsto (fun τ : ℝ => terminalPhaseShear (-τ) (z.2 -
      terminalPhaseDilation (d := d) (Real.rpow τ (3 / 2 : ℝ))
        (Real.rpow τ (1 / 2 : ℝ)) u)) l
      (nhds (terminalPhaseShear (d := d) 0 z.2)) at h
    have hzero : terminalPhaseShear (d := d) 0 z.2 = z.2 := by
      apply (WithLp.ext_iff 2).2
      change (z.2.ofLp.1 + 0 • z.2.ofLp.2, z.2.ofLp.2) = z.2.ofLp
      simp
      change (z.2.ofLp.1, z.2.ofLp.2) = z.2.ofLp
      exact Prod.eta z.2.ofLp
    simpa only [Function.comp_apply, hzero] using h
  have htime : Tendsto (fun τ : ℝ => z.1 - τ) l (nhds z.1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => z.1) l (nhds z.1)).sub hτ
  rw [← Prod.eta z, nhds_prod_eq]
  simpa only [terminalAveragePoint] using htime.prodMk hshear

private theorem integral_terminalAverage_rescale {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (z : ℝ × GKEK.Phase d) {τ : ℝ} (hτ : 0 < τ) :
    ∫ w : GKEK.Phase d,
      retardedKernel τ (GKEK.Phase.mk (z.2.q - w.q - τ • w.p) (z.2.p - w.p)) *
        φ (z.1 - τ, w) ∂volume =
      ∫ u : GKEK.Phase d, retardedKernel 1 u *
        φ (terminalAveragePoint z τ u) ∂volume := by
  let L := terminalPhaseShear (d := d) τ
  let D := terminalPhaseDilation (d := d) (Real.rpow τ (3 / 2 : ℝ))
    (Real.rpow τ (1 / 2 : ℝ))
  let F : GKEK.Phase d → ℝ := fun y => retardedKernel τ y *
    φ (z.1 - τ, terminalPhaseShear (-τ) (z.2 - y))
  have hF : Continuous F := by
    apply Continuous.mul
    · exact (kernelSmooth hτ).continuous
    · have hq : Continuous (fun y : GKEK.Phase d =>
          (z.1 - τ, terminalPhaseShear (-τ) (z.2 - y))) := by fun_prop
      exact hφ.1.continuous.comp hq
  have hcoord (w : GKEK.Phase d) :
      GKEK.Phase.mk (z.2.q - w.q - τ • w.p) (z.2.p - w.p) = z.2 - L w := by
    apply (WithLp.ext_iff 2).2
    change (z.2.q - w.q - τ • w.p, z.2.p - w.p) =
      (z.2.q - (w.q + τ • w.p), z.2.p - w.p)
    apply Prod.ext <;> module
  have hinv (w : GKEK.Phase d) :
      terminalPhaseShear (-τ) (z.2 - (z.2 - L w)) = w := by
    have hz : z.2 - (z.2 - L w) = L w := by abel
    rw [hz]
    apply (WithLp.ext_iff 2).2
    change (w.q + τ • w.p + (-τ) • w.p, w.p) = (w.q, w.p)
    apply Prod.ext <;> module
  calc
    ∫ w : GKEK.Phase d,
        retardedKernel τ (GKEK.Phase.mk (z.2.q - w.q - τ • w.p) (z.2.p - w.p)) *
          φ (z.1 - τ, w) ∂volume =
        ∫ w, F (z.2 - L w) ∂volume := by
          apply integral_congr_ae
          filter_upwards [] with w
          simp only [F]
          rw [hcoord w, hinv w]
    _ = ∫ y, F y ∂volume := integral_center_sub_shear z.2 τ F
    _ = LinearMap.det D * ∫ u, F (D u) ∂volume :=
      integral_terminalPhaseDilation
        (Real.rpow_pos_of_pos hτ _) (Real.rpow_pos_of_pos hτ _) F hF
    _ = ∫ u, retardedKernel 1 u * φ (terminalAveragePoint z τ u) ∂volume := by
      have hdet := terminalPhaseDilation_rpow_det (d := d) hτ
      have hscale (u : GKEK.Phase d) : retardedKernel τ (D u) =
          Real.rpow τ (-(2 * (d : ℝ))) * retardedKernel 1 u := by
        simpa [D, terminalPhaseDilation, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]
          using terminalKernelDilationScaling (d := d) hτ u
      have hcancel : LinearMap.det D * Real.rpow τ (-(2 * (d : ℝ))) = 1 := by
        rw [hdet]
        calc
          Real.rpow τ (2 * (d : ℝ)) * Real.rpow τ (-(2 * (d : ℝ))) =
              Real.rpow τ (2 * (d : ℝ) + -(2 * (d : ℝ))) :=
            (Real.rpow_add hτ _ _).symm
          _ = 1 := by norm_num [Real.rpow_zero]
      have hpoint (u : GKEK.Phase d) :
          terminalPhaseShear (-τ) (z.2 - D u) = (terminalAveragePoint z τ u).2 := rfl
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with u
      simp only [F, hscale, hpoint]
      calc
        LinearMap.det D * (Real.rpow τ (-(2 * (d : ℝ))) * retardedKernel 1 u *
            φ (terminalAveragePoint z τ u)) =
            (LinearMap.det D * Real.rpow τ (-(2 * (d : ℝ)))) *
              (retardedKernel 1 u * φ (terminalAveragePoint z τ u)) := by ring
        _ = retardedKernel 1 u * φ (terminalAveragePoint z τ u) := by
          rw [hcancel]
          ring

private noncomputable def terminalScaledIntegrand {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (s : ℝ)
    (u : GKEK.Phase d) : ℝ :=
  retardedKernel 1 u * φ (terminalAveragePoint z (z.1 - s) u)

private theorem terminalAveragePoint_continuousInPhase {d : ℕ}
    (z : ℝ × GKEK.Phase d) (τ : ℝ) :
    Continuous (fun u : GKEK.Phase d => terminalAveragePoint z τ u) := by
  let D := terminalPhaseDilation (d := d) (Real.rpow τ (3 / 2 : ℝ))
    (Real.rpow τ (1 / 2 : ℝ))
  have hD : Continuous (fun u : GKEK.Phase d => D u) :=
    D.continuous_of_finiteDimensional
  have hS : Continuous (fun x : GKEK.Phase d => terminalPhaseShear (-τ) x) :=
    (terminalPhaseShear (d := d) (-τ)).continuous_of_finiteDimensional
  have hphase : Continuous (fun u : GKEK.Phase d =>
      terminalPhaseShear (-τ) (z.2 - D u)) :=
    hS.comp (continuous_const.sub hD)
  simpa [terminalAveragePoint, D] using continuous_const.prodMk hphase

private theorem terminalScaledIntegrand_continuous {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (z : ℝ × GKEK.Phase d) (s : ℝ) :
    Continuous (terminalScaledIntegrand φ z s) := by
  have hpoint := terminalAveragePoint_continuousInPhase z (z.1 - s)
  exact (kernelSmooth (d := d) one_pos).continuous.mul
    (hφ.1.continuous.comp hpoint)

private theorem terminalTestUniformBound {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |φ x| ≤ C := by
  let f := ofCompactSupport φ hφ.1.continuous hφ.2
  refine ⟨‖f‖, norm_nonneg _, fun x => ?_⟩
  have hx := f.norm_coe_le_norm x
  simpa [f, ofCompactSupport, Real.norm_eq_abs] using hx

/-- The source-space retarded average vanishes before the time support and converges to its test
value at the terminal time (the terminal limit step in the proof of the fundamental identity). -/
theorem fundamentalTerminalLimit {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (z : ℝ × GKEK.Phase d) :
    let Ψ : ℝ → ℝ := fun s =>
      ∫ w : GKEK.Phase d,
        retardedKernel (z.1 - s)
          (GKEK.Phase.mk (z.2.q - w.q - (z.1 - s) • w.p) (z.2.p - w.p)) *
          φ (s, w) ∂volume
    (∃ s₀ : ℝ, ∀ s < s₀, Ψ s = 0) ∧
      Tendsto Ψ (nhdsWithin z.1 (Set.Iio z.1)) (nhds (φ z)) := by
  let Ψ : ℝ → ℝ := fun s =>
    ∫ w : GKEK.Phase d,
      retardedKernel (z.1 - s)
        (GKEK.Phase.mk (z.2.q - w.q - (z.1 - s) • w.p) (z.2.p - w.p)) *
        φ (s, w) ∂volume
  change (∃ s₀ : ℝ, ∀ s < s₀, Ψ s = 0) ∧
    Tendsto Ψ (nhdsWithin z.1 (Set.Iio z.1)) (nhds (φ z))
  constructor
  · obtain ⟨s₀, hs₀⟩ := terminalTestZeroBeforeSupport φ hφ
    refine ⟨s₀, fun s hs => ?_⟩
    by_cases hst : s < z.1
    · have heq : (fun w : GKEK.Phase d =>
          retardedKernel (z.1 - s)
            (GKEK.Phase.mk (z.2.q - w.q - (z.1 - s) • w.p) (z.2.p - w.p)) *
            φ (s, w)) = fun _ => 0 := by
        funext w
        rw [hs₀ s hs w]
        ring
      simp [Ψ, heq]
    · have htime : z.1 - s ≤ 0 := by linarith
      simp [Ψ, retardedKernel, hst]
  · obtain ⟨C, hC, hφbound⟩ := terminalTestUniformBound φ hφ
    have hKpos : ∀ u : GKEK.Phase d, 0 ≤ retardedKernel 1 u :=
      fun u => (kernelPositive (d := d) one_pos u).le
    have hKmass := kernelMassOne (d := d) (t := (1 : ℝ)) one_pos
    have hKint : Integrable (fun u : GKEK.Phase d => retardedKernel 1 u) volume :=
      integrable_of_integral_eq_one hKmass
    have hboundInt : Integrable (fun u : GKEK.Phase d => C * retardedKernel 1 u) volume :=
      hKint.const_mul C
    let l := nhdsWithin z.1 (Set.Iio z.1)
    have hId : Tendsto (fun s : ℝ => z.1 - s) l (nhdsWithin 0 (Set.Ioi 0)) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have hsId : Tendsto (fun s : ℝ => s) l (nhds z.1) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        simpa using
          (tendsto_const_nhds : Tendsto (fun _ : ℝ => z.1) l (nhds z.1)).sub hsId
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact sub_pos.mpr hs
    have hscaled : Tendsto (fun s : ℝ => ∫ u : GKEK.Phase d,
        terminalScaledIntegrand φ z s u ∂volume) l (nhds (φ z)) := by
      have hmeas : ∀ᶠ s in l,
          AEStronglyMeasurable (terminalScaledIntegrand φ z s) volume := by
        filter_upwards [] with s
        exact (terminalScaledIntegrand_continuous φ hφ z s).aestronglyMeasurable
      have hbound : ∀ᶠ s in l, ∀ᵐ u ∂volume,
          ‖terminalScaledIntegrand φ z s u‖ ≤ C * retardedKernel 1 u := by
        filter_upwards [] with s
        filter_upwards [] with u
        dsimp [terminalScaledIntegrand]
        rw [abs_mul, abs_of_nonneg (hKpos u)]
        calc
          retardedKernel 1 u * |φ (terminalAveragePoint z (z.1 - s) u)| ≤
              retardedKernel 1 u * C :=
            mul_le_mul_of_nonneg_left (hφbound _) (hKpos u)
          _ = C * retardedKernel 1 u := by ring
      have hlim : ∀ᵐ u ∂volume,
          Tendsto (fun s : ℝ => terminalScaledIntegrand φ z s u) l
            (nhds (retardedKernel 1 u * φ z)) := by
        filter_upwards [] with u
        have hp := (terminalAveragePoint_tendsto z u).comp hId
        have hφlim := hφ.1.continuous.continuousAt.tendsto.comp hp
        have hφlim' : Tendsto (fun s : ℝ => φ (terminalAveragePoint z (z.1 - s) u)) l
            (nhds (φ z)) := by
          change Tendsto (fun s : ℝ => φ (terminalAveragePoint z (z.1 - s) u)) l
            (nhds (φ z)) at hφlim
          exact hφlim
        simpa only [terminalScaledIntegrand] using tendsto_const_nhds.mul hφlim'
      have hDCT := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (bound := fun u : GKEK.Phase d => C * retardedKernel 1 u)
        hmeas hbound hboundInt hlim
      have hmassEval : ∫ u : GKEK.Phase d, retardedKernel 1 u * φ z ∂volume = φ z := by
        rw [integral_mul_const, hKmass]
        ring
      simpa only [hmassEval] using hDCT
    have hEq : ∀ᶠ s in l, Ψ s = ∫ u : GKEK.Phase d,
        terminalScaledIntegrand φ z s u ∂volume := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hτ : 0 < z.1 - s := sub_pos.mpr hs
      have hrescale := integral_terminalAverage_rescale φ hφ z hτ
      have htime : z.1 - (z.1 - s) = s := by ring
      simpa only [Ψ, terminalScaledIntegrand, htime] using hrescale
    exact Tendsto.congr' (hEq.mono fun s hs => hs.symm) hscaled

end GKEK.Internal.Regularity

end
